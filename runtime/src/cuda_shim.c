/* The CUDA driver shim: load PTX, copy buffers, launch, copy back.
 *
 * Phase 4 emits PTX text with no ptxas and no CUDA toolkit. This file is the
 * only run-time dependency, and it is deliberately NOT compiled into the
 * runtime translation unit: the compiler itself is linked statically, and a
 * dlopen in every binary would be both unnecessary and a static-libc hazard.
 * `llvm/src/link.mo` compiles it as a separate object only for a GPU build.
 *
 * It takes raw pointers and byte counts, never a `BufObj`, so it does not see
 * (or depend on) the runtime's private representation. `codegen/src/kernel/
 * gpu_host.mo` generates the caller: one C-ABI function per kernel with the
 * same signature the CPU kernel object defines, its body a single call here.
 *
 * ## The 34-parameter ABI
 *
 * `cuLaunchKernel` wants `void *kernelParams[]` pointing at each argument's
 * storage. The compiler's LLVM IR model has no alloca and no array type, so
 * the wrapper cannot build that array; it passes eight `(kind, size, value)`
 * triplets instead and this function assembles the array on the stack.
 * Kind 0 is an unused slot. A buffer's `size` is its byte count and `value`
 * its host address; a scalar's `size` is 0 and `value` is its bit pattern.
 *
 * Copy policy: every distinct host buffer is copied to the device before the
 * launch and back after it, then freed. There is no persistent device buffer
 * in Phase 5 -- correctness over reuse -- and identical host pointers (an
 * aliased `dst == x`) share one device allocation so the copy-back cannot
 * clobber an argument the kernel also read.
 */

#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_PARAMS 8

typedef int CUresult;
typedef int CUdevice;
typedef void *CUcontext;
typedef void *CUmodule;
typedef void *CUfunction;
typedef unsigned long long CUdeviceptr;
typedef void *CUstream;

#define MONAD_GPU_KIND_UNUSED 0
#define MONAD_GPU_KIND_BUFFER 1
#define MONAD_GPU_KIND_F32 2
#define MONAD_GPU_KIND_F64 3
#define MONAD_GPU_KIND_I64 4
#define MONAD_GPU_KIND_I32 5
#define MONAD_GPU_KIND_I8 6

typedef CUresult (*cuInit_fn)(unsigned int);
typedef CUresult (*cuDeviceGet_fn)(CUdevice *, int);
typedef CUresult (*cuDevicePrimaryCtxRetain_fn)(CUcontext *, CUdevice);
typedef CUresult (*cuCtxSetCurrent_fn)(CUcontext);
typedef CUresult (*cuCtxSynchronize_fn)(void);
typedef CUresult (*cuModuleLoadDataEx_fn)(CUmodule *, const void *, unsigned int,
                                          int *, void *);
typedef CUresult (*cuModuleLoadData_fn)(CUmodule *, const void *);
typedef CUresult (*cuModuleGetFunction_fn)(CUfunction *, CUmodule, const char *);
typedef CUresult (*cuModuleUnload_fn)(CUmodule);
typedef CUresult (*cuMemAlloc_fn)(CUdeviceptr *, size_t);
typedef CUresult (*cuMemcpyHtoD_fn)(CUdeviceptr, const void *, size_t);
typedef CUresult (*cuMemcpyDtoH_fn)(void *, CUdeviceptr, size_t);
typedef CUresult (*cuMemFree_fn)(CUdeviceptr);
typedef CUresult (*cuLaunchKernel_fn)(CUfunction, unsigned int, unsigned int,
                                      unsigned int, unsigned int, unsigned int,
                                      unsigned int, unsigned int, CUstream,
                                      void **, void **);
typedef CUresult (*cuGetErrorName_fn)(CUresult, const char **);
typedef CUresult (*cuDeviceGetAttribute_fn)(int *, int, CUdevice);

static void *driver;
static int initialised;
static int init_failed;
static CUcontext context;

static cuModuleLoadDataEx_fn p_cuModuleLoadDataEx;
static cuModuleLoadData_fn p_cuModuleLoadData;
static cuModuleGetFunction_fn p_cuModuleGetFunction;
static cuModuleUnload_fn p_cuModuleUnload;
static cuMemAlloc_fn p_cuMemAlloc;
static cuMemcpyHtoD_fn p_cuMemcpyHtoD;
static cuMemcpyDtoH_fn p_cuMemcpyDtoH;
static cuMemFree_fn p_cuMemFree;
static cuLaunchKernel_fn p_cuLaunchKernel;
static cuCtxSynchronize_fn p_cuCtxSynchronize;
static cuGetErrorName_fn p_cuGetErrorName;
static cuDeviceGetAttribute_fn p_cuDeviceGetAttribute;

/* A driver symbol whose real name is versioned (`cuMemAlloc_v2`) on every
 * shipping driver; the unversioned spelling is kept as a fallback so an old
 * driver cannot make the shim refuse a symbol it actually has. */
static void *load_sym(const char *name, const char *fallback) {
    void *p = dlsym(driver, name);
    if (p == NULL && fallback != NULL) {
        p = dlsym(driver, fallback);
    }
    return p;
}

static void report_driver_failure(const char *tried) {
    fprintf(stderr,
            "monad: cannot load the CUDA driver (libcuda.so.1). Tried:\n  %s\n",
            tried);
    fprintf(stderr,
            "monad: this binary has a GPU kernel; set MONAD_CUDA_LIB to the "
            "driver's path, or rebuild without MONAD_GPU_CHIP.\n");
    exit(1);
}

static void open_driver(void) {
    /* `libcuda.so.1` is the driver's soname, but a NixOS host has no ld cache
     * entry for it, so the absolute path the NVIDIA module exposes is a real
     * fallback rather than a convenience.
     *
     * MONAD_CUDA_LIB is DEFINITIVE when set: one path, no fallbacks. That is
     * what lets a caller prove which library was loaded (an unusable value
     * must fail loudly rather than silently finding the system driver), and
     * it is the knob the CI script uses to exercise the error path. */
    const char *override = getenv("MONAD_CUDA_LIB");
    const char *paths[] = {
        "libcuda.so.1",
        "/run/opengl-driver/lib/libcuda.so.1",
        "/usr/lib/x86_64-linux-gnu/libcuda.so.1",
        "/usr/lib64/libcuda.so.1",
        NULL,
    };
    int i;

    if (override != NULL && override[0] != '\0') {
        driver = dlopen(override, RTLD_NOW | RTLD_LOCAL);
        if (driver == NULL) {
            report_driver_failure(override);
        }
        return;
    }
    for (i = 0; paths[i] != NULL; i++) {
        driver = dlopen(paths[i], RTLD_NOW | RTLD_LOCAL);
        if (driver != NULL) {
            return;
        }
    }
    report_driver_failure(
        "libcuda.so.1, /run/opengl-driver/lib/libcuda.so.1, "
        "/usr/lib/x86_64-linux-gnu/libcuda.so.1, /usr/lib64/libcuda.so.1");
}

static const char *error_name(CUresult r) {
    const char *name = NULL;
    if (p_cuGetErrorName != NULL && p_cuGetErrorName(r, &name) == 0 &&
        name != NULL) {
        return name;
    }
    return "unknown CUDA error";
}

static void check(CUresult r, const char *what) {
    if (r != 0) {
        fprintf(stderr, "monad: %s failed: %s (%d)\n", what, error_name(r), r);
        exit(1);
    }
}

static void ensure_initialised(void) {
    cuInit_fn p_cuInit;
    cuDeviceGet_fn p_cuDeviceGet;
    cuDevicePrimaryCtxRetain_fn p_cuDevicePrimaryCtxRetain;
    cuCtxSetCurrent_fn p_cuCtxSetCurrent;
    CUdevice device;

    if (initialised) {
        return;
    }
    if (init_failed) {
        exit(1);
    }
    open_driver();

    p_cuInit = (cuInit_fn)load_sym("cuInit", NULL);
    p_cuDeviceGet = (cuDeviceGet_fn)load_sym("cuDeviceGet", NULL);
    p_cuDevicePrimaryCtxRetain = (cuDevicePrimaryCtxRetain_fn)
        load_sym("cuDevicePrimaryCtxRetain", NULL);
    p_cuCtxSetCurrent = (cuCtxSetCurrent_fn)load_sym("cuCtxSetCurrent", NULL);
    p_cuCtxSynchronize = (cuCtxSynchronize_fn)load_sym("cuCtxSynchronize", NULL);
    p_cuModuleLoadDataEx = (cuModuleLoadDataEx_fn)
        load_sym("cuModuleLoadDataEx", NULL);
    p_cuModuleLoadData = (cuModuleLoadData_fn)load_sym("cuModuleLoadData", NULL);
    p_cuModuleGetFunction = (cuModuleGetFunction_fn)
        load_sym("cuModuleGetFunction", NULL);
    p_cuModuleUnload = (cuModuleUnload_fn)load_sym("cuModuleUnload", NULL);
    p_cuMemAlloc = (cuMemAlloc_fn)load_sym("cuMemAlloc_v2", "cuMemAlloc");
    p_cuMemcpyHtoD = (cuMemcpyHtoD_fn)load_sym("cuMemcpyHtoD_v2", "cuMemcpyHtoD");
    p_cuMemcpyDtoH = (cuMemcpyDtoH_fn)load_sym("cuMemcpyDtoH_v2", "cuMemcpyDtoH");
    p_cuMemFree = (cuMemFree_fn)load_sym("cuMemFree_v2", "cuMemFree");
    p_cuLaunchKernel = (cuLaunchKernel_fn)load_sym("cuLaunchKernel", NULL);
    p_cuGetErrorName = (cuGetErrorName_fn)load_sym("cuGetErrorName", NULL);
    p_cuDeviceGetAttribute = (cuDeviceGetAttribute_fn)
        load_sym("cuDeviceGetAttribute", NULL);

    if (p_cuInit == NULL || p_cuDeviceGet == NULL ||
        p_cuDevicePrimaryCtxRetain == NULL || p_cuCtxSetCurrent == NULL ||
        p_cuCtxSynchronize == NULL || p_cuModuleGetFunction == NULL ||
        p_cuModuleUnload == NULL || p_cuMemAlloc == NULL ||
        p_cuMemcpyHtoD == NULL || p_cuMemcpyDtoH == NULL ||
        p_cuMemFree == NULL || p_cuLaunchKernel == NULL ||
        (p_cuModuleLoadDataEx == NULL && p_cuModuleLoadData == NULL)) {
        fprintf(stderr, "monad: the CUDA driver is missing required symbols\n");
        init_failed = 1;
        exit(1);
    }

    check(p_cuInit(0), "cuInit");
    check(p_cuDeviceGet(&device, 0), "cuDeviceGet");
    check(p_cuDevicePrimaryCtxRetain(&context, device), "cuDevicePrimaryCtxRetain");
    check(p_cuCtxSetCurrent(context), "cuCtxSetCurrent");
    initialised = 1;
}

union slot {
    uint64_t ptr;
    int64_t i64;
    int32_t i32;
    int8_t i8;
    float f32;
    double f64;
};

static float bits_to_f32(int64_t bits) {
    uint32_t raw = (uint32_t)bits;
    float f;
    memcpy(&f, &raw, sizeof(f));
    return f;
}

static double bits_to_f64(int64_t bits) {
    uint64_t raw = (uint64_t)bits;
    double d;
    memcpy(&d, &raw, sizeof(d));
    return d;
}

static void report_device_against_ptx(void) {
    int major = -1;
    int minor = -1;
    if (p_cuDeviceGetAttribute == NULL) {
        return;
    }
    if (p_cuDeviceGetAttribute(&major, 75, 0) == 0 &&
        p_cuDeviceGetAttribute(&minor, 76, 0) == 0) {
        fprintf(stderr,
                "monad: the device reports compute capability %d.%d; the PTX "
                "was built for the chip selected at compile time "
                "(MONAD_GPU_CHIP), which must not be newer than the device.\n",
                major, minor);
    }
}

int64_t monad_cuda_launch(const char *ptx, int64_t ptx_len, const char *entry,
                          int64_t gx, int64_t gy, int64_t gz,
                          int64_t bx, int64_t by, int64_t bz,
                          int64_t nargs,
                          int64_t k0, int64_t s0, int64_t v0,
                          int64_t k1, int64_t s1, int64_t v1,
                          int64_t k2, int64_t s2, int64_t v2,
                          int64_t k3, int64_t s3, int64_t v3,
                          int64_t k4, int64_t s4, int64_t v4,
                          int64_t k5, int64_t s5, int64_t v5,
                          int64_t k6, int64_t s6, int64_t v6,
                          int64_t k7, int64_t s7, int64_t v7) {
    int64_t kinds[MAX_PARAMS];
    int64_t sizes[MAX_PARAMS];
    int64_t values[MAX_PARAMS];
    CUdeviceptr device_ptr[MAX_PARAMS];
    int allocated[MAX_PARAMS];
    union slot slots[MAX_PARAMS];
    void *params[MAX_PARAMS];
    CUmodule module;
    CUfunction function;
    int64_t i;
    int64_t j;

    if (ptx == NULL || ptx_len <= 0 || entry == NULL) {
        fprintf(stderr, "monad: gpu launch received no PTX module\n");
        exit(1);
    }
    if (nargs < 0 || nargs > MAX_PARAMS) {
        fprintf(stderr, "monad: gpu launch has %lld arguments; the shim takes at most %d\n",
                (long long)nargs, MAX_PARAMS);
        exit(1);
    }

    kinds[0] = k0; sizes[0] = s0; values[0] = v0;
    kinds[1] = k1; sizes[1] = s1; values[1] = v1;
    kinds[2] = k2; sizes[2] = s2; values[2] = v2;
    kinds[3] = k3; sizes[3] = s3; values[3] = v3;
    kinds[4] = k4; sizes[4] = s4; values[4] = v4;
    kinds[5] = k5; sizes[5] = s5; values[5] = v5;
    kinds[6] = k6; sizes[6] = s6; values[6] = v6;
    kinds[7] = k7; sizes[7] = s7; values[7] = v7;

    ensure_initialised();

    /* Allocate and copy in. `allocated[i]` is true only for the slot that owns
     * the device buffer, so an aliased host pointer is copied back once. */
    for (i = 0; i < MAX_PARAMS; i++) {
        allocated[i] = 0;
        device_ptr[i] = 0;
    }
    for (i = 0; i < nargs; i++) {
        if (kinds[i] != MONAD_GPU_KIND_BUFFER) {
            continue;
        }
        if (sizes[i] <= 0 || values[i] == 0) {
            fprintf(stderr, "monad: gpu launch argument %lld is an empty buffer\n",
                    (long long)i);
            exit(1);
        }
        for (j = 0; j < i; j++) {
            if (allocated[j] && values[j] == values[i] && sizes[j] == sizes[i]) {
                device_ptr[i] = device_ptr[j];
                break;
            }
        }
        if (device_ptr[i] == 0) {
            check(p_cuMemAlloc(&device_ptr[i], (size_t)sizes[i]), "cuMemAlloc");
            allocated[i] = 1;
            check(p_cuMemcpyHtoD(device_ptr[i], (const void *)values[i],
                                 (size_t)sizes[i]),
                  "cuMemcpyHtoD");
        }
    }

    /* Build the kernel-parameter array. Each entry points at storage whose
     * width is the PTX parameter's own width. */
    for (i = 0; i < nargs; i++) {
        switch (kinds[i]) {
            case MONAD_GPU_KIND_BUFFER:
                slots[i].ptr = device_ptr[i];
                params[i] = &slots[i].ptr;
                break;
            case MONAD_GPU_KIND_F32:
                slots[i].f32 = bits_to_f32(values[i]);
                params[i] = &slots[i].f32;
                break;
            case MONAD_GPU_KIND_F64:
                slots[i].f64 = bits_to_f64(values[i]);
                params[i] = &slots[i].f64;
                break;
            case MONAD_GPU_KIND_I64:
                slots[i].i64 = values[i];
                params[i] = &slots[i].i64;
                break;
            case MONAD_GPU_KIND_I32:
                slots[i].i32 = (int32_t)values[i];
                params[i] = &slots[i].i32;
                break;
            case MONAD_GPU_KIND_I8:
                slots[i].i8 = (int8_t)values[i];
                params[i] = &slots[i].i8;
                break;
            default:
                fprintf(stderr,
                        "monad: gpu launch argument %lld has unknown kind %lld\n",
                        (long long)i, (long long)kinds[i]);
                exit(1);
        }
    }

    if (p_cuModuleLoadDataEx != NULL) {
        check(p_cuModuleLoadDataEx(&module, (const void *)ptx, 0, NULL, NULL),
              "cuModuleLoadDataEx");
    } else {
        check(p_cuModuleLoadData(&module, (const void *)ptx),
              "cuModuleLoadData");
    }
    check(p_cuModuleGetFunction(&function, module, entry), "cuModuleGetFunction");

    {
        CUresult launched = p_cuLaunchKernel(
            function, (unsigned int)gx, (unsigned int)gy, (unsigned int)gz,
            (unsigned int)bx, (unsigned int)by, (unsigned int)bz, 0, NULL,
            params, NULL);
        if (launched != 0) {
            report_device_against_ptx();
            check(launched, "cuLaunchKernel");
        }
    }
    check(p_cuCtxSynchronize(), "cuCtxSynchronize");

    /* Copy back and free the owners. An aliased slot shares the owner's
     * buffer, so it is written back exactly once (by the owner). */
    for (i = 0; i < nargs; i++) {
        if (allocated[i]) {
            check(p_cuMemcpyDtoH((void *)values[i], device_ptr[i],
                                 (size_t)sizes[i]),
                  "cuMemcpyDtoH");
            check(p_cuMemFree(device_ptr[i]), "cuMemFree");
        }
    }
    check(p_cuModuleUnload(module), "cuModuleUnload");

    return 0;
}
