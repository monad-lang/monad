/* The ROCm (HIP) shim: load a HSACO, copy buffers, launch, copy back.
 *
 * The AMD twin of `cuda_shim.c`, and it is a twin deliberately: the same 34-
 * parameter `(kind, size, value)` ABI, the same `MAX_PARAMS 8`, the same
 * copy-in/copy-back policy, the same aliasing rule. Only the callee's SYMBOL
 * differs -- `monad_rocm_launch` versus `monad_cuda_launch` -- because
 * `codegen/src/kernel/rocm_host.mo` generates one caller shape and the vendor
 * picks the symbol. Two shapes would mean two ABIs to keep in step, and the
 * one that drifted would fail as a garbage pointer at run time.
 *
 * ## Why HIP and not the raw HSA runtime
 *
 * `plans/bootstrapping/mlir-codegen.md` Decision 4: the driver API, not MLIR's
 * `mgpu*` runner and not the HSA loader. `hipModuleLoadData` /
 * `hipModuleGetFunction` / `hipModuleLaunchKernel` are the close analogue of
 * the CUDA pair this file mirrors, so the ABI translation is a renames-only
 * exercise; the raw `hsa_executable_*` surface is much larger (executables,
 * agents, queues, signals, kernarg segments) and would have to be invented here
 * rather than mapped.
 *
 * ## The artifact is a HSACO, not text
 *
 * `cuda_shim.c` receives PTX as a `const char *` and a length. A HSACO is a
 * binary ELF code object (Phase 7 A0 measured 4128 bytes, 2326 of them NUL), so
 * it cannot ride in a Monad `String` -- which truncates at the first NUL. The
 * route is `llvm-objcopy -I binary`, which defines `_binary_<file>_start`,
 * `_end` and `_size`; this shim takes those three as its first arguments and
 * hands the start pointer to `hipModuleLoadData`, which reads `*_size` bytes of
 * ELF. Nothing is copied: the object file is mapped with the binary.
 *
 * Deliberately NOT compiled into the runtime translation unit. Like the CUDA
 * shim, a `dlopen` in every binary would be both unnecessary and a static-libc
 * hazard; `llvm/src/link.mo` compiles it as a separate object only for an AMD
 * GPU build.
 *
 * ## What has NOT been run
 *
 * No AMD device and no ROCm library exist on the machine this was written on,
 * so the success path here is untested -- exactly the position Phase 5 was in
 * before 2026-12-02, and the reason `scripts/check-gpu-execution.sh --vendor
 * amd` is skip-clean. What IS tested without hardware: the HSACO's shape
 * (`check-mlir-rocdl.sh`), the ABI's kernarg size, and this file's ability to
 * report a missing library rather than crash.
 */

#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_PARAMS 8

typedef int hipError_t;
typedef void *hipModule_t;
typedef void *hipFunction_t;
typedef void *hipStream_t;
typedef void *hipDeviceptr_t;

#define MONAD_GPU_KIND_UNUSED 0
#define MONAD_GPU_KIND_BUFFER 1
#define MONAD_GPU_KIND_F32 2
#define MONAD_GPU_KIND_F64 3
#define MONAD_GPU_KIND_I64 4
#define MONAD_GPU_KIND_I32 5
#define MONAD_GPU_KIND_I8 6

typedef hipError_t (*hipInit_fn)(unsigned int);
typedef hipError_t (*hipGetDevice_fn)(int *);
typedef hipError_t (*hipSetDevice_fn)(int);
typedef hipError_t (*hipDeviceSynchronize_fn)(void);
typedef hipError_t (*hipModuleLoadData_fn)(hipModule_t *, const void *);
typedef hipError_t (*hipModuleGetFunction_fn)(hipFunction_t *, hipModule_t,
                                              const char *);
typedef hipError_t (*hipModuleUnload_fn)(hipModule_t);
typedef hipError_t (*hipMalloc_fn)(void **, size_t);
typedef hipError_t (*hipMemcpy_fn)(void *, const void *, size_t, int);
typedef hipError_t (*hipFree_fn)(void *);
typedef hipError_t (*hipModuleLaunchKernel_fn)(
    hipFunction_t, unsigned int, unsigned int, unsigned int, unsigned int,
    unsigned int, unsigned int, unsigned int, hipStream_t, void **, void **);
typedef hipError_t (*hipGetErrorName_fn)(hipError_t, const char **);

/* `hipMemcpyKind`: HIP's enum values, identical to CUDA's ordering. */
#define MONAD_HIP_MEMCPY_HOST_TO_DEVICE 1
#define MONAD_HIP_MEMCPY_DEVICE_TO_HOST 2

static void *lib;
static int initialised;
static int init_failed;

static hipModuleLoadData_fn p_hipModuleLoadData;
static hipModuleGetFunction_fn p_hipModuleGetFunction;
static hipModuleUnload_fn p_hipModuleUnload;
static hipMalloc_fn p_hipMalloc;
static hipMemcpy_fn p_hipMemcpy;
static hipFree_fn p_hipFree;
static hipModuleLaunchKernel_fn p_hipModuleLaunchKernel;
static hipDeviceSynchronize_fn p_hipDeviceSynchronize;
static hipGetErrorName_fn p_hipGetErrorName;

/* `MONAD_ROCM_LIB` is DEFINITIVE when set: no candidate list, so a test can
 * prove which library was used rather than which was found first. Mirrors
 * `MONAD_CUDA_LIB` in the CUDA shim. */
static const char *candidate_libs[] = {
    "libamdhip64.so",
    "libamdhip64.so.6",
    "libamdhip64.so.5",
    "/opt/rocm/lib/libamdhip64.so",
    NULL,
};

static void *open_driver(void) {
    const char *explicit_lib;
    int i;

    if (lib != NULL) {
        return lib;
    }
    explicit_lib = getenv("MONAD_ROCM_LIB");
    if (explicit_lib != NULL && explicit_lib[0] != '\0') {
        lib = dlopen(explicit_lib, RTLD_NOW | RTLD_GLOBAL);
        if (lib == NULL) {
            fprintf(stderr,
                    "monad: MONAD_ROCM_LIB is set to '%s' but it could not be "
                    "loaded: %s\n",
                    explicit_lib, dlerror());
            init_failed = 1;
            exit(1);
        }
        return lib;
    }
    for (i = 0; candidate_libs[i] != NULL; i++) {
        lib = dlopen(candidate_libs[i], RTLD_NOW | RTLD_GLOBAL);
        if (lib != NULL) {
            return lib;
        }
    }
    fprintf(stderr,
            "monad: no ROCm library found (tried libamdhip64.so and "
            "/opt/rocm/lib). Set MONAD_ROCM_LIB, or build with a "
            "non-AMD --gpu-chip.\n");
    init_failed = 1;
    exit(1);
    return NULL;
}

static void *load_sym(const char *name, const char *alias) {
    void *sym = dlsym(lib, name);
    if (sym == NULL && alias != NULL) {
        sym = dlsym(lib, alias);
    }
    return sym;
}

static const char *error_name(hipError_t r) {
    const char *name = NULL;
    if (p_hipGetErrorName != NULL && p_hipGetErrorName(r, &name) == 0 &&
        name != NULL) {
        return name;
    }
    return "unknown ROCm error";
}

static void check(hipError_t r, const char *what) {
    if (r != 0) {
        fprintf(stderr, "monad: %s failed: %s (%d)\n", what, error_name(r), r);
        exit(1);
    }
}

static void ensure_initialised(void) {
    hipInit_fn p_hipInit;
    hipGetDevice_fn p_hipGetDevice;
    hipSetDevice_fn p_hipSetDevice;
    int device = 0;

    if (initialised) {
        return;
    }
    if (init_failed) {
        exit(1);
    }
    open_driver();

    p_hipInit = (hipInit_fn)load_sym("hipInit", NULL);
    p_hipGetDevice = (hipGetDevice_fn)load_sym("hipGetDevice", NULL);
    p_hipSetDevice = (hipSetDevice_fn)load_sym("hipSetDevice", NULL);
    p_hipDeviceSynchronize = (hipDeviceSynchronize_fn)
        load_sym("hipDeviceSynchronize", NULL);
    p_hipModuleLoadData = (hipModuleLoadData_fn)
        load_sym("hipModuleLoadData", NULL);
    p_hipModuleGetFunction = (hipModuleGetFunction_fn)
        load_sym("hipModuleGetFunction", NULL);
    p_hipModuleUnload = (hipModuleUnload_fn)load_sym("hipModuleUnload", NULL);
    p_hipMalloc = (hipMalloc_fn)load_sym("hipMalloc", NULL);
    p_hipMemcpy = (hipMemcpy_fn)load_sym("hipMemcpy", NULL);
    p_hipFree = (hipFree_fn)load_sym("hipFree", NULL);
    p_hipModuleLaunchKernel = (hipModuleLaunchKernel_fn)
        load_sym("hipModuleLaunchKernel", NULL);
    p_hipGetErrorName = (hipGetErrorName_fn)load_sym("hipGetErrorName", NULL);

    if (p_hipInit == NULL || p_hipGetDevice == NULL || p_hipSetDevice == NULL ||
        p_hipDeviceSynchronize == NULL || p_hipModuleLoadData == NULL ||
        p_hipModuleGetFunction == NULL || p_hipModuleUnload == NULL ||
        p_hipMalloc == NULL || p_hipMemcpy == NULL || p_hipFree == NULL ||
        p_hipModuleLaunchKernel == NULL) {
        fprintf(stderr, "monad: the ROCm library is missing required symbols\n");
        init_failed = 1;
        exit(1);
    }

    check(p_hipInit(0), "hipInit");
    check(p_hipGetDevice(&device), "hipGetDevice");
    check(p_hipSetDevice(device), "hipSetDevice");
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

/* The HSACO's bytes, as `llvm-objcopy -I binary` defines them: `_start` is the
 * first byte, `_size` the count. The wrapper passes all three so the symbol
 * names live in one place (the generated caller), not here. */
int64_t monad_rocm_launch(const char *hsaco, int64_t hsaco_len, const char *entry,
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
    void *device_ptr[MAX_PARAMS];
    int allocated[MAX_PARAMS];
    union slot slots[MAX_PARAMS];
    void *params[MAX_PARAMS];
    hipModule_t module;
    hipFunction_t function;
    int64_t i;
    int64_t j;

    if (hsaco == NULL || hsaco_len <= 0 || entry == NULL) {
        fprintf(stderr, "monad: rocm launch received no code object\n");
        exit(1);
    }
    if (nargs < 0 || nargs > MAX_PARAMS) {
        fprintf(stderr,
                "monad: rocm launch has %lld arguments; the shim takes at most %d\n",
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

    for (i = 0; i < MAX_PARAMS; i++) {
        allocated[i] = 0;
        device_ptr[i] = NULL;
    }
    for (i = 0; i < nargs; i++) {
        if (kinds[i] != MONAD_GPU_KIND_BUFFER) {
            continue;
        }
        if (sizes[i] <= 0 || values[i] == 0) {
            fprintf(stderr, "monad: rocm launch argument %lld is an empty buffer\n",
                    (long long)i);
            exit(1);
        }
        /* An aliased host pointer (dst == x) shares one device allocation, so
         * the copy-back cannot clobber a buffer the kernel also read. */
        for (j = 0; j < i; j++) {
            if (allocated[j] && values[j] == values[i] && sizes[j] == sizes[i]) {
                device_ptr[i] = device_ptr[j];
                break;
            }
        }
        if (device_ptr[i] == NULL) {
            check(p_hipMalloc(&device_ptr[i], (size_t)sizes[i]), "hipMalloc");
            allocated[i] = 1;
            check(p_hipMemcpy(device_ptr[i], (const void *)values[i],
                              (size_t)sizes[i],
                              MONAD_HIP_MEMCPY_HOST_TO_DEVICE),
                  "hipMemcpy host-to-device");
        }
    }

    /* Each entry points at storage whose width is the kernel parameter's own
     * width, exactly as the CUDA shim does -- the two must agree because
     * `rocm_host.mo` and `gpu_host.mo` generate the same `(kind, size, value)`
     * triplets. */
    for (i = 0; i < nargs; i++) {
        switch (kinds[i]) {
            case MONAD_GPU_KIND_BUFFER:
                slots[i].ptr = (uint64_t)(uintptr_t)device_ptr[i];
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
                        "monad: rocm launch argument %lld has unknown kind %lld\n",
                        (long long)i, (long long)kinds[i]);
                exit(1);
        }
    }

    /* `hipModuleLoadData` reads the ELF header to size the load, so only the
     * start pointer is needed -- the length is checked above as a guard
     * against an empty embed, not passed on. */
    check(p_hipModuleLoadData(&module, (const void *)hsaco),
          "hipModuleLoadData");
    check(p_hipModuleGetFunction(&function, module, entry),
          "hipModuleGetFunction");

    check(p_hipModuleLaunchKernel(
              function, (unsigned int)gx, (unsigned int)gy, (unsigned int)gz,
              (unsigned int)bx, (unsigned int)by, (unsigned int)bz,
              (unsigned int)0, NULL, params, NULL),
          "hipModuleLaunchKernel");
    check(p_hipDeviceSynchronize(), "hipDeviceSynchronize");

    for (i = 0; i < nargs; i++) {
        if (allocated[i]) {
            check(p_hipMemcpy((void *)values[i], device_ptr[i],
                              (size_t)sizes[i],
                              MONAD_HIP_MEMCPY_DEVICE_TO_HOST),
                  "hipMemcpy device-to-host");
            check(p_hipFree(device_ptr[i]), "hipFree");
        }
    }
    check(p_hipModuleUnload(module), "hipModuleUnload");

    return 0;
}
