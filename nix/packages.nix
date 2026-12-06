# The dev shell's packages: the toolchain the compiled ladder and the sweep
# shell out to, the C libraries the generated runtime and motes link, and the
# tools the CI scripts under scripts/ call. A devenv module of its own, imported
# by devenv.nix, so the list can be read (and diffed) apart from the shell's
# tasks, hooks and languages.
#
# https://devenv.sh/packages/
{ pkgs, ... }:

let
  # The LLVM toolchain, pinned as ONE attribute set rather than as the bare
  # `llvm`/`clang`/`lld` top-level aliases. Three of those four resolve to the
  # same store path today (all 21.1.8 in this nixpkgs), so the pin changes
  # nothing observable right now -- it exists because `mlir` has no bare alias
  # at all, and the moment `mlir` joins the list the four have to agree. Bare
  # `llvm`/`clang`/`lld` follow nixpkgs' DEFAULT LLVM, which moves
  # independently of any `llvmPackages_NN` name; a `mlir-opt` 21 feeding
  # `mlir-translate` output to an `llc` 22 is a real, silent failure mode (the
  # textual `.ll` is not a versioned interface -- see
  # plans/bootstrapping/mlir-codegen.md Decision 2), and it would surface as a
  # confusing `llc` diagnostic rather than as a nix evaluation error.
  #
  # `mlir` is the MLIR backend's whole toolchain: `mlir-opt`,
  # `mlir-translate`, `mlir-runner` (renamed from `mlir-cpu-runner` in
  # LLVM 20), `mlir-query`, `mlir-reduce`, `mlir-lsp-server` -- textual MLIR
  # through subprocesses, no libMLIR linkage and no C++ in the build.
  # `scripts/check-mlir-toolchain.sh --inventory` prints what this attribute
  # actually resolves to. `libmlir_cuda_runtime.so` is deliberately absent
  # from it, and mlir-codegen Decision 4 relies on that absence.
  llvmToolchain = pkgs.llvmPackages_21;

  # wasi-sdk is not packaged in the pinned nixpkgs, so pin the official release
  # tarball. The prebuilt clang needs libtinfo (and the runtime C needs zlib),
  # so autoPatchelfHook rewrites its RPATH against the nix store libraries.
  #
  # The `bin/clang` here is the deliberate exception to this repo's "do not
  # pass --target to the C compiler" rule (`llvm/src/target.mo`): it is a
  # dedicated cross toolchain, not a nixpkgs cc-wrapper being shimmed.
  wasiSdk = pkgs.stdenv.mkDerivation rec {
    pname = "wasi-sdk";
    version = "34.0";

    src = pkgs.fetchurl {
      url = "https://github.com/WebAssembly/wasi-sdk/releases/download/wasi-sdk-34/wasi-sdk-${version}-x86_64-linux.tar.gz";
      sha256 = "sha256-t2HjoHIduunAmgBZ5f2yv5F9G0qKe0MPs7Wq+wmEssQ=";
    };

    nativeBuildInputs = [ pkgs.autoPatchelfHook ];
    buildInputs = [
      pkgs.ncurses
      pkgs.zlib
      pkgs.stdenv.cc.cc.lib
    ];

    sourceRoot = "wasi-sdk-${version}-x86_64-linux";
    dontStrip = true;

    installPhase = ''
      mkdir -p $out
      cp -r . $out/
    '';

    meta.platforms = [ "x86_64-linux" ];
  };
in
{
  # The wasm toolchain and its two hosts. `wasmtime` runs the wasi profile;
  # `nodejs` runs the web profile's direct loader in the smoke test.
  #
  # The pinned wasi-sdk tarball above is the x86_64-linux release. On any
  # other host (Darwin, aarch64-linux) the binding stays unset and the
  # derivation is never forced, so the dev shell still evaluates and
  # `--target wasm32-…` fails with the clear WASI_SDK_PATH diagnostic
  # instead of a store-path or "cannot execute" error.
  env.WASI_SDK_PATH =
    if pkgs.stdenv.hostPlatform.system == "x86_64-linux" then "${wasiSdk}" else "";

  # `wasiSdk` is deliberately NOT in this list: its bin/clang would shadow the
  # nixpkgs clang the native ladder uses (and defaults to wasm32), silently
  # breaking every native build. It is reachable only as $WASI_SDK_PATH.
  packages = with pkgs; [
    shellcheck
    # `scripts/weaver-tui-repro/*` (and the `ci-weaver-pty.sh` wrapper) are
    # Python: the CI step that gates them runs inside this shell, so python3
    # has to be part of it.
    python3
    wasmtime
    nodejs
    # Was `lld` `llvm` `clang`, three bare aliases. Now one pinned set (see
    # `llvmToolchain` above) so `mlir` cannot desync from the `llc` that
    # consumes its output.
    llvmToolchain.lld
    llvmToolchain.llvm
    llvmToolchain.clang
    llvmToolchain.mlir
    # Conservative GC for the GENERATED runtime (runtime/src/runtime.c),
    # not for anything in this repo's Rust host. The nix cc-wrapper puts
    # its include/lib paths on clang's search path, which is why
    # `link_ir` can just say `-lgc` and `runtime.c` can just say
    # `#include <gc.h>` with no store paths hardcoded anywhere.
    #
    # `enableStatic = true` ships `libgc.a` alongside `libgc.so`, so
    # `monad build` can link gc statically (`link_objects` in
    # `llvm/src/link.mo` passes `-Wl,-Bstatic -lgc -Wl,-Bdynamic` on
    # Linux, or the `.a` by path on Darwin). The parens are load-bearing:
    # a list element parses at select depth, so without them
    # `boehmgc.override { enableStatic = true; }` is TWO elements -- the
    # bare `override` lambda and the attrset -- and devenv's `packages`
    # type check dies on the function.
    #
    # DELIBERATELY TEMPORARY -- see
    # plans/bootstrapping/linear-types-memory.md.
    (boehmgc.override { enableStatic = true; })
    # OpenSSL for `motes/tls`'s `#[extern "c"]` binding. Same cc-wrapper
    # story as boehmgc: include/lib paths land on clang's search path, so
    # the mote's `[link] libs = ["ssl", "crypto"]` needs no store paths.
    openssl
    # SQLite for `motes/sqlite`'s `#[extern "c"]` binding. Same cc-wrapper
    # story as openssl: its include/lib paths land on clang's search path,
    # so `[link] libs = ["sqlite3"]` needs no store path here, and the dev
    # output supplies the `sqlite3.pc` that `[link] pkg-config` reads.
    sqlite
    # Resolves a mote's `[link] pkg-config` (tls: `openssl`, sqlite:
    # `sqlite3`, sdl3: `sdl3`) to explicit `-L` flags at link time
    # (`llvm/src/link.mo`'s `pkg_config_link_flags`), so the link does not
    # hinge on `NIX_LDFLAGS` surviving to the linker.
    pkg-config

    # SDL3 for `motes/sdl3`'s `#[extern "c"]` binding, which `canopy_desktop`
    # presents through. Same cc-wrapper story as openssl and sqlite: the dev
    # output supplies `sdl3.pc` (which `[link] pkg-config = ["sdl3"]` reads)
    # and the include/lib paths land on clang's search path, so the mote's
    # `[link] libs = ["SDL3"]` needs no store path here.
    #
    # The GATE runs compiled, never interpreted: `#[extern "c"]` is the
    # self-hosted path only (the Rust host ignores the attribute), so
    # `canopy_desktop`'s windowed example is a `monad build` + run, not a
    # `monad test`. `SDL_VIDEO_DRIVER=offscreen` makes that run need no
    # display -- verified on this machine: the offscreen driver brings up a
    # window with the `opengl` renderer, and `SDL_RenderReadPixels` +
    # `SDL_ReadSurfacePixel` read the presented frame back, so a CI job can
    # compare pixels without a display or a compositor.
    sdl3

    # HarfBuzz for `motes/canopy_shape`'s `#[extern "c"]` binding: complex-script
    # shaping (Arabic joining, Indic reordering) and the `GSUB`/`GPOS` layout
    # tables `canopy_text` deliberately does not read.
    #
    # `plans/library-ideas/canopy.md` recorded this as "needs an FFI dependency"
    # for four phases and Phase 19 finally TESTED it: the library links and runs
    # (a `hb_buffer_create`/`add_utf8` probe prints its length). It was never
    # impossible, only unpackaged -- the same cc-wrapper story as openssl/sqlite/
    # sdl3, where the dev output supplies `harfbuzz.pc` for `[link] pkg-config`
    # and puts the include/lib paths on clang's search path. The plan's Phase 21
    # note records the correction.
    #
    # `harfbuzz`'s version MOVES with nixpkgs (14.5.1 as this is written, and the
    # plan's probe saw the same), so `canopy_shape`'s gate reads the version back
    # at runtime via `hb_version_string` rather than pinning a number.
    harfbuzz
    # The GATE's font. `canopy_shape`'s fixture is a `hb-subset` of FreeSerif
    # (GNU FreeFont, GPL-3+ WITH the Font Embedding Exception, which is what makes
    # embedding a subset in an OFL-agnostic repo lawful -- see the fixture's own
    # header). It is a build input rather than a checked-in blob for the reason
    # `harfbuzz` is: the gate must be able to REGENERATE the fixture, and a
    # developer needs the source face to do it.
    freefont_ttf

    file

    # The Canopy visual goldens (`fixtures/canopy/*.ppm`) are stored in Git
    # LFS. Without this, a fresh checkout inside the dev shell cannot smudge
    # them and `scripts/check-canopy-snapshots.sh --check` sees pointer files
    # instead of frames.
    git-lfs

    # The tools the CI scripts under scripts/ call, declared here because a
    # bare `run:` step in CI gets the runner HOST path, not this shell's --
    # and that path has neither `awk` nor `lscpu`. Run 36313431973's `test`
    # job died 8 s in on `lscpu: command not found` / `awk: command not
    # found`, exit 127, measuring nothing. See scripts/ci-cpu-budget.sh.
    #
    # `type -p <tool>` INSIDE this shell is not evidence either, which is the
    # trap this list closes: `nix develop` leaves the ambient system PATH in
    # place rather than replacing it, so a tool from /run/current-system/sw/bin
    # (lscpu was exactly that, before util-linux below) looks present here and
    # is absent on the runner. Only what is declared here is really the
    # shell's, on both.
    gawk
    coreutils
    gnugrep
    # lscpu. The script guards the call with `command -v`, so losing this
    # would cost a diagnostic line rather than the step.
    util-linux
    # The push side of the binary cache (scripts/push-to-cache.sh): the
    # self-hosted runner host has no cachix of its own.
    cachix
    # The docs-check host's installer (scripts/monadup, run from ci.yml's
    # pre-commit-checks): it downloads a nightly with `curl` and reads the
    # release JSON with `jq` (its python3 fallback is no more present on the
    # runner than jq is). The runner service's own PATH carries bash, git,
    # tar and coreutils only, so both have to come from here.
    curl
    jq
    # The scheduled pin bump (.github/workflows/bump-nightly-pin.yml) opens and
    # refreshes its PR with `gh`; the runner host carries no gh of its own, and
    # the step enters through `nix develop` for exactly the reason above.
    gh

    # ── The Windows cross-OUTPUT toolchain ──────────────────────────────
    #
    # `scripts/check-windows-target.sh` and `.github/workflows/
    # windows-experiment.yml` compile Monad programs to Windows PE images, and
    # these are what that needs on PATH. They are here rather than only in
    # `nix/monad.nix`'s derivations because the GATE runs from the shell.
    #
    # The cc, its binutils (objdump reads the import table) and its Boehm GC.
    # `wine` runs the resulting `.exe`, which is what turns the gate's
    # structural checks into behavioural ones. `file` above reads the image
    # kind.
    #
    # NOT wired into `MONAD_WINDOWS_CC` here: a bare `x86_64-w64-mingw32-gcc`
    # cannot find `<gc.h>` or `-lgc` (mingw has no system gc) and needs
    # `-lmcfgthread`'s directory, so the usable invocation is the shim
    # `nix/monad.nix` builds -- and `.#monad-windows` already carries it in its
    # wrapper. A developer who wants to try the target by hand points
    # MONAD_WINDOWS_CC at that shim, which the docs show how to construct.
    pkgsCross.mingwW64.stdenv.cc
    (pkgsCross.mingwW64.boehmgc.override { enableStatic = true; })
    # wine's own build is on the binary cache for x86_64-linux; `wine` here is
    # the wow64 wrapper (one binary that runs 32- and 64-bit images), which is
    # what the PE32+ fixtures need.
    wine
  ];
}
