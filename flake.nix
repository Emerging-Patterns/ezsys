{
  description = "ezsys: system helpers for Bend 2";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  # bendlang/bend's flake at the commit that packages 2.0.40 (the v2.0.40 tag
  # may still package 2.0.39)
  inputs.bend = {
    url = "github:bendlang/bend/222de9901d4e3551c2b347da02e02a10098a28b2";
    inputs.nixpkgs.follows = "nixpkgs";
  };
  inputs.ez = {
    url = "github:Emerging-Patterns/ez";
    inputs.nixpkgs.follows = "nixpkgs";
    inputs.bend.follows = "bend";
  };

  outputs = { self, nixpkgs, ... }@inputs:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" ];
      forEach = nixpkgs.lib.genAttrs systems;
      outputsFor = system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          version = "0.6.0"; # x-release-please-version
          ez = inputs.ez.lib.${system};
          ezBin = inputs.ez.packages.${system}.default;
          bend = inputs.bend.packages.${system}.default;
          bolt = ez.toolPackage { name = "bolt"; src = self; inherit bend; wrapFlags = ez.rtsFlags bend [ "--gpu" "off" ]; };
          bend-cc = ez.bend-cc;
          llvm = pkgs.llvmPackages_19;
        in {
          packages = {
            inherit bend bend-cc;
            ez = ezBin;
            inherit bolt;
          };

          checks = {
            # A program may hold two versions of this package, when one of its
            # dependencies imports another version than it does. Both copies
            # of the foreign C are then in one file, and have to compile there.
            two-copies = pkgs.runCommand "ezsys-two-copies" {
              nativeBuildInputs = [ bend pkgs.llvmPackages_19.clang ];
              BEND_LIB = ez.bendLib ./ez.lock.toml;
              BEND_NO_TELEMETRY = "1";
            } ''
              export HOME=$TMPDIR
              for copy in one two; do mkdir $copy; cp -r ${self}/src $copy/src; done
              cat > main.bend <<'EOF'
              import Base
              import ./one/src/sys.bend as One
              import ./two/src/sys.bend as Two

              def main() -> IO(Unit):
                do IO<Unit>:
                  a : Result<&1, &1, U32 & String, Unit> <- One.ezsys.rename("a", "b")
                  b : U32 & U32 <- One.ezsys.clock()
                  c : Result<&1, &1, U32 & String, List<&2, String>> <- One.ezsys.list(".")
                  d : Result<&1, &1, U32 & String, Unit> <- Two.ezsys.rename("a", "b")
                  e : U32 & U32 <- Two.ezsys.clock()
                  f : Result<&1, &1, U32 & String, List<&2, String>> <- Two.ezsys.list(".")
                  IO.print("both")
              EOF
              bend main.bend -o main.c
              test "$(grep -c '^  io_eff(CID_\(one\|two\)_' main.c)" = 6
              clang -std=c11 -fsyntax-only -Wno-unused-command-line-argument main.c
              touch $out
            '';
            proofs = ez.mkProofs { ez = ezBin; src = self; };
            # examples/smoke on the C lane: build it, save a file atomically, read
            # it back, read a missing file, load a file, a missing one and a
            # directory, print the wall clock, which must be within a few
            # seconds of `date -u`, list the directory and a missing one. A
            # smoke run, not evidence for any guarantee.
            smoke = pkgs.runCommand "ezsys-smoke" {
              nativeBuildInputs = [ bend llvm.clang ];
              BEND_LIB = ez.bendLib ./ez.lock.toml;
              BEND_NO_TELEMETRY = "1";
            } ''
              # whether what is piped in has a line that grep finds. All of it is
              # read first: `grep -q` stops at its find, and with pipefail a
              # writer that has more to say then fails a check that is right
              has() {
                local all
                all=$(cat)
                grep -q "$@" <<< "$all" || { echo "not found: $*" >&2; return 1; }
              }
              export HOME=$TMPDIR CC=${llvm.clang}/bin/clang
              cp -r ${self} src && chmod -R u+w src && cd src/examples/smoke
              bend main.bend -o smoke
              mkdir -p $TMPDIR/smoke
              touch "$TMPDIR/smoke/b b" "$TMPDIR/smoke/.hidden" "$TMPDIR/smoke/héllo"
              # an argument ends it before it writes anything
              status=0
              SMOKE_DIR=$TMPDIR/smoke ./smoke --help now 2> refused || status=$?
              [ $status = 2 ] || exit 1
              has -xF "smoke takes no arguments, and got '--help'" < refused || exit 1
              [ ! -e $TMPDIR/smoke/ezsys-smoke.txt ] || exit 1
              before=$(date -u +%s)
              got=$(SMOKE_DIR=$TMPDIR/smoke SMOKE_PORT=80a ./smoke)
              after=$(date -u +%s)
              echo "$got"
              echo "$got" | has -x 'saved' || exit 1
              echo "$got" | has -x 'read back: héllo, ezsys' || exit 1
              echo "$got" | has -x 'FAIL 2 No such file or directory' || exit 1
              # file.load: a file, a missing one, and a directory, which is there
              # and cannot be read as a file
              echo "$got" | has -x 'loaded: héllo, ezsys' || exit 1
              echo "$got" | has -x 'no file yet' || exit 1
              echo "$got" | has -x 'load FAIL 21' || exit 1
              [ ! -e $TMPDIR/smoke/ezsys-smoke.txt.tmp ] || exit 1
              echo "$got" | has -x 'env: fallback' || exit 1
              echo "$got" | has -x 'number: 8080' || exit 1
              echo "$got" | has -xF "number: SMOKE_PORT is '80a', not a whole number from 1 to 65535" || exit 1
              now=$(echo "$got" | sed -n 's/^now: //p')
              echo "$now" | grep -Eqx '[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}\.[0-9]{3}Z' || exit 1
              at=$(date -u -d "$(echo "$now" | sed 's/T/ /; s/Z$//')" +%s)
              [ "$at" -ge "$((before - 2))" ] && [ "$at" -le "$((after + 2))" ] || exit 1
              [ "$(echo "$got" | sed -n 's/^week: //p')" = "$(date -u +%G-W%V)" ] || exit 1
              echo "$got" | has -F "Hello Ada, it is $now {{unknown}}" || exit 1
              echo "$got" | has -x '  <li>alpha</li>' || exit 1
              echo "$got" | has -x 'text: STRASSE|a,b,c|ΑΒ  |' || exit 1
              # dir.list: names sorted by code point, no . or .., then a missing
              # directory written as Python's OSError
              echo "$got" | sed -n '/^list:$/,$p' | sed -n '2,5p' > listed
              printf '%s\n' .hidden 'b b' ezsys-smoke.txt 'héllo' | diff - listed || exit 1
              echo "$got" | has -xF "[Errno 2] No such file or directory: '$TMPDIR/smoke/no-such-dir'" || exit 1
              touch $out
            '';
            lint = ez.mkLint { src = self; };
          };

          devShells.default = ez.mkShell {
            src = self;
            packages = [
              bend
              bend-cc
              ezBin
            ];
          };
        };
      perSystem = forEach outputsFor;
      each = name: forEach (system: perSystem.${system}.${name});
    in {
      packages = each "packages";
      checks = each "checks";
      devShells = each "devShells";
    };
}
