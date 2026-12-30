{
  description = "episteme: primary-source Q&A over raw records, in Bend 2";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  # bendlang/bend's flake at the commit that packages 2.0.41 (the v2.0.41 tag
  # may still package 2.0.40)
  inputs.bend = {
    url = "github:bendlang/bend/24cb8940881f80e3123d868f57f18c60592c7a8b";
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
          ez = inputs.ez.lib.${system};
          ezBin = inputs.ez.packages.${system}.default;
          bend = inputs.bend.packages.${system}.default;
          bolt = ez.toolPackage { name = "bolt"; src = self; inherit bend; wrapFlags = ez.rtsFlags bend [ "--gpu" "off" ]; };
          bend-cc = ez.bend-cc;
          # the CLI, compiled with `bend main.bend -o`
          episteme = ez.mkPackage { inherit bend; src = self; };
        in {
          packages = {
            inherit bend bend-cc;
            ez = ezBin;
            inherit bolt episteme;
            default = episteme;
          };

          checks = {
            proofs = ez.mkProofs { ez = ezBin; src = self; };
            lint = ez.mkLint { src = self; };
            # the IO shell end to end on synthetic records
            smoke = nixpkgs.legacyPackages.${system}.runCommand "smoke" { } ''
              EPISTEME=${episteme}/bin/episteme bash ${self}/tests/smoke.sh
              echo ok > $out
            '';
            # episteme serve end to end: the MCP tools on the fixture book
            serve = nixpkgs.legacyPackages.${system}.runCommand "serve"
              { nativeBuildInputs = with nixpkgs.legacyPackages.${system}; [ python3 ]; } ''
              EPISTEME=${episteme}/bin/episteme bash ${self}/tests/serve.sh
              echo ok > $out
            '';
            # questions and lists beside a loop of ingests: none refused, each
            # what the store gives when nothing writes
            beside = nixpkgs.legacyPackages.${system}.runCommand "beside"
              { nativeBuildInputs = with nixpkgs.legacyPackages.${system}; [ python3 ]; } ''
              EPISTEME=${episteme}/bin/episteme python3 ${self}/tests/beside.py
              echo ok > $out
            '';
            # what prune.py and the reader remember of the store's files: no
            # changed shard is taken for the one before it
            kept = nixpkgs.legacyPackages.${system}.runCommand "kept"
              { nativeBuildInputs = with nixpkgs.legacyPackages.${system}; [ python3 ]; } ''
              python3 ${self}/tests/kept.py
              echo ok > $out
            '';
            # the scores the reader keeps across a restart, when their file
            # or a shard's can't be read
            scores = nixpkgs.legacyPackages.${system}.runCommand "scores"
              { nativeBuildInputs = with nixpkgs.legacyPackages.${system}; [ python3 ]; } ''
              python3 ${self}/tests/scores.py
              echo ok > $out
            '';
          } // nixpkgs.lib.optionalAttrs (system == "x86_64-linux") {
            # the F2 reader with no card, built as its users build it, over a
            # model of the right size and weights of no meaning
            reader = nixpkgs.legacyPackages.${system}.runCommandCC "reader"
              { nativeBuildInputs = with nixpkgs.legacyPackages.${system}; [ meson ninja (python3.withPackages (p: [ p.tokenizers ])) ]; } ''
              meson setup build ${self}/deploy/f2 --prefix=$PWD/f2
              meson install -C build
              PYTHONPATH=$(echo $PWD/f2/lib/python3*/site-packages) python3 ${self}/tests/reader.py
              echo ok > $out
            '';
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
