#!/bin/bash
# Builds Rattle's `verified` with the shipped compiler, without rechecking its proofs.
# Runs in the container, from the `rattle` folder of a copy of Rattle's source.
set -euo pipefail

kit=/work/.toolchain/rattle-x86_64-linux
out=$PWD/build/verified
mkdir -p "$out"
export ANTT_CACHE_DIR=$out/antt-cache PATH=$kit:$PATH

source bootstrap/steps.sh
generate_sources

arguments=()
for crate in $(crates compiler/cli/verified); do
  source=$(root "$crate")
  [ "$source" ] || { echo "no source for $crate" >&2; exit 1; }
  below=
  for dependency in $(dependencies "$crate"); do below+=,$(name "$dependency"); done
  arguments+=("$(name "$crate")=$source$below")
done
printf '%s\n' "${arguments[@]}" > "$out/crates"

rattle build --unproved "$@" --threads "$(nproc)" --crate-name verified \
  --library-crates core,os,access,heap,global,alloc,std --output "$out/verified" "${arguments[@]}"
chmod +x "$out/verified"
sha256sum "$out/verified"
