#!/bin/bash
# assemble.sh MODULE OUTPUT [mir]: compiles the `Source` that MODULE, an AnTT file, calls `value`.
# With `mir`, it writes the numbers of MODULE's `mir` instead.
# AnTT computes the program and the machine code, and checks the proof of both. Runs in the container.
set -euo pipefail

root=/work/build/rattle/rattle
export ANTT=/work/.toolchain/rattle-x86_64-linux/antt JOBS=${JOBS:-$(nproc)}
export ANTT_CACHE_DIR=${ANTT_CACHE_DIR:-/work/build/cache}
module=$(realpath "$1") output=$(realpath -m "$2")
work=$(mktemp -d /work/build/program.XXXXXX)
trap 'rm -rf "$work"' EXIT
cd "$work"
mkdir src

mount() { printf '"%s": "%s",\n' "$1" "$2"; }
{
  echo '{"name": "Build", "src": "src", "mounts": {'
  for folder in "$root/bootstrap/proof" /work/compiler; do
    mount "$(sed -En 's/^ *"name": "(.*)",/\1/p' "$folder/antt-project.json")" "$folder"
    sed -En 's|^ *"([^"]*)": "(\.\./[^"]*)",?|\1 \2|p' "$folder/antt-project.json" |
      while read -r name path; do mount "$name" "$(realpath "$folder/$path")"; done
  done | sort -u | sed '$s/,$//'
  echo '}, "native-extensions": ["nat", "char", "string"]}'
} > antt-project.json

cp "$module" src/Whole.antt
echo 'pub mod Whole' > src/Lib.antt
if [ "${3:-}" = mir ]; then
  limits=(--step-limit 400000000000 --memory-limit "${ANTT_MEMORY:-16GiB}")
  "$ANTT" check "${limits[@]}" src/Whole.antt
  "$ANTT" nf --whole "${limits[@]}" src/Whole.antt mir > "$output"
else
  : > statics
  "$root/bootstrap/assemble.sh" "$output"
fi
