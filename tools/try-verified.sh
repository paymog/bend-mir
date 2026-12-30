#!/bin/bash
# Tests `verified`: source to MIR to a program, for each optimizer, and a damaged file.
# Runs in the container, from the `rattle` folder that build-verified.sh built in.
set -euo pipefail

verified=$PWD/build/verified/verified
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/app"
cat > "$work/app/main.rt" <<'END'
fn mix(x: u32, y: u32) -> u32 {
    x.wrapping_mul(31).wrapping_add(y)
}

fn main() -> u8 {
    mix(7, 4) as u8
}
END

libraries=()
for crate in $(source bootstrap/steps.sh; crates library/std); do
  name=${crate##*[/:]}
  libraries+=("$(grep "^$name=" build/verified/crates)")
done
find -L library -type f -name '*.rt' > "$work/files"
tar --format=ustar --hard-dereference -chf "$work/sources" -T "$work/files" -C "$work" app/main.rt
time "$verified" mir --library-crates core,os,access,heap,global,alloc,std \
  "${libraries[@]}" app=app/main.rt,core,std < "$work/sources" > "$work/mir"
ls -l "$work/mir"

for option in --baseline '' -O3; do
  "$verified" compile --unproved $option < "$work/mir" > "$work/program"
  chmod +x "$work/program"
  status=0
  "$work/program" || status=$?
  echo "compile $option: $(stat -c %s "$work/program") bytes, exit status $status, expected 221"
  [ $status = 221 ]
done

{ head -c 1000 "$work/mir"; printf X; tail -c +1002 "$work/mir"; } > "$work/damaged"
if "$verified" compile --unproved < "$work/damaged" > "$work/program"; then
  echo "error: it took a damaged file" >&2
  exit 1
fi
[ ! -s "$work/program" ]
echo "the damaged file is refused"
