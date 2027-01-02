#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD/build/kernel"
mkdir -p "$LEAN_PATH"
if [[ ! -f build/kernel/BendTT.lean ]]; then
  curl -fsSL https://raw.githubusercontent.com/bendlang/bend/624dd9f4607cd29b0871a9b96d413bfb11e92f52/bend2/bendtt.lean -o build/kernel/BendTT.lean
fi
echo '776bfba6f08e9cbebb26fb3d43fa892b80d1d74b0a57698db4bc5d6b5db5b567  build/kernel/BendTT.lean' | shasum -a 256 -c -
lean -R build/kernel -o build/kernel/BendTT.olean build/kernel/BendTT.lean
lean -R kernel -o build/kernel/Encoding.olean kernel/Encoding.lean
lean -R kernel -o build/kernel/Operators.olean kernel/Operators.lean
lean -R kernel -o build/kernel/Evaluation.olean kernel/Evaluation.lean
lean -R kernel -o build/kernel/Responses.olean kernel/Responses.lean
lean -R kernel -o build/kernel/Projection.olean kernel/Projection.lean
lean -R kernel -o build/kernel/Protocol.olean kernel/Protocol.lean
lean -R kernel -o build/kernel/TextEncoding.olean kernel/TextEncoding.lean
lean -R kernel -o build/kernel/Primitives.olean kernel/Primitives.lean
lean -R kernel -o build/kernel/Loops.olean kernel/Loops.lean
lean -R kernel -o build/kernel/Tasks.olean kernel/Tasks.lean
lean -R kernel -o build/kernel/Alarms.olean kernel/Alarms.lean
lean -R kernel -o build/kernel/Channels.olean kernel/Channels.lean
lean -R kernel -o build/kernel/Link.olean kernel/Link.lean
lean -R kernel -o build/kernel/Pool.olean kernel/Pool.lean
bend bend/effects.bend -o build/kernel/effects.bendtt
bend bend/f32.bend -o build/kernel/f32.bendtt
cp kernel/Adapters.bendtt build/kernel/
