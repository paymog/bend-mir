# bend-mir

A verified compiler for pure [Bend](https://github.com/bendlang/bend). It takes ordinary Bend code and writes an x86-64 Linux program. One theorem covers every program that it accepts.

This is a research project. Nobody has audited it.

## What is proved

The theorem is `executable_is_right` in [`compiler/src/Executable.antt`](compiler/src/Executable.antt). It is about a Bend function and its `U32` arguments:

- **If** Bend's evaluation rules give the `U32` value `n`,
- **then** the program exits with status `n % 256`, or it stops because it is out of memory or stack.

The theorem has one more premise: `U32.add`, `U32.sub`, `U32.mul` and `U32.cmp` only get `U32` values. Bend's type checker should ensure this, but that is not proved here.

The proof is in AnTT, the proof language of [Rattle](https://github.com/anthropics/rattle). This repo proves the step from BendTT, Bend's core language, to MIR, Rattle's intermediate language. Rattle proves the step from MIR to machine code.

## What is trusted

The theorem is only as good as these parts, which are not proved:

- Bend's front end, which writes the BendTT.
- `tools/book.py`, which reads the BendTT.
- `compiler/src/Bend.antt`, a copy by hand of Bend's evaluation rules.
- AnTT, and Rattle's model of x86-64 and Linux.

## Limits

- You see one byte of the result, as the exit status. There is no `IO`.
- The arguments are fixed when you compile.
- The program never frees memory. It has 4 GiB for its heap and stack together.
- C effects, parallelism and GPU code are not supported.

Data types, matches, recursion, closures, partial application, `Nat`, `U32`, strings and erased terms are supported.

## Set up

You need Docker, Python 3, and Bend (tested with 2.0.40). The build runs in an x86-64 container. This was tested on an Apple silicon Mac.

Run this once, from the root of the repo. It downloads Rattle's tools and source, and takes a few minutes.

```bash
mkdir -p .toolchain build && \
curl -L https://github.com/rattle-foundation/rattle/releases/download/v0.1.0-preview.4/rattle-x86_64-linux.tar.xz | tar -xJ -C .toolchain && \
git clone https://github.com/anthropics/rattle.git build/rattle && \
git -C build/rattle checkout 3237c1496 && \
docker run -d --name bend-mir --platform linux/amd64 -v "$PWD:/work" python:3.12-slim-bookworm sleep infinity && \
docker exec bend-mir bash /work/build/rattle/rattle/bootstrap/mounts/generate.sh
```

## Compile a program

Give the file, the output, the function and its arguments:

```bash
python3 tools/compile_bend.py bend/forms.bend build/closures closures 9 2
docker exec bend-mir /work/build/closures; echo $?
```

This prints `34`, the low byte of what Bend gives. AnTT computes the machine code and checks the proof. The first run takes longer, because it fills a cache.

## Check the proof

This checks everything again, without the cache:

```bash
docker exec -w /work/compiler bend-mir /work/.toolchain/rattle-x86_64-linux/antt check --no-cache src
```

## Compile with Rattle's optimizers

`--baseline`, `--default` and `-O3` use Rattle's own compiler binary, which must be built first:

```bash
docker exec -w /work/build/rattle/rattle bend-mir bash /work/tools/build-verified.sh
python3 tools/compile_bend.py -O3 bend/forms.bend build/closures closures 9 2
```

These options trust more. The build does not check the proofs of that binary, and `compiler/src/Mir.antt`, which writes its input, is not proved.

## Layout

- `compiler/src/Code.antt`, `Emit.antt`: the compiler, from BendTT to block code and from block code to MIR.
- `compiler/src/Bend.antt`: Bend's evaluation rules.
- `compiler/src/Verified.antt`, `Executable.antt`: the final theorems. The other files are their proof.
- `tools/compile_bend.py`: the command.
- `bend/`: samples.
- `translate.py`, `check.py`, `lib/`: an earlier approach. It translates a smaller part of Bend to Rattle source, with a separate proof for each program.

## Licence

[Apache License 2.0](LICENSE). Parts are derived from Bend; see [NOTICE](NOTICE).
