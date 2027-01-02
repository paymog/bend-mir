# bend-mir

A compiler for [Bend](https://github.com/bendlang/bend) that takes ordinary Bend code and writes an x86-64 Linux program. The goal is one theorem that covers every program that it accepts.

This is a research project. Nobody has audited it.

## What is proved

The theorem is `executable_is_right` in [`compiler/src/Executable.antt`](compiler/src/Executable.antt). It covers every program that the compiler accepts, with its `IO`, for all arguments, all environments and every reply from Linux.

**If** Bend's evaluation rules take the program from each reply to the next request, and in the end to an exit, **then** the executable:

- makes the same requests to Linux, with the same bytes, in the same order
- ends with the same exit status
- or stops early, because it is out of memory or stack

The compiler, the garbage collector and the loop that talks to Linux are all part of the proof. So are interrupted calls, which the executable repeats, and writes that Linux only takes a part of.

[`compiler/src/Example.antt`](compiler/src/Example.antt) proves the "if" for `IO.print("hi")`, whatever Linux replies. So for that program, the theorem has no premise left about what the program does.

The theorem does not say these things:

- **How much memory a program needs.** A program that always stopped for lack of memory would also satisfy it.
- **Anything about a program that can run forever.** The program must end for every series of replies.
- **That operators get values of their types.** This is part of the "if". Bend's type checker should ensure it, but that is not proved here.
- **That Linux answers.** The program only has to end if each call returns and signals interrupt it finitely many times.

The proof is in AnTT, the proof language of [Rattle](https://github.com/anthropics/rattle). This repo proves the step from BendTT, Bend's core language, to MIR, Rattle's intermediate language. Rattle proves the step from MIR to machine code.

## What is trusted

The theorem is only as good as these parts, which are not proved:

- Bend's front end, which writes the BendTT.
- `tools/book.py` and `tools/compile_bend.py`, which read the BendTT and give it to the compiler.
- `compiler/src/Bend.antt`, a copy by hand of Bend's evaluation rules.
- `compiler/src/Behaves.antt`, which says what each request asks of Linux and what the program gets back.
- `bend/effects.bend` and `tools/effects.py`. They write Bend's `IO` functions again, over one request to Linux. Nothing proves that they do the same as Bend's own functions.
- AnTT, and Rattle's model of x86-64 and Linux.

## Limits

- `IO` has printing, `die` and `exit`, the clocks, arguments, the environment and files. Sockets, `IO.sleep`, `IO.spawn` and `IO.random_u32` are not supported.
- C effects, parallelism and GPU code are not supported.
- `F32` is not supported.
- The heap and the stack together have 4 GiB. A `Nat` stops at 2^59 - 1.
- Most programs are slower than with Bend's own compiler, and some are much slower.
- A large program can need more than 14 GB of memory to compile.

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

Give the file and the output to compile `main`:

```bash
python3 tools/compile_bend.py FILE.bend build/program
docker exec bend-mir /work/build/program
```

Or name a function and its `U32` arguments. The exit status is then the low byte of its result:

```bash
python3 tools/compile_bend.py bend/forms.bend build/closures closures 9 2
docker exec bend-mir /work/build/closures; echo $?
```

This prints `34`. AnTT computes the machine code and checks it. The first run takes longer, because it fills a cache.

## Check the proof

This checks everything again, without the cache. It takes less than a minute:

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
- `bend/effects.bend`, `tools/effects.py`: Bend's effects, over one request to Linux. They write `compiler/src/Effects.antt`.
- `compiler/src/Bend.antt`: Bend's evaluation rules.
- `compiler/src/Verified.antt`, `Executable.antt`: the final theorems. `Example.antt` applies them to one program. The other files are their proof.
- `tools/compile_bend.py`: the command.
- `bend/`: samples.
- `translate.py`, `check.py`, `lib/`: an earlier approach. It translates a smaller part of Bend to Rattle source, with a separate proof for each program.

## Licence

[Apache License 2.0](LICENSE). Parts are derived from Bend; see [NOTICE](NOTICE).
