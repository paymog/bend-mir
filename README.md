# bend-mir

A compiler for [Bend](https://github.com/bendlang/bend) that takes ordinary Bend code and writes an x86-64 Linux program. The goal is one theorem that covers every program that it accepts.

This is a research project. Nobody has audited it.

## What is proved

The theorem is `executable_is_right` in [`compiler/src/Executable.antt`](compiler/src/Executable.antt). It covers every program that the compiler accepts, with its `IO`, for all arguments, all environments and every reply from Linux.

**If** Bend's evaluation rules take the program from each reply to the next request, and in the end to an exit, **then** the executable:

- makes the same requests to Linux, with the same bytes, in the same order
- ends with the same exit status
- or stops early, because it is out of memory or stack

The compiler, the garbage collector and the loop that talks to Linux are all part of the proof. The driver retries interrupted calls except `getrandom` and `poll`. Random reads report `EINTR`. The socket adapter recomputes the remaining time before retrying `poll`. [`Output.write_exact`](compiler/src/Output.antt) proves that the bytes Linux accepts across partial writes form a prefix of the requested bytes. Success means Linux took every byte.

[`compiler/src/Example.antt`](compiler/src/Example.antt) proves the "if" for `IO.print("hi")`, whatever Linux replies. So for that program, the theorem has no premise left about what the program does.

`executable_observes` covers programs that can keep making requests. For each finite machine run, the source must be able to exit or produce a longer observation window. Every visible prefix must agree, and so must any exit. This does not prove progress or cover arbitrary silent divergence. [`Stream.antt`](compiler/src/Stream.antt) proves the premise and compiler acceptance for an infinite loop that writes `A` after every reply. This is a core example. Bend 2.0.40 omits `@unsafe` recursion from its export.

[`Numeric.safe`](kernel/Operators.lean) proves that live operator arguments in Bend's checked core have the expected representations. It uses Bend's own preservation theorem, checks the numeric definitions and signatures, and proves the exact shape of `Nat` and all 32 bits of `U32`. The build checks the export with that kernel before it selects definitions.

AnTT checks every variable in the executable’s source book, including erased arguments and rewrite motives. [Parallel reduction](compiler/src/Parallel.antt) is confluent. [Each evaluation](compiler/src/Reduces.antt) reduces in this relation. On that book, `Certificate.source_unique` proves that two evaluations from the same term cannot return different trees of labels and ordinary pairs. These include natural numbers, words, Linux replies and exit terms. This does not establish subject reduction.

The image claims `correct`, `observes` and `budgeted` accept [source runs](compiler/src/Source.antt) without operand checks. [Preservation](compiler/src/Preservation.antt) and [canonical forms](compiler/src/Classify.antt) imply the checks for every evaluated call. The proof uses the actual [numeric and IO layouts](compiler/src/Layouts.antt). Each build checks the entry type, each declaration in the exported type table and every optimized operator signature. The [type checker](compiler/src/TypeCheck.antt) constructs AnTT proofs. A failed check stops the build. Extra definitions for types may extend the book without changing any existing lookup. The [poll example](compiler/src/PollBudget.antt) supplies the table and proves the result for every legal reply.

[`Evaluation.all_fit`](kernel/Evaluation.lean) extends this result to every step of a finite evaluation of a typed term in the checked book. Lean checks both directions between the kernel rules and a Lean version of the backend rules. The build checks the original export, then checks the linked book with the replacement libraries, Linux request adapters and generated entry point. It compares each reachable shared body with the one in AnTT.

The scheduler and both socket retry loops have no attempt limit. When other tasks are queued, each accept and UDP receive yields even if the socket was already readable. Each step passes Bend’s termination check. After the kernel checks the linked book, [the driver linker](kernel/Loops.lean) replaces three opaque effects with core loops. It rechecks types and closure, not termination of the loops. `Loops.linked` proves the resulting book is well typed. `Loops.iteration` proves the exact one-step reduction. `Loops.unchanged` proves that all other definitions stay the same.

[`Pool.run`](kernel/Pool.lean) proves that expanding shared strings maps each finite evaluation back to the original linked book. Each extra lookup strictly decreases the number of missing syntax nodes. `Pool.trace` proves that a finite execution of the projected program has the same requests, replies and exit status in the original linked book. The linker checks the shared book again before projection.

[`Projection.run`](kernel/Projection.lean) proves that selecting a closed set of definitions preserves evaluation in both directions when both lookup checks pass. `Projection.safe` extends operand safety to that selection. [`Encoding.decode_emit`](kernel/Encoding.lean) proves that the Lean decoder recovers every exported term from its text. The exporter rejects names that need string escapes. The proof does not cover AnTT’s parser. AnTT checks each selected lookup against the body emitted by Lean, including references to shared libraries. It also [checks the input before linking](compiler/src/Unlinked.antt). It retains the signatures of opaque declarations but omits their model bodies. Each image proves that an expression typed as a channel in this input cannot reduce to ordinary data.
[`Protocol.trace`](kernel/Protocol.lean) proves that the linked Linux adapters preserve finite request and reply sequences. `normalExit` proves that returning normally produces exit status zero. [`Primitives.lean`](kernel/Primitives.lean) follows the kernel through the first request and reply for sleep and random words. AnTT checks the linked [little-endian round trip](compiler/src/DecodeWord.antt), [clock conversion](compiler/src/ClockWord.antt) and [deadline calculation](compiler/src/Deadline.antt). For normalized timestamps, the deadline adds the requested milliseconds modulo the 64-bit seconds field. This does not guarantee that Linux accepts the resulting deadline. The [linked timeout calculation](compiler/src/TimeLeft.antt) returns zero at expiry. For a future deadline it returns the whole milliseconds left plus one, as in Bend’s event loop. The [alarm test](compiler/src/AlarmMatch.antt) matches exactly when both the channel ID and the nanosecond timestamp agree. These results assume normalized timestamps. Linux `poll` caps each wait at 2,147,483,647 ms. The comparison with Bend's scheduler assumes a valid monotonic clock and a nonzero deadline that fits in 64 bits.
A successful [deterministic budget check](compiler/src/Resources.antt) supplies a `Paid` certificate with `Startup.paid_pure`. The check follows the actual register program, including the copying collector. A program with IO needs a proof for every legal reply.

For a [budgeted executable](compiler/src/Startup.antt), every reachable overflow snapshot has an empty syscall trace. Rattle must explain it by a failed initial frame reservation or a refusal to map exactly eight bytes per capacity word. The latter must agree with the executable's refusal ledger. The proof uses Rattle's per-state simulation and needs no fairness assumption. [The poll example](compiler/src/PollBudget.antt) proves this for every certified image and every launch, including interrupted and failed polls. Other builds expose `Certificate.budgeted` for callers who supply the source execution and budget.

A non-tail call returning 37 needs four turns, two heap words and three stack words. A second check carries a live pair through collection and rejects a budget one word short in either space.

The theorems do not establish:

- **How much memory a program needs.** Without a budget proof, even a program that always stops for lack of memory could satisfy the general claim.
- **That both type systems accept the same programs.** [Lean](kernel/Responses.lean) and [AnTT](compiler/src/Source.antt) independently derive operand safety through any finite sequence of replies. Neither imports the other’s proof. The AnTT judgment checks runtime shape safety. It does not replace Bend’s checks for termination or affine use. A valid Bend program can still fail the AnTT checker.
- **That Linux answers.** The program only has to end if each call returns and signals interrupt it finitely many times.

The proof is in AnTT, the proof language of [Rattle](https://github.com/anthropics/rattle). This repo proves the step from BendTT, Bend's core language, to MIR, Rattle's intermediate language. Rattle proves the step from MIR to machine code.

## What is trusted

The theorem is only as good as these parts, which are not proved:

- Bend's front end, which writes the BendTT.
- Lean, serialization in `kernel/Export.lean`, and the approved replacement table in `kernel/Link.lean`. `Link.preserves` proves that each user definition outside the three IO protocol definitions is unchanged or has an approved opaque replacement with the same type. The linker compares the original IO definitions with the unmodified runtime export before replacing them. The channel checker proves source reconstruction and compatible adapter round trips. The remaining trust includes the association of channel handles with dynamic mailbox rows and the scheduling policy.
- The file read by `tools/image.py` must be the file you run. Each checked build proves that the backend computes every piece and that those pieces reconstruct the literal bytes read from disk. The general executable claims in `tools/Certificate.antt` still require source runs or observation windows. For lowered arithmetic, `Whole.original_exit` proves the original entry’s result. `Certificate.pure` transfers that result to the image. For these entries and Unit mains that sequence literal sleeps, prints, writes, `IO.exit`, `IO.die` and `IO.pure(Unit, Unit{})`, the build checks `Certificate.established` against an [event and status specification](compiler/src/Semantics.antt). It needs no source-run premise. A direct bind followed by `IO.exit` can use a [live timestamp](compiler/src/LiveExit.antt) from `IO.now()` or a [random word](compiler/src/RandomExit.antt) from `IO.try(U32, IO.random_u32())`. The checker proves the exit for every allowed reply. It checks the actual `IO.try` and `IO.pass` bodies. An entropy error or short read runs the diagnostic instead of the exit expression. It handles `U32.from_nat` and [word expressions](compiler/src/WordExpr.antt) built from literals, addition, subtraction, multiplication, division, remainder, AND, OR and XOR. For a recognized Unit main that allocates a fresh channel and immediately blocks receiving on it, the [deadlock certificate](compiler/src/Deadlock.antt) proves the diagnostic and exit 1, including the fallback on write failure. For recognized Unit task trees, a [single FIFO queue](compiler/src/Drain.antt) specifies the order of spawns, returns, literal exits, diagnostics and [standard writes](compiler/src/SendJob.antt). It models `IO.print`, `IO.write` and `IO.print_err` on literal text. Each write consumes a turn. The [sleep proof](compiler/src/Solo.antt) covers a task that runs alone when it starts `IO.sleep`. The checker follows both success and failure paths to exclude competitors at every sleep. The clock read and absolute wait each consume a turn. Other schedules retain the general execution certificate. The reply resumes at the front if the task has turns left. Otherwise it goes to the tail. A failed write schedules one stderr report, then exits 1, even if the report fails. A fork puts the child at the tail. The parent keeps its remaining turns or goes behind the child after its 64th turn. A terminal action stops the whole process. A diagnostic or invalid status after a write can itself require a scheduled write before termination. If all tasks return, the process exits 0. [The task checker](compiler/src/Spawn.antt) verifies these actions against the linked book. Its search bound does not limit the executable. The two directions relate the event specification to the checked source runs. They do not promise that Linux realizes every allowed trace. The resource and platform conditions still apply.
- `compiler/src/Bend.antt`, a copy by hand of Bend's evaluation rules.
- `compiler/src/Behaves.antt`, which says what each request asks of Linux and what the program gets back.
- [AnTT proves UTF-8 encoding](compiler/src/Utf8Text.antt) against the linked definitions, including the U32 operations, replacement of invalid scalars and the final LF. The separate [Lean reduction](kernel/TextEncoding.lean) still assumes `NumericCorrect`.
- [Output traces](compiler/src/WriteTrace.antt) cover `IO.print`, `IO.write` and `IO.print_err`. The continuation runs after success. If a standard write or `IO.die` diagnostic fails, the driver attempts one [short-write message](compiler/src/ShortWrite.antt) on stderr and exits 1, even if that attempt fails. [Diagnostics](compiler/src/Diagnostic.antt) cover `IO.die`, including invalid exit codes. These proofs concern Linux writes, not native buffering, SIGPIPE delivery or scheduling.
- Equivalence of the replacement effects in `bend/effects.bend` to Bend's native runtime. The protocol proof does not cover the native event loop, libc buffering, error messages or scheduling. The arithmetic fragment interpreter has no general equivalence proof against the kernel.
- AnTT, and Rattle's model of x86-64 and Linux.

## Limits

- `IO` has printing, `die` and `exit`, clocks, arguments, the environment, files, `IO.sleep` and `IO.random_u32`. Sleep uses an absolute monotonic deadline, so a signal does not restart the delay. The [clock proof](compiler/src/Clocks.antt) covers `IO.now` and the linked monotonic and wall timestamp adapters, including empty error replies. The [sleep proof](compiler/src/Sleep.antt) covers both requests and every permitted reply in a direct Unit sequence. The [random-word proof](compiler/src/Entropy.antt) covers every permitted Linux `getrandom` reply. It decodes four bytes in little-endian order, reports `EIO` for a short read and preserves syscall errors with the [linked error text](compiler/src/Errno.antt). It makes no claim about randomness quality. `IO.spawn` queues a child. Normal return finishes one task. `IO.exit` and `IO.die` stop the process. `Protocol.spawn` proves how the kernel suspends the child and parent. [`Tasks.dequeue`](kernel/Tasks.lean) proves FIFO selection. `Tasks.quantum` proves that a task goes to the back when its slice ends. `Tasks.reply_preserved` proves that resumption passes the original reply to the suspended computation.
- Channels support `new`, `send`, `recv`, `try_send`, `try_recv` and `close`, including zero-capacity rendezvous. `IO.fork`, `IO.join` and `IO.within` use these channels. Equal deadlines expire in queue order. [Timer cancellation](compiler/src/TimerQueue.antt) runs the linked recursive scan and removes the first matching timer in FIFO order. Untimed cancellation leaves the queue unchanged. [Expiry](compiler/src/Expiry.antt) selects the first parked waiter with the requested timestamp. [The row proofs](compiler/src/ExpireRow.antt) cover the queue update and dispatch to a closed callback. A sender gets its payload back. A receiver gets `None`. [A due alarm](compiler/src/AlarmRow.antt) changes only the indexed row and selects the next task. An [out-of-range index](compiler/src/UpdateRow.antt) reports `invalid channel` and exits 1. [An empty ready queue](compiler/src/Idle.antt) produces exit 0 when the wait count is zero. Otherwise the driver reports deadlock and exits 1. [The driver](compiler/src/Drain.antt) drains both halves of the queue when each task only [spawns](compiler/src/Fork.antt) a finite tree of tasks and returns. The proof counts every fork and completion. It covers both quantum expiration and immediate parent resumption. For a scheduled entry with this tree, the process exits 0 after the last task returns. This does not establish scheduler fairness.

[Untimed send, receive and close](compiler/src/Mail.antt) apply a row transition at the channel index. They preserve the other rows and use the quantum returned by the transition. [Buffer operations](compiler/src/Buffer.antt) preserve FIFO order when the free count fits the capacity. [Direct handoff](compiler/src/Handoff.antt) wakes the first blocked peer. A full buffer returns its oldest item before it takes the waiting sender’s item. [Blocking](compiler/src/WaitQueue.antt) appends a waiter. [Immediate failure](compiler/src/Immediate.antt) does not. [Closing](compiler/src/Close.antt) wakes the waiters and keeps buffered items for [later reads](compiler/src/Answer.antt). [Channel capacity](compiler/src/Capacity.antt) equals free slots plus stored items while the channel is open. Pending senders require a full buffer. [Mailbox turns](compiler/src/Mailboxes.antt) preserve each capacity and the sum of all waiter counts through allocation, untimed send, receive and close. [Expiry](compiler/src/Expired.antt) preserves the same counts, including when an alarm has no matching waiter. [Timed operations](compiler/src/Select.antt) preserve the same invariant. Zero milliseconds needs no clock read. For a positive timeout the driver requests [monotonic time](compiler/src/Monotonic.antt). The trace proof covers every permitted reply, including interruptions and errors. On error the linked code reads an empty byte list as zero time. The proof does not assume that native Bend does the same. These proofs start with a valid table. [Timer ownership](compiler/src/Ownership.antt) requires one timer per finite waiter, counted by channel and deadline. The empty table satisfies it. The linked allocation, send, receive and close proofs return the actual queue changes. `Ownership.turn` preserves the [counts](compiler/src/Ledger.antt) through those mailbox operations, and `Ownership.timed` supplies the invariant to the continuation for every permitted clock reply. `Ownership.create` covers allocation. For a due timer, `fire_selected` locates the channel and proves that the linked alarm handler preserves ownership. It returns the actual task queues and resets the slice to 63. The [scheduler proofs](compiler/src/Schedule.antt) also cover initialization, queue reversal, completion and fork. A [Linux request turn](compiler/src/RequestTurn.antt) preserves ownership and queues the actual reply for the original callback. It covers every supported job for a lone task. With competing tasks it proves the [yield rule](compiler/src/Dispatch.antt) for accept and UDP receive, and checks [shared polling](compiler/src/PollTurn.antt). The driver polls without blocking. A ready result or error resumes the task. A zero result without an error parks the original reply with a one-millisecond deadline. The idle scan can skip sleep if another task is runnable. [Shared sleep](compiler/src/SleepTurn.antt) checks the clock before parking. It covers repeated checks, optional idle sleep and a parked sleeper that becomes the last task. The [queue history proof](compiler/src/Reachable.antt) derives ownership from the initial task for the modeled queue and mailbox changes. If both queues are empty, every remaining waiter is untimed. The driver counts exactly those waiters to decide between normal exit and deadlock. [Scheduler prefixes](compiler/src/Prefix.antt) compose completion, fork, allocation, mailbox and rotation steps from entry or a resumed state. [Visible turns](compiler/src/Events.antt) carry these histories across ordinary Linux requests and timed mailbox clock reads. The continuation must cover every permitted reply. Exit and diagnostic turns need no continuation. [Alarm turns](compiler/src/AlarmHistory.antt) retain the exact waiters and any callback released by expiry. [Parked turns](compiler/src/ParkHistory.antt) carry the queue history through shared sleeps, retries, lone sleepers and poll replies. A [selected task](compiler/src/RequestTurn.antt) can be a fresh computation or a deferred poll callback. The latter gets its original reply before the driver handles its next action. Both use the same proofs for completion, fork, exit, diagnostics, mailbox operations and Linux requests. The [slot proof](compiler/src/Slots.antt) reconstructs both queues from any such history. It handles an empty front queue by reversing the back queue. It then proves that the driver has no tasks left or selects a runnable task, an alarm, a parked sleeper or a deferred poll reply. The proof recovers the saved callback for sleepers and both the callback and the original reply for deferred polls. These results do not yet show that every driver execution follows the model or that native scheduling agrees.

Each channel can have its own payload predicate. Given valid incoming sends, the table proofs preserve it for buffered items and blocked senders. For a row assigned the sender’s tag, the [ordinary](compiler/src/MailAdapter.antt) and [timed](compiler/src/TimedAdapter.antt) send proofs derive acceptance from the linked packer. They preserve the requested channel ID. The [reply proof](compiler/src/PollAnswer.antt) follows the stored callback through nested decoders. A matching timed receive returns the payload. A timed-out send returns the original item in `Wait`; a send to a closed row returns it in `Ready{Fail{…}}`. The [allocation proof](compiler/src/Origins.antt) follows the numeric handle into its callback. Every modeled history preserves each row’s original capacity and payload predicate, including after alarm expiry. Each image also carries an [AnTT site certificate](compiler/src/Sites.antt). It checks the compiled send and receive arguments, union labels and selected field types. It proves that applying a checked send decoder to its encoded value returns the original value. The [handle proof](compiler/src/Handles.antt) covers local aliases, many-use arguments, capture under any number of binders and later allocations. Given a handle that refers to an allocation, it locates the row for send, receive, both timed operations and close. In a [source model with `Chan` hidden](compiler/src/Opaque.antt), the only returned values of channel type are allocated tokens. The [token proof](compiler/src/TokenWorld.antt) relates those tokens to evaluated numeric handles for typed expressions in a conservative extension of that model. [Allocation](compiler/src/AllocateToken.antt) extends the correspondence when given a matching checked adapter. [Transfer](compiler/src/Exchange.antt) proves that two checked sites referring to the same handle agree on payload type and return the original value. These results do not yet show that every linked program is such an extension or that every operation uses the assigned tag.

[Channel allocation](compiler/src/Allocation.antt) appends a row and returns its index to the closed callback when the count matches the list length. [Re-parking](compiler/src/Repark.antt) retains the channel ID and deadline. [The queue scan](compiler/src/IdleScan.antt) selects the earliest normalized deadline or skips sleep if a task is runnable. [The sleep callback](compiler/src/Parking.antt) restores the saved queue on every reply. [The alarm turn](compiler/src/IdleTurn.antt) starts at the recursive driver. It reads the clock and [checks the actual bytes](compiler/src/AlarmTurn.antt), including an empty error reply. It resumes the driver after expiry or re-parking, with timer ownership in both continuations.

[The specializer](kernel/Channels.lean) specializes generic helpers, including recursive helpers, when their leading erased arguments are closed. A recursive call can also permute its closed type arguments. The specializer inlines the changed call until it reaches the original specialization. It generates a tagged union and rechecks the book. Unresolved opaque calls fail the build. `Channels.wrapper` proves the reduction to the specialized body before channel operations are rewritten. `Channels.laterTransfer` proves that adding more payload types preserves the tag and the round trip. `Channels.transfer` proves that the matching decoder recovers the encoded payload. `Channels.mismatch` proves that a different tag selects `IO.die`. `Channels.specializationChecked` shows that a changed book passed both checks. `Channels.recovered` and `Channels.specializedCall` prove kernel reductions after replacing generated references and adapter applications with their source calls. `Channels.checkedField` checks the two generated payload definitions separately. It proves that each selected arm reduces to a field whose type converts to the operation’s payload type. `Channels.sharedTag` proves that two sites with the same index have convertible payload types. `Channels.checkedTransfer` proves that the actual encoder and decoder at any two send and receive sites with matching payload types recover the payload. The compatibility test uses the linked book’s bounded type conversion. These checks do not prove that every runtime handle selects the right row. Channel rows live until process exit.

For a channel program that reaches a terminal action before any Linux request, Lean predicts a return, exit, or failure from the scheduler. AnTT must independently reduce the actual linked program to the claimed result with no outstanding obligations. The proof covers status validation and all replies to diagnostics, including failed writes. If prediction exhausts its search, the general certificate still applies.
- IPv4 TCP supports `listen`, `accept`, `connect`, text and byte `send` and `recv`, and closing handles. Each receive reads at most 64 KiB.
- IPv4 UDP supports `bind`, `send_to`, `send_bytes_to`, `recv_from`, `recv_bytes_from` and close. A receive returns the sender's address and port, even for an empty datagram. It reads at most 65,507 bytes and discards any excess over the requested length. TCP and UDP use nonblocking sockets and `poll` for their ordinary and timed `try_*` methods. Timed calls share one monotonic deadline across retries. If a wait expires, the driver tries the operation once more. A zero timeout makes only the initial attempt. When more than one task is active, the driver checks sockets without blocking and requeues pending sleeps. When all tasks wait, the driver sleeps until the earliest timer or the next socket check. It checks parked sockets at one-millisecond intervals. File operations can still block the driver.
- The clock adapters recognize the hub identity of `bend-kit-time@0.3.0.6`. For local imports, `tools/compile_bend.py` checks the SHA-256 digests of the same package’s `time.bend`, `effs/time.c` and `effs/time.js` before authorizing either clock. Other custom C effects, parallelism and GPU code are not supported.
- `F32` supports `add`, `sub`, `mul`, `div`, `mod`, `sqrt`, `neg`, `abs`, `floor`, `ceil`, `trunc`, comparisons, raw bits and conversions to and from `U32` and `Nat`. The compiler uses integer operations in [`bend/f32.bend`](bend/f32.bend). The proof covers their compilation, not their equivalence to IEEE 754. Decimal text, powers and transcendental functions are not supported.
- The heap and the stack together have 4 GiB. The packed `Nat` path stops at 2^59 - 1. A pure U32 entry that reduces through checked calls to `U32.from_nat`, `U32.shln` or `U32.shrn` with a supported Nat expression uses [radix-65536 limbs](bend/bignat.bend) instead. These expressions can use natural literals, U32 inputs converted to Nat, successor, a saturating predecessor match, doubling, addition, subtraction, multiplication, division, remainder, minimum and maximum. A single-use local binding can hold a large Nat. The compiler also lowers `Nat.cmp` when a named function matches LT, EQ and GT in that order and returns U32 literals. Shifts take a concrete U32 and return zero for counts of 32 or more. The recognizer can follow named calls, concrete pattern matches, lambda applications and value bindings, including finite recursive expansions. It searches up to 2,000 nodes. This bounds the search, not the size of intermediate Nat values. [AnTT checks both evaluations](compiler/src/LimbProgram.antt) against the original call and the lowered program. A Unit main that calls `IO.exit` directly can also use these expressions. The [IO proof](compiler/src/LimbIO.antt) checks the same exit or refusal trace for both programs, including the diagnostic for a status above 255. Other uses, including general recursion and arithmetic on IO replies, still use packed values.
- Most programs are slower than with Bend's own compiler, and some are much slower.
- A large program can need more than 14 GB of memory to compile.

Data types, matches, recursion, closures, partial application, `Nat`, `U32`, strings and erased terms are supported.

## Set up

You need Docker, Python 3.11 or later, Bend 2.0.40 and Lean 4.37.1 on `PATH`. The build runs in an x86-64 container. This was tested on an Apple silicon Mac.

Run this once, from the root of the repo. It downloads Rattle's tools and source, and takes a few minutes.

```bash
mkdir -p .toolchain build && \
tools/check-kernel.sh && \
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

AnTT normally stops at 90% of the container's memory. If a large program exceeds that limit and you have enough RAM or swap, set `ANTT_PROCESS_MEMORY` to a size such as `20GiB` for serial code generation and certificate checks.

If the release checker runs out of stack during code generation, build the pinned AnTT sources with a 3 GiB thread stack. This changes the stack reservation only. The build still checks the computed pieces and executable bytes.

```sh
docker buildx build --platform linux/amd64 -f tools/antt.Dockerfile --output type=local,dest=.toolchain/large-stack build/rattle/antt
```

Set `ANTT_LARGE_STACK=1` when you run the compiler to select this checker.

## Check the proof
Run both proof checkers from source:

```bash
tools/check-kernel.sh && \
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
