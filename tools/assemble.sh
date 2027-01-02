#!/bin/bash
# assemble.sh MODULE OUTPUT [mir]: compiles the `Source` that MODULE, an AnTT file, calls `value`.
# With `mir`, it writes the numbers of MODULE's `mir` instead.
# AnTT computes the program and the machine code, and checks the proof of both. Runs in the container.
set -euo pipefail

root=/work/build/rattle/rattle
export ANTT=/work/.toolchain/rattle-x86_64-linux/antt JOBS=${JOBS:-$(nproc)}
if [[ ${ANTT_LARGE_STACK:-0} == 1 ]]; then ANTT=/work/.toolchain/large-stack/antt; fi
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
  "$ANTT" nf --whole "${limits[@]}" src/Whole.antt mir > "$output"
else
  : > statics
  # Rattle overrides room for parallel batches and inherits it for the final serial pass.
  export room=${ANTT_PROCESS_MEMORY:-}
  # Print 64 words per numeral to keep large pieces off AnTT's printer stack.
  mkdir bootstrap
  cp "$root"/bootstrap/{modules.sh,Compiled.antt,imports} bootstrap/
  echo 'from BendMir.Mir use packed_words' >> bootstrap/imports
  sed '/echo "piece Whole Statics Layout \$1" | evaluate/c\
  echo "elim (piece Whole Statics Layout $1) [ none ↦ none | some words ↦ some (packed_words words) ]" | evaluate "Packed$1" "Option (List ℕ)" Whole Statics Layout\
  python3 /work/tools/image.py --unpack "$1"' "$root/bootstrap/assemble.sh" > bootstrap/assemble.sh
  bash bootstrap/assemble.sh "$work/program"
  if [ -s stubs ]; then
    echo "cannot verify a build with missing function bodies" >&2
    exit 1
  fi
  # Survey's constructors are opaque. Check the pieces again against concrete hints.
  limits=(--step-limit 400000000000 --memory-limit 256GiB)
  if [[ -n "$room" ]]; then limits+=(--process-memory "$room"); fi
  export imports=$root/bootstrap/imports
  source "$root/bootstrap/modules.sh"
  "$ANTT" nf --whole "${limits[@]}" src/Layout.antt value | define CheckedLayout Hints
  python3 /work/tools/image.py
  cp /work/tools/{Reduction,Certificate}.antt src/
  printf 'pub mod %s\n' Reduction Image Certificate >> src/Lib.antt
  if grep -q '^abbrev pub proven_runs :' src/Whole.antt; then
    cat >> src/Certificate.antt <<'ANTT'

pub selected : (input : Inputs) → are_possible input ≡ true → Start user typed input types × Coverage user typed input
selected input p = scheduler input (BendMir.Replay.finite (Build.Whole.proven_runs input p))

pub established : MeetsClaim usual_config (link x86_64 limits linux_calls [ crate_of main ]) 0
    (BendMir.Semantics.specification Build.Whole.model) (file_of image)
established = BendMir.Semantics.executable book typed Build.Whole.model Build.Whole.implements
    (correct Build.Whole.proven_runs)
ANTT
    if grep -q '^pub nonparking :' src/Whole.antt; then
      cat >> src/Certificate.antt <<'ANTT'

pub quantum : MeetsClaim usual_config (link x86_64 limits linux_calls [ crate_of main ]) 0
    (BendMir.Semantics.specification (BendMir.ScheduledOutput.observed Build.Whole.tasks
      (BendMir.ScheduledOutput.total Build.Whole.tasks Build.Whole.nonparking))) (file_of image)
quantum = BendMir.ScheduledOutput.executable Build.Whole.tasks Build.Whole.nonparking established
ANTT
    elif grep -q '^abbrev pub silent_turns :' src/Whole.antt; then
      cat >> src/Certificate.antt <<'ANTT'

pub event_free : MeetsClaim usual_config (link x86_64 limits linux_calls [ crate_of main ]) 0
    (BendMir.Semantics.specification (λ _. BendMir.Semantics.finish Build.Whole.silent_status)) (file_of image)
event_free = BendMir.Spawn.event_free Build.Whole.silent_turns Build.Whole.silent_status established
ANTT
    elif grep -q '^abbrev pub stream :' src/Whole.antt; then
      cat >> src/Certificate.antt <<'ANTT'

pub buffered : MeetsClaim usual_config (link x86_64 limits linux_calls [ crate_of main ]) 0
    (BendMir.Semantics.specification (BendMir.Buffered.observed Build.Whole.model Build.Whole.stream)) (file_of image)
buffered = BendMir.Buffered.executable Build.Whole.model Build.Whole.stream established
ANTT
    fi
  fi
  if grep -q 'get book "io.allocate"' src/Whole.antt; then
    cp /work/tools/Mail.antt src/
    echo 'pub mod Mail' >> src/Lib.antt
    found=$("$ANTT" nf --whole "${limits[@]}" src/Mail.antt found)
    found=${found#Build.Mail.}
    if [[ $found =~ ^complete\ ([0-9]+)\ ([0-9]+)\ ([0-9]+)$ ]]; then
      printf '\nabbrev pub mail_count : ℕ\nmail_count = %s\nabbrev pub mail_status : ℕ\nmail_status = %s\n' \
        "${BASH_REMATCH[2]}" "${BASH_REMATCH[3]}" >> src/Certificate.antt
      verdict="source ${BASH_REMATCH[1]}"
    else
      verdict=$found
    fi
    if [[ $verdict =~ ^(source|token)\ ([0-9]+)$ ]]; then
        printf '\nabbrev pub first_row : ℕ\nfirst_row = %s\n' "${BASH_REMATCH[2]}" >> src/Certificate.antt
        cat >> src/Certificate.antt <<'ANTT'

pub library_eq : typed.full ≡ with_base (user ++ extra)
unfolding typed
library_eq = let c = closed (with_base (user ++ extra)) refl in
  let rows = extract (evidence (with_base (user ++ extra)) types c 400000000) refl in
  BendMir.Source.runtime_book user extra types c refl refl rows.0 rows.1

pub first_site : (p : BendMir.FirstMail.First user (with_base (user ++ extra)) input_book input_types) ×
    (BendMir.FirstMail.row user (with_base (user ++ extra)) input_book input_types p ≡ first_row)
first_site = BendMir.FirstMail.certify user (with_base (user ++ extra)) input_book input_types Build.Mail.prefix first_row refl

abbrev pub FirstOperation : Type 0
FirstOperation = (out : BendMir.FirstMail.Outcome user (with_base (user ++ extra)) input_book input_types typed library_eq first_site.0) ×
    (out.1 ≡ first_row)

pub first_operation : (input : Inputs) → BendMir.Replay.Execution user input → FirstOperation
first_operation input run = let full = with_base (user ++ extra) in
  let out = BendMir.FirstMail.authorize user full input_book input_types typed library_eq authorized_mail first_site.0 input run in
  (out,subst (λ i. out.1 ≡ i) first_site.1 (BendMir.FirstMail.selected_row user full input_book input_types typed library_eq first_site.0 out))
ANTT
        if [[ $verdict == source\ * ]]; then
          cat >> src/Certificate.antt <<'ANTT'

pub original_site : BendMir.OriginalMail.Evidence user (with_base (user ++ extra)) input_book input_types first_site.0
unfolding first_site
original_site = BendMir.OriginalMail.source_site user (with_base (user ++ extra)) input_book input_types
  (closed input_book refl) source_closed 2000 Build.Mail.prefix first_row refl refl

pub source_handle : (r : FirstOperation) → BendMir.Parallel.Pars input_book original_site.1
    (BendMir.OriginalMail.slot user (with_base (user ++ extra)) input_book input_types first_site.0 r.0.1)
source_handle r = BendMir.OriginalMail.linked user (with_base (user ++ extra)) input_book input_types typed library_eq first_site.0 original_site r.0
ANTT
        fi
        if [[ $found == complete\ * ]]; then
          cat >> src/Certificate.antt <<'ANTT'

pub mail_run : BendMir.Correspond.Run user (with_base (user ++ extra)) input_book input_types first_site.0 mail_count mail_status
unfolding first_site
mail_run = let full = with_base (user ++ extra) in
  BendMir.Correspond.verified user full input_book input_types (closed full refl) (closed input_book refl) source_closed
    2000 256 Build.Mail.prefix first_row mail_count mail_status refl refl

abbrev pub mail_model : Inputs → BendMir.Semantics.Trace
mail_model _ = BendMir.Semantics.finish mail_status

pub mail_implements : (input : Inputs) → BendMir.Semantics.Implements input book (ref "io.start") (mail_model input)
mail_implements input = BendMir.Semantics.end _ mail_status (omega only mail_run.2) mail_run.4

pub mail_image : MeetsClaim usual_config (link x86_64 limits linux_calls [ crate_of main ]) 0
    (BendMir.Semantics.specification mail_model) (file_of image)
mail_image = BendMir.Semantics.executable book typed mail_model mail_implements
    (correct (λ input _. BendMir.Semantics.source input book (mail_implements input)))
ANTT
        fi
        if grep -q '^abbrev pub proven_runs :' src/Whole.antt; then
          cat >> src/Certificate.antt <<'ANTT'

pub first_selected : (input : Inputs) → are_possible input ≡ true → FirstOperation
first_selected input possible = first_operation input (BendMir.Replay.finite (Build.Whole.proven_runs input possible))
ANTT
        fi
    elif [[ $found != absent ]]; then
      echo "unexpected first mailbox verdict: $found" >&2
      exit 1
    fi
    echo "mailbox proof: $found" >&2
  fi
  "$ANTT" check "${limits[@]}" src/Certificate.antt
  mv program "$output"
fi
