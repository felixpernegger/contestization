#!/usr/bin/env bash
# End-to-end test of scripts/judge.py on the 9a ladder, with real `lake comparator` runs.
#
#   test/e2e.sh [WORKDIR]
#
# Copies this checkout to WORKDIR/contest (default: a fresh temporary directory), plays
# submissions through the same steps a contestant takes (`scripts/challenge.py init`, fill in
# Solution.lean, commit, add the record file) and checks each verdict:
#
#   R001  9a ≥ 2, honest proof                         -> accepted
#   R002  9a ≥ 3, proof uses an axiom                  -> rejected
#   R002  9a ≥ 3, Solution proves 9a ≥ 2 instead       -> rejected (statement mismatch)
#   R002  9a ≥ 3, Solution redefines `Lower` as `True` -> rejected (definition mismatch)
#   R002  9a ≥ 2, does not beat R001                   -> rejected (before any Lean runs)
#   R002  9a ≥ 3, honest proof                         -> accepted
#
# Needs bubblewrap and about 20 GB of free disk (two copies of the built Mathlib).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
root=${1:-$(mktemp -d)}
mkdir -p "$root"
root=$(cd "$root" && pwd)
contest=$root/contest
echo "e2e: working in $root"

git_commit() { git -C "$1" add -A && git -C "$1" -c user.name=e2e -c user.email=e2e@invalid \
  commit -q -m "$2" && git -C "$1" rev-parse HEAD; }

# The contest repository, with the built dependencies of this checkout.
rm -rf "$contest"
mkdir -p "$contest/.lake"
(cd "$here" && git ls-files --cached --others --exclude-standard -z | xargs -0 cp --parents -t "$contest")
cp -a --reflink=auto "$here/.lake/packages" "$contest/.lake/packages"
git -C "$contest" init -q -b main
git_commit "$contest" "contest at test start" >/dev/null

# The 9a sanity lemmas, pasted into solutions so that they are self-contained.
sanity=$(sed -n '/^@\[expose\] public section$/,$p' "$here/Contestization/Sanity/ShannonC7.lean" | tail -n +2)

# make_submission <dir> <bound> <proof> [<python edit of the solution text `s`>]
# Scaffolds a proof repository, pastes the sanity lemmas before `namespace Submission`, replaces
# the `sorry` by <proof>, applies the optional edit, commits, and prints the commit hash.
make_submission() {
  local dir=$root/$1
  rm -rf "$dir"
  python3 "$contest/scripts/challenge.py" init "$dir" 9a-lower "$2" --name E2EProof >/dev/null
  SANITY="$sanity" PROOF="$3" EDIT="${4:-}" python3 - "$dir/Solution.lean" <<'EOF'
import os, sys
p = sys.argv[1]
s = open(p).read()
head, tail = s.split("\nnamespace Submission\n")
s = head + "\n" + os.environ["SANITY"] + "\n\nnamespace Submission\n" + \
    tail.replace("  sorry\n", "  " + os.environ["PROOF"] + "\n")
exec(os.environ["EDIT"])
open(p, "w").write(s)
EOF
  git -C "$dir" init -q -b main
  git_commit "$dir" "proof"
}

submit() {  # submit <NNN> <bound> <proof dir> <proof> [<edit>]
  local srev
  srev=$(make_submission "$3" "$2" "$4" "${5:-}")
  mkdir -p "$contest/records/9a-lower"
  cat > "$contest/records/9a-lower/R$1.toml" <<EOF
author = "e2e test"
repo = "$root/$3"
rev = "$srev"
module = "Solution"
bound = "$2"
description = "test record"
EOF
  git_commit "$contest" "R$1" >/dev/null
}

judge() {  # judge <NNN> <expected verdict> <label>
  local got log=$root/judge-R$1-$3.log
  got=$(cd "$contest" && python3 scripts/judge.py "records/9a-lower/R$1.toml" \
          --work "$root/judge-work" --allow-local-repos 2>"$log" \
        | python3 -c 'import json,sys; print(json.load(sys.stdin)["verdict"])') || true
  if [[ $got == "$2" ]]; then echo "ok    R$1 ($3): $got"; else
    echo "FAIL  R$1 ($3): wanted $2, got $got (log: $log)"; status=1; fi
}

undo_last_submission() { git -C "$contest" reset -q --hard HEAD~1; }

status=0
PROOF2='exact le_trans (by norm_num) lower_three'

submit 001 2 sub001 "$PROOF2" 's = s.replace("namespace Submission\n", "namespace Submission\n\nopen Contestization.ShannonC7\n")'
judge 001 accepted honest

submit 002 3 sub002-axiom 'exact cheat.elim' 's = s.replace("namespace Submission\n", "axiom cheat : False\n\nnamespace Submission\n")'
judge 002 rejected axiom
undo_last_submission

submit 002 3 sub002-mismatch "$PROOF2" 's = s.replace("Lower (3 : ℚ)", "Lower (2 : ℚ)").replace("namespace Submission\n", "namespace Submission\n\nopen Contestization.ShannonC7\n")'
judge 002 rejected mismatch
undo_last_submission

submit 002 3 sub002-redefine 'exact True.intro' 's = s.replace(os.environ["SANITY"], "").replace("def Lower (q : ℚ) : Prop := (q : ℝ) ≤ capacity", "def Lower (q : ℚ) : Prop := True")'
judge 002 rejected redefine
undo_last_submission

submit 002 2 sub002-noimprove "$PROOF2" 's = s.replace("namespace Submission\n", "namespace Submission\n\nopen Contestization.ShannonC7\n")'
judge 002 rejected no-improvement
undo_last_submission

submit 002 3 sub002 'exact Contestization.ShannonC7.lower_three'
judge 002 accepted honest

exit $status
