#!/usr/bin/env bash
# LeanAID static checks. Fails (exit 1) if:
#   * `sorry` appears in any Lean source;
#   * the core (LeanAID/Core) or the corrected version (LeanAID/Fixed) uses `partial`,
#     `unsafe`, `@[extern]`, `implemented_by`, `native_decide`, `Float`, or imports Mathlib;
#   * any module outside LeanAID/Conformance uses `native_decide` or `decide +native`;
#   * any Lean source declares a new `axiom`;
#   * the binary shell or core imports Mathlib;
#   * a headline theorem, or any theorem in LeanAID/Proofs, LeanAID/Fixed or LeanAID/Time,
#     depends on an axiom other than propext, Classical.choice, Quot.sound;
#   * a reproduction of F-04, F-11 or F-12 against vendor/oref0 does not give PRESENT;
#   * a targeted differential case (scripts/difftest/targeted.jsonl, iob-targeted.jsonl)
#     differs between oref0 and the built aid-lean;
#   * (if scripts/fixes/apply.sh has run) `aid-lean --fixed` differs from the patched oref0 on
#     the targeted cases or the finding inputs, or from oref0 without a trigger;
#   * (if vendor/oref0/examples exists) scripts/safe-test.sh or scripts/current-time-test.sh fails.
# The checks against oref0 need vendor/oref0 (README, "Compare with oref0"). Without it they are
# skipped, and the last line names each skipped check, so that "OK" is not read as "all ran".
# It prints `#print axioms` for every theorem listed in scripts/headline.txt.
set -u
cd "$(dirname "$0")/.."
fail=0
# the checks that could not run, for the last line
skipped=""
nskipped=0
# the paths among $@ that do not exist, for the skip messages (issue #16)
missing() { local m=""; for p in "$@"; do [ -e "$p" ] || m="${m:+$m and }$p"; done; echo "$m"; }
skip() { nskipped=$((nskipped+1)); if [ -z "$skipped" ]; then skipped="$1"; else skipped="$skipped; $1"; fi; }

lean_files=$(find LeanAID App -name '*.lean' | sort)
core_files=$(find LeanAID/Core -name '*.lean' | sort)
# LeanAID/Fixed (the corrected version, docs/FIXED.md) follows the same rules as the core.
fixed_files=$(find LeanAID/Fixed -name '*.lean' 2>/dev/null | sort)
nonconf_files=$(find LeanAID App -name '*.lean' -not -path 'LeanAID/Conformance/*' | sort)

# Strip line comments and block comments before searching, so that the
# documentation may mention the forbidden words.
strip() { perl -0pe 's{/-.*?-/}{}gs; s{--[^\n]*}{}g' "$1"; }

check() { # $1 = description, $2 = regex, rest = files
  local desc="$1" re="$2"; shift 2
  local f hits
  for f in "$@"; do
    hits=$(strip "$f" | grep -nE "$re" || true)
    if [ -n "$hits" ]; then
      echo "FORBIDDEN ($desc) in $f:"; echo "$hits" | sed 's/^/    /'
      fail=1
    fi
  done
}

check "sorry"            '\bsorry\b'                 $lean_files
check "axiom"            '^\s*(private\s+|protected\s+)?axiom\b' $lean_files
check "native_decide"    '\bnative_decide\b'         $nonconf_files
check "decide +native"   '\bdecide\s*\+\s*native\b|\bnative\s*:=\s*true\b' $nonconf_files
check "partial"          '\bpartial\b'               $core_files $fixed_files
check "unsafe"           '\bunsafe\b'                $core_files $fixed_files
check "extern"           '@\[\s*extern'              $core_files $fixed_files
check "implemented_by"   '\bimplemented_by\b'        $core_files $fixed_files
check "Float"            '\bFloat(32)?\b'            $core_files $fixed_files
check "Mathlib import"   '^\s*import\s+Mathlib'      $core_files $fixed_files $(find App -name '*.lean')

if [ $fail -ne 0 ]; then
  echo "check.sh: forbidden constructs found"; exit 1
fi
echo "check.sh: no forbidden constructs in $(echo "$lean_files" | wc -l | tr -d ' ') Lean files"

# Axioms of headline theorems
if [ -s scripts/headline.txt ]; then
  # mktemp -d with an explicit XXXXXX template works with both GNU (Linux) and BSD (macOS)
  # mktemp; stop if it fails instead of writing a file into the checkout.
  tmpdir=$(mktemp -d "${TMPDIR:-/tmp}/leanaid-axioms.XXXXXX") || { echo "check.sh: mktemp failed"; exit 1; }
  tmp="$tmpdir/axioms.lean"
  {
    echo "import LeanAID"
    grep -vE '^\s*(#|$)' scripts/headline.txt | while read -r thm; do echo "#print axioms $thm"; done
  } > "$tmp"
  out=$(lake env lean "$tmp" 2>&1); rc=$?
  rm -rf "$tmpdir"
  echo "$out"
  if [ $rc -ne 0 ]; then echo "check.sh: could not print axioms"; exit 1; fi
  bad=$(echo "$out" | grep -oE "\[[^]]*\]" | tr -d '[]' | tr ',' '\n' | sed 's/^ *//' \
        | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' | grep -v '^$' || true)
  if [ -n "$bad" ]; then
    echo "check.sh: headline theorems depend on unexpected axioms: $bad"; exit 1
  fi
  n=$(grep -cvE '^\s*(#|$)' scripts/headline.txt)
  echo "check.sh: $n headline theorems use only propext, Classical.choice, Quot.sound"
fi
# Axioms of every theorem in the proof modules (LeanAID/Proofs, LeanAID/Fixed, LeanAID/Time),
# lemmas and generated equation lemmas included. LeanAID/Conformance is left out: its checks
# use native_decide on purpose (docs/DESIGN.md).
tmpdir=$(mktemp -d "${TMPDIR:-/tmp}/leanaid-axioms.XXXXXX") || { echo "check.sh: mktemp failed"; exit 1; }
cat > "$tmpdir/all.lean" <<'LEAN'
import LeanAID
import Lean
open Lean in
run_meta do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (c, info) in env.constants.toList do
    let .thmInfo _ := info | continue
    if c.isInternal then continue
    let some idx := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`LeanAID.Proofs).isPrefixOf m || (`LeanAID.Fixed).isPrefixOf m ||
      (`LeanAID.Time).isPrefixOf m do continue
    n := n + 1
    let extra := (← collectAxioms c).filter (fun a => !ok.contains a)
    unless extra.isEmpty do bad := bad.push (c, extra)
  unless bad.isEmpty do
    throwError m!"theorems with other axioms: {bad.toList.take 20}"
  logInfo m!"check.sh: all {n} theorems in LeanAID/Proofs, LeanAID/Fixed and LeanAID/Time use only propext, Classical.choice, Quot.sound"
LEAN
out=$(lake env lean "$tmpdir/all.lean" 2>&1); rc=$?
rm -rf "$tmpdir"
echo "$out"
if [ $rc -ne 0 ]; then echo "check.sh: axiom audit of all proof modules failed"; exit 1; fi
# Reproductions of F-04, F-11, F-12 against the pinned oref0 (no network, < 1 s).
if [ -d vendor/oref0/lib ]; then
  out=$(node scripts/findings/run.js vendor/oref0/lib); rc=$?
  echo "$out"
  if [ $rc -ne 0 ] || ! echo "$out" | grep -q '^summary: {"f04":"PRESENT","f11":"PRESENT","f12":"PRESENT"}$'; then
    echo "check.sh: finding reproductions did not all give PRESENT against vendor/oref0"; exit 1
  fi
else
  echo "check.sh: $(missing vendor/oref0/lib) missing, finding reproductions skipped"
  skip "finding reproductions (F-04, F-11, F-12)"
fi
# Targeted differential cases: oref0 against aid-lean on the hand-made inputs that reach the
# branches the random difftests miss (docs/COVERAGE.md). No network, about 1 s.
if [ -d vendor/oref0/lib ] && [ -x .lake/build/bin/aid-lean ]; then
  for t in "scripts/difftest/targeted.js" "scripts/difftest/iob.js --file scripts/difftest/iob-targeted.jsonl"; do
    out=$(TZ=UTC node $t 2>&1); rc=$?
    echo "$out" | tail -1
    if [ $rc -ne 0 ]; then
      echo "$out"; echo "check.sh: targeted cases differ between oref0 and aid-lean ($t)"; exit 1
    fi
  done
else
  echo "check.sh: $(missing vendor/oref0/lib .lake/build/bin/aid-lean) missing, targeted cases skipped"
  skip "targeted cases against oref0"
fi
# The corrected version (docs/FIXED.md): the targeted cases and the finding inputs through
# oref0, the patched copy of oref0 (scripts/fixes/apply.sh) and `aid-lean --fixed`. Runs only if
# the patched copy exists. About 2 s.
if [ -d scripts/fixes/out/oref0-fixed/lib ] && [ -x .lake/build/bin/aid-lean ]; then
  for f in scripts/difftest/targeted.jsonl scripts/fixes/findings.jsonl; do
    out=$(TZ=UTC node scripts/difftest/targeted.js "$f" --fixed 2>&1); rc=$?
    echo "$out" | tail -1
    if [ $rc -ne 0 ]; then
      echo "$out"; echo "check.sh: the corrected version fails on $f"; exit 1
    fi
  done
else
  echo "check.sh: $(missing scripts/fixes/out/oref0-fixed/lib .lake/build/bin/aid-lean) missing (bash scripts/fixes/apply.sh makes the patched oref0), --fixed cases skipped"
  skip "--fixed cases against the patched oref0"
fi
# What --safe refuses (docs/DESIGN.md), one case per check, including the date-range boundary
if [ -x .lake/build/bin/aid-lean ] && [ -d vendor/oref0/examples ]; then
  bash scripts/safe-test.sh || { echo "check.sh: --safe regression cases fail"; exit 1; }
else
  echo "check.sh: $(missing vendor/oref0/examples .lake/build/bin/aid-lean) missing, --safe regression cases skipped"
  skip "--safe regression cases (scripts/safe-test.sh)"
fi
# How --currentTime is read (App/Main.lean, `currentTimeOf`), compared with oref0 if installed
if [ -x .lake/build/bin/aid-lean ] && [ -d vendor/oref0/examples ]; then
  bash scripts/current-time-test.sh || { echo "check.sh: --currentTime regression cases fail"; exit 1; }
else
  echo "check.sh: $(missing vendor/oref0/examples .lake/build/bin/aid-lean) missing, --currentTime regression cases skipped"
  skip "--currentTime regression cases (scripts/current-time-test.sh)"
fi
if [ $nskipped -eq 0 ]; then
  echo "check.sh: OK"
else
  echo "check.sh: OK for the checks that ran; $nskipped skipped (see the lines above and README, \"Compare with oref0\"): $skipped"
fi
