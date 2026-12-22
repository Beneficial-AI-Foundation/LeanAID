#!/bin/bash
# Regression tests for `aid-lean determine-basal --safe` (docs/DESIGN.md, "What `--safe`
# rejects"). Starts from oref0's example input files and changes one thing per case.
# Expected: exit 0 for the unchanged example, exit 2 (refused) for each listed problem.
# RESEARCH ARTIFACT. NOT FOR DOSING INSULIN.
set -u
cd "$(dirname "$0")/.."
B=.lake/build/bin/aid-lean
EX=vendor/oref0/examples
dir=$(mktemp -d "${TMPDIR:-/tmp}/leanaid-safe.XXXXXX") || { echo "safe-test: mktemp failed"; exit 1; }
trap 'rm -rf "$dir"' EXIT
cp "$EX"/{iob,temp_basal,glucose,profile,meal,autosens}.json "$dir"/

python3 - "$dir" <<'EOF'
import json, sys, os
d = sys.argv[1]
def load(n): return json.load(open(os.path.join(d, n)))
def save(n, v): json.dump(v, open(os.path.join(d, n), 'w'))
g = load('glucose.json'); p = load('profile.json'); m = load('meal.json')
def shifted(newest):
    k = newest - g[0]['date']
    return [{**{x: y for x, y in e.items() if x not in ('dateString', 'display_time')}, 'date': e['date'] + k} for e in g]
save('g_undated.json', [{x: y for x, y in e.items() if x not in ('date', 'dateString', 'display_time')} if i == 0 else e for i, e in enumerate(g)])
save('g_edge.json', shifted(8640000000000000))      # newest date at the end of JavaScript's range: valid
save('g_over.json', shifted(8640000000000001))      # 1 ms beyond: invalid in JavaScript
save('p_nomax.json', {x: y for x, y in p.items() if x != 'max_basal'})
save('p_nodia.json', {x: y for x, y in p.items() if x != 'dia'})
save('p_null.json', {**p, 'maxSMBBasalMinutes': None})
save('m_nocarbtime.json', {**{x: y for x, y in m.items() if x != 'lastCarbTime'}, 'carbs': 20})
save('m_cobnocarbs.json', {**m, 'mealCOB': 20, 'carbs': 0})
save('g_noisy.json', [{**e, 'noise': 2} for e in g])
save('p_nomult.json', {x: y for x, y in p.items() if x != 'noisyCGMTargetMultiplier'})
save('p_mult.json', {**p, 'noisyCGMTargetMultiplier': 1.3})
open(os.path.join(d, 'm_broken.json'), 'w').write('{oops')
# LA-01: an out-of-range time in the newest reading's dateString (its other dates removed):
# JavaScript's Date.parse gives NaN, so the reading is undated
save('g_badtime.json', [{**{x: y for x, y in e.items() if x not in ('date', 'display_time')}, 'dateString': '2018-06-01T31:25:00Z'} if i == 0 else e for i, e in enumerate(g)])
# LA-02: null or a scalar where a record is expected
for n in ('null_temp', 'null_meal', 'null_autosens'): save(n + '.json', None)
save('scalar_profile.json', 3)
save('g_nullentry.json', [None] + g[1:])
# issue #11: a huge negative exponent used to panic aid-lean; the value rounds to 0, as in
# JSON.parse, and --safe then refuses the profile (sens 0 is outside the valid domain)
open(os.path.join(d, 'p_tinyexp.json'), 'w').write(json.dumps({**p, 'sens': 12345}).replace('12345', '4e-20000000000'))
# issue #19: a byte-order mark before the profile, which Node's require skips (oref0 reads the
# profile with require), and before the meal file, which JSON.parse refuses (oref0 reads the meal
# file with JSON.parse and carries on without it)
open(os.path.join(d, 'p_bom.json'), 'w', encoding='utf-8-sig').write(json.dumps(p))
open(os.path.join(d, 'm_bom.json'), 'w', encoding='utf-8-sig').write(json.dumps(m))
# issue #20: a key twice in the profile; JSON.parse keeps the last value
open(os.path.join(d, 'p_dup.json'), 'w').write(json.dumps(p)[:-1] + ', "current_basal": 0.5}')
# issue #21: glucose values beyond the largest double, which JSON.parse reads as Infinity
for n, v in (('g_big', '1e400'), ('g_hugeexp', '1e100000')):
    open(os.path.join(d, n + '.json'), 'w').write(json.dumps([{**g[0], 'glucose': 12345}] + g[1:]).replace('12345', v, 1))
EOF

fail=0
run() { # $1 = expected exit code, $2 = description, rest = files and options
  local want="$1" desc="$2"; shift 2
  (cd "$dir" && "$OLDPWD/$B" determine-basal "$@" --safe --currentTime 2026-01-01T00:00:00Z >/dev/null 2>&1)
  local got=$?
  if [ "$got" -ne "$want" ]; then echo "safe-test: FAIL $desc: exit $got, expected $want"; fail=1; fi
}
base=(iob.json temp_basal.json)
run 0 "oref0 example"                       "${base[@]}" glucose.json profile.json --meal meal.json --auto-sens autosens.json
run 0 "newest date = 8.64e15 (in range)"    "${base[@]}" g_edge.json profile.json
run 2 "newest reading undated (F-11)"       "${base[@]}" g_undated.json profile.json
run 2 "newest date beyond 8.64e15 (F-11)"   "${base[@]}" g_over.json profile.json
run 2 "no max_basal (F-12, V0-V10)"         "${base[@]}" glucose.json p_nomax.json
run 2 "no dia (F-31)"                       "${base[@]}" glucose.json p_nodia.json
run 2 "null value (D4)"                     "${base[@]}" glucose.json p_null.json
run 2 "carbs without lastCarbTime (F-06)"   "${base[@]}" glucose.json profile.json --meal m_nocarbtime.json
run 2 "COB without positive carbs (F-23)" "${base[@]}" glucose.json profile.json --meal m_cobnocarbs.json
run 2 "noise 2 without a multiplier (F-29)" "${base[@]}" g_noisy.json p_nomult.json
run 0 "noise 2 with multiplier 1.3"         "${base[@]}" g_noisy.json p_mult.json
run 0 "no noise, no multiplier"             "${base[@]}" glucose.json p_nomult.json
run 2 "meal file missing"                   "${base[@]}" glucose.json profile.json --meal nonexistent.json
run 2 "meal file malformed"                 "${base[@]}" glucose.json profile.json --meal m_broken.json
run 2 "sens 4e-20000000000, no panic (#11)" "${base[@]}" glucose.json p_tinyexp.json
run 2 "dateString hour 31 (LA-01)"          "${base[@]}" g_badtime.json profile.json
run 2 "currenttemp null (LA-02)"            iob.json null_temp.json glucose.json profile.json
run 2 "meal null (LA-02)"                   "${base[@]}" glucose.json profile.json --meal null_meal.json
run 2 "autosens null (LA-02)"               "${base[@]}" glucose.json profile.json --auto-sens null_autosens.json
run 2 "profile a number (LA-02)"            "${base[@]}" glucose.json scalar_profile.json
run 2 "glucose entry null (LA-02)"          "${base[@]}" g_nullentry.json profile.json
run 0 "profile with a byte-order mark (#19)" "${base[@]}" glucose.json p_bom.json
run 2 "meal with a byte-order mark (#19)"    "${base[@]}" glucose.json profile.json --meal m_bom.json
run 2 "a key twice in the profile (#20)"     "${base[@]}" glucose.json p_dup.json
run 2 "glucose 1e400 (#21)"                  "${base[@]}" g_big.json profile.json
run 2 "glucose 1e100000, read at once (#21)" "${base[@]}" g_hugeexp.json profile.json

# --currentTime (docs/DESIGN.md, "Time"): epoch milliseconds, as oref0's examples/example.sh
# passes it, must decide exactly as the same time given as an ISO date; an unreadable time
# is an error (exit 1), never replaced by the clock.
ct() { (cd "$dir" && TZ=UTC "$OLDPWD/$B" determine-basal iob.json temp_basal.json glucose.json profile.json \
  --auto-sens autosens.json --meal meal.json --microbolus --currentTime "$1" 2>/dev/null); }
ms=$(ct 1527924300000); iso=$(ct 2018-06-02T07:25:00Z)
if [ -z "$ms" ] || [ "$ms" != "$iso" ]; then echo "safe-test: FAIL --currentTime in epoch ms differs from the ISO date"; fail=1; fi
ct garbage >/dev/null; got=$?
if [ "$got" -ne 1 ]; then echo "safe-test: FAIL unreadable --currentTime: exit $got, expected 1"; fail=1; fi
ct 8640000000000001 >/dev/null; got=$?
if [ "$got" -ne 1 ]; then echo "safe-test: FAIL --currentTime beyond JavaScript's range: exit $got, expected 1"; fail=1; fi
ct 2018-06-01T31:25:00Z >/dev/null; got=$?
if [ "$got" -ne 1 ]; then echo "safe-test: FAIL --currentTime with hour 31 (LA-01): exit $got, expected 1"; fail=1; fi
ct 2018-06-01T24:00:00Z >/dev/null; got=$?
if [ "$got" -ne 0 ]; then echo "safe-test: FAIL --currentTime 24:00:00 (valid in JavaScript): exit $got, expected 0"; fail=1; fi

# issue #22: a JSON line that is not an object is a parse error in serve, batch and iob-batch
printf '[1]\n' > "$dir/notobj.jsonl"
for out in "$(printf '[1]\n"x"\n5\n' | "$B" serve 2>/dev/null)" "$("$B" batch "$dir/notobj.jsonl" 2>/dev/null)" "$("$B" iob-batch "$dir/notobj.jsonl" 2>/dev/null)"; do
  if [ -n "$(echo "$out" | grep -v '^{"parseError":"expected a JSON object"}$')" ]; then
    echo "safe-test: FAIL a JSON line that is not an object (#22): $out" | head -c 300; echo; fail=1
  fi
done
# issue #16: an input error is reported as "aid-lean: ...", exit 1, not as an uncaught exception
err=$("$B" determine-basal "$dir/nonexistent.json" "$dir/temp_basal.json" "$dir/glucose.json" "$dir/profile.json" 2>&1 >/dev/null); got=$?
if [ "$got" -ne 1 ] || echo "$err" | grep -q 'uncaught exception' || ! echo "$err" | grep -q '^aid-lean: no such file'; then
  echo "safe-test: FAIL missing input file (#16): exit $got, $err"; fail=1
fi

[ $fail -eq 0 ] && echo "safe-test: 33/33 cases as expected"
exit $fail
