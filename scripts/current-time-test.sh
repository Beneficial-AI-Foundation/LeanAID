#!/bin/bash
# Regression tests for `aid-lean determine-basal --currentTime T` (App/Main.lean,
# `currentTimeOf`). Runs oref0's example input files with one value of T per case.
#   same:  aid-lean prints the same JSON as oref0-determine-basal with the same T.
#   sameage: the age of the glucose reading in the text is the same as oref0's (needs oref0).
#   clock: both use the system clock (T is empty or 0); the texts name the current year.
#   error: aid-lean prints nothing and exits 1. oref0 reads most of these values as an
#          invalid date and then skips its check for old glucose data, and some as a time.
# Times before 1 March of the year 0 are left out of the `same` cases: the clock is read
# correctly, but the date text that LeanAID.DateFmt prints for them differs from JavaScript's.
# Without node or oref0's dependencies, the `same` cases compare with the ISO form only.
# RESEARCH ARTIFACT. NOT FOR DOSING INSULIN.
set -u
cd "$(dirname "$0")/.."
B="$PWD/.lake/build/bin/aid-lean"
O="$PWD/vendor/oref0/bin/oref0-determine-basal.js"
EX=vendor/oref0/examples
export TZ=UTC
files=(iob.json temp_basal.json glucose.json profile.json --auto-sens autosens.json --meal meal.json)
have_oref0=0
if command -v node >/dev/null 2>&1 && [ -d vendor/oref0/node_modules ]; then have_oref0=1; fi

fail=0; n=0
bad() { echo "current-time-test: FAIL --currentTime \"$1\": $2"; fail=1; }
lean() { (cd "$EX" && "$B" determine-basal "${files[@]}" --currentTime "$1" 2>/dev/null); }
oref0() { (cd "$EX" && node "$O" "${files[@]}" --currentTime "$1" 2>/dev/null); }
same_json() { # two JSON texts: equal as values
  node -e 'const a=JSON.parse(process.argv[1]),b=JSON.parse(process.argv[2]);
           require("assert").deepStrictEqual(a,b)' "$1" "$2" 2>/dev/null
}

iso=$(lean 2018-06-02T07:25:00Z)
case "$iso" in *'"deliverAt":"2018-06-02T07:25:00.000Z"'*) ;; *) bad 2018-06-02T07:25:00Z "no decision at the given time";; esac

same() {
  n=$((n+1)); local got; got=$(lean "$1"); local rc=$?
  [ $rc -eq 0 ] || { bad "$1" "exit $rc, expected 0"; return; }
  if [ $have_oref0 -eq 1 ]; then
    same_json "$got" "$(oref0 "$1")" || bad "$1" "JSON differs from oref0"
  elif [ -n "${2:-}" ]; then
    [ "$got" = "$iso" ] || bad "$1" "output differs from the ISO form"
  else
    n=$((n-1))
    echo "current-time-test: SKIP --currentTime \"$1\": no oref0 or ISO comparison"
  fi
}
age() { grep -o 'read -\{0,1\}[0-9.]*m ago'; }
sameage() {
  [ $have_oref0 -eq 1 ] || return 0
  n=$((n+1)); local a b; a=$(lean "$1" | age); b=$(oref0 "$1" | age)
  [ -n "$a" ] && [ "$a" = "$b" ] || bad "$1" "TZ=$TZ: glucose age \"$a\", oref0 \"$b\""
}
clock() {
  n=$((n+1)); local got; got=$(lean "$1"); local rc=$?
  [ $rc -eq 0 ] || { bad "$1" "exit $rc, expected 0"; return; }
  case "$got" in *"If current system time"*" $(date +%Y) "*) ;; *) bad "$1" "does not use the system clock";; esac
  if [ $have_oref0 -eq 1 ]; then
    case "$(oref0 "$1")" in *"If current system time"*" $(date +%Y) "*) ;; *) bad "$1" "oref0 does not use the system clock";; esac
  fi
}
# On Windows aid-lean honours TZ=UTC only; any other zone comes from Windows' own setting
# (README, "Build and check"), so the cases with another TZ are skipped there.
windows=0
case "$(uname -s 2>/dev/null)" in MINGW*|MSYS*|CYGWIN*) windows=1;; esac
[ "${OS:-}" = Windows_NT ] && windows=1
zoned() { # zoned ZONE CHECK T: run CHECK with TZ=ZONE, or skip it on Windows
  if [ $windows -eq 1 ]; then echo "current-time-test: SKIP TZ=$1 --currentTime \"$3\": Windows ignores TZ other than UTC"; return; fi
  local z=$1; shift; TZ=$z "$@"
}
error() {
  n=$((n+1)); local got; got=$(lean "$1"); local rc=$?
  [ $rc -eq 1 ] || bad "$1" "exit $rc, expected 1"
  [ -z "$got" ] || bad "$1" "printed a decision"
}

same 1527924300000 iso               # the form of oref0's examples/example.sh
same 2018-06-02T07:25:00Z
same 2018-06-02T07:25:00.000+00:00
same 2018-06-02
same 2018                            # a number: 2018 ms after the epoch, not the year
same -1000
same 8640000000000000                # the end of JavaScript's date range
# No zone: local time with the offset of that date (summer time), not today's offset.
# The decision is the one of the example, so the texts hold no zone name.
zoned Europe/Paris same 2018-06-02T09:25:00
zoned Europe/Paris same '2018-06-02 09:25'
# Around a daylight-saving change the texts hold zone names, which differ from oref0's
# outside UTC, so these cases compare the age of the glucose reading only.
zoned Europe/Paris sameage 2018-03-25T02:30:00   # clocks set forward: this hour is skipped
zoned Europe/Paris sameage 2018-03-25T01:59:59
zoned Europe/Paris sameage 2018-03-25T03:00:00
zoned Europe/Paris sameage 2018-10-28T02:30:00   # clocks set back: this hour occurs twice
zoned Europe/Paris sameage 2018-10-28T01:59:59
zoned Europe/Paris sameage 2018-10-28T03:00:00
zoned America/New_York sameage 2018-03-11T02:30:00
zoned America/New_York sameage 2018-11-04T01:30:00
zoned Australia/Lord_Howe sameage 2018-10-07T02:15:00   # a change of 30 minutes
zoned Africa/Monrovia sameage 1970-01-01T00:00:00       # an offset of -0:44:30
zoned Europe/Paris sameage 1900-06-01T12:00:00          # local mean time, +0:09:21
clock 0
clock ''
error 8640000000000001               # 1 ms beyond the range
error -8640000000000001
error 99999999999999999999
error 01527924300000                 # leading zero: a string for yargs
error 00                             # oref0: the year 2000
error +2018                          # oref0: 1 January 2018
error +1527924300000
error ' 1527924300000'
error garbage
error +002018-06-02T07:25:00Z         # oref0 reads these two as dates: not supported
error 2018-06-02T07:25:00z
error 2018-06-02T07:25:00.000z            # was read as local time (Copilot, PR 15)
error 2018-06-02T07:25:00.0x0Z
error 1527924300000.7                # oref0 reads these three as numbers: not supported
error 1.5279243e12
error 0x163BF6B2CE0

if [ $fail -eq 0 ]; then
  if [ $have_oref0 -eq 1 ]; then echo "current-time-test: $n/$n cases as expected, compared with oref0"
  else echo "current-time-test: $n/$n cases as expected (oref0 not run: node or vendor/oref0/node_modules missing)"; fi
fi
exit $fail
