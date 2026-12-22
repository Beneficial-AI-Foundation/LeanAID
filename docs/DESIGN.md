# Design

## Layout

| path | contents | may use |
|---|---|---|
| `LeanAID/Core/` | the transcription of oref0, pure functions | Lean core only |
| `LeanAID/Spec/` | the definition of valid input | Lean core |
| `LeanAID/Proofs/` | theorems about the core | Lean core (no Mathlib needed so far) |
| `LeanAID/Conformance/` | oref0's test calls as Lean data, checked by `native_decide` | Lean core |
| `LeanAID/Time/` | runs over time: run type, pump model, properties of runs | Lean core |
| `LeanAID/Fixed/` | a corrected version (fixes of F-04, F-11, F-12, F-23, F-24) next to the transcription, and its proofs (`docs/FIXED.md`) | Lean core only, as `LeanAID/Core` |
| `App/` | the `aid-lean` shell: JSON, files, clock | Lean core |

`scripts/check.sh` enforces: no `sorry` anywhere; no `partial`, `unsafe`, `@[extern]`,
`implemented_by`, `Float` or Mathlib in the core and in `LeanAID/Fixed`; `native_decide` only in
`LeanAID/Conformance`; no `axiom` declarations; headline theorems depend only on
`propext`, `Classical.choice`, `Quot.sound`.

## Numbers

**Decision: IEEE-754 binary64 arithmetic, computed exactly on rationals, plus an
explicit NaN.** The core computes with

```lean
inductive JsNum | nan | fin (q : Rat)
```

where every finite value is held as an exact rational, and every arithmetic operation is
JavaScript's: the exact result of `+ − × ÷`, rounded to the nearest double, ties to even
(`Binary64.rd`, `LeanAID/Core/Binary64.lean`). Decimal literals denote the nearest double,
as in JavaScript, and the JSON reader rounds every input number to a double. No `Float`
is used: `rd` is defined with integer arithmetic (`Nat.log2`, `Rat.floor`), so the kernel
can evaluate it and the proofs can reason about it.

Compiled code runs a faster but equal version: `rdImpl` (`Core/Binary64Impl.lean`)
computes the same value from numerator and denominator with natural numbers only (bit
lengths, one product, one division), and the theorem `rd_eq_rdImpl : rd = rdImpl` is a
`@[csimp]` lemma, so the compiler substitutes it wherever `rd` is used (the binary and
`native_decide`), while the kernel and the proofs see `rd`. Likewise `Exp.jsExp` is
replaced by a table lookup (`jsExp_eq_jsExpFast`, below). Both were added for the
closed-loop simulation (M11), which was about 10x too slow with the rational `rd`; no
trusted step is added, since each replacement is a proved equality.

History: until the second review the core used exact rational arithmetic (no
rounding). That agreed with oref0 byte for byte on 83.1% of 100,000 random inputs and
differed in the issued rate in 82 (FINDINGS F-13–F-15), because a rounding tie in an
intermediate value can flip a later decision. With binary64 rounding, **100,000 of
100,000** outputs are byte-identical (`docs/difftest.json`, seed 7), and all 148 calls of
oref0's own tests agree exactly, including the 2 IOB values that differed before.

What is modelled exactly on the double values:

- `+ − × ÷` (`JsNum.add/sub/mul/div`): `rd` of the exact result. Subnormals are included.
- `Math.round(x) = ⌊x + 1/2⌋` (exact on a double, as ECMAScript defines it), `Math.floor`,
  `Math.min/max`, comparisons.
- oref0's `round(x, d) = Math.round(x · 10^d) / 10^d`, with the multiplication and
  division rounded; `round_basal` likewise.
- `toFixed` on the double value, and `Number → String` as ECMAScript's shortest
  round-trip form (`JsFmt.numToString`, exponent form outside `1e-6 ≤ |x| < 1e21`).
- `Math.exp`: see D5.

What the proofs use about `rd` (`LeanAID/Proofs/Binary64.lean`, no `sorry`): it is
monotone, odd, idempotent, exact on integers `|n| ≤ 2^53` and on `N · 2^E` grids, and
`|rd x − x| ≤ |x|·2^-53 + 2^-1075`. Monotonicity carries most safety theorems through
unchanged; where a property holds only up to rounding, the theorem now says so
(FINDINGS F-16 lists every changed statement).

Why an explicit NaN: oref0 reads missing fields as `undefined`, which becomes `NaN` in
arithmetic, and its own tests depend on it (missing glucose `date` disables the
staleness check; missing `lastCarbTime` makes `remainingCATime` NaN; missing
`carb_ratio` gives `CR: NaN`). Comparisons with NaN are false, `Math.min`/`max`
propagate it, and `!==` distinguishes `undefined` from `NaN`; all of this is modelled
(`LeanAID/Core/JsNum.lean`, `Option.js`, `optSne`).

### Known differences from JavaScript (outside or at the edge of the valid domain)

| id | difference | consequence |
|---|---|---|
| D1 | `x / 0` is `NaN` here, `±Infinity` in JavaScript | **not** only outside the valid domain: a valid profile with meal data whose `lastCarbTime` is 2 h after the decision time divides by zero in the COB prediction, and aid-lean's `predBGs` and reason then differ from oref0's (FINDINGS F-17; the rate agreed in the one case found) |
| D2 | overflow to `±Infinity` is not modelled (values above ≈1.8·10³⁰⁸ keep growing) | none for values computed from valid input, which stay far below. **Input numbers** beyond the largest double are a different matter: `JSON.parse` reads them as `±Infinity`, while aid-lean keeps them as exact numbers (a number of more than 400 digits before the point is clamped to ±10⁴⁰⁰, so that `1e100000` is read at once). A glucose value `1e400` then gives `"bg":1e+400` where oref0 prints `null` (issue #21; the rate agreed in the case reported). `--safe` refuses any such number in its input files (below), and the profile and autosens checks (V0–V10) do not limit glucose values |
| D3 | `-0` is not modelled | unobservable in outputs (`-0` prints as `0`) |
| D4 | JSON `null`, and any value of an unexpected JSON type, is read as `undefined` | **not** only for invalid input: `validInputB` runs after this conversion and cannot see it. JavaScript reads `null` as 0 in arithmetic, converts numeric strings, and treats any non-empty string as truthy. Examples on the test profile (BG 250 rising, SMB on): `maxSMBBasalMinutes: null` gives oref0 no microbolus and aid-lean 0.5 U; `"90"` gives oref0 1.4 U and aid-lean 0.5 U; `noisyCGMTargetMultiplier: null` with noise 2 at BG 45 gives oref0 a zero temp and aid-lean F-29's NaN rate; `"enableSMB_always": "false"` is true in oref0 and false in aid-lean. The random tests (R23) never produce such values. `--safe` refuses them (below) |
| D5 | `Math.exp` | ECMAScript leaves `Math.exp` implementation-approximated, and V8's is not correctly rounded. Ours computes `exp(x)` for −128 ≤ x ≤ 0 to within 10⁻³⁵ **absolute** error (`Core/Exp.lean`, argued, not proved) and rounds that to the nearest double. That gives the correctly rounded result (except very near a rounding midpoint) only where `exp(x)` is well above 10⁻¹⁹, that is for x above about −43; for smaller x it is not correctly rounded and can be 0 where JavaScript's is not (`exp(−100)`: 0 here, 3.7·10⁻⁴⁴ in JavaScript, checked). oref0's arguments are at least −end/tau, which with the smallest allowed peak time (35 min) passes −43 only for `dia` above about 26 hours; the terms affected are then below 10⁻¹⁸ of the dose. **Tolerance:** for x above about −43, if V8's result is within 1 ulp of the true value (the documented accuracy of the fdlibm algorithm it uses; we did not verify V8's source), the two differ by at most 1 ulp of `exp(x)`. Below that no ulp bound holds (`exp(−100)` and `exp(−128)` are 0 here and about 3.7·10⁻⁴⁴ and 2.6·10⁻⁵⁶ in JavaScript, checked); the absolute difference stays below 10⁻¹⁸. oref0 only uses `exp` in the exponential insulin curves and rounds IOB and activity to 3–4 decimals, so a 1-ulp difference shows only if it moves a value across a rounding tie. Observed: no difference in 148 test calls and 100,000 differential cases |
| D6 | (removed) printing: was 16 significant digits; now ECMAScript's shortest round-trip form | — |
| D7 | local time uses a fixed UTC offset | daylight-saving transitions inside one IOB window are not modelled |
| D8 | (removed) dates beyond ±8.64·10¹⁵ ms: JavaScript's `new Date(x)` makes them invalid (`NaN`); `DateFmt.timeClip` now does the same (it used to keep them, found by a review on 2026-12-11) | — |

## Time

`determine_basal` reads the clock (`new Date()`) when `currentTime` is not given. Here the
current time is always an input (`Clock.now`, milliseconds), together with the local
time-zone offset and name that JavaScript would use for `getMinutes()` and
`Date.prototype.toString()`. The shell supplies them. `--currentTime` is read as oref0
reads it with `new Date(x)`: a whole number is epoch milliseconds, anything else an ISO date.
One difference: a time that cannot be read, or lies outside JavaScript's date range, is an
error (exit 1), where oref0 carries on with an invalid date. `aid-lean` never falls back to
the clock when `--currentTime` is given, except for an empty value and `0` (below).

The details (`currentTimeOf` and `localToUtc` in `App/Main.lean`; `scripts/current-time-test.sh`
compares 38 values with `oref0-determine-basal`):
- A whole number is read as a number only without a leading zero, a `+` sign or a space.
  With one of these, oref0 gets a string, and `new Date` reads it as a date text: an
  invalid date for a long number (`01527924300000`), a year for a short one (`00` is the
  year 2000, `+2018` and ` 2018` are 1 January 2018, local time). `aid-lean` gives the error
  for all of them.
- An empty value and `0` are "not given" for oref0 (both are falsy in JavaScript), and the
  system clock is used. `aid-lean` does the same.
- The date form is `YYYY-MM-DD`, optionally with `THH:MM[:SS[.sss]]` and a zone (`Z`,
  `±HH:MM` or `±HHMM`). A date and time without a zone is local time, and the instant is
  the one ECMAScript picks: the offset in force at that date, in seconds; the earlier
  instant when the clocks are set back; the offset from before the change for the hour that
  is skipped when the clocks are set forward.
- oref0 also reads numbers with a fraction, an exponent or a `0x` prefix, years with a sign
  and six digits, a lower-case `z`, and date texts such as `Sat Jun 02 2018 07:25:00
  GMT+0000`. `aid-lean` gives the error for these.

What "carries on with an invalid date" means: in oref0 the age of the glucose reading becomes
`NaN`, every comparison with it is false, so the check for old glucose data never fires and
oref0 decides as if the data were fresh (on its example files: 1 U/h for 30 minutes).
`Clock.now` is an integer and cannot be an invalid date. The theorems about stale glucose
data hold for every integer clock and say nothing about oref0 called with an invalid
`currentTime`. This is the same kind of gap as the former D8, for the clock.

Not the same as oref0, and not an error: `dateParse` (`App/Json.lean`) applies V8's ranges
(month 1–12, day 1–31 without a check against the month, as V8 does, hours 0–24 with 24
only as 24:00:00, minutes and seconds 0–59, zone offsets up to ±23:59; checked on Node),
but not V8's rules on the number of digits, so it still gives a time for some strings
JavaScript reads differently or not at all (a one-digit field, the offset `+02`). Until
2026-12-15 it checked no ranges, so `--safe` accepted an hour of 31 (review LA-01). The JSON readers use the same function for the dates in
the input files. Outside `TZ=UTC`, the zone name in the `reason` text differs from oref0's,
and for times before 1 March of the year 0 the date text is one day ahead.

## Transcription structure

`determine_basal` (1062 lines of JavaScript in one function) is split into
`dbPrelude` (lines 128–423, a chain of stage functions, one per early return),
`dbPredict` (428–903, predictions) and `dbDose` (905–1188, the decision). Smaller
pieces were named to keep proofs tractable (`setTempBasal`'s `keepRunning`,
`smbLowTemp`, `highTempSet`, `capInsulinReq`, …). Every such refactor was re-checked
against oref0's outputs by the conformance suite; the SMB pieces, which no oref0 test
reaches, are checked by differential testing.

`calcTempTreatments` (history.js lines 161-571) is split the same way, into
`collectSuspends`, `matchSuspends`, `scanRecords`, `trimTemps`, `splitStage` and
`tempBolusesOf`. The first transcription was one `Id.run do` block
with two `while` loops. Lean compiles a `while` loop to a definition that the kernel
does not unfold, and both loops carried all the mutable state of the block. So no fact
about the output of `Iob.generate` could be proved, and `decide` could not evaluate a
run. The run theorems need such facts: an accepted microbolus must reach the treatments
and `lastBolusTime` (`Legal.bolusSeen`, used by `p5_gap` and `p6_bolus`). Each loop now recurses on a fuel
bound that the JavaScript loop never reaches, so the results are the same. For the same
reason `sortByKey` is a structural insertion sort. `sortByKey_eq_merge` proves it equal to
`List.mergeSort`, and as a `@[csimp]` lemma it keeps the merge sort in compiled code.
After the change, `TZ=UTC node scripts/difftest/run.js 100000 7` gives 100,000 of
100,000 outputs identical to oref0.

## Valid input

Defined in Lean as `LeanAID.ValidInput` (`LeanAID/Spec/Valid.lean`). The safety
theorems assume exactly this and nothing else:

| id | condition | justification |
|---|---|---|
| V0 | a profile is given | without one oref0 returns an error (and H5b proves that) |
| V1 | `current_basal` is a number > 0 | a pump's scheduled basal; 0 is rejected by oref0's own profile code ("current basal of 0") |
| V2 | `max_basal` is a number ≥ `current_basal` | a maximum below the scheduled rate is a configuration error; oref0-get-profile derives it from pump settings |
| V3 | `max_daily_basal` is a number ≥ `current_basal` | by definition it is the largest scheduled rate |
| V4 | safety multipliers, when set to numbers, are ≥ 1 | a multiplier below 1 would make the scheduled basal itself "unsafe"; oref0 documents defaults 3 and 4 |
| V5 | `autosens_max`, when it is a number, is > 0, is the double nearest `n/100` for an integer `0 ≤ n ≤ 2^40` (at most two decimals), and `current_basal × autosens_max ≤ maxSafeBasal` | the sensitivity-adjusted basal must itself be allowed (F-05); if `autosens_max` is missing, temp targets give a NaN ratio and no adjustment |
| V6 | `max_iob` is a number ≥ 0 | the user's IOB ceiling |
| V7 | `bolus_increment`, when set to a number, is > 0 | a pump increment |
| V8 | `sens` (ISF) is a number > 0 | a correction factor |
| V9 | the autosens ratio, when autosens data is given, is a number r > 0 with `current_basal × r ≤ maxSafeBasal` | the adjusted basal must be allowed; autosens itself keeps r within [autosens_min, autosens_max] |
| V10 | `current_basal` and `max_basal` are doubles, and `max_basal ≤ 2^30` U/h | needed by the double model (FINDINGS F-16): `rd(m · cb) ≥ cb` for `m ≥ 1` only if `cb` is a double, and `round_basal` is idempotent below 2^30. Every number read from JSON is a double, so V10 only excludes absurd `max_basal` values |

These are exactly the fields of `LeanAID.ValidInput` / `ValidProfile` (decided by
`validInputB`, proved sound by `validInputB_sound`). V5 and V9 compare with `maxSafeBasal`
as oref0's `getMaxSafeBasal` computes it; `getMaxSafeBasal_r1` proves that this equals R1's
formula, but a change to that function would also change what counts as valid input.

Glucose, deltas, IOB, meal data, current temp and clock are *not* constrained: the
theorems hold for any values, including missing and NaN ones (that is how H5 can
talk about bad data). Rate theorems speak about *finite* issued rates: with valid
profile but inconsistent meal data oref0 can issue a NaN rate (F-06), which they do not
bound. Where a theorem needs more (e.g. H4 needs IOB to be a number at
least `max_iob`), the extra condition is a hypothesis of that theorem.

## Exponential insulin curve

`Core/Exp.lean`: `exp(x)` for `x ≤ 0` by halving to `|y| ≤ 1/2`, a degree-30 Taylor
polynomial, and squaring, truncating to a 2⁻¹²⁸ grid after each step, then rounding to
the nearest double (`jsExp`). The error bound (absolute error < 10⁻³⁵ for −128 ≤ x ≤ 0; not a relative bound, see D5) is
argued in the file header; its proof against Mathlib's `Real.exp` is planned for M8 and has not been
done. No safety theorem depends on it. The tolerance against JavaScript is D5.

Speed (M11). The Taylor polynomial is evaluated with integers, as one fraction
`Σ a^i b^(n-i) n!/i! / (b^n n!)` for `y = a/b` (`Exp.taylor`), instead of Horner's rule
on rationals (`Exp.taylorHorner`, kept as the reference). Both are exact, so they are
the same rational; the equality is not proved, and `taylor_eq_horner_samples`
(Conformance/Checks.lean) checks it on the 1,202 arguments the curves use with DIA 5 h.
`jsExpFast` looks `jsExp` up in a table of its own values at the arguments the curves
use for DIA 5–8 h and peaks 55/75 min; `jsExp_eq_jsExpFast` proves the two equal, and
as a `@[csimp]` lemma it makes compiled code use the table.

The JSON reader (`App/JsonParse.lean`) otherwise reads files as oref0 does: a key that
appears twice in an object keeps its last value, as in `JSON.parse` (Lean's own parser refuses
such a file; issue #20), and a leading byte-order mark is skipped in the four files that
`oref0-determine-basal` loads with Node's `require`, which skips it, but not in the meal and
autosens files, which it reads with `JSON.parse`, which refuses it (issue #19). A line of
`serve`, `batch` or `iob-batch` that is JSON but not an object is a parse error (issue #22).

## What `aid-lean --safe` rejects

`aid-lean determine-basal … --safe` (not an oref0 option) refuses to produce a
suggestion, printing the reasons on stderr and exiting with code 2, exactly when one of
these holds (`App/Main.lean`, `determineBasalCmd`):

| check | rejects | why |
|---|---|---|
| `typeIssues` (`App/Json.lean`) | a field the model reads (listed beside the readers) whose value is `null` or of another JSON type than the reader expects, e.g. `"maxSMBBasalMinutes": null` or `"enableSMB_always": "false"` | D4: oref0 reads these differently from aid-lean, in either direction |
| `validInputB inp = false` | a profile violating V0–V8 or V10 (e.g. missing or non-numeric `current_basal`, `max_basal`, `max_daily_basal`, `max_iob`, `sens`; `max_basal` or `max_daily_basal` below `current_basal`; `max_basal` above 2^30; a safety multiplier below 1; `autosens_max` with more than two decimals or with `current_basal × autosens_max > maxSafeBasal`; a non-positive `bolus_increment`), or autosens data violating V9 (non-numeric or non-positive ratio, or `current_basal × ratio > maxSafeBasal`) | outside the domain of the safety theorems; F-12 (without `max_basal` the clamp does not apply) |
| meal data with truthy `carbs` and no numeric `lastCarbTime` | carbs without a carb time | F-06 (NaN rate) |
| the glucose status has no valid date after JavaScript's date clipping (`timeClip`, as the controller reads it) | a newest CGM entry without `date`, `display_time` or `dateString` (or with an unparsable one, or one beyond JavaScript's date range, ±8.64·10¹⁵ ms; tested in `scripts/safe-test.sh`); older undated entries are not checked, and oref0 skips them when it averages | F-11 (staleness check skipped; maximum rate on an old reading) |
| meal data with truthy `mealCOB` and `carbs` missing or not positive | COB without carbs | F-23 (NaN `minGuardBG`; at low BG a zero temp with NaN duration) |
| the profile has no numeric `dia` | a profile without `dia`, or with a non-numeric one | F-31 (IOB computed from that profile is 0; `determine-basal` does not read `dia` itself) |
| the newest reading has noise from 2 up to 3 and the profile has no numeric `noisyCGMTargetMultiplier` | e.g. `"noise": 2` with a hand-made profile | F-29 (the targets and the low-glucose threshold are NaN: no suspend, NaN rate); from noise 3 on oref0 treats the reading as an error |
| a key appears twice in an object of one of the input files | e.g. two `current_basal` entries in the profile | `JSON.parse` (and aid-lean) keep the last value, which the person who wrote the file may not have meant (issue #20) |
| a number in one of the input files is too large for a double (from 2¹⁰²⁴ − 2⁹⁷⁰ ≈ 1.8·10³⁰⁸ on) | e.g. `"glucose": 1e400` | D2: `JSON.parse` reads it as `±Infinity`, aid-lean does not (issue #21) |
| a named `--auto-sens` or `--meal` file cannot be read or parsed | a missing, unreadable or malformed optional file | oref0 (and `aid-lean` without `--safe`) carries on without it, with autosens ratio 1 or no meal data, which the user who named the file probably did not intend |

It does **not** reject: stale, noisy, flat or error-coded readings (oref0 handles these,
and H5a proves the result does not increase insulin); IOB data, current temp or meal data
that are otherwise odd (the theorems hold for any values, but a NaN rate is still
possible in ways not listed above); a wrong clock.

The six checks on the model input (`validInputB`, the carb time, the glucose date, COB
without carbs, `dia`, the noise multiplier) are one pure function, `safeRefusals` (`LeanAID/Spec/SafeCheck.lean`),
which `App/Main.lean` calls on the same `DBInputs` that it then decides.
`safeRefusals_nil_iff` (`LeanAID/Proofs/SafeCheck.lean`) proves that it returns no refusal
exactly when those six conditions hold, and `safe_accepts_valid` that the input then
satisfies `ValidInput`, the hypothesis of the safety theorems. Not proved: the four checks
on the JSON files (types, repeated keys, numbers too large for a double, unreadable
optional files), the JSON reader that builds `DBInputs`, and the claim that `App/Main.lean`
calls `safeRefusals` on the input it decides, which holds by reading the code.
