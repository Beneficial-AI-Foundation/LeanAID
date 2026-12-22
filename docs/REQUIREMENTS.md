# Requirements

Safety requirements for the oref0 dose decision, written in plain English before any
proof, each traced to the hazard analysis or regulation it comes from. Source keys are
defined in `refs/README.md` (HA2010, SR2011, CFR862, CFR880).

The hazard analyses were written for insulin *pumps*. oref0 is a *controller* that
commands a pump (CFR862 (a)), so each pump requirement is adapted to the controller:
"the pump shall not deliver X" becomes "the controller shall not command X". The
adaptation is stated where it is not obvious.

Status values (counted at the end of this file):
- **proved**: a Lean theorem about the transcribed oref0 functions (`LeanAID/Core`), with
  the conditions stated in the status.
- **proved in part**: part of the rule, or a version of it with stated rounding or
  restrictions, is proved; the rest is not proved, or where the status says so, fails.
- **does not hold** for oref0: a finding shows oref0 breaking the rule as written; the
  strongest true version is proved where there is one.
- **to prove or to test**: not proved yet.
- **by construction or by testing**: checked by conformance, differential testing or
  simulation, not proved.

"Issued rate" means the `rate` field of the result of `determine_basal`, when present.
When `determine_basal` returns no `rate`, the pump keeps running its current temp
basal (or the scheduled basal); requirements about issued rates say so explicitly
when they also constrain that case. "Valid input" is defined in `docs/DESIGN.md`
section "Valid input" and in Lean as `LeanAID.ValidInput`; every requirement below
that says "for valid input" uses exactly that definition.

This adaptation leaves a gap that matters for the hazards cited, which are about delivered
insulin. What the pump delivers also depends on a temp that oref0 leaves running, on the
scheduled basal that resumes after a cancel (rate 0, duration 0), and on what happens after
an error result. The requirements and their proofs constrain what oref0 issues; where one
of these cases escapes a requirement, the requirement lists it as not covered. Valid input
does not bound every setting: in particular there is no lower limit on `min_bg` and no upper
limit on `maxSMBBasalMinutes`, so bounds stated relative to those settings inherit them.

Theorem names and results are in `docs/TRACEABILITY.md`.

---

## A. Limits on what the controller commands

**R1 – Temp basal ceiling.** For valid input, every issued rate is at most oref0's
`maxSafeBasal = min(max_basal, max_daily_safety_multiplier × max_daily_basal,
current_basal_safety_multiplier × current_basal)` (multipliers default to 3 and 4),
up to pump-increment rounding as stated in R3.
*Sources:* SR2011 1.2.5 (temporary basal rate shall not exceed x U/h); HA2010 1.1
(overdose), 2.14 (unexpected delivery of insulin); CFR880 (b)(7)(ii) (maximum basal
rate is a pump parameter the controller must respect). *Status:* **proved for finite
rates, up to rounding**: `rate_le_maxSafeBasal_formula` bounds every *finite* issued
rate by round_basal(maxSafeBasal), with maxSafeBasal written out from the profile as above
(the products rounded to doubles, as JavaScript computes them), which can exceed maxSafeBasal by half a pump
increment (F-04); `rate_le_maxSafeBasal_of_grid` gives R1 exactly when maxSafeBasal is on
the pump grid (`rate_le_maxSafeBasal_of_grid_formula`: the same with R1's formula). A NaN rate
(`"rate": null`) is not bounded: oref0 can issue one (F-06, and F-29 on valid input).
The formula is stated independently of oref0's `getMaxSafeBasal` (`getMaxSafeBasal_r1`
proves that oref0 computes it), so a wrong formula there (mutation M04) breaks the proof.
R1 is about issued rates. When oref0 issues no rate, the running temp keeps running, and
its rate is not bounded by `maxSafeBasal`: `setTempBasal` keeps a temp within 20 % of the
request, so up to about 1.25 × `round_basal(maxSafeBasal)` (F-26); and the high-BG branch
keeps any running temp at or above the request with more than 5 minutes left, as long as
its remaining insulin above basal is below 2 × `insulinReq`, whatever its rate (F-27: an
8 U/h temp is kept with `maxSafeBasal` 3.5). Outside that high-BG case the kept temp is
bounded (`kept_temp_bound`): for valid input whose checks before dosing pass, if a temp with a
positive duration is running at rate r and no rate is issued, then
r ≤ 1.25 × `round_basal(maxSafeBasal)` + 0.05 U/h (plus double rounding of relative size
2^-30), or the running temp meets the high-BG keep condition (`HighKeep`, stated with the request and
insulinReq that oref0 computes there). `HighKeep` is a condition on the running temp and that
request; the theorem does not state that glucose was high or that oref0 took that branch, so
it also excuses a temp kept for another reason whenever the condition happens to hold. The 0.05 U/h covers a temp kept because it rounds to the adjusted
basal. A kept temp of 1.25 U/h with `maxSafeBasal` 1 U/h, outside `HighKeep`, is
kernel-checked (`kept_temp_example`) and matches oref0 under Node. The bound needs V9 (adjusted
basal within `maxSafeBasal`): without it, oref0 keeps a 1.4 U/h temp with `maxSafeBasal` 1 and
an autosens ratio of 1.2 (checked under Node). Not covered: inputs whose checks before dosing
fail, which return early (an error leaves any temp running; R13, F-30).

**R2 – No negative rate.** For valid input, every issued rate is ≥ 0.
*Sources:* SR2011 1.7.1 (no reverse delivery: a negative rate is not a deliverable
command); SR2011 1.2.1 (basal rates are programmed from 0.05 U/h upward in 0.05 increments; a zero temp is the controller's "suspend"). *Status:* **proved for finite rates** (`rate_le_maxSafeBasal_formula`, 0 ≤ r). A NaN
rate is not covered (F-06, and F-29 on valid input). R2 has no theorem of its own: it is the
lower half of the statement `0 ≤ r ≤ …` of H1's theorem, so H1 covers it (decided 2026-12-22,
after a review asked).

**R3 – Rounding never pushes a rate above a limit.** Rounding a rate to the pump's
increment (`round_basal`) shall not produce a value above the limit the rate was
clamped to. *Sources:* SR2011 1.2.1 (rates in fixed increments); CFR880 (b)(7)(ii)
(increment size); HA2010 1.1. *Status:* **does not hold (finding F-04)**; proved: the
counterexample `rate_can_exceed_maxSafeBasal`, the overshoot bound `roundBasal_overshoot_step`
(at most half of the pump step that applies at that rate, plus double rounding of relative
size 2^-50: 1/80 U/h below 1 U/h on pumps whose model ends in 23 or 54, 1/40 U/h on others
and up to 10 U/h, 1/20 U/h from 10 U/h), the coarser `roundBasal_overshoot` (0.025 U/h
below 10 U/h, 0.05 U/h from 10 U/h) and monotonicity `roundBasal_monotone`. Original note: if oref0 violates it, record
the counterexample (FINDINGS) and prove the strongest true bound.

**R4 – Temp basal duration.** For valid input, every finite issued duration is 0
(cancel) or between 30 and 120 minutes; if the rate is finite as well, the duration is 0 or
30, or the rate is 0. *Sources:* SR2011 1.2.5 (duration of a temporary basal shall not exceed y
hours). *Status:* **proved for finite durations** (`issued_temp_ok`,
`LeanAID/Time/Duration.lean`): for valid input every finite duration is 0 or in [30, 120],
and a finite rate with a duration other than 0 or 30 is 0. Durations can be NaN for inputs
inside V0–V10 (F-23).

**R5 – Microbolus limits.** For valid input, an issued microbolus (`units`) is positive,
at most `maxBolus` (oref0's `maxSMBBasalMinutes` / `maxUAMSMBBasalMinutes` worth of
`current_basal`, default 30 minutes), at most half of `insulinReq`, and a multiple of
the bolus increment. *Sources:* SR2011 1.3.1 (maximum bolus dosage limit), 1.3.2
(bolus increments); HA2010 1.1. *Status:* **partly proved, up to double rounding**:
`microbolus_limits_formula` states `u > 0` and `u ≤ maxBolus + maxBolus/2^50 + 2^-90` (in
doubles the microbolus can be one ulp above maxBolus; F-16), with `maxBolus` written out
from the inputs (`r5MaxBolus`: `round(current_basal × minutes / 60, 1)`, the minutes chosen
as oref0 does, lines 1080-1093; `smbMaxBolus_r5` proves that oref0 computes it).
`microbolus_le_half_insulinReq` states that every issued microbolus is finite and
`u ≤ insulinReq/2 + insulinReq/2^50 + 2^-90`, where `insulinReq` is the value the SMB block
receives (`smbInsulinReq`, lines 1058-1068). The increment property is proved as oref0
computes it in doubles (`microbolus_increment`): u = k / roundSMBTo rounded to a double, for
a whole number k ≥ 1, where roundSMBTo is 1 / `bolus_increment` rounded to a double, and
`bolus_increment` defaults to 0.1 when it is missing or 0 (`r5Increment`). In exact arithmetic
this is k × `bolus_increment`; in doubles it can differ from it by rounding. Valid input puts no upper bound on
`maxSMBBasalMinutes` or `maxUAMSMBBasalMinutes`, so `maxBolus` can be large.

**R6 – Microbolus never exceeds max IOB.** For valid input, if a microbolus is issued
then `iob + units ≤ max_iob`. *Sources:* SR2011 1.3.16 (adapted: it requires the unabsorbed part of an extended
bolus to be counted as insulin on board; we generalise to "account for all insulin on
board"); HA2010 3.1.3 (incorrect IOB), 1.1. *Status:* **proved up to double rounding**
(`microbolus_limits_formula`: `iob + u ≤ max_iob + (max_iob − iob)/2^44 + 2^-79` for a finite
microbolus u; the excess comes from rounding `max_iob − iob` and the microbolus to
doubles, F-16).

**R7 – Microbolus spacing.** A microbolus is issued only if the last bolus was more than
`SMBInterval` minutes ago (default 3, clamped to 1–10). *Sources:* SR2011 1.3.5 (adapted: it forbids
starting a bolus while another is in progress; oref0's analogue is a minimum spacing
between microboluses). *Status:* **proved in part: for the age rounded to 0.1 minute**, not for the gap as stated (`microbolus_limits_formula`): a
microbolus is issued only if `iob_data.lastBolusTime` is a number and the time since it,
rounded to 0.1 minute, exceeds `SMBInterval`, written out as stated here (`r7Interval`;
`smbInterval_r7` proves that oref0 computes it). The unrounded gap is
therefore more than `SMBInterval − 0.05` minutes, up to the double rounding of the age
computation (`Time.gap_of_age` states the bound with its rounding terms; with a last-bolus
time that has a fraction of a millisecond, a gap a few units of 10⁻¹⁶ minutes shorter can
pass): a gap of 2.95 minutes passes the check when `SMBInterval` is 2.97 (rounded age 3.0). That the gap is measured from the last bolus
actually logged is proved separately for legal runs of the pump model in `LeanAID/Time`
(`Time.p5_gap`), a hand-written model of the pump, clock and loop around the real
controller step.

## B. Hypoglycaemia protection

**R8 – Low glucose suspend.** For valid input with a fresh, non-error glucose reading:
if BG is below oref0's `threshold` (computed by oref0 from `min_bg`, after its own
adjustments) and BG is not rising (`minDelta ≤ 0`), then the controller commands a
zero temp (or leaves a running zero temp in place) and issues no microbolus.
*Sources:* HA2010 1.1 (overdose leading to hypoglycaemia); SR2011 1.3.14 (no
correction when BG is below target). *Status:* **proved** with the
duration (`low_glucose_suspend_dur`), relative to oref0's computed threshold (mutation
M10). The zero temp lasts a whole number of minutes in [30, 120], or its duration is NaN,
which a pump rejects (F-23); it is never a duration of 0, which would cancel the temp. "A
running zero temp" means: a running temp with more than 20 minutes left whose rate is 0
when it is a double, as every rate read from JSON is (F-16). `threshold` is computed from
`min_bg`, which valid input does not bound: with a very low `min_bg` the threshold is low
too, and the requirement then protects only below that threshold (F-28: with `min_bg` 30,
oref0 sends 1.65 U/h at 45 mg/dL).
**At an absolute level** (`low_glucose_suspend_54`): if the profile's `min_bg` is at least
69 mg/dL, `resistance_lowers_target` is off, and either the CGM noise is below 2 or
`noisyCGMTargetMultiplier` is a number, then at any reading below 54 mg/dL that is not
rising (`delta` and `short_avgdelta` not both positive) oref0 suspends as above. The
threshold is written out (`thresholdOf_fin`), so a wrong formula (mutation M10) breaks the
proof. Without the first or third condition oref0 can fail to suspend at 45 mg/dL:
`low_min_bg_doses_at_45` (F-28) and `noisy_no_multiplier_no_suspend` (F-29: NaN threshold,
NaN rate). Without the second the proof fails, since the threshold can fall below 54
(`resistance_lowers_threshold`: 51.5 with `min_bg` 100 and autosens ratio 15), but on that
input oref0 still set a zero temp through another branch (also proved there), and we have no input
where it does not suspend. With exact
arithmetic `min_bg ≥ 68` would suffice; the proof uses 69 to leave room for double
rounding. These conditions are hypotheses of this one theorem, not of valid input.
"Non-error" is oref0's own notion (lines 174-198): besides error codes and noise it
excludes **flat data** (`delta` exactly 0 and both average deltas within ±1, above
60 mg/dL), including the first reading after a gap of more than ~40 minutes, whose
deltas `getLastGlucose` sets to 0. For such readings oref0 may leave a non-zero basal
running at any BG; the closed-loop runs found 16 such decisions by oref0 (F-18). The theorem's
hypothesis (`dbPrelude` succeeds) excludes them; it was not weakened, this sentence
makes the scope explicit.
The same hypothesis excludes every input on which oref0 returns before its low-glucose
check (F-30). At least two of these let insulin flow at 45 mg/dL on valid input: when the pump's
running temp disagrees with pump history, oref0 cancels it as R15 requires, so the scheduled
basal runs until the next decision (`history_mismatch_cancels_at_45`); and when the IOB
data has no `activity` field, oref0 returns an error as R13 requires, which leaves a running
temp in place (`missing_activity_keeps_temp_at_45`). R8 holds only when the prelude
succeeds.

**R9 – Predicted low suspend.** Under the same conditions, if oref0's predicted
`minGuardBG` is below `threshold`, the controller commands a zero temp (or leaves a running
zero temp in place) and issues no microbolus, whether or not BG itself is below
`threshold`, except when BG is below `threshold` and rising (`minDelta > 0`): oref0 then
skips the suspend if also IOB < −current_basal/3 and `minDelta > expectedDelta` (lines
908-911). *Sources:* as R8. *Status:* **proved in part, with a wider exception** than that
(`low_glucose_suspend_dur`, hypothesis "BG not both below `threshold` and rising"): the
theorem leaves out every case where BG is below `threshold` and rising, not only the one in
which oref0 skips the suspend; for those cases R9 is not proved. The duration and
`threshold` notes of R8 apply.

**R10 – Low eventual BG never raises insulin.** For valid input, if oref0's `eventualBG`
is below oref0's *adjusted* `min_bg`, any issued rate is at most the (sensitivity-adjusted)
basal. The adjusted `min_bg` is the profile's, changed by a temp target, lowered by autosens
when `resistance_lowers_target` is on, and raised for noisy CGM data. Between the adjusted and
the profile `min_bg`, oref0 can issue more (`r10_profile_min_bg_cex`, kernel-checked, and the
same under Node): with `min_bg` = `max_bg` = 110, `resistance_lowers_target` on and an autosens
ratio of 1.2 (test profile, BG 90 rising 3 mg/dL per 5 minutes, IOB 0), `eventualBG` 108 is
below 110 but not below the adjusted 102, and oref0 sets 1.45 U/h, above the adjusted basal of
1.1 U/h. (An earlier version of this text gave BG 100 rising 1 with 1.35 U/h; on that input
oref0 sets the adjusted basal, 1.1 U/h, so it was not a counterexample.) *Sources:* HA2010 1.1. *Status:* **proved** for finite rates,
when the prelude succeeds (`low_eventual_rate_le_basal`, stated on the adjusted `min_bg`;
`low_eventual_rate_le_basal_formula` writes the adjusted basal out as R11's formula, so a
wrong `adjustedBasal` breaks it). `eventualBG` and the adjusted `min_bg` remain oref0's own
values: nothing specifies them independently (section D).

**R11 – IOB at or above max_iob.** For valid input whose CGM data, targets, IOB and pump
history are usable (oref0's prelude succeeds; otherwise R12 and R13 apply), if
`iob ≥ max_iob` then no microbolus is issued and every finite rate set is at most the
sensitivity-adjusted basal `round_basal(current_basal × sensitivityRatio)`, where
`sensitivityRatio` comes from autosens or a temp target.
*Sources:* SR2011 1.3.16; HA2010 3.1.3, 1.1. *Status:* **proved** for finite rates set
(`iob_at_max_formula`; `iob_at_max_input` states `iob ≥ max_iob` on the input's IOB data), with the adjusted basal written out from the profile, autosens and
the target (`r11Basal`, `r11Ratio`; `adjustedBasal_r11` proves that oref0 computes it).
These two need `min_bg` and `max_bg` to be numbers. `iob_at_max_any_target` drops that
condition: when either is not a number, oref0 takes the ratio from autosens, and the formula
is the same with the target 100 (`r11Target`). On input read from JSON they are always numbers
(any other value is read as missing, and the prelude then stops with an error). The
formula for `sensitivityRatio` is transcribed from oref0 (lines 249-281), since R11 does not
fix it. Not covered: a running temp
that oref0 keeps because it is within 20 % of that basal, which can be up to about 25 %
above it (as in F-26); a cancel (rate 0, duration 0), which resumes the scheduled basal,
above the adjusted basal when the ratio is below 1 (with `skip_neutral_temps`, oref0
cancels any temp at 55 minutes past the hour, lines 924-927); and NaN rates. When the
prelude fails, for example on a CGM error, R11 does not apply: oref0 can then set the
scheduled basal, above the adjusted basal, or return an error that leaves a running temp
in place (F-30).

## C. Bad or missing data

**R12 – Error-coded or unreliable glucose.** If the glucose reading is an error code
(BG ≤ 10 or BG = 38), noisy (`noise ≥ 3`), stale (age rounded to 0.1 minute above 12
minutes, so at least 12.05 minutes old) or from the future (age rounded to 0.1 minute
below −5 minutes, so more than 5.05 minutes ahead; a reading exactly 5.05 minutes ahead has
the rounded age −5.0, passes oref0's check, and can get oref0's maximum rate: 3.5 U/h on the
test profile, checked on oref0), or flat in a way that indicates a failed sensor, then the controller does not
increase insulin: it either replaces a running temp above the scheduled basal by the
scheduled basal rounded to the pump's step (`round_basal(current_basal)`, which can be
slightly above it, F-19) for 30 minutes, replaces a running zero temp of more than 30 minutes by a
30-minute zero temp, or issues nothing; it never issues a microbolus. *Sources:* HA2010 3.1.2 ("calculator uses obsolete BG readings"); SR2011
1.3.12 (age of the BG reading); CFR862 (b)(3)(iv) (safe operation when data is
outside the specified bounds), (b)(1)(vi) (safe therapy when communication is lost).
*Status:* proved for readings that carry a date in whole milliseconds within JavaScript's date range (±8.64·10¹⁵ ms;
a later date is an invalid date in JavaScript, so such a reading counts as undated), with the
durations (`cgm_unreliable_no_increase_dur`, `cgmError_no_increase_dur`). "Flat" is oref0's own test (`cgmFlat`). Not covered: readings
without a date, which oref0 does not treat as stale (finding F-11); a `noise` that is not
a number, which counts as not noisy; and a running temp whose rate is missing, which
oref0 leaves running. The corrected version refuses undated readings and every reading more
than 5 minutes ahead (`cgm_unreliable_no_increase_fixed_dur`, docs/FIXED.md).

**R13 – Missing required inputs.** If the profile or `current_basal` is missing, the
controller returns an error and no command. Otherwise, if the CGM data is unusable, R12
applies (oref0 checks the glucose data first, and may then set a rate). Otherwise, if
`min_bg`/`max_bg`, the IOB data, its `iob`/`activity` fields, or (for an array) a second
element are missing, the controller returns an error and no command. *Sources:* CFR862
(b)(3)(iv). *Status:* **proved** (`missing_current_basal`; `missing_targets` and
`missing_iob_full`, each assuming the earlier
checks succeeded; they state that no rate and no microbolus are issued, and leave the
`duration` field unstated). "No command" means the pump keeps whatever temp is running: an error
does not cancel a running high temp (whether the surrounding loop does is outside this
work).

**R14 – Other out-of-bounds inputs.** Inputs outside the valid domain (non-numeric or
non-finite values, zero or negative sensitivity, etc.) shall not lead to an insulin
increase. *Sources:* CFR862 (b)(3)(iv). *Status:* **does not hold for oref0**: without
`max_basal` it issues 5.9 U/h where the scheduled basal is 0.9 (F-12,
`missing_max_basal_no_clamp`), and with carbs but no `lastCarbTime` a NaN rate (F-06).
`aid-lean --safe` rejects such input with an error. `safe_accepts_valid` proves that an input it accepts
satisfies `ValidInput`, has a dated glucose status and a numeric `dia`, and has no carbs without a
carb time, no COB without carbs and no noisy reading without a multiplier (F-29); its checks on the JSON files and the JSON reader are not verified.

**R15 – Pump state disagreement.** oref0's check at determine-basal.js lines 384–391:
the controller cancels the temp (rate 0, duration 0, no microbolus) if (a) microboluses are
allowed, a temp is running, and its rate differs from that of the last pump-history temp,
which started more than 10 minutes ago; or (b) a temp is running and the last pump-history
temp started more than 10 minutes ago and ended more than 5 minutes ago. oref0 measures the
age of the pump-history temp rounded to whole minutes (`Math.round`), so "more than 10
minutes" means a rounded age of at least 11, an age of 10.5 minutes or more up to double rounding (an age of 10.1
minutes does not count), and "ended more than 5 minutes ago" means the rounded age minus the
temp's duration is more than 5; the theorems state these comparisons as oref0 makes them.
*Sources:* HA2010 4.6.3 (synchronisation error between components); CFR862
(b)(3)(iii) (sharing of state information). *Status:* **proved** when the earlier input checks
pass and the profile has a finite, non-negative maximum safe basal and a positive `current_basal`,
which valid input guarantees (`history_mismatch_cancels` for (a), `history_ended_cancels` for (b)); the lemma
`stPumpHistory_error` shows that this check returns early only with a TypeError or such a
cancel. With a negative maximum (for example `max_basal: -1`, which valid input excludes),
the cancel request is clamped to that maximum: oref0's `setTempBasal(0, 0)` returns rate −1, duration 0 (checked on oref0). At low glucose this conflicts with R8 (F-30).

## D. Insulin on board

**What the dose limits depend on.** The limits of R5, R6, R9, R10 and R11 are stated
against values that oref0 computes itself: insulin on board (IOB, from `lib/iob`) and the
glucose predictions (`eventualBG`, `minGuardBG`, `minPredBG`). No theorem says these values
are right. R16 only bounds the duration of insulin action, R18 (to prove) would specify IOB,
and nothing specifies the predictions. If oref0 counts IOB too low or predicts glucose too
high, it can give more insulin than the correct values would allow, and every safety theorem
stays true, because the theorems only relate the dose to oref0's own values. For example,
R10 limits the rate when the computed `eventualBG` is below `min_bg`; if a wrong prediction
puts it above, R10 asks for nothing. The maximum rate of R1 depends on the profile only. A
review found that setting the exponential IOB curve's contribution to 0, or raising
`eventualBG` or `minGuardBG` by 100 mg/dL, leaves every safety proof building. Only concrete
checks catch it: the conformance checks against oref0, and checks that evaluate these values
on one input (`r10_profile_min_bg_cex`, added later, evaluates `eventualBG`). That evidence is
tested agreement (51 IOB test cases, 100,000 random pump histories, 100,000 random dose
decisions), not proof. F-31 is an instance in oref0 itself: without `dia`, IOB is 0.

Two more limits apply to every theorem. Division by zero gives NaN in the model where
JavaScript gives ±Infinity (DESIGN D1), and valid input can reach one (F-17); the rate
theorems cover finite rates only, so a JavaScript path through ±Infinity is not modelled.
And the hypotheses of H2, H3 and H4 hold together on at least one valid input on which
oref0 actually issues a microbolus, a zero temp or a rate (`microbolus_witness`,
`low_glucose_suspend_54_witness`, `iob_at_max_witness`, kernel-checked). The pump-model
results of `LeanAID/Time` have such a witness over many dosing cycles: `mcRun`
(`LeanAID/Conformance/MultiCycleRun.lean`) is a legal run of 24 cycles that meets every
hypothesis of `p6_delivered_sched`, `rate_envelope`, `p4b_fail_safe`, `p5_gap`,
`p1_true_age_head` and `low_glucose_pump` (`mcRun_hyps`). In it the Lean translation
sets seven positive temps, six microboluses and six zero temps, and eleven cycles meet
`LowCycle`. The cycle results are checked with `native_decide`, the configuration and the
readings by the kernel. The run was not replayed against oref0 in JavaScript.

**R16 – DIA lower bounds.** If the profile's `dia` is a number, IOB is computed with a
duration of insulin action of at least 3 h, and at least 5 h for the exponential curves.
*Sources:* SR2011 1.3.11; HA2010 3.1.3. *Status:* **proved** (`curveSetup_dia`). If `dia` is
missing or not a number, the duration is NaN and oref0 computes IOB 0 for every dose
(**finding F-31**, `iobTotal_no_dia`); neither the validity check nor `aid-lean --safe`
covered this before F-31, and `--safe` now refuses such a profile.

**R17 – IOB of a single dose.** For a single non-negative dose, IOB is between 0 and the
dose, equals the dose at the time of delivery, and is 0 once DIA has elapsed.
*Sources:* HA2010 3.1.3. *Status:* **partly proved, partly false**: bilinear IOB equals the
dose at t = 0 and is 0 after DIA (`bilinear_at_zero`, `bilinear_after_dia`), but it is
**not** always ≥ 0 (finding F-10, `bilinear_negative`). For the exponential curves (the
default), a dose contributes 0 once `minsAgo` reaches `dia × 60` (`exponential_after_dia`);
that exponential IOB is between 0 and the dose before then is not proved (it depends on the
error of the `exp` approximation, D5). Original plan: (bilinear curve: M5/M6; exponential curve:
M8 with the proved bound on the `exp` approximation).

**R18 – IOB agrees with its specification.** Computed IOB equals the sum of the per-dose
contributions of the curve in use, rounded once to 0.001 U after summing (as oref0 does), so
it is not the sum of the doses' separately rounded IOBs: ten 1 U boluses 177 minutes old on
the 3 h bilinear curve report −0.002 U together while each alone reports 0 (checked on oref0); each contribution equals the dose at delivery and is 0
once DIA has elapsed. Contributions are non-negative only for the exponential curves: the
bilinear curve dips below 0 (F-10, `bilinear_negative`). *Sources:* HA2010 3.1.3. *Status:* to prove
(stretch, M8).

**R19 – Suspended time delivers nothing.** With `suspend_zeros_iob` set, a pump
suspension counts as a zero temp: basal IOB for that period is computed as if 0 U/h were
delivered, which makes it negative relative to the scheduled basal. *Sources:* SR2011 1.8.2.
*Status:* does not hold for oref0 (F-32): a suspension that is still going on does not cut
the part of a temp that starts after a basal schedule change, and that part is counted as
delivered. The iob tests IOB-15 to IOB-20 agree with oref0 and have no schedule change
during a suspension.

## E. Behaviour over time (stretch, M9)

**R20 – Bounded delivery.** Over any window of 5-minute cycles, the insulin delivered is
bounded by the limits of R1 and R5 and the SMB interval. (The insulin commanded is not bounded
the same way: a command can be lost or rejected, below.) *Sources:* HA2010 1.1, 2.14. *Status:* **proved in
part**, for insulin delivered in the pump model of `LeanAID/Time` (`p6_delivered_sched`),
not for every command issued (in the model a lost command delivers nothing and a rejected
one leaves the previous temp running): basal plus microbolus
insulin in a window is bounded by the schedule cap times the window length plus the
microbolus cap times the number of microboluses in the window; that number is bounded in turn
through the SMB interval (`p6_bolus`). This holds if the temp running at the start is within
the cap, and relies on the model's pump rejecting NaN or out-of-range commands (it accepts temp
durations of 0 or 30 to 120 minutes, the range oref0 issues, `issued_temp_ok`; real pumps
accept up to 24 hours). The model leaves out hand-set temps, profile
changes during a run, and an autotuned profile that differs from the pump's schedule
(`LeanAID/Time/System.lean`).

**R21 – No stacking.** Repeated cycles never issue a microbolus that takes net IOB
(including the negative IOB of low temps) above `max_iob`. The IOB of microboluses alone can
exceed `max_iob` (F-21, `i2_fails`).
*Sources:* SR2011 1.3.16; HA2010 3.1.3. *Status:* to prove (stretch).

## F. Engineering requirements

**R22 – Determinism.** The decision is a pure function of its inputs, including the
current time, so every decision can be replayed for audit. *Sources:* CFR862 (b)(4)
(record of critical events). *Status:* by construction (the core is a pure Lean
function; `scripts/check.sh` rejects escape hatches).

**R23 – Faithfulness.** On oref0's own tests and on random inputs, `aid-lean`
produces the same decision as oref0. This counts as one requirement: the test suites,
random comparisons and simulations are its evidence, not separate specifications (decided
2026-12-22, after a review asked). *Sources:* CFR862 (b)(2)(iii) (controls
validated in the final design). *Status:* tested, not proved: 148/148 oref0 test calls
(conformance), 100,000 random inputs with identical output (seed 7; about 9 % of them
violate V5, because the generator's repair of V5 does not cover every case), and 220,608
virtual-patient decisions. The random and virtual-patient inputs have no `null` or wrongly
typed value, where `aid-lean` and oref0 can differ (DESIGN D4; `--safe` refuses such input).
One of oref0's own tests (DB-66) passes `current_basal_safety_multiplier: null`; the test
data reads it as missing, and oref0 treats `null` there as missing too (`basal-set-temp.js`
line 13), so the decision is the same. Agreement on these inputs does not cover every
input: a meal dated two hours ahead gives different prediction curves (D1, F-17).

## G. Out of scope

| topic | source | reason |
|---|---|---|
| Alarms, alerts, reminders | SR2011 §3 | not part of the dose decision (pump / app) |
| Reservoir, occlusion, air in line, priming | SR2011 1.1, 1.4–1.6; CFR880 (b)(1)(ii) | pump hardware |
| Secure pairing and transmission | CFR862 (b)(3)(i)–(ii); CFR880 (b)(3) | communication layer, not the algorithm |
| Logging of critical events | CFR862 (b)(4) | app; R22 makes replay possible |
| Clinical performance, human factors, labelling | CFR862 (b)(1)(i)–(ii), (b)(7)–(8) | require clinical evidence; simulation (M11) is not evidence |
| Bolus calculator and food database | SR2011 1.3.9–1.3.22; HA2010 3.1.1 | oref0 does not recommend manual boluses |
| Clock correctness | HA2010 4.6.1–4.6.2; SR2011 3.3.1 | the clock is an input; R12 covers readings whose time is implausible |
| Autosens and autotune | out of scope | their outputs are inputs here (`sensitivityRatio`) |

## Status summary

Counted by `scripts/report.js` (`docs/numbers.json`, `rules`); each status is the one given
with the rule above.
- **Proved**, with the conditions stated: R1, R2, R4, R6, R8, R10, R11, R13, R15, R16
- **Proved in part**: R5, R7, R9, R12, R17, R20 (R17's lower bound fails for the bilinear
  curve, F-10; its other parts are proved for that curve, and the exponential curves are not
  bounded yet)
- **Does not hold** for oref0 (findings): R3, R14, R19
- **To prove or to test**: R18, R21
- **By construction or by testing**: R22, R23

"Proved" still means: for valid input, with the conditions stated with the rule, and about
the decision the Lean translation returns, not about insulin delivered. R6 is proved up to
double rounding (an excess of at most (`max_iob` − `iob`)/2⁴⁴ + 2⁻⁷⁹ U, below 6·10⁻¹⁴ of the
room left under `max_iob`). R7 is proved for the age rounded to
0.1 minute, so a gap up to 0.05 minutes shorter can pass; R9 leaves out every case where BG
is below the threshold and rising.

