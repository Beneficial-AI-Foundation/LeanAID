# Traceability

Source → requirement → theorem → test or simulation scenario.
CFR862 (b)(2)(iii) asks for "a traceability analysis demonstrating that all hazards are
adequately controlled"; this table is the algorithm-level part of such an analysis. The requirements are adapted from
the cited sources (see REQUIREMENTS), and each row names what is proved, tested or open; the
table is not a regulatory submission and does not show that the hazards are controlled.

Theorem names refer to `LeanAID/Proofs/*.lean`. Status: **proved** (checked by
`lake build`, no `sorry`, standard axioms only), **planned**, **tested**, **finding**
(oref0 does not satisfy the requirement as written; see `docs/FINDINGS.md`).

| source | requirement | theorem | tests / scenarios | status |
|---|---|---|---|---|
| SR2011 1.2.5; HA2010 1.1, 2.14; CFR880 (b)(7)(ii) | R1 temp basal ceiling | `rate_le_maxSafeBasal_formula` (R1's formula written out; `getMaxSafeBasal_r1`), `rate_le_maxSafeBasal_of_grid` (with the formula: `rate_le_maxSafeBasal_of_grid_formula`), `setTempBasal_rate_bound` | DB-18, DB-65–68, STB-05–07, STB-09–10 | proved for finite issued rates, up to half a pump increment; findings F-04, F-06 (NaN rate), F-26, F-27 (a running temp can be left above the cap); a kept temp is at most 1.25 × round_basal(maxSafeBasal) + 0.05 U/h (plus rounding of relative size 2^-30) unless the running temp meets the high-BG keep condition, which is not required to be the branch taken (`kept_temp_bound`, `kept_temp_example`), which is bounded by insulin, not by rate (F-27) |
| SR2011 1.7.1, 1.2.1 | R2 no negative rate | `rate_le_maxSafeBasal_formula` (0 ≤ r) | STB-08 | proved for finite rates (NaN rates: F-06, and F-29 on valid input) |
| SR2011 1.2.1; CFR880 (b)(7)(ii) | R3 rounding | `rate_can_exceed_maxSafeBasal`, `roundBasal_overshoot_step` (half of the pump step that applies), `roundBasal_overshoot`, `roundBasal_monotone` | DB-01–05, DB-68–70 | finding F-04; strongest true version proved |
| SR2011 1.2.5 | R4 duration | `Time.issued_temp_ok` | DB-08, DB-14 | proved for valid input and finite durations (0 or 30–120 min; 0 or 30 unless the rate is 0, when the rate is finite); NaN durations occur on valid input (F-23) |
| SR2011 1.3.1, 1.3.2 | R5 microbolus limits | `microbolus_limits_formula` (`smbMaxBolus_r5`), `microbolus_le_half_insulinReq`, `microbolus_increment` | none in oref0's suite (F-01) | partly proved, up to double rounding: u > 0, u ≤ maxBolus, u ≤ half of insulinReq, u a whole number of bolus increments as computed in doubles; maxBolus unbounded |
| SR2011 1.3.16; HA2010 3.1.3 | R6 microbolus ≤ max_iob | `microbolus_limits_formula` | none in oref0's suite (F-01) | proved up to double rounding (iob + u ≤ max_iob) |
| SR2011 1.3.5 | R7 microbolus spacing | `microbolus_limits_formula` (`smbInterval_r7`, `lastBolusAge_r7`) | none in oref0's suite (F-01) | proved in part: for the age rounded to 0.1 min (lastBolusAge > SMBInterval); actual gap > SMBInterval − 0.05 min up to double rounding (with a fractional-millisecond last-bolus time a gap a few 10⁻¹⁶ min shorter passes; `Time.gap_of_age` states the bound with its rounding terms; `Time.p5_gap` for legal runs of the pump model in `LeanAID/Time`) |
| HA2010 1.1; SR2011 1.3.14 | R8 low glucose suspend | `low_glucose_suspend_dur`; at an absolute level `low_glucose_suspend_54` (BG < 54 when `min_bg` ≥ 69, F-28, F-29) | DB-23–25 | proved, relative to oref0's threshold (from `min_bg`, not bounded by valid input); zero temp of 30–120 min or NaN duration (F-23); flat data excluded (F-18); only when the prelude succeeds: a pump/history mismatch cancels the zero temp and a missing IOB field leaves a running temp (F-30) |
| HA2010 1.1 | R9 predicted low suspend | `low_glucose_suspend_dur` | none in oref0's suite (F-01) | proved in part: every case with BG below threshold and rising is left out (oref0 skips the suspend in only some of them); R8's notes apply |
| HA2010 1.1 | R10 low eventualBG | `low_eventual_rate_le_basal`, `low_eventual_rate_le_basal_formula`, `r10_profile_min_bg_cex` | DB-08, 13, 14, 26–28, 34, 64 | proved for finite rates, when the prelude succeeds, for eventualBG below oref0's *adjusted* `min_bg`; on the profile's `min_bg` it is false (`r10_profile_min_bg_cex`) |
| SR2011 1.3.16; HA2010 3.1.3 | R11 IOB ≥ max_iob | `iob_at_max_formula` (`adjustedBasal_r11`; `iob_at_max_input` with iob read from the input, `iob_at_max_any_target` also for targets that are not numbers) | DB-22 | proved for finite rates set, when the prelude succeeds; a running temp kept up to about 25 % above the adjusted basal, and a cancel resuming the scheduled basal, are not covered; an early error leaves a running temp (F-30) |
| HA2010 3.1.2; SR2011 1.3.12; CFR862 (b)(3)(iv), (b)(1)(vi) | R12 unreliable glucose | `cgm_unreliable_no_increase_dur` (independent hypotheses), `cgmError_no_increase_dur` | DB-44, DB-45 | proved for dated readings, stale from 12.05 min (oref0 rounds the age); **undated readings not covered, finding F-11** (`undated_glucose_max_rate`); a non-numeric noise counts as not noisy |
| CFR862 (b)(3)(iv) | R13 missing inputs → error | `missing_current_basal`, `missing_targets`, `missing_iob_full` | DB-43, DB-46, DB-47 | proved; targets and IOB only when the CGM data is usable (otherwise R12 applies); an error leaves any running temp in place |
| CFR862 (b)(3)(iv) | R14 other out-of-bounds input | `missing_max_basal_no_clamp` (finding) | differential tests on invalid input (M10) | does not hold for oref0: finding F-12 (no cap without `max_basal`: 5.9 U/h); F-06 (rate NaN); `aid-lean --safe` refuses inputs outside the valid domain; its checks on the decided input are proved (`safe_accepts_valid`), its checks on the JSON files and the reader are not |
| HA2010 4.6.3; CFR862 (b)(3)(iii) | R15 pump state disagreement | `history_mismatch_cancels` (rate differs), `history_ended_cancels` (history temp ended); lemma `stPumpHistory_error` | none in oref0's suite | proved when the earlier input checks pass (finite, non-negative maximum safe basal and positive `current_basal`, as valid input gives; with `max_basal: -1` oref0 returns rate −1), with the history temp's age rounded to whole minutes as oref0 does (more than 10 means 10.5 min or more); conflicts with R8 at low glucose (F-30) |
| SR2011 1.3.11; HA2010 3.1.3 | R16 DIA lower bounds | `curveSetup_dia`; `iobTotal_no_dia` | IOB-08 | proved when `dia` is a number; without it IOB is 0 (**finding F-31**), which `--safe` now refuses |
| HA2010 3.1.3 | R17 IOB of one dose | `bilinear_at_zero`, `bilinear_after_dia`, `bilinear_negative`, `exponential_after_dia` | IOB-01–07 | partly proved, partly false (F-10); exponential IOB in [0, dose] not proved |
| HA2010 3.1.3 | R18 IOB = specification | (M8) | IOB-10–26 | planned (stretch); the bilinear curve dips below 0 (F-10, `bilinear_negative`) |
| SR2011 1.8.2 | R19 suspended time | — | IOB-15–20; `scripts/findings/f32.js` | does not hold for oref0 (F-32) |
| HA2010 1.1, 2.14 | R20 bounded delivery | `Time.p6_delivered_sched`, with `Time.p6_bolus` for the number of microboluses | simulation (M11); `Time.MultiRun.mcRun_R20`, a 24-cycle run that meets every hypothesis | proved in part, in the pump model (start within the cap; no hand-set temps or profile changes; the model's pump rejects NaN commands) |
| SR2011 1.3.16 | R21 no stacking | (M9) | simulation (M11) | planned (stretch); for net IOB: microbolus IOB alone can exceed `max_iob` (F-21) |
| CFR862 (b)(4) | R22 determinism | by construction | `scripts/check.sh` | `scripts/check.sh` passes |
| CFR862 (b)(2)(iii) | R23 faithfulness | `Conformance.Checks` (native_decide) | conformance (M4), difftest (M10), simulation (M11) | tested: 148/148 oref0 test calls, including 51/51 iob; 100,000 random cases; all small suites |

## The corrected version (`LeanAID/Fixed`)

The table above is about the faithful translation. These rows are about the corrected version
(`aid-lean --fixed`); theorem names refer to `LeanAID/Fixed/Proofs/*.lean`, and the limits of
each are in `docs/FIXED.md`. "Nothing else changed" compares with the faithful translation and
is proved by `determineBasalFixed_eq` and `generateFixed_eq`. Every fix is also a patch to
oref0's JavaScript, compared with `aid-lean --fixed` by `scripts/difftest/targeted.js --fixed`
and `run.js --fixed`.

| finding | requirement | theorem | tests | status |
|---|---|---|---|---|
| F-04 rounding above the cap | R1, R3 | `rate_le_maxSafeBasal_fixed_formula` | `findings.jsonl`, 100,000 random cases | proved for finite issued rates, with no rounding allowance; a temp left running can still be above the cap (F-26, F-27) |
| F-11 undated reading, or one 5 to 5.05 minutes ahead | R12 | `cgm_unreliable_no_increase_fixed_dur`, `f11_fixed_dur`, `cgmStaleF11_future` | `findings.jsonl` | proved; at low glucose such a reading gets no zero temp |
| F-12 missing maximum basal | R14 | `missing_max_basal_fixed`, `f12_fixed` | `findings.jsonl` | proved: no microbolus and no finite rate above `current_basal`; a rate of at least 0 is not stated |
| F-23 suspend with a NaN duration | R4, R8, R9 | `low_glucose_suspend_fixed` | `findings.jsonl` | proved, relative to oref0's threshold (F-28 to F-30 are not covered) |
| F-24 dropped insulin at schedule changes | R18 | `generateFixed_eq` and the theorems of `Fixed/Proofs/SplitTimespan.lean` | random pump histories | proved with the limits in `docs/FIXED.md`; not a proof that IOB is right |
