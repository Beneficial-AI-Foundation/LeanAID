/-
  LeanAID.Proofs.Findings — proofs of findings F-11 (undated glucose) and F-12 (missing
  max_basal) on the faithful transcription, and the test profile they use.
-/
import LeanAID.Proofs.Hypo
import LeanAID.Spec.ValidCheck

namespace LeanAID.Proofs

open JsNum

/-- The test-file profile of oref0's determine-basal tests. -/
def reviewProfile : Profile :=
  { max_iob := some 2.5, dia := some 3, current_basal := some 0.9, max_daily_basal := some 1.3,
    max_basal := some 3.5, max_bg := some 120, min_bg := some 110, sens := some 40, carb_ratio := some 10 }

/-! ### F-11: undated glucose disables the staleness check -/

/-- A reading without a `date` is never considered stale or from the future:
    `minAgo` is NaN and both comparisons are false (determine-basal.js 149-150, 187). -/
theorem undated_never_stale (now : JsNum) (gs : GlucoseStatus) (h : gs.date = none) :
    cgmStale (gluVals now gs) = false := by
  simp [cgmStale, gluVals, h, DateFmt.timeClip, rnd, JsNum.round]

/-- **F-11.** BG 250 mg/dL and rising, with no `date` on the glucose reading: oref0
    (and the faithful transcription) issues the maximum temp basal, 3.5 U/h for 30
    minutes, however old the reading actually is. With a `date` 60 minutes old the
    same input is refused as stale. -/
theorem undated_glucose_max_rate :
    let base : DBInputs :=
      { glucose_status := some { glucose := some 250, delta := some 5, short_avgdelta := some 5, long_avgdelta := some 5 }
        currenttemp := some { duration := some 0, rate := some 0, temp := some "absolute" },
        iob_data := some (.single { iob := some 0, activity := some 0 }),
        profile := some reviewProfile, autosens_data := some { ratio := some 1 }, meal_data := some {},
        clock := { now := 1795003200000 } }
    (determineBasal base).rate = some 3.5 ∧ (determineBasal base).duration = some 30 ∧
    (determineBasal { base with glucose_status := some { glucose := some 250, delta := some 5, short_avgdelta := some 5, long_avgdelta := some 5, date := some (.fin (1795003200000 - 3600000)) } }).rate = none := by
  decide +kernel

/-! ### F-12: missing `max_basal` disables the clamp -/

/-- **F-12.** Without `max_basal` and `max_daily_basal`, `maxSafeBasal` is NaN, the
    clamp in `setTempBasal` never fires (comparisons with NaN are false), and oref0
    issues 5.9 U/h for `current_basal` 0.9 (BG 300 and rising). `aid-lean --safe`
    refuses this input (`validInputB` is false). -/
theorem missing_max_basal_no_clamp :
    let inp : DBInputs :=
      { glucose_status := some { glucose := some 300, delta := some 5, short_avgdelta := some 5, long_avgdelta := some 5, date := some (.fin 1795003200000) }
        currenttemp := some { duration := some 0, rate := some 0, temp := some "absolute" },
        iob_data := some (.single { iob := some 0, activity := some 0 }),
        profile := some { reviewProfile with max_basal := none, max_daily_basal := none },
        autosens_data := some { ratio := some 1 }, meal_data := some {}, clock := { now := 1795003200000 } }
    getMaxSafeBasal { reviewProfile with max_basal := none, max_daily_basal := none } = .nan ∧
    (determineBasal inp).rate = some 5.9 ∧ validInputB inp = false := by
  decide +kernel

/-! ### F-27: a running temp far above the cap can be left running -/

/-- **F-27.** Test profile (`maxSafeBasal` 3.5 U/h), BG 300 and rising, IOB 0, an
    8 U/h temp running with 30 minutes left: the input is valid (`validInputB`), and
    oref0 issues no rate and no error, so the 8 U/h temp keeps running. The high-BG
    branch keeps any running temp at or above the request with more than 5 minutes left
    unless its remaining insulin above basal is at least twice `insulinReq`
    (determine-basal.js 1169-1183); the rate itself is not compared with `maxSafeBasal`. -/
theorem kept_temp_above_cap :
    let inp : DBInputs :=
      { glucose_status := some { glucose := some 300, delta := some 10, short_avgdelta := some 10, long_avgdelta := some 10, date := some (.fin 1795003200000) }
        currenttemp := some { duration := some 30, rate := some 8, temp := some "absolute" },
        iob_data := some (.single { iob := some 0, activity := some 0 }),
        profile := some reviewProfile, autosens_data := some { ratio := some 1 }, meal_data := some {},
        clock := { now := 1795003200000 } }
    validInputB inp = true ∧ getMaxSafeBasal reviewProfile = .fin (7/2) ∧
    (determineBasal inp).rate = none ∧ (determineBasal inp).units = none ∧
    (determineBasal inp).error = none := by
  decide +kernel

end LeanAID.Proofs
