import LeanAID.Fixed.Undated
import LeanAID.Proofs.Findings

/-!
# F-11: theorems about the fixed staleness check

* `determineBasalF11_eq` (**nothing else changed**): without the trigger, that is, when the
  corrected check and oref0's agree on the reading, the fixed result is oref0's result. No
  other hypothesis.
* `cgmStaleF11_undated`, `cgmStaleF11_future`: the corrected check refuses every undated
  reading and every reading more than 5 minutes in the future (whole milliseconds).
* `f11_fixed_dur` (**the fix works**): with the trigger, the fixed version never
  gives a microbolus and never raises the rate above `round_basal(current_basal)`: it replaces a
  running temp above `round_basal(current_basal)` by that rate for 30 minutes, shortens a
  long zero temp to 30 minutes, or issues nothing (`CgmSafe`).
* `f11_example`: on the input of `undated_glucose_max_rate`, where oref0 issues its maximum
  of 3.5 U/h, the fixed version issues nothing; `f11_future_example`: the same for a reading
  5.05 minutes in the future.
-/

namespace LeanAID.Fixed

open LeanAID LeanAID.Proofs JsNum

/-- A reading that oref0's check refuses is refused by the corrected check. -/
theorem cgmStaleF11_of_stale {now : JsNum} {g : GluVals} (h : cgmStale g = true) : cgmStaleF11 now g = true := by
  unfold cgmStale at h; unfold cgmStaleF11
  cases ha : g.minAgo with
  | nan => rw [ha] at h; simp [JsNum.gt, JsNum.lt] at h
  | fin a =>
    rw [ha] at h
    simp only [ofNat_eq, fin_neg, le_fin, ge_fin, gt_fin, lt_fin, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with h | h
    · have : ¬ a ≤ 12 := by grind
      simp [this]
    · have : ¬ -5 ≤ a := by grind
      simp [this]

/-- Without the trigger, the corrected check is oref0's. -/
theorem cgmStaleF11_of_not_trigger {inp : DBInputs} (h : ¬ TriggerF11 inp) {gs : GlucoseStatus}
    (hgs : inp.glucose_status = some gs) :
    cgmStaleF11 (.fin inp.clock.now) (gluVals (.fin inp.clock.now) gs) = cgmStale (gluVals (.fin inp.clock.now) gs) := by
  unfold TriggerF11 triggerF11 at h
  rw [hgs] at h
  simp only at h
  cases hs : cgmStale (gluVals (.fin inp.clock.now) gs) with
  | true => exact cgmStaleF11_of_stale hs
  | false => simpa [hs] using h

/-- Without the trigger, the fixed glucose stage is oref0's. -/
theorem stGlucoseF11_eq {inp : DBInputs} (h : ¬ TriggerF11 inp) (p : Profile) :
    stGlucoseF11 inp p = stGlucose inp p := by
  unfold stGlucoseF11 stGlucose
  cases hgs : inp.glucose_status with
  | none => rfl
  | some gs =>
    simp only
    have hs := cgmStaleF11_of_not_trigger h hgs
    have he : cgmErrorF11 (.fin inp.clock.now) (gluVals (.fin inp.clock.now) gs) = cgmError (gluVals (.fin inp.clock.now) gs) := by
      unfold cgmErrorF11 cgmError; rw [hs]
    have hreason : cgmReasonF11 inp.clock (gluVals (.fin inp.clock.now) gs) = cgmReason inp.clock (gluVals (.fin inp.clock.now) gs) := by
      unfold cgmReasonF11 cgmReason; simp only [hs]
    have hr : cgmResultF11 inp p (gluVals (.fin inp.clock.now) gs) = cgmResult inp p (gluVals (.fin inp.clock.now) gs) := by
      unfold cgmResultF11 cgmResult
      simp only [hreason]
      rfl
    rw [he, hr]

/-- Without the trigger, the fixed prelude is oref0's. -/
theorem dbPreludeF11_eq {inp : DBInputs} (h : ¬ TriggerF11 inp) : dbPreludeF11 inp = dbPrelude inp := by
  unfold dbPreludeF11 dbPrelude
  simp only [stGlucoseF11_eq h]

/-- **F-11, nothing else changed.** Without the trigger, the fixed result is oref0's result. -/
theorem determineBasalF11_eq (inp : DBInputs) (h : ¬ TriggerF11 inp) :
    determineBasalF11 inp = determineBasal inp := by
  unfold determineBasalF11 determineBasal
  rw [dbPreludeF11_eq h]
  rfl

/-- An undated reading is refused by the corrected check. -/
theorem cgmStaleF11_undated {t : JsNum} {now : Rat} {gs : GlucoseStatus} (h : DateFmt.timeClip gs.date.js = .nan) :
    cgmStaleF11 t (gluVals (.fin now) gs) = true := by
  unfold cgmStaleF11 gluVals
  simp [h, rnd, JsNum.round]

/-- A reading more than 5 minutes in the future is refused by the corrected check. `now` and
    `n` are whole milliseconds, and `n` is the reading's date after JavaScript's clipping. -/
theorem cgmStaleF11_future {now n : Int} {gs : GlucoseStatus}
    (hc : DateFmt.timeClip gs.date.js = .fin (n : Rat)) (h : ((now - n : Int) : Rat) / 60000 < -5) :
    cgmStaleF11 (.fin now) (gluVals (.fin now) gs) = true := by
  have hz : (now : Rat) - (n : Rat) = ((now - n : Int) : Rat) := by push_cast; rfl
  have hage : ageMinF11 (.fin now) (gluVals (.fin now) gs) =
      .fin (Binary64.rd (Binary64.rd (Binary64.rd ((now - n : Int) : Rat) / 60) / 1000)) := by
    unfold ageMinF11 gluVals
    simp only [hc, JsNum.fin_sub]
    rw [show (60 : JsNum) = .fin 60 from rfl, show (1000 : JsNum) = .fin 1000 from rfl,
      JsNum.fin_div (by decide), JsNum.fin_div (by decide), hz]
  generalize now - n = z at h hage
  -- z ≤ -300001 ms, and the age is monotone in z
  have hz' : (z : Rat) ≤ ((-300001 : Int) : Rat) := by
    have h1 : (z : Rat) < (-5 : Rat) * 60000 := (Rat.div_lt_iff (by decide)).mp h
    have e : (-5 : Rat) * 60000 = ((-300000 : Int) : Rat) := by decide +kernel
    rw [e] at h1
    have : z < -300000 := Rat.intCast_lt_intCast.mp h1
    exact Rat.intCast_le_intCast.mpr (show z ≤ -300001 by omega)
  have hm : Binary64.rd (Binary64.rd (Binary64.rd (z : Rat) / 60) / 1000) ≤
      Binary64.rd (Binary64.rd (Binary64.rd ((-300001 : Int) : Rat) / 60) / 1000) := by
    apply Binary64.rd_mono; apply div_le_div_of_le (by decide)
    apply Binary64.rd_mono; apply div_le_div_of_le (by decide)
    exact Binary64.rd_mono hz'
  have k : Binary64.rd (Binary64.rd (Binary64.rd ((-300001 : Int) : Rat) / 60) / 1000) < -5 := by
    decide +kernel
  unfold cgmStaleF11
  rw [hage]
  generalize Binary64.rd (Binary64.rd (Binary64.rd (z : Rat) / 60) / 1000) = a at hm
  have hlt : ¬ -5 ≤ a := by grind
  have hf : (JsNum.fin a ≥ʲ (-5)) = false := by
    show (JsNum.fin a ≥ʲ JsNum.fin (-5)) = false
    simp only [ge_fin, decide_eq_false_iff_not]; exact hlt
  rw [hf]; simp

/-- An undated reading is a trigger. -/
theorem triggerF11_undated {inp : DBInputs} {gs : GlucoseStatus} (hgs : inp.glucose_status = some gs)
    (h : DateFmt.timeClip gs.date.js = .nan) : TriggerF11 inp := by
  unfold TriggerF11 triggerF11
  rw [hgs]
  simp only [cgmStaleF11_undated h, Bool.true_and]
  simp [cgmStale, gluVals, h, rnd, JsNum.round]

/-- When the corrected check refuses the reading, `determineBasalF11` returns the
    stale-data result. -/
theorem determineBasalF11_stale {inp : DBInputs} {p : Profile} {gs : GlucoseStatus}
    (hp : inp.profile = some p) (hcb : p.current_basal.isSome) (hgs : inp.glucose_status = some gs)
    (hs : cgmStaleF11 (.fin inp.clock.now) (gluVals (.fin inp.clock.now) gs) = true) :
    determineBasalF11 inp = cgmResultF11 inp p (gluVals (.fin inp.clock.now) gs) := by
  have hne : p.current_basal ≠ none := by intro h; simp [h] at hcb
  have h1 : stProfile inp = .ok p := by simp [stProfile, hp, hne]
  have herr : cgmErrorF11 (.fin inp.clock.now) (gluVals (.fin inp.clock.now) gs) = true := by
    unfold cgmErrorF11; rw [hs]; simp
  have h2 : stGlucoseF11 inp p = .error (cgmResultF11 inp p (gluVals (.fin inp.clock.now) gs)) := by
    simp [stGlucoseF11, hgs, herr]
  unfold determineBasalF11 dbPreludeF11
  simp [h1, h2, bind, Except.bind]

/-- With the trigger there is a glucose status, and the corrected check refuses it. -/
theorem triggerF11_stale {inp : DBInputs} (ht : TriggerF11 inp) :
    ∃ gs, inp.glucose_status = some gs ∧
      cgmStaleF11 (.fin inp.clock.now) (gluVals (.fin inp.clock.now) gs) = true := by
  unfold TriggerF11 triggerF11 at ht
  cases hgs : inp.glucose_status with
  | none => rw [hgs] at ht; cases ht
  | some gs =>
    rw [hgs] at ht
    simp only [Bool.and_eq_true] at ht
    exact ⟨gs, rfl, ht.1⟩

/-- With the trigger, `determineBasalF11` returns the stale-data result. -/
theorem determineBasalF11_trigger {inp : DBInputs} (ht : TriggerF11 inp) {p : Profile}
    (hp : inp.profile = some p) (hcb : p.current_basal.isSome) :
    ∃ gs, inp.glucose_status = some gs ∧
      determineBasalF11 inp = cgmResultF11 inp p (gluVals (.fin inp.clock.now) gs) := by
  obtain ⟨gs, hgs, hs⟩ := triggerF11_stale ht
  exact ⟨gs, hgs, determineBasalF11_stale hp hcb hgs hs⟩

/-- The corrected stale-data result satisfies `CgmSafe` (durations included). -/
theorem cgmResultF11_safe (inp : DBInputs) (p : Profile) (g : GluVals) :
    CgmSafe inp p (cgmResultF11 inp p g) := by
  unfold CgmSafe cgmResultF11
  cases hct : inp.currenttemp with
  | none => exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, by simp⟩)⟩
  | some ct =>
    simp only
    by_cases h1 : (ct.rate.js >ʲ profileCurrentBasal p) = true
    · rw [if_pos h1]; exact ⟨rfl, Or.inl ⟨ct, rfl, h1, rfl, rfl⟩⟩
    · rw [if_neg h1]
      have h1' : (ct.rate.js >ʲ profileCurrentBasal p) = false := by simpa using h1
      by_cases h2 : (ct.rate.js =ʲ 0 && ct.duration.js >ʲ 30) = true
      · rw [if_pos h2]
        simp only [Bool.and_eq_true] at h2
        exact ⟨rfl, Or.inr (Or.inl ⟨ct, rfl, h1', h2.1, h2.2, rfl, rfl⟩)⟩
      · rw [if_neg h2]
        have h2' : (ct.rate.js =ʲ 0 && ct.duration.js >ʲ 30) = false := by simpa using h2
        refine ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)⟩
        intro ct' hct'; cases hct'; exact ⟨h1', h2'⟩

/-- **F-11, the fix works, with durations.** With the trigger (an undated reading, or
    one more than 5 minutes in the future that oref0 uses) and a profile with `current_basal`, the result
    satisfies `CgmSafe`: a temp above `round_basal(current_basal)` is replaced by that rate for 30 minutes, a long
    zero temp is shortened to 30 minutes (not cancelled), or nothing is issued.
    (A statement about the rates alone would also be satisfied by a cancel.) -/
theorem f11_fixed_dur {inp : DBInputs} (ht : TriggerF11 inp) {p : Profile}
    (hp : inp.profile = some p) (hcb : p.current_basal.isSome) :
    CgmSafe inp p (determineBasalF11 inp) := by
  obtain ⟨gs, -, e⟩ := determineBasalF11_trigger ht hp hcb
  rw [e]; exact cgmResultF11_safe inp p _

/-- On the F-11 input of `undated_glucose_max_rate` (BG 250 and rising, no date), oref0
    issues its maximum of 3.5 U/h; the trigger holds and the fixed version issues no rate
    (the running temp, rate 0, is not above the basal). -/
theorem f11_example :
    let base : DBInputs :=
      { glucose_status := some { glucose := some 250, delta := some 5, short_avgdelta := some 5, long_avgdelta := some 5 }
        currenttemp := some { duration := some 0, rate := some 0, temp := some "absolute" },
        iob_data := some (.single { iob := some 0, activity := some 0 }),
        profile := some reviewProfile, autosens_data := some { ratio := some 1 }, meal_data := some {},
        clock := { now := 1795003200000 } }
    TriggerF11 base ∧ (determineBasal base).rate = some 3.5 ∧ (determineBasalF11 base).rate = none ∧
      (determineBasalF11 base).units = none := by
  decide +kernel

/-- The same input with a reading dated 303000 ms (5.05 minutes) in the future: its rounded
    age is -5, so oref0 uses it and issues 3.5 U/h; the fixed version issues nothing. At
    exactly 5 minutes the trigger does not hold. -/
theorem f11_future_example :
    let base : Rat → DBInputs := fun d =>
      { glucose_status := some { glucose := some 250, delta := some 5, short_avgdelta := some 5, long_avgdelta := some 5, date := some (.fin d) }
        currenttemp := some { duration := some 0, rate := some 0, temp := some "absolute" },
        iob_data := some (.single { iob := some 0, activity := some 0 }),
        profile := some reviewProfile, autosens_data := some { ratio := some 1 }, meal_data := some {},
        clock := { now := 1795003200000 } }
    TriggerF11 (base 1795003503000) ∧ (determineBasal (base 1795003503000)).rate = some 3.5 ∧
      (determineBasalF11 (base 1795003503000)).rate = none ∧
      (determineBasalF11 (base 1795003503000)).units = none ∧ ¬ TriggerF11 (base 1795003500000) := by
  decide +kernel

end LeanAID.Fixed
