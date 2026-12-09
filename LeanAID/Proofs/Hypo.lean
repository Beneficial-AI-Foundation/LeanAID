/-
  LeanAID.Proofs.Hypo — bad data (H5) and low glucose suspend (H3).
-/
import LeanAID.Proofs.Safety

namespace LeanAID.Proofs

open JsNum

/-! ### H5: unreliable or missing data -/

/-- When the CGM data is unusable, `determine_basal` returns the CGM-error result. -/
theorem determineBasal_cgmError {inp : DBInputs} {p : Profile} {gs : GlucoseStatus}
    (hp : inp.profile = some p) (hcb : p.current_basal.isSome) (hgs : inp.glucose_status = some gs)
    (herr : cgmError (gluVals (.fin inp.clock.now) gs) = true) :
    determineBasal inp = cgmResult inp p (gluVals (.fin inp.clock.now) gs) := by
  have hne : p.current_basal ≠ none := by intro h; simp [h] at hcb
  have h1 : stProfile inp = .ok p := by simp [stProfile, hp, hne]
  have h2 : stGlucose inp p = .error (cgmResult inp p (gluVals (.fin inp.clock.now) gs)) := by
    simp [stGlucose, hgs, herr]
  unfold determineBasal dbPrelude
  simp [h1, h2, bind, Except.bind]

/-- **H5a (R12).** If the glucose reading is an error code (≤ 10 or 38), noisy
    (noise ≥ 3), stale or from the future, or flat, then oref0 never issues a
    microbolus and never increases insulin: it replaces a running temp *above*
    the scheduled basal by the scheduled basal, or sets/keeps a zero temp, or
    issues nothing while the running temp is not above the scheduled basal. -/
theorem cgmError_no_increase {inp : DBInputs} {p : Profile} {gs : GlucoseStatus}
    (hp : inp.profile = some p) (hcb : p.current_basal.isSome) (hgs : inp.glucose_status = some gs)
    (herr : cgmError (gluVals (.fin inp.clock.now) gs) = true) :
    let r := determineBasal inp
    r.units = none ∧
    ((∃ ct, inp.currenttemp = some ct ∧ (ct.rate.js >ʲ profileCurrentBasal p) = true ∧
        r.rate = some (profileCurrentBasal p)) ∨
     r.rate = some 0 ∨
     (r.rate = none ∧ ∀ ct, inp.currenttemp = some ct → (ct.rate.js >ʲ profileCurrentBasal p) = false)) := by
  simp only
  rw [determineBasal_cgmError hp hcb hgs herr]
  unfold cgmResult
  cases hct : inp.currenttemp with
  | none => exact ⟨rfl, Or.inr (Or.inr ⟨rfl, by simp⟩)⟩
  | some ct =>
    simp only
    by_cases h1 : (ct.rate.js >ʲ profileCurrentBasal p) = true
    · rw [if_pos h1]; exact ⟨rfl, Or.inl ⟨ct, rfl, h1, rfl⟩⟩
    · rw [if_neg h1]
      split
      · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
      · refine ⟨rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
        intro ct' hct'; cases hct'; simpa using h1

/-- What oref0 does on unusable CGM data, with durations (R12): no microbolus, and
    exactly one of
    - a running temp above the scheduled basal is replaced by the scheduled basal for
      30 minutes;
    - a running zero temp of more than 30 minutes is replaced by a zero temp of
      30 minutes (shortened, not cancelled);
    - no rate and no duration are issued, and the running temp, if any, is neither above
      the scheduled basal nor a zero temp of more than 30 minutes. -/
def CgmSafe (inp : DBInputs) (p : Profile) (r : Result) : Prop :=
  r.units = none ∧
  ((∃ ct, inp.currenttemp = some ct ∧ (ct.rate.js >ʲ profileCurrentBasal p) = true ∧
      r.rate = some (profileCurrentBasal p) ∧ r.duration = some 30) ∨
   (∃ ct, inp.currenttemp = some ct ∧ (ct.rate.js >ʲ profileCurrentBasal p) = false ∧
      (ct.rate.js =ʲ 0) = true ∧ (ct.duration.js >ʲ 30) = true ∧
      r.rate = some 0 ∧ r.duration = some 30) ∨
   (r.rate = none ∧ r.duration = none ∧ ∀ ct, inp.currenttemp = some ct →
      (ct.rate.js >ʲ profileCurrentBasal p) = false ∧
      (ct.rate.js =ʲ 0 && ct.duration.js >ʲ 30) = false))

/-- **H5a (R12) with durations.** Under the hypotheses of `cgmError_no_increase`,
    oref0's result satisfies `CgmSafe`: in particular a long zero temp is shortened to
    30 minutes, never cancelled (a cancel would resume the scheduled basal).
    `cgmError_no_increase` states only the rates, so a cancel would also satisfy it. -/
theorem cgmError_no_increase_dur {inp : DBInputs} {p : Profile} {gs : GlucoseStatus}
    (hp : inp.profile = some p) (hcb : p.current_basal.isSome) (hgs : inp.glucose_status = some gs)
    (herr : cgmError (gluVals (.fin inp.clock.now) gs) = true) :
    CgmSafe inp p (determineBasal inp) := by
  rw [determineBasal_cgmError hp hcb hgs herr]
  unfold CgmSafe cgmResult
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

/-- **H5b (R13).** A missing profile or `current_basal` gives an error and no command. -/
theorem missing_current_basal {inp : DBInputs}
    (h : inp.profile = none ∨ ∃ p, inp.profile = some p ∧ p.current_basal = none) :
    (determineBasal inp).error = some "Error: could not get current basal rate" ∧
    (determineBasal inp).rate = none ∧ (determineBasal inp).units = none := by
  have : stProfile inp = .error (Result.err "Error: could not get current basal rate") := by
    rcases h with h | ⟨p, hp, hc⟩ <;> simp [stProfile, *]
  unfold determineBasal dbPrelude
  simp [this, bind, Except.bind, Result.err]

/-- **H5b (R13).** With usable CGM data, a missing `min_bg` or `max_bg` gives an
    error and no command. -/
theorem missing_targets {inp : DBInputs} {p : Profile} {g : GluVals}
    (hp : stProfile inp = .ok p) (hg : stGlucose inp p = .ok g) (h : p.min_bg = none ∨ p.max_bg = none) :
    (determineBasal inp).error = some "Error: could not determine target_bg. " ∧
    (determineBasal inp).rate = none ∧ (determineBasal inp).units = none := by
  have : stTargets p = .error (Result.err "Error: could not determine target_bg. ") := by
    unfold stTargets; rcases h with h | h <;> rw [h] <;> simp
  unfold determineBasal dbPrelude
  simp [hp, hg, this, bind, Except.bind, Result.err]

/-- **H5b (R13).** With usable CGM data and targets, missing IOB data gives an
    error and no command. For IOB data that lacks a field, see `missing_iob_full`. -/
theorem missing_iob {inp : DBInputs} {p : Profile} {g : GluVals} {mm : JsNum × JsNum}
    (hp : stProfile inp = .ok p) (hg : stGlucose inp p = .ok g) (ht : stTargets p = .ok mm)
    (h : inp.iob_data = none) :
    (determineBasal inp).error = some "Error: iob_data undefined. " ∧
    (determineBasal inp).rate = none ∧ (determineBasal inp).units = none := by
  have : stIob inp = .error (Result.err "Error: iob_data undefined. ") := by simp [stIob, h]
  unfold determineBasal dbPrelude
  simp [hp, hg, ht, this, bind, Except.bind, Result.err]

/-- The IOB data is missing, or unusable as oref0 reads it (lines 350-364): no
    `iob_data`; a single IOB object without its `iob` or `activity` field; an array of
    at most one element (oref0 then reads `.activity` of the array itself); or an
    array whose first element lacks `iob` or `activity`. -/
def IobMissing (inp : DBInputs) : Prop :=
  inp.iob_data = none ∨
  (∃ t, inp.iob_data = some (.single t) ∧ (t.iob = none ∨ t.activity = none)) ∨
  (∃ ts, inp.iob_data = some (.array ts) ∧
    (ts.length ≤ 1 ∨ ∃ t rest, ts = t :: rest ∧ (t.iob = none ∨ t.activity = none)))

theorem stIob_missing {inp : DBInputs} (h : IobMissing inp) :
    stIob inp = .error (Result.err "Error: iob_data undefined. ") ∨
    stIob inp = .error (Result.err "Error: iob_data missing some property. ") := by
  rcases h with h | ⟨t, ht, hf⟩ | ⟨ts, hts, hl | ⟨t, rest, rfl, hf⟩⟩
  · left; simp [stIob, h]
  · right; rcases hf with hf | hf <;> simp [stIob, ht, hf]
  · right
    match ts, hl with
    | [], _ => simp [stIob, hts]
    | [_], _ => simp [stIob, hts]
    | _ :: _ :: _, hl => simp at hl
  · right
    cases rest with
    | nil => simp [stIob, hts]
    | cons _ _ => rcases hf with hf | hf <;> simp [stIob, hts, hf]

/-- **H5b (R13), all IOB cases.** With usable CGM data and targets, IOB data that is
    missing or lacks a field oref0 needs (`IobMissing`) gives an error and no command.
    `missing_iob` is the case of no `iob_data` at all. "No command" leaves any running
    temp in place. -/
theorem missing_iob_full {inp : DBInputs} {p : Profile} {g : GluVals} {mm : JsNum × JsNum}
    (hp : stProfile inp = .ok p) (hg : stGlucose inp p = .ok g) (ht : stTargets p = .ok mm)
    (h : IobMissing inp) :
    ((determineBasal inp).error = some "Error: iob_data undefined. " ∨
     (determineBasal inp).error = some "Error: iob_data missing some property. ") ∧
    (determineBasal inp).rate = none ∧ (determineBasal inp).units = none := by
  rcases stIob_missing h with hi | hi <;>
  · unfold determineBasal dbPrelude
    simp [hp, hg, ht, hi, bind, Except.bind, Result.err]

/-! ### H3: low glucose suspend -/

theorem suggestedRate_zero {p : Profile} {M : Rat} (hM : getMaxSafeBasal p = .fin M) (hM0 : 0 ≤ M) :
    suggestedRate 0 p = .fin 0 := by
  unfold suggestedRate; rw [hM]
  have : clampRate (0 : JsNum) (.fin M) = .fin 0 := by
    show clampRate (.fin 0) (.fin M) = .fin 0
    simp [clampRate]; grind
  rw [this, roundBasal_fin, rbR_zero]

/-- A running temp is "close enough" to a zero request only if its rate is zero,
    when that rate is a double (as every number read from JSON is): in double
    arithmetic `0 ≤ rate · 1.2` and `rate · 0.8 ≤ 0` hold exactly for the rates
    strictly between `-2^-1074` and `2^-1074`, and the only such double is 0. -/
theorem keepRunning_zero {dur : JsNum} {ct : Option CurrentTemp} {d r : JsNum}
    (h : keepRunning (.fin 0) dur ct = some (d, r)) :
    ∃ c x, ct = some c ∧ c.rate = some (.fin x) ∧ (Binary64.rd x = x → x = 0) := by
  unfold keepRunning at h
  split at h
  · rename_i ctDur ctRate temp
    split at h
    · rename_i hc
      injection h with h; injection h with h1 h2; subst h2
      cases ctRate with
      | nan => simp at hc
      | fin x =>
        refine ⟨_, x, rfl, rfl, ?_⟩
        intro hdx
        simp only [Bool.and_eq_true, JsNum.ofSci_eq, JsNum.fin_mul, JsNum.le_fin, JsNum.ge_fin,
          decide_eq_true_eq] at hc
        obtain ⟨⟨⟨-, ha⟩, hb⟩, -⟩ := hc
        have e1 : (OfScientific.ofScientific 12 true 1 : Rat) = 6/5 := by decide +kernel
        have e2 : (OfScientific.ofScientific 8 true 1 : Rat) = 4/5 := by decide +kernel
        rw [e1] at ha; rw [e2] at hb
        have c1 : (1/2 : Rat) < Binary64.rd (4/5) := by decide +kernel
        have c2 : (1/2 : Rat) < Binary64.rd (6/5) := by decide +kernel
        have pp := Binary64.pow2_pos (-1075)
        have p2 : Binary64.pow2 (-1074) = Binary64.pow2 (-1075) * 2 := by
          rw [← Binary64.pow2_succ]; rfl
        apply Binary64.double_small hdx
        · -- x > -2^-1074, else rate · 1.2 rounds below 0
          by_cases hx : -Binary64.pow2 (-1074) < x
          · exact hx
          · exfalso
            have m := Rat.mul_le_mul_of_nonneg_right (show x ≤ -Binary64.pow2 (-1074) by grind)
              (Rat.le_of_lt (show (0 : Rat) < Binary64.rd (6/5) by grind))
            have m2 := Rat.mul_lt_mul_of_pos_left c2 (show 0 < Binary64.pow2 (-1074) by grind)
            have := Binary64.rd_pos_of_gt (y := -(x * Binary64.rd (6/5))) (by grind)
            rw [Binary64.rd_neg] at this; grind
        · by_cases hx : x < Binary64.pow2 (-1074)
          · exact hx
          · exfalso
            have m := Rat.mul_le_mul_of_nonneg_right (show Binary64.pow2 (-1074) ≤ x by grind)
              (Rat.le_of_lt (show (0 : Rat) < Binary64.rd (4/5) by grind))
            have m2 := Rat.mul_lt_mul_of_pos_left c1 (show 0 < Binary64.pow2 (-1074) by grind)
            have := Binary64.rd_pos_of_gt (y := x * Binary64.rd (4/5)) (by grind)
            grind
    · cases h
  · cases h

/-- If `keepRunning s dur ct` keeps the running temp, then `ct` is a temp whose duration
    exceeds `dur − 10`, and `dur > 0`. -/
theorem keepRunning_dur {s dur : JsNum} {ct : Option CurrentTemp} {v : JsNum × JsNum}
    (h : keepRunning s dur ct = some v) :
    ∃ c ctDur, ct = some c ∧ c.duration = some ctDur ∧ (ctDur >ʲ dur - 10) = true ∧ (dur >ʲ 0) = true := by
  unfold keepRunning at h
  split at h
  · rename_i ctDur ctRate temp
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact ⟨_, ctDur, rfl, rfl, hc.1.1.1.1, hc.2⟩
    · cases h
  · cases h

/-- Let `p` have `getMaxSafeBasal p = M` finite with `M ≥ 0`, and `current_basal = cb > 0`.
    Then `setTempBasal(0, D, p, rT, ct)` keeps the units of `rT`, and either sets rate 0 with
    duration `D`, or keeps the rate and duration of `rT`. In the second case `D > 0` and `ct`
    is a temp with more than `D − 10` minutes left and a finite rate `x` that is 0 if `x` is
    a double. -/
theorem setTempBasal_zero_dur {D : JsNum} {p : Profile} {rT : Result} {ct : Option CurrentTemp} {M cb : Rat}
    (hM : getMaxSafeBasal p = .fin M) (hM0 : 0 ≤ M) (hcb : p.current_basal = some (.fin cb)) (hcb0 : 0 < cb) :
    (setTempBasal 0 D p rT ct).units = rT.units ∧
    (((setTempBasal 0 D p rT ct).rate = some 0 ∧ (setTempBasal 0 D p rT ct).duration = some D) ∨
     ((setTempBasal 0 D p rT ct).rate = rT.rate ∧ (setTempBasal 0 D p rT ct).duration = rT.duration ∧
       ∃ c ctDur x, ct = some c ∧ c.duration = some ctDur ∧ (ctDur >ʲ D - 10) = true ∧ (D >ʲ 0) = true ∧
         c.rate = some (.fin x) ∧ (Binary64.rd x = x → x = 0))) := by
  have hs := suggestedRate_zero hM hM0
  unfold suggestedRate at hs
  refine ⟨setTempBasal_units _ _ _ _ _, ?_⟩
  simp only [setTempBasal]
  rw [hs]
  cases hk : keepRunning (.fin 0) D ct with
  | some v =>
    right
    obtain ⟨c, x, hc, hcr, hx⟩ := keepRunning_zero hk
    obtain ⟨c', ctDur, hc', hd, h1, h2⟩ := keepRunning_dur hk
    rw [hc] at hc'; cases hc'
    exact ⟨rfl, rfl, c, ctDur, x, hc, hd, h1, h2, hcr, hx⟩
  | none =>
    simp only
    have : (JsNum.fin 0 =ʲ p.current_basal.js) = false := by
      rw [hcb]; simp; grind
    rw [this]; left; exact ⟨rfl, rfl⟩

/-- Let `p` have `getMaxSafeBasal p = M` finite with `M ≥ 0`, and `current_basal = cb > 0`.
    Then `setTempBasal(0, dur, p, rT, ct)` keeps the units of `rT`, and either sets rate 0 or
    keeps the rate of `rT` while `ct` is a temp with a finite rate `x` that is 0 if `x` is a
    double. -/
theorem setTempBasal_zero {dur : JsNum} {p : Profile} {rT : Result} {ct : Option CurrentTemp} {M cb : Rat}
    (hM : getMaxSafeBasal p = .fin M) (hM0 : 0 ≤ M) (hcb : p.current_basal = some (.fin cb)) (hcb0 : 0 < cb) :
    (setTempBasal 0 dur p rT ct).units = rT.units ∧
    ((setTempBasal 0 dur p rT ct).rate = some 0 ∨
     ((setTempBasal 0 dur p rT ct).rate = rT.rate ∧
       ∃ c x, ct = some c ∧ c.rate = some (.fin x) ∧ (Binary64.rd x = x → x = 0))) := by
  obtain ⟨hu, hr⟩ := setTempBasal_zero_dur (D := dur) (rT := rT) (ct := ct) hM hM0 hcb hcb0
  refine ⟨hu, ?_⟩
  rcases hr with ⟨hr, -⟩ | ⟨hr, -, c, -, x, hc, -, -, -, hcr, hx⟩
  · exact Or.inl hr
  · exact Or.inr ⟨hr, c, x, hc, hcr, hx⟩

/-- Let `p` have `getMaxSafeBasal p = M` finite with `M ≥ 0`, and `current_basal = cb > 0`,
    and let `D` be NaN or a whole number of minutes in `[30, 120]`. Then
    `setTempBasal(0, D, p, rT, ct)` keeps the units of `rT`, and either sets rate 0 with
    duration `D`, or keeps the rate and duration of `rT` while `ct` is a temp with more than
    20 minutes left and a finite rate `x` that is 0 if `x` is a double. -/
theorem setTempBasal_zero_lgs {D : JsNum} (hD : D = .nan ∨ ∃ q : Int, D = .fin q ∧ 30 ≤ q ∧ q ≤ 120)
    {p : Profile} {rT : Result} {ct : Option CurrentTemp} {M cb : Rat}
    (hM : getMaxSafeBasal p = .fin M) (hM0 : 0 ≤ M) (hcb : p.current_basal = some (.fin cb)) (hcb0 : 0 < cb) :
    (setTempBasal 0 D p rT ct).units = rT.units ∧
    (((setTempBasal 0 D p rT ct).rate = some 0 ∧ (setTempBasal 0 D p rT ct).duration = some D) ∨
     ((setTempBasal 0 D p rT ct).rate = rT.rate ∧ (setTempBasal 0 D p rT ct).duration = rT.duration ∧
       ∃ c ctDur x, ct = some c ∧ c.duration = some (.fin ctDur) ∧ 20 < ctDur ∧
         c.rate = some (.fin x) ∧ (Binary64.rd x = x → x = 0))) := by
  obtain ⟨hu, hr⟩ := setTempBasal_zero_dur (D := D) (rT := rT) (ct := ct) hM hM0 hcb hcb0
  refine ⟨hu, ?_⟩
  rcases hr with h | ⟨hr, hd, c, ctDur, x, hc, hcd, hgt, hpos, hcr, hx⟩
  · exact Or.inl h
  · right
    refine ⟨hr, hd, c, ?_⟩
    rcases hD with hD | ⟨q, hq, hq30, -⟩
    · subst hD; simp at hpos
    · subst hq
      cases ctDur with
      | nan => simp at hgt
      | fin cd =>
        refine ⟨cd, x, hc, hcd, ?_, hcr, hx⟩
        have e : (JsNum.fin (q : Rat) - 10 : JsNum) = .fin (Binary64.rd ((q : Rat) - 10)) := rfl
        rw [e, gt_fin, decide_eq_true_eq] at hgt
        have m := LeanAID.Binary64.rd_mono (show ((20 : Int) : Rat) ≤ (q : Rat) - 10 by
          have : (30 : Rat) ≤ (q : Rat) := by exact_mod_cast hq30
          push_cast; grind)
        rw [LeanAID.Binary64.rd_intCast (by decide)] at m
        push_cast at m
        grind

/-- The duration that the low-glucose branch requests (`determine-basal.js:914-918`). -/
def lgsDur (c : Ctx) : JsNum :=
  JsNum.min 120 (JsNum.max 30 (rnd (rnd (60 * ((c.target_bg - c.minGuardBG) / c.sens) / c.p.current_basal.js) / 30) * 30))

/-- For every `y`, `min(120, max(30, rnd(y)·30))` is NaN or a whole number in `[30, 120]`. -/
theorem clamp30_120_int (y : JsNum) :
    JsNum.min 120 (JsNum.max 30 (rnd y * 30)) = .nan ∨
    ∃ q : Int, JsNum.min 120 (JsNum.max 30 (rnd y * 30)) = .fin q ∧ 30 ≤ q ∧ q ≤ 120 := by
  cases y with
  | nan => left; rfl
  | fin y =>
    right
    obtain ⟨N, hN⟩ := rnd0_int y
    have hN' : rnd (.fin y) = .fin (Binary64.rd (N : Rat)) := hN
    rw [hN']
    have e : (JsNum.fin (Binary64.rd (N : Rat)) * 30 : JsNum) = .fin (Binary64.rd (Binary64.rd (N : Rat) * 30)) := rfl
    rw [e]
    generalize hv : Binary64.rd (Binary64.rd (N : Rat) * 30) = v
    simp only [JsNum.max, JsNum.min, show (120 : JsNum) = .fin 120 from rfl]
    by_cases h30 : (30 : Rat) ≤ v
    · by_cases h120 : (120 : Rat) ≤ v
      · exact ⟨120, by simp [h30, h120], by decide, by decide⟩
      · have hN1 : 1 ≤ N := by
          by_cases h1 : 1 ≤ N
          · exact h1
          · exfalso
            have h1 : N ≤ 0 := by omega
            have a : Binary64.rd (N : Rat) ≤ 0 := Binary64.rd_nonpos (by exact_mod_cast h1)
            have b : Binary64.rd (Binary64.rd (N : Rat) * 30) ≤ 0 := Binary64.rd_nonpos (by grind)
            grind
        have hN4 : N ≤ 4 := by
          by_cases h4 : N ≤ 4
          · exact h4
          · exfalso
            have a := LeanAID.Binary64.rd_mono (show ((5 : Int) : Rat) ≤ (N : Rat) by exact_mod_cast (show (5 : Int) ≤ N by omega))
            rw [LeanAID.Binary64.rd_intCast (by decide)] at a
            have b := LeanAID.Binary64.rd_mono (show ((150 : Int) : Rat) ≤ Binary64.rd (N : Rat) * 30 by push_cast; grind)
            rw [LeanAID.Binary64.rd_intCast (by decide)] at b
            push_cast at b
            grind
        have hsmall : N.natAbs ≤ 2 ^ 53 := Nat.le_trans (show N.natAbs ≤ 4 by omega) (by decide)
        have hrdN : Binary64.rd (N : Rat) = N := LeanAID.Binary64.rd_intCast hsmall
        have hv' : v = ((N * 30 : Int) : Rat) := by
          rw [← hv, hrdN, show (N : Rat) * 30 = ((N * 30 : Int) : Rat) by push_cast; rfl]
          exact LeanAID.Binary64.rd_intCast (Nat.le_trans (show (N * 30).natAbs ≤ 120 by omega) (by decide))
        refine ⟨N * 30, ?_, by omega, by omega⟩
        rw [hv'] at h30 h120 ⊢
        simp only [h30, h120, ↓reduceIte]
    · refine ⟨30, ?_, by decide, by decide⟩
      simp only [h30, ↓reduceIte, show ¬ (120 : Rat) ≤ 30 by decide]; rfl

theorem lgsDur_cases (c : Ctx) : lgsDur c = .nan ∨ ∃ q : Int, lgsDur c = .fin q ∧ 30 ≤ q ∧ q ≤ 120 :=
  clamp30_120_int _

/-- The low-glucose branch of the dose phase (`determine-basal.js:912-920`). Suppose the
    branch before it does not fire: not all of `bg < threshold`,
    `iob < −current_basal·20/60`, `minDelta > 0` and `minDelta > expectedDelta` hold. If BG or
    `minGuardBG` is below `threshold`, then `dbDose c = setTempBasal(0, lgsDur c, c.p, rT', c.ct)`
    for some `rT'` with the rate, units and duration of `c.rT`. -/
theorem dbDose_lgs_dur {c : Ctx}
    (hexc : (c.bg <ʲ c.threshold && c.iobd.iob.js <ʲ -c.p.current_basal.js * 20 / 60 &&
      c.minDelta >ʲ 0 && c.minDelta >ʲ c.expectedDelta) = false)
    (hlow : (c.bg <ʲ c.threshold || c.minGuardBG <ʲ c.threshold) = true) :
    ∃ rT', rT'.rate = c.rT.rate ∧ rT'.units = c.rT.units ∧ rT'.duration = c.rT.duration ∧
      dbDose c = setTempBasal 0 (lgsDur c) c.p rT' (some c.ct) := by
  unfold dbDose
  simp only
  simp only [hexc, hlow, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, ?_, ?_, ?_, rfl⟩ <;> rfl

/-- The low-glucose-suspend branch of the dose phase (lines 912-920). -/
theorem dbDose_lgs {c : Ctx}
    (hexc : (c.bg <ʲ c.threshold && c.iobd.iob.js <ʲ -c.p.current_basal.js * 20 / 60 &&
      c.minDelta >ʲ 0 && c.minDelta >ʲ c.expectedDelta) = false)
    (hlow : (c.bg <ʲ c.threshold || c.minGuardBG <ʲ c.threshold) = true) :
    ∃ dur rT', rT'.rate = c.rT.rate ∧ rT'.units = c.rT.units ∧ dbDose c = setTempBasal 0 dur c.p rT' (some c.ct) := by
  obtain ⟨rT', hr, hu, -, h⟩ := dbDose_lgs_dur hexc hlow
  exact ⟨_, rT', hr, hu, h⟩

/-- The condition of the first branch of oref0's dose phase (`determine-basal.js:908-911`):
    `bg < threshold`, `iob < −current_basal·20/60`, `minDelta > 0` and
    `minDelta > expectedDelta`. If it holds, oref0 does not enter the low-glucose branch. -/
def doseFirstBranch (pre : Pre) : Bool :=
  pre.bg <ʲ pre.threshold && pre.iobd.iob.js <ʲ -pre.p.current_basal.js * 20 / 60 &&
    pre.minDelta >ʲ 0 && pre.minDelta >ʲ pre.expectedDelta

/-- Let BG not be both below `threshold` and rising: `bg < threshold` is false or
    `minDelta > 0` is false. Then `doseFirstBranch pre = false`. -/
theorem doseFirstBranch_of_not_rising {pre : Pre}
    (h : (pre.bg <ʲ pre.threshold) = false ∨ (pre.minDelta >ʲ 0) = false) : doseFirstBranch pre = false := by
  unfold doseFirstBranch
  rcases h with h | h <;> simp only [h, Bool.false_and, Bool.and_false]

/-- Let `inp` be a valid input whose prelude succeeds with `pre`, with BG or the predicted
    `minGuardBG` below `threshold`, and `doseFirstBranch pre = false`. Then the profile of
    `dbPredict inp pre` has a finite `getMaxSafeBasal` `M ≥ 0` and `current_basal = cb > 0`,
    `inp.currenttemp` is the context's `ct`, the condition of the dose phase's first branch
    is false, and its low-glucose condition is true. -/
theorem lgs_setup {inp : DBInputs} (hv : ValidInput inp) {pre : Pre} (hpre : dbPrelude inp = .ok pre)
    (hlow : (pre.bg <ʲ pre.threshold) = true ∨ ((dbPredict inp pre).minGuardBG <ʲ pre.threshold) = true)
    (hfirst : doseFirstBranch pre = false) :
    ∃ M cb, getMaxSafeBasal (dbPredict inp pre).p = .fin M ∧ 0 ≤ M ∧
      (dbPredict inp pre).p.current_basal = some (.fin cb) ∧ 0 < cb ∧
      inp.currenttemp = some (dbPredict inp pre).ct ∧
      ((dbPredict inp pre).bg <ʲ (dbPredict inp pre).threshold &&
        (dbPredict inp pre).iobd.iob.js <ʲ -(dbPredict inp pre).p.current_basal.js * 20 / 60 &&
        (dbPredict inp pre).minDelta >ʲ 0 && (dbPredict inp pre).minDelta >ʲ (dbPredict inp pre).expectedDelta) = false ∧
      ((dbPredict inp pre).bg <ʲ (dbPredict inp pre).threshold ||
        (dbPredict inp pre).minGuardBG <ʲ (dbPredict inp pre).threshold) = true := by
  obtain ⟨p, g, mm, io, ct, meal, h1, -, -, -, h5, -, hpp, hct, -, -, -, -, -, -, -⟩ := prelude_ok hpre
  have hp := stProfile_ok h1
  have vp := hv.validProfile hp
  obtain ⟨cb, hcb, hcb0⟩ := vp.current_basal
  obtain ⟨cb'', M, hcb'', -, hM, -, hMpos⟩ := maxSafeBasal_exists vp
  have hpc : (dbPredict inp pre).p = p := hpp
  refine ⟨M, cb, by rw [hpc]; exact hM, Rat.le_of_lt hMpos, by rw [hpc]; exact hcb, hcb0, ?_, ?_, ?_⟩
  · rw [stPumpHistory_ok h5, ← hct]; rfl
  · exact hfirst
  · show (pre.bg <ʲ pre.threshold || (dbPredict inp pre).minGuardBG <ʲ pre.threshold) = true
    rcases hlow with h | h <;> simp [h]

/-- **Low glucose suspend, with durations.** Let `inp` be a valid input whose prelude
    succeeds with `pre`, with BG or the predicted `minGuardBG` below `threshold`, and
    `doseFirstBranch pre = false`. Then oref0 issues no microbolus, and either
    - sets rate 0 with a duration that is NaN or a whole number of minutes in `[30, 120]`, or
    - issues no rate and no duration, while `currenttemp` has more than 20 minutes left and
      a finite rate that is 0 if it is a double. -/
theorem lgs_detail {inp : DBInputs} (hv : ValidInput inp) {pre : Pre} (hpre : dbPrelude inp = .ok pre)
    (hlow : (pre.bg <ʲ pre.threshold) = true ∨ ((dbPredict inp pre).minGuardBG <ʲ pre.threshold) = true)
    (hfirst : doseFirstBranch pre = false) :
    (determineBasal inp).units = none ∧
    (((determineBasal inp).rate = some 0 ∧ ∃ D, (determineBasal inp).duration = some D ∧
        (D = .nan ∨ ∃ q : Int, D = .fin q ∧ 30 ≤ q ∧ q ≤ 120)) ∨
     ((determineBasal inp).rate = none ∧ (determineBasal inp).duration = none ∧
       ∃ c ctDur x, inp.currenttemp = some c ∧ c.duration = some (.fin ctDur) ∧ 20 < ctDur ∧
         c.rate = some (.fin x) ∧ (Binary64.rd x = x → x = 0))) := by
  obtain ⟨M, cb, hM, hM0, hcb, hcb0, hct, hexc, hlow'⟩ := lgs_setup hv hpre hlow hfirst
  unfold determineBasal
  rw [hpre]
  simp only
  obtain ⟨rT', hr', hu', hd', heq⟩ := dbDose_lgs_dur hexc hlow'
  rw [heq]
  have hDc := lgsDur_cases (dbPredict inp pre)
  obtain ⟨hu, hr⟩ := setTempBasal_zero_lgs hDc (rT := rT') (ct := some (dbPredict inp pre).ct) hM hM0 hcb hcb0
  refine ⟨by rw [hu, hu']; rfl, ?_⟩
  rcases hr with ⟨hr, hd⟩ | ⟨hr, hd, c, rest⟩
  · exact Or.inl ⟨hr, _, hd, hDc⟩
  · right
    refine ⟨by rw [hr, hr']; rfl, by rw [hd, hd']; rfl, c, ?_⟩
    obtain ⟨ctDur, x, hc, rest⟩ := rest
    exact ⟨ctDur, x, by rw [hct, hc], rest⟩

/-- **H3 (R8, R9): low glucose suspend.** For valid input, once the prelude has
    succeeded (fresh, non-error CGM data, targets and IOB present): if BG or the
    predicted `minGuardBG` is below oref0's `threshold`, and BG is not both below
    `threshold` and rising (`minDelta > 0`), then oref0 issues no microbolus and
    either sets a zero temp or leaves a running zero temp in place (more precisely:
    a running temp whose rate is 0 if it is a double, as every rate read from JSON
    is; see `keepRunning_zero`). The duration is stated in `low_glucose_suspend_dur`. -/
theorem low_glucose_suspend {inp : DBInputs} (hv : ValidInput inp) {pre : Pre} (hpre : dbPrelude inp = .ok pre)
    (hlow : (pre.bg <ʲ pre.threshold) = true ∨ ((dbPredict inp pre).minGuardBG <ʲ pre.threshold) = true)
    (hnotrising : (pre.bg <ʲ pre.threshold) = false ∨ (pre.minDelta >ʲ 0) = false) :
    (determineBasal inp).units = none ∧
    ((determineBasal inp).rate = some 0 ∨
     ((determineBasal inp).rate = none ∧
       ∃ c x, inp.currenttemp = some c ∧ c.rate = some (.fin x) ∧ (Binary64.rd x = x → x = 0))) := by
  obtain ⟨hu, h⟩ := lgs_detail hv hpre hlow (doseFirstBranch_of_not_rising hnotrising)
  refine ⟨hu, ?_⟩
  rcases h with ⟨hr, -⟩ | ⟨hr, -, c, -, x, hc, -, -, hcr, hx⟩
  · exact Or.inl hr
  · exact Or.inr ⟨hr, c, x, hc, hcr, hx⟩

/-- **H3 (R8, R9) with the duration.** Under the hypotheses of `low_glucose_suspend`,
    oref0 issues no microbolus and either
    - sets a zero temp whose duration is a whole number of minutes in [30, 120], or NaN
      (FINDINGS F-23; a pump rejects it), so never a duration of 0, which would cancel
      the temp and resume the scheduled basal; or
    - issues no rate and no duration, and leaves in place a running temp with more than
      20 minutes left whose rate is 0 if it is a double.
    `low_glucose_suspend` states only the rate, so a cancel (rate 0, duration 0) would
    also satisfy it. `threshold` is oref0's, computed from `min_bg`, which valid input
    does not bound. -/
theorem low_glucose_suspend_dur {inp : DBInputs} (hv : ValidInput inp) {pre : Pre}
    (hpre : dbPrelude inp = .ok pre)
    (hlow : (pre.bg <ʲ pre.threshold) = true ∨ ((dbPredict inp pre).minGuardBG <ʲ pre.threshold) = true)
    (hnotrising : (pre.bg <ʲ pre.threshold) = false ∨ (pre.minDelta >ʲ 0) = false) :
    (determineBasal inp).units = none ∧
    (((determineBasal inp).rate = some 0 ∧ ∃ D, (determineBasal inp).duration = some D ∧
        (D = .nan ∨ ∃ q : Int, D = .fin q ∧ 30 ≤ q ∧ q ≤ 120)) ∨
     ((determineBasal inp).rate = none ∧ (determineBasal inp).duration = none ∧
       ∃ c ctDur x, inp.currenttemp = some c ∧ c.duration = some (.fin ctDur) ∧ 20 < ctDur ∧
         c.rate = some (.fin x) ∧ (Binary64.rd x = x → x = 0))) :=
  lgs_detail hv hpre hlow (doseFirstBranch_of_not_rising hnotrising)

/-! ### R12 restated with hypotheses independent of the implementation -/

theorem timeClip_int (d : Int) : DateFmt.timeClip (.fin (d : Rat)) = .fin (d : Rat) := by
  show JsNum.fin (if (d : Rat) < 0 then -(((-(d : Rat))).floor : Rat) else ((d : Rat).floor : Rat)) = _
  rw [show (-(d : Rat)) = ((-d : Int) : Rat) by push_cast; rfl, Rat.floor_intCast, Rat.floor_intCast]
  split <;> simp

/-- Let `now` and `n` be whole-millisecond times with `timeClip(date) = n`, that is,
    `new Date(glucose_status.date)` gives `n`. If the age `a = (now − n)/60000` in minutes
    satisfies `a ≥ 12.05` or `a < −5.05`, then `cgmStale` holds. The margin of 0.05 covers
    oref0's rounding of the age to 0.1 minutes before it compares with 12 and −5. -/
theorem stale_of_clip {now n : Int} {gs : GlucoseStatus}
    (hc : DateFmt.timeClip gs.date.js = .fin (n : Rat))
    (h : ((now - n : Int) : Rat) / 60000 ≥ 12 + 1/20 ∨ ((now - n : Int) : Rat) / 60000 < -5 - 1/20) :
    cgmStale (gluVals (.fin now) gs) = true := by
  unfold cgmStale gluVals
  simp only [hc, JsNum.fin_sub]
  rw [show (60 : JsNum) = .fin 60 from rfl, show (1000 : JsNum) = .fin 1000 from rfl,
    JsNum.fin_div (by decide), JsNum.fin_div (by decide), rnd, rnd_fin]
  have hp10 : pow10 1 = 10 := by decide +kernel
  rw [hp10]
  -- the age in minutes, rounded to 0.1, is monotone in the integer age `z` in ms
  have hz : (now : Rat) - (n : Rat) = ((now - n : Int) : Rat) := by push_cast; rfl
  rw [hz]
  generalize now - n = z at h ⊢
  have mono : ∀ a b : Rat, a ≤ b →
      rts (Binary64.rd (Binary64.rd (Binary64.rd a / 60) / 1000)) 10 ≤
        rts (Binary64.rd (Binary64.rd (Binary64.rd b / 60) / 1000)) 10 := by
    intro a b hab
    apply rts_mono (by decide)
    apply Binary64.rd_mono; apply div_le_div_of_le (by decide)
    apply Binary64.rd_mono; apply div_le_div_of_le (by decide)
    exact Binary64.rd_mono hab
  rcases h with h | h
  · -- z ≥ 723000 ms (12.05 min): rounded age ≥ 12.1
    have hz : ((723000 : Int) : Rat) ≤ (z : Rat) := by
      have : (12 + 1/20 : Rat) * 60000 ≤ (z : Rat) := by
        rw [ge_iff_le, le_div_iff_mul_le (by decide)] at h; exact h
      have e : (12 + 1/20 : Rat) * 60000 = ((723000 : Int) : Rat) := by decide +kernel
      rwa [e] at this
    have := mono _ _ hz
    have k : (12 : Rat) < rts (Binary64.rd (Binary64.rd (Binary64.rd ((723000 : Int) : Rat) / 60) / 1000)) 10 := by
      decide +kernel
    simp only [JsNum.ofNat_eq, JsNum.gt_fin, Bool.or_eq_true, decide_eq_true_eq]; left; grind
  · -- z ≤ -303001 ms (below -5.05 min): rounded age ≤ -5.1
    have hz : (z : Rat) ≤ ((-303001 : Int) : Rat) := by
      have : (z : Rat) < (-5 - 1/20 : Rat) * 60000 := (Rat.div_lt_iff (by decide)).mp h
      have e : (-5 - 1/20 : Rat) * 60000 = ((-303000 : Int) : Rat) := by decide +kernel
      rw [e] at this
      have : z < -303000 := Rat.intCast_lt_intCast.mp this
      exact Rat.intCast_le_intCast.mpr (show z ≤ -303001 by omega)
    have := mono _ _ hz
    have k : rts (Binary64.rd (Binary64.rd (Binary64.rd ((-303001 : Int) : Rat) / 60) / 1000)) 10 < -5 := by
      decide +kernel
    simp only [Bool.or_eq_true]
    right; show (JsNum.fin (rts _ 10) <ʲ JsNum.fin (-5)) = true
    simp; grind

/-- **H5a (R12), with independent hypotheses.** If the glucose reading is an error
    code (BG ≤ 10 or BG = 38), or noise ≥ 3, or the reading is dated and at least
    12.05 minutes old or more than 5.05 minutes in the future, or oref0's flat-data
    condition holds, then oref0 issues no microbolus and never increases insulin.
    (The 0.05-minute margin is oref0's rounding of the age to 0.1 minute.)

    NOT covered: a reading with **no `date`** (or a non-numeric one) is never treated
    as stale (F-11, `undated_glucose_max_rate`), and a NaN `noise` is never treated as
    noisy. Such readings get the full dosing decision. -/
theorem cgm_unreliable_no_increase {inp : DBInputs} {p : Profile} {gs : GlucoseStatus}
    (hp : inp.profile = some p) (hcb : p.current_basal.isSome) (hgs : inp.glucose_status = some gs)
    (hbad : (∃ b : Rat, gs.glucose = some (.fin b) ∧ (b ≤ 10 ∨ b = 38)) ∨
            (∃ n : Rat, gs.noise = some (.fin n) ∧ 3 ≤ n) ∨
            (∃ d : Int, gs.date = some (.fin (d : Rat)) ∧
              ((inp.clock.now - d : Rat) / 60000 ≥ 12 + 1/20 ∨ (inp.clock.now - d : Rat) / 60000 < -5 - 1/20)) ∨
            cgmFlat (gluVals (.fin inp.clock.now) gs) = true) :
    let r := determineBasal inp
    r.units = none ∧
    ((∃ ct, inp.currenttemp = some ct ∧ (ct.rate.js >ʲ profileCurrentBasal p) = true ∧
        r.rate = some (profileCurrentBasal p)) ∨
     r.rate = some 0 ∨
     (r.rate = none ∧ ∀ ct, inp.currenttemp = some ct → (ct.rate.js >ʲ profileCurrentBasal p) = false)) := by
  apply cgmError_no_increase hp hcb hgs
  unfold cgmError
  rcases hbad with ⟨b, hb, h⟩ | ⟨n, hn, h⟩ | ⟨d, hd, h⟩ | h
  · have : cgmBad (gluVals (.fin inp.clock.now) gs) = true := by
      unfold cgmBad gluVals; simp only [hb, Option.js_some, show (10 : JsNum) = .fin 10 from rfl, show (38 : JsNum) = .fin 38 from rfl, show (3 : JsNum) = .fin 3 from rfl, JsNum.le_fin, JsNum.seq_fin, decide_eq_true_eq, Bool.or_eq_true]
      rcases h with h | h
      · left; left; exact h
      · left; right; exact h
    simp [this]
  · have : cgmBad (gluVals (.fin inp.clock.now) gs) = true := by
      unfold cgmBad gluVals; simp only [hn, Option.js_some, show (10 : JsNum) = .fin 10 from rfl, show (38 : JsNum) = .fin 38 from rfl, show (3 : JsNum) = .fin 3 from rfl, JsNum.ge_fin, decide_eq_true_eq, Bool.or_eq_true]
      right; exact h
    simp [this]
  · have : cgmStale (gluVals (.fin inp.clock.now) gs) = true := by
      apply stale_of_clip (n := d) (by simp [hd, Option.js_some, timeClip_int])
      have hz : (inp.clock.now - d : Rat) = ((inp.clock.now - d : Int) : Rat) := by push_cast; rfl
      rwa [hz] at h
    simp [this]
  · simp [h]

/-- The input-level conditions of `cgm_unreliable_no_increase` imply oref0's `cgmError`
    (the same derivation as in that theorem). -/
theorem cgmError_of_unreliable {inp : DBInputs} {gs : GlucoseStatus}
    (hbad : (∃ b : Rat, gs.glucose = some (.fin b) ∧ (b ≤ 10 ∨ b = 38)) ∨
            (∃ n : Rat, gs.noise = some (.fin n) ∧ 3 ≤ n) ∨
            (∃ d : Int, gs.date = some (.fin (d : Rat)) ∧
              ((inp.clock.now - d : Rat) / 60000 ≥ 12 + 1/20 ∨ (inp.clock.now - d : Rat) / 60000 < -5 - 1/20)) ∨
            cgmFlat (gluVals (.fin inp.clock.now) gs) = true) :
    cgmError (gluVals (.fin inp.clock.now) gs) = true := by
  unfold cgmError
  rcases hbad with ⟨b, hb, h⟩ | ⟨n, hn, h⟩ | ⟨d, hd, h⟩ | h
  · have : cgmBad (gluVals (.fin inp.clock.now) gs) = true := by
      unfold cgmBad gluVals; simp only [hb, Option.js_some, show (10 : JsNum) = .fin 10 from rfl, show (38 : JsNum) = .fin 38 from rfl, show (3 : JsNum) = .fin 3 from rfl, JsNum.le_fin, JsNum.seq_fin, decide_eq_true_eq, Bool.or_eq_true]
      rcases h with h | h
      · left; left; exact h
      · left; right; exact h
    simp [this]
  · have : cgmBad (gluVals (.fin inp.clock.now) gs) = true := by
      unfold cgmBad gluVals; simp only [hn, Option.js_some, show (10 : JsNum) = .fin 10 from rfl, show (38 : JsNum) = .fin 38 from rfl, show (3 : JsNum) = .fin 3 from rfl, JsNum.ge_fin, decide_eq_true_eq, Bool.or_eq_true]
      right; exact h
    simp [this]
  · have : cgmStale (gluVals (.fin inp.clock.now) gs) = true := by
      apply stale_of_clip (n := d) (by simp [hd, Option.js_some, timeClip_int])
      have hz : (inp.clock.now - d : Rat) = ((inp.clock.now - d : Int) : Rat) := by push_cast; rfl
      rwa [hz] at h
    simp [this]
  · simp [h]

/-- **H5a (R12), with independent hypotheses and durations.** Under the hypotheses of
    `cgm_unreliable_no_increase`, oref0's result satisfies `CgmSafe`: no microbolus; a
    running temp above the scheduled basal is replaced by the scheduled basal for 30
    minutes; a running zero temp of more than 30 minutes is shortened to 30 minutes, not
    cancelled; otherwise nothing is issued. The same exceptions apply: undated readings
    (F-11) and a NaN `noise` are not covered. -/
theorem cgm_unreliable_no_increase_dur {inp : DBInputs} {p : Profile} {gs : GlucoseStatus}
    (hp : inp.profile = some p) (hcb : p.current_basal.isSome) (hgs : inp.glucose_status = some gs)
    (hbad : (∃ b : Rat, gs.glucose = some (.fin b) ∧ (b ≤ 10 ∨ b = 38)) ∨
            (∃ n : Rat, gs.noise = some (.fin n) ∧ 3 ≤ n) ∨
            (∃ d : Int, gs.date = some (.fin (d : Rat)) ∧
              ((inp.clock.now - d : Rat) / 60000 ≥ 12 + 1/20 ∨ (inp.clock.now - d : Rat) / 60000 < -5 - 1/20)) ∨
            cgmFlat (gluVals (.fin inp.clock.now) gs) = true) :
    CgmSafe inp p (determineBasal inp) :=
  cgmError_no_increase_dur hp hcb hgs (cgmError_of_unreliable hbad)

end LeanAID.Proofs
