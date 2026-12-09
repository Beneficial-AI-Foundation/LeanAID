import LeanAID.Fixed.Rounding
import LeanAID.Proofs.Headline
import LeanAID.Proofs.Findings

/-!
# F-04: theorems about the fixed rounding

* `triggerF04_iff`: what the trigger says, in plain terms.
* `determineBasalF04_eq` (**nothing else changed**): without the trigger, the fixed result
  is oref0's result. No hypothesis.
* `roundBasalDown_le`: `round_basal.down m` is between 0 and `m` (for `0 ≤ m ≤ 2^30`, a
  double).
* `f04_fixed` (**the fix works**): when the trigger holds, the fixed rate is between 0 and
  `maxSafeBasal`, and the duration and microbolus are oref0's.
* `roundBasalDown_grid`, `f04_fixed_step`: moreover the fixed rate is at most one pump step
  below `maxSafeBasal` (up to double rounding).
* `f04_example`: the example of FINDINGS F-04 through `determine_basal`.
-/

namespace LeanAID.Fixed

open LeanAID LeanAID.Proofs JsNum
open LeanAID.Binary64 (rd rd_mono rd_nonneg rd_nonpos rd_intCast rd_rd)

/-- The trigger in plain terms: oref0's result has a rate `x`, and `x > maxSafeBasal`. -/
theorem triggerF04_iff (inp : DBInputs) :
    TriggerF04 inp ↔ ∃ p x, inp.profile = some p ∧ (determineBasal inp).rate = some x ∧
      (x >ʲ getMaxSafeBasal p) = true := by
  unfold TriggerF04 triggerF04
  constructor
  · intro h
    split at h
    · rename_i p x hp hx; exact ⟨p, x, hp, hx, h⟩
    · cases h
  · rintro ⟨p, x, hp, hx, h⟩
    simp [hp, hx, h]

theorem capRate_of_not {p : Profile} {r : Result}
    (h : ∀ x, r.rate = some x → (x >ʲ getMaxSafeBasal p) = false) : capRate p r = r := by
  unfold capRate
  cases hr : r.rate with
  | none => rfl
  | some x => simp [h x hr]

/-- **F-04, nothing else changed.** If oref0 issues no rate above `maxSafeBasal`, the
    fixed result is oref0's result. -/
theorem determineBasalF04_eq (inp : DBInputs) (h : ¬ TriggerF04 inp) :
    determineBasalF04 inp = determineBasal inp := by
  unfold determineBasalF04
  cases hp : inp.profile with
  | none => rfl
  | some p =>
    simp only
    apply capRate_of_not
    intro x hx
    cases hc : (x >ʲ getMaxSafeBasal p)
    · rfl
    · exact absurd ((triggerF04_iff inp).2 ⟨p, x, hp, hx, hc⟩) h

theorem basalScale_cases (x : JsNum) (m : Option String) :
    basalScale x m = 10 ∨ basalScale x m = 20 ∨ basalScale x m = 40 := by
  unfold basalScale lowestRateScale
  split
  · split
    · split <;> simp
    · simp
  · split <;> simp

/-- The JavaScript computation of `round_basal.down` on a number `M` with scale `s`. -/
theorem roundBasalDown_fin (M : Rat) (m : Option String) :
    roundBasalDown (.fin M) m =
      if M < rd (((rd (M * basalScale (.fin M) m)).floor : Rat) / basalScale (.fin M) m)
      then .fin (rd (rd (((rd (M * basalScale (.fin M) m)).floor : Rat) - 1) / basalScale (.fin M) m))
      else .fin (rd (((rd (M * basalScale (.fin M) m)).floor : Rat) / basalScale (.fin M) m)) := by
  have hs : basalScale (.fin M) m ≠ 0 := by
    rcases basalScale_cases (.fin M) m with h | h | h <;> rw [h] <;> decide
  unfold roundBasalDown
  simp only [fin_mul, mathFloor, fin_div hs, gt_fin, ofNat_eq, fin_sub, decide_eq_true_eq]

/-- The integer `k = ⌊rd(M·s)⌋` of `round_basal.down`, for `0 ≤ M ≤ 2^30`. -/
theorem roundBasalDown_k {M s : Rat} (h0 : 0 ≤ M) (h1 : M ≤ 2 ^ 30) (spos : 0 < s) (sle : s ≤ 40) :
    0 ≤ (rd (M * s)).floor ∧ (rd (M * s)).floor ≤ 137438953472 ∧
      ((rd (M * s)).floor : Rat) - 1 ≤ M * s - 1 / 2 := by
  have hMs0 : 0 ≤ M * s := Rat.mul_nonneg h0 (Rat.le_of_lt spos)
  have hMs : M * s ≤ 2 ^ 36 := by
    have a : M * s ≤ M * 40 := Rat.mul_le_mul_of_nonneg_left sle h0
    have b : M * 40 ≤ 2 ^ 30 * 40 := Rat.mul_le_mul_of_nonneg_right h1 (by decide)
    grind
  have hy0 : 0 ≤ rd (M * s) := rd_nonneg hMs0
  obtain ⟨-, hyle⟩ := rd_close hMs0
  have hKy : ((rd (M * s)).floor : Rat) ≤ rd (M * s) := Rat.floor_le _
  have tl := tiny_le
  have tp := tiny_pos
  refine ⟨Rat.le_floor_iff.mpr (by simpa using hy0), ?_, ?_⟩
  · have : ((rd (M * s)).floor : Rat) ≤ ((137438953472 : Int) : Rat) := by
      have : ((137438953472 : Int) : Rat) = 137438953472 := rfl
      grind
    exact Rat.intCast_le_intCast.mp this
  · have : M * s / 9007199254740992 + tiny ≤ 1 / 2 := by grind
    grind

/-- `rd (k - 1) = k - 1` for the integers of `round_basal.down`. -/
theorem rd_int_sub_one {K : Int} (h0 : 0 ≤ K) (h1 : K ≤ 137438953472) : rd ((K : Rat) - 1) = (K : Rat) - 1 := by
  have h := rd_intCast (n := K - 1) (by omega)
  rw [Rat.intCast_sub] at h
  exact h

/-- `round_basal.down` of a number `M` with `0 ≤ M ≤ 2^30` that is a double is a number
    between 0 and `M`. -/
theorem roundBasalDown_le {M : Rat} (m : Option String) (hd : rd M = M) (h0 : 0 ≤ M) (h1 : M ≤ 2 ^ 30) :
    ∃ r, roundBasalDown (.fin M) m = .fin r ∧ 0 ≤ r ∧ r ≤ M := by
  rw [roundBasalDown_fin]
  generalize hs : basalScale (.fin M) m = s
  have hs' : s = 10 ∨ s = 20 ∨ s = 40 := hs ▸ basalScale_cases _ _
  have spos : 0 < s := by rcases hs' with h | h | h <;> subst h <;> decide
  have sle : s ≤ 40 := by rcases hs' with h | h | h <;> subst h <;> decide
  obtain ⟨hK0, hK1, hKM⟩ := roundBasalDown_k h0 h1 spos sle
  generalize (rd (M * s)).floor = K at hK0 hK1 hKM ⊢
  have hK0' : (0 : Rat) ≤ K := by exact_mod_cast hK0
  split
  · rename_i hgt
    refine ⟨_, rfl, ?_, ?_⟩
    · -- K ≥ 1, because rd (K / s) > M ≥ 0
      have hKpos : 1 ≤ K := by
        by_cases hc : 1 ≤ K
        · exact hc
        · have : K = 0 := by omega
          subst this
          simp at hgt
          have := Binary64.rd_nonpos (show (0 : Rat) ≤ 0 by grind)
          grind
      rw [rd_int_sub_one hK0 hK1]
      apply rd_nonneg
      apply div_nonneg' spos
      have : (1 : Rat) ≤ K := by exact_mod_cast hKpos
      grind
    · rw [rd_int_sub_one hK0 hK1]
      have : ((K : Rat) - 1) / s ≤ M := by
        rw [div_le_iff_le_mul spos]
        grind
      have := rd_mono this
      rwa [hd] at this
  · rename_i hle
    exact ⟨_, rfl, rd_nonneg (div_nonneg' spos hK0'), by grind⟩

/-- **`round_basal.down` is at most one pump step below.** For `M` a double with
    `0 ≤ M ≤ 2^30`, `round_basal.down M` is a number `r` with `0 ≤ r ≤ M` and
    `M ≤ r + 1/s` up to double rounding, where `s` is the pump-step scale at `M`
    (one step is `1/s` U/h). So the fix never lands more than one step below `M`. -/
theorem roundBasalDown_grid {M : Rat} (m : Option String) (hd : rd M = M) (h0 : 0 ≤ M) (h1 : M ≤ 2 ^ 30) :
    ∃ r, roundBasalDown (.fin M) m = .fin r ∧ 0 ≤ r ∧ r ≤ M ∧
      M ≤ r + 1 / basalScale (.fin M) m + M / 2 ^ 50 + 1 / 2 ^ 90 := by
  obtain ⟨r, hr, r0, r1⟩ := roundBasalDown_le m hd h0 h1
  refine ⟨r, hr, r0, r1, ?_⟩
  rw [roundBasalDown_fin] at hr
  generalize hs : basalScale (.fin M) m = s at hr ⊢
  have hs' : s = 10 ∨ s = 20 ∨ s = 40 := hs ▸ basalScale_cases _ _
  have spos : 0 < s := by rcases hs' with h | h | h <;> subst h <;> decide
  have sle : s ≤ 40 := by rcases hs' with h | h | h <;> subst h <;> decide
  obtain ⟨hK0, hK1, -⟩ := roundBasalDown_k h0 h1 spos sle
  have hMs0 : 0 ≤ M * s := Rat.mul_nonneg h0 (Rat.le_of_lt spos)
  obtain ⟨hy1, hy2⟩ := rd_close hMs0
  have hKlt := Rat.lt_floor_add_one (rd (M * s))
  have hKle := Rat.floor_le (rd (M * s))
  generalize hy : rd (M * s) = y at hy1 hy2 hKlt hKle hr hK0 hK1
  generalize (y).floor = K at hK0 hK1 hKlt hKle hr
  push_cast at hKlt
  have hK0' : (0 : Rat) ≤ K := by exact_mod_cast hK0
  have tl := tiny_le
  have tp := tiny_pos
  have hKs0 : 0 ≤ (K : Rat) / s := div_nonneg' spos hK0'
  obtain ⟨a1, a2⟩ := rd_close hKs0
  split at hr
  · rename_i hgt
    have hKpos : (1 : Rat) ≤ K := by
      by_cases hc : (1 : Int) ≤ K
      · exact_mod_cast hc
      · have : K = 0 := by omega
        subst this
        simp at hgt
        have := Binary64.rd_nonpos (show (0 : Rat) ≤ 0 by grind)
        grind
    rw [rd_int_sub_one hK0 hK1] at hr
    cases hr
    have hK1s : 0 ≤ ((K : Rat) - 1) / s := div_nonneg' spos (by grind)
    obtain ⟨b1, -⟩ := rd_close hK1s
    rcases hs' with e | e | e <;> subst e <;> grind
  · cases hr
    rcases hs' with e | e | e <;> subst e <;> grind

/-- **F-04, the fix works.** If oref0 issues a rate above `maxSafeBasal = M` (the trigger),
    where `M` is a double with `0 ≤ M ≤ 2^30`, then the fixed result issues a rate `r` with
    `0 ≤ r ≤ M`, and its duration and microbolus are oref0's. (Every number read from JSON is
    a double, and `M ≤ max_basal`; `ValidInput` gives both, V10.) -/
theorem f04_fixed {inp : DBInputs} (ht : TriggerF04 inp) {p : Profile} (hp : inp.profile = some p) {M : Rat}
    (hM : getMaxSafeBasal p = .fin M) (hd : rd M = M) (h0 : 0 ≤ M) (h1 : M ≤ 2 ^ 30) :
    ∃ r, (determineBasalF04 inp).rate = some (.fin r) ∧ 0 ≤ r ∧ r ≤ M ∧
      (determineBasalF04 inp).duration = (determineBasal inp).duration ∧
      (determineBasalF04 inp).units = (determineBasal inp).units := by
  obtain ⟨p', x, hp', hx, hgt⟩ := (triggerF04_iff inp).1 ht
  rw [hp] at hp'; cases hp'
  obtain ⟨r, hr, r0, r1⟩ := roundBasalDown_le p.model hd h0 h1
  have e : determineBasalF04 inp = { (determineBasal inp).addReason ("; " ++ JsFmt.numToString x ++
      "U/hr is above maxSafeBasal " ++ JsFmt.numToString (getMaxSafeBasal p) ++ ": setting " ++
      JsFmt.numToString (roundBasalDown (getMaxSafeBasal p) p.model) ++ "U/hr")
      with rate := some (roundBasalDown (getMaxSafeBasal p) p.model) } := by
    have hge : (getMaxSafeBasal p ≥ʲ 0) = true := by rw [hM]; simpa using h0
    unfold determineBasalF04 capRate
    rw [hp]
    simp only [hx, hgt, hge, Bool.and_self, ite_true]
  rw [e]
  refine ⟨r, ?_, r0, r1, rfl, rfl⟩
  simp only [hM, hr]

/-- The F-04 example (FINDINGS) through `determine_basal`: `current_basal` 0.5,
    `max_basal` 0.83, BG 300 and rising. oref0 issues 0.85 U/h above `maxSafeBasal` 0.83;
    the fixed version issues 0.8 U/h. -/
theorem f04_example :
    let inp : DBInputs :=
      { glucose_status := some { glucose := some 300, delta := some 5, short_avgdelta := some 5, long_avgdelta := some 5, date := some (.fin 1795003200000) }
        currenttemp := some { duration := some 0, rate := some 0, temp := some "absolute" },
        iob_data := some (.single { iob := some 0, activity := some 0 }),
        profile := some { reviewProfile with current_basal := some 0.5, max_basal := some 0.83 },
        autosens_data := some { ratio := some 1 }, meal_data := some {}, clock := { now := 1795003200000 } }
    TriggerF04 inp ∧ (determineBasal inp).rate = some 0.85 ∧ (determineBasalF04 inp).rate = some 0.8 := by
  decide +kernel

/-! ### The F-04 step on any result (used for F-12 and the combined version) -/

theorem nan_gt (x : JsNum) : (JsNum.nan >ʲ x) = false := by cases x <;> rfl

/-- The rate after the F-04 step. -/
theorem capRate_rate_eq (p : Profile) (U : Result) :
    (capRate p U).rate = (match U.rate with
      | some x => if (x >ʲ getMaxSafeBasal p && getMaxSafeBasal p ≥ʲ 0) = true
          then some (roundBasalDown (getMaxSafeBasal p) p.model) else some x
      | none => none) := by
  unfold capRate
  cases h : U.rate with
  | none => exact h
  | some x =>
    dsimp only
    split
    · rfl
    · exact h

/-- The F-04 step leaves a result alone if it issues no rate or rate 0. -/
theorem capRate_of_zero {p : Profile} {U : Result} (h : U.rate = some 0 ∨ U.rate = none) : capRate p U = U := by
  have hz : ((0 : JsNum) >ʲ getMaxSafeBasal p && getMaxSafeBasal p ≥ʲ 0) = false := by
    cases getMaxSafeBasal p with
    | nan => rfl
    | fin m =>
      show (decide (m < 0) && decide (0 ≤ m)) = false
      by_cases hm : m < 0
      · have : ¬ (0 ≤ m) := by grind
        simp [hm, this]
      · simp [hm]
  unfold capRate
  rcases h with h | h <;> rw [h]
  dsimp only
  split
  · rename_i hc; rw [hz] at hc; cases hc
  · rfl

/-- After the F-04 step a finite rate is at most `maxSafeBasal = M` (a double in `[0, 2^30]`):
    it is the rate before the step, or `round_basal.down M` replacing a rate above `M`. -/
theorem capRate_rate {p : Profile} {U : Result} {M r : Rat} (hM : getMaxSafeBasal p = .fin M)
    (hd : rd M = M) (h0 : 0 ≤ M) (h1 : M ≤ 2 ^ 30) (h : (capRate p U).rate = some (.fin r)) :
    (U.rate = some (.fin r) ∧ r ≤ M) ∨ (0 ≤ r ∧ r ≤ M ∧ ∃ x, U.rate = some (.fin x) ∧ M < x) := by
  rw [capRate_rate_eq, hM] at h
  cases hU : U.rate with
  | none => rw [hU] at h; cases h
  | some x =>
    rw [hU] at h
    cases x with
    | nan => simp [nan_gt] at h
    | fin x =>
      by_cases hx : M < x
      · have hc : ((JsNum.fin x >ʲ .fin M) && (JsNum.fin M ≥ʲ 0)) = true := by simp [hx, h0]
        simp only [hc, ite_true] at h
        obtain ⟨r', hr', r0, r1⟩ := roundBasalDown_le p.model hd h0 h1
        rw [hr'] at h; cases h
        exact Or.inr ⟨r0, r1, x, rfl, hx⟩
      · have hc : ((JsNum.fin x >ʲ .fin M) && (JsNum.fin M ≥ʲ 0)) = false := by simp [hx]
        simp only [hc, Bool.false_eq_true, ite_false] at h
        cases h
        exact Or.inl ⟨rfl, by grind⟩

theorem capRate_units (p : Profile) (r : Result) : (capRate p r).units = r.units := by
  unfold capRate; split
  · dsimp only; split <;> rfl
  · rfl

theorem capRate_duration (p : Profile) (r : Result) : (capRate p r).duration = r.duration := by
  unfold capRate; split
  · dsimp only; split <;> rfl
  · rfl

/-- **F-04, the fix issues the largest grid rate below the cap (up to double rounding).**
    Under the hypotheses of `f04_fixed`, the fixed rate `r` satisfies `0 ≤ r ≤ M` and is at
    most one pump step `1/s` below `M`, where `s` is `round_basal`'s scale at `M`. So the fix
    cannot under-dose by more than one step (`f04_fixed` alone would allow rate 0). -/
theorem f04_fixed_step {inp : DBInputs} (ht : TriggerF04 inp) {p : Profile} (hp : inp.profile = some p) {M : Rat}
    (hM : getMaxSafeBasal p = .fin M) (hd : rd M = M) (h0 : 0 ≤ M) (h1 : M ≤ 2 ^ 30) :
    ∃ r, (determineBasalF04 inp).rate = some (.fin r) ∧ 0 ≤ r ∧ r ≤ M ∧
      M ≤ r + 1 / basalScale (.fin M) p.model + M / 2 ^ 50 + 1 / 2 ^ 90 ∧
      (determineBasalF04 inp).duration = (determineBasal inp).duration ∧
      (determineBasalF04 inp).units = (determineBasal inp).units := by
  obtain ⟨p', x, hp', hx, hgt⟩ := (triggerF04_iff inp).1 ht
  rw [hp] at hp'; cases hp'
  obtain ⟨r, hr, r0, r1, r2⟩ := roundBasalDown_grid p.model hd h0 h1
  have hge : (getMaxSafeBasal p ≥ʲ 0) = true := by rw [hM]; simpa using h0
  have e : (determineBasalF04 inp).rate = some (roundBasalDown (getMaxSafeBasal p) p.model) := by
    unfold determineBasalF04
    rw [hp, capRate_rate_eq, hx]
    simp only [hgt, hge, Bool.and_self, ite_true]
  refine ⟨r, ?_, r0, r1, r2, ?_, ?_⟩
  · rw [e, hM, hr]
  · unfold determineBasalF04; rw [hp]; exact capRate_duration _ _
  · unfold determineBasalF04; rw [hp]; exact capRate_units _ _

end LeanAID.Fixed
