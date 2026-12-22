import LeanAID.Spec.SafeCheck
import LeanAID.Proofs.ValidCheck

/-!
# What `--safe` guarantees about the input it accepts

`aid-lean determine-basal --safe` calls `safeRefusals` on the `DBInputs` that it then
decides, and refuses the input if the list is not empty (`App/Main.lean`).

**Theorems.**
- `safeRefusals_nil_iff`: `safeRefusals inp = []` holds exactly when `SafeAccepted inp`
  holds: `validInputB inp`, a glucose status with a date that `DateFmt.timeClip` reads as a
  number, a profile with a numeric `dia`, and meal data, when given, where truthy `carbs`
  come with a numeric `lastCarbTime` and truthy `mealCOB` comes with positive `carbs`, and
  with noise from 2 up to 3, a numeric `noisyCGMTargetMultiplier`.
- `safe_accepts_valid`: an input with no refusal satisfies `ValidInput`, the hypothesis of
  the safety theorems (H1-H6), and the other conditions of `SafeAccepted`.

Not covered: the refusals at the JSON level (null or wrongly typed values, repeated keys,
numbers too large for a double, unreadable autosens or meal files), and the JSON reader that
builds `DBInputs` from the files. The link between `App/Main.lean` and `safeRefusals` is
the code, not a theorem.

Research artifact. Not for dosing insulin.
-/

namespace LeanAID.Proofs

open LeanAID

/-- The conditions on the model input that `--safe` checks. -/
structure SafeAccepted (inp : DBInputs) : Prop where
  /-- the profile and autosens data pass `validInputB` (V0-V10) -/
  valid : validInputB inp = true
  /-- the glucose status has a date that the controller reads as a number (not F-11) -/
  dated : ∃ gs d, inp.glucose_status = some gs ∧ DateFmt.timeClip gs.date.js = .fin d
  /-- the profile has a numeric `dia` (not F-31) -/
  dia : ∃ p d, inp.profile = some p ∧ p.dia = some (.fin d)
  /-- truthy `carbs` come with a numeric `lastCarbTime` (not F-06) -/
  carbsTime : ∀ m, inp.meal_data = some m → m.carbs.truthyN = true → ∃ t, m.lastCarbTime = some (.fin t)
  /-- truthy `mealCOB` comes with positive numeric `carbs` (not F-23) -/
  cobCarbs : ∀ m, inp.meal_data = some m → m.mealCOB.truthyN = true → ∃ c, m.carbs = some (.fin c) ∧ 0 < c
  /-- noise from 2 up to 3 comes with a numeric `noisyCGMTargetMultiplier` (not F-29) -/
  noise : ∀ gs p n, inp.glucose_status = some gs → inp.profile = some p → gs.noise = some (.fin n) →
    2 ≤ n → n < 3 → ∃ m, p.noisyCGMTargetMultiplier = some (.fin m)

theorem carbsTimeOk_iff (m : MealData) :
    carbsTimeOk m = true ↔ (m.carbs.truthyN = true → ∃ t, m.lastCarbTime = some (.fin t)) := by
  unfold carbsTimeOk
  cases m.carbs.truthyN with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_or, true_implies]
    split <;> simp_all

theorem cobCarbsOk_iff (m : MealData) :
    cobCarbsOk m = true ↔ (m.mealCOB.truthyN = true → ∃ c, m.carbs = some (.fin c) ∧ 0 < c) := by
  unfold cobCarbsOk
  cases m.mealCOB.truthyN with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_or, true_implies]
    split <;> simp_all

theorem datedOk_iff (inp : DBInputs) :
    datedOk inp = true ↔ ∃ gs d, inp.glucose_status = some gs ∧ DateFmt.timeClip gs.date.js = .fin d := by
  unfold datedOk
  split
  · rename_i gs hgs
    split <;> simp_all
  · simp_all

theorem diaOk_iff (inp : DBInputs) :
    diaOk inp = true ↔ ∃ p d, inp.profile = some p ∧ p.dia = some (.fin d) := by
  unfold diaOk
  split
  · rename_i p hp
    split <;> simp_all
  · simp_all

theorem noiseOk_iff (inp : DBInputs) :
    noiseOk inp = true ↔ ∀ gs p n, inp.glucose_status = some gs → inp.profile = some p →
      gs.noise = some (.fin n) → 2 ≤ n → n < 3 → ∃ m, p.noisyCGMTargetMultiplier = some (.fin m) := by
  unfold noiseOk
  cases hg : inp.glucose_status with
  | none => simp
  | some gs =>
    cases hp : inp.profile with
    | none => simp
    | some p =>
      rcases hn : gs.noise with _ | (_ | n)
      · simp only [hn, Option.js, JsNum.ofOpt]
        constructor
        · intro _ gs' p' n' hgs' _ hn'; cases hgs'; rw [hn] at hn'; cases hn'
        · intro _; simp [JsNum.ge, JsNum.le]
      · simp only [hn, Option.js, JsNum.ofOpt]
        constructor
        · intro _ gs' p' n' hgs' _ hn'; cases hgs'; rw [hn] at hn'; cases hn'
        · intro _; simp [JsNum.ge, JsNum.le]
      · simp only [hn, Option.js, JsNum.ofOpt, show (2 : JsNum) = .fin 2 from rfl,
          show (3 : JsNum) = .fin 3 from rfl, JsNum.ge_fin]
        constructor
        · intro h gs' p' n' hgs' hp' hn' h2 h3
          cases hgs'; cases hp'; rw [hn] at hn'; cases hn'
          have h3' : ¬ (3 : Rat) ≤ n := by grind
          simp only [h2, h3', decide_true, decide_false, Bool.not_false, Bool.and_self, Bool.not_true,
            Bool.false_or] at h
          split at h
          · exact ⟨_, by assumption⟩
          · cases h
        · intro h
          by_cases h2 : (2 : Rat) ≤ n
          · by_cases h3 : (3 : Rat) ≤ n
            · simp [h3]
            · obtain ⟨m, hm⟩ := h gs p n rfl rfl hn h2 (by grind)
              simp [hm]
          · simp [h2]

theorem meal_ok_iff {f : MealData → Bool} {P : MealData → Prop} (hf : ∀ m, f m = true ↔ P m)
    (o : Option MealData) : (o.map f).getD true = true ↔ ∀ m, o = some m → P m := by
  cases o with
  | none => simp
  | some m => simp [hf]

/-- **What `--safe` accepts.** `safeRefusals inp` is empty exactly when `SafeAccepted inp`
    holds. -/
theorem safeRefusals_nil_iff (inp : DBInputs) : safeRefusals inp = [] ↔ SafeAccepted inp := by
  unfold safeRefusals
  simp only [List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Bool.not_eq_true,
    Bool.not_eq_false]
  rw [meal_ok_iff carbsTimeOk_iff, meal_ok_iff cobCarbsOk_iff, datedOk_iff, diaOk_iff, noiseOk_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h3, h4, h2, h5, h6⟩
  · rintro ⟨h1, h3, h4, h2, h5, h6⟩
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

/-- **An input that `--safe` accepts is valid.** If `safeRefusals inp = []`, then
    `ValidInput inp`, the hypothesis of the safety theorems, holds, and so do the other
    conditions of `SafeAccepted`: a dated glucose status, a numeric `dia`, meal data
    without the F-06 and F-23 triggers, and no noisy reading without a multiplier (F-29).
    It does not say that the decision has no NaN. -/
theorem safe_accepts_valid {inp : DBInputs} (h : safeRefusals inp = []) :
    ValidInput inp ∧ SafeAccepted inp :=
  have hs := (safeRefusals_nil_iff inp).mp h
  ⟨validInputB_sound hs.valid, hs⟩

end LeanAID.Proofs
