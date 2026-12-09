/-
  LeanAID.Fixed.Proofs.Formula — the corrected version's H2 and H4 restated with the limits
  written out from the inputs, as `LeanAID.Proofs.Formula` does for oref0.
-/
import LeanAID.Fixed.Proofs.Safety
import LeanAID.Proofs.Formula

namespace LeanAID.Fixed

open LeanAID LeanAID.Proofs JsNum
open LeanAID.Binary64 (rd)

/-- **R5, R6, R7 for the corrected version, with the limits written out.** The conclusion of
    `microbolus_limits_formula`, under `ValidInputFixed`: `u > 0`, `u` at most R5's
    `maxBolus` (`r5MaxBolus`), IOB plus `u` at most `max_iob`, and the rounded time since the
    last bolus above R7's `SMBInterval` (`r7Interval`), all up to double rounding. -/
theorem microbolus_limits_fixed_formula {inp : DBInputs} (hv : ValidInputFixed inp) {u : Rat}
    (hu : (determineBasalFixed inp).units = some (.fin u)) :
    ∃ pre, dbPrelude inp = .ok pre ∧ inp.profile = some pre.p ∧ inp.meal_data = some pre.meal ∧
      (inp.iob_data = some (.single pre.iobd) ∨ ∃ ts, inp.iob_data = some (.array (pre.iobd :: ts))) ∧
      0 < u ∧
      (∀ cb m, pre.p.current_basal = some (.fin cb) →
        r5Minutes pre.p pre.iobd.iob (r5MealIR pre.meal pre.p) = some m →
        u ≤ r5MaxBolus cb m + r5MaxBolus cb m / 2 ^ 50 + 1 / 2 ^ 90) ∧
      (∃ i mi : Rat, pre.iobd.iob = some (.fin i) ∧ pre.p.max_iob = some (.fin mi) ∧
        i + u ≤ mi + (mi - i) / 2 ^ 44 + 1 / 2 ^ 79) ∧
      (∃ t, pre.iobd.lastBolusTime = some (.fin t) ∧ r7Interval pre.p < r7Age inp.clock.now t) :=
  h2_formula_of (microbolus_limits_fixed hv hu)

/-- **R11 for the corrected version, with the adjusted basal written out.** The conclusion
    of `iob_at_max_formula`, for the corrected prelude: no microbolus, and every finite rate
    set is between 0 and R11's adjusted basal (`r11Basal`). The exceptions of
    `iob_at_max_fixed` apply. -/
theorem iob_at_max_fixed_formula {inp : DBInputs} (hv : ValidInput inp) {pre : Pre}
    (hpre : dbPreludeF11 inp = .ok pre) {p : Profile} (hp : inp.profile = some p)
    {i mi : Rat} (hi : pre.iobd.iob = some (.fin i)) (hmi : p.max_iob = some (.fin mi)) (hle : mi ≤ i) :
    (determineBasalFixed inp).units = none ∧
    ∀ cb mn mx r, p.current_basal = some (.fin cb) → p.min_bg = some (.fin mn) →
      p.max_bg = some (.fin mx) → (determineBasalFixed inp).rate = some (.fin r) →
      0 ≤ r ∧ r ≤ r11Basal p cb (r11Ratio p inp.autosens_data (rd (rd (mn + mx) / 2))) := by
  have hpre' := dbPreludeF11_ok hpre
  obtain ⟨hu, b, hb, hr⟩ := iob_at_max_fixed hv hpre hi (prelude_max_iob hpre' hp hmi) hle
  refine ⟨hu, fun cb mn mx r hcb hmn hmax hrr => ?_⟩
  rw [prelude_basal_r11 hpre' hp hcb hmn hmax] at hb
  cases hb; exact hr r hrr

end LeanAID.Fixed
