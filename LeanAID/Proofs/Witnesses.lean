/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
-/
import LeanAID.Proofs.LowFloor

/-!
# The hypotheses of the headline theorems can hold together

Each theorem below is a concrete, valid input (`validInputB`, sound by `validInputB_sound`)
on which the prelude succeeds and the other hypotheses of a headline theorem hold, and on
which oref0 actually issues something, so the theorem is not vacuous there. All are
kernel-checked (`decide +kernel`).
-/

namespace LeanAID.Proofs

open JsNum

/-- oref0's test profile with microboluses always enabled. -/
def smbProfile : Profile := { reviewProfile with enableSMB_always := some true }

/-- Glucose 250 and rising 5 mg/dL per 5 minutes, no IOB, last bolus an hour ago,
    microboluses allowed. -/
def smbInput : DBInputs :=
  { lowInput smbProfile 250 5 1 with
    microBolusAllowed := true,
    iob_data := some (.single { iob := some 0, activity := some 0, lastBolusTime := some (.fin (1795003200000 - 3600000)) }) }

/-- **H3 (`low_glucose_suspend_54`) is not vacuous.** oref0's test profile (`min_bg` 110,
    `resistance_lowers_target` unset), glucose 45 mg/dL falling 2 mg/dL per 5 minutes: the
    input is valid, the prelude succeeds, and oref0 sets a zero temp. -/
theorem low_glucose_suspend_54_witness :
    let inp := lowInput reviewProfile 45 (-2) 1
    validInputB inp = true ∧
      (match dbPrelude inp with | .ok _ => true | .error _ => false) = true ∧
      (determineBasal inp).rate = some 0 := by
  decide +kernel


/-- **H2 (R5-R7) is not vacuous.** On a valid input whose prelude succeeds, oref0 issues a
    microbolus of 0.5 U, so the hypotheses of `microbolus_limits` and
    `microbolus_limits_formula` hold on an input that gives a microbolus. -/
theorem microbolus_witness :
    validInputB smbInput = true ∧
      (match dbPrelude smbInput with | .ok _ => true | .error _ => false) = true ∧
      (determineBasal smbInput).units = some (.fin (1/2)) := by
  decide +kernel

/-- `smbInput` with IOB 3 U, above oref0's test profile's `max_iob` of 2.5 U. -/
def iobMaxInput : DBInputs :=
  { smbInput with iob_data := some (.single { iob := some 3, activity := some 0, lastBolusTime := some (.fin (1795003200000 - 3600000)) }) }

/-- **H4 (`iob_at_max_formula`) is not vacuous.** IOB 3 U against `max_iob` 2.5 U, glucose
    250 and rising: the input is valid, the prelude succeeds, and oref0 issues a finite rate
    and no microbolus. -/
theorem iob_at_max_witness :
    validInputB iobMaxInput = true ∧
      (match dbPrelude iobMaxInput with | .ok _ => true | .error _ => false) = true ∧
      (determineBasal iobMaxInput).units = none ∧
      (match (determineBasal iobMaxInput).rate with | some (.fin _) => true | _ => false) = true := by
  decide +kernel

end LeanAID.Proofs
