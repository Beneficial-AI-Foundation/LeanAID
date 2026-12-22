/-
  LeanAID.Spec.SafeCheck — the refusals of `aid-lean determine-basal --safe` that are
  decided on the model input, as one pure function. `App/Main.lean` calls it on the same
  `DBInputs` that it then decides. `LeanAID/Proofs/SafeCheck.lean` proves what an accepted
  input satisfies (`safeRefusals_nil_iff`, `safe_accepts_valid`).

  The other refusals of `--safe` are about the JSON files, not the model input: a `null` or
  wrongly typed value (D4), a key that appears twice, a number too large for a double (D2),
  and an autosens or meal file that cannot be read or parsed. They are checked in
  `App/Main.lean` and are not covered here.
-/
import LeanAID.Spec.ValidCheck

namespace LeanAID

/-- A refusal of `--safe` decided on the model input. -/
inductive SafeRefusal where
  /-- the profile or the autosens data fail `validInputB` (V0-V10) -/
  | invalid
  /-- the meal data has carbs but no numeric `lastCarbTime` (F-06) -/
  | carbsNoTime
  /-- the glucose status has no date in JavaScript's date range (F-11) -/
  | undated
  /-- the profile has no numeric `dia`, so insulin on board computed from it is 0 (F-31) -/
  | noDia
  /-- the meal data has `mealCOB` but no positive `carbs` (F-23) -/
  | cobNoCarbs
  /-- the glucose status has noise from 2 up to 3 and the profile has no numeric
      `noisyCGMTargetMultiplier`, so the targets are NaN (F-29) -/
  | noisyNoMultiplier
  deriving DecidableEq, Repr

/-- The meal data has no truthy `carbs`, or a numeric `lastCarbTime`. -/
def carbsTimeOk (m : MealData) : Bool :=
  !m.carbs.truthyN || (match m.lastCarbTime with | some (.fin _) => true | _ => false)

/-- The meal data has no truthy `mealCOB`, or positive numeric `carbs`. -/
def cobCarbsOk (m : MealData) : Bool :=
  !m.mealCOB.truthyN || (match m.carbs with | some (.fin c) => decide (0 < c) | _ => false)

/-- The glucose status exists and its date, read as the controller reads it
    (`DateFmt.timeClip`), is a number. -/
def datedOk (inp : DBInputs) : Bool :=
  match inp.glucose_status with
  | some gs => match DateFmt.timeClip gs.date.js with | .fin _ => true | .nan => false
  | none => false

/-- The profile exists and its `dia` is a number. -/
def diaOk (inp : DBInputs) : Bool :=
  match inp.profile with
  | some p => match p.dia with | some (.fin _) => true | _ => false
  | none => false

/-- Noise from 2 up to 3 comes with a numeric `noisyCGMTargetMultiplier`. (From 3 on, oref0
    treats the reading as unreliable and does not use the targets.) -/
def noiseOk (inp : DBInputs) : Bool :=
  match inp.glucose_status, inp.profile with
  | some gs, some p =>
    !(gs.noise.js ≥ʲ 2 && !(gs.noise.js ≥ʲ 3)) ||
      (match p.noisyCGMTargetMultiplier with | some (.fin _) => true | _ => false)
  | _, _ => true

/-- The refusals of `--safe` decided on `inp`, in the order `aid-lean` prints them. -/
def safeRefusals (inp : DBInputs) : List SafeRefusal :=
  (if validInputB inp then [] else [.invalid]) ++
  (if (inp.meal_data.map carbsTimeOk).getD true then [] else [.carbsNoTime]) ++
  (if datedOk inp then [] else [.undated]) ++
  (if diaOk inp then [] else [.noDia]) ++
  (if (inp.meal_data.map cobCarbsOk).getD true then [] else [.cobNoCarbs]) ++
  (if noiseOk inp then [] else [.noisyNoMultiplier])

/-- The message `aid-lean --safe` prints for a refusal. -/
def SafeRefusal.message : SafeRefusal → String
  | .invalid => "profile or autosens outside the valid domain (V0-V10)"
  | .carbsNoTime => "meal data has carbs but no numeric lastCarbTime (F-06)"
  | .undated => "glucose reading has no valid date (F-11)"
  | .noDia => "profile has no numeric dia, so insulin on board computed from it is 0 (F-31)"
  | .cobNoCarbs => "meal data has mealCOB but no positive carbs (F-23)"
  | .noisyNoMultiplier => "glucose noise is 2 or more and the profile has no numeric noisyCGMTargetMultiplier, so the targets are NaN (F-29)"

end LeanAID
