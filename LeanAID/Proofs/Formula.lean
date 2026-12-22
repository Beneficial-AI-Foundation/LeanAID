/-
  LeanAID.Proofs.Formula — headline theorems H2 (microbolus limits) and H4 (IOB at or above
  max_iob) restated with the limits written out from the inputs, instead of through
  oref0's own helper functions (`smbMaxBolus`, `smbInterval`, `lastBolusAge`,
  `adjustedBasal`). A wrong formula in one of those helpers then breaks a proof here.

  The formulas are transcribed from oref0's source (the requirements R5, R7 and R11 name
  the quantities but do not fix every case), with JavaScript's double arithmetic: each
  product or quotient is rounded to a double (`rd`), and oref0's `round(x, d)` is
  `rts x (10^d)`.
-/
import LeanAID.Proofs.Headline
import LeanAID.Proofs.Lifted

namespace LeanAID.Proofs

open JsNum
open Binary64 (rd)

/-! ### Written-out formulas -/

/-- R5's meal insulin requirement, `round(mealCOB / carb_ratio, 3)` (line 1080); `none`
    when it is not a number (a field missing or not a number, or `carb_ratio = 0`). -/
def r5MealIR (m : MealData) (p : Profile) : Option Rat :=
  match m.mealCOB, p.carb_ratio with
  | some (.fin cob), some (.fin cr) => if cr = 0 then none else some (rts (rd (cob / cr)) 1000)
  | _, _ => none

/-- R5's minutes of basal for `maxBolus` (lines 1081-1093): 30 when
    `maxSMBBasalMinutes` is missing; otherwise, when IOB is positive and above the meal
    insulin requirement (no announced carbs cover it), `maxUAMSMBBasalMinutes` (30 when it
    is missing, 0 or not a number); otherwise `maxSMBBasalMinutes`. `none` when the minutes
    used are not a number. -/
def r5Minutes (p : Profile) (iob : Option JsNum) (mealIR : Option Rat) : Option Rat :=
  match p.maxSMBBasalMinutes with
  | none => some 30
  | some ms =>
    let uam : Bool := match iob, mealIR with
      | some (.fin i), some r => decide (r < i) && decide (0 < i)
      | _, _ => false
    if uam then
      (match p.maxUAMSMBBasalMinutes with
       | some (.fin u) => if u = 0 then some 30 else some u
       | _ => some 30)
    else
      (match ms with
       | .fin m => some m
       | .nan => none)

/-- R5's `maxBolus`: `round(current_basal × minutes / 60, 1)`. -/
def r5MaxBolus (cb mins : Rat) : Rat := rts (rd (rd (cb * mins) / 60)) 10

/-- R7's `SMBInterval` (lines 1105-1108): the profile's value clamped to [1, 10], or 3
    when it is missing, 0 or not a number. -/
def r7Interval (p : Profile) : Rat :=
  match p.SMBInterval with
  | some (.fin v) =>
    if v = 0 then 3 else
      let w := if 1 ≤ v then v else 1
      if 10 ≤ w then 10 else w
  | _ => 3

/-- R7's minutes since the last bolus, rounded to 0.1 (line 1072). -/
def r7Age (now t : Rat) : Rat := rts (rd (rd (now - t) / 60000)) 10

/-! ### oref0's helpers compute these formulas -/

theorem pow10_one : pow10 1 = 10 := by decide +kernel

/-- oref0's `smbMaxBolus` computes R5's formula. -/
theorem mealIR_r5 (m : MealData) (p : Profile) :
    rnd (m.mealCOB.js / p.carb_ratio.js) 3 =
      match r5MealIR m p with
      | some r => .fin r
      | none => .nan := by
  unfold r5MealIR
  rcases m.mealCOB with _ | (_ | cob) <;> rcases p.carb_ratio with _ | (_ | cr) <;> try rfl
  by_cases h : cr = 0
  · simp [Option.js, JsNum.ofOpt, h]; rfl
  · simp only [Option.js, JsNum.ofOpt, h, ite_false]
    rw [fin_div h, rnd, rnd_fin, pow10_three]

theorem uam_r5 (iob : Option JsNum) (mir : Option Rat) :
    ((iob.js >ʲ (match mir with | some r => JsNum.fin r | none => .nan)) && (iob.js >ʲ 0)) =
      (match iob, mir with
       | some (.fin i), some r => decide (r < i) && decide (0 < i)
       | _, _ => false) := by
  rcases iob with _ | (_ | i) <;> rcases mir with _ | r <;> rfl

theorem maxb_fin (cb m : Rat) :
    rnd (JsNum.fin cb * JsNum.fin m / 60) 1 = .fin (r5MaxBolus cb m) := by
  show rnd (JsNum.fin cb * JsNum.fin m / JsNum.fin 60) 1 = _
  rw [fin_mul, fin_div (by decide), rnd, rnd_fin, pow10_one]; rfl

theorem smbMaxBolus_r5 (c : Ctx) {cb : Rat} (hcb : c.p.current_basal = some (.fin cb)) :
    smbMaxBolus c =
      match r5Minutes c.p c.iobd.iob (r5MealIR c.meal c.p) with
      | some m => .fin (r5MaxBolus cb m)
      | none => .nan := by
  unfold smbMaxBolus r5Minutes r5MaxBolus
  simp only [mealIR_r5]
  rw [uam_r5]
  simp only [hcb, Option.js, JsNum.ofOpt]
  rcases c.p.maxSMBBasalMinutes with _ | ms
  · exact maxb_fin cb 30
  · simp only [Option.isNone, Bool.false_eq_true, ite_false]
    generalize (match c.iobd.iob, r5MealIR c.meal c.p with
      | some (.fin i), some r => decide (r < i) && decide (0 < i)
      | _, _ => false) = b
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      rcases ms with _ | m
      · rfl
      · exact maxb_fin cb m
    · simp only [ite_true]
      rcases c.p.maxUAMSMBBasalMinutes with _ | (_ | u)
      · exact maxb_fin cb 30
      · exact maxb_fin cb 30
      · by_cases hu : u = 0
        · simp [Option.truthyN, JsNum.truthy, hu]; exact maxb_fin cb 30
        · simp [Option.truthyN, JsNum.truthy, hu]; exact maxb_fin cb u

/-- oref0's `smbInterval` computes R7's interval. -/
theorem smbInterval_r7 (p : Profile) : smbInterval p = .fin (r7Interval p) := by
  unfold smbInterval r7Interval
  rcases h : p.SMBInterval with _ | (_ | v)
  · rfl
  · rfl
  · by_cases hv : v = 0
    · simp [Option.truthyN, JsNum.truthy, hv]; rfl
    · simp [Option.truthyN, JsNum.truthy, hv]
      rfl

/-- oref0's bolus-age check, written out: if the rounded age exceeds `x`, the last bolus
    time is a number `t` and `x < r7Age now t`. -/
theorem lastBolusAge_r7 (c : Ctx) {x : Rat} (h : (lastBolusAge c >ʲ .fin x) = true) :
    ∃ t, c.iobd.lastBolusTime = some (.fin t) ∧ x < r7Age c.clock.now t := by
  unfold lastBolusAge at h
  rcases ht : c.iobd.lastBolusTime with _ | (_ | t)
  · simp [ht, Option.js, JsNum.ofOpt] at h
  · simp [ht, Option.js, JsNum.ofOpt] at h
  · refine ⟨t, rfl, ?_⟩
    simp only [ht, Option.js, JsNum.ofOpt, fin_sub] at h
    rw [show (60000 : JsNum) = .fin 60000 from rfl, fin_div (by decide), rnd, rnd_fin, pow10_one,
      gt_fin] at h
    simpa [r7Age] using h

/-- The prelude reads the meal data unchanged. -/
theorem prelude_meal {inp : DBInputs} {pre : Pre} (h : dbPrelude inp = .ok pre) :
    inp.meal_data = some pre.meal := by
  unfold dbPrelude at h
  cases h1 : stProfile inp <;> simp only [h1, bind, Except.bind] at h
  · cases h
  rename_i p
  cases h2 : stGlucose inp p <;> simp only [h2] at h
  · cases h
  rename_i g
  cases h3 : stTargets p <;> simp only [h3] at h
  · cases h
  rename_i mm
  cases h4 : stIob inp <;> simp only [h4] at h
  · cases h
  rename_i io
  cases h5 : stPumpHistory inp p io.1 <;> simp only [h5] at h
  · cases h
  cases h6 : stEventual inp (eventualVals g p (sensOf p inp.autosens_data
      (sensitivityRatioOf p inp.autosens_data ((mm.1 + mm.2) / 2))) io.1) <;> simp only [h6] at h
  · cases h
  cases h7 : stMeal inp <;> simp only [h7, pure, Except.pure] at h
  · cases h
  rename_i meal
  cases h
  unfold stMeal at h7
  split at h7
  · cases h7
  · cases h7; assumption

/-- The IOB tick the prelude uses is `iob_data` itself, or the first element of the array. -/
theorem prelude_iobd {inp : DBInputs} {pre : Pre} (h : dbPrelude inp = .ok pre) :
    inp.iob_data = some (.single pre.iobd) ∨ ∃ ts, inp.iob_data = some (.array (pre.iobd :: ts)) := by
  obtain ⟨p, g, mm, io, ct, meal, -, -, -, h4, -, -, -, -, hio, -⟩ := prelude_ok h
  rw [hio]
  unfold stIob at h4
  rcases hd : inp.iob_data with _ | (t | ts)
  · simp [hd] at h4
  · simp [hd] at h4
    split at h4
    · cases h4
    · cases h4; exact Or.inl rfl
  · simp [hd] at h4
    rcases ts with _ | ⟨t, _ | ⟨t2, ts⟩⟩
    · simp at h4
    · simp at h4
    · simp at h4
      split at h4
      · cases h4
      · cases h4; exact Or.inr ⟨_, rfl⟩

theorem dbPredict_fields (inp : DBInputs) (pre : Pre) :
    (dbPredict inp pre).p = pre.p ∧ (dbPredict inp pre).meal = pre.meal ∧
    (dbPredict inp pre).iobd = pre.iobd ∧ (dbPredict inp pre).clock = inp.clock :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### H2 with the limits written out -/

/-- The step from the form of `microbolus_limits` to its written-out form; used for oref0
    and for the corrected version. -/
theorem h2_formula_of {inp : DBInputs} {u : Rat}
    (h : ∃ pre, dbPrelude inp = .ok pre ∧
      let c := dbPredict inp pre
      0 < u ∧
      (∀ mb, smbMaxBolus c = .fin mb → u ≤ mb + mb / 2 ^ 50 + 1 / 2 ^ 90) ∧
      (∃ i mi : Rat, pre.iobd.iob = some (.fin i) ∧ pre.max_iob = .fin mi ∧
        i + u ≤ mi + (mi - i) / 2 ^ 44 + 1 / 2 ^ 79) ∧
      (lastBolusAge c >ʲ smbInterval pre.p) = true) :
    ∃ pre, dbPrelude inp = .ok pre ∧ inp.profile = some pre.p ∧ inp.meal_data = some pre.meal ∧
      (inp.iob_data = some (.single pre.iobd) ∨ ∃ ts, inp.iob_data = some (.array (pre.iobd :: ts))) ∧
      0 < u ∧
      (∀ cb m, pre.p.current_basal = some (.fin cb) →
        r5Minutes pre.p pre.iobd.iob (r5MealIR pre.meal pre.p) = some m →
        u ≤ r5MaxBolus cb m + r5MaxBolus cb m / 2 ^ 50 + 1 / 2 ^ 90) ∧
      (∃ i mi : Rat, pre.iobd.iob = some (.fin i) ∧ pre.p.max_iob = some (.fin mi) ∧
        i + u ≤ mi + (mi - i) / 2 ^ 44 + 1 / 2 ^ 79) ∧
      (∃ t, pre.iobd.lastBolusTime = some (.fin t) ∧ r7Interval pre.p < r7Age inp.clock.now t) := by
  obtain ⟨pre, hpre, hpos, hmb, ⟨i, mi, hi, hmi, hiu⟩, hgap⟩ := h
  obtain ⟨p, -, -, -, -, -, h1, -, -, -, -, -, hpp, -, -, -, -, -, -, hmx, -⟩ := prelude_ok hpre
  refine ⟨pre, hpre, ?_, prelude_meal hpre, prelude_iobd hpre, hpos, ?_, ?_, ?_⟩
  · rw [hpp]; exact stProfile_ok h1
  · intro cb m hcb hm
    apply hmb
    rw [smbMaxBolus_r5 (dbPredict inp pre) hcb]
    show (match r5Minutes pre.p pre.iobd.iob (r5MealIR pre.meal pre.p) with
      | some m => JsNum.fin (r5MaxBolus cb m) | none => .nan) = _
    rw [hm]
  · refine ⟨i, mi, hi, ?_, hiu⟩
    rw [hmx] at hmi; rw [hpp]
    rcases h : p.max_iob with _ | (_ | x) <;> simp [h, Option.js, JsNum.ofOpt] at hmi
    rw [hmi]
  · rw [smbInterval_r7] at hgap
    exact lastBolusAge_r7 _ hgap

/-- **H2 (R5, R6, R7) with the limits written out.** For valid input, if `determine_basal`
    issues a microbolus of `u` units (a finite number), then the prelude succeeded with
    the profile, meal data and IOB of the input, and:
    * `u > 0`;
    * `u` is at most R5's `maxBolus = round(current_basal × minutes / 60, 1)`
      (`r5MaxBolus`), where the minutes (`r5Minutes`) are 30 without
      `maxSMBBasalMinutes`; `maxUAMSMBBasalMinutes` (default 30) when IOB is positive and
      above `round(mealCOB / carb_ratio, 3)`; otherwise `maxSMBBasalMinutes`;
    * IOB plus `u` is at most the profile's `max_iob` (R6);
    * the last bolus time is a number `t`, and the time since it, rounded to 0.1 minute
      (`r7Age`), exceeds R7's `SMBInterval` (`r7Interval`: the profile's value clamped to
      [1, 10], default 3).
    The bounds hold up to double rounding, as in `microbolus_limits` (F-16). The formulas
    are not taken from oref0's helpers: `smbMaxBolus_r5`, `smbInterval_r7` and
    `lastBolusAge_r7` prove that the helpers compute them. When the minutes are not a number
    the `maxBolus` bound is not stated. That `u` is a whole number of bolus increments is
    `microbolus_increment`. -/
theorem microbolus_limits_formula {inp : DBInputs} (hv : ValidInput inp) {u : Rat}
    (hu : (determineBasal inp).units = some (.fin u)) :
    ∃ pre, dbPrelude inp = .ok pre ∧ inp.profile = some pre.p ∧ inp.meal_data = some pre.meal ∧
      (inp.iob_data = some (.single pre.iobd) ∨ ∃ ts, inp.iob_data = some (.array (pre.iobd :: ts))) ∧
      0 < u ∧
      (∀ cb m, pre.p.current_basal = some (.fin cb) →
        r5Minutes pre.p pre.iobd.iob (r5MealIR pre.meal pre.p) = some m →
        u ≤ r5MaxBolus cb m + r5MaxBolus cb m / 2 ^ 50 + 1 / 2 ^ 90) ∧
      (∃ i mi : Rat, pre.iobd.iob = some (.fin i) ∧ pre.p.max_iob = some (.fin mi) ∧
        i + u ≤ mi + (mi - i) / 2 ^ 44 + 1 / 2 ^ 79) ∧
      (∃ t, pre.iobd.lastBolusTime = some (.fin t) ∧ r7Interval pre.p < r7Age inp.clock.now t) :=
  h2_formula_of (microbolus_limits hv hu)

/-! ### H4 with the adjusted basal written out -/

/-- R11: whether `sensitivityRatio` comes from a temp target (lines 259-260): a temp target
    is set and is above 100 with `exercise_mode` or `high_temptarget_raises_sensitivity`, or
    below 100 with `low_temptarget_lowers_sensitivity`. -/
def r11UsesTempTarget (p : Profile) (t : Rat) : Bool :=
  ((p.exercise_mode.truthy || p.high_temptarget_raises_sensitivity.truthy) &&
      p.temptargetSet.truthy && decide (100 < t)) ||
    (p.low_temptarget_lowers_sensitivity.truthy && p.temptargetSet.truthy && decide (t < 100))

/-- R11's ratio from a temp target `t` (lines 253-276): with `h = half_basal_exercise_target`
    (default 160) and `c = h − 100`, the ratio is `c / (c + t − 100)`, or `autosens_max`
    when `c · (c + t − 100) ≤ 0`; then at most `autosens_max`, rounded to 2 decimals.
    `none` when `autosens_max` is not a number (the ratio is then NaN). -/
def r11TempTargetRatio (p : Profile) (t : Rat) : Option Rat :=
  match p.autosens_max with
  | some (.fin amax) =>
    let h : Rat := match p.half_basal_exercise_target with
      | some (.fin h) => if h = 0 then 160 else h
      | _ => 160
    let c := rd (h - 100)
    let d := rd (rd (c + t) - 100)
    let raw := if rd (c * d) ≤ 0 then amax else rd (c / d)
    some (rts (if raw ≤ amax then raw else amax) 100)
  | _ => none

/-- R11's `sensitivityRatio` (lines 249-281): from the temp target, or else autosens's
    ratio. `none` when it is missing or not a number. -/
def r11Ratio (p : Profile) (autosens : Option Autosens) (t : Rat) : Option Rat :=
  if r11UsesTempTarget p t then r11TempTargetRatio p t
  else match autosens with
    | some { ratio := some (.fin r) } => some r
    | _ => none

/-- R11's adjusted basal (lines 142, 282-284): `round_basal(current_basal × ratio)` when the
    ratio is a non-zero number, else `round_basal(current_basal)`. -/
def r11Basal (p : Profile) (cb : Rat) (ratio : Option Rat) : Rat :=
  match ratio with
  | some r => if r = 0 then rbR cb p.model else rbR (rd (cb * r)) p.model
  | none => rbR cb p.model

theorem halfBasal_r11 (p : Profile) :
    halfBasalTargetOf p = .fin (match p.half_basal_exercise_target with
      | some (.fin h) => if h = 0 then 160 else h
      | _ => 160) := by
  unfold halfBasalTargetOf
  rcases p.half_basal_exercise_target with _ | (_ | h)
  · rfl
  · rfl
  · by_cases hh : h = 0 <;> simp [Option.truthyN, JsNum.truthy, hh, Option.js, JsNum.ofOpt] <;> rfl

theorem tempTargetRatio_r11 (p : Profile) (t : Rat) :
    rnd (JsNum.min (tempTargetRatio p (.fin t)) p.autosens_max.js) 2 =
      match r11TempTargetRatio p t with
      | some r => .fin r
      | none => .nan := by
  unfold r11TempTargetRatio
  rcases ha : p.autosens_max with _ | (_ | amax)
  · simp only [Option.js, JsNum.ofOpt]; cases tempTargetRatio p (.fin t) <;> rfl
  · simp only [Option.js, JsNum.ofOpt]; cases tempTargetRatio p (.fin t) <;> rfl
  · simp only
    generalize hh : (match p.half_basal_exercise_target with
      | some (.fin h) => if h = 0 then (160 : Rat) else h
      | _ => 160) = hb
    have ht : tempTargetRatio p (.fin t) =
        (let c := rd (hb - 100); let d := rd (rd (c + t) - 100)
         if rd (c * d) ≤ 0 then JsNum.fin amax else JsNum.fin (rd (c / d))) := by
      unfold tempTargetRatio
      rw [halfBasal_r11, hh]
      simp only [show (100 : JsNum) = .fin 100 from rfl, show (0 : JsNum) = .fin 0 from rfl,
        fin_sub, fin_add, fin_mul, le_fin, ha, Option.js, JsNum.ofOpt]
      split
      · rename_i hc; simp only [decide_eq_true_eq] at hc; simp [hc]
      · rename_i hc
        simp only [decide_eq_true_eq] at hc
        have hd : rd (rd (rd (hb - 100) + t) - 100) ≠ 0 := by
          intro h0; apply hc; rw [h0]; simp
        simp only [hc, ite_false]; rw [fin_div hd]
    rw [ht]
    simp only [Option.js, JsNum.ofOpt]
    split <;> (rw [min_fin, rnd, rnd_fin, pow10_two])

theorem sensRatio_eq (p : Profile) (a : Option Autosens) (t : Rat) :
    sensitivityRatioOf p a (.fin t) =
      if r11UsesTempTarget p t then some (rnd (JsNum.min (tempTargetRatio p (.fin t)) p.autosens_max.js) 2)
      else (match a with | some a => a.ratio | none => none) := rfl

theorem adjustedBasal_r11 (p : Profile) (a : Option Autosens) (t : Rat) {cb : Rat}
    (hcb : p.current_basal = some (.fin cb)) :
    adjustedBasal p (sensitivityRatioOf p a (.fin t)) = .fin (r11Basal p cb (r11Ratio p a t)) := by
  have base : profileCurrentBasal p = .fin (rbR cb p.model) := by
    unfold profileCurrentBasal; rw [hcb]; exact roundBasal_fin cb p.model
  rw [sensRatio_eq]; unfold r11Ratio
  cases r11UsesTempTarget p t
  · simp only [Bool.false_eq_true, ite_false]
    rcases a with _ | ⟨_ | (_ | r)⟩
    · unfold adjustedBasal; simpa [Option.truthyN, r11Basal] using base
    · unfold adjustedBasal; simpa [Option.truthyN, r11Basal] using base
    · unfold adjustedBasal; simpa [Option.truthyN, JsNum.truthy, r11Basal] using base
    · unfold adjustedBasal
      by_cases hr : r = 0
      · simpa [Option.truthyN, JsNum.truthy, r11Basal, hr] using base
      · simp [Option.truthyN, JsNum.truthy, r11Basal, hr, hcb, Option.js, JsNum.ofOpt, roundBasal_fin]
  · simp only [ite_true]
    rw [tempTargetRatio_r11]
    rcases r11TempTargetRatio p t with _ | r
    · unfold adjustedBasal; simpa [Option.truthyN, JsNum.truthy, r11Basal] using base
    · unfold adjustedBasal
      by_cases hr : r = 0
      · simpa [Option.truthyN, JsNum.truthy, r11Basal, hr] using base
      · simp [Option.truthyN, JsNum.truthy, r11Basal, hr, hcb, Option.js, JsNum.ofOpt, roundBasal_fin]

/-- The basal of a successful prelude is R11's written-out adjusted basal. -/
theorem prelude_basal_r11 {inp : DBInputs} {pre : Pre} (hpre : dbPrelude inp = .ok pre)
    {p : Profile} (hp : inp.profile = some p) {cb mn mx : Rat}
    (hcb : p.current_basal = some (.fin cb)) (hmn : p.min_bg = some (.fin mn))
    (hmax : p.max_bg = some (.fin mx)) :
    pre.basal = .fin (r11Basal p cb (r11Ratio p inp.autosens_data (rd (rd (mn + mx) / 2)))) := by
  obtain ⟨p', g, mm, io, ct, meal, h1, -, h3, -, -, -, -, -, -, -, -, -, hbasal, -, -⟩ := prelude_ok hpre
  have hpe : p' = p := by have := stProfile_ok h1; rw [hp] at this; cases this; rfl
  rw [hpe] at hbasal h3
  have hmm : mm = (.fin mn, .fin mx) := by
    unfold stTargets at h3; rw [hmn, hmax] at h3; cases h3; rfl
  have ht : (mm.1 + mm.2) / 2 = JsNum.fin (rd (rd (mn + mx) / 2)) := by
    rw [hmm]; show (JsNum.fin mn + JsNum.fin mx) / JsNum.fin 2 = _
    rw [fin_add, fin_div (by decide)]
  rw [hbasal, ht, adjustedBasal_r11 p _ _ hcb]

/-- The `max_iob` of a successful prelude is the profile's. -/
theorem prelude_max_iob {inp : DBInputs} {pre : Pre} (hpre : dbPrelude inp = .ok pre)
    {p : Profile} (hp : inp.profile = some p) {mi : Rat} (hmi : p.max_iob = some (.fin mi)) :
    pre.max_iob = .fin mi := by
  obtain ⟨p', -, -, -, -, -, h1, -, -, -, -, -, -, -, -, -, -, -, -, hmx, -⟩ := prelude_ok hpre
  have hpe : p' = p := by have := stProfile_ok h1; rw [hp] at this; cases this; rfl
  rw [hmx, hpe, hmi]; rfl

/-- **H4 (R11) with the adjusted basal written out.** For valid input whose prelude
    succeeds, if IOB (from `iob_data`) is at least the profile's `max_iob`, then no
    microbolus is issued and every finite rate set is between 0 and R11's adjusted basal
    `round_basal(current_basal × sensitivityRatio)` (`r11Basal`). The ratio (`r11Ratio`)
    comes from a temp target when one is set and the profile enables it (`c / (c + t − 100)`
    with `c = half_basal_exercise_target − 100`, at most `autosens_max`, rounded to 2
    decimals), or else from autosens; `t` is the target `(min_bg + max_bg) / 2`.
    These formulas are not taken from oref0's `adjustedBasal`: `adjustedBasal_r11` proves
    that oref0 computes them. The exceptions of `iob_at_max` apply: a running temp kept
    within 20 % of this basal, a cancel resuming the scheduled basal, and NaN rates are
    not covered. -/
theorem iob_at_max_formula {inp : DBInputs} (hv : ValidInput inp) {pre : Pre}
    (hpre : dbPrelude inp = .ok pre) {p : Profile} (hp : inp.profile = some p)
    {i mi : Rat} (hi : pre.iobd.iob = some (.fin i)) (hmi : p.max_iob = some (.fin mi)) (hle : mi ≤ i) :
    (determineBasal inp).units = none ∧
    ∀ cb mn mx r, p.current_basal = some (.fin cb) → p.min_bg = some (.fin mn) →
      p.max_bg = some (.fin mx) → (determineBasal inp).rate = some (.fin r) →
      0 ≤ r ∧ r ≤ r11Basal p cb (r11Ratio p inp.autosens_data (rd (rd (mn + mx) / 2))) := by
  obtain ⟨hu, b, hb, hr⟩ := iob_at_max hv hpre hi (prelude_max_iob hpre hp hmi) hle
  refine ⟨hu, fun cb mn mx r hcb hmn hmax hrr => ?_⟩
  rw [prelude_basal_r11 hpre hp hcb hmn hmax] at hb
  cases hb; exact hr r hrr

/-- The `iob` field of the IOB input: of the single record, or of the first record of an
    array, as oref0 reads it. -/
def inputIob (inp : DBInputs) : Option JsNum :=
  match inp.iob_data with
  | some (.single d) => d.iob
  | some (.array (d :: _)) => d.iob
  | _ => none

/-- **H4 with the IOB read from the input.** As `iob_at_max_formula`, with the hypothesis
    `iob ≥ max_iob` stated on the input's IOB data (`inputIob`) instead of the prelude's. -/
theorem iob_at_max_input {inp : DBInputs} (hv : ValidInput inp) {pre : Pre}
    (hpre : dbPrelude inp = .ok pre) {p : Profile} (hp : inp.profile = some p)
    {i mi : Rat} (hi : inputIob inp = some (.fin i)) (hmi : p.max_iob = some (.fin mi)) (hle : mi ≤ i) :
    (determineBasal inp).units = none ∧
    ∀ cb mn mx r, p.current_basal = some (.fin cb) → p.min_bg = some (.fin mn) →
      p.max_bg = some (.fin mx) → (determineBasal inp).rate = some (.fin r) →
      0 ≤ r ∧ r ≤ r11Basal p cb (r11Ratio p inp.autosens_data (rd (rd (mn + mx) / 2))) := by
  have hi' : pre.iobd.iob = some (.fin i) := by
    unfold inputIob at hi
    rcases prelude_iobd hpre with h | ⟨ts, h⟩ <;> rw [h] at hi <;> exact hi
  exact iob_at_max_formula hv hpre hp hi' hmi hle

/-- The target R11's ratio is computed from: `(min_bg + max_bg) / 2`, or 100 when either is
    not a number. 100 is the value at which `r11UsesTempTarget` is false, which is what
    oref0's comparisons give for a NaN target: the ratio is then autosens's. -/
def r11Target (p : Profile) : Rat :=
  match p.min_bg, p.max_bg with
  | some (.fin mn), some (.fin mx) => rd (rd (mn + mx) / 2)
  | _, _ => 100

theorem r11Ratio_100 (p : Profile) (a : Option Autosens) :
    adjustedBasal p (sensitivityRatioOf p a .nan) = adjustedBasal p (sensitivityRatioOf p a (.fin 100)) := by
  have h : sensitivityRatioOf p a .nan = sensitivityRatioOf p a (.fin 100) := by
    rw [sensRatio_eq]
    cases a <;> simp [sensitivityRatioOf, r11UsesTempTarget, JsNum.gt, JsNum.lt]
  rw [h]

/-- As `prelude_basal_r11`, for any targets: `min_bg` and `max_bg` need not be numbers. -/
theorem prelude_basal_r11_any {inp : DBInputs} {pre : Pre} (hpre : dbPrelude inp = .ok pre)
    {p : Profile} (hp : inp.profile = some p) {cb : Rat} (hcb : p.current_basal = some (.fin cb)) :
    pre.basal = .fin (r11Basal p cb (r11Ratio p inp.autosens_data (r11Target p))) := by
  obtain ⟨p', g, mm, io, ct, meal, h1, -, h3, -, -, -, -, -, -, -, -, -, hbasal, -, -⟩ := prelude_ok hpre
  have hpe : p' = p := by have := stProfile_ok h1; rw [hp] at this; cases this; rfl
  rw [hpe] at hbasal h3
  have nan : (mm.1 + mm.2) / 2 = JsNum.nan → r11Target p = 100 →
      pre.basal = .fin (r11Basal p cb (r11Ratio p inp.autosens_data (r11Target p))) := by
    intro ht h100
    rw [hbasal, ht, r11Ratio_100, adjustedBasal_r11 p _ _ hcb, h100]
  unfold stTargets at h3
  rcases hmn : p.min_bg with _ | (_ | mn)
  · rw [hmn] at h3; simp at h3
  · rcases hmax : p.max_bg with _ | mx
    · rw [hmn, hmax] at h3; simp at h3
    · rw [hmn, hmax] at h3; cases h3
      exact nan (by cases mx <;> rfl) (by simp [r11Target, hmn])
  · rcases hmax : p.max_bg with _ | (_ | mx)
    · rw [hmn, hmax] at h3; simp at h3
    · rw [hmn, hmax] at h3; cases h3
      exact nan rfl (by simp [r11Target, hmn, hmax])
    · have := prelude_basal_r11 hpre hp hcb hmn hmax
      simpa [r11Target, hmn, hmax] using this

/-- **H4 for any targets.** As `iob_at_max_input`, without the hypothesis that `min_bg` and
    `max_bg` are numbers (`r11Target`), and with `current_basal` taken from valid input. -/
theorem iob_at_max_any_target {inp : DBInputs} (hv : ValidInput inp) {pre : Pre}
    (hpre : dbPrelude inp = .ok pre) {p : Profile} (hp : inp.profile = some p)
    {i mi : Rat} (hi : inputIob inp = some (.fin i)) (hmi : p.max_iob = some (.fin mi)) (hle : mi ≤ i) :
    (determineBasal inp).units = none ∧
    ∃ cb, p.current_basal = some (.fin cb) ∧ ∀ r, (determineBasal inp).rate = some (.fin r) →
      0 ≤ r ∧ r ≤ r11Basal p cb (r11Ratio p inp.autosens_data (r11Target p)) := by
  have hi' : pre.iobd.iob = some (.fin i) := by
    unfold inputIob at hi
    rcases prelude_iobd hpre with h | ⟨ts, h⟩ <;> rw [h] at hi <;> exact hi
  obtain ⟨hu, b, hb, hr⟩ := iob_at_max hv hpre hi' (prelude_max_iob hpre hp hmi) hle
  obtain ⟨p', hp', vp⟩ := hv.profile
  rw [hp] at hp'; cases hp'
  obtain ⟨cb, hcb, -⟩ := vp.current_basal
  rw [prelude_basal_r11_any hpre hp hcb] at hb
  cases hb
  exact ⟨hu, cb, hcb, hr⟩

/-- **R10 with the adjusted basal written out.** As `low_eventual_rate_le_basal`, with the
    bound stated as R11's formula `round_basal(current_basal × sensitivityRatio)`
    (`r11Basal`, `r11Ratio`) instead of oref0's own `adjustedBasal`, so a wrong
    `adjustedBasal` breaks it (`prelude_basal_r11`). The eventual BG is still oref0's, and
    `min_bg` is oref0's adjusted one (`pre.min_bg`). -/
theorem low_eventual_rate_le_basal_formula {inp : DBInputs} (hv : ValidInput inp) {pre : Pre}
    (hpre : dbPrelude inp = .ok pre) (hev : ((dbPredict inp pre).eventualBG' <ʲ pre.min_bg) = true)
    {p : Profile} (hp : inp.profile = some p) {cb mn mx : Rat}
    (hcb : p.current_basal = some (.fin cb)) (hmn : p.min_bg = some (.fin mn))
    (hmax : p.max_bg = some (.fin mx)) :
    ∀ r, (determineBasal inp).rate = some (.fin r) →
      0 ≤ r ∧ r ≤ r11Basal p cb (r11Ratio p inp.autosens_data (rd (rd (mn + mx) / 2))) := by
  obtain ⟨b, hb, hr⟩ := low_eventual_rate_le_basal hv hpre hev
  rw [prelude_basal_r11 hpre hp hcb hmn hmax] at hb
  cases hb; exact hr

end LeanAID.Proofs
