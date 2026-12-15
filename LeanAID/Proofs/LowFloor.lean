/-
  LeanAID.Proofs.LowFloor — R8 with an absolute glucose level: when the profile's `min_bg`
  is at least 69 mg/dL (and two settings cannot lower or erase it), oref0 suspends at any
  glucose below 54 mg/dL that is not rising. And the counterexamples that show each
  condition is needed.
-/
import LeanAID.Proofs.Formula
import LeanAID.Spec.ValidCheck
import LeanAID.Proofs.Findings

namespace LeanAID.Proofs

open JsNum
open Binary64 (rd rd_mono rd_err)

theorem rd_nat_small (n : Nat) (h : n ≤ 1000) : rd (n : Rat) = n := Binary64.rd_natCast (by omega)

theorem rd_54 : rd 54 = 54 := by have := rd_nat_small 54 (by decide); simpa using this
theorem rd_69 : rd 69 = 69 := by have := rd_nat_small 69 (by decide); simpa using this

/-- oref0's `threshold = min_bg − 0.5 × (min_bg − 40)` (line 329), in doubles. -/
theorem thresholdOf_fin (v : Rat) :
    thresholdOf (.fin v) = .fin (rd (v - rd ((1/2) * rd (v - 40)))) := by
  unfold thresholdOf
  rw [show (0.5 : JsNum) = .fin (1/2) by decide +kernel]
  show JsNum.fin v - JsNum.fin (1/2) * (JsNum.fin v - JsNum.fin 40) = _
  simp only [fin_sub, fin_mul]

theorem pow2_53_small : Binary64.pow2 (-53) ≤ 1/1000 := by decide +kernel
theorem pow2_1075_small : Binary64.pow2 (-1075) ≤ 1/1000 := by decide +kernel
theorem pow2_nonneg (e : Int) : 0 ≤ Binary64.pow2 e := Rat.le_of_lt (Binary64.pow2_pos e)

theorem rd_le_approx {x : Rat} (hx : 0 ≤ x) : rd x ≤ x + x / 1000 + 1/1000 := by
  have e := (rd_err x).1
  simp only [hx, ite_true] at e
  have h1 : x * Binary64.pow2 (-53) ≤ x * (1/1000) := Rat.mul_le_mul_of_nonneg_left pow2_53_small hx
  have h2 := pow2_1075_small
  grind

/-- With `min_bg ≥ 69`, oref0's threshold is at least 54 (in doubles). -/
theorem threshold_ge_54 {v : Rat} (hv : 69 ≤ v) : 54 ≤ rd (v - rd ((1/2) * rd (v - 40))) := by
  have hy0 : 0 ≤ rd (v - 40) := Binary64.rd_nonneg (by grind)
  have hy := rd_le_approx (x := v - 40) (by grind)
  have hh := rd_le_approx (x := (1/2) * rd (v - 40)) (by grind)
  have : (54 : Rat) ≤ v - rd ((1/2) * rd (v - 40)) := by grind
  have := rd_mono this
  rwa [rd_54] at this

/-- oref0's `round(x)` (0 digits) keeps a lower bound `k` that is a small whole number. -/
theorem rnd0_ge {x : Rat} {k : Nat} (hk : k ≤ 1000) (h : (k : Rat) ≤ x) :
    ∃ y, rnd (.fin x) = .fin y ∧ (k : Rat) ≤ y := by
  refine ⟨_, rnd_fin x 0, ?_⟩
  unfold rts
  simp only [pow10, Rat.mul_one]
  rw [show ∀ q : Rat, q / 1 = q from fun q => by grind]
  have h1 : (k : Rat) ≤ rd x := by have := rd_mono h; rwa [rd_nat_small k hk] at this
  have h2 : (k : Int) ≤ roundInt (rd x) := le_roundInt_iff.mpr (by push_cast; grind)
  have h3 : ((k : Int) : Rat) ≤ ((roundInt (rd x) : Int) : Rat) := by exact_mod_cast h2
  have := rd_mono h3
  push_cast at this
  rwa [rd_nat_small k hk] at this

/-- The `min_bg` oref0 uses after its adjustments (lines 294-326) stays at least 69 when the
    profile's is: a temp target keeps it; autosens can only raise it (`sensitivity_raises_target`
    with ratio below 1), since `resistance_lowers_target` is off; noisy CGM data multiplies it
    by at least 1.1 (capped at 200), since the multiplier is a number. -/
theorem adjustTargets_min_ge {p : Profile} {a : Option Autosens} {gs : GlucoseStatus} {m : Rat}
    (hm : 69 ≤ m) (hres : p.resistance_lowers_target.truthy = false)
    (hratio : ∀ a', a = some a' → ∃ r : Rat, a'.ratio = some (.fin r) ∧ 0 < r)
    (hnoise : (gs.noise.js ≥ʲ 2) = false ∨ ∃ x : Rat, p.noisyCGMTargetMultiplier = some (.fin x))
    (mx t0 : JsNum) :
    ∃ v, (adjustTargets p a gs (.fin m) mx t0).1 = .fin v ∧ 69 ≤ v := by
  -- step 1: autosens / temp target
  have step1 : ∃ v1 : Rat, 69 ≤ v1 ∧
      (adjustTargets p a gs (.fin m) mx t0).1 =
        (if gs.noise.js ≥ʲ 2 then rnd (JsNum.min 200 (.fin v1 * JsNum.max 1.1 p.noisyCGMTargetMultiplier.js))
         else .fin v1) := by
    unfold adjustTargets
    by_cases htt : p.temptargetSet.truthy = true
    · exact ⟨m, hm, by simp [htt]; split <;> simp⟩
    · cases a with
      | none => exact ⟨m, hm, by simp [htt]; split <;> simp⟩
      | some a' =>
        obtain ⟨r, hr, hr0⟩ := hratio a' rfl
        by_cases hc : (p.sensitivity_raises_target.truthy && decide (r < 1)) = true
        · have hr1 : r < 1 := by simp at hc; exact hc.2
          obtain ⟨y, hy, hy9⟩ := rnd0_ge (x := rd (rd (m - 60) / r)) (k := 9) (by decide) (by
            have h9 : (9 : Rat) ≤ rd (m - 60) := by
              have := rd_mono (show (9 : Rat) ≤ m - 60 by grind)
              rwa [show rd 9 = 9 from by simpa using rd_nat_small 9 (by decide)] at this
            have hdiv : rd (m - 60) ≤ rd (m - 60) / r := by
              have hx : 0 ≤ rd (m - 60) := by grind
              have hq : rd (m - 60) / r * r = rd (m - 60) := Rat.div_mul_cancel (by grind)
              have h1 : rd (m - 60) * r ≤ rd (m - 60) * 1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hr1) hx
              apply Classical.byContradiction; intro hn
              have h2 : rd (m - 60) / r * r < rd (m - 60) * r := Rat.mul_lt_mul_of_pos_right (by grind) hr0
              grind
            have := rd_mono (Rat.le_trans h9 hdiv)
            rwa [show rd 9 = 9 from by simpa using rd_nat_small 9 (by decide)] at this)
          refine ⟨rd (y + 60), ?_, ?_⟩
          · have := rd_mono (show (69 : Rat) ≤ y + 60 by push_cast at hy9; grind)
            rwa [rd_69] at this
          · have hr' : r ≠ 0 := Rat.ne_of_gt hr0
            have hmn : rnd ((JsNum.fin m - 60) / JsNum.fin r) + 60 = JsNum.fin (rd (y + 60)) := by
              rw [show (60 : JsNum) = .fin 60 from rfl, fin_sub, fin_div hr', hy, fin_add]
            simp [htt, hres, hr, hc, Option.js, JsNum.ofOpt]
            rw [hmn]
            split <;> rename_i hn <;> simp [hn]
        · exact ⟨m, hm, by simp [htt, hres, hr, hc, Option.js, JsNum.ofOpt]; split <;> rename_i hn <;> simp [hn]⟩
  obtain ⟨v1, hv1, he⟩ := step1
  rw [he]
  by_cases hn : (gs.noise.js ≥ʲ 2) = true
  · obtain ⟨x, hx⟩ : ∃ x : Rat, p.noisyCGMTargetMultiplier = some (.fin x) := by
      rcases hnoise with h | h
      · rw [hn] at h; cases h
      · exact h
    simp only [hn, ↓reduceIte]
    simp only [hx, Option.js, JsNum.ofOpt]
    have h11 : (1 : Rat) ≤ rd (11/10) := by decide +kernel
    rw [show (1.1 : JsNum) = .fin (rd (11/10)) by decide +kernel, max_fin, fin_mul,
      show (200 : JsNum) = .fin 200 from rfl, min_fin]
    have hw : (1 : Rat) ≤ (if rd (11/10) ≤ x then x else rd (11/10)) := by split <;> grind
    have hp : (69 : Rat) ≤ rd (v1 * (if rd (11/10) ≤ x then x else rd (11/10))) := by
      have h1 : v1 * 1 ≤ v1 * (if rd (11/10) ≤ x then x else rd (11/10)) :=
        Rat.mul_le_mul_of_nonneg_left hw (by grind)
      have := rd_mono (show (69 : Rat) ≤ v1 * (if rd (11/10) ≤ x then x else rd (11/10)) by grind)
      rwa [rd_69] at this
    obtain ⟨y, hy, hy69⟩ := rnd0_ge (k := 69) (by decide)
      (show ((69 : Nat) : Rat) ≤ (if (200 : Rat) ≤ rd (v1 * (if rd (11/10) ≤ x then x else rd (11/10))) then 200
        else rd (v1 * (if rd (11/10) ≤ x then x else rd (11/10)))) by push_cast; split <;> grind)
    exact ⟨y, hy, by push_cast at hy69; exact hy69⟩
  · simp only [Bool.not_eq_true] at hn
    simp only [hn]
    exact ⟨v1, rfl, hv1⟩

/-- The prelude's BG, trend and threshold, from the input. -/
theorem prelude_glucose {inp : DBInputs} {pre : Pre} (h : dbPrelude inp = .ok pre) {p : Profile}
    (hp : inp.profile = some p) {gs : GlucoseStatus} (hgs : inp.glucose_status = some gs) :
    pre.bg = gs.glucose.js ∧ pre.minDelta = JsNum.min gs.delta.js gs.short_avgdelta.js ∧
    ∃ mn mx, p.min_bg = some mn ∧ p.max_bg = some mx ∧
      pre.threshold = thresholdOf (adjustTargets p inp.autosens_data gs mn mx ((mn + mx) / 2)).1 := by
  unfold dbPrelude at h
  cases h1 : stProfile inp <;> simp only [h1, bind, Except.bind] at h
  · cases h
  rename_i p'
  have hpp : p' = p := by have := stProfile_ok h1; rw [hp] at this; cases this; rfl
  subst hpp
  cases h2 : stGlucose inp p' <;> simp only [h2] at h
  · cases h
  rename_i g
  have hg : g = gluVals (.fin inp.clock.now) gs := by
    unfold stGlucose at h2; rw [hgs] at h2; simp only at h2
    split at h2
    · cases h2
    · cases h2; rfl
  cases h3 : stTargets p' <;> simp only [h3] at h
  · cases h
  rename_i mm
  have hmm : ∃ mn mx, p'.min_bg = some mn ∧ p'.max_bg = some mx ∧ mm = (mn, mx) := by
    unfold stTargets at h3
    split at h3
    · cases h3; exact ⟨_, _, by assumption, by assumption, rfl⟩
    · cases h3
  obtain ⟨mn, mx, hmn, hmx, rfl⟩ := hmm
  cases h4 : stIob inp <;> simp only [h4] at h
  · cases h
  rename_i io
  cases h5 : stPumpHistory inp p' io.1 <;> simp only [h5] at h
  · cases h
  cases h6 : stEventual inp (eventualVals g p' (sensOf p' inp.autosens_data
      (sensitivityRatioOf p' inp.autosens_data ((mn + mx) / 2))) io.1) <;> simp only [h6] at h
  · cases h
  cases h7 : stMeal inp <;> simp only [h7, pure, Except.pure] at h
  · cases h
  cases h
  subst hg
  exact ⟨rfl, rfl, mn, mx, hmn, hmx, rfl⟩

/-- **H3 (R8) at an absolute glucose level.** For valid input whose prelude succeeds, if
    * the profile's `min_bg` is at least 69 mg/dL,
    * `resistance_lowers_target` is off (otherwise autosens can lower `min_bg` toward 60
      and the threshold toward 50, `resistance_lowers_threshold`), and
    * the CGM noise is below 2, or `noisyCGMTargetMultiplier` is a number (otherwise the
      threshold is NaN on noisy data and the suspend is skipped, `noisy_no_multiplier_no_suspend`),
    then at any glucose reading below 54 mg/dL that is not rising (oref0's `delta` and
    `short_avgdelta` not both positive), oref0 issues no microbolus and suspends: a zero temp
    of 30 to 120 minutes (or a NaN duration, F-23), or it leaves a running zero temp with more
    than 20 minutes left (the conclusion of `low_glucose_suspend_dur`). 54 is not oref0's own
    threshold: the theorem bounds that threshold (`threshold_ge_54`, through
    `adjustTargets_min_ge`), so a wrong threshold formula breaks it. With exact arithmetic
    `min_bg ≥ 68` would suffice; 69 leaves room for double rounding. A rising glucose below
    54 is not covered (oref0 may then skip the suspend, R9). -/
theorem low_glucose_suspend_54 {inp : DBInputs} (hv : ValidInput inp) {pre : Pre}
    (hpre : dbPrelude inp = .ok pre) {p : Profile} (hp : inp.profile = some p)
    {m : Rat} (hm : p.min_bg = some (.fin m)) (h69 : 69 ≤ m)
    (hres : p.resistance_lowers_target.truthy = false)
    {gs : GlucoseStatus} (hgs : inp.glucose_status = some gs)
    (hnoise : (gs.noise.js ≥ʲ 2) = false ∨ ∃ x : Rat, p.noisyCGMTargetMultiplier = some (.fin x))
    {b : Rat} (hb : gs.glucose = some (.fin b)) (hb54 : b < 54)
    (hfall : ¬ ∃ d1 d2 : Rat, gs.delta = some (.fin d1) ∧ gs.short_avgdelta = some (.fin d2) ∧
      0 < d1 ∧ 0 < d2) :
    (determineBasal inp).units = none ∧
    (((determineBasal inp).rate = some 0 ∧ ∃ D, (determineBasal inp).duration = some D ∧
        (D = .nan ∨ ∃ q : Int, D = .fin q ∧ 30 ≤ q ∧ q ≤ 120)) ∨
     ((determineBasal inp).rate = none ∧ (determineBasal inp).duration = none ∧
       ∃ c ctDur x, inp.currenttemp = some c ∧ c.duration = some (.fin ctDur) ∧ 20 < ctDur ∧
         c.rate = some (.fin x) ∧ (Binary64.rd x = x → x = 0))) := by
  obtain ⟨hbg, hmd, mn, mx, hmn, hmx, hth⟩ := prelude_glucose hpre hp hgs
  rw [hm] at hmn; cases hmn
  have hratio : ∀ a', inp.autosens_data = some a' → ∃ r : Rat, a'.ratio = some (.fin r) ∧ 0 < r := by
    intro a' ha; obtain ⟨r, hr, hr0, -⟩ := hv.autosens p a' hp ha; exact ⟨r, hr, hr0⟩
  obtain ⟨v, hv1, hv69⟩ := adjustTargets_min_ge (a := inp.autosens_data) (gs := gs) h69 hres hratio hnoise
    mx ((.fin m + mx) / 2)
  have hT : pre.threshold = .fin (rd (v - rd ((1/2) * rd (v - 40)))) := by
    rw [hth, hv1, thresholdOf_fin]
  have hT54 := threshold_ge_54 hv69
  have hlt : (pre.bg <ʲ pre.threshold) = true := by
    rw [hbg, hT, hb]; simp only [Option.js, JsNum.ofOpt, lt_fin, decide_eq_true_eq]; grind
  refine low_glucose_suspend_dur hv hpre (Or.inl hlt) (Or.inr ?_)
  rw [hmd]
  rcases h1 : gs.delta with _ | (_ | d1) <;> rcases h2 : gs.short_avgdelta with _ | (_ | d2) <;>
    simp [Option.js, JsNum.ofOpt]
  split
  · grind
  · rename_i hle
    apply Classical.byContradiction; intro hpos
    exact hfall ⟨d1, d2, h1, h2, by grind, by grind⟩

/-! ### Each condition is needed -/

/-- A test input: oref0's test profile with the given changes, BG `bg` with the given
    deltas, no IOB, no running temp, autosens ratio `r`, a fresh reading. -/
def lowInput (p : Profile) (bg d r : JsNum) (noise : Option JsNum := none) : DBInputs :=
  { glucose_status := some { glucose := some bg, delta := some d, short_avgdelta := some d, long_avgdelta := some d, date := some (.fin 1795003200000), noise := noise },
    currenttemp := some { duration := some 0, rate := some 0, temp := some "absolute" },
    iob_data := some (.single { iob := some 0, activity := some 0 }),
    profile := some p, autosens_data := some { ratio := some r }, meal_data := some {},
    clock := { now := 1795003200000 } }

/-- **R10 is stated on the adjusted `min_bg`, and must be.** With `min_bg` = `max_bg` = 110,
    `resistance_lowers_target` and an autosens ratio of 1.2, oref0 lowers `min_bg` to 102 and
    scales the basal to 1.1 U/h. At glucose 90 rising 3 mg/dL per 5 minutes (valid input),
    `eventualBG` is 108: below the profile's `min_bg` but not below the adjusted one, and
    oref0 sets a rate above 1.4 U/h (1.45), above the adjusted basal. So
    `low_eventual_rate_le_basal` cannot be stated on the profile's `min_bg`. (Same under Node.) -/
theorem r10_profile_min_bg_cex :
    let inp := lowInput { reviewProfile with max_bg := some 110, resistance_lowers_target := some true } 90 3 1.2
    validInputB inp = true ∧
      (match dbPrelude inp with
        | .ok pre => (dbPredict inp pre).eventualBG' == .fin 108 && pre.min_bg == .fin 102 &&
            (match pre.basal with | .fin b => decide (b < 12 / 10) | .nan => false)
        | .error _ => false) = true ∧
      (match (determineBasal inp).rate with | some (.fin r) => decide ((14 : Rat) / 10 < r) | _ => false) = true := by
  decide +kernel

/-- **F-28 (low `min_bg`).** oref0 does not bound `min_bg`. With `min_bg` = `max_bg` = 30
    (threshold 35), glucose 45 mg/dL and flat, the input is valid (`validInputB`), and oref0
    issues 1.65 U/h (stated as above 1.6) for 30 minutes, above the scheduled 0.9 U/h. -/
theorem low_min_bg_doses_at_45 :
    let inp := lowInput { reviewProfile with min_bg := some 30, max_bg := some 30 } 45 0 1
    validInputB inp = true ∧ (match (determineBasal inp).rate with | some (.fin r) => decide ((16 : Rat) / 10 < r) | _ => false) = true ∧
      (determineBasal inp).duration = some 30 := by
  decide +kernel

/-- Profile for `resistance_lowers_threshold`. -/
def resistanceProfile : Profile :=
  { reviewProfile with
    min_bg := some 100
    max_bg := some 100
    resistance_lowers_target := some true
    current_basal := some 0.1
    current_basal_safety_multiplier := some 40 }

/-- **F-28 (`resistance_lowers_target`).** With `resistance_lowers_target` and an autosens
    ratio of 15 (valid: the scaled basal 1.5 U/h is below `maxSafeBasal`), a `min_bg` of 100
    is lowered to 63 and the threshold to 51.5 mg/dL, below 54. On this input, at glucose
    52 and falling, oref0 still sets a zero temp (rate 0, duration at least 30), through its
    eventual-BG branch: the theorem shows that the threshold falls below 54, not that oref0
    fails to suspend. -/
theorem resistance_lowers_threshold :
    let inp := lowInput resistanceProfile 52 (-1) 15
    validInputB inp = true ∧
      (match dbPrelude inp with | .ok pre => pre.threshold | .error _ => .nan) = .fin (103/2) ∧
      (determineBasal inp).rate = some 0 ∧
      (match (determineBasal inp).duration with | some (.fin d) => decide (30 ≤ d) | _ => false) = true := by
  decide +kernel

/-- The test profile with oref0's default `noisyCGMTargetMultiplier` 1.3. -/
def noisyProfile : Profile := { reviewProfile with noisyCGMTargetMultiplier := some 1.3 }

/-- **F-29.** With CGM noise 2 and no `noisyCGMTargetMultiplier` in the profile,
    `Math.max(1.1, undefined)` is NaN, so the adjusted `min_bg` and the threshold are NaN and
    the low-glucose suspend is skipped: at glucose 45 and flat, a valid input, oref0 issues a
    NaN rate for 30 minutes ("setting NaNU/hr"). With oref0's default multiplier 1.3 it
    sets a zero temp. -/
theorem noisy_no_multiplier_no_suspend :
    let inp := lowInput reviewProfile 45 0 1 (some 2)
    validInputB inp = true ∧ (determineBasal inp).rate = some .nan ∧
      (determineBasal inp).duration = some 30 ∧
      (determineBasal (lowInput noisyProfile 45 0 1 (some 2))).rate = some 0 := by
  decide +kernel

/-! ### F-30: early returns before the low-glucose suspend

`low_glucose_suspend_dur` and `low_glucose_suspend_54` assume that oref0's input checks
(`dbPrelude`) succeed. On valid input they can fail at low glucose in ways that let insulin
flow. -/

/-- Pump history for F-30 (a): a 0 U/h temp of 30 minutes that started 60 minutes ago. -/
def f30LastTemp : LastTemp :=
  { date := some (JsNum.fin (1795003200000 - 3600000)), rate := some 0, duration := some 30 }

/-- **F-30 (a).** Glucose 45 mg/dL and falling, the pump reports a 0 U/h temp with 60 minutes
    left, and pump history says the last temp ended 30 minutes ago. The input is valid, the
    prelude fails, and oref0 cancels the temp (rate 0, duration 0), so the scheduled basal
    (0.9 U/h on this profile) resumes until the next decision. -/
theorem history_mismatch_cancels_at_45 :
    let b := lowInput reviewProfile 45 (-2) 1
    let inp : DBInputs :=
      { b with currenttemp := some { duration := some 60, rate := some 0, temp := some "absolute" },
               iob_data := some (IobInput.single { iob := some 0, activity := some 0, lastTemp := some f30LastTemp }) }
    validInputB inp = true ∧ (match dbPrelude inp with | .ok _ => false | .error _ => true) = true ∧
      (determineBasal inp).rate = some 0 ∧ (determineBasal inp).duration = some 0 := by
  decide +kernel

/-- **F-30 (b).** Glucose 45 mg/dL and falling, a 3 U/h temp running for 30 more minutes,
    and IOB data without an `activity` field. The input is valid, the prelude fails, and oref0
    returns an error with no rate and no duration, so the running 3 U/h temp is left in
    place. -/
theorem missing_activity_keeps_temp_at_45 :
    let b := lowInput reviewProfile 45 (-2) 1
    let inp : DBInputs :=
      { b with currenttemp := some { duration := some 30, rate := some 3, temp := some "absolute" },
               iob_data := some (IobInput.single { iob := some 0, activity := none }) }
    validInputB inp = true ∧ (match dbPrelude inp with | .ok _ => false | .error _ => true) = true ∧
      (determineBasal inp).rate = none ∧ (determineBasal inp).duration = none ∧
      (determineBasal inp).error = some "Error: iob_data missing some property. " := by
  decide +kernel

/-! ### R15: a pump/history disagreement cancels the temp -/

/-- **R15**, the first case (determine-basal.js lines 384-387). If the stages before the
    pump-history check succeed, microboluses are allowed, a temp is running, its rate differs
    from the last pump-history temp's, and that temp started more than 10 minutes ago, with the
    age rounded to whole minutes as oref0 rounds it (`hage`: 10.5 minutes or more, up to double rounding), then
    oref0 cancels the temp: rate 0, duration 0, no microbolus. -/
theorem history_mismatch_cancels {inp : DBInputs} {p : Profile} {g : GluVals} {mm : JsNum × JsNum}
    {io : IobTick × Option (List IobTick)}
    (hp : stProfile inp = .ok p) (hg : stGlucose inp p = .ok g) (ht : stTargets p = .ok mm)
    (hi : stIob inp = .ok io) {ct : CurrentTemp} {lt : LastTemp}
    (hct : inp.currenttemp = some ct) (hlt : io.1.lastTemp = some lt)
    (hmb : inp.microBolusAllowed = true) (hne : optSne ct.rate lt.rate = true)
    (hage : (rnd ((JsNum.fin inp.clock.now - lt.date.js) / 60000) >ʲ 10) = true)
    (hdur : ct.duration.truthyN = true)
    {M cb : Rat} (hM : getMaxSafeBasal p = .fin M) (hM0 : 0 ≤ M)
    (hcb : p.current_basal = some (.fin cb)) (hcb0 : 0 < cb) :
    (determineBasal inp).rate = some 0 ∧ (determineBasal inp).duration = some 0 ∧
      (determineBasal inp).units = none := by
  have hst : ∃ rT, rT.units = none ∧ stPumpHistory inp p io.1 = .error (setTempBasal 0 0 p rT (some ct)) := by
    unfold stPumpHistory
    simp only [hct, hlt, hmb, hne, hage, hdur, Bool.and_self, ite_true]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨rT, hu, hst⟩ := hst
  have hdb : determineBasal inp = setTempBasal 0 0 p rT (some ct) := by
    unfold determineBasal dbPrelude
    simp only [hp, hg, ht, hi, hst, bind, Except.bind]
  obtain ⟨hu', hr⟩ := setTempBasal_zero_dur (D := 0) (rT := rT) (ct := some ct) hM hM0 hcb hcb0
  rw [hdb]
  rcases hr with ⟨h1, h2⟩ | ⟨-, -, -, -, -, -, -, -, h0, -⟩
  · exact ⟨h1, h2, hu'.trans hu⟩
  · exact absurd h0 (by decide)

/-- **R15**, the second case (lines 388-391). If the first case does not apply, a temp is
    running, and the last pump-history temp started more than 10 minutes ago and ended more than
    5 minutes ago, with its age rounded to whole minutes as oref0 rounds it (`hage`, `hend`),
    then oref0 cancels the temp: rate 0, duration 0, no microbolus. -/
theorem history_ended_cancels {inp : DBInputs} {p : Profile} {g : GluVals} {mm : JsNum × JsNum}
    {io : IobTick × Option (List IobTick)}
    (hp : stProfile inp = .ok p) (hg : stGlucose inp p = .ok g) (ht : stTargets p = .ok mm)
    (hi : stIob inp = .ok io) {ct : CurrentTemp} {lt : LastTemp}
    (hct : inp.currenttemp = some ct) (hlt : io.1.lastTemp = some lt)
    (hfirst : (inp.microBolusAllowed && optSne ct.rate lt.rate &&
      (rnd ((JsNum.fin inp.clock.now - lt.date.js) / 60000) >ʲ 10) && ct.duration.truthyN) = false)
    (hrun : (ct.duration.js >ʲ 0) = true)
    (hend : ((rnd ((JsNum.fin inp.clock.now - lt.date.js) / 60000) - lt.duration.js) >ʲ 5) = true)
    (hage : (rnd ((JsNum.fin inp.clock.now - lt.date.js) / 60000) >ʲ 10) = true)
    {M cb : Rat} (hM : getMaxSafeBasal p = .fin M) (hM0 : 0 ≤ M)
    (hcb : p.current_basal = some (.fin cb)) (hcb0 : 0 < cb) :
    (determineBasal inp).rate = some 0 ∧ (determineBasal inp).duration = some 0 ∧
      (determineBasal inp).units = none := by
  have hst : ∃ rT, rT.units = none ∧ stPumpHistory inp p io.1 = .error (setTempBasal 0 0 p rT (some ct)) := by
    unfold stPumpHistory
    simp only [hct, hlt]
    simp only [hfirst, Bool.false_eq_true, ite_false]
    simp only [hrun, hend, hage, Bool.and_self, ite_true]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨rT, hu, hst⟩ := hst
  have hdb : determineBasal inp = setTempBasal 0 0 p rT (some ct) := by
    unfold determineBasal dbPrelude
    simp only [hp, hg, ht, hi, hst, bind, Except.bind]
  obtain ⟨hu', hr⟩ := setTempBasal_zero_dur (D := 0) (rT := rT) (ct := some ct) hM hM0 hcb hcb0
  rw [hdb]
  rcases hr with ⟨h1, h2⟩ | ⟨-, -, -, -, -, -, -, -, h0, -⟩
  · exact ⟨h1, h2, hu'.trans hu⟩
  · exact absurd h0 (by decide)

end LeanAID.Proofs
