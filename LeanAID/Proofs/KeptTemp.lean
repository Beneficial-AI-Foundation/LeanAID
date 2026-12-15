/-
  A running temp that oref0 leaves running (spec review of 2026-12-10, "kept temp bound").
-/
import LeanAID.Proofs.LowFloor

namespace LeanAID.Proofs

open JsNum
open Binary64 (rd rd_mono rd_nonneg)

/-- The bound on a kept temp: 1.25 × `R` plus 0.05 U/h, plus double rounding. -/
def keptBound (R : Rat) : Rat := 5 / 4 * R + 1 / 20 + (R + 1) / 2 ^ 30

theorem jsNum_08 : (0.8 : JsNum) = .fin (rd (4 / 5)) := by
  show JsNum.fin (rd (OfScientific.ofScientific 8 true 1)) = _
  rw [show (OfScientific.ofScientific 8 true 1 : Rat) = 4 / 5 by decide +kernel]

theorem keptBound_nonneg {R : Rat} (hR : 0 ≤ R) : 0 ≤ keptBound R := by
  unfold keptBound; grind

/-- If `r × 0.8` (in doubles) is at most `s ≤ R`, then `r ≤ keptBound R`. -/
theorem keep_scaled {r s R : Rat} (h : rd (r * rd (4 / 5)) ≤ s) (hs : s ≤ R) (hR : 0 ≤ R) :
    r ≤ keptBound R := by
  have ht := tiny_pos; have ht' := tiny_le
  by_cases hr : r ≤ 0
  · have := keptBound_nonneg hR; grind
  have hr0 : 0 < r := by grind
  obtain ⟨k1, -⟩ := rd_close (show (0 : Rat) ≤ 4 / 5 by decide +kernel)
  generalize hk : rd (4 / 5) = k at h k1
  have hk0 : 0 ≤ k := by grind
  have hrk : 0 ≤ r * k := Rat.mul_nonneg (Rat.le_of_lt hr0) hk0
  obtain ⟨q1, -⟩ := rd_close hrk
  have hlow : r * (4 / 5 - 4 / 5 / 9007199254740992 - 1 / 2 ^ 100) ≤ r * k :=
    Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt hr0)
  unfold keptBound
  grind

/-- `round_basal` moves a rate down by at most half an increment, plus double rounding. -/
theorem le_rbR_add {x : Rat} (m : Option String) (h0 : 0 ≤ x) :
    x ≤ rbR x m + 1 / 20 + (x + 1) / 2 ^ 40 := by
  have ht := tiny_pos; have ht' := tiny_le
  unfold rbR
  by_cases hx1 : x < 1
  · simp only [hx1, ite_true]
    rcases lowestRateScale_cases m with hm | hm <;> rw [hm]
    · have := rts_ge_sub (x := x) (s := 20) (by decide) h0; grind
    · have := rts_ge_sub (x := x) (s := 40) (by decide) h0; grind
  · by_cases hx10 : x < 10
    · simp only [hx1, hx10, ite_true, ite_false]
      have := rts_ge_sub (x := x) (s := 20) (by decide) h0; grind
    · simp only [hx1, hx10, ite_false]
      have := rts_ge_sub (x := x) (s := 10) (by decide) h0; grind

/-- A rate that `round_basal` rounds to `b ≤ R` is at most `keptBound R`. -/
theorem keep_rounded {r b R : Rat} (m : Option String) (h : rbR r m = b) (hb : b ≤ R) (hR : 0 ≤ R) :
    r ≤ keptBound R := by
  by_cases hr : r ≤ 0
  · have := keptBound_nonneg hR; grind
  have := le_rbR_add m (show 0 ≤ r by grind)
  unfold keptBound
  grind


/-! ### Where oref0 leaves a temp running -/

/-- The request of the high-temp branch (lines 1058-1069 and 1162-1167): the rate passed
    to the keep check of lines 1169-1183 and the insulinReq it compares with. -/
def highReq (c : Ctx) : JsNum × JsNum :=
  let p := c.p
  let insulinReq0 := rnd ((JsNum.min c.minPredBG c.eventualBG' - c.target_bg) / c.sens) 2
  let room := c.max_iob - c.iobd.iob.js
  let insulinReq1 := capInsulinReq insulinReq0 room
  let rate0 := roundBasal (c.basal + 2 * insulinReq1) p.model
  let insulinReq := rnd insulinReq1 3
  (if rate0 >ʲ getMaxSafeBasal p then roundBasal (getMaxSafeBasal p) p.model else rate0, insulinReq)

/-- **The high-BG keep (F-27)**, lines 1169-1183: the running temp has more than 5
    minutes left, its rate rounded is at least the rounded request of the high-temp branch,
    and the insulin it will still deliver above basal is less than 2 × insulinReq. -/
def HighKeep (c : Ctx) : Prop :=
  (c.ct.duration.js * (c.ct.rate.js - c.basal) / 60 ≥ʲ (highReq c).2 * 2) = false ∧
    (c.ct.duration.js >ʲ 5 && roundBasal (highReq c).1 c.p.model ≤ʲ roundBasal c.ct.rate.js c.p.model) = true

instance (c : Ctx) : Decidable (HighKeep c) := by unfold HighKeep; infer_instance

/-- The running temp's rate, when it is a number, is at most `B`. -/
def KeptBound (B : Rat) (ct : CurrentTemp) : Prop := ∀ r, ct.rate = some (.fin r) → r ≤ B

/-- A result that issues no rate leaves a running temp within `keptBound`, or is the
    high-BG keep. -/
def KeepOk (c : Ctx) (M : Rat) (res : Result) : Prop :=
  res.rate = none → KeptBound (keptBound (rbR M c.p.model)) c.ct ∨ HighKeep c

/-- Hypotheses: those of H4's proof, and a temp is running. -/
structure KeepHyp (c : Ctx) (M b : Rat) : Prop extends BasalHyp c M b where
  hact : tempActive (some c.ct) = true

theorem keepRunning_some {s dur : JsNum} {ct : CurrentTemp} {v : JsNum × JsNum}
    (h : keepRunning s dur (some ct) = some v) :
    ∃ cr, ct.rate = some cr ∧ (s ≥ʲ cr * 0.8) = true := by
  unfold keepRunning at h
  split at h
  · rename_i ctDur ctRate _ heq
    cases heq
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact ⟨ctRate, rfl, hc.1.2⟩
    · cases h
  · cases h

theorem stb_kept {c : Ctx} {M b : Rat} (H : KeepHyp c M b) (rate dur : JsNum) (rT : Result)
    (h : (setTempBasal rate dur c.p rT (some c.ct)).rate = none) :
    KeptBound (keptBound (rbR M c.p.model)) c.ct := by
  unfold setTempBasal at h
  simp only at h
  cases hk : keepRunning (roundBasal (clampRate rate (getMaxSafeBasal c.p)) c.p.model) dur (some c.ct) with
  | some v =>
    intro r hr
    obtain ⟨cr, hcr, hge⟩ := keepRunning_some hk
    rw [hr] at hcr; cases hcr
    rw [H.hM] at hge
    cases hs : roundBasal (clampRate rate (.fin M)) c.p.model with
    | nan => rw [hs] at hge; simp [JsNum.ge, JsNum.le] at hge
    | fin x =>
      have hx := suggestedRate_bound (rate := rate) (p := c.p) H.hM H.hM0 (by unfold suggestedRate; rw [H.hM, hs])
      rw [hs, jsNum_08] at hge
      simp [JsNum.ge, JsNum.le, JsNum.fin_mul] at hge
      exact keep_scaled hge hx.2 (rbR_nonneg _ H.hM0)
  | none =>
    rw [hk] at h
    simp only at h
    have ha := H.hact
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (exfalso; simp_all)

theorem stb_keep {c : Ctx} {M b : Rat} (H : KeepHyp c M b) (rate dur : JsNum) (rT : Result) :
    KeepOk c M (setTempBasal rate dur c.p rT (some c.ct)) :=
  fun h => Or.inl (stb_kept H _ _ _ h)

theorem neutral_keep {c : Ctx} {M b : Rat} (H : KeepHyp c M b) (rT : Result) :
    KeepOk c M (neutralTemp c rT) := by
  unfold neutralTemp
  split
  · rename_i h
    intro _; left; intro r hr
    simp only [Bool.and_eq_true] at h
    have h2 := h.2
    rw [H.hb, hr] at h2
    simp [Option.js, JsNum.ofOpt, roundBasal_fin, JsNum.seq, H.hbid] at h2
    exact keep_rounded c.p.model h2.symm H.hbM (rbR_nonneg _ H.hM0)
  · exact stb_keep H _ _ _

theorem keep_low {c : Ctx} {M b : Rat} (H : KeepHyp c M b) {ir : JsNum} (hir : NonPos ir)
    (h : (c.ct.rate.isSome && (c.ct.duration.js >ʲ 5 &&
      roundBasal (c.basal + 2 * ir) c.p.model ≥ʲ c.ct.rate.js * 0.8)) = true) :
    KeptBound (keptBound (rbR M c.p.model)) c.ct := by
  intro r hr
  simp only [Bool.and_eq_true] at h
  have h2 := h.2.2
  rw [H.hb] at h2
  rcases req_le_basal H.hb0 H.hbd H.hbid hir with he | ⟨x, he, hxb⟩
  · rw [he] at h2; simp [JsNum.ge, JsNum.le] at h2
  · rw [he, hr, jsNum_08] at h2
    simp [Option.js, JsNum.ofOpt, JsNum.ge, JsNum.le, JsNum.fin_mul] at h2
    exact keep_scaled h2 (Rat.le_trans hxb H.hbM) (rbR_nonneg _ H.hM0)

theorem lowEv_keep {c : Ctx} {M b : Rat} (H : KeepHyp c M b) (rT : Result) :
    KeepOk c M (lowEventualBG c rT) := by
  have hirB := (nonPos_two_min ((c.eventualBG' - c.target_bg) / c.sens)).rnd 2
  have hirA : (c.minDelta <ʲ 0 && c.minDelta >ʲ c.expectedDelta) = true →
      NonPos (rnd (rnd (2 * JsNum.min 0 ((c.eventualBG' - c.target_bg) / c.sens)) 2 *
        (c.minDelta / c.expectedDelta)) 2) := by
    intro hc
    apply NonPos.rnd
    have hir0 := hirB
    simp only [rnd]
    generalize JsNum.round (2 * JsNum.min 0 ((c.eventualBG' - c.target_bg) / c.sens)) 2 = a at hir0 ⊢
    cases hm : c.minDelta with
    | nan => rw [hm] at hc; simp at hc
    | fin m =>
      cases he : c.expectedDelta with
      | nan => rw [hm, he] at hc; simp at hc
      | fin e =>
        rw [hm, he] at hc
        simp at hc
        obtain ⟨hm0, hem⟩ := hc
        have hratio : 0 ≤ rd (m / e) := rd_nonneg (Rat.le_of_lt (div_pos_of_neg_neg hm0 (by grind)))
        rw [JsNum.fin_div (by grind)]
        rcases hir0 with h | ⟨v, h, hv⟩
        · subst h; left; rfl
        · subst h; right; refine ⟨rd (v * rd (m / e)), rfl, ?_⟩
          have : v * rd (m / e) ≤ 0 * rd (m / e) := Rat.mul_le_mul_of_nonneg_right hv hratio
          exact Binary64.rd_nonpos (by grind)
  unfold lowEventualBG
  simp only
  repeat' split
  all_goals first
    | exact stb_keep H _ _ _
    | exact neutral_keep H _
    | exact fun _ => Or.inl (keep_low H hirB (by assumption))
    | exact fun _ => Or.inl (keep_low H (hirA (by assumption)) (by assumption))

theorem highTempSet_keep {c : Ctx} {M b : Rat} (H : KeepHyp c M b) (rT : Result) (rate ir : JsNum)
    (h : (highTempSet c rT rate ir).rate = none) :
    KeptBound (keptBound (rbR M c.p.model)) c.ct ∨
      ((c.ct.duration.js * (c.ct.rate.js - c.basal) / 60 ≥ʲ ir * 2) = false ∧
        (c.ct.duration.js >ʲ 5 && roundBasal rate c.p.model ≤ʲ roundBasal c.ct.rate.js c.p.model) = true) := by
  unfold highTempSet at h
  simp only at h
  split at h
  · exact Or.inl (stb_kept H _ _ _ h)
  · rename_i h1
    split at h
    · exact Or.inl (stb_kept H _ _ _ h)
    · split at h
      · rename_i h3
        right; exact ⟨by simpa using h1, h3⟩
      · exact Or.inl (stb_kept H _ _ _ h)


theorem smbBlock_inl {c : Ctx} {rT r : Result} {ir : JsNum} (h : smbBlock c rT ir = .inl r) :
    r.rate ≠ none := by
  unfold smbBlock smbFinish at h
  split at h
  · injection h with h; subst h; simp
  · cases h

theorem highTemp_keep {c : Ctx} {M b : Rat} (H : KeepHyp c M b) (rT : Result) :
    KeepOk c M (highTemp c rT) := by
  unfold highTemp
  simp only
  generalize hs : (if (c.microBolusAllowed && c.enableSMB && c.bg >ʲ c.threshold) = true then _ else _) = s
  cases s with
  | inl res =>
    split at hs
    · exact fun h => absurd h (smbBlock_inl hs)
    · cases hs
  | inr rT' =>
    simp only
    split
    · rename_i hgt
      intro h
      rcases highTempSet_keep H _ _ _ h with h1 | h1
      · exact Or.inl h1
      · right; unfold HighKeep highReq; simp only; rw [if_pos hgt]; exact h1
    · rename_i hgt
      intro h
      rcases highTempSet_keep H _ _ _ h with h1 | h1
      · exact Or.inl h1
      · right; unfold HighKeep highReq; simp only; rw [if_neg hgt]; exact h1

theorem dbDoseRest_keep {c : Ctx} {M b : Rat} (H : KeepHyp c M b) (rT : Result) :
    KeepOk c M (dbDose.dbDoseRest c rT) := by
  unfold dbDose.dbDoseRest
  simp only
  repeat' split
  all_goals first
    | exact stb_keep H _ _ _
    | exact neutral_keep H _
    | exact lowEv_keep H _
    | exact highTemp_keep H _

theorem dbDose_keep {c : Ctx} {M b : Rat} (H : KeepHyp c M b) : KeepOk c M (dbDose c) := by
  unfold dbDose
  simp only
  repeat' split
  all_goals first
    | exact stb_keep H _ _ _
    | exact dbDoseRest_keep H _

/-- **A temp that oref0 leaves running (spec review, "kept temp bound").** For valid input
    whose checks before dosing pass, if a temp with a positive duration is running at rate
    `r` and `determine_basal` issues no rate (it leaves the temp running), then
    `r ≤ 1.25 × round_basal(maxSafeBasal) + 0.05 U/h` (plus double rounding of relative size
    2^-30), or the high-BG keep of lines 1169-1183 applies (`HighKeep`; there no bound holds,
    F-27: an 8 U/h temp is kept with `maxSafeBasal` 3.5). The 1.25 comes from the
    ±20 % window in which a temp counts as close enough to the request (basal-set-temp.js
    lines 31-34, determine-basal.js line 980, F-26); the 0.05 U/h from a temp kept because
    it rounds to the adjusted basal (lines 1027-1030). Not covered: inputs whose checks
    before dosing fail (those return early, and an early return that is an error leaves any
    temp running; R13, F-30). -/
theorem kept_temp_bound {inp : DBInputs} (hv : ValidInput inp) {pre : Pre} (hpre : dbPrelude inp = .ok pre)
    {ct : CurrentTemp} (hct : inp.currenttemp = some ct) {d : Rat} (hd : ct.duration = some (.fin d))
    (hd0 : 0 < d) {M r : Rat} (hM : getMaxSafeBasal pre.p = .fin M) (hr : ct.rate = some (.fin r))
    (hnone : (determineBasal inp).rate = none) :
    r ≤ keptBound (rbR M pre.p.model) ∨ HighKeep (dbPredict inp pre) := by
  obtain ⟨p', g, mm, io, ct', meal, h1, -, -, -, h5, -, hpp, hct', -, -, -, -, hbasal, -, -⟩ := prelude_ok hpre
  have hp := stProfile_ok h1
  have := stPumpHistory_ok h5; rw [hct] at this; cases this
  have hM' : getMaxSafeBasal p' = .fin M := by rw [← hpp]; exact hM
  have vp := hv.validProfile hp
  obtain ⟨cb, hcb, hcb0⟩ := vp.current_basal
  obtain ⟨hcbM, hMpos⟩ := maxSafeBasal_ge vp hM' hcb
  obtain ⟨b, hb, hb0, hbg, hbM, hbid⟩ := adjustedBasal_bound hv hp hM' ((mm.1 + mm.2) / 2)
  have H : KeepHyp (dbPredict inp pre) M b :=
    { hM := by simp [hpp, hM'], hM0 := Rat.le_of_lt hMpos, hb := by simp [hbasal, hb], hb0, hbgrid := hbg,
      hbM := by simp [hpp, hbM], hbid := by simp [hpp, hbid],
      hact := by
        show tempActive (some pre.ct) = true
        rw [hct']
        cases ct with
        | mk dur rate temp =>
          simp only at hd; subst hd; simp [tempActive, JsNum.gt, JsNum.lt]; exact hd0 }
  unfold determineBasal at hnone; rw [hpre] at hnone; simp only at hnone
  rcases dbDose_keep H hnone with h | h
  · left
    have : (dbPredict inp pre).ct = ct := by show pre.ct = ct; exact hct'
    exact h r (by rw [this]; exact hr)
  · exact Or.inr h


/-- The test profile with `current_basal`, `max_basal` and `max_daily_basal` all 1 U/h
    (`maxSafeBasal` 1). -/
def keptProfile : Profile :=
  { reviewProfile with current_basal := some 1, max_basal := some 1, max_daily_basal := some 1 }

/-- **The bound is needed above the cap, and the exception does not swallow it.** On a
    valid input (glucose 75 mg/dL rising 6 per 5 minutes, autosens ratio 1), with
    `maxSafeBasal` 1 U/h and a 1.25 U/h temp with 25 minutes left, oref0 issues no rate:
    the running temp is within 20 % of the 1 U/h request ("~ req … no temp required"), so it
    keeps running at 1.25 × the cap. `HighKeep` does not hold, so `kept_temp_bound`
    covers this case. (Checked under Node: oref0 gives the same.) -/
theorem kept_temp_example :
    let inp : DBInputs := { lowInput keptProfile 75 6 1 with
      currenttemp := some { duration := some 25, rate := some 1.25, temp := some "absolute" } }
    validInputB inp = true ∧ (determineBasal inp).rate = none ∧ (determineBasal inp).units = none ∧
      (match dbPrelude inp with
        | .ok pre => getMaxSafeBasal pre.p == .fin 1 && !decide (HighKeep (dbPredict inp pre))
        | .error _ => false) = true := by
  decide +kernel

end LeanAID.Proofs
