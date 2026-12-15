/-
  R5's increment clause and R17 for the exponential curve (spec review of 2026-12-10).
-/
import LeanAID.Proofs.Headline
import LeanAID.Core.Iob

namespace LeanAID.Proofs

open JsNum
open Binary64 (rd)

/-! ### Exponential IOB after DIA (R17) -/

/-- **R17, exponential curve, after DIA.** A dose contributes no insulin on board once
    `minsAgo` reaches `dia · 60` rounded to a double: lines 9-10 of calculate.js
    (`if (minsAgo < end)`, else 0). -/
theorem exponential_after_dia' (a m dia peak : JsNum) (p : Profile) (m' e : Rat)
    (hm : m = .fin m') (he : dia * 60 = .fin e) (h : e ≤ m') :
    (Iob.iobCalcExponential a m dia peak p).iobContrib = .fin 0 := by
  unfold Iob.iobCalcExponential
  simp only [he, hm, JsNum.lt_fin]
  rw [if_neg (by simp; grind)]
  rfl

/-- **R17, exponential curve, after DIA**, on rationals: if `dia · 60` is a double (as it
    is for every DIA in whole minutes up to 2^53/60) and `minsAgo ≥ dia · 60`, the dose
    contributes nothing. -/
theorem exponential_after_dia (a m dia peak : Rat) (p : Profile) (h : dia * 60 ≤ m)
    (hd : rd (dia * 60) = dia * 60) :
    (Iob.iobCalcExponential (.fin a) (.fin m) (.fin dia) (.fin peak) p).iobContrib = .fin 0 :=
  exponential_after_dia' _ _ _ _ p m (dia * 60) rfl (by
    rw [show (60 : JsNum) = .fin 60 from rfl, JsNum.fin_mul, hd]) h

/-! ### The microbolus is a whole number of bolus increments (R5) -/

/-- The SMB block's rounding (lines 1099-1100): a positive microbolus is
    `k / roundSMBTo` in doubles, for a whole number `k ≥ 1` of increments, where
    `roundSMBTo` is `1 / bolusIncrement` rounded to a double. -/
theorem smbMicroBolus_grid {c : Ctx} {ir u : Rat}
    (hinc : ∀ x : Rat, c.p.bolus_increment = some (.fin x) → 0 < x)
    (h : smbMicroBolus c (.fin ir) = .fin u) (hu0 : 0 < u) :
    ∃ x : Rat, smbBolusIncrement c.p = .fin x ∧ 0 < x ∧
      ∃ k : Int, 0 < k ∧ u = rd ((k : Rat) / rd (1 / x)) := by
  obtain ⟨x, hx, hx0⟩ := smbBolusIncrement_pos hinc
  refine ⟨x, hx, hx0, ?_⟩
  unfold smbMicroBolus at h
  rw [hx] at h
  rw [show (1 : JsNum) = .fin 1 from rfl, JsNum.fin_div (by grind : x ≠ 0)] at h
  have hk0 : 0 ≤ rd (1 / x) := Binary64.rd_nonneg (Rat.le_of_lt (by rw [Rat.lt_div_iff hx0]; grind))
  generalize hK : rd (1 / x) = k at h hk0
  cases hmb : smbMaxBolus c with
  | nan => rw [hmb] at h; simp at h
  | fin mb =>
    rw [hmb] at h
    rw [show (2 : JsNum) = .fin 2 from rfl, JsNum.fin_div (by decide : (2 : Rat) ≠ 0)] at h
    simp only [JsNum.min_fin, JsNum.fin_mul, JsNum.mathFloor] at h
    by_cases hk : k = 0
    · subst hk
      rw [show ∀ a : Rat, (JsNum.fin a / JsNum.fin 0) = JsNum.nan from
        fun a => by show JsNum.div _ _ = _; simp [JsNum.div]] at h
      cases h
    rw [JsNum.fin_div hk] at h
    injection h with h
    have hkpos : 0 < k := by grind
    generalize (if rd (ir / 2) ≤ mb then rd (ir / 2) else mb) = y at h
    refine ⟨(rd (y * k)).floor, ?_, h.symm⟩
    have hf : (0 : Rat) < ((rd (y * k)).floor : Rat) / k := by
      by_cases hc : (0 : Rat) < ((rd (y * k)).floor : Rat) / k
      · exact hc
      · have := Binary64.rd_nonpos (show ((rd (y * k)).floor : Rat) / k ≤ 0 by grind)
        grind
    have h0 : (0 : Rat) < ((rd (y * k)).floor : Rat) := by
      rw [Rat.lt_div_iff hkpos] at hf; grind
    exact_mod_cast h0

/-- `bolusIncrement` written out (lines 1097-1098): the profile's `bolus_increment` if it
    is a non-zero number, else 0.1 (the double nearest 1/10). -/
def r5Increment (p : Profile) : Rat :=
  match p.bolus_increment with
  | some (.fin x) => if x = 0 then rd (1 / 10) else x
  | _ => rd (1 / 10)

theorem jsNum_tenth : (0.1 : JsNum) = .fin (rd (1 / 10)) := by
  show JsNum.fin (rd (OfScientific.ofScientific 1 true 1)) = _
  rw [show (OfScientific.ofScientific 1 true 1 : Rat) = 1 / 10 by decide +kernel]

theorem smbBolusIncrement_r5 (p : Profile) : smbBolusIncrement p = .fin (r5Increment p) := by
  unfold smbBolusIncrement r5Increment
  cases hb : p.bolus_increment with
  | none => exact jsNum_tenth
  | some v =>
    cases v with
    | nan => exact jsNum_tenth
    | fin x =>
      by_cases hx : x = 0
      · subst hx; exact jsNum_tenth
      · simp [hx]

/-- **H2 (R5): a microbolus is a whole number of bolus increments**, as oref0 computes it
    in doubles. For valid input, every microbolus `u` that `determine_basal` issues is
    `k / roundSMBTo` rounded to a double, for a whole number `k ≥ 1`, where `roundSMBTo`
    is `1 / bolusIncrement` rounded to a double and `bolusIncrement` is the profile's
    `bolus_increment`, or 0.1 if it is missing or 0 (`r5Increment`). In exact arithmetic
    this is `k × bolusIncrement`; in doubles it can differ from it by rounding (for an
    increment of 0.1, `k / 10` rounded to a double). -/
theorem microbolus_increment {inp : DBInputs} (hv : ValidInput inp) {u : Rat}
    (hu : (determineBasal inp).units = some (.fin u)) :
    ∃ pre, dbPrelude inp = .ok pre ∧ 0 < r5Increment pre.p ∧
      ∃ k : Int, 0 < k ∧ u = rd ((k : Rat) / rd (1 / r5Increment pre.p)) := by
  obtain ⟨pre, hpre⟩ := units_needs_prelude hv hu
  refine ⟨pre, hpre, ?_⟩
  unfold determineBasal at hu; rw [hpre] at hu; simp only at hu
  rcases dbDose_units (dbPredict inp pre) _ hu with h | hsmb
  · simp at h
  obtain ⟨hg, hueq⟩ := hsmb
  unfold smbGivesBolus at hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨-, hpos⟩ := hg
  rw [← hueq] at hpos
  simp at hpos
  obtain ⟨p, g, mm, io, ct, meal, h1, -, -, -, -, -, hpp, -⟩ := prelude_ok hpre
  have vp := hv.validProfile (stProfile_ok h1)
  have hinc : ∀ x : Rat, (dbPredict inp pre).p.bolus_increment = some (.fin x) → 0 < x := by
    show ∀ x : Rat, pre.p.bolus_increment = some (.fin x) → 0 < x
    rw [hpp]; exact vp.bolus_increment
  cases hir : smbInsulinReq (dbPredict inp pre) with
  | nan =>
    exfalso; rw [hir] at hueq
    unfold smbMicroBolus at hueq
    obtain ⟨x, hx, -⟩ := smbBolusIncrement_pos hinc
    simp at hueq
  | fin ir =>
    rw [hir] at hueq
    obtain ⟨x, hx, hx0, k, hk, he⟩ := smbMicroBolus_grid hinc hueq.symm hpos
    have : x = r5Increment pre.p := by
      have := smbBolusIncrement_r5 (dbPredict inp pre).p
      rw [hx] at this; injection this
    subst this
    exact ⟨hx0, k, hk, he⟩

end LeanAID.Proofs
