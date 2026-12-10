/-
  F-31: without `dia` in the profile, insulin on board is 0.

  `curveSetup` takes `dia` from the profile; when it is missing (or not a number) the
  duration of insulin action is NaN, every treatment fails the window check
  `t.date > now - dia·3600000` (a comparison with NaN is false), and every sum stays 0.
  oref0 0.7.1 does the same (scripts/findings/f31.js). Research artifact. Not for dosing insulin.
-/
import LeanAID.Proofs.Lifted

namespace LeanAID.Proofs
open JsNum
/-- Without a numeric `dia`, `curveSetup`'s duration of insulin action is NaN. -/
theorem curveSetup_dia_nan (p : Profile) (h : p.dia.js = .nan) : (Iob.curveSetup p).2.1 = .nan := by
  unfold Iob.curveSetup
  simp only [h]
  have h3 : (JsNum.nan <ʲ 3) = false := rfl
  have h5 : (JsNum.nan <ʲ 5) = false := rfl
  simp [h3, h5]

/-- With a NaN duration of insulin action, a step of `iobTotal`'s loop adds nothing. -/
theorem iobStep_dia_nan (p : Profile) (now : Int) (c : String) (peak : JsNum) (acc : Iob.IobAcc) (t : Iob.Treatment) :
    Iob.iobStep p now c .nan peak acc t = acc := by
  obtain ⟨a, b, c', d, e, f⟩ := acc
  have hn : (JsNum.fin now - JsNum.nan * 60 * 60 * 1000) = .nan := rfl
  have hg : ∀ x : JsNum, (x >ʲ JsNum.nan) = false := fun x => by cases x <;> rfl
  unfold Iob.iobStep
  simp only [hn, hg]
  split <;> rfl

/-- **F-31.** If the profile has no numeric `dia`, `iobTotal` reports insulin on board 0,
    whatever the treatments. -/
theorem iobTotal_no_dia (ts : List Iob.Treatment) (p : Profile) (now : Int) (h : p.dia.js = .nan) :
    (Iob.iobTotal ts p now).iob = .fin 0 := by
  have key : ∀ (l : List Iob.Treatment) (acc : Iob.IobAcc),
      l.foldl (Iob.iobStep p now (Iob.curveSetup p).1 (Iob.curveSetup p).2.1 (Iob.curveSetup p).2.2) acc = acc := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons t l ih => intro acc; simp only [List.foldl, curveSetup_dia_nan p h, iobStep_dia_nan] at ih ⊢; exact ih acc
  unfold Iob.iobTotal Iob.iobRaw
  simp only [key]
  decide +kernel

end LeanAID.Proofs
