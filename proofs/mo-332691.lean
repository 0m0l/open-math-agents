import OMAStatements.S_mo_332691
import Mathlib

/-!
Choose a nonconstant loop class and the indicator of the constant class.
On the interval the forward pullback vanishes, but the based pullback takes value one.
-/

open OMA.S_mo_332691 in
theorem OMA.solution : type_of% @OMA.S_mo_332691.main := by
  classical
  intro k X _ _ x _
  rintro ⟨m, t, e, hu, hz, h⟩
  obtain ⟨q, hq⟩ := exists_ne (Path.Homotopic.Quotient.refl x)
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
    let f : H0 k x x := fun a => if a = Path.Homotopic.Quotient.refl x then 1 else 0
    let u : Path (0 : unitInterval) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
    let _ : ContractibleSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
    have hf : pull p p.source.symm p.target.symm f = 0 := by
      funext a
      rw [Subsingleton.elim a (Path.Homotopic.Quotient.mk u)]
      change f (Path.Homotopic.Quotient.mk p) = (0 : k)
      exact if_neg hq
    have he := h p f e
    rw [hu, hf, hz] at he
    have hc := congrFun he (Path.Homotopic.Quotient.refl 0)
    have ep : ((Path.refl (0 : unitInterval)).map p.continuous).cast
        p.source.symm p.source.symm = Path.refl x := by
      apply Path.ext
      funext t
      exact p.source
    change f (Path.Homotopic.Quotient.mk (((Path.refl (0 : unitInterval)).map
      p.continuous).cast p.source.symm p.source.symm)) = (0 : k) at hc
    rw [ep] at hc
    exact one_ne_zero ((show (1 : k) = f (Path.Homotopic.Quotient.refl x) from
      (if_pos rfl).symm).trans hc)
