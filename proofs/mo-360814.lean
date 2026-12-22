import OMAStatements.S_mo_360814
import Mathlib
 theorem OMA.solution : type_of% @OMA.S_mo_360814.main := by
  intro p hp L hfin hgal η r χ hχ
  let a := fun x : L →ₐ[ℚ] AlgebraicClosure ℚ => x.restrictNormal L
  have ha : ∀ x, Function.Bijective (a x) := by
    intro x
    exact (a x).bijective
  let e := fun x => AlgEquiv.ofBijective (a x) (ha x)
  refine ⟨fun x => ↑((η (e x))⁻¹), ?_, ?_⟩
  · intro hf
    have hz := congrFun hf L.val
    exact (η (e L.val))⁻¹.ne_zero hz
  · intro g x
    have he : e (g.symm.toAlgHom.comp x) = (g.restrictNormal L)⁻¹ * e x := by
      ext z
      simp [e, a, AlgEquiv.mul_apply]
      apply (g.restrictNormal L).injective
      simp only [AlgEquiv.apply_symm_apply]
      apply Subtype.val_injective
      change algebraMap L (AlgebraicClosure ℚ) ((g.restrictNormal L)
        (((g.symm.toAlgHom.comp x).restrictNormal L) z)) =
        algebraMap L (AlgebraicClosure ℚ) ((x.restrictNormal L) z)
      simp [AlgEquiv.restrictNormal_commutes, AlgHom.restrictNormal_commutes]
    change (↑(OMA.S_mo_360814.cyc p g ^ r) : ℚ_[p]) *
      ↑((η (e (g.symm.toAlgHom.comp x)))⁻¹) = _
    rw [he, map_mul, map_inv, mul_inv_rev, inv_inv, hχ g]
    simp only [Units.val_mul]
    ring
