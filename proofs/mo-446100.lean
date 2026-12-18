import OMAStatements.S_mo_446100
import Mathlib

-- Credit: @pankajarm

open LieAlgebra LieModule in
theorem OMA.solution : type_of% @OMA.S_mo_446100.main := by
  intro L _ _ _ _ H _ _
  refine ⟨inferInstance, RootPairing.nonempty_base _, ?_, ?_, ?_, ?_⟩
  · intro b i
    have hle : AddSubmonoid.closure ((LieAlgebra.IsKilling.rootSystem H).root '' b.support) ≤
        (Submodule.span ℤ ((LieAlgebra.IsKilling.rootSystem H).root '' b.support)).toAddSubmonoid :=
      AddSubmonoid.closure_le.mpr Submodule.subset_span
    rcases b.root_mem_or_neg_mem i with h | h
    · exact hle h
    · have := hle h
      simpa using (Submodule.span ℤ _).neg_mem this
  · intro x y
    rw [RootPairing.corootForm_apply_apply, ← LieAlgebra.IsKilling.corootForm_rootSystem_eq_killing,
      RootPairing.corootForm_apply_apply]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have key : ∀ z : OMA.S_mo_446100.RealCorootSpace H,
        (((OMA.S_mo_446100.realRootSystem H).root' i z : ℝ) : ℂ) =
          (LieAlgebra.IsKilling.rootSystem H).root' i z := by
      intro z
      have _ := RootPairing.IsValuedIn.trans (LieAlgebra.IsKilling.rootSystem H) ℝ ℤ
      have := RootPairing.restrictScalars_toLinearMap_apply_apply
        (LieAlgebra.IsKilling.rootSystem H) ℝ ((OMA.S_mo_446100.realRootSystem H).root i) z
      exact this
    rw [key, key]
  · intro x y
    simp only [OMA.S_mo_446100.dualKillingForm, LinearMap.BilinForm.comp_apply]
    exact (OMA.S_mo_446100.realRootSystem H).flip.rootForm_symmetric.eq _ _
  · intro x hx
    simp only [OMA.S_mo_446100.dualKillingForm, LinearMap.BilinForm.comp_apply]
    apply (OMA.S_mo_446100.realRootSystem H).flip.rootForm_pos_of_ne_zero
    · simp
    · simpa using hx
