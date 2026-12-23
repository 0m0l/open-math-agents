import OMAStatements.S_mo_203174
import Mathlib

-- Problem: mo-203174
-- Upstream: https://mathoverflow.net/questions/203174
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_203174.main := by
  intro X Γ _ _ φ
  apply le_antisymm
  · apply Subgroup.map_le_iff_le_comap.mpr
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g, x, rfl⟩
    change SemidirectProduct.inl (φ g x * x⁻¹) ∈ commutator (X ⋊[φ] Γ)
    rw [map_mul, map_inv, SemidirectProduct.inl_aut, map_inv]
    exact Subgroup.commutator_mem_commutator
      (Subgroup.mem_top (SemidirectProduct.inr g : X ⋊[φ] Γ))
      (Subgroup.mem_top (SemidirectProduct.inl x : X ⋊[φ] Γ))
  · apply Subgroup.commutator_le.mpr
    intro a _ b _
    have gen (g : Γ) (x : X) : φ g x * x⁻¹ ∈ OMA.S_mo_203174.augSubgroup φ :=
      Subgroup.subset_closure ⟨g, x, rfl⟩
    refine ⟨_, Subgroup.mul_mem _ (gen a.right b.left)
      (Subgroup.inv_mem _ (gen b.right a.left)), ?_⟩
    rw [commutatorElement_def, mul_assoc (a * b), ← mul_inv_rev, ← div_eq_mul_inv (a * b),
      eq_div_iff_mul_eq']
    ext
    · simp
      rw [mul_mul_mul_comm _ _ b.left, mul_assoc _ b.left⁻¹, inv_mul_cancel,
        mul_assoc a.left, inv_mul_cancel, mul_one, mul_one, mul_comm]
    · simp [mul_comm]
