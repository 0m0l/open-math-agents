import OMAStatements.S_mo_488946
import Mathlib

-- Problem: mo-488946
-- Upstream: https://mathoverflow.net/questions/488946
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_488946.main := by
  intro N _ x hx φ shift
  open SemidirectProduct Multiplicative in
    let t := ofAdd (1 : ℤ)
    let H := Subgroup.closure ({inl (x 0), inr t} : Set (N ⋊[φ] Multiplicative ℤ))
    have ht : inr t ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have hti : inr t⁻¹ ∈ H := by rw [map_inv]; exact H.inv_mem ht
    have hl : Subgroup.closure (Set.range x) ≤ H.comap inl := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨n, rfl⟩
      change inl (x n) ∈ H
      induction n using Int.induction_on with
      | zero => exact Subgroup.subset_closure (Set.mem_insert _ _)
      | succ n ih =>
        rw [← shift, inl_aut]
        exact H.mul_mem (H.mul_mem ht ih) hti
      | pred n ih =>
        have e : (φ t)⁻¹ (x (-(n : ℤ))) = x (-(n : ℤ) - 1) := by
          apply (φ t).injective
          rw [MulAut.apply_inv_self]
          exact (shift _).trans (by rw [sub_add_cancel]) |>.symm
        rw [← e, inl_aut_inv]
        exact H.mul_mem (H.mul_mem hti ih) ht
    rw [hx] at hl
    apply top_unique
    intro g _
    change g ∈ H
    rw [← inl_left_mul_inr_right g]
    apply H.mul_mem (hl (Subgroup.mem_top g.left))
    have e : t ^ g.right.toAdd = g.right := by
      unfold t
      rw [← ofAdd_zsmul]
      simp
    rw [← e, map_zpow]
    exact H.zpow_mem ht _
