import OMAStatements.S_mo_271415
import Mathlib
open OMA.S_mo_271415 TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_271415.main := by
  intro R _ _ _ I hI
  refine ⟨fun hs => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hs 1
    obtain ⟨f, x, hu⟩ : ∃ (f : Module.Dual R I) (x : I), IsUnit (f x) := by
      by_contra! hn
      have : pairing I t ∈ IsLocalRing.maximalIdeal R := by
        clear ht; induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul f x => exact hn f x
        | add a b ha hb => simpa using add_mem ha hb
      exact this (ht ▸ isUnit_one)
    refine ⟨x, le_antisymm (fun y hy => Ideal.mem_span_singleton'.2 ⟨f ⟨y, hy⟩ * ↑hu.unit⁻¹, ?_⟩) (Ideal.span_singleton_le_iff_mem _ |>.2 x.2)⟩
    have e := congrArg f (Subtype.ext (mul_comm y x) : y • x = (x : R) • ⟨y, hy⟩)
    simp only [map_smul, smul_eq_mul] at e
    rw [mul_right_comm, mul_comm (f _), ← e, mul_assoc, hu.mul_val_inv, mul_one]
  rintro ⟨a, rfl⟩ r
  let e := LinearEquiv.toSpanNonzeroSingleton R R a (by rintro rfl; simp at hI)
  exact ⟨e.symm.toLinearMap ⊗ₜ e r, e.symm_apply_apply r⟩
