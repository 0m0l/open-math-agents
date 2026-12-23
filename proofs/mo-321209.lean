import OMAStatements.S_mo_321209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321209.main := by
  let _ : LieRing (Fin 2 → ℂ) := LieRing.ofAssociativeRing
  refine ⟨Fin 2 → ℂ, LieRing.ofAssociativeRing, LieAlgebra.ofAssociativeAlgebra, inferInstance, ?_, ?_⟩
  · have hL : ∀ x y : Fin 2 → ℂ, ⁅x, y⁆ = 0 := by
      intro x y; rw [Ring.lie_def, mul_comm, sub_self]
    intro h
    have : IsLieAbelian (Fin 2 → ℂ) := ⟨hL⟩
    have := LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian ℂ (Fin 2 → ℂ)
    have h1 : (Pi.single 0 1 : Fin 2 → ℂ) ≠ 0 := by simp
    exact h1 (Subsingleton.elim _ _)
  · have hL : ∀ x y : Fin 2 → ℂ, ⁅x, y⁆ = 0 := by
      intro x y; rw [Ring.lie_def, mul_comm, sub_self]
    have htriv : LieModule.maxTrivSubmodule ℂ (Fin 2 → ℂ)
        (TensorProduct ℂ (Fin 2 → ℂ) (TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))) = ⊤ := by
      rw [eq_top_iff]
      rintro t -
      rw [LieModule.mem_maxTrivSubmodule]
      intro x
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [lie_add, ha, hb, add_zero]
      | tmul a u =>
        rw [TensorProduct.LieModule.lie_tmul_right, hL, TensorProduct.zero_tmul, zero_add]
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add a' b' ha' hb' => rw [lie_add, TensorProduct.tmul_add, ha', hb', add_zero]
        | tmul b c =>
          rw [TensorProduct.LieModule.lie_tmul_right, hL, hL, TensorProduct.zero_tmul,
            TensorProduct.tmul_zero, add_zero, TensorProduct.tmul_zero]
    rw [htriv]
    change Module.finrank ℂ (⊤ : Submodule ℂ
      (TensorProduct ℂ (Fin 2 → ℂ) (TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)))) = 8
    rw [finrank_top]
    simp [Module.finrank_tensorProduct]
