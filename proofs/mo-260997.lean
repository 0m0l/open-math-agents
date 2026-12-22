import OMAStatements.S_mo_260997
import Mathlib

open scoped Kronecker Matrix

theorem OMA.solution : type_of% @OMA.S_mo_260997.main := by
  intro G I J K _ _ _ _ _ _ _ _ ρ τ υ
  obtain ⟨M, hM⟩ : ∃ M : G → Matrix ((I × J) × K) ((I × J) × K) ℂ,
      ∀ g, M g = (ρ g ⊗ₖ τ g) ⊗ₖ υ g := ⟨_, fun _ => rfl⟩
  have hMmul : ∀ a b, M (a * b) = M a * M b := by
    intro a b
    simp only [hM, map_mul, Matrix.mul_kronecker_mul]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcs : ∀ {α : Type} [AddCommGroup α] [Module ℂ α] (x : α),
      (Fintype.card G : ℂ)⁻¹ • ((Finset.univ : Finset G).card • x) = x := by
    intro α _ _ x
    rw [Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  obtain ⟨P, hP⟩ : ∃ P : Matrix ((I × J) × K) ((I × J) × K) ℂ,
      P = (Fintype.card G : ℂ)⁻¹ • ∑ g, M g := ⟨_, rfl⟩
  have hMP : ∀ a, M a * P = P := by
    intro a
    rw [hP, Matrix.mul_smul, Finset.mul_sum]
    congr 1
    simp_rw [← hMmul]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun _ => rfl)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro v
    simp_rw [← hM]
    constructor
    · rintro ⟨w, rfl⟩ g
      rw [Matrix.mulVec_mulVec, hMP]
    · intro hv
      refine ⟨v, ?_⟩
      rw [hP, Matrix.smul_mulVec, Matrix.sum_mulVec]
      simp_rw [hv]
      rw [Finset.sum_const, hcs]
  · nth_rewrite 1 [hP]
    rw [Matrix.smul_mul, Finset.sum_mul]
    simp_rw [hMP]
    rw [Finset.sum_const, hcs]
  · intro h k
    rw [hP, Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [hM, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      Matrix.trace_kronecker, mul_one, map_mul, map_mul]
