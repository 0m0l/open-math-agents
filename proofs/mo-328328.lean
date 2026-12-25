import OMAStatements.S_mo_328328
import Mathlib

open OMA.S_mo_328328

theorem OMA.solution : type_of% @OMA.S_mo_328328.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Skew-symmetry and cyclic invariance of Jacobi tensor
    intro ι _ π dπ A B C _ hdπ
    refine ⟨?_, ?_⟩
    · unfold jacobi3
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [hdπ D A C, hdπ D C B, hdπ D B A]; ring
    · unfold jacobi3
      exact Finset.sum_congr rfl fun D _ => by ring
  · -- (2) Mixed Jacobi identity forces ∂_{x^k} Ψ^{ab} = 0 when B is invertible
    intro r s B Ψ dΨx dΨy hBu hmix k a b
    have hsys : Matrix.mulVec B (fun j => dΨx j a b) = 0 := by
      ext i
      have h := hmix i a b
      unfold jacobi3 at h
      simp only [Fintype.sum_sum_type, splitBiv, splitDeriv, mul_zero, zero_mul, add_zero, zero_add,
        Finset.sum_const_zero] at h
      exact h
    have hzero : (fun j => dΨx j a b) = 0 := by
      calc (fun j => dΨx j a b)
          = Matrix.mulVec (B⁻¹ * B) (fun j => dΨx j a b) := by rw [Matrix.nonsing_inv_mul B hBu, Matrix.one_mulVec]
        _ = Matrix.mulVec B⁻¹ (Matrix.mulVec B (fun j => dΨx j a b)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hsys, Matrix.mulVec_zero]
    exact congrFun hzero k
  · -- (3) Split bivector Jacobi equivalence
    intro r s J Ψ dΨy
    constructor
    · intro hall a b c
      have h := hall (Sum.inr a) (Sum.inr b) (Sum.inr c)
      unfold jacobi3 at h ⊢
      simp only [Fintype.sum_sum_type, splitBiv, splitDeriv, zero_mul, mul_zero, add_zero, zero_add,
        Finset.sum_const_zero] at h
      exact h
    · intro hΨ A B C
      unfold jacobi3
      cases A <;> cases B <;> cases C <;>
        simp [Fintype.sum_sum_type, splitBiv, splitDeriv]
      exact hΨ _ _ _
  · -- (4) 3D rank-2 Poisson bivector, Fernandes relation, Darboux rescaling
    intro f df
    refine ⟨?_, fun k => rfl, fun hf => ⟨inv_mul_cancel₀ hf, rfl⟩⟩
    intro A B C
    unfold jacobi3
    rw [Fin.sum_univ_three]
    fin_cases A <;> fin_cases B <;> fin_cases C <;> simp [biv3, dbiv3] <;> ring
