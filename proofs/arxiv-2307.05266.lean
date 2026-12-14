import OMAStatements.S_arxiv_2307_05266
import Mathlib

namespace OMA.Aux2307
open Matrix

theorem dot_tr {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (v : n → ℝ) (y : m → ℝ) :
    v ⬝ᵥ (M.transpose *ᵥ y) = (M *ᵥ v) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

end OMA.Aux2307

open Matrix OMA.Aux2307 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_05266.main := by
  intro P V Q _ _ _ _ B C wall hBC p u lam hp hlam h1 h2
  unfold OMA.S_arxiv_2307_05266.velocityLaplacian at h1
  rw [Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec] at h1
  have hpp : 0 < p ⬝ᵥ p := by
    have h0 : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    have hne : p ⬝ᵥ p ≠ 0 := fun h => hp (dotProduct_self_eq_zero.mp h)
    exact lt_of_le_of_ne h0 (Ne.symm hne)
  have hcc : 0 ≤ (C *ᵥ u) ⬝ᵥ (C *ᵥ u) := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hww : 0 ≤ (diagonal wall *ᵥ u) ⬝ᵥ (diagonal wall *ᵥ u) :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have E1 : (B *ᵥ u) ⬝ᵥ (B *ᵥ u) + (C *ᵥ u) ⬝ᵥ (C *ᵥ u) +
      (diagonal wall *ᵥ u) ⬝ᵥ (diagonal wall *ᵥ u) = (B *ᵥ u) ⬝ᵥ p := by
    have h := congrArg (fun y => u ⬝ᵥ y) h1
    simp only [dotProduct_add, dot_tr] at h
    exact h
  rw [h2] at E1
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at E1
  constructor
  · intro hl
    rw [hl] at E1
    have hw0 : (diagonal wall *ᵥ u) ⬝ᵥ (diagonal wall *ᵥ u) = 0 := by linarith
    exact dotProduct_self_eq_zero.mp hw0
  · intro hw
    have t1 : (Cᵀ *ᵥ (C *ᵥ u)) ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ u)) = 0 := by
      rw [dot_tr, Matrix.mulVec_mulVec, hBC, Matrix.zero_mulVec, zero_dotProduct]
    have t2 : (Cᵀ *ᵥ (C *ᵥ u)) ⬝ᵥ (Bᵀ *ᵥ p) = 0 := by
      rw [dot_tr, Matrix.mulVec_mulVec, hBC, Matrix.zero_mulVec, zero_dotProduct]
    have t3 : (Cᵀ *ᵥ (C *ᵥ u)) ⬝ᵥ ((diagonal wall)ᵀ *ᵥ (diagonal wall *ᵥ u)) = 0 := by
      rw [hw, Matrix.mulVec_zero, dotProduct_zero]
    have E2 := congrArg (fun y => (Cᵀ *ᵥ (C *ᵥ u)) ⬝ᵥ y) h1
    simp only [dotProduct_add] at E2
    rw [t1, t2, t3, zero_add, add_zero] at E2
    have hCc : Cᵀ *ᵥ (C *ᵥ u) = 0 := dotProduct_self_eq_zero.mp E2
    have hcc0 : (C *ᵥ u) ⬝ᵥ (C *ᵥ u) = 0 := by
      have h3 : (C *ᵥ u) ⬝ᵥ (C *ᵥ u) = u ⬝ᵥ (Cᵀ *ᵥ (C *ᵥ u)) := by rw [dot_tr]
      rw [h3, hCc, dotProduct_zero]
    rw [hcc0, hw, dotProduct_zero] at E1
    have h4 : lam * (lam - 1) * (p ⬝ᵥ p) = 0 := by linear_combination E1
    rcases mul_eq_zero.mp h4 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hlam
      · linarith
    · exact absurd h hpp.ne'
