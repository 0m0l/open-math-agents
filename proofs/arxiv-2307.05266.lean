import OMAStatements.S_arxiv_2307_05266
import Mathlib

open Matrix OMA.S_arxiv_2307_05266
open scoped Matrix

private lemma energy {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℝ) (x : J → ℝ) :
    x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_05266.main := by
  intro P V Q _ _ _ _ B C w hBC p u a hp ha h hBu
  classical
  simp only [velocityLaplacian, add_mulVec, ← mulVec_mulVec] at h
  constructor
  · intro he
    subst a
    simp only [one_smul] at hBu
    rw [hBu] at h
    have hz : Cᵀ *ᵥ (C *ᵥ u) + (diagonal w)ᵀ *ᵥ (diagonal w *ᵥ u) = 0 := by
      rw [add_assoc] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    have hd := congrArg (fun z => u ⬝ᵥ z) hz
    simp only [dotProduct_add, energy, dotProduct_zero] at hd
    have hc : 0 ≤ (C *ᵥ u) ⬝ᵥ (C *ᵥ u) := by
      simpa using dotProduct_self_star_nonneg (C *ᵥ u)
    have hw' : 0 ≤ (diagonal w *ᵥ u) ⬝ᵥ (diagonal w *ᵥ u) := by
      simpa using dotProduct_self_star_nonneg (diagonal w *ᵥ u)
    apply dotProduct_self_eq_zero.mp
    linarith
  · intro hw
    have hcz : B *ᵥ (Cᵀ *ᵥ (C *ᵥ u)) = 0 := by
      calc
        B *ᵥ (Cᵀ *ᵥ (C *ᵥ u)) = (B * Cᵀ) *ᵥ (C *ᵥ u) := by rw [mulVec_mulVec]
        _ = 0 := by rw [hBC, zero_mulVec]
    rw [hw, mulVec_zero, add_zero] at h
    have hb := congrArg (fun z => B *ᵥ z) h
    rw [mulVec_add, hcz, add_zero] at hb
    have hb' : a • (B *ᵥ (Bᵀ *ᵥ p)) = B *ᵥ (Bᵀ *ᵥ p) := by
      simpa [hBu, mulVec_smul] using hb
    have hq : Bᵀ *ᵥ p ≠ 0 := by
      intro hq
      have hh := congrArg (fun z => p ⬝ᵥ z) hBu
      rw [dotProduct_mulVec, ← mulVec_transpose, hq, zero_dotProduct,
        dotProduct_smul] at hh
      exact hp (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left ha))
    have hdot := congrArg (fun z => p ⬝ᵥ z) hb'
    have hnorm : (Bᵀ *ᵥ p) ⬝ᵥ (Bᵀ *ᵥ p) ≠ 0 := by
      intro hn
      exact hq (dotProduct_self_eq_zero.mp hn)
    have he : p ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ p)) = (Bᵀ *ᵥ p) ⬝ᵥ (Bᵀ *ᵥ p) := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct_smul, he, smul_eq_mul] at hdot
    have : a = 1 := by
      apply (mul_right_cancel₀ hnorm)
      simpa only [one_mul] using hdot
    exact this
