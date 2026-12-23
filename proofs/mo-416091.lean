import OMAStatements.S_mo_416091
import Mathlib

open scoped Matrix.Norms.L2Operator

namespace R416091

open OMA.S_mo_416091

lemma entry_le (A : Mat) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single j (1:ℂ))
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin 2) ℂ).symm
    (Matrix.mulVec A (EuclideanSpace.single j (1:ℂ)).ofLp)) i
  refine le_trans (le_of_eq ?_) this
  congr 1
  simp [EuclideanSpace.equiv, Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]

end R416091

open R416091 in
open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_416091.main := by
  refine ⟨!![0, 0; 4, 0], !![1, 0; 0, 0], fun g => !![0, 4; 4, 4 * (g : ℂ)],
    ⟨0, by norm_num, fun g => ?_⟩, ?_⟩
  · have : (!![0, 0; 4, 0] : OMA.S_mo_416091.Mat) - !![0, 4; 4, 4 * (g : ℂ)] * !![1, 0; 0, 0]
        = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]; simp [OMA.S_mo_416091.traceNorm]
  · rintro ⟨k', B, h⟩
    set g : ℕ := ⌈B⌉₊ + 1 with hg
    obtain ⟨hmem, hlt, hB⟩ := h (g : ℤ)
    set K : OMA.S_mo_416091.Mat := !![0, 4; 4, 4 * (((g : ℤ)) : ℂ)] with hK
    have hKs : star K = K := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [K, Matrix.star_apply]
    have hKc : K ∈ ({K, star K} : Set OMA.S_mo_416091.Mat).centralizer := by
      intro x hx
      rcases hx with rfl | rfl
      · rfl
      · rw [hKs]
    have hcomm := hmem K hKc
    set A := k' (g : ℤ) with hA
    have e1 : A 1 0 = A 0 1 := by
      have := congrFun (congrFun hcomm 0) 0
      simp [K, Matrix.mul_apply, Fin.sum_univ_two] at this
      linear_combination this / 4
    have e2 : A 1 1 = A 0 0 + (g : ℂ) * A 0 1 := by
      have := congrFun (congrFun hcomm 0) 1
      simp [K, Matrix.mul_apply, Fin.sum_univ_two] at this
      linear_combination this / 4
    have htr : Complex.normSq (A 0 0) + Complex.normSq (4 - A 1 0) < 2 := by
      unfold OMA.S_mo_416091.traceNorm at hlt
      rw [Real.sqrt_lt' one_pos] at hlt
      simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Complex.mul_re, Complex.normSq_apply] at hlt ⊢
      nlinarith
    have hBn : ‖A 1 1‖ ≤ B := (entry_le A 1 1).trans hB
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hBn
    have ha : ‖A 0 0‖ < 3 / 2 := by
      have h1 : Complex.normSq (A 0 0) < 2 := by
        have := Complex.normSq_nonneg (4 - A 1 0); linarith
      rw [Complex.normSq_eq_norm_sq] at h1
      nlinarith [norm_nonneg (A 0 0)]
    have hc : 5 / 2 < ‖A 0 1‖ := by
      have h1 : Complex.normSq (4 - A 1 0) < 2 := by
        have := Complex.normSq_nonneg (A 0 0); linarith
      rw [Complex.normSq_eq_norm_sq] at h1
      have h2 : ‖4 - A 1 0‖ < 3 / 2 := by nlinarith [norm_nonneg (4 - A 1 0)]
      have h3 : ‖(4:ℂ)‖ ≤ ‖4 - A 1 0‖ + ‖A 1 0‖ := by
        have := norm_add_le (4 - A 1 0) (A 1 0); simpa using this
      rw [← e1]
      simp at h3
      linarith
    have hgB : B + 1 ≤ (g : ℝ) := by
      rw [hg]; push_cast; linarith [Nat.le_ceil B]
    have hd : (g : ℝ) * ‖A 0 1‖ - ‖A 0 0‖ ≤ ‖A 1 1‖ := by
      rw [e2]
      have := norm_sub_norm_le ((g : ℂ) * A 0 1) (-(A 0 0))
      simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_natCast] at this
      rw [add_comm] at this
      linarith
    nlinarith
