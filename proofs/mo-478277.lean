import OMAStatements.S_mo_478277
import Mathlib

namespace OMA.P_mo_478277

open OMA.S_mo_478277

end OMA.P_mo_478277

open OMA.P_mo_478277 OMA.S_mo_478277 in
theorem OMA.solution : type_of% @OMA.S_mo_478277.main := by
  refine ⟨?_, ⟨?_, by decide, by decide⟩, ?_, ?_, by norm_num, by norm_num [contactD3],
    ⟨by decide, by decide⟩, ?_⟩
  · intro a b c l1 l2
    have h3 : (preBlowdown a b c l1 l2).det =
        a * (c * (-1) - l2 * l2) - b * (b * (-1) - l2 * l1) + l1 * (b * l2 - c * l1) := by
      unfold preBlowdown; exact (Matrix.det_fin_three _).trans (by simp; ring)
    have h2 : (postBlowdown a b c l1 l2).det =
        (a + l1 ^ 2) * (c + l2 ^ 2) - (b + l1 * l2) * (b + l1 * l2) := by
      unfold postBlowdown; exact (Matrix.det_fin_two _).trans (by simp)
    rw [h3, h2]; ring
  · unfold surgMat; exact (Matrix.det_fin_two _).trans (by norm_num)
  · intro x
    simp only [Fin.sum_univ_two, surgMat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
    ring
  · intro x h0
    have hq : ∑ i : Fin 2, ∑ j : Fin 2, x i * (surgMat i j : ℝ) * x j =
        -(x 0 - 2 * x 1) ^ 2 - x 1 ^ 2 := by
      simp only [Fin.sum_univ_two, surgMat, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
      ring
    rw [hq] at h0
    have s0 := sq_nonneg (x 0 - 2 * x 1)
    have s1 := sq_nonneg (x 1)
    have e1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith only [h0, s0, s1])
    have e0 : x 0 = 0 := by linarith only [sq_eq_zero_iff.mp (by linarith only [h0, s0, s1] : (x 0 - 2 * x 1) ^ 2 = 0), e1]
    funext i; fin_cases i
    · exact e0
    · exact e1
  · intro x
    have hsq : ∀ z : ℤ, z ^ 2 % 2 = z % 2 := fun z => by
      rcases Int.even_or_odd z with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [show (t + t) ^ 2 = 2 * (2 * t ^ 2) by ring]; omega
      · rw [show (2 * t + 1) ^ 2 = 2 * (2 * t ^ 2 + 2 * t) + 1 by ring]; omega
    have hL : dotProduct x (surgMat.mulVec x) =
        -(x 0 ^ 2) + 4 * x 0 * x 1 - 5 * x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, surgMat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    have hR1 : dotProduct ![1, 1] x = x 0 + x 1 := by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]; ring
    have hR2 : dotProduct ![1, -1] x = x 0 - x 1 := by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]; ring
    rw [hL, hR1, hR2]
    have s0 := hsq (x 0)
    have s1 := hsq (x 1)
    have hmodL : (-(x 0 ^ 2) + 4 * x 0 * x 1 - 5 * x 1 ^ 2) % 2 = (-(x 0 ^ 2) - 5 * x 1 ^ 2) % 2 := by
      have : -(x 0 ^ 2) + 4 * x 0 * x 1 - 5 * x 1 ^ 2 = (-(x 0 ^ 2) - 5 * x 1 ^ 2) + 2 * (2 * x 0 * x 1) := by ring
      rw [this, Int.add_mul_emod_self_left]
    constructor <;> (change _ % 2 = _ % 2; rw [hmodL]; omega)
