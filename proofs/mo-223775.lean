import OMAStatements.S_mo_223775
import Mathlib

open OMA.S_mo_223775

namespace OMAH223775
theorem had (u v w : Fin 3 → ℝ) :
    |Matrix.det (Matrix.of ![u, v, w])| ≤ len u * len v * len w := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  set D := u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 + u 1 * v 2 * w 0 +
    u 2 * v 0 * w 1 - u 2 * v 1 * w 0 with hD
  set a := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2
  set b := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
  set c := w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hc : 0 ≤ c := by positivity
  set c0 := v 1 * w 2 - v 2 * w 1
  set c1 := v 2 * w 0 - v 0 * w 2
  set c2 := v 0 * w 1 - v 1 * w 0
  have hDc : D = u 0 * c0 + u 1 * c1 + u 2 * c2 := by simp only [hD, c0, c1, c2]; ring
  have key : a * b * c - D ^ 2 = a * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) ^ 2 +
      ((u 0 * c1 - u 1 * c0) ^ 2 + (u 0 * c2 - u 2 * c0) ^ 2 + (u 1 * c2 - u 2 * c1) ^ 2) := by
    rw [hDc]; simp only [a, b, c, c0, c1, c2]; ring
  have hsq : D ^ 2 ≤ a * b * c := by
    have : 0 ≤ a * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) ^ 2 +
      ((u 0 * c1 - u 1 * c0) ^ 2 + (u 0 * c2 - u 2 * c0) ^ 2 + (u 1 * c2 - u 2 * c1) ^ 2) := by positivity
    linarith
  have := Real.abs_le_sqrt hsq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul ha] at this
  exact this

theorem amgm (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x + y + z = 1) :
    x * y * z ≤ 1 / 27 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z), mul_nonneg hx hy,
    mul_nonneg hy hz, mul_nonneg hx hz, mul_nonneg (mul_nonneg hx hy) hz,
    sq_nonneg (x + y - 2 * z), sq_nonneg (x - 1/3), sq_nonneg (y - 1/3), sq_nonneg (z - 1/3)]

theorem len_nonneg (x : Fin 3 → ℝ) : 0 ≤ len x := Real.sqrt_nonneg _

theorem bound (u v w : Fin 3 → ℝ) (h : len u + len v + len w = 1) :
    |Matrix.det (Matrix.of ![u, v, w])| / 6 ≤ 1 / 162 := by
  have := had u v w
  have := amgm _ _ _ (len_nonneg u) (len_nonneg v) (len_nonneg w) h
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem len_third (x : Fin 3 → ℝ) (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = (1/3) ^ 2) : len x = 1 / 3 := by
  unfold len; rw [h]; exact Real.sqrt_sq (by norm_num)

end OMAH223775

open OMAH223775 in
theorem OMA.solution : type_of% @OMA.S_mo_223775.main := by
  refine ⟨fun A B C D h => ?_, ?_, fun O A B C h => bound _ _ _ h, ?_⟩
  · have e : Matrix.det (Matrix.of ![B - A, C - A, D - A]) = Matrix.det (Matrix.of ![B - A, C - B, D - C]) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply]
      ring
    rw [e]; exact bound _ _ _ h
  · refine ⟨0, ![1/3, 0, 0], ![1/3, 1/3, 0], ![1/3, 1/3, 1/3], ?_, ?_⟩
    · rw [len_third _ (by first | (simp; done) | (simp; norm_num)), len_third _ (by first | (simp; done) | (simp; norm_num)), len_third _ (by first | (simp; done) | (simp; norm_num))]
      norm_num
    · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply, Pi.zero_apply, sub_zero]
      norm_num
  · refine ⟨0, ![1/3, 0, 0], ![0, 1/3, 0], ![0, 0, 1/3], ?_, ?_⟩
    · rw [len_third _ (by first | (simp; done) | (simp; norm_num)), len_third _ (by first | (simp; done) | (simp; norm_num)), len_third _ (by first | (simp; done) | (simp; norm_num))]
      norm_num
    · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply, Pi.zero_apply, sub_zero]
      norm_num
