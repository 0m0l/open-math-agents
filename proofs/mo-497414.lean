import OMAStatements.S_mo_497414
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_497414.main := by
  intro n p q r hp hq hr h₁ h₂ h₃
  set a := ‖p - q‖; set b := ‖p - r‖; set c := ‖q - r‖; set d := ‖p + q + r‖
  have ha : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr h₁)
  have hb : 0 < b := norm_pos_iff.mpr (sub_ne_zero.mpr h₂)
  have hc : 0 < c := norm_pos_iff.mpr (sub_ne_zero.mpr h₃)
  have hS : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 9 := by
    simp only [a, b, c, d, norm_sub_sq_real, norm_add_sq_real, inner_add_left, hp, hq, hr]; ring
  set T := 1 / a + 1 / b + 1 / c
  have hT : 0 < T := by positivity
  have h1 : 9 ≤ T * (a + b + c) := by
    dsimp [T]; field_simp
    nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (a - c)),
      mul_nonneg hc.le (sq_nonneg (a - b))]
  have h2 : 27 ≤ T ^ 2 * (9 - d ^ 2) := by
    have : 81 ≤ (T * (a + b + c)) ^ 2 := by nlinarith
    have : (a + b + c) ^ 2 ≤ 3 * (9 - d ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    nlinarith [sq_nonneg T]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by nlinarith [Real.sqrt_nonneg 3, sq_nonneg d], fun h => ?_, fun h => ?_⟩
  · rw [← norm_eq_zero, ← sq_eq_zero_iff]; rw [h, hs] at h2; nlinarith
  · have f : ∀ x y z : EuclideanSpace ℝ (Fin (n + 1)), ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 →
        x + y + z = 0 → ‖x - y‖ = Real.sqrt 3 := fun x y z hx hy hz h0 => by
      have : ‖x + y‖ = 1 := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg, hz]
      have : ‖x - y‖ ^ 2 = 3 := by nlinarith [norm_add_sq_real x y, norm_sub_sq_real x y]
      rw [← this, Real.sqrt_sq (norm_nonneg _)]
    simp only [T, a, b, c, f p q r hp hq hr h, f p r q hp hr hq (by rw [← h]; abel),
      f q r p hq hr hp (by rw [← h]; abel)]
    field_simp; linarith
