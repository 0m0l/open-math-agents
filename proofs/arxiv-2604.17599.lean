import OMAStatements.S_arxiv_2604_17599
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_17599.main := by
  intro p q hp hq hpq
  set θ := InnerProductGeometry.angle p q with hθ
  have hcos : Real.cos θ = inner ℝ p q := by
    rw [hθ, InnerProductGeometry.cos_angle, hp, hq]; ring
  have hd : dist p q ^ 2 = 2 - 2 * Real.cos θ := by
    rw [dist_eq_norm, @norm_sub_sq_real, hp, hq, hcos]; ring
  have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    have h3 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
    rw [h3, Real.cos_two_mul]; nlinarith
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg p q
  have hθpi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi p q
  have hdpos : 0 < dist p q := dist_pos.mpr hpq
  have hθpos : 0 < θ := by
    rcases hθ0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, Real.cos_zero] at hd
      nlinarith
  have hs0 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hs1 : Real.sin (θ / 2) < θ / 2 := Real.sin_lt (by linarith)
  have hsq : dist p q ^ 2 < θ ^ 2 := by
    rw [hd, hhalf]; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hθ0 hsq
