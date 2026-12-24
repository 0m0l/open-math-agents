import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H2_R1

/-!
`H1` is pure real analysis: if for every `k ≥ 1` eventually `k * f H ≤ H`, then
`f H / H → 0`. Given `ε > 0`, pick `k > 1 / ε`; for large `H`, `f H / H ≤ 1 / k < ε`.
-/

namespace OMA.P_goldfeld_two_le_density

open Filter Topology

theorem tendsto_of_mul_le (f : ℕ → ℕ)
    (h : ∀ k : ℕ, 1 ≤ k → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → k * f H ≤ H) :
    Tendsto (fun H : ℕ ↦ (f H : ℝ) / (H : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkR : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hkR
    omega
  rw [div_lt_iff₀ hε] at hk
  obtain ⟨H₀, hH⟩ := h k hk1
  refine ⟨max H₀ 1, fun n hn => ?_⟩
  have hn0 : H₀ ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hle : (k : ℝ) * f n ≤ n := by exact_mod_cast hH n hn0
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hnpos]
  by_cases hf : f n = 0
  · rw [hf, Nat.cast_zero]
    positivity
  · have hfpos : (0 : ℝ) < f n := by
      have : 0 < f n := Nat.pos_of_ne_zero hf
      exact_mod_cast this
    nlinarith [mul_lt_mul_of_pos_right hk hfpos, mul_le_mul_of_nonneg_left hle hε.le]

end OMA.P_goldfeld_two_le_density

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H2_R1.H1 := by
  intro h E
  exact OMA.P_goldfeld_two_le_density.tendsto_of_mul_le
    (fun H : ℕ ↦ {d : ℤ | -(H : ℤ) ≤ d ∧ d < 0 ∧ 2 ≤ E.twistRank d}.ncard) (h E)
