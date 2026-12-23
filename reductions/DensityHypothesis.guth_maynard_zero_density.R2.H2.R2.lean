import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Three published zero-density estimates on dyadic height bands

Reduces the dyadic-band target `OMA.R_DensityHypothesis_guth_maynard_zero_density_R2.H2`
(`17/30 < q < 1`, exponent `(30/13)(1 - q) + δ`) to the three published estimates,
each used only where its exponent is at most `(30/13)(1 - q)`:

* Ingham (1940), `3(1 - q)/(2 - q)`, on `17/30 < q ≤ 7/10`;
* Guth–Maynard (2024, arXiv:2405.20552, Theorem 1.1), `15(1 - q)/(5q + 3)`,
  on `7/10 < q < 23/30`;
* Huxley (1972), `3(1 - q)/(3q - 1)`, on `23/30 ≤ q < 1`.

The split points are tight: Ingham exceeds `30/13` above `7/10`, Guth–Maynard
exceeds it below `7/10`, and Huxley exceeds it below `23/30`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2

/-- Ingham's zero-density estimate on dyadic bands, for `17/30 < q ≤ 7/10`. -/
def H1 : Prop :=
  ∀ q : ℚ, 17/30 < q → q ≤ 7/10 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
    (Complex.zeroCountOn riemannZeta
      {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ (2:ℝ)^k < z.im ∧ z.im ≤ (2:ℝ)^(k+1)} : ℝ)
      ≤ C * ((2:ℝ)^k)^(3*(1-(q:ℝ))/(2-(q:ℝ))+δ)

/-- The Guth–Maynard zero-density estimate on dyadic bands, for `7/10 < q < 23/30`. -/
def H2 : Prop :=
  ∀ q : ℚ, 7/10 < q → q < 23/30 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
    (Complex.zeroCountOn riemannZeta
      {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ (2:ℝ)^k < z.im ∧ z.im ≤ (2:ℝ)^(k+1)} : ℝ)
      ≤ C * ((2:ℝ)^k)^(15*(1-(q:ℝ))/(5*(q:ℝ)+3)+δ)

/-- Huxley's zero-density estimate on dyadic bands, for `23/30 ≤ q < 1`. -/
def H3 : Prop :=
  ∀ q : ℚ, 23/30 ≤ q → q < 1 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
    (Complex.zeroCountOn riemannZeta
      {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ (2:ℝ)^k < z.im ∧ z.im ≤ (2:ℝ)^(k+1)} : ℝ)
      ≤ C * ((2:ℝ)^k)^(3*(1-(q:ℝ))/(3*(q:ℝ)-1)+δ)

private theorem weaken_exponent {x C a b : ℝ} (k : ℕ) (hC : 0 < C) (hab : a ≤ b)
    (h : x ≤ C * ((2:ℝ)^k)^a) : x ≤ C * ((2:ℝ)^k)^b :=
  h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hab) hC.le)

theorem main : H1 → H2 → H3 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2.H2 := by
  intro h1 h2 h3 q hlo hhi δ hδ
  have hq1 : (q:ℝ) < 1 := by exact_mod_cast hhi
  have hq0 : (17/30:ℝ) < q := by
    have := (Rat.cast_lt (K := ℝ)).mpr hlo
    push_cast at this
    exact this
  have hone : 0 ≤ 1 - (q:ℝ) := by linarith
  by_cases hA : q ≤ 7/10
  · have hA' : (q:ℝ) ≤ 7/10 := by
      have := (Rat.cast_le (K := ℝ)).mpr hA
      push_cast at this
      exact this
    obtain ⟨C, hC, K, hK⟩ := h1 q hlo hA δ hδ
    have hd : 0 < 2 - (q:ℝ) := by linarith
    have hexp : 3*(1-(q:ℝ))/(2-(q:ℝ)) ≤ (30/13:ℝ)*(1-(q:ℝ)) := by
      rw [div_le_iff₀ hd]
      nlinarith [mul_nonneg hone (sub_nonneg.mpr hA')]
    exact ⟨C, hC, K, fun k hk => weaken_exponent k hC (by linarith) (hK k hk)⟩
  · have hA' : (7/10:ℚ) < q := lt_of_not_ge hA
    have hAr : (7/10:ℝ) < q := by
      have := (Rat.cast_lt (K := ℝ)).mpr hA'
      push_cast at this
      exact this
    by_cases hB : q < 23/30
    · obtain ⟨C, hC, K, hK⟩ := h2 q hA' hB δ hδ
      have hd : 0 < 5*(q:ℝ)+3 := by linarith
      have hexp : 15*(1-(q:ℝ))/(5*(q:ℝ)+3) ≤ (30/13:ℝ)*(1-(q:ℝ)) := by
        rw [div_le_iff₀ hd]
        nlinarith [mul_nonneg hone (sub_nonneg.mpr hAr.le)]
      exact ⟨C, hC, K, fun k hk => weaken_exponent k hC (by linarith) (hK k hk)⟩
    · have hB' : (23/30:ℚ) ≤ q := le_of_not_gt hB
      have hBr : (23/30:ℝ) ≤ q := by
        have := (Rat.cast_le (K := ℝ)).mpr hB'
        push_cast at this
        exact this
      obtain ⟨C, hC, K, hK⟩ := h3 q hB' hhi δ hδ
      have hd : 0 < 3*(q:ℝ)-1 := by linarith
      have hexp : 3*(1-(q:ℝ))/(3*(q:ℝ)-1) ≤ (30/13:ℝ)*(1-(q:ℝ)) := by
        rw [div_le_iff₀ hd]
        nlinarith [mul_nonneg hone (sub_nonneg.mpr hBr)]
      exact ⟨C, hC, K, fun k hk => weaken_exponent k hC (by linarith) (hK k hk)⟩

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2
