import OMAReductions.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2

-- Reduction DensityHypothesis.density_hypothesis_zeta_zeros.R2.H1.R1 of step DensityHypothesis.density_hypothesis_zeta_zeros.R2.H1

/-!
# Dyadic height-block reduction for the Riemann zeta zero-density hypothesis

Reduces `DensityHypothesis.density_hypothesis_zeta_zeros.R2.H1` (bounding `N(σ, T)` up to arbitrary
height `T ≥ 2` at fixed abscissa `1/2 < σ ≤ 25/32`) to dyadic height intervals `(2^j, 2^(j+1)]`,
factoring out the general geometric-series dyadic summation principle for locally finite
multiplicity counts on vertical rectangles.
-/

namespace OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H1_R1

/-- General dyadic geometric-series principle for multiplicity counts on vertical rectangles: if
`w : ℂ → ℕ` has finite support on every bounded rectangle `(0, T]` and satisfies
`∑ᶠ s ∈ (2^j, 2^(j+1)], w s ≤ C₀ * (2^j)^α` (`α > 0`), then the cumulative sum up to `T ≥ 2` is
bounded by `C * T^α`. -/
def H1 : Prop :=
  ∀ (w : ℂ → ℕ) (σ α C₀ : ℝ), 0 < α → 0 < C₀ →
    (∀ T : ℝ, {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ w s ≠ 0}.Finite) →
    (∀ j : ℕ,
      (((∑ᶠ s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ (2 : ℝ) ^ j < s.im ∧ s.im ≤ (2 : ℝ) ^ (j + 1)},
        w s) : ℕ) : ℝ) ≤ C₀ * ((2 : ℝ) ^ j) ^ α) →
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (((∑ᶠ s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T}, w s) : ℕ) : ℝ) ≤ C * T ^ α

/-- Dyadic zero-density bound at fixed abscissa `1/2 < σ ≤ 25/32`: on each dyadic height interval
`(2^j, 2^(j+1)]`, the multiplicity-weighted zero count of `riemannZeta` is at most
`C₀ * (2^j) ^ (2 * (1 - σ) + ε)`. -/
def H2 : Prop :=
  ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 25 / 32 → ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ j : ℕ,
    (Complex.zeroCountOn riemannZeta
      {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ (2 : ℝ) ^ j < s.im ∧ s.im ≤ (2 : ℝ) ^ (j + 1)} : ℝ) ≤
      C₀ * ((2 : ℝ) ^ j) ^ (2 * (1 - σ) + ε)

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2.H1 := by
  intro hdyad hblock σ hσ1 hσ2 ε hε
  obtain ⟨C₀, hC₀, hblk⟩ := hblock σ hσ1 hσ2 ε hε
  have hα : 0 < 2 * (1 - σ) + ε := by linarith
  have hfin : ∀ T : ℝ,
      {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T ∧
        analyticOrderNatAt riemannZeta s ≠ 0}.Finite := fun T =>
    (DensityHypothesis.zetaZeroSet_finite σ T).subset fun s hs => by
      refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_⟩
      by_contra hnz
      exact hs.2.2.2.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hnz)
  exact hdyad (analyticOrderNatAt riemannZeta) σ (2 * (1 - σ) + ε) C₀ hα hC₀ hfin hblk

end OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H1_R1
