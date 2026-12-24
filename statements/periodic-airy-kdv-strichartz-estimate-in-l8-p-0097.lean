import Mathlib

/-!
# Periodic Airy (KdV) Strichartz estimate in L⁸

Source: https://doi.org/10.1007/BF01895688
Credit: @SkylerIreland

For an integer `N ≥ 1`, coefficients `b = (b_1, …, b_N) ∈ ℂ^N` and `(x, y) ∈ [0, 1]²`, define the
periodic Airy evolution with frequencies `1, …, N` by `F_{N,b}(x, y) = ∑_{n=1}^N b_n e^{2πi(nx + n³y)}`.

Is it true that for every real `ε > 0` there is a constant `C_ε > 0`, independent of `N` and `b`,
such that for every `N ≥ 1` and every `b ∈ ℂ^N`,
`∫_{[0,1]²} |F_{N,b}(x, y)|⁸ dx dy ≤ C_ε N^ε (∑_{n=1}^N |b_n|²)⁴`?
This is the eighth-moment (periodic `L⁸` Airy/KdV Strichartz) estimate with at most an `N^ε` loss.

The coefficients are the values `b 1, …, b N` of a function `b : ℕ → ℂ`; the integral over
`[0, 1]²` is written as an iterated integral of the continuous integrand.
-/

namespace OMA.S_periodic_airy_kdv_strichartz_estimate_in_l8_p_0097

/-- `F N b x y = ∑_{n=1}^N b_n e^{2πi(n x + n³ y)}`. -/
noncomputable def F (N : ℕ) (b : ℕ → ℂ) (x y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    b n * Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 3 * (y : ℂ)))

theorem main : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ b : ℕ → ℂ,
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖F N b x y‖ ^ 8) ≤
      C * (N : ℝ) ^ ε * (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) ^ 4 := by
  sorry

end OMA.S_periodic_airy_kdv_strichartz_estimate_in_l8_p_0097
