import Mathlib

/-!
# Legendre sums of quadratic polynomials over short intervals

Source: https://arxiv.org/abs/1308.4803
Credit: @SkylerIreland

Let `(·/p)` denote the Legendre symbol. Is it true that there exist real constants `α, η, C` with
`0 < α < 1/2`, `0 < η` and `0 < C` such that for every prime `p`, every integer `H` with
`p^α ≤ H < p`, and all distinct `s₁, s₂ ∈ 𝔽_p`,
`|∑_{x=1}^{H} ((x + s₁)(x + s₂) / p)| ≤ C H p^(-η)`?
(Bourgain, Konyagin and Shparlinski, Section 4 of arXiv:1308.4803v2, whose implied constants are
absolute; without `C` the bound fails at `p = 7`, `H = 3`, `s₁ = 1`, `s₂ = 2`.)

The Legendre symbol of `a ∈ 𝔽_p` is `quadraticChar (ZMod p) a` (Mathlib's `legendreSym p a` is
defined as this value); `x + sᵢ` is computed in `𝔽_p = ZMod p`.
-/

namespace OMA.S_legendre_sums_of_quadratic_polynomials_over_short_intervals_p_0111

theorem main : ∃ α η C : ℝ, 0 < α ∧ α < 1 / 2 ∧ 0 < η ∧ 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime], ∀ H : ℕ, (p : ℝ) ^ α ≤ H → H < p →
      ∀ s₁ s₂ : ZMod p, s₁ ≠ s₂ →
        |((∑ x ∈ Finset.Icc 1 H,
            quadraticChar (ZMod p) (((x : ZMod p) + s₁) * ((x : ZMod p) + s₂)) : ℤ) : ℝ)| ≤
          C * H * (p : ℝ) ^ (-η) := by
  sorry

end OMA.S_legendre_sums_of_quadratic_polynomials_over_short_intervals_p_0111
