import Mathlib

/-!
# A local bound for the logarithmic derivative of the Riemann zeta function

Source: https://mathoverflow.net/questions/337774
The author's comments at https://mathoverflow.net/posts/337774/comments ask for
a local zero sum with logarithmic error, or a weaker estimate of that kind,
proved without the Weierstrass–Hadamard product.

We formalize the zeta case on each fixed strip `σ ≤ Re s ≤ 1` with `0 < σ ≤ 1`.
For every real height `t` with `|t| ≥ 3`, take all zeta zeros in the closed disk
centered at `3/2 + it` of radius `3/2 - 3σ/4`. This is a local window with
`|Im ρ - t| ≤ 3`, as allowed in the comments. If `s = x + it` is in the
strip and is not a zero, then
`ζ'(s)/ζ(s) = -1/(s-1) + ∑ρ mρ/(s-ρ) + O(log |t|)`.
Here `mρ` is the analytic multiplicity of the zero and the error constant
depends only on `σ`. The height restriction also excludes the pole at one.
-/

namespace OMA.S_mo_337774

noncomputable def stripPoint (x t : ℝ) : ℂ := (x : ℂ) + Complex.I * (t : ℂ)

theorem main :
    ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 3 ≤ |t| →
        ∃ Z : Finset ℂ,
          (∀ ρ : ℂ, ρ ∈ Z ↔
            riemannZeta ρ = 0 ∧ ‖ρ - stripPoint (3 / 2) t‖ ≤ 3 / 2 - 3 * σ / 4) ∧
          ∀ x : ℝ, σ ≤ x → x ≤ 1 → riemannZeta (stripPoint x t) ≠ 0 →
            ‖logDeriv riemannZeta (stripPoint x t) + 1 / (stripPoint x t - 1) -
              ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (stripPoint x t - ρ)‖ ≤
                C * Real.log |t| := by
  sorry

end OMA.S_mo_337774
