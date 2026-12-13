import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The computation behind a counterexample to local equi-Lipschitzness of Lorentz distances

Source: arXiv:2606.21997, *Failure of local equi-Lipschitzness for families of Lorentz
distances to Cauchy surfaces*, the Example in `1+1` Minkowski space (null coordinates) with
`F(u) = u + u³/3`, which the paper gives as a counterexample to a lemma of Zhu, Wu and Cui.
For `s > 0` the squared time separation from the origin to the level set `Σₛ` is the maximum
over `u ≥ 0` of `f(u) = u(s - F(u))`; the paper finds a unique maximiser `uₛ`, characterised by
`s = 2uₛ + (4/3)uₛ³`, and shows that `h(Wₛ, Wₛ) = 1/(2(1 + uₛ²)) + (1 + uₛ²)/2` (with `Wₛ` the
unit tangent of the maximising segment) tends to infinity as `s → ∞`.
Credit: @yhay81

Stated here, for the real-variable computation: (a) for every `s > 0` there is exactly one
`a > 0` with `2a + 4a³/3 = s`; (b) for such `a` and every `u ≥ 0`,
`u(s - u - u³/3) ≤ a(s - a - a³/3)`, with equality only at `u = a`; (c) for every `M` there is
`S` such that `1/(2(1 + a²)) + (1 + a²)/2 ≥ M` whenever `s ≥ S` and `a` is the point of (a).

Not stated: the Lorentzian geometry (time separations, Cauchy surfaces, the temporal
function), the identification of `f` with the squared time separation and of the last
expression with `h(Wₛ, Wₛ)`, and the paper's main results.
-/

namespace OMA.S_arxiv_2606_21997

/-- The maximiser equation, the maximisation property, and the blow-up of `h(Wₛ, Wₛ)`. -/
theorem main :
    (∀ s : ℝ, 0 < s → ∃! a : ℝ, 0 < a ∧ 2 * a + 4 * a ^ 3 / 3 = s) ∧
    (∀ s a u : ℝ, 0 < s → 0 < a → 2 * a + 4 * a ^ 3 / 3 = s → 0 ≤ u →
      u * (s - u - u ^ 3 / 3) ≤ a * (s - a - a ^ 3 / 3) ∧
      (u * (s - u - u ^ 3 / 3) = a * (s - a - a ^ 3 / 3) → u = a)) ∧
    (∀ M : ℝ, ∃ S : ℝ, ∀ s a : ℝ, S ≤ s → 0 < a → 2 * a + 4 * a ^ 3 / 3 = s →
      M ≤ 1 / (2 * (1 + a ^ 2)) + (1 + a ^ 2) / 2) := by
  sorry

end OMA.S_arxiv_2606_21997
