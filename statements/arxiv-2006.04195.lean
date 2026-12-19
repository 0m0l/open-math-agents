import Mathlib

/-!
# The quadratic for invariant Einstein metrics on `SO(4n)/Sp(n)` has two real roots

Source: https://arxiv.org/abs/2006.04195, proof of Theorem `thm:main`, last step (Maciej
Bocheński and Aleksy Tralle, "On locally homogeneous pseudo-Riemannian compact Einstein
manifolds").
Credit: @yhay81

For `G = SO(4n)`, `n ≥ 2`, `K = Sp(n)Sp(1)`, `H = Sp(n)`, `L = Sp(1)`, the paper looks for
invariant Einstein metrics on `G/H` through the real roots of its polynomial (5) (Lemma
`lagrange`). With the coefficients of Lemma `lemma:poly`, the paper writes polynomial (5) in the
final form
`3(n-1)(2n^2-n+1) t^2 - 2(2n^2-n-1) ((3n^2-n+2)/n) t + (n+1)(2n^2-n-1)`
and says "One can compute that it has two real roots", which completes its proof.

That claim is stated here, for every natural number `n ≥ 2`, about this final form with real
coefficients: there are two different real roots `t₁ < t₂`. It is also stated that the smaller
root is positive (so both are), since the roots are used as ratios of metric parameters.

Not stated here: the Lie-theoretic reduction to this polynomial (Lemmas `lagrange` and
`lemma:poly`), Theorem `thm:main` itself and Conjecture `conj:einstein` of the paper.
-/

namespace OMA.S_arxiv_2006_04195

/-- The final form of polynomial (5) for `G = SO(4n)`, `H = Sp(n)`, `L = Sp(1)`. -/
noncomputable def P (n : ℕ) (t : ℝ) : ℝ :=
  3 * ((n : ℝ) - 1) * (2 * (n : ℝ) ^ 2 - n + 1) * t ^ 2
    - 2 * (2 * (n : ℝ) ^ 2 - n - 1) * ((3 * (n : ℝ) ^ 2 - n + 2) / n) * t
    + ((n : ℝ) + 1) * (2 * (n : ℝ) ^ 2 - n - 1)

/-- For every `n ≥ 2` the polynomial has two different real roots, both positive. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ P n t₁ = 0 ∧ P n t₂ = 0 := by
  sorry

end OMA.S_arxiv_2006_04195
