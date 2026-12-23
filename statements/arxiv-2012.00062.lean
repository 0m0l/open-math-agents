import Mathlib

/-!
# Simplified formula for the q-series G¹(q)

Source: https://arxiv.org/abs/2012.00062, Proposition (label `prop.G`), equations `(Gm0)` and
`(GGformula)` (Stavros Garoufalidis, Jie Gu, and Marcos Mariño, "Peacock patterns and resurgence
in complex Chern-Simons theory")

Claim: For every complex number `q` with `|q| < 1`,
`G¹(q) = ∑_{n=0}^∞ (-1)^n q^{n(n+1)/2} / (q; q)_n^2 · (6n + 1)`,
where `(q; q)_n = ∏_{j=1}^n (1 - q^j)`, `E₁(q) = 1 - 4 ∑_{s=1}^∞ q^s / (1 - q^s)`, and
`G¹(q) = ∑_{n=0}^∞ (-1)^n q^{n(n+1)/2} / (q; q)_n^2 · (E₁(q) + 2 ∑_{j=1}^n (1 + q^j) / (1 - q^j))`.

Conventions:
- Infinite sums are Mathlib `tsum` (`∑'`); since all series converge absolutely for `‖q‖ < 1`,
  `tsum` agrees with the classical limit of partial sums.
- At `q = 0`, `qPochhammer 0 n = 1`, `eisensteinE1 0 = 1`, and only the `n = 0` term contributes,
  giving `1 = 1`.
- Finite products and sums over `1, …, n` are written via `Finset.range n` with index `j + 1`,
  and infinite sums over `1, 2, …` via `∑' s : ℕ` with index `s + 1`.

Not stated here: resurgence and Stokes automorphisms, knot state-integrals, holomorphic blocks,
q-holonomic annihilating ideals, and the extension of `G¹` to `|q| > 1`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2012_00062

/-- The finite q-Pochhammer symbol `(q; q)_n = ∏_{j=1}^n (1 - q^j)`. -/
def qPochhammer (q : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - q ^ (j + 1))

/-- The weight-1 Eisenstein series `E₁(q) = 1 - 4 ∑_{s=1}^∞ q^s / (1 - q^s)` for `‖q‖ < 1`. -/
noncomputable def eisensteinE1 (q : ℂ) : ℂ :=
  1 - 4 * ∑' s : ℕ, q ^ (s + 1) / (1 - q ^ (s + 1))

/-- The q-series `G¹(q)` appearing in the state-integral factorization of the figure-eight knot. -/
noncomputable def G1 (q : ℂ) : ℂ :=
  ∑' n : ℕ,
    (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 *
      (eisensteinE1 q + 2 * ∑ j ∈ Finset.range n, (1 + q ^ (j + 1)) / (1 - q ^ (j + 1)))

/-- For every `q : ℂ` with `‖q‖ < 1`, `G¹(q)` simplifies to
`∑_{n=0}^∞ (-1)^n q^{n(n+1)/2} / (q; q)_n^2 · (6n + 1)`. -/
theorem main :
    ∀ q : ℂ, ‖q‖ < 1 →
      G1 q = ∑' n : ℕ,
        (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 *
          (6 * (n : ℂ) + 1) := by
  sorry

end OMA.S_arxiv_2012_00062
