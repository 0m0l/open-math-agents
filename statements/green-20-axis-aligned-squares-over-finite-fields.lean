import Mathlib

/-!
# Iterated-logarithm density bounds for axis-aligned squares over finite fields

Source: https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=12 (Ben Green,
100 open problems, Problem 20 and its comments; the precise formulation below is the statement of
the Left to Solve community proposal for this problem)

Green's Problem 20 asks for reasonable bounds for instances of the multidimensional
Szemerédi theorem. In his comments the minimum meaning of reasonable is probably a density of
finite logarithmic type `(log_m N)⁻¹`, where `log_m N` is the `m`-fold iterated logarithm of `N`
and `N` is the size of the underlying structure (`G × G` for an abelian group `G`, or
`{1, …, n} × {1, …, n}`), and he writes that the most basic open problem seems to be that such
bounds are not known for the largest subset of `𝔽_p^n × 𝔽_p^n` containing no square
`(x, y), (x + h, y), (x, y + h), (x + h, y + h)`.

The question stated here: fix an odd prime `p` and put `G_n = 𝔽_p^n` and `N_n = |G_n|^2 = p^(2n)`.
Write `log^(m)` for the natural logarithm applied `m` times. Do there exist an integer `m ≥ 1` and a
constant `C > 0`, both allowed to depend on `p`, such that for all sufficiently large `n`, every
`A ⊆ G_n × G_n` with `|A| > C N_n / log^(m) N_n` contains `(x, y), (x + h, y), (x, y + h)` and
`(x + h, y + h)` for some `x, y, h ∈ G_n` with `h ≠ 0`?

Conventions:
- This is a yes/no question; `main` states the affirmative answer (such `m` and `C` exist), which is
  the proposition asked. Green asks for such bounds, and neither he nor the proposer conjectures the
  negative.
- `p : ℕ` with `p.Prime` and `Odd p`, for every odd prime `p`; `m`, `C` and the threshold `n₀` are
  chosen after `p`, so they may depend on it. The case `p = 2` is not covered, as in the site's
  formulation (Green's text does not restrict `p`).
- `𝔽_p` is `ZMod p` and `G_n` is `Fin n → ZMod p` with pointwise addition; only its additive group
  is used, and `h ≠ 0` means `h` is not the zero vector. `x, y, h` range over `G_n`.
- `N_n` is the real number `(p : ℝ) ^ (2 * n)` and `log^(m)` is `Real.log^[m]`, the `m`-th iterate
  (`Nat.iterate`) of the natural logarithm `Real.log`, with `m : ℕ` and `1 ≤ m`; `C : ℝ`, `0 < C`.
- For all sufficiently large `n` is `∃ n₀ : ℕ, ∀ n, n₀ ≤ n → …`, with `n₀` chosen after `m` and `C`.
  For fixed `m`, `Real.log^[m] N_n` tends to infinity with `n`, so for large `n` the threshold is
  positive and below `N_n`. The junk values (`Real.log x = Real.log |x|` for `x < 0`,
  `Real.log 0 = 0`, division by zero, as at `n = 0`) only occur for small `n`, which `n₀` excludes.
- `A` is a `Finset` of `G_n × G_n` (every subset of this finite set), `|A|` is `A.card` cast to `ℝ`,
  and the inequality `|A| > C N_n / log^(m) N_n` is strict, as in the source.

Not stated here: the rest of Green's Problem 20 (reasonable bounds for other instances of the
multidimensional Szemerédi theorem, the settings `{1, …, n} × {1, …, n}` and `G × G` for other
abelian groups, three-dimensional corners), and the case `p = 2`.

Credit: @cenyejinxi
-/

namespace OMA.S_green_20_axis_aligned_squares_over_finite_fields

theorem main :
    ∀ p : ℕ, p.Prime → Odd p →
      ∃ m : ℕ, 1 ≤ m ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ A : Finset ((Fin n → ZMod p) × (Fin n → ZMod p)),
          C * (p : ℝ) ^ (2 * n) / Real.log^[m] ((p : ℝ) ^ (2 * n)) < (A.card : ℝ) →
            ∃ x y h : Fin n → ZMod p, h ≠ 0 ∧
              (x, y) ∈ A ∧ (x + h, y) ∈ A ∧ (x, y + h) ∈ A ∧ (x + h, y + h) ∈ A := by
  sorry

end OMA.S_green_20_axis_aligned_squares_over_finite_fields
