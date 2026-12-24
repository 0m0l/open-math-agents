import Mathlib

/-!
# Are the growth rates of the power sums of Stern's diatomic sequence the moments of a signed measure on [0, golden ratio]?

Source: https://arxiv.org/abs/1609.09842 (Problem 12, with Proposition 1 for the definition of
`μ_L`, in Section 9, Function whose moments are moments of the Stern's diatomic sequence)

From G. Alkauskas, Algebraic functions with Fermat property, eigenvalues of transfer operator and
Riemann zeros, and other open problems (2016, only revision v1), in the bounded variation
reading fixed by the Left to Solve community entry
https://lefttosolve.com/p/stern-diatomic-moments-moment-problem.

Let `a(n)` be Stern's diatomic sequence: `a(0) = 0`, `a(1) = 1`, and for `n ≥ 1`,
`a(2n) = a(n)`, `a(2n + 1) = a(n) + a(n + 1)`. Define the moments
`Q^(L)(N) = ∑_{n = 2^N + 1}^{2^(N+1)} a(n)^L` for `L ∈ ℕ₀`. For instance
`Q^(1)(N) = 3^N` and `Q^(2)(N) = (1/√17) (((5 + √17)/2)^(N+1) - ((5 - √17)/2)^(N+1))`.
Proposition 1 of the source: the sequence `Q^(L)(N)`, `N ∈ ℕ`, satisfies a linear recurrence,
and there exist a unique algebraic number `μ_L` (half of an algebraic integer) and a constant
`c_L` such that `Q^(L)(N) / 2^N ~ c_L μ_L^N` as `N → ∞`. So `μ_0 = 1`, `μ_1 = 3/2`,
`μ_2 = (5 + √17)/4` (Table 1 of the source continues with `μ_3 = 7/2`), and it is known that
`μ_L^(1/L)` is increasing, bounded, and tends to the golden ratio `φ = (1 + √5)/2`.

Problem 12 of the source asks: does there exist a function `p(x)` (analytic? continuous of
bounded variation? generalized, that is, a distribution?) such that
`∫_0^φ x^L dp(x) = μ_L` for all `L ≥ 0`? The community entry fixes the bounded variation
reading: does there exist a finite signed Borel measure `ν` on `[0, φ]` (equivalently, a
function `p` of bounded variation on `[0, φ]`) such that `∫_{[0, φ]} x^L dν(x) = μ_L` for all
`L ≥ 0`?

Conventions:
- The source asks a yes/no question and conjectures neither answer; `main` states the positive
  answer, the existence of `ν`.
- `ℕ` includes `0`. `L` ranges over all of `ℕ` (the source's `L ∈ ℕ₀`, `L ≥ 0`); `N` ranges
  over `ℕ`, and `N → ∞` is the filter `Filter.atTop` on `ℕ`.
- `stern` is `a`, defined by recursion on `n ≥ 2` through the parity of `n` (as in the merged
  statement oeis-a002487). `sternMoment L N` is `Q^(L)(N)`, the sum over
  `Finset.Icc (2 ^ N + 1) (2 ^ (N + 1))` (both ends included, `2^N` terms) of the natural power
  `a(n)^L`, with `a(n)^0 = 1`, so `Q^(0)(N) = 2^N` and `μ_0 = 1`.
- `μ_L` is not given a value through a limit or a choice: `IsSternGrowthRate L μ` says that
  `Q^(L)(N) / 2^N ~ c μ^N` as `N → ∞` for some real constant `c`, with `~` the Mathlib
  `Asymptotics.IsEquivalent` along `Filter.atTop` (`u - v = o(v)`, that is `u / v → 1` when
  `v` does not vanish). As `Q^(L)(N) ≥ 1`, this forces `c > 0` and `μ > 0` and determines `μ`
  (and `c`) uniquely, and by Proposition 1 it holds for `μ = μ_L`; so `IsSternGrowthRate L m`
  means exactly `m = μ_L`. (Proposition 1 holds for every `L`: `Q^(L)(N)` is `T^N (y^L)` at
  `(1, 1)`, where `T f (x, y) = f(x, x + y) + f(x + y, y)` acts on binary forms of degree `L`
  by an entrywise positive matrix, so Perron-Frobenius gives a simple dominant eigenvalue
  `2 μ_L` and `c_L > 0`.)
- A finite signed Borel measure on `[0, φ]` is a Mathlib `MeasureTheory.SignedMeasure` on the
  subtype `Set.Icc 0 Real.goldenRatio`: a real valued, hence finite, countably additive set
  function on its Borel sets (the subtype σ-algebra is the Borel σ-algebra of the subspace).
  The interval is closed, so atoms at `0` and at `φ` are allowed, as for a Riemann-Stieltjes
  integral `∫_0^φ x^L dp(x)` against a function `p` of bounded variation.
  `Real.goldenRatio` is `(1 + √5) / 2`.
- As in the entry, `p` need not be continuous (the source's option reads continuous of bounded
  variation), so `ν` may have atoms. Continuity would settle the question negatively at once:
  `a(n)` reaches the Fibonacci number `F_(N+2) ≥ φ^N` for some `2^N < n ≤ 2^(N+1)`, so
  `μ_L ≥ φ^L / 2`, while `μ_L / φ^L = ∫ (x / φ)^L dν(x) → ν({φ})` as `L → ∞`; so every solution
  `ν` has an atom of mass at least `1/2` at `φ`, which a continuous `p` cannot give.
- `∫_{[0, φ]} x^L dν(x)` is `∫ᵛ x, (x : ℝ) ^ L ∂<•ν`, the Mathlib integral against a signed
  measure (`MeasureTheory.VectorMeasure.integral` with the scalar multiplication pairing). The
  function `x ↦ x^L` is continuous and bounded by `φ^L` on `[0, φ]`, so it is integrable for the
  (finite) total variation of `ν` and the default value `0` for non-integrable functions never
  enters. Also `x^0 = 1` at every `x`, including `x = 0`, so the condition for `L = 0` is
  `ν([0, φ]) = μ_0 = 1`.

Not stated here: the other classes of functions `p` the source mentions (analytic `p`, or a
generalized function, that is a distribution); the facts that `μ_L` is algebraic, half of an
algebraic integer, and that `μ_L^(1/L)` increases to `φ` are background, not hypotheses.

Credit: @cenyejinxi
-/

namespace OMA.S_stern_diatomic_moments_moment_problem

/-- Stern's diatomic sequence `a(n)`: `a(0) = 0`, `a(1) = 1`, and for `n ≥ 1`,
`a(2n) = a(n)` and `a(2n + 1) = a(n) + a(n + 1)`. -/
def stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) =>
    if (n + 2) % 2 = 0 then stern ((n + 2) / 2)
    else stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1)
decreasing_by all_goals omega

/-- The moment `Q^(L)(N) = ∑_{n = 2^N + 1}^{2^(N+1)} a(n)^L` of the source. -/
def sternMoment (L N : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc (2 ^ N + 1) (2 ^ (N + 1)), stern n ^ L

/-- `μ` is the growth rate `μ_L` of Proposition 1 of the source: for some real constant `c`,
`Q^(L)(N) / 2^N ~ c μ^N` as `N → ∞`. Since `Q^(L)(N) ≥ 1`, at most one `μ` has this property. -/
def IsSternGrowthRate (L : ℕ) (μ : ℝ) : Prop :=
  ∃ c : ℝ, Asymptotics.IsEquivalent Filter.atTop
    (fun N : ℕ => (sternMoment L N : ℝ) / 2 ^ N) (fun N : ℕ => c * μ ^ N)

/-- There is a finite signed Borel measure `ν` on `[0, φ]` whose `L`-th moment
`∫_{[0, φ]} x^L dν(x)` is the growth rate `μ_L` for every `L ≥ 0`. -/
theorem main :
    ∃ ν : MeasureTheory.SignedMeasure (Set.Icc (0 : ℝ) Real.goldenRatio),
      ∀ L : ℕ, IsSternGrowthRate L (∫ᵛ x, (x : ℝ) ^ L ∂<•ν) := by
  sorry

end OMA.S_stern_diatomic_moments_moment_problem
