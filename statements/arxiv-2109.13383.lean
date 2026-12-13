import Mathlib

/-!
# The weights of the Calabi–Yau hypersurfaces built from Sylvester's sequence

Source: https://arxiv.org/abs/2109.13383, Proposition `cyex2` and its proof (Louis Esser, Burt
Totaro and Chengxi Wang, "Varieties of general type with doubly exponential asymptotics").

With Sylvester's sequence `s₀ = 2`, `s_{m+1} = s_m (s_m - 1) + 1`, and `t = s_{n-1}`, the
proposition takes, for a positive integer `n`, a hypersurface of degree `d = (t-1)(3t-4)²` in
`ℙ^{n+1}(d/s₀, …, d/s_{n-2}, a, b, c)` with `a = (t-1)(3t-4)`, `b = (t-1)(3t-5)`,
`c = 3t² - 9t + 7`. Its proof uses that `s₀, …, s_{n-2}` divide `d` ("all but the last two weights
divide the degree"), that the weights sum to the degree, `d/s₀ + ⋯ + d/s_{n-2} + a + b + c = d`
(so `X` is Calabi–Yau), and the statement claims `M = c > 2^{2^{n-1}}` for `n ≥ 2`.

Conventions. Everything is in `ℕ`; `c` is written `3t² + 7 - 9t`, which equals `3t² - 9t + 7`
without truncation since `3t² - 9t + 7 > 0` for all `t`; `t ≥ 2`, so the other subtractions do not
truncate either. `d / s_j` is natural-number division (exact by the first part).

Stated here: for `n ≥ 1`, (1) `s_j ∣ d` for every `j < n - 1`; (2) the weight identity; (3) for
`n ≥ 2`, `2^{2^{n-1}} < c`. Not stated: quasi-smoothness, the canonical singularities, the
vanishing of `H⁰(X, 𝒪_X(ℓ))` for `ℓ < M`, and the paper's conjectures (optimality of these
examples).
-/

namespace OMA.S_arxiv_2109_13383

/-- Sylvester's sequence `2, 3, 7, 43, …`. -/
def syl : ℕ → ℕ
  | 0 => 2
  | m + 1 => syl m * (syl m - 1) + 1

/-- `t = s_{n-1}`. -/
def t (n : ℕ) : ℕ := syl (n - 1)
/-- The degree `d = (t-1)(3t-4)²`. -/
def d (n : ℕ) : ℕ := (t n - 1) * (3 * t n - 4) ^ 2
/-- The weight `a = (t-1)(3t-4)`. -/
def a (n : ℕ) : ℕ := (t n - 1) * (3 * t n - 4)
/-- The weight `b = (t-1)(3t-5)`. -/
def b (n : ℕ) : ℕ := (t n - 1) * (3 * t n - 5)
/-- The weight `c = 3t² - 9t + 7`. -/
def c (n : ℕ) : ℕ := 3 * t n ^ 2 + 7 - 9 * t n

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∀ j < n - 1, syl j ∣ d n) ∧
    (∑ j ∈ Finset.range (n - 1), d n / syl j) + a n + b n + c n = d n ∧
    (2 ≤ n → 2 ^ (2 ^ (n - 1)) < c n) := by
  sorry

end OMA.S_arxiv_2109_13383
