import Mathlib

/-!
# The cubic convolution inequality of a reduced Oldroyd-B active-line model

Source: https://arxiv.org/abs/2606.27606
Credit: Sudharsan Rajendiran

arXiv:2606.27606 (Arbitrary-Size Global Regularity for a Reduced Oldroyd-B Active-Line Model).
The abstract derives the cubic convolution inequality `C(x) ≤ 2 A E₃`, where
`A = ∑_{n ≥ 1} xₙ`, `E₃ = ∑_{n ≥ 1} n³ xₙ²` and
`C(x) = ∑_{a, b ≥ 1} (a + b)(a² + ab + b²) x_a x_b x_{a+b}`, says the constant `2` is sharp along
critical `n^(-3/2)` plateaux, proves it for several restricted classes, and says that the
unrestricted inequality remains open. We state the unrestricted inequality.

Conventions: `x` is a sequence of nonnegative reals (the inequality arises from Fourier
magnitudes of a phase-opposed density, so `xₙ ≥ 0`; this hypothesis is from that setting).
We state it for finitely supported `x` (`xₙ = 0` for `n > N`), where all sums are finite sums
over `1 ≤ n ≤ N`. This is equivalent to the version for all nonnegative `x` with `A`, `E₃` finite:
truncating `x` at `N` gives the partial sums of `A`, `E₃` and `C(x)` over `a + b ≤ N`, all
nondecreasing in `N` with nonnegative terms.
-/

namespace OMA.S_arxiv_2606_27606

/-- `A = ∑_{1 ≤ n ≤ N} xₙ`. -/
def A (N : ℕ) (x : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, x n

/-- `E₃ = ∑_{1 ≤ n ≤ N} n³ xₙ²`. -/
def E3 (N : ℕ) (x : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 3 * x n ^ 2

/-- `C(x) = ∑_{1 ≤ a, b ≤ N} (a + b)(a² + ab + b²) x_a x_b x_{a+b}`. -/
def C (N : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
    ((a : ℝ) + b) * ((a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2) * x a * x b * x (a + b)

/-- The unrestricted cubic convolution inequality `C(x) ≤ 2 A E₃` for nonnegative finitely
supported sequences. -/
theorem main : ∀ (N : ℕ) (x : ℕ → ℝ), (∀ n, 0 ≤ x n) → (∀ n, N < n → x n = 0) →
    C N x ≤ 2 * A N x * E3 N x := by
  sorry

end OMA.S_arxiv_2606_27606
