import Mathlib

/-!
# Moments of iterated Kumaraswamy distributions

Source: https://mathoverflow.net/questions/77777
Credit: @pankajarm

Question: the Kumaraswamy distribution has CDF `F(x; a, b) = 1 - (1 - x^a)^b` on `[0, 1]`.
What can be said about the iterates `F_i = 1 - (1 - F_{i-1}^a)^b`?  In the comments the asker
makes this precise: compute and compare the mean and the variance of `X_i ∼ F_i` at successive
iterations, ideally a formula for `E X_i`, more realistically proofs that the mean or variance
decreases or increases in `i` under constraints on `a` and `b`.

What is formalized (for shape parameters `a, b > 0`):
1. The law of `X_n` is a probability measure whose CDF on `[0, 1]` is the `n`-fold iterate
   `F^[n]` (so `X_0` is uniform and `X_1` is Kumaraswamy).  Every raw moment `E X_n^p` is
   computed by an explicit finite sum of quantile values, `S_N = (1/N) Σ_{i<N} (Q^[n](i/N))^p`,
   with `S_N ≤ E X_n^p ≤ S_N + 1/N`, and the variance is within `2/N` of `S_N(2) - S_N(1)^2`.
2. Mean (indeed every raw moment) is monotone in `n` when `a` and `b` lie on opposite sides
   of `1`: non-increasing for `a ≤ 1 ≤ b`, non-decreasing for `b ≤ 1 ≤ a`.
3. For `b = 1` (`F(x) = x^a`): `E X_n^p = a^n / (a^n + p)`,
   `Var X_n = a^n / ((1 + a^n)^2 (2 + a^n))`, and `Var X_n ≤ Var X_{n+1}` holds exactly when
   `(a - 1)(2 - a^(2n+1) (4 + a^n (1 + a))) ≥ 0`.
4. The variance is not monotone in `n` in general: for all `(a, b)` near `(4/5, 1)` the variance
   strictly increases from `n = 1` to `n = 2` and strictly decreases from `n = 2` to `n = 3`.

Reading choices:
* `F_0(x) = x` (uniform), so `F_n = F^[n]`, the `n`-fold composition of `F(·; a, b)`.
* The law of `X_n` is realised as the image of the uniform distribution on `[0, 1]` under the
  `n`-fold iterate of the quantile function `Q(u) = (1 - (1 - u)^(1/b))^(1/a)` (inverse of `F`);
  item 1 confirms its CDF is `F^[n]`, which determines it.  Raw moments are integrals against
  this law.
-/

namespace OMA.S_mo_77777

open MeasureTheory Set Filter Topology

/-- The Kumaraswamy CDF `x ↦ 1 - (1 - x^a)^b` (used on `[0, 1]`). -/
noncomputable def kumCDF (a b x : ℝ) : ℝ := 1 - (1 - x ^ a) ^ b

/-- Its quantile function `u ↦ (1 - (1 - u)^(1/b))^(1/a)`, the inverse of `kumCDF a b` on
`[0, 1]`. -/
noncomputable def kumQuantile (a b u : ℝ) : ℝ := (1 - (1 - u) ^ b⁻¹) ^ a⁻¹

/-- The law of the `n`-th iterate: the uniform distribution on `[0, 1]` pushed forward by the
`n`-fold iterated quantile function. -/
noncomputable def iterLaw (a b : ℝ) (n : ℕ) : Measure ℝ :=
  (volume.restrict (Icc (0 : ℝ) 1)).map (kumQuantile a b)^[n]

/-- The raw moment `E X_n^p`. -/
noncomputable def rawMoment (a b : ℝ) (n p : ℕ) : ℝ := ∫ x, x ^ p ∂iterLaw a b n

/-- The variance `Var X_n`. -/
noncomputable def variance (a b : ℝ) (n : ℕ) : ℝ := rawMoment a b n 2 - rawMoment a b n 1 ^ 2

/-- The finite approximation `(1/N) Σ_{i<N} (Q^[n](i/N))^p` of `E X_n^p`. -/
noncomputable def quantileSum (a b : ℝ) (n p N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N, ((kumQuantile a b)^[n] ((i : ℝ) / N)) ^ p) / N

theorem main :
    (∀ a b : ℝ, 0 < a → 0 < b → ∀ n : ℕ,
      IsProbabilityMeasure (iterLaw a b n) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (iterLaw a b n).real (Iic x) = (kumCDF a b)^[n] x) ∧
      ∀ N : ℕ, 0 < N →
        (∀ p : ℕ, quantileSum a b n p N ≤ rawMoment a b n p ∧
          rawMoment a b n p ≤ quantileSum a b n p N + 1 / N) ∧
        |variance a b n - (quantileSum a b n 2 N - quantileSum a b n 1 N ^ 2)| ≤ 2 / N) ∧
    (∀ a b : ℝ, 0 < a → 0 < b → a ≤ 1 → 1 ≤ b → ∀ p : ℕ,
      Antitone fun n => rawMoment a b n p) ∧
    (∀ a b : ℝ, 0 < a → 0 < b → 1 ≤ a → b ≤ 1 → ∀ p : ℕ,
      Monotone fun n => rawMoment a b n p) ∧
    (∀ a : ℝ, 0 < a → ∀ n : ℕ,
      (∀ p : ℕ, rawMoment a 1 n p = a ^ n / (a ^ n + p)) ∧
      variance a 1 n = a ^ n / ((1 + a ^ n) ^ 2 * (2 + a ^ n)) ∧
      (variance a 1 n ≤ variance a 1 (n + 1) ↔
        0 ≤ (a - 1) * (2 - a ^ (2 * n + 1) * (4 + a ^ n * (1 + a))))) ∧
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((4 / 5 : ℝ), (1 : ℝ)),
      variance z.1 z.2 1 < variance z.1 z.2 2 ∧ variance z.1 z.2 3 < variance z.1 z.2 2 := by
  sorry

end OMA.S_mo_77777
