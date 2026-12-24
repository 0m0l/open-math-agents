import Mathlib

/-!
# Multiplicity of zeros of partial sums of the Dirichlet Eta function

Source: https://mathoverflow.net/questions/370509
Credit: @xor2k

The question (MathOverflow 370509) first asks whether a zero s_o = σ_o + i t_o of a partial sum
of the Dirichlet eta function is always simple, and then reformulates it as follows:
  substituting $t_o \log n = a_n$, we can reformulate in a slightly more general fashion:
  $$\sum_{n=1}^{K}\frac{(-1)^{n-1}\cos a_n}{n^{\sigma_o}} = 0 \;AND\;
    \sum_{n=1}^{K}\frac{(-1)^{n-1}\sin a_n}{n^{\sigma_o}} = 0$$
  would it also imply that it cannot be (let us consider $t_o \neq 0$)
  $$\sum_{n=1}^{K}\frac{(-1)^{n} a_n\cos a_n}{n^{\sigma_o}} = 0 \;AND\;
    \sum_{n=1}^{K}\frac{(-1)^{n} a_n\sin a_n}{n^{\sigma_o}} = 0 \; ?$$
  whereby $a_n$ is now simply defined as a monotonically increasing sequence of positive real
  numbers.

What is stated: this general reformulation, for every number of terms K at least 1, every real
exponent σ (the σ_o of the question) and every strictly increasing sequence of positive reals
a_1 < a_2 < ... : if the two cosine and sine sums of the first line vanish, then the two weighted
sums of the second line do not both vanish. The original question about the partial sums of the
eta function itself (where a_n = t_o log n) is not stated, and neither is the later remark of the
post about the two sine sums alone.

Reading choices:
* The sequence is indexed by n = 1, 2, ...; the Lean function `a : ℕ → ℝ` is only constrained
  at indices n ≥ 1 (its value at 0 plays no role). Monotonically increasing is read as strictly
  increasing, the stronger hypothesis, so the stated implication is the weaker reading.
* n^σ is the real power `(n : ℝ) ^ σ` with n ≥ 1; the sums run over `Finset.Icc 1 K`.
* K = 0 is excluded (all sums would be empty).
-/

namespace OMA.S_mo_370509

/-- The first cosine sum `∑_{n=1}^K (-1)^(n-1) cos(a_n) / n^σ`. -/
noncomputable def C1 (K : ℕ) (σ : ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (n - 1) * Real.cos (a n) / (n : ℝ) ^ σ

/-- The first sine sum `∑_{n=1}^K (-1)^(n-1) sin(a_n) / n^σ`. -/
noncomputable def S1 (K : ℕ) (σ : ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (n - 1) * Real.sin (a n) / (n : ℝ) ^ σ

/-- The weighted cosine sum `∑_{n=1}^K (-1)^n a_n cos(a_n) / n^σ`. -/
noncomputable def C2 (K : ℕ) (σ : ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 K, (-1 : ℝ) ^ n * a n * Real.cos (a n) / (n : ℝ) ^ σ

/-- The weighted sine sum `∑_{n=1}^K (-1)^n a_n sin(a_n) / n^σ`. -/
noncomputable def S2 (K : ℕ) (σ : ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 K, (-1 : ℝ) ^ n * a n * Real.sin (a n) / (n : ℝ) ^ σ

/-- If both sums of the first line vanish, the two weighted sums do not both vanish, for every
strictly increasing sequence of positive reals. -/
theorem main :
    ∀ (K : ℕ) (σ : ℝ) (a : ℕ → ℝ), 1 ≤ K →
      (∀ m n : ℕ, 1 ≤ m → m < n → a m < a n) → (∀ n : ℕ, 1 ≤ n → 0 < a n) →
      C1 K σ a = 0 → S1 K σ a = 0 → ¬ (C2 K σ a = 0 ∧ S2 K σ a = 0) := by
  sorry

end OMA.S_mo_370509
