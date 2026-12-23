import Mathlib

/-!
Source: https://mathoverflow.net/questions/92417

Let `f_n` be a recurrent first-return law with `f_n ≈ n^(-(1 + α))`
for `0 < α < 1`. Write `f^{*k}` for the `k`-fold convolution and
`g_k(x) = ∑_{n ≥ 2k} f_n^{*k} exp(-x) x^n / n!`. The question asks
whether `g_k(x) ≈ k g_1(x)` when `k < x^α` and `g_k(x) = O(exp(-a x))`
for some `a > 0` when `x^α < k`.

The author clarifies that the lattice is immaterial. A law on the positive
integers can be realized by a Markov chain on the integers. At each
nonnegative state it either returns to zero with the prescribed conditional
return probability or advances by one.

Here `≈` means comparison up to positive constants. The bounds are uniform
in positive integers `k` as `x` tends to infinity in each strict region.
The convolution has one factor per summand, and the Poisson mixture keeps
the source's cutoff at `2k`.
-/

namespace OMA.S_mo_92417

/-- The coefficient at step `n` of the `k`-fold convolution. -/
noncomputable def convolution (f : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∑ j ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun j => (∑ i, (j i).val) = n), ∏ i, f (j i).val

/-- The Poisson mixture, starting at step `2 * k`. -/
noncomputable def g (f : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, let n := m + 2 * k
    convolution f k n * (Real.exp (-x) * (x ^ n / (n.factorial : ℝ)))

theorem main :
    ∀ (f : ℕ → ℝ) (α : ℝ), 0 < α → α < 1 →
    (∀ n, 0 ≤ f n) → f 0 = 0 → HasSum f 1 →
    (∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∃ N : ℕ,
      ∀ n ≥ N, l * (n : ℝ) ^ (-(1 + α)) ≤ f n ∧
        f n ≤ u * (n : ℝ) ^ (-(1 + α))) →
    (∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∃ X : ℝ, 0 ≤ X ∧
      ∀ (x : ℝ) (k : ℕ), X ≤ x → 0 < k → (k : ℝ) < x ^ α →
        l * (k : ℝ) * g f 1 x ≤ g f k x ∧ g f k x ≤ u * (k : ℝ) * g f 1 x) ∧
    (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∃ X : ℝ, 0 ≤ X ∧
      ∀ (x : ℝ) (k : ℕ), X ≤ x → 0 < k → x ^ α < (k : ℝ) →
        g f k x ≤ C * Real.exp (-a * x)) := by
  sorry

end OMA.S_mo_92417
