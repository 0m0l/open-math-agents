import OMAReductions.R_oeis_a337136_R2

-- Reduction oeis-a337136.R2.H1.R1 of oeis-a337136.R2.H1.
-- Under the assumption that pair sums a(n-2) + a(n-1) are eventually odd (for all n >= N >= 3):
-- H1: a strictly alternates parity from N - 2 onward;
-- H2: every even term a(n) chosen under an odd pair sum has its half a(n) / 2 already present;
-- H3: no A337136 sequence can sustain eventually odd pair sums with both structural invariants.

namespace OMA.R_oeis_a337136_R2_H1_R1

open OMA.S_oeis_a337136 OMA.R_oeis_a337136_R2

/-- If all pair sums from `N ≥ 3` onward are odd, then `a` strictly alternates parity from `N - 2`. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA337136 a → ∀ N : ℕ, 3 ≤ N →
  (∀ n, N ≤ n → ¬ 2 ∣ a (n - 2) + a (n - 1)) →
  ∀ k : ℕ, a (N - 2 + 2 * k) % 2 = a (N - 2) % 2 ∧
    a (N - 2 + 2 * k + 1) % 2 ≠ a (N - 2) % 2

/-- Whenever `n ≥ 3`, the pair sum `a(n-2) + a(n-1)` is odd, and `a(n)` is even, the half `a(n) / 2`
must already have appeared at some earlier index `i ∈ [1, n)`. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA337136 a → ∀ n : ℕ, 3 ≤ n →
  ¬ 2 ∣ a (n - 2) + a (n - 1) → 2 ∣ a n →
  ∃ i ∈ Finset.Ico 1 n, a i = a n / 2

/-- No A337136 sequence has eventually odd pair sums while satisfying strict parity alternation
and the halving-predecessor invariant. -/
def H3 : Prop := ∀ a : ℕ → ℕ, IsA337136 a → ∀ N : ℕ, 3 ≤ N →
  (∀ n, N ≤ n → ¬ 2 ∣ a (n - 2) + a (n - 1)) →
  (∀ k : ℕ, a (N - 2 + 2 * k) % 2 = a (N - 2) % 2 ∧
    a (N - 2 + 2 * k + 1) % 2 ≠ a (N - 2) % 2) →
  (∀ n, N ≤ n → 2 ∣ a n → ∃ i ∈ Finset.Ico 1 n, a i = a n / 2) → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a337136_R2.H1 := by
  intro h1 h2 h3 a ha N
  by_contra hnone
  push Not at hnone
  let M : ℕ := max N 3
  have hM3 : 3 ≤ M := le_max_right N 3
  have hodd : ∀ n, M ≤ n → ¬ 2 ∣ a (n - 2) + a (n - 1) := by
    intro n hn
    exact hnone n (le_trans (le_max_left N 3) hn) (le_trans hM3 hn)
  exact h3 a ha M hM3 hodd (h1 a ha M hM3 hodd)
    (fun n hn hev => h2 a ha n (le_trans hM3 hn) (hodd n hn) hev)

end OMA.R_oeis_a337136_R2_H1_R1
