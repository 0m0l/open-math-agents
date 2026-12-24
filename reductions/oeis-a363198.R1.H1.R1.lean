import OMAReductions.R_oeis_a363198_R1

-- Reduction oeis-a363198.R1.H1.R1 of oeis-a363198.R1.H1.
-- Under the assumption that three-term sums f(n-1) + f(n-2) + f(n-3) are eventually odd (n >= N >= 4):
-- H1: f satisfies a strict period-3 parity lock and must be either eventually all-odd or
--     eventually period-3 (Even, Even, Odd);
-- H2: every even term f(n) chosen under an odd three-term sum has its half f(n) / 2 already present;
-- H3: no A363198 sequence can sustain eventually odd three-term sums with both structural invariants.

namespace OMA.R_oeis_a363198_R1_H1_R1

open OMA.S_oeis_a363198 OMA.R_oeis_a363198_R1

/-- If all three-term sums from `N ≥ 4` onward are odd, then `f` has period-3 parity from `N - 3`
and is either eventually all-odd or eventually period-3 `(Even, Even, Odd)`. -/
def H1 : Prop := ∀ f : ℕ → ℕ, IsA363198 f → ∀ N : ℕ, 4 ≤ N →
  (∀ n, N ≤ n → ¬ 2 ∣ f (n - 1) + f (n - 2) + f (n - 3)) →
  (∀ n, N ≤ n → f n % 2 = f (n - 3) % 2) ∧
  ((∀ n, N - 3 ≤ n → f n % 2 = 1) ∨
    ∃ r : ℕ, r < 3 ∧ ∀ n, N - 3 ≤ n → f n % 2 = if n % 3 = r then 1 else 0)

/-- Whenever `n ≥ 4`, the three-term sum `f(n-1) + f(n-2) + f(n-3)` is odd, and `f(n)` is even,
the half `f(n) / 2` must already have appeared at some earlier index `1 ≤ j < n`. -/
def H2 : Prop := ∀ f : ℕ → ℕ, IsA363198 f → ∀ n : ℕ, 4 ≤ n →
  ¬ 2 ∣ f (n - 1) + f (n - 2) + f (n - 3) → 2 ∣ f n →
  ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ f j = f n / 2

/-- No A363198 sequence has eventually odd three-term sums while satisfying the period-3 parity
dichotomy and the halving-predecessor invariant. -/
def H3 : Prop := ∀ f : ℕ → ℕ, IsA363198 f → ∀ N : ℕ, 4 ≤ N →
  (∀ n, N ≤ n → ¬ 2 ∣ f (n - 1) + f (n - 2) + f (n - 3)) →
  (∀ n, N ≤ n → f n % 2 = f (n - 3) % 2) →
  ((∀ n, N - 3 ≤ n → f n % 2 = 1) ∨
    ∃ r : ℕ, r < 3 ∧ ∀ n, N - 3 ≤ n → f n % 2 = if n % 3 = r then 1 else 0) →
  (∀ n, N ≤ n → 2 ∣ f n → ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ f j = f n / 2) → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a363198_R1.H1 := by
  intro h1 h2 h3 f hf N
  by_contra hnone
  push Not at hnone
  let M : ℕ := max N 4
  have hM4 : 4 ≤ M := le_max_right N 4
  have hodd : ∀ n, M ≤ n → ¬ 2 ∣ f (n - 1) + f (n - 2) + f (n - 3) := by
    intro n hn
    exact hnone n (le_trans (le_max_left N 4) hn)
  obtain ⟨hper, hdich⟩ := h1 f hf M hM4 hodd
  exact h3 f hf M hM4 hodd hper hdich
    (fun n hn hev => h2 f hf n (le_trans hM4 hn) (hodd n hn) hev)

end OMA.R_oeis_a363198_R1_H1_R1
