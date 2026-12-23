import OMAStatements.S_oeis_a284641

-- Reduction oeis-a284641.R1 of A284641: Expansion of (Sum_{k>=0} x^(k^2*(k+1)^2/4))^12.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Write g(k) = k^2 (k+1)^2 / 4 for the squared triangular numbers, so g(k+1) = g(k) + (k+1)^3.

* H1, finite: every n ≤ 178091 is a sum of 12 values of g.
* H2, finite: every n with 178092 ≤ n ≤ 4000000 is a sum of 9 values of g
  (178091 is the largest number below 2 * 10^7 that needs ten of them).
* H3, open: every n > 14245912189077 is a sum of 12 values of g.

`main` closes the gap between 4 * 10^6 and 1.4 * 10^13 by a greedy ascent. If every number of
[L, U] is a sum of s values and K^3 + L ≤ U + 1, then the intervals [L + g(k), U + g(k)], k ≤ K,
overlap, so every number of [L, U + g(K)] is a sum of s + 1 values. Three rounds, with K = 156, 535
and 2746, go from 9 summands on [178092, 4000000] to 12 summands on [178092, 14245912189077]. The
second conjecture of the entry (at most 12 summands) follows from the first.
-/

namespace OMA.R_oeis_a284641_R1

/-- Finite part: every `n ≤ 178091` is a sum of 12 squared triangular numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 178091 →
    ∃ b : Fin 12 → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n

/-- Finite part: every `n` from 178092 to 4000000 is a sum of 9 squared triangular numbers. -/
def H2 : Prop :=
  ∀ n : ℕ, 178092 ≤ n → n ≤ 4000000 →
    ∃ b : Fin 9 → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n

/-- Open part: every `n > 14245912189077` is a sum of 12 squared triangular numbers. -/
def H3 : Prop :=
  ∀ n : ℕ, 14245912189077 < n →
    ∃ b : Fin 12 → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n

/-- Consecutive squared triangular numbers differ by a cube. -/
theorem g_succ (k : ℕ) :
    (k + 1) ^ 2 * (k + 1 + 1) ^ 2 / 4 = k ^ 2 * (k + 1) ^ 2 / 4 + (k + 1) ^ 3 := by
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
  have h1 : k ^ 2 * (k + 1) ^ 2 = 4 * t ^ 2 := by
    have e : k ^ 2 * (k + 1) ^ 2 = (k * (k + 1)) ^ 2 := by ring
    rw [e, ht]
    ring
  have h2 : (k + 1) ^ 2 * (k + 1 + 1) ^ 2 = 4 * (t ^ 2 + (k + 1) ^ 3) := by
    have e : (k + 1) ^ 2 * (k + 1 + 1) ^ 2 = (k * (k + 1) + 2 * (k + 1)) ^ 2 := by ring
    have e' : 4 * (t ^ 2 + (k + 1) ^ 3) = 4 * t ^ 2 + 4 * (k * (k + 1)) * (k + 1) + 4 * (k + 1) ^ 2 := by
      ring
    rw [e, e', ht]
    ring
  rw [h1, h2, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]

/-- One more summand. -/
theorem add_one {s m : ℕ} (k : ℕ)
    (h : ∃ b : Fin s → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = m) :
    ∃ b : Fin (s + 1) → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧
      ∑ i, b i = m + k ^ 2 * (k + 1) ^ 2 / 4 := by
  obtain ⟨b, hb, hs⟩ := h
  refine ⟨Fin.cons (k ^ 2 * (k + 1) ^ 2 / 4) b, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · exact ⟨k, by simp⟩
    · intro j
      simpa using hb j
  · rw [Fin.sum_univ_succ]
    simp [hs, add_comm]

/-- Greedy ascent: sums of `s` values on `[L, U]` give sums of `s + 1` values on `[L, U + g K]`
as long as `K ^ 3 + L ≤ U + 1`. -/
theorem ascent (s L U : ℕ)
    (h : ∀ n, L ≤ n → n ≤ U →
      ∃ b : Fin s → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n) :
    ∀ K : ℕ, K ^ 3 + L ≤ U + 1 → ∀ n, L ≤ n → n ≤ U + K ^ 2 * (K + 1) ^ 2 / 4 →
      ∃ b : Fin (s + 1) → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n := by
  intro K
  induction K with
  | zero =>
    intro _ n hL hU
    have h0 := add_one 0 (h n hL (by simpa using hU))
    simpa using h0
  | succ K ih =>
    intro hK n hL hU
    have hmono : K ^ 3 ≤ (K + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ K) 3
    by_cases hn : n ≤ U + K ^ 2 * (K + 1) ^ 2 / 4
    · exact ih (by omega) n hL hn
    · have hstep := add_one (m := n - (K + 1) ^ 2 * (K + 1 + 1) ^ 2 / 4) (K + 1)
        (h _ (by rw [g_succ]; omega) (by omega))
      have e : n - (K + 1) ^ 2 * (K + 1 + 1) ^ 2 / 4 + (K + 1) ^ 2 * (K + 1 + 1) ^ 2 / 4 = n := by
        rw [g_succ]
        omega
      rw [e] at hstep
      exact hstep

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a284641.main := by
  intro h1 h2 h3
  have h10 : ∀ n : ℕ, 178092 ≤ n → n ≤ 153964516 →
      ∃ b : Fin 10 → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n := by
    intro n hL hU
    exact ascent 9 178092 4000000 h2 156 (by norm_num) n hL (by norm_num; exact hU)
  have h11 : ∀ n : ℕ, 178092 ≤ n → n ≤ 20711788916 →
      ∃ b : Fin 11 → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n := by
    intro n hL hU
    exact ascent 10 178092 153964516 h10 535 (by norm_num) n hL (by norm_num; exact hU)
  have h12 : ∀ n : ℕ, 178092 ≤ n → n ≤ 14245912189077 →
      ∃ b : Fin 12 → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n := by
    intro n hL hU
    exact ascent 11 178092 20711788916 h11 2746 (by norm_num) n hL (by norm_num; exact hU)
  have all : ∀ n : ℕ, ∃ b : Fin 12 → ℕ,
      (∀ i, OMA.S_oeis_a284641.IsTriangularSquare (b i)) ∧ ∑ i, b i = n := by
    intro n
    rcases Nat.lt_or_ge n 178092 with h | h
    · exact h1 n (by omega)
    · rcases Nat.lt_or_ge 14245912189077 n with h' | h'
      · exact h3 n h'
      · exact h12 n h h'
  refine ⟨all, fun n => ?_⟩
  obtain ⟨b, hb, hs⟩ := all n
  exact ⟨12, b, le_rfl, hb, hs⟩

end OMA.R_oeis_a284641_R1
