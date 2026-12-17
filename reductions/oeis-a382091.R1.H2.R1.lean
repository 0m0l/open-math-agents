import OMAReductions.R_oeis_a382091_R1

-- Reduction oeis-a382091.R1.H2.R1 of step oeis-a382091.R1.H2
-- Credit: @TheBeems

/-!
# A382091 via a bound on the ordinary prime race

Write B for the count of primes 1 modulo 4 minus the count of primes
3 modulo 4. Under a permanent omission, M counts introduced primes
awaiting release. Counting early multiples of six by crossings gives
a bound involving M at every point of a fixed earlier interval.
A positive Mellin transform then bounds B from above, in conflict
with the positive oscillation theorem of Littlewood.
-/

namespace OMA.R_oeis_a382091_R1_H2_R1

open OMA.S_oeis_a382091

/-- An omission forces a logarithmic saving against the earlier waiting count. -/
def H1 : Prop :=
  let B : ℕ → ℝ := fun n =>
    ∑ r ∈ Finset.range (n + 1),
      if Nat.Prime r ∧ r % 4 = 1 then (1 : ℝ)
      else if Nat.Prime r ∧ r % 4 = 3 then -1 else 0
  ∀ p : ℕ, Nat.Prime p → p % 4 = 3 →
    (¬ ∃ i : ℕ, 1 ≤ i ∧ a i = p) →
    ∃ M : ℕ → ℝ, (∀ n : ℕ, 0 ≤ M n ∧ M n ≤ (n : ℝ)) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ k : ℕ, 56 * n ≤ 100 * k → 100 * k ≤ 59 * n →
          (B n + M n) * Real.log (n : ℝ) ≤ C * (Real.sqrt (n : ℝ) + M k)

/-- A positive majorant and its Mellin transform bound the prime race. -/
def H2 : Prop :=
  let B : ℕ → ℝ := fun n =>
    ∑ r ∈ Finset.range (n + 1),
      if Nat.Prime r ∧ r % 4 = 1 then (1 : ℝ)
      else if Nat.Prime r ∧ r % 4 = 3 then -1 else 0
  ∀ M : ℕ → ℝ, (∀ n : ℕ, 0 ≤ M n ∧ M n ≤ (n : ℝ)) →
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ k : ℕ, 56 * n ≤ 100 * k → 100 * k ≤ 59 * n →
          (B n + M n) * Real.log (n : ℝ) ≤ C * (Real.sqrt (n : ℝ) + M k)) →
    ∃ A : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      B n * Real.log (n : ℝ) ≤ A * Real.sqrt (n : ℝ)

/-- The positive half of Littlewood's oscillation for the race modulo four. -/
def H3 : Prop :=
  let B : ℕ → ℝ := fun n =>
    ∑ r ∈ Finset.range (n + 1),
      if Nat.Prime r ∧ r % 4 = 1 then (1 : ℝ)
      else if Nat.Prime r ∧ r % 4 = 3 then -1 else 0
  ∀ A : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    A * Real.sqrt (n : ℝ) < B n * Real.log (n : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a382091_R1.H2 := by
  intro h1 h2 h3 p hp hmod
  by_contra hmiss
  obtain ⟨M, hM, hbound⟩ := h1 p hp hmod hmiss
  obtain ⟨A, N, hupper⟩ := h2 M hM hbound
  obtain ⟨n, hn, hlower⟩ := h3 A N
  exact (not_lt_of_ge (hupper n hn)) hlower

end OMA.R_oeis_a382091_R1_H2_R1

