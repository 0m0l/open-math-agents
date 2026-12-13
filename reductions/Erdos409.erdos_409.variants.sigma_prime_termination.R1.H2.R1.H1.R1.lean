import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1

-- Reduction Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H1.R1 of step
--   Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H1
-- Credit: lead sw-16q.11.2
-- Builds on the parent reduction
--   reductions/Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.lean
-- (same `F m = σ m - 1` orbit and the same odd/even parity dichotomy), whose `H1`
-- (all odd n > 300) is strictly weakened here to the two tail statements H1, H2 below.
-- The `step`/`step_eq` orbit helper and the block/offset kernel-table pattern are reused
-- (the former verbatim, the latter adapted to the 301..511 window) from the earlier step
-- proof proofs/Erdos409.erdos_409.variants.sigma_prime_termination.R1.H1.lean.

/-!
# The verified odd window `300 < n ≤ 512` of the σ-orbit problem

The parent step asks that every odd `n > 300` reach a prime under `m ↦ σ(m) - 1`.

This file proves the window `300 < n ≤ 512` outright by a kernel computation of the orbit:
for each of the 106 odd `n` in the window there is `j ≤ 11` with `(σ(m)-1)^[j] n` prime
(the maximum 11 is attained at `n = 441`, whose orbit ends at the prime `6719`), and it
reduces the parent step to the two tails `n > 512`, split by whether `n` is a square.

The split is the parity dichotomy already used by the parent reduction: for an odd
non-square `n` the divisor sum `σ n` is even, so `σ n - 1` is odd and the orbit stays in
the odd class; for an odd square `n` the divisor sum is odd, so the next iterate is even
and the parent's even-case analysis applies to it.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R1

open Finset

/-- The open odd tail away from squares. -/
def H1 : Prop := ∀ n : ℕ, 512 < n → Odd n → ¬ IsSquare n →
  ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

/-- The open odd tail on squares. -/
def H2 : Prop := ∀ n : ℕ, 512 < n → Odd n → IsSquare n →
  ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

private def step (n : ℕ) : ℕ :=
  if n = 0 then 0
  else (∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j) - 1

private theorem step_eq : step = fun n => ArithmeticFunction.sigma 1 n - 1 := by
  funext n
  by_cases h : n = 0
  · simp [h, step]
  · rw [step, if_neg h, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem table (i : Fin 106) : ∃ j : Fin 12, (step^[j.val] (301 + 2 * i.val)).Prime := by
  fin_cases i <;> decide +kernel

/-- The window `300 < n ≤ 512` (odd) reaches a prime in at most 11 steps. -/
private theorem window (n : ℕ) (h300 : 300 < n) (h512 : n ≤ 512) (hodd : Odd n) :
    ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime := by
  obtain ⟨t, rfl⟩ := hodd
  have ht : 150 ≤ t := by omega
  have ht2 : t < 256 := by omega
  obtain ⟨j, hp⟩ := table ⟨t - 150, by omega⟩
  have h301 : 301 + 2 * (t - 150) = 2 * t + 1 := by omega
  rw [h301] at hp
  rw [step_eq] at hp
  exact ⟨j.val, hp⟩

theorem main : H1 → H2 →
    OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1.H1 := by
  intro hnonsquare hsquare n hn hodd
  by_cases h512 : n ≤ 512
  · exact window n hn h512 hodd
  · by_cases hs : IsSquare n
    · exact hsquare n (by omega) hodd hs
    · exact hnonsquare n (by omega) hodd hs

end OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R1
