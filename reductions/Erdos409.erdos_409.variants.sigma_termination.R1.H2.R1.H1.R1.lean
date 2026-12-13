import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R1.H2.R1.H1.R1 of step
--   Erdos409.erdos_409.variants.sigma_termination.R1.H2.R1.H1
-- Credit: lead sw-16q.11.2
-- Builds on the parent reduction reductions/Erdos409.erdos_409.variants.sigma_termination.R1.H2.R1.lean
-- (same `F m = σ m - 1` orbit, its `odd_next`/`square_part` parity dichotomy), whose `H1`
-- (all odd n > 128) is strictly weakened here to the two tail statements H1, H2 below.

/-!
# Reduction of the large-odd-start step: the verified window `128 < n ≤ 512`

Step `Erdos409.erdos_409.variants.sigma_termination.R1.H2.R1.H1` asks that the orbit
`m ↦ σ(m) - 1` starting from every odd `n > 128` be bounded, i.e. eventually reaches a
prime, which is a fixed point of the map.

This file **proves the window `128 < n ≤ 512` outright** by a kernel computation of the
orbit: for each of the 192 odd `n` in the window, `(σ(m)-1)^[j] n` is prime for some
`j ≤ 11`. The maximum, 11 iterations, is attained only at `n = 441`, whose orbit reaches
the prime `6719`. Once a prime `p` is reached the orbit is constantly `p`, since
`σ(p) - 1 = p`, so the orbit is bounded.

What remains (`H1`) is the same statement restricted to the **tail** `512 < n` (odd).
That is strictly weaker than the parent step, whose hypothesis is only `128 < n`: the
whole window below 512 is discharged here, not assumed.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H1_R1

open Finset Function

/-- The open odd tail away from squares: for odd non-square `n > 512`, `σ n` is even, so the
orbit stays in the odd class after one step; this is the parity-stable part of the tail. -/
def H1 : Prop :=
  ∀ n : ℕ, 512 < n → Odd n → ¬ IsSquare n → ∃ B : ℕ, ∀ i : ℕ,
    (fun m => (∑ d ∈ m.divisors, d) - 1)^[i] n ≤ B

/-- The open odd tail on squares: for an odd square `n > 512` the divisor sum is odd, so the
next iterate is even and the even-case analysis of the parent reduction applies to it. -/
def H2 : Prop :=
  ∀ n : ℕ, 512 < n → Odd n → IsSquare n → ∃ B : ℕ, ∀ i : ℕ,
    (fun m => (∑ d ∈ m.divisors, d) - 1)^[i] n ≤ B

private def F (n : ℕ) : ℕ := (∑ d ∈ n.divisors, d) - 1

private def step (n : ℕ) : ℕ :=
  if n = 0 then 0
  else (∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j) - 1

private theorem step_eq : step = F := by
  funext n
  by_cases h : n = 0
  · simp [h, step, F]
  · rw [step, if_neg h, F, Nat.sum_divisors h]

private theorem prime_fixed {p : ℕ} (hp : p.Prime) : F p = p := by
  rw [F, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  omega

private theorem bounded_preimage {n : ℕ} (h : ∃ B : ℕ, ∀ i, F^[i] (F n) ≤ B) :
    ∃ B : ℕ, ∀ i, F^[i] n ≤ B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨max n B, ?_⟩
  intro i
  cases i with
  | zero => exact le_max_left _ _
  | succ i =>
    rw [iterate_succ_apply]
    exact (hB i).trans (le_max_right _ _)

private theorem bounded_of_prime_iterate {k n : ℕ} (h : (F^[k] n).Prime) :
    ∃ B : ℕ, ∀ i, F^[i] n ≤ B := by
  induction k generalizing n with
  | zero =>
    change n.Prime at h
    exact ⟨n, fun i => (iterate_fixed (prime_fixed h) i).le⟩
  | succ k ih =>
    rw [iterate_succ_apply] at h
    exact bounded_preimage (ih h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem table (i : Fin 192) : ∃ j : Fin 12, (step^[j.val] (129 + 2 * i.val)).Prime := by
  fin_cases i <;> decide +kernel

/-- The window `128 < n ≤ 512` (odd) is verified: the orbit reaches a prime in ≤ 11 steps. -/
private theorem window (n : ℕ) (hn : 128 < n) (hle : n ≤ 512) (hodd : Odd n) :
    ∃ B : ℕ, ∀ i : ℕ, F^[i] n ≤ B := by
  obtain ⟨t, rfl⟩ := hodd
  have ht : 64 ≤ t := by omega
  have ht2 : t < 256 := by omega
  obtain ⟨j, hp⟩ := table ⟨t - 64, by omega⟩
  have h129 : 129 + 2 * (t - 64) = 2 * t + 1 := by omega
  rw [h129] at hp
  rw [step_eq] at hp
  exact bounded_of_prime_iterate hp

theorem main : H1 → H2 →
    OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1.H1 := by
  intro hnonsquare hsquare n hn hodd
  by_cases hle : n ≤ 512
  · exact window n hn hle hodd
  · by_cases hs : IsSquare n
    · exact hsquare n (by omega) hodd hs
    · exact hnonsquare n (by omega) hodd hs

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H1_R1
