import OMAReductions.R_oeis_a179295_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Prime.Factorial

-- Credit: @MMexicann
-- Sieve the input and candidate sum with gcd against 100 factorial.
-- In this range each composite has a prime factor at most 100.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_oeis_a179295_R1_H2_R1_H2_R1.H2 := by
  intro p hl hu hp
  have check : ∀ i < 3000, Nat.Coprime (3001+i) (Nat.factorial 100) →
      ∃ q ≤ 59, q.Prime ∧ (3001+i+q+1).Coprime (Nat.factorial 100) := by
    decide +kernel
  have h := check (p-3001) (by omega)
  rw [Nat.add_sub_of_le (show 3001 ≤ p from hl)] at h
  obtain ⟨q,hq,prime,hc⟩ := h (hp.coprime_factorial_of_lt (by omega))
  refine ⟨q,prime,?_⟩
  have t := (Nat.coprime_factorial_iff (show p+q+1 ≠ 1 by omega)).mp hc
  by_contra x
  have c : 101^2 ≤ p+q+1 :=
    (Nat.pow_le_pow_left t 2).trans (Nat.minFac_sq_le_self (by omega) x)
  omega
