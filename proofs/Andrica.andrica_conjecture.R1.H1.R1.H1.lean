import OMAReductions.R_Andrica_andrica_conjecture_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `Andrica.andrica_conjecture.R1.H1.R1.H1`

We prove:
1. For `2 ≤ x ≤ 9`, concrete primes `3, 7, 13, 23, 31, 43, 59, 73` witness
   `∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime`.
2. For `9 ≤ k` and `p ∈ (k * (k + 1), (k + 1) ^ 2)` with `p % 6 ∈ {1, 5}` and no prime
   divisor `q ∈ [5, k]`, `p` must be prime: if `¬ p.Prime`, then `q := p.minFac` is prime,
   satisfies `q ^ 2 ≤ p < (k + 1) ^ 2` (so `q ≤ k`), and cannot be `2` or `3` (since
   `p % 6 ∈ {1, 5}`), hence `5 ≤ q`, contradicting the sieve hypothesis.
-/

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H1_R1.H1 := by
  refine ⟨fun x _ _ => ?_, fun k p _ _ _ _ hs => ?_⟩
  · interval_cases x <;> decide
  · by_contra hn
    have := Nat.minFac_sq_le_self (by nlinarith) hn
    have hq := Nat.minFac_prime (show p ≠ 1 by nlinarith)
    have hd := Nat.minFac_dvd p
    have := hq.two_le
    generalize p.minFac = q at *
    refine hs q hq ?_ (by nlinarith) hd
    by_contra
    interval_cases q <;> omega
