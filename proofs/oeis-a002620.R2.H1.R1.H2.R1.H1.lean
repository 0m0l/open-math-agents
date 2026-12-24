import OMAReductions.R_oeis_a002620_R2_H1_R1_H2_R1

/-!
Oppermann's conjecture for the band `449 < m ≤ 750`:
there is a prime `p` with `m * m < p < m * m + m`.

Idea: coprime-to-factorial primality, following @MMexicann (PR 260472).

* Primality criterion. Every candidate `q` in play satisfies
  `q < m * m + m < 751 ^ 2`. If such a `q > 1` were composite, its least
  prime factor `r` would satisfy `r ^ 2 ≤ q < 751 ^ 2`, so `r ≤ 750`, hence
  `r ∣ 750!`. So if `q` is coprime to `750!`, then `q` is prime.
  This replaces 300 separate primality proofs by one gcd test per candidate.

* One kernel computation (`check`). For each `m` in the band, search
  `q = m * m + d + 1` for `d = 0, 1, ..., m - 2` (exactly the integers
  strictly between `m * m` and `m * m + m`) until `gcd q 750! = 1`.
  The kernel evaluates `Nat.gcd` on binary big numbers, so this is fast,
  and no witness is written down: the search finds them.

* Glue: turn the witness `d` from `check` into the prime `p = m * m + d + 1`.
-/
theorem OMA.solution : OMA.R_oeis_a002620_R2_H1_R1_H2_R1.H1 := by
  -- The single finite computation: a candidate coprime to 750! exists.
  have check : ∀ m ≤ 750, 449 < m →
      ∃ d < m - 1, Nat.Coprime (m * m + d + 1) (Nat.factorial 750) := by
    decide +kernel
  intro m hlo hhi
  obtain ⟨d, hd, hcop⟩ := check m hhi hlo
  refine ⟨m * m + d + 1, ?_, by omega, by omega⟩
  -- Suppose the candidate is not prime and look at its least prime factor.
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  -- Its square is at most the candidate, which is below 751 ^ 2.
  have hmm : m * m ≤ 750 * 750 := Nat.mul_le_mul hhi hhi
  have hle : (m * m + d + 1).minFac ≤ 750 := by
    by_contra hbig
    have hpow : 751 ^ 2 ≤ (m * m + d + 1).minFac ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  -- So it divides both the candidate and 750!, contradicting coprimality.
  have hone := Nat.eq_one_of_dvd_coprimes hcop (Nat.minFac_dvd _)
    (Nat.dvd_factorial (Nat.minFac_pos _) hle)
  -- But the least prime factor of a number > 1 is not 1.
  have hbase := Nat.le_mul_self m
  exact (Nat.minFac_prime (by omega)).one_lt.ne' hone
