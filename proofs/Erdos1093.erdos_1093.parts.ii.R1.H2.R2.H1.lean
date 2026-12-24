import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R2

/-!
Write `k = k' + 1`. Pascal's rule and the trinomial revision give
`C(n, k) * (k * C(k - 1, i)) = C(n, i) * (n - i) * C(n - i - 1, k - 1 - i)`, so `n - i` divides
`C(n, k)` times the row weight. A smooth `n - i` is coprime to `C(n, k)` (each of its primes is at
most `k`, so divides `k!`, which is coprime to `C(n, k)`), hence divides the row weight. Conversely
the row weight divides `k!`, so every prime of a divisor of it is at most `k`.
-/

open Nat in
theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R2.H1 := by
  rintro (_ | k) n i _ hi hc
  · omega
  rw [Nat.add_sub_cancel]
  exact ⟨fun hs => Coprime.dvd_of_dvd_mul_left (coprime_of_dvd' fun p hp h1 h2 => hc ▸ Nat.dvd_gcd h2
      (hp.dvd_factorial.2 (le_of_lt_succ (mem_smoothNumbers'.1 hs p hp h1))))
    (by rw [add_one_mul_choose_eq, ← mul_assoc, choose_mul (by omega), mul_right_comm, choose_succ_right_eq]
        exact (dvd_mul_left _ _).mul_right _),
    fun h => mem_smoothNumbers'.2 fun p hp hd => lt_succ_of_le ((hp.dvd_factorial (n := k + 1)).1 (hd.trans
      (h.trans (mul_dvd_mul_left _ ⟨i ! * (k - i)!, by rw [← mul_assoc, choose_mul_factorial_mul_factorial (by omega)]⟩))))⟩
