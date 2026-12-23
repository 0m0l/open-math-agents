import OMAReductions.R_oeis_a033932_R1

open OMA.S_oeis_a033932

lemma A033932S (n : ℕ) : 1 ≤ a n ∧ (n.factorial + a n).Prime := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n.factorial + 1)
  exact Nat.sInf_mem (s := {m | 1 ≤ m ∧ (n.factorial + m).Prime})
    ⟨p - n.factorial, by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩

lemma A033932B (n q : ℕ) (hq : q.Prime) (hqa : q ∣ a n) : n < q := by
  obtain ⟨h1, hp⟩ := A033932S n
  by_contra! hle
  have := (Nat.prime_dvd_prime_iff_eq hq hp).1 (dvd_add (Nat.dvd_factorial hq.pos hle) hqa)
  have := Nat.le_of_dvd (by omega) hqa
  have := Nat.factorial_pos n
  omega

theorem OMA.solution : OMA.R_oeis_a033932_R1.H1 := by
  refine ⟨fun n => (A033932S n).1, fun n _ => A033932B n, fun n h1 hnp => ?_⟩
  have := Nat.minFac_sq_le_self (by omega) hnp
  have : (n + 1) ^ 2 ≤ _ := Nat.pow_le_pow_left (A033932B n _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)) 2
  omega
