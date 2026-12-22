import OMAReductions.R_oeis_a038711_R1
open Nat Finset

-- Step oeis-a038711.R1.H1: hypothesis H1 of reduction oeis-a038711.R1
-- Credit: @Value-DD
-- H1 := ∀ n m : ℕ, 1 ≤ n → IsLeastPrimeOffset n m → m = 1 ∨ m.Prime ∨ (nth Nat.Prime n) ^ 2 ≤ m

theorem OMA.solution : OMA.R_oeis_a038711_R1.H1 := by
  intro n m _hn h
  obtain ⟨hm1, hprime, _⟩ := h
  by_contra hcon
  push Not at hcon
  obtain ⟨hne1, hnp, hlt⟩ := hcon
  have hp : (minFac m).Prime := minFac_prime hne1
  have hsq : minFac m ^ 2 ≤ m := minFac_sq_le_self (by omega) hnp
  have hpq : minFac m < nth Nat.Prime n :=
    lt_of_pow_lt_pow_left₀ 2 (zero_le _) (lt_of_le_of_lt hsq hlt)
  have hcnt : count Nat.Prime (minFac m) < n := by
    have hmono := nth_strictMono infinite_setOfPred_prime
    rw [← hmono.lt_iff_lt, nth_count hp]
    exact hpq
  have hdvdP : minFac m ∣ OMA.S_oeis_a038711.primorial n := by
    unfold OMA.S_oeis_a038711.primorial
    have := dvd_prod_of_mem (fun i => nth Nat.Prime i) (mem_range.2 hcnt)
    rwa [nth_count hp] at this
  have hPpos : 0 < OMA.S_oeis_a038711.primorial n := by
    unfold OMA.S_oeis_a038711.primorial
    exact prod_pos (fun i _ => (prime_nth_prime i).pos)
  have hdvd : minFac m ∣ OMA.S_oeis_a038711.primorial n + m :=
    dvd_add hdvdP (minFac_dvd m)
  rcases (Nat.Prime.eq_one_or_self_of_dvd hprime _ hdvd) with h1 | h2
  · exact hp.one_lt.ne' h1
  · have := minFac_le (show 0 < m by omega)
    omega
