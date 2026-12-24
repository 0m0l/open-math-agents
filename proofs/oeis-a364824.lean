import OMAStatements.S_oeis_a364824

open OMA.S_oeis_a364824 in
theorem OMA.solution : type_of% @OMA.S_oeis_a364824.main := by
  intro h n
  have hp p : p + 1 < nextPrime p ∧ (nextPrime p).Prime := ⟨Nat.le_nth_count Nat.infinite_setOfPred_prime _, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩
  have pos n : 0 < prefixProduct n := by
    induction n with
    | zero => exact one_pos
    | succ n ih => exact Nat.mul_pos ih (h n).pos
  have dvd {i n} (hi : i < n) : term i ∣ prefixProduct n := by
    induction n with
    | zero => omega
    | succ n ih => rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl; exacts [dvd_mul_of_dvd_left (ih hi) _, dvd_mul_left _ _]
  have ne {i j} (hij : i < j) (e : term i = term j) : False := by
    have := (hp (prefixProduct j)).1
    have := (Nat.prime_dvd_prime_iff_eq (h j) (hp _).2).1 (by rw [show nextPrime (prefixProduct j) = prefixProduct j + term j by unfold term; omega]; exact dvd_add (e ▸ dvd hij) dvd_rfl)
    unfold term at this
    have := pos j
    omega
  have e : Nat.nth Nat.Prime (primeRank n - 1) = term n := by simpa [primeRank] using Nat.nth_count (h n)
  have hex : ∃ i, term i = Nat.nth Nat.Prime (primeRank n - 1) := ⟨n, e.symm⟩
  rw [position, dif_pos hex, (Nat.find_eq_iff hex).2 ⟨e.symm, fun m hm he => ne hm (he.trans e)⟩]
