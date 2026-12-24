import FormalConjectures.Wikipedia.MaximalPrimeGap

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/300558
-- Infinitely many distinct record values; simplified factorial gap construction.
open MaximalPrimeGap Nat

theorem OMA.solution : type_of% @MaximalPrimeGap.infinite_maximalPrimeGapIndex := by
  apply Set.Infinite.of_image (f := primeGap)
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  let x := (M + 1)!
  let c := count Nat.Prime (x + 2)
  let p := nth Nat.Prime c
  have hx := factorial_pos (M + 1)
  have hc : 0 < c := (by decide : 0 < count Nat.Prime 3).trans_le (count_monotone _ (by omega))
  have hl : nth Nat.Prime (c - 1) < x + 2 := nth_lt_of_lt_count (by omega)
  have hu : x + 2 ≤ p := le_nth_count infinite_setOfPred_prime _
  have h : ∃ n, M < primeGap n := by
    use c - 1
    rw [primeGap, show c - 1 + 1 = c by omega]
    change M < p - nth Nat.Prime (c - 1)
    by_contra! e
    let d := p - x
    have hd : d ∣ p := by
      rw [show p = x + d by omega]
      exact (dvd_factorial (by omega) (by omega)).add dvd_rfl
    rcases (prime_nth_prime c).eq_one_or_self_of_dvd d hd with e' | e' <;> omega
  exact ⟨_, ⟨_, fun m hm => (not_lt.mp (Nat.find_min h hm)).trans_lt (Nat.find_spec h), rfl⟩, Nat.find_spec h⟩
