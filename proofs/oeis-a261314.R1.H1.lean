import OMAReductions.R_oeis_a261314_R1

/-!
Chayim Lowen, Rocket Sequence 34, https://oeis.org/A261314.
The permutation is Amarnath Murthy's https://oeis.org/A073846.
Statement by Sudharsan Rajendiran. Reduction by @science-prince, PR 301325.

The output tells us the parity of the input. In each parity class the
enumeration is strictly increasing, so its index recovers the input.
This proves H1 only. A return to 34 is the separate question H2.
-/

open OMA.S_oeis_a261314

private theorem manyNonprimes :
    (Set.ofPred (fun k : ℕ => 0 < k ∧ ¬ k.Prime)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  have hm : 2 * (b + 2) ∈ Set.ofPred (fun k : ℕ => 0 < k ∧ ¬ k.Prime) :=
    ⟨by omega, Nat.not_prime_of_dvd_of_lt (dvd_mul_right 2 _) le_rfl (by omega)⟩
  exact (show b < 2 * (b + 2) by omega).not_ge (hb hm)

theorem OMA.solution : OMA.R_oeis_a261314_R1.H1 := by
  have hp : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hq := Nat.nth_mem_of_infinite manyNonprimes
  constructor
  · intro x hx y hy h
    change 1 ≤ x at hx
    change 1 ≤ y at hy
    unfold f at h
    split_ifs at h with ex ey ey
    · have := Nat.nth_injective hp h
      omega
    · exact ((hq ((y + 1) / 2 - 1)).2 (h ▸ Nat.prime_nth_prime _)).elim
    · exact ((hq ((x + 1) / 2 - 1)).2 (h.symm ▸ Nat.prime_nth_prime _)).elim
    · have := Nat.nth_injective manyNonprimes h
      omega
  · intro n
    cases n with
    | zero => exact (by decide : 1 ≤ (34 : ℕ))
    | succ n =>
      unfold a
      rw [Function.iterate_succ_apply']
      unfold f
      split
      · exact (Nat.prime_nth_prime _).pos
      · exact (hq _).1
