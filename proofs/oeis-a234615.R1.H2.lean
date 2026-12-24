import OMAReductions.R_oeis_a234615_R1

-- Credit: @damred
open OMA.S_oeis_a234615

-- One witness k for each n = 8,...,36. Only the primes from 3 to 13 are needed.
private def witness (i : ℕ) : ℕ :=
  [2,4,3,4,3,2,4,4,3,2,2,2,5,3,2,3,2,4,2,2,6,3,3,3,2,3,2,2,2][i]?.getD 0

private def smallPrime (k : ℕ) : ℕ := [0,2,3,5,7,11,13][k]?.getD 0

private theorem agrees (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 6) : prime k = smallPrime k := by
  have sixth : Nat.nth Nat.Prime 5 = 13 := by
    rw [show 5 = Nat.count Nat.Prime 13 by decide]
    exact Nat.nth_count (by decide)
  interval_cases k
  · exact Nat.nth_prime_one_eq_three
  · exact Nat.nth_prime_two_eq_five
  · exact Nat.nth_prime_three_eq_seven
  · exact Nat.nth_prime_four_eq_eleven
  · exact sixth

set_option maxHeartbeats 2000000 in
private theorem table : ∀ i : Fin 29, let k := witness i.val
    2 ≤ k ∧ k ≤ 6 ∧ smallPrime k + Nat.totient (i.val + 8 - k) ∈
      ({5, 11, 13, 17, 19, 23} : Finset ℕ) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a234615_R1.H2 := by
  intro n hn hle
  obtain ⟨lo, hi, h⟩ := table ⟨n - 8, by omega⟩
  change 2 ≤ witness (n - 8) at lo
  change witness (n - 8) ≤ 6 at hi
  refine ⟨witness (n - 8), by omega, by omega, ?_⟩
  rw [agrees _ lo hi]
  change smallPrime (witness (n - 8)) + Nat.totient (n - 8 + 8 - witness (n - 8)) ∈ _ at h
  rw [Nat.sub_add_cancel (by omega : 8 ≤ n)] at h
  exact h
