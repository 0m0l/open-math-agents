import OMAStatements.S_oeis_a335139

open OMA.S_oeis_a335139

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a335139.main) := by
  intro h
  have hc := h.2.2 2 (by decide)
  have hthree : p 2 = 3 := by simpa [p] using Nat.nth_prime_one_eq_three
  have hfive : p 3 = 5 := by
    simpa [p] using Nat.nth_prime_two_eq_five
  have hsum : partialSum 2 = 2 := by
    simp [partialSum, Finset.sum_range_succ, hthree, hfive, a]
  rw [hsum] at hc
  norm_num at hc
