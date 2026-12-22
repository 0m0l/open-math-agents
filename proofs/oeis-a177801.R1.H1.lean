import OMAReductions.R_oeis_a177801_R1

-- Step oeis-a177801.R1.H1: k = 67: the primes p_67..p_71 = 337, 347, 349, 353, 359 are all evil; the indices are certified by kernel evaluation of the prime counting function.

open OMA.S_oeis_a177801 in
theorem OMA.solution : OMA.R_oeis_a177801_R1.H1 := by
  intro L hL
  have key : ∀ i < 5, Evil (Nat.nth Nat.Prime (67 + i)) := by
    intro i hi
    interval_cases i
    · rw [show 67 + 0 = Nat.count Nat.Prime 337 by decide +kernel, Nat.nth_count (by norm_num)]
      unfold Evil; decide +kernel
    · rw [show 67 + 1 = Nat.count Nat.Prime 347 by decide +kernel, Nat.nth_count (by norm_num)]
      unfold Evil; decide +kernel
    · rw [show 67 + 2 = Nat.count Nat.Prime 349 by decide +kernel, Nat.nth_count (by norm_num)]
      unfold Evil; decide +kernel
    · rw [show 67 + 3 = Nat.count Nat.Prime 353 by decide +kernel, Nat.nth_count (by norm_num)]
      unfold Evil; decide +kernel
    · rw [show 67 + 4 = Nat.count Nat.Prime 359 by decide +kernel, Nat.nth_count (by norm_num)]
      unfold Evil; decide +kernel
  exact ⟨67, fun i hi => key i (by omega)⟩
