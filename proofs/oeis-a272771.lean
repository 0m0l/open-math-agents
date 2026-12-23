import OMAStatements.S_oeis_a272771

open OMA.S_oeis_a272771

/- Vladimir Shevelev's conjecture, first proved in PR #61751.
For each j below p, the first multiple of j strictly above p lies in the
interval and has strictly more divisors than j. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a272771.main := by
  classical
  intro n _
  let p := prime n
  have hp : 2 ≤ p := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).two_le
  obtain ⟨ha, hmax⟩ : isMaximizer p (a n) := Nat.find_spec _
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp ha
  constructor
  · by_contra! h
    have hfour := hmax 4 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hcases : a n = 2 ∨ a n = 3 := by omega
    rcases hcases with h | h <;> rw [h] at hfour <;> revert hfour <;> decide
  refine ⟨by omega, ?_⟩
  intro j hj hja
  by_cases h : j < p
  · let m := j * (p / j) + j
    have hdiv := Nat.div_add_mod p j
    have hrem := Nat.mod_lt p hj
    have hm : p < m ∧ m ≤ 2 * p := by dsimp [m]; omega
    have hd : j ∣ m := dvd_add (dvd_mul_right _ _) (dvd_refl _)
    have hlt : j.divisors ⊂ m.divisors :=
      lt_of_le_of_ne (Nat.divisors_subset_of_dvd (by omega) hd)
        (fun e => (by omega : j ≠ m) (Nat.divisors_inj.mp e))
    exact (Finset.card_lt_card hlt).trans_le (hmax m (Finset.mem_Icc.mpr ⟨hm.1.le, hm.2⟩))
  · by_contra! hcount
    have hjmax : isMaximizer p j :=
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun i hi => (hmax i hi).trans hcount⟩
    exact hja.not_ge (show a n ≤ j from Nat.find_min' _ hjmax)
