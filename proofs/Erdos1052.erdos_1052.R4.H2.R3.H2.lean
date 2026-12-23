import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R3

/-! The even-power case is an odd square. Its residue modulo four gives the valuation,
and squares modulo three never have residue two. -/

-- First proof: @futurum-dev (#66101).
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R3.H2 := by
  intro n _ p hp
  obtain ⟨hpm, hp2, he⟩ := Finset.mem_filter.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hpm
  have hp3 : 3 ≤ p := by have := hpr.two_le; omega
  set e := n.factorization p
  have bound (k) (hk : k ≤ e) : 3 ^ k ≤ p ^ e :=
    (Nat.pow_le_pow_left hp3 k).trans (Nat.pow_le_pow_right hpr.pos hk)
  refine ⟨bound 2 he, ?_⟩
  rcases Nat.even_or_odd e with hev | hod
  · left
    refine ⟨hev, ?_⟩
    obtain ⟨k, hk⟩ := hev
    rw [hk, pow_add, ← sq]
    constructor
    · have h4 : (p ^ k) ^ 2 % 4 = 1 := by
        exact_mod_cast Int.sq_mod_four_eq_one_of_odd
          ((Int.odd_coe_nat _).2 ((hpr.odd_of_ne_two hp2).pow (n := k)))
      have hval (j : ℕ) := Nat.prime_two.pow_dvd_iff_le_factorization (n := 1 + (p ^ k) ^ 2)
        (k := j) (by positivity)
      have h1 := hval 1
      have h2 := hval 2
      norm_num only [pow_one, Nat.reducePow] at h1 h2
      omega
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
      have := Nat.mod_lt (p ^ k) (by decide : 0 < 3)
      interval_cases h : p ^ k % 3 <;> decide
  · have he3 : 3 ≤ e := by obtain ⟨k, hk⟩ := hod; omega
    exact Or.inr ⟨hod, he3, bound 3 he3⟩
