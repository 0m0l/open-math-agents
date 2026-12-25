import OMAStatements.S_mo_144256

open OMA.S_mo_144256 MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_144256.main := by
  have rank_ne_zero (k : ℕ) (hk : 3 ≤ k) (he : Even k) :
      Module.rank ℂ (ModularForm 𝒮ℒ (k : ℤ)) ≠ 0 := by
    rw [ModularForm.rank_eq_one_add_rank_cuspForm hk he]
    simp
  constructor
  · intro k hk
    refine ⟨by positivity, ?_, rank_ne_zero (12 * k) (by omega) ⟨6 * k, by omega⟩⟩
    constructor
    · intro hz
      rcases Nat.even_or_odd k with he | ho
      · left
        by_contra hne
        have hthree : 3 ≤ k := by rcases he with ⟨j, hj⟩; omega
        exact rank_ne_zero k hthree he hz
      · exact Or.inr ho
    · rintro (rfl | ho)
      · exact ModularForm.levelOne_weight_two_rank_zero
      · exact ModularForm.levelOne_odd_weight_rank_zero (by exact_mod_cast ho)
  · intro n m a ha deg hd
    have hterm (i : Fin n) : 0 ≤ (m i : ℚ) / (a i : ℚ) := by positivity
    have hex : ∃ i, 0 < m i := by
      by_contra! hh
      have hm (i : Fin n) : m i = 0 := by have := hh i; omega
      simp [deg, hm] at hd
    obtain ⟨i, hi⟩ := hex
    have hmi : (1 : ℚ) ≤ m i := by exact_mod_cast hi
    have hai : (a i : ℚ) ≤ 6 := by exact_mod_cast (ha i).2
    have hapos : (0 : ℚ) < a i := by exact_mod_cast (ha i).1
    calc
      (1 : ℚ) / 6 ≤ (m i : ℚ) / (a i : ℚ) := by
        apply (div_le_div_iff₀ (by norm_num) hapos).mpr
        linarith
      _ ≤ deg := Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
