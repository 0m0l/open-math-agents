import OMAReductions.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R1

/-! Base-digit membership for sums of distinct powers of 3 and 4. -/

namespace Erdos125H1

private lemma digits_sum_pow_subset {b : ℕ} (hb : 2 ≤ b) (s : Finset ℕ) :
    (Nat.digits b (∑ i ∈ s, b ^ i)).toFinset ⊆ ({0, 1} : Finset ℕ) := by
  induction hn : ∑ i ∈ s, b ^ i using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0; simp
    · let d : ℕ := if 0 ∈ s then 1 else 0
      let s' : Finset ℕ := (s.erase 0).image (· - 1)
      have hsum : ∑ i ∈ s, b ^ i = d + b * ∑ j ∈ s', b ^ j := by
        have hsplit : ∑ i ∈ s, b ^ i = d + ∑ i ∈ s.erase 0, b ^ i := by
          by_cases hm : 0 ∈ s
          · simp only [d, hm, ↓reduceIte]
            rw [← Finset.add_sum_erase _ _ hm, pow_zero]
          · simp only [d, hm, ↓reduceIte, zero_add, Finset.erase_eq_of_notMem hm]
        rw [hsplit]
        congr 1
        have hinj : Set.InjOn (· - 1) (s.erase 0 : Set ℕ) := by
          intro x hx y hy hxy
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
          have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
          dsimp at hxy
          omega
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        simp [pow_succ']
      have hd_lt : d < b := by dsimp [d]; split_ifs <;> omega
      have hmod : n % b = d := by
        rw [← hn, hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd_lt]
      have hdiv : n / b = ∑ j ∈ s', b ^ j := by
        rw [← hn, hsum, Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.div_eq_of_lt hd_lt, zero_add]
      have hlt : n / b < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero h0)]
      intro x hx
      simp only [List.toFinset_cons, Finset.mem_insert] at hx
      rcases hx with rfl | hx'
      · rw [hmod]; dsimp [d]; split_ifs <;> simp
      · exact ih (n / b) hlt s' hdiv.symm hx'

end Erdos125H1

theorem OMA.solution :
    OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R1.H1 := by
  intro s t
  exact Set.add_mem_add
    (Erdos125H1.digits_sum_pow_subset (by decide) s)
    (Erdos125H1.digits_sum_pow_subset (by decide) t)
