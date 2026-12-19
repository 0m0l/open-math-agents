import OMAReductions.R_Dickson_generalized_twin_primes_R1_H2_R1

open Filter Finset Real
open scoped BigOperators

private theorem shift_product {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∏ a ∈ ({0, 2 * m} : Finset ℕ), (n + a) = n * (n + 2 * m) := by
  rw [prod_pair (by omega : 0 ≠ 2 * m), Nat.add_zero]

private theorem residue_count (m p : ℕ) :
    ((({0, 2 * m} : Finset ℕ).image (fun a => a % p)).card : ℝ) =
      if p ∣ 2 * m then 1 else 2 := by
  rw [image_insert, image_singleton, Nat.zero_mod]
  by_cases hd : p ∣ 2 * m
  · simp [hd, Nat.mod_eq_zero_of_dvd hd]
  · have h0 : 0 ≠ 2 * m % p := fun he => hd (Nat.dvd_of_mod_eq_zero he.symm)
    simp [hd, h0]

theorem OMA.solution : OMA.R_Dickson_generalized_twin_primes_R1_H2_R1.H1 := by
  intro h m hm
  obtain ⟨r, hr, hr', l, k, hl, hcofinal⟩ := h m hm
  refine ⟨r, hr, hr', l, hl, 1 / ((k : ℝ) + 1), by positivity, ?_⟩
  dsimp only
  rw [frequently_atTop]
  intro M
  obtain ⟨N, hN, hsum⟩ := hcofinal M
  refine ⟨N, (le_max_left M 2).trans hN, ?_⟩
  dsimp only at hsum ⊢
  simp only [shift_product hm, residue_count]
  refine hsum.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  intro n hn _
  have hn_lower := (mem_Ioc.mp hn).1
  have hN_lower := (le_max_right M 2).trans hN
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n by omega)
  have hn_shift_one : (1 : ℝ) ≤ ((n + 2 * m : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ n + 2 * m by omega)
  apply mul_nonneg _ (sq_nonneg _)
  apply add_nonneg
  · split
    · exact log_nonneg hn_one
    · exact le_rfl
  · split
    · exact log_nonneg hn_shift_one
    · exact le_rfl
