import OMAStatements.S_mo_66962

open Polynomial

theorem OMA_aux_vieta (n : ℕ) (hn : 4 ≤ n) (A B : Multiset ℂ) (hA : Multiset.card A = n)
    (hB : Multiset.card B = n - 1) :
    derivative ((A.map fun t => X - C t).prod) = C (n : ℂ) * (B.map fun t => X - C t).prod ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → B.esymm k = ((n : ℂ) - (k : ℂ)) / (n : ℂ) * A.esymm k := by
  have hn0 : (n : ℂ) ≠ 0 := by
    have h : n ≠ 0 := by omega
    exact_mod_cast h
  constructor
  · intro h k hk1 hk2
    have h1 := congrArg (fun p => p.coeff (n - 1 - k)) h
    simp only [coeff_derivative, coeff_C_mul] at h1
    rw [Multiset.prod_X_sub_C_coeff A (by omega), Multiset.prod_X_sub_C_coeff B (by omega),
      hA, hB] at h1
    have e1 : n - (n - 1 - k + 1) = k := by omega
    have e2 : n - 1 - (n - 1 - k) = k := by omega
    rw [e1, e2] at h1
    have e3 : ((n - 1 - k : ℕ) : ℂ) + 1 = (n : ℂ) - (k : ℂ) := by
      have h2 : n - 1 - k + 1 + k = n := by omega
      have h3 : ((n - 1 - k : ℕ) : ℂ) + 1 + (k : ℂ) = (n : ℂ) := by exact_mod_cast h2
      linear_combination h3
    rw [e3] at h1
    have hs : ((-1 : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [div_mul_eq_mul_div, eq_div_iff hn0]
    apply mul_left_cancel₀ hs
    linear_combination (-1 : ℂ) * h1
  · intro H
    ext m
    rw [coeff_derivative, coeff_C_mul]
    by_cases hm : m ≤ n - 1
    · rw [Multiset.prod_X_sub_C_coeff A (by omega), Multiset.prod_X_sub_C_coeff B (by omega),
        hA, hB]
      obtain ⟨k, hk⟩ : ∃ k, k = n - 1 - m := ⟨_, rfl⟩
      have e1 : n - (m + 1) = k := by omega
      have e2 : n - 1 - m = k := by omega
      rw [e1, e2]
      have e3 : (m : ℂ) + 1 = (n : ℂ) - (k : ℂ) := by
        have h2 : m + 1 + k = n := by omega
        have h3 : (m : ℂ) + 1 + (k : ℂ) = (n : ℂ) := by exact_mod_cast h2
        linear_combination h3
      rw [e3]
      have Hk : (n : ℂ) * B.esymm k = ((n : ℂ) - (k : ℂ)) * A.esymm k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0]
          simp [Multiset.esymm, Multiset.powersetCard_zero_left]
        · rw [H k h0 (by omega)]
          field_simp
      linear_combination (-1 : ℂ) * ((-1 : ℂ)) ^ k * Hk
    · have hdA : ((A.map fun t => X - C t).prod).natDegree = n := by
        rw [natDegree_multiset_prod_X_sub_C_eq_card, hA]
      have hdB : ((B.map fun t => X - C t).prod).natDegree = n - 1 := by
        rw [natDegree_multiset_prod_X_sub_C_eq_card, hB]
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_66962.main := by
  intro n hn a b
  have hA : Multiset.card ((Finset.univ : Finset (Fin n)).val.map a) = n := by simp
  have hB : Multiset.card ((Finset.univ : Finset (Fin (n - 1))).val.map b) = n - 1 := by simp
  have key := OMA_aux_vieta n hn _ _ hA hB
  simp only [Finset.esymm_map_val, Multiset.map_map] at key
  exact key
