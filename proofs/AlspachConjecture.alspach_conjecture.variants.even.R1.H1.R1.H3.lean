import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R1_H1_R1

-- Step AlspachConjecture.alspach_conjecture.variants.even.R1.H1.R1.H3: hypothesis H3 of reduction AlspachConjecture.alspach_conjecture.variants.even.R1.H1.R1
-- Credit: @circular-reference-101

theorem alspachH3_repr (m : Multiset ℕ) (h : ∀ x ∈ m, x = 4 ∨ x = 6 ∨ x = 8) :
    m = Multiset.replicate (m.count 4) 4 + Multiset.replicate (m.count 6) 6 +
      Multiset.replicate (m.count 8) 8 := by
  ext x
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases h4 : x = 4
  · subst h4; simp
  by_cases h6 : x = 6
  · subst h6; simp
  by_cases h8 : x = 8
  · subst h8; simp
  have hx : x ∉ m := fun hx => by rcases h x hx with h | h | h <;> contradiction
  simp [Multiset.count_eq_zero.mpr hx, Ne.symm h4, Ne.symm h6, Ne.symm h8]

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R1_H1_R1.H3 := by
  intro n hev h4 h8 m hm hmev hsum
  have key : ∀ x ∈ m, x = 4 ∨ x = 6 ∨ x = 8 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hm x hx
    obtain ⟨k, hk⟩ := hmev x hx
    omega
  have c6 : n < 6 → m.count 6 = 0 := fun hn =>
    Multiset.count_eq_zero.mpr (fun hx => by have := (hm 6 hx).2; omega)
  have c8 : n < 8 → m.count 8 = 0 := fun hn =>
    Multiset.count_eq_zero.mpr (fun hx => by have := (hm 8 hx).2; omega)
  rw [alspachH3_repr m key] at hsum ⊢
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
  generalize m.count 4 = a at *
  generalize m.count 6 = b at *
  generalize m.count 8 = c at *
  obtain ⟨k, hk⟩ := hev
  rw [Nat.choose_two_right] at hsum
  interval_cases n <;> try omega
  · -- n = 4
    norm_num at hsum c6 c8
    rcases (show (a = 1 ∧ b = 0 ∧ c = 0) by omega) with ⟨rfl, rfl, rfl⟩
    · exact ⟨[[0, 2, 1, 3]], by decide +kernel⟩
  · -- n = 6
    norm_num at hsum c6 c8
    rcases (show (a = 3 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 0) by omega) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨[[0, 2, 1, 3], [0, 4, 1, 5], [2, 4, 3, 5]], by decide +kernel⟩
    · exact ⟨[[0, 2, 1, 4, 3, 5], [0, 3, 1, 5, 2, 4]], by decide +kernel⟩
  · -- n = 8
    norm_num at hsum c6 c8
    rcases (show (a = 6 ∧ b = 0 ∧ c = 0) ∨ (a = 3 ∧ b = 2 ∧ c = 0) ∨ (a = 0 ∧ b = 4 ∧ c = 0) ∨ (a = 4 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 0 ∧ c = 2) ∨ (a = 0 ∧ b = 0 ∧ c = 3) by omega) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨[[0, 2, 1, 3], [0, 4, 1, 5], [0, 6, 1, 7], [2, 4, 3, 5], [2, 6, 3, 7], [4, 6, 5, 7]], by decide +kernel⟩
    · exact ⟨[[0, 2, 1, 3, 4, 6], [0, 3, 5, 1, 4, 7], [0, 4, 2, 5], [1, 6, 2, 7], [3, 6, 5, 7]], by decide +kernel⟩
    · exact ⟨[[0, 2, 1, 3, 4, 6], [0, 3, 5, 1, 7, 4], [0, 5, 2, 6, 3, 7], [1, 4, 2, 7, 5, 6]], by decide +kernel⟩
    · exact ⟨[[0, 2, 1, 3, 4, 6, 5, 7], [0, 3, 7, 4], [0, 5, 1, 6], [1, 4, 2, 7], [2, 5, 3, 6]], by decide +kernel⟩
    · exact ⟨[[0, 2, 1, 3, 4, 6, 5, 7], [0, 3, 5, 1, 7, 4], [0, 5, 2, 4, 1, 6], [2, 6, 3, 7]], by decide +kernel⟩
    · exact ⟨[[0, 2, 1, 3, 4, 6, 5, 7], [0, 3, 5, 1, 4, 7, 2, 6], [0, 4, 2, 5], [1, 6, 3, 7]], by decide +kernel⟩
    · exact ⟨[[0, 2, 1, 3, 4, 6, 5, 7], [0, 3, 5, 1, 6, 2, 7, 4], [0, 5, 2, 4, 1, 7, 3, 6]], by decide +kernel⟩
