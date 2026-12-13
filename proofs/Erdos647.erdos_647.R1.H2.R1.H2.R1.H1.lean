import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1_H2_R1

open ArithmeticFunction Finset

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R1_H2_R1.H1 := by
  intro d p hp
  rw [sigma_zero_apply, sigma_zero_apply, mul_two]
  have cover : (d * p).divisors ⊆ d.divisors ∪ d.divisors.image (p * ·) := by
    intro a ha
    obtain ⟨h, hne⟩ := Nat.mem_divisors.mp ha
    have hd : d ≠ 0 := left_ne_zero_of_mul hne
    apply mem_union.mpr
    by_cases hpa : p ∣ a
    · obtain ⟨b, rfl⟩ := hpa
      rw [mul_comm d p] at h
      exact Or.inr (mem_image.mpr ⟨b, Nat.mem_divisors.mpr
        ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos h, hd⟩, rfl⟩)
    · have cop := (hp.coprime_iff_not_dvd.mpr hpa).symm
      exact Or.inl (Nat.mem_divisors.mpr ⟨cop.dvd_of_dvd_mul_right h, hd⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
