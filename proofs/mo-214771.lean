import OMAStatements.S_mo_214771

theorem OMA.solution : type_of% @OMA.S_mo_214771.main := by
  intro n pairs lcms products
  have hsub : lcms ⊆ products := by
    intro m hm
    simp only [lcms, products, pairs, Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at hm ⊢
    obtain ⟨⟨a, b⟩, ⟨⟨ha1, han⟩, hb1, hbn⟩, rfl⟩ := hm
    refine ⟨⟨a, b / Nat.gcd a b⟩, ⟨⟨ha1, han⟩, ?_, ?_⟩, ?_⟩
    · exact Nat.div_pos (Nat.gcd_le_right _ (by omega)) (Nat.gcd_pos_of_pos_left _ (by omega))
    · exact le_trans (Nat.div_le_self _ _) hbn
    · show a * (b / Nat.gcd a b) = Nat.lcm a b
      rw [Nat.lcm, Nat.mul_div_assoc a (Nat.gcd_dvd_right a b)]
  refine ⟨Finset.card_le_card hsub, fun hn => Finset.card_lt_card ⟨hsub, fun hsup => ?_⟩⟩
  have hmem : n * n ∈ products :=
    Finset.mem_image.mpr ⟨(n, n), by simp only [pairs, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]; omega, rfl⟩
  have h := hsup hmem
  simp only [lcms, pairs, Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at h
  obtain ⟨⟨a, b⟩, ⟨⟨ha1, han⟩, hb1, hbn⟩, hab⟩ := h
  simp only at hab
  have h1 : Nat.lcm a b ≤ a * b :=
    Nat.le_of_dvd (by positivity) (Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a))
  have h3 := Nat.mul_le_mul_left a hbn
  have h4 := Nat.mul_le_mul_right n han
  have ha : a = n := by nlinarith
  have hb : b = n := by subst ha; nlinarith
  subst ha hb
  rw [Nat.lcm_self] at hab
  nlinarith
