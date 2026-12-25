import OMAStatements.S_mo_36870

theorem OMA.solution : type_of% @OMA.S_mo_36870.main := by
  refine ⟨fun K A _ _ sym hl hr hs => ?_, fun R _ a b c f y h1 h2 => by linear_combination h1 - h2⟩
  have h1 : ∀ v : Kˣ, sym 1 v = 0 := fun v => by simpa using hl 1 1 v
  have ha : ∀ u : Kˣ, sym u (-u) = 0 := fun u => by
    by_cases h : u = 1
    · rw [h]
      exact h1 _
    · have t : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hu : (u : K) ≠ 1 := fun e => h (Units.ext (by rw [e, Units.val_one]))
      obtain ⟨a, hav⟩ : ∃ a : Kˣ, (a : K) = 1 - (u : K) := ⟨.mk0 _ (sub_ne_zero.mpr hu.symm), rfl⟩
      obtain ⟨b, hbv⟩ : ∃ b : Kˣ, (b : K) = 1 - ((u⁻¹ : Kˣ) : K) :=
        ⟨.mk0 _ (sub_ne_zero.mpr fun e => hu (by rw [← e, mul_one] at t; exact t)), rfl⟩
      have e : a = -u * b := Units.ext (by
        rw [Units.val_mul, Units.val_neg, hav, hbv]
        linear_combination -t)
      have s1 := hs u a (by rw [hav]; ring)
      have s2 := hs u⁻¹ b (by rw [hbv]; ring)
      have s3 := hl u u⁻¹ b
      rw [mul_inv_cancel, h1, s2, add_zero] at s3
      rwa [e, hr, ← s3, add_zero] at s1
  have hb : ∀ u v : Kˣ, sym u v + sym v u = 0 := fun u v => by
    have := ha (u * v)
    rwa [hl, ← neg_mul, hr, ha, zero_add, neg_mul, ← mul_neg, hr, ha, add_zero] at this
  have hc : ∀ u : Kˣ, sym u u = sym u (-1) := fun u => by
    have := hr u (-u) (-1)
    rwa [neg_mul_neg, mul_one, ha, zero_add] at this
  have hd : ∀ u : Kˣ, 2 • sym u u = 0 := fun u => by
    rw [two_nsmul]
    exact hb u u
  exact ⟨ha, hb, fun u => ⟨hc u, hd u, hc u ▸ hd u⟩, hd (-1)⟩
