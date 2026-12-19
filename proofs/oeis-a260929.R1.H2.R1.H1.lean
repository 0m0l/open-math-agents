import OMAReductions.R_oeis_a260929_R1_H2_R1
-- Step oeis-a260929.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a260929.R1.H2.R1
-- Credit: @lennyRug
theorem OMA.solution : OMA.R_oeis_a260929_R1_H2_R1.H1 := by
  intro p hp hp15 t ht
  haveI := Fact.mk hp
  generalize t * (t + 1) / 2 = T at ht ⊢
  have h2 : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (by norm_num) h
      omega
    simpa using this
  constructor
  · rintro ⟨k, hk0, hk⟩
    have hx : ((k.val : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have h1 := Nat.le_of_dvd hk0 h
      have h3 := k.isLt
      omega
    have hsum : ((k.val : ℕ) : ZMod p) + ((k.val : ℕ) : ZMod p)⁻¹ = (T : ZMod p) := by
      have h1 := congrArg (Nat.cast : ℕ → ZMod p) hk
      rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val] at h1
      exact h1
    refine ⟨((k.val : ℕ) : ZMod p) - ((k.val : ℕ) : ZMod p)⁻¹, ?_⟩
    have hm := mul_inv_cancel₀ hx
    rw [← hsum]
    linear_combination (-4) * hm
  · rintro ⟨a, ha⟩
    obtain ⟨x, hxdef⟩ : ∃ x : ZMod p, x = ((T : ZMod p) + a) / 2 := ⟨_, rfl⟩
    obtain ⟨y, hydef⟩ : ∃ y : ZMod p, y = ((T : ZMod p) - a) / 2 := ⟨_, rfl⟩
    have hxy : x * y = 1 := by
      rw [hxdef, hydef, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h2 h2)]
      linear_combination -ha
    have hsumxy : x + y = (T : ZMod p) := by
      rw [hxdef, hydef, ← add_div, div_eq_iff h2]
      ring
    have hx0 : x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
    have hinv : x⁻¹ = y := inv_eq_of_mul_eq_one_right hxy
    refine ⟨⟨x.val, ZMod.val_lt x⟩, ZMod.val_pos.2 hx0, ?_⟩
    show (x.val + ((x.val : ZMod p)⁻¹).val) % p = T
    rw [ZMod.natCast_zmod_val, hinv]
    have h1 : ((x.val + y.val : ℕ) : ZMod p) = ((T : ℕ) : ZMod p) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hsumxy]
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rw [h1, Nat.mod_eq_of_lt ht]
