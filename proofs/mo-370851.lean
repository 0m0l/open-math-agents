import OMAStatements.S_mo_370851

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_370851.main := by
  intro a b c d e f g h k hdet
  constructor
  · intro hpres
    have hcf : (c : ℂ) ^ 2 + (f : ℂ) ^ 2 = 0 := by
      simpa using (hpres 0 0 1).mp (by norm_num)
    have hcfr : c ^ 2 + f ^ 2 = 0 := by exact_mod_cast hcf
    have hc : c = 0 := by nlinarith
    have hf : f = 0 := by nlinarith
    subst c
    subst f
    have hk : k ≠ 0 := by
      intro hz
      apply hdet
      rw [hz]
      ring
    have hp : 0 < a ^ 2 + b ^ 2 := by
      by_contra! hz
      have ha : a = 0 := by nlinarith
      have hb : b = 0 := by nlinarith
      apply hdet
      rw [ha, hb]
      ring
    have hnull : ((a : ℂ) + b * I) ^ 2 + ((d : ℂ) + e * I) ^ 2 = 0 := by
      simpa using (hpres 1 I 0).mp (by simp [I_sq])
    let U : ℂ := a + b * I
    let V : ℂ := d + e * I
    have hprod : (U + I * V) * (U - I * V) = 0 := by
      change U ^ 2 + V ^ 2 = 0 at hnull
      linear_combination hnull - V ^ 2 * I_sq
    have hbranch : (a = e ∧ d = -b) ∨ (a = -e ∧ d = b) := by
      rcases mul_eq_zero.mp hprod with hz | hz
      · have hr := congrArg Complex.re hz
        have hi := congrArg Complex.im hz
        simp [U, V, Complex.mul_re, Complex.mul_im] at hr hi
        exact Or.inl ⟨by linarith, by linarith⟩
      · have hr := congrArg Complex.re hz
        have hi := congrArg Complex.im hz
        simp [U, V, Complex.mul_re, Complex.mul_im] at hr hi
        exact Or.inr ⟨by linarith, by linarith⟩
    refine ⟨rfl, rfl, hk, div_pos hp (sq_pos_of_ne_zero hk), hbranch, ?_⟩
    intro u v U' V'
    rcases hbranch with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · rw [← ha, hd]
      field_simp [hk]
      ring
    · have he : e = -a := by linarith
      rw [he, hd]
      field_simp [hk]
      ring
  · rintro ⟨rfl, rfl, hk, hp, hbranch, _⟩ x y z
    have hab : a ^ 2 + b ^ 2 ≠ 0 := by
      intro hh
      rw [hh, zero_div] at hp
      exact (lt_irrefl 0) hp
    have hc : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hab
    have hid : ((a : ℂ) * x + b * y + (0 : ℂ) * z) ^ 2 +
        ((d : ℂ) * x + e * y + (0 : ℂ) * z) ^ 2 =
        ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * (x ^ 2 + y ^ 2) := by
      rcases hbranch with ⟨ha, hd⟩ | ⟨ha, hd⟩
      · rw [← ha, hd]
        push_cast
        ring
      · have he : e = -a := by linarith
        rw [he, hd]
        push_cast
        ring
    push_cast
    rw [hid, mul_eq_zero]
    simp [hc]
