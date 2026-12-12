import OMAStatements.S_mo_471361

open OMA.S_mo_471361

theorem OMA.solution : type_of% @OMA.S_mo_471361.main := by
  intro K _ _ _ a b c d e
  constructor
  · rintro ⟨x, y, z, rfl, rfl, rfl, rfl, rfl⟩
    by_cases hx : x = 0
    · subst x
      right
      refine ⟨by simp, by simp, ?_⟩
      simp <;> ring
    · left
      exact ⟨pow_ne_zero _ hx, by ring, by ring⟩
  · rintro (⟨ha, hd, he⟩ | ⟨ha, hb, hde⟩)
    · obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq a zero_lt_two
      have hx0 : x ≠ 0 := fun h => ha (by rw [← hx, h]; simp)
      have h2x : 2 * x ≠ 0 := mul_ne_zero (by norm_num) hx0
      let y := b / (2 * x)
      let z := (c - y ^ 2) / (2 * x)
      have hb : b = 2 * x * y := (mul_div_cancel₀ b h2x).symm
      have hc : c = y ^ 2 + 2 * x * z := by
        change c = y ^ 2 + (2 * x) * ((c - y ^ 2) / (2 * x))
        rw [mul_div_cancel₀ _ h2x]
        ring
      refine ⟨x, y, z, hx.symm, hb, hc, ?_, ?_⟩
      · apply mul_left_cancel₀ (a := 8 * a ^ 2)
          (mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
        rw [hd, ← hx, hb, hc]
        ring
      · apply mul_left_cancel₀ (a := 64 * a ^ 3)
          (mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
        rw [he, ← hx, hb, hc]
        ring
    · by_cases hc : c = 0
      · have hd : d = 0 := by
          rw [hc, mul_zero, zero_mul] at hde
          exact mul_self_eq_zero.mp (by simpa only [pow_two] using hde)
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq e zero_lt_two
        exact ⟨0, 0, z, by simpa using ha, by simpa using hb, by simpa using hc,
          by simpa using hd, hz.symm⟩
      · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq c zero_lt_two
        have hy0 : y ≠ 0 := fun h => hc (by rw [← hy, h]; simp)
        have h2y : 2 * y ≠ 0 := mul_ne_zero (by norm_num) hy0
        let z := d / (2 * y)
        have hd : d = 2 * y * z := (mul_div_cancel₀ d h2y).symm
        refine ⟨0, y, z, by simpa using ha, by simpa using hb, by simpa using hy.symm,
          hd, ?_⟩
        apply mul_left_cancel₀ (a := 4 * c) (mul_ne_zero (by norm_num) hc)
        rw [← hde, hd, ← hy]
        ring
