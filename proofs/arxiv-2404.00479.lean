import OMAStatements.S_arxiv_2404_00479
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_00479.main := by
  intro p a b hp ha hb
  have e : ∀ x : ℝ, 0 ≤ x → x ^ (p - 1) = x ^ (p - 2) * x := fun x hx => by
    rcases hx.eq_or_lt with rfl | h
    · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · rw [show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one h.ne']
  have hm := le_max_left (a ^ (p - 2)) (b ^ (p - 2))
  have hm' := le_max_right (a ^ (p - 2)) (b ^ (p - 2))
  have hp1 : 0 ≤ p - 1 := by linarith
  rcases le_or_gt b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.2 hba), ← e _ (sub_nonneg.2 hba)]
    rcases ha.eq_or_lt with h0 | hapos
    · obtain rfl : b = 0 := le_antisymm (h0 ▸ hba) hb
      simp
    · have hq : 0 ≤ 1 + -(b / a) := by linarith [(div_le_one hapos).2 hba]
      have hB := one_add_mul_self_le_rpow_one_add (s := -(b / a)) (p := p - 1) (by linarith) (by linarith)
      have hpow : (a - b) ^ (p - 1) = a ^ (p - 1) * (1 + -(b / a)) ^ (p - 1) := by
        rw [← Real.mul_rpow hapos.le hq]; congr 1; field_simp; ring
      have h3 : a ^ (p - 1) * (1 + (p - 1) * -(b / a)) = a ^ (p - 1) - (p - 1) * a ^ (p - 2) * b := by
        rw [e a ha]; field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg ha (p - 1)),
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hp1) hb]
  · have hd := sub_pos.2 hab
    rw [abs_sub_comm, abs_of_pos hd]
    have h2 := Real.add_rpow_le_rpow_add ha hd.le (p := p - 1) (by linarith)
    rw [add_sub_cancel] at h2
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' hp1) hb, e b hb, e _ hd.le,
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hb (p - 2)) hb) (by linarith : 0 ≤ p - 2)]
