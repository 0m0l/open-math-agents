import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-! The minimum is attained by putting all added mass in one set. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro b p t f c d e k hb hp ht htb htp hf hc hd
  constructor
  · intro h
    rcases le_total (c/b) (d/p) with hcd | hdc
    · have hmass : t/b*b = t := div_mul_cancel₀ _ hb.ne'
      have hcut := h (t/b) 0 (div_nonneg ht hb.le) ((div_le_one hb).mpr htb)
        le_rfl zero_le_one (by simp [hmass])
      rw [min_eq_left hcd]
      simpa only [zero_mul, mul_zero, add_zero, div_mul_eq_mul_div, mul_div_assoc] using hcut
    · have hmass : t/p*p = t := div_mul_cancel₀ _ hp.ne'
      have hcut := h 0 (t/p) le_rfl zero_le_one
        (div_nonneg ht hp.le) ((div_le_one hp).mpr htp) (by simp [hmass])
      rw [min_eq_right hdc]
      simpa only [zero_mul, mul_zero, add_zero, div_mul_eq_mul_div, mul_div_assoc] using hcut
  · intro h a q ha _ hq _ hmass
    let m := min (c/b) (d/p)
    have hm : 0 ≤ m := le_min (div_nonneg hc hb.le) (div_nonneg hd hp.le)
    have hmb : m*b ≤ c := (le_div_iff₀ hb).mp (min_le_left _ _)
    have hmp : m*p ≤ d := (le_div_iff₀ hp).mp (min_le_right _ _)
    refine h.trans_le ?_
    calc
      e+t*m ≤ e+(a*b+q*p)*m := add_le_add le_rfl (mul_le_mul_of_nonneg_right hmass hm)
      _ = e+(a*(m*b)+q*(m*p)) := by ring
      _ ≤ e+(a*c+q*d) := add_le_add le_rfl
        (add_le_add (mul_le_mul_of_nonneg_left hmb ha) (mul_le_mul_of_nonneg_left hmp hq))
      _ ≤ e+a*c+q*d+a*q*f := by
        have hcross := mul_nonneg (mul_nonneg ha hq) hf
        linarith only [hcross]
