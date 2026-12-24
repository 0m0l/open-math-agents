import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use the same padding fraction on both remainder classes. -/

open Set (Icc univ)
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro s B h Q e hpos hsize h01 hsum cuts
  let a := max 0 (h-s 2-s 3)/(s 0+s 1)
  have ha0 : 0 ≤ a := div_nonneg (le_max_left _ _) hpos.le
  have ha1 : a ≤ 1 := by
    apply (div_le_iff₀ hpos).2
    rw [one_mul]
    exact max_le hpos.le (by linarith only [hsize])
  have ha : a∈Icc 0 1 := ⟨ha0, ha1⟩
  have hmass : h ≤ s 0*a+s 1*a+s 2*1+s 3*1 := by
    have hm : (s 0+s 1)*a = max 0 (h-s 2-s 3) := by
      exact mul_div_cancel₀ _ hpos.ne'
    have hp := le_max_right (0:ℚ) (h-s 2-s 3)
    linarith only [hm, hp]
  have hc := cuts a a 1 1 ha ha (by simp) (by simp) hmass
  have hs : B 0 1*a*a ≤ B 0 1*a := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left ha1 (mul_nonneg h01 ha0)
  have he := congrArg (fun z:ℚ => a*z) hsum
  nlinarith only [hc, hs, he]
