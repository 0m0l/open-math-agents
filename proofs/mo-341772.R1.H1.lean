import OMAReductions.R_mo_341772_R1

open Set Filter
open scoped Topology

theorem OMA.solution : OMA.R_mo_341772_R1.H1 := by
  intro T C a w hT hw hd h0 ha hder t ht
  by_contra! hpos
  let g (s : ℝ) := Real.exp (-(C + 1) * s) * w s
  have hc : ContinuousOn g (Icc 0 t) :=
    (by fun_prop : Continuous (fun s : ℝ => Real.exp (-(C + 1) * s))).continuousOn.mul
      (hw.mono fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩)
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1) hc
  have hg : 0 < g s := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos)
    (hmax (right_mem_Icc.mpr ht.1))
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs.1 ?_
    intro he
    subst s
    simp [g] at hg
    exact h0.not_gt hg
  have hi : s ∈ Ioo 0 T := ⟨hs0, hs.2.trans_lt ht.2⟩
  have hwpos : 0 < w s := pos_of_mul_pos_right hg (Real.exp_pos _).le
  have hds := (((hasDerivAt_id' s).const_mul (-(C+1))).exp).mul (hd s hi).hasDerivAt
  have hnn : 0 ≤ Real.exp (-(C + 1) * s) * (-(C+1) * 1) * w s +
      Real.exp (-(C+1) * s) * deriv w s := by
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hds).1
    filter_upwards [Ioo_mem_nhdsLT hs0] with x hx
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax ⟨hx.1.le, hx.2.le.trans hs.2⟩))
      (sub_nonpos.mpr hx.2.le)
  have hlt : deriv w s < (C+1) * w s :=
    (hder s hi).trans_lt (mul_lt_mul_of_pos_right (by linarith [ha s hi]) hwpos)
  linarith [mul_lt_mul_of_pos_left hlt (Real.exp_pos (-(C+1)*s))]
