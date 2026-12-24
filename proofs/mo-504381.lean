import OMAStatements.S_mo_504381
open Filter Real Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_504381.main := by
  intro v d E B scale large smooth diff barrier r hr
  have ang : Tendsto (fun n => arctan (scale n * r)) atTop (𝓝 (π/2)) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (large.atTop_mul_const hr.1)
  have limit := (ang.const_mul 2).add_const (B r)
  have gt : π < 2 * (π/2) + B r := by linarith [(barrier r hr).1]
  filter_upwards [limit.eventually (lt_mem_nhds gt), (barrier r hr).2] with n hn lo
  have over : π < v n r := lt_of_lt_of_le hn lo
  obtain ⟨v0,E0,vc,ec⟩ := smooth n
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) hr.2
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc hr.1.le (vc.mono sub)
    (show π ∈ Icc (v n 0) (v n r) from ⟨by rw [v0]; exact pi_pos.le, over.le⟩)
  have sp : 0 < s := lt_of_le_of_ne hs.1 (fun e => pi_pos.ne (v0.symm.trans ((congrArg (v n) e).trans eq)))
  constructor
  · refine ⟨s, ⟨sp,hs.2⟩, eq, ?_⟩
    let H (x : ℝ) := E n x + 2 * π * cos (v n x)
    let D (x : ℝ) := π * (x * d n x - sin (v n x))^2 / x
    have sub' := Icc_subset_Icc (le_refl (0:ℝ)) (hs.2.trans hr.2)
    have hc : ContinuousOn H (Icc 0 s) :=
      (ec.mono sub').add (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn (vc.mono sub')))
    have hd (x) (hx : x ∈ Ioo 0 s) : HasDerivAt H (D x) x := by
      obtain ⟨dv,de⟩ := diff n x ⟨hx.1, hx.2.trans_le (hs.2.trans hr.2)⟩
      convert! de.add (dv.cos.const_mul (2 * π)) using 1
      unfold D
      have xpos := hx.1
      field_simp
      ring
    obtain ⟨c, h, slope⟩ := exists_hasDerivAt_eq_slope H D sp hc hd
    have pos : 0 ≤ D c := div_nonneg (mul_nonneg pi_pos.le (sq_nonneg _)) h.1.le
    rw [slope] at pos
    have ge := (le_div_iff₀ (sub_pos.mpr sp)).mp pos
    simp only [H, eq, cos_pi, v0, cos_zero, E0] at ge
    linarith
  · obtain ⟨c, h, slope⟩ := exists_hasDerivAt_eq_slope (v n) (d n) hr.1
      (vc.mono sub) (fun x hx => (diff n x ⟨hx.1, hx.2.trans_le hr.2⟩).1)
    refine ⟨c,h,?_⟩
    rw [slope, v0, sub_zero, sub_zero]
    exact div_le_div_of_nonneg_right over.le hr.1.le
