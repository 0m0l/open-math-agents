import OMAStatements.S_mo_93931

open OMA.S_mo_93931

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_93931.main := by
  intro ε hε p r hr hp
  have h1 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r n) atTop atTop :=
    Filter.Tendsto.atTop_mul_pos hε h1 hr
  have h3 : Tendsto (fun n : ℕ => Real.exp (-(Real.sqrt (n : ℝ) * r n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
  refine h3.congr' ?_
  filter_upwards [hp] with n hn
  rw [hn, neg_mul]
