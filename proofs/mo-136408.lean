import OMAStatements.S_mo_136408

-- Credit: @mjkang-estrella

open Real Filter Topology

namespace OMA.P_mo_136408

lemma sys_le (g : ℕ) (hg : 2 ≤ g) (s : ℝ) (hs : 0 < s)
    (h : 2 * π * (Real.cosh (s / 2) - 1) ≤ 4 * π * ((g : ℝ) - 1)) :
    s ≤ 2 * Real.log (4 * (g : ℝ) - 2) := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hc : Real.cosh (s / 2) ≤ 2 * (g : ℝ) - 1 := by
    have : 2 * π * (Real.cosh (s / 2) - 1) ≤ 2 * π * (2 * ((g : ℝ) - 1)) := by linarith
    have := le_of_mul_le_mul_left this (by positivity)
    linarith
  have he : Real.exp (s / 2) ≤ 4 * (g : ℝ) - 2 := by
    have := Real.cosh_eq (s / 2)
    have := Real.exp_pos (-(s / 2))
    linarith
  have := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at this
  linarith

lemma ratio_le (g : ℕ) (hg : 2 ≤ g) (s : ℝ) (hs : 0 < s)
    (h : s ≤ 2 * Real.log (4 * (g : ℝ) - 2)) :
    ((g : ℝ) / Real.log g ^ 2) * (s ^ 2 / (4 * π * ((g : ℝ) - 1))) ≤ OMA.S_mo_136408.bound g := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hl : Real.log (4 * (g : ℝ) - 2) ≤ Real.log (4 * (g : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hs2 : s ^ 2 ≤ 4 * Real.log (4 * (g : ℝ)) ^ 2 := by
    have : s ≤ 2 * Real.log (4 * (g : ℝ)) := by linarith
    nlinarith
  have hlg : 0 < Real.log (g : ℝ) := Real.log_pos (by linarith)
  have hg1 : 0 < (g : ℝ) - 1 := by linarith
  have key : OMA.S_mo_136408.bound g =
      ((g : ℝ) / Real.log g ^ 2) * (4 * Real.log (4 * (g : ℝ)) ^ 2 / (4 * π * ((g : ℝ) - 1))) := by
    unfold OMA.S_mo_136408.bound
    field_simp
  rw [key]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_right hs2 (by positivity)

lemma tendsto_bound : Tendsto OMA.S_mo_136408.bound atTop (𝓝 (1 / π)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => Real.log 4 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have h2 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ => (1 / π) * (1 + Real.log 4 / Real.log (n : ℝ)) ^ 2 *
      (1 / (1 - 1 / (n : ℝ)))) atTop (𝓝 ((1 / π) * (1 + 0) ^ 2 * (1 / (1 - 0)))) := by
    refine Tendsto.mul (Tendsto.mul tendsto_const_nhds ((tendsto_const_nhds.add h1).pow 2)) ?_
    exact tendsto_const_nhds.div (tendsto_const_nhds.sub h2) (by norm_num)
  simp only [add_zero, one_pow, mul_one, sub_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlg : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold OMA.S_mo_136408.bound
  rw [Real.log_mul (by norm_num) (by linarith)]
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  field_simp
  ring

end OMA.P_mo_136408

theorem OMA.solution : type_of% @OMA.S_mo_136408.main := by
  refine ⟨fun g hg s hs h => ?_, OMA.P_mo_136408.tendsto_bound⟩
  have h1 := OMA.P_mo_136408.sys_le g hg s hs h
  exact ⟨h1, OMA.P_mo_136408.ratio_le g hg s hs h1⟩
