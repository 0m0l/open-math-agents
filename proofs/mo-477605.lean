import OMAStatements.S_mo_477605

open Set Filter Topology
open OMA.S_mo_477605

namespace Peak477605

private noncomputable def branch (k p s u : ℝ) : ℝ :=
  Real.exp (-k * (s * Real.log u) ^ p - Real.log u)

private theorem branch_slope (k p s : ℝ) (hp : 1 ≤ p) :
    HasDerivAt (branch k p s) (-k * (p * (0 : ℝ) ^ (p - 1) * s) - 1) 1 := by
  have hl : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log (show (1 : ℝ) ≠ 0 by norm_num)
  have hpow := (hl.const_mul s).rpow_const (p := p) (Or.inr hp)
  change HasDerivAt (fun u => Real.exp (-k * (s * Real.log u) ^ p - Real.log u)) _ 1
  apply (((hpow.const_mul (-k)).sub hl).exp).congr_deriv
  simp only [Pi.sub_apply, Real.log_one, mul_zero, Real.zero_rpow (by linarith : p ≠ 0),
    sub_zero, Real.exp_zero, one_mul, mul_one]
  ring

private theorem left_slope (k p : ℝ) (hp : 1 ≤ p) :
    HasDerivWithinAt (peak k p) (-k * (p * (0 : ℝ) ^ (p - 1) * (-1)) - 1) (Iic 1) 1 := by
  apply (branch_slope k p (-1) hp).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Iic
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with u hu hpos
  have h₁ : u ≤ 1 := hu
  have h₂ : 0 < u := hpos
  simp [peak, branch, h₂, abs_of_nonpos (Real.log_nonpos h₂.le h₁)]

private theorem right_slope (k p : ℝ) (hp : 1 ≤ p) :
    HasDerivWithinAt (peak k p) (-k * (p * (0 : ℝ) ^ (p - 1) * 1) - 1) (Ici 1) 1 := by
  apply (branch_slope k p 1 hp).hasDerivWithinAt.congr_of_mem _ self_mem_Ici
  intro u hu
  have h₁ : 1 ≤ u := hu
  have h₂ : 0 < u := lt_of_lt_of_le zero_lt_one h₁
  simp [peak, branch, h₂, abs_of_nonneg (Real.log_nonneg h₁)]

private theorem cusp_left_value (k u : ℝ) (hu : 0 < u) (hu₁ : u ≤ 1) :
    peak k 1 u = u ^ (k - 1) := by
  rw [peak, if_pos hu, abs_of_nonpos (Real.log_nonpos hu.le hu₁), Real.rpow_one,
    Real.rpow_def_of_pos hu]
  congr 1
  ring

private theorem cusp_right_value (k u : ℝ) (hu₁ : 1 ≤ u) :
    peak k 1 u = u ^ (-k - 1) := by
  have hu := lt_of_lt_of_le zero_lt_one hu₁
  rw [peak, if_pos hu, abs_of_nonneg (Real.log_nonneg hu₁), Real.rpow_one,
    Real.rpow_def_of_pos hu]
  congr 1
  ring

private theorem cusp_central (k : ℝ) :
    Tendsto (fun h : ℝ => (peak k 1 (1+h) - peak k 1 (1-h)) / (2*h))
      (𝓝[>] 0) (𝓝 (-1)) := by
  have hp : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hm : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hright := hp.rpow_const (p := -k-1) (Or.inl (by norm_num))
  have hleft := hm.rpow_const (p := k-1) (Or.inl (by norm_num))
  have hd : HasDerivAt (fun h : ℝ => ((1+h)^(-k-1) - (1-h)^(k-1))/2) (-1) 0 := by
    apply ((hright.sub hleft).div_const 2).congr_deriv
    simp
    ring
  apply hd.tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with h hpos hsmall
  have hp' : 0 < h := hpos
  have hm' : h < 1 := hsmall
  rw [cusp_right_value k _ (by linarith), cusp_left_value k _ (by linarith) (by linarith)]
  simp
  ring

private theorem sharp (k p : ℝ) (hk : 0 < k) (hp : 0 < p) (hp₁ : p < 1) :
    ¬DifferentiableAt ℝ (peak k p) 1 := by
  intro hf
  have he : DifferentiableAt ℝ (fun t : ℝ => peak k p (Real.exp t)) 0 := by
    exact DifferentiableAt.comp 0 (by simpa using hf) Real.differentiableAt_exp
  have hlog := he.log (by simp [peak, Real.zero_rpow hp.ne'])
  have habs : DifferentiableAt ℝ (fun t : ℝ => |t| ^ p) 0 := by
    have h := (hlog.add differentiableAt_id).div_const (-k)
    suffices heq : (fun t : ℝ => |t| ^ p) =
        (fun t : ℝ => (Real.log (peak k p (Real.exp t)) + t) / -k) by
      rw [heq]
      exact h
    funext t
    simp only [peak, if_pos (Real.exp_pos _), Real.log_exp]
    field_simp [hk.ne']
    ring
  let d := deriv (fun t : ℝ => |t| ^ p) 0
  have hfinite : Tendsto (fun t : ℝ => t^(p-1)) (𝓝[>] 0) (𝓝 d) := by
    apply tendsto_nhdsWithin_congr _ habs.hasDerivAt.tendsto_slope_zero_right
    intro t (ht : 0 < t)
    simp only [zero_add, abs_of_pos ht, abs_zero, Real.zero_rpow hp.ne', sub_zero, smul_eq_mul]
    have hid := Real.rpow_add_one ht.ne' (p-1)
    rw [sub_add_cancel] at hid
    rw [hid]
    field_simp
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_neg_nhdsGT_zero (by linarith : p-1<0)) d hfinite


end Peak477605

open Peak477605

theorem OMA.solution : type_of% @OMA.S_mo_477605.main := by
  intro k hk
  constructor
  · intro p hp
    have hl := left_slope k p hp.le
    have hr := right_slope k p hp.le
    simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)] at hl hr
    simpa [Iic_union_Ici] using hl.union hr
  constructor
  · have hl : HasDerivWithinAt (peak k 1) (k - 1) (Iic 1) 1 := by
      simpa using left_slope k 1 le_rfl
    have hr : HasDerivWithinAt (peak k 1) (-k - 1) (Ici 1) 1 := by
      simpa using right_slope k 1 le_rfl
    refine ⟨hl, hr, ?_, cusp_central k⟩
    intro hd
    have h₁ := hl.derivWithin (uniqueDiffOn_Iic _ _ self_mem_Iic)
    have h₂ := hr.derivWithin (uniqueDiffOn_Ici _ _ self_mem_Ici)
    rw [hd.derivWithin (uniqueDiffOn_Iic _ _ self_mem_Iic)] at h₁
    rw [hd.derivWithin (uniqueDiffOn_Ici _ _ self_mem_Ici)] at h₂
    linarith
  constructor
  · exact fun p hp hp₁ => sharp k p hk hp hp₁
  constructor
  · exact cusp_left_value k
  · intro p m u _ hu hu₁ hcut
    have ht : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu hu₁)
    have hid : (-Real.log u) ^ p = (-Real.log u) ^ (p - 1) * (-Real.log u) := by
      convert Real.rpow_add_one ht.ne' (p - 1) using 2
      ring
    rw [peak, if_pos hu, abs_of_nonpos (Real.log_nonpos hu.le hu₁.le),
      hid, Real.rpow_def_of_pos hu, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hcut ht.le]
