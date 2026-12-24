import OMAStatements.S_mo_477605

open OMA.S_mo_477605
open Filter Topology Set Real

private theorem leftPeak (k u : ℝ) (hu : 0 < u) (h : u ≤ 1) :
    peak k 1 u = u ^ (k - 1) := by
  rw [peak, if_pos hu, abs_of_nonpos (Real.log_nonpos hu.le h), Real.rpow_one,
    Real.rpow_def_of_pos hu]
  congr 1
  ring

private theorem rightPeak (k u : ℝ) (h : 1 ≤ u) :
    peak k 1 u = u ^ (-k - 1) := by
  rw [peak, if_pos (zero_lt_one.trans_le h), abs_of_nonneg (Real.log_nonneg h),
    Real.rpow_one, Real.rpow_def_of_pos (zero_lt_one.trans_le h)]
  congr 1
  ring

theorem OMA.solution : type_of% @OMA.S_mo_477605.main := by
  intro k hk
  have hpos : ∀ᶠ u : ℝ in 𝓝 1, 0 < u := Ioi_mem_nhds zero_lt_one
  have hpw (a : ℝ) : HasDerivAt (fun u : ℝ => u ^ a) a 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := a)
      (Or.inl one_ne_zero))
  have hl : HasDerivWithinAt (peak k 1) (k - 1) (Iic 1) 1 := by
    apply (hpw (k - 1)).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [hpos.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with u hu h
      exact leftPeak k u hu h
    · exact leftPeak k 1 zero_lt_one le_rfl
  have hr : HasDerivWithinAt (peak k 1) (-k - 1) (Ici 1) 1 :=
    (hpw (-k - 1)).hasDerivWithinAt.congr_of_mem (fun u hu => rightPeak k u hu) (by simp)
  refine ⟨?_, ⟨hl, hr, ?_, ?_⟩, ?_, leftPeak k, ?_⟩
  · intro p hp
    have hlog : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log (x := (1 : ℝ)) one_ne_zero
    have hab : HasDerivAt (fun x : ℝ => |x| ^ p) 0 (Real.log 1) := by
      simpa using hasDerivAt_abs_rpow 0 hp
    have hpow : HasDerivAt (fun x : ℝ => |Real.log x| ^ p) 0 1 := by
      simpa [Function.comp_def] using hab.comp 1 hlog
    have H := ((hpow.const_mul (-k)).sub hlog).exp
    have H' : HasDerivAt (fun u : ℝ => Real.exp (-k * |Real.log u| ^ p - Real.log u)) (-1) 1 := by
      simpa [Real.zero_rpow (show p ≠ 0 by linarith)] using H
    apply H'.congr_of_eventuallyEq
    filter_upwards [hpos] with u hu
    simp [peak, hu]
  · intro hd
    have h₁ := hl.derivWithin (uniqueDiffWithinAt_Iic 1)
    have h₂ := hr.derivWithin (uniqueDiffWithinAt_Ici 1)
    rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 1)] at h₁
    rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 1)] at h₂
    linarith
  · have ha : HasDerivAt (fun h : ℝ => 1 + h) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have hb : HasDerivAt (fun h : ℝ => 1 - h) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    have ha' : HasDerivAt (fun u : ℝ => u ^ (-k - 1)) (-k - 1) (1 + 0) := by
      simpa using hpw (-k - 1)
    have hb' : HasDerivAt (fun u : ℝ => u ^ (k - 1)) (k - 1) (1 - 0) := by
      simpa using hpw (k - 1)
    have H : HasDerivAt (fun h : ℝ => ((1 + h) ^ (-k - 1) - (1 - h) ^ (k - 1)) / 2) (-1) 0 := by
      convert (((ha'.comp 0 ha).sub (hb'.comp 0 hb)).div_const 2) using 1 <;> first | rfl | ring | (try simp [Function.comp_def]; ring)
    apply H.tendsto_slope_zero_right.congr'
    have hlt : ∀ᶠ h : ℝ in 𝓝 0, h < 1 := Iio_mem_nhds (by norm_num)
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      hlt.filter_mono nhdsWithin_le_nhds] with h hp hh
    change 0 < h at hp
    change h < 1 at hh
    rw [rightPeak k _ (by linarith), leftPeak k _ (by linarith) (by linarith)]
    simp only [zero_add, add_zero, sub_zero, Real.one_rpow, sub_self, zero_div, smul_eq_mul]
    field_simp
  · intro p hp hp' hd
    have hc : DifferentiableAt ℝ (fun x : ℝ => peak k p (Real.exp x)) 0 := by
      have hde : DifferentiableAt ℝ (peak k p) (Real.exp 0) := by simpa using hd
      exact hde.comp 0 Real.differentiableAt_exp
    have hn : peak k p (Real.exp 0) ≠ 0 := by
      simp [peak, Real.zero_rpow hp.ne']
    have hd' := ((hc.log hn).add (differentiableAt_id (𝕜 := ℝ) (x := (0 : ℝ)))).div_const (-k)
    have hdiff : DifferentiableAt ℝ (fun x : ℝ => |x| ^ p) 0 := by
      apply hd'.congr_of_eventuallyEq
      filter_upwards with x
      simp only [peak, Real.exp_pos, if_true, Real.log_exp, Pi.add_apply, id_eq]
      field_simp
      <;> ring
    have H : Tendsto (fun t : ℝ => t ^ (p - 1)) (𝓝[>] 0)
      (𝓝 (deriv (fun x : ℝ => |x| ^ p) 0)) := by
      apply tendsto_nhdsWithin_congr _ hdiff.hasDerivAt.tendsto_slope_zero_right
      intro x hx
      change 0 < x at hx
      simp only [zero_add, abs_zero, Real.zero_rpow hp.ne', sub_zero, smul_eq_mul, abs_of_pos hx]
      have heq : x ^ p = x * x ^ (p - 1) := by
        nth_rw 1 [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_add hx, Real.rpow_one]
      rw [heq]
      field_simp
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hp')) _ H
  · intro p m u hp hu hu' h
    have hlog : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu hu')
    rw [peak, if_pos hu, abs_of_neg (Real.log_neg hu hu'), Real.rpow_def_of_pos hu, Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_right h hlog.le
    have heq : (-Real.log u) ^ (p - 1) * (-Real.log u) = (-Real.log u) ^ p := by
      calc
        _ = (-Real.log u) ^ (p - 1) * (-Real.log u) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (-Real.log u) ^ (p - 1 + 1) := (Real.rpow_add hlog _ _).symm
        _ = _ := by congr 1; ring
    rw [mul_assoc, heq] at hmul
    linarith
