import OMAStatements.S_mo_143126

open OMA.S_mo_143126
open MeasureTheory Filter Topology Set

namespace OMA.P_mo_143126

lemma base_pos (σ x : ℝ) : 0 < denomBase σ x := by
  unfold denomBase
  positivity

lemma smooth_diff (α β σ L : ℝ) : Differentiable ℝ (smoothFactor α β σ L) := by
  have hb : Differentiable ℝ (denomBase σ) := by unfold denomBase; fun_prop
  have hp : Differentiable ℝ (fun x => denomBase σ x ^ L) :=
    hb.rpow_const (fun x => Or.inl (base_pos σ x).ne')
  have hc : Differentiable ℝ (fun x => (denomBase σ x : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp hb
  have hd : Differentiable ℝ (fun x => (↑(denomBase σ x ^ L) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp hp
  unfold smoothFactor
  apply Differentiable.div _ hd (fun x => Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (base_pos σ x) _).ne')
  apply Differentiable.cexp
  exact Differentiable.div (by fun_prop) hc (fun x => Complex.ofReal_ne_zero.mpr (base_pos σ x).ne')

lemma tail (α β σ L : ℝ) (hσ : 0 < σ) (hL : 0 < L) (ε : ℝ) (hε : 0 < ε) :
    IntegrableOn (integrandOne α β σ L) (Ioi ε) := by
  let B := max ε (σ ^ 2)⁻¹
  have hB : 0 < B := hε.trans_le (le_max_left _ _)
  have hf : ContinuousOn (integrandOne α β σ L) (Ioi 0) := by
    unfold integrandOne
    exact (smooth_diff α β σ L).continuous.continuousOn.div
      Complex.continuous_ofReal.continuousOn (fun x hx => Complex.ofReal_ne_zero.mpr (ne_of_gt hx))
  have hc : IntegrableOn (integrandOne α β σ L) (Ioc ε B) :=
    ((hf.mono (fun x hx => hε.trans_le hx.1)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_left ε (σ ^ 2)⁻¹)]
  apply hc.union
  have hm : Measurable (integrandOne α β σ L) :=
    (smooth_diff α β σ L).continuous.measurable.div Complex.continuous_ofReal.measurable
  refine ((integrableOn_Ioi_rpow_of_lt (a := -L - 1) (by linarith) hB).const_mul
    (Real.exp (max α 0))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx₀ : 0 < x := hB.trans hx
  have hb : 1 ≤ denomBase σ x := le_add_of_nonneg_right (by positivity)
  have hmul : 1 ≤ x * σ ^ 2 := by
    have h : (σ ^ 2)⁻¹ ≤ x := (le_max_right ε _).trans (le_of_lt hx)
    simpa [ne_of_gt (show 0 < σ ^ 2 by positivity)] using
      mul_le_mul_of_nonneg_right h (sq_nonneg σ)
  have hxb : x ≤ denomBase σ x := by
    have h := mul_le_mul_of_nonneg_left hmul hx₀.le
    unfold denomBase
    nlinarith only [h]
  have ha : α / denomBase σ x ≤ max α 0 := by
    rw [div_le_iff₀ (base_pos σ x)]
    exact (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hb)
  have hn : ‖integrandOne α β σ L x‖ =
      Real.exp (α / denomBase σ x) / denomBase σ x ^ L / x := by
    simp [integrandOne, smoothFactor, norm_div, Complex.norm_exp,
      Complex.mul_re, Complex.mul_im, Complex.norm_of_nonneg, hx₀.le,
      abs_of_nonneg hx₀.le, abs_of_pos (Real.rpow_pos_of_pos (base_pos σ x) L)]
  rw [hn, sub_eq_add_neg, Real.rpow_add hx₀, Real.rpow_neg hx₀.le, Real.rpow_neg_one]
  calc
    _ ≤ Real.exp (max α 0) / x ^ L / x := by
      gcongr
    _ = _ := by ring

end OMA.P_mo_143126

open OMA.P_mo_143126

theorem OMA.solution : type_of% @OMA.S_mo_143126.main := by
  intro α β σ L hσ
  let f := integrandOne α β σ L
  let s := smoothFactor α β σ L
  let d := dslope s 0
  let A := Real.exp α
  let g : ℝ → ℂ := fun x => ((A * x⁻¹ : ℝ) : ℂ)
  have hd : Continuous d := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact continuousAt_dslope_same.mpr (smooth_diff α β σ L 0)
    · exact (continuousAt_dslope_of_ne hx).mpr ((smooth_diff α β σ L).continuous.continuousAt)
  have hsz : s 0 = (A : ℂ) := by simp [s, A, smoothFactor, denomBase, Complex.ofReal_exp]
  have hsplit (x : ℝ) (hx : 0 < x) : f x = d x + g x := by
    simp only [f, d, g, integrandOne, ← show s = smoothFactor α β σ L from rfl,
      dslope_of_ne _ hx.ne', slope, sub_zero, hsz, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_inv, vsub_eq_sub]
    ring
  constructor
  · intro δ hδ hf
    have hdi : IntegrableOn d (Ioo 0 δ) :=
      (hd.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hg : IntegrableOn g (Ioo 0 δ) :=
      (hf.sub hdi).congr_fun (fun x hx => by change f x - d x = g x; rw [hsplit x hx.1]; abel) measurableSet_Ioo
    have hr : IntegrableOn (fun x => A⁻¹ * (g x).re) (Ioo 0 δ) := hg.re.const_mul A⁻¹
    have hi : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 δ) := by
      refine hr.congr_fun (fun x _ => ?_) measurableSet_Ioo
      change A⁻¹ * (g x).re = x ^ (-1 : ℝ)
      rw [show (g x).re = A * x⁻¹ from Complex.ofReal_re _, ← mul_assoc,
        inv_mul_cancel₀ (Real.exp_pos α).ne', one_mul, Real.rpow_neg_one]
    exact (lt_irrefl _ (intervalIntegral.integrableOn_Ioo_rpow_iff hδ |>.mp hi))
  · intro hL
    have ht : ∀ ε : ℝ, 0 < ε → IntegrableOn f (Ioi ε) := tail α β σ L hσ hL
    refine ⟨ht, ?_, ?_⟩
    · refine ⟨(∫ x in (0 : ℝ)..1, d x) + ∫ x in Ioi 1, f x, ?_⟩
      have hc : Continuous (fun ε : ℝ => (∫ x in ε..1, d x) + ∫ x in Ioi 1, f x) := by
        simp only [intervalIntegral.integral_symm (1 : ℝ)]
        exact (intervalIntegral.continuous_primitive (fun a b => hd.intervalIntegrable a b) 1).neg.add_const _
      refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, (Iio_mem_nhds zero_lt_one :
        Iio (1 : ℝ) ∈ 𝓝 0) |> nhdsWithin_le_nhds] with ε hε hε₁
      change 0 < ε at hε
      change ε < 1 at hε₁
      have hg : IntervalIntegrable g volume ε 1 := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hε₁.le]
        exact (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx => (hε.trans_le hx.1).ne'))))
      rw [← intervalIntegral.integral_interval_add_Ioi (ht ε hε) (ht 1 zero_lt_one)]
      have he : (∫ x in ε..1, f x) = (∫ x in ε..1, d x) + ∫ x in ε..1, g x := by
        rw [← intervalIntegral.integral_add (hd.intervalIntegrable _ _) hg]
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hε₁.le]
        exact fun x hx => hsplit x (hε.trans_le hx.1)
      have hgi : (∫ x in ε..1, g x) = -((A * Real.log ε : ℝ) : ℂ) := by
        change (∫ x in ε..1, ((A * x⁻¹ : ℝ) : ℂ)) = _
        rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
          integral_inv_of_pos hε zero_lt_one, one_div, Real.log_inv]
        push_cast
        ring
      rw [he, hgi]
      change _ = _ + ((A * Real.log ε : ℝ) : ℂ)
      abel
    · rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
      refine IntegrableOn.union ?_ (ht 1 zero_lt_one).im
      have hi : IntegrableOn (fun x => (d x).im) (Ioc 0 1) :=
        ((hd.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).im
      refine hi.congr_fun ?_ measurableSet_Ioc
      intro x hx
      change (d x).im = (f x).im
      simp [hsplit x hx.1, g]
