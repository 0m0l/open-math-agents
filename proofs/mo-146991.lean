import OMAStatements.S_mo_146991

open OMA.S_mo_146991
open Set MeasureTheory Filter

namespace OMA.P_mo_146991

lemma strip_open : IsOpen strip := by
  exact (isOpen_Ioi.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

lemma strip_convex : Convex ℝ strip := by
  exact (convex_Ioi (1 : ℝ)).linear_preimage Complex.reLm |>.inter
    ((convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.imLm)

lemma two_mem : (2 : ℂ) ∈ strip := by
  norm_num [strip]

lemma zero_mem : (0 : ℂ) ∈ disk := by
  simp [disk]

lemma slit {z : ℂ} (hz : z ∈ strip) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by have h := hz.1; change 1 < z.re at h; linarith))

lemma norm_gt {z : ℂ} (hz : z ∈ strip) : 1 < ‖z‖ :=
  lt_of_lt_of_le hz.1 (Complex.re_le_norm z)

lemma rhs_int : IntegrableOn (fun z => ‖rhs z‖ ^ 2) domain := by
  have hreal : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have him : (volume : Measure ℝ) (Ioo (-1) 1) ≠ ⊤ := by simp
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-1) 1) :=
    integrableOn_const him
  have hp : IntegrableOn (fun p : ℝ × ℝ => p.1 ^ (-2 : ℝ)) (Ioi 1 ×ˢ Ioo (-1) 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa using hreal.mul_prod hc
  have hz : IntegrableOn (fun z : ℂ => z.re ^ (-2 : ℝ)) strip := by
    exact (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding).mpr hp
  have hd : IntegrableOn (fun _ : ℂ => (1 : ℝ)) disk :=
    integrableOn_const (by unfold disk; exact measure_ball_lt_top.ne)
  have hdom : IntegrableOn (fun z : ℂ × ℂ => z.1.re ^ (-2 : ℝ)) domain := by
    rw [domain, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa using hz.mul_prod hd
  apply hdom.mono'
  · exact (show Measurable (fun z => ‖rhs z‖ ^ 2) by unfold rhs; fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (strip_open.prod Metric.isOpen_ball).measurableSet] with z hz
    have h := hz.1.1
    change 1 < z.1.re at h
    have hn := Complex.re_le_norm z.1
    have hpos : 0 < z.1.re := by linarith
    have hnpos : 0 < ‖z.1‖ := hpos.trans_le hn
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), rhs, norm_inv,
      Real.rpow_neg_eq_inv_rpow, Real.rpow_two]
    exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hnpos hpos).2 hn) 2

lemma fiber_constant (u : ℂ × ℂ → ℂ) (hu : Solves u) {v : ℂ} (hv : v ∈ disk) :
    ∃ a : ℂ, ∀ w ∈ strip, u (w, v) = Complex.log w + a := by
  have hder (w : ℂ) (hw : w ∈ strip) :
      HasDerivAt (fun x : ℂ => u (x, v)) w⁻¹ w := hu.2 (w, v) ⟨hw, hv⟩
  exact strip_open.exists_eq_add_of_deriv_eq strip_convex.isPreconnected
    (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (Complex.hasDerivAt_log (slit hw)).differentiableAt.differentiableWithinAt)
    (fun w hw => (hder w hw).deriv.trans (Complex.hasDerivAt_log (slit hw)).deriv.symm)

lemma tail_large (u : ℂ × ℂ → ℂ) (hu : Solves u) {v : ℂ} (hv : v ∈ disk) (M : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ w ∈ strip, R < w.re → M < ‖u (w, v)‖ := by
  obtain ⟨a, ha⟩ := fiber_constant u hu hv
  refine ⟨max 1 (Real.exp (M - a.re)), le_max_left _ _, ?_⟩
  intro w hw hR
  have hn := norm_gt hw
  have hl : M - a.re < Real.log ‖w‖ :=
    (Real.lt_log_iff_exp_lt (by linarith)).2
      ((lt_of_le_of_lt (le_max_right _ _) hR).trans_le (Complex.re_le_norm w))
  have hr := Complex.re_le_norm (u (w, v))
  rw [ha w hw, Complex.add_re, Complex.log_re] at hr
  rw [ha w hw]
  linarith

lemma fiber_not_int (u : ℂ × ℂ → ℂ) (hu : Solves u) {v : ℂ} (hv : v ∈ disk) :
    ¬ IntegrableOn (fun w => ‖u (w, v)‖ ^ 2) strip := by
  intro h
  obtain ⟨R, hR, hlarge⟩ := tail_large u hu hv 1
  let T : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Ioi R ×ˢ Ioo (-1) 1)
  have hT : MeasurableSet T :=
    (measurableSet_Ioi.prod measurableSet_Ioo).preimage Complex.measurableEquivRealProd.measurable
  have hsub : T ⊆ strip := by
    intro w hw
    change R < w.re ∧ w.im ∈ Ioo (-1) 1 at hw
    exact ⟨hR.trans_lt hw.1, hw.2⟩
  have hi : IntegrableOn (fun _ : ℂ => (1 : ℝ)) T := by
    apply (h.mono_set hsub).mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem hT] with w hw
    have hwR : R < w.re := hw.1
    have hh := hlarge w (hsub hw) hwR
    simp only [norm_one]
    nlinarith
  have hp : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Ioi R ×ˢ Ioo (-1) 1) :=
    (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding).mp hi
  have hfin := ((integrableOn_const_iff (by finiteness)).mp hp)
  rcases hfin with hzero | hfin
  · norm_num at hzero
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi, Real.volume_Ioo] at hfin
    simp at hfin

end OMA.P_mo_146991

open OMA.P_mo_146991

theorem OMA.solution : type_of% @OMA.S_mo_146991.main := by
  refine ⟨strip_open.prod Metric.isOpen_ball, strip_convex.prod (convex_ball _ _),
    ⟨(2, 0), two_mem, zero_mem⟩, ?_, ?_, rhs_int, ?_, ?_, ?_⟩
  · intro z hz
    exact (differentiableAt_fst.inv (Complex.slitPlane_ne_zero (slit hz.1))).differentiableWithinAt
  · intro z hz
    rw [rhs, norm_inv]
    exact (inv_le_one₀ (by have h := norm_gt hz.1; linarith)).2 (norm_gt hz.1).le
  · refine ⟨fun z => Complex.log z.1, ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      exact ((Complex.hasDerivAt_log (slit hz.1)).differentiableAt.comp z
        differentiableAt_fst).differentiableWithinAt
    · intro z hz
      exact Complex.hasDerivAt_log (slit hz.1)
    · intro z hz
      exact ⟨Complex.log_re _, abs_le.mpr ⟨(Complex.neg_pi_lt_log_im _).le, Complex.log_im_le_pi _⟩⟩
  · intro u hu hi
    rw [domain, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
    have hpos : 0 < (volume : Measure ℂ) disk := Metric.measure_ball_pos _ _ zero_lt_one
    haveI : NeZero ((volume : Measure ℂ) disk) := ⟨hpos.ne'⟩
    obtain ⟨v, hv1, hv2⟩ := (hi.prod_left_ae.and (ae_restrict_mem Metric.isOpen_ball.measurableSet)).exists
    exact fiber_not_int u hu hv2 hv1
  · intro u hu M
    obtain ⟨R, hR, hlarge⟩ := tail_large u hu zero_mem M
    have hw : ((R + 1 : ℝ) : ℂ) ∈ strip := by
      simp [strip]; linarith
    exact ⟨(_, 0), ⟨hw, zero_mem⟩, hlarge _ hw (by simp)⟩
