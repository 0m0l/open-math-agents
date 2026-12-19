import OMAStatements.S_mo_435305
import Mathlib

namespace OMA.W253

open Filter MeasureTheory Set Topology ContDiff OMA.S_mo_435305

theorem weakOf (s : Set Plane) (e : Plane) (u Lu : Plane → ℝ)
    (hu : ∀ p ∈ s, HasLineDerivAt ℝ u (Lu p) p e) (hui : IntegrableOn u s)
    (hLi : IntegrableOn Lu s) : WeakPartial s e u Lu := by
  intro φ hφ hc hts
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφ0 : ∀ p, p ∉ s → φ p = 0 :=
    fun p hp => image_eq_zero_of_notMem_tsupport (fun h => hp (hts h))
  have hdφ0 : ∀ p, p ∉ s → fderiv ℝ φ p e = 0 := fun p hp => by
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hp (hts h))]; rfl
  have key : ∀ (w ψ : Plane → ℝ), IntegrableOn w s → Continuous ψ → HasCompactSupport ψ →
      (∀ p, p ∉ s → ψ p = 0) → Integrable (fun p => w p * ψ p) := by
    intro w ψ hw hψc hψs hψ0
    rw [← integrableOn_iff_integrable_of_support_subset (s := s)]
    · obtain ⟨C, hC⟩ := hψc.bounded_above_of_compact_support hψs
      exact hw.mul_bdd hψc.aestronglyMeasurable (Filter.Eventually.of_forall hC)
    · intro p hp
      by_contra hps
      exact hp (by simp [hψ0 p hps])
  have hdc : Continuous (fun p => fderiv ℝ φ p e) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have IBP := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := u) (f' := Lu) (g := φ) (g' := fun p => fderiv ℝ φ p e) (v := e)
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (key Lu φ hLi hφ.continuous hc hφ0)
    (key u (fun p => fderiv ℝ φ p e) hui hdc (hc.fderiv_apply ℝ e) hdφ0)
    (key u φ hui hφ.continuous hc hφ0)
    (fun x hx => hu x (hts hx))
    (fun x _ => (hφd x).hasFDerivAt.hasLineDerivAt e)
  simp only [ContinuousLinearMap.mul_apply'] at IBP
  unfold directionalDerivative
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by simp [hdφ0 p hp]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by simp [hφ0 p hp])]
  exact IBP

noncomputable def uv (p : Plane) : ℝ := if 0 < p.2 then Real.smoothTransition p.1 else 0

noncomputable def ux (p : Plane) : ℝ := if 0 < p.2 then deriv Real.smoothTransition p.1 else 0

theorem sT_diff : Differentiable ℝ Real.smoothTransition :=
  (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero

theorem uv_x (p : Plane) : HasLineDerivAt ℝ uv (ux p) p (1, 0) := by
  unfold HasLineDerivAt
  have e : (fun t : ℝ => uv (p + t • ((1 : ℝ), (0 : ℝ)))) =
      fun t => if 0 < p.2 then Real.smoothTransition (p.1 + t) else 0 := by
    funext t; simp [uv]
  rw [e]
  by_cases h : 0 < p.2
  · simp only [h, if_true, ux]
    have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (p.1 + 0)) (p.1 + 0) :=
      sT_diff.differentiableAt.hasDerivAt
    have := hd.comp_const_add
    simpa using this
  · simp only [h, if_false, ux]
    exact hasDerivAt_const _ _

theorem uv_y (p : Plane) (hp : p ∈ slitDisk) : HasLineDerivAt ℝ uv 0 p (0, 1) := by
  unfold HasLineDerivAt
  have e : (fun t : ℝ => uv (p + t • ((0 : ℝ), (1 : ℝ)))) =
      fun t => if 0 < p.2 + t then Real.smoothTransition p.1 else 0 := by
    funext t; simp [uv]
  rw [e]
  rcases lt_trichotomy p.2 0 with h | h | h
  · apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds (show (0 : ℝ) < -p.2 by linarith)] with t ht
    have : ¬ 0 < p.2 + t := by linarith
    simp [this]
  · have hp1 : p.1 < 0 := by
      by_contra hneg
      exact hp.2 ⟨not_lt.1 hneg, h⟩
    have : Real.smoothTransition p.1 = 0 := Real.smoothTransition.zero_of_nonpos hp1.le
    simp only [this, ite_self]
    exact hasDerivAt_const _ _
  · apply (hasDerivAt_const (0 : ℝ) (Real.smoothTransition p.1)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (show -p.2 < (0 : ℝ) by linarith)] with t ht
    have : 0 < p.2 + t := by linarith
    simp [this]

theorem slit_sub : slitDisk ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  rintro p ⟨hp, -⟩
  have hp' : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
  have h1 : p.1 ^ 2 < 1 := by nlinarith [sq_nonneg p.2]
  have h2 : p.2 ^ 2 < 1 := by nlinarith [sq_nonneg p.1]
  have a1 := abs_lt.1 (sq_lt_one_iff_abs_lt_one _ |>.1 h1)
  have a2 := abs_lt.1 (sq_lt_one_iff_abs_lt_one _ |>.1 h2)
  exact ⟨⟨a1.1.le, a1.2.le⟩, ⟨a2.1.le, a2.2.le⟩⟩

theorem genInt (h : ℝ → ℝ) (hh : Continuous h) :
    IntegrableOn (fun p : Plane => if 0 < p.2 then h p.1 else 0) slitDisk := by
  have e : (fun p : Plane => if 0 < p.2 then h p.1 else 0) =
      Set.indicator {p : Plane | 0 < p.2} (fun p => h p.1) := by
    funext p; simp [Set.indicator]
  rw [e]
  apply Integrable.indicator _ (measurableSet_lt measurable_const measurable_snd)
  have hK : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  exact ((hh.comp continuous_fst).continuousOn.integrableOn_compact hK).mono_set slit_sub

theorem isOpen_slit : IsOpen slitDisk := by
  have h1 : IsOpen disk := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsClosed {p : Plane | 0 ≤ p.1 ∧ p.2 = 0} :=
    (isClosed_le continuous_const continuous_fst).inter (isClosed_eq continuous_snd continuous_const)
  exact h1.inter h2.isOpen_compl

noncomputable def u0 : Sobolev slitDisk where
  value := uv
  dx := ux
  dy := fun _ => 0
  value_integrable := genInt _ Real.smoothTransition.continuous
  dx_integrable := genInt _ ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl)
  dy_integrable := integrableOn_zero
  weak_x := weakOf _ _ uv ux (fun p _ => uv_x p) (genInt _ Real.smoothTransition.continuous)
    (genInt _ ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl))
  weak_y := weakOf _ _ uv (fun _ => 0) uv_y (genInt _ Real.smoothTransition.continuous)
    integrableOn_zero

noncomputable def ba : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 20, 1 / 10, by norm_num, by norm_num⟩

noncomputable def bb : ContDiffBump (0 : ℝ) := ⟨1 / 20, 1 / 10, by norm_num, by norm_num⟩

noncomputable def phi0 (p : Plane) : ℝ := ba p.1 * bb p.2

theorem phi0_smooth : ContDiff ℝ ∞ phi0 :=
  (ba.contDiff.comp contDiff_fst).mul (bb.contDiff.comp contDiff_snd)

theorem phi0_zero (p : Plane) (hp : p ∉ Set.Icc (2 / 5 : ℝ) (3 / 5) ×ˢ Set.Icc (-1 / 10 : ℝ) (1 / 10)) :
    phi0 p = 0 := by
  unfold phi0
  by_cases h1 : p.1 ∈ Set.Icc (2 / 5 : ℝ) (3 / 5)
  · have h2 : p.2 ∉ Set.Icc (-1 / 10 : ℝ) (1 / 10) := fun h2 => hp ⟨h1, h2⟩
    have : bb p.2 = 0 := by
      apply bb.zero_of_le_dist
      show (1 / 10 : ℝ) ≤ dist p.2 0
      rw [Real.dist_eq, sub_zero]
      by_contra hlt
      rw [not_le, abs_lt] at hlt
      exact h2 ⟨by linarith [hlt.1], hlt.2.le⟩
    rw [this, mul_zero]
  · have : ba p.1 = 0 := by
      apply ba.zero_of_le_dist
      show (1 / 10 : ℝ) ≤ dist p.1 (1 / 2)
      rw [Real.dist_eq]
      by_contra hlt
      rw [not_le, abs_lt] at hlt
      exact h1 ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
    rw [this, zero_mul]

theorem phi0_ts : tsupport phi0 ⊆ Set.Icc (2 / 5 : ℝ) (3 / 5) ×ˢ Set.Icc (-1 / 10 : ℝ) (1 / 10) := by
  apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
  intro p hp
  by_contra h
  exact hp (phi0_zero p h)

theorem phi0_cs : HasCompactSupport phi0 :=
  HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc) phi0_zero

theorem rect_disk (p : Plane)
    (hp : p ∈ Set.Icc (2 / 5 : ℝ) (3 / 5) ×ˢ Set.Icc (-1 / 10 : ℝ) (1 / 10)) : p ∈ disk := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
  show p.1 ^ 2 + p.2 ^ 2 < 1
  nlinarith

theorem phi0_out (p : Plane) (hp : p ∉ disk) : p ∉ tsupport phi0 :=
  fun h => hp (rect_disk p (phi0_ts h))

theorem bb_diff : Differentiable ℝ bb := (bb.contDiff (n := 1)).differentiable one_ne_zero

theorem dphi0 (p : Plane) : fderiv ℝ phi0 p (0, 1) = ba p.1 * deriv bb p.2 := by
  have h := ((phi0_smooth.differentiable (by simp)) p).hasFDerivAt.hasLineDerivAt (0, 1)
  have h' : HasDerivAt (fun t : ℝ => phi0 (p + t • ((0 : ℝ), (1 : ℝ)))) (ba p.1 * deriv bb p.2) 0 := by
    have e : (fun t : ℝ => phi0 (p + t • ((0 : ℝ), (1 : ℝ)))) = fun t => ba p.1 * bb (p.2 + t) := by
      funext t; simp [phi0]
    rw [e]
    have hb : HasDerivAt bb (deriv bb (p.2 + 0)) (p.2 + 0) := bb_diff.differentiableAt.hasDerivAt
    have := (hb.comp_const_add).const_mul (ba p.1)
    simpa using this
  exact h.unique h'

theorem null_line : ∀ᵐ p : Plane, p.2 ≠ 0 := by
  rw [ae_iff]
  have : {p : Plane | ¬ p.2 ≠ 0} = Set.univ ×ˢ {(0 : ℝ)} := by
    ext p; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem int_b : ∫ y in Set.Ioi (0 : ℝ), deriv bb y = -1 := by
  have hint : Integrable (deriv bb) :=
    ((bb.contDiff (n := 1)).continuous_deriv le_rfl).integrable_of_hasCompactSupport
      bb.hasCompactSupport.deriv
  have htend : Tendsto bb atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    symm
    apply bb.zero_of_le_dist
    show (1 / 10 : ℝ) ≤ dist x 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
    linarith
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (f := bb) (f' := deriv bb)
    (fun x _ => bb_diff.differentiableAt.hasDerivAt) hint.integrableOn htend
  have hb0 : bb 0 = 1 := bb.one_of_mem_closedBall (Metric.mem_closedBall_self bb.rIn_pos.le)
  rw [h, hb0]; norm_num

theorem int_a : 0 < ∫ x : ℝ, Real.smoothTransition x * ba x := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 / 2 : ℝ))
  · exact Real.smoothTransition.continuous.mul ba.continuous
  · exact ba.hasCompactSupport.mul_left
  · intro x
    exact mul_nonneg (Real.smoothTransition.nonneg x) ba.nonneg
  · have h1 : ba (1 / 2) = 1 :=
      ba.one_of_mem_closedBall (Metric.mem_closedBall_self ba.rIn_pos.le)
    rw [h1, mul_one]
    exact (Real.smoothTransition.pos_of_pos (by norm_num)).ne'

theorem int_prod : ∫ p : Plane, uv p * (ba p.1 * deriv bb p.2) =
    (∫ x : ℝ, Real.smoothTransition x * ba x) * (-1) := by
  have e : (fun p : Plane => uv p * (ba p.1 * deriv bb p.2)) =
      fun p => (Real.smoothTransition p.1 * ba p.1) * (Set.indicator (Set.Ioi 0) (deriv bb) p.2) := by
    funext p
    by_cases h : 0 < p.2
    · simp [uv, h, Set.indicator]; ring
    · simp [uv, h, Set.indicator]
  rw [e, ← int_b, ← integral_indicator measurableSet_Ioi]
  have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ => Real.smoothTransition x * ba x) (Set.indicator (Set.Ioi 0) (deriv bb))
  rw [← Measure.volume_eq_prod] at this
  exact this

theorem notExt : ¬ ExtensionDomain slitDisk := by
  rintro ⟨E, c, -, hE⟩
  obtain ⟨hval, -⟩ := hE u0
  have hsm : MeasurableSet slitDisk := isOpen_slit.measurableSet
  have hval' : ∀ᵐ p, p ∈ slitDisk → (E u0).value p = uv p := (ae_restrict_iff' hsm).1 hval
  have hg0 : ∀ᵐ p, p ∈ slitDisk → (E u0).dy p = 0 := by
    apply isOpen_slit.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact ((E u0).dy_integrable.mono_set (Set.subset_univ _)).locallyIntegrableOn
    · intro φ hφ hc hts
      have h1 := (E u0).weak_y φ hφ hc (Set.subset_univ _)
      have h2 : ∫ p in slitDisk, uv p * directionalDerivative (0, 1) φ p =
          -(∫ p in slitDisk, (0 : ℝ) * φ p) := u0.weak_y φ hφ hc hts
      simp only [Measure.restrict_univ] at h1
      have h3 : ∫ p, (E u0).value p * directionalDerivative (0, 1) φ p =
          ∫ p in slitDisk, uv p * directionalDerivative (0, 1) φ p := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := slitDisk)]
        · apply integral_congr_ae
          filter_upwards [hval] with p hp
          rw [hp]
          rfl
        · intro p hp
          unfold directionalDerivative
          rw [fderiv_of_notMem_tsupport ℝ (fun h => hp (hts h))]
          simp
      rw [h3, h2] at h1
      simp only [zero_mul, integral_zero, neg_zero] at h1
      simp only [smul_eq_mul]
      have e : (fun p => φ p * (E u0).dy p) = fun p => (E u0).dy p * φ p := by
        funext p; ring
      rw [e]
      linarith
  have h1 := (E u0).weak_y phi0 phi0_smooth phi0_cs (Set.subset_univ _)
  simp only [Measure.restrict_univ] at h1
  have hR : ∫ p, (E u0).dy p * phi0 p = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hg0, null_line] with p hp1 hp2
    by_cases hp : p ∈ slitDisk
    · simp [hp1 hp]
    · have hd : p ∉ disk := fun hd => hp ⟨hd, fun h => hp2 h.2⟩
      simp [image_eq_zero_of_notMem_tsupport (phi0_out p hd)]
  have hL : ∫ p, (E u0).value p * directionalDerivative (0, 1) phi0 p =
      ∫ p : Plane, uv p * (ba p.1 * deriv bb p.2) := by
    apply integral_congr_ae
    filter_upwards [hval', null_line] with p hp1 hp2
    unfold directionalDerivative
    rw [← dphi0 p]
    by_cases hp : p ∈ slitDisk
    · rw [hp1 hp]
    · have hd : p ∉ disk := fun hd => hp ⟨hd, fun h => hp2 h.2⟩
      rw [fderiv_of_notMem_tsupport ℝ (phi0_out p hd)]
      simp
  rw [hL, hR, int_prod] at h1
  have := int_a
  linarith

end OMA.W253

theorem OMA.solution : type_of% @OMA.S_mo_435305.main := OMA.W253.notExt
