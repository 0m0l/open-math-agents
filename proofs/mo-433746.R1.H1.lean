import OMAReductions.R_mo_433746_R1

/-!
# Weak and pointwise half-Laplacian eigenfunctions

The symmetric second difference cancels the first-order singularity, uniformly on
compact subintervals. Symmetrizing the truncated double integral then identifies
the form with the principal value against every interior-supported form test.
A compactly supported tent detects any pointwise discrepancy. Conversely, dilating
an arbitrary form test towards the origin gives interior-supported tests. Change
variables in the pairings and pass to the limit by bounded L² weak convergence.
-/

namespace HalfLaplaceProof

open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
open OMA.S_mo_433746

private noncomputable def symmetricKernel (h : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (2 * h x - h (x+t) - h (x-t)) / t^2

private noncomputable def principalValue (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in Ioi (0:ℝ), symmetricKernel h x t) / Real.pi

/-- The first derivatives cancel when the two opposite displacements are added. -/
private theorem symmetric_short_bound {h : ℝ → ℝ} (hc : ContDiffOn ℝ 2 h interval)
    {a b δ : ℝ} (_hδ : 0 < δ) (hleft : -1 < a-δ) (hright : b+δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc a b, ∀ t ∈ Ioo (0:ℝ) δ,
      |symmetricKernel h x t| ≤ C := by
  have hi : IsOpen interval := isOpen_Ioo
  have hin : Icc (a-δ) (b+δ) ⊆ interval := fun x hx ↦
    ⟨hleft.trans_le hx.1, hx.2.trans_lt hright⟩
  have hD : ContDiffOn ℝ 1 (deriv h) interval := hc.deriv_of_isOpen hi (by norm_num)
  have hDD : ContinuousOn (deriv (deriv h)) interval :=
    hD.continuousOn_deriv_of_isOpen hi (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hDD.mono hin)
  let L : ℝ := max M 0
  have hL : 0 ≤ L := le_max_right _ _
  have hLc (x : ℝ) (hx : x ∈ Icc (a-δ) (b+δ)) : ‖deriv (deriv h) x‖ ≤ L :=
    (hM x hx).trans (le_max_left _ _)
  have hh (x : ℝ) (hx : x ∈ interval) : DifferentiableAt ℝ h x :=
    ((hc.contDiffAt (hi.mem_nhds hx)).differentiableAt (by norm_num))
  have hd (x : ℝ) (hx : x ∈ interval) : DifferentiableAt ℝ (deriv h) x :=
    ((hD.contDiffAt (hi.mem_nhds hx)).differentiableAt (by norm_num))
  refine ⟨2*L, by positivity, ?_⟩
  intro x hx t ht
  have hw : Icc (x-t) (x+t) ⊆ Icc (a-δ) (b+δ) := by
    intro y hy
    exact ⟨by linarith [hx.1,hy.1,ht.2],by linarith [hx.2,hy.2,ht.2]⟩
  have hxw : x ∈ Icc (x-t) (x+t) := ⟨by linarith [ht.1],by linarith [ht.1]⟩
  let g := fun y : ℝ ↦ h y - (y-x) * deriv h x
  have hG (y : ℝ) (hy : y ∈ Icc (x-t) (x+t)) : HasDerivAt g (deriv h y - deriv h x) y := by
    change HasDerivAt (h - fun z : ℝ ↦ (z-x)*deriv h x) _ _
    simpa using (hh y (hin (hw hy))).hasDerivAt.sub
      (((hasDerivAt_id y).sub_const x).mul_const (deriv h x))
  have hGbound (y : ℝ) (hy : y ∈ Icc (x-t) (x+t)) : ‖deriv g y‖ ≤ L*t := by
    rw [(hG y hy).deriv]
    have hdif := (convex_Icc (a-δ) (b+δ)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ hd z (hin hz)) hLc (hw hxw) (hw hy)
    calc
      ‖deriv h y - deriv h x‖ ≤ L * ‖y-x‖ := hdif
      _ ≤ L*t := by
        rw [Real.norm_eq_abs]
        gcongr
        exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hr (y : ℝ) (hy : y ∈ Icc (x-t) (x+t)) : |g y - g x| ≤ L*t*|y-x| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (x-t) (x+t)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ (hG z hz).differentiableAt) hGbound hxw hy
  have hab : x-t ≤ x+t := by linarith [ht.1]
  have hp := hr (x+t) (right_mem_Icc.mpr hab)
  have hm := hr (x-t) (left_mem_Icc.mpr hab)
  rw [show x+t-x=t by ring, abs_of_pos ht.1] at hp
  rw [show x-t-x= -t by ring, abs_neg, abs_of_pos ht.1] at hm
  rw [symmetricKernel, abs_div, abs_of_nonneg (sq_nonneg t),
      div_le_iff₀ (sq_pos_of_pos ht.1)]
  calc
    |2*h x - h (x+t) - h (x-t)| = |(g x-g (x+t))+(g x-g (x-t))| := by
      congr 1
      dsimp [g]
      ring
    _ ≤ |g (x+t)-g x|+|g (x-t)-g x| := by
      simpa only [abs_sub_comm (g x) (g (x+t)), abs_sub_comm (g x) (g (x-t))]
        using abs_add_le (g x-g (x+t)) (g x-g (x-t))
    _ ≤ 2*L*t^2 := by nlinarith only [hp,hm]

private lemma integrable_inverse_sq_right {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun t : ℝ ↦ (t^2)⁻¹) (Ioi d) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) hd).congr_fun ?_
    measurableSet_Ioi
  intro t ht
  change t ^ (-2 : ℝ) = (t^2)⁻¹
  rw [Real.rpow_neg (hd.trans ht).le, Real.rpow_ofNat]

private lemma continuous_form_support {h : ℝ → ℝ} (hc : Continuous h) (hf : IsFormDomain h) :
    ∀ x ∉ Icc (-1:ℝ) 1, h x = 0 := by
  let U := (Icc (-1:ℝ) 1)ᶜ
  have ho : IsOpen U := isClosed_Icc.isOpen_compl
  have hsub : interval ⊆ Icc (-1:ℝ) 1 := Ioo_subset_Icc_self
  have hz : h =ᵐ[(volume : Measure ℝ).restrict U] (fun _ ↦ 0) := by
    change ∀ᵐ x ∂(volume : Measure ℝ).restrict U, h x = 0
    rw [ae_restrict_iff' ho.measurableSet]
    filter_upwards [hf.2.1] with x hx hxu
    exact hx (fun hxi ↦ hxu (hsub hxi))
  exact Measure.eqOn_open_of_ae_eq hz ho hc.continuousOn continuous_const.continuousOn

private lemma bounded_continuous_form {h : ℝ → ℝ} (hc : Continuous h) (hf : IsFormDomain h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |h x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1:ℝ) 1) hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-1:ℝ) 1
  · have h := hM x hx
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · simp [continuous_form_support hc hf x hx]

private lemma symmetric_majorant {h : ℝ → ℝ} (hc : ContDiffOn ℝ 2 h interval)
    {M : ℝ} (hM : ∀ x, |h x| ≤ M) {a b : ℝ} (ha : -1 < a) (hb : b < 1) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ x ∈ Icc a b, ∀ t > 0, |symmetricKernel h x t| ≤ B t := by
  let δ := min (a+1) (1-b) / 2
  have hδ' : 0 < min (a+1) (1-b) := lt_min (by linarith) (by linarith)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlo : -1 < a-δ := by dsimp [δ]; linarith [min_le_left (a+1) (1-b)]
  have hhi : b+δ < 1 := by dsimp [δ]; linarith [min_le_right (a+1) (1-b)]
  obtain ⟨C, hC, hbound⟩ := symmetric_short_bound hc hδ hlo hhi
  let B₀ := (Ioc 0 (δ/2)).indicator (fun _ : ℝ ↦ C)
  let B₁ := (Ioi (δ/2)).indicator (fun t : ℝ ↦ (4*M) * (t^2)⁻¹)
  refine ⟨B₀+B₁, ?_, ?_⟩
  · apply Integrable.add
    · exact (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (C := C) (measure_Ioc_lt_top.ne))
    · apply (integrable_indicator_iff measurableSet_Ioi).mpr
      change Integrable _ ((volume : Measure ℝ).restrict (Ioi (δ/2)))
      exact (integrable_inverse_sq_right (show 0 < δ/2 by positivity)).const_mul (4*M)
  · intro x hx t ht
    change _ ≤ B₀ t + B₁ t
    by_cases htd : t ≤ δ/2
    · have h₀ : t ∈ Ioc 0 (δ/2) := ⟨ht,htd⟩
      have h₁ : t ∉ Ioi (δ/2) := not_lt.mpr htd
      simp only [B₀,B₁,indicator_of_mem h₀,indicator_of_notMem h₁,add_zero]
      exact hbound x hx t ⟨ht, by linarith⟩
    · have h₀ : t ∉ Ioc 0 (δ/2) := fun h ↦ htd h.2
      have h₁ : t ∈ Ioi (δ/2) := lt_of_not_ge htd
      simp only [B₀,B₁,indicator_of_mem h₁,indicator_of_notMem h₀,zero_add,
        symmetricKernel, abs_div, abs_of_nonneg (sq_nonneg t)]
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc
        |2*h x-h (x+t)-h (x-t)| ≤ |2*h x-h (x+t)| + |h (x-t)| := abs_sub _ _
        _ ≤ (|2*h x| + |h (x+t)|) + |h (x-t)| := by gcongr; exact abs_sub _ _
        _ ≤ 4*M := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [hM x,hM (x+t),hM (x-t)]

private lemma continuous_symmetric_right {h : ℝ → ℝ} (hc : Continuous h) (t : ℝ) :
    Continuous (fun x : ℝ ↦ symmetricKernel h x t) := by
  unfold symmetricKernel
  fun_prop

private lemma integral_symmetric_ae {h : ℝ → ℝ} (hc : Continuous h) {x : ℝ} :
    AEStronglyMeasurable (symmetricKernel h x) (volume.restrict (Ioi 0)) := by
  refine Measurable.aestronglyMeasurable ?_
  unfold symmetricKernel
  fun_prop

private lemma principalValue_continuousOn {h : ℝ → ℝ} (hc : Continuous h)
    (hs : ContDiffOn ℝ 2 h interval) (hf : IsFormDomain h) :
    ContinuousOn (principalValue h) interval := by
  obtain ⟨M, _, hM⟩ := bounded_continuous_form hc hf
  intro x hx
  obtain ⟨a, ha, hax⟩ := exists_between hx.1
  obtain ⟨b, hxb, hb⟩ := exists_between hx.2
  obtain ⟨B, hB, hbound⟩ := symmetric_majorant hs hM ha hb
  have hxevent : ∀ᶠ z in 𝓝 x, z ∈ Icc a b :=
    mem_of_superset (isOpen_Ioo.mem_nhds ⟨hax,hxb⟩) Ioo_subset_Icc_self
  have htend : Tendsto (fun z ↦ ∫ t in Ioi (0:ℝ), symmetricKernel h z t) (𝓝 x)
      (𝓝 (∫ t in Ioi (0:ℝ), symmetricKernel h x t)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun z ↦ integral_symmetric_ae hc
    · filter_upwards [hxevent] with z hz
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      simpa only [Real.norm_eq_abs] using hbound z hz t ht
    · exact hB.integrableOn
    · exact Eventually.of_forall fun t ↦ (continuous_symmetric_right hc t).tendsto x
  exact (htend.div_const Real.pi).mono_left nhdsWithin_le_nhds

private noncomputable def cutKernel (h : ℝ → ℝ) (x ε y : ℝ) : ℝ :=
  if ε < |x-y| then (h x - h y) / (x-y)^2 else 0

private noncomputable def radialTail (ε t : ℝ) : ℝ :=
  if ε < |t| then (t^2)⁻¹ else 0

private lemma radialTail_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (radialTail ε) := by
  let f : ℝ → ℝ := (Ioi ε).indicator (fun t : ℝ ↦ (t^2)⁻¹)
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrable_inverse_sq_right hε)
  have hneg : Integrable (fun t ↦ f (-t)) := ((Measure.measurePreserving_neg volume).integrable_comp hf.aestronglyMeasurable).mpr hf
  have heq (t : ℝ) : radialTail ε t = f t + f (-t) := by
    by_cases hp : ε < t
    · have ht : 0 < t := hε.trans hp
      simp [radialTail, f, abs_of_pos ht, hp, show ¬ ε < -t by linarith]
    · by_cases hn : ε < -t
      · have ht : t < 0 := by linarith
        simp [radialTail, f, abs_of_neg ht, hp, hn]
      · have h := abs_le.mpr ⟨show -ε ≤ t by linarith, le_of_not_gt hp⟩
        simp [radialTail, f, hp, hn, not_lt.mpr h]
  exact (hf.add hneg).congr (Eventually.of_forall fun t ↦ (heq t).symm)

private lemma cutKernel_eq_mul (h : ℝ → ℝ) (x ε y : ℝ) :
    cutKernel h x ε y = (h x - h y) * radialTail ε (x-y) := by
  unfold cutKernel radialTail
  split <;> simp_all [div_eq_mul_inv]

private lemma integral_cutKernel_eq (h : ℝ → ℝ) (x ε : ℝ) :
    (∫ y, cutKernel h x ε y) / Real.pi = truncatedOperator h x ε := by
  rw [truncatedOperator, ← integral_indicator (show MeasurableSet {y : ℝ | ε < |x-y|} by
    exact measurableSet_lt measurable_const (by fun_prop))]
  rfl

private lemma truncated_symmetric_eq {h : ℝ → ℝ} (hc : Continuous h) {M : ℝ}
    (hM : ∀ x, |h x| ≤ M) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    truncatedOperator h x ε = (∫ t in Ioi ε, symmetricKernel h x t) / Real.pi := by
  let fp := fun t : ℝ ↦ (h x-h (x+t)) / t^2
  let fm := fun t : ℝ ↦ (h x-h (x-t)) / t^2
  have hpm : ∀ t : ℝ, |h x-h t| ≤ 2*M := fun t ↦
    (abs_sub _ _).trans (by linarith [hM x,hM t])
  have hi (g : ℝ → ℝ) (hg : Measurable g) (hgb : ∀ t, |g t| ≤ 2*M) :
      IntegrableOn (fun t ↦ g t / t^2) (Ioi ε) := by
    refine ((integrable_inverse_sq_right hε).const_mul (2*M)).mono' (by
      exact (hg.div (by fun_prop)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_div,abs_of_nonneg (sq_nonneg t),div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hgb t) (by positivity)
  have hip := hi _ (by fun_prop : Measurable (fun t : ℝ ↦ h x-h (x+t))) (fun t ↦ hpm (x+t))
  have him := hi _ (by fun_prop : Measurable (fun t : ℝ ↦ h x-h (x-t))) (fun t ↦ hpm (x-t))
  let Fp := (Ioi ε).indicator fp
  let Fm := (Ioi ε).indicator fm
  have hFp : Integrable Fp := (integrable_indicator_iff measurableSet_Ioi).mpr hip
  have hFm : Integrable Fm := (integrable_indicator_iff measurableSet_Ioi).mpr him
  have hFmn : Integrable (fun t ↦ Fm (-t)) := ((Measure.measurePreserving_neg volume).integrable_comp hFm.aestronglyMeasurable).mpr hFm
  have heq (t : ℝ) : cutKernel h x ε (x+t) = Fp t + Fm (-t) := by
    have hs : x-(x+t) = -t := by ring
    have hr : x-(-t) = x+t := by ring
    by_cases hp : ε < t
    · have ht : 0 < t := hε.trans hp
      simp [cutKernel, hs, abs_of_pos ht, hp, Fp, Fm, fp, show ¬ ε < -t by linarith]
    · by_cases hn : ε < -t
      · have ht : t < 0 := by linarith
        simp [cutKernel, hs, hr, abs_of_neg ht, hp, hn, Fp, Fm, fm]
      · have h := abs_le.mpr ⟨show -ε ≤ t by linarith, le_of_not_gt hp⟩
        simp [cutKernel, hs, hp, hn, not_lt.mpr h, Fp, Fm]
  rw [← integral_cutKernel_eq, ← integral_add_left_eq_self (cutKernel h x ε) x]
  simp_rw [heq]
  rw [integral_add hFp hFmn, integral_neg_eq_self Fm volume]
  unfold Fp Fm
  rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi]
  rw [← integral_add hip him]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun t ↦ by
    dsimp [fp,fm,symmetricKernel]
    ring

private lemma truncated_tendsto_principalValue {h : ℝ → ℝ} (hc : Continuous h)
    (hs : ContDiffOn ℝ 2 h interval) (hf : IsFormDomain h) {x : ℝ} (hx : x ∈ interval) :
    Tendsto (truncatedOperator h x) (𝓝[>] (0:ℝ)) (𝓝 (principalValue h x)) := by
  obtain ⟨M, _, hM⟩ := bounded_continuous_form hc hf
  obtain ⟨B,hB,hbound⟩ := symmetric_majorant hs hM hx.1 hx.2
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  let F := fun ε : ℝ ↦ (Ioi ε).indicator (symmetricKernel h x)
  have htend : Tendsto (fun ε ↦ ∫ t, F ε t ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t, symmetricKernel h x t ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun ε ↦ (integral_symmetric_ae hc).indicator measurableSet_Ioi
    · refine Eventually.of_forall fun ε ↦ ?_
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      have hb := hbound x ⟨le_rfl,le_rfl⟩ t ht
      by_cases hε : t ∈ Ioi ε
      · simpa [F,indicator_of_mem hε, Real.norm_eq_abs] using hb
      · simpa [F,indicator_of_notMem hε] using (abs_nonneg _).trans hb
    · exact hB.integrableOn
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < t :=
        (isOpen_Iio.mem_nhds ht : Iio t ∈ 𝓝 (0:ℝ)) |> nhdsWithin_le_nhds
      exact tendsto_const_nhds.congr' <| he.mono fun ε hε ↦ (indicator_of_mem hε _).symm
  have hEq : (fun ε ↦ (∫ t, F ε t ∂μ) / Real.pi) =ᶠ[𝓝[>] (0:ℝ)] truncatedOperator h x := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
    rw [truncated_symmetric_eq hc hM x hε]
    unfold F
    dsimp only [μ]
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    rw [inter_eq_self_of_subset_left (Ioi_subset_Ioi hε.le)]
  exact (htend.div_const Real.pi).congr' hEq

private noncomputable abbrev vol2 : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

private noncomputable def differenceQuotient (h : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (h z.1 - h z.2) / (z.1-z.2)

private lemma differenceQuotient_aesm {h : ℝ → ℝ} (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable (differenceQuotient h) vol2 := by
  have hfst : AEMeasurable (fun z : ℝ × ℝ ↦ h z.1) vol2 :=
    hh.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hsnd : AEMeasurable (fun z : ℝ × ℝ ↦ h z.2) vol2 :=
    hh.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact ((hfst.sub hsnd).div (by fun_prop)).aestronglyMeasurable

private lemma differenceQuotient_memLp {h : ℝ → ℝ} (hh : IsFormDomain h) :
    MemLp (differenceQuotient h) 2 vol2 := by
  apply (memLp_two_iff_integrable_sq (differenceQuotient_aesm hh.1.aestronglyMeasurable)).mpr
  have he := hh.2.2
  change Integrable (fun z : ℝ × ℝ ↦ (h z.1-h z.2)^2/(z.1-z.2)^2) vol2 at he
  simpa only [differenceQuotient, div_pow] using he

private lemma energy_integrable {h g : ℝ → ℝ} (hh : IsFormDomain h) (hg : IsFormDomain g) :
    Integrable (fun z ↦ differenceQuotient h z * differenceQuotient g z) vol2 :=
  (differenceQuotient_memLp hh).integrable_mul (differenceQuotient_memLp hg)

private lemma energy_eq_quotients (h g : ℝ → ℝ) : energy h g =
    (∫ z, differenceQuotient h z * differenceQuotient g z ∂vol2) / (2*Real.pi) := by
  unfold energy
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by simp [differenceQuotient, pow_two, div_mul_div_comm]

private noncomputable def directedIntegrand (h g : ℝ → ℝ) (ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  g z.1 * cutKernel h z.1 ε z.2

private noncomputable def cutEnergy (h g : ℝ → ℝ) (ε : ℝ) : ℝ × ℝ → ℝ :=
  {z : ℝ × ℝ | ε < |z.1-z.2|}.indicator
    (fun z ↦ differenceQuotient h z * differenceQuotient g z)

private lemma directed_integrable {h g : ℝ → ℝ} (hc : Continuous h) (hg : Integrable g)
    {M : ℝ} (hM : ∀ x, |h x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    Integrable (directedIntegrand h g ε) vol2 := by
  have hK : Integrable (fun z : ℝ × ℝ ↦ |g z.1| * radialTail ε z.2) vol2 :=
    hg.norm.mul_prod (radialTail_integrable hε)
  have hK' : Integrable (fun z : ℝ × ℝ ↦ |g z.1| * radialTail ε (-z.1+z.2)) vol2 :=
    ((measurePreserving_prod_neg_add (volume : Measure ℝ) volume).integrable_comp
      hK.aestronglyMeasurable).mpr hK
  have hdir : AEStronglyMeasurable (directedIntegrand h g ε) vol2 := by
    unfold directedIntegrand
    apply (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
    refine Measurable.aestronglyMeasurable ?_
    unfold cutKernel
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      (by fun_prop) measurable_const
  refine (hK'.const_mul (2*M)).mono' hdir ?_
  exact Eventually.of_forall fun z ↦ by
    have htail : radialTail ε (z.1-z.2) = radialTail ε (-z.1+z.2) := by
      rw [show -z.1+z.2 = -(z.1-z.2) by ring]
      rw [radialTail,radialTail,abs_neg,neg_sq]
    have hnn : 0 ≤ radialTail ε (-z.1+z.2) := by unfold radialTail; split <;> positivity
    rw [directedIntegrand,cutKernel_eq_mul,htail,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hnn]
    calc
      |g z.1| * (|h z.1-h z.2| * radialTail ε (-z.1+z.2))
          ≤ |g z.1| * ((2*M) * radialTail ε (-z.1+z.2)) := by
        gcongr
        exact (abs_sub _ _).trans (by linarith [hM z.1,hM z.2])
      _ = _ := by ring

private lemma cutEnergy_split (h g : ℝ → ℝ) (ε : ℝ) (z : ℝ × ℝ) :
    cutEnergy h g ε z = directedIntegrand h g ε z + directedIntegrand h g ε z.swap := by
  have happ : |z.2-z.1| = |z.1-z.2| := abs_sub_comm _ _
  by_cases hz : ε < |z.1-z.2|
  · simp only [cutEnergy,directedIntegrand,cutKernel,Prod.fst_swap,Prod.snd_swap,happ,
      hz,if_true,indicator_of_mem (show z ∈ {z : ℝ × ℝ | ε < |z.1-z.2|} from hz),differenceQuotient]
    rw [show z.2-z.1 = -(z.1-z.2) by ring, neg_sq, div_mul_div_comm, ← pow_two]
    ring
  · simp only [cutEnergy,directedIntegrand,cutKernel,Prod.fst_swap,Prod.snd_swap,happ,
      hz,if_false,indicator_of_notMem (show z ∉ {z : ℝ × ℝ | ε < |z.1-z.2|} from hz),mul_zero,add_zero]

private lemma energy_truncated_eq {h g : ℝ → ℝ} (hc : Continuous h) (hf : IsFormDomain h)
    (hg : Integrable g) {ε : ℝ} (hε : 0 < ε) :
    (∫ z, cutEnergy h g ε z ∂vol2) / (2*Real.pi) = ∫ x, g x * truncatedOperator h x ε := by
  obtain ⟨M, _, hM⟩ := bounded_continuous_form hc hf
  have hi := directed_integrable hc hg hM hε
  simp_rw [cutEnergy_split]
  have hswap : Integrable (fun z ↦ directedIntegrand h g ε z.swap) vol2 := hi.swap
  rw [integral_add hi hswap, integral_prod_swap]
  rw [integral_prod _ hi]
  have heq (x : ℝ) : (∫ y, directedIntegrand h g ε (x,y)) =
      Real.pi * (g x * truncatedOperator h x ε) := by
    simp only [directedIntegrand, integral_const_mul]
    rw [← integral_cutKernel_eq]
    field_simp [Real.pi_ne_zero]
  simp_rw [heq,integral_const_mul]
  field_simp [Real.pi_ne_zero]
  ring

private lemma cutEnergy_tendsto {h g : ℝ → ℝ} (hh : IsFormDomain h) (hg : IsFormDomain g) :
    Tendsto (fun ε ↦ (∫ z, cutEnergy h g ε z ∂vol2) / (2*Real.pi)) (𝓝[>] (0:ℝ))
      (𝓝 (energy h g)) := by
  rw [energy_eq_quotients]
  apply Tendsto.div_const
  let F : ℝ × ℝ → ℝ := fun z ↦ differenceQuotient h z * differenceQuotient g z
  have hi : Integrable F vol2 := energy_integrable hh hg
  apply tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖F z‖)
  · exact Eventually.of_forall fun ε ↦ hi.aestronglyMeasurable.indicator
      (measurableSet_lt measurable_const (by fun_prop))
  · exact Eventually.of_forall fun ε ↦ Eventually.of_forall fun z ↦ by
      change ‖cutEnergy h g ε z‖ ≤ ‖F z‖
      by_cases hz : z ∈ {z : ℝ × ℝ | ε < |z.1-z.2|}
      · simp [cutEnergy,indicator_of_mem hz,F]
      · simp [cutEnergy,indicator_of_notMem hz]
  · exact hi.norm
  · refine Eventually.of_forall fun z ↦ ?_
    by_cases hz : z.1 = z.2
    · have hz' : F z = 0 := by simp [F,differenceQuotient,hz]
      have hzero : ∀ ε, cutEnergy h g ε z = 0 := by
        intro ε
        change {w : ℝ × ℝ | ε < |w.1-w.2|}.indicator F z = 0
        by_cases hmem : z ∈ {w : ℝ × ℝ | ε < |w.1-w.2|}
        · rw [indicator_of_mem hmem,hz']
        · exact indicator_of_notMem hmem _
      change Tendsto (fun ε ↦ cutEnergy h g ε z) (𝓝[>] (0:ℝ)) (𝓝 (F z))
      rw [hz', show (fun ε ↦ cutEnergy h g ε z) = fun _ ↦ 0 from funext hzero]
      exact tendsto_const_nhds
    · have hp : 0 < |z.1-z.2| := abs_pos.mpr (sub_ne_zero.mpr hz)
      have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Iio |z.1-z.2| :=
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hp)
      exact tendsto_const_nhds.congr' <| he.mono fun ε hε ↦
        (indicator_of_mem (show z ∈ {z : ℝ × ℝ | ε < |z.1-z.2|} from hε) F).symm

private lemma truncated_measurable {h : ℝ → ℝ} (hc : Continuous h) (ε : ℝ) :
    Measurable (fun x ↦ truncatedOperator h x ε) := by
  have hcut : Measurable (fun z : ℝ × ℝ ↦ cutKernel h z.1 ε z.2) := by
    unfold cutKernel
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      (by fun_prop) measurable_const
  simp_rw [← integral_cutKernel_eq]
  exact (hcut.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div_const _

private lemma bounded_truncated_on_compact {h : ℝ → ℝ} (hc : Continuous h)
    (hs : ContDiffOn ℝ 2 h interval) (hf : IsFormDomain h) {a b : ℝ}
    (ha : -1 < a) (hb : b < 1) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Icc a b, ∀ ε > 0, |truncatedOperator h x ε| ≤ C := by
  obtain ⟨M, _, hM⟩ := bounded_continuous_form hc hf
  obtain ⟨B,hB,hbound⟩ := symmetric_majorant hs hM ha hb
  refine ⟨(∫ t, |B t|) / Real.pi, div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) Real.pi_pos.le, ?_⟩
  intro x hx ε hε
  rw [truncated_symmetric_eq hc hM x hε, abs_div, abs_of_pos Real.pi_pos]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  rw [← integral_indicator measurableSet_Ioi]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hB.abs ?_
  exact Eventually.of_forall fun t ↦ by
    by_cases ht : t ∈ Ioi ε
    · rw [indicator_of_mem ht,Real.norm_eq_abs]
      exact (hbound x hx t (hε.trans ht)).trans (le_abs_self _)
    · simp [indicator_of_notMem ht]

private lemma form_integrable_of_compact {g : ℝ → ℝ} (hg : IsFormDomain g) {a b : ℝ}
    (hgs : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Icc a b → g x = 0) : Integrable g := by
  let F := (Icc a b).indicator g
  have heq : F =ᵐ[(volume : Measure ℝ)] g := by
    filter_upwards [hgs] with x hx
    by_cases hm : x ∈ Icc a b
    · exact indicator_of_mem hm _
    · rw [show F x = 0 from indicator_of_notMem hm _,hx hm]
  have hF : MemLp F 2 volume := MemLp.ae_eq heq.symm hg.1
  have hF1 : MemLp F 1 volume := hF.mono_exponent_of_measure_support_ne_top
    (fun x hx ↦ indicator_of_notMem hx _) measure_Icc_lt_top.ne (by norm_num)
  exact (memLp_one_iff_integrable.mp hF1).congr heq

private lemma form_pairing_on_compact {h g : ℝ → ℝ} (hc : Continuous h)
    (hs : ContDiffOn ℝ 2 h interval) (hf : IsFormDomain h) (hg : IsFormDomain g)
    {a b : ℝ} (ha : -1 < a) (hb : b < 1)
    (hgs : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Icc a b → g x = 0) :
    energy h g = ∫ x, g x * principalValue h x := by
  have hi := form_integrable_of_compact hg hgs
  obtain ⟨C,hC,hCt⟩ := bounded_truncated_on_compact hc hs hf ha hb
  have ht : Tendsto (fun ε ↦ ∫ x, g x * truncatedOperator h x ε) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, g x * principalValue h x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ C * |g x|)
    · exact Eventually.of_forall fun ε ↦ hi.aestronglyMeasurable.mul
        (truncated_measurable hc ε).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
      filter_upwards [hgs] with x hx
      by_cases hxm : x ∈ Icc a b
      · rw [Real.norm_eq_abs,abs_mul,mul_comm C]
        exact mul_le_mul_of_nonneg_left (hCt x hxm ε hε) (abs_nonneg _)
      · simp [hx hxm]
    · exact hi.abs.const_mul C
    · filter_upwards [hgs] with x hx
      by_cases hxm : x ∈ Icc a b
      · exact (truncated_tendsto_principalValue hc hs hf
          ⟨ha.trans_le hxm.1,hxm.2.trans_lt hb⟩).const_mul (g x)
      · simp [hx hxm]
  have ht' := cutEnergy_tendsto hf hg
  have he : (fun ε ↦ (∫ z, cutEnergy h g ε z ∂vol2) / (2*Real.pi)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun ε ↦ ∫ x, g x * truncatedOperator h x ε) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
    exact energy_truncated_eq hc hf hi hε
  exact tendsto_nhds_unique (ht'.congr' he) ht

private lemma compact_support_of_zero_off {g : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ x ∉ Icc a b, g x = 0) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun x hx ↦ by by_contra hn; exact hx (hg x hn))

private lemma compact_lipschitz_form {g : ℝ → ℝ} {a b : ℝ} (ha : -1 < a) (hb : b < 1)
    (hg : ∀ x ∉ Icc a b, g x = 0) {L : ℝ≥0} (hL : LipschitzWith L g) : IsFormDomain g := by
  have hc := hL.continuous
  have hs := compact_support_of_zero_off hg
  refine ⟨hc.memLp_of_hasCompactSupport hs, Eventually.of_forall ?_, ?_⟩
  · exact fun x hx ↦ hg x (fun hi ↦ hx ⟨ha.trans_le hi.1,hi.2.trans_lt hb⟩)
  obtain ⟨M₀,hM₀⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  let M := max M₀ 0
  have hM (x : ℝ) : |g x| ≤ M := by
    by_cases hx : x ∈ Icc a b
    · exact (hM₀ x hx).trans (le_max_left _ _)
    · simp [hg x hx,M]
  let T : ℝ → ℝ := (Icc (-1:ℝ) 1).indicator (fun _ : ℝ ↦ (L:ℝ)^2) +
    fun t ↦ (4*M^2)*radialTail 1 t
  have hT : Integrable T := by
    apply Integrable.add
    · exact (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (C := (L:ℝ)^2) measure_Icc_lt_top.ne)
    · exact (radialTail_integrable (by norm_num)).const_mul (4*M^2)
  have hTnonneg (t : ℝ) : 0 ≤ T t := by
    change 0 ≤ (Icc (-1:ℝ) 1).indicator (fun _ : ℝ ↦ (L:ℝ)^2) t + _
    have h₁ : 0 ≤ (Icc (-1:ℝ) 1).indicator (fun _ : ℝ ↦ (L:ℝ)^2) t :=
      indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    have h₂ : 0 ≤ radialTail 1 t := by unfold radialTail; split <;> positivity
    positivity
  have hTeven (t : ℝ) : T (-t) = T t := by
    have h₁ : -t ∈ Icc (-1:ℝ) 1 ↔ t ∈ Icc (-1:ℝ) 1 := by
      simp only [mem_Icc]; constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩
    change (Icc (-1:ℝ) 1).indicator (fun _ : ℝ ↦ (L:ℝ)^2) (-t) + (4*M^2)*radialTail 1 (-t) =
      (Icc (-1:ℝ) 1).indicator (fun _ : ℝ ↦ (L:ℝ)^2) t + (4*M^2)*radialTail 1 t
    have hr : radialTail 1 (-t) = radialTail 1 t := by rw [radialTail,radialTail,abs_neg,neg_sq]
    rw [hr]
    by_cases ht : t ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem ht,indicator_of_mem (h₁.mpr ht)]
    · rw [indicator_of_notMem ht,indicator_of_notMem (fun ht' ↦ ht (h₁.mp ht'))]
  have hbound (x y : ℝ) : (g x-g y)^2/(x-y)^2 ≤ T (y-x) := by
    by_cases he : x=y
    · simpa [he] using hTnonneg 0
    have hnorm : |g x-g y| ≤ (L:ℝ)*|x-y| := by
      simpa only [Real.dist_eq] using hL.dist_le_mul x y
    have hdiv : 0 < (x-y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
    have hsabs : |y-x| = |x-y| := abs_sub_comm _ _
    by_cases hxy : |y-x| ≤ 1
    · have hmem : y-x ∈ Icc (-1:ℝ) 1 := abs_le.mp hxy
      change _ ≤ (Icc (-1:ℝ) 1).indicator (fun _ : ℝ ↦ (L:ℝ)^2) (y-x) + (4*M^2)*radialTail 1 (y-x)
      rw [indicator_of_mem hmem,radialTail,if_neg (not_lt.mpr hxy),mul_zero,add_zero,
        div_le_iff₀ hdiv]
      have hf := sq_le_sq.mpr (show |g x-g y| ≤ |(L:ℝ)*(x-y)| by
        simpa [abs_mul, abs_of_nonneg L.coe_nonneg] using hnorm)
      simpa [mul_pow] using hf
    · have hmem : y-x ∉ Icc (-1:ℝ) 1 := fun hm ↦ hxy (abs_le.mpr hm)
      change _ ≤ (Icc (-1:ℝ) 1).indicator (fun _ : ℝ ↦ (L:ℝ)^2) (y-x) + (4*M^2)*radialTail 1 (y-x)
      rw [indicator_of_notMem hmem,zero_add,radialTail,if_pos (lt_of_not_ge hxy),
        show y-x = -(x-y) by ring,neg_sq,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hG : |g x-g y| ≤ 2*M := (abs_sub _ _).trans (by linarith [hM x,hM y])
      have hf := sq_le_sq.mpr (show |g x-g y| ≤ |2*M| by simpa [abs_mul,abs_of_nonneg (show 0 ≤ M from le_max_right _ _)] using hG)
      nlinarith only [hf]
  let I : ℝ → ℝ := (Icc a b).indicator (fun _ ↦ 1)
  have hI : Integrable I := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (C := (1:ℝ)) measure_Icc_lt_top.ne)
  have hA : Integrable (fun z : ℝ × ℝ ↦ I z.1 * T z.2) vol2 := hI.mul_prod hT
  have hA' : Integrable (fun z : ℝ × ℝ ↦ I z.1 * T (z.2-z.1)) vol2 := by
    simp only [sub_eq_neg_add]
    exact ((measurePreserving_prod_neg_add (volume : Measure ℝ) volume).integrable_comp
      hA.aestronglyMeasurable).mpr hA
  have hB' : Integrable (fun z : ℝ × ℝ ↦ I z.2 * T (z.1-z.2)) vol2 := hA'.swap
  change Integrable (fun z : ℝ × ℝ ↦ (g z.1-g z.2)^2/(z.1-z.2)^2) vol2
  refine (hA'.add hB').mono' (by
    exact Measurable.aestronglyMeasurable (by fun_prop)) ?_
  exact Eventually.of_forall fun z ↦ by
    change ‖(g z.1-g z.2)^2/(z.1-z.2)^2‖ ≤ I z.1*T (z.2-z.1)+I z.2*T (z.1-z.2)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hEq : T (z.1-z.2) = T (z.2-z.1) := by rw [show z.1-z.2 = -(z.2-z.1) by ring,hTeven]
    by_cases h₁ : z.1 ∈ Icc a b <;> by_cases h₂ : z.2 ∈ Icc a b
    · simp only [I,indicator_of_mem h₁,indicator_of_mem h₂,one_mul,hEq]
      exact (hbound _ _).trans (le_add_of_nonneg_right (hTnonneg _))
    · simpa [I,indicator_of_mem h₁,indicator_of_notMem h₂] using hbound z.1 z.2
    · simpa [I,indicator_of_notMem h₁,indicator_of_mem h₂,hEq] using hbound z.1 z.2
    · simp [I,indicator_of_notMem h₁,indicator_of_notMem h₂,hg _ h₁,hg _ h₂]

private noncomputable def tent (x r y : ℝ) : ℝ := max 0 (r-dist y x)

private lemma tent_lipschitz (x r : ℝ) : LipschitzWith 1 (tent x r) := by
  have hf : LipschitzWith 1 (fun y : ℝ ↦ r-dist y x) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    change dist (r-dist a x) (r-dist b x) ≤ (↑(1:ℝ≥0):ℝ)*dist a b
    rw [NNReal.coe_one,one_mul,Real.dist_eq (r-dist a x),
      show r-dist a x-(r-dist b x) = dist b x-dist a x by ring,
      abs_sub_comm (dist b x) (dist a x),← Real.dist_eq]
    exact dist_dist_dist_le_left a b x
  exact hf.const_max 0

private lemma tent_eq_zero {x r y : ℝ} (hy : y ∉ Icc (x-r) (x+r)) : tent x r y = 0 := by
  apply max_eq_left
  rw [sub_nonpos,Real.dist_eq]
  by_contra! hh
  exact hy ⟨by linarith [(abs_lt.mp hh).1], by linarith [(abs_lt.mp hh).2]⟩

private lemma continuous_mul_of_zero_off {k g : ℝ → ℝ} (hk : ContinuousOn k interval)
    (hg : Continuous g) {a b : ℝ} (ha : -1 < a) (hb : b < 1)
    (hgs : ∀ x ∉ Icc a b, g x = 0) : Continuous (fun x ↦ g x*k x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ interval
  · exact hg.continuousAt.mul (isOpen_Ioo.continuousOn_iff.mp hk hx)
  · have hx' : x ∈ (Icc a b)ᶜ := fun hm ↦ hx ⟨ha.trans_le hm.1, hm.2.trans_lt hb⟩
    have hzero : (fun _ : ℝ ↦ (0:ℝ)) =ᶠ[𝓝 x] (fun x ↦ g x*k x) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx'] with y hy
      simp [hgs y hy]
    change Tendsto _ _ (𝓝 (g x*k x))
    rw [hgs x hx',zero_mul]
    exact tendsto_const_nhds.congr' hzero

private lemma integrable_mul_of_zero_off {k g : ℝ → ℝ} (hk : ContinuousOn k interval)
    (hg : Continuous g) {a b : ℝ} (ha : -1 < a) (hb : b < 1)
    (hgs : ∀ x ∉ Icc a b, g x = 0) : Integrable (fun x ↦ g x*k x) :=
  (continuous_mul_of_zero_off hk hg ha hb hgs).integrable_of_hasCompactSupport
    (compact_support_of_zero_off (a := a) (b := b) fun x hx ↦ by simp [hgs x hx])

private lemma weak_implies_principalValue {h : ℝ → ℝ} {l : ℝ} (hc : Continuous h)
    (hs : ContDiffOn ℝ 2 h interval) (hw : IsWeakEigenfunction h l) :
    ∀ x ∈ interval, principalValue h x = l*h x := by
  have he : ContinuousOn (fun y ↦ principalValue h y - l*h y) interval :=
    (principalValue_continuousOn hc hs hw.1).sub (hc.continuousOn.const_mul l)
  have forb (x : ℝ) (hx : x ∈ interval) (s : ℝ)
      (hpos : 0 < s*(principalValue h x-l*h x)) : False := by
    let E : ℝ → ℝ := fun y ↦ s*(principalValue h y-l*h y)
    have hE : ContinuousOn E interval := he.const_mul s
    have hE' : ContinuousAt E x := isOpen_Ioo.continuousOn_iff.mp hE hx
    have hnear : {y : ℝ | 0 < E y} ∈ 𝓝 x := hE'.preimage_mem_nhds (Ioi_mem_nhds hpos)
    obtain ⟨r, hr, hrE⟩ := Metric.mem_nhds_iff.mp hnear
    let d := min r (min (x+1) (1-x)) / 2
    have hmin : 0 < min r (min (x+1) (1-x)) := lt_min hr (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
    have hd : 0 < d := by dsimp [d]; positivity
    have hdr : d < r := by dsimp [d]; linarith [min_le_left r (min (x+1) (1-x))]
    have hda : -1 < x-d := by
      dsimp [d]
      linarith [(min_le_right r (min (x+1) (1-x))).trans (min_le_left (x+1) (1-x)),hx.1]
    have hdb : x+d < 1 := by
      dsimp [d]
      linarith [(min_le_right r (min (x+1) (1-x))).trans (min_le_right (x+1) (1-x)),hx.2]
    let g := tent x d
    have hg : ∀ y ∉ Icc (x-d) (x+d), g y = 0 := fun y hy ↦ tent_eq_zero hy
    have hgc := (tent_lipschitz x d).continuous
    have hgf : IsFormDomain g := compact_lipschitz_form hda hdb hg (tent_lipschitz x d)
    have hpvI : Integrable (fun y ↦ g y*principalValue h y) := integrable_mul_of_zero_off
      (principalValue_continuousOn hc hs hw.1) hgc hda hdb hg
    have hlhI : Integrable (fun y ↦ g y*(l*h y)) := integrable_mul_of_zero_off
      (hc.continuousOn.const_mul l) hgc hda hdb hg
    have hgEcont : Continuous (fun y ↦ g y*E y) :=
      continuous_mul_of_zero_off hE hgc hda hdb hg
    have hgEI : Integrable (fun y ↦ g y*E y) := integrable_mul_of_zero_off hE hgc hda hdb hg
    have hgEnonneg : 0 ≤ (fun y ↦ g y*E y) := by
      intro y
      by_cases hy : y ∈ Icc (x-d) (x+d)
      · have hy' : y ∈ Metric.ball x r := by
          change dist y x < r
          rw [Real.dist_eq]
          exact (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩).trans_lt hdr
        exact mul_nonneg (le_max_left _ _) (hrE hy').le
      · simp [hg y hy]
    have hgx : g x = d := by simp [g,tent, max_eq_right hd.le]
    have hgEpos : 0 < ∫ y, g y*E y := integral_pos_of_integrable_nonneg_nonzero
      hgEcont hgEI hgEnonneg (by rw [hgx]; exact (mul_pos hd hpos).ne')
    have hful : (∫ y in interval, h y*g y) = ∫ y, h y*g y := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      exact Eventually.of_forall fun y hy ↦ by
        rw [hg y (fun hi ↦ hy ⟨hda.trans_le hi.1,hi.2.trans_lt hdb⟩),mul_zero]
    have hsame : (∫ y, g y*principalValue h y) = ∫ y, g y*(l*h y) := calc
      _ = energy h g := (form_pairing_on_compact hc hs hw.1 hgf hda hdb (Eventually.of_forall hg)).symm
      _ = l * ∫ y in interval, h y*g y := hw.2 g hgf
      _ = _ := by
        rw [hful,← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun y ↦ by ring
    have hzero : (∫ y, g y*E y) = 0 := by
      simp_rw [show ∀ y, g y*E y = s*(g y*principalValue h y - g y*(l*h y)) by
        intro y; dsimp [E]; ring]
      rw [integral_const_mul,integral_sub hpvI hlhI,hsame,sub_self,mul_zero]
    linarith
  intro x hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact forb x hx (-1) (by linarith)
  · exact forb x hx 1 (by linarith)

private lemma weak_implies_pointwise {h : ℝ → ℝ} {l : ℝ} (hc : Continuous h)
    (hs : ContDiffOn ℝ 2 h interval) (hw : IsWeakEigenfunction h l) :
    ∀ x ∈ interval, Tendsto (truncatedOperator h x) (𝓝[>] (0:ℝ)) (𝓝 (l*h x)) := by
  intro x hx
  rw [← weak_implies_principalValue hc hs hw x hx]
  exact truncated_tendsto_principalValue hc hs hw.1 hx

private noncomputable def clipReal (B x : ℝ) : ℝ := max (-B) (min B x)

private lemma abs_clipReal_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |clipReal B x| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_clipReal_le {R : ℝ} (hR : 0 < R) (f g : ℝ) :
    |f*g - clipReal (R*g^2) (f*g)| ≤ f^2/R := by
  let B := R*g^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  by_cases h : |f*g| ≤ B
  · obtain ⟨h₁,h₂⟩ := abs_le.mp h
    rw [clipReal,min_eq_right h₂,max_eq_right h₁,sub_self,abs_zero]
    positivity
  · have hr : |f * g| ≤ f^2/R := by
      by_cases hg : g = 0
      · rw [hg,mul_zero,abs_zero]; positivity
      have hga : 0 < |g| := abs_pos.mpr hg
      have hlt : R*|g| < |f| := by
        apply (mul_lt_mul_iff_right₀ hga).mp
        have ht := lt_of_not_ge h
        change R*g^2 < |f*g| at ht
        rw [abs_mul, ← sq_abs g, pow_two, ← mul_assoc] at ht
        nlinarith only [ht]
      apply (le_div_iff₀ hR).mpr
      rw [abs_mul,show |f| * |g| * R = |f| * (R * |g|) by ring,← sq_abs f,pow_two]
      exact mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)
    refine le_trans ?_ hr
    have ht : B < |f*g| := lt_of_not_ge h
    rcases lt_or_ge (f*g) 0 with hp | hp
    · rw [abs_of_neg hp] at ht hr ⊢
      have ht' : f*g ≤ -B := by linarith
      rw [clipReal,min_eq_right (by linarith),max_eq_left ht',
        abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg hp] at ht hr ⊢
      rw [clipReal,min_eq_left ht.le,max_eq_right (by linarith),abs_of_nonneg (by linarith)]
      linarith

/-- A bounded family of real L² functions that converges pointwise has convergent
pairings against any fixed real L² test. The clipped product is dominated by a
constant times the square of the test, and the clipping error is uniformly small. -/
private lemma tendsto_l2_pairing {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → X → ℝ} {f₀ g : X → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (h₀ : MemLp f₀ 2 μ) (hg : MemLp g 2 μ)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) l (𝓝 (f₀ x)))
    {C : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ᶠ n in l, (∫ x, f n x ^ 2 ∂μ) ≤ C)
    (hC₀ : (∫ x, f₀ x ^ 2 ∂μ) ≤ C) :
    Tendsto (fun n ↦ ∫ x, f n x*g x ∂μ) l (𝓝 (∫ x, f₀ x*g x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R := 4*C/ε+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hsmall : C/R < ε/4 := by
    apply (div_lt_iff₀ hR).mpr
    dsimp [R]
    have hh : ε/4*(4*C/ε+1) = C+ε/4 := by field_simp [hε.ne']
    rw [hh]
    linarith
  let B := fun x ↦ R*g x^2
  let A := fun u : X → ℝ ↦ fun x ↦ clipReal (B x) (u x*g x)
  have hBi : Integrable B μ := hg.integrable_sq.const_mul R
  have hB' : ∀ x, 0 ≤ B x := by intro x; dsimp [B]; positivity
  have haesm {u : X → ℝ} (hu : MemLp u 2 μ) : AEStronglyMeasurable (A u) μ := by
    exact ((hBi.aemeasurable.neg).max
      (hBi.aemeasurable.min (hu.aemeasurable.mul hg.aemeasurable))).aestronglyMeasurable
  have hbnd (u : X → ℝ) : ∀ x, ‖A u x‖ ≤ B x := by
    intro x
    exact abs_clipReal_le (hB' x) _
  have hai {u : X → ℝ} (hu : MemLp u 2 μ) : Integrable (A u) μ :=
    hBi.mono' (haesm hu) (Eventually.of_forall (hbnd u))
  have ht : Tendsto (fun n ↦ ∫ x, A (f n) x ∂μ) l (𝓝 (∫ x, A f₀ x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun n ↦ haesm (hf n))
      (Eventually.of_forall fun n ↦ Eventually.of_forall (hbnd (f n))) hBi
    filter_upwards [hpt] with x hx
    unfold A clipReal
    exact tendsto_const_nhds.max (tendsto_const_nhds.min (hx.mul_const (g x)))
  have herr {u : X → ℝ} (hu : MemLp u 2 μ) (hCb : (∫ x, u x^2 ∂μ) ≤ C) :
      dist (∫ x, u x*g x ∂μ) (∫ x, A u x ∂μ) ≤ C/R := by
    have huI : Integrable (fun x ↦ u x*g x) μ := hu.integrable_mul hg
    rw [dist_eq_norm, ← integral_sub huI (hai hu)]
    have hb : Integrable (fun x ↦ u x^2/R) μ := hu.integrable_sq.div_const R
    calc
      ‖∫ x, (fun y ↦ u y*g y) x - A u x ∂μ‖ ≤ ∫ x, u x^2/R ∂μ := by
        exact norm_integral_le_of_norm_le hb (Eventually.of_forall fun x ↦
          abs_sub_clipReal_le hR (u x) (g x))
      _ ≤ C/R := by rw [integral_div]; exact div_le_div_of_nonneg_right hCb hR.le
  filter_upwards [hCb, Metric.tendsto_nhds.mp ht (ε/2) (by positivity)] with n hn hn'
  calc
    dist (∫ x, f n x*g x ∂μ) (∫ x, f₀ x*g x ∂μ)
        ≤ dist (∫ x, f n x*g x ∂μ) (∫ x, A (f n) x ∂μ) +
            (dist (∫ x, A (f n) x ∂μ) (∫ x, A f₀ x ∂μ) +
            dist (∫ x, A f₀ x ∂μ) (∫ x, f₀ x*g x ∂μ)) := by
          exact (dist_triangle _ (∫ x, A (f n) x ∂μ) _).trans (add_le_add_right (dist_triangle _ _ _) _)
    _ < ε := by
      have h₁ := (herr (hf n) hn).trans_lt hsmall
      have h₂ := (herr h₀ hC₀).trans_lt hsmall
      rw [dist_comm (∫ x, A f₀ x ∂μ) (∫ x, f₀ x*g x ∂μ)]
      linarith

private def dilate (t : ℝ) (h : ℝ → ℝ) (x : ℝ) := h (t*x)

private lemma l2_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} (hf : MemLp f 2 μ)
    {t : ℝ} (ht : t ≠ 0) : MemLp (fun x ↦ f (t • x)) 2 μ := by
  have hmap : MemLp f 2 (μ.map (fun x ↦ t • x)) := by
    rw [Measure.map_addHaar_smul μ ht]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hmap.comp_of_map (by fun_prop)

private lemma quotient_dilate (h : ℝ → ℝ) {t : ℝ} (ht : t ≠ 0) (z : ℝ × ℝ) :
    differenceQuotient (dilate t h) z = t * differenceQuotient h (t • z) := by
  change (h (t*z.1)-h (t*z.2))/(z.1-z.2) = t*((h (t*z.1)-h (t*z.2))/(t*z.1-t*z.2))
  rw [← mul_sub]
  by_cases hz : z.1 = z.2
  · simp [hz]
  · field_simp [ht,sub_ne_zero.mpr hz]

private lemma l2_quotient_dilate {h : ℝ → ℝ} (hh : IsFormDomain h) {t : ℝ} (ht : t ≠ 0) :
    MemLp (differenceQuotient (dilate t h)) 2 vol2 := by
  rw [show differenceQuotient (dilate t h) = fun z ↦ t * differenceQuotient h (t • z)
    from funext (quotient_dilate h ht)]
  exact (l2_dilate (differenceQuotient_memLp hh) ht).const_mul t

private lemma dilate_ae_support {g : ℝ → ℝ} (hg : IsFormDomain g) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Icc (-a) a → dilate a⁻¹ g x = 0 := by
  have hq : Measure.QuasiMeasurePreserving (fun x : ℝ ↦ a⁻¹*x) volume volume := by
    refine ⟨by fun_prop,?_⟩
    rw [Real.map_volume_mul_left (inv_ne_zero ha.ne')]
    exact Measure.smul_absolutelyContinuous
  filter_upwards [hq.tendsto_ae.eventually hg.2.1] with x hx hout
  apply hx
  intro hin
  change -1 < a⁻¹*x ∧ a⁻¹*x < 1 at hin
  apply hout
  constructor
  · have h := mul_le_mul_of_nonneg_left hin.1.le ha.le
    rwa [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,mul_neg, mul_one] at h
  · have h := mul_le_mul_of_nonneg_left hin.2.le ha.le
    rwa [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,mul_one] at h

private lemma dilate_test_form {g : ℝ → ℝ} (hg : IsFormDomain g) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    IsFormDomain (dilate a⁻¹ g) := by
  refine ⟨l2_dilate hg.1 (inv_ne_zero ha.ne'),?_,?_⟩
  · filter_upwards [dilate_ae_support hg ha] with x hx xi
    exact hx (fun hyn ↦ xi ⟨by linarith [hyn.1],by linarith [hyn.2]⟩)
  · change Integrable (fun z : ℝ × ℝ ↦ (dilate a⁻¹ g z.1-dilate a⁻¹ g z.2)^2/(z.1-z.2)^2) vol2
    simpa only [differenceQuotient,div_pow] using
      (l2_quotient_dilate hg (inv_ne_zero ha.ne')).integrable_sq

private lemma integral_dilate_two (F : ℝ × ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ z, F (a • z) ∂vol2) = (a^2)⁻¹ * ∫ z, F z ∂vol2 := by
  rw [Measure.integral_comp_smul_of_nonneg vol2 F a (hR := ha), Module.finrank_prod, Module.finrank_self,
    show (1:ℕ)+1=2 by decide,smul_eq_mul]

private lemma dilate_quotient_square (h : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ z, differenceQuotient (dilate a h) z^2 ∂vol2 =
      ∫ z, differenceQuotient h z^2 ∂vol2 := by
  simp_rw [quotient_dilate h ha.ne',mul_pow,integral_const_mul]
  rw [integral_dilate_two (fun z ↦ differenceQuotient h z^2) ha.le]
  field_simp [ha.ne']

private lemma dilate_square (h : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ x, dilate a h x^2) = a⁻¹ * ∫ x, h x^2 := by
  simpa [dilate,smul_eq_mul,abs_of_pos (inv_pos.mpr ha)] using
    Measure.integral_comp_mul_left (fun x ↦ h x^2) a

private lemma dilate_pair (h g : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ x, h x * dilate a⁻¹ g x) = a * ∫ x, dilate a h x * g x := by
  let F := fun x : ℝ ↦ dilate a h x * g x
  have hF := Measure.integral_comp_inv_mul_left F a
  simp only [F,dilate,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,abs_of_pos ha,smul_eq_mul] at hF
  exact hF

private lemma dilate_energy_pair (h g : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    energy h (dilate a⁻¹ g) = energy (dilate a h) g := by
  rw [energy_eq_quotients,energy_eq_quotients]
  congr 1
  let F := fun z ↦ differenceQuotient (dilate a h) z * differenceQuotient g z
  have hF := integral_dilate_two F (inv_pos.mpr ha).le
  have heq (z : ℝ × ℝ) : F (a⁻¹ • z) =
      a^2 * (differenceQuotient h z * differenceQuotient (dilate a⁻¹ g) z) := by
    dsimp [F]
    rw [quotient_dilate h ha.ne',smul_smul,mul_inv_cancel₀ ha.ne',one_smul,
      quotient_dilate g (inv_ne_zero ha.ne')]
    field_simp [ha.ne']
  simp_rw [heq,integral_const_mul] at hF
  rw [inv_pow, inv_inv] at hF
  exact (mul_left_cancel₀ (pow_ne_zero 2 ha.ne') hF)

private noncomputable def approximationScale (n : ℕ) : ℝ := 1 - ((n:ℝ)+2)⁻¹

private lemma approximationScale_bound (n : ℕ) : 1/2 ≤ approximationScale n := by
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hp : 0 < (n:ℝ)+2 := by positivity
  have hi : ((n:ℝ)+2)⁻¹ ≤ (2:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  norm_num at hi
  dsimp [approximationScale]
  linarith

private lemma approximationScale_pos (n : ℕ) : 0 < approximationScale n :=
  (by norm_num : (0:ℝ)<1/2).trans_le (approximationScale_bound n)

private lemma approximationScale_lt (n : ℕ) : approximationScale n < 1 := by
  have h : 0 < ((n:ℝ)+2)⁻¹ := by positivity
  dsimp [approximationScale]
  linarith

private lemma approximationScale_tendsto : Tendsto approximationScale atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ ↦ 1-((n:ℝ)+2)⁻¹) atTop (𝓝 1)
  simpa using
    (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp h)

private lemma dilate_values_tendsto {h : ℝ → ℝ} (hc : Continuous h) (x : ℝ) :
    Tendsto (fun n ↦ dilate (approximationScale n) h x) atTop (𝓝 (h x)) := by
  have hx : Tendsto (fun n ↦ approximationScale n*x) atTop (𝓝 x) := by
    simpa only [one_mul] using approximationScale_tendsto.mul_const x
  exact hc.continuousAt.tendsto.comp hx

private lemma dilate_l2_pair_tendsto {h g : ℝ → ℝ} (hc : Continuous h)
    (hh : MemLp h 2 volume) (hg : MemLp g 2 volume) :
    Tendsto (fun n ↦ ∫ x, dilate (approximationScale n) h x*g x) atTop (𝓝 (∫ x, h x*g x)) := by
  let C := ∫ x, h x^2
  have hC : 0 ≤ C := integral_nonneg fun x ↦ sq_nonneg (h x)
  apply tendsto_l2_pairing (C := 2*C)
    (fun n ↦ l2_dilate hh (approximationScale_pos n).ne') hh hg
    (Eventually.of_forall (dilate_values_tendsto hc)) (by positivity)
  · exact Eventually.of_forall fun n ↦ by
      change (∫ x, dilate (approximationScale n) h x^2) ≤ 2*C
      rw [dilate_square h (approximationScale_pos n)]
      have hn : (approximationScale n)⁻¹ ≤ 2 := by
        simpa using inv_anti₀ (by norm_num : (0:ℝ)<1/2) (approximationScale_bound n)
      exact mul_le_mul_of_nonneg_right hn hC
  · change C ≤ 2*C
    linarith

private lemma dilate_energy_tendsto {h g : ℝ → ℝ} (hc : Continuous h)
    (hh : IsFormDomain h) (hg : IsFormDomain g) :
    Tendsto (fun n ↦ energy h (dilate (approximationScale n)⁻¹ g)) atTop (𝓝 (energy h g)) := by
  simp_rw [fun n ↦ dilate_energy_pair h g (approximationScale_pos n)]
  simp_rw [energy_eq_quotients]
  apply Tendsto.div_const
  let C := ∫ z, differenceQuotient h z^2 ∂vol2
  have hC : 0 ≤ C := integral_nonneg fun z ↦ sq_nonneg _
  have hval (z : ℝ × ℝ) : Tendsto (fun n ↦ differenceQuotient (dilate (approximationScale n) h) z)
      atTop (𝓝 (differenceQuotient h z)) := by
    unfold differenceQuotient
    exact ((dilate_values_tendsto hc z.1).sub (dilate_values_tendsto hc z.2)).div_const _
  exact tendsto_l2_pairing
    (fun n ↦ l2_quotient_dilate hh (approximationScale_pos n).ne')
    (differenceQuotient_memLp hh) (differenceQuotient_memLp hg) (Eventually.of_forall hval) hC
    (Eventually.of_forall fun n ↦ (dilate_quotient_square h (approximationScale_pos n)).le) le_rfl

private lemma integral_form_full {h g : ℝ → ℝ} (hg : IsFormDomain g) :
    (∫ x in interval, h x*g x) = ∫ x, h x*g x := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hg.2.1] with x hx hn
  rw [hx hn,mul_zero]

private lemma pointwise_implies_weak {h : ℝ → ℝ} {l : ℝ} (hc : Continuous h)
    (hs : ContDiffOn ℝ 2 h interval) (hf : IsFormDomain h)
    (hp : ∀ x ∈ interval, Tendsto (truncatedOperator h x) (𝓝[>] (0:ℝ)) (𝓝 (l*h x))) :
    IsWeakEigenfunction h l := by
  have hpv (x : ℝ) (hx : x ∈ interval) : principalValue h x = l*h x :=
    tendsto_nhds_unique (truncated_tendsto_principalValue hc hs hf hx) (hp x hx)
  refine ⟨hf,fun g hg ↦ ?_⟩
  let G := fun n ↦ dilate (approximationScale n)⁻¹ g
  have hG (n : ℕ) : IsFormDomain (G n) := dilate_test_form hg (approximationScale_pos n) (approximationScale_lt n)
  have hI (n : ℕ) : energy h (G n) = l * ∫ x, h x*G n x := by
    have hs' := dilate_ae_support hg (approximationScale_pos n)
    have h₀ := approximationScale_lt n
    rw [form_pairing_on_compact hc hs hf (hG n) (neg_lt_neg h₀) h₀ hs',← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(hG n).2.1] with x hx
    by_cases hx' : x ∈ interval
    · rw [hpv x hx']; ring
    · simp [hx hx']
  have htl : Tendsto (fun n ↦ energy h (G n)) atTop (𝓝 (energy h g)) := dilate_energy_tendsto hc hf hg
  have ht : Tendsto (fun n ↦ ∫ x, dilate (approximationScale n) h x*g x) atTop
      (𝓝 (∫ x, h x*g x)) := dilate_l2_pair_tendsto hc hf.1 hg.1
  have htr : Tendsto (fun n ↦ l * ∫ x, h x*G n x) atTop (𝓝 (l * ∫ x, h x*g x)) := by
    simpa only [G,dilate_pair h g (approximationScale_pos _),one_mul] using
      (approximationScale_tendsto.mul ht).const_mul l
  rw [integral_form_full hg]
  exact tendsto_nhds_unique (htl.congr hI) htr

end HalfLaplaceProof

open HalfLaplaceProof

theorem OMA.solution : OMA.R_mo_433746_R1.H1 := by
  intro h l hc hs hf
  exact ⟨weak_implies_pointwise hc hs, pointwise_implies_weak hc hs hf⟩
