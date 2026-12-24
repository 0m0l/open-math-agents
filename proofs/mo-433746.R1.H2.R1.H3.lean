import OMAReductions.R_mo_433746_R1_H2_R1

/-!
# Regular representatives of the interval half-Laplacian

Credit: @lastguru-net
Source: https://arxiv.org/abs/0906.3113, Section 11.2, for the sine-mode formulation.

The substitution x = cos u turns the zero-extension form into the angular
odd form. Its same-side and reflected kernels differ by the exact Jacobian
factor, with the remaining diagonal terms supplied by the exterior integral.
The Poisson formula on the disk diagonalizes the angular form on the sine
tests. The resulting coefficient relation, Parseval and two integrations by
parts give three square-summable weighted coefficient sequences, enough to
sum two ordinary derivatives. Composing with arccos gives the continuous
zero extension and interior C² representative. A symmetric second difference
then identifies the principal value with the weak equation.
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


end HalfLaplaceProof


open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real Interval

namespace OMA.MO433746Regularity

open OMA.S_mo_433746

private def angle : Set ℝ := Ioo 0 Real.pi

private theorem cos_mem (x : ℝ) (hx : x ∈ angle) : Real.cos x ∈ interval := by
  have hc := Real.strictAntiOn_cos
  constructor
  · rw [← Real.cos_pi]
    exact hc ⟨hx.1.le, hx.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hx.2
  · rw [← Real.cos_zero]
    exact hc ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1

private theorem cos_image_angle : Real.cos '' angle = interval := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact cos_mem x hx
  · intro x hx
    refine ⟨Real.arccos x, ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩, ?_⟩
    exact Real.cos_arccos hx.1.le hx.2.le

private theorem cos_inj_angle : InjOn Real.cos angle :=
  Real.strictAntiOn_cos.injOn.mono (Ioo_subset_Icc_self)

private theorem cos_chart_integral (g : ℝ → ℝ) :
    (∫ x in interval, g x) = ∫ t in angle, Real.sin t * g (Real.cos t) := by
  rw [← cos_image_angle]
  refine (integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt) cos_inj_angle g).trans ?_
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)]

private theorem cos_chart_integrable (g : ℝ → ℝ) :
    IntegrableOn g interval ↔ IntegrableOn (fun t => Real.sin t * g (Real.cos t)) angle := by
  rw [← cos_image_angle]
  refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt) cos_inj_angle g).trans
    (integrableOn_congr_fun (fun t ht => by
      simp [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)]) measurableSet_Ioo)

private noncomputable def cosPair (z : ℝ × ℝ) : ℝ × ℝ := (Real.cos z.1, Real.cos z.2)

private noncomputable def cosPairDeriv (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin z.1)).prodMap
    (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin z.2))

private theorem cosPair_image : cosPair '' (angle ×ˢ angle) = interval ×ˢ interval := by
  rw [← cos_image_angle]
  exact Set.prodMap_image_prod _ _ _ _

private theorem cosPair_inj : InjOn cosPair (angle ×ˢ angle) := by
  intro p hp q hq h
  exact Prod.ext (cos_inj_angle hp.1 hq.1 (congrArg Prod.fst h))
    (cos_inj_angle hp.2 hq.2 (congrArg Prod.snd h))

private theorem cosPair_hasDeriv (z : ℝ × ℝ) : HasFDerivAt cosPair (cosPairDeriv z) z :=
  (Real.hasDerivAt_cos z.1).hasFDerivAt.prodMap z (Real.hasDerivAt_cos z.2).hasFDerivAt

private theorem cosPair_abs_det (z : ℝ × ℝ) (hz : z ∈ angle ×ˢ angle) :
    |(cosPairDeriv z).det| = Real.sin z.1 * Real.sin z.2 := by
  change |LinearMap.det ((LinearMap.toSpanSingleton ℝ ℝ (-Real.sin z.1)).prodMap
    (LinearMap.toSpanSingleton ℝ ℝ (-Real.sin z.2)))| = _
  have hdet (a : ℝ) : LinearMap.det (LinearMap.toSpanSingleton ℝ ℝ a) = a := by
    have he : LinearMap.toSpanSingleton ℝ ℝ a = Algebra.lsmul ℝ ℝ ℝ a := by
      ext
      simp [mul_comm]
    rw [he, Algebra.det_lsmul, Module.finrank_self, pow_one]
  rw [LinearMap.det_prodMap, hdet, hdet, abs_mul, abs_neg, abs_neg,
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2),
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2)]

private theorem cosPair_integral (g : ℝ × ℝ → ℝ) :
    (∫ z in interval ×ˢ interval, g z) =
      ∫ t in angle ×ˢ angle, (Real.sin t.1 * Real.sin t.2) * g (cosPair t) := by
  rw [← cosPair_image]
  refine (integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun z _ => (cosPair_hasDeriv z).hasFDerivWithinAt) cosPair_inj g).trans ?_
  apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
  intro z hz
  change |(cosPairDeriv z).det| • g (cosPair z) = _
  rw [cosPair_abs_det z hz, smul_eq_mul]

private theorem cosPair_integrable (g : ℝ × ℝ → ℝ) :
    IntegrableOn g (interval ×ˢ interval) ↔
      IntegrableOn (fun t => (Real.sin t.1 * Real.sin t.2) * g (cosPair t)) (angle ×ˢ angle) := by
  rw [← cosPair_image]
  refine (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun z _ => (cosPair_hasDeriv z).hasFDerivWithinAt) cosPair_inj g).trans ?_
  refine integrableOn_congr_fun (fun z hz => ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
  change |(cosPairDeriv z).det| • g (cosPair z) = _
  rw [cosPair_abs_det z hz, smul_eq_mul]

private noncomputable def angularKernel (t : ℝ) : ℝ := (4 * Real.sin (t/2)^2)⁻¹

private theorem angularKernel_identity {u v : ℝ} (hu : u ∈ angle) (hv : v ∈ angle) (hne : u ≠ v) :
    Real.sin u * Real.sin v / (Real.cos u - Real.cos v)^2 =
      angularKernel (u-v) - angularKernel (u+v) := by
  have hplus : Real.sin ((u+v)/2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1, hv.1]) (by linarith [hu.2, hv.2])).ne'
  have hminus : Real.sin ((u-v)/2) ≠ 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hpos : 0 < Real.sin ((v-u)/2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hv.2, hu.1])
      rw [show (u-v)/2 = -((v-u)/2) by ring, Real.sin_neg]
      exact neg_ne_zero.mpr hpos.ne'
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hu.2, hv.1])).ne'
  have hc : Real.cos u - Real.cos v =
      -2 * Real.sin ((u+v)/2) * Real.sin ((u-v)/2) := by
    simpa [sub_eq_add_neg, mul_comm, mul_assoc, mul_left_comm] using Real.cos_sub_cos u v
  have hs : Real.sin u * Real.sin v =
      Real.sin ((u+v)/2)^2 - Real.sin ((u-v)/2)^2 := by
    have ha := Real.cos_two_mul ((u+v)/2)
    have hb := Real.cos_two_mul ((u-v)/2)
    rw [show 2*((u+v)/2)=u+v by ring, Real.cos_add] at ha
    rw [show 2*((u-v)/2)=u-v by ring, Real.cos_sub] at hb
    nlinarith only [ha, hb, Real.sin_sq_add_cos_sq ((u+v)/2),
      Real.sin_sq_add_cos_sq ((u-v)/2)]
  rw [angularKernel, angularKernel, hc, hs]
  field_simp [hplus, hminus]; ring

private theorem inv_sq_integral {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Ici d) ∧
      (∫ t in Ici d, (t^2)⁻¹) = d⁻¹ := by
  have heq : EqOn (fun t : ℝ => (t^2)⁻¹) (fun t => t ^ (-2 : ℝ)) (Ioi d) := by
    intro t ht
    change (t^2)⁻¹ = t ^ (-2 : ℝ)
    rw [Real.rpow_neg (hd.trans ht).le, Real.rpow_ofNat]
  constructor
  · rw [integrableOn_Ici_iff_integrableOn_Ioi, integrableOn_congr_fun heq measurableSet_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) hd
  · rw [integral_Ici_eq_integral_Ioi, setIntegral_congr_fun measurableSet_Ioi heq,
      integral_Ioi_rpow_of_lt (by norm_num) hd]
    norm_num
    rw [Real.rpow_neg hd.le, Real.rpow_one]

private theorem exterior_kernel {x : ℝ} (hx : x ∈ interval) :
    IntegrableOn (fun y : ℝ => ((x-y)^2)⁻¹) intervalᶜ ∧
      (∫ y in intervalᶜ, ((x-y)^2)⁻¹) = 2 / (1 - x^2) := by
  let f := fun y : ℝ => ((x-y)^2)⁻¹
  have hm : Iic (-1 : ℝ) = (fun t : ℝ => x-t) '' Ici (x+1) := by
    ext y
    constructor
    · intro hy
      exact ⟨x-y, show x+1 ≤ x-y by linarith [show y ≤ -1 from hy], by ring⟩
    · rintro ⟨t, ht, rfl⟩
      change x-t ≤ -1
      linarith [show x+1 ≤ t from ht]
  have hp : Ici (1 : ℝ) = (fun t : ℝ => x+t) '' Ici (1-x) := by
    ext y
    constructor
    · intro hy
      exact ⟨y-x, show 1-x ≤ y-x by linarith [show 1 ≤ y from hy], by ring⟩
    · rintro ⟨t, ht, rfl⟩
      change 1 ≤ x+t
      linarith [show 1-x ≤ t from ht]
  have hDm (t : ℝ) : HasDerivWithinAt (fun t : ℝ => x-t) (-1) (Ici (x+1)) t := by
    simpa using ((hasDerivAt_id t).const_sub x).hasDerivWithinAt
  have hDp (t : ℝ) : HasDerivWithinAt (fun t : ℝ => x+t) 1 (Ici (1-x)) t := by
    simpa using ((hasDerivAt_id t).const_add x).hasDerivWithinAt
  have hmmeas : MeasurableSet (Ici (x+1)) := measurableSet_Ici
  have hpmeas : MeasurableSet (Ici (1-x)) := measurableSet_Ici
  have him : InjOn (fun t : ℝ => x-t) (Ici (x+1)) := by intro a _ b _ he; linarith
  have hip : InjOn (fun t : ℝ => x+t) (Ici (1-x)) := by intro a _ b _ he; linarith
  have hfm : (fun t : ℝ => |(-1 : ℝ)| • f (x-t)) = (fun t : ℝ => (t^2)⁻¹) := by
    funext t
    simp [f]
  have hfp : (fun t : ℝ => |(1 : ℝ)| • f (x+t)) = (fun t : ℝ => (t^2)⁻¹) := by
    funext t
    simp [f, show x-(x+t) = -t by ring]
  obtain ⟨hm_i, hm_val⟩ := inv_sq_integral (show 0 < x+1 by linarith [hx.1])
  obtain ⟨hp_i, hp_val⟩ := inv_sq_integral (show 0 < 1-x by linarith [hx.2])
  have him' : IntegrableOn f (Iic (-1)) := by
    rw [hm, integrableOn_image_iff_integrableOn_abs_deriv_smul hmmeas (fun t _ => hDm t) him, hfm]
    exact hm_i
  have hip' : IntegrableOn f (Ici 1) := by
    rw [hp, integrableOn_image_iff_integrableOn_abs_deriv_smul hpmeas (fun t _ => hDp t) hip, hfp]
    exact hp_i
  have hparts : intervalᶜ = Iic (-1 : ℝ) ∪ Ici 1 := by
    ext z
    constructor
    · intro hz
      change ¬ (-1 < z ∧ z < 1) at hz
      rcases not_and_or.mp hz with hl | hr
      · exact Or.inl (le_of_not_gt hl)
      · exact Or.inr (le_of_not_gt hr)
    · intro hz hi
      exact hz.elim (fun h => hi.1.not_ge h) (fun h => hi.2.not_ge h)
  change IntegrableOn f _ ∧ (∫ y in _, f y) = _
  rw [hparts]
  refine ⟨him'.union hip', ?_⟩
  have hdis : Disjoint (Iic (-1 : ℝ)) (Ici 1) := by
    refine Set.disjoint_left.mpr ?_
    intro z h hz
    linarith [show z ≤ -1 from h, show 1 ≤ z from hz]
  rw [setIntegral_union hdis measurableSet_Ici him' hip', hm, hp,
    integral_image_eq_integral_abs_deriv_smul hmmeas (fun t _ => hDm t) him f,
    integral_image_eq_integral_abs_deriv_smul hpmeas (fun t _ => hDp t) hip f,
    hfm, hfp, hm_val, hp_val]
  have hne₁ : x+1 ≠ 0 := by linarith [hx.1]
  have hne₂ : 1-x ≠ 0 := by linarith [hx.2]
  have hne₃ : 1-x^2 ≠ 0 := by rw [show 1-x^2=(x+1)*(1-x) by ring]; exact mul_ne_zero hne₁ hne₂
  field_simp [hne₁, hne₂, hne₃]
  ring

private theorem angularKernel_even (t : ℝ) : angularKernel (-t) = angularKernel t := by
  simp [angularKernel, show -t / 2 = -(t/2) by ring, Real.sin_neg]

private theorem angularKernel_plus_integral {u : ℝ} (hu : u ∈ angle) :
    IntegrableOn (fun v => angularKernel (u+v)) angle ∧
      (∫ v in angle, angularKernel (u+v)) = (Real.sin u)⁻¹ := by
  have hpos (v : ℝ) (hv : v ∈ Icc 0 Real.pi) : 0 < Real.sin ((u+v)/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1, hv.1]) (by linarith [hu.2, hv.2])
  let a := fun v : ℝ => (u+v)/2
  let F := fun v : ℝ => -(Real.cos (a v) / Real.sin (a v)) / 2
  have ha (v : ℝ) : HasDerivAt a (1/2) v :=
    ((hasDerivAt_id v).const_add u).div_const 2
  have hd (v : ℝ) (hv : v ∈ Icc 0 Real.pi) :
      HasDerivAt F (angularKernel (u+v)) v := by
    have H := (((ha v).cos.div (ha v).sin (hpos v hv).ne').neg).div_const 2
    refine H.congr_deriv ?_
    have hs : Real.sin (a v) ≠ 0 := (hpos v hv).ne'
    unfold angularKernel
    change _ = (4 * Real.sin (a v)^2)⁻¹
    field_simp [hs]
    nlinarith only [Real.sin_sq_add_cos_sq (a v)]
  have hc : ContinuousOn (fun v => angularKernel (u+v)) (Icc 0 Real.pi) := by
    intro v hv
    apply ContinuousAt.continuousWithinAt
    refine (ContinuousAt.inv₀ (by fun_prop) ?_)
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (hpos v hv).ne')
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) Real.pi_pos.le
  have hu' : 0 < Real.sin (u/2) := by simpa using hpos 0 (left_mem_Icc.mpr Real.pi_pos.le)
  have hc' : 0 < Real.cos (u/2) := by
    have h := hpos Real.pi (right_mem_Icc.mpr Real.pi_pos.le)
    rwa [show (u+Real.pi)/2 = u/2 + Real.pi/2 by ring, Real.sin_add_pi_div_two] at h
  constructor
  · exact hi.1.mono_set Ioo_subset_Ioc_self
  · change (∫ v in Ioo 0 Real.pi, angularKernel (u+v)) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
        (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
        (fun v hv => hd v (Ioo_subset_Icc_self hv)) hi]
    dsimp [F, a]
    rw [add_zero, show (u+Real.pi)/2 = u/2+Real.pi/2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      show u = 2*(u/2) by ring, Real.sin_two_mul]
    ring_nf
    field_simp [hu'.ne', hc'.ne']
    nlinarith only [Real.sin_sq_add_cos_sq (u/2)]

private noncomputable abbrev vol2 : Measure (ℝ × ℝ) := volume.prod volume

private noncomputable def formKernel (f g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (f z.1 - f z.2) * (g z.1 - g z.2) / (z.1 - z.2)^2

private theorem formKernel_swap (f g : ℝ → ℝ) (z : ℝ × ℝ) :
    formKernel f g z.swap = formKernel f g z := by
  unfold formKernel
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← neg_sub (f z.1), ← neg_sub (g z.1), ← neg_sub z.1, neg_mul_neg, neg_sq]

private theorem weak_representative {f g : ℝ → ℝ} {a : ℝ} (hfg : f =ᵐ[volume] g) :
    IsWeakEigenfunction f a ↔ IsWeakEigenfunction g a := by
  have hK (w : ℝ → ℝ) : formKernel f w =ᵐ[vol2] formKernel g w := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfg,
      Measure.quasiMeasurePreserving_snd.ae hfg] with z h₁ h₂
    simp [formKernel, h₁, h₂]
  have hK' : formKernel f f =ᵐ[vol2] formKernel g g := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfg,
      Measure.quasiMeasurePreserving_snd.ae hfg] with z h₁ h₂
    simp [formKernel, h₁, h₂]
  have hdomain : IsFormDomain f ↔ IsFormDomain g := by
    have hs : (∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → f x = 0) ↔
        (∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → g x = 0) := by
      constructor <;> intro h
      · filter_upwards [hfg, h] with x hx h'
        simpa [hx] using h'
      · filter_upwards [hfg, h] with x hx h'
        simpa [hx] using h'
    change (MemLp f 2 volume ∧ _ ∧ Integrable _ vol2) ↔
      (MemLp g 2 volume ∧ _ ∧ Integrable _ vol2)
    rw [memLp_congr_ae hfg, hs]
    have hi := integrable_congr hK'
    unfold formKernel at hi
    simp only [← pow_two] at hi
    rw [hi]
  have henergy (w : ℝ → ℝ) : energy f w = energy g w := by
    change (∫ z, formKernel f w z ∂vol2) / _ = (∫ z, formKernel g w z ∂vol2) / _
    rw [integral_congr_ae (hK w)]
  have hinner (w : ℝ → ℝ) : (∫ x in interval, f x * w x) = ∫ x in interval, g x * w x :=
    integral_congr_ae (ae_restrict_of_ae (hfg.mul Filter.EventuallyEq.rfl))
  exact ⟨fun hf => ⟨hdomain.mp hf.1, fun w hw => by rw [← henergy, ← hinner, hf.2 w hw]⟩,
    fun hg => ⟨hdomain.mpr hg.1, fun w hw => by rw [henergy, hinner, hg.2 w hw]⟩⟩

private theorem exists_measurable_weak {f : ℝ → ℝ} {a : ℝ} (hf : IsWeakEigenfunction f a) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x ∉ interval, g x = 0) ∧ g =ᵐ[volume] f ∧
      IsWeakEigenfunction g a := by
  have hm := hf.1.1.aestronglyMeasurable
  let g := interval.indicator (hm.mk f)
  have he : g =ᵐ[volume] f := by
    filter_upwards [hm.ae_eq_mk, hf.1.2.1] with x hx hs
    by_cases hi : x ∈ interval
    · simpa [g, hi] using hx.symm
    · simp [g, hi, hs hi]
  exact ⟨g, hm.stronglyMeasurable_mk.measurable.indicator measurableSet_Ioo,
    fun x hx => indicator_of_notMem hx _, he, (weak_representative he).mpr hf⟩

private theorem formKernel_of_form {f g : ℝ → ℝ} (hf : IsFormDomain f) (hg : IsFormDomain g) :
    Integrable (formKernel f g) vol2 := by
  have hd {f : ℝ → ℝ} (hf : IsFormDomain f) :
      MemLp (fun z : ℝ × ℝ => (f z.1-f z.2)/(z.1-z.2)) 2 vol2 := by
    apply (memLp_two_iff_integrable_sq ?_).mpr
    · have hsq := hf.2.2
      change Integrable (fun z : ℝ × ℝ => (f z.1-f z.2)^2/(z.1-z.2)^2) vol2 at hsq
      simpa only [div_pow] using hsq
    · exact (((hf.1.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
        (hf.1.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).div
          (by fun_prop)).aestronglyMeasurable
  have hpair := (hd hf).integrable_mul (hd hg)
  change Integrable (fun z : ℝ × ℝ => ((f z.1-f z.2)/(z.1-z.2)) *
    ((g z.1-g z.2)/(z.1-z.2))) vol2 at hpair
  unfold formKernel
  simpa only [div_mul_div_comm, pow_two] using hpair

private theorem exterior_pair {f g : ℝ → ℝ}
    (hf : ∀ x ∉ interval, f x = 0) (hg : ∀ x ∉ interval, g x = 0)
    (hi : IntegrableOn (formKernel f g) (interval ×ˢ intervalᶜ) vol2) :
    IntegrableOn (fun x => f x * g x * (2/(1-x^2))) interval ∧
      (∫ z in interval ×ˢ intervalᶜ, formKernel f g z ∂vol2) =
        ∫ x in interval, f x * g x * (2/(1-x^2)) := by
  have hval : EqOn (fun x => ∫ y in intervalᶜ, formKernel f g (x,y))
      (fun x => f x * g x * (2/(1-x^2))) interval := by
    intro x hx
    have heq : EqOn (fun y => formKernel f g (x,y))
        (fun y => (f x * g x) * ((x-y)^2)⁻¹) intervalᶜ := by
      intro y hy
      simp [formKernel, hf y hy, hg y hy, div_eq_mul_inv]
    change (∫ y in intervalᶜ, formKernel f g (x,y)) = f x * g x * (2/(1-x^2))
    have hm : MeasurableSet intervalᶜ := measurableSet_Ioo.compl
    exact (setIntegral_congr_fun (μ := volume) hm heq).trans
      (by rw [integral_const_mul, (exterior_kernel hx).2])
  refine ⟨?_, (setIntegral_prod _ hi).trans (setIntegral_congr_fun measurableSet_Ioo hval)⟩
  apply (integrableOn_congr_fun hval measurableSet_Ioo).mp
  rw [IntegrableOn, vol2, ← Measure.prod_restrict] at hi
  exact hi.integral_prod_left

/-- After the cosine change of variables, even unweighted L² is available from the
stronger endpoint estimate inherited from the exterior part of the energy. -/
private theorem angle_weighted_sq {f : ℝ → ℝ}
    (hz : ∀ x ∉ interval, f x = 0) (hf : IsFormDomain f) :
    IntegrableOn (fun t => (f (Real.cos t))^2 / Real.sin t) angle := by
  have h := (exterior_pair hz hz (formKernel_of_form hf hf).integrableOn).1
  have hc := (cos_chart_integrable _).mp h
  have heq : EqOn (fun t => Real.sin t * (f (Real.cos t) * f (Real.cos t) *
      (2/(1-(Real.cos t)^2)))) (fun t => 2 * ((f (Real.cos t))^2 / Real.sin t)) angle := by
    intro t ht
    have hs := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    change Real.sin t * (f (Real.cos t) * f (Real.cos t) *
      (2/(1-(Real.cos t)^2))) = _
    rw [← Real.sin_sq]
    field_simp [hs]
  have hi := (integrableOn_congr_fun heq measurableSet_Ioo).mp hc
  have hh (t : ℝ) : (2:ℝ)⁻¹ * (2 * ((f (Real.cos t))^2 / Real.sin t)) =
      (f (Real.cos t))^2 / Real.sin t := by ring
  change Integrable _ (volume.restrict angle)
  simpa only [hh] using hi.const_mul ((2:ℝ)⁻¹)

private theorem formKernel_partition (f g : ℝ → ℝ)
    (hf : ∀ x ∉ interval, f x = 0) (_hg : ∀ x ∉ interval, g x = 0)
    (hi : Integrable (formKernel f g) vol2) :
    (∫ z, formKernel f g z ∂vol2) =
      (∫ z in interval ×ˢ interval, formKernel f g z ∂vol2) +
      2 * ∫ z in interval ×ˢ intervalᶜ, formKernel f g z ∂vol2 := by
  let k := formKernel f g
  let A := interval
  let B := intervalᶜ
  have hmA : MeasurableSet A := measurableSet_Ioo
  have hmB : MeasurableSet B := hmA.compl
  have he (s : Set ℝ) (hs : MeasurableSet s) :
      (∫ z in s ×ˢ (univ : Set ℝ), k z ∂vol2) =
        (∫ z in s ×ˢ A, k z ∂vol2) + ∫ z in s ×ˢ B, k z ∂vol2 := by
    have hd : Disjoint (s ×ˢ A) (s ×ˢ B) :=
      Set.disjoint_left.mpr (fun z h₁ h₂ => h₂.2 h₁.2)
    rw [← setIntegral_union hd (hs.prod hmB) hi.integrableOn hi.integrableOn,
      ← Set.prod_union, show A ∪ B = univ from union_compl_self _]
  have he' : (∫ z, k z ∂vol2) = (∫ z in A ×ˢ (univ : Set ℝ), k z ∂vol2) +
      ∫ z in B ×ˢ (univ : Set ℝ), k z ∂vol2 := by
    have hd : Disjoint (A ×ˢ (univ : Set ℝ)) (B ×ˢ (univ : Set ℝ)) :=
      Set.disjoint_left.mpr (fun z h₁ h₂ => h₂.1 h₁.1)
    rw [← setIntegral_union hd (hmB.prod MeasurableSet.univ) hi.integrableOn hi.integrableOn,
      ← Set.union_prod, show A ∪ B = univ from union_compl_self _, univ_prod_univ, Measure.restrict_univ]
  rw [he', he A hmA, he B hmB]
  have hswap : (∫ z in B ×ˢ A, k z ∂vol2) = ∫ z in A ×ˢ B, k z ∂vol2 := by
    simpa only [k, formKernel_swap] using setIntegral_prod_swap A B k
  have hzero : (∫ z in B ×ˢ B, k z ∂vol2) = 0 := by
    rw [← integral_zero (α := ℝ × ℝ) (G := ℝ) (μ := vol2.restrict (B ×ˢ B))]
    apply setIntegral_congr_fun (hmB.prod hmB)
    intro z hz
    simp [k, formKernel, hf z.1 hz.1, hf z.2 hz.2]
  rw [hswap, hzero]
  ring

private theorem nonnegative_pair_integrable {S T : Set ℝ}
    (hS : MeasurableSet S) {k : ℝ × ℝ → ℝ} (hk : Measurable k)
    (hn : ∀ z ∈ S ×ˢ T, 0 ≤ k z)
    (hsection : ∀ x ∈ S, IntegrableOn (fun y => k (x,y)) T)
    (houter : IntegrableOn (fun x => ∫ y in T, k (x,y)) S)
    (hT : MeasurableSet T) :
    IntegrableOn k (S ×ˢ T) vol2 := by
  rw [IntegrableOn, vol2, ← Measure.prod_restrict]
  refine (integrable_prod_iff hk.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) hS] with x hx using hsection x hx
  · apply (integrableOn_congr_fun (s := S) ?_ hS).mp houter
    intro x hx
    apply setIntegral_congr_fun hT
    intro y hy
    exact (Real.norm_of_nonneg (hn (x,y) ⟨hx,hy⟩)).symm

private theorem exterior_square_integrable {f : ℝ → ℝ} (hm : Measurable f)
    (hf : ∀ x ∉ interval, f x = 0)
    (hw : IntegrableOn (fun x => f x * f x * (2/(1-x^2))) interval) :
    IntegrableOn (formKernel f f) (interval ×ˢ intervalᶜ) vol2 := by
  have hmc : MeasurableSet intervalᶜ := measurableSet_Ioo.compl
  have hp (x : ℝ) : EqOn (fun y => formKernel f f (x,y))
      (fun y => f x * f x * ((x-y)^2)⁻¹) intervalᶜ := by
    intro y hy
    simp [formKernel, hf y hy, div_eq_mul_inv]
  refine nonnegative_pair_integrable measurableSet_Ioo (by unfold formKernel; fun_prop)
    (fun z _ => div_nonneg (mul_self_nonneg _) (sq_nonneg _)) ?_ ?_ hmc
  · intro x hx
    apply (integrableOn_congr_fun (hp x) hmc).mpr
    exact ((exterior_kernel hx).1).const_mul _
  · apply (integrableOn_congr_fun (s := interval) ?_ measurableSet_Ioo).mpr hw
    intro x hx
    change (∫ y in intervalᶜ, formKernel f f (x,y)) = _
    exact (setIntegral_congr_fun (μ := volume) hmc (hp x)).trans
      (by rw [integral_const_mul, (exterior_kernel hx).2])

private theorem cosPair_formKernel (f g : ℝ → ℝ) :
    EqOn (fun z => (Real.sin z.1 * Real.sin z.2) * formKernel f g (cosPair z))
      (fun z => (f (Real.cos z.1) - f (Real.cos z.2)) *
        (g (Real.cos z.1) - g (Real.cos z.2)) *
        (angularKernel (z.1-z.2) - angularKernel (z.1+z.2))) (angle ×ˢ angle) := by
  intro z hz
  let d := (f (Real.cos z.1) - f (Real.cos z.2)) * (g (Real.cos z.1) - g (Real.cos z.2))
  change (Real.sin z.1 * Real.sin z.2) * (d / (Real.cos z.1 - Real.cos z.2)^2) =
    d * (angularKernel (z.1-z.2) - angularKernel (z.1+z.2))
  by_cases h : z.1 = z.2
  · simp [d, h]
  · rw [← angularKernel_identity hz.1 hz.2 h]
    ring

private theorem angle_plus_first_integrable {f : ℝ → ℝ} (hm : Measurable f)
    (hi : IntegrableOn (fun u => f u ^ 2 / Real.sin u) angle) :
    IntegrableOn (fun z : ℝ × ℝ => f z.1 ^ 2 * angularKernel (z.1+z.2)) (angle ×ˢ angle) vol2 := by
  refine nonnegative_pair_integrable measurableSet_Ioo (by unfold angularKernel; fun_prop)
    (fun z _ => by unfold angularKernel; positivity) ?_ ?_ measurableSet_Ioo
  · intro x hx
    change Integrable (fun y => f x ^ 2 * angularKernel (x+y)) (volume.restrict angle)
    exact (angularKernel_plus_integral hx).1.const_mul _
  · apply (integrableOn_congr_fun (s := angle) ?_ measurableSet_Ioo).mpr hi
    intro x hx
    change (∫ y in angle, f x ^ 2 * angularKernel (x+y)) = f x ^ 2 / Real.sin x
    rw [integral_const_mul, (angularKernel_plus_integral hx).2, div_eq_mul_inv]

private theorem angle_plus_first_pair {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hif : IntegrableOn (fun u => f u ^ 2 / Real.sin u) angle)
    (hig : IntegrableOn (fun u => g u ^ 2 / Real.sin u) angle) :
    IntegrableOn (fun z : ℝ × ℝ => (f z.1 * g z.1) * angularKernel (z.1+z.2))
        (angle ×ˢ angle) vol2 ∧
      (∫ z in angle ×ˢ angle, (f z.1 * g z.1) * angularKernel (z.1+z.2) ∂vol2) =
          ∫ u in angle, f u * g u / Real.sin u := by
  let k := fun z : ℝ × ℝ => (f z.1 * g z.1) * angularKernel (z.1+z.2)
  have hk : IntegrableOn k (angle ×ˢ angle) vol2 := by
    refine ((angle_plus_first_integrable hf hif).add
      (angle_plus_first_integrable hg hig)).mono' (by unfold k angularKernel; fun_prop) ?_
    filter_upwards with z
    have H : |f z.1 * g z.1| ≤ f z.1^2 + g z.1^2 := by
      rw [abs_mul]
      nlinarith only [sq_nonneg (|f z.1|-|g z.1|), sq_abs (f z.1), sq_abs (g z.1),
        mul_nonneg (abs_nonneg (f z.1)) (abs_nonneg (g z.1))]
    have hpos : 0 ≤ angularKernel (z.1+z.2) := by unfold angularKernel; positivity
    simpa only [k, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos, add_mul, Pi.add_apply] using
      mul_le_mul_of_nonneg_right H hpos
  refine ⟨hk, (setIntegral_prod k hk).trans ?_⟩
  apply setIntegral_congr_fun (s := angle) measurableSet_Ioo
  intro u hu
  change (∫ v in angle, (f u * g u) * angularKernel (u+v)) = f u * g u / Real.sin u
  rw [integral_const_mul, (angularKernel_plus_integral hu).2, div_eq_mul_inv]

private theorem formKernel_of_integrable_parts {f g : ℝ → ℝ}
    (hf : ∀ x ∉ interval, f x = 0)
    (hii : IntegrableOn (formKernel f g) (interval ×ˢ interval) vol2)
    (hic : IntegrableOn (formKernel f g) (interval ×ˢ intervalᶜ) vol2) :
    Integrable (formKernel f g) vol2 := by
  let I := interval
  let J := intervalᶜ
  have hci : IntegrableOn (formKernel f g) (J ×ˢ I) vol2 := by
    simpa only [Function.comp_def, formKernel_swap] using hic.swap
  have hcc : IntegrableOn (formKernel f g) (J ×ˢ J) vol2 := by
    apply (integrableOn_congr_fun (g := fun _ => 0) ?_ (measurableSet_Ioo.compl.prod measurableSet_Ioo.compl)).mpr
    · exact integrable_zero _ _ _
    · intro z hz
      simp [formKernel, hf z.1 hz.1, hf z.2 hz.2]
  have h := (hii.union hic).union (hci.union hcc)
  rwa [← Set.prod_union, ← Set.prod_union, show I ∪ J = univ from union_compl_self _,
    ← Set.union_prod, union_compl_self, univ_prod_univ, integrableOn_univ] at h

private noncomputable def sineMode (n : ℕ) (u : ℝ) : ℝ := Real.sin ((n : ℝ)*u)
private noncomputable def testMode (n : ℕ) : ℝ → ℝ :=
  interval.indicator (fun x => sineMode n (Real.arccos x))

private theorem sine_lip (n : ℕ) (u v : ℝ) :
    |sineMode n u - sineMode n v| ≤ (n : ℝ) * |u-v| := by
  simpa only [sineMode, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using
    Real.abs_sin_sub_sin_le ((n : ℝ)*u) ((n : ℝ)*v)

private theorem abs_sineMode_le {u : ℝ} (hu : u ∈ angle) (n : ℕ) :
    |sineMode n u| ≤ (n : ℝ) * Real.sin u := by
  induction n with
  | zero => simp [sineMode]
  | succ n ih =>
    have hpos := (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2).le
    rw [sineMode, Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc
      _ ≤ |sineMode n u * Real.cos u| + |Real.cos ((n : ℝ)*u) * Real.sin u| := abs_add_le _ _
      _ ≤ (n : ℝ) * Real.sin u + Real.sin u := by
        rw [abs_mul, abs_mul, abs_of_nonneg hpos]
        exact add_le_add
          ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans (by simpa using ih))
          ((mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hpos).trans_eq (one_mul _))
      _ = _ := by ring

private theorem sine_weighted_sq (n : ℕ) :
    IntegrableOn (fun u => sineMode n u ^ 2 / Real.sin u) angle := by
  have hi : IntegrableOn (fun _ : ℝ => (n : ℝ)^2) angle :=
    integrableOn_const (measure_Ioo_lt_top.ne)
  refine hi.mono' ((by unfold sineMode; fun_prop : Measurable (fun u => sineMode n u ^ 2 / Real.sin u)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := angle) measurableSet_Ioo] with u hu
  have hs := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hs.le), div_le_iff₀ hs]
  calc
    sineMode n u ^ 2 ≤ ((n : ℝ) * Real.sin u)^2 := sq_le_sq' (by
      linarith [(abs_le.mp (abs_sineMode_le hu n)).1]) (abs_le.mp (abs_sineMode_le hu n)).2
    _ ≤ (n : ℝ)^2 * Real.sin u := by
      rw [mul_pow]
      gcongr
      nlinarith [Real.sin_le_one u, mul_nonneg hs.le (sub_nonneg.mpr (Real.sin_le_one u))]

private theorem angle_sine_diff_bound (n : ℕ) {u v : ℝ} (hu : u ∈ angle) (hv : v ∈ angle) :
    (sineMode n u - sineMode n v)^2 * angularKernel (u-v) ≤ (n : ℝ)^2 * Real.pi^2 / 4 := by
  by_cases h : u = v
  · subst v
    simp [show 0 ≤ (n : ℝ)^2 * Real.pi^2 / 4 by positivity]
  have hp := Real.pi_pos
  have hab : |u-v|/2 ≤ Real.pi / 2 := by
    have H := abs_le.mpr ⟨show -Real.pi ≤ u-v by linarith [hu.1, hv.2],
      show u-v ≤ Real.pi by linarith [hu.2, hv.1]⟩
    linarith
  have hsin := Real.mul_le_sin (x := |u-v|/2) (by positivity) hab
  have hh : |(u-v)/2| = |u-v|/2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := Real.abs_sin_eq_sin_abs_of_abs_le_pi (x := (u-v)/2)
    (by rw [hh]; linarith)
  rw [hh] at he
  rw [show 2 / Real.pi * (|u-v|/2) = |u-v|/Real.pi by ring, ← he] at hsin
  have hlt : 0 < |u-v|/Real.pi := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) hp
  have hs : 0 < 4*Real.sin ((u-v)/2)^2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero (abs_pos.mp (hlt.trans_le hsin)))
  unfold angularKernel
  rw [← div_eq_mul_inv, div_le_iff₀ hs]
  have H := calc
    |sineMode n u - sineMode n v| ≤ (n : ℝ) * |u-v| := sine_lip n u v
    _ = (n : ℝ) * Real.pi * (|u-v|/Real.pi) := by field_simp
    _ ≤ (n : ℝ) * Real.pi * |Real.sin ((u-v)/2)| :=
      mul_le_mul_of_nonneg_left hsin (by positivity)
  have H' := pow_le_pow_left₀ (abs_nonneg _) H 2
  rw [sq_abs, mul_pow, mul_pow, sq_abs] at H'
  linarith

private theorem testMode_chart (n : ℕ) {u : ℝ} (hu : u ∈ angle) :
    testMode n (Real.cos u) = sineMode n u := by
  rw [testMode, indicator_of_mem (cos_mem u hu), Real.arccos_cos hu.1.le hu.2.le]

private theorem testMode_form (n : ℕ) : IsFormDomain (testMode n) := by
  let f := testMode n
  have hm : Measurable f := by
    unfold f testMode sineMode
    exact (by fun_prop : Measurable (fun x : ℝ => Real.sin ((n : ℝ)*Real.arccos x))).indicator measurableSet_Ioo
  have hz : ∀ x ∉ interval, f x = 0 := fun x hx => indicator_of_notMem hx _
  refine ⟨?_, Eventually.of_forall hz, ?_⟩
  · refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
    have hi : IntegrableOn (fun x => sineMode n (Real.arccos x)^2) interval := by
      refine (integrableOn_const (C := (1:ℝ)) measure_Ioo_lt_top.ne).mono' (by unfold sineMode; fun_prop) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have H := sq_le_sq.mpr (show |sineMode n (Real.arccos x)| ≤ |(1 : ℝ)| by
        simpa [sineMode] using Real.abs_sin_le_one ((n : ℝ)*Real.arccos x))
      simpa only [one_pow] using H
    have he (x : ℝ) : f x ^ 2 = interval.indicator (fun y => sineMode n (Real.arccos y)^2) x := by
      by_cases hx : x ∈ interval <;> simp [f, testMode, hx]
    have hs : MeasurableSet interval := measurableSet_Ioo
    exact ((integrable_indicator_iff hs).mpr hi).congr (Eventually.of_forall fun x => (he x).symm)
  · have hcc := formKernel_of_integrable_parts hz
      (g := f) (f := f)
    have hic : IntegrableOn (formKernel f f) (interval ×ˢ intervalᶜ) vol2 := by
      apply exterior_square_integrable hm hz
      apply (cos_chart_integrable _).mpr
      refine (integrableOn_congr_fun (s := angle) ?_ measurableSet_Ioo).mpr
        ((sine_weighted_sq n).const_mul 2)
      intro u hu
      change Real.sin u * (f (Real.cos u) * f (Real.cos u) * (2/(1-(Real.cos u)^2))) =
        2 * (sineMode n u ^ 2 / Real.sin u)
      rw [show f (Real.cos u) = sineMode n u from testMode_chart n hu, ← Real.sin_sq]
      field_simp [(Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2).ne']
    have hii : IntegrableOn (formKernel f f) (interval ×ˢ interval) vol2 := by
      apply (cosPair_integrable _).mpr
      have hb : IntegrableOn (fun _ : ℝ × ℝ => (n : ℝ)^2 * Real.pi^2 / 4)
          (angle ×ˢ angle) vol2 := integrableOn_const
        (by simp [Measure.prod_prod, angle, ENNReal.mul_ne_top])
      refine hb.mono' (by unfold formKernel cosPair; fun_prop) ?_
      filter_upwards [ae_restrict_mem (μ := vol2) (measurableSet_Ioo.prod measurableSet_Ioo)]
        with z hz'
      have hn : 0 ≤ (Real.sin z.1 * Real.sin z.2) * formKernel f f (cosPair z) :=
        mul_nonneg (mul_nonneg (Real.sin_pos_of_pos_of_lt_pi hz'.1.1 hz'.1.2).le
          (Real.sin_pos_of_pos_of_lt_pi hz'.2.1 hz'.2.2).le)
          (div_nonneg (mul_self_nonneg _) (sq_nonneg _))
      change ‖(Real.sin z.1 * Real.sin z.2) * formKernel f f (cosPair z)‖ ≤ _
      have H := cosPair_formKernel f f hz'
      dsimp only at H
      rw [Real.norm_of_nonneg hn, H]
      simp only [f, testMode_chart n hz'.1, testMode_chart n hz'.2, ← pow_two]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _
        (by unfold angularKernel; positivity)) (sq_nonneg _)).trans (angle_sine_diff_bound n hz'.1 hz'.2)
    have hi := hcc hii hic
    change Integrable (fun z : ℝ × ℝ => (f z.1-f z.2)^2/(z.1-z.2)^2) vol2
    unfold formKernel at hi
    simpa only [← pow_two] using hi

private theorem angle_plus_pair_integrable {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hif : IntegrableOn (fun u => f u ^ 2 / Real.sin u) angle)
    (hig : IntegrableOn (fun u => g u ^ 2 / Real.sin u) angle)
    (a : ℝ) (ha : |a| ≤ 1) :
    IntegrableOn (fun z : ℝ × ℝ => (f z.1 + a*f z.2) * (g z.1 + a*g z.2) *
        angularKernel (z.1+z.2)) (angle ×ˢ angle) vol2 := by
  let k := fun (f : ℝ → ℝ) (z : ℝ × ℝ) => f z.1 ^ 2 * angularKernel (z.1+z.2)
  have h₁ : IntegrableOn (k f) (angle ×ˢ angle) vol2 := angle_plus_first_integrable hf hif
  have h₂ : IntegrableOn (k g) (angle ×ˢ angle) vol2 := angle_plus_first_integrable hg hig
  have hm : Measurable (fun z : ℝ × ℝ => (f z.1 + a*f z.2) * (g z.1 + a*g z.2) *
        angularKernel (z.1+z.2)) := by unfold angularKernel; fun_prop
  refine ((h₁.add h₁.swap).add (h₂.add h₂.swap)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  have hκ : 0 ≤ angularKernel (z.1+z.2) := by unfold angularKernel; positivity
  have H (b c : ℝ) : (b+a*c)^2 ≤ 2*(b^2+c^2) := by
    have H₁ : a^2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq.mpr (by simpa using ha : |a| ≤ |(1:ℝ)|))
    nlinarith only [sq_nonneg (b-a*c), mul_nonneg (sub_nonneg.mpr H₁) (sq_nonneg c)]
  have Hb (b c : ℝ) : |b*c| ≤ (b^2+c^2)/2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|b|-|c|), sq_abs b, sq_abs c]
  have Hfg := (Hb (f z.1+a*f z.2) (g z.1+a*g z.2)).trans (show _ ≤
    (f z.1^2+f z.2^2)+(g z.1^2+g z.2^2) by linarith only [H (f z.1) (f z.2), H (g z.1) (g z.2)])
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hκ]
  simpa only [k, Pi.add_apply, add_mul, Function.comp_def, Prod.fst_swap, Prod.snd_swap,
    add_comm z.2 z.1] using mul_le_mul_of_nonneg_right Hfg hκ

private noncomputable def angleSame (f g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (f z.1 - f z.2) * (g z.1 - g z.2) * angularKernel (z.1-z.2)

private noncomputable def angleOpposite (f g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (f z.1 + f z.2) * (g z.1 + g z.2) * angularKernel (z.1+z.2)

private theorem transformed_form {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hzf : ∀ x ∉ interval, f x = 0) (hzg : ∀ x ∉ interval, g x = 0)
    (hif : IsFormDomain f) (hig : IsFormDomain g) :
    let F := f ∘ Real.cos
    let G := g ∘ Real.cos
    IntegrableOn (angleSame F G) (angle ×ˢ angle) vol2 ∧
    IntegrableOn (angleOpposite F G) (angle ×ˢ angle) vol2 ∧
    energy f g = ((∫ z in angle ×ˢ angle, angleSame F G z ∂vol2) +
      (∫ z in angle ×ˢ angle, angleOpposite F G z ∂vol2)) / (2 * Real.pi) := by
  dsimp only
  let F := f ∘ Real.cos
  let G := g ∘ Real.cos
  let m := fun z : ℝ × ℝ => (F z.1-F z.2)*(G z.1-G z.2)*angularKernel (z.1+z.2)
  let a := fun z : ℝ × ℝ => (F z.1*G z.1)*angularKernel (z.1+z.2)
  have hF : Measurable F := hf.comp Real.continuous_cos.measurable
  have hG : Measurable G := hg.comp Real.continuous_cos.measurable
  have hFw := angle_weighted_sq hzf hif
  have hGw := angle_weighted_sq hzg hig
  have hcross : IntegrableOn (angleOpposite F G) (angle ×ˢ angle) vol2 := by
    unfold angleOpposite
    simpa only [one_mul] using angle_plus_pair_integrable hF hG hFw hGw 1 (by norm_num)
  have hm : IntegrableOn m (angle ×ˢ angle) vol2 := by
    simpa only [m, neg_one_mul, sub_eq_add_neg] using
      angle_plus_pair_integrable hF hG hFw hGw (-1) (by norm_num)
  have hi := formKernel_of_form hif hig
  have hdiff : IntegrableOn (fun z => angleSame F G z-m z) (angle ×ˢ angle) vol2 := by
    have hcc := (cosPair_integrable (formKernel f g)).mp hi.integrableOn
    refine (integrableOn_congr_fun (fun z hz => ?_) (measurableSet_Ioo.prod measurableSet_Ioo)).mp hcc
    have H := cosPair_formKernel f g hz
    dsimp only at H
    rw [H]
    unfold angleSame m F G
    simp only [Function.comp_apply, mul_sub]
  have hall : IntegrableOn (angleSame F G) (angle ×ˢ angle) vol2 := by
    simpa only [Pi.add_def, sub_add_cancel] using hdiff.add hm
  refine ⟨hall, hcross, ?_⟩
  have hI : (∫ z in interval ×ˢ interval, formKernel f g z ∂vol2) =
      (∫ z in angle ×ˢ angle, angleSame F G z ∂vol2) - ∫ z in angle ×ˢ angle, m z ∂vol2 := by
    change (∫ z in interval ×ˢ interval, formKernel f g z) = _
    rw [cosPair_integral]
    have hcm := setIntegral_congr_fun (μ := vol2)
      (measurableSet_Ioo.prod measurableSet_Ioo) (cosPair_formKernel f g)
    refine hcm.trans ?_
    change (∫ z in angle ×ˢ angle, (F z.1-F z.2)*(G z.1-G z.2) *
      (angularKernel (z.1-z.2)-angularKernel (z.1+z.2)) ∂vol2) = _
    simp only [mul_sub ((F _ - F _) * (G _ - G _))]
    change (∫ z in angle ×ˢ angle, angleSame F G z - m z ∂vol2) = _
    exact integral_sub hall hm
  have hab := angle_plus_first_pair hF hG hFw hGw
  have hswap : (∫ z in angle ×ˢ angle, a z.swap ∂vol2) =
      ∫ z in angle ×ˢ angle, a z ∂vol2 := setIntegral_prod_swap _ _ _
  have hx : (∫ z in interval ×ˢ intervalᶜ, formKernel f g z ∂vol2) =
      2 * ∫ z in angle ×ˢ angle, a z ∂vol2 := by
    rw [(exterior_pair hzf hzg hi.integrableOn).2, cos_chart_integral, hab.2, ← integral_const_mul]
    apply setIntegral_congr_fun (s := angle) measurableSet_Ioo
    intro t ht
    change Real.sin t * (f (Real.cos t) * g (Real.cos t) * (2/(1-(Real.cos t)^2))) =
      2 * (f (Real.cos t) * g (Real.cos t) / Real.sin t)
    rw [← Real.sin_sq]
    field_simp [(Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne']
  have hdecomp : (∫ z in angle ×ˢ angle, angleOpposite F G z ∂vol2) +
      (∫ z in angle ×ˢ angle, m z ∂vol2) = 4 * (∫ z in angle ×ˢ angle, a z ∂vol2) := by
    rw [← integral_add hcross hm]
    have hswapI : IntegrableOn (fun z => a z.swap) (angle ×ˢ angle) vol2 := hab.1.swap
    have he (z : ℝ × ℝ) : angleOpposite F G z + m z = 2 * (a z + a z.swap) := by
      unfold angleOpposite m a
      simp only [Prod.fst_swap, Prod.snd_swap, add_comm z.2 z.1]
      ring
    simp only [he, integral_const_mul]
    rw [integral_add (f := a) (g := fun z => a z.swap) hab.1 hswapI, hswap]
    ring
  change (∫ z, formKernel f g z ∂vol2) / _ = _
  rw [formKernel_partition f g hzf hzg hi, hI, hx]
  congr 1
  linarith only [hdecomp]


private noncomputable def poissonDen (r d : ℝ) : ℝ :=
  (1-r)^2 + (4*r) * Real.sin (d/2)^2

private noncomputable def poissonK (r d : ℝ) : ℝ := (1-r^2) / poissonDen r d

private noncomputable def unitMap (v : ℝ) : ℂ := Complex.exp ((v : ℂ) * I)

private theorem norm_unitMap (v : ℝ) : ‖unitMap v‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I v

private theorem unitMap_pow (v : ℝ) (n : ℕ) :
    unitMap v ^ n = unitMap ((n : ℝ)*v) := by
  simp only [unitMap, ← Complex.exp_nat_mul, ofReal_mul, ofReal_natCast, mul_assoc]

private theorem unitMap_im (v : ℝ) : (unitMap v).im = Real.sin v := by
  simp [unitMap, Complex.exp_mul_I, Complex.sin_ofReal_im, Complex.sin_ofReal_re]

private theorem norm_sub_unitMap (r u v : ℝ) :
    ‖unitMap v - (r : ℂ) * unitMap u‖^2 = poissonDen r (u-v) := by
  have hre : (unitMap v * (starRingEnd ℂ) ((r : ℂ) * unitMap u)).re =
      r * Real.cos (u-v) := by
    simp [unitMap, Complex.exp_mul_I, Complex.mul_re, Complex.mul_im, Real.cos_sub, Complex.sin_ofReal_re, Complex.cos_ofReal_re]
    ring
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, hre, norm_mul, norm_unitMap, norm_unitMap, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold poissonDen
  have h := Real.cos_two_mul_eq_one_sub ((u-v)/2)
  rw [show 2*((u-v)/2) = u-v by ring] at h
  rw [h]
  ring

private theorem poisson_on_circle {r : ℝ} (hr : 0 ≤ r) (u v : ℝ) :
    poissonKernel 0 ((r : ℂ)*unitMap u) (circleMap 0 1 v) = poissonK r (u-v) := by
  have hco : circleMap 0 1 v = unitMap v := by simp [circleMap, unitMap]
  rw [poissonKernel_def, hco, sub_zero, sub_zero, norm_unitMap, norm_mul,
    norm_unitMap, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    norm_sub_unitMap]
  simp [poissonK]

private theorem poisson_complex_mode {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (u : ℝ) (n : ℕ) :
    (2 * Real.pi)⁻¹ • (∫ v in -Real.pi..Real.pi, (poissonK r (u-v)) • (unitMap v ^ n)) =
      (r : ℂ)^n * unitMap ((n : ℝ)*u) := by
  have hdiff : Differentiable ℂ (fun z : ℂ => z^n) := by fun_prop
  have hf : DiffContOnCl ℂ (fun z : ℂ => z^n) (Metric.ball 0 1) :=
    ⟨hdiff.differentiableOn, hdiff.continuous.continuousOn⟩
  have hw : (r : ℂ)*unitMap u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_unitMap, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr]
    exact hr'
  have H := hf.circleAverage_poissonKernel_smul hw
  rw [Real.circleAverage_eq_integral_add (-Real.pi)] at H
  rw [intervalIntegral.integral_comp_add_right
    (fun v => (poissonKernel 0 ((r : ℂ)*unitMap u) • (fun z : ℂ => z^n))
      (circleMap 0 1 v)) (-Real.pi)] at H
  have he (v : ℝ) :
      (poissonKernel 0 ((r : ℂ)*unitMap u) • (fun z : ℂ => z^n)) (circleMap 0 1 v) =
        poissonK r (u-v) • unitMap v ^ n := by
    change poissonKernel 0 ((r : ℂ)*unitMap u) (circleMap 0 1 v) • (circleMap 0 1 v)^n = _
    rw [poisson_on_circle hr, show circleMap 0 1 v = unitMap v by { simp [circleMap, unitMap] }]
  simpa only [zero_add, show 2*Real.pi + (-Real.pi) = Real.pi by ring, he, mul_pow, unitMap_pow] using H

private theorem poissonDen_pos {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (d : ℝ) :
    0 < poissonDen r d := by
  unfold poissonDen
  have h₁ := sq_pos_of_pos (sub_pos.mpr hr')
  have h₂ : 0 ≤ (4*r) * Real.sin (d/2)^2 := by positivity
  linarith

private theorem poisson_continuous {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Continuous (poissonK r) := by
  unfold poissonK
  exact continuous_const.div (by unfold poissonDen; fun_prop) (fun d => (poissonDen_pos hr hr' d).ne')

private theorem poisson_sine_mode {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (u : ℝ) (n : ℕ) :
    (∫ v in -Real.pi..Real.pi, poissonK r (u-v) * Real.sin ((n : ℝ)*v)) =
      (2*Real.pi) * (r^n * Real.sin ((n : ℝ)*u)) := by
  have hc : Continuous (fun v => poissonK r (u-v) • unitMap v ^ n) := by
    refine ((poisson_continuous hr hr').comp (by fun_prop)).smul ?_
    unfold unitMap
    fun_prop
  have hm := congrArg Complex.im (poisson_complex_mode hr hr' u n)
  simp only [Complex.smul_im, Complex.mul_im, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, unitMap_im] at hm
  have H := intervalIntegral.intervalIntegral_im (hc.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
  change (∫ v in -Real.pi..Real.pi, (poissonK r (u-v) • unitMap v ^ n).im) =
    (∫ v in -Real.pi..Real.pi, (poissonK r (u-v) • unitMap v ^ n)).im at H
  rw [← H] at hm
  simp only [Complex.smul_im, unitMap_pow, unitMap_im, smul_eq_mul] at hm
  exact (inv_mul_eq_iff_eq_mul₀ (by positivity : 0 < 2*Real.pi).ne').mp hm

private theorem poisson_const_mode {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (u : ℝ) :
    (∫ v in -Real.pi..Real.pi, poissonK r (u-v)) = 2*Real.pi := by
  have hc : Continuous (fun v => (poissonK r (u-v) : ℂ)) :=
    Complex.continuous_ofReal.comp ((poisson_continuous hr hr').comp (by fun_prop))
  have hm := congrArg Complex.re (poisson_complex_mode hr hr' u 0)
  have he (v : ℝ) : poissonK r (u-v) • (1 : ℂ) = (poissonK r (u-v) : ℂ) := by
    simp [Complex.real_smul]
  simp only [pow_zero, Nat.cast_zero, zero_mul, unitMap, Complex.ofReal_zero,
    Complex.exp_zero, one_mul, he, Complex.smul_re, Complex.one_re] at hm
  have H := intervalIntegral.intervalIntegral_re (hc.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
  change (∫ v in -Real.pi..Real.pi, ((poissonK r (u-v) : ℝ) : ℂ).re) =
    (∫ v in -Real.pi..Real.pi, ((poissonK r (u-v) : ℝ) : ℂ)).re at H
  rw [← H] at hm
  simp only [Complex.ofReal_re, smul_eq_mul] at hm
  simpa only [mul_one] using (inv_mul_eq_iff_eq_mul₀ (by positivity : 0 < 2*Real.pi).ne').mp hm

private theorem split_angle_integral {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ v in -Real.pi..Real.pi, f v) =
      (∫ v in Ioo 0 Real.pi, f v) + (∫ v in Ioo 0 Real.pi, f (-v)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-Real.pi) 0) (hf.intervalIntegrable 0 Real.pi)]
  have he : (∫ v in 0..Real.pi, f (-v)) = ∫ v in -Real.pi..0, f v := by
    simp [intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) f]
  rw [← he, add_comm]
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]

private noncomputable def regularK (r d : ℝ) : ℝ := ((1+r)/2) / poissonDen r d

private theorem regularK_eq {r : ℝ} (hr : r < 1) (d : ℝ) :
    regularK r d = (2 * (1-r))⁻¹ * poissonK r d := by
  unfold regularK poissonK
  field_simp [sub_ne_zero.mpr hr.ne']
  ring

private theorem regularK_continuous {r : ℝ} (hp : 0 ≤ r) (hr : r < 1) :
    Continuous (regularK r) := by
  simp only [show regularK r = fun d => (2 * (1-r))⁻¹ * poissonK r d from funext (regularK_eq hr)]
  exact continuous_const.mul (poisson_continuous hp hr)

private theorem regularK_even (r d : ℝ) : regularK r (-d) = regularK r d := by
  simp [regularK, poissonDen, show -d/2 = -(d/2) by ring, Real.sin_neg]

private theorem regularK_pos {r : ℝ} (hp : 0 ≤ r) (hr : r < 1) (d : ℝ) :
    0 ≤ regularK r d := by
  unfold regularK
  exact div_nonneg (by positivity) (poissonDen_pos hp hr d).le

private theorem regularK_uniform {r : ℝ} (hp : 0 ≤ r) (hr : r < 1) (d : ℝ) :
    regularK r d ≤ ((1-r)^2)⁻¹ := by
  have hd : (1-r)^2 ≤ poissonDen r d := by unfold poissonDen; linarith [show 0 ≤ (4*r)*Real.sin (d/2)^2 by positivity]
  unfold regularK
  calc
    ((1+r)/2) / poissonDen r d ≤ 1 / poissonDen r d :=
      div_le_div_of_nonneg_right (by linarith) (poissonDen_pos hp hr d).le
    _ ≤ ((1-r)^2)⁻¹ := by
      simpa only [one_div] using inv_anti₀ (sq_pos_of_pos (sub_pos.mpr hr)) hd

private theorem regularK_moments {r : ℝ} (hp : 0 ≤ r) (hr : r < 1) (u : ℝ) (n : ℕ) :
    ((∫ v in Ioo 0 Real.pi, regularK r (u-v)) +
      (∫ v in Ioo 0 Real.pi, regularK r (u+v)) = Real.pi/(1-r)) ∧
    ((∫ v in Ioo 0 Real.pi, Real.sin ((n : ℝ)*v) * regularK r (u-v)) -
      (∫ v in Ioo 0 Real.pi, Real.sin ((n : ℝ)*v) * regularK r (u+v)) =
          Real.pi/(1-r) * (r^n * Real.sin ((n : ℝ)*u))) := by
  have Hc := split_angle_integral ((poisson_continuous hp hr).comp
    (by fun_prop : Continuous (fun v : ℝ => u-v)))
  simp only [Function.comp_apply, sub_neg_eq_add] at Hc
  have hcs := poisson_const_mode hp hr u
  have hss := poisson_sine_mode hp hr u n
  have hp0 : 1-r ≠ 0 := sub_ne_zero.mpr hr.ne'
  constructor
  · rw [hcs] at Hc
    simp only [regularK_eq hr, integral_const_mul]
    rw [← mul_add, ← Hc]
    field_simp
  · have hs : (∫ v in Ioo 0 Real.pi, poissonK r (u-v) * Real.sin ((n : ℝ)*v)) -
        (∫ v in Ioo 0 Real.pi, poissonK r (u+v) * Real.sin ((n : ℝ)*v)) =
          (2*Real.pi) * (r^n * Real.sin ((n : ℝ)*u)) := by
      have Hs' := split_angle_integral (((poisson_continuous hp hr).comp
        (by fun_prop : Continuous (fun v : ℝ => u-v))).mul
        (by fun_prop : Continuous (fun v : ℝ => Real.sin ((n : ℝ)*v))))
      simpa only [Pi.mul_apply, Function.comp_apply, sub_neg_eq_add, mul_neg, neg_neg, Real.sin_neg, integral_neg, sub_eq_add_neg] using
        Hs'.symm.trans hss
    simp only [regularK_eq hr, mul_left_comm (Real.sin _), mul_comm (Real.sin _),
      integral_const_mul]
    rw [← mul_sub]
    rw [hs]
    field_simp

private theorem angle_memLp {F : ℝ → ℝ} (hm : Measurable F)
    (hi : IntegrableOn (fun u => F u ^ 2 / Real.sin u) angle) :
    MemLp F 2 (volume.restrict angle) := by
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (hi.mono' (by fun_prop) ?_)
  filter_upwards [ae_restrict_mem (μ := volume) (s := angle) measurableSet_Ioo] with u hu
  have hs := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
  rw [Real.norm_of_nonneg (sq_nonneg _), le_div_iff₀ hs]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.sin_le_one u) (sq_nonneg (F u))

private theorem sineMode_abs (n : ℕ) (u : ℝ) : |sineMode n u| ≤ 1 :=
  Real.abs_sin_le_one _

private noncomputable def regularLeg (r a : ℝ) (F : ℝ → ℝ) (n : ℕ) (z : ℝ × ℝ) :=
  F z.1 * (sineMode n z.1 + a * sineMode n z.2) * regularK r (z.1+a*z.2)

private theorem regularLeg_integrable {r : ℝ} (hp : 0 ≤ r) (hr : r < 1)
    {F : ℝ → ℝ} (hm : Measurable F) (hi : IntegrableOn F angle)
    {a : ℝ} (ha : |a| ≤ 1) (n : ℕ) :
    IntegrableOn (regularLeg r a F n) (angle ×ˢ angle) vol2 := by
  rw [IntegrableOn, ← Measure.prod_restrict]
  have : IsFiniteMeasure (volume.restrict angle) := ⟨by
    simp [Measure.restrict_apply, angle]⟩
  have H := (hi.norm.const_mul (2 * ((1-r)^2)⁻¹)).comp_fst (volume.restrict angle)
  have hc : Continuous (fun z : ℝ × ℝ => regularK r (z.1+a*z.2)) :=
    (regularK_continuous hp hr).comp (by fun_prop)
  have hme : Measurable (regularLeg r a F n) := by
    unfold regularLeg sineMode
    exact ((hm.comp measurable_fst).mul (by fun_prop)).mul hc.measurable
  refine H.mono' hme.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hss : |sineMode n z.1 + a * sineMode n z.2| ≤ 2 := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    linarith only [sineMode_abs n z.1, mul_le_one₀ ha (abs_nonneg _) (sineMode_abs n z.2)]
  change ‖regularLeg r a F n z‖ ≤ (2 * ((1-r)^2)⁻¹) * ‖F z.1‖
  simp only [regularLeg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (regularK_pos hp hr _)]
  rw [mul_comm (2 * ((1-r)^2)⁻¹), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hss (regularK_uniform hp hr _) (regularK_pos hp hr _) (by norm_num)) (abs_nonneg _)

private theorem regularLeg_value {r : ℝ} (hp : 0 ≤ r) (hr : r < 1)
    {F : ℝ → ℝ} (hm : Measurable F) (hi : IntegrableOn F angle) (n : ℕ) :
    (∫ z in angle ×ˢ angle, regularLeg r (-1) F n z ∂vol2) +
      (∫ z in angle ×ˢ angle, regularLeg r 1 F n z ∂vol2) =
      (Real.pi/(1-r) * (1-r^n)) * (∫ u in angle, F u * sineMode n u) := by
  let A := regularLeg r (-1) F n
  let B := regularLeg r 1 F n
  have ha : IntegrableOn A (angle ×ˢ angle) vol2 :=
    regularLeg_integrable hp hr hm hi (by norm_num) n
  have hb : IntegrableOn B (angle ×ˢ angle) vol2 :=
    regularLeg_integrable hp hr hm hi (by norm_num) n
  have hma : Integrable A ((volume.restrict angle).prod (volume.restrict angle)) := by
    rwa [Measure.prod_restrict]
  have hmb : Integrable B ((volume.restrict angle).prod (volume.restrict angle)) := by
    rwa [Measure.prod_restrict]
  rw [setIntegral_prod A ha, setIntegral_prod B hb, ← integral_add hma.integral_prod_left hmb.integral_prod_left,
    ← integral_const_mul]
  apply setIntegral_congr_fun (s := angle) measurableSet_Ioo
  intro u hu
  have Hi {a : ℝ} : IntegrableOn (fun v => regularK r (u+a*v)) angle := by
    have hc := (regularK_continuous hp hr).comp (by fun_prop : Continuous (fun v : ℝ => u+a*v))
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have Hs {a : ℝ} : IntegrableOn (fun v => sineMode n v * regularK r (u+a*v)) angle := by
    have hc := (by unfold sineMode; fun_prop : Continuous (sineMode n)).mul
      ((regularK_continuous hp hr).comp (by fun_prop : Continuous (fun v : ℝ => u+a*v)))
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hh (a : ℝ) :
      (∫ v in angle, regularLeg r a F n (u,v)) =
        F u * (sineMode n u * (∫ v in angle, regularK r (u+a*v)) +
          a * (∫ v in angle, sineMode n v * regularK r (u+a*v))) := by
    have he (v : ℝ) : regularLeg r a F n (u,v) =
        F u * (sineMode n u * regularK r (u+a*v) +
          a * (sineMode n v * regularK r (u+a*v))) := by
      unfold regularLeg
      ring
    simp only [he]
    rw [integral_const_mul,
      integral_add (f := fun v => sineMode n u * regularK r (u+a*v))
        (g := fun v => a * (sineMode n v * regularK r (u+a*v)))
        (Hi.const_mul _) (Hs.const_mul _), integral_const_mul, integral_const_mul]
  change (∫ v in angle, regularLeg r (-1) F n (u,v)) +
    (∫ v in angle, regularLeg r 1 F n (u,v)) = _
  rw [hh, hh]
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, ← mul_add]
  have hreal := regularK_moments hp hr u n
  have h00 : (∫ v in angle, regularK r (u-v)) +
      (∫ v in angle, regularK r (u+v)) = Real.pi/(1-r) := hreal.1
  have h11 : (∫ v in angle, sineMode n v * regularK r (u-v)) -
      (∫ v in angle, sineMode n v * regularK r (u+v)) =
      Real.pi/(1-r) * (r^n * sineMode n u) := hreal.2
  linear_combination (F u * sineMode n u) * h00 - F u * h11

private noncomputable def regularForm (r a : ℝ) (F : ℝ → ℝ) (n : ℕ) (z : ℝ × ℝ) :=
  (F z.1 + a * F z.2) * (sineMode n z.1 + a * sineMode n z.2) * regularK r (z.1+a*z.2)

private theorem regularForm_value {r : ℝ} (hp : 0 ≤ r) (hr : r < 1)
    {F : ℝ → ℝ} (hm : Measurable F) (hi : IntegrableOn F angle) (n : ℕ) :
    (∫ z in angle ×ˢ angle, regularForm r (-1) F n z ∂vol2) +
      (∫ z in angle ×ˢ angle, regularForm r 1 F n z ∂vol2) =
      ((2 * Real.pi) * ((1-r^n)/(1-r))) * (∫ u in angle, F u * sineMode n u) := by
  have he (a : ℝ) (ha : a = -1 ∨ a = 1) (z : ℝ × ℝ) :
      regularForm r a F n z = regularLeg r a F n z + regularLeg r a F n z.swap := by
    rcases ha with rfl | rfl
    · simp only [regularForm, regularLeg, Prod.fst_swap, Prod.snd_swap, neg_one_mul, ← sub_eq_add_neg,
        ← neg_sub z.1 z.2, regularK_even]
      ring
    · simp only [regularForm, regularLeg, Prod.fst_swap, Prod.snd_swap, one_mul, add_comm z.2 z.1]
      ring
  have ha := regularLeg_integrable hp hr hm hi (a := -1) (by norm_num) n
  have hb := regularLeg_integrable hp hr hm hi (a := 1) (by norm_num) n
  have hs (a : ℝ) : (∫ z in angle ×ˢ angle, regularLeg r a F n z.swap ∂vol2) =
      ∫ z in angle ×ˢ angle, regularLeg r a F n z ∂vol2 := setIntegral_prod_swap _ _ _
  simp only [he (-1) (Or.inl rfl), he 1 (Or.inr rfl)]
  rw [integral_add (f := regularLeg r (-1) F n) (g := fun z => regularLeg r (-1) F n z.swap) ha ha.swap,
    integral_add (f := regularLeg r 1 F n) (g := fun z => regularLeg r 1 F n z.swap) hb hb.swap, hs, hs]
  linear_combination 2 * regularLeg_value hp hr hm hi n

private theorem reg_limit (d : ℝ) (hd : Real.sin (d/2) ≠ 0) :
    Tendsto (fun r => regularK r d) (𝓝[<] (1 : ℝ)) (𝓝 (angularKernel d)) := by
  have hc : ContinuousAt (fun r => regularK r d) 1 := by
    unfold regularK
    refine ContinuousAt.div (by fun_prop) (by unfold poissonDen; fun_prop) ?_
    simp only [poissonDen, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), mul_one, zero_add]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hd)
  have hv : regularK 1 d = angularKernel d := by simp [regularK, poissonDen, angularKernel, one_div]
  rw [← hv]
  exact hc.continuousWithinAt

private theorem regularK_le {r : ℝ} (hl : (1:ℝ)/2 < r) (hr : r < 1)
    {d : ℝ} (hd : Real.sin (d/2) ≠ 0) : regularK r d ≤ 2 * angularKernel d := by
  have hD : 0 < 4 * Real.sin (d/2)^2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hd)
  have hκ : 0 < poissonDen r d := poissonDen_pos (by linarith) hr d
  unfold regularK angularKernel
  rw [← div_eq_mul_inv, div_le_div_iff₀ hκ hD]
  have h := mul_nonneg (show 0 ≤ r-1/2 by linarith) (sq_nonneg (Real.sin (d/2)))
  have ht := mul_nonneg (show 0 ≤ 1-r by linarith) (sq_nonneg (Real.sin (d/2)))
  unfold poissonDen
  nlinarith only [h, ht, sq_nonneg (1-r)]

private theorem angle_sin_ne {u v : ℝ} (hu : u ∈ angle) (hv : v ∈ angle) :
    Real.sin ((u+v)/2) ≠ 0 ∧ (u ≠ v → Real.sin ((u-v)/2) ≠ 0) := by
  refine ⟨(Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1, hv.1]) (by linarith [hu.2, hv.2])).ne', ?_⟩
  intro hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hh := Real.sin_pos_of_pos_of_lt_pi (x := (v-u)/2) (by linarith) (by linarith [hu.1,hv.2])
    rw [show (u-v)/2 = -((v-u)/2) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr hh.ne'
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hu.2,hv.1])).ne'

private theorem regularForm_tendsto
    {F : ℝ → ℝ} (hm : Measurable F) (n : ℕ) {a : ℝ} (ha : a = -1 ∨ a = 1)
    (hi : IntegrableOn (fun z : ℝ × ℝ => (F z.1+a*F z.2) *
      (sineMode n z.1+a*sineMode n z.2) * angularKernel (z.1+a*z.2))
      (angle ×ˢ angle) vol2) :
    Tendsto (fun r => ∫ z in angle ×ˢ angle, regularForm r a F n z ∂vol2)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ z in angle ×ˢ angle, (F z.1+a*F z.2) *
      (sineMode n z.1+a*sineMode n z.2) * angularKernel (z.1+a*z.2) ∂vol2)) := by
  let D := fun z : ℝ × ℝ => (F z.1+a*F z.2) * (sineMode n z.1+a*sineMode n z.2)
  let μ := vol2.restrict (angle ×ˢ angle)
  have hh : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Ioo (1/2) 1 := by
    have h₀ : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (1:ℝ)/2 < r :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
    filter_upwards [h₀, self_mem_nhdsWithin (a := (1:ℝ)) (s := Iio 1)]
      with r hr hs using ⟨hr,hs⟩
  have hz : ∀ᵐ z ∂μ, z ∈ angle ×ˢ angle :=
    ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hne (z : ℝ × ℝ) (hz : z ∈ angle ×ˢ angle) :
      D z = 0 ∨ Real.sin ((z.1+a*z.2)/2) ≠ 0 := by
    rcases ha with rfl | rfl
    · by_cases h : z.1 = z.2
      · left
        dsimp only [D]
        rw [h]
        ring
      · right
        simpa only [neg_one_mul, sub_eq_add_neg] using (angle_sin_ne hz.1 hz.2).2 h
    · right
      simpa only [one_mul] using (angle_sin_ne hz.1 hz.2).1
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => 2 * ‖D z * angularKernel (z.1+a*z.2)‖) ?_ ?_ (hi.norm.const_mul 2) ?_
  · filter_upwards [hh] with r hr
    have hc : Continuous (fun z : ℝ × ℝ => regularK r (z.1+a*z.2)) :=
      (regularK_continuous (by linarith [hr.1]) hr.2).comp (by fun_prop)
    have hD : Measurable D := by unfold D sineMode; fun_prop
    exact (hD.mul hc.measurable).aestronglyMeasurable
  · filter_upwards [hh] with r hr
    filter_upwards [hz] with z hzp
    by_cases h : D z = 0
    · change ‖D z * regularK r (z.1+a*z.2)‖ ≤ _
      simp [h]
    · have hκ : 0 ≤ angularKernel (z.1+a*z.2) := by unfold angularKernel; positivity
      have hw := regularK_le hr.1 hr.2 ((hne z hzp).resolve_left h)
      change ‖D z * regularK r (z.1+a*z.2)‖ ≤ _
      simp only [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (regularK_pos (by linarith [hr.1]) hr.2 _), abs_of_nonneg hκ]
      calc
        _ ≤ |D z| * (2 * angularKernel (z.1+a*z.2)) := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
        _ = _ := by ring
  · filter_upwards [hz] with z hzp
    change Tendsto (fun r => D z * regularK r (z.1+a*z.2)) _ (𝓝 (D z * angularKernel _))
    rcases hne z hzp with h | h
    · simp [h]
    · exact tendsto_const_nhds.mul (reg_limit _ h)

private theorem angular_multiplier {F : ℝ → ℝ} (hm : Measurable F) (hi : IntegrableOn F angle)
    (n : ℕ) (hA : IntegrableOn (angleSame F (sineMode n)) (angle ×ˢ angle) vol2)
    (hB : IntegrableOn (angleOpposite F (sineMode n)) (angle ×ˢ angle) vol2) :
    (∫ z in angle ×ˢ angle, angleSame F (sineMode n) z ∂vol2) +
      (∫ z in angle ×ˢ angle, angleOpposite F (sineMode n) z ∂vol2) =
      (2 * Real.pi) * ((n : ℝ) * (∫ u in angle, F u * sineMode n u)) := by
  have ha := regularForm_tendsto hm n (a := -1) (Or.inl rfl)
    (by unfold angleSame at hA; simpa only [neg_one_mul, sub_eq_add_neg] using hA)
  have hb := regularForm_tendsto hm n (a := 1) (Or.inr rfl)
    (by unfold angleOpposite at hB; simpa only [one_mul] using hB)
  have hT := ha.add hb
  have hlim : Tendsto (fun r : ℝ => (∑ i ∈ Finset.range n, r^i : ℝ))
      (𝓝[<] (1 : ℝ)) (𝓝 (n : ℝ)) := by
    have hc : Continuous (fun r : ℝ => ∑ i ∈ Finset.range n, r^i) := by fun_prop
    have H := hc.continuousWithinAt (x := (1:ℝ)) (s := Iio 1)
    change Tendsto _ (𝓝[<] (1:ℝ)) (𝓝 (∑ i ∈ Finset.range n, (1:ℝ)^i)) at H
    simpa only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using H
  have hq : Tendsto (fun r : ℝ => (1-r^n)/(1-r)) (𝓝[<] (1:ℝ)) (𝓝 (n:ℝ)) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := Iio 1)] with r hr
    exact (eq_div_iff (sub_ne_zero.mpr (ne_of_lt hr).symm)).mpr (geom_sum_mul_neg r n)
  refine tendsto_nhds_unique (l := 𝓝[<] (1 : ℝ))
    (f := fun r => (∫ z in angle ×ˢ angle, regularForm r (-1) F n z ∂vol2) +
      (∫ z in angle ×ˢ angle, regularForm r 1 F n z ∂vol2)) ?_ ?_
  · unfold angleSame angleOpposite
    simpa only [neg_one_mul, sub_eq_add_neg, one_mul] using hT
  · have hP := (tendsto_const_nhds (x := 2*Real.pi)).mul
      (hq.mul (tendsto_const_nhds (x := (∫ u in angle, F u * sineMode n u))))
    apply hP.congr'
    have h₀ : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 ≤ r :=
      nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num))
    filter_upwards [h₀, self_mem_nhdsWithin (a := (1:ℝ)) (s := Iio 1)] with r hr hl
    simpa [mul_assoc] using (regularForm_value hr hl hm hi n).symm

private theorem weak_sine_equation {f : ℝ → ℝ} (hf : Measurable f)
    (hz : ∀ x ∉ interval, f x = 0) {l : ℝ} (hw : IsWeakEigenfunction f l) :
    ∀ n : ℕ, (n : ℝ) * (∫ u in angle, f (Real.cos u) * sineMode n u) =
      l * (∫ u in angle, (Real.sin u * f (Real.cos u)) * sineMode n u) := by
  intro n
  let F := f ∘ Real.cos
  let g := testMode n
  let G := g ∘ Real.cos
  have hg : Measurable g := by
    unfold g testMode
    exact (by unfold sineMode; fun_prop : Measurable (fun x => sineMode n (Real.arccos x))).indicator measurableSet_Ioo
  have hzg : ∀ x ∉ interval, g x = 0 := fun x hx => indicator_of_notMem hx _
  have H := transformed_form hf hg hz hzg hw.1 (testMode_form n)
  have H₁ : EqOn (angleSame F G) (angleSame F (sineMode n)) (angle ×ˢ angle) := by
    intro z hz
    unfold angleSame
    rw [show G z.1 = sineMode n z.1 from testMode_chart n hz.1,
      show G z.2 = sineMode n z.2 from testMode_chart n hz.2]
  have H₂ : EqOn (angleOpposite F G) (angleOpposite F (sineMode n)) (angle ×ˢ angle) := by
    intro z hz
    unfold angleOpposite
    rw [show G z.1 = sineMode n z.1 from testMode_chart n hz.1,
      show G z.2 = sineMode n z.2 from testMode_chart n hz.2]
  have hrect : MeasurableSet (angle ×ˢ angle) := measurableSet_Ioo.prod measurableSet_Ioo
  have hF : Measurable F := hf.comp Real.continuous_cos.measurable
  have : IsFiniteMeasure (volume.restrict angle) := ⟨by simp [Measure.restrict_apply, angle]⟩
  have hFi : IntegrableOn F angle :=
    (angle_memLp hF (angle_weighted_sq hz hw.1)).integrable (by norm_num)
  have hm := angular_multiplier hF hFi n
    ((integrableOn_congr_fun H₁ hrect).mp H.1)
    ((integrableOn_congr_fun H₂ hrect).mp H.2.1)
  have hp := H.2.2
  change energy f g = ((∫ z in angle ×ˢ angle, angleSame F G z ∂vol2) +
    (∫ z in angle ×ˢ angle, angleOpposite F G z ∂vol2)) / (2 * Real.pi) at hp
  rw [setIntegral_congr_fun (μ := vol2) hrect H₁, setIntegral_congr_fun (μ := vol2) hrect H₂,
    hm, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero), hw.2 g (testMode_form n),
    cos_chart_integral] at hp
  change (n : ℝ) * (∫ u in angle, F u * sineMode n u) = _
  rw [← hp]
  congr 1
  apply setIntegral_congr_fun (s := angle) measurableSet_Ioo
  intro u hu
  change Real.sin u * (f (Real.cos u) * g (Real.cos u)) =
    (Real.sin u * f (Real.cos u)) * sineMode n u
  rw [show g (Real.cos u) = sineMode n u from testMode_chart n hu, mul_assoc]

private noncomputable def cosineMode (n : ℕ) (u : ℝ) : ℝ := Real.cos ((n : ℝ)*u)
private noncomputable def sinCoeff (F : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ u in angle, F u * sineMode n u
private noncomputable def cosCoeff (F : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ u in angle, F u * cosineMode n u

private theorem angle_int_cos (j : ℤ) :
    (∫ x in angle, Real.cos ((j:ℝ)*x)) = if j = 0 then Real.pi else 0 := by
  by_cases hj : j = 0
  · subst j
    simp [angle, Real.pi_pos.le]
  · have hn : (j:ℝ) ≠ 0 := by exact_mod_cast hj
    have H (x : ℝ) : HasDerivAt (fun x : ℝ => Real.sin ((j:ℝ)*x)/(j:ℝ))
        (Real.cos ((j:ℝ)*x)) x := by
      have h := (((hasDerivAt_id x).const_mul (j:ℝ)).sin.div_const (j:ℝ))
      refine h.congr_deriv ?_
      change Real.cos ((j:ℝ)*x) * ((j:ℝ)*1) / (j:ℝ) = Real.cos ((j:ℝ)*x)
      field_simp
    simp only [angle, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      if_neg hj]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H x)]
    · simp [Real.sin_int_mul_pi]
    · exact (by fun_prop : Continuous (fun x => Real.cos ((j:ℝ)*x))).intervalIntegrable _ _

private theorem mode_orthogonal (s : Bool) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    let f := if s then sineMode else cosineMode
    (∫ u in angle, f n u * f m u) = if n = m then Real.pi / 2 else 0 := by
  let c₁ := fun u : ℝ => Real.cos ((↑((n : ℤ)-(m : ℤ)) : ℝ)*u)
  let c₂ := fun u : ℝ => Real.cos ((↑((n : ℤ)+(m : ℤ)) : ℝ)*u)
  have hc₁ : IntegrableOn c₁ angle := (by unfold c₁; fun_prop : Continuous c₁).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hc₂ : IntegrableOn c₂ angle := (by unfold c₂; fun_prop : Continuous c₂).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h₁ : (∫ u in angle, c₁ u) = if n = m then Real.pi else 0 := by
    unfold c₁
    rw [angle_int_cos]
    simp only [sub_eq_zero, Nat.cast_inj]
  have h₂ : (∫ u in angle, c₂ u) = 0 := by
    unfold c₂
    rw [angle_int_cos, if_neg (by omega)]
  cases s
  · have he (u : ℝ) : cosineMode n u * cosineMode m u = (1/2) * (c₁ u + c₂ u) := by
      simp only [c₁, c₂, cosineMode, Int.cast_add, Int.cast_sub, Int.cast_natCast, add_mul, sub_mul, Real.cos_sub, Real.cos_add]
      ring
    simp only [Bool.false_eq_true, if_false, he, integral_const_mul, integral_add hc₁ hc₂, h₁, h₂]
    split <;> ring
  · have he (u : ℝ) : sineMode n u * sineMode m u = (1/2) * (c₁ u - c₂ u) := by
      simp only [c₁, c₂, sineMode, Int.cast_add, Int.cast_sub, Int.cast_natCast, add_mul, sub_mul, Real.cos_sub, Real.cos_add]
      ring
    simp only [if_true, he, integral_const_mul, integral_sub hc₁ hc₂, h₁, h₂]
    split <;> ring

private noncomputable def extendParity (a : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then a * F (-t) else F t

private theorem mode_memLpToCircle {F : ℝ → ℝ} (hm : Measurable F) (hF : MemLp F 2 (volume.restrict angle)) (a : ℝ) :
    MemLp (fun t => (extendParity a F t : ℂ)) 2 (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
  have hz : Measurable (extendParity a F) := by
    unfold extendParity
    exact (measurable_const.mul (hm.comp measurable_neg)).ite measurableSet_Iio hm
  have hp := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hF
  have hn : IntegrableOn (fun t => F (-t)^2) (Ioo (-Real.pi) 0) := by
    have H : Ioo (-Real.pi) (0:ℝ) = (fun t : ℝ => -t) '' angle := by
      ext t
      constructor
      · intro ht
        exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, neg_neg t⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [H]
    have hd (t : ℝ) : HasDerivWithinAt (fun t : ℝ => -t) (-1) angle t := by
      exact (hasDerivAt_id t).fun_neg.hasDerivWithinAt
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul (s := angle) measurableSet_Ioo
      (fun t _ => hd t) (neg_injective.injOn)]
    change Integrable _ (volume.restrict angle)
    simpa using hp
  have ha : IntegrableOn (fun t => (extendParity a F t)^2) (Ioo (-Real.pi) 0) := by
    refine (integrableOn_congr_fun ?_ measurableSet_Ioo).mp (hn.const_mul (a^2))
    intro t ht
    simp [extendParity, ht.2, mul_pow]
  have hb : IntegrableOn (fun t => (extendParity a F t)^2) angle := by
    refine (integrableOn_congr_fun ?_ measurableSet_Ioo).mp hp
    intro t ht
    simp [extendParity, not_lt.mpr ht.1.le]
  have hc : IntegrableOn (fun t => (extendParity a F t)^2) (Ioc (-Real.pi) Real.pi) := by
    have he : Ioc (-Real.pi) Real.pi = Ioc (-Real.pi) 0 ∪ Ioc 0 Real.pi := by
      rw [Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos]) Real.pi_pos.le]
    rw [he]
    exact ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr ha).union
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hb)
  have hR := (memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mpr hc
  exact Complex.ofRealCLM.comp_memLp' hR

private theorem split_fourier_integral (k : ℝ → ℂ) (h₁ : IntegrableOn k angle)
    (h₂ : IntegrableOn (fun u => k (-u)) angle) :
    (∫ x in -Real.pi..Real.pi, k x) = (∫ x in angle, k x) + ∫ x in angle, k (-x) := by
  have H : Ioo (-Real.pi) (0:ℝ) = (fun t : ℝ => -t) '' angle := by
    ext t
    constructor
    · intro ht
      exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, neg_neg t⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hd (t : ℝ) : HasDerivWithinAt (fun t : ℝ => -t) (-1) angle t := by
    exact (hasDerivAt_id t).fun_neg.hasDerivWithinAt
  have hn : IntegrableOn k (Ioo (-Real.pi) 0) := by
    rw [H, integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := angle) measurableSet_Ioo (fun t _ => hd t) neg_injective.injOn]
    simpa using h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])).mpr hn)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr h₁)]
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le (show -Real.pi ≤ 0 by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo]
  rw [add_comm]
  congr 1
  rw [H, integral_image_eq_integral_abs_deriv_smul (s := angle) measurableSet_Ioo
    (fun t _ => hd t) neg_injective.injOn k]
  simp

private theorem fourier_parity_formula {F : ℝ → ℝ} (hm : Measurable F)
    (hF : IntegrableOn F angle) (s : Bool) (n : ℤ)
    (hle : -Real.pi < Real.pi := by linarith [Real.pi_pos]) :
    fourierCoeffOn hle (fun u => (extendParity (if s then -1 else 1) F u : ℂ)) n =
      if s then
        ((-(∫ u in angle, F u * Real.sin ((n:ℝ)*u)) / Real.pi : ℝ) : ℂ) * I
      else (( (∫ u in angle, F u * Real.cos ((n:ℝ)*u)) / Real.pi : ℝ) : ℂ) := by
  let a : ℝ := if s then -1 else 1
  let k := fun u : ℝ => Complex.exp (-((n:ℂ)*(u:ℂ)*I)) * (extendParity a F u : ℂ)
  have he (u : ℝ) : fourier (-n) (u : AddCircle (Real.pi - (-Real.pi))) =
      Complex.exp (-((n:ℂ)*(u:ℂ)*I)) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  have hk : Measurable k := by
    have hz : Measurable (extendParity a F) := by
      unfold extendParity
      exact (measurable_const.mul (hm.comp measurable_neg)).ite measurableSet_Iio hm
    exact (by fun_prop : Measurable (fun u : ℝ => Complex.exp (-((n:ℂ)*(u:ℂ)*I)))).mul
      (Complex.continuous_ofReal.measurable.comp hz)
  have hnorm (u : ℝ) : ‖Complex.exp (-((n:ℂ)*(u:ℂ)*I))‖ = 1 := by
    rw [show -((n:ℂ)*(u:ℂ)*I) = (((-(n:ℝ)*u : ℝ):ℂ)*I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hab : |a| = 1 := by cases s <;> norm_num [a]
  have h₁ : IntegrableOn k angle := by
    refine hF.norm.mono' hk.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := angle) measurableSet_Ioo] with u hu
    simp [k, hnorm, extendParity, not_lt.mpr hu.1.le]
  have h₂ : IntegrableOn (fun u => k (-u)) angle := by
    refine hF.norm.mono' (hk.comp measurable_neg).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := angle) measurableSet_Ioo] with u hu
    change ‖Complex.exp (-((n:ℂ)*((-u:ℝ):ℂ)*I)) * (extendParity a F (-u):ℂ)‖ ≤ ‖F u‖
    rw [norm_mul, hnorm]
    simp [extendParity, neg_lt_zero.mpr hu.1, hab]
  rw [fourierCoeffOn_eq_integral]
  simp only [he, smul_eq_mul]
  change ((1/(Real.pi - -Real.pi)) : ℝ) • (∫ x in -Real.pi..Real.pi, k x) = _
  rw [split_fourier_integral k h₁ h₂, ← integral_add h₁ h₂]
  have hE (u : ℝ) : Complex.exp (((n:ℂ)*(u:ℂ)*I)) =
      (Real.cos ((n:ℝ)*u) : ℂ) + (Real.sin ((n:ℝ)*u) : ℂ)*I := by
    have ha : ((n:ℂ)*(u:ℂ)*I) = (((n:ℝ)*u : ℝ):ℂ)*I := by push_cast; rfl
    simp [ha, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have he' (u : ℝ) : Complex.exp (-((n:ℂ)*(u:ℂ)*I)) =
      (Real.cos ((n:ℝ)*u) : ℂ) - (Real.sin ((n:ℝ)*u) : ℂ)*I := by
    have H := hE (-u)
    have hpp : ((n:ℂ) * ((-u:ℝ):ℂ) * I) = -((n:ℂ)*(u:ℂ)*I) := by push_cast; ring
    rw [hpp] at H
    simpa only [mul_neg, Real.cos_neg, Real.sin_neg, ofReal_neg, neg_mul, sub_eq_add_neg] using H
  have hx (u : ℝ) (hu : u ∈ angle) : k u + k (-u) =
      if s then (↑(-2 * (F u * Real.sin ((n:ℝ)*u))) : ℂ)*I
      else (↑(2 * (F u * Real.cos ((n:ℝ)*u))) : ℂ) := by
    simp only [k, extendParity, not_lt.mpr hu.1.le, if_false, neg_lt_zero.mpr hu.1, if_true,
      neg_neg, he', mul_neg, Real.cos_neg, Real.sin_neg]
    cases s <;> simp [a] <;> ring
  rw [setIntegral_congr_fun (s := angle) measurableSet_Ioo hx]
  cases s
  · simp only [Bool.false_eq_true, if_false]
    rw [integral_complex_ofReal (μ := volume.restrict angle)
      (f := fun u => 2 * (F u * Real.cos ((n:ℝ)*u))), integral_const_mul,
      Complex.real_smul, ← ofReal_mul]
    congr 1
    field_simp [Real.pi_ne_zero]
    ring
  · simp only [if_true]
    rw [integral_mul_const, integral_complex_ofReal (μ := volume.restrict angle)
      (f := fun u => -2 * (F u * Real.sin ((n:ℝ)*u))), integral_const_mul,
      Complex.real_smul, ← mul_assoc, ← ofReal_mul]
    congr 2
    field_simp [Real.pi_ne_zero]
    ring

private theorem sine_separates {F : ℝ → ℝ} (hm : Measurable F)
    (hF : MemLp F 2 (volume.restrict angle)) (h : ∀ n : ℕ, sinCoeff F n = 0) :
    F =ᵐ[volume.restrict angle] 0 := by
  have : IsFiniteMeasure (volume.restrict angle) := ⟨by simp [Measure.restrict_apply, angle]⟩
  have hi : IntegrableOn F angle := hF.integrable (by norm_num)
  have hle : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  let f := fun u => (extendParity (-1) F u : ℂ)
  have hlp : MemLp f 2 (volume.restrict (Ioc (-Real.pi) Real.pi)) := mode_memLpToCircle hm hF _
  have hcoeff (n : ℤ) : fourierCoeffOn hle f n = 0 := by
    have he := fourier_parity_formula hm hi true n hle
    simp only [if_true] at he
    change fourierCoeffOn hle f n = _ at he
    rw [he]
    have hsin : (∫ u in angle, F u * Real.sin ((n:ℝ)*u)) = 0 := by
      cases n with
      | ofNat n => exact h n
      | negSucc n =>
        have hh := h (n+1)
        unfold sinCoeff sineMode at hh
        have hcast : ((Int.negSucc n : ℤ):ℝ) = -(((n+1 : ℕ):ℝ)) := by
          push_cast
          ring
        simp only [hcast, neg_mul, Real.sin_neg, mul_neg, integral_neg, hh, neg_zero]
    simp [hsin]
  have hsq := tsum_sq_fourierCoeffOn hle hlp
  simp only [hcoeff, norm_zero, zero_pow (show (2:ℕ) ≠ 0 by decide), tsum_zero] at hsq
  have hpos : 0 < Real.pi - -Real.pi := sub_pos.mpr hle
  have hzero : (∫ x in -Real.pi..Real.pi, ‖f x‖^2) = 0 := by
    have hh := (mul_eq_zero.mp (show (Real.pi - -Real.pi)⁻¹ *
      (∫ x in -Real.pi..Real.pi, ‖f x‖^2) = 0 from hsq.symm)).resolve_left (inv_ne_zero hpos.ne')
    exact hh
  rw [intervalIntegral.integral_of_le hle.le] at hzero
  have hae : (fun x => ‖f x‖^2) =ᵐ[volume.restrict (Ioc (-Real.pi) Real.pi)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hlp.integrable_norm_pow (by decide : (2:ℕ) ≠ 0))).mp hzero
  have ha := ae_mono (Measure.restrict_mono (show angle ⊆ Ioc (-Real.pi) Real.pi from
    fun u hu => ⟨by linarith [Real.pi_pos, hu.1], hu.2.le⟩) le_rfl) hae
  filter_upwards [ha, ae_restrict_mem (μ := volume) (s := angle) measurableSet_Ioo] with u hu hu'
  simpa [f, extendParity, not_lt.mpr hu'.1.le, pow_eq_zero_iff] using hu

private theorem continuous_integrable_angle {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f angle := hf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem coeff_integrable {F : ℝ → ℝ} (hm : Measurable F) (hF : IntegrableOn F angle)
    (s : Bool) (n : ℕ) :
    IntegrableOn (fun u => F u * (if s then sineMode else cosineMode) n u) angle := by
  refine hF.norm.mono' ((hm.mul ?_).aestronglyMeasurable) ?_
  · cases s
    · change Measurable (fun u : ℝ => Real.cos ((n:ℝ)*u))
      fun_prop
    · change Measurable (fun u : ℝ => Real.sin ((n:ℝ)*u))
      fun_prop
  · filter_upwards with u
    rw [norm_mul]
    conv_rhs => rw [← mul_one ‖F u‖]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    cases s
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _

private noncomputable def polyMode (s : Bool) (a : ℕ → ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, a n * (if s then sineMode else cosineMode) (n+1) u

private theorem poly_cont (s : Bool) (a : ℕ → ℝ) (N : ℕ) : Continuous (polyMode s a N) := by
  cases s <;> unfold polyMode sineMode cosineMode <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

private theorem poly_coeff (s : Bool) (a : ℕ → ℝ) (N n : ℕ) :
    (∫ u in angle, polyMode s a N u * (if s then sineMode else cosineMode) (n+1) u) =
      if n < N then Real.pi/2 * a n else 0 := by
  classical
  let f := if s then sineMode else cosineMode
  have hc (j : ℕ) : Continuous (f j) := by cases s <;> unfold f sineMode cosineMode <;> simp only [if_true, Bool.false_eq_true, if_false] <;> fun_prop
  have H (j : ℕ) : (∫ u in angle, a j * (f (j+1) u * f (n+1) u)) =
      if j = n then Real.pi/2 * a n else 0 := by
    rw [integral_const_mul, mode_orthogonal s (Nat.succ_pos j) (Nat.succ_pos n)]
    by_cases h : j = n <;> simp [h, mul_comm]
  simp only [polyMode, Finset.sum_mul, mul_assoc]
  change (∫ u in angle, ∑ j ∈ Finset.range N, a j * (f (j+1) u * f (n+1) u)) = _
  rw [integral_finsetSum]
  · simp only [H, Finset.sum_ite_eq', Finset.mem_range]
  · intro j hj
    exact continuous_integrable_angle (continuous_const.mul ((hc _).mul (hc _)))

private theorem poly_norm_sq (s : Bool) (a : ℕ → ℝ) (N : ℕ) :
    (∫ u in angle, (polyMode s a N u)^2) = Real.pi/2 * ∑ j ∈ Finset.range N, (a j)^2 := by
  let f := if s then sineMode else cosineMode
  have hc (j : ℕ) : Continuous (f j) := by cases s <;> unfold f sineMode cosineMode <;> simp only [if_true, Bool.false_eq_true, if_false] <;> fun_prop
  have he (u : ℝ) : (polyMode s a N u)^2 =
      ∑ j ∈ Finset.range N, a j * (polyMode s a N u * f (j+1) u) := by
    rw [pow_two]
    conv_lhs => rhs; unfold polyMode
    simp only [Finset.mul_sum, f]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp only [he]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change a j * (∫ u in angle, polyMode s a N u *
      (if s then sineMode else cosineMode) (j+1) u) = _
    rw [poly_coeff, if_pos (Finset.mem_range.mp hj)]
    ring
  · intro j hj
    exact continuous_integrable_angle (continuous_const.mul ((poly_cont s a N).mul (hc _)))

private theorem bessel_bound {F : ℝ → ℝ} (hm : Measurable F)
    (hF : MemLp F 2 (volume.restrict angle)) (s : Bool) (N : ℕ) :
    (∑ j ∈ Finset.range N, ((if s then sinCoeff F else cosCoeff F) (j+1))^2) ≤
      Real.pi/2 * (∫ u in angle, F u^2) := by
  let c := if s then sinCoeff F else cosCoeff F
  let f := if s then sineMode else cosineMode
  have : IsFiniteMeasure (volume.restrict angle) := ⟨by simp [Measure.restrict_apply, angle]⟩
  have hFi : IntegrableOn F angle := hF.integrable (by norm_num)
  let Q := polyMode s (fun j => c (j+1)) N
  have hFQ : IntegrableOn (fun u => F u * Q u) angle := by
    unfold Q polyMode
    simp only [Finset.mul_sum, mul_left_comm (F _)]
    refine integrable_finsetSum _ (fun j _ => (coeff_integrable hm hFi s (j+1)).const_mul (c (j+1)))
  have hcoeff (j : ℕ) : (∫ u in angle, F u * f (j+1) u) = c (j+1) := by
    cases s <;> rfl
  have hv : (∫ u in angle, F u * Q u) = ∑ j ∈ Finset.range N, (c (j+1))^2 := by
    unfold Q polyMode
    simp only [Finset.mul_sum, mul_left_comm (F _)]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
      apply Finset.sum_congr rfl
      intro j hj
      change c (j+1) * (∫ u in angle, F u * f (j+1) u) = _
      rw [hcoeff, pow_two]
    · intro j hj
      exact (coeff_integrable hm hFi s _).const_mul _
  have hs := integral_nonneg (μ := volume.restrict angle)
    (f := fun u => (Real.pi/2 * F u - Q u)^2) (fun u => sq_nonneg _)
  have hP := poly_norm_sq s (fun j => c (j+1)) N
  have hF2 := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hF
  have hQ2 : IntegrableOn (fun u => Q u ^ 2) angle :=
    continuous_integrable_angle ((poly_cont s (fun j => c (j+1)) N).pow 2)
  have he (u : ℝ) : (Real.pi/2 * F u - Q u)^2 =
      ((Real.pi/2)^2 * F u^2 - Real.pi * (F u * Q u)) + Q u^2 := by ring
  simp only [he] at hs
  have hL : IntegrableOn (fun u => (Real.pi/2)^2 * F u^2) angle := hF2.const_mul _
  have hR : IntegrableOn (fun u => Real.pi * (F u * Q u)) angle := hFQ.const_mul _
  have hLR : IntegrableOn (fun u => (Real.pi/2)^2 * F u^2 - Real.pi * (F u * Q u)) angle :=
    (hL.sub hR : IntegrableOn _ angle)
  change (∫ u in angle, Q u ^ 2) = _ at hP
  rw [integral_add (f := fun u => ((Real.pi/2)^2 * F u^2 - Real.pi * (F u * Q u)))
      (g := fun u => Q u^2) hLR hQ2,
    integral_sub (f := fun u => (Real.pi/2)^2 * F u^2)
      (g := fun u => Real.pi * (F u * Q u)) hL hR,
    integral_const_mul, integral_const_mul, hv, hP] at hs
  have hh : (Real.pi/2 * (∫ u in angle, F u^2) - ∑ j ∈ Finset.range N, (c (j+1))^2) *
      (Real.pi/2) ≥ 0 := by linarith only [hs]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh (by positivity))

private theorem weighted_abs_summable {a : ℕ → ℝ} {k : ℕ}
    (h : Summable (fun j => ((((j+1 : ℕ):ℝ)^(k+1)) * a j)^2)) :
    Summable fun j => |(((j+1 : ℕ):ℝ)^k) * a j| := by
  have hinv : Summable (fun j : ℕ => ((((j+1:ℕ):ℝ)^2)⁻¹)) := by
    simpa only [one_div] using (summable_nat_add_iff (f := fun j : ℕ => 1 / (j:ℝ)^2) 1).2
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine ((h.add hinv).mul_left (1/2)).of_nonneg_of_le (fun _ => abs_nonneg _) ?_
  intro j
  let u := (((j+1:ℕ):ℝ)^(k+1)) * a j
  let d := (((j+1:ℕ):ℝ))
  have hd : 0 < d := by unfold d; positivity
  have he : |d^k * a j| = |u| * d⁻¹ := by
    change |d^k * a j| = |d^(k+1) * a j| * d⁻¹
    simp only [abs_mul, abs_of_nonneg (pow_nonneg hd.le _), pow_succ, abs_of_pos hd]
    field_simp [hd.ne']
  change _ ≤ (1/2) * (u^2 + (d^2)⁻¹)
  change |d^k * a j| ≤ _
  rw [he, ← inv_pow]
  nlinarith only [sq_nonneg (|u| - d⁻¹), sq_abs u]

private noncomputable def sineSeries (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑' n, a n * sineMode (n+1) u

private theorem series_terms_bound (a : ℕ → ℝ) (j : ℕ) (u : ℝ) :
    ‖a j * sineMode (j+1) u‖ ≤ |a j| := by
  rw [Real.norm_eq_abs, abs_mul]
  conv_rhs => rw [← mul_one |a j|]
  exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)

private theorem series_pointwise {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) (u : ℝ) :
    Tendsto (fun N => polyMode true a N u) atTop (𝓝 (sineSeries a u)) := by
  have H := Summable.of_norm_bounded ha (fun n => series_terms_bound a n u)
  exact H.hasSum.tendsto_sum_nat

private theorem series_continuous {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) :
    Continuous (sineSeries a) :=
  continuous_tsum (fun n => by unfold sineMode; fun_prop) ha (series_terms_bound a)

private theorem poly_abs_le {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) (N : ℕ) (u : ℝ) :
    ‖polyMode true a N u‖ ≤ ∑' n, |a n| := by
  unfold polyMode
  simp only [if_true]
  calc
    _ ≤ ∑ n ∈ Finset.range N, ‖a n * sineMode (n+1) u‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, |a n| := Finset.sum_le_sum (fun n _ => series_terms_bound a n u)
    _ ≤ _ := ha.sum_le_tsum _ (fun n _ => abs_nonneg _)

private theorem series_product_limit {a : ℕ → ℝ} {w : ℝ → ℝ}
    (ha : Summable (fun n => |a n|)) (hw : Measurable w) (hb : ∀ u, ‖w u‖ ≤ 1) :
    Tendsto (fun N => ∫ u in angle, polyMode true a N u * w u) atTop
      (𝓝 (∫ u in angle, sineSeries a u * w u)) := by
  have : IsFiniteMeasure (volume.restrict angle) := ⟨by simp [Measure.restrict_apply, angle]⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ∑' n, |a n|) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun N => ((poly_cont true a N).measurable.mul hw).aestronglyMeasurable
  · exact Eventually.of_forall fun N => Eventually.of_forall fun u => by
      rw [norm_mul, ← mul_one (∑' n, |a n|)]
      exact mul_le_mul (poly_abs_le ha N u) (hb u) (norm_nonneg _) (tsum_nonneg (fun _ => abs_nonneg _))
  · exact Eventually.of_forall fun u => (series_pointwise ha u).mul tendsto_const_nhds

private theorem series_sinCoeff {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) (n : ℕ) :
    sinCoeff (sineSeries a) (n+1) = Real.pi/2 * a n := by
  have h := series_product_limit ha (w := sineMode (n+1)) (by unfold sineMode; fun_prop)
    (fun u => Real.abs_sin_le_one _)
  have hc : Tendsto (fun N => ∫ u in angle, polyMode true a N u * sineMode (n+1) u) atTop
      (𝓝 (Real.pi/2 * a n)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop n] with N hn
    have H := poly_coeff true a N n
    simpa only [if_true, if_pos hn] using H.symm
  exact tendsto_nhds_unique h hc

private theorem continuous_memLp_angle {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict angle) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr (continuous_integrable_angle (hf.pow 2))

private theorem sine_reconstruct {F : ℝ → ℝ} (hm : Measurable F)
    (hF : MemLp F 2 (volume.restrict angle)) {a : ℕ → ℝ}
    (ha : Summable (fun n => |a n|)) (h : ∀ n : ℕ, Real.pi/2 * a n = sinCoeff F (n+1)) :
    sineSeries a =ᵐ[volume.restrict angle] F := by
  have : IsFiniteMeasure (volume.restrict angle) := ⟨by simp [Measure.restrict_apply, angle]⟩
  let G := sineSeries a
  have hG := series_continuous ha
  have hg := continuous_memLp_angle hG
  have hFi : IntegrableOn F angle := hF.integrable (by norm_num)
  have hGi : IntegrableOn G angle := hg.integrable (by norm_num)
  have h0 := sine_separates (hG.measurable.sub hm) (hg.sub hF) (fun n => ?_)
  swap
  · cases n with
    | zero => simp [sinCoeff, sineMode]
    | succ n =>
      change (∫ u in angle, (G u - F u) * sineMode (n+1) u) = _
      simp only [sub_mul]
      have h₁ : IntegrableOn (fun u => G u * sineMode (n+1) u) angle :=
        coeff_integrable hG.measurable hGi true (n+1)
      have h₂ : IntegrableOn (fun u => F u * sineMode (n+1) u) angle :=
        coeff_integrable hm hFi true (n+1)
      rw [integral_sub h₁ h₂]
      change sinCoeff G (n+1) - sinCoeff F (n+1) = 0
      rw [series_sinCoeff ha, h n, sub_self]
  filter_upwards [h0] with u hu
  exact sub_eq_zero.mp hu

private theorem hasDerivAt_sineMode (n : ℕ) (u : ℝ) :
    HasDerivAt (sineMode n) ((n:ℝ)*cosineMode n u) u := by
  have h := ((hasDerivAt_id' u).const_mul (n:ℝ)).sin
  unfold sineMode cosineMode
  simpa only [mul_one, one_mul, mul_comm ((n:ℝ))] using h

private theorem hasDerivAt_cosineMode (n : ℕ) (u : ℝ) :
    HasDerivAt (cosineMode n) (-((n:ℝ)*sineMode n u)) u := by
  have h := ((hasDerivAt_id' u).const_mul (n:ℝ)).cos
  unfold sineMode cosineMode
  simpa only [mul_one, one_mul, mul_neg, neg_mul, mul_comm ((n:ℝ))] using h

private theorem product_integration_parts {W W' W'' : ℝ → ℝ}
    (hW : Continuous W) (hW' : Continuous W') (hW'' : Continuous W'')
    (hD : ∀ u, HasDerivAt W (W' u) u) (hD' : ∀ u, HasDerivAt W' (W'' u) u)
    (h₀ : W 0 = 0) (hπ : W Real.pi = 0) (n : ℕ) :
    ((n:ℝ) * sinCoeff W n = cosCoeff W' n) ∧
      ((n:ℝ)^2 * sinCoeff W n = -sinCoeff W'' n) := by
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 Real.pi :=
    hf.intervalIntegrable _ _
  have hs : Continuous (sineMode n) := by unfold sineMode; fun_prop
  have hc : Continuous (cosineMode n) := by unfold cosineMode; fun_prop
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hW.continuousOn hc.continuousOn (fun u _ => hD u) (fun u _ => hasDerivAt_cosineMode n u)
    (hi hW') (hi (continuous_const.mul hs).neg)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hW'.continuousOn hs.continuousOn (fun u _ => hD' u) (fun u _ => hasDerivAt_sineMode n u)
    (hi hW'') (hi (continuous_const.mul hc))
  have he (u : ℝ) : W u * (-((n:ℝ)*sineMode n u)) = -(n:ℝ) * (W u * sineMode n u) := by ring
  have he' (u : ℝ) : W' u * ((n:ℝ)*cosineMode n u) = (n:ℝ) * (W' u * cosineMode n u) := by ring
  simp only [he, h₀, hπ, zero_mul, sub_self,
    zero_sub, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo] at h1
  simp only [he', show sineMode n 0 = 0 by simp [sineMode],
    show sineMode n Real.pi = 0 from Real.sin_nat_mul_pi n, mul_zero, sub_self, zero_sub,
    intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo] at h2
  rw [integral_const_mul] at h1 h2
  change -(n:ℝ) * sinCoeff W n = -cosCoeff W' n at h1
  change (n:ℝ) * cosCoeff W' n = -sinCoeff W'' n at h2
  have h : (n:ℝ) * sinCoeff W n = cosCoeff W' n := by linarith only [h1]
  exact ⟨h, by rw [pow_two, mul_assoc, h, h2]⟩

private noncomputable abbrev freq (j : ℕ) : ℝ := ((j+1 : ℕ) : ℝ)

private theorem freq_one_le (j : ℕ) : 1 ≤ freq j := by
  exact_mod_cast Nat.succ_pos j

private theorem poly_front_derivatives (a : ℕ → ℝ) (N : ℕ) :
    let P := polyMode true a N
    let P' := polyMode false (fun j => freq j * a j) N
    let P'' := polyMode true (fun j => -(freq j^2 * a j)) N
    (∀ u, HasDerivAt P (P' u) u) ∧ (∀ u, HasDerivAt P' (P'' u) u) := by
  constructor
  · intro u
    unfold polyMode
    simp only [Bool.false_eq_true, if_false, if_true]
    apply HasDerivAt.fun_sum
    intro j hj
    refine ((hasDerivAt_sineMode (j+1) u).const_mul (a j)).congr_deriv ?_
    unfold freq
    ring
  · intro u
    unfold polyMode
    simp only [Bool.false_eq_true, if_false, if_true]
    apply HasDerivAt.fun_sum
    intro j hj
    refine ((hasDerivAt_cosineMode (j+1) u).const_mul (freq j*a j)).congr_deriv ?_
    unfold freq
    ring

private theorem poly_sq_le {a : ℕ → ℝ} {k d : ℕ} (hdk : d ≤ k)
    (ha : Summable (fun j => (freq j^k * a j)^2)) (s : Bool) (N : ℕ) :
    let C := (Real.pi/2) * ∑' j, (freq j^k * a j)^2
    (∫ u in angle, (polyMode s (fun j => freq j^d * a j) N u)^2) ≤ C := by
  dsimp only
  rw [poly_norm_sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.sum_le_sum (g := fun j => (freq j^k * a j)^2) ?_).trans
    (ha.sum_le_tsum _ (fun j _ => sq_nonneg _))
  intro j hj
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (freq_one_le j) hdk) _) (sq_nonneg _)

private theorem sin_factor_sq (u b : ℝ) : (Real.sin u * b)^2 ≤ b^2 := by
  rw [mul_pow]
  conv_rhs => rw [← one_mul (b^2)]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_pow] using
    (sq_le_sq.mpr (by simpa using Real.abs_sin_le_one u : |Real.sin u| ≤ |(1 : ℝ)|))) (sq_nonneg _)

private theorem cos_factor_sq (u b : ℝ) : (Real.cos u * b)^2 ≤ b^2 := by
  rw [mul_pow]
  conv_rhs => rw [← one_mul (b^2)]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_pow] using
    (sq_le_sq.mpr (by simpa using Real.abs_cos_le_one u : |Real.cos u| ≤ |(1 : ℝ)|))) (sq_nonneg _)

private theorem product_partial_bounds {a : ℕ → ℝ} (N k : ℕ) (hk : k = 1 ∨ k = 2)
    (ha : Summable (fun j => (freq j^k * a j)^2)) :
    let C := (Real.pi/2) * ∑' j, (freq j^k * a j)^2
    let W := fun u => Real.sin u * polyMode true a N u
    ∀ M, (∑ j ∈ Finset.range M, (freq j^k * sinCoeff W (j+1))^2) ≤ Real.pi/2 * (18*C) := by
  intro C W M
  let P := polyMode true a N
  let P' := polyMode false (fun j => freq j * a j) N
  let P'' := polyMode true (fun j => -(freq j^2*a j)) N
  let W' := fun u => Real.cos u * P u + Real.sin u * P' u
  let W'' := fun u => -Real.sin u * P u + 2 * Real.cos u * P' u + Real.sin u * P'' u
  have hc : Continuous P := poly_cont _ _ _
  have hc' : Continuous P' := poly_cont _ _ _
  have hc'' : Continuous P'' := poly_cont _ _ _
  have hw : Continuous W := Real.continuous_sin.mul hc
  have hw' : Continuous W' := (Real.continuous_cos.mul hc).add (Real.continuous_sin.mul hc')
  have hw'' : Continuous W'' := by unfold W''; fun_prop
  have hd := poly_front_derivatives a N
  have hD (u : ℝ) : HasDerivAt W (W' u) u := by
    exact (Real.hasDerivAt_sin u).mul (hd.1 u)
  have hD' (u : ℝ) : HasDerivAt W' (W'' u) u := by
    have H := ((Real.hasDerivAt_cos u).mul (hd.1 u)).add
      ((Real.hasDerivAt_sin u).mul (hd.2 u))
    refine H.congr_deriv ?_
    change (-Real.sin u) * P u + Real.cos u * P' u +
      (Real.cos u * P' u + Real.sin u * P'' u) = _
    unfold W''
    ring
  have h₀ : W 0 = 0 := by simp [W]
  have hπ : W Real.pi = 0 := by simp [W]
  have hI := product_integration_parts hw hw' hw'' hD hD' h₀ hπ
  have hC : 0 ≤ C := by
    exact mul_nonneg (by positivity) (tsum_nonneg (fun _ => sq_nonneg _))
  have hP : (∫ u in angle, P u^2) ≤ C := by
    simpa only [P, pow_zero, one_mul] using poly_sq_le (Nat.zero_le k) ha true N
  have hP' : (∫ u in angle, P' u^2) ≤ C := by
    have hk' : 1 ≤ k := hk.elim (fun h => h ▸ le_rfl) (fun h => h ▸ by decide)
    simpa only [P', pow_one] using poly_sq_le hk' ha false N
  have h1 : (∫ u in angle, W' u^2) ≤ 18 * C := by
    have hpt (u : ℝ) : W' u^2 ≤ 2*(P u^2+P' u^2) := by
      unfold W'
      nlinarith only [sq_nonneg (Real.cos u * P u - Real.sin u * P' u),
        cos_factor_sq u (P u), sin_factor_sq u (P' u)]
    have H := integral_mono (continuous_integrable_angle (hw'.pow 2))
      (continuous_integrable_angle (f := fun u => 2 * (P u^2 + P' u^2)) (by fun_prop)) hpt
    change (∫ u in angle, W' u ^ 2) ≤ (∫ u in angle, 2 * (P u^2 + P' u^2)) at H
    rw [integral_const_mul,
      integral_add (f := fun u => P u^2) (g := fun u => P' u^2)
        (continuous_integrable_angle (hc.pow 2)) (continuous_integrable_angle (hc'.pow 2))] at H
    linarith only [H, hP, hP', hC]
  rcases hk with rfl | rfl
  · have hb := bessel_bound hw'.measurable (continuous_memLp_angle hw') false M
    have hq (j : ℕ) : (freq j ^ 1 * sinCoeff W (j+1))^2 =
        (cosCoeff W' (j+1))^2 := by rw [pow_one, (hI (j+1)).1]
    simp only [hq]
    exact hb.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  · have hP'' : (∫ u in angle, P'' u^2) ≤ C := by
      rw [show (∫ u in angle, P'' u^2) = Real.pi/2 *
        ∑ j ∈ Finset.range N, (-(freq j^2 * a j))^2 from poly_norm_sq _ _ _]
      simp only [neg_sq]
      exact mul_le_mul_of_nonneg_left (ha.sum_le_tsum _ (fun j _ => sq_nonneg _)) (by positivity)
    have h2 : (∫ u in angle, W'' u^2) ≤ 18 * C := by
      have hpt (u : ℝ) : W'' u^2 ≤ 6*(P u^2 + P' u^2 + P'' u^2) := by
        -- A factor of 6 comes from weights (1, 2, 1) and the squared norm (1+4+1).
        let a := Real.sin u * P u
        let b := Real.cos u * P' u
        let c := Real.sin u * P'' u
        have hsq : (-a+2*b+c)^2 ≤ 6*(a^2+b^2+c^2) := by
          nlinarith only [sq_nonneg (2*a+b), sq_nonneg (a+c), sq_nonneg (b-2*c)]
        have he : W'' u = -a+2*b+c := by unfold W'' a b c; ring
        rw [he]
        exact hsq.trans (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (sin_factor_sq u (P u)) (cos_factor_sq u (P' u)))
            (sin_factor_sq u (P'' u))) (by norm_num))
      have H := integral_mono (continuous_integrable_angle (hw''.pow 2))
        (continuous_integrable_angle (f := fun u => 6 * (P u^2 + P' u^2 + P'' u^2)) (by fun_prop)) hpt
      change (∫ u in angle, W'' u ^ 2) ≤ (∫ u in angle, 6 * (P u^2 + P' u^2 + P'' u^2)) at H
      have hsum : IntegrableOn (fun u => P u^2 + P' u^2) angle :=
        (continuous_integrable_angle (hc.pow 2)).add (continuous_integrable_angle (hc'.pow 2))
      rw [integral_const_mul,
        integral_add (f := fun u => P u^2+P' u^2) (g := fun u => P'' u^2)
          hsum (continuous_integrable_angle (hc''.pow 2)),
        integral_add (f := fun u => P u^2) (g := fun u => P' u^2)
          (continuous_integrable_angle (hc.pow 2)) (continuous_integrable_angle (hc'.pow 2))] at H
      linarith only [H, hP, hP', hP'']
    have hb := bessel_bound hw''.measurable (continuous_memLp_angle hw'') true M
    have hq (j : ℕ) : (freq j ^ 2 * sinCoeff W (j+1))^2 =
        (sinCoeff W'' (j+1))^2 := by rw [(hI (j+1)).2, neg_sq]
    simp only [hq]
    exact hb.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

private theorem upgrade_sine_product {a : ℕ → ℝ} (hab : Summable fun j => |a j|)
    (k : ℕ) (hk : k = 1 ∨ k = 2) (ha : Summable (fun j => (freq j^k * a j)^2)) :
    Summable (fun j => (freq j^k * sinCoeff (fun u => Real.sin u * sineSeries a u) (j+1))^2) := by
  let C := (Real.pi/2) * ∑' j, (freq j^k * a j)^2
  let W := fun u => Real.sin u * sineSeries a u
  let WN := fun N u => Real.sin u * polyMode true a N u
  have hcoef (j : ℕ) : Tendsto (fun N => sinCoeff (WN N) (j+1)) atTop (𝓝 (sinCoeff W (j+1))) := by
    have H := series_product_limit hab (w := fun u => Real.sin u * sineMode (j+1) u)
      (by unfold sineMode; fun_prop) (fun u => by
        rw [norm_mul]
        exact mul_le_one₀ (Real.abs_sin_le_one u) (norm_nonneg _) (Real.abs_sin_le_one _))
    simpa only [WN, W, sinCoeff, mul_assoc, mul_comm (Real.sin _)] using H
  refine summable_of_sum_range_le (c := Real.pi/2 * (18*C)) (fun _ => sq_nonneg _) (fun M => ?_)
  have ht : Tendsto (fun N => ∑ j ∈ Finset.range M, (freq j^k * sinCoeff (WN N) (j+1))^2)
      atTop (𝓝 (∑ j ∈ Finset.range M, (freq j^k * sinCoeff W (j+1))^2)) :=
    tendsto_finsetSum _ (fun j _ => (tendsto_const_nhds.mul (hcoef j)).pow 2)
  exact le_of_tendsto ht (Eventually.of_forall fun N => product_partial_bounds N k hk ha M)

private theorem series_contDiff_two {a : ℕ → ℝ} (h0 : Summable (fun j => |a j|))
    (h2 : Summable (fun j => |freq j^2 * a j|)) : ContDiff ℝ 2 (sineSeries a) := by
  let G := fun u : ℝ => ∑' j, (freq j*a j) * cosineMode (j+1) u
  let H := fun u : ℝ => ∑' j, (-(freq j^2*a j)) * sineMode (j+1) u
  have h1 : Summable (fun j => |freq j * a j|) := by
    refine h2.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
    have hf := freq_one_le j
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ freq j^2),
      abs_of_nonneg (by positivity : 0 ≤ freq j)]
    have hfreq : 0 ≤ freq j := by positivity
    have hh := mul_nonneg (sub_nonneg.mpr hf) hfreq
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hh]) (abs_nonneg _)
  have bd1 (j : ℕ) (u : ℝ) : ‖(freq j*a j)*cosineMode (j+1) u‖ ≤ |freq j*a j| := by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  have bd2 (j : ℕ) (u : ℝ) : ‖(-(freq j^2*a j))*sineMode (j+1) u‖ ≤ |freq j^2*a j| := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  have hD (u : ℝ) : HasDerivAt (sineSeries a) (G u) u := by
    refine hasDerivAt_tsum h1 (fun j y => ?_) bd1
      (y₀ := 0) (Summable.of_norm_bounded h0 (fun j => series_terms_bound a j 0)) u
    refine ((hasDerivAt_sineMode (j+1) y).const_mul (a j)).congr_deriv ?_
    unfold freq
    ring
  have hD' (u : ℝ) : HasDerivAt G (H u) u := by
    refine hasDerivAt_tsum h2 (fun j y => ?_) bd2
      (y₀ := 0) (Summable.of_norm_bounded h1 (fun j => bd1 j 0)) u
    refine ((hasDerivAt_cosineMode (j+1) y).const_mul (freq j*a j)).congr_deriv ?_
    unfold freq
    ring
  have hH : Continuous H :=
    continuous_tsum (fun j => by unfold sineMode; fun_prop) h2 bd2
  have hd : deriv (sineSeries a) = G := funext (fun u => (hD u).deriv)
  have hd' : deriv G = H := funext (fun u => (hD' u).deriv)
  have hG : ContDiff ℝ 1 G := by
    rw [contDiff_one_iff_deriv, hd']
    exact ⟨fun u => (hD' u).differentiableAt, hH⟩
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num, contDiff_succ_iff_deriv, hd]
  refine ⟨fun u => (hD u).differentiableAt, ?_, hG⟩
  simp

private theorem angular_regular {F : ℝ → ℝ} (hm : Measurable F)
    (hF : MemLp F 2 (volume.restrict angle)) (l : ℝ)
    (he : ∀ n : ℕ, (n : ℝ) * sinCoeff F n =
      l * sinCoeff (fun u => Real.sin u * F u) n) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 2 G ∧ G 0 = 0 ∧ G Real.pi = 0 ∧
      G =ᵐ[volume.restrict angle] F := by
  let a := fun j => (2/Real.pi) * sinCoeff F (j+1)
  let W := fun u => Real.sin u * F u
  have hWm : Measurable W := Real.continuous_sin.measurable.mul hm
  have hWi : MemLp W 2 (volume.restrict angle) := by
    refine hF.of_le hWm.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    unfold W
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one u) (norm_nonneg _)).trans_eq (one_mul _)
  have hweight (k : ℕ) (hs : Summable (fun j => (freq j^k * sinCoeff W (j+1))^2)) :
      Summable (fun j => (freq j^(k+1) * a j)^2) := by
    refine (hs.mul_left ((2/Real.pi*l)^2)).congr ?_
    intro j
    have hh := he (j+1)
    change freq j * sinCoeff F (j+1) = l * sinCoeff W (j+1) at hh
    have h₁ : freq j^(k+1) * a j = (2/Real.pi*l) * (freq j^k * sinCoeff W (j+1)) := by
      unfold a
      rw [pow_succ]
      linear_combination ((2/Real.pi)*freq j^k) * hh
    rw [h₁]
    ring
  have h0 : Summable (fun j => (freq j^0 * sinCoeff W (j+1))^2) := by
    refine summable_of_sum_range_le (c := Real.pi/2*(∫ u in angle, W u^2)) (fun _ => sq_nonneg _) (fun N => ?_)
    simpa only [pow_zero, one_mul, if_true] using bessel_bound hWm hWi true N
  have hA1 : Summable (fun j => (freq j^1 * a j)^2) := hweight 0 h0
  have ha : Summable (fun j => |a j|) := by
    have H := weighted_abs_summable (k := 0) hA1
    simpa only [pow_zero, one_mul] using H
  have hpc (j : ℕ) : Real.pi/2 * a j = sinCoeff F (j+1) := by
    unfold a
    field_simp [Real.pi_ne_zero]
  have hrep := sine_reconstruct hm hF ha hpc
  have hcw (n : ℕ) : sinCoeff (fun u => Real.sin u * sineSeries a u) n = sinCoeff W n := by
    unfold sinCoeff W
    exact integral_congr_ae (hrep.mono (fun u hu => by dsimp only; rw [hu]))
  have hB1 : Summable (fun j => (freq j^1 * sinCoeff W (j+1))^2) := by
    simpa only [hcw] using upgrade_sine_product ha 1 (Or.inl rfl) hA1
  have hA2 : Summable (fun j => (freq j^2 * a j)^2) := hweight 1 hB1
  have hB2 : Summable (fun j => (freq j^2 * sinCoeff W (j+1))^2) := by
    simpa only [hcw] using upgrade_sine_product ha 2 (Or.inr rfl) hA2
  have hA3 : Summable (fun j => (freq j^3 * a j)^2) := hweight 2 hB2
  refine ⟨sineSeries a, series_contDiff_two ha (weighted_abs_summable (k := 2) hA3), ?_, ?_, hrep⟩
  · simp [sineSeries, sineMode]
  · have hh (j : ℕ) : sineMode (j+1) Real.pi = 0 := Real.sin_nat_mul_pi (j+1)
    simp only [sineSeries, hh, mul_zero, tsum_zero]

private theorem ae_cos_transfer {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : (g ∘ Real.cos) =ᵐ[volume.restrict angle] (f ∘ Real.cos))
    (hf₀ : ∀ x ∉ interval, f x = 0) (hg₀ : ∀ x ∉ interval, g x = 0) :
    g =ᵐ[volume] f := by
  let B := fun x => if g x = f x then (0:ℝ) else 1
  have hm : Measurable B := measurable_const.ite (measurableSet_eq_fun hg hf) measurable_const
  have : IsFiniteMeasure (volume.restrict interval) := ⟨by simp [Measure.restrict_apply, interval]⟩
  have hb : IntegrableOn B interval := by
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    unfold B
    split <;> simp
  have hz : (∫ x in interval, B x) = 0 := by
    rw [cos_chart_integral, ← integral_zero (α := ℝ) (G := ℝ) (μ := volume.restrict angle)]
    apply integral_congr_ae
    filter_upwards [hi] with u hu
    change g (Real.cos u) = f (Real.cos u) at hu
    simp [B, hu]
  have hae : B =ᵐ[volume.restrict interval] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => by unfold B; split <;> norm_num) hb).mp hz
  have hin : g =ᵐ[volume.restrict interval] f := by
    filter_upwards [hae] with x hx
    by_contra hn
    simp [B, hn] at hx
  rw [Filter.EventuallyEq, ae_restrict_iff' (show MeasurableSet interval from measurableSet_Ioo)] at hin
  filter_upwards [hin] with x hx
  by_cases h : x ∈ interval
  · exact hx h
  · rw [hg₀ x h, hf₀ x h]

private theorem continuous_weak_mode {f : ℝ → ℝ} (hf : Measurable f)
    (hz : ∀ x ∉ interval, f x = 0) {l : ℝ} (hw : IsWeakEigenfunction f l) :
    ∃ g : ℝ → ℝ, g =ᵐ[volume] f ∧ Continuous g ∧ ContDiffOn ℝ 2 g interval ∧
      (∀ x ∉ interval, g x = 0) ∧ IsWeakEigenfunction g l := by
  let F := f ∘ Real.cos
  have hF : Measurable F := hf.comp Real.continuous_cos.measurable
  have hFlp := angle_memLp hF (angle_weighted_sq hz hw.1)
  have he (n : ℕ) : (n : ℝ) * sinCoeff F n =
      l * sinCoeff (fun u => Real.sin u * F u) n := weak_sine_equation hf hz hw n
  obtain ⟨G, hG, h0, hπ, hae⟩ := angular_regular hF hFlp l he
  let g := G ∘ Real.arccos
  have hgc : Continuous g := hG.continuous.comp Real.continuous_arccos
  have hgd : ContDiffOn ℝ 2 g interval := by
    exact hG.comp_contDiffOn (Real.contDiffOn_arccos.mono (by
      intro x hx
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hx.1.ne', hx.2.ne⟩))
  have hg0 (x : ℝ) (hx : x ∉ interval) : g x = 0 := by
    change ¬ (-1 < x ∧ x < 1) at hx
    change G (Real.arccos x) = 0
    rcases not_and_or.mp hx with hl | hr
    · rwa [Real.arccos_eq_pi.mpr (le_of_not_gt hl)]
    · rwa [Real.arccos_eq_zero.mpr (le_of_not_gt hr)]
  have heq : g =ᵐ[volume] f := by
    refine ae_cos_transfer hf hgc.measurable ?_ hz hg0
    filter_upwards [hae, ae_restrict_mem (μ := volume) (s := angle) measurableSet_Ioo] with u hu hmem
    change G (Real.arccos (Real.cos u)) = F u
    rwa [Real.arccos_cos hmem.1.le hmem.2.le]
  exact ⟨g, heq, hgc, hgd, hg0, (weak_representative heq).mpr hw⟩

end OMA.MO433746Regularity

open OMA.S_mo_433746 in
theorem OMA.solution : OMA.R_mo_433746_R1_H2_R1.H3 := by
  intro h l hw _
  obtain ⟨f, hf, hf₀, hfh, hfw⟩ := OMA.MO433746Regularity.exists_measurable_weak hw
  obtain ⟨g, hgf, hC, hD, hg₀, hgw⟩ := OMA.MO433746Regularity.continuous_weak_mode hf hf₀ hfw
  exact ⟨g, hgf.trans hfh, hC, hD, hg₀, hgw, HalfLaplaceProof.weak_implies_pointwise hC hD hgw⟩
