import OMAStatements.S_mo_190685

namespace OMA.S_mo_190685
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal ENNReal
variable {N d : ℕ} {Ω : TopologicalSpace.Opens (Coords N)}

abbrev ed (i : Fin N) : Coords N := Pi.single i 1

lemma ae_dom : ∀ᵐ x ∂domainMeasure Ω, x ∈ (Ω : Set (Coords N)) :=
  ae_restrict_mem Ω.isOpen.measurableSet

instance domLoc : IsLocallyFiniteMeasure (domainMeasure Ω) := by
  change IsLocallyFiniteMeasure (volume.restrict (Ω : Set (Coords N)))
  infer_instance

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def mol (b : ContDiffBump (0 : Coords N)) (f : Coords N → F) : Coords N → F :=
  convolution (b.normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma dc_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → F) (w : E) : tsupport (fun x => fderiv ℝ f x w) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  have hh : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  apply hx
  change fderiv ℝ f x w = 0
  rw [hh.fderiv_eq]
  simp

lemma dc_compact {f : Coords N → F} (h : HasCompactSupport f) (w : Coords N) :
    HasCompactSupport (fun x => fderiv ℝ f x w) :=
  h.of_isClosed_subset isClosed_closure (dc_support f w)

lemma dc_cont {f : Coords N → F} (h : ContDiff ℝ (↑(⊤ : ENat)) f) (w : Coords N) :
    Continuous (fun x => fderiv ℝ f x w) := (h.continuous_fderiv (by simp)).clm_apply continuous_const

lemma shift_support {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} (x : E) :
    tsupport (fun y => f (x - y)) = (fun y => x - y) ⁻¹' tsupport f := by
  let e := (Homeomorph.neg E).trans (Homeomorph.addLeft x)
  have he : (⇑e) = fun y => x - y := by ext y; simp [e, sub_eq_add_neg]
  simp only [← he]
  exact (e.preimage_closure (Function.support f)).symm

lemma mol_alt (b : ContDiffBump (0 : Coords N)) (f : Coords N → F) (x : Coords N) :
    mol b f x = ∫ y, b.normed volume (x - y) • f y := convolution_lsmul_swap

lemma mol_smooth (b : ContDiffBump (0 : Coords N)) {f : Coords N → F}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ (↑(⊤ : ENat)) (mol b f) :=
  (b.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left _ b.contDiff_normed hf

lemma mol_congr (b : ContDiffBump (0 : Coords N)) {f g : Coords N → F} (h : f =ᵐ[volume] g) :
    mol b f = mol b g := by
  funext x
  rw [mol_alt, mol_alt]
  exact integral_congr_ae (h.mono fun y hy => congrArg (fun z => b.normed volume (x-y) • z) hy)

lemma lp_bound {μ : Measure (Coords N)} (f : Lp F ⊤ μ) : ∃ C : ℝ≥0, ∀ᵐ x ∂μ, ‖f x‖ ≤ (C : ℝ) := by
  have h := Lp.eLpNorm_lt_top f
  rw [eLpNorm_exponent_top] at h
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp h
  exact ⟨C, hC⟩

lemma ext_ae_bound (f : Lp F ⊤ (domainMeasure Ω)) :
    ∃ M : ℝ≥0, ∀ᵐ x ∂volume, ‖(Ω : Set (Coords N)).indicator (⇑f) x‖ ≤ (M : ℝ) := by
  obtain ⟨C, hC⟩ := lp_bound f
  refine ⟨C, ?_⟩
  change ∀ᵐ x ∂volume.restrict (Ω : Set (Coords N)), ‖f x‖ ≤ (C : ℝ) at hC
  rw [ae_restrict_iff' Ω.isOpen.measurableSet] at hC
  filter_upwards [hC] with x hx
  by_cases h : x ∈ (Ω : Set (Coords N))
  · simpa [h] using hx h
  · simp [h]

lemma ext_loc (f : Lp F ⊤ (domainMeasure Ω)) : LocallyIntegrable ((Ω : Set (Coords N)).indicator (⇑f)) volume := by
  obtain ⟨M, hM⟩ := ext_ae_bound f
  exact (memLp_top_of_bound (((Lp.stronglyMeasurable f).indicator Ω.isOpen.measurableSet).aestronglyMeasurable) M hM).locallyIntegrable (by simp)

lemma mol_deriv [CompleteSpace F] (b : ContDiffBump (0 : Coords N)) {f : Coords N → F}
    (hf : LocallyIntegrable f volume) (x w : Coords N) :
    fderiv ℝ (mol b f) x w = ∫ y, fderiv ℝ (b.normed volume) (x-y) w • f y := by
  have hb : ContDiff ℝ 1 (b.normed volume) := b.contDiff_normed
  rw [mol, ((b.hasCompactSupport_normed (μ := volume)).hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) hb hf x).fderiv, convolution_eq_swap]
  let L := ContinuousLinearMap.precompL (Coords N) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
  have hc : HasCompactSupport (fderiv ℝ (b.normed volume)) :=
    HasCompactSupport.fderiv (𝕜 := ℝ) (b.hasCompactSupport_normed (μ := volume))
  have h := (hc.convolutionExists_left L (hb.continuous_fderiv (by norm_num)) hf x).integrable_swap
  exact (ContinuousLinearMap.apply ℝ F w).integral_comp_comm h |>.symm

lemma mol_bound (b : ContDiffBump (0 : Coords N)) {f : Coords N → F} {M : ℝ}
    (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ M) (x : Coords N) : ‖mol b f x‖ ≤ M := by
  rw [mol_alt]
  calc
    _ ≤ ∫ y, ‖b.normed volume (x - y) • f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, b.normed volume (x - y) * M := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) _
      · filter_upwards [hf] with y hy
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (b.nonneg_normed _)]
        exact mul_le_mul_of_nonneg_left hy (b.nonneg_normed _)
      · exact ((b.integrable_normed (μ := volume)).comp_sub_left x).mul_const M
    _ = M := by rw [integral_mul_const, integral_sub_left_eq_self, b.integral_normed, one_mul]

lemma mol_weak [CompleteSpace F] (b : ContDiffBump (0 : Coords N)) {f g : Coords N → F}
    (hf : LocallyIntegrable f volume) (x w : Coords N)
    (h : ∀ (a : Coords N → ℝ), ContDiff ℝ (↑(⊤ : ENat)) a → HasCompactSupport a →
      tsupport a ⊆ Metric.closedBall x b.rOut →
      (∫ y, fderiv ℝ a y w • f y) = -(∫ y, a y • g y)) :
    fderiv ℝ (mol b f) x w = mol b g x := by
  have hb : ContDiff ℝ (↑(⊤ : ENat)) (b.normed volume) := b.contDiff_normed
  let a := fun y => b.normed volume (x-y)
  have ha : ContDiff ℝ (↑(⊤ : ENat)) a := hb.comp (contDiff_const.sub contDiff_id)
  have hsub : tsupport a ⊆ Metric.closedBall x b.rOut := by
    intro y hy
    dsimp [a] at hy
    rw [shift_support, b.tsupport_normed_eq] at hy
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
  have hcs : HasCompactSupport a := (isCompact_closedBall x b.rOut).of_isClosed_subset isClosed_closure hsub
  have he (y : Coords N) : fderiv ℝ a y w = -fderiv ℝ (b.normed volume) (x-y) w := by
    have hd : HasFDerivAt (fun z => x-z) (-(ContinuousLinearMap.id ℝ (Coords N))) y := (hasFDerivAt_id y).const_sub x
    change fderiv ℝ (b.normed volume ∘ fun z => x-z) y w = _
    rw [((hb.differentiable (by simp) _).hasFDerivAt.comp y hd).fderiv]
    simp
  have hh := h a ha hcs hsub
  simp_rw [he, neg_smul, integral_neg, neg_inj] at hh
  rw [mol_deriv b hf, mol_alt]
  exact hh

lemma ext_integral (a : Coords N → ℝ) (f : Coords N → F) :
    (∫ x, a x • (Ω : Set (Coords N)).indicator f x) = ∫ x, a x • f x ∂domainMeasure Ω := by
  change _ = ∫ x in (Ω : Set (Coords N)), a x • f x
  rw [← integral_indicator Ω.isOpen.measurableSet]
  congr 1
  funext x
  by_cases h : x ∈ (Ω : Set (Coords N)) <;> simp [h]

lemma smooth_ibp {a : Coords N → ℝ} {f : Coords N → F}
    (ha : ContDiff ℝ (↑(⊤ : ENat)) a) (hf : ContDiff ℝ (↑(⊤ : ENat)) f)
    (hc : HasCompactSupport f) (w : Coords N) :
    (∫ x, fderiv ℝ a x w • f x) = -(∫ x, a x • fderiv ℝ f x w) := by
  have hi₁ := ((dc_cont ha w).smul hf.continuous).integrable_of_hasCompactSupport (hc.smul_left (f := fun x => fderiv ℝ a x w)) (μ := volume)
  have hi₂ := (ha.continuous.smul (dc_cont hf w)).integrable_of_hasCompactSupport ((dc_compact hc w).smul_left (f := a)) (μ := volume)
  have hi₃ := (ha.continuous.smul hf.continuous).integrable_of_hasCompactSupport (hc.smul_left (f := a)) (μ := volume)
  rw [integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hi₁ hi₂ hi₃ (fun _ _ => ha.differentiable (by simp) _) (fun _ _ => hf.differentiable (by simp) _), neg_neg]

lemma smul_restrict {a : Coords N → ℝ} {f : Coords N → F}
    (h : tsupport f ⊆ (Ω : Set (Coords N))) :
    (∫ x, a x • f x ∂domainMeasure Ω) = ∫ x, a x • f x := by
  rw [← ext_integral]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ (Ω : Set (Coords N))
  · simp [hx]
  · simp [hx, image_eq_zero_of_notMem_tsupport (fun h' => hx (h h'))]

lemma pair_eq {a : Coords N → ℝ} {f g : Coords N → F} (h : f =ᵐ[domainMeasure Ω] g) :
    (∫ x, a x • f x ∂domainMeasure Ω) = ∫ x, a x • g x ∂domainMeasure Ω :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun z => a x • z) hx)
end

noncomputable def wpick (u : W1Inf Ω d) (i : Option (Fin N)) : Lp (Coords d) ⊤ (domainMeasure Ω) :=
  match i with
  | none => u.val.1
  | some j => u.val.2 j

noncomputable def wmap (u : W1Inf Ω d) (i : Option (Fin N)) (a : Lp ℝ 1 (domainMeasure Ω)) : Coords d :=
  ∫ x, a x • wpick u i x ∂domainMeasure Ω

lemma wp_cont (i : Option (Fin N)) {a : Coords N → ℝ} (ha : MemLp a 1 (domainMeasure Ω)) :
    Continuous[weakStarTopology Ω d, inferInstance] (fun u : W1Inf Ω d => ∫ x, a x • wpick u i x ∂domainMeasure Ω) := by
  have h : (fun u : W1Inf Ω d => ∫ x, a x • wpick u i x ∂domainMeasure Ω) =
      fun u : W1Inf Ω d => wmap u i (ha.toLp a) := by
    funext u
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp] with x hx
    rw [hx]
  rw [h]
  letI : TopologicalSpace (W1Inf Ω d) := TopologicalSpace.induced (wmap (Ω := Ω) (d := d)) inferInstance
  change Continuous (fun u : W1Inf Ω d => wmap u i (ha.toLp a))
  have hc : Continuous (wmap (Ω := Ω) (d := d)) := continuous_induced_dom
  exact (continuous_apply (ha.toLp a)).comp ((continuous_apply i).comp hc)

lemma wp_lim {u : W1Inf Ω d} {v : ℕ → W1Inf Ω d}
    (h : ∀ i a, Tendsto (fun n => wmap (v n) i a) atTop (𝓝 (wmap u i a))) :
    @Tendsto _ _ v atTop (@nhds _ (weakStarTopology Ω d) u) := by
  change Tendsto v atTop (@nhds _ (TopologicalSpace.induced wmap inferInstance) u)
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  exact fun i => tendsto_pi_nhds.mpr (h i)

lemma smoothInt {a : Coords N → ℝ} (ha : Continuous a) (hca : HasCompactSupport a) : Integrable a (domainMeasure Ω) := by
  have hi : Integrable a volume := ha.integrable_of_hasCompactSupport hca
  exact hi.integrableOn

lemma smooth_closed {u : W1Inf Ω d} (hu : u ∈ @closure (W1Inf Ω d) (weakStarTopology Ω d) {v | IsSmoothTest v})
    (i : Fin N) {a : Coords N → ℝ} (ha : ContDiff ℝ (↑(⊤ : ENat)) a) (hca : HasCompactSupport a) :
    (∫ x, fderiv ℝ a x (ed i) • u.val.1 x ∂domainMeasure Ω) = -(∫ x, a x • u.val.2 i x ∂domainMeasure Ω) := by
  letI : TopologicalSpace (W1Inf Ω d) := weakStarTopology Ω d
  have h₁ := wp_cont (d := d) none (memLp_one_iff_integrable.mpr (smoothInt (Ω := Ω) (dc_cont ha (ed i)) (dc_compact hca (ed i))))
  have h₂ := wp_cont (d := d) (some i) (memLp_one_iff_integrable.mpr (smoothInt (Ω := Ω) ha.continuous hca))
  have hc : IsClosed {v : W1Inf Ω d | (∫ x, fderiv ℝ a x (ed i) • v.val.1 x ∂domainMeasure Ω) = -(∫ x, a x • v.val.2 i x ∂domainMeasure Ω)} := isClosed_eq h₁ h₂.neg
  apply closure_minimal _ hc hu
  rintro v ⟨φ, hφ, hD⟩
  show (∫ x, fderiv ℝ a x (ed i) • v.val.1 x ∂domainMeasure Ω) = -(∫ x, a x • v.val.2 i x ∂domainMeasure Ω)
  rw [pair_eq hφ, pair_eq (hD i), smul_restrict φ.tsupport_subset, smul_restrict ((dc_support _ _).trans φ.tsupport_subset)]
  exact smooth_ibp ha φ.contDiff φ.hasCompactSupport (ed i)

lemma smooth_of_fn {f : Coords N → Coords d} (hf : ContDiff ℝ (↑(⊤ : ENat)) f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (Ω : Set (Coords N))) :
    ∃ u : W1Inf Ω d, IsSmoothTest u ∧ ((⇑u.val.1) =ᵐ[domainMeasure Ω] f) ∧
      ∀ i : Fin N, (⇑(u.val.2 i)) =ᵐ[domainMeasure Ω] (fun x => fderiv ℝ f x (ed i)) := by
  let h₁ := hf.continuous.memLp_top_of_hasCompactSupport hc (domainMeasure Ω)
  let h₂ (i : Fin N) := (dc_cont hf (ed i)).memLp_top_of_hasCompactSupport (dc_compact hc (ed i)) (domainMeasure Ω)
  let p := (h₁.toLp f, fun i => (h₂ i).toLp (fun x => fderiv ℝ f x (ed i)))
  have hp : ∀ i (φ : TestFunction Ω ℝ ⊤), (∫ x, fderiv ℝ (⇑φ) x (ed i) • p.1 x ∂domainMeasure Ω) =
      -(∫ x, φ x • p.2 i x ∂domainMeasure Ω) := by
    intro i φ
    rw [pair_eq h₁.coeFn_toLp, pair_eq (h₂ i).coeFn_toLp, smul_restrict hs, smul_restrict ((dc_support _ _).trans hs)]
    exact smooth_ibp φ.contDiff hf hc (ed i)
  let u : W1Inf Ω d := ⟨p, hp⟩
  exact ⟨u, ⟨⟨f, hf, hc, hs⟩, h₁.coeFn_toLp, fun i => (h₂ i).coeFn_toLp⟩, h₁.coeFn_toLp, fun i => (h₂ i).coeFn_toLp⟩

noncomputable def eps (n : ℕ) : ℝ := 1 / (n + 1)
lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
lemma eps_le (n : ℕ) : eps n ≤ 1 := by unfold eps; rw [div_le_iff₀ (by positivity)]; simp
lemma eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

noncomputable def bumpAt (r : ℝ) (h : 0 < r) : ContDiffBump (0 : Coords N) :=
  ⟨r / 2, r, by positivity, by linarith⟩

lemma mol_ae {b : ℕ → ContDiffBump (0 : Coords N)}
    (hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0)) (hr : ∀ n, (b n).rOut = 2 * (b n).rIn)
    {f : Coords N → Coords d} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (fun n => mol (b n) f x) atTop (𝓝 (f x)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hb (Eventually.of_forall fun n => (hr n).le) hf

lemma exterior (h : SmoothBoundary Ω) (x : Coords N) (hx : x ∈ frontier (Ω : Set (Coords N))) :
    x ∈ closure (interior (Ω : Set (Coords N))ᶜ) := by
  obtain ⟨e, i, hxs, hxi, _, _, he⟩ := h x hx
  let z : ℝ → Coords N := fun t => e x - t • ed i
  have cz : Continuous z := by fun_prop
  have z0 : z 0 = e x := by simp [z]
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (e x)) := by
    rw [← z0]
    exact cz.continuousAt.continuousWithinAt
  have hzt : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ e.target := hz.eventually (e.open_target.mem_nhds (e.map_source hxs))
  have htx : Tendsto (fun t => e.symm (z t)) (𝓝[>] 0) (𝓝 x) := by
    rw [← e.left_inv hxs]
    exact (e.continuousOn_symm _ (e.map_source hxs)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, hzt⟩)
  apply mem_closure_of_tendsto htx
  filter_upwards [hzt, self_mem_nhdsWithin] with t ht htpos
  have hs : e.symm (z t) ∈ e.source := e.map_target ht
  have hop : IsOpen (e.source ∩ e ⁻¹' ((fun y : Coords N => y i) ⁻¹' Iio 0)) :=
    e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_Iio.preimage (continuous_apply i))
  refine interior_maximal (fun y hy hyΩ => (not_lt_of_gt ((he y hy.1).mp hyΩ)) hy.2) hop ⟨hs, ?_⟩
  change e (e.symm (z t)) i < 0
  rw [e.right_inv ht]
  simpa [z, hxi, ed, Pi.single_apply] using (show 0 < t from htpos)

lemma from_global {u : W1Inf Ω d} (h : SmoothBoundary Ω) {f : Coords N → Coords d} (hf : Continuous f)
    (ha : f =ᵐ[volume] (Ω : Set (Coords N)).indicator (⇑u.val.1)) : HasZeroTrace u := by
  refine ⟨f, hf.continuousOn, ?_, ?_⟩
  · have ha' := ae_restrict_of_ae (s := (Ω : Set (Coords N))) ha
    filter_upwards [ha', ae_dom (Ω := Ω)] with x hx hx'
    simpa [hx'] using hx
  · intro x hx
    apply (closure_minimal _ (isClosed_eq hf continuous_const)) (exterior h x hx)
    have he : f =ᵐ[volume.restrict (interior (Ω : Set (Coords N))ᶜ)] (fun _ => 0) := by
      have ha' := ae_restrict_of_ae (s := (interior (Ω : Set (Coords N))ᶜ)) ha
      filter_upwards [ha', ae_restrict_mem (isOpen_interior.measurableSet : MeasurableSet (interior (Ω : Set (Coords N))ᶜ))] with y hy hy'
      simpa [show y ∉ (Ω : Set (Coords N)) from interior_subset hy'] using hy
    exact Measure.eqOn_open_of_ae_eq he isOpen_interior hf.continuousOn continuousOn_const

lemma derbasis {f : Coords N → Coords d} {x : Coords N} (M : ℝ≥0)
    (h : ∀ i, ‖fderiv ℝ f x (ed i)‖ ≤ M) : ‖fderiv ℝ f x‖ ≤ (N : ℝ) * M := by
  let A := fderiv ℝ f x
  apply A.opNorm_le_bound (by positivity)
  intro w
  have hw : (∑ i : Fin N, w i • ed i) = w := by
    ext j
    simp [ed, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  conv_lhs => rw [← hw, map_sum]
  calc
    _ ≤ ∑ i : Fin N, ‖A (w i • ed i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖w‖ * (M : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [map_smul, norm_smul]
      exact mul_le_mul (norm_le_pi_norm w i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

lemma seq_lip {f : Coords N → Coords d} {v : ℕ → Coords N → Coords d} {K : ℝ≥0}
    (hl : ∀ n, LipschitzWith K (v n)) (ha : ∀ᵐ x ∂volume, Tendsto (fun n => v n x) atTop (𝓝 (f x))) :
    ∃ g, LipschitzWith K g ∧ g =ᵐ[volume] f := by
  let S := {x | Tendsto (fun n => v n x) atTop (𝓝 (f x))}
  have hS : LipschitzOnWith K f S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact le_of_tendsto_of_tendsto' (hx.dist hy) tendsto_const_nhds (fun n => (hl n).dist_le_mul x y)
  obtain ⟨g, hg, h⟩ := hS.extend_pi
  exact ⟨g, hg, ha.mono (fun x hx => (h hx).symm)⟩

lemma trace_of_closed {u : W1Inf Ω d} (hs : SmoothBoundary Ω)
    (hu : u ∈ @closure (W1Inf Ω d) (weakStarTopology Ω d) {v | IsSmoothTest v}) : HasZeroTrace u := by
  classical
  let f := (Ω : Set (Coords N)).indicator (⇑u.val.1)
  let g (i : Fin N) := (Ω : Set (Coords N)).indicator (⇑(u.val.2 i))
  have hf : LocallyIntegrable f volume := ext_loc u.val.1
  have hh (i : Fin N) {a : Coords N → ℝ} (ha : ContDiff ℝ (↑(⊤ : ENat)) a) (hca : HasCompactSupport a) :
      (∫ x, fderiv ℝ a x (ed i) • f x) = -(∫ x, a x • g i x) := by
    simpa only [f, g, ext_integral] using smooth_closed hu i ha hca
  choose M hM using fun i : Fin N => ext_ae_bound (u.val.2 i)
  let K : ℝ≥0 := ∑ i, M i
  let b (n : ℕ) : ContDiffBump (0 : Coords N) := bumpAt (eps n) (eps_pos n)
  have hL (n : ℕ) : LipschitzWith ((N : ℝ≥0) * K) (mol (b n) f) := by
    apply lipschitzWith_of_nnnorm_fderiv_le ((mol_smooth (b n) hf).differentiable (by simp))
    intro x
    change ‖fderiv ℝ (mol (b n) f) x‖ ≤ (N : ℝ) * (K : ℝ)
    apply derbasis
    intro i
    rw [mol_weak (b n) hf x (ed i) (fun a ha hca _ => hh i ha hca)]
    have hMK : M i ≤ K := Finset.single_le_sum (fun j _ => show 0 ≤ M j from zero_le) (Finset.mem_univ i)
    exact (mol_bound (b n) (hM i) x).trans (by exact_mod_cast hMK)
  have hr (n : ℕ) : (b n).rOut = 2 * (b n).rIn := by change eps n = 2 * (eps n / 2); ring
  obtain ⟨v, hv, hv'⟩ := seq_lip hL (mol_ae (b := b) eps_lim hr hf)
  exact from_global hs hv.continuous hv'

noncomputable def cut (t : ℝ) : ℝ := t * (Real.smoothTransition (t - 1) + Real.smoothTransition (-t - 1))

lemma smooth_cut : ContDiff ℝ (↑(⊤ : ENat)) cut := by
  exact contDiff_id.mul ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).add
    (Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const)))

lemma cut_zero {t : ℝ} (h : ‖t‖ < 1) : cut t = 0 := by
  rw [Real.norm_eq_abs, abs_lt] at h
  simp [cut, Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show -t - 1 ≤ 0 by linarith)]

lemma cut_id {t : ℝ} (h : 2 < ‖t‖) : cut t = t := by
  rw [Real.norm_eq_abs] at h
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h
    simp [cut, Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -t - 1 ≤ 0 by linarith)]
  · rw [abs_of_nonpos ht] at h
    simp [cut, Real.smoothTransition.one_of_one_le (show 1 ≤ -t - 1 by linarith),
      Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]

lemma deriv_cut_zero {t : ℝ} (h : ‖t‖ < 1) : deriv cut t = 0 := by
  have hh : cut =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
    exact cut_zero hy
  rw [hh.deriv_eq, deriv_const]

lemma deriv_cut_id {t : ℝ} (h : 2 < ‖t‖) : deriv cut t = 1 := by
  have hh : cut =ᶠ[𝓝 t] id := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
    exact cut_id hy
  rw [hh.deriv_eq, deriv_id]

lemma cut_bounds : ∃ B : ℝ≥0, ∀ t, ‖cut t - t‖ ≤ B ∧ ‖deriv cut t‖ ≤ B := by
  let C := fun t => max ‖cut t - t‖ ‖deriv cut t‖
  have cs : Continuous C := ((smooth_cut.continuous.sub continuous_id).norm).max (smooth_cut.continuous_deriv (by simp)).norm
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn (s := Icc (-2 : ℝ) 2) cs.continuousOn).bddAbove
  refine ⟨⟨max B 1, le_trans zero_le_one (le_max_right _ _)⟩, fun t => ?_⟩
  by_cases ht : 2 < ‖t‖
  · rw [cut_id ht, deriv_cut_id ht, sub_self, norm_zero, norm_one]
    exact ⟨le_trans zero_le_one (le_max_right _ _), le_max_right _ _⟩
  · have hm : t ∈ Icc (-2 : ℝ) 2 := by simpa [Real.norm_eq_abs, abs_le] using le_of_not_gt ht
    have hb : C t ≤ B := hB ⟨t, hm, rfl⟩
    exact ⟨(le_max_left _ _).trans (hb.trans (le_max_left _ _)), (le_max_right _ _).trans (hb.trans (le_max_left _ _))⟩

noncomputable def vcut (ε : ℝ) (f : Coords N → Coords d) : Coords N → Coords d :=
  fun x j => ε * cut (ε⁻¹ * f x j)

lemma vcut_smooth {f : Coords N → Coords d} (h : ContDiff ℝ (↑(⊤ : ENat)) f) (ε : ℝ) :
    ContDiff ℝ (↑(⊤ : ENat)) (vcut ε f) := by
  rw [contDiff_pi]
  intro j
  exact contDiff_const.mul (smooth_cut.comp (contDiff_const.mul ((contDiff_pi.mp h) j)))

lemma norm_inv_mul {ε : ℝ} (hε : 0 < ε) (t : ℝ) : ‖ε⁻¹ * t‖ = ‖t‖ / ε := by
  rw [norm_mul, Real.norm_eq_abs ε⁻¹, abs_of_pos (inv_pos.mpr hε), div_eq_mul_inv, mul_comm]

lemma vcut_zero {f : Coords N → Coords d} {x : Coords N} {ε : ℝ}
    (hε : 0 < ε) (hx : ‖f x‖ < ε) : vcut ε f x = 0 := by
  ext j
  have h := (norm_le_pi_norm (f x) j).trans_lt hx
  have h' : ‖ε⁻¹ * f x j‖ < 1 := by rw [norm_inv_mul hε, div_lt_iff₀ hε, one_mul]; exact h
  simp [vcut, cut_zero h']

lemma vcut_err {f : Coords N → Coords d} {ε : ℝ} (hε : 0 < ε) {B : ℝ≥0}
    (hB : ∀ t, ‖cut t - t‖ ≤ B) (x : Coords N) : ‖vcut ε f x - f x‖ ≤ ε * B := by
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ ε * (B : ℝ) by positivity)).mpr
  intro j
  change ‖ε * cut (ε⁻¹ * f x j) - f x j‖ ≤ ε * (B : ℝ)
  have h : ε * (cut (ε⁻¹ * f x j) - ε⁻¹ * f x j) = ε * cut (ε⁻¹ * f x j) - f x j := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  rw [← h, norm_mul, Real.norm_eq_abs ε, abs_of_pos hε]
  exact mul_le_mul_of_nonneg_left (hB _) hε.le

lemma vcut_deriv {ε : ℝ} (he : 0 < ε) {f : Coords N → Coords d} {x w : Coords N}
    (hf : ContDiff ℝ (↑(⊤ : ENat)) f) (j : Fin d) :
    fderiv ℝ (vcut ε f) x w j = deriv cut (ε⁻¹ * f x j) * fderiv ℝ f x w j := by
  have hd : Differentiable ℝ cut := smooth_cut.differentiable (by simp)
  let E := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j
  have hx : HasFDerivAt (fun y => f y j) (E.comp (fderiv ℝ f x)) x := E.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)
  have h := ((hd (ε⁻¹ * f x j)).hasDerivAt.comp_hasFDerivAt x (hx.const_mul ε⁻¹)).const_mul ε
  have h' := E.hasFDerivAt.comp x (((vcut_smooth hf ε).differentiable (by simp) x).hasFDerivAt)
  have hh : (E.comp (fderiv ℝ (vcut ε f) x)) = _ := h'.unique h
  have hw := congrArg (fun m : Coords N →L[ℝ] ℝ => m w) hh
  simpa [smul_eq_mul, mul_comm, mul_left_comm, ← mul_assoc, he.ne', E] using hw

lemma choose_bumps {f : Coords N → Coords d} (hf : UniformContinuous f) :
    ∃ b : ℕ → ContDiffBump (0 : Coords N),
    (∀ n, (b n).rOut = 2 * (b n).rIn) ∧ Tendsto (fun n => (b n).rOut) atTop (𝓝 0) ∧
    ∀ n x y, dist x y ≤ (b n).rOut → dist (f x) (f y) ≤ eps n / 4 := by
  have hd (n : ℕ) := Metric.uniformContinuous_iff.mp hf (eps n / 4) (by positivity [eps_pos n])
  choose δ hδ hh using hd
  let r := fun n => min (δ n / 2) (eps n)
  have hr (n : ℕ) : 0 < r n := lt_min (by positivity [hδ n]) (eps_pos n)
  refine ⟨fun n => bumpAt (r n) (hr n), fun n => ?_, ?_, ?_⟩
  · change r n = 2 * (r n / 2)
    ring
  · change Tendsto r atTop (𝓝 0)
    exact squeeze_zero (fun n => (hr n).le) (fun n => min_le_right _ _) eps_lim
  · intro n x y hxy
    exact (hh n (hxy.trans_lt ((min_le_left _ _).trans_lt (by linarith [hδ n])))).le

lemma cont_zeroext {v : Coords N → Coords d} (hc : ContinuousOn v (closure (Ω : Set (Coords N))))
    (hv : ∀ x ∈ frontier (Ω : Set (Coords N)), v x = 0) : Continuous ((Ω : Set (Coords N)).indicator v) := by
  classical
  have he : EqOn ((Ω : Set (Coords N)).indicator v) v (closure (Ω : Set (Coords N))) := by
    intro x hx
    by_cases hm : x ∈ (Ω : Set (Coords N))
    · simp [hm]
    · have hh : x ∈ frontier (Ω : Set (Coords N)) := ⟨hx, by simpa only [Ω.isOpen.interior_eq] using hm⟩
      simp [hm, hv x hh]
  have hc₂ : ContinuousOn ((Ω : Set (Coords N)).indicator v) ((Ω : Set (Coords N))ᶜ) := by
    apply continuousOn_const.congr
    intro x hx
    exact indicator_of_notMem hx _
  have hh : closure (Ω : Set (Coords N)) ∪ (Ω : Set (Coords N))ᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x ∈ (Ω : Set (Coords N))
    · exact Or.inl (subset_closure h)
    · exact Or.inr h
  rw [← continuousOn_univ, ← hh]
  exact (hc.congr he).union_of_isClosed hc₂ isClosed_closure Ω.isOpen.isClosed_compl

lemma compact_of_supp {f : Coords N → Coords d} (hb : Bornology.IsBounded (Ω : Set (Coords N)))
    (h : tsupport f ⊆ (Ω : Set (Coords N))) : HasCompactSupport f :=
  hb.isCompact_closure.of_isClosed_subset isClosed_closure (h.trans subset_closure)

lemma cut_supp {f v : Coords N → Coords d} {ε : ℝ} (hε : 0 < ε) (hv : Continuous v)
    (h : ∀ x, ‖v x - f x‖ ≤ ε / 4) (hf : ∀ x ∉ (Ω : Set (Coords N)), f x = 0) :
    tsupport (vcut ε v) ⊆ (Ω : Set (Coords N)) := by
  refine (closure_minimal (t := {x | ε ≤ ‖v x‖}) ?_ (isClosed_le continuous_const hv.norm)).trans ?_
  · intro x hx
    change ε ≤ ‖v x‖
    exact le_of_not_gt (fun hx' => hx (vcut_zero hε hx'))
  · intro x hx
    by_contra hnx
    have hh := h x
    rw [hf x hnx, sub_zero] at hh
    have hh' : ε ≤ ‖v x‖ := hx
    linarith

lemma approx_D_bound {f m : Coords N → Coords d} {b : ContDiffBump (0 : Coords N)}
    {ε : ℝ} (hε : 0 < ε) {B M : ℝ≥0} (i : Fin N) (x : Coords N)
    (hf : ∀ y ∉ (Ω : Set (Coords N)), f y = 0)
    (hu : ∀ y z, dist y z ≤ b.rOut → dist (f y) (f z) ≤ ε / 4)
    (ha : ∀ y, ‖m y - f y‖ ≤ ε / 4)
    (hD : Metric.closedBall x b.rOut ⊆ (Ω : Set (Coords N)) → ‖fderiv ℝ m x (ed i)‖ ≤ M)
    (hDB : ∀ t, ‖deriv cut t‖ ≤ B) (hm : ContDiff ℝ (↑(⊤ : ENat)) m) :
    ‖fderiv ℝ (vcut ε m) x (ed i)‖ ≤ (B : ℝ) * M := by
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ (B : ℝ) * M by positivity)).mpr
  intro j
  rw [vcut_deriv hε hm, norm_mul]
  by_cases hb : Metric.closedBall x b.rOut ⊆ (Ω : Set (Coords N))
  · exact mul_le_mul (hDB _) ((norm_le_pi_norm _ j).trans (hD hb)) (norm_nonneg _) (by positivity)
  · obtain ⟨y, hy, hyo⟩ := not_subset.mp hb
    have hh := hu y x (Metric.mem_closedBall.mp hy)
    rw [hf y hyo, dist_zero_left] at hh
    have hx := norm_le_pi_norm (m x) j
    have hh' : ‖m x‖ ≤ ε / 2 := by
      calc
        _ = ‖(m x - f x) + f x‖ := by rw [sub_add_cancel]
        _ ≤ ‖m x - f x‖ + ‖f x‖ := norm_add_le _ _
        _ ≤ ε / 2 := by linarith [ha x]
    have hz : ‖ε⁻¹ * m x j‖ < 1 := by
      rw [norm_inv_mul hε, div_lt_iff₀ hε, one_mul]
      linarith
    rw [deriv_cut_zero hz, norm_zero, zero_mul]
    positivity

lemma lim_of_err {v : ℕ → Coords N → Coords d} {f : Coords N → Coords d} {C : ℝ}
    (h : ∀ n x, ‖v n x - f x‖ ≤ eps n * C) (x : Coords N) : Tendsto (fun n => v n x) atTop (𝓝 (f x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun n => dist_nonneg) (fun n => by simpa [dist_eq_norm] using h n x)
    (by simpa using eps_lim.mul_const C)

noncomputable def mask (f g : Coords N → Coords d) : Coords N → Coords d := by
  classical
  exact fun x j => if f x j = 0 then 0 else g x j

lemma approx_lim_D {m : ℕ → Coords N → Coords d} {f g : Coords N → Coords d} {i : Fin N}
    (hs : ∀ n, ContDiff ℝ (↑(⊤ : ENat)) (m n)) (hm : ∀ n x, ‖m n x - f x‖ ≤ eps n / 4)
    (h : ∀ᵐ x ∂domainMeasure Ω, Tendsto (fun n => fderiv ℝ (m n) x (ed i)) atTop (𝓝 (g x))) :
    ∀ᵐ x ∂domainMeasure Ω, Tendsto (fun n => fderiv ℝ (vcut (eps n) (m n)) x (ed i)) atTop (𝓝 (mask f g x)) := by
  classical
  filter_upwards [h] with x hx
  apply tendsto_pi_nhds.mpr
  intro j
  have hmx := lim_of_err (C := 1/4) (fun n x => by simpa [div_eq_mul_inv] using hm n x) x
  by_cases hj : f x j = 0
  · simp only [mask, if_pos hj]
    have he (n : ℕ) : fderiv ℝ (vcut (eps n) (m n)) x (ed i) j = 0 := by
      have hz := (norm_le_pi_norm (m n x - f x) j).trans (hm n x)
      change ‖m n x j - f x j‖ ≤ _ at hz
      rw [hj, sub_zero] at hz
      have hd : ‖(eps n)⁻¹ * m n x j‖ < 1 := by
        rw [norm_inv_mul (eps_pos n), div_lt_iff₀ (eps_pos n), one_mul]
        linarith [eps_pos n]
      rw [vcut_deriv (eps_pos n) (hs n), deriv_cut_zero hd, zero_mul]
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · simp only [mask, if_neg hj]
    have hn := (continuous_apply j).continuousAt.tendsto.comp hmx |>.norm
    have he : ∀ᶠ n in atTop, 2 * eps n < ‖m n x j‖ :=
      (tendsto_const_nhds.mul eps_lim).eventually_lt hn (by simpa using (norm_pos_iff.mpr hj))
    apply (tendsto_pi_nhds.mp hx j).congr'
    filter_upwards [he] with n hn'
    have hd : 2 < ‖(eps n)⁻¹ * m n x j‖ := by rwa [norm_inv_mul (eps_pos n), lt_div_iff₀ (eps_pos n)]
    rw [vcut_deriv (eps_pos n) (hs n), deriv_cut_id hd, one_mul]

lemma loc_balls {b : ℕ → ContDiffBump (0 : Coords N)} (hr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0))
    {x : Coords N} (hx : x ∈ (Ω : Set (Coords N))) :
    ∀ᶠ n in atTop, Metric.closedBall x (b n).rOut ⊆ (Ω : Set (Coords N)) := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  filter_upwards [hr (gt_mem_nhds hδ)] with n hn
  intro y hy
  exact hsub ((Metric.mem_closedBall.mp hy).trans_lt hn)

lemma pair_lim {v : ℕ → Coords N → Coords d} {f : Coords N → Coords d}
    {a : Coords N → ℝ} (ha : Integrable a (domainMeasure Ω)) (C : ℝ)
    (hv : ∀ n, Continuous (v n)) (hb : ∀ n x, ‖v n x‖ ≤ C)
    (ht : ∀ᵐ x ∂domainMeasure Ω, Tendsto (fun n => v n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, a x • v n x ∂domainMeasure Ω) atTop (𝓝 (∫ x, a x • f x ∂domainMeasure Ω)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖a x‖ * C)
  · exact fun n => ha.aestronglyMeasurable.smul (hv n).aestronglyMeasurable
  · exact ha.norm.mul_const C
  · intro n
    filter_upwards with x
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb n x) (norm_nonneg _)
  · exact ht.mono fun x hx => tendsto_const_nhds.smul hx

lemma limit_loc {v : ℕ → Coords N → Coords d} {f : Coords N → Coords d} {C : ℝ}
    (hv : ∀ n, Continuous (v n)) (hb : ∀ n x, ‖v n x‖ ≤ C)
    (ht : ∀ᵐ x ∂domainMeasure Ω, Tendsto (fun n => v n x) atTop (𝓝 (f x))) : LocallyIntegrable f (domainMeasure Ω) := by
  have hm : AEStronglyMeasurable f (domainMeasure Ω) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hv n).aestronglyMeasurable) ht
  exact (memLp_top_of_bound hm C (ht.mono fun x hx => le_of_tendsto' hx.norm fun n => hb n x)).locallyIntegrable (by simp)

lemma uniq_on {f g : Coords N → Coords d} (hf : LocallyIntegrable f (domainMeasure Ω))
    (hg : LocallyIntegrable g (domainMeasure Ω))
    (h : ∀ (φ : TestFunction Ω ℝ ⊤), (∫ x, φ x • f x ∂domainMeasure Ω) = ∫ x, φ x • g x ∂domainMeasure Ω) :
    f =ᵐ[domainMeasure Ω] g := by
  have hh := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun x => f x - g x)
    ((hf.sub hg).locallyIntegrableOn (s := (Ω : Set (Coords N))))
  have h0 := hh (fun a ha hca hs => by
    let φ : TestFunction Ω ℝ ⊤ := ⟨a, ha, hca, hs⟩
    have hfa : Integrable (fun x => a x • f x) (domainMeasure Ω) := hf.integrable_smul_left_of_hasCompactSupport ha.continuous hca
    have hga : Integrable (fun x => a x • g x) (domainMeasure Ω) := hg.integrable_smul_left_of_hasCompactSupport ha.continuous hca
    simp_rw [smul_sub]
    rw [integral_sub hfa hga]
    exact sub_eq_zero.mpr (h φ))
  filter_upwards [ae_dom (Ω := Ω), h0] with x hx hz
  exact sub_eq_zero.mp (hz hx)

set_option maxHeartbeats 800000 in
lemma closed_of_trace {u : W1Inf Ω d} (hb : Bornology.IsBounded (Ω : Set (Coords N)))
    (hu : HasZeroTrace u) : u ∈ @closure (W1Inf Ω d) (weakStarTopology Ω d) {v | IsSmoothTest v} := by
  classical
  obtain ⟨v, hv, hva, hv0⟩ := hu
  let f := (Ω : Set (Coords N)).indicator v
  let f₀ := (Ω : Set (Coords N)).indicator (⇑u.val.1)
  let g (i : Fin N) := (Ω : Set (Coords N)).indicator (⇑(u.val.2 i))
  have hc : Continuous f := cont_zeroext hv hv0
  have hf0 (x : Coords N) (hx : x ∉ (Ω : Set (Coords N))) : f x = 0 := indicator_of_notMem hx _
  have hsf : HasCompactSupport f := hb.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono (fun x hx => by
    by_contra hh
    exact hx (hf0 x hh)))
  have hae : f =ᵐ[domainMeasure Ω] (⇑u.val.1) := by
    filter_upwards [hva, ae_dom (Ω := Ω)] with x hx hxs
    simpa [f, hxs] using hx
  have hae₀ : f =ᵐ[volume] f₀ := by
    change ∀ᵐ x ∂volume.restrict (Ω : Set (Coords N)), v x = u.val.1 x at hva
    rw [ae_restrict_iff' Ω.isOpen.measurableSet] at hva
    filter_upwards [hva] with x hx
    by_cases hh : x ∈ (Ω : Set (Coords N))
    · simpa [f, f₀, hh] using hx hh
    · simp [f, f₀, hh]
  obtain ⟨b, hbr, hbl, hbu⟩ := choose_bumps (hsf.uniformContinuous_of_continuous hc)
  obtain ⟨B, hB⟩ := cut_bounds
  obtain ⟨A, hA⟩ := hsf.exists_bound_of_continuous hc
  choose M hM using fun i : Fin N => ext_ae_bound (u.val.2 i)
  let m (n : ℕ) := mol (b n) f
  let w (n : ℕ) := vcut (eps n) (m n)
  have hm (n : ℕ) : ContDiff ℝ (↑(⊤ : ENat)) (m n) := mol_smooth _ hc.locallyIntegrable
  have hw (n : ℕ) : ContDiff ℝ (↑(⊤ : ENat)) (w n) := vcut_smooth (hm n) _
  have he (n : ℕ) (x : Coords N) : ‖m n x - f x‖ ≤ eps n / 4 := by
    change dist (m n x) (f x) ≤ _
    exact ContDiffBump.dist_normed_convolution_le hc.aestronglyMeasurable (fun y hy => hbu n y x (Metric.mem_ball.mp hy).le)
  have hsw (n : ℕ) : tsupport (w n) ⊆ (Ω : Set (Coords N)) := cut_supp (eps_pos n) (hm n).continuous (he n) hf0
  have hwi (n : ℕ) (x : Coords N) (i : Fin N) (hx : Metric.closedBall x (b n).rOut ⊆ (Ω : Set (Coords N))) :
      fderiv ℝ (m n) x (ed i) = mol (b n) (g i) x := by
    change fderiv ℝ (mol (b n) f) x (ed i) = _
    rw [mol_congr (b n) hae₀]
    apply mol_weak (b n) (ext_loc u.val.1) x (ed i)
    intro a ha hca has
    let φ : TestFunction Ω ℝ ⊤ := ⟨a, ha, hca, has.trans hx⟩
    have hp := u.property i φ
    change (∫ y, fderiv ℝ a y (ed i) • u.val.1 y ∂domainMeasure Ω) =
      -(∫ y, a y • u.val.2 i y ∂domainMeasure Ω) at hp
    simpa only [f₀, g, ext_integral] using hp
  have hbw (n : ℕ) (x : Coords N) : ‖w n x - f x‖ ≤ eps n * ((B : ℝ) + 1/4) := by
    calc
      _ = ‖(w n x - m n x) + (m n x - f x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖w n x - m n x‖ + ‖m n x - f x‖ := norm_add_le _ _
      _ ≤ _ := by linarith [he n x, vcut_err (eps_pos n) (fun t => (hB t).1) (f := m n) x]
  have hbw' (n : ℕ) (x : Coords N) : ‖w n x‖ ≤ A + (B : ℝ) + 1/4 := by
    calc
      _ = ‖(w n x - f x) + f x‖ := by rw [sub_add_cancel]
      _ ≤ ‖w n x - f x‖ + ‖f x‖ := norm_add_le _ _
      _ ≤ _ := by nlinarith [hbw n x, hA x, mul_le_mul_of_nonneg_right (eps_le n) (show 0 ≤ (B : ℝ) + 1/4 by positivity)]
  have hbD (i : Fin N) (n : ℕ) (x : Coords N) : ‖fderiv ℝ (w n) x (ed i)‖ ≤ (B : ℝ) * M i :=
    approx_D_bound (b := b n) (eps_pos n) i x hf0 (hbu n) (he n)
      (fun hx => (hwi n x i hx).symm ▸ mol_bound (b n) (hM i) x) (fun t => (hB t).2) (hm n)
  have haD (i : Fin N) : ∀ᵐ x ∂domainMeasure Ω, Tendsto (fun n => fderiv ℝ (m n) x (ed i)) atTop (𝓝 (g i x)) := by
    have h := ae_restrict_of_ae (s := (Ω : Set (Coords N))) (mol_ae hbl hbr (ext_loc (u.val.2 i)))
    filter_upwards [h, ae_dom (Ω := Ω)] with x hx hxo
    apply hx.congr'
    filter_upwards [loc_balls hbl hxo] with n hn
    exact (hwi n x i hn).symm
  have hwD (i : Fin N) : ∀ᵐ x ∂domainMeasure Ω,
      Tendsto (fun n => fderiv ℝ (w n) x (ed i)) atTop (𝓝 (mask f (g i) x)) := approx_lim_D hm he (haD i)
  have hwlim : ∀ᵐ x ∂domainMeasure Ω, Tendsto (fun n => w n x) atTop (𝓝 (f x)) := Eventually.of_forall (lim_of_err hbw)
  choose U hU hUa hUD using fun n => smooth_of_fn (hw n) (compact_of_supp hb (hsw n)) (hsw n)
  have hpair₀ {a : Coords N → ℝ} (ha : Integrable a (domainMeasure Ω)) :
      Tendsto (fun n => ∫ x, a x • (U n).val.1 x ∂domainMeasure Ω) atTop (𝓝 (∫ x, a x • u.val.1 x ∂domainMeasure Ω)) := by
    rw [← pair_eq hae]
    apply (pair_lim ha _ (fun n => (hw n).continuous) hbw' hwlim).congr'
    exact Eventually.of_forall (fun n => (pair_eq (hUa n)).symm)
  have hpairD (i : Fin N) {a : Coords N → ℝ} (ha : Integrable a (domainMeasure Ω)) :
      Tendsto (fun n => ∫ x, a x • (U n).val.2 i x ∂domainMeasure Ω) atTop
        (𝓝 (∫ x, a x • mask f (g i) x ∂domainMeasure Ω)) := by
    apply (pair_lim ha _ (fun n => dc_cont (hw n) (ed i)) (hbD i) (hwD i)).congr'
    exact Eventually.of_forall (fun n => (pair_eq (hUD n i)).symm)
  have huniq (i : Fin N) : mask f (g i) =ᵐ[domainMeasure Ω] (⇑(u.val.2 i)) := by
    apply uniq_on (limit_loc (fun n => dc_cont (hw n) (ed i)) (hbD i) (hwD i)) ((Lp.memLp (u.val.2 i)).locallyIntegrable (by simp))
    intro φ
    apply tendsto_nhds_unique (hpairD i (smoothInt φ.contDiff.continuous φ.hasCompactSupport))
    have h := (hpair₀ (smoothInt (dc_cont φ.contDiff (ed i)) (dc_compact φ.hasCompactSupport (ed i)))).neg
    rw [u.property i φ, neg_neg] at h
    apply h.congr'
    exact Eventually.of_forall fun n => by
      change -(∫ x, fderiv ℝ (⇑φ) x (Pi.single i 1) • (U n).val.1 x ∂domainMeasure Ω) = _
      rw [(U n).property i φ, neg_neg]
  have hT : @Tendsto _ _ U atTop (@nhds _ (weakStarTopology Ω d) u) := by
    apply wp_lim
    intro i a
    have ha : Integrable (⇑a) (domainMeasure Ω) := memLp_one_iff_integrable.mp (Lp.memLp a)
    cases i with
    | none => exact hpair₀ ha
    | some j => simpa only [wmap, wpick, ← pair_eq (huniq j)] using hpairD j ha
  letI : TopologicalSpace (W1Inf Ω d) := weakStarTopology Ω d
  exact mem_closure_of_tendsto hT (Eventually.of_forall hU)

end OMA.S_mo_190685

open OMA.S_mo_190685

theorem OMA.solution : type_of% @OMA.S_mo_190685.main := by
  intro N d hN hd Ω hb hs
  exact Set.Subset.antisymm (fun _ h => trace_of_closed hs h) (fun _ h => closed_of_trace hb h)
