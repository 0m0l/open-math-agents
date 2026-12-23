import OMAStatements.S_arxiv_2308_01442

namespace OMA.P_arxiv_2308_01442

open MeasureTheory FourierTransform Complex Set Filter Topology SchwartzMap
open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate Matrix

/-! ### Section 1: L2 Fourier restriction, modulation covariance, and contraction -/

private noncomputable def eChar (a x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a * x : ℝ) : ℂ))

private lemma norm_eChar (a x : ℝ) : ‖eChar a x‖ = 1 := by
  unfold eChar
  have h : (2 * Real.pi * Complex.I * ((a * x : ℝ) : ℂ)) =
      (((2 * Real.pi * (a * x) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma eChar_add_left (a b x : ℝ) : eChar (a + b) x = eChar a x * eChar b x := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma eChar_add_right (a x y : ℝ) : eChar a (x + y) = eChar a x * eChar a y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma eChar_zero_left (x : ℝ) : eChar 0 x = 1 := by simp [eChar]

private lemma eChar_neg_left (a x : ℝ) : eChar (-a) x = starRingEnd ℂ (eChar a x) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma eChar_mul_conj (a x : ℝ) : eChar a x * eChar (-a) x = 1 := by
  rw [← eChar_add_left, add_neg_cancel, eChar_zero_left]

private lemma continuous_eChar_right (a : ℝ) : Continuous (fun x : ℝ => eChar a x) := by
  unfold eChar; fun_prop

private lemma memLp_mod (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun x => eChar a x * f x) 2 volume := by
  have hf := Lp.memLp f
  refine hf.norm.mono' ((continuous_eChar_right a).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, norm_eChar, one_mul]

private noncomputable def modLp (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_mod a f).toLp (fun x => eChar a x * f x)

private lemma modLp_coeFn (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (modLp a f : ℝ → ℂ) =ᵐ[volume] fun x => eChar a x * f x :=
  (memLp_mod a f).coeFn_toLp

private lemma memLp_trans (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun x => f (x - a)) 2 volume :=
  (Lp.memLp f).comp_measurePreserving (measurePreserving_sub_right volume a)

private noncomputable def transLp (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_trans a f).toLp (fun x => f (x - a))

private lemma transLp_coeFn (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (transLp a f : ℝ → ℂ) =ᵐ[volume] fun x => f (x - a) :=
  (memLp_trans a f).coeFn_toLp

private lemma modLp_norm (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖modLp a f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [modLp_coeFn a f] with x hx
  rw [hx, norm_mul, norm_eChar, one_mul]

private lemma modLp_add (a : ℝ) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    modLp a (f + g) = modLp a f + modLp a g := by
  apply Lp.ext
  filter_upwards [modLp_coeFn a (f + g), Lp.coeFn_add f g,
    Lp.coeFn_add (modLp a f) (modLp a g), modLp_coeFn a f, modLp_coeFn a g]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, mul_add]

private lemma modLp_smul (a : ℝ) (c : ℂ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    modLp a (c • f) = c • modLp a f := by
  apply Lp.ext
  filter_upwards [modLp_coeFn a (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_smul c (modLp a f), modLp_coeFn a f] with x h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul]
  ring

private lemma modLp_modLp (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    modLp a (modLp b f) = modLp (a + b) f := by
  apply Lp.ext
  filter_upwards [modLp_coeFn a (modLp b f), modLp_coeFn b f, modLp_coeFn (a + b) f]
    with x h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc, ← eChar_add_left]

private lemma schwartz_shift_temperate (a : ℝ) :
    (fun x : ℝ => x + a).HasTemperateGrowth :=
  Function.HasTemperateGrowth.id.add (Function.HasTemperateGrowth.const a)

private lemma schwartz_shift_antilipschitz (a : ℝ) :
    AntilipschitzWith 1 (fun x : ℝ => x + a) := by
  intro x y
  simp [edist_add_right]

private noncomputable def schwartzShift (a : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (schwartz_shift_temperate a) (schwartz_shift_antilipschitz a)

private lemma schwartzShift_apply (a : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzShift a ψ x = ψ (x + a) := rfl

private lemma fourierInv_schwartzShift (a : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (𝓕⁻ (schwartzShift a ψ)) x = eChar (-a) x * (𝓕⁻ ψ) x := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  simp only [RCLike.inner_apply, conj_trivial, schwartzShift_apply]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun v : ℝ => Real.fourierChar (x * (v - a)) • ψ v) a
  simp only [add_sub_cancel_right] at hshift
  rw [hshift, ← integral_const_mul]
  congr 1; ext v
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, eChar]
  rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma fourier_modLp (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (modLp a f) = transLp a (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  suffices h : ∀ ψ : 𝓢(ℝ, ℂ),
      ⟪Lp.fourierTransformₗᵢ ℝ ℂ (modLp a f), ψ.toLp 2⟫_ℂ =
      ⟪transLp a (Lp.fourierTransformₗᵢ ℝ ℂ f), ψ.toLp 2⟫_ℂ by
    have hzero : Lp.fourierTransformₗᵢ ℝ ℂ (modLp a f) - transLp a (Lp.fourierTransformₗᵢ ℝ ℂ f) = 0 := by
      set d := Lp.fourierTransformₗᵢ ℝ ℂ (modLp a f) - transLp a (Lp.fourierTransformₗᵢ ℝ ℂ f)
      have hd : ∀ y : Lp ℂ 2 (volume : Measure ℝ), ⟪d, y⟫_ℂ = 0 := by
        have hdense := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
          (μ := (volume : Measure ℝ)) ENNReal.ofNat_ne_top
        have hcont : Continuous (fun y : Lp ℂ 2 (volume : Measure ℝ) => ⟪d, y⟫_ℂ) :=
          continuous_const.inner continuous_id
        intro y
        have hclosed : IsClosed {y : Lp ℂ 2 (volume : Measure ℝ) | ⟪d, y⟫_ℂ = 0} :=
          isClosed_eq hcont continuous_const
        have hsub : Set.range (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume) ⊆
            {y | ⟪d, y⟫_ℂ = 0} := by
          rintro _ ⟨ψ, rfl⟩
          change ⟪Lp.fourierTransformₗᵢ ℝ ℂ (modLp a f) - transLp a (Lp.fourierTransformₗᵢ ℝ ℂ f),
            ψ.toLp 2⟫_ℂ = 0
          rw [inner_sub_left, h ψ, sub_self]
        exact (hclosed.closure_subset_iff.mpr hsub) (hdense y)
      exact inner_self_eq_zero.mp (hd d)
    exact sub_eq_zero.mp hzero
  intro ψ
  have h1 : ⟪Lp.fourierTransformₗᵢ ℝ ℂ (modLp a f), ψ.toLp 2⟫_ℂ =
      ⟪modLp a f, (𝓕⁻ ψ).toLp 2⟫_ℂ := by
    have := Lp.inner_fourier_eq (modLp a f) ((𝓕⁻ ψ).toLp 2)
    rw [← SchwartzMap.toLp_fourierInv_eq, FourierInvPair.fourier_fourierInv_eq] at this
    rw [SchwartzMap.toLp_fourierInv_eq] at this
    exact this
  have h2 : ⟪transLp a (Lp.fourierTransformₗᵢ ℝ ℂ f), ψ.toLp 2⟫_ℂ =
      ⟪Lp.fourierTransformₗᵢ ℝ ℂ f, (schwartzShift a ψ).toLp 2⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    have hl : (fun x => ⟪(transLp a (Lp.fourierTransformₗᵢ ℝ ℂ f) : ℝ → ℂ) x, (ψ.toLp 2 : ℝ → ℂ) x⟫_ℂ) =ᵐ[volume]
        (fun x => ⟪(Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) (x - a), ψ x⟫_ℂ) := by
      filter_upwards [transLp_coeFn a (Lp.fourierTransformₗᵢ ℝ ℂ f),
        SchwartzMap.coeFn_toLp ψ 2 volume] with x hx1 hx2
      rw [hx1, hx2]
    have hr : (fun x => ⟪(Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) x, ((schwartzShift a ψ).toLp 2 : ℝ → ℂ) x⟫_ℂ) =ᵐ[volume]
        (fun x => ⟪(Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) x, ψ (x + a)⟫_ℂ) := by
      filter_upwards [SchwartzMap.coeFn_toLp (schwartzShift a ψ) 2 volume] with x hx
      rw [hx, schwartzShift_apply]
    rw [integral_congr_ae hl, integral_congr_ae hr]
    rw [← integral_add_right_eq_self (fun x : ℝ => ⟪(Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) (x - a), ψ x⟫_ℂ) a]
    simp only [add_sub_cancel_right]
  have h3 : ⟪Lp.fourierTransformₗᵢ ℝ ℂ f, (schwartzShift a ψ).toLp 2⟫_ℂ =
      ⟪f, (𝓕⁻ (schwartzShift a ψ)).toLp 2⟫_ℂ := by
    have := Lp.inner_fourier_eq f ((𝓕⁻ (schwartzShift a ψ)).toLp 2)
    rw [← SchwartzMap.toLp_fourierInv_eq, FourierInvPair.fourier_fourierInv_eq] at this
    rw [SchwartzMap.toLp_fourierInv_eq] at this
    exact this
  rw [h1, h2, h3, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [modLp_coeFn a f, SchwartzMap.coeFn_toLp (𝓕⁻ ψ) 2 volume,
    SchwartzMap.coeFn_toLp (𝓕⁻ (schwartzShift a ψ)) 2 volume] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, fourierInv_schwartzShift]
  simp only [RCLike.inner_apply, map_mul, ← eChar_neg_left]
  ring

private lemma fourier_fourierRestriction_coeFn (ω : Set ℝ) (hω : ω.OrdConnected)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.fourierTransformₗᵢ ℝ ℂ (OMA.S_arxiv_2308_01442.fourierRestriction ω hω f) : ℝ → ℂ) =ᵐ[volume]
      ω.indicator (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  unfold OMA.S_arxiv_2308_01442.fourierRestriction
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).indicator hω.measurableSet).coeFn_toLp

private lemma fourierRestriction_add (ω : Set ℝ) (hω : ω.OrdConnected)
    (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    OMA.S_arxiv_2308_01442.fourierRestriction ω hω (f + g) =
    OMA.S_arxiv_2308_01442.fourierRestriction ω hω f +
    OMA.S_arxiv_2308_01442.fourierRestriction ω hω g := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [map_add]
  apply Lp.ext
  filter_upwards [fourier_fourierRestriction_coeFn ω hω (f + g),
    Lp.coeFn_add (Lp.fourierTransformₗᵢ ℝ ℂ (OMA.S_arxiv_2308_01442.fourierRestriction ω hω f))
      (Lp.fourierTransformₗᵢ ℝ ℂ (OMA.S_arxiv_2308_01442.fourierRestriction ω hω g)),
    fourier_fourierRestriction_coeFn ω hω f,
    fourier_fourierRestriction_coeFn ω hω g,
    Lp.coeFn_add (Lp.fourierTransformₗᵢ ℝ ℂ f) (Lp.fourierTransformₗᵢ ℝ ℂ g)] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4]
  have hadd : (Lp.fourierTransformₗᵢ ℝ ℂ (f + g) : ℝ → ℂ) x =
      (Lp.fourierTransformₗᵢ ℝ ℂ f + Lp.fourierTransformₗᵢ ℝ ℂ g : Lp ℂ 2 (volume : Measure ℝ)) x := by
    rw [map_add]
  by_cases hx : x ∈ ω
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, hadd, h5]
    rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, add_zero]

private lemma fourierRestriction_smul (ω : Set ℝ) (hω : ω.OrdConnected) (c : ℂ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    OMA.S_arxiv_2308_01442.fourierRestriction ω hω (c • f) =
    c • OMA.S_arxiv_2308_01442.fourierRestriction ω hω f := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [fourier_fourierRestriction_coeFn ω hω (c • f),
    Lp.coeFn_smul c (Lp.fourierTransformₗᵢ ℝ ℂ (OMA.S_arxiv_2308_01442.fourierRestriction ω hω f)),
    fourier_fourierRestriction_coeFn ω hω f,
    Lp.coeFn_smul c (Lp.fourierTransformₗᵢ ℝ ℂ f)] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3]
  have hsmul : (Lp.fourierTransformₗᵢ ℝ ℂ (c • f) : ℝ → ℂ) x =
      (c • Lp.fourierTransformₗᵢ ℝ ℂ f : Lp ℂ 2 (volume : Measure ℝ)) x := by
    rw [map_smul]
  by_cases hx : x ∈ ω
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hsmul, h4]
    rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]

private lemma fourierRestriction_zero (ω : Set ℝ) (hω : ω.OrdConnected) :
    OMA.S_arxiv_2308_01442.fourierRestriction ω hω 0 = 0 := by
  have h := fourierRestriction_smul ω hω 0 0
  simpa using h

private lemma fourierRestriction_sum {ι : Type*} (s : Finset ι) (ω : Set ℝ) (hω : ω.OrdConnected)
    (f : ι → Lp ℂ 2 (volume : Measure ℝ)) :
    OMA.S_arxiv_2308_01442.fourierRestriction ω hω (∑ i ∈ s, f i) =
    ∑ i ∈ s, OMA.S_arxiv_2308_01442.fourierRestriction ω hω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fourierRestriction_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fourierRestriction_add, ih, Finset.sum_insert ha]

private lemma ordConnected_image_add (ω : Set ℝ) (hω : ω.OrdConnected) (a : ℝ) :
    ((fun x => x + a) '' ω).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z ⟨hz1, hz2⟩
  refine ⟨z - a, hω.out hx hy ⟨by linarith, by linarith⟩, by ring⟩

private lemma fourierRestriction_modLp (ω : Set ℝ) (hω : ω.OrdConnected) (a : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    OMA.S_arxiv_2308_01442.fourierRestriction ((fun x => x + a) '' ω)
      (ordConnected_image_add ω hω a) (modLp a f) =
    modLp a (OMA.S_arxiv_2308_01442.fourierRestriction ω hω f) := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [fourier_modLp]
  apply Lp.ext
  have hfm : (Lp.fourierTransformₗᵢ ℝ ℂ (modLp a f) : ℝ → ℂ) =ᵐ[volume]
      (transLp a (Lp.fourierTransformₗᵢ ℝ ℂ f) : ℝ → ℂ) := by
    rw [fourier_modLp]
  filter_upwards [fourier_fourierRestriction_coeFn ((fun x => x + a) '' ω)
      (ordConnected_image_add ω hω a) (modLp a f),
    transLp_coeFn a (Lp.fourierTransformₗᵢ ℝ ℂ (OMA.S_arxiv_2308_01442.fourierRestriction ω hω f)),
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae
      (fourier_fourierRestriction_coeFn ω hω f),
    hfm, transLp_coeFn a (Lp.fourierTransformₗᵢ ℝ ℂ f)] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3]
  have hmem : x ∈ (fun t => t + a) '' ω ↔ x - a ∈ ω := by
    constructor
    · rintro ⟨t, ht, rfl⟩; simpa using ht
    · intro h; exact ⟨x - a, h, by ring⟩
  by_cases hx : x - a ∈ ω
  · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx, h4, h5]
  · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]

private lemma fourierRestriction_eq_zero_of_disjoint (ω S : Set ℝ) (hω : ω.OrdConnected)
    (f : Lp ℂ 2 (volume : Measure ℝ))
    (hsupp : ∀ᵐ ξ ∂volume, ξ ∉ S → (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ = 0)
    (hdisj : Disjoint ω S) :
    OMA.S_arxiv_2308_01442.fourierRestriction ω hω f = 0 := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [fourier_fourierRestriction_coeFn ω hω f, hsupp,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h1 h2 h3
  rw [h1, h3, Pi.zero_apply]
  by_cases hξ : ξ ∈ ω
  · rw [Set.indicator_of_mem hξ]
    exact h2 (Set.disjoint_left.mp hdisj hξ)
  · rw [Set.indicator_of_notMem hξ]

private lemma fourierRestriction_eq_self_of_subset (ω S : Set ℝ) (hω : ω.OrdConnected)
    (f : Lp ℂ 2 (volume : Measure ℝ))
    (hsupp : ∀ᵐ ξ ∂volume, ξ ∉ S → (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ = 0)
    (hsub : S ⊆ ω) :
    OMA.S_arxiv_2308_01442.fourierRestriction ω hω f = f := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  apply Lp.ext
  filter_upwards [fourier_fourierRestriction_coeFn ω hω f, hsupp] with ξ h1 h2
  rw [h1]
  by_cases hξ : ξ ∈ ω
  · rw [Set.indicator_of_mem hξ]
  · rw [Set.indicator_of_notMem hξ]
    exact (h2 (fun hs => hξ (hsub hs))).symm

private lemma fourier_fourierRestriction_supp (ω : Set ℝ) (hω : ω.OrdConnected)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ ξ ∂volume, ξ ∉ ω →
      (Lp.fourierTransformₗᵢ ℝ ℂ (OMA.S_arxiv_2308_01442.fourierRestriction ω hω f) : ℝ → ℂ) ξ = 0 := by
  filter_upwards [fourier_fourierRestriction_coeFn ω hω f] with ξ h1 hξ
  rw [h1, Set.indicator_of_notMem hξ]

private lemma l2_norm_sq_eq_integral (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 := by
  have h1 : (‖f‖ ^ 2 : ℝ) = Complex.reCLM ⟪f, f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    change ‖f‖ ^ 2 = ((‖f‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1, L2.inner_def]
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f f)]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖(f : ℝ → ℂ) x‖ : ℂ) ^ 2).re = ‖(f : ℝ → ℂ) x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma sum_norm_sq_fourierRestriction_le {ι : Type*} (s : Finset ι)
    (ω : ι → Set ℝ) (hω : ∀ i ∈ s, (ω i).OrdConnected)
    (hdisj : (s : Set ι).PairwiseDisjoint ω) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∑ i ∈ s.attach, ‖OMA.S_arxiv_2308_01442.fourierRestriction (ω i.1) (hω i.1 i.2) f‖ ^ 2 ≤
    ‖f‖ ^ 2 := by
  have hF : ∀ i : {x // x ∈ s},
      ‖OMA.S_arxiv_2308_01442.fourierRestriction (ω i.1) (hω i.1 i.2) f‖ ^ 2 =
      ∫ ξ : ℝ, (ω i.1).indicator (fun ξ => ‖(Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ‖ ^ 2) ξ := by
    intro i
    rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [fourier_fourierRestriction_coeFn (ω i.1) (hω i.1 i.2) f] with ξ hξ
    rw [hξ]
    by_cases h : ξ ∈ ω i.1 <;> simp [Set.indicator, h]
  simp_rw [hF]
  have hfint : Integrable (fun ξ => ‖(Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).norm.integrable_sq
  have hint : ∀ i ∈ s.attach, Integrable
      ((ω i.1).indicator (fun ξ => ‖(Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ‖ ^ 2)) volume :=
    fun i _ => hfint.indicator (hω i.1 i.2).measurableSet
  rw [← integral_finsetSum _ hint]
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f, l2_norm_sq_eq_integral]
  refine integral_mono_of_nonneg ?_ hfint ?_
  · filter_upwards with ξ
    exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) ξ
  · filter_upwards with ξ
    by_cases hex : ∃ i ∈ s.attach, ξ ∈ ω i.1
    · obtain ⟨i₀, hi0, hξ0⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · simp [Set.indicator, hξ0]
      · intro j hj hne
        have hnot : ξ ∉ ω j.1 := by
          intro hξj
          exact Set.disjoint_left.mp (hdisj i₀.2 j.2 (fun h => hne (Subtype.ext h.symm))) hξ0 hξj
        simp [Set.indicator, hnot]
      · intro h; exact absurd hi0 h
    · push Not at hex
      rw [Finset.sum_eq_zero (fun j hj => by simp [Set.indicator, hex j hj])]
      exact sq_nonneg _

private lemma norm_fourierRestriction_le (I : Set ℝ) (hI : I.OrdConnected)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖OMA.S_arxiv_2308_01442.fourierRestriction I hI f‖ ≤ ‖f‖ := by
  have hsq : ‖OMA.S_arxiv_2308_01442.fourierRestriction I hI f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, ← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f,
      l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
    refine integral_mono_ae
      (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ (OMA.S_arxiv_2308_01442.fourierRestriction I hI f))).norm.integrable_sq
      (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).norm.integrable_sq ?_
    filter_upwards [fourier_fourierRestriction_coeFn I hI f] with ξ hξ
    rw [hξ]; by_cases h : ξ ∈ I <;> simp [Set.indicator, h]
  nlinarith only [hsq, norm_nonneg (OMA.S_arxiv_2308_01442.fourierRestriction I hI f), norm_nonneg f]

/-! ### Section 2: Prescribed-moment 1-periodic tent combination (Lemma 2.1) -/

private lemma eChar_int_add_one (n : ℤ) (t : ℝ) :
    eChar (n : ℝ) (t + 1) = eChar (n : ℝ) t := by
  rw [eChar_add_right]
  have h1 : eChar (n : ℝ) 1 = 1 := by
    unfold eChar
    rw [mul_one, Complex.ofReal_intCast]
    have heq : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, mul_one]

private lemma integral_eChar_int (n : ℤ) :
    ∫ t in (0 : ℝ)..1, eChar (n : ℝ) t = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [eChar]
  · simp only [hn, ↓reduceIte]
    have hc : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
      have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hn'
    let F : ℝ → ℂ := fun t => eChar (n : ℝ) t / (2 * Real.pi * Complex.I * (n : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (eChar (n : ℝ) t) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (2 * Real.pi * Complex.I * (n : ℂ)) * (x : ℂ))
          ((2 * Real.pi * Complex.I * (n : ℂ)) * 1) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Real.pi * Complex.I * (n : ℂ))
      have h2 : HasDerivAt (fun x : ℝ => eChar (n : ℝ) x)
          (eChar (n : ℝ) t * (2 * Real.pi * Complex.I * (n : ℂ))) t := by
        have hfun : (fun x : ℝ => eChar (n : ℝ) x) =
            (fun x : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * (x : ℂ))) := by
          ext x; unfold eChar; congr 1; push_cast; ring
        rw [hfun]
        have hcexp := h1.cexp
        rw [mul_one] at hcexp
        convert hcexp using 1
        unfold eChar; congr 1; push_cast; ring
      have h3 := h2.div_const (2 * Real.pi * Complex.I * (n : ℂ))
      simpa [F, mul_div_cancel_right₀ _ hc] using h3
    have hint : IntervalIntegrable (fun t : ℝ => eChar (n : ℝ) t) volume 0 1 :=
      (continuous_eChar_right (n : ℝ)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : eChar (n : ℝ) 1 = eChar (n : ℝ) 0 := by
      simpa using eChar_int_add_one n 0
    simp [F, h1]

private noncomputable def dirichletSum (l : ℕ) (s : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), eChar (n : ℝ) s

private lemma dirichletSum_mul_sin (l : ℕ) (s : ℝ) :
    (eChar (1 / 2) s - eChar (-(1 / 2)) s) * dirichletSum l s =
      eChar ((l : ℝ) + 1 / 2) s - eChar (-((l : ℝ) + 1 / 2)) s := by
  induction l with
  | zero =>
    simp [dirichletSum, eChar_zero_left]
  | succ k ih =>
    have hsplit : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k + 1 : ℕ) : ℤ))
          (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1 : (-((k + 1 : ℕ) : ℤ)) ∉ insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    unfold dirichletSum
    rw [hsplit, Finset.sum_insert h1, Finset.sum_insert h2]
    change (eChar (1 / 2) s - eChar (-(1 / 2)) s) *
      (eChar ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) s +
       (eChar (((k + 1 : ℕ) : ℤ) : ℝ) s + dirichletSum k s)) = _
    rw [mul_add, mul_add, ih]
    have ha : (eChar (1 / 2) s - eChar (-(1 / 2)) s) * eChar ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) s =
        eChar (-((k : ℝ) + 1 / 2)) s - eChar (-(((k + 1 : ℕ) : ℝ) + 1 / 2)) s := by
      rw [sub_mul, ← eChar_add_left, ← eChar_add_left]
      congr 2 <;> (push_cast; ring)
    have hb : (eChar (1 / 2) s - eChar (-(1 / 2)) s) * eChar (((k + 1 : ℕ) : ℤ) : ℝ) s =
        eChar (((k + 1 : ℕ) : ℝ) + 1 / 2) s - eChar ((k : ℝ) + 1 / 2) s := by
      rw [sub_mul, ← eChar_add_left, ← eChar_add_left]
      congr 2 <;> (push_cast; ring)
    rw [ha, hb]
    ring

private lemma eChar_half_sub_neg_half (s : ℝ) :
    eChar (1 / 2) s - eChar (-(1 / 2)) s = 2 * Complex.I * Complex.sin ((Real.pi * s : ℝ) : ℂ) := by
  rw [Complex.sin]
  unfold eChar
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) * s : ℝ) : ℂ) =
      ((Real.pi * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * (((-(1 / 2) : ℝ) * s : ℝ) : ℂ) =
      -((Real.pi * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ring_nf
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
  ring

private lemma norm_dirichletSum_le (l : ℕ) (s : ℝ) (hs : 0 < |s|) (hs2 : |s| ≤ 1 / 2) :
    ‖dirichletSum l s‖ ≤ 1 / (2 * |s|) := by
  have hsin_ge : 2 * |s| ≤ |Real.sin (Real.pi * s)| := by
    have hpi_le : Real.pi * |s| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have h1 := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg s)) hpi_le
    have h2 : 2 / Real.pi * (Real.pi * |s|) = 2 * |s| := by
      field_simp [Real.pi_ne_zero]
    rw [h2] at h1
    have h3 : Real.sin (Real.pi * |s|) = |Real.sin (Real.pi * s)| := by
      rcases le_total 0 s with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h) (by nlinarith [Real.pi_pos, abs_of_nonneg h])
      · rw [abs_of_nonpos h]
        have hsin_pos : 0 ≤ Real.sin (Real.pi * (-s)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr h))
            (by nlinarith [Real.pi_pos, abs_of_nonpos h])
        have : Real.sin (Real.pi * s) = -Real.sin (Real.pi * (-s)) := by
          rw [mul_neg, Real.sin_neg, neg_neg]
        rw [this, abs_neg, abs_of_nonneg hsin_pos]
    linarith
  have hprod : 2 * |Real.sin (Real.pi * s)| * ‖dirichletSum l s‖ ≤ 2 := by
    have heq := congrArg norm (dirichletSum_mul_sin l s)
    rw [norm_mul, eChar_half_sub_neg_half, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs] at heq
    rw [heq]
    calc ‖eChar ((l : ℝ) + 1 / 2) s - eChar (-((l : ℝ) + 1 / 2)) s‖
        ≤ ‖eChar ((l : ℝ) + 1 / 2) s‖ + ‖eChar (-((l : ℝ) + 1 / 2)) s‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_eChar, norm_eChar]
      _ = 2 := by norm_num
  have hpos : 0 < 2 * |s| := by positivity
  rw [le_div_iff₀ hpos]
  nlinarith [norm_nonneg (dirichletSum l s)]

private noncomputable def dirichletCoeff (l : ℕ) (n : ℤ) : ℂ :=
  if |n| ≤ (l : ℤ) then
    ((Real.sqrt (2 * (l : ℝ) + 1) : ℝ)⁻¹ : ℂ) * eChar (n : ℝ) (-(9 / 16))
  else 0

private noncomputable def dirichletPoly (l : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), dirichletCoeff l n * eChar (n : ℝ) t

private lemma dirichletPoly_eq (l : ℕ) (t : ℝ) :
    dirichletPoly l t = ((Real.sqrt (2 * (l : ℝ) + 1) : ℝ)⁻¹ : ℂ) * dirichletSum l (t - 9 / 16) := by
  unfold dirichletPoly dirichletSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have habs : |n| ≤ (l : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hn)
  simp only [dirichletCoeff, habs, ↓reduceIte, mul_assoc]
  congr 1
  rw [← eChar_add_right]
  congr 1; ring

private lemma dirichletPoly_periodic (l : ℕ) : Function.Periodic (dirichletPoly l) 1 := by
  intro t
  unfold dirichletPoly
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eChar_int_add_one]

private lemma dirichletPoly_continuous (l : ℕ) : Continuous (dirichletPoly l) := by
  unfold dirichletPoly
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_eChar_right (n : ℝ))

private lemma integral_norm_sq_dirichletPoly (l : ℕ) :
    ∫ t in (0 : ℝ)..1, ‖dirichletPoly l t‖ ^ 2 = 1 := by
  have hcast : ∀ t : ℝ, ((‖dirichletPoly l t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        (dirichletCoeff l m * starRingEnd ℂ (dirichletCoeff l n)) * eChar ((m - n : ℤ) : ℝ) t := by
    intro t
    rw [Complex.ofReal_pow, ← Complex.mul_conj', dirichletPoly, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, ← eChar_neg_left]
    have he : eChar (m : ℝ) t * eChar (-(n : ℝ)) t = eChar ((m - n : ℤ) : ℝ) t := by
      rw [← eChar_add_left]; congr 1; push_cast; ring
    calc dirichletCoeff l m * eChar (m : ℝ) t * (starRingEnd ℂ (dirichletCoeff l n) * eChar (-(n : ℝ)) t)
        = (dirichletCoeff l m * starRingEnd ℂ (dirichletCoeff l n)) * (eChar (m : ℝ) t * eChar (-(n : ℝ)) t) := by ring
      _ = _ := by rw [he]
  have hInt : ((∫ t in (0 : ℝ)..1, ‖dirichletPoly l t‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hcast]
    rw [intervalIntegral.integral_finsetSum]
    · have hinner_sum : ∀ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
          ∫ t in (0 : ℝ)..1, ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
            dirichletCoeff l m * starRingEnd ℂ (dirichletCoeff l n) * eChar ((m - n : ℤ) : ℝ) t =
          ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
            dirichletCoeff l m * starRingEnd ℂ (dirichletCoeff l n) * (if m - n = 0 then (1 : ℂ) else 0) := by
        intro m _
        rw [intervalIntegral.integral_finsetSum
          (f := fun n t => dirichletCoeff l m * starRingEnd ℂ (dirichletCoeff l n) * eChar ((m - n : ℤ) : ℝ) t)
          (fun n _ => (continuous_const.mul (continuous_eChar_right _)).intervalIntegrable (μ := volume) 0 1)]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_eChar_int]
      rw [Finset.sum_congr rfl hinner_sum]
      have hinner : ∀ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
          ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
            dirichletCoeff l m * starRingEnd ℂ (dirichletCoeff l n) * (if m - n = 0 then (1 : ℂ) else 0) =
          ((2 * (l : ℝ) + 1)⁻¹ : ℂ) := by
        intro m hm
        rw [Finset.sum_eq_single m]
        · simp only [sub_self, ↓reduceIte, mul_one]
          have habs : |m| ≤ (l : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hm)
          simp only [dirichletCoeff, habs, ↓reduceIte, map_mul, ← eChar_neg_left]
          have hpos : (0 : ℝ) ≤ 2 * (l : ℝ) + 1 := by positivity
          have hsq : ((Real.sqrt (2 * (l : ℝ) + 1) : ℝ)⁻¹ : ℂ) *
              starRingEnd ℂ ((Real.sqrt (2 * (l : ℝ) + 1) : ℝ)⁻¹ : ℂ) =
              (((2 * (l : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
            rw [map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
              ← mul_inv, Real.mul_self_sqrt hpos]
          calc ((Real.sqrt (2 * (l : ℝ) + 1) : ℝ)⁻¹ : ℂ) * eChar (m : ℝ) (-(9 / 16)) *
              (starRingEnd ℂ ((Real.sqrt (2 * (l : ℝ) + 1) : ℝ)⁻¹ : ℂ) * eChar (-(m : ℝ)) (-(9 / 16)))
              = (((Real.sqrt (2 * (l : ℝ) + 1) : ℝ)⁻¹ : ℂ) *
                  starRingEnd ℂ ((Real.sqrt (2 * (l : ℝ) + 1) : ℝ)⁻¹ : ℂ)) *
                (eChar (m : ℝ) (-(9 / 16)) * eChar (-(m : ℝ)) (-(9 / 16))) := by ring
            _ = (((2 * (l : ℝ) + 1)⁻¹ : ℝ) : ℂ) * 1 := by rw [hsq, eChar_mul_conj]
            _ = ((2 * (l : ℝ) + 1)⁻¹ : ℂ) := by push_cast; ring
        · intro n _ hne
          have : m - n ≠ 0 := sub_ne_zero.mpr hne.symm
          simp [this]
        · intro h; exact absurd hm h
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Int.card_Icc]
      have hcard : ((l : ℤ) + 1 - -(l : ℤ)).toNat = 2 * l + 1 := by omega
      rw [hcard, nsmul_eq_mul]
      have hne : (2 * (l : ℂ) + 1) ≠ 0 := by
        exact_mod_cast (show (2 * l + 1 : ℕ) ≠ 0 by omega)
      push_cast
      exact mul_inv_cancel₀ hne
    · intro m _
      exact (continuous_finsetSum _ fun n _ =>
        continuous_const.mul (continuous_eChar_right _)).intervalIntegrable 0 1
  exact Complex.ofReal_injective (by simpa using hInt)

private lemma dirichletPoly_concentrated (δ η : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hη : 0 < η) :
    ∃ l : ℕ, 1 ≤ l ∧
      1 - η < ∫ t in (9 / 16 - δ / 64)..(9 / 16 + δ / 64), ‖dirichletPoly l t‖ ^ 2 := by
  let l : ℕ := Nat.ceil (32 / (η * δ)) + 1
  refine ⟨l, by omega, ?_⟩
  have h2l : 32 / (η * δ) < (2 * (l : ℝ) + 1) := by
    have h1 : 32 / (η * δ) ≤ (Nat.ceil (32 / (η * δ)) : ℝ) := Nat.le_ceil _
    have h2 : (l : ℝ) = (Nat.ceil (32 / (η * δ)) : ℝ) + 1 := by push_cast [l]; rfl
    have h3 : 0 ≤ (Nat.ceil (32 / (η * δ)) : ℝ) := Nat.cast_nonneg _
    linarith
  have h2l_pos : (0 : ℝ) < 2 * (l : ℝ) + 1 := by positivity
  have hper : Function.Periodic (fun t => ‖dirichletPoly l t‖ ^ 2) 1 := by
    intro t; dsimp only; rw [dirichletPoly_periodic l t]
  have hcont : Continuous (fun t => ‖dirichletPoly l t‖ ^ 2) :=
    (dirichletPoly_continuous l).norm.pow 2
  have htot : ∫ t in (9 / 16 - 1 / 2 : ℝ)..(9 / 16 + 1 / 2), ‖dirichletPoly l t‖ ^ 2 = 1 := by
    have heq : (9 / 16 + 1 / 2 : ℝ) = (9 / 16 - 1 / 2) + 1 := by ring
    rw [heq, hper.intervalIntegral_add_eq (9 / 16 - 1 / 2) 0, zero_add, integral_norm_sq_dirichletPoly]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (9 / 16 - 1 / 2) (9 / 16 - δ / 64))
    (hcont.intervalIntegrable (μ := volume) (9 / 16 - δ / 64) (9 / 16 + 1 / 2))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (9 / 16 - δ / 64) (9 / 16 + δ / 64))
    (hcont.intervalIntegrable (μ := volume) (9 / 16 + δ / 64) (9 / 16 + 1 / 2))
  have hpt : ∀ s : ℝ, δ / 64 ≤ |s| → |s| ≤ 1 / 2 →
      ‖dirichletPoly l (9 / 16 + s)‖ ^ 2 ≤ (4 * (2 * (l : ℝ) + 1))⁻¹ * (s ^ 2)⁻¹ := by
    intro s hs1 hs2
    rw [dirichletPoly_eq]
    have hsub : (9 / 16 + s) - 9 / 16 = s := by ring
    rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt h2l_pos.le]
    have hds := norm_dirichletSum_le l s (by linarith) hs2
    have hds2 : ‖dirichletSum l s‖ ^ 2 ≤ (1 / (2 * |s|)) ^ 2 := by
      gcongr
    have hs_sq : (1 / (2 * |s|)) ^ 2 = (4 : ℝ)⁻¹ * (s ^ 2)⁻¹ := by
      rw [one_div, inv_pow, mul_pow, sq_abs]; ring
    rw [hs_sq] at hds2
    calc (2 * (l : ℝ) + 1)⁻¹ * ‖dirichletSum l s‖ ^ 2
        ≤ (2 * (l : ℝ) + 1)⁻¹ * ((4 : ℝ)⁻¹ * (s ^ 2)⁻¹) := by gcongr
      _ = (4 * (2 * (l : ℝ) + 1))⁻¹ * (s ^ 2)⁻¹ := by
          rw [mul_inv]; ring
  have hright : ∫ t in (9 / 16 + δ / 64)..(9 / 16 + 1 / 2), ‖dirichletPoly l t‖ ^ 2 ≤
      16 / ((2 * (l : ℝ) + 1) * δ) := by
    have hchg : ∫ t in (9 / 16 + δ / 64)..(9 / 16 + 1 / 2), ‖dirichletPoly l t‖ ^ 2 =
        ∫ s in (δ / 64)..(1 / 2), ‖dirichletPoly l (9 / 16 + s)‖ ^ 2 := by
      have := intervalIntegral.integral_comp_add_left (fun t => ‖dirichletPoly l t‖ ^ 2) (9 / 16)
        (a := δ / 64) (b := 1 / 2)
      exact this.symm
    rw [hchg]
    have hle : δ / 64 ≤ (1 / 2 : ℝ) := by linarith
    have hint1 : IntervalIntegrable (fun s : ℝ => ‖dirichletPoly l (9 / 16 + s)‖ ^ 2) volume (δ / 64) (1 / 2) :=
      (hcont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun s : ℝ => (4 * (2 * (l : ℝ) + 1))⁻¹ * (s ^ 2)⁻¹) volume (δ / 64) (1 / 2) := by
      refine IntervalIntegrable.const_mul ?_ _
      refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
      intro s hs
      exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (by dsimp; linarith [hs.1]))).continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on hle hint1 hint2 (fun s hs => by
      have habs : |s| = s := abs_of_pos (by linarith [hs.1])
      exact hpt s (by rw [habs]; exact hs.1) (by rw [habs]; exact hs.2))
    have hinv_int : ∫ s in (δ / 64)..(1 / 2 : ℝ), (s ^ 2)⁻¹ = 64 / δ - 2 := by
      have hderiv : ∀ s ∈ Set.uIcc (δ / 64) (1 / 2 : ℝ), HasDerivAt (fun x : ℝ => -x⁻¹) (s ^ 2)⁻¹ s := by
        intro s hs
        rw [Set.uIcc_of_le hle] at hs
        have hne : s ≠ 0 := by linarith [hs.1]
        have hd : HasDerivAt (fun x : ℝ => -x⁻¹) (- -(s ^ 2)⁻¹) s := (hasDerivAt_inv hne).neg
        rwa [neg_neg] at hd
      have hint_inv : IntervalIntegrable (fun s : ℝ => (s ^ 2)⁻¹) volume (δ / 64) (1 / 2) := by
        refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
        intro s hs
        exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (by dsimp; linarith [hs.1]))).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
      field_simp [hδ.ne']
      ring
    rw [intervalIntegral.integral_const_mul, hinv_int] at hmono
    calc ∫ s in (δ / 64)..(1 / 2 : ℝ), ‖dirichletPoly l (9 / 16 + s)‖ ^ 2
        ≤ (4 * (2 * (l : ℝ) + 1))⁻¹ * (64 / δ - 2) := hmono
      _ ≤ (4 * (2 * (l : ℝ) + 1))⁻¹ * (64 / δ) := by gcongr; linarith
      _ = 16 / ((2 * (l : ℝ) + 1) * δ) := by field_simp [h2l_pos.ne', hδ.ne']; ring
  have hleft : ∫ t in (9 / 16 - 1 / 2)..(9 / 16 - δ / 64), ‖dirichletPoly l t‖ ^ 2 ≤
      16 / ((2 * (l : ℝ) + 1) * δ) := by
    have hchg : ∫ t in (9 / 16 - 1 / 2)..(9 / 16 - δ / 64), ‖dirichletPoly l t‖ ^ 2 =
        ∫ s in (-(1 / 2 : ℝ))..(-(δ / 64)), ‖dirichletPoly l (9 / 16 + s)‖ ^ 2 := by
      have := intervalIntegral.integral_comp_add_left (fun t => ‖dirichletPoly l t‖ ^ 2) (9 / 16)
        (a := -(1 / 2 : ℝ)) (b := -(δ / 64))
      simpa [sub_eq_add_neg] using this.symm
    rw [hchg]
    have hneg : ∫ s in (-(1 / 2 : ℝ))..(-(δ / 64)), ‖dirichletPoly l (9 / 16 + s)‖ ^ 2 =
        ∫ u in (δ / 64)..(1 / 2 : ℝ), ‖dirichletPoly l (9 / 16 + (-u))‖ ^ 2 := by
      simpa using (intervalIntegral.integral_comp_neg (fun s => ‖dirichletPoly l (9 / 16 + s)‖ ^ 2)
        (a := δ / 64) (b := (1 / 2 : ℝ))).symm
    rw [hneg]
    have hle : δ / 64 ≤ (1 / 2 : ℝ) := by linarith
    have hint1 : IntervalIntegrable (fun u : ℝ => ‖dirichletPoly l (9 / 16 + (-u))‖ ^ 2) volume (δ / 64) (1 / 2) :=
      (hcont.comp (continuous_const.add continuous_neg)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun u : ℝ => (4 * (2 * (l : ℝ) + 1))⁻¹ * (u ^ 2)⁻¹) volume (δ / 64) (1 / 2) := by
      refine IntervalIntegrable.const_mul ?_ _
      refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
      intro s hs
      exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (by dsimp; linarith [hs.1]))).continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on hle hint1 hint2 (fun u hu => by
      have habs : |-u| = u := by rw [abs_neg, abs_of_pos (by linarith [hu.1])]
      simpa [neg_sq] using hpt (-u) (by rw [habs]; exact hu.1) (by rw [habs]; exact hu.2))
    have hinv_int : ∫ s in (δ / 64)..(1 / 2 : ℝ), (s ^ 2)⁻¹ = 64 / δ - 2 := by
      have hderiv : ∀ s ∈ Set.uIcc (δ / 64) (1 / 2 : ℝ), HasDerivAt (fun x : ℝ => -x⁻¹) (s ^ 2)⁻¹ s := by
        intro s hs
        rw [Set.uIcc_of_le hle] at hs
        have hne : s ≠ 0 := by linarith [hs.1]
        have hd : HasDerivAt (fun x : ℝ => -x⁻¹) (- -(s ^ 2)⁻¹) s := (hasDerivAt_inv hne).neg
        rwa [neg_neg] at hd
      have hint_inv : IntervalIntegrable (fun s : ℝ => (s ^ 2)⁻¹) volume (δ / 64) (1 / 2) := by
        refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
        intro s hs
        exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (by dsimp; linarith [hs.1]))).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
      field_simp [hδ.ne']
      ring
    rw [intervalIntegral.integral_const_mul, hinv_int] at hmono
    calc ∫ u in (δ / 64)..(1 / 2 : ℝ), ‖dirichletPoly l (9 / 16 + (-u))‖ ^ 2
        ≤ (4 * (2 * (l : ℝ) + 1))⁻¹ * (64 / δ - 2) := hmono
      _ ≤ (4 * (2 * (l : ℝ) + 1))⁻¹ * (64 / δ) := by gcongr; linarith
      _ = 16 / ((2 * (l : ℝ) + 1) * δ) := by field_simp [h2l_pos.ne', hδ.ne']; ring
  have hsmall : 32 / ((2 * (l : ℝ) + 1) * δ) < η := by
    rw [div_lt_iff₀ (mul_pos h2l_pos hδ)]
    rw [div_lt_iff₀ (mul_pos hη hδ)] at h2l
    linarith
  have hsum16 : 16 / ((2 * (l : ℝ) + 1) * δ) + 16 / ((2 * (l : ℝ) + 1) * δ) =
      32 / ((2 * (l : ℝ) + 1) * δ) := by ring
  linarith

private noncomputable def tent (h t₀ t : ℝ) : ℝ :=
  max 0 (1 - |Int.fract t - t₀| / h)

private lemma tent_periodic (h t₀ : ℝ) : Function.Periodic (tent h t₀) 1 := by
  intro t; simp [tent, Int.fract_add_one]

private lemma tent_eq_zero_of_notMem (h t₀ t : ℝ) (hh : 0 < h)
    (ht1 : 1 / 16 + h ≤ t₀) (ht2 : t₀ + h ≤ 3 / 16)
    (ht : Int.fract t ∉ Set.Icc (1 / 16 : ℝ) (3 / 16)) :
    tent h t₀ t = 0 := by
  unfold tent
  rw [max_eq_left_iff]
  have hdist : h ≤ |Int.fract t - t₀| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at ht
    rcases ht with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have h1 : 1 ≤ |Int.fract t - t₀| / h := (one_le_div hh).mpr hdist
  linarith

private lemma tent_continuous (h t₀ : ℝ) (hh : 0 < h)
    (ht1 : 1 / 16 + h ≤ t₀) (ht2 : t₀ + h ≤ 3 / 16) :
    Continuous (tent h t₀) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : Int.fract x = 0
  · obtain ⟨m, rfl⟩ : ∃ m : ℤ, (m : ℝ) = x := ⟨⌊x⌋, by linarith [Int.fract_add_floor x]⟩
    have hzero : tent h t₀ =ᶠ[𝓝 (m : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (show (m : ℝ) - 1 / 16 < m by linarith)
        (show (m : ℝ) < m + 1 / 16 by linarith)] with y hy
      apply tent_eq_zero_of_notMem h t₀ y hh ht1 ht2
      simp only [Set.mem_Icc, not_and_or, not_le]
      rcases le_or_gt (m : ℝ) y with hmy | hmy
      · left
        have hfl : ⌊y⌋ = m := Int.floor_eq_iff.mpr ⟨hmy, by linarith [hy.2]⟩
        simp only [Int.fract, hfl]; linarith [hy.2]
      · right
        have hfl : ⌊y⌋ = m - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hy.1], by push_cast; linarith⟩
        simp only [Int.fract, hfl]; push_cast; linarith [hy.1]
    exact continuousAt_const.congr hzero.symm
  · have hcf : ContinuousAt Int.fract x := by
      have hgt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun heq =>
        hx (by rw [← heq, Int.fract_intCast])
      have hlt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
      have heq : Int.fract =ᶠ[𝓝 x] fun y => y - (⌊x⌋ : ℝ) := by
        filter_upwards [Ioo_mem_nhds hgt hlt] with y hy
        have hfl : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
        simp [Int.fract, hfl]
      exact (continuousAt_id.sub continuousAt_const).congr heq.symm
    exact continuousAt_const.max (continuousAt_const.sub (((hcf.sub continuousAt_const).abs).div_const h))

private noncomputable def tentHat (h : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then h else (1 - Real.cos (2 * Real.pi * (n : ℝ) * h)) / (2 * Real.pi ^ 2 * (n : ℝ) ^ 2 * h)

private lemma tentHat_pos (h : ℝ) (hh : 0 < h) (n : ℤ) (hn : |2 * Real.pi * (n : ℝ) * h| < 2 * Real.pi) :
    0 < tentHat h n := by
  unfold tentHat
  by_cases h0 : n = 0
  · simp [h0, hh]
  · simp only [h0, ↓reduceIte]
    have hden : 0 < 2 * Real.pi ^ 2 * (n : ℝ) ^ 2 * h := by
      have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
      positivity
    refine div_pos ?_ hden
    have hne : 2 * Real.pi * (n : ℝ) * h ≠ 0 := by
      have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hn') hh.ne'
    have hlt1 : Real.cos (2 * Real.pi * (n : ℝ) * h) < 1 := by
      by_contra hge
      push Not at hge
      have hcos1 : Real.cos (2 * Real.pi * (n : ℝ) * h) = 1 := le_antisymm (Real.cos_le_one _) hge
      rw [Real.cos_eq_one_iff] at hcos1
      obtain ⟨k, hk⟩ := hcos1
      have hk0 : k = 0 := by
        have hlt : |(k : ℝ)| < 1 := by
          have : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by rw [hk]; exact hn
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at this
          nlinarith [Real.pi_pos]
        have : |k| < 1 := by exact_mod_cast hlt
        rw [abs_lt] at this
        omega
      subst hk0
      rw [Int.cast_zero, zero_mul] at hk
      exact hne hk.symm
    linarith

private lemma tentHat_nonneg (h : ℝ) (hh : 0 < h) (n : ℤ) : 0 ≤ tentHat h n := by
  unfold tentHat
  by_cases h0 : n = 0
  · simp [h0, hh.le]
  · simp only [h0, ↓reduceIte]
    exact div_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * (n : ℝ) * h)]) (by positivity)

private lemma summable_tentHat (h : ℝ) (hh : 0 < h) :
    Summable (fun n : ℤ => ‖(tentHat h n : ℂ)‖) := by
  have hnat : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by
    exact (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
  have hint : Summable (fun n : ℤ => if n = 0 then h else (Real.pi ^ 2 * h)⁻¹ * ((n.natAbs : ℝ) ^ 2)⁻¹) := by
    have h1 : Summable (fun n : ℤ => (Real.pi ^ 2 * h)⁻¹ * ((n.natAbs : ℝ) ^ 2)⁻¹) := by
      refine Summable.mul_left _ ?_
      rw [summable_int_iff_summable_nat_and_neg]
      constructor
      · simp [hnat]
      · simp [hnat]
    refine h1.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
    simp only [Set.mem_ofPred_eq] at hn
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    exact hn (by simp [hne])
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hint
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tentHat_nonneg h hh n)]
  unfold tentHat
  by_cases h0 : n = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hcos : 1 - Real.cos (2 * Real.pi * (n : ℝ) * h) ≤ 2 := by
      linarith [Real.neg_one_le_cos (2 * Real.pi * (n : ℝ) * h)]
    have hsq : ((n.natAbs : ℝ) ^ 2) = (n : ℝ) ^ 2 := by
      have h1 : ((n.natAbs : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
        exact_mod_cast Int.natAbs_sq n
      rwa [Int.cast_natCast] at h1
    rw [hsq]
    have hden : 0 < 2 * Real.pi ^ 2 * (n : ℝ) ^ 2 * h := by
      have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
      positivity
    calc (1 - Real.cos (2 * Real.pi * (n : ℝ) * h)) / (2 * Real.pi ^ 2 * (n : ℝ) ^ 2 * h)
        ≤ 2 / (2 * Real.pi ^ 2 * (n : ℝ) ^ 2 * h) := by gcongr
      _ = (Real.pi ^ 2 * h)⁻¹ * ((n : ℝ) ^ 2)⁻¹ := by
          have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
          field_simp [Real.pi_ne_zero, hh.ne', hn']

private lemma integral_tent_eChar (h t₀ : ℝ) (hh : 0 < h)
    (ht1 : 1 / 16 + h ≤ t₀) (ht2 : t₀ + h ≤ 3 / 16) (n : ℤ) :
    ∫ t in (0 : ℝ)..1, (tent h t₀ t : ℂ) * eChar (-(n : ℝ)) t =
      eChar (-(n : ℝ)) t₀ * (tentHat h n : ℂ) := by
  -- Restrict to [t₀ - h, t₀ + h] ⊂ (0, 1)
  have ha0 : 0 ≤ t₀ - h := by linarith
  have hb1 : t₀ + h ≤ 1 := by linarith
  have hab : t₀ - h ≤ t₀ + h := by linarith
  have hcont_f : Continuous (fun t : ℝ => (tent h t₀ t : ℂ) * eChar (-(n : ℝ)) t) :=
    (Complex.continuous_ofReal.comp (tent_continuous h t₀ hh ht1 ht2)).mul (continuous_eChar_right _)
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_f.intervalIntegrable (μ := volume) 0 (t₀ - h)) (hcont_f.intervalIntegrable (μ := volume) (t₀ - h) 1)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_f.intervalIntegrable (μ := volume) (t₀ - h) (t₀ + h)) (hcont_f.intervalIntegrable (μ := volume) (t₀ + h) 1)
  have hzero_left : ∫ t in (0 : ℝ)..(t₀ - h), (tent h t₀ t : ℂ) * eChar (-(n : ℝ)) t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) (fun t ht => by
      rw [Set.uIcc_of_le ha0] at ht
      have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1, by linarith [ht.2]⟩
      have htent0 : tent h t₀ t = 0 := by
        unfold tent; rw [hfr, max_eq_left_iff]
        have : h ≤ |t - t₀| := by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
        linarith [(one_le_div hh).mpr this]
      simp [htent0]), intervalIntegral.integral_zero]
  have hzero_right : ∫ t in (t₀ + h)..1, (tent h t₀ t : ℂ) * eChar (-(n : ℝ)) t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) (fun t ht => by
      rw [Set.uIcc_of_le hb1] at ht
      by_cases ht1' : t = 1
      · subst ht1'
        have : tent h t₀ 1 = 0 := tent_eq_zero_of_notMem h t₀ 1 hh ht1 ht2 (by simp)
        simp [this]
      · have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 ht1'⟩
        have htent0 : tent h t₀ t = 0 := by
          unfold tent; rw [hfr, max_eq_left_iff]
          have : h ≤ |t - t₀| := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
          linarith [(one_le_div hh).mpr this]
        simp [htent0]), intervalIntegral.integral_zero]
  have hmid_eq : ∫ t in (0 : ℝ)..1, (tent h t₀ t : ℂ) * eChar (-(n : ℝ)) t =
      ∫ t in (t₀ - h)..(t₀ + h), (tent h t₀ t : ℂ) * eChar (-(n : ℝ)) t := by
    rw [← hs1, hzero_left, zero_add, ← hs2, hzero_right, add_zero]
  rw [hmid_eq]
  have hchg : ∫ t in (t₀ - h)..(t₀ + h), (tent h t₀ t : ℂ) * eChar (-(n : ℝ)) t =
      eChar (-(n : ℝ)) t₀ * ∫ s in (-h)..h, ((1 - |s| / h : ℝ) : ℂ) * eChar (-(n : ℝ)) s := by
    have hshift := intervalIntegral.integral_comp_add_left
      (fun t => (tent h t₀ t : ℂ) * eChar (-(n : ℝ)) t) t₀ (a := -h) (b := h)
    have h1 : t₀ + -h = t₀ - h := by ring
    rw [h1] at hshift
    rw [← hshift, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by linarith)] at hs
    have hfr : Int.fract (t₀ + s) = t₀ + s :=
      Int.fract_eq_self.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have htent : tent h t₀ (t₀ + s) = 1 - |s| / h := by
      unfold tent
      rw [hfr, add_sub_cancel_left, max_eq_right_iff]
      have : |s| / h ≤ 1 := (div_le_one hh).mpr (abs_le.mpr hs)
      linarith
    rw [htent, eChar_add_right]
    ring
  rw [hchg]
  congr 1
  -- Split ∫_{-h}^h into ∫_{-h}^0 + ∫_0^h = 2 ∫_0^h (1 - s/h) cos(2π n s)
  have hcont_s : Continuous (fun s : ℝ => ((1 - |s| / h : ℝ) : ℂ) * eChar (-(n : ℝ)) s) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const h))).mul
      (continuous_eChar_right _)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_s.intervalIntegrable (μ := volume) (-h) 0) (hcont_s.intervalIntegrable (μ := volume) 0 h)]
  have hneg_side : ∫ s in (-h)..0, ((1 - |s| / h : ℝ) : ℂ) * eChar (-(n : ℝ)) s =
      ∫ s in (0 : ℝ)..h, ((1 - s / h : ℝ) : ℂ) * eChar (n : ℝ) s := by
    have h1 := intervalIntegral.integral_comp_neg
      (fun s : ℝ => ((1 - |s| / h : ℝ) : ℂ) * eChar (-(n : ℝ)) s) (a := (0 : ℝ)) (b := h)
    simp only [neg_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hh.le] at hs
    rw [abs_neg, abs_of_nonneg hs.1]
    congr 1; unfold eChar; congr 1; push_cast; ring
  have hpos_side : ∫ s in (0 : ℝ)..h, ((1 - |s| / h : ℝ) : ℂ) * eChar (-(n : ℝ)) s =
      ∫ s in (0 : ℝ)..h, ((1 - s / h : ℝ) : ℂ) * eChar (-(n : ℝ)) s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hh.le] at hs
    rw [abs_of_nonneg hs.1]
  have hcont1 : Continuous (fun s : ℝ => ((1 - s / h : ℝ) : ℂ) * eChar (n : ℝ) s) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.div_const h))).mul
      (continuous_eChar_right _)
  have hcont2 : Continuous (fun s : ℝ => ((1 - s / h : ℝ) : ℂ) * eChar (-(n : ℝ)) s) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.div_const h))).mul
      (continuous_eChar_right _)
  rw [hneg_side, hpos_side, ← intervalIntegral.integral_add
    (hcont1.intervalIntegrable (μ := volume) 0 h) (hcont2.intervalIntegrable (μ := volume) 0 h)]
  have hcos_eq : ∀ s : ℝ, ((1 - s / h : ℝ) : ℂ) * eChar (n : ℝ) s +
      ((1 - s / h : ℝ) : ℂ) * eChar (-(n : ℝ)) s =
      ((2 * (1 - s / h) * Real.cos (2 * Real.pi * (n : ℝ) * s) : ℝ) : ℂ) := by
    intro s
    have hadd : eChar (n : ℝ) s + eChar (-(n : ℝ)) s =
        ((2 * Real.cos (2 * Real.pi * (n : ℝ) * s) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      unfold eChar
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) * s : ℝ) : ℂ) =
          ((2 * Real.pi * (n : ℝ) * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-(n : ℝ) * s : ℝ) : ℂ) =
          -((2 * Real.pi * (n : ℝ) * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2]; ring
    calc ((1 - s / h : ℝ) : ℂ) * eChar (n : ℝ) s + ((1 - s / h : ℝ) : ℂ) * eChar (-(n : ℝ)) s
        = ((1 - s / h : ℝ) : ℂ) * (eChar (n : ℝ) s + eChar (-(n : ℝ)) s) := by ring
      _ = ((1 - s / h : ℝ) : ℂ) * ((2 * Real.cos (2 * Real.pi * (n : ℝ) * s) : ℝ) : ℂ) := by rw [hadd]
      _ = _ := by push_cast; ring
  simp_rw [hcos_eq]
  rw [intervalIntegral.integral_ofReal]
  congr 1
  unfold tentHat
  by_cases h0 : n = 0
  · subst h0
    simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun x : ℝ => 2 * x - x ^ 2 / h) (2 * (1 - s / h)) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ => 2 * x - x ^ 2 / h) (2 * 1 - ((2 : ℕ) * s ^ (2 - 1)) / h) s :=
        ((hasDerivAt_id s).const_mul 2).sub ((hasDerivAt_pow 2 s).div_const h)
      have heq : 2 * 1 - ((2 : ℕ) * s ^ (2 - 1)) / h = 2 * (1 - s / h) := by norm_num; ring
      rwa [heq] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun s : ℝ => 2 * (1 - s / h)).intervalIntegrable (μ := volume) 0 h)]
    field_simp [hh.ne']; ring
  · simp only [h0, ↓reduceIte]
    set α : ℝ := 2 * Real.pi * (n : ℝ)
    have hα : α ≠ 0 := by
      have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hn'
    let F : ℝ → ℝ := fun s => 2 * ((1 - s / h) * Real.sin (α * s) / α - Real.cos (α * s) / (h * α ^ 2))
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) h,
        HasDerivAt F (2 * (1 - s / h) * Real.cos (α * s)) s := by
      intro s _
      have hd1 : HasDerivAt (fun x : ℝ => 1 - x / h) (0 - 1 / h) s :=
        (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).div_const h)
      have hd2 : HasDerivAt (fun x : ℝ => Real.sin (α * x)) (Real.cos (α * s) * (α * 1)) s :=
        (Real.hasDerivAt_sin (α * s)).comp s ((hasDerivAt_id s).const_mul α)
      have hd3 : HasDerivAt (fun x : ℝ => Real.cos (α * x)) (-Real.sin (α * s) * (α * 1)) s :=
        (Real.hasDerivAt_cos (α * s)).comp s ((hasDerivAt_id s).const_mul α)
      have hd : HasDerivAt F
          (2 * ((((0 - 1 / h) * Real.sin (α * s) + (1 - s / h) * (Real.cos (α * s) * (α * 1))) / α) -
            ((-Real.sin (α * s) * (α * 1)) / (h * α ^ 2)))) s :=
        (((hd1.mul hd2).div_const α).sub (hd3.div_const (h * α ^ 2))).const_mul 2
      have heq : 2 * ((((0 - 1 / h) * Real.sin (α * s) + (1 - s / h) * (Real.cos (α * s) * (α * 1))) / α) -
            ((-Real.sin (α * s) * (α * 1)) / (h * α ^ 2))) = 2 * (1 - s / h) * Real.cos (α * s) := by
        field_simp [hα, hh.ne']; ring
      rwa [heq] at hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun s : ℝ => 2 * (1 - s / h) * Real.cos (α * s)).intervalIntegrable (μ := volume) 0 h)]
    simp only [F, div_self hh.ne', sub_self, zero_mul, zero_div, zero_sub, mul_zero,
      Real.sin_zero, Real.cos_zero]
    simp only [α]
    have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
    field_simp [Real.pi_ne_zero, hh.ne', hn']
    ring

private lemma exists_prescribed_factor (δ η : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ (l : ℕ) (g : ℝ → ℂ) (p : ℝ) (a : ℤ → ℂ),
      1 ≤ l ∧ 0 < p ∧ p < 1 ∧
      Continuous g ∧ Function.Periodic g 1 ∧
      (∀ t : ℝ, Int.fract t ∉ Set.Icc (1 / 16 : ℝ) (3 / 16) → g t = 0) ∧
      (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 = 1) ∧
      (∀ n : ℤ, a n = ∫ t in (0 : ℝ)..1, g t * eChar (-(n : ℝ)) t) ∧
      Summable (fun n : ℤ => ‖a n‖) ∧
      (∀ t : ℝ, HasSum (fun n : ℤ => a n * eChar (n : ℝ) t) (g t)) ∧
      (∀ n : ℤ, |n| ≤ (l : ℤ) → a n = (Real.sqrt p : ℂ) * dirichletCoeff l n) ∧
      (∀ n : ℤ, (l : ℤ) < |n| → |n| ≤ ((2 * l + 2 : ℕ) : ℤ) → a n = 0) ∧
      (p * (1 - η) < ∫ t in (9 / 16 - δ / 64)..(9 / 16 + δ / 64),
        ‖∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), a n * eChar (n : ℝ) t‖ ^ 2) := by
  obtain ⟨l, hl1, hdir⟩ := dirichletPoly_concentrated δ η hδ hδ1 hη
  let L : ℕ := 2 * l + 2
  let M : ℕ := 2 * L + 1
  have hM_pos : 0 < M := by positivity
  let h : ℝ := 1 / (128 * ((L : ℝ) + 1))
  have hh : 0 < h := by positivity
  have hh_le : h ≤ 1 / 128 := by
    unfold h
    have : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith
    have : 128 ≤ 128 * ((L : ℝ) + 1) := by linarith
    exact one_div_le_one_div_of_le (by norm_num) this
  let pts : Fin M → ℝ := fun k => 1 / 8 + (k.val : ℝ) / (32 * (M : ℝ))
  have hpts_lo : ∀ k : Fin M, 1 / 16 + h ≤ pts k := fun k => by
    dsimp only [pts]
    have hk : 0 ≤ (k.val : ℝ) / (32 * (M : ℝ)) := by positivity
    linarith
  have hpts_hi : ∀ k : Fin M, pts k + h ≤ 3 / 16 := fun k => by
    dsimp only [pts]
    have hk : (k.val : ℝ) < (M : ℝ) := Nat.cast_lt.mpr k.isLt
    have hdiv : (k.val : ℝ) / (32 * (M : ℝ)) < 1 / 32 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  let freq : Fin M → ℤ := fun i => (i.val : ℤ) - (L : ℤ)
  -- Vandermonde matrix A i k = tentHat h (freq i) * eChar (-freq i) (pts k)
  let z : Fin M → ℂ := fun k => eChar (-1) (pts k)
  have hz_inj : Function.Injective z := by
    intro j k hjk
    unfold z eChar at hjk
    rw [Complex.exp_eq_exp_iff_exists_int] at hjk
    obtain ⟨m, hm⟩ := hjk
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have heq : (-(pts j) : ℂ) = -(pts k) + (m : ℂ) := by
      apply mul_left_cancel₀ hpi
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * (((-1 : ℝ) * pts j : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (-(pts j) : ℂ) := by push_cast; ring
      have h2 : 2 * (Real.pi : ℂ) * Complex.I * (((-1 : ℝ) * pts k : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) =
          2 * (Real.pi : ℂ) * Complex.I * (-(pts k) + (m : ℂ)) := by push_cast; ring
      rw [← h1, ← h2]; exact hm
    have hreal : pts k - pts j = (m : ℝ) := by
      have := Complex.ofReal_injective (show ((pts k - pts j : ℝ) : ℂ) = ((m : ℝ) : ℂ) by
        push_cast; linear_combination heq)
      exact this
    have hlt1 : |pts k - pts j| < 1 := by
      have h1 := hpts_lo j; have h2 := hpts_hi j
      have h3 := hpts_lo k; have h4 := hpts_hi k
      rw [abs_lt]; constructor <;> linarith
    have hm0 : m = 0 := by
      have : |(m : ℝ)| < 1 := by rwa [← hreal]
      have : |m| < 1 := by exact_mod_cast this
      rw [abs_lt] at this
      omega
    subst hm0
    have hpts_eq : pts j = pts k := by simp at hreal; linarith
    have hval : (j.val : ℝ) = (k.val : ℝ) := by
      unfold pts at hpts_eq
      have hM' : (32 * (M : ℝ)) ≠ 0 := by positivity
      have : (j.val : ℝ) / (32 * (M : ℝ)) = (k.val : ℝ) / (32 * (M : ℝ)) := by linarith
      exact (div_left_inj' hM').mp this
    exact Fin.ext (Nat.cast_injective hval)
  let dRow : Fin M → ℂ := fun i => (tentHat h (freq i) : ℂ)
  let dCol : Fin M → ℂ := fun k => eChar (L : ℝ) (pts k)
  let A : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.diagonal dRow * (Matrix.vandermonde z)ᵀ * Matrix.diagonal dCol
  have hA_entry : ∀ i k : Fin M, A i k = (tentHat h (freq i) : ℂ) * eChar (-(freq i : ℝ)) (pts k) := by
    intro i k
    simp only [A, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
      Matrix.vandermonde_apply, dRow, dCol, z]
    rw [mul_assoc]
    congr 1
    have hpow : ∀ r : ℕ, (eChar (-1) (pts k)) ^ r = eChar (-(r : ℝ)) (pts k) := by
      intro r
      induction r with
      | zero => simp [eChar_zero_left]
      | succ r' ih =>
        rw [pow_succ, ih, ← eChar_add_left]
        congr 1; push_cast; ring
    rw [hpow i.val, ← eChar_add_left]
    congr 1; simp only [freq]; push_cast; ring
  have hA_det_ne : A.det ≠ 0 := by
    simp only [A, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · rw [Finset.prod_ne_zero_iff]
      intro i _
      simp only [dRow]
      refine Complex.ofReal_ne_zero.mpr (ne_of_gt (tentHat_pos h hh (freq i) ?_))
      have hfi : |(freq i : ℝ)| ≤ (L : ℝ) := by
        have h1 : |freq i| ≤ (L : ℤ) := by
          simp only [freq]; rw [abs_le]; constructor <;> omega
        exact_mod_cast h1
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hh]
      have hmul : (L : ℝ) * h < 1 := by
        unfold h
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
      have h1 : |(freq i : ℝ)| * h ≤ (L : ℝ) * h := mul_le_mul_of_nonneg_right hfi hh.le
      have h2 : 2 * Real.pi * |(freq i : ℝ)| * h = (2 * Real.pi) * (|(freq i : ℝ)| * h) := by ring
      rw [h2]
      nlinarith [Real.pi_pos]
    · exact Matrix.det_vandermonde_ne_zero_iff.mpr hz_inj
    · rw [Finset.prod_ne_zero_iff]
      intro k _
      exact Complex.exp_ne_zero _
  let y : Fin M → ℂ := fun i => dirichletCoeff l (freq i)
  let c : Fin M → ℂ := A⁻¹.mulVec y
  have hAc : A.mulVec c = y := by
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_det_ne
    simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  let u : ℝ → ℂ := fun t => ∑ k : Fin M, c k * (tent h (pts k) t : ℂ)
  have hu_cont : Continuous u :=
    continuous_finsetSum _ fun k _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (tent_continuous h (pts k) hh (hpts_lo k) (hpts_hi k)))
  have hu_per : Function.Periodic u 1 := fun t => by
    unfold u; refine Finset.sum_congr rfl fun k _ => ?_; rw [tent_periodic]
  have hu_supp : ∀ t : ℝ, Int.fract t ∉ Set.Icc (1 / 16 : ℝ) (3 / 16) → u t = 0 := fun t ht => by
    unfold u
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [tent_eq_zero_of_notMem h (pts k) t hh (hpts_lo k) (hpts_hi k) ht]; simp
  let uhat : ℤ → ℂ := fun n => ∫ t in (0 : ℝ)..1, u t * eChar (-(n : ℝ)) t
  have huhat_eq : ∀ n : ℤ, uhat n = (tentHat h n : ℂ) * ∑ k : Fin M, c k * eChar (-(n : ℝ)) (pts k) := by
    intro n
    unfold uhat u
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum
      (f := fun k t => c k * ((tent h (pts k) t : ℂ) * eChar (-(n : ℝ)) t))
      (fun k _ => (continuous_const.mul ((Complex.continuous_ofReal.comp
        (tent_continuous h (pts k) hh (hpts_lo k) (hpts_hi k))).mul (continuous_eChar_right _))).intervalIntegrable (μ := volume) 0 1)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_tent_eChar h (pts k) hh (hpts_lo k) (hpts_hi k) n]
    ring
  have huhat_match : ∀ n : ℤ, |n| ≤ (L : ℤ) → uhat n = dirichletCoeff l n := by
    intro n hn
    rw [abs_le] at hn
    have hidx : (n + (L : ℤ)).toNat < M := by omega
    let i : Fin M := ⟨(n + (L : ℤ)).toNat, hidx⟩
    have hfi : freq i = n := by simp only [freq, i]; omega
    have hi_eq := congrFun hAc i
    simp only [Matrix.mulVec, dotProduct, y, hfi] at hi_eq
    rw [← hi_eq, huhat_eq n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hA_entry i k, hfi]; ring
  have huhat_summable : Summable (fun n : ℤ => ‖uhat n‖) := by
    have hC : 0 ≤ ∑ k : Fin M, ‖c k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_tentHat h hh).mul_right (∑ k : Fin M, ‖c k‖))
    rw [huhat_eq n, norm_mul]
    gcongr
    calc ‖∑ k : Fin M, c k * eChar (-(n : ℝ)) (pts k)‖
        ≤ ∑ k : Fin M, ‖c k * eChar (-(n : ℝ)) (pts k)‖ := norm_sum_le _ _
      _ = ∑ k : Fin M, ‖c k‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_eChar, mul_one]
  -- Lift u to C(AddCircle 1, ℂ) to get pointwise Fourier series + Parseval
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let uCirc : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 u, AddCircle.liftIco_continuous
      (by simpa [zero_add] using (hu_per 0).symm) hu_cont.continuousOn⟩
  have huCirc_apply : ∀ t : ℝ, uCirc (t : AddCircle (1 : ℝ)) = u t := by
    intro t
    have h1 : (t : AddCircle (1 : ℝ)) = ((Int.fract t : ℝ) : AddCircle (1 : ℝ)) := by
      refine QuotientAddGroup.eq.mpr ⟨-⌊t⌋, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_neg, mul_one, Int.fract]
      ring
    rw [h1]
    change AddCircle.liftIco (1 : ℝ) 0 u ((Int.fract t : ℝ) : AddCircle (1 : ℝ)) = u t
    rw [AddCircle.liftIco_coe_apply (by simp [Int.fract_nonneg, Int.fract_lt_one])]
    have hper_int : ∀ m : ℤ, u (Int.fract t + m) = u (Int.fract t) := fun m => by
      simpa using hu_per.int_mul m (Int.fract t)
    have h2 := hper_int ⌊t⌋
    rw [Int.fract_add_floor] at h2
    exact h2.symm
  have huCirc_coeff : ∀ n : ℤ, fourierCoeff uCirc n = uhat n := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, div_one, one_smul]
    unfold uhat
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [huCirc_apply, smul_eq_mul, fourier_coe_apply]
    have hchar : Complex.exp (2 * Real.pi * Complex.I * (-n : ℤ) * t / (1 : ℝ)) = eChar (-(n : ℝ)) t := by
      unfold eChar; congr 1; push_cast; ring
    rw [hchar, mul_comm]
  have hu_hasSum : ∀ t : ℝ, HasSum (fun n : ℤ => uhat n * eChar (n : ℝ) t) (u t) := by
    intro t
    have hsum_c : Summable (fourierCoeff uCirc) := by
      have : fourierCoeff uCirc = uhat := funext huCirc_coeff
      rw [this]
      exact huhat_summable.of_norm
    have hs := has_pointwise_sum_fourier_series_of_summable (f := uCirc) hsum_c (t : AddCircle (1 : ℝ))
    rw [huCirc_apply] at hs
    refine hs.congr_fun fun n => ?_
    rw [huCirc_coeff, smul_eq_mul, fourier_coe_apply]
    congr 1; unfold eChar; congr 1; push_cast; ring
  -- Parseval on [0, 1] gives ∫_0^1 ‖u‖² = ∑' n, ‖uhat n‖² > 1
  have hu_parseval : HasSum (fun n : ℤ => ‖uhat n‖ ^ 2) (∫ t in (0 : ℝ)..1, ‖u t‖ ^ 2) := by
    have hu_memLp : MemLp u 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont.continuousOn
      refine MemLp.of_bound hu_cont.aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hC x (Set.Ioc_subset_Icc_self hx)
    have hp := hasSum_sq_fourierCoeffOn (a := (0 : ℝ)) (b := 1) (hab := by norm_num) (f := u) hu_memLp
    have hcoeff : ∀ n : ℤ, fourierCoeffOn (by norm_num : (0 : ℝ) < 1) u n = uhat n := by
      intro n
      rw [fourierCoeffOn_eq_integral]
      simp only [sub_zero, div_one, one_smul]
      unfold uhat
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [smul_eq_mul, fourier_coe_apply]
      have hchar : Complex.exp (2 * Real.pi * Complex.I * (-n : ℤ) * t / ((1 - 0 : ℝ) : ℂ)) =
          eChar (-(n : ℝ)) t := by
        unfold eChar; congr 1; push_cast; ring
      rw [hchar, mul_comm]
    simp_rw [hcoeff] at hp
    simpa [sub_zero, div_one, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hp
  have hu_fin_one : ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), ‖uhat n‖ ^ 2 = 1 := by
    have h1 : ∀ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), ‖uhat n‖ ^ 2 = (2 * (l : ℝ) + 1)⁻¹ := by
      intro n hn
      have habs : |n| ≤ (l : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hn)
      rw [huhat_match n (by omega)]
      simp only [dirichletCoeff, habs, ↓reduceIte, norm_mul, norm_eChar, mul_one,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (l : ℝ) + 1)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Int.card_Icc]
    have hcard : ((l : ℤ) + 1 - -(l : ℤ)).toNat = 2 * l + 1 := by omega
    rw [hcard, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have hu_norm_gt_one : 1 < ∫ t in (0 : ℝ)..1, ‖u t‖ ^ 2 := by
    have hsum_ge : 1 ≤ ∫ t in (0 : ℝ)..1, ‖u t‖ ^ 2 := by
      conv_lhs => rw [← hu_fin_one]
      exact sum_le_hasSum _ (fun _ _ => sq_nonneg _) hu_parseval
    refine lt_of_le_of_ne hsum_ge ?_
    intro heq
    have hrest : ∀ n : ℤ, n ∉ Finset.Icc (-(l : ℤ)) (l : ℤ) → uhat n = 0 := by
      intro n hn
      have hle := sum_le_hasSum (insert n (Finset.Icc (-(l : ℤ)) (l : ℤ)))
        (fun _ _ => sq_nonneg _) hu_parseval
      rw [Finset.sum_insert hn, hu_fin_one, ← heq] at hle
      have hsq0 : ‖uhat n‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    -- Then u = dirichletPoly l everywhere, contradicting u = 0 on V while ∫_V ‖dirichletPoly l‖² > 1 - η > 0!
    have hu_eq_dir : ∀ t : ℝ, u t = dirichletPoly l t := by
      intro t
      have hhs := hu_hasSum t
      have hfin_hs : HasSum (fun n : ℤ => uhat n * eChar (n : ℝ) t)
          (∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), uhat n * eChar (n : ℝ) t) :=
        hasSum_sum_of_ne_finset_zero fun n hn => by rw [hrest n hn, zero_mul]
      rw [hhs.unique hfin_hs]
      unfold dirichletPoly
      refine Finset.sum_congr rfl fun n hn => ?_
      have habs : |n| ≤ (l : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hn)
      rw [huhat_match n (by omega)]
    have hV_zero : ∫ t in (9 / 16 - δ / 64)..(9 / 16 + δ / 64), ‖dirichletPoly l t‖ ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => by
        rw [Set.uIcc_of_le (by linarith)] at ht
        have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hu0 : u t = 0 := hu_supp t (by rw [hfr]; simp only [Set.mem_Icc, not_and_or, not_le]; right; linarith [ht.1])
        rw [← hu_eq_dir t, hu0]; simp), intervalIntegral.integral_zero]
    linarith
  let N2 : ℝ := ∫ t in (0 : ℝ)..1, ‖u t‖ ^ 2
  have hN2_pos : 0 < N2 := by linarith
  let p : ℝ := N2⁻¹
  have hp_pos : 0 < p := inv_pos.mpr hN2_pos
  have hp_lt1 : p < 1 := inv_lt_one_of_one_lt₀ hu_norm_gt_one
  let g : ℝ → ℂ := fun t => (Real.sqrt p : ℂ) * u t
  let a : ℤ → ℂ := fun n => (Real.sqrt p : ℂ) * uhat n
  refine ⟨l, g, p, a, hl1, hp_pos, hp_lt1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul hu_cont
  · intro t; simp only [g, hu_per t]
  · intro t ht; simp only [g, hu_supp t ht, mul_zero]
  · have hsq : ∀ t : ℝ, ‖g t‖ ^ 2 = p * ‖u t‖ ^ 2 := fun t => by
      simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg p), mul_pow, Real.sq_sqrt hp_pos.le]
    simp_rw [hsq]
    rw [intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ hN2_pos.ne'
  · intro n
    simp only [a, g, uhat, mul_assoc, intervalIntegral.integral_const_mul]
  · have hnorm : ∀ n : ℤ, ‖a n‖ = Real.sqrt p * ‖uhat n‖ := fun n => by
      simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg p)]
    simp_rw [hnorm]
    exact huhat_summable.mul_left _
  · intro t
    have h1 := (hu_hasSum t).mul_left (Real.sqrt p : ℂ)
    simpa only [a, g, mul_assoc] using h1
  · intro n hn
    simp only [a, huhat_match n (by omega)]
  · intro n hn1 hn2
    simp only [a, huhat_match n hn2, dirichletCoeff, show ¬ |n| ≤ (l : ℤ) by omega, ↓reduceIte, mul_zero]
  · have hsum_eq : ∀ t : ℝ,
        ‖∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), a n * eChar (n : ℝ) t‖ ^ 2 =
        p * ‖dirichletPoly l t‖ ^ 2 := by
      intro t
      have h1 : ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), a n * eChar (n : ℝ) t =
          (Real.sqrt p : ℂ) * dirichletPoly l t := by
        unfold dirichletPoly
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have habs : |n| ≤ (l : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hn)
        simp only [a, huhat_match n (by omega), mul_assoc]
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg p), mul_pow, Real.sq_sqrt hp_pos.le]
    simp_rw [hsum_eq]
    rw [intervalIntegral.integral_const_mul]
    exact mul_lt_mul_of_pos_left hdir hp_pos

/-! ### Section 3: Uncentered Hardy-Littlewood maximal function and spatial first-exit geometry -/

private noncomputable def maxHL (E : Set ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a < b) (_ : x ∈ Set.Ioo a b),
    volume (E ∩ Set.Ioo a b) / ENNReal.ofReal (b - a)

private lemma maxHL_le_one (E : Set ℝ) (x : ℝ) : maxHL E x ≤ 1 := by
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun _ => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
    (Or.inl ENNReal.ofReal_ne_top), one_mul]
  calc volume (E ∩ Set.Ioo a b) ≤ volume (Set.Ioo a b) := measure_mono Set.inter_subset_right
    _ = ENNReal.ofReal (b - a) := Real.volume_Ioo

private lemma maxHL_eq_one_of_isOpen {E : Set ℝ} (hE : IsOpen E) {x : ℝ} (hx : x ∈ E) :
    maxHL E x = 1 := by
  refine le_antisymm (maxHL_le_one E x) ?_
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hE x hx
  have hIoo : Set.Ioo (x - ε) (x + ε) ⊆ E := by
    intro y hy
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hab : x - ε < x + ε := by linarith
  have hxmem : x ∈ Set.Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
  calc (1 : ℝ≥0∞) = ENNReal.ofReal ((x + ε) - (x - ε)) / ENNReal.ofReal ((x + ε) - (x - ε)) := by
        rw [ENNReal.div_self (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top]
    _ = volume (E ∩ Set.Ioo (x - ε) (x + ε)) / ENNReal.ofReal ((x + ε) - (x - ε)) := by
        rw [Set.inter_eq_right.mpr hIoo, Real.volume_Ioo]
    _ ≤ maxHL E x := le_iSup_of_le (x - ε) (le_iSup_of_le (x + ε) (le_iSup_of_le hab (le_iSup_of_le hxmem le_rfl)))

private lemma maxHL_pos_of_isOpen_nonempty {E : Set ℝ} (hE : IsOpen E) (hne : E.Nonempty) (x : ℝ) :
    0 < maxHL E x := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hE y hy
  have hIoo : Set.Ioo (y - ε) (y + ε) ⊆ E := by
    intro z hz
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  let a : ℝ := min x (y - ε) - 1
  let b : ℝ := max x (y + ε) + 1
  have hab : a < b := by
    have h1 : a < x := by dsimp only [a]; linarith [min_le_left x (y - ε)]
    have h2 : x < b := by dsimp only [b]; linarith [le_max_left x (y + ε)]
    linarith
  have hxmem : x ∈ Set.Ioo a b :=
    ⟨by dsimp only [a]; linarith [min_le_left x (y - ε)],
     by dsimp only [b]; linarith [le_max_left x (y + ε)]⟩
  have hsub2 : Set.Ioo (y - ε) (y + ε) ⊆ E ∩ Set.Ioo a b := by
    intro z hz
    refine ⟨hIoo hz, ?_, ?_⟩
    · dsimp only [a]; linarith [min_le_right x (y - ε), hz.1]
    · dsimp only [b]; linarith [le_max_right x (y + ε), hz.2]
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * ε) / ENNReal.ofReal (b - a) := by
    exact ENNReal.div_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top
  calc (0 : ℝ≥0∞) < ENNReal.ofReal (2 * ε) / ENNReal.ofReal (b - a) := hpos
    _ = volume (Set.Ioo (y - ε) (y + ε)) / ENNReal.ofReal (b - a) := by
        rw [Real.volume_Ioo]; congr 2; ring
    _ ≤ volume (E ∩ Set.Ioo a b) / ENNReal.ofReal (b - a) := by gcongr
    _ ≤ maxHL E x := le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hxmem le_rfl)))

private lemma isOpen_maxHL_gt (E : Set ℝ) (t : ℝ≥0∞) :
    IsOpen {x : ℝ | t < maxHL E x} := by
  have heq : {x : ℝ | t < maxHL E x} =
      ⋃ (a : ℝ) (b : ℝ) (_ : a < b) (_ : t < volume (E ∩ Set.Ioo a b) / ENNReal.ofReal (b - a)),
        Set.Ioo a b := by
    ext x
    simp only [Set.mem_ofPred_eq, maxHL, lt_iSup_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨a, b, hab, hx, hlt⟩; exact ⟨a, b, hab, hlt, hx⟩
    · rintro ⟨a, b, hab, hlt, hx⟩; exact ⟨a, b, hab, hx, hlt⟩
  rw [heq]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => isOpen_Ioo

private lemma measurable_maxHL (E : Set ℝ) : Measurable (maxHL E) :=
  measurable_of_Ioi fun t => (isOpen_maxHL_gt E t).measurableSet

private lemma maxHL_mono {E₁ E₂ : Set ℝ} (h : E₁ ⊆ E₂) (x : ℝ) : maxHL E₁ x ≤ maxHL E₂ x := by
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hx => ?_
  calc volume (E₁ ∩ Set.Ioo a b) / ENNReal.ofReal (b - a)
      ≤ volume (E₂ ∩ Set.Ioo a b) / ENNReal.ofReal (b - a) := by gcongr
    _ ≤ maxHL E₂ x := le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hx le_rfl)))

private lemma maxHL_union_le (E₁ E₂ : Set ℝ) (x : ℝ) :
    maxHL (E₁ ∪ E₂) x ≤ maxHL E₁ x + maxHL E₂ x := by
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hx => ?_
  calc volume ((E₁ ∪ E₂) ∩ Set.Ioo a b) / ENNReal.ofReal (b - a)
      = volume ((E₁ ∩ Set.Ioo a b) ∪ (E₂ ∩ Set.Ioo a b)) / ENNReal.ofReal (b - a) := by
          rw [Set.union_inter_distrib_right]
    _ ≤ (volume (E₁ ∩ Set.Ioo a b) + volume (E₂ ∩ Set.Ioo a b)) / ENNReal.ofReal (b - a) := by
          gcongr; exact measure_union_le _ _
    _ = volume (E₁ ∩ Set.Ioo a b) / ENNReal.ofReal (b - a) +
        volume (E₂ ∩ Set.Ioo a b) / ENNReal.ofReal (b - a) := ENNReal.add_div
    _ ≤ maxHL E₁ x + maxHL E₂ x := by
          gcongr
          · exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hx le_rfl)))
          · exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hx le_rfl)))

private lemma maxHL_ge_Icc (E : Set ℝ) {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    volume (E ∩ Set.Icc a b) / ENNReal.ofReal (b - a) ≤ maxHL E x := by
  have hlen_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  rw [ENNReal.div_le_iff_le_mul (Or.inl hlen_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
  by_cases htop : maxHL E x = ⊤
  · rw [htop, ENNReal.top_mul hlen_pos.ne']; exact le_top
  · have hbound : ∀ ε : ℝ, 0 < ε →
        volume (E ∩ Set.Icc a b) ≤ maxHL E x * ENNReal.ofReal (b - a + 2 * ε) := by
      intro ε hε
      have hsub : Set.Icc a b ⊆ Set.Ioo (a - ε) (b + ε) := fun z hz =>
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hx' : x ∈ Set.Ioo (a - ε) (b + ε) := hsub hx
      have hab' : a - ε < b + ε := by linarith
      have hq : volume (E ∩ Set.Ioo (a - ε) (b + ε)) / ENNReal.ofReal ((b + ε) - (a - ε)) ≤ maxHL E x :=
        le_iSup_of_le (a - ε) (le_iSup_of_le (b + ε) (le_iSup_of_le hab' (le_iSup_of_le hx' le_rfl)))
      have hlen' : (b + ε) - (a - ε) = b - a + 2 * ε := by ring
      rw [hlen', ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr (by linarith)).ne')
        (Or.inl ENNReal.ofReal_ne_top)] at hq
      exact le_trans (measure_mono (Set.inter_subset_inter_right E hsub)) hq
    have hcont : Tendsto (fun ε : ℝ => maxHL E x * ENNReal.ofReal (b - a + 2 * ε)) (𝓝[>] 0)
        (𝓝 (maxHL E x * ENNReal.ofReal (b - a + 2 * 0))) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr htop)
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hc : Continuous (fun ε : ℝ => b - a + 2 * ε) := by fun_prop
      exact hc.continuousWithinAt
    simp only [mul_zero, add_zero] at hcont
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun ε hε => hbound ε hε)

private lemma maxHL_far_le {E : Set ℝ} {t₀ x d : ℝ} (hd : 0 < d)
    (hE : E ⊆ Set.Ioo t₀ (t₀ + 1)) (hdist : ∀ y ∈ Set.Ioo t₀ (t₀ + 1), d ≤ |x - y|) :
    maxHL E x ≤ ENNReal.ofReal (1 / d) := by
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hx => ?_
  by_cases hne : (E ∩ Set.Ioo a b).Nonempty
  · obtain ⟨y, hyE, hyI⟩ := hne
    have hxy : d < b - a := by
      have h1 : d ≤ |x - y| := hdist y (hE hyE)
      have h2 : |x - y| < b - a := by
        rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hyI.1, hyI.2]
      linarith
    have hvol : volume (E ∩ Set.Ioo a b) ≤ 1 := by
      calc volume (E ∩ Set.Ioo a b) ≤ volume (Set.Ioo t₀ (t₀ + 1)) :=
            measure_mono (Set.inter_subset_left.trans hE)
        _ = ENNReal.ofReal ((t₀ + 1) - t₀) := Real.volume_Ioo
        _ = 1 := by simp
    calc volume (E ∩ Set.Ioo a b) / ENNReal.ofReal (b - a)
        ≤ 1 / ENNReal.ofReal d := by
            gcongr
      _ = ENNReal.ofReal (1 / d) := by
            rw [one_div, one_div, ENNReal.ofReal_inv_of_pos hd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, ENNReal.zero_div]
    exact zero_le

/-! #### Spatial first-exit sets and maximal-density thinness (Lemma 3.1) -/

private def Iset : Set ℝ := Set.Icc (0 : ℝ) (1 / 4)

private def Vset (δ : ℝ) : Set ℝ := Set.Ioo (9 / 16 - δ / 64) (9 / 16 + δ / 64)

private def Fset {N : ℕ} (K : Fin N → ℕ) (j : ℕ) : Set ℝ :=
  {x : ℝ | ∀ k : Fin N, k.val < j → Int.fract ((K k : ℝ) * x) ∈ Iset}

private def Aset {N : ℕ} (δ : ℝ) (K : Fin N → ℕ) (j : Fin N) : Set ℝ :=
  {x : ℝ | x ∈ Fset K j.val ∧ Int.fract ((K j : ℝ) * x) ∈ Vset δ}

private def Eset {N : ℕ} (δ : ℝ) (K : Fin N → ℕ) (j : ℕ) : Set ℝ :=
  ⋃ (k : Fin N) (_ : k.val < j), Aset δ K k

private lemma Fset_anti {N : ℕ} (K : Fin N → ℕ) {i j : ℕ} (hij : i ≤ j) :
    Fset K j ⊆ Fset K i := fun _ hx k hk => hx k (lt_of_lt_of_le hk hij)

private lemma cell_in_F_prev {N : ℕ} (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (K : Fin N → ℕ) (hKpos : ∀ i, 1 ≤ K i)
    (hKdiv : ∀ i j : Fin N, i.val < j.val → 4 * K i ∣ K j)
    (j : Fin N) (m : ℤ) (hact : ∃ x ∈ Aset δ K j, ⌊(K j : ℝ) * x⌋ = m) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, (((m : ℝ) + t) / (K j : ℝ)) ∈ Fset K j.val := by
  obtain ⟨x₀, ⟨hx0F, hx0V⟩, hfl0⟩ := hact
  intro t ht k hk
  obtain ⟨r, hr⟩ := hKdiv k j hk
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, mul_zero] at hr
    have := hKpos j; omega
  have hKj_pos : (0 : ℝ) < (K j : ℝ) := by exact_mod_cast hKpos j
  have hKk_pos : (0 : ℝ) < (K k : ℝ) := by exact_mod_cast hKpos k
  have h4r_pos : (0 : ℤ) < (4 * r : ℕ) := by exact_mod_cast (show 0 < 4 * r by omega)
  have h4r_real : (0 : ℝ) < 4 * (r : ℝ) := by positivity
  let q : ℤ := m / ((4 * r : ℕ) : ℤ)
  let rem : ℤ := m % ((4 * r : ℕ) : ℤ)
  have hm_eq : m = ((4 * r : ℕ) : ℤ) * q + rem := (Int.mul_ediv_add_emod m _).symm
  have hrem_lo : 0 ≤ rem := Int.emod_nonneg m h4r_pos.ne'
  have hrem_hi : rem < ((4 * r : ℕ) : ℤ) := Int.emod_lt_of_pos m h4r_pos
  have hdiv_real : (K k : ℝ) / (K j : ℝ) = (4 * (r : ℝ))⁻¹ := by
    have hKj_eq : (K j : ℝ) = 4 * (K k : ℝ) * (r : ℝ) := by exact_mod_cast hr
    rw [hKj_eq]
    field_simp [hKk_pos.ne', (show (r : ℝ) ≠ 0 by positivity)]
  -- Compute K k * x₀ using x₀ = (m + t₀) / K j
  let t₀ : ℝ := Int.fract ((K j : ℝ) * x₀)
  have ht0_lo : 0 < t₀ := by
    have := hx0V.1; dsimp only [t₀]; linarith
  have ht0_hi : t₀ < 1 := Int.fract_lt_one _
  have hx0_eq : (K k : ℝ) * x₀ = (q : ℝ) + ((rem : ℝ) + t₀) / (4 * (r : ℝ)) := by
    have h1 : (K j : ℝ) * x₀ = (m : ℝ) + t₀ := by
      dsimp only [t₀]; rw [← hfl0, add_comm, Int.fract_add_floor]
    have h2 : (K k : ℝ) * x₀ = ((K k : ℝ) / (K j : ℝ)) * ((K j : ℝ) * x₀) := by
      field_simp [hKj_pos.ne']
    rw [h2, hdiv_real, h1]
    have hm_r : (m : ℝ) = 4 * (r : ℝ) * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hm_eq
    rw [hm_r]
    field_simp [h4r_real.ne']
    ring
  have hfrac0_lo : 0 ≤ ((rem : ℝ) + t₀) / (4 * (r : ℝ)) := by
    have : (0 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hrem_lo
    positivity
  have hfrac0_lt1 : ((rem : ℝ) + t₀) / (4 * (r : ℝ)) < 1 := by
    rw [div_lt_one h4r_real]
    have : rem ≤ ((4 * r : ℕ) : ℤ) - 1 := by omega
    have hrem_r : (rem : ℝ) ≤ 4 * (r : ℝ) - 1 := by exact_mod_cast this
    linarith
  have hfract0 : Int.fract ((K k : ℝ) * x₀) = ((rem : ℝ) + t₀) / (4 * (r : ℝ)) := by
    rw [hx0_eq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hfrac0_lo, hfrac0_lt1⟩]
  have hrem_lt_r : rem < (r : ℤ) := by
    have hle14 : ((rem : ℝ) + t₀) / (4 * (r : ℝ)) ≤ 1 / 4 := by
      rw [← hfract0]; exact (hx0F k hk).2
    have hmul : (rem : ℝ) + t₀ ≤ (r : ℝ) := by
      rw [div_le_div_iff₀ h4r_real (by norm_num)] at hle14; linarith
    have hlt : (rem : ℝ) < (r : ℝ) := by linarith
    exact_mod_cast hlt
  -- Now evaluate at ((m + t) / K j)
  have hval : (K k : ℝ) * (((m : ℝ) + t) / (K j : ℝ)) =
      (q : ℝ) + ((rem : ℝ) + t) / (4 * (r : ℝ)) := by
    have h1 : (K k : ℝ) * (((m : ℝ) + t) / (K j : ℝ)) =
        ((K k : ℝ) / (K j : ℝ)) * ((m : ℝ) + t) := by ring
    rw [h1, hdiv_real]
    have hm_r : (m : ℝ) = 4 * (r : ℝ) * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hm_eq
    rw [hm_r]
    field_simp [h4r_real.ne']
    ring
  have hrem_r_le : (rem : ℝ) ≤ (r : ℝ) - 1 := by
    have : rem ≤ (r : ℤ) - 1 := by omega
    exact_mod_cast this
  have hfrac_lo : 0 ≤ ((rem : ℝ) + t) / (4 * (r : ℝ)) := by
    have : (0 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hrem_lo
    have : 0 < t := ht.1
    positivity
  have hfrac_le14 : ((rem : ℝ) + t) / (4 * (r : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ h4r_real (by norm_num)]
    linarith [ht.2]
  have hfrac_lt1 : ((rem : ℝ) + t) / (4 * (r : ℝ)) < 1 := by linarith
  rw [hval, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hfrac_lo, hfrac_lt1⟩]
  exact ⟨hfrac_lo, hfrac_le14⟩

private lemma isOpen_Aset {N : ℕ} (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (K : Fin N → ℕ) (hKpos : ∀ i, 1 ≤ K i)
    (hKdiv : ∀ i j : Fin N, i.val < j.val → 4 * K i ∣ K j) (j : Fin N) :
    IsOpen (Aset δ K j) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  let m : ℤ := ⌊(K j : ℝ) * x⌋
  have hKj_pos : (0 : ℝ) < (K j : ℝ) := by exact_mod_cast hKpos j
  let U : Set ℝ := Set.Ioo (((m : ℝ) + (9 / 16 - δ / 64)) / (K j : ℝ))
    (((m : ℝ) + (9 / 16 + δ / 64)) / (K j : ℝ))
  refine ⟨U, ?_, isOpen_Ioo, ?_⟩
  · intro y hy
    let t : ℝ := (K j : ℝ) * y - (m : ℝ)
    have htV : t ∈ Vset δ := by
      constructor
      · dsimp only [t]; have := (div_lt_iff₀ hKj_pos).mp hy.1; linarith
      · dsimp only [t]; have := (lt_div_iff₀ hKj_pos).mp hy.2; linarith
    have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [htV.1], by linarith [htV.2]⟩
    have hy_eq : y = ((m : ℝ) + t) / (K j : ℝ) := by
      dsimp only [t]; field_simp [hKj_pos.ne']; ring
    refine ⟨?_, ?_⟩
    · rw [hy_eq]; exact cell_in_F_prev δ hδ hδ1 K hKpos hKdiv j m ⟨x, hx, rfl⟩ t ht01
    · have hky : (K j : ℝ) * y = (m : ℝ) + t := by dsimp only [t]; ring
      rw [hky, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨ht01.1.le, ht01.2⟩]
      exact htV
  · have hfr : (K j : ℝ) * x = (m : ℝ) + Int.fract ((K j : ℝ) * x) := by
      dsimp only [m]; rw [add_comm, Int.fract_add_floor]
    constructor
    · rw [div_lt_iff₀ hKj_pos, mul_comm, hfr]; linarith [hx.2.1]
    · rw [lt_div_iff₀ hKj_pos, mul_comm, hfr]; linarith [hx.2.2]

private lemma isOpen_Eset {N : ℕ} (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (K : Fin N → ℕ) (hKpos : ∀ i, 1 ≤ K i)
    (hKdiv : ∀ i j : Fin N, i.val < j.val → 4 * K i ∣ K j) (n : ℕ) :
    IsOpen (Eset δ K n) :=
  isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_Aset δ hδ hδ1 K hKpos hKdiv j

private lemma geometry_maxHL_le {N : ℕ} (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (K : Fin N → ℕ) (hKpos : ∀ i, 1 ≤ K i)
    (hKdiv : ∀ i j : Fin N, i.val < j.val → 4 * K i ∣ K j)
    (y : ℝ) (hy : y ∈ Fset K N) :
    maxHL (Eset δ K N) y ≤ ENNReal.ofReal (δ / 2) := by
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hyab => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  let cell : Fin N → ℤ → Set ℝ := fun j m =>
    Set.Ioo (((m : ℝ) + 1 / 2) / (K j : ℝ)) (((m : ℝ) + 5 / 8) / (K j : ℝ))
  let active : Fin N → ℤ → Prop := fun j m => ∃ x ∈ Aset δ K j, ⌊(K j : ℝ) * x⌋ = m
  -- Every active cell lies in Fset K j \ Fset K (j + 1)
  have hcell_F : ∀ j m, active j m → ∀ z ∈ cell j m, z ∈ Fset K j.val ∧ z ∉ Fset K (j.val + 1) := by
    intro j m hact z hz
    have hKj_pos : (0 : ℝ) < (K j : ℝ) := by exact_mod_cast hKpos j
    let t : ℝ := (K j : ℝ) * z - (m : ℝ)
    have ht1 : 1 / 2 < t := by dsimp only [t]; have := (div_lt_iff₀ hKj_pos).mp hz.1; linarith
    have ht2 : t < 5 / 8 := by dsimp only [t]; have := (lt_div_iff₀ hKj_pos).mp hz.2; linarith
    have hz_eq : z = ((m : ℝ) + t) / (K j : ℝ) := by dsimp only [t]; field_simp [hKj_pos.ne']; ring
    refine ⟨?_, ?_⟩
    · rw [hz_eq]; exact cell_in_F_prev δ hδ hδ1 K hKpos hKdiv j m hact t ⟨by linarith, by linarith⟩
    · intro hz1
      have hkz : (K j : ℝ) * z = (m : ℝ) + t := by dsimp only [t]; ring
      have hfr : Int.fract ((K j : ℝ) * z) = t := by
        rw [hkz, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      have hle14 := (hz1 j (Nat.lt_succ_self j.val)).2
      rw [hfr] at hle14
      linarith
  -- Active cells are pairwise disjoint
  have hcell_disj : ∀ (p₁ p₂ : Fin N × ℤ), active p₁.1 p₁.2 → active p₂.1 p₂.2 → p₁ ≠ p₂ →
      Disjoint (cell p₁.1 p₁.2) (cell p₂.1 p₂.2) := by
    rintro ⟨j₁, m₁⟩ ⟨j₂, m₂⟩ h1 h2 hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    by_cases hj : j₁ = j₂
    · subst hj
      have hm : m₁ ≠ m₂ := fun h => hne (by rw [h])
      have hKj_pos : (0 : ℝ) < (K j₁ : ℝ) := by exact_mod_cast hKpos j₁
      have h1lo := (div_lt_iff₀ hKj_pos).mp hz1.1
      have h1hi := (lt_div_iff₀ hKj_pos).mp hz1.2
      have h2lo := (div_lt_iff₀ hKj_pos).mp hz2.1
      have h2hi := (lt_div_iff₀ hKj_pos).mp hz2.2
      have hdiff : |(m₁ : ℝ) - (m₂ : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      have : |m₁ - m₂| < 1 := by exact_mod_cast hdiff
      rw [abs_lt] at this; omega
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hlt
      · exact (hcell_F j₁ m₁ h1 z hz1).2 (Fset_anti K (Nat.succ_le_of_lt hlt) (hcell_F j₂ m₂ h2 z hz2).1)
      · exact (hcell_F j₂ m₂ h2 z hz2).2 (Fset_anti K (Nat.succ_le_of_lt hlt) (hcell_F j₁ m₁ h1 z hz1).1)
  -- Distance from any cell to y ∈ Fset K N is ≥ 1 / (4 * K j)
  have hcell_dist : ∀ j m, ∀ z ∈ cell j m, 1 / (4 * (K j : ℝ)) ≤ |z - y| := by
    intro j m z hz
    have hKj_pos : (0 : ℝ) < (K j : ℝ) := by exact_mod_cast hKpos j
    have hz1 := (div_lt_iff₀ hKj_pos).mp hz.1
    have hz2 := (lt_div_iff₀ hKj_pos).mp hz.2
    have hyI := hy j j.isLt
    let qy : ℤ := ⌊(K j : ℝ) * y⌋
    have hky_lo : (qy : ℝ) ≤ (K j : ℝ) * y := Int.floor_le _
    have hky_hi : (K j : ℝ) * y ≤ (qy : ℝ) + 1 / 4 := by
      have := hyI.2; simp only [Int.fract] at this; dsimp only [qy]; linarith
    have hsep : 1 / 4 ≤ |(K j : ℝ) * z - (K j : ℝ) * y| := by
      rcases le_or_gt qy m with hqm | hqm
      · have hqm_r : (qy : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqm
        rw [abs_of_pos (by linarith)]; linarith
      · have hqm1 : m + 1 ≤ qy := by omega
        have hqm_r : (m : ℝ) + 1 ≤ (qy : ℝ) := by exact_mod_cast hqm1
        rw [abs_of_neg (by linarith)]; linarith
    have habs_mul : |(K j : ℝ) * z - (K j : ℝ) * y| = (K j : ℝ) * |z - y| := by
      rw [← mul_sub, abs_mul, abs_of_pos hKj_pos]
    rw [habs_mul] at hsep
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- If cell j m meets Ioo a b, then cell j m ⊆ Ioo (a - (b - a) / 2) (b + (b - a) / 2)
  let Q2 : Set ℝ := Set.Ioo (a - (b - a) / 2) (b + (b - a) / 2)
  have hcell_sub_Q2 : ∀ j m, (cell j m ∩ Set.Ioo a b).Nonempty → cell j m ⊆ Q2 := by
    intro j m ⟨z₀, hz0c, hz0ab⟩ w hw
    have hKj_pos : (0 : ℝ) < (K j : ℝ) := by exact_mod_cast hKpos j
    have hd : 1 / (4 * (K j : ℝ)) < b - a := by
      have h1 := hcell_dist j m z₀ hz0c
      have h2 : |z₀ - y| < b - a := by
        rw [abs_lt]; constructor <;> linarith [hz0ab.1, hz0ab.2, hyab.1, hyab.2]
      linarith
    have hdiam : |w - z₀| < 1 / (8 * (K j : ℝ)) := by
      have h1 := (div_lt_iff₀ hKj_pos).mp hw.1
      have h2 := (lt_div_iff₀ hKj_pos).mp hw.2
      have h3 := (div_lt_iff₀ hKj_pos).mp hz0c.1
      have h4 := (lt_div_iff₀ hKj_pos).mp hz0c.2
      rw [abs_lt]; constructor
      · rw [← neg_div, div_lt_iff₀ (by positivity)]; linarith
      · rw [lt_div_iff₀ (by positivity)]; linarith
    have hhalf : 1 / (8 * (K j : ℝ)) < (b - a) / 2 := by
      have h1 : 1 / (8 * (K j : ℝ)) = (1 / (4 * (K j : ℝ))) / 2 := by ring
      linarith
    rw [abs_lt] at hdiam
    exact ⟨by linarith [hz0ab.1], by linarith [hz0ab.2]⟩
  -- Build finite index set S of active (j, m) whose cell meets Ioo a b
  classical
  let mLo : Fin N → ℤ := fun j => ⌊(K j : ℝ) * (a - (b - a) / 2)⌋ - 2
  let mHi : Fin N → ℤ := fun j => ⌈(K j : ℝ) * (b + (b - a) / 2)⌉ + 2
  let S : Finset (Fin N × ℤ) :=
    (Finset.univ.biUnion fun j : Fin N =>
      (Finset.Icc (mLo j) (mHi j)).image (fun m => (j, m))).filter
      (fun p => active p.1 p.2 ∧ (cell p.1 p.2 ∩ Set.Ioo a b).Nonempty)
  -- Cover Eset δ K N ∩ Ioo a b by ⋃ p ∈ S, (Eset δ K N ∩ cell p.1 p.2)
  have hcover : Eset δ K N ∩ Set.Ioo a b ⊆ ⋃ p ∈ S, (Aset δ K p.1 ∩ cell p.1 p.2) := by
    intro x ⟨hxE, hxab⟩
    simp only [Eset, Set.mem_iUnion, exists_prop] at hxE
    obtain ⟨j, _, hxA⟩ := hxE
    let m : ℤ := ⌊(K j : ℝ) * x⌋
    have hKj_pos : (0 : ℝ) < (K j : ℝ) := by exact_mod_cast hKpos j
    have hxcell : x ∈ cell j m := by
      have hkx : (K j : ℝ) * x = (m : ℝ) + Int.fract ((K j : ℝ) * x) := by
        dsimp only [m]; rw [add_comm, Int.fract_add_floor]
      constructor
      · rw [div_lt_iff₀ hKj_pos, mul_comm, hkx]; linarith [hxA.2.1]
      · rw [lt_div_iff₀ hKj_pos, mul_comm, hkx]; linarith [hxA.2.2]
    have hact : active j m := ⟨x, hxA, rfl⟩
    have hmeet : (cell j m ∩ Set.Ioo a b).Nonempty := ⟨x, hxcell, hxab⟩
    have hxQ2 : x ∈ Q2 := hcell_sub_Q2 j m hmeet hxcell
    have hm_mem : m ∈ Finset.Icc (mLo j) (mHi j) := by
      rw [Finset.mem_Icc]
      constructor
      · dsimp only [mLo, m]
        have hle : (K j : ℝ) * (a - (b - a) / 2) ≤ (K j : ℝ) * x :=
          mul_le_mul_of_nonneg_left hxQ2.1.le hKj_pos.le
        have := Int.floor_mono hle
        omega
      · dsimp only [mHi, m]
        have hle : (K j : ℝ) * x ≤ (K j : ℝ) * (b + (b - a) / 2) :=
          mul_le_mul_of_nonneg_left hxQ2.2.le hKj_pos.le
        have h1 : (⌊(K j : ℝ) * x⌋ : ℝ) ≤ (K j : ℝ) * x := Int.floor_le _
        have h2 : (K j : ℝ) * (b + (b - a) / 2) ≤ (⌈(K j : ℝ) * (b + (b - a) / 2)⌉ : ℝ) := Int.le_ceil _
        have h3 : ⌊(K j : ℝ) * x⌋ ≤ ⌈(K j : ℝ) * (b + (b - a) / 2)⌉ := by exact_mod_cast (by linarith : (⌊(K j : ℝ) * x⌋ : ℝ) ≤ (⌈(K j : ℝ) * (b + (b - a) / 2)⌉ : ℝ))
        omega
    have hpS : (j, m) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image]
      exact ⟨⟨j, m, hm_mem, rfl⟩, hact, hmeet⟩
    exact Set.mem_biUnion hpS ⟨hxA, hxcell⟩
  -- For each p ∈ S, volume (Aset δ K p.1 ∩ cell p.1 p.2) ≤ ofReal (δ / 4) * volume (cell p.1 p.2)
  have hcell_bound : ∀ p ∈ S, volume (Aset δ K p.1 ∩ cell p.1 p.2) ≤
      ENNReal.ofReal (δ / 4) * volume (cell p.1 p.2) := by
    rintro ⟨j, m⟩ _
    have hKj_pos : (0 : ℝ) < (K j : ℝ) := by exact_mod_cast hKpos j
    have hsubV : Aset δ K j ∩ cell j m ⊆
        Set.Ioo (((m : ℝ) + (9 / 16 - δ / 64)) / (K j : ℝ))
          (((m : ℝ) + (9 / 16 + δ / 64)) / (K j : ℝ)) := by
      intro x ⟨hxA, hxc⟩
      have hx1 := (div_lt_iff₀ hKj_pos).mp hxc.1
      have hx2 := (lt_div_iff₀ hKj_pos).mp hxc.2
      have hfl : ⌊(K j : ℝ) * x⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      have hkx : (K j : ℝ) * x = (m : ℝ) + Int.fract ((K j : ℝ) * x) := by
        rw [← hfl, add_comm, Int.fract_add_floor]
      constructor
      · rw [div_lt_iff₀ hKj_pos, mul_comm, hkx]; linarith [hxA.2.1]
      · rw [lt_div_iff₀ hKj_pos, mul_comm, hkx]; linarith [hxA.2.2]
    calc volume (Aset δ K j ∩ cell j m)
        ≤ volume (Set.Ioo (((m : ℝ) + (9 / 16 - δ / 64)) / (K j : ℝ))
            (((m : ℝ) + (9 / 16 + δ / 64)) / (K j : ℝ))) := measure_mono hsubV
      _ = ENNReal.ofReal ((δ / 32) / (K j : ℝ)) := by
            rw [Real.volume_Ioo]; congr 1; ring
      _ = ENNReal.ofReal (δ / 4) * ENNReal.ofReal ((1 / 8) / (K j : ℝ)) := by
            rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
      _ = ENNReal.ofReal (δ / 4) * volume (cell j m) := by
            rw [Real.volume_Ioo]; congr 2; ring
  have hsum_cells : ∑ p ∈ S, volume (cell p.1 p.2) ≤ ENNReal.ofReal (2 * (b - a)) := by
    have hdisjS : (S : Set (Fin N × ℤ)).PairwiseDisjoint (fun p => cell p.1 p.2) := by
      intro p₁ hp₁ p₂ hp₂ hne
      exact hcell_disj p₁ p₂ (Finset.mem_filter.mp hp₁).2.1 (Finset.mem_filter.mp hp₂).2.1 hne
    rw [← measure_biUnion_finset hdisjS (fun p _ => isOpen_Ioo.measurableSet)]
    calc volume (⋃ p ∈ S, cell p.1 p.2) ≤ volume Q2 := by
          refine measure_mono (Set.iUnion₂_subset fun p hp => ?_)
          exact hcell_sub_Q2 p.1 p.2 (Finset.mem_filter.mp hp).2.2
      _ = ENNReal.ofReal (2 * (b - a)) := by
          rw [Real.volume_Ioo]; congr 1; ring
  calc volume (Eset δ K N ∩ Set.Ioo a b)
      ≤ volume (⋃ p ∈ S, (Aset δ K p.1 ∩ cell p.1 p.2)) := measure_mono hcover
    _ ≤ ∑ p ∈ S, volume (Aset δ K p.1 ∩ cell p.1 p.2) := measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ S, (ENNReal.ofReal (δ / 4) * volume (cell p.1 p.2)) := Finset.sum_le_sum hcell_bound
    _ = ENNReal.ofReal (δ / 4) * ∑ p ∈ S, volume (cell p.1 p.2) := (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (δ / 4) * ENNReal.ofReal (2 * (b - a)) := by gcongr
    _ = ENNReal.ofReal (δ / 2) * ENNReal.ofReal (b - a) := by
          rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
          congr 1; ring

/-! ### Section 4: Periodic averaging, exact spectral recursion, and thin-set concentration -/

private lemma periodic_integral_int_span (b : ℝ → ℝ) (hbper : Function.Periodic b 1)
    (hbm : Measurable b) (B : ℝ) (hble : ∀ x, |b x| ≤ B) (m : ℤ) (n : ℕ) :
    ∫ u in (m : ℝ)..((m : ℝ) + (n : ℝ)), b u = (n : ℝ) * ∫ t in (0 : ℝ)..1, b t := by
  have hint_all : ∀ c d : ℝ, IntervalIntegrable b volume c d := fun c d => by
    have hmem : IntegrableOn b (Set.uIoc c d) volume := by
      refine IntegrableOn.of_bound (by simp [Real.volume_uIoc]) hbm.aestronglyMeasurable B ?_
      filter_upwards with x
      simpa [Real.norm_eq_abs] using hble x
    exact intervalIntegrable_iff.mpr hmem
  induction n with
  | zero => simp
  | succ k ih =>
    have hcast : (m : ℝ) + ((k + 1 : ℕ) : ℝ) = ((m : ℝ) + (k : ℝ)) + 1 := by push_cast; ring
    rw [hcast, ← intervalIntegral.integral_add_adjacent_intervals (hint_all _ _) (hint_all _ _), ih]
    have hstep : ∫ u in ((m : ℝ) + (k : ℝ))..(((m : ℝ) + (k : ℝ)) + 1), b u = ∫ t in (0 : ℝ)..1, b t := by
      simpa using hbper.intervalIntegral_add_eq ((m : ℝ) + (k : ℝ)) 0
    rw [hstep]
    push_cast; ring

private lemma periodic_avg_interval (b : ℝ → ℝ) (hbper : Function.Periodic b 1)
    (hbm : Measurable b) (B : ℝ) (hB : 0 ≤ B) (hble : ∀ x, |b x| ≤ B)
    (c d : ℝ) (hcd : c ≤ d) (K : ℕ) (hK : 1 ≤ K) :
    |(∫ x in c..d, b ((K : ℝ) * x)) - (d - c) * ∫ t in (0 : ℝ)..1, b t| ≤ 4 * B / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hint_all : ∀ p q : ℝ, IntervalIntegrable b volume p q := fun p q => by
    refine intervalIntegrable_iff.mpr (IntegrableOn.of_bound (by simp [Real.volume_uIoc])
      hbm.aestronglyMeasurable B ?_)
    filter_upwards with x; simpa [Real.norm_eq_abs] using hble x
  have hbound_int : ∀ p q : ℝ, p ≤ q → |∫ u in p..q, b u| ≤ B * (q - p) := by
    intro p q hpq
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hpq), mul_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := b) (a := p) (b := q) (C := B)
        (fun x _ => by simpa [Real.norm_eq_abs] using hble x)
  have havg_le : |∫ t in (0 : ℝ)..1, b t| ≤ B := by
    simpa using hbound_int 0 1 (by norm_num)
  have hchg : ∫ x in c..d, b ((K : ℝ) * x) = (K : ℝ)⁻¹ * ∫ u in ((K : ℝ) * c)..((K : ℝ) * d), b u := by
    simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left b (a := c) (b := d) (c := (K : ℝ)) hKpos.ne'
  rw [hchg]
  let m₁ : ℤ := ⌈(K : ℝ) * c⌉
  let m₂ : ℤ := ⌊(K : ℝ) * d⌋
  have hm1_lo : (K : ℝ) * c ≤ (m₁ : ℝ) := Int.le_ceil _
  have hm1_hi : (m₁ : ℝ) < (K : ℝ) * c + 1 := Int.ceil_lt_add_one _
  have hm2_hi : (m₂ : ℝ) ≤ (K : ℝ) * d := Int.floor_le _
  have hm2_lo : (K : ℝ) * d - 1 < (m₂ : ℝ) := by linarith [Int.lt_floor_add_one ((K : ℝ) * d)]
  by_cases hle : m₂ ≤ m₁
  · have hdiff : d - c ≤ 2 / (K : ℝ) := by
      have hm_r : (m₂ : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hle
      have : (K : ℝ) * (d - c) ≤ 2 := by linarith
      rw [le_div_iff₀ hKpos]; linarith
    have h1 : |(K : ℝ)⁻¹ * ∫ u in ((K : ℝ) * c)..((K : ℝ) * d), b u| ≤ 2 * B / (K : ℝ) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hKpos)]
      have hb1 := hbound_int ((K : ℝ) * c) ((K : ℝ) * d) (mul_le_mul_of_nonneg_left hcd hKpos.le)
      calc (K : ℝ)⁻¹ * |∫ u in ((K : ℝ) * c)..((K : ℝ) * d), b u|
          ≤ (K : ℝ)⁻¹ * (B * ((K : ℝ) * d - (K : ℝ) * c)) := by gcongr
        _ = B * (d - c) := by field_simp [hKpos.ne']
        _ ≤ B * (2 / (K : ℝ)) := by gcongr
        _ = 2 * B / (K : ℝ) := by ring
    have h2 : |(d - c) * ∫ t in (0 : ℝ)..1, b t| ≤ 2 * B / (K : ℝ) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hcd)]
      calc (d - c) * |∫ t in (0 : ℝ)..1, b t| ≤ (2 / (K : ℝ)) * B := by gcongr
        _ = 2 * B / (K : ℝ) := by ring
    calc |(K : ℝ)⁻¹ * (∫ u in ((K : ℝ) * c)..((K : ℝ) * d), b u) - (d - c) * ∫ t in (0 : ℝ)..1, b t|
        ≤ |(K : ℝ)⁻¹ * ∫ u in ((K : ℝ) * c)..((K : ℝ) * d), b u| + |(d - c) * ∫ t in (0 : ℝ)..1, b t| := abs_sub _ _
      _ ≤ 2 * B / (K : ℝ) + 2 * B / (K : ℝ) := add_le_add h1 h2
      _ = 4 * B / (K : ℝ) := by ring
  · push Not at hle
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all ((K : ℝ) * c) (m₁ : ℝ)) (hint_all (m₁ : ℝ) ((K : ℝ) * d))
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (m₁ : ℝ) (m₂ : ℝ)) (hint_all (m₂ : ℝ) ((K : ℝ) * d))
    have hmid : ∫ u in (m₁ : ℝ)..(m₂ : ℝ), b u = ((m₂ - m₁ : ℤ) : ℝ) * ∫ t in (0 : ℝ)..1, b t := by
      have hn : (m₂ : ℝ) = (m₁ : ℝ) + ((m₂ - m₁).toNat : ℝ) := by
        have : m₂ = m₁ + ((m₂ - m₁).toNat : ℤ) := by omega
        exact_mod_cast this
      have hn2 : ((m₂ - m₁).toNat : ℝ) = ((m₂ - m₁ : ℤ) : ℝ) := by
        have : ((m₂ - m₁).toNat : ℤ) = m₂ - m₁ := by omega
        exact_mod_cast this
      rw [hn, periodic_integral_int_span b hbper hbm B hble m₁ (m₂ - m₁).toNat, hn2]
    have htot : ∫ u in ((K : ℝ) * c)..((K : ℝ) * d), b u =
        (∫ u in ((K : ℝ) * c)..(m₁ : ℝ), b u) +
        ((m₂ - m₁ : ℤ) : ℝ) * (∫ t in (0 : ℝ)..1, b t) +
        (∫ u in (m₂ : ℝ)..((K : ℝ) * d), b u) := by
      rw [← hs1, ← hs2, hmid]; ring
    rw [htot]
    set I0 : ℝ := ∫ t in (0 : ℝ)..1, b t
    have hrewrite :
        (K : ℝ)⁻¹ * ((∫ u in ((K : ℝ) * c)..(m₁ : ℝ), b u) + ((m₂ - m₁ : ℤ) : ℝ) * I0 +
          (∫ u in (m₂ : ℝ)..((K : ℝ) * d), b u)) - (d - c) * I0 =
        (K : ℝ)⁻¹ * ((∫ u in ((K : ℝ) * c)..(m₁ : ℝ), b u) +
          (∫ u in (m₂ : ℝ)..((K : ℝ) * d), b u)) +
        (((m₂ - m₁ : ℤ) : ℝ) / (K : ℝ) - (d - c)) * I0 := by
      rw [div_eq_mul_inv]; ring
    rw [hrewrite]
    have hrem1 : |∫ u in ((K : ℝ) * c)..(m₁ : ℝ), b u| ≤ B := by
      calc |∫ u in ((K : ℝ) * c)..(m₁ : ℝ), b u| ≤ B * ((m₁ : ℝ) - (K : ℝ) * c) := hbound_int _ _ hm1_lo
        _ ≤ B * 1 := by gcongr; linarith
        _ = B := mul_one B
    have hrem2 : |∫ u in (m₂ : ℝ)..((K : ℝ) * d), b u| ≤ B := by
      calc |∫ u in (m₂ : ℝ)..((K : ℝ) * d), b u| ≤ B * ((K : ℝ) * d - (m₂ : ℝ)) := hbound_int _ _ hm2_hi
        _ ≤ B * 1 := by gcongr; linarith
        _ = B := mul_one B
    have hspan : |((m₂ - m₁ : ℤ) : ℝ) / (K : ℝ) - (d - c)| ≤ 2 / (K : ℝ) := by
      rw [abs_le]
      have hcast : ((m₂ - m₁ : ℤ) : ℝ) = (m₂ : ℝ) - (m₁ : ℝ) := by push_cast; ring
      rw [hcast]
      constructor
      · have h2 : (K : ℝ) * d - (K : ℝ) * c - 2 ≤ (m₂ : ℝ) - (m₁ : ℝ) := by linarith
        have h3 : (d - c) - 2 / (K : ℝ) ≤ ((m₂ : ℝ) - (m₁ : ℝ)) / (K : ℝ) := by
          rw [le_div_iff₀ hKpos]
          have h4 : ((d - c) - 2 / (K : ℝ)) * (K : ℝ) = (K : ℝ) * d - (K : ℝ) * c - 2 := by
            field_simp [hKpos.ne']
          linarith
        linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hKpos]
        have h1 : (2 / (K : ℝ) + (d - c)) * (K : ℝ) = (K : ℝ) * d - (K : ℝ) * c + 2 := by
          field_simp [hKpos.ne']
          ring
        linarith
    calc |(K : ℝ)⁻¹ * ((∫ u in ((K : ℝ) * c)..(m₁ : ℝ), b u) + (∫ u in (m₂ : ℝ)..((K : ℝ) * d), b u)) +
            (((m₂ - m₁ : ℤ) : ℝ) / (K : ℝ) - (d - c)) * I0|
        ≤ |(K : ℝ)⁻¹ * ((∫ u in ((K : ℝ) * c)..(m₁ : ℝ), b u) + (∫ u in (m₂ : ℝ)..((K : ℝ) * d), b u))| +
          |(((m₂ - m₁ : ℤ) : ℝ) / (K : ℝ) - (d - c)) * I0| := abs_add_le _ _
      _ = (K : ℝ)⁻¹ * |(∫ u in ((K : ℝ) * c)..(m₁ : ℝ), b u) + (∫ u in (m₂ : ℝ)..((K : ℝ) * d), b u)| +
          |((m₂ - m₁ : ℤ) : ℝ) / (K : ℝ) - (d - c)| * |I0| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hKpos), abs_mul]
      _ ≤ (K : ℝ)⁻¹ * (B + B) + (2 / (K : ℝ)) * B := by
            gcongr
            exact le_trans (abs_add_le _ _) (add_le_add hrem1 hrem2)
      _ = 4 * B / (K : ℝ) := by rw [inv_eq_one_div]; ring

private lemma periodic_avg_tendsto (h b : ℝ → ℝ) (hh : Integrable h volume)
    (hbper : Function.Periodic b 1) (hbm : Measurable b) (B : ℝ) (hB : 0 ≤ B)
    (hble : ∀ x, |b x| ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      |(∫ x : ℝ, h x * b ((K : ℝ) * x)) - (∫ x : ℝ, h x) * ∫ t in (0 : ℝ)..1, b t| < ε := by
  have hB1 : 0 < B + 1 := by linarith
  -- Step 1: approximate h in L1 by continuous compactly supported φ
  obtain ⟨φ, hφ_supp, hφ_L1, hφ_cont, hφ_int⟩ :=
    hh.exists_hasCompactSupport_integral_sub_le (show 0 < ε / (8 * (B + 1)) by positivity)
  -- Pick integer R ≥ 1 such that tsupport φ ⊆ Icc (-R) R
  obtain ⟨R0, hR0⟩ := hφ_supp.isBounded.subset_closedBall (0 : ℝ)
  let R : ℕ := max 1 (Nat.ceil R0 + 1)
  have hR_pos : 0 < (R : ℝ) := by positivity
  have hφ_out : ∀ x : ℝ, x ∉ Set.Icc (-(R : ℝ)) (R : ℝ) → φ x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : ℝ) R0 := hR0 (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
    have hR0_le : R0 ≤ (R : ℝ) := by
      have h1 : R0 ≤ (Nat.ceil R0 : ℝ) := Nat.le_ceil R0
      have h2 : (Nat.ceil R0 + 1 : ℕ) ≤ R := le_max_right _ _
      have h3 : (Nat.ceil R0 : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast h2
      linarith
    exact hx ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  -- Step 2: uniformly approximate φ on [-R, R] by a piecewise-constant step function on 2*R*m grid cells
  have huc : UniformContinuousOn φ (Set.Icc (-(R : ℝ)) (R : ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δu, hδu_pos, hδu⟩ := huc (ε / (16 * (R : ℝ) * (B + 1))) (by positivity)
  let m : ℕ := Nat.ceil (1 / δu) + 1
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm_inv : 1 / (m : ℝ) < δu := by
    have h1 : 1 / δu ≤ (Nat.ceil (1 / δu) : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) = (Nat.ceil (1 / δu) : ℝ) + 1 := by push_cast [m]; rfl
    rw [div_lt_iff₀ hm_pos]
    have : 1 ≤ δu * (Nat.ceil (1 / δu) : ℝ) := by rwa [div_le_iff₀ hδu_pos, mul_comm] at h1
    nlinarith
  let M : ℕ := 2 * R * m
  let xpt : ℕ → ℝ := fun k => -(R : ℝ) + (k : ℝ) / (m : ℝ)
  let step : ℝ → ℝ := fun x =>
    ∑ k ∈ Finset.range M, φ (xpt k) * (Set.Ioc (xpt k) (xpt (k + 1))).indicator (fun _ => (1 : ℝ)) x
  have hxpt_le : ∀ k : ℕ, xpt k ≤ xpt (k + 1) := fun k => by
    dsimp only [xpt]; gcongr; exact Nat.cast_le.mpr (Nat.le_succ k)
  have hxpt_diff : ∀ k : ℕ, xpt (k + 1) - xpt k = 1 / (m : ℝ) := fun k => by
    dsimp only [xpt]; push_cast; field_simp [hm_pos.ne']; ring
  have hxpt_end : xpt M = (R : ℝ) := by
    dsimp only [xpt, M]; push_cast; field_simp [hm_pos.ne']; ring
  have hxpt_0 : xpt 0 = -(R : ℝ) := by simp [xpt]
  have hstep_int : Integrable step volume := by
    refine integrable_finsetSum _ fun k _ => ?_
    exact ((integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc).const_mul _
  have hstep_close : ∀ x ∈ Set.Ioc (-(R : ℝ)) (R : ℝ), |φ x - step x| ≤ ε / (16 * (R : ℝ) * (B + 1)) := by
    intro x hx
    let k₀ : ℕ := Nat.floor ((x + (R : ℝ)) * (m : ℝ))
    have hxm_pos : 0 < (x + (R : ℝ)) * (m : ℝ) := mul_pos (by linarith [hx.1]) hm_pos
    have hxm_le : (x + (R : ℝ)) * (m : ℝ) ≤ (M : ℝ) := by
      have : x + (R : ℝ) ≤ 2 * (R : ℝ) := by linarith [hx.2]
      have hM_r : (M : ℝ) = 2 * (R : ℝ) * (m : ℝ) := by push_cast [M]; ring
      rw [hM_r]; nlinarith
    -- Pick unique cell k ∈ Finset.range M containing x in Ioc (xpt k) (xpt (k + 1))
    have hex_k : ∃ k ∈ Finset.range M, x ∈ Set.Ioc (xpt k) (xpt (k + 1)) := by
      by_cases hlt : x < xpt k₀
      · exfalso
        have : (k₀ : ℝ) ≤ (x + (R : ℝ)) * (m : ℝ) := Nat.floor_le hxm_pos.le
        dsimp only [xpt] at hlt
        have : (k₀ : ℝ) / (m : ℝ) ≤ x + (R : ℝ) := (div_le_iff₀ hm_pos).mpr this
        linarith
      · by_cases heq : x = xpt k₀
        · have hk0_pos : 1 ≤ k₀ := by
            by_contra h0
            have hk0 : k₀ = 0 := by omega
            rw [hk0, hxpt_0] at heq; linarith [hx.1]
          have hk_lt : k₀ - 1 < M := by
            have h1 : (k₀ : ℝ) ≤ (M : ℝ) := le_trans (Nat.floor_le hxm_pos.le) hxm_le
            have h2 : k₀ ≤ M := by exact_mod_cast h1
            omega
          refine ⟨k₀ - 1, Finset.mem_range.mpr hk_lt, ?_, ?_⟩
          · rw [heq]; dsimp only [xpt]
            have : ((k₀ - 1 : ℕ) : ℝ) < (k₀ : ℝ) := Nat.cast_lt.mpr (by omega)
            have := div_lt_div_of_pos_right this hm_pos; linarith
          · rw [heq, Nat.sub_add_cancel hk0_pos]
        · have hk0_lt : k₀ < M := by
            have h1 : (k₀ : ℝ) < (x + (R : ℝ)) * (m : ℝ) := by
              have hle' : (k₀ : ℝ) ≤ (x + (R : ℝ)) * (m : ℝ) := Nat.floor_le hxm_pos.le
              refine lt_of_le_of_ne hle' fun h => heq ?_
              dsimp only [xpt]; rw [h, mul_div_cancel_right₀ _ hm_pos.ne']; ring
            have : (k₀ : ℝ) < (M : ℝ) := lt_of_lt_of_le h1 hxm_le
            exact_mod_cast this
          refine ⟨k₀, Finset.mem_range.mpr hk0_lt, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq), ?_⟩
          have hlt2 : (x + (R : ℝ)) * (m : ℝ) < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
          dsimp only [xpt]; push_cast
          have : x + (R : ℝ) < ((k₀ : ℝ) + 1) / (m : ℝ) := (lt_div_iff₀ hm_pos).mpr hlt2
          linarith
    obtain ⟨k, hkM, hxk⟩ := hex_k
    have hstep_val : step x = φ (xpt k) := by
      unfold step
      rw [Finset.sum_eq_single k]
      · simp [Set.indicator_of_mem hxk]
      · intro j hj hne
        have hnot : x ∉ Set.Ioc (xpt j) (xpt (j + 1)) := by
          intro hxj
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have h1 : xpt (j + 1) ≤ xpt k := by
              dsimp only [xpt]; gcongr; exact Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
            linarith [hxk.1, hxj.2]
          · have h1 : xpt (k + 1) ≤ xpt j := by
              dsimp only [xpt]; gcongr; exact Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
            linarith [hxk.2, hxj.1]
        simp [Set.indicator_of_notMem hnot]
      · intro h; exact absurd hkM h
    rw [hstep_val]
    have hxk_mem : xpt k ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := by
      constructor
      · dsimp only [xpt]
        have : 0 ≤ (k : ℝ) / (m : ℝ) := by positivity
        linarith
      · rw [← hxpt_end]; dsimp only [xpt]; gcongr; exact Nat.cast_le.mpr (Finset.mem_range.mp hkM).le
    have hdist : dist x (xpt k) < δu := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxk.1)]
      have h1 : x - xpt k ≤ xpt (k + 1) - xpt k := by linarith [hxk.2]
      rw [hxpt_diff] at h1
      linarith
    have := hδu x ⟨hx.1.le, hx.2⟩ (xpt k) hxk_mem hdist
    rw [Real.dist_eq] at this
    exact this.le
  have hstep_out : ∀ x : ℝ, x ∉ Set.Ioc (-(R : ℝ)) (R : ℝ) → step x = 0 := by
    intro x hx
    unfold step
    refine Finset.sum_eq_zero fun k hk => ?_
    have hnot : x ∉ Set.Ioc (xpt k) (xpt (k + 1)) := fun hxk => hx ⟨by
      have : -(R : ℝ) ≤ xpt k := by
        dsimp only [xpt]
        have : 0 ≤ (k : ℝ) / (m : ℝ) := by positivity
        linarith
      linarith [hxk.1], by
      have : xpt (k + 1) ≤ (R : ℝ) := by
        rw [← hxpt_end]; dsimp only [xpt]; gcongr; exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
      linarith [hxk.2]⟩
    simp [Set.indicator_of_notMem hnot]
  have hφ_step_L1 : ∫ x : ℝ, |φ x - step x| ≤ ε / (8 * (B + 1)) := by
    have hsub_eq : (fun x : ℝ => |φ x - step x|) =ᵐ[volume]
        (Set.Ioc (-(R : ℝ)) (R : ℝ)).indicator (fun x => |φ x - step x|) := by
      have hne : ∀ x : ℝ, x ≠ -(R : ℝ) →
          |φ x - step x| = (Set.Ioc (-(R : ℝ)) (R : ℝ)).indicator (fun y => |φ y - step y|) x := by
        intro x hxne
        by_cases hx : x ∈ Set.Ioc (-(R : ℝ)) (R : ℝ)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hstep_out x hx]
          have hnotIcc : x ∉ Set.Icc (-(R : ℝ)) (R : ℝ) := fun h => hx ⟨lt_of_le_of_ne h.1 hxne.symm, h.2⟩
          rw [hφ_out x hnotIcc]; simp
      have hae : ∀ᵐ x : ℝ ∂volume, x ≠ -(R : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hae] with x hx; exact hne x hx
    rw [integral_congr_ae hsub_eq, integral_indicator measurableSet_Ioc]
    have hbound : ∫ x in Set.Ioc (-(R : ℝ)) (R : ℝ), |φ x - step x| ≤
        ∫ _ in Set.Ioc (-(R : ℝ)) (R : ℝ), (ε / (16 * (R : ℝ) * (B + 1))) := by
      refine setIntegral_mono_on ((hφ_int.sub hstep_int).abs.integrableOn)
        (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc hstep_close
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)] at hbound
    calc ∫ x in Set.Ioc (-(R : ℝ)) (R : ℝ), |φ x - step x|
        ≤ ((R : ℝ) - -(R : ℝ)) * (ε / (16 * (R : ℝ) * (B + 1))) := hbound
      _ = ε / (8 * (B + 1)) := by field_simp [hR_pos.ne', hB1.ne']; ring
  have hh_step_L1 : ∫ x : ℝ, |h x - step x| ≤ ε / (4 * (B + 1)) := by
    have hi1 : Integrable (fun x : ℝ => ‖h x - φ x‖) volume := (hh.sub hφ_int).norm
    have hi2 : Integrable (fun x : ℝ => |φ x - step x|) volume := (hφ_int.sub hstep_int).abs
    have htri : ∫ x : ℝ, |h x - step x| ≤ ∫ x : ℝ, (‖h x - φ x‖ + |φ x - step x|) := by
      refine integral_mono ((hh.sub hstep_int).abs) (hi1.add hi2) fun x => ?_
      rw [Real.norm_eq_abs]
      calc |h x - step x| = |(h x - φ x) + (φ x - step x)| := by ring_nf
        _ ≤ |h x - φ x| + |φ x - step x| := abs_add_le _ _
    rw [integral_add hi1 hi2] at htri
    have hsum8 : ε / (8 * (B + 1)) + ε / (8 * (B + 1)) = ε / (4 * (B + 1)) := by
      field_simp [hB1.ne']
      ring
    linarith
  -- Step 3: choose K₀ so the step-function periodic error is < ε / 4
  let Cstep : ℝ := ∑ k ∈ Finset.range M, |φ (xpt k)| * (4 * B)
  have hCstep_nn : 0 ≤ Cstep := Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (by linarith)
  let K₀ : ℕ := max 1 (Nat.ceil (4 * (Cstep + 1) / ε) + 1)
  refine ⟨K₀, le_max_left _ _, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hstep_err : |(∫ x : ℝ, step x * b ((K : ℝ) * x)) -
      (∫ x : ℝ, step x) * ∫ t in (0 : ℝ)..1, b t| ≤ Cstep / (K : ℝ) := by
    have hmul_int : ∀ k ∈ Finset.range M, Integrable
        (fun x : ℝ => φ (xpt k) * (Set.Ioc (xpt k) (xpt (k + 1))).indicator (fun _ => (1 : ℝ)) x * b ((K : ℝ) * x))
        volume := fun k _ => by
      have hmeas : AEStronglyMeasurable
          (fun x : ℝ => φ (xpt k) * (Set.Ioc (xpt k) (xpt (k + 1))).indicator (fun _ => (1 : ℝ)) x * b ((K : ℝ) * x))
          volume := by
        refine (Continuous.aestronglyMeasurable continuous_const |>.mul ?_).mul
          (hbm.comp (continuous_const.mul continuous_id).measurable).aestronglyMeasurable
        exact (aestronglyMeasurable_const.indicator measurableSet_Ioc)
      have hdom : Integrable (fun x : ℝ => (|φ (xpt k)| * B) *
          (Set.Ioc (xpt k) (xpt (k + 1))).indicator (fun _ => (1 : ℝ)) x) volume :=
        ((integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc).const_mul _
      refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      by_cases hx : x ∈ Set.Ioc (xpt k) (xpt (k + 1))
      · simp only [Set.indicator_of_mem hx, abs_one, mul_one]
        exact mul_le_mul_of_nonneg_left (hble _) (abs_nonneg _)
      · simp [Set.indicator_of_notMem hx]
    have hstep_b_eq : ∫ x : ℝ, step x * b ((K : ℝ) * x) =
        ∑ k ∈ Finset.range M, φ (xpt k) * ∫ x in (xpt k)..(xpt (k + 1)), b ((K : ℝ) * x) := by
      have h1 : (fun x : ℝ => step x * b ((K : ℝ) * x)) =
          fun x => ∑ k ∈ Finset.range M,
            φ (xpt k) * (Set.Ioc (xpt k) (xpt (k + 1))).indicator (fun _ => (1 : ℝ)) x * b ((K : ℝ) * x) := by
        ext x; simp only [step, Finset.sum_mul]
      rw [h1, integral_finsetSum _ hmul_int]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : (fun x : ℝ => φ (xpt k) * (Set.Ioc (xpt k) (xpt (k + 1))).indicator (fun _ => (1 : ℝ)) x *
          b ((K : ℝ) * x)) =
          fun x => φ (xpt k) * (Set.Ioc (xpt k) (xpt (k + 1))).indicator (fun y => b ((K : ℝ) * y)) x := by
        ext x; by_cases hx : x ∈ Set.Ioc (xpt k) (xpt (k + 1)) <;> simp [Set.indicator, hx]
      rw [h2, integral_const_mul, integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (hxpt_le k)]
    have hstep_eq : ∫ x : ℝ, step x = ∑ k ∈ Finset.range M, φ (xpt k) * (xpt (k + 1) - xpt k) := by
      unfold step
      rw [integral_finsetSum _ fun k _ =>
        ((integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc).const_mul _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hxpt_le k))]
    rw [hstep_b_eq, hstep_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range M,
            (φ (xpt k) * (∫ x in (xpt k)..(xpt (k + 1)), b ((K : ℝ) * x)) -
             φ (xpt k) * (xpt (k + 1) - xpt k) * ∫ t in (0 : ℝ)..1, b t)|
        ≤ ∑ k ∈ Finset.range M,
            |φ (xpt k) * ((∫ x in (xpt k)..(xpt (k + 1)), b ((K : ℝ) * x)) -
              (xpt (k + 1) - xpt k) * ∫ t in (0 : ℝ)..1, b t)| := by
              have hfg : ∀ k ∈ Finset.range M,
                  φ (xpt k) * (∫ x in (xpt k)..(xpt (k + 1)), b ((K : ℝ) * x)) -
                    φ (xpt k) * (xpt (k + 1) - xpt k) * ∫ t in (0 : ℝ)..1, b t =
                  φ (xpt k) * ((∫ x in (xpt k)..(xpt (k + 1)), b ((K : ℝ) * x)) -
                    (xpt (k + 1) - xpt k) * ∫ t in (0 : ℝ)..1, b t) := fun _ _ => by ring
              rw [Finset.sum_congr rfl hfg]
              exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range M, |φ (xpt k)| * (4 * B / (K : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (periodic_avg_interval b hbper hbm B hB hble (xpt k) (xpt (k + 1)) (hxpt_le k) K hK1)
              (abs_nonneg _)
      _ = Cstep / (K : ℝ) := by
            dsimp only [Cstep]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hCstep_lt : Cstep / (K : ℝ) < ε / 4 := by
    have hK_ge : (Nat.ceil (4 * (Cstep + 1) / ε) : ℝ) + 1 ≤ (K : ℝ) := by
      have : Nat.ceil (4 * (Cstep + 1) / ε) + 1 ≤ K := le_trans (le_max_right _ _) hK
      exact_mod_cast this
    have h1 : 4 * (Cstep + 1) / ε < (K : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    rw [div_lt_iff₀ hε] at h1
    rw [div_lt_div_iff₀ hKpos (by norm_num)]
    linarith
  -- Combine h - step L1 errors with hstep_err
  have hhb_int : Integrable (fun x => h x * b ((K : ℝ) * x)) volume := by
    refine (hh.norm.const_mul B).mono'
      (hh.aestronglyMeasurable.mul (hbm.comp (continuous_const.mul continuous_id).measurable).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hble _) (abs_nonneg _)
  have hsb_int : Integrable (fun x => step x * b ((K : ℝ) * x)) volume := by
    refine (hstep_int.norm.const_mul B).mono'
      (hstep_int.aestronglyMeasurable.mul (hbm.comp (continuous_const.mul continuous_id).measurable).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hble _) (abs_nonneg _)
  have herr1 : |(∫ x : ℝ, h x * b ((K : ℝ) * x)) - ∫ x : ℝ, step x * b ((K : ℝ) * x)| ≤
      B * ∫ x : ℝ, |h x - step x| := by
    rw [← integral_sub hhb_int hsb_int]
    calc |∫ x : ℝ, (h x * b ((K : ℝ) * x) - step x * b ((K : ℝ) * x))|
        ≤ ∫ x : ℝ, |h x * b ((K : ℝ) * x) - step x * b ((K : ℝ) * x)| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun x : ℝ => h x * b ((K : ℝ) * x) - step x * b ((K : ℝ) * x))
      _ ≤ ∫ x : ℝ, (B * |h x - step x|) := by
            refine integral_mono ((hhb_int.sub hsb_int).abs) (((hh.sub hstep_int).abs).const_mul B) fun x => ?_
            rw [← sub_mul, abs_mul, mul_comm B]
            exact mul_le_mul_of_nonneg_left (hble _) (abs_nonneg _)
      _ = B * ∫ x : ℝ, |h x - step x| := integral_const_mul B _
  have havg_le : |∫ t in (0 : ℝ)..1, b t| ≤ B := by
    simpa [Real.norm_eq_abs, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := b) (a := (0 : ℝ)) (b := 1) (C := B)
        (fun x _ => by simpa [Real.norm_eq_abs] using hble x)
  have herr2 : |((∫ x : ℝ, h x) - ∫ x : ℝ, step x) * ∫ t in (0 : ℝ)..1, b t| ≤
      B * ∫ x : ℝ, |h x - step x| := by
    rw [abs_mul, ← integral_sub hh hstep_int]
    have h1 : |∫ x : ℝ, (h x - step x)| ≤ ∫ x : ℝ, |h x - step x| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x : ℝ => h x - step x)
    calc |∫ x : ℝ, (h x - step x)| * |∫ t in (0 : ℝ)..1, b t|
        ≤ (∫ x : ℝ, |h x - step x|) * B := by gcongr
      _ = B * ∫ x : ℝ, |h x - step x| := mul_comm _ _
  have hB_frac : B * (ε / (4 * (B + 1))) ≤ ε / 4 := by
    have : B / (B + 1) ≤ 1 := (div_le_one hB1).mpr (by linarith)
    calc B * (ε / (4 * (B + 1))) = (B / (B + 1)) * (ε / 4) := by field_simp [hB1.ne']
      _ ≤ 1 * (ε / 4) := by gcongr
      _ = ε / 4 := one_mul _
  have hsplit_err :
      (∫ x : ℝ, h x * b ((K : ℝ) * x)) - (∫ x : ℝ, h x) * ∫ t in (0 : ℝ)..1, b t =
      ((∫ x : ℝ, h x * b ((K : ℝ) * x)) - ∫ x : ℝ, step x * b ((K : ℝ) * x)) +
      ((∫ x : ℝ, step x * b ((K : ℝ) * x)) - (∫ x : ℝ, step x) * ∫ t in (0 : ℝ)..1, b t) -
      ((∫ x : ℝ, h x) - ∫ x : ℝ, step x) * ∫ t in (0 : ℝ)..1, b t := by ring
  rw [hsplit_err]
  have h1 := abs_sub (((∫ x : ℝ, h x * b ((K : ℝ) * x)) - ∫ x : ℝ, step x * b ((K : ℝ) * x)) +
      ((∫ x : ℝ, step x * b ((K : ℝ) * x)) - (∫ x : ℝ, step x) * ∫ t in (0 : ℝ)..1, b t))
      (((∫ x : ℝ, h x) - ∫ x : ℝ, step x) * ∫ t in (0 : ℝ)..1, b t)
  have h2 := abs_add_le ((∫ x : ℝ, h x * b ((K : ℝ) * x)) - ∫ x : ℝ, step x * b ((K : ℝ) * x))
      ((∫ x : ℝ, step x * b ((K : ℝ) * x)) - (∫ x : ℝ, step x) * ∫ t in (0 : ℝ)..1, b t)
  have h3 : B * ∫ x : ℝ, |h x - step x| ≤ ε / 4 :=
    le_trans (mul_le_mul_of_nonneg_left hh_step_L1 hB) hB_frac
  linarith

/-! #### Exact spectral recursion (Lemma 4.1) and perturbation bound -/

private lemma lp_coeFn_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℂ 2 (volume : Measure ℝ)) :
    ((∑ i ∈ s, f i : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun x => ∑ i ∈ s, (f i : ℝ → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

private lemma fourier_modLp_supp (a R : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ))
    (hsupp : ∀ᵐ ξ ∂volume, ξ ∉ Set.Icc (-R) R → (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ = 0) :
    ∀ᵐ ξ ∂volume, ξ ∉ Set.Icc (a - R) (a + R) →
      (Lp.fourierTransformₗᵢ ℝ ℂ (modLp a f) : ℝ → ℂ) ξ = 0 := by
  have hfm : (Lp.fourierTransformₗᵢ ℝ ℂ (modLp a f) : ℝ → ℂ) =ᵐ[volume]
      (transLp a (Lp.fourierTransformₗᵢ ℝ ℂ f) : ℝ → ℂ) := by rw [fourier_modLp]
  filter_upwards [hfm, transLp_coeFn a (Lp.fourierTransformₗᵢ ℝ ℂ f),
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hsupp] with ξ h1 h2 h3 hnot
  rw [h1, h2]
  exact h3 (fun hm => hnot ⟨by linarith [hm.1], by linarith [hm.2]⟩)

private lemma spectral_step {l D : ℕ} (hl : 1 ≤ l) (hDL : 2 * l + 2 < D)
    (a : ℤ → ℂ) (hguard : ∀ n : ℤ, (l : ℤ) < |n| → |n| ≤ ((2 * l + 2 : ℕ) : ℤ) → a n = 0)
    (P : Lp ℂ 2 (volume : Measure ℝ)) (R : ℝ) (hR : 0 < R)
    (hPsupp : ∀ᵐ ξ ∂volume, ξ ∉ Set.Icc (-R) R → (Lp.fourierTransformₗᵢ ℝ ℂ P : ℝ → ℂ) ξ = 0)
    (Ω : Finset (Set ℝ)) (hΩ : ∀ ω ∈ Ω, ω.OrdConnected)
    (hΩdisj : (Ω : Set (Set ℝ)).PairwiseDisjoint id)
    (hΩsub : ∀ ω ∈ Ω, ω ⊆ Set.Icc (-R) R)
    (K : ℕ) (hK : 2 * R < (K : ℝ)) :
    let L : ℕ := 2 * l + 2
    let modes : Finset ℤ := Finset.Icc (-(D : ℤ)) (D : ℤ)
    let highModes : Finset ℤ := modes.filter (fun n => (L : ℤ) < |n|)
    let q : ℝ → ℂ := fun t => ∑ n ∈ modes, a n * eChar (n : ℝ) t
    let g0 : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), a n * eChar (n : ℝ) t
    let P' : Lp ℂ 2 (volume : Measure ℝ) :=
      ∑ n ∈ modes, a n • modLp (((L : ℝ) + (n : ℝ)) * (K : ℝ)) P
    let R' : ℝ := R + ((D : ℝ) + (L : ℝ)) * (K : ℝ)
    let Unew : Set ℝ := Set.Ico 0 (2 * (L : ℝ) * (K : ℝ))
    let shiftSet : ℤ → Set ℝ → Set ℝ := fun n ω =>
      (fun ξ => ξ + ((L : ℝ) + (n : ℝ)) * (K : ℝ)) '' ω
    let Ω' : Finset (Set ℝ) :=
      insert Unew (highModes.biUnion fun n => Ω.image (shiftSet n))
    (P' : ℝ → ℂ) =ᵐ[volume] (fun x => eChar ((L : ℝ) * (K : ℝ)) x * q ((K : ℝ) * x) * (P : ℝ → ℂ) x) ∧
    (∀ᵐ ξ ∂volume, ξ ∉ Set.Icc (-R') R' → (Lp.fourierTransformₗᵢ ℝ ℂ P' : ℝ → ℂ) ξ = 0) ∧
    (‖P'‖ ^ 2 = (∑ n ∈ modes, ‖a n‖ ^ 2) * ‖P‖ ^ 2) ∧
    (∀ ω ∈ Ω', ω.OrdConnected) ∧
    ((Ω' : Set (Set ℝ)).PairwiseDisjoint id) ∧
    (∀ ω ∈ Ω', ω ⊆ Set.Icc (-R') R') ∧
    (∀ᵐ x ∂volume,
      ∑ ω ∈ Ω'.attach, ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1
          (by
            have h1 := ω.2
            simp only [Ω', Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at h1
            rcases h1 with heq | ⟨n, _, ω₀, hω₀, heq⟩
            · rw [heq]; exact Set.ordConnected_Ico
            · rw [← heq]; exact ordConnected_image_add ω₀ (hΩ ω₀ hω₀) _) P' x‖ ^ 2 =
        ‖g0 ((K : ℝ) * x)‖ ^ 2 * ‖(P : ℝ → ℂ) x‖ ^ 2 +
        (∑ n ∈ highModes, ‖a n‖ ^ 2) *
          ∑ ω ∈ Ω.attach, ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) P x‖ ^ 2) := by
  classical
  intro L modes highModes q g0 P' R' Unew shiftSet Ω'
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hL_ge4 : 4 ≤ L := by dsimp only [L]; omega
  -- Helper: center c_n = (L + n) * K, band B_n = [c_n - R, c_n + R]
  let c : ℤ → ℝ := fun n => ((L : ℝ) + (n : ℝ)) * (K : ℝ)
  let B : ℤ → Set ℝ := fun n => Set.Icc (c n - R) (c n + R)
  have hB_disj : ∀ m n : ℤ, m ≠ n → Disjoint (B m) (B n) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro ξ hm hn
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · have h1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      have h2 : c m + (K : ℝ) ≤ c n := by dsimp only [c]; nlinarith
      linarith [hm.2, hn.1]
    · have h1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      have h2 : c n + (K : ℝ) ≤ c m := by dsimp only [c]; nlinarith
      linarith [hn.2, hm.1]
  have hB_sub_R' : ∀ n ∈ modes, B n ⊆ Set.Icc (-R') R' := by
    intro n hn ξ hξ
    have hnb : |n| ≤ (D : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hn)
    have hnr : |(n : ℝ)| ≤ (D : ℝ) := by exact_mod_cast hnb
    rw [abs_le] at hnr
    have hcn_hi : c n ≤ ((D : ℝ) + (L : ℝ)) * (K : ℝ) := by dsimp only [c]; nlinarith
    have hcn_lo : -(((D : ℝ) + (L : ℝ)) * (K : ℝ)) ≤ c n := by dsimp only [c]; nlinarith
    exact ⟨by dsimp only [R']; linarith [hξ.1], by dsimp only [R']; linarith [hξ.2]⟩
  have hlow_sub_U : ∀ n : ℤ, |n| ≤ (l : ℤ) → B n ⊆ Unew := by
    intro n hn ξ hξ
    rw [abs_le] at hn
    have hnr1 : -(l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hnr2 : (n : ℝ) ≤ (l : ℝ) := by exact_mod_cast hn.2
    have hLr : (L : ℝ) = 2 * (l : ℝ) + 2 := by dsimp only [L]; push_cast; ring
    constructor
    · have : (K : ℝ) ≤ c n := by dsimp only [c]; nlinarith
      linarith [hξ.1]
    · have : c n ≤ (2 * (L : ℝ) - 1) * (K : ℝ) := by dsimp only [c]; nlinarith
      linarith [hξ.2]
  have hhigh_disj_U : ∀ n ∈ highModes, Disjoint Unew (B n) := by
    intro n hn
    have hgt : (L : ℤ) < |n| := (Finset.mem_filter.mp hn).2
    rw [lt_abs] at hgt
    rw [Set.disjoint_left]
    intro ξ hU hB
    rcases hgt with hpos | hneg
    · have hn1 : (L : ℤ) + 1 ≤ n := by omega
      have hnr : (L : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn1
      have hcn : (2 * (L : ℝ) + 1) * (K : ℝ) ≤ c n := by dsimp only [c]; nlinarith
      linarith [hU.2, hB.1]
    · have hn1 : n ≤ -((L : ℤ) + 1) := by omega
      have hnr : (n : ℝ) ≤ -((L : ℝ) + 1) := by exact_mod_cast hn1
      have hcn : c n ≤ -(K : ℝ) := by dsimp only [c]; nlinarith
      linarith [hU.1, hB.2]
  have hshift_sub_B : ∀ n : ℤ, ∀ ω ∈ Ω, shiftSet n ω ⊆ B n := by
    rintro n ω hω _ ⟨ξ, hξ, rfl⟩
    have hξR := hΩsub ω hω hξ
    exact ⟨by dsimp only [c]; linarith [hξR.1], by dsimp only [c]; linarith [hξR.2]⟩
  -- 1. Pointwise formula for P'
  have hP'_ae : (P' : ℝ → ℂ) =ᵐ[volume]
      (fun x => eChar ((L : ℝ) * (K : ℝ)) x * q ((K : ℝ) * x) * (P : ℝ → ℂ) x) := by
    have hsum_ae := lp_coeFn_finset_sum modes (fun n => a n • modLp (c n) P)
    have hterm_ae : ∀ n ∈ modes, ((a n • modLp (c n) P : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
        fun x => a n * (eChar (c n) x * (P : ℝ → ℂ) x) := fun n _ => by
      filter_upwards [Lp.coeFn_smul (a n) (modLp (c n) P), modLp_coeFn (c n) P] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    have hall : ∀ᵐ x ∂volume, ∀ n ∈ modes,
        ((a n • modLp (c n) P : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x =
          a n * (eChar (c n) x * (P : ℝ → ℂ) x) :=
      (ae_ball_iff modes.countable_toSet).mpr hterm_ae
    filter_upwards [hsum_ae, hall] with x hx1 hx2
    change (∑ n ∈ modes, a n • modLp (c n) P : Lp ℂ 2 (volume : Measure ℝ)) x = _
    rw [hx1]
    have h2 : ∑ n ∈ modes, ((a n • modLp (c n) P : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x =
        ∑ n ∈ modes, a n * (eChar (c n) x * (P : ℝ → ℂ) x) :=
      Finset.sum_congr rfl fun n hn => hx2 n hn
    rw [h2]
    dsimp only [q, c]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    have he : eChar (((L : ℝ) + (n : ℝ)) * (K : ℝ)) x =
        eChar ((L : ℝ) * (K : ℝ)) x * eChar (n : ℝ) ((K : ℝ) * x) := by
      unfold eChar; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [he]; ring
  -- 2. Fourier support of P' in [-R', R']
  have hFP'_term_supp : ∀ n ∈ modes, ∀ᵐ ξ ∂volume, ξ ∉ B n →
      (Lp.fourierTransformₗᵢ ℝ ℂ (a n • modLp (c n) P) : ℝ → ℂ) ξ = 0 := fun n _ => by
    have hsm : (Lp.fourierTransformₗᵢ ℝ ℂ (a n • modLp (c n) P) : ℝ → ℂ) =ᵐ[volume]
        fun ξ => a n * (Lp.fourierTransformₗᵢ ℝ ℂ (modLp (c n) P) : ℝ → ℂ) ξ := by
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul (a n) (Lp.fourierTransformₗᵢ ℝ ℂ (modLp (c n) P))] with ξ hξ
      exact hξ
    filter_upwards [hsm, fourier_modLp_supp (c n) R P hPsupp] with ξ h1 h2 hnot
    rw [h1, h2 hnot, mul_zero]
  have hFP'_sum : (Lp.fourierTransformₗᵢ ℝ ℂ P' : ℝ → ℂ) =ᵐ[volume]
      fun ξ => ∑ n ∈ modes, (Lp.fourierTransformₗᵢ ℝ ℂ (a n • modLp (c n) P) : ℝ → ℂ) ξ := by
    have heq : Lp.fourierTransformₗᵢ ℝ ℂ P' = ∑ n ∈ modes, Lp.fourierTransformₗᵢ ℝ ℂ (a n • modLp (c n) P) :=
      map_sum (Lp.fourierTransformₗᵢ ℝ ℂ) _ modes
    have hcoe := lp_coeFn_finset_sum modes (fun n => Lp.fourierTransformₗᵢ ℝ ℂ (a n • modLp (c n) P))
    filter_upwards [hcoe] with ξ hξ
    rw [heq, hξ]
  have hP'_supp : ∀ᵐ ξ ∂volume, ξ ∉ Set.Icc (-R') R' →
      (Lp.fourierTransformₗᵢ ℝ ℂ P' : ℝ → ℂ) ξ = 0 := by
    have hall := (ae_ball_iff modes.countable_toSet).mpr hFP'_term_supp
    filter_upwards [hFP'_sum, hall] with ξ h1 h2 hnot
    rw [h1]
    exact Finset.sum_eq_zero fun n hn => h2 n hn (fun hB => hnot (hB_sub_R' n hn hB))
  -- 3. Exact L2 norm identity ‖P'‖² = (∑ ‖a n‖²) * ‖P‖²
  have hP'_norm : ‖P'‖ ^ 2 = (∑ n ∈ modes, ‖a n‖ ^ 2) * ‖P‖ ^ 2 := by
    rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map P', l2_norm_sq_eq_integral]
    have hall := (ae_ball_iff modes.countable_toSet).mpr hFP'_term_supp
    have hpt_sq : (fun ξ : ℝ => ‖(Lp.fourierTransformₗᵢ ℝ ℂ P' : ℝ → ℂ) ξ‖ ^ 2) =ᵐ[volume]
        fun ξ => ∑ n ∈ modes, ‖(Lp.fourierTransformₗᵢ ℝ ℂ (a n • modLp (c n) P) : ℝ → ℂ) ξ‖ ^ 2 := by
      filter_upwards [hFP'_sum, hall] with ξ h1 h2
      rw [h1]
      by_cases hex : ∃ n ∈ modes, ξ ∈ B n
      · obtain ⟨n₀, hn0, hξ0⟩ := hex
        have hzero : ∀ n ∈ modes, n ≠ n₀ →
            (Lp.fourierTransformₗᵢ ℝ ℂ (a n • modLp (c n) P) : ℝ → ℂ) ξ = 0 := fun n hn hne =>
          h2 n hn (Set.disjoint_left.mp (hB_disj n₀ n hne.symm) hξ0)
        rw [Finset.sum_eq_single n₀ (fun n hn hne => hzero n hn hne) (fun h => absurd hn0 h),
            Finset.sum_eq_single n₀ (fun n hn hne => by rw [hzero n hn hne]; simp) (fun h => absurd hn0 h)]
      · push Not at hex
        have hzero : ∀ n ∈ modes,
            (Lp.fourierTransformₗᵢ ℝ ℂ (a n • modLp (c n) P) : ℝ → ℂ) ξ = 0 := fun n hn =>
          h2 n hn (hex n hn)
        rw [Finset.sum_eq_zero hzero, Finset.sum_eq_zero (fun n hn => by rw [hzero n hn]; simp)]
        simp
    rw [integral_congr_ae hpt_sq, integral_finsetSum _ fun n _ =>
      (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ (a n • modLp (c n) P))).norm.integrable_sq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← l2_norm_sq_eq_integral, (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, norm_smul, modLp_norm, mul_pow]
  -- 4, 5, 6. Interval properties of Ω'
  have hΩ'_ord : ∀ ω ∈ Ω', ω.OrdConnected := by
    intro ω hω
    simp only [Ω', Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at hω
    rcases hω with rfl | ⟨n, _, ω₀, hω₀, rfl⟩
    · exact Set.ordConnected_Ico
    · exact ordConnected_image_add ω₀ (hΩ ω₀ hω₀) _
  have hΩ'_sub : ∀ ω ∈ Ω', ω ⊆ Set.Icc (-R') R' := by
    intro ω hω
    simp only [Ω', Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at hω
    rcases hω with rfl | ⟨n, hn, ω₀, hω₀, rfl⟩
    · intro ξ hξ
      have hDLr : (L : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDL.le
      have hR'_nn : 0 ≤ R' := by dsimp only [R']; positivity
      exact ⟨by linarith [hξ.1], by dsimp only [R']; nlinarith [hξ.2, hKpos, hDLr, hR]⟩
    · exact (hshift_sub_B n ω₀ hω₀).trans (hB_sub_R' n (Finset.mem_filter.mp hn).1)
  have hΩ'_disj : (Ω' : Set (Set ℝ)).PairwiseDisjoint id := by
    intro ω₁ h₁ ω₂ h₂ hne
    simp only [Finset.mem_coe, Ω', Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at h₁ h₂
    rcases h₁ with rfl | ⟨n₁, hn₁, α₁, hα₁, rfl⟩
    · rcases h₂ with rfl | ⟨n₂, hn₂, α₂, hα₂, rfl⟩
      · exact absurd rfl hne
      · exact (hhigh_disj_U n₂ hn₂).mono_right (hshift_sub_B n₂ α₂ hα₂)
    · rcases h₂ with rfl | ⟨n₂, hn₂, α₂, hα₂, rfl⟩
      · exact ((hhigh_disj_U n₁ hn₁).mono_right (hshift_sub_B n₁ α₁ hα₁)).symm
      · by_cases hn : n₁ = n₂
        · subst hn
          have hαne : α₁ ≠ α₂ := fun h => hne (by rw [h])
          dsimp only [Function.onFun, id]
          rw [Set.disjoint_left]
          rintro _ ⟨ξ₁, hξ₁, rfl⟩ ⟨ξ₂, hξ₂, heq⟩
          have hξeq : ξ₁ = ξ₂ := by linarith
          subst hξeq
          exact Set.disjoint_left.mp (hΩdisj hα₁ hα₂ hαne) hξ₁ hξ₂
        · exact (hB_disj n₁ n₂ hn).mono (hshift_sub_B n₁ α₁ hα₁) (hshift_sub_B n₂ α₂ hα₂)
  -- 7. Exact projection formulas & pointwise square-function recursion!
  -- First: Unew projection = ∑_{|n|≤l} a n • modLp (c n) P
  have hProj_U : OMA.S_arxiv_2308_01442.fourierRestriction Unew Set.ordConnected_Ico P' =
      ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), a n • modLp (c n) P := by
    dsimp only [P']
    rw [fourierRestriction_sum]
    have hlow_sub_modes : Finset.Icc (-(l : ℤ)) (l : ℤ) ⊆ modes := by
      intro n hn; simp only [modes, Finset.mem_Icc] at hn ⊢; omega
    rw [← Finset.sum_subset hlow_sub_modes]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have habs : |n| ≤ (l : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hn)
      exact fourierRestriction_eq_self_of_subset Unew (B n) Set.ordConnected_Ico
        (a n • modLp (c n) P) (hFP'_term_supp n (hlow_sub_modes hn)) (hlow_sub_U n habs)
    · intro n hn hnotlow
      have hgt_l : (l : ℤ) < |n| := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnotlow
        rw [lt_abs]
        rcases hnotlow with h | h
        · right; omega
        · left; omega
      by_cases hleL : |n| ≤ (L : ℤ)
      · rw [hguard n hgt_l hleL, zero_smul, fourierRestriction_zero]
      · push Not at hleL
        have hnh : n ∈ highModes := Finset.mem_filter.mpr ⟨hn, hleL⟩
        exact fourierRestriction_eq_zero_of_disjoint Unew (B n) Set.ordConnected_Ico
          (a n • modLp (c n) P) (hFP'_term_supp n hn) (hhigh_disj_U n hnh)
  have hProj_U_ae :
      (OMA.S_arxiv_2308_01442.fourierRestriction Unew Set.ordConnected_Ico P' : ℝ → ℂ) =ᵐ[volume]
        fun x => eChar ((L : ℝ) * (K : ℝ)) x * g0 ((K : ℝ) * x) * (P : ℝ → ℂ) x := by
    rw [hProj_U]
    have hsum_ae := lp_coeFn_finset_sum (Finset.Icc (-(l : ℤ)) (l : ℤ)) (fun n => a n • modLp (c n) P)
    have hall : ∀ᵐ x ∂volume, ∀ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        ((a n • modLp (c n) P : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x =
          a n * (eChar (c n) x * (P : ℝ → ℂ) x) :=
      (ae_ball_iff (Finset.Icc (-(l : ℤ)) (l : ℤ)).countable_toSet).mpr fun n _ => by
        filter_upwards [Lp.coeFn_smul (a n) (modLp (c n) P), modLp_coeFn (c n) P] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [hsum_ae, hall] with x hx1 hx2
    rw [hx1, Finset.sum_congr rfl fun n hn => hx2 n hn]
    dsimp only [g0, c]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    have he : eChar (((L : ℝ) + (n : ℝ)) * (K : ℝ)) x =
        eChar ((L : ℝ) * (K : ℝ)) x * eChar (n : ℝ) ((K : ℝ) * x) := by
      unfold eChar; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [he]; ring
  -- Second: high-copy projection H_{shiftSet n ω} P' = a n • modLp (c n) (H_ω P)
  have hProj_copy : ∀ (n : ℤ), n ∈ highModes → ∀ (ω : Set ℝ) (hω : ω ∈ Ω),
      OMA.S_arxiv_2308_01442.fourierRestriction (shiftSet n ω)
        (ordConnected_image_add ω (hΩ ω hω) (c n)) P' =
      a n • modLp (c n) (OMA.S_arxiv_2308_01442.fourierRestriction ω (hΩ ω hω) P) := by
    intro n hn ω hω
    have hn_m : n ∈ modes := (Finset.mem_filter.mp hn).1
    dsimp only [P']
    rw [fourierRestriction_sum, Finset.sum_eq_single n]
    · rw [fourierRestriction_smul, fourierRestriction_modLp]
    · intro m hm hmn
      exact fourierRestriction_eq_zero_of_disjoint (shiftSet n ω) (B m) _
        (a m • modLp (c m) P) (hFP'_term_supp m hm)
        ((hB_disj n m hmn.symm).mono_left (hshift_sub_B n ω hω))
    · intro h; exact absurd hn_m h
  have hU_notMem : Unew ∉ highModes.biUnion (fun n => Ω.image (shiftSet n)) := by
    intro hmem
    simp only [Finset.mem_biUnion, Finset.mem_image] at hmem
    obtain ⟨n, hn, ω, hω, heq⟩ := hmem
    have hdisj := (hhigh_disj_U n hn).mono_right (hshift_sub_B n ω hω)
    rw [heq] at hdisj
    have hne : Unew.Nonempty := ⟨0, le_rfl, by positivity⟩
    obtain ⟨ξ, hξ⟩ := hne
    exact Set.disjoint_left.mp hdisj hξ hξ
  -- Bijection on nonempty intervals Ω_ne := Ω.filter Set.Nonempty
  let Ωne : Finset (Set ℝ) := Ω.filter (fun ω => ω.Nonempty)
  let pairs : Finset (ℤ × Set ℝ) := highModes ×ˢ Ωne
  have hpair_inj : Set.InjOn (fun p : ℤ × Set ℝ => shiftSet p.1 p.2) (pairs : Set (ℤ × Set ℝ)) := by
    rintro ⟨n₁, α₁⟩ h₁ ⟨n₂, α₂⟩ h₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, pairs, Finset.mem_product, Ωne, Finset.mem_filter] at h₁ h₂
    obtain ⟨ξ₀, hξ₀⟩ := h₁.2.2
    have hξ_in : ξ₀ + c n₁ ∈ shiftSet n₂ α₂ := by
      change ξ₀ + ((L : ℝ) + (n₁ : ℝ)) * (K : ℝ) ∈ shiftSet n₂ α₂
      rw [← heq]; exact ⟨ξ₀, hξ₀, rfl⟩
    have hn_eq : n₁ = n₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hB_disj n₁ n₂ hne)
        (hshift_sub_B n₁ α₁ h₁.2.1 ⟨ξ₀, hξ₀, rfl⟩)
        (hshift_sub_B n₂ α₂ h₂.2.1 hξ_in)
    subst hn_eq
    have hα_eq : α₁ = α₂ := by
      ext ξ
      constructor
      · intro hξ
        have : ξ + c n₁ ∈ shiftSet n₁ α₂ := by
          change ξ + ((L : ℝ) + (n₁ : ℝ)) * (K : ℝ) ∈ shiftSet n₁ α₂
          rw [← heq]; exact ⟨ξ, hξ, rfl⟩
        obtain ⟨η, hη, hηeq⟩ := this
        have : ξ = η := by linarith
        rwa [this]
      · intro hξ
        have : ξ + c n₁ ∈ shiftSet n₁ α₁ := by
          change ξ + ((L : ℝ) + (n₁ : ℝ)) * (K : ℝ) ∈ shiftSet n₁ α₁
          rw [heq]; exact ⟨ξ, hξ, rfl⟩
        obtain ⟨η, hη, hηeq⟩ := this
        have : ξ = η := by linarith
        rwa [this]
    rw [hα_eq]
  have hcopy_eq_ae : ∀ (n : ℤ), n ∈ highModes → ∀ (ω : Set ℝ) (hω : ω ∈ Ω),
      (fun x => ‖OMA.S_arxiv_2308_01442.fourierRestriction (shiftSet n ω)
          (ordConnected_image_add ω (hΩ ω hω) (c n)) P' x‖ ^ 2) =ᵐ[volume]
        fun x => ‖a n‖ ^ 2 * ‖OMA.S_arxiv_2308_01442.fourierRestriction ω (hΩ ω hω) P x‖ ^ 2 := by
    intro n hn ω hω
    rw [hProj_copy n hn ω hω]
    filter_upwards [Lp.coeFn_smul (a n) (modLp (c n) (OMA.S_arxiv_2308_01442.fourierRestriction ω (hΩ ω hω) P)),
      modLp_coeFn (c n) (OMA.S_arxiv_2308_01442.fourierRestriction ω (hΩ ω hω) P)] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, norm_mul, norm_mul, norm_eChar, one_mul, mul_pow]
  have hempty_zero : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      OMA.S_arxiv_2308_01442.fourierRestriction (∅ : Set ℝ) Set.ordConnected_empty f = 0 := fun f =>
    fourierRestriction_eq_zero_of_disjoint ∅ Set.univ Set.ordConnected_empty f
      (Eventually.of_forall fun _ h => absurd (Set.mem_univ _) h) (Set.empty_disjoint _)
  -- Assemble the pointwise recursion a.e.
  refine ⟨hP'_ae, hP'_supp, hP'_norm, hΩ'_ord, hΩ'_disj, hΩ'_sub, ?_⟩
  have hpair_ae : ∀ᵐ x ∂volume, ∀ (p : ℤ × Set ℝ) (hp : p ∈ pairs),
      ‖OMA.S_arxiv_2308_01442.fourierRestriction (shiftSet p.1 p.2)
          (ordConnected_image_add p.2 (hΩ p.2 (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1) (c p.1)) P' x‖ ^ 2 =
        ‖a p.1‖ ^ 2 * ‖OMA.S_arxiv_2308_01442.fourierRestriction p.2
          (hΩ p.2 (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1) P x‖ ^ 2 := by
    have hall : ∀ᵐ x ∂volume, ∀ p : {q // q ∈ pairs},
        ‖OMA.S_arxiv_2308_01442.fourierRestriction (shiftSet p.1.1 p.1.2)
            (ordConnected_image_add p.1.2 (hΩ p.1.2 (Finset.mem_filter.mp (Finset.mem_product.mp p.2).2).1) (c p.1.1)) P' x‖ ^ 2 =
          ‖a p.1.1‖ ^ 2 * ‖OMA.S_arxiv_2308_01442.fourierRestriction p.1.2
            (hΩ p.1.2 (Finset.mem_filter.mp (Finset.mem_product.mp p.2).2).1) P x‖ ^ 2 := by
      rw [ae_all_iff]
      rintro ⟨⟨n, ω⟩, hp⟩
      have hp' := Finset.mem_product.mp hp
      have hω' := Finset.mem_filter.mp hp'.2
      exact hcopy_eq_ae n hp'.1 ω hω'.1
    filter_upwards [hall] with x hx p hp
    exact hx ⟨p, hp⟩
  have hempty_ae : ∀ᵐ x ∂volume,
      (OMA.S_arxiv_2308_01442.fourierRestriction (∅ : Set ℝ) Set.ordConnected_empty P' : ℝ → ℂ) x = 0 ∧
      (OMA.S_arxiv_2308_01442.fourierRestriction (∅ : Set ℝ) Set.ordConnected_empty P : ℝ → ℂ) x = 0 := by
    rw [hempty_zero P', hempty_zero P]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx
    exact ⟨hx, hx⟩
  filter_upwards [hProj_U_ae, hpair_ae, hempty_ae] with x hxU hxpair hxempty
  -- Rewrite LHS sum over Ω'.attach as Unew + sum over rest
  let rest : Finset (Set ℝ) := highModes.biUnion (fun n => Ω.image (shiftSet n))
  let restNe : Finset (Set ℝ) := pairs.image (fun p => shiftSet p.1 p.2)
  have hrestNe_sub : ∀ ω ∈ restNe, ω ∈ Ω' := fun ω hm => by
    simp only [restNe, Finset.mem_image, pairs, Finset.mem_product, Ωne, Finset.mem_filter] at hm
    obtain ⟨⟨n, α⟩, ⟨hn, hα, _⟩, rfl⟩ := hm
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩)
  have hLHS_split :
      ∑ ω ∈ Ω'.attach, ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ'_ord ω.1 ω.2) P' x‖ ^ 2 =
      ‖OMA.S_arxiv_2308_01442.fourierRestriction Unew Set.ordConnected_Ico P' x‖ ^ 2 +
      ∑ ω ∈ restNe.attach, ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1
        (hΩ'_ord ω.1 (hrestNe_sub ω.1 ω.2)) P' x‖ ^ 2 := by
    -- Express both sums via ∑ ω ∈ S, if h : ω.OrdConnected then ... else 0
    have hval : ∀ (S : Finset (Set ℝ)) (hS : ∀ ω ∈ S, ω.OrdConnected),
        ∑ ω ∈ S.attach, ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hS ω.1 ω.2) P' x‖ ^ 2 =
        ∑ ω ∈ S, if h : ω.OrdConnected then ‖OMA.S_arxiv_2308_01442.fourierRestriction ω h P' x‖ ^ 2 else 0 := by
      intro S hS
      rw [← Finset.sum_attach (s := S)]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [dif_pos (hS ω.1 ω.2)]
    rw [hval Ω' hΩ'_ord, hval restNe (fun ω hω => hΩ'_ord ω (hrestNe_sub ω hω))]
    change ∑ ω ∈ insert Unew rest, _ = _
    rw [Finset.sum_insert hU_notMem, dif_pos Set.ordConnected_Ico]
    congr 1
    have hsub_ne : restNe ⊆ rest := by
      intro ω hω
      simp only [restNe, Finset.mem_image, pairs, Finset.mem_product, Ωne, Finset.mem_filter] at hω
      obtain ⟨⟨n, α⟩, ⟨hn, hα, _⟩, rfl⟩ := hω
      exact Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩
    symm
    refine Finset.sum_subset hsub_ne fun ω hω hnot => ?_
    simp only [Finset.mem_biUnion, Finset.mem_image] at hω
    obtain ⟨n, hn, α, hα, rfl⟩ := hω
    have hα_empty : ¬ α.Nonempty := by
      intro hne
      exact hnot (Finset.mem_image.mpr ⟨(n, α), Finset.mem_product.mpr ⟨hn, Finset.mem_filter.mpr ⟨hα, hne⟩⟩, rfl⟩)
    have hαe : α = ∅ := Set.not_nonempty_iff_eq_empty.mp hα_empty
    subst hαe
    simp only [shiftSet, Set.image_empty, dif_pos Set.ordConnected_empty, hxempty.1, norm_zero, sq, mul_zero]
  rw [hLHS_split]
  -- Evaluate first term
  have hterm1 : ‖OMA.S_arxiv_2308_01442.fourierRestriction Unew Set.ordConnected_Ico P' x‖ ^ 2 =
      ‖g0 ((K : ℝ) * x)‖ ^ 2 * ‖(P : ℝ → ℂ) x‖ ^ 2 := by
    rw [hxU, norm_mul, norm_mul, norm_eChar, one_mul, mul_pow]
  -- Evaluate second term via Finset.sum_image using hpair_inj
  have hterm2 :
      ∑ ω ∈ restNe.attach, ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1
        (hΩ'_ord ω.1 (hrestNe_sub ω.1 ω.2)) P' x‖ ^ 2 =
      (∑ n ∈ highModes, ‖a n‖ ^ 2) *
        ∑ ω ∈ Ω.attach, ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) P x‖ ^ 2 := by
    have h1 : ∑ ω ∈ restNe.attach, ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1
        (hΩ'_ord ω.1 (hrestNe_sub ω.1 ω.2)) P' x‖ ^ 2 =
        ∑ ω ∈ restNe, if h : ω.OrdConnected then ‖OMA.S_arxiv_2308_01442.fourierRestriction ω h P' x‖ ^ 2 else 0 := by
      rw [← Finset.sum_attach (s := restNe)]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [dif_pos]
    rw [h1, Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq => hpair_inj hp₁ hp₂ heq)]
    have h2 : ∑ p ∈ pairs, (if h : (shiftSet p.1 p.2).OrdConnected then
          ‖OMA.S_arxiv_2308_01442.fourierRestriction (shiftSet p.1 p.2) h P' x‖ ^ 2 else 0) =
        ∑ p ∈ pairs, ‖a p.1‖ ^ 2 *
          (if h : p.2.OrdConnected then ‖OMA.S_arxiv_2308_01442.fourierRestriction p.2 h P x‖ ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_product.mp hp
      have hω' := Finset.mem_filter.mp hp'.2
      rw [dif_pos (ordConnected_image_add p.2 (hΩ p.2 hω'.1) (c p.1)), dif_pos (hΩ p.2 hω'.1)]
      exact hxpair p hp
    rw [h2, Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    have h3 : ∑ ω ∈ Ω.attach, ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) P x‖ ^ 2 =
        ∑ ω ∈ Ω, if h : ω.OrdConnected then ‖OMA.S_arxiv_2308_01442.fourierRestriction ω h P x‖ ^ 2 else 0 := by
      rw [← Finset.sum_attach (s := Ω)]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [dif_pos (hΩ ω.1 ω.2)]
    have h4 : ∑ ω ∈ Ωne, (if h : ω.OrdConnected then ‖OMA.S_arxiv_2308_01442.fourierRestriction ω h P x‖ ^ 2 else 0) =
        ∑ ω ∈ Ω, (if h : ω.OrdConnected then ‖OMA.S_arxiv_2308_01442.fourierRestriction ω h P x‖ ^ 2 else 0) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ω hω hnot => ?_
      have hne : ¬ ω.Nonempty := fun h => hnot (Finset.mem_filter.mpr ⟨hω, h⟩)
      have hωe : ω = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst hωe
      simp only [dif_pos Set.ordConnected_empty, hxempty.2, norm_zero, sq, mul_zero]
    rw [h3, ← h4, Finset.sum_mul]
  rw [hterm1, hterm2]

private lemma minkowski_square_perturbation (Ω : Finset (Set ℝ))
    (hΩ : ∀ ω ∈ Ω, ω.OrdConnected) (hdisj : (Ω : Set (Set ℝ)).PairwiseDisjoint id)
    (E : Set ℝ) (hE : MeasurableSet E) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    Real.sqrt (∫ x in E, ∑ ω ∈ Ω.attach, ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) f x‖ ^ 2) ≤
    Real.sqrt (∫ x in E, ∑ ω ∈ Ω.attach, ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) g x‖ ^ 2) +
    ‖f - g‖ := by
  let Hf : Ω → Lp ℂ 2 (volume : Measure ℝ) := fun ω => OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) f
  let Hg : Ω → Lp ℂ 2 (volume : Measure ℝ) := fun ω => OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) g
  let Hd : Ω → Lp ℂ 2 (volume : Measure ℝ) := fun ω => OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) (f - g)
  have hadd : ∀ ω : {x // x ∈ Ω}, Hf ω = Hg ω + Hd ω := fun ω => by
    dsimp only [Hf, Hg, Hd]
    rw [← fourierRestriction_add, add_sub_cancel]
  have hint_g : IntegrableOn (fun x => ∑ ω ∈ Ω.attach, ‖(Hg ω : ℝ → ℂ) x‖ ^ 2) E volume :=
    (integrable_finsetSum _ fun ω _ => (Lp.memLp (Hg ω)).norm.integrable_sq).integrableOn
  have hint_d : IntegrableOn (fun x => ∑ ω ∈ Ω.attach, ‖(Hd ω : ℝ → ℂ) x‖ ^ 2) E volume :=
    (integrable_finsetSum _ fun ω _ => (Lp.memLp (Hd ω)).norm.integrable_sq).integrableOn
  have hint_f : IntegrableOn (fun x => ∑ ω ∈ Ω.attach, ‖(Hf ω : ℝ → ℂ) x‖ ^ 2) E volume :=
    (integrable_finsetSum _ fun ω _ => (Lp.memLp (Hf ω)).norm.integrable_sq).integrableOn
  -- For any t > 0: ‖a + b‖² ≤ (1 + t) ‖a‖² + (1 + t⁻¹) ‖b‖²
  have hamgm : ∀ t : ℝ, 0 < t →
      ∫ x in E, ∑ ω ∈ Ω.attach, ‖(Hf ω : ℝ → ℂ) x‖ ^ 2 ≤
      (1 + t) * (∫ x in E, ∑ ω ∈ Ω.attach, ‖(Hg ω : ℝ → ℂ) x‖ ^ 2) +
      (1 + t⁻¹) * (∫ x in E, ∑ ω ∈ Ω.attach, ‖(Hd ω : ℝ → ℂ) x‖ ^ 2) := by
    intro t ht
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_g.const_mul (1 + t)) (hint_d.const_mul (1 + t⁻¹))]
    refine setIntegral_mono_ae_restrict hint_f
      ((hint_g.const_mul (1 + t)).add (hint_d.const_mul (1 + t⁻¹))) ?_
    have hall : ∀ᵐ x ∂volume, ∀ ω : {s // s ∈ Ω}, (Hf ω : ℝ → ℂ) x = (Hg ω : ℝ → ℂ) x + (Hd ω : ℝ → ℂ) x := by
      rw [ae_all_iff]
      intro ω
      have h1 := hadd ω
      filter_upwards [Lp.coeFn_add (Hg ω) (Hd ω)] with x hx
      rw [h1, hx, Pi.add_apply]
    filter_upwards [ae_restrict_of_ae hall] with x hx
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [hx ω]
    have htri : ‖(Hg ω : ℝ → ℂ) x + (Hd ω : ℝ → ℂ) x‖ ≤ ‖(Hg ω : ℝ → ℂ) x‖ + ‖(Hd ω : ℝ → ℂ) x‖ :=
      norm_add_le _ _
    set u := ‖(Hg ω : ℝ → ℂ) x‖
    set v := ‖(Hd ω : ℝ → ℂ) x‖
    have hsq1 : ‖(Hg ω : ℝ → ℂ) x + (Hd ω : ℝ → ℂ) x‖ ^ 2 ≤ (u + v) ^ 2 := by gcongr
    have hsq2 : 0 ≤ (Real.sqrt t * u - (Real.sqrt t)⁻¹ * v) ^ 2 := sq_nonneg _
    have hcross : 2 * u * v ≤ t * u ^ 2 + t⁻¹ * v ^ 2 := by
      have he : (Real.sqrt t * u - (Real.sqrt t)⁻¹ * v) ^ 2 =
          t * u ^ 2 + t⁻¹ * v ^ 2 - 2 * u * v := by
        have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
        ring_nf
        rw [hsqt, inv_pow, hsqt]
        field_simp [hst]
      linarith
    linarith [show (u + v) ^ 2 = u ^ 2 + 2 * u * v + v ^ 2 by ring]
  set A := ∫ x in E, ∑ ω ∈ Ω.attach, ‖(Hf ω : ℝ → ℂ) x‖ ^ 2
  set B := ∫ x in E, ∑ ω ∈ Ω.attach, ‖(Hg ω : ℝ → ℂ) x‖ ^ 2
  set C := ∫ x in E, ∑ ω ∈ Ω.attach, ‖(Hd ω : ℝ → ℂ) x‖ ^ 2
  have hA_nn : 0 ≤ A := setIntegral_nonneg hE fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ B := setIntegral_nonneg hE fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC_nn : 0 ≤ C := setIntegral_nonneg hE fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC_le : C ≤ ‖f - g‖ ^ 2 := by
    have h1 : C ≤ ∫ x : ℝ, ∑ ω ∈ Ω.attach, ‖(Hd ω : ℝ → ℂ) x‖ ^ 2 :=
      setIntegral_le_integral (integrable_finsetSum _ fun ω _ => (Lp.memLp (Hd ω)).norm.integrable_sq)
        (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h2 : ∫ x : ℝ, ∑ ω ∈ Ω.attach, ‖(Hd ω : ℝ → ℂ) x‖ ^ 2 = ∑ ω ∈ Ω.attach, ‖Hd ω‖ ^ 2 := by
      rw [integral_finsetSum _ fun ω _ => (Lp.memLp (Hd ω)).norm.integrable_sq]
      refine Finset.sum_congr rfl fun ω _ => (l2_norm_sq_eq_integral (Hd ω)).symm
    have h3 : ∑ ω ∈ Ω.attach, ‖Hd ω‖ ^ 2 ≤ ‖f - g‖ ^ 2 :=
      sum_norm_sq_fourierRestriction_le Ω id hΩ hdisj (f - g)
    linarith
  have hAC : A ≤ (Real.sqrt B + Real.sqrt C) ^ 2 := by
    by_cases hB0 : B = 0
    · by_cases hC0 : C = 0
      · have h1 := hamgm 1 one_pos
        rw [hB0, hC0] at h1
        have : A ≤ 0 := by linarith
        rw [hB0, hC0, Real.sqrt_zero]; linarith
      · have hCpos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
        have hlim : ∀ ε : ℝ, 0 < ε → A ≤ (1 + ε) * C := fun ε hε => by
          have h1 := hamgm (ε⁻¹) (inv_pos.mpr hε)
          rw [hB0, mul_zero, zero_add, inv_inv] at h1
          exact h1
        have hAC' : A ≤ C := by
          by_contra hgt; push Not at hgt
          have hε : 0 < (A - C) / (2 * C) := by positivity
          have h1 := hlim _ hε
          have : (1 + (A - C) / (2 * C)) * C = (A + C) / 2 := by field_simp [hCpos.ne']; ring
          linarith
        rw [hB0, Real.sqrt_zero, zero_add, Real.sq_sqrt hC_nn]; exact hAC'
    · by_cases hC0 : C = 0
      · have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have hlim : ∀ ε : ℝ, 0 < ε → A ≤ (1 + ε) * B := fun ε hε => by
          have h1 := hamgm ε hε
          rw [hC0, mul_zero, add_zero] at h1
          exact h1
        have hAB' : A ≤ B := by
          by_contra hgt; push Not at hgt
          have hε : 0 < (A - B) / (2 * B) := by positivity
          have h1 := hlim _ hε
          have : (1 + (A - B) / (2 * B)) * B = (A + B) / 2 := by field_simp [hBpos.ne']; ring
          linarith
        rw [hC0, Real.sqrt_zero, add_zero, Real.sq_sqrt hB_nn]; exact hAB'
      · have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have hCpos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
        have ht : 0 < Real.sqrt C / Real.sqrt B := div_pos (Real.sqrt_pos.mpr hCpos) (Real.sqrt_pos.mpr hBpos)
        have h1 := hamgm (Real.sqrt C / Real.sqrt B) ht
        have heq : (1 + Real.sqrt C / Real.sqrt B) * B +
            (1 + (Real.sqrt C / Real.sqrt B)⁻¹) * C = (Real.sqrt B + Real.sqrt C) ^ 2 := by
          have hsb : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
          have hsc : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hCpos).ne'
          have hBsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_nn
          have hCsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC_nn
          rw [inv_div]
          field_simp [hsb, hsc]
          nlinarith [hBsq, hCsq]
        linarith
  have hsqrtC : Real.sqrt C ≤ ‖f - g‖ := by
    calc Real.sqrt C ≤ Real.sqrt (‖f - g‖ ^ 2) := Real.sqrt_le_sqrt hC_le
      _ = ‖f - g‖ := Real.sqrt_sq (norm_nonneg _)
  calc Real.sqrt A ≤ Real.sqrt ((Real.sqrt B + Real.sqrt C) ^ 2) := Real.sqrt_le_sqrt hAC
    _ = Real.sqrt B + Real.sqrt C := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ ≤ Real.sqrt B + ‖f - g‖ := by linarith

/-! #### Thin-set concentration theorem (Theorem 1.2 / Lemma 5.1) -/

private lemma fourier_cutoff_tendsto (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun n : ℕ =>
      ‖OMA.S_arxiv_2308_01442.fourierRestriction (Set.Icc (-(n : ℝ)) (n : ℝ)) Set.ordConnected_Icc f - f‖ ^ 2)
      atTop (𝓝 0) := by
  have hnorm_eq : ∀ n : ℕ,
      ‖OMA.S_arxiv_2308_01442.fourierRestriction (Set.Icc (-(n : ℝ)) (n : ℝ)) Set.ordConnected_Icc f - f‖ ^ 2 =
      ∫ ξ : ℝ, (Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ.indicator (fun ξ => ‖(Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ‖ ^ 2) ξ := by
    intro n
    rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, map_sub, l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Lp.fourierTransformₗᵢ ℝ ℂ
        (OMA.S_arxiv_2308_01442.fourierRestriction (Set.Icc (-(n : ℝ)) (n : ℝ)) Set.ordConnected_Icc f))
        (Lp.fourierTransformₗᵢ ℝ ℂ f),
      fourier_fourierRestriction_coeFn (Set.Icc (-(n : ℝ)) (n : ℝ)) Set.ordConnected_Icc f] with ξ h1 h2
    rw [h1, Pi.sub_apply, h2]
    by_cases hξ : ξ ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
    · rw [Set.indicator_of_mem hξ, sub_self, norm_zero, sq, mul_zero,
        Set.indicator_of_notMem (by simpa using hξ)]
    · rw [Set.indicator_of_notMem hξ, zero_sub, norm_neg,
        Set.indicator_of_mem (by simpa using hξ)]
  simp_rw [hnorm_eq]
  have hbound : Integrable (fun ξ : ℝ => ‖(Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).norm.integrable_sq
  have hlim := tendsto_integral_of_dominated_convergence
    (fun ξ : ℝ => ‖(Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ‖ ^ 2)
    (fun n => (hbound.aestronglyMeasurable.indicator measurableSet_Icc.compl))
    hbound
    (fun n => Eventually.of_forall fun ξ => by
      by_cases hξ : ξ ∈ (Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ
      · rw [Set.indicator_of_mem hξ, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      · rw [Set.indicator_of_notMem hξ, norm_zero]; exact sq_nonneg _)
    (Eventually.of_forall fun ξ => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |ξ| + 1)] with n hn
      have habs : |ξ| ≤ (n : ℝ) := by
        have h1 : |ξ| ≤ (Nat.ceil |ξ| : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil |ξ| : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show Nat.ceil |ξ| ≤ n by omega)
        linarith
      rw [abs_le] at habs
      have hmem : ξ ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := habs
      rw [Set.indicator_of_notMem (by simpa using hmem)])
  simpa using hlim

private lemma hasSum_Icc_tendsto {α : Type*} [NormedAddCommGroup α] {f : ℤ → α} {L : α}
    (hf : HasSum f L) :
    Tendsto (fun D : ℕ => ∑ n ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), f n) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hf
  obtain ⟨s₀, hs₀⟩ := hf ε hε
  let D₀ : ℕ := s₀.sup (fun n => n.natAbs)
  refine ⟨D₀, fun D hD => ?_⟩
  apply hs₀
  intro n hn
  rw [Finset.mem_Icc]
  have hle : n.natAbs ≤ D := le_trans (Finset.le_sup (f := Int.natAbs) hn) hD
  have h1 : |n| ≤ (D : ℤ) := by
    have : (n.natAbs : ℤ) ≤ (D : ℤ) := by exact_mod_cast hle
    rwa [← Int.abs_eq_natAbs] at this
  exact abs_le.mp h1

private lemma thin_set_factor_setup (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ (l D N : ℕ) (g : ℝ → ℂ) (a : ℤ → ℂ) (Bq tailN : ℝ),
      1 ≤ l ∧ 2 * l + 2 < D ∧ 1 ≤ N ∧
      Continuous g ∧ Function.Periodic g 1 ∧
      (∀ t : ℝ, Int.fract t ∉ Set.Icc (1 / 16 : ℝ) (3 / 16) → g t = 0) ∧
      (∀ n : ℤ, (l : ℤ) < |n| → |n| ≤ (2 * l + 2 : ℤ) → a n = 0) ∧
      2 ≤ Bq ∧ 0 ≤ tailN ∧
      (∑ n ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ‖a n‖ ^ 2) ≤ 1 ∧
      99 / 100 < (∑ n ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ‖a n‖ ^ 2) ^ N ∧
      0 < (∫ t in (9 / 16 - δ / 64)..(9 / 16 + δ / 64),
            ‖∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), a n * eChar (n : ℝ) t‖ ^ 2) ∧
      66 / 100 < (∫ t in (9 / 16 - δ / 64)..(9 / 16 + δ / 64),
            ‖∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), a n * eChar (n : ℝ) t‖ ^ 2) * (95 / 100) *
          ∑ j ∈ Finset.range N,
            (∑ n ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun n => ((2 * l + 2 : ℕ) : ℤ) < |n|), ‖a n‖ ^ 2) ^ j ∧
      (∀ t : ℝ, ‖g t‖ ≤ Bq) ∧
      (∀ t : ℝ, ‖(∑ n ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), a n * eChar (n : ℝ) t) - g t‖ ≤ tailN) ∧
      (∀ t : ℝ, ‖∑ n ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), a n * eChar (n : ℝ) t‖ ≤ Bq) ∧
      (N : ℝ) * tailN * Bq ^ N < 1 / 100 := by
  classical
  obtain ⟨l, g, p, a, hl1, hp_pos, hp_lt1, hg_cont, hg_per, hg_supp, hg_L2,
      ha_def, ha_sum, hg_hasSum, ha_low, ha_guard, hg0_conc⟩ :=
    exists_prescribed_factor δ (1 / 4) hδ hδ1 (by norm_num) (by norm_num)
  let L : ℕ := 2 * l + 2
  let g0 : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), a n * eChar (n : ℝ) t
  let σ : ℝ := ∫ t in (9 / 16 - δ / 64)..(9 / 16 + δ / 64), ‖g0 t‖ ^ 2
  have hσ_gt : p * (3 / 4) < σ := by
    simpa only [σ, g0, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using hg0_conc
  have hσ_pos : 0 < σ := by linarith [mul_pos hp_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  -- 1. Choose N ≥ 1 so that σ * ∑_{j < N} (1 - p)^j > 7 / 10
  have hpow0 : Tendsto (fun N : ℕ => (1 - p) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  rw [Metric.tendsto_atTop] at hpow0
  obtain ⟨N0, hN0⟩ := hpow0 (1 / 15) (by norm_num)
  let N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left _ _
  have h1pN : (1 - p) ^ N < 1 / 15 := by
    have h1 := hN0 N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) N)] at h1
    exact h1
  have hgeom_ideal : 7 / 10 < σ * ∑ j ∈ Finset.range N, (1 - p) ^ j := by
    have hsum : ∑ j ∈ Finset.range N, (1 - p) ^ j = (1 - (1 - p) ^ N) / p := by
      rw [geom_sum_eq (by linarith)]; field_simp [hp_pos.ne']; ring
    rw [hsum]
    have h1 : 14 / 15 < 1 - (1 - p) ^ N := by linarith
    have h2 : (14 / 15) / p < (1 - (1 - p) ^ N) / p := div_lt_div_of_pos_right h1 hp_pos
    calc (7 / 10 : ℝ) = p * (3 / 4) * ((14 / 15) / p) := by field_simp [hp_pos.ne']; ring
      _ < σ * ((1 - (1 - p) ^ N) / p) := by
          exact mul_lt_mul'' hσ_gt h2 (by positivity) (by positivity)
  -- 2. Uniform bound B_g ≥ 1 on g, and Parseval ∑' n, ‖a n‖² = 1
  obtain ⟨Bg0, hBg0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn (s := Set.Icc (0 : ℝ) 1))
  let Bg : ℝ := max 1 Bg0
  have hBg_ge1 : 1 ≤ Bg := le_max_left _ _
  have hBg_pos : 0 < Bg := by linarith
  have hg_bound : ∀ t : ℝ, ‖g t‖ ≤ Bg := by
    intro t
    have hper_t : g t = g (Int.fract t) := by
      have h1 := hg_per.int_mul ⌊t⌋ (Int.fract t)
      simp only [mul_one, Int.fract_add_floor] at h1
      exact h1
    rw [hper_t]
    exact le_trans (hBg0 (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩) (le_max_right _ _)
  let Bq : ℝ := Bg + 1
  have hBq_ge2 : 2 ≤ Bq := by dsimp only [Bq]; linarith
  have hBq_pos : 0 < Bq := by linarith
  have hParseval_g : HasSum (fun n : ℤ => ‖a n‖ ^ 2) 1 := by
    have hg_memLp : MemLp g 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      MemLp.of_bound hg_cont.aestronglyMeasurable Bg (Eventually.of_forall hg_bound)
    have hp := hasSum_sq_fourierCoeffOn (a := (0 : ℝ)) (b := 1) (hab := by norm_num) (f := g) hg_memLp
    have hcoeff : ∀ n : ℤ, fourierCoeffOn (by norm_num : (0 : ℝ) < 1) g n = a n := by
      intro n
      rw [fourierCoeffOn_eq_integral, ha_def n]
      simp only [sub_zero, div_one, one_smul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [smul_eq_mul, fourier_coe_apply]
      have hchar : Complex.exp (2 * Real.pi * Complex.I * (-n : ℤ) * t / ((1 - 0 : ℝ) : ℂ)) =
          eChar (-(n : ℝ)) t := by
        unfold eChar; congr 1; push_cast; ring
      rw [hchar, mul_comm]
    simp_rw [hcoeff] at hp
    have hp' : HasSum (fun n : ℤ => ‖a n‖ ^ 2) (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) := by
      simpa [sub_zero, div_one] using hp
    rwa [hg_L2] at hp'
  have hlow_sum_p : ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖a n‖ ^ 2 = p := by
    have hsub : Finset.Icc (-(l : ℤ)) (l : ℤ) ⊆ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
      intro n hn; simp only [Finset.mem_Icc] at hn ⊢; dsimp only [L]; omega
    rw [← Finset.sum_subset hsub]
    · have hterm : ∀ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), ‖a n‖ ^ 2 = p * (2 * (l : ℝ) + 1)⁻¹ := by
        intro n hn
        have habs : |n| ≤ (l : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hn)
        rw [ha_low n habs]
        simp only [dirichletCoeff, habs, ↓reduceIte, norm_mul, norm_inv, norm_eChar, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, inv_pow, Real.sq_sqrt hp_pos.le,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (l : ℝ) + 1)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.card_Icc]
      have hcard : ((l : ℤ) + 1 - -(l : ℤ)).toNat = 2 * l + 1 := by omega
      rw [hcard, nsmul_eq_mul]
      push_cast
      field_simp [(by positivity : (2 * (l : ℝ) + 1) ≠ 0)]
    · intro n hn hnot
      have hgt : (l : ℤ) < |n| := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        rw [lt_abs]; rcases hnot with h | h <;> [right; left] <;> omega
      rw [ha_guard n hgt (abs_le.mpr (Finset.mem_Icc.mp hn))]; simp
  -- 3. Choose truncation degree D > L via Tendsto as D → ∞
  let qnorm : ℕ → ℝ := fun D => ∑ n ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ‖a n‖ ^ 2
  let θfun : ℕ → ℝ := fun D => ∑ n ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun n => (L : ℤ) < |n|), ‖a n‖ ^ 2
  let tailNorm : ℕ → ℝ := fun D => (∑' n : ℤ, ‖a n‖) - ∑ n ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ‖a n‖
  have hqnorm_lim : Tendsto qnorm atTop (𝓝 1) := hasSum_Icc_tendsto hParseval_g
  have hθ_eq : ∀ D : ℕ, L ≤ D → θfun D = qnorm D - p := by
    intro D hD
    dsimp only [θfun, qnorm]
    have hsub : Finset.Icc (-(L : ℤ)) (L : ℤ) ⊆ Finset.Icc (-(D : ℤ)) (D : ℤ) := by
      intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    have hpart : (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun n => (L : ℤ) < |n|) =
        Finset.Icc (-(D : ℤ)) (D : ℤ) \ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc, lt_abs, not_and_or, not_le]
      omega
    rw [hpart, Finset.sum_sdiff_eq_sub hsub, hlow_sum_p]
  have hθ_lim : Tendsto θfun atTop (𝓝 (1 - p)) := by
    refine (hqnorm_lim.sub tendsto_const_nhds).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop L] with D hD
    exact (hθ_eq D hD).symm
  have htail_lim : Tendsto tailNorm atTop (𝓝 0) := by
    have h1 := hasSum_Icc_tendsto ha_sum.hasSum
    simpa [tailNorm] using (tendsto_const_nhds (x := ∑' n : ℤ, ‖a n‖)).sub h1
  have hpow_lim : Tendsto (fun D : ℕ => qnorm D ^ N) atTop (𝓝 1) := by
    simpa using hqnorm_lim.pow N
  have hgeom_lim : Tendsto (fun D : ℕ => σ * (95 / 100) * ∑ j ∈ Finset.range N, θfun D ^ j) atTop
      (𝓝 (σ * (95 / 100) * ∑ j ∈ Finset.range N, (1 - p) ^ j)) := by
    refine tendsto_const_nhds.mul ?_
    exact tendsto_finsetSum _ fun j _ => hθ_lim.pow j
  have hev1 : ∀ᶠ D in atTop, L < D := Filter.eventually_gt_atTop L
  have hev2 : ∀ᶠ D in atTop, tailNorm D < min 1 (1 / (100 * (N : ℝ) * Bq ^ N)) := by
    have hpos : 0 < min (1 : ℝ) (1 / (100 * (N : ℝ) * Bq ^ N)) := lt_min one_pos (by positivity)
    exact (tendsto_order.mp htail_lim).2 _ hpos
  have hev3 : ∀ᶠ D in atTop, 99 / 100 < qnorm D ^ N :=
    (tendsto_order.mp hpow_lim).1 (99 / 100) (by norm_num)
  have hev4 : ∀ᶠ D in atTop, 66 / 100 < σ * (95 / 100) * ∑ j ∈ Finset.range N, θfun D ^ j := by
    refine (tendsto_order.mp hgeom_lim).1 (66 / 100) ?_
    have : (66 / 100 : ℝ) < (95 / 100) * (7 / 10) := by norm_num
    have h1 : (95 / 100) * (7 / 10) < (95 / 100) * (σ * ∑ j ∈ Finset.range N, (1 - p) ^ j) := by
      gcongr
    linarith
  obtain ⟨D, ⟨hDL, hDtail⟩, ⟨hDqpow, hDgeom⟩⟩ := ((hev1.and hev2).and (hev3.and hev4)).exists
  let modes : Finset ℤ := Finset.Icc (-(D : ℤ)) (D : ℤ)
  let highModes : Finset ℤ := modes.filter (fun n => (L : ℤ) < |n|)
  let q : ℝ → ℂ := fun t => ∑ n ∈ modes, a n * eChar (n : ℝ) t
  let θ : ℝ := θfun D
  have hqnorm_le1 : qnorm D ≤ 1 := sum_le_hasSum modes (fun _ _ => sq_nonneg _) hParseval_g
  have hθ_nn : 0 ≤ θ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Uniform error bound ‖q t - g t‖ ≤ tailNorm D
  have hqg_err : ∀ t : ℝ, ‖q t - g t‖ ≤ tailNorm D := by
    intro t
    have hhs_fin : HasSum (fun n : ℤ => if n ∈ modes then a n * eChar (n : ℝ) t else 0) (q t) := by
      simpa [q] using hasSum_sum_of_ne_finset_zero (s := modes)
        (f := fun n : ℤ => if n ∈ modes then a n * eChar (n : ℝ) t else 0)
        (fun n hn => if_neg hn)
    have hhs_diff : HasSum (fun n : ℤ => if n ∈ modes then (0 : ℂ) else -(a n * eChar (n : ℝ) t)) (q t - g t) := by
      refine (hhs_fin.sub (hg_hasSum t)).congr_fun fun n => ?_
      by_cases hn : n ∈ modes <;> simp [hn]
    have hhs_norm : HasSum (fun n : ℤ => if n ∈ modes then (0 : ℝ) else ‖a n‖) (tailNorm D) := by
      have h1 : HasSum (fun n : ℤ => if n ∈ modes then ‖a n‖ else 0) (∑ n ∈ modes, ‖a n‖) := by
        simpa using hasSum_sum_of_ne_finset_zero (s := modes)
          (f := fun n : ℤ => if n ∈ modes then ‖a n‖ else 0) (fun n hn => if_neg hn)
      refine (ha_sum.hasSum.sub h1).congr_fun fun n => ?_
      by_cases hn : n ∈ modes <;> simp [hn]
    have hnorm_le : ∀ n : ℤ, ‖if n ∈ modes then (0 : ℂ) else -(a n * eChar (n : ℝ) t)‖ ≤
        if n ∈ modes then (0 : ℝ) else ‖a n‖ := fun n => by
      by_cases hn : n ∈ modes
      · simp [hn]
      · simp [hn, norm_eChar]
    calc ‖q t - g t‖ = ‖∑' n : ℤ, if n ∈ modes then (0 : ℂ) else -(a n * eChar (n : ℝ) t)‖ := by
          rw [hhs_diff.tsum_eq]
      _ ≤ ∑' n : ℤ, ‖if n ∈ modes then (0 : ℂ) else -(a n * eChar (n : ℝ) t)‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hhs_norm.summable)
      _ ≤ ∑' n : ℤ, (if n ∈ modes then (0 : ℝ) else ‖a n‖) :=
          Summable.tsum_le_tsum hnorm_le
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hhs_norm.summable) hhs_norm.summable
      _ = tailNorm D := hhs_norm.tsum_eq
  have htail_nn : 0 ≤ tailNorm D := by
    have := hqg_err 0; linarith [norm_nonneg (q 0 - g 0)]
  have hq_bound : ∀ t : ℝ, ‖q t‖ ≤ Bq := fun t => by
    have h1 := hqg_err t
    have h2 : tailNorm D ≤ 1 := (lt_of_lt_of_le hDtail (min_le_left _ _)).le
    have h3 : ‖q t‖ ≤ ‖q t - g t‖ + ‖g t‖ := by simpa using norm_add_le (q t - g t) (g t)
    dsimp only [Bq]; linarith [hg_bound t]
  have htail_small : (N : ℝ) * tailNorm D * Bq ^ N < 1 / 100 := by
    have h1 : tailNorm D < 1 / (100 * (N : ℝ) * Bq ^ N) := lt_of_lt_of_le hDtail (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  exact ⟨l, D, N, g, a, Bq, tailNorm D, hl1, hDL, hN1, hg_cont, hg_per, hg_supp, ha_guard,
    hBq_ge2, htail_nn, hqnorm_le1, hDqpow, hσ_pos, hDgeom,
    fun t => le_trans (hg_bound t) (by dsimp only [Bq]; linarith),
    hqg_err, hq_bound, htail_small⟩

private lemma thin_set_base_cutoff (t₀ Bq : ℝ) (N : ℕ) (hBq_ge2 : 2 ≤ Bq) :
    ∃ (f0 P0 : Lp ℂ 2 (volume : Measure ℝ)) (R0 : ℝ),
      (∀ᵐ x ∂volume, x ∉ Set.Ioo t₀ (t₀ + 1) → (f0 : ℝ → ℂ) x = 0) ∧
      ‖f0‖ = 1 ∧ 0 < R0 ∧
      (∀ᵐ ξ ∂volume, ξ ∉ Set.Icc (-R0) R0 → (Lp.fourierTransformₗᵢ ℝ ℂ P0 : ℝ → ℂ) ξ = 0) ∧
      ‖P0 - f0‖ * Bq ^ N < 1 / 100 ∧
      ‖P0‖ ≤ 1 ∧ 98 / 100 < ‖P0‖ ^ 2 := by
  have hBq_pos : 0 < Bq := by linarith only [hBq_ge2]
  let U : Set ℝ := Set.Ioo t₀ (t₀ + 1)
  have hf0_memLp : MemLp (U.indicator (fun _ => (1 : ℂ))) 2 volume :=
    memLp_indicator_const 2 isOpen_Ioo.measurableSet (1 : ℂ) (Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
  let f0 : Lp ℂ 2 (volume : Measure ℝ) := hf0_memLp.toLp (U.indicator (fun _ => (1 : ℂ)))
  have hf0_supp : ∀ᵐ x ∂volume, x ∉ U → (f0 : ℝ → ℂ) x = 0 := by
    filter_upwards [hf0_memLp.coeFn_toLp] with x hx hnot
    rw [hx, Set.indicator_of_notMem hnot]
  have hf0_norm : ‖f0‖ = 1 := by
    have hsq : ‖f0‖ ^ 2 = 1 := by
      rw [l2_norm_sq_eq_integral]
      have h1 : (fun x => ‖(f0 : ℝ → ℂ) x‖ ^ 2) =ᵐ[volume] U.indicator (fun _ => (1 : ℝ)) := by
        filter_upwards [hf0_memLp.coeFn_toLp] with x hx
        rw [hx]; by_cases h : x ∈ U <;> simp [Set.indicator, h]
      rw [integral_congr_ae h1, integral_indicator isOpen_Ioo.measurableSet, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo]
      simp
    nlinarith only [hsq, norm_nonneg f0]
  have hcut_lim := fourier_cutoff_tendsto f0
  have hε0_pos : 0 < (1 / (100 * Bq ^ N)) ^ 2 := by positivity
  obtain ⟨R0_nat, hR0_gt1, hR0_err⟩ :=
    ((Filter.eventually_ge_atTop (1 : ℕ)).and ((tendsto_order.mp hcut_lim).2 _ hε0_pos)).exists
  let R0 : ℝ := (R0_nat : ℝ)
  have hR0_pos : 0 < R0 := Nat.cast_pos.mpr (by omega)
  let P0 : Lp ℂ 2 (volume : Measure ℝ) :=
    OMA.S_arxiv_2308_01442.fourierRestriction (Set.Icc (-R0) R0) Set.ordConnected_Icc f0
  have hP0_err : ‖P0 - f0‖ < 1 / (100 * Bq ^ N) := by
    have h1 : ‖P0 - f0‖ ^ 2 < (1 / (100 * Bq ^ N)) ^ 2 := hR0_err
    have hpos : (0 : ℝ) < 1 / (100 * Bq ^ N) := by positivity
    nlinarith only [h1, norm_nonneg (P0 - f0), hpos]
  have hP0_err_scaled : ‖P0 - f0‖ * Bq ^ N < 1 / 100 := by
    rw [lt_div_iff₀ (by positivity)] at hP0_err; linarith only [hP0_err]
  have hP0_norm_le1 : ‖P0‖ ≤ 1 := by
    calc ‖P0‖ ≤ ‖f0‖ := norm_fourierRestriction_le (Set.Icc (-R0) R0) Set.ordConnected_Icc f0
      _ = 1 := hf0_norm
  have hP0_norm_sq_ge : 98 / 100 < ‖P0‖ ^ 2 := by
    have hdiff : ‖P0 - f0‖ < 1 / 100 := by
      have hBqN : (1 : ℝ) ≤ Bq ^ N := one_le_pow₀ (by linarith only [hBq_ge2])
      nlinarith only [hP0_err_scaled, hBqN, norm_nonneg (P0 - f0)]
    have htri : ‖f0‖ - ‖P0‖ ≤ ‖f0 - P0‖ := norm_sub_norm_le f0 P0
    rw [hf0_norm, norm_sub_rev] at htri
    have hP0_gt : 99 / 100 < ‖P0‖ := by linarith only [htri, hdiff]
    nlinarith only [hP0_gt]
  exact ⟨f0, P0, R0, hf0_supp, hf0_norm, hR0_pos,
    fourier_fourierRestriction_supp _ Set.ordConnected_Icc f0,
    hP0_err_scaled, hP0_norm_le1, hP0_norm_sq_ge⟩

private lemma thin_set_bV_setup (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (l : ℕ) (a : ℤ → ℂ) :
    let g0 : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), a n * eChar (n : ℝ) t
    let bV : ℝ → ℝ := fun t => (Vset δ).indicator (fun s => ‖g0 s‖ ^ 2) (Int.fract t)
    let Bg0 : ℝ := (∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), ‖a n‖) ^ 2
    Continuous g0 ∧ Function.Periodic bV 1 ∧ Measurable bV ∧ 0 ≤ Bg0 ∧
      (∀ t : ℝ, |bV t| ≤ Bg0) ∧
      (∫ t in (0 : ℝ)..1, bV t = ∫ t in (9 / 16 - δ / 64)..(9 / 16 + δ / 64), ‖g0 t‖ ^ 2) ∧
      (∀ t : ℝ, Int.fract t ∈ Vset δ → bV t = ‖g0 t‖ ^ 2) := by
  intro g0 bV Bg0
  have hg0_cont : Continuous g0 :=
    continuous_finsetSum (Finset.Icc (-(l : ℤ)) (l : ℤ)) fun n _ =>
      continuous_const.mul (continuous_eChar_right (n : ℝ))
  have hbV_per : Function.Periodic bV 1 := fun t => by simp [bV, Int.fract_add_one]
  have hbV_meas : Measurable bV := by
    have h1 : Measurable (fun s : ℝ => (Vset δ).indicator (fun r => ‖g0 r‖ ^ 2) s) :=
      (hg0_cont.norm.pow 2).measurable.indicator isOpen_Ioo.measurableSet
    exact h1.comp measurable_fract
  have hBg0_nn : 0 ≤ Bg0 := sq_nonneg _
  have hbV_bound : ∀ t : ℝ, |bV t| ≤ Bg0 := fun t => by
    have hg0_le : ∀ s : ℝ, ‖g0 s‖ ^ 2 ≤ Bg0 := fun s => by
      have h1 : ‖g0 s‖ ≤ ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), ‖a n‖ := by
        calc ‖∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), a n * eChar (n : ℝ) s‖
            ≤ ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), ‖a n * eChar (n : ℝ) s‖ := norm_sum_le _ _
          _ = ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), ‖a n‖ :=
              Finset.sum_congr rfl fun n _ => by rw [norm_mul, norm_eChar, mul_one]
      dsimp only [Bg0]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    by_cases h : Int.fract t ∈ Vset δ
    · simp only [bV, Set.indicator_of_mem h]
      rw [abs_of_nonneg (sq_nonneg _)]
      exact hg0_le _
    · simp only [bV, Set.indicator_of_notMem h, abs_zero]; exact hBg0_nn
  have hbV_int : ∫ t in (0 : ℝ)..1, bV t = ∫ t in (9 / 16 - δ / 64)..(9 / 16 + δ / 64), ‖g0 t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have heq_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        bV t = (Vset δ).indicator (fun s => ‖g0 s‖ ^ 2) t := by
      have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne1] with t ht ht1
      have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩
      simp only [bV, hfr]
    rw [integral_congr_ae heq_ae]
    rw [setIntegral_indicator (show MeasurableSet (Vset δ) from isOpen_Ioo.measurableSet)]
    have hVsub : Set.Ioc (0 : ℝ) 1 ∩ Vset δ = Vset δ := by
      rw [Set.inter_eq_right]
      intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hIoo_eq : ∫ t in Vset δ, ‖g0 t‖ ^ 2 = ∫ t in Set.Ioc (9 / 16 - δ / 64) (9 / 16 + δ / 64), ‖g0 t‖ ^ 2 :=
      setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [hVsub, hIoo_eq, ← intervalIntegral.integral_of_le (by linarith : 9 / 16 - δ / 64 ≤ 9 / 16 + δ / 64)]
  have hbV_eq_g0 : ∀ t : ℝ, Int.fract t ∈ Vset δ → bV t = ‖g0 t‖ ^ 2 := by
    intro t ht
    simp only [bV, Set.indicator_of_mem ht]
    have hg0_per : Function.Periodic g0 1 := fun s => by
      dsimp only [g0]; refine Finset.sum_congr rfl fun n _ => by rw [eChar_int_add_one]
    have h1 := hg0_per.int_mul ⌊t⌋ (Int.fract t)
    simp only [mul_one, Int.fract_add_floor] at h1
    rw [h1]
  exact ⟨hg0_cont, hbV_per, hbV_meas, hBg0_nn, hbV_bound, hbV_int, hbV_eq_g0⟩

private theorem thin_set_concentration (t₀ δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ (E F : Set ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) (Ω : Finset (Set ℝ))
      (hΩ : ∀ ω ∈ Ω, ω.OrdConnected),
      IsOpen E ∧ E ⊆ Set.Ioo t₀ (t₀ + 1) ∧ E.Nonempty ∧
      MeasurableSet F ∧ F ⊆ Set.Ioo t₀ (t₀ + 1) ∧
      (∀ᵐ x ∂volume, x ∉ F → (u : ℝ → ℂ) x = 0) ∧
      0 < ‖u‖ ∧
      (∀ y ∈ F, maxHL E y ≤ ENNReal.ofReal (δ / 2)) ∧
      (Ω : Set (Set ℝ)).PairwiseDisjoint id ∧
      (1 / 2 : ℝ) * ‖u‖ ^ 2 <
        ∫ x in E, ∑ ω ∈ Ω.attach,
          ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) u x‖ ^ 2 := by
  classical
  obtain ⟨l, D, N, g, a, Bq, tailN, hl1, hDL, hN1, hg_cont, hg_per, hg_supp, ha_guard,
      hBq_ge2, htail_nn, hqnorm_le1, hDqpow, hσ_pos, hDgeom, hg_bound, hqg_err, hq_bound, htail_small⟩ :=
    thin_set_factor_setup δ hδ hδ1
  let L : ℕ := 2 * l + 2
  let modes : Finset ℤ := Finset.Icc (-(D : ℤ)) (D : ℤ)
  let highModes : Finset ℤ := modes.filter (fun n => (L : ℤ) < |n|)
  let g0 : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), a n * eChar (n : ℝ) t
  let q : ℝ → ℂ := fun t => ∑ n ∈ modes, a n * eChar (n : ℝ) t
  let σ : ℝ := ∫ t in (9 / 16 - δ / 64)..(9 / 16 + δ / 64), ‖g0 t‖ ^ 2
  let qnorm : ℕ → ℝ := fun D' => ∑ n ∈ Finset.Icc (-(D' : ℤ)) (D' : ℤ), ‖a n‖ ^ 2
  let θ : ℝ := ∑ n ∈ highModes, ‖a n‖ ^ 2
  let tailNorm : ℕ → ℝ := fun _ => tailN
  have hBq_pos : 0 < Bq := by linarith only [hBq_ge2]
  have hθ_nn : 0 ≤ θ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- 4. Base indicator f₀ = 1_{U} on U = (t₀, t₀ + 1), and cutoff P₀ = H_{[-R₀, R₀]} f₀
  let U : Set ℝ := Set.Ioo t₀ (t₀ + 1)
  have hU_meas : MeasurableSet U := isOpen_Ioo.measurableSet
  obtain ⟨f0, P0, R0, hf0_supp, hf0_norm, hR0_pos, hP0_supp, hP0_err_scaled, hP0_norm_le1, hP0_norm_sq_ge⟩ :=
    thin_set_base_cutoff t₀ Bq N hBq_ge2
  -- Choose averaging margin τ > 0 so that (σ * 95/100 - τ) * ∑_{j < N} θ^j > 64 / 100
  let Sgeom : ℝ := ∑ j ∈ Finset.range N, θ ^ j
  have hSgeom_pos : 0 < Sgeom := by
    have h0 : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr hN1
    have hle : θ ^ 0 ≤ Sgeom := Finset.single_le_sum (fun j _ => pow_nonneg hθ_nn j) h0
    simp only [pow_zero] at hle; linarith only [hle]
  let τ : ℝ := (1 / 100) / Sgeom
  have hτ_pos : 0 < τ := by positivity
  have htarget_64 : 64 / 100 < (σ * (95 / 100) - τ) * Sgeom := by
    have h1 : (σ * (95 / 100) - τ) * Sgeom = σ * (95 / 100) * Sgeom - 1 / 100 := by
      dsimp only [τ]; field_simp [hSgeom_pos.ne']
    rw [h1]; linarith only [hDgeom]
  -- Auxiliary periodic function b_V(t) = 1_{Vset δ}(fract t) * ‖g0 t‖²
  let bV : ℝ → ℝ := fun t => (Vset δ).indicator (fun s => ‖g0 s‖ ^ 2) (Int.fract t)
  let Bg0 : ℝ := (∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), ‖a n‖) ^ 2
  obtain ⟨hg0_cont, hbV_per, hbV_meas, hBg0_nn, hbV_bound, hbV_int, hbV_eq_g0⟩ :=
    thin_set_bV_setup δ hδ hδ1 l a
  -- 5. Induction on k ≤ N building K : ℕ → ℕ, R, P, u, Ω
  let FsetN : (ℕ → ℕ) → ℕ → Set ℝ := fun K k =>
    {x : ℝ | ∀ i < k, Int.fract ((K i : ℝ) * x) ∈ Iset}
  let AsetN : (ℕ → ℕ) → ℕ → Set ℝ := fun K j =>
    {x : ℝ | x ∈ FsetN K j ∧ Int.fract ((K j : ℝ) * x) ∈ Vset δ}
  let EsetN : (ℕ → ℕ) → ℕ → Set ℝ := fun K k =>
    ⋃ j < k, AsetN K j
  have hFsetN_meas : ∀ K k, MeasurableSet (FsetN K k) := fun K k => by
    have heq : FsetN K k = ⋂ (i : ℕ) (_ : i < k), {x : ℝ | Int.fract ((K i : ℝ) * x) ∈ Iset} := by
      ext x; simp [FsetN]
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_Icc.preimage (measurable_fract.comp (measurable_const.mul measurable_id))
  have hAsetN_meas : ∀ K j, MeasurableSet (AsetN K j) := fun K j =>
    (hFsetN_meas K j).inter (isOpen_Ioo.measurableSet.preimage
      (measurable_fract.comp (measurable_const.mul measurable_id)))
  have hEsetN_meas : ∀ K k, MeasurableSet (EsetN K k) := fun K k =>
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hAsetN_meas K j
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ (K : ℕ → ℕ) (R : ℝ) (P u : Lp ℂ 2 (volume : Measure ℝ))
        (Ω : Finset (Set ℝ)) (hΩ : ∀ ω ∈ Ω, ω.OrdConnected),
        (∀ i < k, 1 ≤ K i) ∧
        (∀ i j, i < j → j < k → 4 * K i ∣ K j) ∧
        0 < R ∧
        (∀ᵐ ξ ∂volume, ξ ∉ Set.Icc (-R) R → (Lp.fourierTransformₗᵢ ℝ ℂ P : ℝ → ℂ) ξ = 0) ∧
        ‖P‖ ^ 2 = qnorm D ^ k * ‖P0‖ ^ 2 ∧
        (∀ᵐ x ∂volume, x ∉ U ∩ FsetN K k → (u : ℝ → ℂ) x = 0) ∧
        ‖u‖ ≤ Bq ^ k ∧
        ‖P - u‖ ≤ ‖P0 - f0‖ * Bq ^ k + (k : ℝ) * tailNorm D * Bq ^ k ∧
        (Ω : Set (Set ℝ)).PairwiseDisjoint id ∧
        (∀ ω ∈ Ω, ω ⊆ Set.Icc (-R) R) ∧
        (σ * (95 / 100) - τ) * ∑ j ∈ Finset.range k, θ ^ j ≤
          ∫ x in U ∩ EsetN K k, ∑ ω ∈ Ω.attach,
            ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) P x‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => 1, R0, P0, f0, ∅, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ _ _ hj => absurd hj (Nat.not_lt_zero _),
        hR0_pos, hP0_supp,
        by simp, ?_, by simp [hf0_norm], by simp, by simp,
        fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
      · filter_upwards [hf0_supp] with x hx hnot
        exact hx fun hU => hnot ⟨hU, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      · simp
    | succ k ih =>
      intro hk1
      obtain ⟨K, R, P, u, Ω, hΩ, hKpos, hKdiv, hR, hPsupp, hPnorm, husupp, hunorm, hPudiff,
          hΩdisj, hΩsub, hEnergy⟩ := ih (Nat.le_of_succ_le hk1)
      -- Lower bound ∫_{U ∩ FsetN K k} ‖P‖² ≥ 95 / 100
      have hP_on_F : 95 / 100 ≤ ∫ x in U ∩ FsetN K k, ‖(P : ℝ → ℂ) x‖ ^ 2 := by
        have hP_int : Integrable (fun x => ‖(P : ℝ → ℂ) x‖ ^ 2) volume :=
          (Lp.memLp P).norm.integrable_sq
        have hsplit := integral_add_compl (hU_meas.inter (hFsetN_meas K k)) hP_int
        have hcomp_le : ∫ x in (U ∩ FsetN K k)ᶜ, ‖(P : ℝ → ℂ) x‖ ^ 2 ≤ ‖P - u‖ ^ 2 := by
          have h1 : ∫ x in (U ∩ FsetN K k)ᶜ, ‖(P : ℝ → ℂ) x‖ ^ 2 =
              ∫ x in (U ∩ FsetN K k)ᶜ, ‖((P - u : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x‖ ^ 2 := by
            refine setIntegral_congr_ae (hU_meas.inter (hFsetN_meas K k)).compl ?_
            filter_upwards [husupp, Lp.coeFn_sub P u] with x hxu hsub hxnot
            rw [hsub, Pi.sub_apply, hxu hxnot, sub_zero]
          rw [h1, l2_norm_sq_eq_integral]
          exact setIntegral_le_integral (Lp.memLp (P - u)).norm.integrable_sq
            (Eventually.of_forall fun _ => sq_nonneg _)
        have hPudiff_lt : ‖P - u‖ < 1 / 50 := by
          have hkN : k ≤ N := Nat.le_of_succ_le hk1
          have hBq_le : Bq ^ k ≤ Bq ^ N := pow_le_pow_right₀ (by linarith) hkN
          have h1 : ‖P0 - f0‖ * Bq ^ k ≤ ‖P0 - f0‖ * Bq ^ N :=
            mul_le_mul_of_nonneg_left hBq_le (norm_nonneg _)
          have h2 : (k : ℝ) * tailNorm D * Bq ^ k ≤ (N : ℝ) * tailNorm D * Bq ^ N := by
            have hkr : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
            gcongr
          linarith
        have hPnorm_ge : (99 / 100) * (98 / 100) < ‖P‖ ^ 2 := by
          have hqpow_ge : qnorm D ^ N ≤ qnorm D ^ k :=
            pow_le_pow_of_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _) hqnorm_le1 (Nat.le_of_succ_le hk1)
          rw [hPnorm]
          have h1 : (99 / 100 : ℝ) < qnorm D ^ k := lt_of_lt_of_le hDqpow hqpow_ge
          exact mul_lt_mul'' h1 hP0_norm_sq_ge (by norm_num) (by norm_num)
        have htot : ‖P‖ ^ 2 = ∫ x : ℝ, ‖(P : ℝ → ℂ) x‖ ^ 2 := l2_norm_sq_eq_integral P
        have herr_sq : ‖P - u‖ ^ 2 < 1 / 2500 := by nlinarith only [hPudiff_lt, norm_nonneg (P - u)]
        linarith only [hsplit, hcomp_le, hPnorm_ge, htot, herr_sq]
      -- Choose next scale K_new using periodic_avg_tendsto
      let h_int : ℝ → ℝ := (U ∩ FsetN K k).indicator (fun x => ‖(P : ℝ → ℂ) x‖ ^ 2)
      have hh_int : Integrable h_int volume :=
        ((Lp.memLp P).norm.integrable_sq).indicator (isOpen_Ioo.measurableSet.inter (hFsetN_meas K k))
      obtain ⟨K_min, hKmin1, hKmin⟩ :=
        periodic_avg_tendsto h_int bV hh_int hbV_per hbV_meas Bg0 hBg0_nn hbV_bound τ hτ_pos
      let mult : ℕ := if h0 : k = 0 then 1 else 4 * K (k - 1)
      have hmult_pos : 1 ≤ mult := by
        dsimp only [mult]; split_ifs with h0
        · exact le_rfl
        · have := hKpos (k - 1) (by omega); omega
      let m_sc : ℕ := max K_min (Nat.ceil (2 * R) + 1)
      let K_new : ℕ := mult * m_sc
      have hKnew_pos : 1 ≤ K_new := by
        have hm1 : 1 ≤ m_sc := le_trans hKmin1 (le_max_left _ _)
        exact Nat.mul_pos hmult_pos hm1
      have hKnew_min : K_min ≤ K_new :=
        le_trans (le_max_left _ _) (Nat.le_mul_of_pos_left m_sc hmult_pos)
      have hKnew_R : 2 * R < (K_new : ℝ) := by
        have h1 : Nat.ceil (2 * R) + 1 ≤ m_sc := le_max_right _ _
        have h2 : m_sc ≤ K_new := Nat.le_mul_of_pos_left m_sc hmult_pos
        have h3 : (Nat.ceil (2 * R) : ℝ) + 1 ≤ (K_new : ℝ) := by exact_mod_cast (show Nat.ceil (2 * R) + 1 ≤ K_new by omega)
        linarith only [h3, Nat.le_ceil (2 * R)]
      let K' : ℕ → ℕ := fun i => if i = k then K_new else K i
      have hK'_lt : ∀ i < k, K' i = K i := fun i hi => by simp [K', Nat.ne_of_lt hi]
      have hK'_eq : K' k = K_new := by simp [K']
      have hK'_pos : ∀ i < k + 1, 1 ≤ K' i := fun i hi => by
        by_cases hik : i = k
        · rw [hik, hK'_eq]; exact hKnew_pos
        · rw [hK'_lt i (by omega)]; exact hKpos i (by omega)
      have hK'_div : ∀ i j, i < j → j < k + 1 → 4 * K' i ∣ K' j := by
        intro i j hij hj
        by_cases hjk : j = k
        · subst j
          rw [hK'_lt i hij, hK'_eq]
          have hk0 : k ≠ 0 := by omega
          have hmult_eq : mult = 4 * K (k - 1) := by simp [mult, hk0]
          by_cases hi1 : i = k - 1
          · rw [hi1]; exact ⟨m_sc, by dsimp only [K_new]; rw [hmult_eq]⟩
          · have hdiv1 : 4 * K i ∣ K (k - 1) := hKdiv i (k - 1) (by omega) (by omega)
            have hdiv2 : K (k - 1) ∣ K_new := ⟨4 * m_sc, by dsimp only [K_new]; rw [hmult_eq]; ring⟩
            exact dvd_trans hdiv1 hdiv2
        · rw [hK'_lt i (by omega), hK'_lt j (by omega)]; exact hKdiv i j hij (by omega)
      have hFsetN_eq : FsetN K' k = FsetN K k := by
        ext x; simp only [FsetN, Set.mem_ofPred_eq]
        exact forall₂_congr fun i hi => by rw [hK'_lt i hi]
      have hEsetN_eq : EsetN K' k = EsetN K k := by
        ext x; simp only [EsetN, AsetN, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
        refine exists_congr fun j => and_congr_right fun hj => ?_
        rw [hK'_lt j hj]
        refine and_congr_left fun _ => ?_
        exact forall₂_congr fun i hi => by rw [hK'_lt i (lt_trans hi hj)]
      -- Apply spectral_step
      have hspec := spectral_step hl1 hDL a ha_guard P R hR hPsupp Ω hΩ hΩdisj hΩsub K_new hKnew_R
      dsimp only at hspec
      obtain ⟨hP'_ae, hP'_supp, hP'_norm, hΩ'_ord, hΩ'_disj, hΩ'_sub, hQ_rec⟩ := hspec
      let P' : Lp ℂ 2 (volume : Measure ℝ) :=
        ∑ n ∈ modes, a n • modLp (((L : ℝ) + (n : ℝ)) * (K_new : ℝ)) P
      let R' : ℝ := R + ((D : ℝ) + (L : ℝ)) * (K_new : ℝ)
      let Ω' : Finset (Set ℝ) :=
        insert (Set.Ico 0 (2 * (L : ℝ) * (K_new : ℝ)))
          (highModes.biUnion fun n => Ω.image (fun ω => (fun ξ => ξ + ((L : ℝ) + (n : ℝ)) * (K_new : ℝ)) '' ω))
      -- Define u' = eChar (L * K_new) x * g (K_new * x) * u x
      have hu'_memLp : MemLp (fun x => eChar ((L : ℝ) * (K_new : ℝ)) x * g ((K_new : ℝ) * x) * (u : ℝ → ℂ) x) 2 volume := by
        refine ((Lp.memLp u).norm.const_mul Bq).mono'
          (((continuous_eChar_right _).mul (hg_cont.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
            (Lp.memLp u).aestronglyMeasurable) ?_
        filter_upwards with x
        rw [norm_mul, norm_mul, norm_eChar, one_mul]
        exact mul_le_mul_of_nonneg_right (hg_bound _) (norm_nonneg _)
      let u' : Lp ℂ 2 (volume : Measure ℝ) := hu'_memLp.toLp _
      have hu'_supp : ∀ᵐ x ∂volume, x ∉ U ∩ FsetN K' (k + 1) → (u' : ℝ → ℂ) x = 0 := by
        filter_upwards [hu'_memLp.coeFn_toLp, husupp] with x hx1 hx2 hnot
        rw [hx1]
        by_cases hU : x ∈ U ∩ FsetN K k
        · have hnotI : Int.fract ((K_new : ℝ) * x) ∉ Iset := by
            intro hI
            apply hnot
            refine ⟨hU.1, fun i hi => ?_⟩
            by_cases hik : i = k
            · rw [hik, hK'_eq]; exact hI
            · rw [hK'_lt i (by omega)]; exact hU.2 i (by omega)
          have hnot16 : Int.fract ((K_new : ℝ) * x) ∉ Set.Icc (1 / 16 : ℝ) (3 / 16) := fun h16 =>
            hnotI ⟨by linarith [h16.1], by linarith [h16.2]⟩
          rw [hg_supp _ hnot16, mul_zero, zero_mul]
        · rw [hx2 hU, mul_zero]
      have hu'_norm : ‖u'‖ ≤ Bq ^ (k + 1) := by
        have h1 : ‖u'‖ ^ 2 ≤ Bq ^ 2 * ‖u‖ ^ 2 := by
          rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral, ← integral_const_mul]
          refine integral_mono_ae (Lp.memLp u').norm.integrable_sq
            ((Lp.memLp u).norm.integrable_sq.const_mul _) ?_
          filter_upwards [hu'_memLp.coeFn_toLp] with x hx
          rw [hx, norm_mul, norm_mul, norm_eChar, one_mul, mul_pow]
          have hgb : ‖g ((K_new : ℝ) * x)‖ ≤ Bq := hg_bound _
          gcongr
        have h2 : ‖u'‖ ≤ Bq * ‖u‖ := by
          rw [← mul_pow] at h1
          nlinarith only [h1, mul_nonneg hBq_pos.le (norm_nonneg u), norm_nonneg u']
        calc ‖u'‖ ≤ Bq * ‖u‖ := h2
          _ ≤ Bq * Bq ^ k := by gcongr
          _ = Bq ^ (k + 1) := by rw [pow_succ']
      have hPu'_diff : ‖P' - u'‖ ≤ ‖P0 - f0‖ * Bq ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * tailNorm D * Bq ^ (k + 1) := by
        -- Pointwise: P' x - u' x = eChar * q(Kx) * (P x - u x) + eChar * (q(Kx) - g(Kx)) * u x
        have h1_mem : MemLp (fun x => eChar ((L : ℝ) * (K_new : ℝ)) x * q ((K_new : ℝ) * x) * ((P - u : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x) 2 volume := by
          have hq_cont : Continuous q :=
            continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_eChar_right (n : ℝ))
          refine ((Lp.memLp (P - u)).norm.const_mul Bq).mono'
            (((continuous_eChar_right _).mul (hq_cont.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
              (Lp.memLp (P - u)).aestronglyMeasurable) ?_
          filter_upwards with x
          rw [norm_mul, norm_mul, norm_eChar, one_mul]
          exact mul_le_mul_of_nonneg_right (hq_bound _) (norm_nonneg _)
        have h2_mem : MemLp (fun x => eChar ((L : ℝ) * (K_new : ℝ)) x * (q ((K_new : ℝ) * x) - g ((K_new : ℝ) * x)) * (u : ℝ → ℂ) x) 2 volume := by
          have hq_cont : Continuous q :=
            continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_eChar_right (n : ℝ))
          refine ((Lp.memLp u).norm.const_mul (tailNorm D)).mono'
            (((continuous_eChar_right _).mul ((hq_cont.sub hg_cont).comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
              (Lp.memLp u).aestronglyMeasurable) ?_
          filter_upwards with x
          rw [norm_mul, norm_mul, norm_eChar, one_mul]
          exact mul_le_mul_of_nonneg_right (hqg_err _) (norm_nonneg _)
        let T1 : Lp ℂ 2 (volume : Measure ℝ) := h1_mem.toLp _
        let T2 : Lp ℂ 2 (volume : Measure ℝ) := h2_mem.toLp _
        have hsplit_Lp : P' - u' = T1 + T2 := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_sub P' u', hP'_ae, hu'_memLp.coeFn_toLp,
            Lp.coeFn_add T1 T2, h1_mem.coeFn_toLp, h2_mem.coeFn_toLp, Lp.coeFn_sub P u]
            with x h1 h2 h3 h4 h5 h6 h7
          rw [h1, Pi.sub_apply, h2, h3, h4, Pi.add_apply, h5, h6, h7, Pi.sub_apply]
          ring
        have hT1_le : ‖T1‖ ≤ Bq * ‖P - u‖ := by
          have hsq : ‖T1‖ ^ 2 ≤ Bq ^ 2 * ‖P - u‖ ^ 2 := by
            rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral, ← integral_const_mul]
            refine integral_mono_ae (Lp.memLp T1).norm.integrable_sq
              ((Lp.memLp (P - u)).norm.integrable_sq.const_mul _) ?_
            filter_upwards [h1_mem.coeFn_toLp] with x hx
            rw [hx, norm_mul, norm_mul, norm_eChar, one_mul, mul_pow]
            gcongr; exact hq_bound _
          rw [← mul_pow] at hsq
          nlinarith only [hsq, mul_nonneg hBq_pos.le (norm_nonneg (P - u)), norm_nonneg T1]
        have hT2_le : ‖T2‖ ≤ tailNorm D * ‖u‖ := by
          have hsq : ‖T2‖ ^ 2 ≤ tailNorm D ^ 2 * ‖u‖ ^ 2 := by
            rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral, ← integral_const_mul]
            refine integral_mono_ae (Lp.memLp T2).norm.integrable_sq
              ((Lp.memLp u).norm.integrable_sq.const_mul _) ?_
            filter_upwards [h2_mem.coeFn_toLp] with x hx
            rw [hx, norm_mul, norm_mul, norm_eChar, one_mul, mul_pow]
            gcongr; exact hqg_err _
          rw [← mul_pow] at hsq
          nlinarith only [hsq, mul_nonneg htail_nn (norm_nonneg u), norm_nonneg T2]
        have hBq_ge1 : (1 : ℝ) ≤ Bq := by linarith only [hBq_ge2]
        calc ‖P' - u'‖ = ‖T1 + T2‖ := by rw [hsplit_Lp]
          _ ≤ ‖T1‖ + ‖T2‖ := norm_add_le _ _
          _ ≤ Bq * ‖P - u‖ + tailNorm D * ‖u‖ := add_le_add hT1_le hT2_le
          _ ≤ Bq * (‖P0 - f0‖ * Bq ^ k + (k : ℝ) * tailNorm D * Bq ^ k) + tailNorm D * Bq ^ k := by
              gcongr
          _ ≤ Bq * (‖P0 - f0‖ * Bq ^ k + (k : ℝ) * tailNorm D * Bq ^ k) + tailNorm D * Bq ^ (k + 1) := by
              have : Bq ^ k ≤ Bq ^ (k + 1) := pow_le_pow_right₀ hBq_ge1 (Nat.le_succ k)
              gcongr
          _ = ‖P0 - f0‖ * Bq ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * tailNorm D * Bq ^ (k + 1) := by
              push_cast; rw [pow_succ]; ring
      -- Renewal energy bound on U ∩ EsetN K' (k + 1)
      have hEnergy' : (σ * (95 / 100) - τ) * ∑ j ∈ Finset.range (k + 1), θ ^ j ≤
          ∫ x in U ∩ EsetN K' (k + 1), ∑ ω ∈ Ω'.attach,
            ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ'_ord ω.1 ω.2) P' x‖ ^ 2 := by
        have havg := hKmin K_new hKnew_min
        have hh_val : ∫ x : ℝ, h_int x = ∫ x in U ∩ FsetN K k, ‖(P : ℝ → ℂ) x‖ ^ 2 :=
          integral_indicator (isOpen_Ioo.measurableSet.inter (hFsetN_meas K k))
        have hnew_int : ∫ x : ℝ, h_int x * bV ((K_new : ℝ) * x) =
            ∫ x in U ∩ AsetN K' k, ‖g0 ((K_new : ℝ) * x)‖ ^ 2 * ‖(P : ℝ → ℂ) x‖ ^ 2 := by
          have hfun : (fun x : ℝ => h_int x * bV ((K_new : ℝ) * x)) =
              (U ∩ AsetN K' k).indicator (fun x => ‖g0 ((K_new : ℝ) * x)‖ ^ 2 * ‖(P : ℝ → ℂ) x‖ ^ 2) := by
            ext x
            by_cases hU : x ∈ U ∧ x ∈ FsetN K k
            · have hUF : x ∈ U ∩ FsetN K k := hU
              by_cases hV : Int.fract ((K_new : ℝ) * x) ∈ Vset δ
              · have hUA : x ∈ U ∩ AsetN K' k := ⟨hU.1, hFsetN_eq.symm ▸ hU.2, by rwa [hK'_eq]⟩
                simp only [h_int, Set.indicator_of_mem hUF, Set.indicator_of_mem hUA]
                rw [show bV ((K_new : ℝ) * x) = ‖g0 ((K_new : ℝ) * x)‖ ^ 2 from hbV_eq_g0 _ hV]
                ring
              · have hnotUA : x ∉ U ∩ AsetN K' k := fun h => hV (by rw [← hK'_eq]; exact h.2.2)
                simp only [h_int, bV, Set.indicator_of_mem hUF, Set.indicator_of_notMem hV,
                  Set.indicator_of_notMem hnotUA, mul_zero]
            · have hnotUF : x ∉ U ∩ FsetN K k := hU
              have hnotUA : x ∉ U ∩ AsetN K' k := fun h => hU ⟨h.1, hFsetN_eq ▸ h.2.1⟩
              simp only [h_int, Set.indicator_of_notMem hnotUF, Set.indicator_of_notMem hnotUA, zero_mul]
          rw [hfun, integral_indicator (isOpen_Ioo.measurableSet.inter (hAsetN_meas K' k))]
        have hnew_ge : σ * (95 / 100) - τ ≤
            ∫ x in U ∩ AsetN K' k, ‖g0 ((K_new : ℝ) * x)‖ ^ 2 * ‖(P : ℝ → ℂ) x‖ ^ 2 := by
          rw [← hnew_int]
          rw [hh_val, hbV_int, abs_lt] at havg
          have h1 : σ * (95 / 100) ≤ (∫ x in U ∩ FsetN K k, ‖(P : ℝ → ℂ) x‖ ^ 2) * σ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hP_on_F hσ_pos.le
          linarith [havg.1]
        -- Disjointness of U ∩ EsetN K' k and U ∩ AsetN K' k inside U ∩ EsetN K' (k + 1)
        have hdisj_EA : Disjoint (U ∩ EsetN K' k) (U ∩ AsetN K' k) := by
          rw [Set.disjoint_left]
          intro x ⟨_, hxE⟩ ⟨_, hxA⟩
          simp only [EsetN, Set.mem_iUnion, exists_prop] at hxE
          obtain ⟨j, hjk, hxAj⟩ := hxE
          have h1 := (hxA.1 j hjk).2
          have h2 := hxAj.2.1
          linarith
        have hsub_union : (U ∩ EsetN K' k) ∪ (U ∩ AsetN K' k) ⊆ U ∩ EsetN K' (k + 1) := by
          intro x hx
          rcases hx with ⟨hU, hxE⟩ | ⟨hU, hxA⟩
          · refine ⟨hU, ?_⟩
            simp only [EsetN, Set.mem_iUnion, exists_prop] at hxE ⊢
            obtain ⟨j, hjk, h⟩ := hxE
            exact ⟨j, Nat.lt_succ_of_lt hjk, h⟩
          · refine ⟨hU, ?_⟩
            simp only [EsetN, Set.mem_iUnion, exists_prop]
            exact ⟨k, Nat.lt_succ_self k, hxA⟩
        have hQ'_int : Integrable (fun x => ∑ ω ∈ Ω'.attach,
            ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ'_ord ω.1 ω.2) P' x‖ ^ 2) volume :=
          integrable_finsetSum _ fun ω _ => (Lp.memLp _).norm.integrable_sq
        have hstep_split :
            (∫ x in U ∩ EsetN K' k, ∑ ω ∈ Ω'.attach,
              ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ'_ord ω.1 ω.2) P' x‖ ^ 2) +
            (∫ x in U ∩ AsetN K' k, ∑ ω ∈ Ω'.attach,
              ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ'_ord ω.1 ω.2) P' x‖ ^ 2) ≤
            ∫ x in U ∩ EsetN K' (k + 1), ∑ ω ∈ Ω'.attach,
              ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ'_ord ω.1 ω.2) P' x‖ ^ 2 := by
          rw [← setIntegral_union hdisj_EA (isOpen_Ioo.measurableSet.inter (hAsetN_meas K' k))
            hQ'_int.integrableOn hQ'_int.integrableOn]
          exact setIntegral_mono_set hQ'_int.integrableOn
            (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            hsub_union.eventuallyLE
        have hpart1 : θ * ∫ x in U ∩ EsetN K k, ∑ ω ∈ Ω.attach,
              ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) P x‖ ^ 2 ≤
            ∫ x in U ∩ EsetN K' k, ∑ ω ∈ Ω'.attach,
              ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ'_ord ω.1 ω.2) P' x‖ ^ 2 := by
          rw [← hEsetN_eq, ← integral_const_mul]
          refine setIntegral_mono_ae_restrict
            ((integrable_finsetSum _ fun ω _ => (Lp.memLp _).norm.integrable_sq).const_mul θ).integrableOn
            hQ'_int.integrableOn ?_
          filter_upwards [ae_restrict_of_ae hQ_rec] with x hx
          rw [hx]
          have hnn : 0 ≤ ‖g0 ((K_new : ℝ) * x)‖ ^ 2 * ‖(P : ℝ → ℂ) x‖ ^ 2 := by positivity
          linarith
        have hpart2 : ∫ x in U ∩ AsetN K' k, ‖g0 ((K_new : ℝ) * x)‖ ^ 2 * ‖(P : ℝ → ℂ) x‖ ^ 2 ≤
            ∫ x in U ∩ AsetN K' k, ∑ ω ∈ Ω'.attach,
              ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ'_ord ω.1 ω.2) P' x‖ ^ 2 := by
          have hg0P_int : Integrable (fun x => ‖g0 ((K_new : ℝ) * x)‖ ^ 2 * ‖(P : ℝ → ℂ) x‖ ^ 2) volume := by
            have hg0K_cont : Continuous (fun x : ℝ => ‖g0 ((K_new : ℝ) * x)‖ ^ 2) :=
              (hg0_cont.comp (continuous_const.mul continuous_id)).norm.pow 2
            refine ((Lp.memLp P).norm.integrable_sq.const_mul Bg0).mono'
              (hg0K_cont.aestronglyMeasurable.mul (Lp.memLp P).norm.integrable_sq.aestronglyMeasurable)
              (Eventually.of_forall fun x => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have hg0_le : ‖g0 ((K_new : ℝ) * x)‖ ^ 2 ≤ Bg0 := by
              have h1 : ‖g0 ((K_new : ℝ) * x)‖ ≤ ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), ‖a n‖ := by
                calc ‖∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), a n * eChar (n : ℝ) ((K_new : ℝ) * x)‖
                    ≤ ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), ‖a n * eChar (n : ℝ) ((K_new : ℝ) * x)‖ := norm_sum_le _ _
                  _ = ∑ n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), ‖a n‖ :=
                      Finset.sum_congr rfl fun n _ => by rw [norm_mul, norm_eChar, mul_one]
              dsimp only [Bg0]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
            exact mul_le_mul_of_nonneg_right hg0_le (sq_nonneg _)
          refine setIntegral_mono_ae_restrict hg0P_int.integrableOn hQ'_int.integrableOn ?_
          filter_upwards [ae_restrict_of_ae hQ_rec] with x hx
          rw [hx]
          have hnn : 0 ≤ θ * ∑ ω ∈ Ω.attach,
              ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) P x‖ ^ 2 :=
            mul_nonneg hθ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          linarith
        have hgeom_step : ∑ j ∈ Finset.range (k + 1), θ ^ j = 1 + θ * ∑ j ∈ Finset.range k, θ ^ j := by
          rw [Finset.sum_range_succ', pow_zero, add_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
        have hcomb : (σ * (95 / 100) - τ) * ∑ j ∈ Finset.range (k + 1), θ ^ j =
            θ * ((σ * (95 / 100) - τ) * ∑ j ∈ Finset.range k, θ ^ j) + (σ * (95 / 100) - τ) := by
          rw [hgeom_step]; ring
        have hmul_E : θ * ((σ * (95 / 100) - τ) * ∑ j ∈ Finset.range k, θ ^ j) ≤
            θ * ∫ x in U ∩ EsetN K k, ∑ ω ∈ Ω.attach,
              ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) P x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hEnergy hθ_nn
        linarith
      refine ⟨K', R', P', u', Ω', hΩ'_ord, hK'_pos, hK'_div, by dsimp only [R']; positivity,
        hP'_supp, by rw [hP'_norm, hPnorm, pow_succ']; ring, hu'_supp, hu'_norm, hPu'_diff,
        hΩ'_disj, hΩ'_sub, hEnergy'⟩
  -- 6. Apply induction at k = N and transfer from P to u via minkowski_square_perturbation!
  obtain ⟨K, R, P, u, Ω, hΩ, hKpos, hKdiv, _, _, hPnorm, husupp, _, hPudiff, hΩdisj, _, hEnergy⟩ :=
    hind N le_rfl
  let Kfin : Fin N → ℕ := fun i => K i.val
  have hF_eq : Fset Kfin N = FsetN K N := by
    ext x; simp only [Fset, FsetN, Set.mem_ofPred_eq]
    constructor
    · intro h i hi; exact h ⟨i, hi⟩ hi
    · intro h i hi; exact h i.val hi
  have hE_eq : Eset δ Kfin N = EsetN K N := by
    ext x; simp only [Eset, EsetN, Aset, AsetN, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, hFj, hVj⟩
      refine ⟨j.val, hj, ?_, hVj⟩
      intro i hi; exact hFj ⟨i, lt_trans hi hj⟩ hi
    · rintro ⟨j, hj, hFj, hVj⟩
      refine ⟨⟨j, hj⟩, hj, ?_, hVj⟩
      intro i hi; exact hFj i.val hi
  let E : Set ℝ := U ∩ Eset δ Kfin N
  let F : Set ℝ := U ∩ Fset Kfin N
  have hE_open : IsOpen E := isOpen_Ioo.inter (isOpen_Eset δ hδ hδ1 Kfin
    (fun i => hKpos i.val i.isLt) (fun i j hij => hKdiv i.val j.val hij j.isLt) N)
  have hF_meas : MeasurableSet F := isOpen_Ioo.measurableSet.inter (hF_eq ▸ hFsetN_meas K N)
  have hPudiff_lt : ‖P - u‖ < 1 / 50 := by linarith only [hPudiff, hP0_err_scaled, htail_small]
  have hP_norm_le1 : ‖P‖ ≤ 1 := by
    have h1 : ‖P‖ ^ 2 ≤ 1 := by
      rw [hPnorm]
      have hq1 : qnorm D ^ N ≤ 1 := pow_le_one₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hqnorm_le1
      have hp1 : ‖P0‖ ^ 2 ≤ 1 := by nlinarith only [hP0_norm_le1, norm_nonneg P0]
      have hqnn : 0 ≤ qnorm D ^ N := pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) N
      nlinarith only [hq1, hp1, hqnn, sq_nonneg ‖P0‖]
    nlinarith only [h1, norm_nonneg P]
  have hP_norm_gt : 95 / 100 < ‖P‖ := by
    have h1 : (99 / 100) * (98 / 100) < ‖P‖ ^ 2 := by
      rw [hPnorm]; exact mul_lt_mul'' hDqpow hP0_norm_sq_ge (by norm_num) (by norm_num)
    nlinarith only [h1, norm_nonneg P]
  have hu_le : ‖u‖ ≤ 102 / 100 := by
    have htri : ‖u‖ - ‖P‖ ≤ ‖u - P‖ := norm_sub_norm_le u P
    rw [norm_sub_rev] at htri; linarith only [htri, hP_norm_le1, hPudiff_lt]
  have hu_pos : 0 < ‖u‖ := by
    have htri : ‖P‖ - ‖u‖ ≤ ‖P - u‖ := norm_sub_norm_le P u
    linarith only [htri, hP_norm_gt, hPudiff_lt]
  have hEP_gt : 64 / 100 < ∫ x in E, ∑ ω ∈ Ω.attach,
      ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) P x‖ ^ 2 := by
    have hEq' : E = U ∩ EsetN K N := by dsimp only [E]; rw [hE_eq]
    rw [hEq']; exact lt_of_lt_of_le htarget_64 hEnergy
  have hmink := minkowski_square_perturbation Ω hΩ hΩdisj E hE_open.measurableSet P u
  have hsqrtP : 80 / 100 < Real.sqrt (∫ x in E, ∑ ω ∈ Ω.attach,
      ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) P x‖ ^ 2) := by
    have h1 : Real.sqrt (64 / 100) = 80 / 100 := by
      rw [show (64 / 100 : ℝ) = (80 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h1]
    exact Real.sqrt_lt_sqrt (by norm_num) hEP_gt
  have hsqrtu : 78 / 100 < Real.sqrt (∫ x in E, ∑ ω ∈ Ω.attach,
      ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) u x‖ ^ 2) := by linarith only [hmink, hsqrtP, hPudiff_lt]
  have hEu_gt : (1 / 2 : ℝ) * ‖u‖ ^ 2 < ∫ x in E, ∑ ω ∈ Ω.attach,
      ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) u x‖ ^ 2 := by
    have hnn : 0 ≤ ∫ x in E, ∑ ω ∈ Ω.attach,
        ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) u x‖ ^ 2 :=
      setIntegral_nonneg hE_open.measurableSet fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : (78 / 100 : ℝ) ^ 2 < ∫ x in E, ∑ ω ∈ Ω.attach,
        ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) u x‖ ^ 2 := by
      rw [← Real.sq_sqrt hnn]; exact sq_lt_sq' (by linarith only [Real.sqrt_nonneg (∫ x in E, ∑ ω ∈ Ω.attach,
        ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) u x‖ ^ 2)]) hsqrtu
    have hu_sq : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ (1 / 2 : ℝ) * (102 / 100) ^ 2 := by gcongr
    linarith only [hsq, hu_sq, show (1 / 2 : ℝ) * (102 / 100) ^ 2 < (78 / 100) ^ 2 by norm_num]
  have hE_ne : E.Nonempty := by
    by_contra hne
    have hE0 : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hE0, setIntegral_empty] at hEu_gt
    nlinarith only [hEu_gt, sq_pos_of_pos hu_pos]
  refine ⟨E, F, u, Ω, hΩ, hE_open, Set.inter_subset_left, hE_ne, hF_meas, Set.inter_subset_left,
    by simpa only [F, hF_eq] using husupp, hu_pos, ?_, hΩdisj, hEu_gt⟩
  intro y hy
  exact le_trans (maxHL_mono Set.inter_subset_right y)
    (geometry_maxHL_le δ hδ hδ1 Kfin (fun i => hKpos i.val i.isLt)
      (fun i j hij => hKdiv i.val j.val hij j.isLt) y hy.2)

/-! ### Section 5: 1D weak (1,1), Coifman-Rochberg A1 bound, and disproof of Rubio de Francia conjecture -/

private lemma finset_open_interval_minimal_cover (S : Finset (ℝ × ℝ)) :
    ∃ T ⊆ S,
      (⋃ p ∈ S, Set.Ioo p.1 p.2) ⊆ (⋃ p ∈ T, Set.Ioo p.1 p.2) ∧
      ∀ x : ℝ, (T.filter (fun p => x ∈ Set.Ioo p.1 p.2)).card ≤ 2 := by
  classical
  let covers : Finset (Finset (ℝ × ℝ)) :=
    S.powerset.filter (fun T => (⋃ p ∈ S, Set.Ioo p.1 p.2) ⊆ (⋃ p ∈ T, Set.Ioo p.1 p.2))
  have hS_in : S ∈ covers := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl S), Set.Subset.refl _⟩
  obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image covers Finset.card ⟨S, hS_in⟩
  have hT_sub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
  have hT_cov : (⋃ p ∈ S, Set.Ioo p.1 p.2) ⊆ (⋃ p ∈ T, Set.Ioo p.1 p.2) := (Finset.mem_filter.mp hT_mem).2
  refine ⟨T, hT_sub, hT_cov, fun x => ?_⟩
  by_contra hgt
  push Not at hgt
  let Tx : Finset (ℝ × ℝ) := T.filter (fun p => x ∈ Set.Ioo p.1 p.2)
  have hTx_ge3 : 3 ≤ Tx.card := hgt
  have hTx_ne : Tx.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨pL, hpL_mem, hpL_min⟩ := Finset.exists_min_image Tx Prod.fst hTx_ne
  obtain ⟨pR, hpR_mem, hpR_max⟩ := Finset.exists_max_image Tx Prod.snd hTx_ne
  have hrem_ne : ((Tx.erase pL).erase pR).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (Tx.erase pL).card = Tx.card - 1 := Finset.card_erase_of_mem hpL_mem
    have h2 : Tx.card - 1 - 1 ≤ ((Tx.erase pL).erase pR).card := by
      have := Finset.pred_card_le_card_erase (s := Tx.erase pL) (a := pR)
      omega
    omega
  obtain ⟨pM, hpM_rem⟩ := hrem_ne
  have hpM_neR : pM ≠ pR := (Finset.mem_erase.mp hpM_rem).1
  have hpM_neL : pM ≠ pL := (Finset.mem_erase.mp (Finset.mem_erase.mp hpM_rem).2).1
  have hpM_mem : pM ∈ Tx := (Finset.mem_erase.mp (Finset.mem_erase.mp hpM_rem).2).2
  have hpM_T : pM ∈ T := (Finset.mem_filter.mp hpM_mem).1
  have hpL_T : pL ∈ T := (Finset.mem_filter.mp hpL_mem).1
  have hpR_T : pR ∈ T := (Finset.mem_filter.mp hpR_mem).1
  have hxL : x ∈ Set.Ioo pL.1 pL.2 := (Finset.mem_filter.mp hpL_mem).2
  have hxR : x ∈ Set.Ioo pR.1 pR.2 := (Finset.mem_filter.mp hpR_mem).2
  have hsub_M : Set.Ioo pM.1 pM.2 ⊆ Set.Ioo pL.1 pL.2 ∪ Set.Ioo pR.1 pR.2 := by
    intro z hz
    rcases lt_or_ge z x with hzx | hzx
    · left; exact ⟨lt_of_le_of_lt (hpL_min pM hpM_mem) hz.1, lt_trans hzx hxL.2⟩
    · right; exact ⟨lt_of_lt_of_le hxR.1 hzx, lt_of_lt_of_le hz.2 (hpR_max pM hpM_mem)⟩
  have hT'_cov : (⋃ p ∈ S, Set.Ioo p.1 p.2) ⊆ (⋃ p ∈ T.erase pM, Set.Ioo p.1 p.2) := by
    intro z hz
    have hzT := hT_cov hz
    simp only [Set.mem_iUnion, exists_prop] at hzT ⊢
    obtain ⟨p, hpT, hzp⟩ := hzT
    by_cases hp : p = pM
    · subst hp
      rcases hsub_M hzp with hL | hR
      · exact ⟨pL, Finset.mem_erase.mpr ⟨hpM_neL.symm, hpL_T⟩, hL⟩
      · exact ⟨pR, Finset.mem_erase.mpr ⟨hpM_neR.symm, hpR_T⟩, hR⟩
    · exact ⟨p, Finset.mem_erase.mpr ⟨hp, hpT⟩, hzp⟩
  have hT'_in : T.erase pM ∈ covers :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset pM T).trans hT_sub), hT'_cov⟩
  have hlt := Finset.card_erase_lt_of_mem hpM_T
  have hge := hT_min (T.erase pM) hT'_in
  omega

private lemma volume_maxHL_gt_le (E : Set ℝ) (_hE : MeasurableSet E) (t : ℝ≥0∞) (_ht : 0 < t) (_ht_top : t ≠ ⊤) :
    t * volume {x : ℝ | t < maxHL E x} ≤ 2 * volume E := by
  classical
  rw [(isOpen_maxHL_gt E t).measure_eq_iSup_isCompact volume]
  simp_rw [ENNReal.mul_iSup]
  refine iSup_le fun K => iSup_le fun hK_sub => iSup_le fun hK_comp => ?_
  -- For each x ∈ K, pick an open interval (a_x, b_x) ∋ x with t * ofReal(b_x - a_x) < vol(E ∩ (a_x, b_x))
  have hcov_pt : ∀ x ∈ K, ∃ p : ℝ × ℝ, p.1 < p.2 ∧ x ∈ Set.Ioo p.1 p.2 ∧
      t * ENNReal.ofReal (p.2 - p.1) ≤ volume (E ∩ Set.Ioo p.1 p.2) := by
    intro x hx
    have hlt : t < maxHL E x := hK_sub hx
    simp only [maxHL, lt_iSup_iff] at hlt
    obtain ⟨a, b, hab, hxab, hq⟩ := hlt
    refine ⟨(a, b), hab, hxab, ?_⟩
    have h1 : t < volume (E ∩ Set.Ioo a b) / ENNReal.ofReal (b - a) := hq
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
      (Or.inl ENNReal.ofReal_ne_top)] at h1
    exact h1.le
  -- Extract a finite subcover of compact K
  let Ufam : (p : ℝ × ℝ) → Set ℝ := fun p =>
    if p.1 < p.2 ∧ t * ENNReal.ofReal (p.2 - p.1) ≤ volume (E ∩ Set.Ioo p.1 p.2) then Set.Ioo p.1 p.2 else ∅
  have hU_open : ∀ p, IsOpen (Ufam p) := fun p => by
    dsimp only [Ufam]; split_ifs; exact isOpen_Ioo; exact isOpen_empty
  have hK_cov : K ⊆ ⋃ p : ℝ × ℝ, Ufam p := by
    intro x hx
    obtain ⟨p, hp1, hp2, hp3⟩ := hcov_pt x hx
    exact Set.mem_iUnion.mpr ⟨p, by simp [Ufam, hp1, hp3, hp2]⟩
  obtain ⟨S0, hS0_cov⟩ := hK_comp.elim_finite_subcover Ufam hU_open hK_cov
  let S : Finset (ℝ × ℝ) := S0.filter (fun p => p.1 < p.2 ∧ t * ENNReal.ofReal (p.2 - p.1) ≤ volume (E ∩ Set.Ioo p.1 p.2))
  have hK_S : K ⊆ ⋃ p ∈ S, Set.Ioo p.1 p.2 := by
    intro x hx
    have h1 := hS0_cov hx
    simp only [Set.mem_iUnion, exists_prop] at h1 ⊢
    obtain ⟨p, hpS0, hxp⟩ := h1
    dsimp only [Ufam] at hxp
    split_ifs at hxp with hp
    · exact ⟨p, Finset.mem_filter.mpr ⟨hpS0, hp⟩, hxp⟩
    · exact absurd hxp (Set.notMem_empty x)
  obtain ⟨T, hTS, hT_cov, hT_mult⟩ := finset_open_interval_minimal_cover S
  have hK_T : K ⊆ ⋃ p ∈ T, Set.Ioo p.1 p.2 := hK_S.trans hT_cov
  have hT_prop : ∀ p ∈ T, p.1 < p.2 ∧ t * ENNReal.ofReal (p.2 - p.1) ≤ volume (E ∩ Set.Ioo p.1 p.2) :=
    fun p hp => (Finset.mem_filter.mp (hTS hp)).2
  have hsum_inter : ∑ p ∈ T, volume (E ∩ Set.Ioo p.1 p.2) ≤ 2 * volume E := by
    have hterm : ∀ p ∈ T, volume (E ∩ Set.Ioo p.1 p.2) =
        ∫⁻ x in E, (Set.Ioo p.1 p.2).indicator (fun _ => (1 : ℝ≥0∞)) x := fun p _ => by
      rw [lintegral_indicator isOpen_Ioo.measurableSet, setLIntegral_const, one_mul,
        Measure.restrict_apply isOpen_Ioo.measurableSet, Set.inter_comm]
    rw [Finset.sum_congr rfl hterm, ← lintegral_finsetSum _ fun p _ =>
      measurable_const.indicator isOpen_Ioo.measurableSet]
    calc ∫⁻ x in E, ∑ p ∈ T, (Set.Ioo p.1 p.2).indicator (fun _ => (1 : ℝ≥0∞)) x
        ≤ ∫⁻ _ in E, (2 : ℝ≥0∞) := by
          refine lintegral_mono fun x => ?_
          have hcard : (∑ p ∈ T, (Set.Ioo p.1 p.2).indicator (fun _ => (1 : ℝ≥0∞)) x) =
              ((T.filter (fun p => x ∈ Set.Ioo p.1 p.2)).card : ℝ≥0∞) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hx : x ∈ Set.Ioo p.1 p.2 <;> simp [Set.indicator, hx]
          rw [hcard]
          simpa using (Nat.cast_le (α := ℝ≥0∞)).mpr (hT_mult x)
      _ = 2 * volume E := by rw [setLIntegral_const]
  calc t * volume K
      ≤ t * volume (⋃ p ∈ T, Set.Ioo p.1 p.2) := by gcongr
    _ ≤ t * ∑ p ∈ T, volume (Set.Ioo p.1 p.2) := by gcongr; exact measure_biUnion_finset_le _ _
    _ = ∑ p ∈ T, t * ENNReal.ofReal (p.2 - p.1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [Real.volume_Ioo]
    _ ≤ ∑ p ∈ T, volume (E ∩ Set.Ioo p.1 p.2) := Finset.sum_le_sum fun p hp => (hT_prop p hp).2
    _ ≤ 2 * volume E := hsum_inter

private noncomputable def vWeight (E : Set ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (maxHL E x).toReal

private lemma vWeight_nonneg (E : Set ℝ) (x : ℝ) : 0 ≤ vWeight E x := Real.sqrt_nonneg _

private lemma vWeight_le_one (E : Set ℝ) (x : ℝ) : vWeight E x ≤ 1 := by
  unfold vWeight
  have h1 : (maxHL E x).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (maxHL_le_one E x)
    simpa using this
  calc Real.sqrt (maxHL E x).toReal ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
    _ = 1 := Real.sqrt_one

private lemma vWeight_pos_of_isOpen_nonempty {E : Set ℝ} (hE : IsOpen E) (hne : E.Nonempty) (x : ℝ) :
    0 < vWeight E x := by
  unfold vWeight
  refine Real.sqrt_pos.mpr (ENNReal.toReal_pos (maxHL_pos_of_isOpen_nonempty hE hne x).ne' ?_)
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (maxHL_le_one E x)

private lemma vWeight_eq_one_of_isOpen {E : Set ℝ} (hE : IsOpen E) {x : ℝ} (hx : x ∈ E) :
    vWeight E x = 1 := by
  simp [vWeight, maxHL_eq_one_of_isOpen hE hx]

private lemma measurable_vWeight (E : Set ℝ) : Measurable (vWeight E) :=
  Real.continuous_sqrt.measurable.comp ((measurable_maxHL E).ennreal_toReal)

private lemma coifman_rochberg_A1 (E : Set ℝ) (hE : MeasurableSet E)
    (a b : ℝ) (hab : a < b) (y : ℝ) (hy : y ∈ Set.Icc a b) :
    (∫⁻ x in Set.Icc a b, ENNReal.ofReal (vWeight E x)) / ENNReal.ofReal (b - a) ≤
      7 * ENNReal.ofReal (vWeight E y) := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let I : Set ℝ := Set.Icc a b
  let I3 : Set ℝ := Set.Icc (a - L) (b + L)
  let E1 : Set ℝ := E ∩ I3
  let E2 : Set ℝ := E \ I3
  have hE1_meas : MeasurableSet E1 := hE.inter measurableSet_Icc
  have hE1_fin : volume E1 < ⊤ := by
    calc volume E1 ≤ volume I3 := measure_mono Set.inter_subset_right
      _ = ENNReal.ofReal ((b + L) - (a - L)) := Real.volume_Icc
      _ < ⊤ := ENNReal.ofReal_lt_top
  -- Pointwise subadditivity: vWeight E x ≤ vWeight E1 x + vWeight E2 x
  have hsubadd : ∀ x : ℝ, vWeight E x ≤ vWeight E1 x + vWeight E2 x := by
    intro x
    have hE_eq : E = E1 ∪ E2 := (Set.inter_union_sdiff E I3).symm
    have h1 : maxHL E x ≤ maxHL E1 x + maxHL E2 x := by
      rw [hE_eq]; exact maxHL_union_le E1 E2 x
    have h1_fin : maxHL E1 x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (maxHL_le_one E1 x)
    have h2_fin : maxHL E2 x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (maxHL_le_one E2 x)
    have htr : (maxHL E x).toReal ≤ (maxHL E1 x).toReal + (maxHL E2 x).toReal := by
      rw [← ENNReal.toReal_add h1_fin h2_fin]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1_fin, h2_fin⟩) h1
    have hsq : (vWeight E1 x + vWeight E2 x) ^ 2 ≥ (maxHL E1 x).toReal + (maxHL E2 x).toReal := by
      unfold vWeight
      have hu := Real.sq_sqrt (ENNReal.toReal_nonneg (a := maxHL E1 x))
      have hv := Real.sq_sqrt (ENNReal.toReal_nonneg (a := maxHL E2 x))
      nlinarith [Real.sqrt_nonneg (maxHL E1 x).toReal, Real.sqrt_nonneg (maxHL E2 x).toReal]
    calc vWeight E x = Real.sqrt (maxHL E x).toReal := rfl
      _ ≤ Real.sqrt ((vWeight E1 x + vWeight E2 x) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = vWeight E1 x + vWeight E2 x := Real.sqrt_sq (add_nonneg (vWeight_nonneg E1 x) (vWeight_nonneg E2 x))
  -- Far part E2: ∀ x ∈ I, maxHL E2 x ≤ 2 * maxHL E y
  have hfar : ∀ x ∈ I, vWeight E2 x ≤ Real.sqrt 2 * vWeight E y := by
    intro x hx
    have hmax_far : maxHL E2 x ≤ 2 * maxHL E y := by
      refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => iSup_le fun hxpq => ?_
      by_cases hne : (E2 ∩ Set.Ioo p q).Nonempty
      · obtain ⟨z, ⟨hzE, hznot3⟩, hzpq⟩ := hne
        have hdistL : L < q - p := by
          simp only [I3, Set.mem_Icc, not_and_or, not_le] at hznot3
          rcases hznot3 with hlt | hgt
          · linarith [hx.1, hxpq.2, hzpq.1]
          · linarith [hx.2, hxpq.1, hzpq.2]
        let p' : ℝ := min p a
        let q' : ℝ := max q b
        have hpq' : p' < q' := lt_of_le_of_lt (min_le_right p a) (lt_of_lt_of_le hab (le_max_right q b))
        have hy' : y ∈ Set.Icc p' q' := ⟨le_trans (min_le_right p a) hy.1, le_trans hy.2 (le_max_right q b)⟩
        have hsub' : E2 ∩ Set.Ioo p q ⊆ E ∩ Set.Icc p' q' := by
          intro w ⟨⟨hwE, _⟩, hwpq⟩
          exact ⟨hwE, le_trans (min_le_left p a) hwpq.1.le, le_trans hwpq.2.le (le_max_left q b)⟩
        have hlen_le : q' - p' ≤ 2 * (q - p) := by
          dsimp only [p', q']
          dsimp only [L] at hdistL
          rcases le_total p a with hpa | hpa <;> rcases le_total q b with hqb | hqb
          · rw [min_eq_left hpa, max_eq_right hqb]; linarith [hx.1, hxpq.2]
          · rw [min_eq_left hpa, max_eq_left hqb]; linarith
          · rw [min_eq_right hpa, max_eq_right hqb]; linarith
          · rw [min_eq_right hpa, max_eq_left hqb]; linarith [hx.2, hxpq.1]
        have hge := maxHL_ge_Icc E hpq' hy'
        rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr (sub_pos.mpr hpq)).ne')
          (Or.inl ENNReal.ofReal_ne_top)]
        rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr (sub_pos.mpr hpq')).ne')
          (Or.inl ENNReal.ofReal_ne_top)] at hge
        calc volume (E2 ∩ Set.Ioo p q) ≤ volume (E ∩ Set.Icc p' q') := measure_mono hsub'
          _ ≤ maxHL E y * ENNReal.ofReal (q' - p') := hge
          _ ≤ maxHL E y * ENNReal.ofReal (2 * (q - p)) := by gcongr
          _ = 2 * maxHL E y * ENNReal.ofReal (q - p) := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, ENNReal.zero_div]; exact zero_le
    have hfin : 2 * maxHL E y ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (maxHL_le_one E y))
    have htr : (maxHL E2 x).toReal ≤ 2 * (maxHL E y).toReal := by
      have := ENNReal.toReal_mono hfin hmax_far
      simpa [ENNReal.toReal_mul] using this
    unfold vWeight
    calc Real.sqrt (maxHL E2 x).toReal ≤ Real.sqrt (2 * (maxHL E y).toReal) := Real.sqrt_le_sqrt htr
      _ = Real.sqrt 2 * Real.sqrt (maxHL E y).toReal := Real.sqrt_mul (by norm_num) _
  have hint_far : ∫⁻ x in I, ENNReal.ofReal (vWeight E2 x) ≤
      ENNReal.ofReal (Real.sqrt 2 * L) * ENNReal.ofReal (vWeight E y) := by
    calc ∫⁻ x in I, ENNReal.ofReal (vWeight E2 x)
        ≤ ∫⁻ _ in I, ENNReal.ofReal (Real.sqrt 2 * vWeight E y) :=
          setLIntegral_mono_ae measurable_const.aemeasurable
            (Eventually.of_forall fun x hx => ENNReal.ofReal_le_ofReal (hfar x hx))
      _ = ENNReal.ofReal (Real.sqrt 2 * vWeight E y) * ENNReal.ofReal L := by
          rw [setLIntegral_const, Real.volume_Icc]
      _ = ENNReal.ofReal (Real.sqrt 2 * L) * ENNReal.ofReal (vWeight E y) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (vWeight_nonneg _ _)),
              ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) hL.le)]
          congr 1; ring
  -- Near part E1: layer cake + 1D weak (1,1)
  let μ1 : ℝ := (volume E1).toReal / L
  have hμ1_nn : 0 ≤ μ1 := div_nonneg ENNReal.toReal_nonneg hL.le
  have hvy_ge_μ1 : Real.sqrt (μ1 / 3) ≤ vWeight E y := by
    have hI3_lt : a - L < b + L := by linarith
    have hy3 : y ∈ I3 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hge := maxHL_ge_Icc E hI3_lt hy3
    have hlen3 : (b + L) - (a - L) = 3 * L := by dsimp only [L]; ring
    rw [hlen3] at hge
    have htr : μ1 / 3 ≤ (maxHL E y).toReal := by
      have h1 : volume E1 / ENNReal.ofReal (3 * L) ≤ maxHL E y := hge
      have h2 := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (maxHL_le_one E y)) h1
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity)] at h2
      dsimp only [μ1]; rw [div_div, mul_comm L 3]; exact h2
    exact Real.sqrt_le_sqrt htr
  have hint_near : ∫⁻ x in I, ENNReal.ofReal (vWeight E1 x) ≤
      ENNReal.ofReal (2 * Real.sqrt 6 * L) * ENNReal.ofReal (vWeight E y) := by
    by_cases hμ0 : μ1 = 0
    · have hE1_0 : volume E1 = 0 := by
        have h1 : (volume E1).toReal = 0 := by
          have := (div_eq_zero_iff.mp hμ0).resolve_right hL.ne'; exact this
        exact (ENNReal.toReal_eq_zero_iff (volume E1)).mp h1 |>.resolve_right hE1_fin.ne
      have hv1_0 : ∀ x, vWeight E1 x = 0 := fun x => by
        have hm0 : maxHL E1 x = 0 := by
          refine le_antisymm ?_ (zero_le)
          refine iSup_le fun p => iSup_le fun q => iSup_le fun _ => iSup_le fun _ => ?_
          have : volume (E1 ∩ Set.Ioo p q) = 0 := measure_mono_null Set.inter_subset_left hE1_0
          rw [this, ENNReal.zero_div]
        simp [vWeight, hm0]
      simp [hv1_0]
    · have hμ1_pos : 0 < μ1 := lt_of_le_of_ne hμ1_nn (Ne.symm hμ0)
      let t0 : ℝ := Real.sqrt (2 * μ1)
      have ht0_pos : 0 < t0 := Real.sqrt_pos.mpr (by positivity)
      rw [lintegral_eq_lintegral_meas_lt (volume.restrict I)
        (Eventually.of_forall fun x => vWeight_nonneg E1 x) (measurable_vWeight E1).aemeasurable]
      have hsplit_Ioi : Set.Ioi (0 : ℝ) = Set.Ioc 0 t0 ∪ Set.Ioi t0 := by
        ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro ht; rcases le_or_gt t t0 with h | h; exact Or.inl ⟨ht, h⟩; exact Or.inr h
        · rintro (⟨ht, _⟩ | ht); exact ht; exact lt_trans ht0_pos ht
      have hdisj_Ioi : Disjoint (Set.Ioc (0 : ℝ) t0) (Set.Ioi t0) := by
        rw [Set.disjoint_left]; intro t h1 h2; simp only [Set.mem_Ioc, Set.mem_Ioi] at h1 h2; linarith
      rw [hsplit_Ioi, lintegral_union measurableSet_Ioi hdisj_Ioi]
      have hpart_lo : ∫⁻ t in Set.Ioc (0 : ℝ) t0, volume.restrict I {x | t < vWeight E1 x} ≤
          ENNReal.ofReal (L * t0) := by
        calc ∫⁻ t in Set.Ioc (0 : ℝ) t0, volume.restrict I {x | t < vWeight E1 x}
            ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) t0, ENNReal.ofReal L := by
              refine lintegral_mono fun t => ?_
              calc volume.restrict I {x | t < vWeight E1 x} ≤ volume.restrict I Set.univ := measure_mono (Set.subset_univ _)
                _ = volume I := by simp
                _ = ENNReal.ofReal L := Real.volume_Icc
          _ = ENNReal.ofReal L * ENNReal.ofReal t0 := by
              rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
          _ = ENNReal.ofReal (L * t0) := (ENNReal.ofReal_mul hL.le).symm
      have hpart_hi : ∫⁻ t in Set.Ioi t0, volume.restrict I {x | t < vWeight E1 x} ≤
          ENNReal.ofReal (L * t0) := by
        have hweak : ∀ t ∈ Set.Ioi t0, volume.restrict I {x | t < vWeight E1 x} ≤
            ENNReal.ofReal (2 * L * μ1) * ENNReal.ofReal (t ^ 2)⁻¹ := by
          intro t ht
          have ht_pos : 0 < t := lt_trans ht0_pos ht
          have hsub_t : {x : ℝ | t < vWeight E1 x} ⊆ {x : ℝ | ENNReal.ofReal (t ^ 2) < maxHL E1 x} := by
            intro x hx
            change t < Real.sqrt (maxHL E1 x).toReal at hx
            have h1 : t ^ 2 < (maxHL E1 x).toReal := by
              have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (maxHL E1 x).toReal]) hx
              rwa [Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
            have hfin : maxHL E1 x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (maxHL_le_one E1 x)
            change ENNReal.ofReal (t ^ 2) < maxHL E1 x
            rw [← ENNReal.ofReal_toReal hfin]
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (sq_pos_of_pos ht_pos) h1)).mpr h1
          have hw := volume_maxHL_gt_le E1 hE1_meas (ENNReal.ofReal (t ^ 2))
            (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ht_pos)) ENNReal.ofReal_ne_top
          have hw2 : volume {x : ℝ | ENNReal.ofReal (t ^ 2) < maxHL E1 x} ≤
              2 * volume E1 / ENNReal.ofReal (t ^ 2) := by
            rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ht_pos)).ne')
              (Or.inl ENNReal.ofReal_ne_top), mul_comm]
            exact hw
          calc volume.restrict I {x | t < vWeight E1 x}
              ≤ volume {x | t < vWeight E1 x} := Measure.restrict_le_self _
            _ ≤ volume {x | ENNReal.ofReal (t ^ 2) < maxHL E1 x} := measure_mono hsub_t
            _ ≤ 2 * volume E1 / ENNReal.ofReal (t ^ 2) := hw2
            _ = ENNReal.ofReal (2 * L * μ1) * ENNReal.ofReal (t ^ 2)⁻¹ := by
                have hE1_eq : volume E1 = ENNReal.ofReal (L * μ1) := by
                  have : L * μ1 = (volume E1).toReal := by dsimp only [μ1]; field_simp [hL.ne']
                  rw [this, ENNReal.ofReal_toReal hE1_fin.ne]
                rw [hE1_eq, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos ht_pos),
                  ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
                congr 2; ring
        have hint_inv : ∫⁻ t in Set.Ioi t0, ENNReal.ofReal (t ^ 2)⁻¹ = ENNReal.ofReal t0⁻¹ := by
          have hderiv : ∀ t ∈ Set.Ici t0, HasDerivAt (fun x : ℝ => -x⁻¹) (t ^ 2)⁻¹ t := by
            intro t ht
            have hne : t ≠ 0 := (lt_of_lt_of_le ht0_pos ht).ne'
            have hd : HasDerivAt (fun x : ℝ => -x⁻¹) (- -(t ^ 2)⁻¹) t := (hasDerivAt_inv hne).neg
            rwa [neg_neg] at hd
          have hlim_inf : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝 0) := by
            have h0 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
            simpa using h0.neg
          have hint_ib : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioi t0) volume :=
            integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ => inv_nonneg.mpr (sq_nonneg t)) hlim_inf
          have hint_real := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_ib hlim_inf
          rw [← ofReal_integral_eq_lintegral_ofReal hint_ib
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => inv_nonneg.mpr (sq_nonneg t)),
            hint_real, zero_sub, neg_neg]
        calc ∫⁻ t in Set.Ioi t0, volume.restrict I {x | t < vWeight E1 x}
            ≤ ∫⁻ t in Set.Ioi t0, ENNReal.ofReal (2 * L * μ1) * ENNReal.ofReal (t ^ 2)⁻¹ :=
              setLIntegral_mono_ae (measurable_const.mul ((measurable_id.pow_const 2).inv.ennreal_ofReal)).aemeasurable
                (Eventually.of_forall hweak)
          _ = ENNReal.ofReal (2 * L * μ1) * ∫⁻ t in Set.Ioi t0, ENNReal.ofReal (t ^ 2)⁻¹ :=
              lintegral_const_mul _ ((measurable_id.pow_const 2).inv.ennreal_ofReal)
          _ = ENNReal.ofReal (2 * L * μ1) * ENNReal.ofReal t0⁻¹ := by rw [hint_inv]
          _ = ENNReal.ofReal (L * t0) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have ht0_sq : t0 ^ 2 = 2 * μ1 := Real.sq_sqrt (by positivity)
              field_simp [ht0_pos.ne']
              nlinarith
      have h2t0_eq : 2 * L * t0 = 2 * Real.sqrt 6 * L * Real.sqrt (μ1 / 3) := by
        have h1 : Real.sqrt 6 * Real.sqrt (μ1 / 3) = t0 := by
          dsimp only [t0]
          rw [← Real.sqrt_mul (by norm_num)]
          congr 1; ring
        nlinarith
      calc (∫⁻ t in Set.Ioc (0 : ℝ) t0, volume.restrict I {x | t < vWeight E1 x}) +
            (∫⁻ t in Set.Ioi t0, volume.restrict I {x | t < vWeight E1 x})
          ≤ ENNReal.ofReal (L * t0) + ENNReal.ofReal (L * t0) := add_le_add hpart_lo hpart_hi
        _ = ENNReal.ofReal (2 * L * t0) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        _ = ENNReal.ofReal (2 * Real.sqrt 6 * L) * ENNReal.ofReal (Real.sqrt (μ1 / 3)) := by
            rw [← ENNReal.ofReal_mul (by positivity), h2t0_eq]
        _ ≤ ENNReal.ofReal (2 * Real.sqrt 6 * L) * ENNReal.ofReal (vWeight E y) := by
            gcongr
  -- Combine E1 + E2 and divide by ofReal L
  have hconst_lt7 : 2 * Real.sqrt 6 + Real.sqrt 2 ≤ 7 := by
    have h6 : Real.sqrt 6 ≤ 5 / 2 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have h2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith
  have htot : ∫⁻ x in I, ENNReal.ofReal (vWeight E x) ≤
      7 * ENNReal.ofReal (vWeight E y) * ENNReal.ofReal L := by
    have h1 : ∫⁻ x in I, ENNReal.ofReal (vWeight E x) ≤
        (∫⁻ x in I, ENNReal.ofReal (vWeight E1 x)) + (∫⁻ x in I, ENNReal.ofReal (vWeight E2 x)) := by
      rw [← lintegral_add_left (measurable_vWeight E1).ennreal_ofReal]
      refine lintegral_mono fun x => ?_
      rw [← ENNReal.ofReal_add (vWeight_nonneg E1 x) (vWeight_nonneg E2 x)]
      exact ENNReal.ofReal_le_ofReal (hsubadd x)
    calc ∫⁻ x in I, ENNReal.ofReal (vWeight E x)
        ≤ ENNReal.ofReal (2 * Real.sqrt 6 * L) * ENNReal.ofReal (vWeight E y) +
          ENNReal.ofReal (Real.sqrt 2 * L) * ENNReal.ofReal (vWeight E y) :=
          le_trans h1 (add_le_add hint_near hint_far)
      _ = ENNReal.ofReal ((2 * Real.sqrt 6 + Real.sqrt 2) * L) * ENNReal.ofReal (vWeight E y) := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
      _ ≤ ENNReal.ofReal (7 * L) * ENNReal.ofReal (vWeight E y) := by gcongr
      _ = 7 * ENNReal.ofReal (vWeight E y) * ENNReal.ofReal L := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
  exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hL).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr htot

/-! #### Final single-weight assembly and disproof of Rubio de Francia conjecture -/

private lemma rubio_de_francia_counterexample :
    ∃ w : ℝ → ℝ,
      OMA.S_arxiv_2308_01442.IsWeight w ∧
      OMA.S_arxiv_2308_01442.IsA1 w ∧
      ¬ OMA.S_arxiv_2308_01442.RubioDeFranciaBoundedOnL2Weighted w := by
  classical
  -- Parameters for stage n : ℕ
  let t : ℕ → ℝ := fun n => (2 : ℝ) ^ (10 * n)
  let δ : ℕ → ℝ := fun n => ((2 : ℝ) ^ (2 * n + 2))⁻¹
  let b : ℕ → ℝ := fun n => ((2 : ℝ) ^ (n + 1))⁻¹
  have hδ_pos : ∀ n, 0 < δ n := fun n => by dsimp only [δ]; positivity
  have hδ_le : ∀ n, δ n ≤ 1 / 4 := fun n => by
    dsimp only [δ]
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [this]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hb_pos : ∀ n, 0 < b n := fun n => by dsimp only [b]; positivity
  have hb_sum : HasSum b 1 := by
    have hgeom : HasSum (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) 2 := by
      have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      rwa [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h1
    have hmul := hgeom.mul_left (1 / 2 : ℝ)
    simpa [b, one_div, pow_succ, mul_inv, mul_comm] using hmul
  -- Choose thin-set concentration configuration at each stage n
  have hcfg : ∀ n : ℕ, ∃ (E F : Set ℝ) (u : Lp ℂ 2 (volume : Measure ℝ))
      (Ω : Finset (Set ℝ)) (hΩ : ∀ ω ∈ Ω, ω.OrdConnected),
      IsOpen E ∧ E ⊆ Set.Ioo (t n) (t n + 1) ∧ E.Nonempty ∧
      MeasurableSet F ∧ F ⊆ Set.Ioo (t n) (t n + 1) ∧
      (∀ᵐ x ∂volume, x ∉ F → (u : ℝ → ℂ) x = 0) ∧
      0 < ‖u‖ ∧
      (∀ y ∈ F, maxHL E y ≤ ENNReal.ofReal (δ n / 2)) ∧
      (Ω : Set (Set ℝ)).PairwiseDisjoint id ∧
      (1 / 2 : ℝ) * ‖u‖ ^ 2 <
        ∫ x in E, ∑ ω ∈ Ω.attach,
          ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩ ω.1 ω.2) u x‖ ^ 2 :=
    fun n => thin_set_concentration (t n) (δ n) (hδ_pos n) (hδ_le n)
  choose En Fn un Ωn hΩn hEn_open hEn_sub hEn_ne hFn_meas hFn_sub hun_supp hun_pos
      hEn_thin hΩn_disj hEn_energy using hcfg
  let vn : ℕ → ℝ → ℝ := fun n x => vWeight (En n) x
  let W : ℝ → ℝ := fun x => ∑' n : ℕ, b n * vn n x
  have hW_summable : ∀ x : ℝ, Summable (fun n : ℕ => b n * vn n x) := fun x =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hb_pos n).le (vWeight_nonneg _ _))
      (fun n => by simpa [mul_one] using mul_le_mul_of_nonneg_left (vWeight_le_one (En n) x) (hb_pos n).le)
      hb_sum.summable
  have hW_pos : ∀ x : ℝ, 0 < W x := fun x => by
    have h0 : 0 < b 0 * vn 0 x := mul_pos (hb_pos 0) (vWeight_pos_of_isOpen_nonempty (hEn_open 0) (hEn_ne 0) x)
    have hle : b 0 * vn 0 x ≤ W x :=
      (hW_summable x).le_tsum 0 fun k _ => mul_nonneg (hb_pos k).le (vWeight_nonneg _ _)
    linarith
  have hW_le1 : ∀ x : ℝ, W x ≤ 1 := fun x => by
    rw [← hb_sum.tsum_eq]
    exact Summable.tsum_le_tsum
      (fun n => by simpa [mul_one] using mul_le_mul_of_nonneg_left (vWeight_le_one (En n) x) (hb_pos n).le)
      (hW_summable x) hb_sum.summable
  have hW_meas : Measurable W :=
    Measurable.tsum fun n => measurable_const.mul (measurable_vWeight (En n))
  have hW_isWeight : OMA.S_arxiv_2308_01442.IsWeight W := by
    refine ⟨hW_pos, ?_⟩
    have hmem : MemLp W ∞ volume :=
      memLp_top_of_bound hW_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_pos (hW_pos x)]; exact hW_le1 x)
    exact hmem.locallyIntegrable (by simp)
  -- Prove IsA1 W with constant C = 7
  have hW_ofReal : ∀ x : ℝ, ENNReal.ofReal (W x) = ∑' n : ℕ, ENNReal.ofReal (b n) * ENNReal.ofReal (vn n x) := by
    intro x
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hb_pos n).le (vWeight_nonneg _ _)) (hW_summable x)]
    refine tsum_congr fun n => ENNReal.ofReal_mul (hb_pos n).le
  have hW_isA1 : OMA.S_arxiv_2308_01442.IsA1 W := by
    refine ⟨7, ENNReal.ofNat_ne_top, fun a b' hab => ?_⟩
    have hpt : ∀ y ∈ Set.Icc a b',
        (∫⁻ x in Set.Icc a b', ENNReal.ofReal (W x)) / ENNReal.ofReal (b' - a) ≤
          7 * ENNReal.ofReal (W y) := by
      intro y hy
      simp_rw [hW_ofReal]
      rw [lintegral_tsum (f := fun n x => ENNReal.ofReal (b n) * ENNReal.ofReal (vn n x))
        fun n => (measurable_const.mul (measurable_vWeight (En n)).ennreal_ofReal).aemeasurable]
      rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [← div_eq_mul_inv, lintegral_const_mul _ (measurable_vWeight (En n)).ennreal_ofReal, mul_div_assoc]
      have hcr := coifman_rochberg_A1 (En n) (hEn_open n).measurableSet a b' hab y hy
      calc ENNReal.ofReal (b n) * ((∫⁻ x in Set.Icc a b', ENNReal.ofReal (vn n x)) / ENNReal.ofReal (b' - a))
          ≤ ENNReal.ofReal (b n) * (7 * ENNReal.ofReal (vn n y)) := by gcongr
        _ = 7 * (ENNReal.ofReal (b n) * ENNReal.ofReal (vn n y)) := by ring
    -- Convert pointwise bound on Icc a b' to essInf bound
    have hle_ess : (∫⁻ x in Set.Icc a b', ENNReal.ofReal (W x)) / ENNReal.ofReal (b' - a) / 7 ≤
        essInf (fun x => ENNReal.ofReal (W x)) (volume.restrict (Set.Icc a b')) := by
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
      exact hpt y hy
    have hmul7 : 7 * ((∫⁻ x in Set.Icc a b', ENNReal.ofReal (W x)) / ENNReal.ofReal (b' - a) / 7) ≤
        7 * essInf (fun x => ENNReal.ofReal (W x)) (volume.restrict (Set.Icc a b')) := by gcongr
    rwa [mul_comm 7, ENNReal.div_mul_cancel (by norm_num) ENNReal.ofNat_ne_top] at hmul7
  -- Prove ¬ RubioDeFranciaBoundedOnL2Weighted W
  refine ⟨W, hW_isWeight, hW_isA1, ?_⟩
  rintro ⟨C, hC_top, hC_bound⟩
  -- Separation bound for distinct stages k ≠ n: on U_n = (t n, t n + 1), v_k x ≤ 2 ^ (-(5 * max k n - 1))
  have hsep_dist : ∀ k n : ℕ, k ≠ n → ∀ x ∈ Set.Ioo (t n) (t n + 1), ∀ y ∈ Set.Ioo (t k) (t k + 1),
      (2 : ℝ) ^ (10 * max k n - 1) ≤ |x - y| := by
    intro k n hkn x hx y hy
    rcases lt_or_gt_of_ne hkn with hlt | hlt
    · rw [max_eq_right hlt.le]
      have hn1 : 1 ≤ n := by omega
      have hkn1 : k + 1 ≤ n := hlt
      have hpow_k : (2 : ℝ) ^ (10 * k) ≤ (2 : ℝ) ^ (10 * (n - 1)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h10 : 10 * n = 10 * (n - 1) + 10 := by omega
      have h10m1 : 10 * n - 1 = 10 * (n - 1) + 9 := by omega
      have hgap : (2 : ℝ) ^ (10 * (n - 1)) + 1 ≤ (2 : ℝ) ^ (10 * (n - 1) + 9) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * (n - 1)) := one_le_pow₀ (by norm_num)
        have h2 : (2 : ℝ) ^ (10 * (n - 1) + 9) = 512 * (2 : ℝ) ^ (10 * (n - 1)) := by
          rw [pow_add]; norm_num; ring
        linarith
      have h2n : (2 : ℝ) ^ (10 * n) = 2 * (2 : ℝ) ^ (10 * n - 1) := by
        rw [h10m1, h10, pow_add, pow_add]; norm_num; ring
      have hgap' : (2 : ℝ) ^ (10 * k) + 1 ≤ (2 : ℝ) ^ (10 * n - 1) := by
        rw [h10m1]; linarith
      dsimp only [t] at hx hy
      have hxy : (2 : ℝ) ^ (10 * n - 1) ≤ x - y := by linarith [hx.1, hy.2, h2n, hgap']
      rw [abs_of_nonneg (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n - 1) by positivity])]
      exact hxy
    · rw [max_eq_left hlt.le]
      have hk1 : 1 ≤ k := by omega
      have hpow_n : (2 : ℝ) ^ (10 * n) ≤ (2 : ℝ) ^ (10 * (k - 1)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h10 : 10 * k = 10 * (k - 1) + 10 := by omega
      have h10m1 : 10 * k - 1 = 10 * (k - 1) + 9 := by omega
      have hgap : (2 : ℝ) ^ (10 * (k - 1)) + 1 ≤ (2 : ℝ) ^ (10 * (k - 1) + 9) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * (k - 1)) := one_le_pow₀ (by norm_num)
        have h2 : (2 : ℝ) ^ (10 * (k - 1) + 9) = 512 * (2 : ℝ) ^ (10 * (k - 1)) := by
          rw [pow_add]; norm_num; ring
        linarith
      have h2k : (2 : ℝ) ^ (10 * k) = 2 * (2 : ℝ) ^ (10 * k - 1) := by
        rw [h10m1, h10, pow_add, pow_add]; norm_num; ring
      have hgap' : (2 : ℝ) ^ (10 * n) + 1 ≤ (2 : ℝ) ^ (10 * k - 1) := by
        rw [h10m1]; linarith
      dsimp only [t] at hx hy
      have hyx : (2 : ℝ) ^ (10 * k - 1) ≤ y - x := by linarith [hy.1, hx.2, h2k, hgap']
      rw [abs_sub_comm, abs_of_nonneg (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * k - 1) by positivity])]
      exact hyx
  have hvn_far : ∀ k n : ℕ, k ≠ n → ∀ x ∈ Set.Ioo (t n) (t n + 1),
      vn k x ≤ ((2 : ℝ) ^ (5 * max k n - 1))⁻¹ := by
    intro k n hkn x hx
    have hmax1 : 1 ≤ max k n := by omega
    have hmhl := maxHL_far_le (E := En k) (t₀ := t k) (x := x) (d := (2 : ℝ) ^ (10 * max k n - 1))
      (by positivity) (hEn_sub k) (fun y hy => hsep_dist k n hkn x hx y hy)
    have htr : (maxHL (En k) x).toReal ≤ ((2 : ℝ) ^ (10 * max k n - 1))⁻¹ := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmhl
      rwa [one_div, ENNReal.toReal_ofReal (by positivity)] at this
    have hpow_le : (2 : ℝ) ^ (2 * (5 * max k n - 1)) ≤ (2 : ℝ) ^ (10 * max k n - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hsq : ((2 : ℝ) ^ (10 * max k n - 1))⁻¹ ≤ (((2 : ℝ) ^ (5 * max k n - 1))⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul, mul_comm (5 * max k n - 1) 2]
      exact inv_anti₀ (by positivity) hpow_le
    unfold vn vWeight
    calc Real.sqrt (maxHL (En k) x).toReal
        ≤ Real.sqrt ((((2 : ℝ) ^ (5 * max k n - 1))⁻¹) ^ 2) := Real.sqrt_le_sqrt (le_trans htr hsq)
      _ = ((2 : ℝ) ^ (5 * max k n - 1))⁻¹ := Real.sqrt_sq (by positivity)
  -- Upper bound on W on Fn n: W x ≤ 2 * b n * 2 ^ (-(n + 1)) = b n * (2 ^ n)⁻¹
  have hW_on_Fn : ∀ n : ℕ, ∀ x ∈ Fn n, W x ≤ b n * ((2 : ℝ) ^ n)⁻¹ := by
    intro n x hx
    have hxU : x ∈ Set.Ioo (t n) (t n + 1) := hFn_sub n hx
    -- Split W x = (∑_{k < n} b k * vn k x) + b n * vn n x + (∑_{k > n} b k * vn k x)
    have hself : b n * vn n x ≤ b n * ((2 : ℝ) ^ (n + 1))⁻¹ := by
      have hthin := hEn_thin n x hx
      have htr : (maxHL (En n) x).toReal ≤ δ n / 2 := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hthin
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hsq : δ n / 2 ≤ (((2 : ℝ) ^ (n + 1))⁻¹) ^ 2 := by
        dsimp only [δ]
        rw [inv_pow, ← pow_mul, show (n + 1) * 2 = 2 * n + 2 by ring]
        linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (2 * n + 2))⁻¹ by positivity]
      have hvn_le : vn n x ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by
        unfold vn vWeight
        calc Real.sqrt (maxHL (En n) x).toReal
            ≤ Real.sqrt ((((2 : ℝ) ^ (n + 1))⁻¹) ^ 2) := Real.sqrt_le_sqrt (le_trans htr hsq)
          _ = ((2 : ℝ) ^ (n + 1))⁻¹ := Real.sqrt_sq (by positivity)
      exact mul_le_mul_of_nonneg_left hvn_le (hb_pos n).le
    have hsplit : W x = (∑ k ∈ Finset.range n, b k * vn k x) + b n * vn n x +
        ∑' m : ℕ, b (n + 1 + m) * vn (n + 1 + m) x := by
      have h1 := (hW_summable x).sum_add_tsum_nat_add (n + 1)
      rw [Finset.sum_range_succ] at h1
      dsimp only [W]
      rw [← h1]
      congr 1; refine tsum_congr fun m => by ring_nf
    have hpast : ∑ k ∈ Finset.range n, b k * vn k x ≤ (1 / 2) * (b n * ((2 : ℝ) ^ (n + 1))⁻¹) := by
      rcases lt_trichotomy n 1 with hn0 | hn1 | hn2
      · have : n = 0 := by omega
        subst this; simp; positivity
      · subst hn1
        rw [Finset.sum_range_one]
        have hf := hvn_far 0 1 (by norm_num) x hxU
        have hmax : max 0 1 = 1 := rfl
        rw [hmax] at hf
        have hmul := mul_le_mul_of_nonneg_left hf (hb_pos 0).le
        dsimp only [b] at hmul ⊢
        linarith [show ((2 : ℝ) ^ (0 + 1))⁻¹ * ((2 : ℝ) ^ (5 * 1 - 1))⁻¹ =
            (1 / 2) * (((2 : ℝ) ^ (1 + 1))⁻¹ * ((2 : ℝ) ^ (1 + 1))⁻¹) by norm_num]
      · have hterm : ∀ k ∈ Finset.range n, b k * vn k x ≤ b k * ((2 : ℝ) ^ (5 * n - 1))⁻¹ := by
          intro k hk
          have hkn : k < n := Finset.mem_range.mp hk
          have hf := hvn_far k n hkn.ne x hxU
          rw [max_eq_right hkn.le] at hf
          exact mul_le_mul_of_nonneg_left hf (hb_pos k).le
        have hsum_b : ∑ k ∈ Finset.range n, b k ≤ 1 :=
          sum_le_hasSum (Finset.range n) (fun k _ => (hb_pos k).le) hb_sum
        have hpow_cmp : (2 : ℝ) ^ (2 * n + 3) ≤ (2 : ℝ) ^ (5 * n - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc ∑ k ∈ Finset.range n, b k * vn k x
            ≤ ∑ k ∈ Finset.range n, b k * ((2 : ℝ) ^ (5 * n - 1))⁻¹ := Finset.sum_le_sum hterm
          _ = (∑ k ∈ Finset.range n, b k) * ((2 : ℝ) ^ (5 * n - 1))⁻¹ := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * ((2 : ℝ) ^ (5 * n - 1))⁻¹ := by gcongr
          _ = ((2 : ℝ) ^ (5 * n - 1))⁻¹ := one_mul _
          _ ≤ ((2 : ℝ) ^ (2 * n + 3))⁻¹ := inv_anti₀ (by positivity) hpow_cmp
          _ = (1 / 2) * (b n * ((2 : ℝ) ^ (n + 1))⁻¹) := by
              dsimp only [b]; rw [one_div, ← mul_inv, ← mul_inv]
              congr 1; rw [← pow_add, ← pow_succ']; congr 1; omega
    have hfut : ∑' m : ℕ, b (n + 1 + m) * vn (n + 1 + m) x ≤ (1 / 2) * (b n * ((2 : ℝ) ^ (n + 1))⁻¹) := by
      have hterm : ∀ m : ℕ, b (n + 1 + m) * vn (n + 1 + m) x ≤
          ((2 : ℝ) ^ (6 * n + 6))⁻¹ * ((1 / 2 : ℝ) ^ m) := by
        intro m
        have hne : n + 1 + m ≠ n := by omega
        have hf := hvn_far (n + 1 + m) n hne x hxU
        rw [max_eq_left (by omega)] at hf
        have h1 : b (n + 1 + m) * vn (n + 1 + m) x ≤
            ((2 : ℝ) ^ (n + 1 + m + 1))⁻¹ * ((2 : ℝ) ^ (5 * (n + 1 + m) - 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hf (hb_pos _).le
        have h2 : (2 : ℝ) ^ (6 * n + 6 + m) ≤ (2 : ℝ) ^ ((n + 1 + m + 1) + (5 * (n + 1 + m) - 1)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc b (n + 1 + m) * vn (n + 1 + m) x
            ≤ ((2 : ℝ) ^ ((n + 1 + m + 1) + (5 * (n + 1 + m) - 1)))⁻¹ := by
                rwa [← mul_inv, ← pow_add] at h1
          _ ≤ ((2 : ℝ) ^ (6 * n + 6 + m))⁻¹ := inv_anti₀ (by positivity) h2
          _ = ((2 : ℝ) ^ (6 * n + 6))⁻¹ * ((1 / 2 : ℝ) ^ m) := by
              rw [pow_add, mul_inv, one_div, inv_pow]
      have hgeom : HasSum (fun m : ℕ => ((2 : ℝ) ^ (6 * n + 6))⁻¹ * ((1 / 2 : ℝ) ^ m))
          (((2 : ℝ) ^ (6 * n + 6))⁻¹ * 2) := by
        have hg : HasSum (fun m : ℕ => ((1 / 2 : ℝ) ^ m)) 2 := by
          have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          rwa [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h1
        exact hg.mul_left _
      have hsumm_fut : Summable (fun m : ℕ => b (n + 1 + m) * vn (n + 1 + m) x) :=
        Summable.of_nonneg_of_le (fun m => mul_nonneg (hb_pos _).le (vWeight_nonneg _ _)) hterm hgeom.summable
      have hpow_cmp : (2 : ℝ) ^ (2 * n + 3) ≤ (2 : ℝ) ^ (6 * n + 5) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc ∑' m : ℕ, b (n + 1 + m) * vn (n + 1 + m) x
          ≤ ((2 : ℝ) ^ (6 * n + 6))⁻¹ * 2 := by
              rw [← hgeom.tsum_eq]; exact Summable.tsum_le_tsum hterm hsumm_fut hgeom.summable
        _ = ((2 : ℝ) ^ (6 * n + 5))⁻¹ := by
            rw [show 6 * n + 6 = (6 * n + 5) + 1 by omega, pow_succ, mul_inv]
            field_simp
        _ ≤ ((2 : ℝ) ^ (2 * n + 3))⁻¹ := inv_anti₀ (by positivity) hpow_cmp
        _ = (1 / 2) * (b n * ((2 : ℝ) ^ (n + 1))⁻¹) := by
            dsimp only [b]; rw [one_div, ← mul_inv, ← mul_inv]
            congr 1; rw [← pow_add, ← pow_succ']; congr 1; omega
    have h2b : 2 * (b n * ((2 : ℝ) ^ (n + 1))⁻¹) = b n * ((2 : ℝ) ^ n)⁻¹ := by
      rw [pow_succ, mul_inv]; ring
    linarith
  -- Lower bound on W on En n: W x ≥ b n
  have hW_on_En : ∀ n : ℕ, ∀ x ∈ En n, b n ≤ W x := fun n x hx => by
    have hv1 : vn n x = 1 := vWeight_eq_one_of_isOpen (hEn_open n) hx
    calc b n = b n * vn n x := by rw [hv1, mul_one]
      _ ≤ W x := (hW_summable x).le_tsum n fun k _ => mul_nonneg (hb_pos k).le (vWeight_nonneg _ _)
  -- Pick n large enough that 2 ^ n > 2 * C.toReal + 1
  let n : ℕ := Nat.ceil (2 * C.toReal) + 2
  have hn_big : 2 * C.toReal < (2 : ℝ) ^ n := by
    have h1 : 2 * C.toReal ≤ (Nat.ceil (2 * C.toReal) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * C.toReal) : ℝ) + 2 ≤ (2 : ℝ) ^ n := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      have hcast : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast this
      have hn_r : (n : ℝ) = (Nat.ceil (2 * C.toReal) : ℝ) + 2 := by push_cast [n]; rfl
      linarith
    linarith
  -- Apply hC_bound to (Ωn n, un n)
  have hbound := hC_bound (Ωn n : Set (Set ℝ)) (fun ω hω => hΩn n ω hω)
    (Ωn n).countable_toSet (hΩn_disj n) (un n)
  -- Upper bound RHS ≤ C * ofReal (b n * (2^n)⁻¹ * ‖un n‖²)
  have hRHS_le : ∫⁻ x, ‖(un n : ℝ → ℂ) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (W x) ≤
      ENNReal.ofReal (b n * ((2 : ℝ) ^ n)⁻¹ * ‖un n‖ ^ 2) := by
    have hpt : ∀ᵐ x ∂volume, ‖(un n : ℝ → ℂ) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (W x) ≤
        ENNReal.ofReal (b n * ((2 : ℝ) ^ n)⁻¹) * ENNReal.ofReal (‖(un n : ℝ → ℂ) x‖ ^ 2) := by
      filter_upwards [hun_supp n] with x hxu
      by_cases hxF : x ∈ Fn n
      · have hnorm_eq : ‖(un n : ℝ → ℂ) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖(un n : ℝ → ℂ) x‖ ^ 2) := by
          rw [ENNReal.rpow_ofNat, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [hnorm_eq, mul_comm]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hW_on_Fn n x hxF)) (zero_le)
      · rw [hxu hxF, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
        exact zero_le
    calc ∫⁻ x, ‖(un n : ℝ → ℂ) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (W x)
        ≤ ∫⁻ x, ENNReal.ofReal (b n * ((2 : ℝ) ^ n)⁻¹) * ENNReal.ofReal (‖(un n : ℝ → ℂ) x‖ ^ 2) :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal (b n * ((2 : ℝ) ^ n)⁻¹) * ∫⁻ x, ENNReal.ofReal (‖(un n : ℝ → ℂ) x‖ ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (b n * ((2 : ℝ) ^ n)⁻¹) * ENNReal.ofReal (‖un n‖ ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp (un n)).norm.integrable_sq
            (Eventually.of_forall fun _ => sq_nonneg _), ← l2_norm_sq_eq_integral]
      _ = ENNReal.ofReal (b n * ((2 : ℝ) ^ n)⁻¹ * ‖un n‖ ^ 2) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  -- Lower bound LHS > ofReal (b n * (1/2 * ‖un n‖²))
  have hLHS_gt : ENNReal.ofReal (b n * ((1 / 2 : ℝ) * ‖un n‖ ^ 2)) <
      ∫⁻ x, OMA.S_arxiv_2308_01442.rubioDeFranciaSquareFunction (Ωn n : Set (Set ℝ))
        (fun ω hω => hΩn n ω hω) (un n) x ^ (2 : ℝ) * ENNReal.ofReal (W x) := by
    have hsq_simp : ∀ x : ℝ,
        OMA.S_arxiv_2308_01442.rubioDeFranciaSquareFunction (Ωn n : Set (Set ℝ))
          (fun ω hω => hΩn n ω hω) (un n) x ^ (2 : ℝ) =
        ENNReal.ofReal (∑ ω ∈ (Ωn n).attach,
          ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩn n ω.1 ω.2) (un n) x‖ ^ 2) := by
      intro x
      unfold OMA.S_arxiv_2308_01442.rubioDeFranciaSquareFunction
      rw [← ENNReal.rpow_mul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one]
      rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      -- Equiv between (Ωn n : Set (Set ℝ)) subtype and (Ωn n).attach
      refine Finset.sum_equiv (Equiv.subtypeEquivRight fun _ => Finset.mem_coe) (by simp) fun ω _ => ?_
      rw [ENNReal.rpow_ofNat, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rfl
    have hEn_int : IntegrableOn (fun x => ∑ ω ∈ (Ωn n).attach,
        ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩn n ω.1 ω.2) (un n) x‖ ^ 2) (En n) volume :=
      (integrable_finsetSum _ fun ω _ => (Lp.memLp _).norm.integrable_sq).integrableOn
    have hhalf_pos : 0 < (1 / 2 : ℝ) * ‖un n‖ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (hun_pos n))
    have hlt_real : ENNReal.ofReal (b n * ((1 / 2 : ℝ) * ‖un n‖ ^ 2)) <
        ENNReal.ofReal (b n * ∫ x in En n, ∑ ω ∈ (Ωn n).attach,
          ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩn n ω.1 ω.2) (un n) x‖ ^ 2) := by
      refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos (hb_pos n) (lt_trans hhalf_pos (hEn_energy n)))).mpr ?_
      exact mul_lt_mul_of_pos_left (hEn_energy n) (hb_pos n)
    calc ENNReal.ofReal (b n * ((1 / 2 : ℝ) * ‖un n‖ ^ 2))
        < ENNReal.ofReal (b n * ∫ x in En n, ∑ ω ∈ (Ωn n).attach,
            ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩn n ω.1 ω.2) (un n) x‖ ^ 2) := hlt_real
      _ = ENNReal.ofReal (b n) * ∫⁻ x in En n, ENNReal.ofReal (∑ ω ∈ (Ωn n).attach,
            ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩn n ω.1 ω.2) (un n) x‖ ^ 2) := by
          rw [ENNReal.ofReal_mul (hb_pos n).le,
            ofReal_integral_eq_lintegral_ofReal hEn_int
              (ae_restrict_of_forall_mem (hEn_open n).measurableSet fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      _ = ∫⁻ x in En n, ENNReal.ofReal (∑ ω ∈ (Ωn n).attach,
            ‖OMA.S_arxiv_2308_01442.fourierRestriction ω.1 (hΩn n ω.1 ω.2) (un n) x‖ ^ 2) * ENNReal.ofReal (b n) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun _ => mul_comm _ _
      _ ≤ ∫⁻ x in En n, OMA.S_arxiv_2308_01442.rubioDeFranciaSquareFunction (Ωn n : Set (Set ℝ))
            (fun ω hω => hΩn n ω hω) (un n) x ^ (2 : ℝ) * ENNReal.ofReal (W x) := by
          refine setLIntegral_mono_ae' (hEn_open n).measurableSet (Eventually.of_forall fun x hx => ?_)
          rw [hsq_simp x]
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hW_on_En n x hx)) (zero_le)
      _ ≤ ∫⁻ x, OMA.S_arxiv_2308_01442.rubioDeFranciaSquareFunction (Ωn n : Set (Set ℝ))
            (fun ω hω => hΩn n ω hω) (un n) x ^ (2 : ℝ) * ENNReal.ofReal (W x) :=
          setLIntegral_le_lintegral _ _
  -- Combine hLHS_gt, hbound, hRHS_le -> contradiction!
  have hcontra : ENNReal.ofReal (b n * ((1 / 2 : ℝ) * ‖un n‖ ^ 2)) <
      ENNReal.ofReal (C.toReal * (b n * ((2 : ℝ) ^ n)⁻¹ * ‖un n‖ ^ 2)) := by
    calc ENNReal.ofReal (b n * ((1 / 2 : ℝ) * ‖un n‖ ^ 2))
        < ∫⁻ x, OMA.S_arxiv_2308_01442.rubioDeFranciaSquareFunction (Ωn n : Set (Set ℝ))
            (fun ω hω => hΩn n ω hω) (un n) x ^ (2 : ℝ) * ENNReal.ofReal (W x) := hLHS_gt
      _ ≤ C * ∫⁻ x, ‖(un n : ℝ → ℂ) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (W x) := hbound
      _ ≤ C * ENNReal.ofReal (b n * ((2 : ℝ) ^ n)⁻¹ * ‖un n‖ ^ 2) := by gcongr
      _ = ENNReal.ofReal (C.toReal * (b n * ((2 : ℝ) ^ n)⁻¹ * ‖un n‖ ^ 2)) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hC_top]
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  have hreal_lt : b n * ((1 / 2 : ℝ) * ‖un n‖ ^ 2) < C.toReal * (b n * ((2 : ℝ) ^ n)⁻¹ * ‖un n‖ ^ 2) := by
    have hpos_rhs : 0 < C.toReal * (b n * ((2 : ℝ) ^ n)⁻¹ * ‖un n‖ ^ 2) := by
      by_contra hle; push Not at hle
      have h0 : ENNReal.ofReal (C.toReal * (b n * ((2 : ℝ) ^ n)⁻¹ * ‖un n‖ ^ 2)) = 0 :=
        ENNReal.ofReal_eq_zero.mpr hle
      rw [h0] at hcontra
      exact not_lt_zero hcontra
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mp hcontra
  have hbu_pos : 0 < b n * ‖un n‖ ^ 2 := mul_pos (hb_pos n) (sq_pos_of_pos (hun_pos n))
  have h12_lt : (1 / 2 : ℝ) < C.toReal * ((2 : ℝ) ^ n)⁻¹ := by
    nlinarith
  have h2n_le : (2 : ℝ) ^ n < 2 * C.toReal := by
    have h1 := mul_lt_mul_of_pos_right h12_lt (show (0 : ℝ) < 2 * (2 : ℝ) ^ n by positivity)
    have hL : (1 / 2 : ℝ) * (2 * (2 : ℝ) ^ n) = (2 : ℝ) ^ n := by ring
    have hR : C.toReal * ((2 : ℝ) ^ n)⁻¹ * (2 * (2 : ℝ) ^ n) = 2 * C.toReal := by
      field_simp [(show ((2 : ℝ) ^ n) ≠ 0 by positivity)]
    linarith
  linarith

end OMA.P_arxiv_2308_01442

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2308_01442.main) := by
  intro hmain
  obtain ⟨w, hw, hA1, hnot⟩ := OMA.P_arxiv_2308_01442.rubio_de_francia_counterexample
  exact hnot ((hmain w hw).mpr hA1)
