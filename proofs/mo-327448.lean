import OMAStatements.S_mo_327448

/- Crux:
For every M : Set Ambient, η : M → Ambient, and Ω : Set Ambient, if M is a
closed embedded surface, η is a unit normal, and Ω is the outward component
for η, then for every q : unitSphere whose value lies outside M ∪ Ω,
the integral over M of c η (-q) against surfaceArea M equals the integral
over Ω (lifted to unitSphere) of x ↦ (1 - ⟪x,q⟫_ℝ)⁻¹ - 2 against
(volume : Measure Ambient).toSphere. -/

open OMA.S_mo_327448 MeasureTheory Set Filter Function Module TopologicalSpace
open scoped InnerProductSpace ContDiff BigOperators Topology ENNReal NNReal Pointwise

section
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

private theorem hausdorff_image_compare {f : E → F} {g : E → F} {s : Set E}
    (hg : InjOn g s) {K : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist (g x) (g y)) (d : ℕ) :
    (μHE[d] : Measure F) (f '' s) ≤ (K : ℝ≥0∞) ^ d * (μHE[d] : Measure F) (g '' s) := by
  let T := f ∘ invFunOn g s
  have hinv (x : E) (hx : x ∈ s) : invFunOn g s (g x) = x := hg.leftInvOn_invFunOn hx
  have hT : LipschitzOnWith K T (g '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [T, comp_apply, hinv x hx, hinv y hy] using h x hx y hy
  have heq : T '' (g '' s) = f '' s := by
    rw [image_image]
    exact EqOn.image_eq fun x hx => congrArg f (hinv x hx)
  have bound := hT.hausdorffMeasure_image_le (show (0 : ℝ) ≤ d by positivity)
  rw [heq, ENNReal.rpow_natCast] at bound
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Measure.nnreal_smul_coe_apply]
  rw [← mul_left_comm]
  gcongr

private theorem continuous_normDet :
    Continuous fun A : E →L[ℝ] F => A.toLinearMap.normDet := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hA : Continuous (fun A : E →L[ℝ] F => A.adjoint) :=
    ContinuousLinearMap.adjoint.continuous
  have h := Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp
    (hA.clm_comp continuous_id))
  convert h using 1
  ext A
  change _ = Real.sqrt ((A.adjoint.comp A).det)
  rw [← ContinuousLinearMap.normDet_sq]
  simp [Real.sqrt_sq, LinearMap.normDet_nonneg]

private theorem local_area_comparison {f : E → F} {D : Set E} (hD : IsOpen D)
    (hf : ContDiffOn ℝ 1 f D) (hfi : InjOn f D) {x : E} (hx : x ∈ D)
    (hreg : Injective (fderiv ℝ f x)) {K : ℝ≥0} (hK : 1 < K) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
      ∀ s : Set E, MeasurableSet s → s ⊆ U →
      ((μHE[finrank ℝ E] : Measure F) (f '' s) ≤ (K : ℝ≥0∞) ^ (finrank ℝ E + 1) *
        (∫⁻ y in s, ENNReal.ofReal (fderiv ℝ f y).toLinearMap.normDet)) ∧
      ((∫⁻ y in s, ENNReal.ofReal (fderiv ℝ f y).toLinearMap.normDet) ≤
        (K : ℝ≥0∞) ^ (finrank ℝ E + 1) * (μHE[finrank ℝ E] : Measure F) (f '' s)) := by
  let A := fderiv ℝ f x
  let J := fun y : E => (fderiv ℝ f y).toLinearMap.normDet
  have hJ : ∀ y, 0 ≤ J y := fun y => LinearMap.normDet_nonneg _
  have hJx : 0 < J x := by
    have hn : A.toLinearMap.normDet ≠ 0 :=
      (A.toLinearMap.normDet_ne_zero_tfae.out 1 0).mp (LinearMap.ker_eq_bot.mpr hreg)
    exact (hJ x).lt_of_ne hn.symm
  have hK' : (1 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hC : ContinuousWithinAt J D x :=
    continuous_normDet.continuousAt.comp_continuousWithinAt
      (hf.continuousOn_fderiv_of_isOpen hD le_rfl x hx)
  have hl : J x / (K : ℝ) < J x := div_lt_self hJx hK'
  have hu : J x < (K : ℝ) * J x := by nlinarith
  have hJnear : ∀ᶠ y in 𝓝 x, J x / (K : ℝ) < J y ∧ J y < (K : ℝ) * J x := by
    exact (hC.continuousAt (hD.mem_nhds hx)).eventually (Ioo_mem_nhds hl hu)
  obtain ⟨L, hL, hAnti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hreg
  let δ : ℝ := ((K : ℝ) - 1) / ((K : ℝ) * (L : ℝ))
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hKpos : 0 < (K : ℝ) := by linarith
  have hδ : 0 < δ := div_pos (sub_pos.mpr hK') (mul_pos hKpos hL')
  have hfx := hf.contDiffAt (hD.mem_nhds hx)
  have hstrict := hfx.hasStrictFDerivAt' (hfx.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hp := hstrict.isLittleO.bound hδ
  rw [nhds_prod_eq, eventually_prod_iff] at hp
  obtain ⟨U₁, hU₁, U₂, hU₂, happrox⟩ := hp
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hU₁ hU₂) (inter_mem (hD.mem_nhds hx) hJnear))
  refine ⟨U, hUopen, hxU, fun y hy => (hUsub hy).2.1, ?_⟩
  intro s hs hsU
  let d := finrank ℝ E
  let μ : Measure F := μHE[d]
  let j : E → ℝ≥0∞ := fun y => ENNReal.ofReal (J y)
  have hdist (u v : E) (hu : u ∈ s) (hv : v ∈ s) :
      dist (f u) (f v) ≤ (K : ℝ) * dist (A u) (A v) ∧
      dist (A u) (A v) ≤ (K : ℝ) * dist (f u) (f v) := by
    have hb := happrox (hUsub (hsU hu)).1.1 (hUsub (hsU hv)).1.2
    change ‖f u - f v - A (u - v)‖ ≤ δ * ‖u - v‖ at hb
    have ha := hAnti.le_mul_dist u v
    simp only [dist_eq_norm, ← map_sub] at ha ⊢
    have he := hb.trans (mul_le_mul_of_nonneg_left ha hδ.le)
    have hδL : δ * (L : ℝ) = 1 - (K : ℝ)⁻¹ := by
      dsimp [δ]
      field_simp
      <;> ring
    rw [← mul_assoc, hδL] at he
    have hinv : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK'.le
    have hnorm := norm_nonneg (A (u - v))
    have hrel : 1 - (K : ℝ)⁻¹ ≤ (K : ℝ) - 1 := by
      have hh' := mul_le_mul_of_nonneg_left hinv (sub_nonneg.mpr hK'.le)
      rw [sub_mul, one_mul, mul_inv_cancel₀ hKpos.ne', mul_one] at hh'
      exact hh'
    constructor
    · calc
        ‖f u - f v‖ ≤ ‖f u - f v - A (u - v)‖ + ‖A (u - v)‖ :=
          norm_le_norm_sub_add _ _
        _ ≤ ((K : ℝ) - 1) * ‖A (u - v)‖ + ‖A (u - v)‖ :=
          add_le_add_left (he.trans (mul_le_mul_of_nonneg_right hrel hnorm)) _
        _ = (K : ℝ) * ‖A (u - v)‖ := by ring
    · have hr : (K : ℝ)⁻¹ * ‖A (u - v)‖ ≤ ‖f u - f v‖ := by
        calc
          _ = ‖A (u - v)‖ - (1 - (K : ℝ)⁻¹) * ‖A (u - v)‖ := by ring
          _ ≤ ‖A (u - v)‖ - ‖f u - f v - A (u - v)‖ := sub_le_sub_left he _
          _ ≤ ‖f u - f v‖ := by
            rw [sub_le_iff_le_add, add_comm, norm_sub_rev]
            exact norm_le_norm_sub_add _ _
      calc
        _ = (K : ℝ) * ((K : ℝ)⁻¹ * ‖A (u - v)‖) := by rw [← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hr hKpos.le
  have hvolume : μ (A '' s) = j x * volume s :=
    A.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume s
  have hj₁ (y : E) (hy : y ∈ s) : j x ≤ (K : ℝ≥0∞) * j y := by
    change ENNReal.ofReal (J x) ≤ (K : ℝ≥0∞) * ENNReal.ofReal (J y)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (by have hy' := (hUsub (hsU hy)).2.2.1
          exact ((div_lt_iff₀ hKpos).mp hy').le.trans_eq (mul_comm _ _))
  have hj₂ (y : E) (hy : y ∈ s) : j y ≤ (K : ℝ≥0∞) * j x := by
    change ENNReal.ofReal (J y) ≤ (K : ℝ≥0∞) * ENNReal.ofReal (J x)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hUsub (hsU hy)).2.2.2.le
  change (μ (f '' s) ≤ (K : ℝ≥0∞) ^ (d + 1) * (∫⁻ y in s, j y)) ∧
     ((∫⁻ y in s, j y) ≤ (K : ℝ≥0∞) ^ (d + 1) * μ (f '' s))
  constructor
  · have haux : j x * volume s ≤ (K : ℝ≥0∞) * ∫⁻ y in s, j y := by
      rw [← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hs] with y hy using hj₁ y hy
    calc
      _ ≤ (K : ℝ≥0∞) ^ d * μ (A '' s) :=
        hausdorff_image_compare hreg.injOn (fun u hu v hv => (hdist u v hu hv).1) d
      _ ≤ _ := by rw [hvolume, pow_succ, mul_assoc]; gcongr
  · have haux : (∫⁻ y in s, j y) ≤ (K : ℝ≥0∞) * (j x * volume s) := by
      rw [← mul_assoc, ← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hs] with y hy using hj₂ y hy
    calc
      _ ≤ (K : ℝ≥0∞) * (j x * volume s) := haux
      _ ≤ _ := by
        rw [← hvolume, pow_succ', mul_assoc]
        have hcomp := hausdorff_image_compare (hfi.mono (hsU.trans fun y hy => (hUsub hy).2.1))
          (fun u hu v hv => (hdist u v hu hv).2) d
        gcongr

private theorem area_formula {f : E → F} {D s : Set E} (hD : IsOpen D)
    (hf : ContDiffOn ℝ 1 f D) (hfi : InjOn f D)
    (hreg : ∀ x ∈ D, Injective (fderiv ℝ f x)) (hs : MeasurableSet s) (hsD : s ⊆ D) :
    (μHE[finrank ℝ E] : Measure F) (f '' s) =
      ∫⁻ y in s, ENNReal.ofReal (fderiv ℝ f y).toLinearMap.normDet := by
  classical
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  let d := finrank ℝ E
  let μ : Measure F := μHE[d]
  let j : E → ℝ≥0∞ := fun y => ENNReal.ofReal (fderiv ℝ f y).toLinearMap.normDet
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
  haveI : Nonempty D := (hsne.mono hsD).to_subtype
  change μ (f '' s) = ∫⁻ y in s, j y
  have tiling (K : ℝ≥0) (hK : 1 < K) :
      (μ (f '' s) ≤ (K : ℝ≥0∞) ^ (d + 1) * (∫⁻ y in s, j y)) ∧
      ((∫⁻ y in s, j y) ≤ (K : ℝ≥0∞) ^ (d + 1) * μ (f '' s)) := by
    choose U hUo hxU hUD hcomp using fun x : D =>
      local_area_comparison hD hf hfi x.2 (hreg x x.2) hK
    obtain ⟨idx, hcov⟩ := (HereditarilyLindelofSpace.isLindelof D).indexed_countable_subcover U hUo
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
    let C := fun n => s ∩ U (idx n)
    let t := disjointed C
    have htC (n : ℕ) : t n ⊆ C n := disjointed_subset C n
    have htD (n : ℕ) : t n ⊆ D := (htC n).trans ((inter_subset_left).trans hsD)
    have htm (n : ℕ) : MeasurableSet (t n) :=
      MeasurableSet.disjointed (fun n => hs.inter ((hUo (idx n)).measurableSet)) n
    have htcover : (⋃ n, t n) = s := by
      rw [show (⋃ n, t n) = ⋃ n, C n from iUnion_disjointed]
      simp only [C]
      rw [← inter_iUnion, inter_eq_self_of_subset_left (hsD.trans hcov)]
    have htm' (n : ℕ) : MeasurableSet (f '' t n) :=
      (htm n).image_of_continuousOn_injOn (hf.continuousOn.mono (htD n)) (hfi.mono (htD n))
    have ht_disj : Pairwise (Disjoint on t) := disjoint_disjointed _
    have ht_disj' : Pairwise (Disjoint on fun n => f '' t n) := fun i k hik =>
      (ht_disj hik).image hfi (htD i) (htD k)
    have hsum₁ : μ (f '' s) = ∑' n, μ (f '' t n) := by
      conv_lhs => rw [← htcover, image_iUnion, measure_iUnion ht_disj' htm']
    have hsum₂ : (∫⁻ y in s, j y) = ∑' n, ∫⁻ y in t n, j y := by
      conv_lhs => rw [← htcover, lintegral_iUnion htm ht_disj]
    have hb (n : ℕ) := hcomp (idx n) (t n) (htm n) ((htC n).trans inter_subset_right)
    constructor
    · rw [hsum₁, hsum₂, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun n => (hb n).1
    · rw [hsum₁, hsum₂, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun n => (hb n).2
  have approx {a b : ℝ≥0∞} (h : ∀ K : ℝ≥0, 1 < K → a ≤ (K : ℝ≥0∞) ^ (d + 1) * b) :
      a ≤ b := by
    have hc : Continuous fun K : ℝ≥0 => (K : ℝ≥0∞) ^ (d + 1) :=
      (ENNReal.continuous_pow _).comp ENNReal.continuous_coe
    have hlim : Tendsto (fun K : ℝ≥0 => (K : ℝ≥0∞) ^ (d + 1)) (𝓝[>] 1) (𝓝 1) := by
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun K : ℝ≥0 => (K : ℝ≥0∞) ^ (d + 1) * b) (𝓝[>] 1) (𝓝 (1 * b)) := ENNReal.Tendsto.mul_const hlim (Or.inl one_ne_zero)
    rw [one_mul] at hprod
    apply ge_of_tendsto hprod
    filter_upwards [self_mem_nhdsWithin (s := Ioi (1 : ℝ≥0))] with K hK
    exact h K hK
  exact le_antisymm (approx fun K hK => (tiling K hK).1) (approx fun K hK => (tiling K hK).2)


private theorem area_formula_integral {f : E → F} {D s : Set E} (hD : IsOpen D)
    (hf : ContDiffOn ℝ 1 f D) (hfi : InjOn f D)
    (hreg : ∀ x ∈ D, Injective (fderiv ℝ f x)) (hs : MeasurableSet s) (hsD : s ⊆ D)
    {g : F → ℝ} (hg : Measurable g) :
    (∫ z in f '' s, g z ∂(μHE[finrank ℝ E] : Measure F)) =
      ∫ y in s, (fderiv ℝ f y).toLinearMap.normDet * g (f y) := by
  let μ : Measure F := μHE[finrank ℝ E]
  let j : E → ℝ≥0 := fun y => ((fderiv ℝ f y).toLinearMap.normDet).toNNReal
  have hfm := (hf.continuousOn.mono hsD).aemeasurable (μ := volume) hs
  have hjc : ContinuousOn j s :=
    continuous_real_toNNReal.comp_continuousOn (continuous_normDet.comp_continuousOn
      ((hf.continuousOn_fderiv_of_isOpen hD le_rfl).mono hsD))
  have hjm : AEMeasurable j (volume.restrict s) := hjc.aemeasurable hs
  have hmap : Measure.map f ((volume.restrict s).withDensity fun y => j y) =
      μ.restrict (f '' s) := by
    ext t ht
    rw [Measure.map_apply_of_aemeasurable (hfm.mono_ac (withDensity_absolutelyContinuous _ _)) ht,
      withDensity_apply' _, Measure.restrict_apply ht]
    rw [Measure.restrict_restrict' hs]
    have hst : MeasurableSet (f ⁻¹' t ∩ s) := by
      let fs : s → F := fun y => f y
      have hfs : Continuous fs := continuousOn_iff_continuous_restrict.mp
        (hf.continuousOn.mono hsD)
      have himage := (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr (hfs.measurable ht)
      convert himage using 1
      ext x
      simp [fs, and_comm]
    change (∫⁻ a in f ⁻¹' t ∩ s, ENNReal.ofReal (fderiv ℝ f a).toLinearMap.normDet) = _
    rw [← area_formula hD hf hfi hreg hst (inter_subset_right.trans hsD)]
    congr 1
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hys⟩, rfl⟩
      exact ⟨hy, y, hys, rfl⟩
    · rintro ⟨hz, y, hys, rfl⟩
      exact ⟨y, ⟨hz, hys⟩, rfl⟩
  rw [← hmap, integral_map (hfm.mono_ac (withDensity_absolutelyContinuous _ _))
    hg.aestronglyMeasurable, integral_withDensity_eq_integral_smul₀ hjm]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp [Function.comp_def, NNReal.smul_def, j, LinearMap.normDet_nonneg, smul_eq_mul]

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem compact_vert_section {f : E × ℝ → ℝ} (h : HasCompactSupport f) (u : E) :
    HasCompactSupport (fun t => f (u, t)) := by
  apply HasCompactSupport.intro (h.image continuous_snd)
  intro t ht
  exact image_eq_zero_of_notMem_tsupport (fun hmem => ht ⟨(u, t), hmem, rfl⟩)

private theorem vertical_derivative_subgraph {f : E × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hk : HasCompactSupport f) {g : E → ℝ} (hg : Continuous g) :
    (∫ x in {x : E × ℝ | x.2 < g x.1}, fderiv ℝ f x (0, 1)) =
      ∫ u, f (u, g u) := by
  let S : Set (E × ℝ) := {x | x.2 < g x.1}
  let D := fun x : E × ℝ => fderiv ℝ f x (0, (1 : ℝ))
  have hs : MeasurableSet S := (isOpen_lt continuous_snd (hg.comp continuous_fst)).measurableSet
  have hd : Continuous D :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdi : Integrable D := hd.integrable_of_hasCompactSupport (hk.fderiv_apply ℝ (0, 1))
  calc
    (∫ x in S, D x) = ∫ x, S.indicator D x := (integral_indicator hs).symm
    _ = ∫ u, ∫ t, S.indicator D (u, t) := by
      apply integral_prod
      exact hdi.indicator hs
    _ = ∫ u, f (u, g u) := by
      congr with u
      have heq : (fun t => S.indicator D (u, t)) =
          (Iio (g u)).indicator (deriv fun t => f (u, t)) := by
        funext t
        have hderiv : deriv (fun z => f (u, z)) t = D (u, t) := by
          have hdiff := (hf.differentiable one_ne_zero (u, t)).hasFDerivAt
          exact (hdiff.comp_hasDerivAt t ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))).deriv
        by_cases ht : t < g u <;> simp [S, ht, hderiv]
      rw [heq, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio]
      exact (compact_vert_section hk u).integral_Iic_deriv_eq (hf.comp (contDiff_prodMk_right u)) _

private theorem integral_directional_zero {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hk : HasCompactSupport f) (v : E) : ∫ x, fderiv ℝ f x v = 0 := by
  have hD := (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  have hi := hD.integrable_of_hasCompactSupport (μ := (volume : Measure E)) (hk.fderiv_apply ℝ v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure E)) (f := fun _ => (1 : ℝ)) (g := f) (v := v)
  simp only [fderiv_fun_const, ContinuousLinearMap.zero_apply, zero_mul, integrable_zero,
    one_mul, integral_zero, neg_zero] at h
  simpa using h (by simp) hi (hf.continuous.integrable_of_hasCompactSupport hk)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)

private noncomputable def graphShear (g : E → ℝ) (hg : Continuous g) : E × ℝ ≃ₜ E × ℝ where
  toFun x := (x.1, x.2 + g x.1)
  invFun x := (x.1, x.2 - g x.1)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hg.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hg.comp continuous_fst))

private theorem graphShear_preserving {g : E → ℝ} (hg : Continuous g) :
    MeasurePreserving (graphShear g hg) volume volume :=
  MeasurePreserving.skew_product (MeasurePreserving.id (volume : Measure E))
    (measurable_snd.add (hg.measurable.comp measurable_fst))
    (Filter.Eventually.of_forall fun x => map_add_right_eq_self volume (g x))

private theorem horizontal_derivative_subgraph {f : E × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hk : HasCompactSupport f) {g : E → ℝ} (hg : ContDiff ℝ 2 g) (v : E) :
    (∫ x in {x : E × ℝ | x.2 < g x.1}, fderiv ℝ f x (v, 0)) =
      -(∫ u, f (u, g u) * fderiv ℝ g u v) := by
  let e := graphShear g hg.continuous
  let S : Set (E × ℝ) := {x | x.2 < g x.1}
  let S₀ : Set (E × ℝ) := univ ×ˢ Iio (0 : ℝ)
  let G : E × ℝ → ℝ := fun x => f (e x)
  let k : E × ℝ → ℝ := fun x => f x * fderiv ℝ g x.1 v
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hG : ContDiff ℝ 1 G := hf.comp
    (contDiff_fst.prodMk (contDiff_snd.add (hg₁.comp contDiff_fst)))
  have hGk : HasCompactSupport G := hk.comp_homeomorph e
  have hkg : ContDiff ℝ 1 (fun u => fderiv ℝ g u v) :=
    (hg.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const)
  have hk₁ : ContDiff ℝ 1 k := hf.mul (hkg.comp contDiff_fst)
  have hkk : HasCompactSupport k := hk.mul_right
  let D₁ := fun x : E × ℝ => fderiv ℝ f x (v, 0)
  let D₂ := fun x : E × ℝ => fderiv ℝ k x (0, 1)
  have hde (x : E × ℝ) :
      fderiv ℝ G x (v, 0) = D₁ (e x) + D₂ (e x) := by
    have hh := (hg₁.differentiable one_ne_zero x.1).hasFDerivAt
    have he := hasFDerivAt_fst.prodMk
      (hasFDerivAt_snd.add (hh.comp x hasFDerivAt_fst))
    have he' : HasFDerivAt e _ x := he
    have hGx := (hf.differentiable one_ne_zero (e x)).hasFDerivAt.comp x he'
    change HasFDerivAt G _ x at hGx
    rw [hGx.fderiv]
    have haux (z : E × ℝ) : D₂ z = fderiv ℝ g z.1 v * fderiv ℝ f z (0, 1) := by
      have h := ((hf.differentiable one_ne_zero z).hasFDerivAt.mul
        ((hkg.differentiable one_ne_zero z.1).hasFDerivAt.comp z hasFDerivAt_fst))
      change fderiv ℝ k z (0, 1) = _
      change HasFDerivAt k _ z at h
      rw [h.fderiv]
      simp [mul_comm]
    rw [haux]
    simp only [← smul_eq_mul, ← map_smul]
    change (fderiv ℝ f (e x)) (v, 0 + fderiv ℝ g x.1 v) =
      fderiv ℝ f (e x) (v, 0) + fderiv ℝ f (e x) ((fderiv ℝ g x.1 v) • ((0 : E), (1 : ℝ)))
    rw [← map_add]
    simp
  have hS₀ : MeasurableSet S₀ := MeasurableSet.univ.prod measurableSet_Iio
  have hES : e '' S₀ = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change y.2 + g y.1 < g y.1
      exact add_lt_of_neg_left _ hy.2
    · intro hx
      refine ⟨e.symm x, ⟨mem_univ _, ?_⟩, e.apply_symm_apply x⟩
      change x.2 < g x.1 at hx
      exact sub_neg.mpr hx
  have hzero : (∫ x in S₀, fderiv ℝ G x (v, 0)) = 0 := by
    let H := fun x : E × ℝ => fderiv ℝ G x (v, 0)
    have hHc : Continuous H := (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hHi : Integrable H := hHc.integrable_of_hasCompactSupport (hGk.fderiv_apply ℝ (v, 0))
    change ∫ x in S₀, H x = 0
    have hm : (volume : Measure (E × ℝ)).restrict S₀ =
        (volume : Measure E).prod ((volume : Measure ℝ).restrict (Iio 0)) := by
      change volume.restrict (univ ×ˢ Iio (0 : ℝ)) = _
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hHi₀ := hHi.integrableOn (s := S₀)
    change Integrable H (volume.restrict S₀) at hHi₀
    rw [hm] at hHi₀ ⊢
    rw [integral_prod_symm H hHi₀]
    have hsec (t : ℝ) : (∫ u, H (u,t)) = 0 := by
      have hc : ContDiff ℝ 1 (fun u => G (u,t)) := hG.comp (contDiff_prodMk_left t)
      have hcompact : HasCompactSupport (fun u => G (u,t)) := by
        apply HasCompactSupport.intro (hGk.image continuous_fst)
        intro u hu
        exact image_eq_zero_of_notMem_tsupport (fun hmem => hu ⟨(u,t), hmem, rfl⟩)
      convert integral_directional_zero hc hcompact v using 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u => by
        have hpair : HasFDerivAt (fun u : E => (u, t))
            ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)) u :=
          (hasFDerivAt_id u).prodMk (hasFDerivAt_const t u)
        have hcu := (hG.differentiable one_ne_zero (u,t)).hasFDerivAt.comp u hpair
        change HasFDerivAt (fun u => G (u,t)) _ u at hcu
        change H (u,t) = fderiv ℝ (fun u => G (u,t)) u v
        rw [hcu.fderiv]
        simp [H]
    simp_rw [hsec, integral_zero]
  have hsum : (∫ x in S, D₁ x + D₂ x) = 0 := by
    rw [← hES, (graphShear_preserving hg.continuous).setIntegral_image_emb e.measurableEmbedding]
    rw [← hzero]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => (hde x).symm
  have h₁c : Continuous D₁ := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₂c : Continuous D₂ := (hk₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₁ : Integrable D₁ := h₁c.integrable_of_hasCompactSupport (hk.fderiv_apply ℝ (v, 0))
  have h₂ : Integrable D₂ := h₂c.integrable_of_hasCompactSupport (hkk.fderiv_apply ℝ (0, 1))
  rw [integral_add h₁.integrableOn h₂.integrableOn,
    vertical_derivative_subgraph hk₁ hkk hg.continuous] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

private theorem trace_product_components (A : E × ℝ →ₗ[ℝ] E × ℝ)
    (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) :
    LinearMap.trace ℝ (E × ℝ) A =
      (∑ i, ⟪b i, (A (b i, 0)).1⟫_ℝ) + (A (0, 1)).2 := by
  classical
  let e := (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm
  let b₁ : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  rw [← LinearMap.trace_conj' A e, LinearMap.trace_eq_sum_inner _ (b.prod b₁),
    Fintype.sum_sum_type]
  simp [e, b₁, LinearEquiv.conj_apply, WithLp.prod_inner_apply]

private theorem divergence_subgraph {F : E × ℝ → E × ℝ}
    (hF : ContDiff ℝ 1 F) (hK : HasCompactSupport F)
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) :
    (∫ x in {x : E × ℝ | x.2 < g x.1},
      LinearMap.trace ℝ (E × ℝ) (fderiv ℝ F x).toLinearMap) =
        ∫ u, (F (u, g u)).2 - fderiv ℝ g u (F (u, g u)).1 := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let S : Set (E × ℝ) := {x : E × ℝ | x.2 < g x.1}
  let f₁ := fun i x => ⟪b i, (F x).1⟫_ℝ
  let f₂ := fun x => (F x).2
  have h₁ (i) : ContDiff ℝ 1 (f₁ i) :=
    (innerSL ℝ (b i)).contDiff.comp (contDiff_fst.comp hF)
  have h₂ : ContDiff ℝ 1 f₂ := contDiff_snd.comp hF
  have hK₁ (i) : HasCompactSupport (f₁ i) := by
    apply HasCompactSupport.intro hK
    intro x hx
    simp [f₁, image_eq_zero_of_notMem_tsupport hx]
  have hK₂ : HasCompactSupport f₂ := by
    apply HasCompactSupport.intro hK
    intro x hx
    simp [f₂, image_eq_zero_of_notMem_tsupport hx]
  have hD₁ (i) (x) : fderiv ℝ (f₁ i) x (b i, 0) =
      ⟪b i, (fderiv ℝ F x (b i, 0)).1⟫_ℝ := by
    let L := (innerSL ℝ (b i)).comp (ContinuousLinearMap.fst ℝ E ℝ)
    have h := L.hasFDerivAt.comp x (hF.differentiable one_ne_zero x).hasFDerivAt
    change HasFDerivAt (f₁ i) _ x at h
    rw [h.fderiv]
    rfl
  have hD₂ (x) : fderiv ℝ f₂ x (0, 1) = (fderiv ℝ F x (0, 1)).2 := by
    have h := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp x
      (hF.differentiable one_ne_zero x).hasFDerivAt
    change HasFDerivAt f₂ _ x at h
    rw [h.fderiv]
    rfl
  have hTrace (x) : LinearMap.trace ℝ (E × ℝ) (fderiv ℝ F x).toLinearMap =
      (∑ i, fderiv ℝ (f₁ i) x (b i, 0)) + fderiv ℝ f₂ x (0, 1) := by
    rw [trace_product_components _ b]
    simp only [hD₁, hD₂, ContinuousLinearMap.coe_coe]
  have deriv_integrable {f : E × ℝ → ℝ} (hc : ContDiff ℝ 1 f)
      (hk : HasCompactSupport f) (v : E × ℝ) :
      Integrable (fun x => fderiv ℝ f x v) ((volume : Measure (E × ℝ)).restrict S) :=
    ((hc.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v)))
      |>.integrable_of_hasCompactSupport (hk.fderiv_apply ℝ v)
  have hbound (i) : Integrable fun u : E => f₁ i (u, g u) * fderiv ℝ g u (b i) := by
    have hcg := (hg.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).continuous
    have hc : Continuous (fun u => f₁ i (u, g u) * fderiv ℝ g u (b i)) :=
      ((h₁ i).continuous.comp (continuous_id.prodMk hcg)).mul
        (((hg.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro ((hK₁ i).image continuous_fst)
    intro u hu
    simp [image_eq_zero_of_notMem_tsupport (fun hm => hu ⟨(u, g u), hm, rfl⟩)]
  have hvertical : Integrable fun u : E => f₂ (u, g u) := by
    refine Continuous.integrable_of_hasCompactSupport (f := fun u => f₂ (u, g u))
      (h₂.continuous.comp (continuous_id.prodMk hg.continuous)) ?_
    apply HasCompactSupport.intro (hK₂.image continuous_fst)
    intro u hu
    exact image_eq_zero_of_notMem_tsupport (fun hm => hu ⟨(u, g u), hm, rfl⟩)
  simp_rw [hTrace]
  rw [integral_add (integrable_finset_sum _ fun i _ => deriv_integrable (h₁ i) (hK₁ i) _)
    (deriv_integrable h₂ hK₂ _), integral_finsetSum _ (fun i _ => deriv_integrable (h₁ i) (hK₁ i) _)]
  change (∑ i, ∫ x in {x : E × ℝ | x.2 < g x.1}, fderiv ℝ (f₁ i) x (b i, 0)) +
    (∫ x in {x : E × ℝ | x.2 < g x.1}, fderiv ℝ f₂ x (0, 1)) = _
  have hh (i) := horizontal_derivative_subgraph (h₁ i) (hK₁ i) hg (b i)
  simp_rw [hh]
  rw [vertical_derivative_subgraph h₂ hK₂ hg.continuous, Finset.sum_neg_distrib,
    ← integral_finsetSum _ (fun i _ => hbound i), add_comm, ← sub_eq_add_neg,
    ← integral_sub hvertical (integrable_finset_sum _ fun i _ => hbound i)]
  congr 1
  funext u
  congr 1
  simp only [f₁, ← smul_eq_mul, ← map_smul, ← map_sum, b.sum_repr']

end

private abbrev Sphere := ↥(Metric.sphere (0 : Ambient) 1)

private noncomputable abbrev sphericalVolume : Measure Sphere :=
  (volume : Measure Ambient).toSphere

private def liftSet (U : Set Ambient) : Set Sphere := Subtype.val ⁻¹' U

private noncomputable def potentialKernel (x q : Sphere) : ℝ :=
  (1 - ⟪(x : Ambient), (q : Ambient)⟫_ℝ)⁻¹

private noncomputable def angleCoord(q y : Ambient) : ℝ :=
  ⟪q, y⟫_ℝ * ‖y‖⁻¹

private noncomputable def fluxField (q y : Ambient) : Ambient :=
  (1 - angleCoord q y)⁻¹ • (angleCoord q y • y - ‖y‖ • q)

private noncomputable def divergence (F : Ambient → Ambient) (y : Ambient) : ℝ :=
  LinearMap.trace ℝ Ambient (fderiv ℝ F y).toLinearMap

private theorem norm_derivative {y : Ambient} (hy : y ≠ 0) :
    HasFDerivAt (fun x : Ambient => ‖x‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
  simp only [Real.sqrt_sq_eq_abs, abs_norm, smul_smul] at h
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have heq : ((1 / (2 * ‖y‖)) • 2 • innerSL ℝ y : Ambient →L[ℝ] ℝ) =
      ‖y‖⁻¹ • innerSL ℝ y := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp
    <;> ring
  rw [← heq]
  exact h

private theorem fluxField_derivative (q : Ambient) (hq : ‖q‖ = 1)
    {y : Ambient} (hy : y ≠ 0) (ha : angleCoord q y ≠ 1) :
    DifferentiableAt ℝ (fluxField q) y ∧
      divergence (fluxField q) y = (1 - angleCoord q y)⁻¹ - 2 := by
  let r := ‖y‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hy
  let a := angleCoord q y
  have hden : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  let R : Ambient →L[ℝ] ℝ := r⁻¹ • innerSL ℝ y
  let A : Ambient →L[ℝ] ℝ :=
    r⁻¹ • innerSL ℝ q + ⟪q, y⟫_ℝ • (-(r ^ 2)⁻¹ • R)
  have hR : HasFDerivAt (fun x : Ambient => ‖x‖) R y := norm_derivative hy
  have hA : HasFDerivAt (angleCoord q) A y := by
    have hInv := (hasDerivAt_inv hr).comp_hasFDerivAt y hR
    have h := (innerSL ℝ q).hasFDerivAt.mul hInv
    have hEq : A = ((innerSL ℝ q) y) • (-(r ^ 2)⁻¹ • R) + r⁻¹ • innerSL ℝ q := by
      simp only [A, innerSL_apply_apply]
      exact add_comm _ _
    rw [hEq]
    exact h
  let N := fun z : Ambient => angleCoord q z • z - ‖z‖ • q
  have hN : HasFDerivAt N (a • ContinuousLinearMap.id ℝ Ambient + A.smulRight y -
      R.smulRight q) y :=
    (hA.smul (hasFDerivAt_id y)).sub (hR.smul_const q)
  have hInv := (hasDerivAt_inv hden).comp_hasFDerivAt y (hA.const_sub 1)
  have hF := hInv.smul hN
  change DifferentiableAt ℝ (fluxField q) y ∧ _ 
  refine ⟨hF.differentiableAt, ?_⟩
  have hyTrace : R y = r := by
    change r⁻¹ * ⟪y, y⟫_ℝ = r
    rw [real_inner_self_eq_norm_sq, ← show r = ‖y‖ from rfl]
    field_simp
  have hqTrace : R q = a := by simp [a, angleCoord, R, r, real_inner_comm, mul_comm]
  have hAy : A y = 0 := by
    simp only [A, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, smul_eq_mul, hyTrace]
    field_simp
    <;> ring
  have hAq : A q = (1 - a ^ 2) / r := by
    simp only [A, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, smul_eq_mul, hqTrace, real_inner_self_eq_norm_sq, hq, one_pow, mul_one]
    dsimp [a, angleCoord]
    field_simp
    <;> ring
  have hAN : A (N y) = -(1 - a ^ 2) := by
    change A (a • y - r • q) = _
    simp only [map_sub, map_smul, hyTrace, hAy, hAq, smul_eq_mul]
    field_simp
    <;> ring
  have hderiv :
      fderiv ℝ (fluxField q) y =
        (1 - a)⁻¹ • (a • ContinuousLinearMap.id ℝ Ambient + A.smulRight y - R.smulRight q) +
          ((1 - a) ^ 2)⁻¹ • A.smulRight (N y) := by
    rw [show fderiv ℝ (fluxField q) y = _ from hF.fderiv]
    ext v
    simp [a, N, ContinuousLinearMap.smulRight_apply]
    <;> ring
  rw [divergence, hderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_smul,
    show (ContinuousLinearMap.id ℝ Ambient).toLinearMap = LinearMap.id from rfl, map_add, map_sub,
    map_smul, LinearMap.trace_id, LinearMap.trace_smulRight, smul_eq_mul, hAy, hqTrace, hAN]
  have ht (L : Ambient →L[ℝ] ℝ) (v : Ambient) :
      LinearMap.trace ℝ Ambient (L.smulRight v).toLinearMap = L v :=
    LinearMap.trace_smulRight L.toLinearMap v
  rw [ht, ht, ht, hAy, hqTrace, hAN]
  have hdim : (Module.finrank ℝ Ambient : ℝ) = 4 := by simp
  rw [hdim]
  change (1 - a)⁻¹ * (a * 4 + 0 - a) + ((1 - a) ^ 2)⁻¹ * -(1 - a ^ 2) = _
  field_simp
  <;> ring

private noncomputable abbrev NormalPerp (q : Ambient) := (ℝ ∙ q : Submodule ℝ Ambient)ᗮ

private theorem normalPerp_inner {q : Ambient} (u : NormalPerp q) :
    ⟪q, (u : Ambient)⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2

private theorem normalPerp_dim {q : Ambient} (hq : ‖q‖ = 1) :
    finrank ℝ (NormalPerp q) = 3 := by
  have hne : q ≠ 0 := by intro h; simp [h] at hq
  have h := (ℝ ∙ q : Submodule ℝ Ambient).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hne, show finrank ℝ Ambient = 4 by simp] at h
  change 1 + finrank ℝ (NormalPerp q) = 4 at h
  omega

private noncomputable def normalSum (q : Ambient) :
    WithLp 2 (NormalPerp q × ℝ) →ₗ[ℝ] Ambient where
  toFun z := (z.fst : Ambient) + z.snd • q
  map_add' x y := by
    change ((x.fst : Ambient) + y.fst) + (x.snd + y.snd) • q =
      ((x.fst : Ambient) + x.snd • q) + ((y.fst : Ambient) + y.snd • q)
    rw [add_smul]
    abel
  map_smul' c x := by
    change c • (x.fst : Ambient) + (c * x.snd) • q =
      c • ((x.fst : Ambient) + x.snd • q)
    rw [smul_add, mul_smul]

private theorem normalSum_inner {q : Ambient} (hq : ‖q‖ = 1)
    (z : WithLp 2 (NormalPerp q × ℝ)) : ⟪q, normalSum q z⟫_ℝ = z.snd := by
  change ⟪q, (z.fst : Ambient) + z.snd • q⟫_ℝ = _
  rw [inner_add_right, inner_smul_right, normalPerp_inner,
    real_inner_self_eq_norm_sq, hq]
  ring

private noncomputable def normalSumIso (q : Ambient) (hq : ‖q‖ = 1) :
    WithLp 2 (NormalPerp q × ℝ) ≃ₗᵢ[ℝ] Ambient := by
  let L : WithLp 2 (NormalPerp q × ℝ) →ₗᵢ[ℝ] Ambient :=
    ⟨normalSum q, fun z => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(z.fst : Ambient) + z.snd • q‖ ^ 2 = _
      simp only [norm_add_sq_real, inner_smul_right, real_inner_comm (z.fst : Ambient),
        show ⟪(z.fst : Ambient), q⟫_ℝ = 0 from
          (real_inner_comm _ _).trans (normalPerp_inner z.fst),
        mul_zero, zero_mul, add_zero, norm_smul, hq, mul_one,
        Real.norm_eq_abs, sq_abs, Submodule.coe_norm]⟩
  apply LinearIsometryEquiv.ofSurjective L
  intro x
  let t := ⟪q, x⟫_ℝ
  let u : NormalPerp q := ⟨x - t • q, by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hq, t]⟩
  refine ⟨WithLp.toLp 2 (u, t), ?_⟩
  change x - t • q + t • q = x
  exact sub_add_cancel _ _

private theorem normalSumIso_snd {q : Ambient} (hq : ‖q‖ = 1) (x : Ambient) :
    ((normalSumIso q hq).symm x).snd = ⟪q, x⟫_ℝ := by
  have h := normalSum_inner hq ((normalSumIso q hq).symm x)
  change ⟪q, (normalSumIso q hq) ((normalSumIso q hq).symm x)⟫_ℝ = _ at h
  simpa using h.symm

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev GraphSpace (E : Type*) := WithLp 2 (E × ℝ)

private noncomputable def graphLinear (d : E →L[ℝ] ℝ) : E →L[ℝ] GraphSpace E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ E).prod d)

private theorem graphLinear_normDet [CompleteSpace E] (d : E →L[ℝ] ℝ) :
    (graphLinear d).toLinearMap.normDet =
      ‖WithLp.toLp 2 (-(InnerProductSpace.toDual ℝ E).symm d, (1 : ℝ))‖ := by
  classical
  let z := (InnerProductSpace.toDual ℝ E).symm d
  let b := stdOrthonormalBasis ℝ E
  let a := fun i => d (b i)
  have hg :
      Matrix.gram ℝ (fun i => graphLinear d (b i)) =
        1 + Matrix.replicateCol Unit a * Matrix.replicateRow Unit a := by
    ext i j
    have hi := orthonormal_iff_ite.mp b.orthonormal i j
    simp only [Matrix.gram_apply, graphLinear, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, WithLp.prod_inner_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, hi, RCLike.inner_apply, conj_trivial, Matrix.add_apply,
      Matrix.one_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, a]
    split <;> simp_all [mul_comm]
  have hs : a ⬝ᵥ a = ‖z‖ ^ 2 := by
    rw [← b.sum_sq_inner_left]
    simp only [dotProduct, ← InnerProductSpace.toDual_symm_apply (y := d), pow_two, a, z]
  apply (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (norm_nonneg _)).mp
  have h : (graphLinear d).toLinearMap.normDet ^ 2 =
      (Matrix.gram ℝ (fun i => graphLinear d (b i))).det :=
    (graphLinear d).toLinearMap.normDet_sq_eq_det_gram b
  rw [h]
  rw [hg, Matrix.det_one_add_replicateCol_mul_replicateRow, hs, WithLp.prod_norm_sq_eq_of_L2]
  simp [z, add_comm]

private theorem graphLinear_oriented_flux [CompleteSpace E] (d : E →L[ℝ] ℝ)
    (n X : GraphSpace E) (hn : ‖n‖ = 1) (hpos : 0 < n.snd)
    (horth : ∀ u, ⟪n, graphLinear d u⟫_ℝ = 0) :
    (graphLinear d).toLinearMap.normDet * ⟪n, X⟫_ℝ = X.snd - d X.fst := by
  let z := (InnerProductSpace.toDual ℝ E).symm d
  let N : GraphSpace E := WithLp.toLp 2 (-z, 1)
  have hz (u : E) : ⟪z, u⟫_ℝ = d u := InnerProductSpace.toDual_symm_apply
  have hnul (u : E) : ⟪n.fst + n.snd • z, u⟫_ℝ = 0 := by
    rw [inner_add_left, real_inner_smul_left, hz u]
    simpa [graphLinear, WithLp.prod_inner_apply, mul_comm] using horth u
  have hnul' : n.fst + n.snd • z = 0 := by
    simpa [inner_self_eq_zero] using hnul (n.fst + n.snd • z)
  have heq : n = n.snd • N := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change n.fst = n.snd • -z
      rw [smul_neg]
      exact eq_neg_of_add_eq_zero_left hnul'
    · change n.snd = n.snd * 1
      rw [mul_one]
  have hscale : n.snd * ‖N‖ = 1 := by
    conv_rhs => rw [← hn, heq]
    simp [norm_smul, abs_of_pos hpos]
  have hX : ⟪N, X⟫_ℝ = X.snd - d X.fst := by
    simp [N, WithLp.prod_inner_apply, hz, sub_eq_neg_add]
  calc
    _ = ‖N‖ * (n.snd * ⟪N, X⟫_ℝ) := by
      rw [graphLinear_normDet]
      congr 1
      conv_lhs => rw [heq]
      rw [real_inner_smul_left]
    _ = _ := by rw [← mul_assoc, mul_comm ‖N‖ n.snd, hscale, one_mul, hX]

end

section
open scoped Pointwise
open SignType

private theorem isOpen_region {M Ω : Set Ambient} {η : M → Ambient}
    (hM : IsClosedEmbeddedSurface M) (hΩ : IsOutwardComponent η Ω) :
    IsOpen (Subtype.val ⁻¹' Ω : Set Sphere) := by
  let U : Set Sphere := Subtype.val ⁻¹' Mᶜ
  have hu : IsOpen U := hM.1.isClosed.isOpen_compl.preimage continuous_subtype_val
  obtain ⟨x, hx, rfl⟩ := hΩ.1
  let x' : Sphere := ⟨x, hx.1⟩
  have hEq : (Subtype.val ⁻¹' connectedComponentIn (unitSphere \ M) x : Set Sphere) =
      connectedComponentIn U x' := by
    ext y
    constructor
    · intro hy
      let g : ↥(unitSphere \ M) → Sphere := fun p => ⟨p.val, p.prop.1⟩
      have hg : Continuous g := continuous_subtype_val.subtype_mk _
      have hmap : MapsTo g univ U := fun p _ => p.prop.2
      change (y : Ambient) ∈ connectedComponentIn (unitSphere \ M) x at hy
      rw [connectedComponentIn_eq_image hx] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      have hmem := hg.continuousOn.mapsTo_connectedComponentIn
        (mem_univ (⟨x,hx⟩ : ↥(unitSphere \ M)))
      rw [connectedComponentIn_univ] at hmem
      have hzmem := connectedComponentIn_mono (g ⟨x,hx⟩) hmap.image_subset (hmem hz)
      rwa [show g z = y from Subtype.ext hzy] at hzmem
    · intro hy
      have hp : MapsTo (Subtype.val : Sphere → Ambient) U (unitSphere \ M) :=
        fun p hp => ⟨p.prop, hp⟩
      exact connectedComponentIn_mono (x' : Ambient) hp.image_subset
        ((continuous_subtype_val.continuousOn.mapsTo_connectedComponentIn
          (show x' ∈ U from hx.2)) hy)
  rw [hEq]
  letI : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp⟩
  letI : LocallyConnectedSpace Sphere :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) Sphere
  exact hu.connectedComponentIn

private theorem exterior_open {M Ω : Set Ambient} {η : M → Ambient}
    (hM : IsClosedEmbeddedSurface M) (hΩ : IsOutwardComponent η Ω) :
    IsOpen (Subtype.val ⁻¹' (M ∪ Ω)ᶜ : Set Sphere) := by
  let U : Set Sphere := Subtype.val ⁻¹' Mᶜ
  have hu : IsOpen U := hM.1.isClosed.isOpen_compl.preimage continuous_subtype_val
  obtain ⟨x, hx, rfl⟩ := hΩ.1
  let g : U → ↥(unitSphere \ M) := fun p => ⟨p.1.1, p.1.2, p.2⟩
  have hg : Continuous g := ((continuous_subtype_val : Continuous (Subtype.val : Sphere → Ambient)).comp
    continuous_subtype_val).subtype_mk _
  have hrel : IsOpen (g ⁻¹' (connectedComponent (⟨x, hx⟩ : ↥(unitSphere \ M)))ᶜ) :=
    isClosed_connectedComponent.isOpen_compl.preimage hg
  have heq :
      Subtype.val '' (g ⁻¹' (connectedComponent (⟨x, hx⟩ : ↥(unitSphere \ M)))ᶜ) =
        (Subtype.val ⁻¹' (M ∪ connectedComponentIn (unitSphere \ M) x)ᶜ : Set Sphere) := by
    rw [connectedComponentIn_eq_image hx]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      intro hy
      rcases hy with hy | ⟨w, hw, he⟩
      · exact z.2 hy
      · exact hz (show g z ∈ connectedComponent ⟨x, hx⟩ by
          rwa [← show w = g z from Subtype.ext he])
    · intro hy
      have hy' : y ∈ U := fun hm => hy (Or.inl hm)
      refine ⟨⟨y, hy'⟩, ?_, rfl⟩
      intro h
      exact hy (Or.inr ⟨g ⟨y, hy'⟩, h, rfl⟩)
  rw [← heq]
  exact hu.isOpenMap_subtype_val _ hrel

private theorem exterior_positive {M Ω : Set Ambient} {η : M → Ambient}
    (hM : IsClosedEmbeddedSurface M) (hΩ : IsOutwardComponent η Ω) :
    0 < sphericalVolume (Subtype.val ⁻¹' (M ∪ Ω)ᶜ : Set Sphere) := by
  obtain ⟨p, hp⟩ := hM.2.1
  obtain ⟨ε, hε, hArc⟩ := hΩ.2 ⟨p, hp⟩
  obtain ⟨ht, ht'⟩ := hArc (ε/2) ⟨by linarith, by linarith⟩
  exact (exterior_open hM hΩ).measure_pos sphericalVolume ⟨⟨_, ht'.1⟩, ht'.2⟩

private theorem patch_cone_null {M : Set Ambient} (P : SurfacePatch M) :
    (volume : Measure Ambient) (Ioo (0:ℝ) 1 • (P.param '' P.domain)) = 0 := by
  let F : ℝ × SurfaceModel → Ambient := fun v => v.1 • P.param v.2
  have hF : ContDiffOn ℝ 1 F (Ioo (0:ℝ) 1 ×ˢ P.domain) := by
    apply contDiff_fst.contDiffOn.smul
    exact (P.smooth.of_le (by simp)).comp contDiff_snd.contDiffOn fun v hv => hv.2
  have hEq : Ioo (0:ℝ) 1 • (P.param '' P.domain) = F '' (Ioo (0:ℝ) 1 ×ˢ P.domain) := by
    ext y
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(r,x), ⟨hr,hx⟩,rfl⟩
    · rintro ⟨⟨r,x⟩, h, rfl⟩
      exact ⟨r,h.1, P.param x, ⟨x,h.2,rfl⟩,rfl⟩
  rw [hEq]
  let D : Set (ℝ × SurfaceModel) := Ioo (0:ℝ) 1 ×ˢ P.domain
  have hDo : IsOpen D := isOpen_Ioo.prod P.domain_open
  have h := dimH_image_le_of_locally_lipschitzOn (f := F) (s := D) fun x hx => by
    obtain ⟨K, W, hW, hLip⟩ := (hF.contDiffAt (hDo.mem_nhds hx)).exists_lipschitzOnWith
    exact ⟨K, W, nhdsWithin_le_nhds hW, hLip⟩
  have hd : dimH D ≤ 3 := by
    calc
      _ ≤ dimH (univ : Set (ℝ × SurfaceModel)) := dimH_mono (subset_univ _)
      _ = 3 := by simp [Real.dimH_univ_eq_finrank, Module.finrank_prod]
  have hd' : dimH (F '' D) < (4 : ℝ≥0∞) := h.trans_lt (hd.trans_lt (by norm_num))
  have he : volume (α := Ambient) = μHE[4] := by
    simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Ambient)).symm
  have hz : (μH[((4 : ℝ≥0) : ℝ)] : Measure Ambient) (F '' D) = 0 := by
    simpa using (hausdorffMeasure_of_dimH_lt (d := 4) (by simpa using hd'))
  change volume (F '' D) = 0
  rw [he, Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
  calc
    _ = _ • (0 : ℝ≥0∞) := congrArg (fun z : ℝ≥0∞ => _ • z) hz
    _ = _ := smul_zero _

private theorem sphere_surface_null {M : Set Ambient} (hM : IsClosedEmbeddedSurface M) :
    sphericalVolume (Subtype.val ⁻¹' M : Set Sphere) = 0 := by
  classical
  have hm : MeasurableSet (Subtype.val ⁻¹' M : Set Sphere) :=
    hM.1.isClosed.measurableSet.preimage measurable_subtype_coe
  rw [Measure.toSphere_apply' _ hm]
  have h_image : Subtype.val '' (Subtype.val ⁻¹' M : Set Sphere) = M := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hM.2.2.1 hx⟩, hx, rfl⟩
  rw [h_image]
  choose P hP using fun p : M => hM.2.2.2 p p.prop
  obtain ⟨T, hT⟩ := hM.1.elim_finite_subcover (fun p : M => (P p).neighborhood)
    (fun p => (P p).neighborhood_open)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hP ⟨x, hx⟩⟩)
  have hsub : (Ioo (0 : ℝ) 1 • M) ⊆
      ⋃ p : (↥(T : Set M)), Ioo (0 : ℝ) 1 • ((P p).param '' (P p).domain) := by
    rintro _ ⟨r, hr, x, hx, rfl⟩
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hT hx)
    obtain ⟨hpT, hp'⟩ := mem_iUnion.mp hp
    refine mem_iUnion.mpr ⟨⟨p, hpT⟩, r, hr, x, ?_, rfl⟩
    rw [(P p).image_eq]
    exact ⟨hx, hp'⟩
  have hz := (measure_iUnion_null_iff (μ := (volume : Measure Ambient))).mpr
    (fun p : ↥(T : Set M) => patch_cone_null (P p))
  rw [measure_mono_null hsub hz, mul_zero]

end


private abbrev PatchConeModel := WithLp 2 (SurfaceModel × ℝ)

private noncomputable def patchCone {M : Set Ambient} (P : SurfacePatch M) (x : PatchConeModel) :
    Ambient := (WithLp.ofLp x).2 • P.param (WithLp.ofLp x).1

private def patchConeDomain {M : Set Ambient} (P : SurfacePatch M) : Set PatchConeModel :=
    WithLp.ofLp ⁻¹' (P.domain ×ˢ Ioi (0 : ℝ))

private theorem patchConeDomain_open {M : Set Ambient} (P : SurfacePatch M) :
    IsOpen (patchConeDomain P) :=
  (P.domain_open.prod isOpen_Ioi).preimage (WithLp.prod_continuous_ofLp 2 SurfaceModel ℝ)

private theorem patchCone_smooth {M : Set Ambient} (P : SurfacePatch M) :
    ContDiffOn ℝ ∞ (patchCone P) (patchConeDomain P) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ SurfaceModel ℝ
  apply e.contDiff.snd.contDiffOn.fun_smul
  exact P.smooth.comp e.contDiff.fst.contDiffOn fun x hx => hx.1

private theorem patch_norm {M : Set Ambient} (hM : IsClosedEmbeddedSurface M)
    (P : SurfacePatch M) {u : SurfaceModel} (hu : u ∈ P.domain) : ‖P.param u‖ = 1 := by
  have hp : P.param u ∈ M ∩ P.neighborhood := P.image_eq ▸ mem_image_of_mem P.param hu
  simpa only [unitSphere, Metric.mem_sphere, dist_zero_right] using hM.2.2.1 hp.1

private theorem patch_tangent {M : Set Ambient} (hM : IsClosedEmbeddedSurface M)
    (P : SurfacePatch M) {u : SurfaceModel} (hu : u ∈ P.domain) (v : SurfaceModel) :
    ⟪P.param u, fderiv ℝ P.param u v⟫_ℝ = 0 := by
  have hd := (P.smooth.contDiffAt (P.domain_open.mem_nhds hu)).differentiableAt (by simp)
  have hconst : (fun w => ‖P.param w‖ ^ 2) =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
    filter_upwards [P.domain_open.mem_nhds hu] with w hw
    simp [patch_norm hM P hw]
  have hzero := (hd.hasFDerivAt.norm_sq.congr_of_eventuallyEq hconst.symm).fderiv
  simp only [fderiv_fun_const] at hzero
  have h := congrArg (fun L : SurfaceModel →L[ℝ] ℝ => L v) hzero
  simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul] at h
  change (0 : ℝ) = _ at h
  simp only [two_nsmul] at h
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem patchCone_deriv {M : Set Ambient} (P : SurfacePatch M)
    {x : PatchConeModel} (hx : x ∈ patchConeDomain P) (v : PatchConeModel) :
    fderiv ℝ (patchCone P) x v =
      (WithLp.ofLp x).2 • fderiv ℝ P.param (WithLp.ofLp x).1 (WithLp.ofLp v).1 +
        (WithLp.ofLp v).2 • P.param (WithLp.ofLp x).1 := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ SurfaceModel ℝ
  let G : SurfaceModel × ℝ → Ambient := fun z => z.2 • P.param z.1
  let y := e x
  have hu : y.1 ∈ P.domain := hx.1
  have hd : DifferentiableAt ℝ P.param y.1 :=
    (P.smooth.contDiffAt (P.domain_open.mem_nhds hu)).differentiableAt (by simp)
  have hp : HasFDerivAt (fun z : SurfaceModel × ℝ => P.param z.1)
      ((fderiv ℝ P.param y.1).comp (ContinuousLinearMap.fst ℝ SurfaceModel ℝ)) y :=
    hd.hasFDerivAt.comp y hasFDerivAt_fst
  have hG : HasFDerivAt G
      (y.2 • ((fderiv ℝ P.param y.1).comp (ContinuousLinearMap.fst ℝ SurfaceModel ℝ)) +
        (ContinuousLinearMap.snd ℝ SurfaceModel ℝ).smulRight (P.param y.1)) y :=
    hasFDerivAt_snd.smul hp
  have h := hG.comp x e.toContinuousLinearMap.hasFDerivAt
  change HasFDerivAt (patchCone P) _ x at h
  letI : ContinuousSMul ℝ PatchConeModel := ⟨by
    have hc : Continuous (fun z : ℝ × PatchConeModel => z.1 • e z.2) :=
      continuous_fst.smul (e.continuous.comp continuous_snd)
    convert e.symm.continuous.comp hc using 1
    funext z
    simp⟩
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rfl

set_option maxHeartbeats 800000 in
private theorem patchCone_regular {M : Set Ambient} (hM : IsClosedEmbeddedSurface M)
    (P : SurfacePatch M) {x : PatchConeModel} (hx : x ∈ patchConeDomain P) :
    Injective (fderiv ℝ (patchCone P) x) := by
  intro a b hab
  let v := a - b
  have hv : fderiv ℝ (patchCone P) x v = 0 := by
    change (fderiv ℝ (patchCone P) x) (a - b) = 0
    rw [map_sub, show fderiv ℝ (patchCone P) x a = fderiv ℝ (patchCone P) x b from hab, sub_self]
  suffices v = 0 by exact sub_eq_zero.mp this
  have h := congrArg (fun w : Ambient => ⟪P.param (WithLp.ofLp x).1, w⟫_ℝ)
    ((patchCone_deriv P hx v).symm.trans hv)
  simp only [inner_add_right, inner_smul_right, patch_tangent hM P hx.1, mul_zero, zero_add,
    real_inner_self_eq_norm_sq, patch_norm hM P hx.1, one_pow, mul_one, inner_zero_right] at h
  have hr : 0 < (WithLp.ofLp x).2 := hx.2
  rw [patchCone_deriv P hx, h, zero_smul, add_zero, smul_eq_zero] at hv
  have hv' := P.regular _ hx.1 ((hv.resolve_left hr.ne').trans (map_zero _).symm)
  apply WithLp.ofLp_injective 2
  exact Prod.ext hv' h

private theorem patchCone_injOn {M : Set Ambient} (hM : IsClosedEmbeddedSurface M)
    (P : SurfacePatch M) : InjOn (patchCone P) (patchConeDomain P) := by
  intro x hx y hy h
  have hxpos : 0 < (WithLp.ofLp x).2 := hx.2
  have hypos : 0 < (WithLp.ofLp y).2 := hy.2
  have hrad : (WithLp.ofLp x).2 = (WithLp.ofLp y).2 := by
    simpa only [patchCone, norm_smul, Real.norm_eq_abs, abs_of_pos hxpos, abs_of_pos hypos,
      patch_norm hM P hx.1, patch_norm hM P hy.1, mul_one] using congrArg norm h
  have hbase : P.param (WithLp.ofLp x).1 = P.param (WithLp.ofLp y).1 := by
    change (WithLp.ofLp x).2 • _ = (WithLp.ofLp y).2 • _ at h
    rw [← hrad] at h
    exact smul_right_injective Ambient hxpos.ne' h
  apply WithLp.ofLp_injective 2
  exact Prod.ext (congrArg Subtype.val (P.embedding.injective (a₁ := ⟨_, hx.1⟩)
    (a₂ := ⟨_, hy.1⟩) hbase)) hrad


private def positiveCone (U : Set Ambient) : Set Ambient := Ioi (0 : ℝ) • U

private theorem norm_smul_sphere {x : Ambient} (hx : x ∈ unitSphere)
    {r : ℝ} (hr : 0 < r) : ‖r • x‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using
    congrArg (fun a : ℝ => r * a) (show ‖x‖ = 1 by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hx)

private theorem normalize_smul_sphere {x : Ambient} (hx : x ∈ unitSphere)
    {r : ℝ} (hr : 0 < r) : ‖r • x‖⁻¹ • (r • x) = x := by
  rw [norm_smul_sphere hx hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem positiveCone_mem_iff {U : Set Ambient} (hU : U ⊆ unitSphere) (x : Ambient) :
    x ∈ positiveCone U ↔ x ≠ 0 ∧ ‖x‖⁻¹ • x ∈ U := by
  constructor
  · rintro ⟨r, hr, a, ha, rfl⟩
    refine ⟨?_, ?_⟩
    · exact norm_ne_zero_iff.mp ((norm_smul_sphere (hU ha) hr).trans_ne hr.ne')
    · rwa [normalize_smul_sphere (hU ha) hr]
  · rintro ⟨hx, ha⟩
    refine ⟨‖x‖, norm_pos_iff.mpr hx, _, ha, ?_⟩
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private theorem positiveCone_open {U : Set Ambient} (hU : U ⊆ unitSphere)
    (hu : IsOpen (liftSet U)) : IsOpen (positiveCone U) := by
  have him : Subtype.val '' liftSet U = U := by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun h => ⟨⟨x, hU h⟩, h, rfl⟩⟩
  rw [positiveCone, ← him]
  exact IsOpen.smul_sphere one_ne_zero isOpen_Ioi (by simp) hu

private theorem patchCone_embedding {M : Set Ambient} (hM : IsClosedEmbeddedSurface M)
    (P : SurfacePatch M) :
    Topology.IsEmbedding (fun x : patchConeDomain P => patchCone P x) := by
  let D := patchConeDomain P
  let W := (WithLp.prodContinuousLinearEquiv 2 ℝ SurfaceModel ℝ).toHomeomorph
  let f (u : P.domain) : Sphere :=
    ⟨P.param u, hM.2.2.1 (show P.param u ∈ M ∩ P.neighborhood from
      P.image_eq ▸ mem_image_of_mem P.param u.prop).1⟩
  have hf : Topology.IsEmbedding f :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp P.embedding
  let a : D → P.domain × Ioi (0 : ℝ) := fun x => (⟨(W x).1, x.prop.1⟩, ⟨(W x).2, x.prop.2⟩)
  have ha : Topology.IsEmbedding a := by
    apply (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal).of_comp_iff.mp
    exact W.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  let e := homeomorphUnitSphereProd (E := Ambient)
  have h := Topology.IsEmbedding.subtypeVal.comp
    (e.symm.isEmbedding.comp ((hf.prodMap Topology.IsEmbedding.id).comp ha))
  exact h

private theorem patchCone_normal {M : Set Ambient} {η : M → Ambient} (hη : IsUnitNormal η)
    (P : SurfacePatch M) {a : PatchConeModel} (ha : a ∈ patchConeDomain P)
    {p : M} (hp : P.param a.fst = p) (v : PatchConeModel) :
    ⟪η p, fderiv ℝ (patchCone P) a v⟫_ℝ = 0 := by
  change P.param (WithLp.ofLp a).1 = (p : Ambient) at hp
  rw [patchCone_deriv P ha, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, hη.2.2 P _ ha.1 p hp, hp, (hη.2.1 p).2]
  ring

private theorem smooth_extension_near {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {u : E} (hg : ContDiffAt ℝ 2 g u) :
    ∃ G : E → ℝ, ContDiff ℝ 2 G ∧ G =ᶠ[𝓝 u] g := by
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨s, hst, hs, hu⟩ := mem_nhds_iff.mp ht
  have hg' := hgt.mono hst
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.mp hs u hu
  let b : ContDiffBump u := ⟨ε/4, ε/2, by linarith, by linarith⟩
  have hbs : tsupport b ⊆ s := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hεs
  refine ⟨fun v => b v * g v, contDiff_iff_contDiffAt.mpr fun v => ?_, ?_⟩
  · by_cases hv : v ∈ s
    · exact b.contDiff.contDiffAt.mul (hg'.contDiffAt (hs.mem_nhds hv))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds (show v ∉ tsupport b from
        fun hv' => hv (hbs hv'))] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  · filter_upwards [Metric.ball_mem_nhds u b.rIn_pos] with v hv
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hv), one_mul]

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem cone_graph_local {M : Set Ambient} {η : M → Ambient}
    (hM : IsClosedEmbeddedSurface M) (hη : IsUnitNormal η) (p : M) {r : ℝ} (hr : 0 < r) :
    let n := η p
    let e := normalSumIso n (hη.2.1 p).1
    let y := r • (p : Ambient)
    ∃ G : NormalPerp n → ℝ, ContDiff ℝ 2 G ∧
      fderiv ℝ G (e.symm y).fst = 0 ∧
      (∀ᶠ z in 𝓝 y, z ∈ positiveCone M ↔ (e.symm z).snd = G (e.symm z).fst) ∧
      (∀ᶠ u in 𝓝 (e.symm y).fst, ∃ (P : SurfacePatch M) (a : PatchConeModel)
        (ha : a ∈ patchConeDomain P),
        e (WithLp.toLp 2 (u, G u)) = patchCone P a ∧
        ∀ v, ∃ w, e (WithLp.toLp 2 (v, fderiv ℝ G u v)) = fderiv ℝ (patchCone P) a w) := by
  dsimp only
  letI : ContinuousSMul ℝ PatchConeModel := ⟨by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ SurfaceModel ℝ
    have hc : Continuous (fun z : ℝ × PatchConeModel => z.1 • e z.2) :=
      continuous_fst.smul (e.continuous.comp continuous_snd)
    convert e.symm.continuous.comp hc using 1
    funext z
    simp⟩
  let n := η p
  let e := normalSumIso n (hη.2.1 p).1
  let y := r • (p : Ambient)
  obtain ⟨P, hP⟩ := hM.2.2.2 p p.prop
  obtain ⟨u₀, hu₀, hpu⟩ := P.image_eq.symm ▸ (show (p : Ambient) ∈ M ∩ P.neighborhood from ⟨p.prop, hP⟩)
  let a : PatchConeModel := WithLp.toLp 2 (u₀, r)
  have ha : a ∈ patchConeDomain P := ⟨hu₀, hr⟩
  have hay : patchCone P a = y := by change r • P.param u₀ = _; rw [hpu]
  let C := e.symm.toContinuousLinearEquiv
  let L₁ := (ContinuousLinearMap.fst ℝ (NormalPerp n) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (NormalPerp n) ℝ).toContinuousLinearMap
  let L₂ := (ContinuousLinearMap.snd ℝ (NormalPerp n) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (NormalPerp n) ℝ).toContinuousLinearMap
  let H : PatchConeModel → NormalPerp n := L₁ ∘ C ∘ patchCone P
  let J : PatchConeModel → ℝ := L₂ ∘ C ∘ patchCone P
  let A := fderiv ℝ (patchCone P) a
  let B := L₁.comp (C.toContinuousLinearMap.comp A)
  have hPdiff : ContDiffAt ℝ 2 (patchCone P) a :=
    (patchCone_smooth P).contDiffAt ((patchConeDomain_open P).mem_nhds ha) |>.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hA : HasFDerivAt (patchCone P) A a := (hPdiff.differentiableAt (by norm_num)).hasFDerivAt
  have hH : HasFDerivAt H B a := L₁.hasFDerivAt.comp a (C.toContinuousLinearMap.hasFDerivAt.comp a hA)
  have hJ : HasFDerivAt J (L₂.comp (C.toContinuousLinearMap.comp A)) a :=
    L₂.hasFDerivAt.comp a (C.toContinuousLinearMap.hasFDerivAt.comp a hA)
  have hJzero : L₂.comp (C.toContinuousLinearMap.comp A) = 0 := by
    ext v
    change (e.symm (A v)).snd = 0
    rw [normalSumIso_snd]
    exact patchCone_normal hη P ha hpu v
  have hBi : Injective B := by
    intro v w h
    apply patchCone_regular hM P ha
    apply e.symm.injective
    apply WithLp.ofLp_injective 2
    exact Prod.ext h (by
      have hh (x : PatchConeModel) : (e.symm (A x)).snd = 0 :=
        DFunLike.congr_fun hJzero x
      rw [show (WithLp.ofLp (e.symm (A v))).2 = (e.symm (A v)).snd from rfl,
        show (WithLp.ofLp (e.symm (A w))).2 = (e.symm (A w)).snd from rfl, hh, hh])
  have hdim : finrank ℝ PatchConeModel = finrank ℝ (NormalPerp n) := by
    rw [normalPerp_dim (hη.2.1 p).1, (WithLp.linearEquiv 2 ℝ (SurfaceModel × ℝ)).finrank_eq]
    simp [Module.finrank_prod]
  let B' := (LinearEquiv.ofInjectiveOfFinrankEq B.toLinearMap hBi hdim).toContinuousLinearEquiv
  have hB' : B'.toContinuousLinearMap = B := by
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun (LinearEquiv.coe_ofInjectiveOfFinrankEq B.toLinearMap hBi hdim) v
  have hH' : HasFDerivAt H B'.toContinuousLinearMap a := hB' ▸ hH
  have hHs : ContDiffAt ℝ 2 H a := L₁.contDiff.contDiffAt.comp a
    (C.contDiff.contDiffAt.comp a hPdiff)
  let k := hHs.localInverse hH' (by norm_num)
  have hk : ContDiffAt ℝ 2 k (H a) := hHs.to_localInverse hH' (by norm_num)
  have hka : k (H a) = a := hHs.localInverse_apply_image hH' (by norm_num)
  have hhx : H a = (e.symm y).fst := by change (e.symm (patchCone P a)).fst = _; rw [hay]
  have hJk : ContDiffAt ℝ 2 (J ∘ k) (H a) := by
    apply (L₂.contDiff.contDiffAt.comp (k (H a)) (C.contDiff.contDiffAt.comp _ _)).comp _ hk
    rwa [hka]
  obtain ⟨G, hG, hGe⟩ := smooth_extension_near hJk
  have hGd : fderiv ℝ G (H a) = 0 := by
    rw [hGe.fderiv_eq]
    have hh := hJ
    rw [hJzero, ← hka] at hh
    rw [(hh.comp (H a) (hk.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    simp
  refine ⟨G, hG, hhx ▸ hGd, ?_, ?_⟩
  · have hleft : ∀ᶠ x in 𝓝 a, k (H x) = x :=
      (hHs.hasStrictFDerivAt' hH' (by norm_num)).eventually_left_inverse
    have hv : {x : patchConeDomain P | k (H x) = x.val} ∈ 𝓝 ⟨a, ha⟩ := by
      have hsub : Tendsto (Subtype.val : patchConeDomain P → PatchConeModel) (𝓝 ⟨a,ha⟩) (𝓝 a) :=
        continuous_subtype_val.continuousAt
      exact hsub.eventually hleft
    rw [(patchCone_embedding hM P).isInducing.nhds_eq_comap] at hv
    obtain ⟨V, hVa, hV⟩ := Filter.mem_comap.mp hv
    have hright : ∀ᶠ u in 𝓝 (H a), H (k u) = u :=
      (hHs.hasStrictFDerivAt' hH' (by norm_num)).eventually_right_inverse
    have hDom : ∀ᶠ u in 𝓝 (H a), k u ∈ patchConeDomain P := by
      have hx : patchConeDomain P ∈ 𝓝 (k (H a)) := by
        rw [hka]
        exact (patchConeDomain_open P).mem_nhds ha
      exact hk.continuousAt.eventually hx
    have hNy : ContinuousAt (fun z : Ambient => ‖z‖⁻¹ • z) y :=
      (continuous_norm.continuousAt.inv₀ ((norm_smul_sphere (hM.2.2.1 p.prop) hr).trans_ne hr.ne')).smul continuousAt_id
    have hnear : ∀ᶠ z in 𝓝 y, ‖z‖⁻¹ • z ∈ P.neighborhood := by
      have hh : P.neighborhood ∈ 𝓝 (‖y‖⁻¹ • y) := by
        change P.neighborhood ∈ 𝓝 (‖r • (p : Ambient)‖⁻¹ • (r • (p : Ambient)))
        rw [normalize_smul_sphere (hM.2.2.1 p.prop) hr]
        exact P.neighborhood_open.mem_nhds hP
      exact hNy.eventually hh
    have hproj : Tendsto (fun z : Ambient => (e.symm z).fst) (𝓝 y) (𝓝 (H a)) :=
      hhx.symm ▸ (L₁.continuous.comp C.continuous).continuousAt
    filter_upwards [show V ∈ 𝓝 y from hay ▸ hVa, hnear, hproj.eventually hright,
      hproj.eventually hDom, hproj.eventually hGe] with z hz hzN hzR hzD hzG
    constructor
    · intro hzM
      obtain ⟨hz₀, hzM'⟩ := (positiveCone_mem_iff hM.2.2.1 z).mp hzM
      obtain ⟨v, hv, hvz⟩ := P.image_eq.symm ▸
        (show ‖z‖⁻¹ • z ∈ M ∩ P.neighborhood from ⟨hzM', hzN⟩)
      let x : PatchConeModel := WithLp.toLp 2 (v, ‖z‖)
      have hx : x ∈ patchConeDomain P := ⟨hv, norm_pos_iff.mpr hz₀⟩
      have hxz : patchCone P x = z := by
        change ‖z‖ • P.param v = z
        rw [hvz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz₀), one_smul]
      have heq : k (H x) = x := hV (a := ⟨x, hx⟩) (show patchCone P x ∈ V by rwa [hxz])
      change (e.symm z).snd = G (e.symm z).fst
      rw [hzG, ← hxz]
      change J x = J (k (H x))
      rw [heq]
    · intro hzE
      let x := k (e.symm z).fst
      have hxz : patchCone P x = z := by
        apply e.symm.injective
        apply WithLp.ofLp_injective 2
        exact Prod.ext hzR ((hzE.trans hzG).symm)
      rw [← hxz]
      exact ⟨x.snd, hzD.2, P.param x.fst,
        (show P.param x.fst ∈ M ∩ P.neighborhood from
          P.image_eq ▸ mem_image_of_mem P.param hzD.1).1, rfl⟩
  · rw [← hhx]
    have hright : ∀ᶠ u in 𝓝 (H a), H (k u) = u :=
      (hHs.hasStrictFDerivAt' hH' (by norm_num)).eventually_right_inverse
    have hDom : ∀ᶠ u in 𝓝 (H a), k u ∈ patchConeDomain P := by
      have hx : patchConeDomain P ∈ 𝓝 (k (H a)) := by
        rw [hka]
        exact (patchConeDomain_open P).mem_nhds ha
      exact hk.continuousAt.eventually hx
    have hk' : ∀ᶠ u in 𝓝 (H a), DifferentiableAt ℝ k u := by
      obtain ⟨U, hU, hUc⟩ := hk.contDiffOn le_rfl (by simp)
      obtain ⟨V, hVU, hVo, hVa⟩ := mem_nhds_iff.mp hU
      exact Filter.mem_of_superset (hVo.mem_nhds hVa) fun u hu =>
        ((hUc.mono hVU).contDiffAt (hVo.mem_nhds hu)).differentiableAt (by norm_num)
    have heq : (fun u => e (WithLp.toLp 2 (u, G u))) =ᶠ[𝓝 (H a)] patchCone P ∘ k := by
      filter_upwards [hright, hGe] with u hu hg
      apply e.symm.injective
      apply WithLp.ofLp_injective 2
      simp only [LinearIsometryEquiv.symm_apply_apply, WithLp.ofLp_toLp, comp_apply]
      exact Prod.ext hu.symm hg
    filter_upwards [heq.eventuallyEq_nhds, hDom, hk'] with u hu hdu hku
    refine ⟨P, k u, hdu, hu.self_of_nhds, fun v => ⟨fderiv ℝ k u v, ?_⟩⟩
    have hgderiv := ((e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp u
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (NormalPerp n) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp u
        ((hasFDerivAt_id u).prodMk (hG.differentiable (by norm_num) u).hasFDerivAt))).congr_of_eventuallyEq hu.symm).fderiv
    have hpderiv := (((patchCone_smooth P).contDiffAt ((patchConeDomain_open P).mem_nhds hdu)).differentiableAt
      (by simp)).hasFDerivAt.comp u hku.hasFDerivAt
    have hh := DFunLike.congr_fun (hgderiv.symm.trans hpderiv.fderiv) v
    exact hh


private theorem normalized_mem_sphere {z : Ambient} (hz : z ≠ 0) : ‖z‖⁻¹ • z ∈ unitSphere := by
  rw [unitSphere, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private noncomputable def coneNormal {M : Set Ambient} {η : M → Ambient}
    {z : Ambient} (hz : z ∈ positiveCone M) (hM : IsClosedEmbeddedSurface M) : Ambient :=
  η ⟨‖z‖⁻¹ • z, ((positiveCone_mem_iff hM.2.2.1 z).mp hz).2⟩

private theorem coneNormal_pos_near {M : Set Ambient} {η : M → Ambient}
    (hM : IsClosedEmbeddedSurface M) (hη : IsUnitNormal η) (p : M) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 (r • (p : Ambient)), ∀ hz : z ∈ positiveCone M,
      0 < ⟪η p, coneNormal (η := η) hz hM⟫_ℝ := by
  let y := r • (p : Ambient)
  let U : Set M := {v | 0 < ⟪η p, η v⟫_ℝ}
  have hU : IsOpen U := isOpen_lt continuous_const ((innerSL ℝ (η p)).continuous.comp hη.1)
  have hp : p ∈ U := by
    change 0 < ⟪η p, η p⟫_ℝ
    rw [real_inner_self_eq_norm_sq, (hη.2.1 p).1]
    norm_num
  obtain ⟨V, hVo, hV⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hU
  have hpV : (p : Ambient) ∈ V :=
    show p ∈ (Subtype.val : M → Ambient) ⁻¹' V by rwa [hV]
  have hNy : ContinuousAt (fun z : Ambient => ‖z‖⁻¹ • z) y :=
    (continuous_norm.continuousAt.inv₀ ((norm_smul_sphere (hM.2.2.1 p.prop) hr).trans_ne hr.ne')).smul continuousAt_id
  rw [← normalize_smul_sphere (hM.2.2.1 p.prop) hr] at hpV
  filter_upwards [hNy.eventually (hVo.mem_nhds hpV)] with z hz hzM
  exact (show (⟨‖z‖⁻¹ • z, ((positiveCone_mem_iff hM.2.2.1 z).mp hzM).2⟩ : M) ∈ U by
    rw [← hV]; exact hz)

private theorem positiveCone_partition {M Ω : Set Ambient} {η : M → Ambient}
    (hM : IsClosedEmbeddedSurface M) (hΩ : IsOutwardComponent η Ω) :
    let D := positiveCone Ω
    let Q := positiveCone (unitSphere \ (M ∪ Ω))
    IsOpen D ∧ IsOpen Q ∧ Disjoint D Q ∧ Disjoint D (positiveCone M) ∧
      ({0}ᶜ \ positiveCone M : Set Ambient) ⊆ D ∪ Q := by
  let D := positiveCone Ω
  let Q := positiveCone (unitSphere \ (M ∪ Ω))
  obtain ⟨x, hx, he⟩ := hΩ.1
  have hΩsub : Ω ⊆ unitSphere \ M := he ▸ fun _ hy => connectedComponentIn_subset _ _ hy
  have hΩs : Ω ⊆ unitSphere := fun _ hy => (hΩsub hy).1
  have hQs : unitSphere \ (M ∪ Ω) ⊆ unitSphere := sdiff_subset
  refine ⟨positiveCone_open hΩs (isOpen_region hM hΩ), positiveCone_open hQs ?_, ?_, ?_, ?_⟩
  · have heq : liftSet (unitSphere \ (M ∪ Ω)) = liftSet (M ∪ Ω)ᶜ := by
      ext p
      exact ⟨fun h => h.2, fun h => ⟨p.prop, h⟩⟩
    rw [heq]
    exact exterior_open hM hΩ
  · rw [Set.disjoint_left]
    intro z hz hz'
    exact ((positiveCone_mem_iff hQs z).mp hz').2.2
      (Or.inr ((positiveCone_mem_iff hΩs z).mp hz).2)
  · rw [Set.disjoint_left]
    intro z hz hz'
    exact (hΩsub ((positiveCone_mem_iff hΩs z).mp hz).2).2
      ((positiveCone_mem_iff hM.2.2.1 z).mp hz').2
  · rintro z ⟨hz, hzM⟩
    change z ≠ 0 at hz
    by_cases h : ‖z‖⁻¹ • z ∈ Ω
    · exact Or.inl ((positiveCone_mem_iff hΩs z).mpr ⟨hz, h⟩)
    · exact Or.inr ((positiveCone_mem_iff hQs z).mpr
        ⟨hz, normalized_mem_sphere hz, fun h' =>
          h'.elim (fun hm => hzM ((positiveCone_mem_iff hM.2.2.1 z).mpr ⟨hz, hm⟩)) h⟩)

private noncomputable def graphCoordinates {n : Ambient} (hn : ‖n‖ = 1)
    (G : NormalPerp n → ℝ) (hG : Continuous G) : Ambient ≃ₜ NormalPerp n × ℝ := by
  let e := (normalSumIso n hn).symm.toHomeomorph.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (NormalPerp n) ℝ).toHomeomorph
  exact e.trans (graphShear G hG).symm

private theorem graphCoordinates_apply {n : Ambient} (hn : ‖n‖ = 1)
    (G : NormalPerp n → ℝ) (hG : Continuous G) (z : Ambient) :
    graphCoordinates hn G hG z =
      (((normalSumIso n hn).symm z).fst,
        ((normalSumIso n hn).symm z).snd - G ((normalSumIso n hn).symm z).fst) := rfl

set_option maxHeartbeats 1500000 in
private theorem cone_boundary_graph {M Ω : Set Ambient} {η : M → Ambient}
    (hM : IsClosedEmbeddedSurface M) (hη : IsUnitNormal η)
    (hΩ : IsOutwardComponent η Ω) (p : M) {r : ℝ} (hr : 0 < r) :
    let n := η p
    let e := normalSumIso n (hη.2.1 p).1
    let y := r • (p : Ambient)
    ∃ (W : Set Ambient) (G : NormalPerp n → ℝ), IsOpen W ∧ y ∈ W ∧ ContDiff ℝ 2 G ∧
      (∀ z ∈ W, z ∈ positiveCone M ↔ (e.symm z).snd = G (e.symm z).fst) ∧
      (∀ z ∈ W, z ∈ positiveCone Ω ↔ (e.symm z).snd < G (e.symm z).fst) ∧
      ∀ (z : Ambient) (hz : z ∈ W) (hm : z ∈ positiveCone M),
        let N := e.symm (coneNormal (η := η) hm hM)
        0 < N.snd ∧ ∀ v, ⟪N, graphLinear (fderiv ℝ G (e.symm z).fst) v⟫_ℝ = 0 := by
  dsimp only
  let n := η p
  let e := normalSumIso n (hη.2.1 p).1
  let y := r • (p : Ambient)
  obtain ⟨G, hG, hGd, hb, ht⟩ := cone_graph_local hM hη p hr
  let k := graphCoordinates (hη.2.1 p).1 G hG.continuous
  let u := (e.symm y).fst
  have hyM : y ∈ positiveCone M := ⟨r, hr, p, p.prop, rfl⟩
  have hyE : (e.symm y).snd = G u := (hb.self_of_nhds).mp hyM
  have hky : k y = (u, 0) := by rw [graphCoordinates_apply, hyE, sub_self]
  have hy₀ : y ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_smul_sphere (hM.2.2.1 p.prop) hr).trans_ne hr.ne')
  let A : Set Ambient := {z | z ≠ 0 ∧
    (z ∈ positiveCone M ↔ (e.symm z).snd = G (e.symm z).fst) ∧
    (∀ hz : z ∈ positiveCone M, 0 < ⟪η p, coneNormal (η := η) hz hM⟫_ℝ) ∧
    (∃ (P : SurfacePatch M) (a : PatchConeModel) (ha : a ∈ patchConeDomain P),
      e (WithLp.toLp 2 ((e.symm z).fst, G (e.symm z).fst)) = patchCone P a ∧
      ∀ v, ∃ w, e (WithLp.toLp 2 (v, fderiv ℝ G (e.symm z).fst v)) = fderiv ℝ (patchCone P) a w)}
  have ha : A ∈ 𝓝 y := by
    have hpr : Tendsto (fun z : Ambient => (e.symm z).fst) (𝓝 y) (𝓝 u) :=
      ((continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (NormalPerp n) ℝ).continuous).comp e.symm.continuous).continuousAt
    filter_upwards [isOpen_compl_singleton.mem_nhds (show y ∈ ({0}ᶜ : Set Ambient) from hy₀),
      hb, coneNormal_pos_near hM hη p hr, hpr.eventually ht] with z hz hzb hn hzt
    exact ⟨hz, hzb, hn, hzt⟩
  have hA : k.symm ⁻¹' A ∈ 𝓝 (u, (0 : ℝ)) := by
    rw [← hky]
    exact k.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using ha)
  rw [nhds_prod_eq] at hA
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp hA
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
  let B := Metric.ball u δ
  let I := Ioo (-ε) ε
  have hI : I ⊆ Metric.ball (0 : ℝ) ε := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ht
  let W := k ⁻¹' (B ×ˢ I)
  have hW : IsOpen W := (Metric.isOpen_ball.prod isOpen_Ioo).preimage k.continuous
  have hyW : y ∈ W := by
    change k y ∈ B ×ˢ I
    rw [hky]
    exact ⟨Metric.mem_ball_self hδ, neg_lt_zero.mpr hε, hε⟩
  have hWA : W ⊆ A := by
    intro z hz
    have h := hUV ⟨hδU hz.1, hεV (hI hz.2)⟩
    simpa only [mem_preimage, k.symm_apply_apply] using h
  have hMgraph z (hz : z ∈ W) := (hWA hz).2.1
  obtain ⟨hD, hQ, hDQ, hDM, hpart⟩ := positiveCone_partition hM hΩ
  have hsides (z : Ambient) : (k z).2 = (e.symm z).snd - G (e.symm z).fst := rfl
  let Wminus := k.symm '' (B ×ˢ Ioo (-ε) 0)
  let Wplus := k.symm '' (B ×ˢ Ioo 0 ε)
  have Wmem {J : Set ℝ} {z : Ambient} : z ∈ k.symm '' (B ×ˢ J) ↔ k z ∈ B ×ˢ J := by
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hz; exact ⟨k z, hz, k.symm_apply_apply z⟩
  have hWminus (z : Ambient) : z ∈ Wminus ↔ z ∈ W ∧ (k z).2 < 0 := by
    change z ∈ k.symm '' (B ×ˢ Ioo (-ε) 0) ↔ _
    rw [Wmem]
    change (k z).1 ∈ B ∧ -ε < (k z).2 ∧ (k z).2 < 0 ↔ _
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨⟨h₁, h₂, h₃.trans hε⟩, h₃⟩
    · rintro ⟨⟨h₁, h₂, _⟩, h₃⟩
      exact ⟨h₁, h₂, h₃⟩
  have hWplus (z : Ambient) : z ∈ Wplus ↔ z ∈ W ∧ 0 < (k z).2 := by
    change z ∈ k.symm '' (B ×ˢ Ioo 0 ε) ↔ _
    rw [Wmem]
    change (k z).1 ∈ B ∧ 0 < (k z).2 ∧ (k z).2 < ε ↔ _
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨⟨h₁, (neg_lt_zero.mpr hε).trans h₂, h₃⟩, h₂⟩
    · rintro ⟨⟨h₁, _, h₃⟩, h₂⟩
      exact ⟨h₁, h₂, h₃⟩
  have huC : IsPreconnected B := (convex_ball u δ).isPreconnected
  have hWminusC : IsPreconnected Wminus :=
    (huC.prod isPreconnected_Ioo).image k.symm k.symm.continuous.continuousOn
  have hWplusC : IsPreconnected Wplus :=
    (huC.prod isPreconnected_Ioo).image k.symm k.symm.continuous.continuousOn
  have hcover (s : Set Ambient) (hs : ∀ z ∈ s, z ∈ W ∧ (k z).2 ≠ 0) :
      s ⊆ positiveCone Ω ∪ positiveCone (unitSphere \ (M ∪ Ω)) := by
    intro z hz
    obtain ⟨hzW, hzne⟩ := hs z hz
    exact hpart ⟨(hWA hzW).1, fun hzM => hzne (sub_eq_zero.mpr ((hMgraph z hzW).mp hzM))⟩
  obtain ⟨d, hd, harc⟩ := hΩ.2 p
  have harcs (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ∃ z, z ∈ W ∧ (if s = 1 then 0 < (k z).2 else (k z).2 < 0) ∧
        (if s = 1 then z ∈ positiveCone (unitSphere \ (M ∪ Ω)) else z ∈ positiveCone Ω) := by
    let arc := fun t : ℝ => r • (Real.cos t • (p : Ambient) + (s * Real.sin t) • n)
    have hzero : arc 0 = y := by simp [arc, y]
    have hder : HasDerivAt arc ((r * s) • n) 0 := by
      have h := (((Real.hasDerivAt_cos 0).smul_const (p : Ambient)).add
        (((Real.hasDerivAt_sin 0).const_mul s).smul_const n)).const_smul r
      change HasDerivAt arc _ 0 at h
      simpa only [Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, mul_one, zero_add,
        smul_smul] using h
    let L₁ := (ContinuousLinearMap.fst ℝ (NormalPerp n) ℝ).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (NormalPerp n) ℝ).toContinuousLinearMap.comp
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    let L₂ := innerSL ℝ n
    have ha₁ := L₁.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hder
    have ha₂ := L₂.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hder
    have hg : HasFDerivAt G (0 : NormalPerp n →L[ℝ] ℝ) (L₁ (arc 0)) := by
      rw [hzero]
      exact hGd ▸ (hG.differentiable (by norm_num) _).hasFDerivAt
    have h₃ := hg.comp_hasDerivAt (0 : ℝ) ha₁
    have hka : HasDerivAt (fun t => (k (arc t)).2) (r*s) 0 := by
      have h := ha₂.sub h₃
      have heq : (fun t => L₂ (arc t) - G (L₁ (arc t))) = fun t => (k (arc t)).2 := by
        funext t
        rw [hsides, normalSumIso_snd]
        rfl
      change HasDerivAt (fun t => L₂ (arc t) - G (L₁ (arc t))) _ 0 at h
      rw [heq] at h
      simpa [L₂, real_inner_smul_right, real_inner_self_eq_norm_sq, (hη.2.1 p).1, n] using h
    have hka₀ : (k (arc 0)).2 = 0 := by rw [hzero, hky]
    have hevent : ∀ᶠ t in 𝓝 (0 : ℝ), arc t ∈ W :=
      hder.continuousAt.eventually ((show W ∈ 𝓝 (arc 0) by rw [hzero]; exact hW.mem_nhds hyW))
    have hevent' : ∀ᶠ t in 𝓝 (0 : ℝ), (if s = 1 then
        SignType.sign ((k (arc t)).2) = SignType.sign (t - 0)
      else SignType.sign (-((k (arc t)).2)) = SignType.sign (t - 0)) := by
      rcases hs with rfl | rfl
      · simpa using eventually_nhdsWithin_sign_eq_of_deriv_pos
          (show 0 < deriv (fun t => (k (arc t)).2) 0 by rw [hka.deriv, mul_one]; exact hr) hka₀
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, if_false]
        have hdneg : HasDerivAt (fun t => -((k (arc t)).2)) (-(r * -1)) 0 := hka.neg
        exact eventually_nhdsWithin_sign_eq_of_deriv_pos
          (show 0 < deriv (fun t => -((k (arc t)).2)) 0 by rw [hdneg.deriv]; linarith)
          (by simp [hka₀])
    obtain ⟨t, ht, htW, htS⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) d from
      Ioo_mem_nhdsGT hd).and ((hevent.and hevent').filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨arc t, htW, ?_, ?_⟩
    · rcases hs with rfl | rfl
      · simpa [sign_pos ht.1, sign_eq_one_iff] using htS
      · simpa [show (-1 : ℝ) ≠ 1 by norm_num, sign_pos ht.1, sign_eq_one_iff] using htS
    · rcases hs with rfl | rfl
      · exact if_pos rfl ▸ ⟨r, hr, _, by simpa [arc, n] using (harc t ht).2, rfl⟩
      · rw [if_neg (show (-1 : ℝ) ≠ 1 by norm_num)]
        exact ⟨r, hr, _, by simpa [arc, n, sub_eq_add_neg] using (harc t ht).1, rfl⟩
  obtain ⟨zp, hzpw, hzp, hzpQ⟩ := harcs 1 (Or.inl rfl)
  obtain ⟨zm, hzmw, hzm, hzmD⟩ := harcs (-1) (Or.inr rfl)
  simp only [if_pos rfl, if_neg (show (-1 : ℝ) ≠ 1 by norm_num)] at hzp hzpQ hzm hzmD
  have hpQ := hWplusC.subset_right_of_subset_union hD hQ hDQ
    (hcover Wplus fun z hz => ⟨((hWplus z).mp hz).1, ((hWplus z).mp hz).2.ne'⟩)
    ⟨zp, (hWplus zp).mpr ⟨hzpw, hzp⟩, hzpQ⟩
  have hmD := hWminusC.subset_left_of_subset_union hD hQ hDQ
    (hcover Wminus fun z hz => ⟨((hWminus z).mp hz).1, ((hWminus z).mp hz).2.ne⟩)
    ⟨zm, (hWminus zm).mpr ⟨hzmw, hzm⟩, hzmD⟩
  refine ⟨W, G, hW, hyW, hG, hMgraph, ?_, ?_⟩
  · intro z hz
    constructor
    · intro hzD
      rcases lt_trichotomy (k z).2 0 with h | h | h
      · exact sub_neg.mp h
      · exact False.elim ((Set.disjoint_left.mp hDM) hzD ((hMgraph z hz).mpr (sub_eq_zero.mp h)))
      · exact False.elim ((Set.disjoint_left.mp hDQ) hzD (hpQ ((hWplus z).mpr ⟨hz, h⟩)))
    · intro h
      exact hmD ((hWminus z).mpr ⟨hz, sub_neg.mpr h⟩)
  · intro z hz hm
    refine ⟨by rw [normalSumIso_snd]; exact (hWA hz).2.2.1 hm, ?_⟩
    intro v
    obtain ⟨P, a, ha, hza, hP⟩ := (hWA hz).2.2.2
    obtain ⟨w, hw⟩ := hP v
    have hza' : z = patchCone P a := by
      rw [← (hMgraph z hz).mp hm] at hza
      rw [show WithLp.toLp 2 ((e.symm z).fst, (e.symm z).snd) = e.symm z from
        WithLp.toLp_ofLp _ _, e.apply_symm_apply] at hza
      exact hza
    have hpaz : P.param a.fst = ‖z‖⁻¹ • z := by
      rw [hza']
      exact (normalize_smul_sphere (hM.2.2.1 (show P.param a.fst ∈ M ∩ P.neighborhood from
        P.image_eq ▸ mem_image_of_mem P.param ha.1).1) ha.2).symm
    rw [← e.inner_map_map]
    change ⟪e (e.symm _), e (WithLp.toLp 2 (v, fderiv ℝ G (e.symm z).fst v))⟫_ℝ = 0
    rw [e.apply_symm_apply, hw]
    exact patchCone_normal hη P ha hpaz w

private theorem patchCone_normDet {M : Set Ambient} (hM : IsClosedEmbeddedSurface M)
    (P : SurfacePatch M) {x : PatchConeModel} (hx : x ∈ patchConeDomain P) :
    (fderiv ℝ (patchCone P) x).toLinearMap.normDet =
      (WithLp.ofLp x).2 ^ 2 * (fderiv ℝ P.param (WithLp.ofLp x).1).toLinearMap.normDet := by
  classical
  let B := (fderiv ℝ P.param (WithLp.ofLp x).1).toLinearMap
  let L := (fderiv ℝ (patchCone P) x).toLinearMap
  let p := P.param (WithLp.ofLp x).1
  let r := (WithLp.ofLp x).2
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let b₁ : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  have ht (v : SurfaceModel) : ⟪P.param (WithLp.fst x), fderiv ℝ P.param (WithLp.fst x) v⟫_ℝ = 0 :=
    patch_tangent hM P hx.1 v
  have hpt : ‖P.param (WithLp.fst x)‖ = 1 := patch_norm hM P hx.1
  have hGram : Matrix.gram ℝ (fun i => L (b.prod b₁ i)) =
      Matrix.fromBlocks (r ^ 2 • Matrix.gram ℝ (fun i => B (b i))) 0 0 1 := by
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.gram_apply, b₁, L, B, p, r, patchCone_deriv P hx, real_inner_comm,
        ht, real_inner_self_eq_norm_sq, hpt,
        inner_smul_left, inner_smul_right, pow_two]
    <;> ring
  change L.normDet = r ^ 2 * B.normDet
  apply (sq_eq_sq₀ L.normDet_nonneg (mul_nonneg (sq_nonneg _) B.normDet_nonneg)).mp
  rw [show L.normDet ^ 2 = (Matrix.gram ℝ (fun i => L (b.prod b₁ i))).det from
    L.normDet_sq_eq_det_gram (b.prod b₁), hGram, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one, Matrix.det_smul, ← show B.normDet ^ 2 =
      (Matrix.gram ℝ (fun i => B (b i))).det from B.normDet_sq_eq_det_gram b]
  simp only [Fintype.card_fin]
  ring

private theorem angleCoord_smul (q y : Ambient) {r : ℝ} (hr : 0 < r) :
    angleCoord q (r • y) = angleCoord q y := by
  rw [angleCoord, angleCoord, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    mul_inv_rev]
  field_simp [hr.ne']
  <;> ring

private theorem fluxField_smul (q y : Ambient) {r : ℝ} (hr : 0 < r) :
    fluxField q (r • y) = r • fluxField q y := by
  simp only [fluxField, angleCoord_smul q y hr, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    smul_sub, smul_smul]
  congr 2 <;> ring

private theorem fluxField_tangent (q y : Ambient) : ⟪y, fluxField q y⟫_ℝ = 0 := by
  by_cases hy : y = 0
  · simp [hy]
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  simp only [fluxField, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
  have h : ⟪q, y⟫_ℝ * ‖y‖⁻¹ * ‖y‖ ^ 2 - ‖y‖ * ⟪q, y⟫_ℝ = 0 := by
    field_simp
    <;> ring
  change (1 - angleCoord q y)⁻¹ * _ = 0
  rw [show angleCoord q y * ‖y‖ ^ 2 - ‖y‖ * ⟪y, q⟫_ℝ = 0 from by simpa only [angleCoord, real_inner_comm y q] using h, mul_zero]

private theorem angleCoord_unit_ne_one {q y : Ambient} (hq : ‖q‖ = 1)
    (hy : ‖y‖ = 1) (hne : y ≠ q) : angleCoord q y ≠ 1 := by
  intro ha
  have hu : ⟪q, y⟫_ℝ = 1 := by simpa [angleCoord, hy] using ha
  have h : ‖q - y‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hq, hy, hu]; norm_num
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))).symm

private theorem fluxField_contDiffAt {q y : Ambient} {n : ℕ∞}
    (hy : y ≠ 0) (ha : angleCoord q y ≠ 1) : ContDiffAt ℝ n (fluxField q) y := by
  have hn : ContDiffAt ℝ n (fun z : Ambient => ‖z‖) y := contDiffAt_norm ℝ hy
  have hA : ContDiffAt ℝ n (angleCoord q) y :=
    (innerSL ℝ q).contDiff.contDiffAt.mul (hn.inv (norm_ne_zero_iff.mpr hy))
  exact ((contDiffAt_const.sub hA).inv (sub_ne_zero.mpr ha.symm)).smul
    ((hA.smul contDiffAt_id).sub (hn.smul contDiffAt_const))

private theorem fluxField_boundary {M : Set Ambient} {η : M → Ambient}
    (hM : IsClosedEmbeddedSurface M) (hη : IsUnitNormal η) (q : Ambient) (p : M) :
    ⟪η p, fluxField q p⟫_ℝ = c η (-q) p := by
  have hp : ‖(p : Ambient)‖ = 1 := by
    have hp' := hM.2.2.1 p.prop
    simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hp'
  simp only [fluxField, angleCoord, real_inner_smul_right, inner_sub_right, hp, inv_one,
    mul_one, one_mul, (hη.2.1 p).2, mul_zero, zero_sub, c, inner_neg_right, ← sub_eq_add_neg]
  rw [real_inner_comm q (p : Ambient)]
  ring

private theorem divergence_radial_cutoff {q y : Ambient} {ρ : ℝ → ℝ}
    (hq : ‖q‖ = 1) (hy : y ≠ 0) (ha : angleCoord q y ≠ 1)
    (hρ : DifferentiableAt ℝ ρ ‖y‖) :
    divergence (fun z => ρ ‖z‖ • fluxField q z) y =
      ρ ‖y‖ * ((1 - angleCoord q y)⁻¹ - 2) := by
  have hnorm := norm_derivative hy
  have hF := fluxField_derivative q hq hy ha
  have h := (hρ.hasFDerivAt.comp y hnorm).smul hF.1.hasFDerivAt
  have hd : fderiv ℝ (fun z => ρ ‖z‖ • fluxField q z) y = _ := h.fderiv
  rw [divergence, hd, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, smul_eq_mul]
  rw [show ∀ (L : Ambient →L[ℝ] ℝ) (v : Ambient),
    LinearMap.trace ℝ Ambient (L.smulRight v).toLinearMap = L v from
      fun L v => LinearMap.trace_smulRight L.toLinearMap v]
  change ρ ‖y‖ * divergence (fluxField q) y +
    ((fderiv ℝ ρ ‖y‖).comp (‖y‖⁻¹ • innerSL ℝ y)) (fluxField q y) = _
  rw [hF.2]
  simp [fluxField_tangent]

private noncomputable def radialBump : ContDiffBump (1 : ℝ) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

private theorem radialBump_norm_support :
    tsupport (fun y : Ambient => radialBump ‖y‖) ⊆ Metric.closedBall 0 (3/2) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  change radialBump ‖y‖ ≠ 0 at hy
  have h := (radialBump.support_eq ▸ (show ‖y‖ ∈ Function.support radialBump from hy) :
    ‖y‖ ∈ Metric.ball 1 radialBump.rOut)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h
  change _ ∧ ‖y‖ - 1 < 1 / 2 at h
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith [h.2]

private theorem radialBump_zero_near_origin :
    (fun y : Ambient => radialBump ‖y‖) =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [Metric.ball_mem_nhds (0 : Ambient) (show (0 : ℝ) < 1/2 by norm_num)]
    with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  apply radialBump.zero_of_le_dist
  rw [Real.dist_eq, abs_of_neg (by linarith : ‖y‖ - 1 < 0)]
  change 1/2 ≤ _
  linarith

private theorem polar_radial_integral (ρ : ℝ → ℝ) (f : Sphere → ℝ)
    (F : Ambient → ℝ)
    (h : ∀ (p : Sphere) (r : ℝ), 0 < r → F (r • (p : Ambient)) = f p * ρ r) :
    (∫ y, F y) = (∫ p, f p ∂sphericalVolume) *
      ∫ r : Ioi (0 : ℝ), ρ r ∂Measure.volumeIoiPow 3 := by
  let e := homeomorphUnitSphereProd (E := Ambient)
  have he := MeasurePreserving.symm e.toMeasurableEquiv
    (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure Ambient))
  rw [show finrank ℝ Ambient - 1 = 3 by simp] at he
  calc
    (∫ y, F y) = ∫ y : ({0}ᶜ : Set Ambient), F y ∂(volume : Measure Ambient).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ z : Sphere × Ioi (0 : ℝ), F (e.symm z) ∂sphericalVolume.prod (Measure.volumeIoiPow 3) :=
      (he.integral_comp e.symm.toMeasurableEquiv.measurableEmbedding _).symm
    _ = _ := by
      rw [← integral_prod_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => h z.1 z.2 z.2.prop

private theorem radialBump_integral_pos :
    0 < ∫ r : Ioi (0 : ℝ), radialBump r ∂Measure.volumeIoiPow 3 := by
  have hc : Continuous (fun y : Ambient => radialBump ‖y‖) :=
    radialBump.continuous.comp continuous_norm
  have hk : HasCompactSupport (fun y : Ambient => radialBump ‖y‖) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) radialBump_norm_support
  have hne : Function.support (fun y : Ambient => radialBump ‖y‖) ≠ ∅ := by
    obtain ⟨y, hy⟩ := exists_norm_eq Ambient (show (0 : ℝ) ≤ 1 by norm_num)
    exact Set.nonempty_iff_ne_empty.mp ⟨y, by simp [Function.mem_support, hy, radialBump.one_of_mem_closedBall (Metric.mem_closedBall_self radialBump.rIn_pos.le)]⟩
  have hp : 0 < ∫ y : Ambient, radialBump ‖y‖ :=
    (integral_pos_iff_support_of_nonneg (fun _ => radialBump.nonneg) (hc.integrable_of_hasCompactSupport hk)).mpr
      (hc.isOpen_support.measure_pos volume (Set.nonempty_iff_ne_empty.mpr hne))
  rw [polar_radial_integral radialBump (fun _ => 1) _
    (fun p r hr => by simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, p.property,
      show ‖(p : Ambient)‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using p.property])] at hp
  exact pos_of_mul_pos_right hp (integral_nonneg fun _ => zero_le_one)

private theorem integral_divergence_zero {F : Ambient → Ambient}
    (hF : ContDiff ℝ 1 F) (hK : HasCompactSupport F) : ∫ y, divergence F y = 0 := by
  let b := stdOrthonormalBasis ℝ Ambient
  let f (i : Fin (finrank ℝ Ambient)) (y : Ambient) := ⟪b i, F y⟫_ℝ
  have hf (i) : ContDiff ℝ 1 (f i) := (innerSL ℝ (b i)).contDiff.comp hF
  have hk (i) : HasCompactSupport (f i) := by
    apply HasCompactSupport.intro hK
    intro y hy
    simp [f, image_eq_zero_of_notMem_tsupport hy]
  have heq (y) : divergence F y = ∑ i, fderiv ℝ (f i) y (b i) := by
    rw [divergence, LinearMap.trace_eq_sum_inner _ b]
    apply Finset.sum_congr rfl
    intro i hi
    have h := (innerSL ℝ (b i)).hasFDerivAt.comp y (hF.differentiable one_ne_zero y).hasFDerivAt
    change HasFDerivAt (f i) _ y at h
    rw [h.fderiv]
    rfl
  simp_rw [heq]
  rw [integral_finsetSum]
  · simp_rw [fun i => integral_directional_zero (hf i) (hk i) (b i), Finset.sum_const_zero]
  · exact fun i _ => (((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      |>.integrable_of_hasCompactSupport ((hk i).fderiv_apply ℝ (b i))


private theorem positiveCone_measurable {U : Set Ambient} (hU : U ⊆ unitSphere)
    (hUm : MeasurableSet U) : MeasurableSet (positiveCone U) := by
  have h : positiveCone U = {0}ᶜ ∩ (fun z : Ambient => ‖z‖⁻¹ • z) ⁻¹' U := by
    ext z
    exact positiveCone_mem_iff hU z
  rw [h]
  exact (measurableSet_singleton _).compl.inter
    ((measurable_norm.inv.smul measurable_id) hUm)

private noncomputable def coneFlux {M : Set Ambient} (η : M → Ambient)
    (hM : IsClosedEmbeddedSurface M) (F : Ambient → Ambient) (z : Ambient) : ℝ := by
  classical
  exact if hz : z ∈ positiveCone M then ⟪coneNormal (η := η) hz hM, F z⟫_ℝ else 0

private theorem coneFlux_measurable {M : Set Ambient} {η : M → Ambient}
    (hM : IsClosedEmbeddedSurface M) (hη : IsUnitNormal η) {F : Ambient → Ambient}
    (hF : Continuous F) : Measurable (coneFlux η hM F) := by
  have hm := positiveCone_measurable hM.2.2.1 hM.1.isClosed.measurableSet
  apply measurable_of_restrict_of_restrict_compl hm
  · let lift (z : positiveCone M) : M :=
      ⟨‖(z : Ambient)‖⁻¹ • (z : Ambient), ((positiveCone_mem_iff hM.2.2.1 z).mp z.prop).2⟩
    have hl : Measurable lift :=
      ((measurable_norm.comp measurable_subtype_coe).inv.smul measurable_subtype_coe).subtype_mk
    have h : Measurable (fun z : positiveCone M => ⟪η (lift z), F (z : Ambient)⟫_ℝ) :=
      Measurable.inner (𝕜 := ℝ) (hη.1.measurable.comp hl) (hF.measurable.comp measurable_subtype_coe)
    have heq : (positiveCone M).domRestrict (coneFlux η hM F) =
        (fun z : positiveCone M => ⟪η (lift z), F (z : Ambient)⟫_ℝ) := by
      funext z
      change coneFlux η hM F (z : Ambient) = _
      simp [coneFlux, z.prop, coneNormal, lift]
    rw [heq]
    exact h
  · convert (measurable_const (a := (0 : ℝ))) using 1
    funext z
    have hz : (z : Ambient) ∉ positiveCone M := z.prop
    simp [coneFlux, hz]

private theorem divergence_off_support (F : Ambient → Ambient) {z : Ambient}
    (hz : z ∉ tsupport F) : divergence F z = 0 := by
  rw [divergence, fderiv_of_notMem_tsupport ℝ hz]
  simp

private theorem setIntegral_eq_of_support {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) {f : X → ℝ}
    (h : ∀ z, f z ≠ 0 → (z ∈ s ↔ z ∈ t)) :
    (∫ z in s, f z ∂μ) = ∫ z in t, f z ∂μ := by
  classical
  rw [← integral_indicator hs, ← integral_indicator ht]
  congr 1
  funext z
  by_cases hz : f z = 0
  · rw [indicator_apply, indicator_apply, hz]
    split <;> split <;> rfl
  · by_cases hzs : z ∈ s
    · rw [indicator_of_mem hzs, indicator_of_mem ((h z hz).mp hzs)]
    · have hzt : z ∉ t := fun hzt => hzs ((h z hz).mpr hzt)
      rw [indicator_of_notMem hzs, indicator_of_notMem hzt]

set_option maxHeartbeats 1800000 in
private theorem divergence_on_boundary_chart {M Ω W : Set Ambient} {η : M → Ambient}
    (hM : IsClosedEmbeddedSurface M) (hη : IsUnitNormal η) (hΩo : IsOpen (positiveCone Ω))
    {n : Ambient} (hn : ‖n‖ = 1) (G : NormalPerp n → ℝ) (hG : ContDiff ℝ 2 G)
    (hW : IsOpen W)
    (hMgraph : ∀ z ∈ W, z ∈ positiveCone M ↔
      ((normalSumIso n hn).symm z).snd = G ((normalSumIso n hn).symm z).fst)
    (hOgraph : ∀ z ∈ W, z ∈ positiveCone Ω ↔
      ((normalSumIso n hn).symm z).snd < G ((normalSumIso n hn).symm z).fst)
    (hN : ∀ (z : Ambient) (hz : z ∈ W) (hm : z ∈ positiveCone M),
      let e := normalSumIso n hn
      let N := e.symm (coneNormal (η := η) hm hM)
      0 < N.snd ∧ ∀ v, ⟪N, graphLinear (fderiv ℝ G (e.symm z).fst) v⟫_ℝ = 0)
    {F : Ambient → Ambient} (hF : ContDiff ℝ 1 F) (hFK : HasCompactSupport F)
    (hFW : tsupport F ⊆ W) :
    IntegrableOn (coneFlux η hM F) (positiveCone M) (μHE[3] : Measure Ambient) ∧
    (∫ z in positiveCone Ω, divergence F z) =
      ∫ z in positiveCone M, coneFlux η hM F z ∂(μHE[3] : Measure Ambient) := by
  let E := NormalPerp n
  let e := normalSumIso n hn
  let t := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  let L : Ambient ≃L[ℝ] E × ℝ := e.symm.toContinuousLinearEquiv.trans t
  let Y (z : E × ℝ) : E × ℝ := L (F (L.symm z))
  let V : Set (E × ℝ) := {z | z.2 < G z.1}
  let g (u : E) : Ambient := e (WithLp.toLp 2 (u, G u))
  let D := g ⁻¹' W
  let N (u : E) := (Y (u,G u)).2 - fderiv ℝ G u (Y (u,G u)).1
  have hY : ContDiff ℝ 1 Y := L.contDiff.comp (hF.comp L.symm.contDiff)
  have hYK : HasCompactSupport Y := by
    apply HasCompactSupport.intro (hFK.image L.continuous)
    intro z hz
    change L (F (L.symm z)) = 0
    rw [image_eq_zero_of_notMem_tsupport (show L.symm z ∉ tsupport F from
      fun h => hz ⟨_, h, L.apply_symm_apply z⟩), map_zero]
  have hLp : MeasurePreserving L := by
    change MeasurePreserving (WithLp.ofLp ∘ e.symm)
    exact (WithLp.volume_preserving_ofLp E ℝ).comp e.symm.measurePreserving
  have htrace (z : Ambient) : divergence F z =
      LinearMap.trace ℝ (E × ℝ) (fderiv ℝ Y (L z)).toLinearMap := by
    have h := L.toContinuousLinearMap.hasFDerivAt.comp (L z)
      ((hF.differentiable one_ne_zero (L.symm (L z))).hasFDerivAt.comp (L z) L.symm.toContinuousLinearMap.hasFDerivAt)
    change HasFDerivAt Y _ (L z) at h
    rw [h.fderiv, divergence]
    simp only [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.toLinearMap_comp]
    exact (LinearMap.trace_conj' (fderiv ℝ F z).toLinearMap L.toLinearEquiv).symm
  have hV : MeasurableSet V := (isOpen_lt continuous_snd (hG.continuous.comp continuous_fst)).measurableSet
  have h1 : (∫ z in positiveCone Ω, divergence F z) = ∫ u, N u := by
    rw [setIntegral_eq_of_support hΩo.measurableSet (hLp.measurable hV)
      (f := divergence F) (t := L ⁻¹' V) (fun z hz => hOgraph z (hFW (by
        by_contra hnz
        exact hz (divergence_off_support F hnz))))]
    simp_rw [htrace]
    calc
      _ = ∫ z in V, LinearMap.trace ℝ (E × ℝ) (fderiv ℝ Y z).toLinearMap :=
        hLp.setIntegral_preimage_emb L.toHomeomorph.toMeasurableEquiv.measurableEmbedding _ V
      _ = _ := divergence_subgraph hY hYK hG
  have hg : ContDiff ℝ 1 g := by
    have hG' := hG.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
    exact e.toContinuousLinearEquiv.contDiff.comp (t.symm.contDiff.comp (contDiff_id.prodMk hG'))
  have hgD (u : E) : fderiv ℝ g u =
      e.toContinuousLinearEquiv.toContinuousLinearMap.comp (graphLinear (fderiv ℝ G u)) := by
    have h := e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp u
      (t.symm.toContinuousLinearMap.hasFDerivAt.comp u
        ((hasFDerivAt_id u).prodMk (hG.differentiable (by norm_num) u).hasFDerivAt))
    exact h.fderiv
  have hgI : Injective g := by
    intro u v h
    have h' := e.injective h
    exact congrArg (fun z : GraphSpace E => z.fst) h'
  have hgReg (u : E) : Injective (fderiv ℝ g u) := by
    rw [hgD]
    intro a b h
    have h' : graphLinear (fderiv ℝ G u) a = graphLinear (fderiv ℝ G u) b :=
      e.injective h
    exact congrArg (fun z : GraphSpace E => z.fst) h'
  have hD : IsOpen D := hW.preimage hg.continuous
  have hge (u : E) : e.symm (g u) = WithLp.toLp 2 (u, G u) :=
    e.symm_apply_apply _
  have hgf (u : E) : (e.symm (g u)).fst = u := congrArg WithLp.fst (hge u)
  have hgs (u : E) : (e.symm (g u)).snd = G u := congrArg WithLp.snd (hge u)
  have heq : g '' D = W ∩ positiveCone M := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, (hMgraph _ hu).mpr (by change (e.symm (g u)).snd = G (e.symm (g u)).fst; rw [hgs, hgf])⟩
    · rintro ⟨hzw, hzm⟩
      have he : g (e.symm z).fst = z := by
        change e (WithLp.toLp 2 ((e.symm z).fst, G (e.symm z).fst)) = z
        rw [← (hMgraph z hzw).mp hzm]
        exact e.apply_symm_apply z
      exact ⟨(e.symm z).fst, show g (e.symm z).fst ∈ W by rwa [he], he⟩
  have hgdim : finrank ℝ E = 3 := normalPerp_dim hn
  have hj := area_formula_integral isOpen_univ hg.contDiffOn hgI.injOn (fun u _ => hgReg u)
    hD.measurableSet (subset_univ D) (coneFlux_measurable hM hη hF.continuous)
  rw [hgdim, heq] at hj
  have h2 : (∫ z in positiveCone M, coneFlux η hM F z ∂(μHE[3] : Measure Ambient)) =
      ∫ u, N u := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W) (fun z hz => by
      simp [coneFlux, image_eq_zero_of_notMem_tsupport (fun h => hz (hFW h))]),
      Measure.restrict_restrict hW.measurableSet, hj]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (f := N) (fun u hu => by
      have hz : F (g u) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hu (hFW h))
      change (L (F (g u))).2 - fderiv ℝ G u (L (F (g u))).1 = 0
      simp [hz])]
    apply setIntegral_congr_fun hD.measurableSet
    intro u hu
    have hm := (hMgraph (g u) hu).mpr (by change (e.symm (g u)).snd = G (e.symm (g u)).fst; rw [hgs, hgf])
    have hN' := hN (g u) hu hm
    let v := e.symm (coneNormal (η := η) hm hM)
    have hv : ‖v‖ = 1 := by
      exact (e.symm.norm_map _).trans (hη.2.1 _).1
    have hdet : (fderiv ℝ g u).toLinearMap.normDet =
        (graphLinear (fderiv ℝ G u)).toLinearMap.normDet := by
      rw [hgD, ContinuousLinearMap.toLinearMap_comp]
      let B := (graphLinear (fderiv ℝ G u)).toLinearMap
      let C := e.toLinearEquiv.toLinearMap.comp B
      change C.normDet = B.normDet
      let b := stdOrthonormalBasis ℝ E
      apply (sq_eq_sq₀ C.normDet_nonneg B.normDet_nonneg).mp
      rw [show C.normDet ^ 2 = (Matrix.gram ℝ (fun i => C (b i))).det from
        C.normDet_sq_eq_det_gram b,
        show B.normDet ^ 2 = (Matrix.gram ℝ (fun i => B (b i))).det from
          B.normDet_sq_eq_det_gram b]
      congr 1
      ext i j
      exact e.inner_map_map _ _
    change (fderiv ℝ g u).toLinearMap.normDet * coneFlux η hM F (g u) = N u
    rw [hdet]
    simp only [coneFlux, dif_pos hm]
    rw [← e.symm.inner_map_map]
    have hv₁ : 0 < v.snd := hN'.1
    have hv₂ (w : E) : ⟪v, graphLinear (fderiv ℝ G u) w⟫_ℝ = 0 := by
      have he : ⟪v, graphLinear (fderiv ℝ G (e.symm (g u)).fst) w⟫_ℝ = 0 := hN'.2 w
      rwa [hgf] at he
    have hL : L.symm (u, G u) = g u := rfl
    rw [show N u = (L (F (g u))).2 - fderiv ℝ G u (L (F (g u))).1 by
      dsimp only [N, Y]
      rw [hL]]
    exact graphLinear_oriented_flux (fderiv ℝ G u) v (e.symm (F (g u))) hv hv₁ hv₂
  refine ⟨?_, h1.trans h2.symm⟩
  let μ : Measure Ambient := μHE[3]
  let π (x : Ambient) := (L x).1
  have hπ : Continuous π := continuous_fst.comp L.continuous
  obtain ⟨R, hR⟩ := (hFK.image hπ).isBounded.subset_closedBall (0 : E)
  let K := Metric.closedBall (0 : E) R
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨C, hLip⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hK
  have hbound : μ (g '' K) ≤ (C : ℝ≥0∞) ^ 3 * (μHE[3] : Measure E) K := by
    let μ₀ : Measure E := μHE[3]
    have h := hLip.hausdorffMeasure_image_le (show (0 : ℝ) ≤ (3 : ℕ) by norm_num)
    rw [ENNReal.rpow_natCast] at h
    change (μHE[3] : Measure Ambient) (g '' K) ≤ _ * μ₀ K
    simp only [μ₀, Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
      Measure.nnreal_smul_coe_apply]
    rw [← mul_left_comm]
    gcongr
  have hfinite : μ (g '' K) < (⊤ : ℝ≥0∞) := by
    apply hbound.trans_lt
    apply ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    rw [← hgdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact hK.measure_lt_top
  let ν := μ.restrict (positiveCone M)
  apply (integrableOn_iff_integrable_of_support_subset (μ := ν)
    (s := g '' K) (f := coneFlux η hM F) ?_).mp
  · obtain ⟨B, hB⟩ := hFK.bddAbove_image hF.continuous.norm.continuousOn
    have hkm := (hK.image hg.continuous).isClosed.measurableSet
    have hi : IntegrableOn (fun _ : Ambient => max B 0) (g '' K) ν :=
      integrableOn_const ((Measure.le_iff'.mp Measure.restrict_le_self _).trans_lt hfinite).ne
    apply hi.mono' (coneFlux_measurable hM hη hF.continuous).aestronglyMeasurable
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ positiveCone M
    · rw [coneFlux, dif_pos hz, Real.norm_eq_abs]
      have h := abs_real_inner_le_norm (coneNormal (η := η) hz hM) (F z)
      have hu : ‖coneNormal (η := η) hz hM‖ = 1 := (hη.2.1 _).1
      rw [hu, one_mul] at h
      refine h.trans ?_
      by_cases hzf : z ∈ tsupport F
      · exact (hB ⟨z, hzf, rfl⟩).trans (le_max_left _ _)
      · simp [image_eq_zero_of_notMem_tsupport hzf, le_max_right]
    · simp [coneFlux, hz, le_max_right]
  · intro z hz
    have hz' : coneFlux η hM F z ≠ 0 := mem_support.mp hz
    have hzM : z ∈ positiveCone M := by
      by_contra hm
      exact hz' (by simp [coneFlux, hm])
    have hzF : z ∈ tsupport F := by
      by_contra hf
      exact hz' (by simp [coneFlux, hzM, image_eq_zero_of_notMem_tsupport hf])
    have hzW := hFW hzF
    exact ⟨π z, hR ⟨z, hzF, rfl⟩, by
      change e (WithLp.toLp 2 ((e.symm z).fst, G (e.symm z).fst)) = z
      rw [← (hMgraph z hzW).mp hzM]
      exact e.apply_symm_apply z⟩

open scoped Manifold

set_option maxHeartbeats 2200000 in
private theorem cone_divergence {M Ω : Set Ambient} {η : M → Ambient}
    (hM : IsClosedEmbeddedSurface M) (hη : IsUnitNormal η)
    (hΩ : IsOutwardComponent η Ω) {F : Ambient → Ambient}
    (hF : ContDiff ℝ 1 F) (hFK : HasCompactSupport F) (hF0 : (0 : Ambient) ∉ tsupport F) :
    IntegrableOn (coneFlux η hM F) (positiveCone M) (μHE[3] : Measure Ambient) ∧
    (∫ z in positiveCone Ω, divergence F z) =
      ∫ z in positiveCone M, coneFlux η hM F z ∂(μHE[3] : Measure Ambient) := by
  classical
  let A := positiveCone M
  let D := positiveCone Ω
  let Q := positiveCone (unitSphere \ (M ∪ Ω))
  let ν := (μHE[3] : Measure Ambient).restrict A
  let P (W : Set Ambient) := ∀ H : Ambient → Ambient,
    ContDiff ℝ 1 H → HasCompactSupport H → tsupport H ⊆ W →
    Integrable (coneFlux η hM H) ν ∧
      (∫ z in D, divergence H z) = ∫ z, coneFlux η hM H z ∂ν
  obtain ⟨hD, hQ, hDQ, hDA, hcover⟩ := positiveCone_partition hM hΩ
  have hQA : Disjoint Q A := Set.disjoint_left.mpr fun z hq ha =>
    ((positiveCone_mem_iff (show unitSphere \ (M ∪ Ω) ⊆ unitSphere from sdiff_subset) z).mp hq).2.2
      (Or.inl ((positiveCone_mem_iff hM.2.2.1 z).mp ha).2)
  have hmA : MeasurableSet A := positiveCone_measurable hM.2.2.1 hM.1.isClosed.measurableSet
  have hoff {W : Set Ambient} (hWA : Disjoint W A) {H : Ambient → Ambient}
      (hs : tsupport H ⊆ W) : coneFlux η hM H =ᵐ[ν] 0 := by
    filter_upwards [ae_restrict_mem hmA] with z hz
    have hf : H z = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (Set.disjoint_left.mp hWA) (hs h) hz)
    simp [coneFlux, hf]
  have hPD : P D := by
    intro H hH hk hs
    have ha := hoff hDA hs
    refine ⟨((integrable_zero Ambient ℝ ν).congr ha.symm), ?_⟩
    rw [integral_congr_ae ha]
    change _ = ∫ z, (0 : ℝ) ∂ν
    rw [integral_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => divergence_off_support H (fun ht => hz (hs ht)))]
    exact integral_divergence_zero hH hk
  have hPQ : P Q := by
    intro H _ _ hs
    have ha := hoff hQA hs
    refine ⟨((integrable_zero Ambient ℝ ν).congr ha.symm), ?_⟩
    rw [integral_congr_ae ha]
    change _ = ∫ z, (0 : ℝ) ∂ν
    rw [integral_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z hz =>
      divergence_off_support H (fun ht => Set.disjoint_left.mp hDQ hz (hs ht))
  have hex (x : ({0}ᶜ : Set Ambient)) : ∃ W, IsOpen W ∧ (x : Ambient) ∈ W ∧ P W := by
    by_cases ha : (x : Ambient) ∈ A
    · obtain ⟨r, hr, p, hp, he⟩ := ha
      obtain ⟨W, G, hW, hxW, hg, hmg, hog, hn⟩ :=
        cone_boundary_graph hM hη hΩ ⟨p, hp⟩ hr
      refine ⟨W, hW, he ▸ hxW, fun H hH hk hs => ?_⟩
      exact divergence_on_boundary_chart hM hη hD (hη.2.1 ⟨p, hp⟩).1 G hg hW hmg hog hn hH hk hs
    · rcases hcover (show (x : Ambient) ∈ {0}ᶜ \ A from ⟨x.prop, ha⟩) with hx | hx
      · exact ⟨D, hD, hx, hPD⟩
      · exact ⟨Q, hQ, hx, hPQ⟩
  choose W hW hmem hP using hex
  have hcov : tsupport F ⊆ ⋃ x, W x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, show x ≠ 0 from fun h => hF0 (h ▸ hx)⟩, hmem _⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Ambient))
    (isClosed_tsupport F) W hW hcov
  let T := (ρ.locallyFinite.finite_nonempty_inter_compact hFK).toFinset
  let H (i : ({0}ᶜ : Set Ambient)) (z : Ambient) := ρ i z • F z
  have hH (i) : ContDiff ℝ 1 (H i) :=
    ((ρ i).contMDiff.contDiff.of_le (by norm_num)).smul hF
  have hHK (i) : HasCompactSupport (H i) :=
    hFK.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
  have hloc (i) := hP i (H i) (hH i) (hHK i)
    ((tsupport_smul_subset_left _ _).trans (hρ i))
  have hh : F = fun z => ∑ i ∈ T, H i z := by
    funext z
    by_cases hz : z ∈ tsupport F
    · have hT : ρ.finsupport z ⊆ T := by
        intro i hi
        apply (Set.Finite.mem_toFinset _).mpr
        have hz' : ρ i z ≠ 0 :=
          Function.mem_support.mp ((ρ.mem_finsupport z).mp hi)
        exact ⟨z, hz', hz⟩
      change F z = ∑ i ∈ T, ρ i z • F z
      rw [← Finset.sum_smul, ρ.sum_finsupport' z hz hT, one_smul]
    · simp [H, image_eq_zero_of_notMem_tsupport hz]
  have hd (z : Ambient) : divergence F z = ∑ i ∈ T, divergence (H i) z := by
    have h := fderiv_fun_sum (u := T) (fun i _ => (hH i).differentiable one_ne_zero z)
    rw [← hh] at h
    unfold divergence
    rw [h, ContinuousLinearMap.toLinearMap_sum, map_sum]
  have hb (z : Ambient) : coneFlux η hM F z = ∑ i ∈ T, coneFlux η hM (H i) z := by
    by_cases hz : z ∈ A
    · have hz' : z ∈ positiveCone M := hz
      simp only [coneFlux, dif_pos hz', congrFun hh z, inner_sum]
    · simp [coneFlux, show z ∉ positiveCone M from hz]
  have hdi (i) : Integrable (divergence (H i)) := by
    let D' : (Ambient →L[ℝ] Ambient) →ₗ[ℝ] ℝ :=
      { toFun := fun L => LinearMap.trace ℝ Ambient L.toLinearMap
        map_add' := by simp
        map_smul' := by simp }
    have hc : Continuous (divergence (H i)) :=
      D'.continuous_of_finiteDimensional.comp ((hH i).continuous_fderiv one_ne_zero)
    apply hc.integrable_of_hasCompactSupport
    apply (hHK i).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra hz'
    exact hz (divergence_off_support _ hz')
  refine ⟨?_, ?_⟩
  · change Integrable (coneFlux η hM F) ν
    rw [show coneFlux η hM F = _ from funext hb]
    exact integrable_finset_sum _ (fun i _ => (hloc i).1)
  rw [show divergence F = _ from funext hd, show coneFlux η hM F = _ from funext hb]
  rw [integral_finset_sum _ (fun i _ => (hdi i).integrableOn),
    integral_finset_sum _ (fun i _ => (hloc i).1)]
  exact Finset.sum_congr rfl fun i _ => (hloc i).2

private noncomputable def sphereNormalize (z : Ambient) := ‖z‖⁻¹ • z

private theorem sphereNormalize_continuousAt {z : Ambient} (hz : z ≠ 0) :
    ContinuousAt sphereNormalize z :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hz)).smul continuousAt_id

private theorem flux_cutoff_field {M Ω : Set Ambient} {η : M → Ambient}
    (hM : IsClosedEmbeddedSurface M) (hη : IsUnitNormal η)
    (hΩ : IsOutwardComponent η Ω) (q : Sphere) (hq : (q : Ambient) ∉ M ∪ Ω) :
    ∃ F : Ambient → Ambient, ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      (0 : Ambient) ∉ tsupport F ∧
      (∀ (r : ℝ) (_ : 0 < r) (p : M),
        coneFlux η hM F (r • (p : Ambient)) = (r * radialBump r) * c η (-(q : Ambient)) p) ∧
      (∫ z in positiveCone Ω, divergence F z) =
        (∫ x in liftSet Ω, (potentialKernel x q - 2) ∂sphericalVolume) *
          ∫ r : Ioi (0 : ℝ), radialBump r ∂Measure.volumeIoiPow 3 := by
  classical
  have hq1 : ‖(q : Ambient)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using q.prop
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (exterior_open hM hΩ) q hq
  let b : ContDiffBump (q : Ambient) := ⟨δ/4, δ/2, by linarith, by linarith⟩
  let F (z : Ambient) := radialBump ‖z‖ • ((1 - b (sphereNormalize z)) • fluxField q z)
  have hb₀ {z : Ambient} (hz : z ≠ 0) (hm : sphereNormalize z ∈ M ∪ Ω) :
      ∀ᶠ y in 𝓝 z, b (sphereNormalize y) = 0 := by
    let p : Sphere := ⟨sphereNormalize z, normalized_mem_sphere hz⟩
    have hd : δ ≤ dist (sphereNormalize z) (q : Ambient) := by
      by_contra! h
      exact hball (show p ∈ Metric.ball q δ from h) hm
    have he : ∀ᶠ y in 𝓝 z, δ/2 < dist (sphereNormalize y) (q : Ambient) :=
      ((sphereNormalize_continuousAt hz).dist continuousAt_const).eventually
        (Ioi_mem_nhds (by linarith))
    exact he.mono fun _ h => b.zero_of_le_dist h.le
  have hb₁ {z : Ambient} (hz : z ≠ 0) (hm : sphereNormalize z = q) :
      ∀ᶠ y in 𝓝 z, b (sphereNormalize y) = 1 := by
    have h : sphereNormalize z ∈ Metric.ball (q : Ambient) (δ/4) := by
      rw [hm, Metric.mem_ball, dist_self]
      linarith
    exact ((sphereNormalize_continuousAt hz).eventually (Metric.isOpen_ball.mem_nhds h)).mono
      fun _ hy => b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hangle {z : Ambient} (hz : z ≠ 0) (hne : sphereNormalize z ≠ q) :
      angleCoord q z ≠ 1 := by
    have hn : ‖sphereNormalize z‖ = 1 := by
      simpa [sphereNormalize, unitSphere, Metric.mem_sphere, dist_zero_right] using normalized_mem_sphere hz
    have h := angleCoord_unit_ne_one hq1 hn hne
    have he : angleCoord q (sphereNormalize z) = angleCoord q z := by
      rw [show sphereNormalize z = ‖z‖⁻¹ • z from rfl]
      exact angleCoord_smul _ _ (inv_pos.mpr (norm_pos_iff.mpr hz))
    rwa [he] at h
  have hF : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.mpr fun z => by
    by_cases hz : z = 0
    · subst z
      apply (contDiffAt_const (c := (0 : Ambient))).congr_of_eventuallyEq
      filter_upwards [radialBump_zero_near_origin] with y hy
      simp [F, hy]
    · by_cases he : sphereNormalize z = q
      · apply (contDiffAt_const (c := (0 : Ambient))).congr_of_eventuallyEq
        filter_upwards [hb₁ hz he] with y hy
        simp [F, hy]
      · have hn := contDiffAt_norm (n := (1 : ℕ∞)) ℝ hz
        have hs : ContDiffAt ℝ 1 sphereNormalize z :=
          (hn.inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id
        exact (radialBump.contDiff.contDiffAt.comp z hn).smul
          ((contDiffAt_const.sub (b.contDiff.contDiffAt.comp z hs)).smul
            (fluxField_contDiffAt hz (hangle hz he)))
  have hk : HasCompactSupport F := by
    apply (isCompact_closedBall (0 : Ambient) (3/2)).of_isClosed_subset (isClosed_tsupport F)
    exact (tsupport_smul_subset_left (fun z : Ambient => radialBump ‖z‖) _).trans radialBump_norm_support
  have hf0 : (0 : Ambient) ∉ tsupport F := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [radialBump_zero_near_origin] with y hy
    simp [F, hy]
  have hnorm (p : Sphere) {r : ℝ} (hr : 0 < r) : sphereNormalize (r • (p : Ambient)) = p :=
    normalize_smul_sphere p.prop hr
  have hΩsub : Ω ⊆ unitSphere := by
    obtain ⟨x, hx, he⟩ := hΩ.1
    rw [he]
    exact fun _ h => (connectedComponentIn_subset _ _ h).1
  have hΩm := (positiveCone_partition hM hΩ).1.measurableSet
  have hLift := (isOpen_region hM hΩ).measurableSet
  refine ⟨F, hF, hk, hf0, ?_, ?_⟩
  · intro r hr p
    let p' : Sphere := ⟨p, hM.2.2.1 p.prop⟩
    have hrp₀ : r • (p : Ambient) ≠ 0 := by
      exact norm_ne_zero_iff.mp (by rw [norm_smul_sphere p'.prop hr]; exact hr.ne')
    have hrp : r • (p : Ambient) ∈ positiveCone M := ⟨r, hr, p, p.prop, rfl⟩
    have hN : coneNormal (η := η) hrp hM = η p := by
      unfold coneNormal
      congr 1
      exact Subtype.ext (hnorm p' hr)
    have hb : b (sphereNormalize (r • (p : Ambient))) = 0 :=
      (hb₀ hrp₀ (by rw [hnorm p' hr]; exact Or.inl p.prop)).self_of_nhds
    rw [coneFlux, dif_pos hrp, hN]
    simp only [F, hb, sub_zero, one_smul, norm_smul_sphere p'.prop hr, fluxField_smul _ _ hr,
      real_inner_smul_right, fluxField_boundary hM hη]
    rw [norm_smul_sphere (hM.2.2.1 p.prop) hr]
    ring
  · change _ = (∫ x in (Subtype.val ⁻¹' Ω : Set Sphere), _ ∂sphericalVolume) * _
    rw [← integral_indicator hΩm, ← integral_indicator hLift]
    apply polar_radial_integral
    intro p r hr
    have hz₀ : r • (p : Ambient) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_smul_sphere p.prop hr]; exact hr.ne')
    have hz : r • (p : Ambient) ∈ positiveCone Ω ↔ (p : Ambient) ∈ Ω := by
      rw [positiveCone_mem_iff hΩsub, ← sphereNormalize, hnorm p hr]
      exact and_iff_right hz₀
    by_cases hp : (p : Ambient) ∈ Ω
    · rw [indicator_of_mem (hz.mpr hp), indicator_of_mem (show p ∈ (Subtype.val ⁻¹' Ω : Set Sphere) from hp)]
      have heq : F =ᶠ[𝓝 (r • (p : Ambient))] (fun z => radialBump ‖z‖ • fluxField q z) := by
        filter_upwards [hb₀ hz₀ (by rw [hnorm p hr]; exact Or.inr hp)] with y hy
        simp [F, hy]
      have hne : sphereNormalize (r • (p : Ambient)) ≠ q := by
        rw [hnorm p hr]
        exact fun he => hq (Or.inr (he ▸ hp))
      rw [divergence, heq.fderiv_eq, ← divergence,
        divergence_radial_cutoff hq1 hz₀ (hangle hz₀ hne)
          (radialBump.contDiff.differentiable one_ne_zero _), norm_smul_sphere p.prop hr,
        angleCoord_smul _ _ hr]
      have hp1 : ‖(p : Ambient)‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using p.prop
      rw [potentialKernel, angleCoord, hp1, inv_one, mul_one,
        real_inner_comm (q : Ambient) (p : Ambient), mul_comm]
    · rw [indicator_of_notMem (fun h => hp (hz.mp h)),
        indicator_of_notMem (show p ∉ (Subtype.val ⁻¹' Ω : Set Sphere) from hp), zero_mul]

private theorem cone_radial_integral_on_patch {M : Set Ambient} (hM : IsClosedEmbeddedSurface M)
    (P : SurfacePatch M) {T : Set SurfaceModel} (hT : MeasurableSet T) (hTD : T ⊆ P.domain)
    {K g : Ambient → ℝ} (hK : Measurable K) (hg : Measurable g)
    (heq : ∀ r > (0 : ℝ), ∀ p ∈ P.param '' T, K (r • p) = (r * radialBump r) * g p) :
    (∫ z in positiveCone (P.param '' T), K z ∂(μHE[3] : Measure Ambient)) =
      (∫ p in P.param '' T, g p ∂(μHE[2] : Measure Ambient)) *
      ∫ r : Ioi (0 : ℝ), radialBump r ∂Measure.volumeIoiPow 3 := by
  let S : Set PatchConeModel := WithLp.ofLp ⁻¹' (T ×ˢ Ioi (0 : ℝ))
  have hS : MeasurableSet S := (WithLp.prod_continuous_ofLp 2 SurfaceModel ℝ).measurable
    (hT.prod measurableSet_Ioi)
  have hSD : S ⊆ patchConeDomain P := fun x hx => ⟨hTD hx.1, hx.2⟩
  have himg : patchCone P '' S = positiveCone (P.param '' T) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(WithLp.ofLp x).2, hx.2, _, ⟨_, hx.1, rfl⟩, rfl⟩
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨WithLp.toLp 2 (u, r), ⟨hu, hr⟩, rfl⟩
  have hd : finrank ℝ PatchConeModel = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (SurfaceModel × ℝ)).finrank_eq, Module.finrank_prod]
    simp
  have hj := area_formula_integral (patchConeDomain_open P)
    ((patchCone_smooth P).of_le (by norm_num)) (patchCone_injOn hM P)
    (fun x hx => patchCone_regular hM P hx) hS hSD hK
  rw [hd, himg] at hj
  have ha := area_formula_integral P.domain_open (P.smooth.of_le (by norm_num))
    (fun u hu v hv e => Subtype.ext_iff.mp (P.embedding.injective (a₁ := ⟨u,hu⟩) (a₂ := ⟨v,hv⟩) e))
    P.regular hT hTD hg
  have hd₂ : finrank ℝ SurfaceModel = 2 := by simp
  rw [hd₂] at ha
  rw [hj, ha]
  let f (u : SurfaceModel) := (fderiv ℝ P.param u).toLinearMap.normDet * g (P.param u)
  let k (r : ℝ) := r ^ 3 * radialBump r
  have hfun : (∫ x in S, (fderiv ℝ (patchCone P) x).toLinearMap.normDet * K (patchCone P x)) =
      ∫ x in S, f (WithLp.ofLp x).1 * k (WithLp.ofLp x).2 := by
    apply setIntegral_congr_fun hS
    intro x hx
    change (fderiv ℝ (patchCone P) x).toLinearMap.normDet * K (patchCone P x) = _
    rw [patchCone_normDet hM P (hSD hx)]
    change _ * K ((WithLp.ofLp x).2 • P.param (WithLp.ofLp x).1) = _
    rw [heq _ hx.2 _ (mem_image_of_mem _ hx.1)]
    dsimp only [f, k]
    ring
  rw [hfun]
  change _ = (∫ u in T, f u) * _
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ SurfaceModel ℝ).toHomeomorph.toMeasurableEquiv
  have hmp := WithLp.volume_preserving_ofLp SurfaceModel ℝ
  have hl := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun x : SurfaceModel × ℝ => f x.1 * k x.2) (T ×ˢ Ioi (0 : ℝ))
  rw [hl, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul]
  congr 1
  let w (r : Ioi (0 : ℝ)) : ℝ≥0 := ((r : ℝ) ^ 3).toNNReal
  have hw : Measurable w := (measurable_subtype_coe.pow_const 3).real_toNNReal
  have hdensity : (fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ 3)) =
      fun r => (w r : ℝ≥0∞) := rfl
  rw [Measure.volumeIoiPow, hdensity, integral_withDensity_eq_integral_smul hw,
    ← integral_subtype_comap measurableSet_Ioi k]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    simp [k, w, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (pow_nonneg r.prop.le _)]

private theorem finite_area_chart {M : Set Ambient} (P : SurfacePatch M)
    {p : Ambient} (hp : p ∈ M ∩ P.neighborhood) :
    ∃ W : Set Ambient, IsOpen W ∧ p ∈ W ∧
      M ∩ W ⊆ P.param '' P.domain ∧ (μHE[2] : Measure Ambient) (M ∩ W) < ⊤ := by
  rw [← P.image_eq] at hp
  obtain ⟨u, hu, rfl⟩ := hp
  have hcd : ContDiffAt ℝ 1 P.param u :=
    (P.smooth.contDiffAt (P.domain_open.mem_nhds hu)).of_le (by norm_num)
  obtain ⟨K, V, hV, hLip⟩ := hcd.exists_lipschitzOnWith
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (inter_mem (P.domain_open.mem_nhds hu) hV)
  let B := Metric.ball u r
  have hBD : B ⊆ P.domain := hB.trans inter_subset_left
  have hBV : B ⊆ V := hB.trans inter_subset_right
  let f : P.domain → Ambient := fun v => P.param v
  have hrange : range f = M ∩ P.neighborhood := by
    rw [← P.image_eq]
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, v.prop, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨O, hO, heq⟩ := P.embedding.isInducing.image_eq_isOpen_inter_range
    (show IsOpen (Subtype.val ⁻¹' B : Set P.domain) from
      Metric.isOpen_ball.preimage continuous_subtype_val)
  have hImg : f '' (Subtype.val ⁻¹' B : Set P.domain) = P.param '' B := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hBD hv⟩, hv, rfl⟩
  rw [hImg, hrange] at heq
  let W := P.neighborhood ∩ O
  have hBW : P.param '' B = M ∩ W := by
    rw [heq]
    ext x
    simp only [W, mem_inter_iff]
    tauto
  have hpB : P.param u ∈ P.param '' B := mem_image_of_mem _ (Metric.mem_ball_self hr)
  have hvol : (μHE[2] : Measure SurfaceModel) = volume := by
    simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := SurfaceModel))
  have hfinite : (μHE[2] : Measure Ambient) (P.param '' B) < ⊤ := by
    have hle : (μHE[2] : Measure Ambient) (P.param '' B) ≤
        (K : ℝ≥0∞)^2 * (μHE[2] : Measure SurfaceModel) B := by
      have h := (hLip.mono hBV).hausdorffMeasure_image_le (show (0 : ℝ) ≤ (2 : ℕ) by norm_num)
      rw [ENNReal.rpow_natCast] at h
      simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
        Measure.nnreal_smul_coe_apply]
      rw [← mul_left_comm]
      gcongr
    rw [hvol] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top (by finiteness) (measure_ball_lt_top (μ := volume)))
  refine ⟨W, P.neighborhood_open.inter hO, (hBW ▸ hpB).2, ?_, hBW ▸ hfinite⟩
  rw [← hBW]
  exact image_mono hBD

private theorem finite_surface_partition {M : Set Ambient} (hM : IsClosedEmbeddedSurface M) :
    ∃ (n : ℕ) (P : Fin n → SurfacePatch M) (S : Fin n → Set Ambient),
      (⋃ i, S i) = M ∧ Pairwise (Disjoint on S) ∧
      (∀ i, MeasurableSet (S i)) ∧ (∀ i, S i ⊆ (P i).param '' (P i).domain) ∧
      (μHE[2] : Measure Ambient) M < ⊤ := by
  classical
  choose P hP using fun p : M => hM.2.2.2 p p.prop
  choose W hW hpW hsub hfinite using fun p : M =>
    finite_area_chart (P p) (show (p : Ambient) ∈ M ∩ (P p).neighborhood from ⟨p.prop, hP p⟩)
  obtain ⟨T, hT⟩ := hM.1.elim_finite_subcover W hW
    (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpW _⟩)
  let e := (Fintype.equivFin ↥(T : Set M)).symm
  let V (i : Fin (Fintype.card ↥(T : Set M))) := M ∩ W (e i)
  have hcov : (⋃ i, V i) = M := by
    apply Subset.antisymm
    · exact iUnion_subset fun _ => inter_subset_left
    · intro x hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp (hT hx)
      obtain ⟨hpT, hxW⟩ := mem_iUnion.mp hp
      obtain ⟨i, hi⟩ := e.surjective ⟨p, hpT⟩
      exact mem_iUnion.mpr ⟨i, hx, by simpa only [hi] using hxW⟩
  refine ⟨_, fun i => P (e i), disjointed V, iUnion_disjointed.trans hcov,
    disjoint_disjointed V, ?_, ?_, ?_⟩
  · intro i
    have hV (j) : MeasurableSet (V j) := hM.1.isClosed.measurableSet.inter (hW (e j)).measurableSet
    exact disjointedRec (fun _ j ht => MeasurableSet.diff ht (hV j)) (hV i)
  · exact fun i => (disjointed_subset V i).trans (hsub (e i))
  · rw [← hcov]
    exact (measure_iUnion_fintype_le _ V).trans_lt
      (ENNReal.sum_lt_top.mpr fun i _ => hfinite (e i))

private theorem cone_radial_integral {M : Set Ambient} (hM : IsClosedEmbeddedSurface M)
    {K g : Ambient → ℝ} (hK : Measurable K) (hg : Measurable g)
    (hKi : IntegrableOn K (positiveCone M) (μHE[3] : Measure Ambient))
    (hgi : IntegrableOn g M (μHE[2] : Measure Ambient))
    (heq : ∀ r > (0 : ℝ), ∀ p ∈ M, K (r • p) = (r * radialBump r) * g p) :
    (∫ z in positiveCone M, K z ∂(μHE[3] : Measure Ambient)) =
      (∫ p in M, g p ∂(μHE[2] : Measure Ambient)) *
      ∫ r : Ioi (0 : ℝ), radialBump r ∂Measure.volumeIoiPow 3 := by
  obtain ⟨n, P, S, hcov, hdis, hm, hSP, _⟩ := finite_surface_partition hM
  have hsub (i : Fin n) : S i ⊆ M := fun p hp => hcov ▸ mem_iUnion.mpr ⟨i, hp⟩
  have hConeCov : (⋃ i, positiveCone (S i)) = positiveCone M := by
    rw [← hcov]
    ext z
    constructor
    · rintro hz
      obtain ⟨i, r, hr, p, hp, rfl⟩ := mem_iUnion.mp hz
      exact ⟨r, hr, p, mem_iUnion.mpr ⟨i, hp⟩, rfl⟩
    · rintro ⟨r, hr, p, hp, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨i, r, hr, p, hi, rfl⟩
  have hsphere (i : Fin n) := (hsub i).trans hM.2.2.1
  have hdCone : Pairwise (Disjoint on fun i => positiveCone (S i)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact (Set.disjoint_left.mp (hdis hij))
      ((positiveCone_mem_iff (hsphere i) z).mp hi).2
      ((positiveCone_mem_iff (hsphere j) z).mp hj).2
  rw [← hConeCov, integral_iUnion_fintype (fun i => positiveCone_measurable (hsphere i) (hm i))
      hdCone (fun i => hKi.mono_set (fun z hz => hConeCov ▸ mem_iUnion.mpr ⟨i, hz⟩)),
    ← hcov, integral_iUnion_fintype hm hdis (fun i => hgi.mono_set (hsub i)), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  let T := (P i).param ⁻¹' S i ∩ (P i).domain
  have hTm : MeasurableSet T := by
    let f : (P i).domain → Ambient := fun u => (P i).param u
    have hf : Continuous f := continuousOn_iff_continuous_restrict.mp (P i).smooth.continuousOn
    have h := (MeasurableEmbedding.subtype_coe
      (P i).domain_open.measurableSet).measurableSet_image.mpr (hf.measurable (hm i))
    convert h using 1
    ext x
    simp [T, f, and_comm]
  have htImage : (P i).param '' T = S i := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu.1
    · intro hp
      obtain ⟨u, hu, rfl⟩ := hSP i hp
      exact ⟨u, ⟨hp, hu⟩, rfl⟩
  have h := cone_radial_integral_on_patch hM (P i) hTm inter_subset_right hK hg
    (fun r hr p hp => heq r hr p (hsub i (htImage ▸ hp)))
  rwa [htImage] at h

private theorem spherical_flux (M : Set Ambient) (η : M → Ambient) (Ω : Set Ambient)
    (hM : IsClosedEmbeddedSurface M) (hη : IsUnitNormal η) (hΩ : IsOutwardComponent η Ω)
    (q : Sphere) (hq : (q : Ambient) ∉ M ∪ Ω) :
    (∫ p, c η (-(q : Ambient)) p ∂surfaceArea M) =
      ∫ x in liftSet Ω, (potentialKernel x q - 2) ∂sphericalVolume := by
  classical
  obtain ⟨F, hF, hFK, hF0, hFboundary, hFdiv⟩ := flux_cutoff_field hM hη hΩ q hq
  obtain ⟨hKint, hdiv⟩ := cone_divergence hM hη hΩ hF hFK hF0
  let g := Function.extend (Subtype.val : M → Ambient) (c η (-(q : Ambient))) 0
  have hgc (p : M) : g p = c η (-(q : Ambient)) p := Subtype.val_injective.extend_apply _ _ _
  have hc : Continuous (c η (-(q : Ambient))) := by
    have hq1 : ‖(q : Ambient)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using q.prop
    refine Continuous.div (hη.1.inner continuous_const)
      (continuous_const.add (continuous_subtype_val.inner continuous_const)) ?_
    intro p
    have hp1 : ‖(p : Ambient)‖ = 1 := by
      simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hM.2.2.1 p.prop
    have hn : (p : Ambient) ≠ q := fun h => hq (Or.inl (h ▸ p.prop))
    have ha := angleCoord_unit_ne_one hq1 hp1 hn
    simpa only [angleCoord, hp1, inv_one, mul_one, inner_neg_right, ← sub_eq_add_neg,
      real_inner_comm (p : Ambient) (q : Ambient)] using sub_ne_zero.mpr ha.symm
  have hMmeas := hM.1.isClosed.measurableSet
  have hEmb := MeasurableEmbedding.subtype_coe hMmeas
  have hgm : Measurable g := hEmb.measurable_extend hc.measurable measurable_const
  have hmap : Measure.map (Subtype.val : M → Ambient) (surfaceArea M) =
      (μHE[2] : Measure Ambient).restrict M := by
    unfold surfaceArea
    simpa only [Subtype.range_coe] using
      (isometry_subtype_coe (s := M)).map_euclideanHausdorffMeasure (d := 2)
  have hArea : (surfaceArea M) univ < ⊤ := by
    obtain ⟨_, _, _, _, _, _, _, hfinite⟩ := finite_surface_partition hM
    have hm := Measure.map_apply (μ := surfaceArea M)
      (f := (Subtype.val : M → Ambient)) measurable_subtype_coe MeasurableSet.univ
    rw [hmap, Measure.restrict_apply_univ, preimage_univ] at hm
    exact hm ▸ hfinite
  letI : IsFiniteMeasure (surfaceArea M) := ⟨hArea⟩
  letI : CompactSpace M := isCompact_iff_compactSpace.mp hM.1
  have hci : Integrable (c η (-(q : Ambient))) (surfaceArea M) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact (integrable_const C).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun p => hC p (mem_univ p))
  have hgi : IntegrableOn g M (μHE[2] : Measure Ambient) := by
    rw [IntegrableOn, ← hmap, hEmb.integrable_map_iff]
    have he : g ∘ (Subtype.val : M → Ambient) = c η (-(q : Ambient)) := funext hgc
    rwa [he]
  have hbridge : (∫ p in M, g p ∂(μHE[2] : Measure Ambient)) =
      ∫ p, c η (-(q : Ambient)) p ∂surfaceArea M := by
    rw [← hmap, hEmb.integral_map]
    exact integral_congr_ae (Eventually.of_forall hgc)
  have hrad := cone_radial_integral hM (coneFlux_measurable hM hη hF.continuous) hgm hKint hgi
    (fun r hr p hp => by simpa only [hgc (⟨p,hp⟩ : M)] using hFboundary r hr ⟨p,hp⟩)
  rw [hbridge, ← hdiv, hFdiv] at hrad
  exact (mul_right_cancel₀ radialBump_integral_pos.ne' hrad).symm

private theorem exterior_nonempty (M : Set Ambient) (η : M → Ambient) (Ω : Set Ambient)
    (hM : IsClosedEmbeddedSurface M) (hΩ : IsOutwardComponent η Ω) :
    (liftSet (M ∪ Ω)ᶜ).Nonempty := by
  obtain ⟨p, hp⟩ := hM.2.1
  obtain ⟨ε, hε, hArc⟩ := hΩ.2 ⟨p, hp⟩
  obtain ⟨_, h⟩ := hArc (ε / 2) ⟨by linarith, by linarith⟩
  exact ⟨⟨_, h.1⟩, h.2⟩

section
variable {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [CompactSpace X] [Fintype ι] {μ : Measure X}

private theorem weighted_continuous_integrable {w f : X → ℝ} (hw : Integrable w μ)
    (hf : Continuous f) : Integrable (fun x => w x * f x) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hf.norm.continuousOn
  exact hw.mul_bdd hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC ⟨x, Set.mem_univ _, rfl⟩)

private theorem integral_power_energy (f : X → ι → ℝ)
    (hf : ∀ i, Continuous (fun x => f x i)) {w : X → ℝ} (hw : Integrable w μ)
    (n : ℕ) :
    0 ≤ ∫ x, ∫ y, w x * w y * (∑ i, f x i * f y i)^n ∂μ ∂μ := by
  classical
  let m (p : Fin n → ι) (x : X) : ℝ := w x * ∏ j, f x (p j)
  have hm : ∀ p, Integrable (m p) μ := fun p =>
    weighted_continuous_integrable hw (continuous_finset_prod _ fun j _ => hf (p j))
  have h (x y : X) :
      w x * w y * (∑ i, f x i * f y i)^n = ∑ p : Fin n → ι, m p x * m p y := by
    rw [Fintype.sum_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.prod_mul_distrib]
    dsimp [m]
    ring
  simp_rw [h]
  have hi (x : X) :
      (∫ y, ∑ p, m p x * m p y ∂μ) = ∑ p, m p x * ∫ y, m p y ∂μ := by
    rw [integral_finset_sum]
    · simp_rw [integral_const_mul]
    · exact fun p _ => (hm p).const_mul _
  simp_rw [hi]
  rw [integral_finset_sum]
  · simp_rw [integral_mul_const]
    exact Finset.sum_nonneg fun p _ => mul_self_nonneg _
  · exact fun p _ => (hm p).mul_const _

end

private noncomputable def weightedField (w : ℝ → ℝ) (q y : Ambient) : Ambient :=
  w (angleCoord q y) • (angleCoord q y • y - ‖y‖ • q)

private theorem weightedField_derivative {w : ℝ → ℝ} (q : Ambient) (hq : ‖q‖ = 1)
    {y : Ambient} (hy : y ≠ 0) (hw : DifferentiableAt ℝ w (angleCoord q y)) :
    DifferentiableAt ℝ (weightedField w q) y ∧
      divergence (weightedField w q) y =
        3 * angleCoord q y * w (angleCoord q y) -
          (1 - angleCoord q y ^ 2) * deriv w (angleCoord q y) := by
  let r := ‖y‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hy
  let a := angleCoord q y
  let R : Ambient →L[ℝ] ℝ := r⁻¹ • innerSL ℝ y
  let A : Ambient →L[ℝ] ℝ :=
    r⁻¹ • innerSL ℝ q + ⟪q, y⟫_ℝ • (-(r ^ 2)⁻¹ • R)
  have hR : HasFDerivAt (fun x : Ambient => ‖x‖) R y := norm_derivative hy
  have hA : HasFDerivAt (angleCoord q) A y := by
    have hInv := (hasDerivAt_inv hr).comp_hasFDerivAt y hR
    have h := (innerSL ℝ q).hasFDerivAt.mul hInv
    have hEq : A = ((innerSL ℝ q) y) • (-(r ^ 2)⁻¹ • R) + r⁻¹ • innerSL ℝ q := by
      simp only [A, innerSL_apply_apply]
      exact add_comm _ _
    rw [hEq]
    exact h
  let N := fun z : Ambient => angleCoord q z • z - ‖z‖ • q
  have hN : HasFDerivAt N (a • ContinuousLinearMap.id ℝ Ambient + A.smulRight y -
      R.smulRight q) y :=
    (hA.smul (hasFDerivAt_id y)).sub (hR.smul_const q)
  have hInv := hw.hasDerivAt.comp_hasFDerivAt y hA
  have hF := hInv.smul hN
  change DifferentiableAt ℝ (weightedField w q) y ∧ _ 
  refine ⟨hF.differentiableAt, ?_⟩
  have hyTrace : R y = r := by
    change r⁻¹ * ⟪y, y⟫_ℝ = r
    rw [real_inner_self_eq_norm_sq, ← show r = ‖y‖ from rfl]
    field_simp
  have hqTrace : R q = a := by simp [a, angleCoord, R, r, real_inner_comm, mul_comm]
  have hAy : A y = 0 := by
    simp only [A, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, smul_eq_mul, hyTrace]
    field_simp
    <;> ring
  have hAq : A q = (1 - a ^ 2) / r := by
    simp only [A, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, smul_eq_mul, hqTrace, real_inner_self_eq_norm_sq, hq, one_pow, mul_one]
    dsimp [a, angleCoord]
    field_simp
    <;> ring
  have hAN : A (N y) = -(1 - a ^ 2) := by
    change A (a • y - r • q) = _
    simp only [map_sub, map_smul, hyTrace, hAy, hAq, smul_eq_mul]
    field_simp
    <;> ring
  have hderiv :
      fderiv ℝ (weightedField w q) y =
        w a • (a • ContinuousLinearMap.id ℝ Ambient + A.smulRight y - R.smulRight q) +
          deriv w a • A.smulRight (N y) := by
    rw [show fderiv ℝ (weightedField w q) y = _ from hF.fderiv]
    ext v
    simp [a, N, ContinuousLinearMap.smulRight_apply]
    <;> ring
  rw [divergence, hderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_smul,
    show (ContinuousLinearMap.id ℝ Ambient).toLinearMap = LinearMap.id from rfl, map_add, map_sub,
    map_smul, LinearMap.trace_id, LinearMap.trace_smulRight, smul_eq_mul, hAy, hqTrace, hAN]
  have ht (L : Ambient →L[ℝ] ℝ) (v : Ambient) :
      LinearMap.trace ℝ Ambient (L.smulRight v).toLinearMap = L v :=
    LinearMap.trace_smulRight L.toLinearMap v
  rw [ht, ht, ht, hAy, hqTrace, hAN]
  have hdim : (Module.finrank ℝ Ambient : ℝ) = 4 := by simp
  rw [hdim]
  change w a * (a * 4 + 0 - a) + deriv w a * -(1 - a ^ 2) = _
  ring

private theorem weightedField_tangent (w : ℝ → ℝ) (q y : Ambient) : ⟪y, weightedField w q y⟫_ℝ = 0 := by
  by_cases hy : y = 0
  · simp [hy, weightedField]
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  simp only [weightedField, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
  have h : ⟪q, y⟫_ℝ * ‖y‖⁻¹ * ‖y‖ ^ 2 - ‖y‖ * ⟪q, y⟫_ℝ = 0 := by
    field_simp
    <;> ring
  change w (angleCoord q y) * _ = 0
  exact mul_eq_zero_of_right _ (by simpa only [angleCoord, real_inner_comm y q] using h)

private theorem weighted_divergence_radial_cutoff {q y : Ambient} {ρ w : ℝ → ℝ}
    (hq : ‖q‖ = 1) (hy : y ≠ 0) (hw : DifferentiableAt ℝ w (angleCoord q y))
    (hρ : DifferentiableAt ℝ ρ ‖y‖) :
    divergence (fun z => ρ ‖z‖ • weightedField w q z) y =
      ρ ‖y‖ * (3 * angleCoord q y * w (angleCoord q y) -
        (1 - angleCoord q y ^ 2) * deriv w (angleCoord q y)) := by
  have hnorm := norm_derivative hy
  have hF := weightedField_derivative q hq hy hw
  have h := (hρ.hasFDerivAt.comp y hnorm).smul hF.1.hasFDerivAt
  have hd : fderiv ℝ (fun z => ρ ‖z‖ • weightedField w q z) y = _ := h.fderiv
  rw [divergence, hd, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, smul_eq_mul]
  rw [show ∀ (L : Ambient →L[ℝ] ℝ) (v : Ambient),
    LinearMap.trace ℝ Ambient (L.smulRight v).toLinearMap = L v from
      fun L v => LinearMap.trace_smulRight L.toLinearMap v]
  change ρ ‖y‖ * divergence (weightedField w q) y +
    ((fderiv ℝ ρ ‖y‖).comp (‖y‖⁻¹ • innerSL ℝ y)) (weightedField w q y) = _
  rw [hF.2]
  simp [weightedField_tangent]

private theorem angleCoord_unit (q x : Sphere) :
    angleCoord q x = ⟪(q : Ambient), (x : Ambient)⟫_ℝ := by
  have hx : ‖(x : Ambient)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.property
  simp [angleCoord, hx]

private theorem angular_divergence_zero (q : Sphere) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    (∫ x : Sphere, (3 * angleCoord q x * w (angleCoord q x) -
      (1 - angleCoord q x ^ 2) * deriv w (angleCoord q x)) ∂sphericalVolume) = 0 := by
  let F : Ambient → Ambient := fun y => radialBump ‖y‖ • weightedField w q y
  have hF : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.mpr fun y => by
    by_cases hy : y = 0
    · subst y
      apply (contDiffAt_const (c := (0 : Ambient))).congr_of_eventuallyEq
      filter_upwards [radialBump_zero_near_origin] with z hz
      change radialBump ‖z‖ = 0 at hz
      simp [F, hz]
    · have hn : ContDiffAt ℝ 1 (fun x : Ambient => ‖x‖) y := contDiffAt_norm ℝ hy
      have ha : ContDiffAt ℝ 1 (angleCoord q) y :=
        (innerSL ℝ (q : Ambient)).contDiff.contDiffAt.mul (hn.inv (norm_ne_zero_iff.mpr hy))
      exact (radialBump.contDiff.contDiffAt.comp y hn).smul
        ((hw.contDiffAt.comp y ha).smul
          ((ha.smul contDiffAt_id).sub (hn.smul contDiffAt_const)))
  have hk : HasCompactSupport F := by
    apply (isCompact_closedBall (0 : Ambient) (3/2)).of_isClosed_subset (isClosed_tsupport F)
    apply (tsupport_smul_subset_left (fun y : Ambient => radialBump ‖y‖) _).trans
    exact radialBump_norm_support
  have hq : ‖(q : Ambient)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using q.property
  have hh := integral_divergence_zero hF hk
  rw [polar_radial_integral radialBump _ _ (fun p r hr => ?_)] at hh
  · exact (mul_eq_zero.mp hh).resolve_right radialBump_integral_pos.ne'
  · have hp : ‖(p : Ambient)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using p.property
    have hy : r • (p : Ambient) ≠ 0 :=
      norm_ne_zero_iff.mp (by simp [norm_smul, hp, hr.ne'])
    rw [show F = (fun z => radialBump ‖z‖ • weightedField w q z) from rfl,
      weighted_divergence_radial_cutoff hq hy (hw.differentiable one_ne_zero _) (radialBump.contDiff.differentiable one_ne_zero _),
      angleCoord_smul _ _ hr, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hp, mul_one, mul_comm]

private noncomputable def baseKernel (x q : Sphere) : ℝ :=
  (1 + ⟪(q : Ambient), (x : Ambient)⟫_ℝ) / 2

private theorem sphere_norm (x : Sphere) : ‖(x : Ambient)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property

private theorem baseKernel_nonneg (x q : Sphere) : 0 ≤ baseKernel x q := by
  have h := neg_one_le_real_inner_of_norm_eq_one (sphere_norm q) (sphere_norm x)
  unfold baseKernel
  linarith

private theorem baseKernel_lt_one {x q : Sphere} (h : x ≠ q) : baseKernel x q < 1 := by
  have hp : 0 < ‖(q : Ambient) - (x : Ambient)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun he => h (Subtype.ext he.symm)))
  rw [norm_sub_sq_real, sphere_norm q, sphere_norm x] at hp
  unfold baseKernel
  linarith

private theorem baseKernel_continuous : Continuous (fun z : Sphere × Sphere => baseKernel z.1 z.2) :=
  (continuous_const.add
    ((continuous_subtype_val.comp continuous_snd).inner (continuous_subtype_val.comp continuous_fst)))
      |>.div_const _

private theorem baseKernel_row (q : Sphere) :
    Continuous (fun x => baseKernel x q) :=
  baseKernel_continuous.comp (continuous_id.prodMk continuous_const)

private noncomputable def moment (n : ℕ) (q : Sphere) : ℝ :=
  ∫ x, baseKernel x q ^ n ∂sphericalVolume

private theorem moment_recurrence (n : ℕ) (q : Sphere) :
    (2 * (n : ℝ) + 6) * moment (n+1) q = (2 * (n : ℝ) + 3) * moment n q := by
  let w (a : ℝ) := ((1 + a) / 2) ^ n
  have hw : ContDiff ℝ 1 w := ((contDiff_const.add contDiff_id).div_const _).pow _
  have h := angular_divergence_zero q hw
  have hd (a : ℝ) : deriv w a = (n : ℝ) * ((1+a)/2)^(n-1) / 2 := by
    have hd := (((hasDerivAt_id a).const_add 1).div_const 2).pow n
    change HasDerivAt w _ a at hd
    rw [hd.deriv]
    simp only [id_eq, div_eq_mul_inv, one_mul]
  have he (x : Sphere) :
      (3 * angleCoord q x * w (angleCoord q x) -
        (1 - angleCoord q x ^ 2) * deriv w (angleCoord q x)) =
      (2 * (n : ℝ) + 6) * baseKernel x q ^ (n+1) -
        (2 * (n : ℝ) + 3) * baseKernel x q ^ n := by
    rw [hd, angleCoord_unit]
    let a := ⟪(q : Ambient), (x : Ambient)⟫_ℝ
    change 3 * a * ((1+a)/2)^n - (1-a^2) * ((n:ℝ)*((1+a)/2)^(n-1)/2)
      = (2*(n:ℝ)+6)*((1+a)/2)^(n+1) - (2*(n:ℝ)+3)*((1+a)/2)^n
    cases n with
    | zero => norm_num; ring
    | succ n =>
      rw [Nat.add_sub_cancel, pow_succ ((1+a)/2) (n+1), pow_succ ((1+a)/2) n]
      push_cast
      ring
  simp_rw [he] at h
  rw [integral_sub, integral_const_mul, integral_const_mul, sub_eq_zero] at h
  · exact h
  · exact ((baseKernel_row q).pow _ |>.const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((baseKernel_row q).pow _ |>.const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem moment_constant (n : ℕ) (q q' : Sphere) : moment n q = moment n q' := by
  induction n with
  | zero => simp [moment]
  | succ n ih =>
    have h := moment_recurrence n q
    have h' := moment_recurrence n q'
    rw [ih] at h
    exact mul_left_cancel₀ (by positivity : (2 * (n : ℝ) + 6) ≠ 0) (h.trans h'.symm)

private noncomputable def truncatedKernel (n : ℕ) (x q : Sphere) : ℝ :=
  ∑ j ∈ Finset.range n, (1/2 : ℝ) * baseKernel x q ^ j

private theorem truncatedKernel_continuous (n : ℕ) :
    Continuous (fun z : Sphere × Sphere => truncatedKernel n z.1 z.2) :=
  continuous_finset_sum _ fun j _ => (baseKernel_continuous.pow j).const_mul _

private theorem truncatedKernel_nonneg (n : ℕ) (x q : Sphere) : 0 ≤ truncatedKernel n x q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (pow_nonneg (baseKernel_nonneg x q) _)

private theorem truncatedKernel_symm (n : ℕ) (x q : Sphere) :
    truncatedKernel n x q = truncatedKernel n q x := by
  simp only [truncatedKernel, baseKernel]
  rw [real_inner_comm (q : Ambient) (x : Ambient)]

private theorem truncatedKernel_row (n : ℕ) (q : Sphere) :
    (∫ x, truncatedKernel n x q ∂sphericalVolume) =
      2 * sphericalVolume.real univ - (n + 2) * moment n q := by
  induction n with
  | zero => simp [truncatedKernel, moment, integral_const, Measure.real]
  | succ n ih =>
    have hi : Integrable (fun x => truncatedKernel n x q) sphericalVolume :=
      ((truncatedKernel_continuous n).comp (continuous_id.prodMk continuous_const))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hj : Integrable (fun x => (1/2 : ℝ) * baseKernel x q ^ n) sphericalVolume :=
      ((baseKernel_row q).pow n |>.const_mul _)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [truncatedKernel, Finset.sum_range_succ] at ⊢
    change (∫ x, truncatedKernel n x q + (1/2 : ℝ) * baseKernel x q ^ n ∂sphericalVolume) = _
    rw [integral_add hi hj, integral_const_mul, ih]
    change 2 * sphericalVolume.real univ - ((n : ℝ)+2) * moment n q
      + (1/2 : ℝ) * moment n q = _
    push_cast
    linarith only [moment_recurrence n q]

private theorem truncatedKernel_row_le (n : ℕ) (q : Sphere) :
    (∫ x, truncatedKernel n x q ∂sphericalVolume) ≤ 2 * sphericalVolume.real univ := by
  rw [truncatedKernel_row]
  exact sub_le_self _ (mul_nonneg (by positivity) (integral_nonneg fun x => pow_nonneg (baseKernel_nonneg x q) _))

private theorem truncatedKernel_energy (n : ℕ) {w : Sphere → ℝ}
    (hw : Integrable w sphericalVolume) :
    0 ≤ ∫ x, ∫ y, w x * w y * truncatedKernel n x y ∂sphericalVolume ∂sphericalVolume := by
  classical
  let b := stdOrthonormalBasis ℝ Ambient
  let f (x : Sphere) (i : Option (Fin (finrank ℝ Ambient))) : ℝ :=
    i.elim 1 (fun j => ⟪b j, (x : Ambient)⟫_ℝ)
  have hf : ∀ i, Continuous (fun x => f x i) := by
    intro i
    cases i with
    | none => exact continuous_const
    | some j => exact continuous_const.inner continuous_subtype_val
  have he (x y : Sphere) : baseKernel x y = (1/2 : ℝ) * ∑ i, f x i * f y i := by
    rw [Fintype.sum_option]
    change (1+⟪(y : Ambient), (x : Ambient)⟫_ℝ)/2 =
      (1/2 : ℝ) * (1*1 + ∑ i, ⟪b i, (x : Ambient)⟫_ℝ * ⟪b i, (y : Ambient)⟫_ℝ)
    have hs : (∑ i, ⟪b i, (x : Ambient)⟫_ℝ * ⟪b i, (y : Ambient)⟫_ℝ) =
        ⟪(y : Ambient), (x : Ambient)⟫_ℝ := by
      calc
        _ = ∑ i, ⟪(x : Ambient), b i⟫_ℝ * ⟪b i, (y : Ambient)⟫_ℝ :=
          Finset.sum_congr rfl fun i _ => congrArg (· * _) (real_inner_comm (x : Ambient) (b i))
        _ = ⟪(x : Ambient), (y : Ambient)⟫_ℝ := b.sum_inner_mul_inner _ _
        _ = _ := real_inner_comm (y : Ambient) (x : Ambient)
    rw [hs]
    ring
  have hi (j : ℕ) :
      Integrable (fun x => ∫ y, w x * w y * ((1/2 : ℝ) * baseKernel x y ^ j) ∂sphericalVolume)
        sphericalVolume :=
    (weighted_continuous_integrable (hw.mul_prod hw)
      (((baseKernel_continuous.pow j).const_mul _))).integral_prod_left
  have hj (x : Sphere) (j : ℕ) :
      Integrable (fun y => w x * w y * ((1/2 : ℝ) * baseKernel x y ^ j)) sphericalVolume :=
    weighted_continuous_integrable (hw.const_mul _)
      (((baseKernel_continuous.comp (continuous_const.prodMk continuous_id)).pow j).const_mul _)
  unfold truncatedKernel
  simp_rw [Finset.mul_sum]
  simp_rw [integral_finset_sum _ (fun j _ => hj _ j)]
  rw [integral_finset_sum _ (fun j _ => hi j)]
  apply Finset.sum_nonneg
  intro j hj
  simp_rw [he, mul_pow]
  have hfactor (x y : Sphere) :
      w x * w y * ((1/2 : ℝ) * ((1/2 : ℝ)^j * (∑ i, f x i * f y i)^j)) =
      (1/2 : ℝ)^ (j+1) * (w x * w y * (∑ i, f x i * f y i)^j) := by
    rw [pow_succ]
    ring
  simp_rw [hfactor, integral_const_mul]
  exact mul_nonneg (by positivity) (integral_power_energy f hf hw j)

private theorem integral_centered_weight {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : Set X} (hE : MeasurableSet E) (b : ℝ) {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x, (E.indicator (fun _ => (1 : ℝ)) x - b) * f x ∂μ) =
      (∫ x in E, f x ∂μ) - b * ∫ x, f x ∂μ := by
  have he (x : X) : (E.indicator (fun _ => (1 : ℝ)) x - b) * f x =
      E.indicator f x - b * f x := by
    by_cases hx : x ∈ E <;> simp [hx, sub_mul]
  simp_rw [he]
  rw [integral_sub (hf.indicator hE) (hf.const_mul _), integral_indicator hE, integral_const_mul]

set_option maxHeartbeats 1500000 in
private theorem kernel_mixed {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {K : X → X → ℝ}
    (hc : Continuous (fun z : X × X => K z.2 z.1))
    (hsym : ∀ x y, K x y = K y x) (hnonneg : ∀ x y, 0 ≤ K x y)
    (henergy : ∀ {w : X → ℝ}, Integrable w μ →
      0 ≤ ∫ x, ∫ y, w x * w y * K x y ∂μ ∂μ)
    {R : ℝ} (hrow : ∀ x, (∫ y, K y x ∂μ) = R) (hR : R ≤ 2 * μ.real univ)
    {E U : Set X} (hE : MeasurableSet E) (hU : MeasurableSet U) (hEU : Disjoint E U)
    (hp : 0 < μ E) (hvol : μ.real E + μ.real U = μ.real univ) :
    (∫ q in E, ∫ x in U, K x q ∂μ ∂μ) ≤ (2 * μ.real U) * μ.real E := by
  let b := μ.real E / μ.real univ
  let w (x : X) := E.indicator (fun _ => (1 : ℝ)) x - b
  let A (x : X) := ∫ y in E, K y x ∂μ
  let B (x : X) := ∫ y in U, K y x ∂μ
  have hμ : 0 < μ.real univ := ENNReal.toReal_pos
    (ne_of_gt (hp.trans_le (measure_mono (Set.subset_univ _)))) (measure_ne_top _ _)
  have hb : b * μ.real univ = μ.real E := div_mul_cancel₀ _ hμ.ne'
  have hrowi (x : X) : Integrable (fun y => K y x) μ :=
    (hc.comp (continuous_const.prodMk continuous_id))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprod (s t : Set X) :
      Integrable (fun z : X × X => K z.2 z.1) ((μ.restrict s).prod (μ.restrict t)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA : Integrable A μ := by
    simpa only [Measure.restrict_univ] using (hprod univ E).integral_prod_left
  have hB : Integrable B μ := by
    simpa only [Measure.restrict_univ] using (hprod univ U).integral_prod_left
  have hAfull : ∫ x, A x ∂μ = μ.real E * R := by
    have hi := hprod univ E
    rw [Measure.restrict_univ] at hi
    calc
      _ = ∫ y in E, ∫ x, K y x ∂μ ∂μ := integral_integral_swap hi
      _ = _ := by
        have h (y : X) : (∫ x, K y x ∂μ) = R := by simp_rw [hsym y, hrow]
        simp_rw [h, setIntegral_const, smul_eq_mul]
  have hw : Integrable w μ :=
    ((integrable_const (1 : ℝ)).indicator hE).sub (integrable_const b)
  have he : 0 ≤ ∫ x, w x * (A x - b * R) ∂μ := by
    have hn := henergy hw
    have heq (x : X) : (∫ y, w x * w y * K x y ∂μ) = w x * (A x - b * R) := by
      simp_rw [mul_assoc, hsym x, integral_const_mul]
      rw [integral_centered_weight hE b (hrowi x), hrow]
    simpa only [heq] using hn
  change 0 ≤ ∫ x, (E.indicator (fun _ => (1 : ℝ)) x - b) * (A x - b * R) ∂μ at he
  have hAi : Integrable (fun x => A x - b * R) μ := hA.sub (integrable_const _)
  rw [integral_centered_weight hE b hAi] at he
  have hsub (s : Set X) : (∫ x in s, A x - b * R ∂μ) =
      (∫ x in s, A x ∂μ) - μ.real s * (b * R) := by
    rw [integral_sub hA.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul]
  have hzero : (∫ x, A x - b * R ∂μ) = 0 := by
    rw [integral_sub hA (integrable_const _), hAfull, integral_const, smul_eq_mul,
      ← mul_assoc, mul_comm (μ.real univ) b, hb, sub_self]
  rw [hsub E, hzero, mul_zero, sub_zero] at he
  have hsum (q : X) : A q + B q ≤ R := by
    have hEq := integral_add_compl hE (hrowi q)
    rw [hrow] at hEq
    have hBU : B q ≤ ∫ y in Eᶜ, K y q ∂μ :=
      setIntegral_mono_set (hrowi q).integrableOn
        (Eventually.of_forall fun x => hnonneg x q)
        (Eventually.of_forall fun x hx hxE => Set.disjoint_left.mp hEU hxE hx)
    exact (add_le_add le_rfl hBU).trans_eq hEq
  have hi : (∫ q in E, A q ∂μ) + (∫ q in E, B q ∂μ) ≤ μ.real E * R := by
    rw [← integral_add hA.integrableOn hB.integrableOn, ← smul_eq_mul, ← setIntegral_const]
    exact integral_mono (hA.integrableOn.add hB.integrableOn) (integrable_const _) hsum
  have hfac : 0 ≤ 1 - b := sub_nonneg.mpr
    ((div_le_one hμ).mpr (measureReal_mono (Set.subset_univ _)))
  have hAlo : μ.real E * (b * R) ≤ ∫ x in E, A x ∂μ := sub_nonneg.mp he
  have hcross : (∫ q in E, B q ∂μ) ≤ (1-b) * R * μ.real E := by
    nlinarith only [hi, hAlo]
  calc
    _ ≤ (1-b) * R * μ.real E := hcross
    _ ≤ (1-b) * (2 * μ.real univ) * μ.real E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hfac) measureReal_nonneg
    _ = 2 * (μ.real univ - μ.real E) * μ.real E := by
      calc
        _ = 2 * (μ.real univ - b * μ.real univ) * μ.real E := by ring
        _ = _ := by rw [hb]
    _ = _ := by
      rw [← hvol]
      ring

private theorem truncatedKernel_mixed (n : ℕ) {E U : Set Sphere}
    (hE : MeasurableSet E) (hU : MeasurableSet U) (hEU : Disjoint E U)
    (hp : 0 < sphericalVolume E) (q₀ : Sphere)
    (hvol : sphericalVolume.real E + sphericalVolume.real U = sphericalVolume.real univ) :
    (∫ q in E, ∫ x in U, truncatedKernel n x q ∂sphericalVolume ∂sphericalVolume) ≤
      (2 * sphericalVolume.real U) * sphericalVolume.real E := by
  refine kernel_mixed ((truncatedKernel_continuous n).comp continuous_swap)
    (truncatedKernel_symm n) (truncatedKernel_nonneg n) (truncatedKernel_energy n)
    (R := ∫ x, truncatedKernel n x q₀ ∂sphericalVolume) ?_ (truncatedKernel_row_le n q₀)
    hE hU hEU hp hvol
  intro x
  rw [truncatedKernel_row, truncatedKernel_row, moment_constant n x q₀]

private theorem truncatedKernel_mono (x q : Sphere) : Monotone (fun n => truncatedKernel n x q) :=
  monotone_nat_of_le_succ fun n => by
    rw [show truncatedKernel (n+1) x q = truncatedKernel n x q +
      (1/2 : ℝ) * baseKernel x q ^ n from Finset.sum_range_succ _ _]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (pow_nonneg (baseKernel_nonneg x q) _))

private theorem kernel_iSup {x q : Sphere} (h : x ≠ q) :
    (⨆ n, ENNReal.ofReal (truncatedKernel n x q)) = ENNReal.ofReal (potentialKernel x q) := by
  have ht := (hasSum_geometric_of_lt_one (baseKernel_nonneg x q) (baseKernel_lt_one h)).mul_left (1/2 : ℝ)
  have he : (1/2 : ℝ) * (1 - baseKernel x q)⁻¹ = potentialKernel x q := by
    rw [potentialKernel, real_inner_comm (q : Ambient) (x : Ambient), baseKernel]
    have hh : 1 - (1 + ⟪(q : Ambient), (x : Ambient)⟫_ℝ) / 2 =
        (1 - ⟪(q : Ambient), (x : Ambient)⟫_ℝ) / 2 := by ring
    rw [hh, inv_div]
    ring
  apply iSup_eq_of_tendsto (fun a b hab => ENNReal.ofReal_le_ofReal (truncatedKernel_mono x q hab))
  rw [← he]
  exact (ENNReal.continuous_ofReal.tendsto _).comp ht.tendsto_sum_nat

private theorem kernel_measurable :
    Measurable (fun z : Sphere × Sphere => ENNReal.ofReal (potentialKernel z.2 z.1)) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_const.sub
      ((continuous_subtype_val.comp continuous_snd).inner
        (continuous_subtype_val.comp continuous_fst))).measurable.inv)

set_option maxHeartbeats 1500000 in
private theorem average_limit {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {K : X → X → ℝ}
    {Kn : ℕ → X → X → ℝ} {E U : Set X}
    (hE : MeasurableSet E) (hU : MeasurableSet U) (hEU : Disjoint E U) (hEp : 0 < μ E)
    (hK : Measurable (fun z : X × X => ENNReal.ofReal (K z.2 z.1)))
    (hKn : ∀ n, Continuous (fun z : X × X => Kn n z.1 z.2))
    (hKnpos : ∀ n x q, 0 ≤ Kn n x q) (hKpos : ∀ x q, 0 ≤ K x q)
    (hmono : ∀ x q, Monotone (fun n => Kn n x q))
    (hlim : ∀ {x q}, x ≠ q → (⨆ n, ENNReal.ofReal (Kn n x q)) = ENNReal.ofReal (K x q))
    (hmix : ∀ n, (∫ q in E, ∫ x in U, Kn n x q ∂μ ∂μ) ≤ (2 * μ.real U) * μ.real E) :
    ∃ q ∈ E, (∫ x in U, (K x q - 2) ∂μ) ≤ 0 := by
  let J (q : X) := ∫⁻ x in U, ENNReal.ofReal (K x q) ∂μ
  let Jn (n : ℕ) (q : X) := ∫⁻ x in U, ENNReal.ofReal (Kn n x q) ∂μ
  let B := ENNReal.ofReal (2 * μ.real U)
  have hJ : Measurable J := hK.lintegral_prod_right' (ν := μ.restrict U)
  have hJn (n : ℕ) : Measurable (Jn n) :=
    (ENNReal.continuous_ofReal.comp ((hKn n).comp continuous_swap)).measurable.lintegral_prod_right'
  have hm (n m : ℕ) (hnm : n ≤ m) (q : X) : Jn n q ≤ Jn m q :=
    lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hmono x q hnm)
  have hq (q : X) (hq : q ∈ E) : J q = ⨆ n, Jn n q := by
    unfold J Jn
    have hM (n : ℕ) : Measurable (fun x => ENNReal.ofReal (Kn n x q)) :=
      (ENNReal.continuous_ofReal.comp ((hKn n).comp
        (continuous_id.prodMk continuous_const))).measurable
    rw [← lintegral_iSup (μ := μ.restrict U) hM
      (fun n m hnm x => ENNReal.ofReal_le_ofReal (hmono x q hnm))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hU] with x hx
    have hne : x ≠ q := fun he => Set.disjoint_left.mp hEU hq (he ▸ hx)
    exact (hlim hne).symm
  have hB (n : ℕ) : (∫⁻ q in E, Jn n q ∂μ) ≤ B * μ E := by
    let f (q : X) := ∫ x in U, Kn n x q ∂μ
    have hfi : Integrable f (μ.restrict E) :=
      (((hKn n).comp continuous_swap).integrable_of_hasCompactSupport
        (μ := (μ.restrict E).prod (μ.restrict U)) (HasCompactSupport.of_compactSpace _)).integral_prod_left
    have hf₁ : ∀ q, Jn n q = ENNReal.ofReal (f q) := by
      intro q
      symm
      have hc : Continuous (fun x => Kn n x q) :=
        (hKn n).comp (continuous_id.prodMk continuous_const)
      exact ofReal_integral_eq_lintegral_ofReal
        (hc.integrable_of_hasCompactSupport (μ := μ.restrict U) (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun x => hKnpos n x q)
    simp_rw [hf₁]
    rw [← ofReal_integral_eq_lintegral_ofReal hfi
      (Eventually.of_forall fun q => integral_nonneg fun x => hKnpos n x q)]
    have hh := ENNReal.ofReal_le_ofReal (hmix n)
    rw [ENNReal.ofReal_mul (show 0 ≤ 2 * μ.real U by positivity),
      show μ.real E = (μ E).toReal from rfl, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
    exact hh
  have hbelow : (∫⁻ q in E, J q ∂μ) ≤ B * μ E := by
    calc
      _ = ∫⁻ q in E, ⨆ n, Jn n q ∂μ :=
        lintegral_congr_ae ((ae_restrict_iff' hE).mpr (Eventually.of_forall hq))
      _ = ⨆ n, ∫⁻ q in E, Jn n q ∂μ := lintegral_iSup hJn hm
      _ ≤ _ := iSup_le hB
  by_contra! hn
  have ht (q : X) (hq : q ∈ E) : B < J q := by
    have hi : Integrable (fun x => K x q - 2) (μ.restrict U) := by
      by_contra hi
      exact (hn q hq).ne' (integral_undef hi)
    have hi' : Integrable (fun x => K x q) (μ.restrict U) := by
      have hh := hi.add (integrable_const (2 : ℝ))
      change Integrable (fun x => K x q - 2 + 2) (μ.restrict U) at hh
      simpa only [sub_add_cancel] using hh
    change B < ∫⁻ x in U, ENNReal.ofReal (K x q) ∂μ
    rw [← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun x => hKpos x q)]
    have hlt := hn q hq
    change 0 < ∫ x in U, K x q - 2 ∂μ at hlt
    rw [integral_sub hi' (integrable_const _), setIntegral_const, smul_eq_mul] at hlt
    change ENNReal.ofReal (2 * μ.real U) < _
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr (by linarith)
  have hs := setLIntegral_strict_mono hE hEp.ne' hJ
    (f := fun _ => B) (by
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (Eventually.of_forall ht)
  rw [setLIntegral_const] at hs
  exact hs.not_ge hbelow

private theorem average_kernel {E U : Set Sphere} (hE : MeasurableSet E) (hU : MeasurableSet U)
    (hEU : Disjoint E U) (hvol : sphericalVolume.real E + sphericalVolume.real U = sphericalVolume.real univ)
    (hEp : 0 < sphericalVolume E) (q₀ : Sphere) :
    ∃ q ∈ E, (∫ x in U, (potentialKernel x q - 2) ∂sphericalVolume) ≤ 0 := by
  refine average_limit hE hU hEU hEp kernel_measurable truncatedKernel_continuous
    truncatedKernel_nonneg ?_ truncatedKernel_mono kernel_iSup
    (fun n => truncatedKernel_mixed n hE hU hEU hEp q₀ hvol)
  intro x q
  unfold potentialKernel
  have h := real_inner_le_norm (x : Ambient) (q : Ambient)
  rw [sphere_norm x, sphere_norm q, one_mul] at h
  exact inv_nonneg.mpr (sub_nonneg.mpr h)

/- The estimate follows by averaging over the exterior E. The full-sphere
row integral of K is 2 times the sphere volume. The centered measure
ν = 1_E σ - (σ E / σ univ) σ has nonnegative K-energy. Expand
K(x,q) = (1/2) ∑ n, ((1 + ⟪x,q⟫_ℝ) / 2)^n off the diagonal.
The power kernels have nonnegative energy by expansion as sums of squares
of coordinate moments. The estimate of mixed energy is
∫_E ∫_Ω K ≤ 2 σ E σ Ω. The surface is σ-null, and E is relatively open
with positive σ-measure. -/
private theorem exterior_average (M : Set Ambient) (η : M → Ambient) (Ω : Set Ambient)
    (hM : IsClosedEmbeddedSurface M) (hΩ : IsOutwardComponent η Ω) :
    ∃ q ∈ liftSet (M ∪ Ω)ᶜ,
      (∫ x in liftSet Ω, (potentialKernel x q - 2) ∂sphericalVolume) ≤ 0 := by
  let E := liftSet (M ∪ Ω)ᶜ
  let U := liftSet Ω
  let S := liftSet M
  have hE : MeasurableSet E := (exterior_open hM hΩ).measurableSet
  have hU : MeasurableSet U := (isOpen_region hM hΩ).measurableSet
  have hEU : Disjoint E U := Set.disjoint_left.mpr fun _ he hu => he (Or.inr hu)
  have hsub : Ω ⊆ unitSphere \ M := by
    obtain ⟨x, hx, he⟩ := hΩ.1
    rw [he]
    exact fun _ h => connectedComponentIn_subset _ _ h
  have hSU : Disjoint S U := Set.disjoint_left.mpr fun _ hs hu => (hsub hu).2 hs
  have hec : Eᶜ = S ∪ U := by
    ext q
    change (¬ ¬ ((q : Ambient) ∈ M ∨ (q : Ambient) ∈ Ω)) ↔ _
    exact not_not
  have hS : sphericalVolume.real S = 0 := by
    change (sphericalVolume (Subtype.val ⁻¹' M : Set Sphere)).toReal = 0
    rw [sphere_surface_null hM, ENNReal.toReal_zero]
  have hvol : sphericalVolume.real E + sphericalVolume.real U = sphericalVolume.real univ := by
    calc
      _ = sphericalVolume.real E + sphericalVolume.real Eᶜ := by
        rw [hec, measureReal_union hSU hU, hS, zero_add]
      _ = _ := measureReal_add_measureReal_compl hE
  obtain ⟨q₀, _⟩ := exterior_nonempty M η Ω hM hΩ
  exact average_kernel hE hU hEU hvol (exterior_positive hM hΩ) q₀

theorem OMA.solution : type_of% @OMA.S_mo_327448.main := by
  intro M hM hex
  obtain ⟨η, Ω, hη, hΩ⟩ := hex
  obtain ⟨q, hq, hflux⟩ := exterior_average M η Ω hM hΩ
  have hq' : (q : Ambient) ∉ M ∪ Ω := hq
  have hqM : (q : Ambient) ∉ M := fun hm => hq' (Or.inl hm)
  have hqΩ : (q : Ambient) ∉ Ω := fun ho => hq' (Or.inr ho)
  have hs : -(q : Ambient) ∈ unitSphere := by
    have hn : ‖(q : Ambient)‖ = 1 := by
      simpa only [unitSphere, Metric.mem_sphere, dist_zero_right] using q.property
    simpa only [unitSphere, Metric.mem_sphere, dist_zero_right, norm_neg] using hn
  refine ⟨-(q : Ambient), η, Ω, hs, hη, hΩ, ?_, ?_, ?_⟩
  · simpa only [neg_neg] using hqM
  · rwa [spherical_flux M η Ω hM hη hΩ q hq']
  · simpa only [neg_neg] using hqΩ
