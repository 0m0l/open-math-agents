import OMAStatements.S_mo_122407

open OMA.S_mo_122407
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

namespace OMA.P_mo_122407

noncomputable section

variable {n k : ℕ}

/-- Replace one coordinate by the level function. -/
def chart (u : Point n → ℝ) (i : Fin n) (x : Point n) : Point n :=
  fun j => if j = i then u x else x j

def chartLinear (i : Fin n) (L : Point n →L[ℝ] ℝ) : Point n →L[ℝ] Point n :=
  ContinuousLinearMap.pi fun j => if j = i then L else ContinuousLinearMap.proj j

lemma chart_strictDeriv {u : Point n → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n) (x : Point n) :
    HasStrictFDerivAt (chart u i) (chartLinear i (fderiv ℝ u x)) x := by
  apply hasStrictFDerivAt_pi.2
  intro j
  by_cases h : j = i
  · simpa only [chart, if_pos h] using hu.contDiffAt.hasStrictFDerivAt (x := x) one_ne_zero
  · simpa only [chart, if_neg h] using (hasStrictFDerivAt_apply (𝕜 := ℝ) j x)

lemma chartLinear_injective (i : Fin n) {L : Point n →L[ℝ] ℝ}
    (hL : L (Pi.single i 1) ≠ 0) : Function.Injective (chartLinear i L) := by
  intro v w hvw
  have hzero : chartLinear i L (v - w) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hvw
  have hother (j : Fin n) (hj : j ≠ i) : (v - w) j = 0 := by
    simpa [chartLinear, hj] using congrFun hzero j
  have hsingle : v - w = (v - w) i • Pi.single i (1 : ℝ) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hother j hj, Pi.single_eq_of_ne hj]
  have hi : L (v - w) = 0 := by
    simpa [chartLinear] using congrFun hzero i
  rw [hsingle, map_smul, smul_eq_mul] at hi
  have hv : (v - w) i = 0 := (mul_eq_zero.mp hi).resolve_right hL
  exact sub_eq_zero.mp (by rw [hsingle, hv, zero_smul])

/-- On the open region where the chosen coordinate derivative is nonzero,
a null set of level parameters has a null preimage. -/
lemma coordinate_preimage_null {u : Point n → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n)
    {s : Set ℝ} (hs : MeasurableSet s) (hnull : (volume : Measure ℝ) s = 0) :
    (volume : Measure (Point n))
      (u ⁻¹' s ∩ {x | fderiv ℝ u x (Pi.single i 1) ≠ 0}) = 0 := by
  let regular : Set (Point n) := {x | fderiv ℝ u x (Pi.single i 1) ≠ 0}
  have hreg : MeasurableSet regular := by
    exact (measurableSet_eq_fun
      ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable measurable_const).compl
  have hlocal : ∀ x ∈ regular, ∃ U : Set (Point n),
      IsOpen U ∧ x ∈ U ∧ Set.InjOn (chart u i) U := by
    intro x hx
    let A := chartLinear i (fderiv ℝ u x)
    let e := (LinearEquiv.ofInjectiveEndo A.toLinearMap (chartLinear_injective i hx)).toContinuousLinearEquiv
    have he : HasStrictFDerivAt (chart u i) (e : Point n →L[ℝ] Point n) x :=
      chart_strictDeriv hu i x
    let g := he.toOpenPartialHomeomorph (chart u i)
    exact ⟨g.source, g.open_source, he.mem_toOpenPartialHomeomorph_source, g.injOn⟩
  choose! U hUopen hUmem hUinj using hlocal
  obtain ⟨I, hI, hIc, hcover⟩ :=
    TopologicalSpace.countable_cover_nhdsWithin (s := regular)
      (fun x hx => mem_nhdsWithin_of_mem_nhds ((hUopen x hx).mem_nhds (hUmem x hx)))
  let : Countable I := hIc.to_subtype
  have hcylinder : (volume : Measure (Point n)) (Function.eval i ⁻¹' s) = 0 := by
    rw [volume_pi]
    exact Measure.pi_eval_preimage_null (fun _ : Fin n => (volume : Measure ℝ)) hnull
  let patch (x : Point n) := (u ⁻¹' s ∩ regular) ∩ U x
  have hpatch (x : I) : (volume : Measure (Point n)) (patch x) = 0 := by
    have hp : MeasurableSet (patch x) :=
      ((hu.continuous.measurable hs).inter hreg).inter ((hUopen x (hI x.2)).measurableSet)
    have hder : ∀ y ∈ patch x,
        HasFDerivWithinAt (chart u i) (chartLinear i (fderiv ℝ u y)) (patch x) y :=
      fun y _ => (chart_strictDeriv hu i y).hasFDerivAt.hasFDerivWithinAt
    have himage : (volume : Measure (Point n)) (chart u i '' patch x) = 0 := by
      refine measure_mono_null ?_ hcylinder
      rintro _ ⟨y, hy, rfl⟩
      simpa only [Set.mem_preimage, Function.eval, chart, if_pos rfl, if_true] using hy.1.1
    have hle := lintegral_abs_det_fderiv_le_addHaar_image
      (volume : Measure (Point n)) hp hder ((hUinj x (hI x.2)).mono inter_subset_right)
    rw [himage, nonpos_iff_eq_zero] at hle
    have hz := (lintegral_eq_zero_iff'
      (aemeasurable_ofReal_abs_det_fderivWithin (volume : Measure (Point n)) hp hder)).1 hle
    have hfalse : ∀ᵐ y ∂(volume : Measure (Point n)).restrict (patch x), False := by
      filter_upwards [ae_restrict_mem hp, hz] with y hy hdy
      have hi := chartLinear_injective i hy.1.2
      have hdet : (chartLinear i (fderiv ℝ u y)).det ≠ 0 := by
        change (chartLinear i (fderiv ℝ u y)).toLinearMap.det ≠ 0
        intro h
        exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hi)
      exact (ne_of_gt (ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet))) hdy
    simpa [ae_iff, Measure.restrict_apply_univ] using hfalse
  refine measure_mono_null ?_ (measure_iUnion_null hpatch)
  intro x hx
  rcases mem_iUnion₂.mp (hcover hx.2) with ⟨y, hy, hxy⟩
  exact mem_iUnion.mpr ⟨⟨y, hy⟩, hx, hxy⟩

lemma fderiv_zero_of_coordinate_zero {u : Point n → ℝ} {x : Point n}
    (h : ∀ i : Fin n, fderiv ℝ u x (Pi.single i 1) = 0) :
    fderiv ℝ u x = 0 := by
  ext v
  rw [← Finset.univ_sum_single v, map_sum]
  have he (i : Fin n) : Pi.single i (v i) = v i • Pi.single i (1 : ℝ) := by
    rw [← Pi.single_smul' i (v i) (1 : ℝ), smul_eq_mul, mul_one]
  simp [he, h]

lemma horizontalJacobian_measurable {X : Fin k → Point n → Point n} {u : Point n → ℝ}
    (hX : ∀ i, Continuous (X i)) (hu : ContDiff ℝ 1 u) :
    Measurable (horizontalJacobian X u) := by
  have hc (i : Fin k) : Continuous (fun x => fderiv ℝ u x (X i x)) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply (hX i)
  unfold horizontalJacobian
  exact ENNReal.measurable_ofReal.comp
    (Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (hc i).pow 2)).measurable

/-- Absolute continuity of the horizontal-gradient weighted level parameter. -/
lemma horizontal_map_ac {X : Fin k → Point n → Point n} {u : Point n → ℝ}
    (hu : ContDiff ℝ 1 u) (hm : Measurable (horizontalJacobian X u)) :
    ((volume : Measure (Point n)).withDensity (horizontalJacobian X u)).map u ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.map_apply hu.continuous.measurable hs, withDensity_apply _ (hu.continuous.measurable hs)]
  apply (lintegral_eq_zero_iff hm).2
  let bad (i : Fin n) := u ⁻¹' s ∩ {x | fderiv ℝ u x (Pi.single i 1) ≠ 0}
  have hn : (volume : Measure (Point n)) (⋃ i, bad i) = 0 :=
    measure_iUnion_null fun i => coordinate_preimage_null hu i hs hz
  have hn' : (volume : Measure (Point n)).restrict (u ⁻¹' s) (⋃ i, bad i) = 0 :=
    (Measure.restrict_le_self (s := u ⁻¹' s)).absolutelyContinuous hn
  filter_upwards [ae_restrict_mem (hu.continuous.measurable hs),
    measure_eq_zero_iff_ae_notMem.mp hn'] with x hx hxb
  have hder : fderiv ℝ u x = 0 := by
    apply fderiv_zero_of_coordinate_zero
    intro i
    by_contra hi
    exact hxb (mem_iUnion.mpr ⟨i, hx, hi⟩)
  simp [horizontalJacobian, hder]

/-- Express a sigma-finite measure on a product as an integral of measures
over Lebesgue measure if its first marginal is absolutely continuous. -/
lemma kernel_of_ac_fst {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (τ : Measure (ℝ × E)) [SigmaFinite τ] (hτ : τ.fst ≪ volume) :
    ∃ κ : Kernel ℝ E, IsSFiniteKernel κ ∧ (volume : Measure ℝ) ⊗ₘ κ = τ := by
  let ρ := τ.toFinite
  have hac : ρ.fst ≪ (volume : Measure ℝ) :=
    ((MeasureTheory.toFinite_absolutelyContinuous τ).map measurable_fst).trans hτ
  let b : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((ρ.fst.rnDeriv volume t).toReal)
  have hb : Measurable b := ENNReal.measurable_ofReal.comp
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hbd : (volume : Measure ℝ).withDensity b = ρ.fst := by
    rw [← Measure.withDensity_rnDeriv_eq ρ.fst volume hac]
    apply withDensity_congr_ae
    filter_upwards [Measure.rnDeriv_lt_top ρ.fst volume] with t ht
    exact ENNReal.ofReal_toReal ht.ne
  let η := ρ.condKernel.withDensity (fun t (_ : E) => b t)
  have hη : IsSFiniteKernel η :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top
  have hηprod : (volume : Measure ℝ) ⊗ₘ η = ρ := by
    have hcomp : ρ.fst ⊗ₘ ρ.condKernel = ρ := Measure.disintegrate ρ ρ.condKernel
    rw [← hcomp, ← hbd]
    ext s hs
    rw [Measure.compProd_apply hs, Measure.compProd_apply hs,
      lintegral_withDensity_eq_lintegral_mul _ hb (Kernel.measurable_kernel_prodMk_left hs)]
    apply lintegral_congr
    intro t
    change η t (Prod.mk t ⁻¹' s) = b t * ρ.condKernel t (Prod.mk t ⁻¹' s)
    rw [Kernel.withDensity_apply' _ (show Measurable (fun p : ℝ × E => b p.1) from
      hb.comp measurable_fst), setLIntegral_const]
  let d : ℝ × E → ℝ≥0∞ := fun p => ENNReal.ofReal ((τ.rnDeriv ρ p).toReal)
  have hd : Measurable d := ENNReal.measurable_ofReal.comp
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  let κ := η.withDensity (fun t x => d (t, x))
  have hκ : IsSFiniteKernel κ :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top
  refine ⟨κ, hκ, ?_⟩
  rw [Measure.compProd_withDensity (f := fun t x => d (t, x)) (by exact hd), hηprod]
  rw [← Measure.withDensity_rnDeriv_eq τ ρ (MeasureTheory.absolutelyContinuous_toFinite τ)]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top τ ρ] with p hp
  exact ENNReal.ofReal_toReal hp.ne

lemma horizontal_coarea {X : Fin k → Point n → Point n} {u : Point n → ℝ}
    (hX : ∀ i, Continuous (X i)) (hu : ContDiff ℝ 1 u) :
    ∃ σ : Kernel ℝ (Point n), IsSFiniteKernel σ ∧
      (∀ᵐ t ∂(volume : Measure ℝ),
        ∀ᵐ x ∂σ t, u x = t ∧ 0 < horizontalJacobian X u x) ∧
      (∀ (w : Point n → ℝ≥0∞), Measurable w →
        (∫⁻ x, w x * horizontalJacobian X u x ∂volume) =
          ∫⁻ t, (∫⁻ x, w x ∂σ t) ∂volume) ∧
      Measure.compProd (volume : Measure ℝ) σ =
        (volume.withDensity (horizontalJacobian X u)).map (fun x => (u x, x)) := by
  let J := horizontalJacobian X u
  have hJ : Measurable J := horizontalJacobian_measurable hX hu
  let μ := (volume : Measure (Point n)).withDensity J
  have hμ : SigmaFinite μ := SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  let graph : Point n → ℝ × Point n := fun x => (u x, x)
  have hg : Measurable graph := hu.continuous.measurable.prodMk measurable_id
  have hgEmb : MeasurableEmbedding graph := by
    apply MeasurableEmbedding.of_measurable_inverse hg _ measurable_snd (fun _ => rfl)
    have : range graph = {p | u p.2 = p.1} := by
      ext ⟨t, x⟩
      constructor
      · rintro ⟨y, hy⟩
        rw [← hy]
        rfl
      · intro hx
        exact ⟨x, Prod.ext hx rfl⟩
    rw [this]
    exact measurableSet_eq_fun (hu.continuous.measurable.comp measurable_snd) measurable_fst
  let τ := μ.map graph
  have hτsf : SigmaFinite τ := hgEmb.sigmaFinite_map
  have hτ : τ.fst ≪ (volume : Measure ℝ) := by
    change (μ.map graph).map Prod.fst ≪ volume
    rw [Measure.map_map measurable_fst hg]
    exact horizontal_map_ac hu hJ
  obtain ⟨σ, hσ, hcomp⟩ := kernel_of_ac_fst τ hτ
  refine ⟨σ, hσ, ?_, ?_, hcomp⟩
  · apply Measure.ae_ae_of_ae_compProd (p := fun p : ℝ × Point n => u p.2 = p.1 ∧ 0 < J p.2)
    rw [hcomp]
    have hset : MeasurableSet {p : ℝ × Point n | u p.2 = p.1 ∧ 0 < J p.2} :=
      (measurableSet_eq_fun (hu.continuous.measurable.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_const (hJ.comp measurable_snd))
    rw [ae_map_iff hg.aemeasurable hset]
    have hpos : ∀ᵐ x ∂μ, 0 < J x := by
      rw [ae_withDensity_iff hJ]
      exact ae_of_all _ fun _ hx => pos_iff_ne_zero.mpr hx
    filter_upwards [hpos] with x hx
    exact ⟨rfl, hx⟩
  · intro w hw
    calc
      (∫⁻ x, w x * J x ∂volume) = ∫⁻ x, w x ∂μ := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hJ hw]
        simp only [Pi.mul_apply, mul_comm]
      _ = ∫⁻ p : ℝ × Point n, w p.2 ∂τ := (lintegral_map (hw.comp measurable_snd) hg).symm
      _ = ∫⁻ t, (∫⁻ x, w x ∂σ t) ∂volume := by
        rw [← hcomp]
        exact Measure.lintegral_compProd (hw.comp measurable_snd)

end

end OMA.P_mo_122407

theorem OMA.solution : type_of% @OMA.S_mo_122407.main := by
  intro n k X hX _ u hu
  exact OMA.P_mo_122407.horizontal_coarea (fun i => (hX i).continuous) hu
