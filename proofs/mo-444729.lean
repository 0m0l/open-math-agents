import OMAStatements.S_mo_444729

open MeasureTheory Filter Set Function Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace OMA.S_mo_444729

private theorem orbit_limit {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) (f : X →ᵇ ℝ) :
    ∃ (g : X → ℝ) (s : ℕ → ℕ), Measurable g ∧ StrictMono s ∧
      (g ∘ T =ᵐ[μ] g) ∧ ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f (s n) x) atTop (𝓝 (g x)) := by
  classical
  let U := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := (2 : ℝ≥0∞)) ℝ T hT).toContinuousLinearMap
  have hU : ‖U‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hf : MemLp (⇑f) 2 μ :=
    MemLp.of_bound (f.integrable μ).1 ‖f‖ (Eventually.of_forall f.norm_coe_le_norm)
  let v := hf.toLp f
  let p := (U.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto v
  let g : Lp ℝ 2 μ := p
  have hg : U g = g := p.property
  have hg_inv : (⇑g ∘ T) =ᵐ[μ] g := by
    have he := Lp.coeFn_compMeasurePreserving g hT
    change ⇑(U g) =ᵐ[μ] ⇑g ∘ T at he
    rw [hg] at he
    exact he.symm
  have hlim : Tendsto (fun n ↦ birkhoffAverage ℝ U id n v) atTop (𝓝 g) :=
    U.tendsto_birkhoffAverage_orthogonalProjection hU v
  have havg (n : ℕ) : ⇑(birkhoffAverage ℝ U id n v) =ᵐ[μ] birkhoffAverage ℝ T f n := by
    have hiter (i : ℕ) : ⇑(U^[i] v) =ᵐ[μ] (fun x ↦ f (T^[i] x)) := by
      change ⇑((Lp.compMeasurePreserving T hT : Lp ℝ 2 μ → Lp ℝ 2 μ)^[i] v) =ᵐ[μ] _
      rw [Lp.compMeasurePreserving_iterate hT i]
      exact (Lp.coeFn_compMeasurePreserving v (hT.iterate i)).trans
        ((hT.iterate i).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
    unfold birkhoffAverage
    refine (Lp.coeFn_smul _ _).trans ?_
    apply EventuallyEq.const_smul
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have hh : ∀ᵐ x ∂μ, ∀ i, (U^[i] v) x = f (T^[i] x) := ae_all_iff.2 hiter
    filter_upwards [hh] with x hx
    simp only [birkhoffSum, id_eq, hx]
  obtain ⟨s, hs, hlim_ae⟩ :=
    ((tendstoInMeasure_of_tendsto_Lp hlim).congr_left havg).exists_seq_tendsto_ae
  exact ⟨g, s, (Lp.stronglyMeasurable g).measurable, hs, hg_inv, hlim_ae⟩

private theorem integral_orbit_average {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X}
    (hT : MeasurePreserving T ν ν) (f : X →ᵇ ℝ) {n : ℕ} (hn : n ≠ 0) :
    (∫ x, birkhoffAverage ℝ T f n x ∂ν) = ∫ x, f x ∂ν := by
  have hint (i : ℕ) : (∫ x, f (T^[i] x) ∂ν) = ∫ x, f x ∂ν := by
    have hmap := integral_map (μ := ν) (hT.iterate i).measurable.aemeasurable
      (f := ⇑f) f.continuous.measurable.aestronglyMeasurable
    rw [(hT.iterate i).map_eq] at hmap
    exact hmap.symm
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, integral_const_mul]
  rw [integral_finsetSum]
  · simp only [hint, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]
  · intro i _
    apply Integrable.comp_measurable _ (hT.iterate i).measurable
    rw [(hT.iterate i).map_eq]
    exact f.integrable ν

private theorem orbit_limit_eq_integral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X}
    (hT : Ergodic T ν) (f : X →ᵇ ℝ) {g : X → ℝ} (hg : Measurable g)
    {s : ℕ → ℕ} (hs : StrictMono s) (hinv : g ∘ T =ᵐ[ν] g)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ birkhoffAverage ℝ T f (s n) x) atTop (𝓝 (g x))) :
    ∀ᵐ x ∂ν, g x = ∫ y, f y ∂ν := by
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp₀ hg.nullMeasurable hinv
  have havg (n : ℕ) : AEStronglyMeasurable (birkhoffAverage ℝ T f n) ν := by
    apply Measurable.aestronglyMeasurable
    change Measurable (fun x ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (T^[i] x))
    exact measurable_const.mul <| Finset.measurable_fun_sum _ fun i _ ↦
      f.continuous.measurable.comp (hT.1.iterate i).measurable
  have hbound (n : ℕ) (x : X) : ‖birkhoffAverage ℝ T f n x‖ ≤ ‖f‖ := by
    by_cases hn : n = 0
    · simp [hn]
    simp only [birkhoffAverage, birkhoffSum, norm_smul, norm_inv, Real.norm_natCast]
    calc
      (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, f (T^[i] x)‖
          ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖f (T^[i] x)‖ := by
            gcongr
            exact norm_sum_le _ _
      _ ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, ‖f‖ := by
            gcongr with i hi
            exact f.norm_coe_le_norm _
      _ = ‖f‖ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]
  have hlim_c : ∀ᵐ x ∂ν, Tendsto (fun n ↦ birkhoffAverage ℝ T f (s n) x) atTop (𝓝 c) := by
    filter_upwards [hlim, hc] with x hx hcx
    simpa [hcx] using hx
  have hd := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ ↦ ‖f‖)
    (fun n ↦ havg (s n)) (integrable_const _) (fun n ↦ Eventually.of_forall (hbound (s n))) hlim_c
  have heq : (fun n ↦ ∫ x, birkhoffAverage ℝ T f (s n) x ∂ν) =ᶠ[atTop]
      (fun _ ↦ ∫ x, f x ∂ν) := by
    filter_upwards [(hs.tendsto_atTop.eventually (eventually_gt_atTop 0))] with n hn
    exact integral_orbit_average hT.1 f (Nat.ne_of_gt hn)
  have hnc : Tendsto (fun _ : ℕ ↦ ∫ x, f x ∂ν) atTop (𝓝 c) := by
    simpa using hd.congr' heq
  exact hc.trans (Eventually.of_forall fun _ ↦ (tendsto_nhds_unique hnc tendsto_const_nhds))

section CompactMetric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem integral_continuous_in_test (ν : ProbabilityMeasure X) :
    Continuous (fun f : X →ᵇ ℝ ↦ ∫ x, f x ∂ν.toMeasure) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro f g
  change dist (∫ x, f x ∂ν.toMeasure) (∫ x, g x ∂ν.toMeasure) ≤ 1 * dist f g
  rw [dist_eq_norm, dist_eq_norm, one_mul, ← integral_sub (f.integrable _) (g.integrable _)]
  exact BoundedContinuousFunction.norm_integral_le_norm ν.toMeasure (f - g)

private theorem coordinate_injective (f : ℕ → X →ᵇ ℝ) (hf : DenseRange f) :
    Injective (fun (ν : ProbabilityMeasure X) n ↦ ∫ x, f n x ∂ν.toMeasure) := by
  intro ν ξ h
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := ν.toMeasure) (ν := ξ.toMeasure)
  have he : IsClosed {g : X →ᵇ ℝ | (∫ x, g x ∂ν.toMeasure) = ∫ x, g x ∂ξ.toMeasure} :=
    isClosed_eq (integral_continuous_in_test ν) (integral_continuous_in_test ξ)
  intro g
  apply closure_minimal _ he (hf g)
  rintro _ ⟨i, rfl⟩
  exact congrFun h i

private theorem coordinate_embedding [CompactSpace X] (f : ℕ → X →ᵇ ℝ) (hf : DenseRange f) :
    IsClosedEmbedding (fun (ν : ProbabilityMeasure X) n ↦ ∫ x, f n x ∂ν.toMeasure) :=
  (continuous_pi fun n ↦
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f n)).isClosedEmbedding
      (coordinate_injective f hf)

private theorem probability_borel [CompactSpace X] (f : ℕ → X →ᵇ ℝ) (hf : DenseRange f) :
    BorelSpace (ProbabilityMeasure X) := by
  let coord := fun (ν : ProbabilityMeasure X) (n : ℕ) ↦ ∫ x, f n x ∂ν.toMeasure
  have he := coordinate_embedding f hf
  constructor
  apply le_antisymm
  · have h : @Measurable (ProbabilityMeasure X) (Measure X) (borel _) _
        (fun ν ↦ ν.toMeasure) := by
      let : MeasurableSpace (ProbabilityMeasure X) := borel _
      let : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
      apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
        ((BorelSpace.measurable_eq (α := X)).trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
      intro A hA
      have hc' (n : ℕ) : Measurable (fun ν : ProbabilityMeasure X ↦
          ∫⁻ x, hA.apprSeq n x ∂ν.toMeasure) :=
        (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction _).measurable
      exact measurable_of_tendsto_metrizable hc' <| tendsto_pi_nhds.2 fun ν ↦
        HasOuterApproxClosed.tendsto_lintegral_apprSeq hA ν.toMeasure
    have h' : @Measurable (ProbabilityMeasure X) (ProbabilityMeasure X) (borel _) inferInstance id :=
      h.subtype_mk
    simpa only [MeasurableSpace.comap_id] using measurable_iff_comap_le.1 h'
  · have hk : Measurable coord := by
      let κ : Kernel (ProbabilityMeasure X) X := ⟨fun ν ↦ ν.toMeasure, measurable_subtype_coe⟩
      exact measurable_pi_lambda _ fun n ↦
        ((f n).continuous.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    rw [he.isEmbedding.isInducing.eq_induced, borel_comap, ← BorelSpace.measurable_eq (α := ℕ → ℝ)]
    exact measurable_iff_comap_le.1 hk

private theorem invariant_embedding [BorelSpace (ProbabilityMeasure X)] (T : C(X, X)) :
    MeasurableEmbedding (Subtype.val : InvariantProb T → ProbabilityMeasure X) := by
  let push := fun ν : ProbabilityMeasure X ↦ ν.map T.continuous.measurable.aemeasurable
  have hp : Continuous push := ProbabilityMeasure.continuous_map T.continuous
  have he : {ν : ProbabilityMeasure X | MeasurePreserving T ν.toMeasure ν.toMeasure} =
      {ν : ProbabilityMeasure X | push ν = ν} := by
    ext ν
    exact ⟨fun h ↦ Subtype.ext h.map_eq,
      fun h ↦ ⟨T.continuous.measurable, congrArg (fun ξ : ProbabilityMeasure X ↦ ξ.toMeasure) h⟩⟩
  have hmeas : MeasurableSet {ν : ProbabilityMeasure X |
      MeasurePreserving T ν.toMeasure ν.toMeasure} := by
    rw [he]
    exact (isClosed_eq hp continuous_id).measurableSet
  exact MeasurableEmbedding.subtype_coe hmeas

private theorem barycenter (T : C(X, X)) (μ : InvariantProb T)
    (mix : ProbabilityMeasure (InvariantProb T))
    (hmix : ∀ f : C(X, ℝ), (∫ x, f x ∂μ.val.toMeasure) =
      ∫ ν, (∫ x, f x ∂ν.val.toMeasure) ∂mix.toMeasure) :
    mix.toMeasure.bind (fun ν ↦ ν.val.toMeasure) = μ.val.toMeasure := by
  let κ : Kernel (InvariantProb T) X :=
    ⟨fun ν ↦ ν.val.toMeasure, measurable_subtype_coe.comp measurable_subtype_coe⟩
  let : IsMarkovKernel κ := ⟨fun ν ↦ ν.val.prop⟩
  change κ ∘ₘ mix.toMeasure = μ.val.toMeasure
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hint := f.integrable (κ ∘ₘ mix.toMeasure)
  rw [Measure.comp_eq_comp_const_apply] at hint ⊢
  rw [Kernel.integral_comp hint]
  exact (hmix ⟨f, f.continuous⟩).symm

end CompactMetric

end OMA.S_mo_444729

open OMA.S_mo_444729

theorem OMA.solution : type_of% @OMA.S_mo_444729.main := by
  classical
  intro X _ _ _ _ T μ hdecomp
  obtain ⟨mix, hErgodic, hmix⟩ := hdecomp
  have hbind := barycenter T μ mix hmix
  have hκ : Measurable (fun ν : InvariantProb T ↦ ν.val.toMeasure) :=
    measurable_subtype_coe.comp measurable_subtype_coe
  obtain ⟨d, hd⟩ := exists_dense_seq C(X, ℝ)
  let e := ContinuousMap.isometryEquivBoundedOfCompact X ℝ
  let f : ℕ → X →ᵇ ℝ := e ∘ d
  have hf : DenseRange f := e.surjective.denseRange.comp hd e.isometry.continuous

  choose g s hgm hsm hgi hgl using fun n ↦ orbit_limit μ.property (f n)
  have hmatch : ∀ᵐ ν ∂mix.toMeasure, ∀ n, ∀ᵐ x ∂ν.val.toMeasure,
      g n x = ∫ y, f n y ∂ν.val.toMeasure := by
    refine ae_all_iff.2 fun n ↦ ?_
    have hinv : ∀ᵐ ν ∂mix.toMeasure, (g n ∘ T) =ᵐ[ν.val.toMeasure] g n :=
      Measure.ae_ae_of_ae_bind hκ.aemeasurable (hbind.symm ▸ hgi n)
    have hlim : ∀ᵐ ν ∂mix.toMeasure, ∀ᵐ x ∂ν.val.toMeasure,
        Tendsto (fun k ↦ birkhoffAverage ℝ T (f n) (s n k) x) atTop (𝓝 (g n x)) :=
      Measure.ae_ae_of_ae_bind hκ.aemeasurable (hbind.symm ▸ hgl n)
    filter_upwards [hErgodic, hinv, hlim] with ν hν hνinv hνlim
    exact orbit_limit_eq_integral hν (f n) (hgm n) (hsm n) hνinv hνlim

  -- Use a measurable set of components of full mixing measure.
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.1 hErgodic)
  let S : Set (InvariantProb T) := Nᶜ
  have hS : MeasurableSet S := hNmeas.compl
  have hSae : ∀ᵐ ν ∂mix.toMeasure, ν ∈ S := compl_mem_ae_iff.2 hNzero
  have hSE (ν : S) : Ergodic T ν.val.val.toMeasure := by
    by_contra hn
    exact ν.property (hNsub hn)
  have : (ae mix.toMeasure).NeBot := ae_neBot.2 (NeZero.ne _)
  obtain ⟨ν₀, hν₀⟩ := hSae.exists

  -- Decode the countably many integral coordinates on this set of components.
  have : BorelSpace (ProbabilityMeasure X) := probability_borel f hf
  let coord := fun (ν : ProbabilityMeasure X) n ↦ ∫ x, f n x ∂ν.toMeasure
  have hcoord : MeasurableEmbedding coord := (coordinate_embedding f hf).measurableEmbedding
  let encode : S → ℕ → ℝ := fun ν ↦ coord ν.val.val
  have hencode : MeasurableEmbedding encode :=
    hcoord.comp ((invariant_embedding T).comp (MeasurableEmbedding.subtype_coe hS))
  let asErgodic : S → ErgodicProb T := fun ν ↦ ⟨ν.val.val, hSE ν⟩
  have hasErgodic : Measurable asErgodic :=
    (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  let decode := extend encode asErgodic (fun _ ↦ asErgodic ⟨ν₀, hν₀⟩)
  let β : X → ErgodicProb T := fun x ↦ decode (fun n ↦ g n x)
  have hβ : Measurable β :=
    (hencode.measurable_extend hasErgodic measurable_const).comp (measurable_pi_lambda _ hgm)
  have hβ_eq : ∀ᵐ ν ∂mix.toMeasure, ∀ᵐ x ∂ν.val.toMeasure, (β x).val = ν.val := by
    filter_upwards [hSae, hmatch] with ν hν hνmatch
    filter_upwards [ae_all_iff.2 hνmatch] with x hx
    have heq : (fun n ↦ g n x) = encode ⟨ν, hν⟩ := funext hx
    change (decode (fun n ↦ g n x)).val = ν.val
    rw [heq]
    exact congrArg Subtype.val (hencode.injective.extend_apply asErgodic _ ⟨ν, hν⟩)

  refine ⟨β, hβ, fun A hA ↦ ?_⟩
  have heval : Measurable (fun x ↦ (β x).val.toMeasure A) :=
    (Measure.measurable_coe hA).comp (measurable_subtype_coe.comp (measurable_subtype_coe.comp hβ))
  calc
    μ.val.toMeasure A = ∫⁻ ν, ν.val.toMeasure A ∂mix.toMeasure := by
      rw [← hbind, Measure.bind_apply hA hκ.aemeasurable]
    _ = ∫⁻ ν, ∫⁻ x, (β x).val.toMeasure A ∂ν.val.toMeasure ∂mix.toMeasure := by
      refine lintegral_congr_ae ?_
      filter_upwards [hβ_eq] with ν hν
      calc
        ν.val.toMeasure A = ∫⁻ _ : X, ν.val.toMeasure A ∂ν.val.toMeasure := by simp
        _ = _ := lintegral_congr_ae (hν.mono fun x hx ↦ by rw [hx])
    _ = ∫⁻ x, (β x).val.toMeasure A ∂μ.val.toMeasure := by
      rw [← hbind]
      exact (Measure.lintegral_bind hκ.aemeasurable heval.aemeasurable).symm
