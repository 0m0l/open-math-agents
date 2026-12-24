import OMAStatements.S_mo_487077

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace Convolution
open OMA.S_mo_487077

namespace OMA.P_mo_487077

/-! ### Module 1: Geometry of `R3`, 1D Fubini, and Integration by Parts -/

private noncomputable abbrev eVec (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)

private lemma norm_eVec (j : Fin 3) : ‖eVec j‖ = 1 := by
  simp [eVec]

private lemma norm_coord_le (x : R3) (j : Fin 3) : |x j| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j

private lemma norm_sq_eq_sum (x : R3) : ‖x‖ ^ 2 = ∑ j : Fin 3, (x j) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma ae_ne_zero : ∀ᵐ x : R3 ∂volume, x ≠ 0 := by
  rw [ae_iff]
  simp

private lemma hasDerivAt_insertNth_eVec (j : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (EuclideanSpace.equiv (Fin 3) ℝ).symm (Fin.insertNth j s y))
      (eVec j) t := by
  have hfn : (fun s : ℝ => (EuclideanSpace.equiv (Fin 3) ℝ).symm (Fin.insertNth j s y)) =
      fun s : ℝ => (EuclideanSpace.equiv (Fin 3) ℝ).symm (Fin.insertNth j 0 y) + s • eVec j := by
    funext s
    apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
    ext i
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVec]
    change Fin.insertNth (α := fun _ : Fin 3 => ℝ) j s y i =
      Fin.insertNth (α := fun _ : Fin 3 => ℝ) j 0 y i + s * (EuclideanSpace.single j (1 : ℝ)) i
    by_cases h : i = j
    · subst h; simp [Fin.insertNth_apply_same]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
      simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  rw [hfn]
  have h1 : HasDerivAt (fun s : ℝ => s • eVec j) ((1 : ℝ) • eVec j) t :=
    (hasDerivAt_id t).smul_const (eVec j)
  simpa using h1.const_add ((EuclideanSpace.equiv (Fin 3) ℝ).symm (Fin.insertNth j 0 y))

/-- Fundamental integration-by-parts lemma on `ℝ³`: the integral of any directional derivative of a
`C¹` compactly supported function vanishes. -/
private lemma integral_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : R3 → E} (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) (j : Fin 3) :
    ∫ x : R3, fderiv ℝ f x (eVec j) = 0 := by
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hfderiv_cont : Continuous (fun x : R3 => fderiv ℝ f x (eVec j)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsub_tsupp : tsupport (fun y : R3 => fderiv ℝ f y (eVec j)) ⊆ tsupport f := by
    refine closure_minimal ?_ (isClosed_tsupport f)
    intro y hy
    contrapose! hy
    have hev : f =ᶠ[𝓝 y] fun _ => (0 : E) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hy] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    rw [Function.mem_support, not_not, hev.fderiv_eq]; simp
  have hcs_df : HasCompactSupport (fun x : R3 => fderiv ℝ f x (eVec j)) :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact
      (subset_tsupport _ |>.trans hsub_tsupp)
  have hint : Integrable (fun x : R3 => fderiv ℝ f x (eVec j)) volume :=
    hfderiv_cont.integrable_of_hasCompactSupport hcs_df
  -- Transfer via `e1 : R3 ≃L[ℝ] (Fin 3 → ℝ)` using Haar uniqueness (`μ = c • volume`)
  let e1 : R3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let μ : Measure (Fin 3 → ℝ) := Measure.map e1 volume
  have hμ_inv : μ.IsAddLeftInvariant := by
    refine ⟨fun a => ?_⟩
    dsimp only [μ]
    rw [Measure.map_map (measurable_const_add a) e1.continuous.measurable]
    have hcomp : ((fun x : Fin 3 → ℝ => a + x) ∘ e1) = e1 ∘ (fun x : R3 => e1.symm a + x) := by
      funext x; simp
    rw [hcomp, ← Measure.map_map e1.continuous.measurable (measurable_const_add (e1.symm a)),
        (MeasureTheory.measurePreserving_add_left volume (e1.symm a)).map_eq]
  have hμ_fin : IsLocallyFiniteMeasure μ := by
    refine ⟨fun y => ?_⟩
    have hopen : IsOpen (e1 '' Metric.ball (e1.symm y) 1) :=
      e1.toHomeomorph.isOpenMap _ Metric.isOpen_ball
    refine ⟨e1 '' Metric.ball (e1.symm y) 1,
      hopen.mem_nhds ⟨e1.symm y, Metric.mem_ball_self zero_lt_one, e1.apply_symm_apply y⟩, ?_⟩
    dsimp only [μ]
    rw [Measure.map_apply e1.continuous.measurable hopen.measurableSet,
        Set.preimage_image_eq _ e1.injective]
    exact MeasureTheory.measure_ball_lt_top
  have hmap_eq : (∫ x : R3, fderiv ℝ f x (eVec j)) =
      ∫ y : Fin 3 → ℝ, fderiv ℝ f (e1.symm y) (eVec j) ∂μ := by
    have h := MeasureTheory.integral_map (μ := (volume : Measure R3))
      e1.continuous.measurable.aemeasurable
      (hfderiv_cont.comp e1.symm.continuous).aestronglyMeasurable
    simpa using h.symm
  rw [hmap_eq, Measure.isAddLeftInvariant_eq_smul μ volume, MeasureTheory.integral_smul_nnreal_measure]
  suffices hzero : (∫ y : Fin 3 → ℝ, fderiv ℝ f (e1.symm y) (eVec j)) = 0 by
    rw [hzero, smul_zero]
  have hint_pi : Integrable (fun y : Fin 3 → ℝ => fderiv ℝ f (e1.symm y) (eVec j)) volume :=
    (hfderiv_cont.comp e1.symm.continuous).integrable_of_hasCompactSupport
      (hcs_df.comp_homeomorph e1.symm.toHomeomorph)
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j
  have hmp : MeasurePreserving e2 volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j
  have hsymm_eq : ∀ p : ℝ × (Fin 2 → ℝ), e2.symm p = Fin.insertNth j p.1 p.2 := fun _ => rfl
  have h1 : (∫ y : Fin 3 → ℝ, fderiv ℝ f (e1.symm y) (eVec j)) =
      ∫ p : ℝ × (Fin 2 → ℝ), fderiv ℝ f (e1.symm (e2.symm p)) (eVec j) := by
    have := hmp.symm.integral_comp' (g := fun y : Fin 3 → ℝ => fderiv ℝ f (e1.symm y) (eVec j))
    simpa [Function.comp_def] using this.symm
  rw [h1, Measure.volume_eq_prod]
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => fderiv ℝ f (e1.symm (e2.symm p)) (eVec j))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.symm.integrable_comp_emb e2.symm.measurableEmbedding).mpr hint_pi
  rw [MeasureTheory.integral_prod_symm _ hint_prod]
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : R3)
  let M : ℝ := max R 1 + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [le_max_right R 1]
  have hM_gt : R < M := lt_of_le_of_lt (le_max_left R 1) (lt_add_one _)
  have hzero_outside : ∀ x : R3, M ≤ |x j| → f x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    linarith [norm_coord_le x j]
  have hzero_df_outside : ∀ x : R3, M ≤ |x j| → fderiv ℝ f x (eVec j) = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ f y (eVec j)) fun hmem => by
      have hb := hR (hsub_tsupp hmem)
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      linarith [norm_coord_le x j]
  have hinner : ∀ y : Fin 2 → ℝ, ∫ t : ℝ, fderiv ℝ f (e1.symm (e2.symm (t, y))) (eVec j) = 0 := by
    intro y
    have hpath : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (e1.symm (e2.symm (s, y))))
        (fderiv ℝ f (e1.symm (e2.symm (t, y))) (eVec j)) t := fun t => by
      simp_rw [hsymm_eq]
      exact (hf_diff _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_insertNth_eVec j y t)
    have hcont_t : Continuous (fun t : ℝ => fderiv ℝ f (e1.symm (e2.symm (t, y))) (eVec j)) := by
      simp_rw [hsymm_eq]
      refine hfderiv_cont.comp (e1.symm.continuous.comp ?_)
      exact continuous_pi fun i => by
        by_cases h : i = j
        · subst h; simp [Fin.insertNth_apply_same]; exact continuous_id
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
          simp [Fin.insertNth_apply_succAbove]; exact continuous_const
    have hEq_set : (∫ t : ℝ, fderiv ℝ f (e1.symm (e2.symm (t, y))) (eVec j)) =
        ∫ t in Set.Ioc (-M) M, fderiv ℝ f (e1.symm (e2.symm (t, y))) (eVec j) := by
      rw [← MeasureTheory.setIntegral_univ]
      apply MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        MeasurableSet.univ.nullMeasurableSet (Set.subset_univ _)
      filter_upwards with t ht
      have hge : M ≤ |(e1.symm (e2.symm (t, y))) j| := by
        rw [hsymm_eq]
        change M ≤ |Fin.insertNth (α := fun _ : Fin 3 => ℝ) j t y j|
        rw [Fin.insertNth_apply_same]
        by_contra hlt; push Not at hlt
        rw [abs_lt] at hlt
        exact ht.2 ⟨hlt.1, le_of_lt hlt.2⟩
      exact hzero_df_outside _ hge
    rw [hEq_set, ← intervalIntegral.integral_of_le (by linarith)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hpath t)
        (hcont_t.intervalIntegrable (-M) M)]
    have hM1 : f (e1.symm (e2.symm (M, y))) = 0 := hzero_outside _ (by
      rw [hsymm_eq]; change M ≤ |Fin.insertNth (α := fun _ : Fin 3 => ℝ) j M y j|
      rw [Fin.insertNth_apply_same, abs_of_pos hM_pos])
    have hM2 : f (e1.symm (e2.symm (-M, y))) = 0 := hzero_outside _ (by
      rw [hsymm_eq]; change M ≤ |Fin.insertNth (α := fun _ : Fin 3 => ℝ) j (-M) y j|
      rw [Fin.insertNth_apply_same, abs_neg, abs_of_pos hM_pos])
    rw [hM1, hM2, sub_self]
  simp_rw [hinner, MeasureTheory.integral_zero]

private lemma hasCompactSupport_fderiv_eVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} (hcs : HasCompactSupport f) (j : Fin 3) :
    HasCompactSupport (fun x : R3 => fderiv ℝ f x (eVec j)) := by
  refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact ?_
  intro x hx
  contrapose! hx
  have hev : f =ᶠ[𝓝 x] fun _ => (0 : E) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [Function.mem_support, not_not, hev.fderiv_eq]; simp

private lemma integral_ibp_C1_right {𝕜 : Type*} [RCLike 𝕜] {f g : R3 → 𝕜}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g) (j : Fin 3) :
    (∫ x : R3, f x * fderiv ℝ g x (eVec j)) = -∫ x : R3, fderiv ℝ f x (eVec j) * g x := by
  have hprod_cd : ContDiff ℝ 1 (fun x => f x * g x) := hf.mul hg
  have hprod_cs : HasCompactSupport (fun x => f x * g x) := hcs.mul_left
  have hzero := integral_fderiv_eq_zero hprod_cd hprod_cs j
  have hleib : ∀ x : R3, fderiv ℝ (fun y => f y * g y) x (eVec j) =
      fderiv ℝ f x (eVec j) * g x + f x * fderiv ℝ g x (eVec j) := by
    intro x
    have h := ((hf.differentiable one_ne_zero x).hasFDerivAt.mul
      (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ (f * g) x (eVec j) = _
    rw [h]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [hleib] at hzero
  have hint1 : Integrable (fun x : R3 => fderiv ℝ f x (eVec j) * g x) volume :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hg.continuous).integrable_of_hasCompactSupport
      hcs.mul_left
  have hint2 : Integrable (fun x : R3 => f x * fderiv ℝ g x (eVec j)) volume :=
    (hf.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_eVec hcs j).mul_left
  rw [MeasureTheory.integral_add hint1 hint2] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

private lemma memLp_of_continuous_hasCompactSupport {φ : R3 → ℂ}
    (hcont : Continuous φ) (hcs : HasCompactSupport φ) : MemLp φ 2 volume :=
  hcont.memLp_of_hasCompactSupport hcs

private lemma isWeakDeriv_of_ccinfty {φ : R3 → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin 3) :
    IsWeakDeriv j
      ((memLp_of_continuous_hasCompactSupport hφ.continuous hcs).toLp φ)
      ((memLp_of_continuous_hasCompactSupport
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hasCompactSupport_fderiv_eVec hcs j)).toLp (fun x => fderiv ℝ φ x (eVec j))) := by
  intro ψ hψ hψ_cs
  have h1 : (∫ x : R3, ((memLp_of_continuous_hasCompactSupport hφ.continuous hcs).toLp φ : R3 → ℂ) x *
      fderiv ℝ ψ x (eVec j)) = ∫ x : R3, φ x * fderiv ℝ ψ x (eVec j) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hφ.continuous hcs)] with x hx
    rw [hx]
  have h2 : (∫ x : R3, ((memLp_of_continuous_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hasCompactSupport_fderiv_eVec hcs j)).toLp (fun x => fderiv ℝ φ x (eVec j)) : R3 → ℂ) x * ψ x) =
      ∫ x : R3, fderiv ℝ φ x (eVec j) * ψ x := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hasCompactSupport_fderiv_eVec hcs j))] with x hx
    rw [hx]
  rw [h1, h2]
  exact integral_ibp_C1_right (hφ.of_le (WithTop.coe_le_coe.mpr le_top))
    (hψ.of_le (WithTop.coe_le_coe.mpr le_top)) hψ_cs j

private lemma inH1_of_ccinfty {φ : R3 → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ) :
    InH1 ((memLp_of_continuous_hasCompactSupport hφ.continuous hcs).toLp φ) :=
  fun j => ⟨_, isWeakDeriv_of_ccinfty hφ hcs j⟩

private lemma inH2_of_ccinfty {φ : R3 → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ) :
    InH2 ((memLp_of_continuous_hasCompactSupport hφ.continuous hcs).toLp φ) := by
  refine ⟨fun j => (memLp_of_continuous_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hasCompactSupport_fderiv_eVec hcs j)).toLp (fun x => fderiv ℝ φ x (eVec j)),
    fun j => isWeakDeriv_of_ccinfty hφ hcs j, fun j k => ?_⟩
  have hdf_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => fderiv ℝ φ x (eVec j)) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  exact ⟨_, isWeakDeriv_of_ccinfty hdf_cd (hasCompactSupport_fderiv_eVec hcs j) k⟩

/-! ### Module 2: Translations, Mollification, and Density of `C_c^∞(ℝ³, ℂ)` in `L²` and `H¹` -/

private lemma measurePreserving_sub_left_R3 (x : R3) :
    MeasurePreserving (fun y : R3 => x - y) volume volume :=
  Measure.measurePreserving_sub_left volume x

private noncomputable def translateL2 (h : R3) : L2R3 ≃ₗᵢ[ℂ] L2R3 where
  toLinearEquiv :=
    { toFun := fun u => MeasureTheory.Lp.compMeasurePreserving (fun x => x + h)
        (MeasureTheory.measurePreserving_add_right volume h) u
      invFun := fun u => MeasureTheory.Lp.compMeasurePreserving (fun x => x + (-h))
        (MeasureTheory.measurePreserving_add_right volume (-h)) u
      map_add' := fun u v => by
        ext1
        filter_upwards [Lp.coeFn_compMeasurePreserving (u + v) (MeasureTheory.measurePreserving_add_right volume h),
          Lp.coeFn_compMeasurePreserving u (MeasureTheory.measurePreserving_add_right volume h),
          Lp.coeFn_compMeasurePreserving v (MeasureTheory.measurePreserving_add_right volume h),
          Lp.coeFn_add u v,
          Lp.coeFn_add (Lp.compMeasurePreserving _ (MeasureTheory.measurePreserving_add_right volume h) u)
            (Lp.compMeasurePreserving _ (MeasureTheory.measurePreserving_add_right volume h) v),
          (MeasureTheory.measurePreserving_add_right volume h).quasiMeasurePreserving.ae (Lp.coeFn_add u v)]
          with x h1 h2 h3 _ h5 h6
        simp only [Function.comp_def, Pi.add_apply] at h1 h2 h3 h5 h6 ⊢
        rw [h1, h5, h2, h3, h6]
      map_smul' := fun c u => by
        ext1
        filter_upwards [Lp.coeFn_compMeasurePreserving (c • u) (MeasureTheory.measurePreserving_add_right volume h),
          Lp.coeFn_compMeasurePreserving u (MeasureTheory.measurePreserving_add_right volume h),
          Lp.coeFn_smul c (Lp.compMeasurePreserving _ (MeasureTheory.measurePreserving_add_right volume h) u),
          (MeasureTheory.measurePreserving_add_right volume h).quasiMeasurePreserving.ae (Lp.coeFn_smul c u)]
          with x h1 h2 h3 h4
        simp only [Function.comp_def, Pi.smul_apply, RingHom.id_apply] at h1 h2 h3 h4 ⊢
        rw [h1, h3, h2, h4]
      left_inv := fun u => by
        ext1
        filter_upwards [Lp.coeFn_compMeasurePreserving
            (Lp.compMeasurePreserving _ (MeasureTheory.measurePreserving_add_right volume h) u)
            (MeasureTheory.measurePreserving_add_right volume (-h)),
          (MeasureTheory.measurePreserving_add_right volume (-h)).quasiMeasurePreserving.ae
            (Lp.coeFn_compMeasurePreserving u (MeasureTheory.measurePreserving_add_right volume h))]
          with x h1 h2
        simp only [Function.comp_def, neg_add_cancel_right] at h1 h2 ⊢
        rw [h1, h2]
      right_inv := fun u => by
        ext1
        filter_upwards [Lp.coeFn_compMeasurePreserving
            (Lp.compMeasurePreserving _ (MeasureTheory.measurePreserving_add_right volume (-h)) u)
            (MeasureTheory.measurePreserving_add_right volume h),
          (MeasureTheory.measurePreserving_add_right volume h).quasiMeasurePreserving.ae
            (Lp.coeFn_compMeasurePreserving u (MeasureTheory.measurePreserving_add_right volume (-h)))]
          with x h1 h2
        simp only [Function.comp_def, add_neg_cancel_right] at h1 h2 ⊢
        rw [h1, h2] }
  norm_map' := fun u =>
    Lp.norm_compMeasurePreserving u (MeasureTheory.measurePreserving_add_right volume h)

private lemma translateL2_ae (h : R3) (u : L2R3) :
    (translateL2 h u : R3 → ℂ) =ᵐ[volume] fun x => (u : R3 → ℂ) (x + h) :=
  Lp.coeFn_compMeasurePreserving u (MeasureTheory.measurePreserving_add_right volume h)

private lemma translateL2_zero (u : L2R3) : translateL2 0 u = u := by
  ext1
  filter_upwards [translateL2_ae 0 u] with x hx
  simpa using hx

private lemma translateL2_add (h₁ h₂ : R3) (u : L2R3) :
    translateL2 (h₁ + h₂) u = translateL2 h₁ (translateL2 h₂ u) := by
  ext1
  filter_upwards [translateL2_ae (h₁ + h₂) u, translateL2_ae h₁ (translateL2 h₂ u),
    (MeasureTheory.measurePreserving_add_right volume h₁).quasiMeasurePreserving.ae (translateL2_ae h₂ u)]
    with x h1 h2 h3
  rw [h1, h2, h3, add_assoc]

private lemma translateL2_symm (h : R3) : (translateL2 h).symm = translateL2 (-h) := by
  ext u; rfl

private lemma inner_translateL2 (h : R3) (u v : L2R3) :
    ⟪translateL2 h u, v⟫_ℂ = ⟪u, translateL2 (-h) v⟫_ℂ := by
  have := (translateL2 (-h)).inner_map_map (translateL2 h u) v
  rw [← this, ← translateL2_add, neg_add_cancel, translateL2_zero]

private lemma enorm_sq_eq_ofReal_norm (z : ℂ) : (‖z‖ₑ) ^ (2 : ℝ) = ENNReal.ofReal (‖z‖ ^ 2) := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, ENNReal.rpow_natCast, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg z)]

private lemma norm_sq_L2_eq_integral (u : L2R3) :
    ‖u‖ ^ 2 = ∫ x : R3, ‖(u : R3 → ℂ) x‖ ^ 2 := by
  have h : ⟪u, u⟫_ℂ = ∫ x : R3, ⟪(u : R3 → ℂ) x, (u : R3 → ℂ) x⟫_ℂ := L2.inner_def u u
  have hre : ‖u‖ ^ 2 = (∫ x : R3, ⟪(u : R3 → ℂ) x, (u : R3 → ℂ) x⟫_ℂ).re := by
    rw [← h]; exact (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
  have hcomm : Complex.reCLM (∫ x : R3, ⟪(u : R3 → ℂ) x, (u : R3 → ℂ) x⟫_ℂ) =
      ∫ x : R3, Complex.reCLM ⟪(u : R3 → ℂ) x, (u : R3 → ℂ) x⟫_ℂ :=
    (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) u u)).symm
  rw [hre]
  change Complex.reCLM (∫ x : R3, ⟪(u : R3 → ℂ) x, (u : R3 → ℂ) x⟫_ℂ) = _
  rw [hcomm]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  simp only [Complex.reCLM_apply]
  rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma translateL2_tendsto_zero (u : L2R3) :
    Tendsto (fun h : R3 => translateL2 h u) (𝓝 (0 : R3)) (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem : MemLp (u : R3 → ℂ) 2 volume := Lp.memLp u
  obtain ⟨φ, hφ_cs, hφ_dist, hφ_cont, hφ_mem⟩ :=
    hmem.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr (by linarith : (0 : ℝ) < ε / 3)).ne'
  let φL : L2R3 := hφ_mem.toLp φ
  have hdist_u_φ : ‖u - φL‖ ≤ ε / 3 := by
    rw [Lp.norm_def]
    have hEq : eLpNorm (⇑(u - φL)) 2 volume = eLpNorm ((u : R3 → ℂ) - φ) 2 volume := by
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub u φL, MemLp.coeFn_toLp hφ_mem] with x hx1 hx2
      dsimp only [φL] at hx1
      rw [hx1, Pi.sub_apply, Pi.sub_apply, hx2]
    rw [hEq]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_dist
    rw [ENNReal.toReal_ofReal (by linarith)] at this
    exact this
  obtain ⟨R, hR⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : R3)
  let R1 : ℝ := max R 0 + 1
  have hvol_fin : volume (Metric.closedBall (0 : R3) R1) < ⊤ :=
    ProperSpace.isCompact_closedBall (0 : R3) R1 |>.measure_lt_top
  let V : ℝ := (volume (Metric.closedBall (0 : R3) R1)).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  let η : ℝ := (ε / 3) / (Real.sqrt (V + 1))
  have hη_pos : 0 < η := div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
  have huc : UniformContinuous φ := hφ_cs.uniformContinuous_of_continuous hφ_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc η hη_pos
  refine Metric.eventually_nhds_iff.mpr ⟨min δ₁ 1, lt_min hδ₁_pos zero_lt_one, ?_⟩
  intro h hh
  rw [dist_zero_right] at hh
  have hh_lt1 : ‖h‖ < 1 := lt_of_lt_of_le hh (min_le_right _ _)
  have hh_ltδ : ‖h‖ < δ₁ := lt_of_lt_of_le hh (min_le_left _ _)
  have hφ_shift : ‖translateL2 h φL - φL‖ < ε / 3 := by
    have hsq : ‖translateL2 h φL - φL‖ ^ 2 ≤ V * η ^ 2 := by
      rw [norm_sq_L2_eq_integral]
      have hae : (fun x : R3 => ‖(⇑(translateL2 h φL - φL)) x‖ ^ 2) =ᵐ[volume]
          fun x : R3 => ‖φ (x + h) - φ x‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub (translateL2 h φL) φL, translateL2_ae h φL,
          MemLp.coeFn_toLp hφ_mem,
          (MeasureTheory.measurePreserving_add_right volume h).quasiMeasurePreserving.ae (MemLp.coeFn_toLp hφ_mem)]
          with x h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4]
      rw [MeasureTheory.integral_congr_ae hae]
      have hdom : ∀ x : R3, ‖φ (x + h) - φ x‖ ^ 2 ≤
          (Metric.closedBall (0 : R3) R1).indicator (fun _ => η ^ 2) x := by
        intro x
        by_cases hx : x ∈ Metric.closedBall (0 : R3) R1
        · rw [Set.indicator_of_mem hx]
          have hd : dist (φ (x + h)) (φ x) < η := hδ₁ (by simpa [dist_eq_norm] using hh_ltδ)
          rw [dist_eq_norm] at hd
          exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hd) 2
        · rw [Set.indicator_of_notMem hx]
          have hgt : R1 < ‖x‖ := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hx
          have h1 : φ x = 0 := by
            apply image_eq_zero_of_notMem_tsupport
            intro hm; have := hR hm; rw [Metric.mem_closedBall, dist_zero_right] at this
            dsimp [R1] at hgt; linarith [le_max_left R 0]
          have h2 : φ (x + h) = 0 := by
            apply image_eq_zero_of_notMem_tsupport
            intro hm; have := hR hm; rw [Metric.mem_closedBall, dist_zero_right] at this
            have htri : ‖x‖ ≤ ‖x + h‖ + ‖h‖ := by
              calc ‖x‖ = ‖(x + h) - h‖ := by abel_nf
                _ ≤ ‖x + h‖ + ‖h‖ := norm_sub_le _ _
            dsimp [R1] at hgt; linarith [le_max_left R 0]
          simp [h1, h2]
      have hint_l : Integrable (fun x : R3 => ‖φ (x + h) - φ x‖ ^ 2) volume :=
        ((Lp.memLp (translateL2 h φL - φL)).integrable_norm_rpow (by norm_num) (by norm_num)
          |> fun hi => hi.congr (by filter_upwards [hae] with x hx; simpa using hx))
      have hint_r : Integrable ((Metric.closedBall (0 : R3) R1).indicator (fun _ => η ^ 2)) volume :=
        integrable_indicator_iff measurableSet_closedBall |>.mpr
          (integrableOn_const hvol_fin.ne)
      calc (∫ x : R3, ‖φ (x + h) - φ x‖ ^ 2)
          ≤ ∫ x : R3, (Metric.closedBall (0 : R3) R1).indicator (fun _ => η ^ 2) x :=
            MeasureTheory.integral_mono hint_l hint_r hdom
        _ = V * η ^ 2 := by
            rw [MeasureTheory.integral_indicator measurableSet_closedBall,
                MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
    have hlt : V * η ^ 2 < (ε / 3) ^ 2 := by
      dsimp [η]
      rw [div_pow, Real.sq_sqrt (by linarith)]
      have hpos : 0 < (ε / 3) ^ 2 := sq_pos_of_pos (by linarith)
      have hfrac : V / (V + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      calc V * ((ε / 3) ^ 2 / (V + 1)) = (V / (V + 1)) * (ε / 3) ^ 2 := by ring
        _ < 1 * (ε / 3) ^ 2 := by gcongr
        _ = (ε / 3) ^ 2 := one_mul _
    have hlt_sq : ‖translateL2 h φL - φL‖ ^ 2 < (ε / 3) ^ 2 := lt_of_le_of_lt hsq hlt
    nlinarith [norm_nonneg (translateL2 h φL - φL)]
  have htri : ‖translateL2 h u - u‖ ≤
      ‖translateL2 h u - translateL2 h φL‖ + ‖translateL2 h φL - φL‖ + ‖φL - u‖ := by
    calc ‖translateL2 h u - u‖
        = ‖(translateL2 h u - translateL2 h φL) + (translateL2 h φL - φL) + (φL - u)‖ := by abel_nf
      _ ≤ ‖(translateL2 h u - translateL2 h φL) + (translateL2 h φL - φL)‖ + ‖φL - u‖ := norm_add_le _ _
      _ ≤ ‖translateL2 h u - translateL2 h φL‖ + ‖translateL2 h φL - φL‖ + ‖φL - u‖ := by
          linarith [norm_add_le (translateL2 h u - translateL2 h φL) (translateL2 h φL - φL)]
  have hiso : ‖translateL2 h u - translateL2 h φL‖ = ‖u - φL‖ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  rw [dist_eq_norm]
  rw [norm_sub_rev φL u] at htri
  linarith

private lemma continuous_translateL2_neg (u : L2R3) :
    Continuous (fun y : R3 => translateL2 (-y) u) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hsub : Tendsto (fun w : R3 => y - w) (𝓝 y) (𝓝 (0 : R3)) :=
    (continuous_const.sub continuous_id).tendsto' y 0 (sub_self y)
  have h0 : Tendsto (fun w : R3 => translateL2 (y - w) u) (𝓝 y) (𝓝 u) :=
    (translateL2_tendsto_zero u).comp hsub
  have h1 : Tendsto (fun w : R3 => translateL2 (-y) (translateL2 (y - w) u)) (𝓝 y)
      (𝓝 (translateL2 (-y) u)) :=
    (translateL2 (-y)).continuous.continuousAt.tendsto.comp h0
  refine h1.congr fun w => ?_
  rw [← translateL2_add]
  congr 1; abel

/-! Standard radial smooth bump and mollifier on `ℝ³` -/

private noncomputable def bumpStd : ContDiffBump (0 : R3) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def mollMass (ε : ℝ) : ℝ :=
  ∫ y : R3, (bumpStd (ε⁻¹ • y) : ℝ)

private lemma mollMass_pos {ε : ℝ} (hε : 0 < ε) : 0 < mollMass ε := by
  dsimp [mollMass]
  let g : R3 → ℝ := fun y => (bumpStd (ε⁻¹ • y) : ℝ)
  have hg_cont : Continuous g :=
    (bumpStd.contDiff (n := (⊤ : ℕ∞))).continuous.comp (continuous_const_smul ε⁻¹)
  have hcs : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (ProperSpace.isCompact_closedBall 0 ε) ?_
    intro y hy
    have hm : ε⁻¹ • y ∈ tsupport (bumpStd : R3 → ℝ) := subset_tsupport _ hy
    rw [bumpStd.tsupport_eq, Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)] at hm
    have hr : bumpStd.rOut = 1 := rfl
    rw [hr, inv_mul_le_iff₀ hε, mul_one] at hm
    rwa [Metric.mem_closedBall, dist_zero_right]
  let e1 : R3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let μ : Measure (Fin 3 → ℝ) := Measure.map e1 volume
  have hμ_inv : μ.IsAddLeftInvariant := by
    refine ⟨fun a => ?_⟩
    dsimp only [μ]
    rw [Measure.map_map (measurable_const_add a) e1.continuous.measurable]
    have hcomp : ((fun x : Fin 3 → ℝ => a + x) ∘ e1) = e1 ∘ (fun x : R3 => e1.symm a + x) := by
      funext x; simp
    rw [hcomp, ← Measure.map_map e1.continuous.measurable (measurable_const_add (e1.symm a)),
        (MeasureTheory.measurePreserving_add_left volume (e1.symm a)).map_eq]
  have hμ_fin : IsLocallyFiniteMeasure μ := by
    refine ⟨fun y => ?_⟩
    have hopen : IsOpen (e1 '' Metric.ball (e1.symm y) 1) :=
      e1.toHomeomorph.isOpenMap _ Metric.isOpen_ball
    refine ⟨e1 '' Metric.ball (e1.symm y) 1,
      hopen.mem_nhds ⟨e1.symm y, Metric.mem_ball_self zero_lt_one, e1.apply_symm_apply y⟩, ?_⟩
    dsimp only [μ]
    rw [Measure.map_apply e1.continuous.measurable hopen.measurableSet,
        Set.preimage_image_eq _ e1.injective]
    exact MeasureTheory.measure_ball_lt_top
  have hmap_eq : (∫ y : R3, g y) = ∫ y : Fin 3 → ℝ, g (e1.symm y) ∂μ := by
    have h := MeasureTheory.integral_map (μ := (volume : Measure R3))
      e1.continuous.measurable.aemeasurable
      (hg_cont.comp e1.symm.continuous).aestronglyMeasurable
    simpa using h.symm
  rw [hmap_eq, Measure.isAddLeftInvariant_eq_smul μ volume, MeasureTheory.integral_smul_nnreal_measure]
  have hc_pos : (0 : ℝ) < (μ.addHaarScalarFactor volume : ℝ) := by
    have hc_ne : μ.addHaarScalarFactor volume ≠ 0 := by
      intro h0
      have hμ0 : μ = 0 := by
        rw [Measure.isAddLeftInvariant_eq_smul μ volume, h0, zero_smul]
      have huniv : (volume : Measure R3) Set.univ = 0 := by
        have h1 : μ Set.univ = 0 := by rw [hμ0]; simp
        dsimp only [μ] at h1
        rw [Measure.map_apply e1.continuous.measurable MeasurableSet.univ, Set.preimage_univ] at h1
        exact h1
      exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne (volume : Measure R3))) huniv
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc_ne)
  have hint_pi : Integrable (fun y : Fin 3 → ℝ => g (e1.symm y)) volume :=
    (hg_cont.comp e1.symm.continuous).integrable_of_hasCompactSupport
      (hcs.comp_homeomorph e1.symm.toHomeomorph)
  have hpi_pos : 0 < ∫ y : Fin 3 → ℝ, g (e1.symm y) ∂volume := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun y => bumpStd.nonneg) hint_pi]
    let B : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-(ε / 4)) (ε / 4))
    have hB_sub : B ⊆ Function.support (fun y : Fin 3 → ℝ => g (e1.symm y)) := by
      intro y hy
      have hnorm : ‖e1.symm y‖ ≤ ε / 2 := by
        have hsq : ‖e1.symm y‖ ^ 2 ≤ (ε / 2) ^ 2 := by
          rw [norm_sq_eq_sum]
          have hcoord : ∀ i : Fin 3, ((e1.symm y) i) ^ 2 ≤ (ε / 4) ^ 2 := by
            intro i
            have hi := hy i (Set.mem_univ i)
            have hyeq : (e1.symm y) i = y i := rfl
            rw [hyeq]
            rw [sq_le_sq, abs_of_pos (by positivity : 0 < ε / 4)]
            exact abs_le.mpr ⟨le_of_lt hi.1, le_of_lt hi.2⟩
          calc (∑ i : Fin 3, ((e1.symm y) i) ^ 2)
              ≤ ∑ _i : Fin 3, (ε / 4) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
            _ = 3 * (ε / 4) ^ 2 := by simp
            _ ≤ (ε / 2) ^ 2 := by nlinarith
        nlinarith [norm_nonneg (e1.symm y)]
      have hm : ε⁻¹ • e1.symm y ∈ Metric.closedBall (0 : R3) bumpStd.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hε)]
        change ε⁻¹ * ‖e1.symm y‖ ≤ 1 / 2
        rw [inv_mul_le_iff₀ hε]
        linarith
      rw [Function.mem_support]
      dsimp only [g]
      rw [bumpStd.one_of_mem_closedBall hm]
      exact one_ne_zero
    have hB_pos : 0 < (volume : Measure (Fin 3 → ℝ)) B := by
      dsimp only [B]
      rw [MeasureTheory.volume_pi_pi]
      refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => ?_)
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    exact lt_of_lt_of_le hB_pos (measure_mono hB_sub)
  exact smul_pos hc_pos hpi_pos

private noncomputable def mollKernel (ε : ℝ) (y : R3) : ℝ :=
  (mollMass ε)⁻¹ * (bumpStd (ε⁻¹ • y) : ℝ)

private lemma mollKernel_nonneg {ε : ℝ} (hε : 0 < ε) (y : R3) : 0 ≤ mollKernel ε y :=
  mul_nonneg (inv_nonneg.mpr (le_of_lt (mollMass_pos hε))) bumpStd.nonneg

private lemma mollKernel_contDiff (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollKernel ε) :=
  contDiff_const.mul (bumpStd.contDiff.comp (contDiff_const_smul ε⁻¹))

private lemma mollKernel_tsupport_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (mollKernel ε) ⊆ Metric.closedBall (0 : R3) ε := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  have hne : (bumpStd (ε⁻¹ • y) : ℝ) ≠ 0 := right_ne_zero_of_mul hy
  have hm : ε⁻¹ • y ∈ tsupport (bumpStd : R3 → ℝ) := subset_tsupport _ hne
  rw [bumpStd.tsupport_eq, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)] at hm
  rw [Metric.mem_closedBall, dist_zero_right]
  have hr : bumpStd.rOut = 1 := rfl
  rw [hr] at hm
  rwa [inv_mul_le_iff₀ hε, mul_one] at hm

private lemma mollKernel_hasCompactSupport {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (mollKernel ε) :=
  HasCompactSupport.of_support_subset_isCompact (ProperSpace.isCompact_closedBall 0 ε)
    ((subset_tsupport _).trans (mollKernel_tsupport_subset hε))

private lemma mollKernel_integral_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∫ y : R3, mollKernel ε y = 1 := by
  unfold mollKernel
  rw [MeasureTheory.integral_const_mul]
  exact inv_mul_cancel₀ (ne_of_gt (mollMass_pos hε))

private noncomputable def mollifyFn (ε : ℝ) (u : L2R3) (x : R3) : ℂ :=
  ((fun y : R3 => (mollKernel ε y : ℂ)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (u : R3 → ℂ)) x

private lemma mollifyFn_eq_integral (ε : ℝ) (u : L2R3) (x : R3) :
    mollifyFn ε u x = ∫ y : R3, (mollKernel ε y : ℂ) * (u : R3 → ℂ) (x - y) := rfl

private lemma mollifyFn_eq_integral_sub (ε : ℝ) (u : L2R3) (x : R3) :
    mollifyFn ε u x = ∫ z : R3, (mollKernel ε (x - z) : ℂ) * (u : R3 → ℂ) z := by
  rw [mollifyFn_eq_integral]
  have := MeasureTheory.integral_sub_left_eq_self
    (fun y : R3 => (mollKernel ε (x - y) : ℂ) * (u : R3 → ℂ) y) volume x
  simpa [sub_sub_cancel] using this

private lemma mollifyFn_contDiff {ε : ℝ} (hε : 0 < ε) (u : L2R3) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyFn ε u) := by
  have hcs_c : HasCompactSupport (fun y : R3 => (mollKernel ε y : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact (mollKernel_hasCompactSupport hε).isCompact
      (fun y hy => subset_tsupport _ (by simpa using hy))
  have hcd_c : ContDiff ℝ (⊤ : ℕ∞) (fun y : R3 => (mollKernel ε y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (mollKernel_contDiff ε)
  exact hcs_c.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℂ) hcd_c
    ((Lp.memLp u).locallyIntegrable one_le_two)

private lemma mollifyFn_fderiv {ε : ℝ} (hε : 0 < ε) (u : L2R3) (x : R3) (j : Fin 3) :
    fderiv ℝ (mollifyFn ε u) x (eVec j) =
      ∫ z : R3, (fderiv ℝ (mollKernel ε) (x - z) (eVec j) : ℂ) * (u : R3 → ℂ) z := by
  have hcd := mollifyFn_contDiff hε u
  have hdir : HasDerivAt (fun t : ℝ => mollifyFn ε u (x + t • eVec j))
      (fderiv ℝ (mollifyFn ε u) x (eVec j)) 0 := by
    have hp : HasDerivAt (fun t : ℝ => x + t • eVec j) (eVec j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec j)).const_add x
    have hx0 : x + (0 : ℝ) • eVec j = x := by simp
    have hd : HasFDerivAt (mollifyFn ε u)
        (fderiv ℝ (mollifyFn ε u) x) (x + (0 : ℝ) • eVec j) := by
      rw [hx0]; exact (hcd.differentiable (by simp) x).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hp
  let F : ℝ → R3 → ℂ := fun t z => (mollKernel ε ((x + t • eVec j) - z) : ℂ) * (u : R3 → ℂ) z
  let F' : ℝ → R3 → ℂ := fun t z =>
    (fderiv ℝ (mollKernel ε) ((x + t • eVec j) - z) (eVec j) : ℂ) * (u : R3 → ℂ) z
  have hF_eq : ∀ t : ℝ, mollifyFn ε u (x + t • eVec j) = ∫ z : R3, F t z := fun t =>
    mollifyFn_eq_integral_sub ε u (x + t • eVec j)
  have hdf_cont : Continuous (fun w : R3 => fderiv ℝ (mollKernel ε) w (eVec j)) :=
    ((mollKernel_contDiff ε).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_cs : HasCompactSupport (fun w : R3 => fderiv ℝ (mollKernel ε) w (eVec j)) :=
    hasCompactSupport_fderiv_eVec (mollKernel_hasCompactSupport hε) j
  obtain ⟨C, hC⟩ := hdf_cs.isCompact.exists_bound_of_continuousOn hdf_cont.continuousOn
  have hC_all : ∀ w : R3, ‖fderiv ℝ (mollKernel ε) w (eVec j)‖ ≤ max C 0 := by
    intro w
    by_cases hw : w ∈ tsupport (fun w : R3 => fderiv ℝ (mollKernel ε) w (eVec j))
    · exact (hC w hw).trans (le_max_left C 0)
    · rw [image_eq_zero_of_notMem_tsupport hw, norm_zero]; exact le_max_right C 0
  let B : Set R3 := Metric.closedBall x (ε + 1)
  let bound : R3 → ℝ := B.indicator (fun z => max C 0 * ‖(u : R3 → ℂ) z‖)
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    have hfin : volume B < ⊤ := (ProperSpace.isCompact_closedBall x (ε + 1)).measure_lt_top
    have : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hfin]⟩
    exact (((Lp.memLp u).restrict B).integrable one_le_two).norm.const_mul (max C 0)
  have hF_int : ∀ t : ℝ, Integrable (F t) volume := by
    intro t
    have hcomp_t : HasCompactSupport (fun z : R3 => (mollKernel ε ((x + t • eVec j) - z) : ℂ)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (ProperSpace.isCompact_closedBall (x + t • eVec j) ε) ?_
      intro z hz
      have hne : mollKernel ε ((x + t • eVec j) - z) ≠ 0 := by simpa using hz
      have hm := mollKernel_tsupport_subset hε (subset_tsupport _ hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hm
    have h1 : MemLp (fun z : R3 => (mollKernel ε ((x + t • eVec j) - z) : ℂ)) 2 volume :=
      memLp_of_continuous_hasCompactSupport
        (Complex.continuous_ofReal.comp ((mollKernel_contDiff ε).continuous.comp
          (continuous_const.sub continuous_id))) hcomp_t
    exact h1.integrable_mul (Lp.memLp u)
  have hF_deriv : ∀ z : R3, ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun s => F s z) (F' t z) t := by
    intro z t _
    have hpath : HasDerivAt (fun s : ℝ => (x + s • eVec j) - z) (eVec j) t := by
      have h1 : HasDerivAt (fun s : ℝ => x + s • eVec j) (eVec j) t := by
        simpa using ((hasDerivAt_id t).smul_const (eVec j)).const_add x
      exact h1.sub_const z
    have hker : HasDerivAt (fun s : ℝ => mollKernel ε ((x + s • eVec j) - z))
        (fderiv ℝ (mollKernel ε) ((x + t • eVec j) - z) (eVec j)) t :=
      ((mollKernel_contDiff ε).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hpath
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hker).mul_const ((u : R3 → ℂ) z)
  have hF'_bound : ∀ z : R3, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t z‖ ≤ bound z := by
    intro z t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    dsimp only [bound]
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz]
      dsimp [F']
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hC_all _) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hz]
      have hgt : ε + 1 < ‖z - x‖ := by
        simpa [B, Metric.mem_closedBall, dist_eq_norm] using hz
      have hnot : (x + t • eVec j) - z ∉ tsupport (mollKernel ε) := by
        intro hm
        have hle := mollKernel_tsupport_subset hε hm
        rw [Metric.mem_closedBall, dist_zero_right] at hle
        have htri : ‖z - x‖ ≤ ‖(x + t • eVec j) - z‖ + ‖t • eVec j‖ := by
          calc ‖z - x‖ = ‖(t • eVec j) - ((x + t • eVec j) - z)‖ := by abel_nf
            _ ≤ ‖t • eVec j‖ + ‖(x + t • eVec j) - z‖ := norm_sub_le _ _
            _ = ‖(x + t • eVec j) - z‖ + ‖t • eVec j‖ := add_comm _ _
        rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one] at htri
        linarith
      have hev : mollKernel ε =ᶠ[𝓝 ((x + t • eVec j) - z)] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      dsimp [F']
      rw [hev.fderiv_eq]; simp
  have hF'_meas : AEStronglyMeasurable (F' 0) volume :=
    (Complex.continuous_ofReal.comp (hdf_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall fun t => (hF_int t).aestronglyMeasurable) (hF_int 0)
    hF'_meas (ae_of_all _ hF'_bound) hbound_int (ae_of_all _ hF_deriv)).2
  have hdir2 : HasDerivAt (fun t : ℝ => mollifyFn ε u (x + t • eVec j)) (∫ z : R3, F' 0 z) 0 := by
    simpa [hF_eq] using hmain
  have heq := hdir.unique hdir2
  simpa [F'] using heq

private lemma mollifyFn_fderiv_of_isWeakDeriv {ε : ℝ} (hε : 0 < ε) {u v : L2R3} {j : Fin 3}
    (huv : IsWeakDeriv j u v) (x : R3) :
    fderiv ℝ (mollifyFn ε u) x (eVec j) = mollifyFn ε v x := by
  rw [mollifyFn_fderiv hε u x j, mollifyFn_eq_integral_sub]
  let φ : R3 → ℂ := fun z => (mollKernel ε (x - z) : ℂ)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    Complex.ofRealCLM.contDiff.comp ((mollKernel_contDiff ε).comp (contDiff_const.sub contDiff_id))
  have hφ_cs : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (ProperSpace.isCompact_closedBall x ε) ?_
    intro z hz
    have hne : mollKernel ε (x - z) ≠ 0 := by simpa [φ] using hz
    have hm := mollKernel_tsupport_subset hε (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hm
  have hderiv_φ : ∀ z : R3, fderiv ℝ φ z (eVec j) = -(fderiv ℝ (mollKernel ε) (x - z) (eVec j) : ℂ) := by
    intro z
    have h1 : HasFDerivAt (fun w : R3 => x - w) (-ContinuousLinearMap.id ℝ R3) z :=
      (hasFDerivAt_id z).const_sub x
    have h2 : HasFDerivAt (fun w : R3 => mollKernel ε (x - w))
        ((fderiv ℝ (mollKernel ε) (x - z)).comp (-ContinuousLinearMap.id ℝ R3)) z :=
      ((mollKernel_contDiff ε).differentiable (by simp) _).hasFDerivAt.comp z h1
    have h3 : HasFDerivAt φ
        (Complex.ofRealCLM.comp ((fderiv ℝ (mollKernel ε) (x - z)).comp (-ContinuousLinearMap.id ℝ R3))) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z h2
    rw [h3.fderiv]
    simp
  have hweak := huv φ hφ_cd hφ_cs
  simp_rw [hderiv_φ, mul_neg, MeasureTheory.integral_neg] at hweak
  have hneg := congrArg Neg.neg hweak
  simp only [neg_neg] at hneg
  simpa [φ, mul_comm] using hneg

private lemma mollifyFn_sub_lintegral_le {ε : ℝ} (hε : 0 < ε) (u : L2R3) :
    (∫⁻ x : R3, ‖mollifyFn ε u x - (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) ≤
      ∫⁻ y : R3, ENNReal.ofReal (mollKernel ε y) *
        (∫⁻ x : R3, ‖(u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) := by
  have hint_k : Integrable (mollKernel ε) volume :=
    (mollKernel_contDiff ε).continuous.integrable_of_hasCompactSupport (mollKernel_hasCompactSupport hε)
  have hpt : ∀ x : R3,
      ‖mollifyFn ε u x - (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ y : R3, ENNReal.ofReal (mollKernel ε y) * ‖(u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ) := by
    intro x
    have hdiff : mollifyFn ε u x - (u : R3 → ℂ) x =
        ∫ y : R3, (mollKernel ε y : ℂ) * ((u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x) := by
      have h1 : Integrable (fun y : R3 => (mollKernel ε y : ℂ) * (u : R3 → ℂ) (x - y)) volume := by
        have hker_mem : MemLp (fun y : R3 => (mollKernel ε y : ℂ)) 2 volume :=
          memLp_of_continuous_hasCompactSupport
            (Complex.continuous_ofReal.comp (mollKernel_contDiff ε).continuous)
            (HasCompactSupport.of_support_subset_isCompact (mollKernel_hasCompactSupport hε).isCompact
              (fun y hy => subset_tsupport _ (by simpa using hy)))
        have hu_shift : MemLp (fun y : R3 => (u : R3 → ℂ) (x - y)) 2 volume :=
          (Lp.memLp u).comp_measurePreserving (measurePreserving_sub_left_R3 x)
        exact hker_mem.integrable_mul hu_shift
      have h2 : Integrable (fun y : R3 => (mollKernel ε y : ℂ) * (u : R3 → ℂ) x) volume :=
        (Complex.continuous_ofReal.comp (mollKernel_contDiff ε).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (mollKernel_hasCompactSupport hε).isCompact
            (fun y hy => subset_tsupport _ (by simpa using hy))) |>.mul_const _
      have hof : (∫ y : R3, (mollKernel ε y : ℂ)) = ((∫ y : R3, mollKernel ε y : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hint_k
      have hconst : (∫ y : R3, (mollKernel ε y : ℂ) * (u : R3 → ℂ) x) = (u : R3 → ℂ) x := by
        rw [MeasureTheory.integral_mul_const, hof, mollKernel_integral_eq_one hε,
            Complex.ofReal_one, one_mul]
      calc mollifyFn ε u x - (u : R3 → ℂ) x
          = (∫ y : R3, (mollKernel ε y : ℂ) * (u : R3 → ℂ) (x - y)) -
              (∫ y : R3, (mollKernel ε y : ℂ) * (u : R3 → ℂ) x) := by rw [mollifyFn_eq_integral, hconst]
        _ = ∫ y : R3, ((mollKernel ε y : ℂ) * (u : R3 → ℂ) (x - y) -
              (mollKernel ε y : ℂ) * (u : R3 → ℂ) x) := (MeasureTheory.integral_sub h1 h2).symm
        _ = ∫ y : R3, (mollKernel ε y : ℂ) * ((u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x) := by
              congr 1; funext y; ring
    rw [hdiff]
    have hnorm : ‖∫ y : R3, (mollKernel ε y : ℂ) * ((u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x)‖ₑ ≤
        ∫⁻ y : R3, ENNReal.ofReal (mollKernel ε y) * ‖(u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x‖ₑ := by
      refine (MeasureTheory.enorm_integral_le_lintegral_enorm _).trans_eq ?_
      congr 1; funext y
      rw [enorm_mul, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (mollKernel_nonneg hε y)]
    have hcs : (∫⁻ y : R3, ENNReal.ofReal (mollKernel ε y) * ‖(u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x‖ₑ) ^ (2 : ℝ) ≤
        (∫⁻ y : R3, ENNReal.ofReal (mollKernel ε y)) *
          (∫⁻ y : R3, ENNReal.ofReal (mollKernel ε y) * ‖(u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) := by
      let f1 : R3 → ℝ≥0∞ := fun y => (ENNReal.ofReal (mollKernel ε y)) ^ (2⁻¹ : ℝ)
      let f2 : R3 → ℝ≥0∞ := fun y => (ENNReal.ofReal (mollKernel ε y)) ^ (2⁻¹ : ℝ) *
        ‖(u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x‖ₑ
      have hprod : (fun y => ENNReal.ofReal (mollKernel ε y) * ‖(u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x‖ₑ) =
          fun y => f1 y * f2 y := by
        funext y
        dsimp only [f1, f2]
        rw [← mul_assoc]
        congr 1
        by_cases h0 : ENNReal.ofReal (mollKernel ε y) = 0
        · simp [h0]
        · rw [← ENNReal.rpow_add (2⁻¹ : ℝ) (2⁻¹ : ℝ) h0 ENNReal.ofReal_ne_top]
          norm_num
      have hf1_m : AEMeasurable f1 volume :=
        ((ENNReal.measurable_ofReal.comp (mollKernel_contDiff ε).continuous.measurable).pow_const _).aemeasurable
      have hf2_m : AEMeasurable f2 volume := by
        have hu_m : AEStronglyMeasurable (fun y : R3 => (u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x) volume :=
          ((Lp.aestronglyMeasurable u).comp_measurePreserving (measurePreserving_sub_left_R3 x)).sub
            aestronglyMeasurable_const
        exact hf1_m.mul hu_m.enorm
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hf1_m hf2_m
      have hf1_sq : (fun y => f1 y ^ (2 : ℝ)) = fun y => ENNReal.ofReal (mollKernel ε y) := by
        funext y; dsimp [f1]; rw [← ENNReal.rpow_mul]; norm_num
      have hf2_sq : (fun y => f2 y ^ (2 : ℝ)) =
          fun y => ENNReal.ofReal (mollKernel ε y) * ‖(u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ) := by
        funext y; dsimp [f2]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num
      rw [hprod]
      calc (∫⁻ y, f1 y * f2 y) ^ (2 : ℝ)
          ≤ ((∫⁻ y, f1 y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫⁻ y, f2 y ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hh (by norm_num)
        _ = (∫⁻ y, f1 y ^ (2 : ℝ)) * (∫⁻ y, f2 y ^ (2 : ℝ)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            norm_num
        _ = _ := by rw [hf1_sq, hf2_sq]
    have hker_one : (∫⁻ y : R3, ENNReal.ofReal (mollKernel ε y)) = 1 := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ (mollKernel_nonneg hε)),
          mollKernel_integral_eq_one hε, ENNReal.ofReal_one]
    rw [hker_one, one_mul] at hcs
    exact (ENNReal.rpow_le_rpow hnorm (by norm_num)).trans hcs
  calc (∫⁻ x : R3, ‖mollifyFn ε u x - (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ))
      ≤ ∫⁻ x : R3, ∫⁻ y : R3, ENNReal.ofReal (mollKernel ε y) *
          ‖(u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ) :=
        MeasureTheory.lintegral_mono hpt
    _ = ∫⁻ y : R3, ∫⁻ x : R3, ENNReal.ofReal (mollKernel ε y) *
          ‖(u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ) := by
        have hm_fst : AEMeasurable (fun p : R3 × R3 => (u : R3 → ℂ) p.1) (volume.prod volume) :=
          (Lp.aestronglyMeasurable u).aemeasurable.comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure R3)) (ν := (volume : Measure R3)))
        have hm_sub : AEMeasurable (fun p : R3 × R3 => (u : R3 → ℂ) (p.1 - p.2)) (volume.prod volume) := by
          have hmp : MeasurePreserving (fun p : R3 × R3 => (p.1 - p.2, p.2)) (volume.prod volume) (volume.prod volume) :=
            MeasureTheory.measurePreserving_sub_prod volume volume
          exact hm_fst.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
        have hm_all : AEMeasurable (fun p : R3 × R3 =>
            ENNReal.ofReal (mollKernel ε p.2) * ‖(u : R3 → ℂ) (p.1 - p.2) - (u : R3 → ℂ) p.1‖ₑ ^ (2 : ℝ))
            (volume.prod volume) :=
          ((ENNReal.measurable_ofReal.comp (mollKernel_contDiff ε).continuous.measurable).comp
            measurable_snd).aemeasurable.mul
            (((hm_sub.sub hm_fst).aestronglyMeasurable.enorm).pow_const (2 : ℝ))
        exact MeasureTheory.lintegral_lintegral_swap hm_all
    _ = ∫⁻ y : R3, ENNReal.ofReal (mollKernel ε y) *
          (∫⁻ x : R3, ‖(u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) := by
        congr 1; funext y
        have hm_x : AEMeasurable (fun x : R3 => ‖(u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) volume :=
          ((((Lp.aestronglyMeasurable u).comp_measurePreserving
            (MeasureTheory.measurePreserving_sub_right volume y)).sub
            (Lp.aestronglyMeasurable u)).enorm).pow_const (2 : ℝ)
        exact MeasureTheory.lintegral_const_mul'' _ hm_x

private lemma mollifyFn_memLp_and_dist {ε : ℝ} (hε : 0 < ε) (u : L2R3) :
    ∃ hmem : MemLp (mollifyFn ε u) 2 volume,
      ‖hmem.toLp (mollifyFn ε u) - u‖ ^ 2 ≤
        ∫ y : R3, mollKernel ε y * ‖translateL2 (-y) u - u‖ ^ 2 := by
  have hsub_le : ∀ y : R3,
      (∫⁻ x : R3, ‖(u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) =
        ENNReal.ofReal (‖translateL2 (-y) u - u‖ ^ 2) := by
    intro y
    have hae : (fun x : R3 => ‖(u : R3 → ℂ) (x - y) - (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) =ᵐ[volume]
        fun x : R3 => ENNReal.ofReal (‖(⇑(translateL2 (-y) u - u)) x‖ ^ 2) := by
      filter_upwards [Lp.coeFn_sub (translateL2 (-y) u) u, translateL2_ae (-y) u] with x h1 h2
      rw [enorm_sq_eq_ofReal_norm, h1, Pi.sub_apply, h2, ← sub_eq_add_neg x y]
    rw [MeasureTheory.lintegral_congr_ae hae,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          ((Lp.memLp (translateL2 (-y) u - u)).integrable_norm_rpow (by norm_num) (by norm_num)
            |> fun hi => hi.congr (ae_of_all _ fun x => by simp))
          (ae_of_all _ fun x => sq_nonneg _),
        ← norm_sq_L2_eq_integral]
  have hlint := mollifyFn_sub_lintegral_le hε u
  simp_rw [hsub_le] at hlint
  have hcont_t : Continuous (fun y : R3 => mollKernel ε y * ‖translateL2 (-y) u - u‖ ^ 2) :=
    (mollKernel_contDiff ε).continuous.mul (((continuous_translateL2_neg u).sub continuous_const).norm.pow 2)
  have hint_rhs : Integrable (fun y : R3 => mollKernel ε y * ‖translateL2 (-y) u - u‖ ^ 2) volume :=
    hcont_t.integrable_of_hasCompactSupport (mollKernel_hasCompactSupport hε).mul_right
  have hrhs_eq : (∫⁻ y : R3, ENNReal.ofReal (mollKernel ε y) * ENNReal.ofReal (‖translateL2 (-y) u - u‖ ^ 2)) =
      ENNReal.ofReal (∫ y : R3, mollKernel ε y * ‖translateL2 (-y) u - u‖ ^ 2) := by
    simp_rw [← ENNReal.ofReal_mul (mollKernel_nonneg hε _)]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_rhs
      (ae_of_all _ fun y => mul_nonneg (mollKernel_nonneg hε y) (sq_nonneg _))).symm
  rw [hrhs_eq] at hlint
  have hdiff_mem : MemLp (fun x : R3 => mollifyFn ε u x - (u : R3 → ℂ) x) 2 volume := by
    refine ⟨(mollifyFn_contDiff hε u).continuous.aestronglyMeasurable.sub (Lp.aestronglyMeasurable u), ?_⟩
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lt_of_le_of_lt hlint ENNReal.ofReal_lt_top).ne
  have hmem : MemLp (mollifyFn ε u) 2 volume := by
    have hadd := hdiff_mem.add (Lp.memLp u)
    have heq : (fun x : R3 => mollifyFn ε u x - (u : R3 → ℂ) x) + (u : R3 → ℂ) = mollifyFn ε u := by
      funext x; simp
    rwa [heq] at hadd
  refine ⟨hmem, ?_⟩
  have hnorm_sq : ‖hmem.toLp (mollifyFn ε u) - u‖ ^ 2 =
      (∫⁻ x : R3, ‖mollifyFn ε u x - (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ)).toReal := by
    rw [norm_sq_L2_eq_integral]
    have hae : (fun x : R3 => ‖(⇑(hmem.toLp (mollifyFn ε u) - u)) x‖ ^ 2) =ᵐ[volume]
        fun x : R3 => ‖mollifyFn ε u x - (u : R3 → ℂ) x‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub (hmem.toLp (mollifyFn ε u)) u, MemLp.coeFn_toLp hmem] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [MeasureTheory.integral_congr_ae hae]
    have hint_d : Integrable (fun x : R3 => ‖mollifyFn ε u x - (u : R3 → ℂ) x‖ ^ 2) volume :=
      (hdiff_mem.integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (ae_of_all _ fun x => by simp)
    have hl : (∫⁻ x : R3, ‖mollifyFn ε u x - (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) =
        ENNReal.ofReal (∫ x : R3, ‖mollifyFn ε u x - (u : R3 → ℂ) x‖ ^ 2) := by
      simp_rw [enorm_sq_eq_ofReal_norm]
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_d
        (ae_of_all _ fun _ => sq_nonneg _)).symm
    rw [hl, ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)]
  rw [hnorm_sq]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
  rwa [ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun y =>
    mul_nonneg (mollKernel_nonneg hε y) (sq_nonneg _))] at this

private lemma mollify_approx_L2 (u : L2R3) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ hmem : MemLp (mollifyFn ε u) 2 volume, ‖hmem.toLp (mollifyFn ε u) - u‖ < δ := by
  have htr := Metric.tendsto_nhds.mp (translateL2_tendsto_zero u) (δ / 2) (by linarith)
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.eventually_nhds_iff.mp htr
  refine ⟨ε₀, hε₀_pos, fun ε hε hε_lt => ?_⟩
  obtain ⟨hmem, hdist⟩ := mollifyFn_memLp_and_dist hε u
  refine ⟨hmem, ?_⟩
  have hbd : ∀ y : R3, mollKernel ε y * ‖translateL2 (-y) u - u‖ ^ 2 ≤
      mollKernel ε y * (δ / 2) ^ 2 := by
    intro y
    by_cases hy : y ∈ tsupport (mollKernel ε)
    · have hle : ‖y‖ ≤ ε := by
        have := mollKernel_tsupport_subset hε hy
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hneg : dist (-y) 0 < ε₀ := by
        rw [dist_zero_right, norm_neg]; exact lt_of_le_of_lt hle hε_lt
      have hlt : ‖translateL2 (-y) u - u‖ < δ / 2 := by
        simpa [dist_eq_norm] using hε₀ hneg
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hlt) 2)
        (mollKernel_nonneg hε y)
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
  have hint_l : Integrable (fun y : R3 => mollKernel ε y * ‖translateL2 (-y) u - u‖ ^ 2) volume :=
    ((mollKernel_contDiff ε).continuous.mul
      (((continuous_translateL2_neg u).sub continuous_const).norm.pow 2)).integrable_of_hasCompactSupport
      (mollKernel_hasCompactSupport hε).mul_right
  have hint_r : Integrable (fun y : R3 => mollKernel ε y * (δ / 2) ^ 2) volume :=
    ((mollKernel_contDiff ε).continuous.integrable_of_hasCompactSupport
      (mollKernel_hasCompactSupport hε)).mul_const _
  have hle_int := MeasureTheory.integral_mono hint_l hint_r hbd
  rw [MeasureTheory.integral_mul_const, mollKernel_integral_eq_one hε, one_mul] at hle_int
  have hsq_lt : ‖hmem.toLp (mollifyFn ε u) - u‖ ^ 2 < δ ^ 2 := by
    have : (δ / 2) ^ 2 < δ ^ 2 := by nlinarith
    linarith
  nlinarith [norm_nonneg (hmem.toLp (mollifyFn ε u) - u)]

/-! Smooth cutoff and density of `C_c^∞(ℝ³, ℂ)` in `L²` and `H¹` -/

private noncomputable def cutoffFn (R : ℝ) (x : R3) : ℂ :=
  ((bumpStd (R⁻¹ • x) : ℝ) : ℂ)

private lemma cutoffFn_contDiff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoffFn R) :=
  Complex.ofRealCLM.contDiff.comp (bumpStd.contDiff.comp (contDiff_const_smul R⁻¹))

private lemma cutoffFn_hasCompactSupport {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoffFn R) := by
  refine HasCompactSupport.of_support_subset_isCompact (ProperSpace.isCompact_closedBall 0 R) ?_
  intro x hx
  have hne : (bumpStd (R⁻¹ • x) : ℝ) ≠ 0 := by simpa [cutoffFn] using hx
  have hm := subset_tsupport _ hne
  rw [bumpStd.tsupport_eq, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hm
  have hr : bumpStd.rOut = 1 := rfl
  rw [hr, inv_mul_le_iff₀ hR, mul_one] at hm
  rwa [Metric.mem_closedBall, dist_zero_right]

private lemma cutoffFn_norm_le_one (R : ℝ) (x : R3) : ‖cutoffFn R x‖ ≤ 1 := by
  simp only [cutoffFn, Complex.norm_real, Real.norm_of_nonneg bumpStd.nonneg]
  exact bumpStd.le_one

private lemma cutoffFn_eq_one {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ ≤ R / 2) :
    cutoffFn R x = 1 := by
  simp only [cutoffFn]
  have hm : R⁻¹ • x ∈ Metric.closedBall (0 : R3) bumpStd.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR)]
    change R⁻¹ * ‖x‖ ≤ 1 / 2
    rw [inv_mul_le_iff₀ hR]
    linarith
  rw [bumpStd.one_of_mem_closedBall hm, Complex.ofReal_one]

private lemma cutoffFn_fderiv_bound :
    ∃ C_cut : ℝ, 0 ≤ C_cut ∧ ∀ (R : ℝ), 0 < R → ∀ (x : R3) (j : Fin 3),
      ‖fderiv ℝ (cutoffFn R) x (eVec j)‖ ≤ C_cut / R := by
  have hcont : Continuous (fun y : R3 => ‖fderiv ℝ (bumpStd : R3 → ℝ) y‖) :=
    ((bumpStd.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := (ProperSpace.isCompact_closedBall (0 : R3) 1).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun R hR x j => ?_⟩
  have h1 : HasFDerivAt (fun y : R3 => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h2 : HasFDerivAt (fun y : R3 => (bumpStd (R⁻¹ • y) : ℝ))
      ((fderiv ℝ (bumpStd : R3 → ℝ) (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ R3)) x :=
    ((bumpStd.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasFDerivAt.comp x h1
  have h3 : HasFDerivAt (cutoffFn R)
      (Complex.ofRealCLM.comp ((fderiv ℝ (bumpStd : R3 → ℝ) (R⁻¹ • x)).comp
        (R⁻¹ • ContinuousLinearMap.id ℝ R3))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h2
  rw [h3.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, Complex.norm_real, map_smul,
    Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hR)]
  have hle : |fderiv ℝ (bumpStd : R3 → ℝ) (R⁻¹ • x) (eVec j)| ≤ max C 0 := by
    by_cases hm : R⁻¹ • x ∈ Metric.closedBall (0 : R3) 1
    · have hb1 : ‖fderiv ℝ (bumpStd : R3 → ℝ) (R⁻¹ • x) (eVec j)‖ ≤
          ‖fderiv ℝ (bumpStd : R3 → ℝ) (R⁻¹ • x)‖ * ‖eVec j‖ := ContinuousLinearMap.le_opNorm _ _
      rw [norm_eVec, mul_one, Real.norm_eq_abs] at hb1
      have hb2 : ‖fderiv ℝ (bumpStd : R3 → ℝ) (R⁻¹ • x)‖ ≤ C := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hC (R⁻¹ • x) hm
      exact (hb1.trans hb2).trans (le_max_left C 0)
    · have hnot : R⁻¹ • x ∉ tsupport (bumpStd : R3 → ℝ) := by
        rw [bumpStd.tsupport_eq]; exact hm
      have hev : (bumpStd : R3 → ℝ) =ᶠ[𝓝 (R⁻¹ • x)] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [hev.fderiv_eq]; simp
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hR))

private lemma cutoff_mul_tendsto_L2 {f : R3 → ℂ} (hf : MemLp f 2 volume) :
    Tendsto (fun n : ℕ => ∫ x : R3, ‖(cutoffFn ((n : ℝ) + 1) x - 1) * f x‖ ^ 2) atTop (𝓝 0) := by
  have hbound_int : Integrable (fun x : R3 => 4 * ‖f x‖ ^ 2) volume :=
    ((hf.integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (ae_of_all _ fun x => by simp)).const_mul 4
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun x : R3 => ‖(cutoffFn ((n : ℝ) + 1) x - 1) * f x‖ ^ 2) volume :=
    fun n => ((((cutoffFn_contDiff ((n : ℝ) + 1)).continuous.sub continuous_const).aestronglyMeasurable.mul
      hf.aestronglyMeasurable).norm.pow 2)
  have hbound : ∀ n : ℕ, ∀ᵐ x : R3 ∂volume,
      ‖‖(cutoffFn ((n : ℝ) + 1) x - 1) * f x‖ ^ 2‖ ≤ 4 * ‖f x‖ ^ 2 := by
    intro n
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have hle : ‖cutoffFn ((n : ℝ) + 1) x - 1‖ ≤ 2 := by
      calc ‖cutoffFn ((n : ℝ) + 1) x - 1‖
          ≤ ‖cutoffFn ((n : ℝ) + 1) x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by linarith [cutoffFn_norm_le_one ((n : ℝ) + 1) x, norm_one (α := ℂ)]
        _ = 2 := by norm_num
    have hsq : ‖cutoffFn ((n : ℝ) + 1) x - 1‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (cutoffFn ((n : ℝ) + 1) x - 1)]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hlim : ∀ᵐ x : R3 ∂volume,
      Tendsto (fun n : ℕ => ‖(cutoffFn ((n : ℝ) + 1) x - 1) * f x‖ ^ 2) atTop (𝓝 0) := by
    refine ae_of_all _ fun x => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖x‖)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hx : ‖x‖ ≤ ((n : ℝ) + 1) / 2 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    rw [cutoffFn_eq_one hR hx, sub_self, zero_mul, norm_zero, zero_pow (by norm_num)]
  simpa using MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => 4 * ‖f x‖ ^ 2)
    hmeas hbound_int hbound hlim

private lemma exists_ccinfty_approx_L2 (u : L2R3) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (φ : R3 → ℂ) (hcd : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ),
      ‖(memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ - u‖ < δ := by
  obtain ⟨ε₀, hε₀, hmol⟩ := mollify_approx_L2 u (by linarith : 0 < δ / 2)
  obtain ⟨hmem, hdist1⟩ := hmol (ε₀ / 2) (by linarith) (by linarith)
  let f : R3 → ℂ := mollifyFn (ε₀ / 2) u
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := mollifyFn_contDiff (by linarith) u
  have hcut := Metric.tendsto_atTop.mp (cutoff_mul_tendsto_L2 hmem) ((δ / 2) ^ 2) (sq_pos_of_pos (by linarith))
  obtain ⟨N, hN⟩ := hcut
  let R : ℝ := (N : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  let φ : R3 → ℂ := fun x => cutoffFn R x * f x
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := (cutoffFn_contDiff R).mul hf_cd
  have hφ_cs : HasCompactSupport φ := (cutoffFn_hasCompactSupport hR_pos).mul_right
  refine ⟨φ, hφ_cd, hφ_cs, ?_⟩
  let φL : L2R3 := (memLp_of_continuous_hasCompactSupport hφ_cd.continuous hφ_cs).toLp φ
  let fL : L2R3 := hmem.toLp f
  have hdist2 : ‖φL - fL‖ < δ / 2 := by
    have hsq : ‖φL - fL‖ ^ 2 < (δ / 2) ^ 2 := by
      rw [norm_sq_L2_eq_integral]
      have hae : (fun x : R3 => ‖(⇑(φL - fL)) x‖ ^ 2) =ᵐ[volume]
          fun x : R3 => ‖(cutoffFn R x - 1) * f x‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub φL fL,
          MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hφ_cd.continuous hφ_cs),
          MemLp.coeFn_toLp hmem] with x h1 h2 h3
        dsimp only [φL, fL] at h1
        rw [h1, Pi.sub_apply, h2, h3]; dsimp [φ, f]; congr 2; ring
      rw [MeasureTheory.integral_congr_ae hae]
      have hspec := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)] at hspec
      exact hspec
    nlinarith [norm_nonneg (φL - fL)]
  calc ‖φL - u‖
      = ‖(φL - fL) + (fL - u)‖ := by abel_nf
    _ ≤ ‖φL - fL‖ + ‖fL - u‖ := norm_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add hdist2 hdist1
    _ = δ := add_halves δ

private lemma eq_zero_of_integral_ccinfty_eq_zero {v : L2R3}
    (hv : ∀ φ : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x : R3, (v : R3 → ℂ) x * φ x = 0) : v = 0 := by
  by_contra hne
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hne
  let vbar_fn : R3 → ℂ := fun x => conj ((v : R3 → ℂ) x)
  have hvbar_mem : MemLp vbar_fn 2 volume := by
    refine ⟨Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v), ?_⟩
    have hEq : eLpNorm vbar_fn 2 volume = eLpNorm (v : R3 → ℂ) 2 volume := by
      apply eLpNorm_congr_norm_ae
      filter_upwards with x
      simp [vbar_fn]
    rw [hEq]
    exact Lp.eLpNorm_lt_top v
  let vbar : L2R3 := hvbar_mem.toLp vbar_fn
  obtain ⟨φ, hcd, hcs, happrox⟩ := exists_ccinfty_approx_L2 vbar (by linarith : 0 < ‖v‖ / 2)
  let φL : L2R3 := (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ
  have hinner_zero : ⟪vbar, φL⟫_ℂ = 0 := by
    rw [L2.inner_def]
    have hae : (fun x : R3 => ⟪(vbar : R3 → ℂ) x, (φL : R3 → ℂ) x⟫_ℂ) =ᵐ[volume]
        fun x : R3 => (v : R3 → ℂ) x * φ x := by
      filter_upwards [MemLp.coeFn_toLp hvbar_mem,
        MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hcd.continuous hcs)] with x h1 h2
      rw [h1, h2]
      simp [vbar_fn, mul_comm]
    rw [MeasureTheory.integral_congr_ae hae]
    exact hv φ hcd hcs
  have hvbar_norm : ‖vbar‖ = ‖v‖ := by
    have hsq : ‖vbar‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_L2_eq_integral, norm_sq_L2_eq_integral]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hvbar_mem] with x hx
      rw [hx]; simp [vbar_fn]
    nlinarith [norm_nonneg vbar, norm_nonneg v]
  have hcs_ineq : ‖vbar‖ ^ 2 ≤ ‖vbar‖ * ‖φL - vbar‖ := by
    have hsub : ⟪vbar, vbar⟫_ℂ = -⟪vbar, φL - vbar⟫_ℂ := by
      rw [inner_sub_right, hinner_zero, zero_sub, neg_neg]
    have hre : ‖vbar‖ ^ 2 = (-⟪vbar, φL - vbar⟫_ℂ).re := by
      rw [← hsub]; exact (inner_self_eq_norm_sq (𝕜 := ℂ) vbar).symm
    calc ‖vbar‖ ^ 2 = (-⟪vbar, φL - vbar⟫_ℂ).re := hre
      _ ≤ ‖-⟪vbar, φL - vbar⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖⟪vbar, φL - vbar⟫_ℂ‖ := norm_neg _
      _ ≤ ‖vbar‖ * ‖φL - vbar‖ := norm_inner_le_norm vbar (φL - vbar)
  rw [hvbar_norm, sq] at hcs_ineq
  have : ‖v‖ ≤ ‖φL - vbar‖ := le_of_mul_le_mul_left hcs_ineq hpos
  linarith

private lemma isWeakDeriv_unique {j : Fin 3} {u v₁ v₂ : L2R3}
    (h1 : IsWeakDeriv j u v₁) (h2 : IsWeakDeriv j u v₂) : v₁ = v₂ := by
  apply sub_eq_zero.mp
  apply eq_zero_of_integral_ccinfty_eq_zero
  intro φ hcd hcs
  have hint1 : Integrable (fun x : R3 => (v₁ : R3 → ℂ) x * φ x) volume :=
    (Lp.memLp v₁).integrable_mul (memLp_of_continuous_hasCompactSupport hcd.continuous hcs)
  have hint2 : Integrable (fun x : R3 => (v₂ : R3 → ℂ) x * φ x) volume :=
    (Lp.memLp v₂).integrable_mul (memLp_of_continuous_hasCompactSupport hcd.continuous hcs)
  have hae : (fun x : R3 => (⇑(v₁ - v₂)) x * φ x) =ᵐ[volume]
      fun x : R3 => (v₁ : R3 → ℂ) x * φ x - (v₂ : R3 → ℂ) x * φ x := by
    filter_upwards [Lp.coeFn_sub v₁ v₂] with x hx
    rw [hx, Pi.sub_apply, sub_mul]
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_sub hint1 hint2]
  have heq := (h1 φ hcd hcs).symm.trans (h2 φ hcd hcs)
  have hneg := congrArg Neg.neg heq
  simp only [neg_neg] at hneg
  rw [hneg, sub_self]

private lemma isWeakDeriv_weakDeriv {j : Fin 3} {u : L2R3} (hu : InH1 u) :
    IsWeakDeriv j u (weakDeriv j u) := by
  unfold weakDeriv
  rw [dif_pos (hu j)]
  exact (hu j).choose_spec

private lemma weakDeriv_eq_of_isWeakDeriv {j : Fin 3} {u v : L2R3} (h : IsWeakDeriv j u v) :
    weakDeriv j u = v := by
  have hex : ∃ w : L2R3, IsWeakDeriv j u w := ⟨v, h⟩
  have hspec : IsWeakDeriv j u (weakDeriv j u) := by
    unfold weakDeriv; rw [dif_pos hex]; exact hex.choose_spec
  exact isWeakDeriv_unique hspec h

private lemma exists_ccinfty_approx_H1 {u : L2R3} (hu : InH1 u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (φ : R3 → ℂ) (hcd : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ),
      ‖(memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ - u‖ < δ ∧
      ∀ j : Fin 3,
        ‖weakDeriv j ((memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ) -
          weakDeriv j u‖ < δ := by
  obtain ⟨ε₀, hε₀, hm0⟩ := mollify_approx_L2 u (by linarith : 0 < δ / 2)
  have hmj : ∀ j : Fin 3, ∃ εj > 0, ∀ ε : ℝ, 0 < ε → ε < εj →
      ∃ hm : MemLp (mollifyFn ε (weakDeriv j u)) 2 volume,
        ‖hm.toLp (mollifyFn ε (weakDeriv j u)) - weakDeriv j u‖ < δ / 2 :=
    fun j => mollify_approx_L2 (weakDeriv j u) (by linarith : 0 < δ / 2)
  choose εj hεj_pos hεj using hmj
  have hmin_pos : 0 < min ε₀ (min (εj 0) (min (εj 1) (εj 2))) :=
    lt_min hε₀ (lt_min (hεj_pos 0) (lt_min (hεj_pos 1) (hεj_pos 2)))
  let ε : ℝ := min ε₀ (min (εj 0) (min (εj 1) (εj 2))) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt0 : ε < ε₀ := by
    have : min ε₀ (min (εj 0) (min (εj 1) (εj 2))) ≤ ε₀ := min_le_left _ _
    dsimp [ε]; linarith
  have hε_ltj : ∀ j : Fin 3, ε < εj j := fun j => by
    have hle : min ε₀ (min (εj 0) (min (εj 1) (εj 2))) ≤ εj j := by
      fin_cases j
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    dsimp [ε]; linarith
  obtain ⟨hmem_f, hdist_f⟩ := hm0 ε hε_pos hε_lt0
  have hdj : ∀ j : Fin 3, ∃ hm : MemLp (mollifyFn ε (weakDeriv j u)) 2 volume,
      ‖hm.toLp (mollifyFn ε (weakDeriv j u)) - weakDeriv j u‖ < δ / 2 :=
    fun j => hεj j ε hε_pos (hε_ltj j)
  choose hmem_dj hdist_dj using hdj
  let f : R3 → ℂ := mollifyFn ε u
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := mollifyFn_contDiff hε_pos u
  obtain ⟨C_cut, hC_nn, hC_cut⟩ := cutoffFn_fderiv_bound
  have hN0 := Metric.tendsto_atTop.mp (cutoff_mul_tendsto_L2 hmem_f) ((δ / 2) ^ 2) (sq_pos_of_pos (by linarith))
  obtain ⟨N₀, hN₀⟩ := hN0
  have hNj : ∀ j : Fin 3, ∃ N : ℕ, ∀ n ≥ N,
      ∫ x : R3, ‖(cutoffFn ((n : ℝ) + 1) x - 1) * mollifyFn ε (weakDeriv j u) x‖ ^ 2 < (δ / 4) ^ 2 := by
    intro j
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (cutoff_mul_tendsto_L2 (hmem_dj j))
      ((δ / 4) ^ 2) (sq_pos_of_pos (by linarith))
    exact ⟨N, fun n hn => by
      have hs := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)] at hs⟩
  choose Nj hNj using hNj
  obtain ⟨Nc, hNc⟩ := exists_nat_gt (4 * C_cut * (‖hmem_f.toLp f‖ + 1) / δ)
  let N : ℕ := max (max N₀ Nc) (max (Nj 0) (max (Nj 1) (Nj 2)))
  let R : ℝ := (N : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  let φ : R3 → ℂ := fun x => cutoffFn R x * f x
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := (cutoffFn_contDiff R).mul hf_cd
  have hφ_cs : HasCompactSupport φ := (cutoffFn_hasCompactSupport hR_pos).mul_right
  refine ⟨φ, hφ_cd, hφ_cs, ?_, ?_⟩
  · have hge : N₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    let φL : L2R3 := (memLp_of_continuous_hasCompactSupport hφ_cd.continuous hφ_cs).toLp φ
    let fL : L2R3 := hmem_f.toLp f
    have hdist2 : ‖φL - fL‖ < δ / 2 := by
      have hsq : ‖φL - fL‖ ^ 2 < (δ / 2) ^ 2 := by
        rw [norm_sq_L2_eq_integral]
        have hae : (fun x : R3 => ‖(⇑(φL - fL)) x‖ ^ 2) =ᵐ[volume]
            fun x : R3 => ‖(cutoffFn R x - 1) * f x‖ ^ 2 := by
          filter_upwards [Lp.coeFn_sub φL fL,
            MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hφ_cd.continuous hφ_cs),
            MemLp.coeFn_toLp hmem_f] with x h1 h2 h3
          dsimp only [φL, fL] at h1
          rw [h1, Pi.sub_apply, h2, h3]; dsimp [φ, f]; congr 2; ring
        rw [MeasureTheory.integral_congr_ae hae]
        have hs := hN₀ N hge
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)] at hs
      nlinarith [norm_nonneg (φL - fL)]
    calc ‖φL - u‖
        = ‖(φL - fL) + (fL - u)‖ := by abel_nf
      _ ≤ ‖φL - fL‖ + ‖fL - u‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hdist2 hdist_f
      _ = δ := add_halves δ
  · intro j
    rw [weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_of_ccinfty hφ_cd hφ_cs j)]
    have hge_j : Nj j ≤ N := by
      refine le_trans ?_ (le_max_right _ _)
      fin_cases j
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hge_c : Nc ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have hleib : ∀ x : R3, fderiv ℝ φ x (eVec j) - mollifyFn ε (weakDeriv j u) x =
        (cutoffFn R x - 1) * mollifyFn ε (weakDeriv j u) x +
          fderiv ℝ (cutoffFn R) x (eVec j) * f x := by
      intro x
      have h := (((cutoffFn_contDiff R).differentiable (by simp) x).hasFDerivAt.mul
        (hf_cd.differentiable (by simp) x).hasFDerivAt).fderiv
      change fderiv ℝ (cutoffFn R * f) x (eVec j) - _ = _
      rw [h]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [mollifyFn_fderiv_of_isWeakDeriv hε_pos (isWeakDeriv_weakDeriv hu) x]
      ring
    let dφL : L2R3 := (memLp_of_continuous_hasCompactSupport
        ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hasCompactSupport_fderiv_eVec hφ_cs j)).toLp (fun x => fderiv ℝ φ x (eVec j))
    let mdjL : L2R3 := (hmem_dj j).toLp (mollifyFn ε (weakDeriv j u))
    let term1_fn : R3 → ℂ := fun x => (cutoffFn R x - 1) * mollifyFn ε (weakDeriv j u) x
    let term2_fn : R3 → ℂ := fun x => fderiv ℝ (cutoffFn R) x (eVec j) * f x
    have ht1_mem : MemLp term1_fn 2 volume := by
      refine ((hmem_dj j).norm.const_mul 2).mono'
        ((((cutoffFn_contDiff R).continuous.sub continuous_const).aestronglyMeasurable).mul
          (hmem_dj j).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      dsimp [term1_fn]
      rw [norm_mul]
      have hle : ‖cutoffFn R x - 1‖ ≤ 2 := by
        calc ‖cutoffFn R x - 1‖ ≤ ‖cutoffFn R x‖ + 1 := by simpa using norm_sub_le (cutoffFn R x) 1
          _ ≤ 2 := by linarith [cutoffFn_norm_le_one R x]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have ht2_mem : MemLp term2_fn 2 volume := by
      refine (hmem_f.norm.const_mul (C_cut / R)).mono'
        (((((cutoffFn_contDiff R).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable).mul
          hmem_f.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      dsimp [term2_fn, f]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC_cut R hR_pos x j) (norm_nonneg _)
    let t1L : L2R3 := ht1_mem.toLp term1_fn
    let t2L : L2R3 := ht2_mem.toLp term2_fn
    have hsplit : dφL - mdjL = t1L + t2L := by
      ext1
      filter_upwards [Lp.coeFn_sub dφL mdjL, Lp.coeFn_add t1L t2L,
        MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport
          ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
          (hasCompactSupport_fderiv_eVec hφ_cs j)),
        MemLp.coeFn_toLp (hmem_dj j), MemLp.coeFn_toLp ht1_mem, MemLp.coeFn_toLp ht2_mem]
        with x h1 h2 h3 h4 h5 h6
      dsimp only [dφL, mdjL, t1L, t2L] at h1 h2
      rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, h5, h6]
      exact hleib x
    have ht1_lt : ‖t1L‖ < δ / 4 := by
      have hsq : ‖t1L‖ ^ 2 < (δ / 4) ^ 2 := by
        rw [norm_sq_L2_eq_integral]
        have hae : (fun x : R3 => ‖(t1L : R3 → ℂ) x‖ ^ 2) =ᵐ[volume]
            fun x : R3 => ‖term1_fn x‖ ^ 2 := by
          filter_upwards [MemLp.coeFn_toLp ht1_mem] with x hx; rw [hx]
        rw [MeasureTheory.integral_congr_ae hae]
        exact hNj j N hge_j
      nlinarith [norm_nonneg t1L]
    have ht2_lt : ‖t2L‖ < δ / 4 := by
      have hsq : ‖t2L‖ ^ 2 ≤ (C_cut / R) ^ 2 * ‖hmem_f.toLp f‖ ^ 2 := by
        rw [norm_sq_L2_eq_integral, norm_sq_L2_eq_integral, ← MeasureTheory.integral_const_mul]
        have hae1 : (fun x : R3 => ‖(t2L : R3 → ℂ) x‖ ^ 2) =ᵐ[volume]
            fun x : R3 => ‖term2_fn x‖ ^ 2 := by
          filter_upwards [MemLp.coeFn_toLp ht2_mem] with x hx; rw [hx]
        have hae2 : (fun x : R3 => (C_cut / R) ^ 2 * ‖(hmem_f.toLp f : R3 → ℂ) x‖ ^ 2) =ᵐ[volume]
            fun x : R3 => (C_cut / R) ^ 2 * ‖f x‖ ^ 2 := by
          filter_upwards [MemLp.coeFn_toLp hmem_f] with x hx; rw [hx]
        rw [MeasureTheory.integral_congr_ae hae1, MeasureTheory.integral_congr_ae hae2]
        have hint_l : Integrable (fun x : R3 => ‖term2_fn x‖ ^ 2) volume :=
          (ht2_mem.integrable_norm_rpow (by norm_num) (by norm_num)).congr (ae_of_all _ fun _ => by simp)
        have hint_r : Integrable (fun x : R3 => (C_cut / R) ^ 2 * ‖f x‖ ^ 2) volume :=
          ((hmem_f.integrable_norm_rpow (by norm_num) (by norm_num)).congr
            (ae_of_all _ fun _ => by dsimp [f]; simp)).const_mul _
        refine MeasureTheory.integral_mono hint_l hint_r fun x => ?_
        dsimp [term2_fn]
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hC_cut R hR_pos x j) 2) (sq_nonneg _)
      have hle_norm : ‖t2L‖ ≤ (C_cut / R) * ‖hmem_f.toLp f‖ := by
        have hnn : 0 ≤ (C_cut / R) * ‖hmem_f.toLp f‖ := mul_nonneg (div_nonneg hC_nn (le_of_lt hR_pos)) (norm_nonneg _)
        nlinarith [norm_nonneg t2L]
      have hR_gt : 4 * C_cut * (‖hmem_f.toLp f‖ + 1) / δ < R := by
        have : (Nc : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hge_c
        dsimp [R]; linarith
      have hlt_rhs : (C_cut / R) * ‖hmem_f.toLp f‖ < δ / 4 := by
        have h1 : 4 * C_cut * (‖hmem_f.toLp f‖ + 1) < R * δ := (div_lt_iff₀ hδ).mp hR_gt
        have h2 : 4 * C_cut * ‖hmem_f.toLp f‖ < δ * R := by nlinarith
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      exact lt_of_le_of_lt hle_norm hlt_rhs
    calc ‖dφL - weakDeriv j u‖
        = ‖(dφL - mdjL) + (mdjL - weakDeriv j u)‖ := by abel_nf
      _ ≤ ‖dφL - mdjL‖ + ‖mdjL - weakDeriv j u‖ := norm_add_le _ _
      _ ≤ (‖t1L‖ + ‖t2L‖) + ‖mdjL - weakDeriv j u‖ := by
            rw [hsplit]; linarith [norm_add_le t1L t2L]
      _ < (δ / 4 + δ / 4) + δ / 2 := add_lt_add (add_lt_add ht1_lt ht2_lt) (hdist_dj j)
      _ = δ := by ring

/-! Basic linearity, symmetry of `momentum`, and mixed-derivative symmetry -/

private lemma isWeakDeriv_zero (j : Fin 3) : IsWeakDeriv j 0 0 := by
  intro φ _ _
  have h1 : (∫ x : R3, ((0 : L2R3) : R3 → ℂ) x * fderiv ℝ φ x (eVec j)) = 0 := by
    have hae : (fun x : R3 => ((0 : L2R3) : R3 → ℂ) x * fderiv ℝ φ x (eVec j)) =ᵐ[volume]
        fun _ : R3 => (0 : ℂ) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x hx
      rw [hx]; simp
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_zero]
  have h2 : (∫ x : R3, ((0 : L2R3) : R3 → ℂ) x * φ x) = 0 := by
    have hae : (fun x : R3 => ((0 : L2R3) : R3 → ℂ) x * φ x) =ᵐ[volume]
        fun _ : R3 => (0 : ℂ) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x hx
      rw [hx]; simp
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_zero]
  rw [h1, h2, neg_zero]

private lemma isWeakDeriv_add {j : Fin 3} {u₁ u₂ v₁ v₂ : L2R3}
    (h1 : IsWeakDeriv j u₁ v₁) (h2 : IsWeakDeriv j u₂ v₂) :
    IsWeakDeriv j (u₁ + u₂) (v₁ + v₂) := by
  intro φ hcd hcs
  have hφ_mem := memLp_of_continuous_hasCompactSupport hcd.continuous hcs
  have hdφ_mem := memLp_of_continuous_hasCompactSupport
    ((hcd.continuous_fderiv (by simp)).clm_apply continuous_const) (hasCompactSupport_fderiv_eVec hcs j)
  have hu1 : Integrable (fun x : R3 => (u₁ : R3 → ℂ) x * fderiv ℝ φ x (eVec j)) volume :=
    (Lp.memLp u₁).integrable_mul hdφ_mem
  have hu2 : Integrable (fun x : R3 => (u₂ : R3 → ℂ) x * fderiv ℝ φ x (eVec j)) volume :=
    (Lp.memLp u₂).integrable_mul hdφ_mem
  have hv1 : Integrable (fun x : R3 => (v₁ : R3 → ℂ) x * φ x) volume :=
    (Lp.memLp v₁).integrable_mul hφ_mem
  have hv2 : Integrable (fun x : R3 => (v₂ : R3 → ℂ) x * φ x) volume :=
    (Lp.memLp v₂).integrable_mul hφ_mem
  have hL : (∫ x : R3, (⇑(u₁ + u₂)) x * fderiv ℝ φ x (eVec j)) =
      (∫ x : R3, (u₁ : R3 → ℂ) x * fderiv ℝ φ x (eVec j)) +
      (∫ x : R3, (u₂ : R3 → ℂ) x * fderiv ℝ φ x (eVec j)) := by
    rw [← MeasureTheory.integral_add hu1 hu2]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [Lp.coeFn_add u₁ u₂] with x hx
    rw [hx, Pi.add_apply, add_mul]
  have hR : (∫ x : R3, (⇑(v₁ + v₂)) x * φ x) =
      (∫ x : R3, (v₁ : R3 → ℂ) x * φ x) + (∫ x : R3, (v₂ : R3 → ℂ) x * φ x) := by
    rw [← MeasureTheory.integral_add hv1 hv2]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [Lp.coeFn_add v₁ v₂] with x hx
    rw [hx, Pi.add_apply, add_mul]
  rw [hL, hR, h1 φ hcd hcs, h2 φ hcd hcs, neg_add]

private lemma isWeakDeriv_smul {j : Fin 3} (c : ℂ) {u v : L2R3} (h : IsWeakDeriv j u v) :
    IsWeakDeriv j (c • u) (c • v) := by
  intro φ hcd hcs
  have hL : (∫ x : R3, (⇑(c • u)) x * fderiv ℝ φ x (eVec j)) =
      c * ∫ x : R3, (u : R3 → ℂ) x * fderiv ℝ φ x (eVec j) := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [Lp.coeFn_smul c u] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hR : (∫ x : R3, (⇑(c • v)) x * φ x) = c * ∫ x : R3, (v : R3 → ℂ) x * φ x := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [Lp.coeFn_smul c v] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hL, hR, h φ hcd hcs, mul_neg]

private lemma isWeakDeriv_neg {j : Fin 3} {u v : L2R3} (h : IsWeakDeriv j u v) :
    IsWeakDeriv j (-u) (-v) := by
  simpa using isWeakDeriv_smul (-1 : ℂ) h

private lemma isWeakDeriv_sub {j : Fin 3} {u₁ u₂ v₁ v₂ : L2R3}
    (h1 : IsWeakDeriv j u₁ v₁) (h2 : IsWeakDeriv j u₂ v₂) :
    IsWeakDeriv j (u₁ - u₂) (v₁ - v₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact isWeakDeriv_add h1 (isWeakDeriv_neg h2)

private lemma inH1_zero : InH1 0 := fun j => ⟨0, isWeakDeriv_zero j⟩
private lemma inH1_add {u v : L2R3} (hu : InH1 u) (hv : InH1 v) : InH1 (u + v) :=
  fun j => ⟨weakDeriv j u + weakDeriv j v, isWeakDeriv_add (isWeakDeriv_weakDeriv hu) (isWeakDeriv_weakDeriv hv)⟩
private lemma inH1_smul (c : ℂ) {u : L2R3} (hu : InH1 u) : InH1 (c • u) :=
  fun j => ⟨c • weakDeriv j u, isWeakDeriv_smul c (isWeakDeriv_weakDeriv hu)⟩
private lemma inH1_neg {u : L2R3} (hu : InH1 u) : InH1 (-u) :=
  fun j => ⟨-weakDeriv j u, isWeakDeriv_neg (isWeakDeriv_weakDeriv hu)⟩
private lemma inH1_sub {u v : L2R3} (hu : InH1 u) (hv : InH1 v) : InH1 (u - v) :=
  fun j => ⟨weakDeriv j u - weakDeriv j v, isWeakDeriv_sub (isWeakDeriv_weakDeriv hu) (isWeakDeriv_weakDeriv hv)⟩

private lemma weakDeriv_zero (j : Fin 3) : weakDeriv j 0 = 0 :=
  weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_zero j)
private lemma weakDeriv_add {u v : L2R3} (hu : InH1 u) (hv : InH1 v) (j : Fin 3) :
    weakDeriv j (u + v) = weakDeriv j u + weakDeriv j v :=
  weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_add (isWeakDeriv_weakDeriv hu) (isWeakDeriv_weakDeriv hv))
private lemma weakDeriv_smul (c : ℂ) {u : L2R3} (hu : InH1 u) (j : Fin 3) :
    weakDeriv j (c • u) = c • weakDeriv j u :=
  weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_smul c (isWeakDeriv_weakDeriv hu))
private lemma weakDeriv_neg {u : L2R3} (hu : InH1 u) (j : Fin 3) :
    weakDeriv j (-u) = -weakDeriv j u :=
  weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_neg (isWeakDeriv_weakDeriv hu))
private lemma weakDeriv_sub {u v : L2R3} (hu : InH1 u) (hv : InH1 v) (j : Fin 3) :
    weakDeriv j (u - v) = weakDeriv j u - weakDeriv j v :=
  weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_sub (isWeakDeriv_weakDeriv hu) (isWeakDeriv_weakDeriv hv))

private lemma isWeakDeriv_translateL2 (h : R3) {j : Fin 3} {u v : L2R3} (huv : IsWeakDeriv j u v) :
    IsWeakDeriv j (translateL2 h u) (translateL2 h v) := by
  intro φ hcd hcs
  let ψ : R3 → ℂ := fun x => φ (x - h)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hcd.comp (contDiff_id.sub contDiff_const)
  have hψ_cs : HasCompactSupport ψ := hcs.comp_homeomorph (Homeomorph.subRight h)
  have hdf : ∀ x : R3, fderiv ℝ ψ x (eVec j) = fderiv ℝ φ (x - h) (eVec j) := by
    intro x
    have h1 := ((hcd.differentiable (by simp) (x - h)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub (hasFDerivAt_const h x))).fderiv
    change fderiv ℝ (φ ∘ (id - fun _ => h)) x (eVec j) = _
    rw [h1]; simp
  have hL : (∫ x : R3, (translateL2 h u : R3 → ℂ) x * fderiv ℝ φ x (eVec j)) =
      ∫ x : R3, (u : R3 → ℂ) x * fderiv ℝ ψ x (eVec j) := by
    have h1 : (∫ x : R3, (translateL2 h u : R3 → ℂ) x * fderiv ℝ φ x (eVec j)) =
        ∫ x : R3, (u : R3 → ℂ) (x + h) * fderiv ℝ φ x (eVec j) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [translateL2_ae h u] with x hx; rw [hx]
    rw [h1]
    have hch := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun x : R3 => (u : R3 → ℂ) x * fderiv ℝ φ (x - h) (eVec j)) h
    simpa [hdf, add_sub_cancel_right] using hch
  have hR : (∫ x : R3, (translateL2 h v : R3 → ℂ) x * φ x) =
      ∫ x : R3, (v : R3 → ℂ) x * ψ x := by
    have h1 : (∫ x : R3, (translateL2 h v : R3 → ℂ) x * φ x) =
        ∫ x : R3, (v : R3 → ℂ) (x + h) * φ x := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [translateL2_ae h v] with x hx; rw [hx]
    rw [h1]
    have hch := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun x : R3 => (v : R3 → ℂ) x * φ (x - h)) h
    simpa [ψ, add_sub_cancel_right] using hch
  rw [hL, hR]
  exact huv ψ hψ_cd hψ_cs

private lemma inH1_translateL2 (h : R3) {u : L2R3} (hu : InH1 u) : InH1 (translateL2 h u) :=
  fun j => ⟨translateL2 h (weakDeriv j u), isWeakDeriv_translateL2 h (isWeakDeriv_weakDeriv hu)⟩

private lemma weakDeriv_translateL2 (h : R3) {u : L2R3} (hu : InH1 u) (j : Fin 3) :
    weakDeriv j (translateL2 h u) = translateL2 h (weakDeriv j u) :=
  weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_translateL2 h (isWeakDeriv_weakDeriv hu))

private lemma inner_weakDeriv_skew {u v : L2R3} (hu : InH1 u) (hv : InH1 v) (j : Fin 3) :
    ⟪u, weakDeriv j v⟫_ℂ = -⟪weakDeriv j u, v⟫_ℂ := by
  have hcc : ∀ (ψ : R3 → ℂ) (hcd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcs : HasCompactSupport ψ),
      ⟪u, weakDeriv j ((memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp ψ)⟫_ℂ =
        -⟪weakDeriv j u, (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp ψ⟫_ℂ := by
    intro ψ hcd hcs
    rw [weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_of_ccinfty hcd hcs j)]
    have hψ_conj_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => conj (ψ x)) := Complex.conjCLE.contDiff.comp hcd
    have hψ_conj_cs : HasCompactSupport (fun x => conj (ψ x)) := by
      refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact ?_
      intro x hx; exact subset_tsupport _ (by simpa using hx)
    have hconj_df : ∀ x : R3, fderiv ℝ (fun y => conj (ψ y)) x (eVec j) = conj (fderiv ℝ ψ x (eVec j)) := by
      intro x
      change fderiv ℝ (Complex.conjCLE ∘ ψ) x (eVec j) = _
      rw [(Complex.conjCLE.hasFDerivAt.comp x (hcd.differentiable (by simp) x).hasFDerivAt).fderiv]
      simp
    have hweak := isWeakDeriv_weakDeriv (j := j) hu (fun x => conj (ψ x)) hψ_conj_cd hψ_conj_cs
    simp_rw [hconj_df] at hweak
    have hconj := congrArg (starRingEnd ℂ) hweak
    rw [map_neg, ← integral_conj, ← integral_conj] at hconj
    rw [L2.inner_def, L2.inner_def]
    have hae1 : (fun x : R3 => ⟪(u : R3 → ℂ) x, ((memLp_of_continuous_hasCompactSupport
        ((hcd.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hasCompactSupport_fderiv_eVec hcs j)).toLp (fun y => fderiv ℝ ψ y (eVec j)) : R3 → ℂ) x⟫_ℂ) =ᵐ[volume]
        fun x : R3 => conj ((u : R3 → ℂ) x * conj (fderiv ℝ ψ x (eVec j))) := by
      filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport
        ((hcd.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hasCompactSupport_fderiv_eVec hcs j))] with x hx
      rw [hx]; rw [RCLike.inner_apply]; simp [mul_comm]
    have hae2 : (fun x : R3 => ⟪(weakDeriv j u : R3 → ℂ) x,
        ((memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp ψ : R3 → ℂ) x⟫_ℂ) =ᵐ[volume]
        fun x : R3 => conj ((weakDeriv j u : R3 → ℂ) x * conj (ψ x)) := by
      filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hcd.continuous hcs)] with x hx
      rw [hx]; rw [RCLike.inner_apply]; simp [mul_comm]
    rw [MeasureTheory.integral_congr_ae hae1, MeasureTheory.integral_congr_ae hae2]
    exact hconj
  apply eq_of_forall_dist_le
  intro ε hε
  let M : ℝ := ‖u‖ + ‖weakDeriv j u‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨ψ, hcd, hcs, hv1, hv2⟩ := exists_ccinfty_approx_H1 hv (div_pos hε hM)
  let ψL := (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp ψ
  rw [dist_eq_norm]
  have heq_sub : ⟪u, weakDeriv j v⟫_ℂ - (-⟪weakDeriv j u, v⟫_ℂ) =
      ⟪u, weakDeriv j v - weakDeriv j ψL⟫_ℂ + ⟪weakDeriv j u, v - ψL⟫_ℂ := by
    rw [inner_sub_right, inner_sub_right, hcc ψ hcd hcs]
    ring
  rw [heq_sub]
  calc ‖⟪u, weakDeriv j v - weakDeriv j ψL⟫_ℂ + ⟪weakDeriv j u, v - ψL⟫_ℂ‖
      ≤ ‖⟪u, weakDeriv j v - weakDeriv j ψL⟫_ℂ‖ + ‖⟪weakDeriv j u, v - ψL⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖u‖ * ‖weakDeriv j v - weakDeriv j ψL‖ + ‖weakDeriv j u‖ * ‖v - ψL‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = ‖u‖ * ‖weakDeriv j ψL - weakDeriv j v‖ + ‖weakDeriv j u‖ * ‖ψL - v‖ := by
        rw [norm_sub_rev (weakDeriv j v), norm_sub_rev v]
    _ ≤ ‖u‖ * (ε / M) + ‖weakDeriv j u‖ * (ε / M) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_of_lt (hv2 j)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (le_of_lt hv1) (norm_nonneg _))
    _ ≤ M * (ε / M) := by nlinarith [div_nonneg (le_of_lt hε) (le_of_lt hM)]
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hM)

private lemma inner_momentum_symm {u v : L2R3} (hu : InH1 u) (hv : InH1 v) (j : Fin 3) :
    ⟪u, momentum j v⟫_ℂ = ⟪momentum j u, v⟫_ℂ := by
  simp only [momentum, inner_smul_right, inner_smul_left, inner_weakDeriv_skew hu hv j]
  simp [Complex.conj_I]

private lemma inH1_of_inH2 {u : L2R3} (hu : InH2 u) : InH1 u := by
  rcases hu with ⟨g, hg, _⟩
  exact fun j => ⟨g j, hg j⟩

private lemma inH1_weakDeriv_of_inH2 {u : L2R3} (hu : InH2 u) (j : Fin 3) :
    InH1 (weakDeriv j u) := by
  rcases hu with ⟨g, hg, hh⟩
  rw [weakDeriv_eq_of_isWeakDeriv (hg j)]
  exact hh j

private lemma weakDeriv_comm_of_inH2 {u : L2R3} (hu : InH2 u) (j k : Fin 3) :
    weakDeriv k (weakDeriv j u) = weakDeriv j (weakDeriv k u) := by
  have h1 : IsWeakDeriv k (weakDeriv j u) (weakDeriv k (weakDeriv j u)) :=
    isWeakDeriv_weakDeriv (inH1_weakDeriv_of_inH2 hu j)
  have h2 : IsWeakDeriv j (weakDeriv k u) (weakDeriv j (weakDeriv k u)) :=
    isWeakDeriv_weakDeriv (inH1_weakDeriv_of_inH2 hu k)
  apply sub_eq_zero.mp
  apply eq_zero_of_integral_ccinfty_eq_zero
  intro φ hcd hcs
  have hφ_mem := memLp_of_continuous_hasCompactSupport hcd.continuous hcs
  have hi1 : Integrable (fun x : R3 => (weakDeriv k (weakDeriv j u) : R3 → ℂ) x * φ x) volume :=
    (Lp.memLp _).integrable_mul hφ_mem
  have hi2 : Integrable (fun x : R3 => (weakDeriv j (weakDeriv k u) : R3 → ℂ) x * φ x) volume :=
    (Lp.memLp _).integrable_mul hφ_mem
  have hsub : (∫ x : R3, (⇑(weakDeriv k (weakDeriv j u) - weakDeriv j (weakDeriv k u))) x * φ x) =
      (∫ x : R3, (weakDeriv k (weakDeriv j u) : R3 → ℂ) x * φ x) -
      (∫ x : R3, (weakDeriv j (weakDeriv k u) : R3 → ℂ) x * φ x) := by
    rw [← MeasureTheory.integral_sub hi1 hi2]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [Lp.coeFn_sub (weakDeriv k (weakDeriv j u)) (weakDeriv j (weakDeriv k u))] with x hx
    rw [hx, Pi.sub_apply, sub_mul]
  rw [hsub]
  have hd_k : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ φ x (eVec k)) :=
    (hcd.fderiv_right (by simp)).clm_apply contDiff_const
  have hd_j : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ φ x (eVec j)) :=
    (hcd.fderiv_right (by simp)).clm_apply contDiff_const
  have heq1 : (∫ x : R3, (weakDeriv k (weakDeriv j u) : R3 → ℂ) x * φ x) =
      ∫ x : R3, (u : R3 → ℂ) x * fderiv ℝ (fun y => fderiv ℝ φ y (eVec k)) x (eVec j) := by
    have ha := h1 φ hcd hcs
    have hb := isWeakDeriv_weakDeriv (inH1_of_inH2 hu) (j := j)
      (fun y => fderiv ℝ φ y (eVec k)) hd_k (hasCompactSupport_fderiv_eVec hcs k)
    dsimp only [eVec] at ha hb ⊢
    rw [ha, neg_neg] at hb
    exact hb.symm
  have heq2 : (∫ x : R3, (weakDeriv j (weakDeriv k u) : R3 → ℂ) x * φ x) =
      ∫ x : R3, (u : R3 → ℂ) x * fderiv ℝ (fun y => fderiv ℝ φ y (eVec j)) x (eVec k) := by
    have ha := h2 φ hcd hcs
    have hb := isWeakDeriv_weakDeriv (inH1_of_inH2 hu) (j := k)
      (fun y => fderiv ℝ φ y (eVec j)) hd_j (hasCompactSupport_fderiv_eVec hcs j)
    dsimp only [eVec] at ha hb ⊢
    rw [ha, neg_neg] at hb
    exact hb.symm
  rw [heq1, heq2]
  have hsymm : ∀ x : R3,
      fderiv ℝ (fun y => fderiv ℝ φ y (eVec k)) x (eVec j) =
      fderiv ℝ (fun y => fderiv ℝ φ y (eVec j)) x (eVec k) := by
    intro x
    have h2_eq : ∀ v w : R3,
        fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fderiv ℝ φ) x w v := by
      intro v w
      have hfd1 : ContDiff ℝ 1 (fderiv ℝ φ) :=
        hcd.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)
      have hc : HasFDerivAt (fun y => fderiv ℝ φ y v)
          ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
        (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x
          ((hfd1.differentiable one_ne_zero x).hasFDerivAt)
      rw [hc.fderiv]; rfl
    rw [h2_eq, h2_eq]
    have hsym := ((hcd.of_le (WithTop.coe_le_coe.mpr le_top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    exact hsym.eq (eVec j) (eVec k)
  simp_rw [hsymm, sub_self]

private lemma inner_neg_laplacian_eq {u v : L2R3} (hu : InH2 u) (hv : InH1 v) :
    ⟪-laplacian u, v⟫_ℂ = ∑ j : Fin 3, ⟪weakDeriv j u, weakDeriv j v⟫_ℂ := by
  simp only [laplacian, inner_neg_left, sum_inner]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := inner_weakDeriv_skew (inH1_weakDeriv_of_inH2 hu j) hv j
  exact h.symm

/-! ### Module 3: 3D Hardy Inequality and Coulomb Integration by Parts on `H¹(ℝ³)` -/

private noncomputable def gradNorm (u : L2R3) : ℝ :=
  Real.sqrt (∑ j : Fin 3, ‖weakDeriv j u‖ ^ 2)

private lemma gradNorm_nonneg (u : L2R3) : 0 ≤ gradNorm u := Real.sqrt_nonneg _

private lemma gradNorm_sq (u : L2R3) : gradNorm u ^ 2 = ∑ j : Fin 3, ‖weakDeriv j u‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma momentumNorm_eq_gradNorm (u : L2R3) : momentumNorm u = gradNorm u := by
  simp [momentumNorm, gradNorm, momentum, norm_smul]

private lemma contDiff_norm_sq_add_const (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => ‖x‖ ^ 2 + c) := by
  have heq : (fun x : R3 => ‖x‖ ^ 2 + c) = fun x : R3 => (∑ j : Fin 3, (EuclideanSpace.proj j : R3 →L[ℝ] ℝ) x ^ 2) + c := by
    funext x; rw [norm_sq_eq_sum]; rfl
  rw [heq]
  exact (ContDiff.sum fun j _ => ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff).pow 2).add contDiff_const

private lemma hasDerivAt_norm_sq_add_const (c : ℝ) (x : R3) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => ‖x + t • eVec j‖ ^ 2 + c) (2 * x j) 0 := by
  have heq : (fun t : ℝ => ‖x + t • eVec j‖ ^ 2 + c) =
      fun t : ℝ => (∑ i : Fin 3, ((x + t • eVec j) i) ^ 2) + c := by
    funext t; rw [norm_sq_eq_sum]
  rw [heq]
  have hterm : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => ((x + t • eVec j) i) ^ 2)
      (if i = j then 2 * x j else 0) 0 := by
    intro i
    by_cases hij : i = j
    · subst hij
      have he : (fun t : ℝ => ((x + t • eVec i) i) ^ 2) = fun t : ℝ => (x i + t) ^ 2 := by
        funext t; simp [eVec]
      rw [he, if_pos rfl]
      exact (((hasDerivAt_id (0 : ℝ)).const_add (x i)).pow 2).congr_deriv (by simp)
    · have he : (fun t : ℝ => ((x + t • eVec j) i) ^ 2) = fun _ => (x i) ^ 2 := by
        funext t; simp [eVec, hij]
      rw [he, if_neg hij]; exact hasDerivAt_const 0 _
  simpa [Finset.sum_ite_eq'] using (HasDerivAt.sum (u := Finset.univ) (fun i _ => hterm i)).add_const c

private lemma fderiv_norm_sq_add_const (c : ℝ) (x : R3) (j : Fin 3) :
    fderiv ℝ (fun y : R3 => ‖y‖ ^ 2 + c) x (eVec j) = 2 * x j := by
  have hpath : HasDerivAt (fun t : ℝ => x + t • eVec j) (eVec j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec j)).const_add x
  have hcd := contDiff_norm_sq_add_const c
  have hx0 : x + (0 : ℝ) • eVec j = x := by simp
  have hd : HasFDerivAt (fun y : R3 => ‖y‖ ^ 2 + c)
      (fderiv ℝ (fun y : R3 => ‖y‖ ^ 2 + c) x) (x + (0 : ℝ) • eVec j) := by
    rw [hx0]; exact (hcd.differentiable (by simp) x).hasFDerivAt
  have h1 := hd.comp_hasDerivAt 0 hpath
  exact h1.unique (hasDerivAt_norm_sq_add_const c x j)

private lemma hardy_ccinfty_eps {φ : R3 → ℂ} (hcd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcs : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    (∫ x : R3, ‖φ x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ≤
      4 * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ φ x (eVec j)‖ ^ 2 := by
  have hden_pos : ∀ x : R3, 0 < ‖x‖ ^ 2 + ε ^ 2 := fun x => by positivity
  have hden_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => ‖x‖ ^ 2 + ε ^ 2) :=
    contDiff_norm_sq_add_const (ε ^ 2)
  have hnormsq_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => ‖φ x‖ ^ 2) := by
    have heq : (fun x : R3 => ‖φ x‖ ^ 2) = fun x : R3 => (conj (φ x) * φ x).re := by
      funext x; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [heq]
    exact Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hcd).mul hcd)
  have hnormsq_cs : HasCompactSupport (fun x : R3 => ‖φ x‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact ?_
    intro x hx; apply subset_tsupport
    contrapose! hx; rw [Function.notMem_support] at hx; rw [Function.notMem_support]; simp [hx]
  have hnormsq_deriv : ∀ (x : R3) (j : Fin 3),
      fderiv ℝ (fun y : R3 => ‖φ y‖ ^ 2) x (eVec j) = 2 * (conj (φ x) * fderiv ℝ φ x (eVec j)).re := by
    intro x j
    have heq : (fun y : R3 => ‖φ y‖ ^ 2) = Complex.reCLM ∘ (Complex.conjCLE ∘ φ * φ) := by
      funext y
      simp only [Function.comp_apply, Pi.mul_apply, Complex.reCLM_apply, Complex.conjCLE_apply]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
          ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [heq]
    have h1 := ((Complex.conjCLE.hasFDerivAt.comp x (hcd.differentiable (by simp) x).hasFDerivAt).mul
      (hcd.differentiable (by simp) x).hasFDerivAt)
    have h2 := Complex.reCLM.hasFDerivAt.comp x h1
    rw [h2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      Complex.reCLM_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      smul_eq_mul, Complex.add_re, Function.comp_apply]
    have hsym : (φ x * conj (fderiv ℝ φ x (eVec j))).re = (conj (φ x) * fderiv ℝ φ x (eVec j)).re := by
      have hre := Complex.conj_re (conj (φ x) * fderiv ℝ φ x (eVec j))
      simp only [map_mul, Complex.conj_conj] at hre
      exact hre
    linarith
  have hdiv_ibp : ∀ j : Fin 3,
      ∫ x : R3, ((‖x‖ ^ 2 + ε ^ 2 - 2 * (x j) ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖φ x‖ ^ 2 =
        -∫ x : R3, (x j / (‖x‖ ^ 2 + ε ^ 2)) * (2 * (conj (φ x) * fderiv ℝ φ x (eVec j)).re) := by
    intro j
    let Fj : R3 → ℝ := fun x => x j / (‖x‖ ^ 2 + ε ^ 2)
    have hFj_cd : ContDiff ℝ 1 Fj :=
      (((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).div
        (hden_cd.of_le (WithTop.coe_le_coe.mpr le_top)) (fun x => ne_of_gt (hden_pos x)))
    have hFj_deriv : ∀ x : R3,
        fderiv ℝ Fj x (eVec j) = (‖x‖ ^ 2 + ε ^ 2 - 2 * (x j) ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by
      intro x
      have hpath : HasDerivAt (fun t : ℝ => x + t • eVec j) (eVec j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec j)).const_add x
      have hx0 : x + (0 : ℝ) • eVec j = x := by simp
      have hfd : HasFDerivAt Fj (fderiv ℝ Fj x) (x + (0 : ℝ) • eVec j) := by
        rw [hx0]; exact (hFj_cd.differentiable one_ne_zero x).hasFDerivAt
      have h1 := hfd.comp_hasDerivAt 0 hpath
      have hnum : HasDerivAt (fun t : ℝ => (x + t • eVec j) j) 1 0 := by
        have he : (fun t : ℝ => (x + t • eVec j) j) = fun t : ℝ => x j + t := by
          funext t; simp [eVec]
        rw [he]; exact (hasDerivAt_id (0 : ℝ)).const_add (x j)
      have hdiv := hnum.div (hasDerivAt_norm_sq_add_const (ε ^ 2) x j) (by rw [hx0]; exact ne_of_gt (hden_pos x))
      have h2 : HasDerivAt (fun t : ℝ => Fj (x + t • eVec j))
          ((1 * (‖x‖ ^ 2 + ε ^ 2) - x j * (2 * x j)) / (‖x‖ ^ 2 + ε ^ 2) ^ 2) 0 :=
        hdiv.congr_deriv (by rw [hx0])
      rw [h1.unique h2]; ring
    have hibp := integral_ibp_C1_right hFj_cd (hnormsq_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hnormsq_cs j
    have hneg := congrArg Neg.neg hibp
    simp only [neg_neg] at hneg
    simpa [Fj, hFj_deriv, hnormsq_deriv] using hneg.symm
  have hsum_eq : (∫ x : R3, ((‖x‖ ^ 2 + 3 * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖φ x‖ ^ 2) =
      ∑ j : Fin 3, -∫ x : R3, (x j / (‖x‖ ^ 2 + ε ^ 2)) * (2 * (conj (φ x) * fderiv ℝ φ x (eVec j)).re) := by
    simp_rw [← hdiv_ibp]
    rw [← MeasureTheory.integral_finsetSum]
    · congr 1; funext x
      rw [← Finset.sum_mul, ← Finset.sum_div]
      congr 2
      have h3 : (∑ j : Fin 3, (‖x‖ ^ 2 + ε ^ 2 - 2 * x j ^ 2)) =
          3 * (‖x‖ ^ 2 + ε ^ 2) - 2 * ∑ j : Fin 3, x j ^ 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
        norm_num
      rw [h3, ← norm_sq_eq_sum]; ring
    · intro j _
      have hcont : Continuous (fun x : R3 =>
          ((‖x‖ ^ 2 + ε ^ 2 - 2 * x j ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖φ x‖ ^ 2) :=
        ((((hden_cd.continuous.sub (continuous_const.mul ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.pow 2))).div
          (hden_cd.continuous.pow 2) (fun x => pow_ne_zero 2 (ne_of_gt (hden_pos x))))).mul
          hnormsq_cd.continuous)
      exact hcont.integrable_of_hasCompactSupport hnormsq_cs.mul_left
  have hint_lhs : Integrable (fun x : R3 => ‖φ x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) volume :=
    (hnormsq_cd.continuous.div hden_cd.continuous (fun x => ne_of_gt (hden_pos x))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hnormsq_cs.isCompact
        (fun x hx => subset_tsupport _ (left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using hx))))
  have hint_lhs2 : Integrable (fun x : R3 => ((‖x‖ ^ 2 + 3 * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖φ x‖ ^ 2) volume :=
    ((((continuous_norm.pow 2).add continuous_const).div (hden_cd.continuous.pow 2)
      (fun x => pow_ne_zero 2 (ne_of_gt (hden_pos x)))).mul hnormsq_cd.continuous).integrable_of_hasCompactSupport
      hnormsq_cs.mul_left
  have hL_le : (∫ x : R3, ‖φ x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ≤
      ∫ x : R3, ((‖x‖ ^ 2 + 3 * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖φ x‖ ^ 2 := by
    refine MeasureTheory.integral_mono hint_lhs hint_lhs2 fun x => ?_
    have hd := hden_pos x
    have h1 : 1 / (‖x‖ ^ 2 + ε ^ 2) ≤ (‖x‖ ^ 2 + 3 * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by
      rw [div_le_div_iff₀ hd (sq_pos_of_pos hd)]
      nlinarith
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖φ x‖)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using this
  have hint_rhs_j : ∀ j : Fin 3,
      Integrable (fun x : R3 => -((x j / (‖x‖ ^ 2 + ε ^ 2)) * (2 * (conj (φ x) * fderiv ℝ φ x (eVec j)).re))) volume := by
    intro j
    have hc : Continuous (fun x : R3 => -((x j / (‖x‖ ^ 2 + ε ^ 2)) * (2 * (conj (φ x) * fderiv ℝ φ x (eVec j)).re))) :=
      ((((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.div hden_cd.continuous (fun x => ne_of_gt (hden_pos x))).mul
        (continuous_const.mul (Complex.reCLM.continuous.comp
          ((Complex.conjCLE.continuous.comp hcd.continuous).mul
            ((hcd.continuous_fderiv (by simp)).clm_apply continuous_const)))))).neg
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact ?_
    intro x hx
    contrapose! hx
    have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [Function.notMem_support]; simp [h0]
  have hint_grad : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ φ x (eVec j)‖ ^ 2) volume := fun j =>
    ((((hcd.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_fderiv_eVec hcs j).isCompact
        (fun x hx => subset_tsupport _ (by contrapose! hx; rw [Function.notMem_support] at hx ⊢; simp [hx]))))
  have hR_le : (∑ j : Fin 3, -∫ x : R3, (x j / (‖x‖ ^ 2 + ε ^ 2)) * (2 * (conj (φ x) * fderiv ℝ φ x (eVec j)).re)) ≤
      (1 / 2 : ℝ) * (∫ x : R3, ‖φ x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) +
      2 * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ φ x (eVec j)‖ ^ 2 := by
    simp_rw [← MeasureTheory.integral_neg]
    rw [← MeasureTheory.integral_finsetSum Finset.univ (fun j _ => hint_rhs_j j),
        ← MeasureTheory.integral_finsetSum Finset.univ (fun j _ => hint_grad j),
        ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_add (hint_lhs.const_mul _) ((integrable_finsetSum _ fun j _ => hint_grad j).const_mul _)]
    refine MeasureTheory.integral_mono (integrable_finsetSum _ fun j _ => hint_rhs_j j)
      ((hint_lhs.const_mul _).add ((integrable_finsetSum _ fun j _ => hint_grad j).const_mul _)) fun x => ?_
    have hd := hden_pos x
    have hpt_j : ∀ j : Fin 3,
        -((x j / (‖x‖ ^ 2 + ε ^ 2)) * (2 * (conj (φ x) * fderiv ℝ φ x (eVec j)).re)) ≤
          (1 / 2 : ℝ) * ((x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖φ x‖ ^ 2 +
            2 * ‖fderiv ℝ φ x (eVec j)‖ ^ 2 := by
      intro j
      have hre_le : |(conj (φ x) * fderiv ℝ φ x (eVec j)).re| ≤ ‖φ x‖ * ‖fderiv ℝ φ x (eVec j)‖ := by
        calc |(conj (φ x) * fderiv ℝ φ x (eVec j)).re|
            ≤ ‖conj (φ x) * fderiv ℝ φ x (eVec j)‖ := Complex.abs_re_le_norm _
          _ = ‖φ x‖ * ‖fderiv ℝ φ x (eVec j)‖ := by rw [norm_mul, Complex.norm_conj]
      have h1 : -((x j / (‖x‖ ^ 2 + ε ^ 2)) * (2 * (conj (φ x) * fderiv ℝ φ x (eVec j)).re)) ≤
          2 * (|x j| / (‖x‖ ^ 2 + ε ^ 2) * ‖φ x‖) * ‖fderiv ℝ φ x (eVec j)‖ := by
        have habs : |((x j / (‖x‖ ^ 2 + ε ^ 2)) * (2 * (conj (φ x) * fderiv ℝ φ x (eVec j)).re))| ≤
            2 * (|x j| / (‖x‖ ^ 2 + ε ^ 2) * ‖φ x‖) * ‖fderiv ℝ φ x (eVec j)‖ := by
          rw [abs_mul, abs_div, abs_of_pos hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hmul := mul_le_mul_of_nonneg_left hre_le
            (mul_nonneg (div_nonneg (abs_nonneg (x j)) (le_of_lt hd)) (by norm_num : (0 : ℝ) ≤ 2))
          linarith
        linarith [neg_le_abs ((x j / (‖x‖ ^ 2 + ε ^ 2)) * (2 * (conj (φ x) * fderiv ℝ φ x (eVec j)).re))]
      have h2 : 2 * (|x j| / (‖x‖ ^ 2 + ε ^ 2) * ‖φ x‖) * ‖fderiv ℝ φ x (eVec j)‖ ≤
          (1 / 2 : ℝ) * (|x j| / (‖x‖ ^ 2 + ε ^ 2) * ‖φ x‖) ^ 2 + 2 * ‖fderiv ℝ φ x (eVec j)‖ ^ 2 := by
        nlinarith [sq_nonneg ((|x j| / (‖x‖ ^ 2 + ε ^ 2) * ‖φ x‖) - 2 * ‖fderiv ℝ φ x (eVec j)‖)]
      have hsq_eq : (|x j| / (‖x‖ ^ 2 + ε ^ 2) * ‖φ x‖) ^ 2 =
          ((x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖φ x‖ ^ 2 := by
        rw [mul_pow, div_pow, sq_abs]
      linarith
    calc (∑ j : Fin 3, -((x j / (‖x‖ ^ 2 + ε ^ 2)) * (2 * (conj (φ x) * fderiv ℝ φ x (eVec j)).re)))
        ≤ ∑ j : Fin 3, ((1 / 2 : ℝ) * ((x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖φ x‖ ^ 2 +
            2 * ‖fderiv ℝ φ x (eVec j)‖ ^ 2) := Finset.sum_le_sum fun j _ => hpt_j j
      _ = (1 / 2 : ℝ) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖φ x‖ ^ 2 +
            2 * ∑ j : Fin 3, ‖fderiv ℝ φ x (eVec j)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, ← norm_sq_eq_sum]
      _ ≤ (1 / 2 : ℝ) * (‖φ x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) +
            2 * ∑ j : Fin 3, ‖fderiv ℝ φ x (eVec j)‖ ^ 2 := by
          have hfrac : ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 ≤ 1 / (‖x‖ ^ 2 + ε ^ 2) := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hd) hd]; nlinarith
          have hm := mul_le_mul_of_nonneg_right hfrac (sq_nonneg ‖φ x‖)
          have ha : (1 / 2 : ℝ) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖φ x‖ ^ 2 =
              (1 / 2 : ℝ) * ((‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖φ x‖ ^ 2) := by ring
          have hb : (1 / 2 : ℝ) * (‖φ x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) =
              (1 / 2 : ℝ) * ((1 / (‖x‖ ^ 2 + ε ^ 2)) * ‖φ x‖ ^ 2) := by ring
          linarith
  linarith

private lemma hardy_ccinfty {φ : R3 → ℂ} (hcd : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ) :
    (∫⁻ x : R3, ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖ ^ 2)) ≤
      ENNReal.ofReal (4 * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ φ x (eVec j)‖ ^ 2) := by
  let seq : ℕ → R3 → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal (‖φ x‖ ^ 2 / (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2))
  have hmono : Monotone seq := by
    intro m n hmn x
    apply ENNReal.ofReal_le_ofReal
    have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    have hn_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := by gcongr
    have hden_le : ‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2 ≤ ‖x‖ ^ 2 + (((m : ℝ) + 1)⁻¹) ^ 2 := by
      gcongr
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
  have hmeas : ∀ n : ℕ, Measurable (seq n) := fun n =>
    ENNReal.measurable_ofReal.comp ((hcd.continuous.norm.pow 2).measurable.div
      ((continuous_norm.pow 2).add continuous_const).measurable)
  have hsup_ae : (fun x : R3 => ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖ ^ 2)) =ᵐ[volume]
      fun x : R3 => ⨆ n : ℕ, seq n x := by
    filter_upwards [ae_ne_zero] with x hx
    have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have htend : Tendsto (fun n : ℕ => seq n x) atTop (𝓝 (ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖ ^ 2))) := by
      apply (ENNReal.continuous_ofReal.tendsto _).comp
      have hinv0 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [zero_pow (by norm_num : 2 ≠ 0)] using h1.pow 2
      have hden : Tendsto (fun n : ℕ => ‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add hinv0
      exact tendsto_const_nhds.div hden (ne_of_gt hx_pos)
    exact tendsto_nhds_unique htend (tendsto_atTop_iSup fun m n hmn => hmono hmn x)
  rw [MeasureTheory.lintegral_congr_ae hsup_ae, MeasureTheory.lintegral_iSup hmeas hmono]
  refine iSup_le fun n => ?_
  have hε : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hint_n : Integrable (fun x : R3 => ‖φ x‖ ^ 2 / (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2)) volume := by
    have hc : Continuous (fun x : R3 => ‖φ x‖ ^ 2 / (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2)) :=
      (hcd.continuous.norm.pow 2).div ((continuous_norm.pow 2).add continuous_const)
        (fun x => by positivity)
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact
        (fun x hx => subset_tsupport _ (by contrapose! hx; rw [Function.notMem_support] at hx ⊢; simp [hx])))
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal (hardy_ccinfty_eps hcd hcs hε)

private lemma hardy_inH1 {u : L2R3} (hu : InH1 u) :
    MemLp (fun x : R3 => (((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) * (u : R3 → ℂ) x) 2 volume ∧
    ‖coulombPot u‖ ≤ 2 * gradNorm u := by
  have hseq : ∀ n : ℕ, ∃ (φ : R3 → ℂ) (hcd : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ),
      ‖(memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ - u‖ < ((n : ℝ) + 1)⁻¹ ∧
      ∀ j : Fin 3,
        ‖weakDeriv j ((memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ) -
          weakDeriv j u‖ < ((n : ℝ) + 1)⁻¹ :=
    fun n => exists_ccinfty_approx_H1 hu (by positivity)
  choose φ hcd hcs hdist0 hdistj using hseq
  let φL : ℕ → L2R3 := fun n => (memLp_of_continuous_hasCompactSupport (hcd n).continuous (hcs n)).toLp (φ n)
  have hconv_L2 : Tendsto φL atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
      rw [one_div]; gcongr
    exact (hdist0 n).trans (lt_of_le_of_lt hle hN)
  have hconv_j : ∀ j : Fin 3, Tendsto (fun n => weakDeriv j (φL n)) atTop (𝓝 (weakDeriv j u)) := by
    intro j
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
      rw [one_div]; gcongr
    exact (hdistj n j).trans (lt_of_le_of_lt hle hN)
  have hmeas_conv : TendstoInMeasure volume (fun n => (φ n : R3 → ℂ)) atTop (u : R3 → ℂ) := by
    have heLp : Tendsto (fun n => eLpNorm ((φ n : R3 → ℂ) - (u : R3 → ℂ)) 2 volume) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ENNReal.ofReal ‖φL n - u‖) atTop (𝓝 0) := by
        have h := (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_iff_norm_sub_tendsto_zero.mp hconv_L2)
        rw [ENNReal.ofReal_zero] at h
        exact h
      refine h1.congr fun n => ?_
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (φL n - u))]
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub (φL n) u,
        MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport (hcd n).continuous (hcs n))] with x h1 h2
      dsimp only [φL] at h1
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
    exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (fun n => (hcd n).continuous.aestronglyMeasurable) (Lp.aestronglyMeasurable u) heLp
  obtain ⟨ns, hns_mono, hae_sub⟩ := hmeas_conv.exists_seq_tendsto_ae
  have hfatou : (∫⁻ x : R3, ENNReal.ofReal (‖(u : R3 → ℂ) x‖ ^ 2 / ‖x‖ ^ 2)) ≤
      ENNReal.ofReal (4 * gradNorm u ^ 2) := by
    have hliminf_ae : ∀ᵐ x : R3 ∂volume,
        ENNReal.ofReal (‖(u : R3 → ℂ) x‖ ^ 2 / ‖x‖ ^ 2) =
          liminf (fun k : ℕ => ENNReal.ofReal (‖φ (ns k) x‖ ^ 2 / ‖x‖ ^ 2)) atTop := by
      filter_upwards [hae_sub] with x hx
      have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (‖φ (ns k) x‖ ^ 2 / ‖x‖ ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (‖(u : R3 → ℂ) x‖ ^ 2 / ‖x‖ ^ 2))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp ((hx.norm.pow 2).div_const _)
      exact ht.liminf_eq.symm
    rw [MeasureTheory.lintegral_congr_ae hliminf_ae]
    have hmeas_k : ∀ k : ℕ, Measurable (fun x : R3 => ENNReal.ofReal (‖φ (ns k) x‖ ^ 2 / ‖x‖ ^ 2)) :=
      fun k => ENNReal.measurable_ofReal.comp (((hcd (ns k)).continuous.norm.pow 2).measurable.div
        (continuous_norm.pow 2).measurable)
    have hle1 : (∫⁻ x : R3, liminf (fun k : ℕ => ENNReal.ofReal (‖φ (ns k) x‖ ^ 2 / ‖x‖ ^ 2)) atTop) ≤
        liminf (fun k : ℕ => ∫⁻ x : R3, ENNReal.ofReal (‖φ (ns k) x‖ ^ 2 / ‖x‖ ^ 2)) atTop :=
      MeasureTheory.lintegral_liminf_le hmeas_k
    have hstep_k : ∀ k : ℕ,
        (∫⁻ x : R3, ENNReal.ofReal (‖φ (ns k) x‖ ^ 2 / ‖x‖ ^ 2)) ≤
          ENNReal.ofReal (4 * ∑ j : Fin 3, ‖weakDeriv j (φL (ns k))‖ ^ 2) := by
      intro k
      refine (hardy_ccinfty (hcd (ns k)) (hcs (ns k))).trans_eq ?_
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_of_ccinfty (hcd (ns k)) (hcs (ns k)) j),
          norm_sq_L2_eq_integral]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport
        (((hcd (ns k)).continuous_fderiv (by simp)).clm_apply continuous_const)
        (hasCompactSupport_fderiv_eVec (hcs (ns k)) j))] with x hx
      rw [hx]
    have hlim_rhs : Tendsto (fun k : ℕ => ENNReal.ofReal (4 * ∑ j : Fin 3, ‖weakDeriv j (φL (ns k))‖ ^ 2))
        atTop (𝓝 (ENNReal.ofReal (4 * gradNorm u ^ 2))) := by
      rw [gradNorm_sq]
      apply (ENNReal.continuous_ofReal.tendsto _).comp
      exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ =>
        ((hconv_j j).comp hns_mono.tendsto_atTop).norm.pow 2)
    have hle2 : liminf (fun k => ∫⁻ x : R3, ENNReal.ofReal (‖φ (ns k) x‖ ^ 2 / ‖x‖ ^ 2)) atTop ≤
        liminf (fun k => ENNReal.ofReal (4 * ∑ j : Fin 3, ‖weakDeriv j (φL (ns k))‖ ^ 2)) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall hstep_k)
    rw [hlim_rhs.liminf_eq] at hle2
    exact hle1.trans hle2
  have hmeas_pot : AEStronglyMeasurable (fun x : R3 => (((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) * (u : R3 → ℂ) x) volume :=
    (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable.inv).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)
  have heq_enorm : (∫⁻ x : R3, ‖(((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) * (u : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) =
      ∫⁻ x : R3, ENNReal.ofReal (‖(u : R3 → ℂ) x‖ ^ 2 / ‖x‖ ^ 2) := by
    congr 1; funext x
    rw [enorm_sq_eq_ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        mul_pow, inv_pow, div_eq_inv_mul]
  have hmem : MemLp (fun x : R3 => (((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) * (u : R3 → ℂ) x) 2 volume := by
    refine ⟨hmeas_pot, ?_⟩
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [heq_enorm]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top).ne
  refine ⟨hmem, ?_⟩
  have hpot_eq : coulombPot u = hmem.toLp (fun x : R3 => (((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) * (u : R3 → ℂ) x) := by
    unfold coulombPot; rw [dif_pos hmem]
  rw [hpot_eq]
  have hnorm_le_sq : ‖hmem.toLp (fun x : R3 => (((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) * (u : R3 → ℂ) x)‖ ^ 2 ≤
      4 * gradNorm u ^ 2 := by
    rw [norm_sq_L2_eq_integral]
    have hae : (fun x : R3 => ‖(hmem.toLp (fun y : R3 => (((‖y‖ : ℝ)⁻¹ : ℝ) : ℂ) * (u : R3 → ℂ) y) : R3 → ℂ) x‖ ^ 2) =ᵐ[volume]
        fun x : R3 => ‖(u : R3 → ℂ) x‖ ^ 2 / ‖x‖ ^ 2 := by
      filter_upwards [MemLp.coeFn_toLp hmem] with x hx
      rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          mul_pow, inv_pow, div_eq_inv_mul]
    rw [MeasureTheory.integral_congr_ae hae]
    have hint_sq : Integrable (fun x : R3 => ‖(u : R3 → ℂ) x‖ ^ 2 / ‖x‖ ^ 2) volume :=
      (hmem.integrable_norm_rpow (by norm_num) (by norm_num)).congr (ae_of_all _ fun x => by
        simp [Complex.norm_real, mul_pow, inv_pow, div_eq_inv_mul])
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ => by positivity)] at hfatou
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
    rwa [ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ => by positivity),
         ENNReal.toReal_ofReal (by positivity)] at this
  nlinarith [norm_nonneg (hmem.toLp (fun x : R3 => (((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) * (u : R3 → ℂ) x)),
    gradNorm_nonneg u]

private lemma coulombPot_ae {u : L2R3} (hu : InH1 u) :
    (coulombPot u : R3 → ℂ) =ᵐ[volume] fun x : R3 => (((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) * (u : R3 → ℂ) x := by
  have hmem := (hardy_inH1 hu).1
  unfold coulombPot
  rw [dif_pos hmem]
  exact MemLp.coeFn_toLp hmem

private lemma coulombPot_norm_le {u : L2R3} (hu : InH1 u) : ‖coulombPot u‖ ≤ 2 * gradNorm u :=
  (hardy_inH1 hu).2

private lemma coulombPot_add {u v : L2R3} (hu : InH1 u) (hv : InH1 v) :
    coulombPot (u + v) = coulombPot u + coulombPot v := by
  ext1
  filter_upwards [coulombPot_ae (inH1_add hu hv), coulombPot_ae hu, coulombPot_ae hv,
    Lp.coeFn_add u v, Lp.coeFn_add (coulombPot u) (coulombPot v)] with x h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]

private lemma coulombPot_smul (c : ℂ) {u : L2R3} (hu : InH1 u) :
    coulombPot (c • u) = c • coulombPot u := by
  ext1
  filter_upwards [coulombPot_ae (inH1_smul c hu), coulombPot_ae hu,
    Lp.coeFn_smul c u, Lp.coeFn_smul c (coulombPot u)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.smul_apply, smul_eq_mul]; ring

private lemma coulombPot_sub {u v : L2R3} (hu : InH1 u) (hv : InH1 v) :
    coulombPot (u - v) = coulombPot u - coulombPot v := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ v, coulombPot_add hu (inH1_smul _ hv),
      coulombPot_smul (-1) hv, neg_one_smul]

private lemma inner_coulombPot_symm {u v : L2R3} (hu : InH1 u) (hv : InH1 v) :
    ⟪coulombPot u, v⟫_ℂ = ⟪u, coulombPot v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [coulombPot_ae hu, coulombPot_ae hv] with x h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private lemma inner_coulombPot_nonneg {u : L2R3} (hu : InH1 u) :
    0 ≤ (⟪coulombPot u, u⟫_ℂ).re ∧ (⟪coulombPot u, u⟫_ℂ).im = 0 := by
  rw [L2.inner_def]
  have hae : (fun x : R3 => ⟪(coulombPot u : R3 → ℂ) x, (u : R3 → ℂ) x⟫_ℂ) =ᵐ[volume]
      fun x : R3 => ((‖x‖⁻¹ * ‖(u : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [coulombPot_ae hu] with x hx
    rw [hx, RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [mul_comm ((u : R3 → ℂ) x), mul_assoc, mul_comm (conj ((u : R3 → ℂ) x)),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [MeasureTheory.integral_congr_ae hae]
  have hint_r : Integrable (fun x : R3 => ‖x‖⁻¹ * ‖(u : R3 → ℂ) x‖ ^ 2) volume := by
    have h1 : Integrable (fun x : R3 => ‖(((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) * (u : R3 → ℂ) x‖ * ‖(u : R3 → ℂ) x‖) volume :=
      (hardy_inH1 hu).1.norm.integrable_mul (Lp.memLp u).norm
    refine h1.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        mul_assoc, ← sq]
  have hof : (∫ x : R3, ((‖x‖⁻¹ * ‖(u : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ x : R3, ‖x‖⁻¹ * ‖(u : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_r
  rw [hof, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨MeasureTheory.integral_nonneg fun x => by positivity, rfl⟩

private lemma inner_coulombPot_re_le {u : L2R3} (hu : InH1 u) :
    (⟪coulombPot u, u⟫_ℂ).re ≤ gradNorm u ^ 2 + ‖u‖ ^ 2 := by
  have h1 : (⟪coulombPot u, u⟫_ℂ).re ≤ ‖⟪coulombPot u, u⟫_ℂ‖ := Complex.re_le_norm _
  have h2 : ‖⟪coulombPot u, u⟫_ℂ‖ ≤ ‖coulombPot u‖ * ‖u‖ := norm_inner_le_norm _ _
  have h3 := coulombPot_norm_le hu
  nlinarith [sq_nonneg (gradNorm u - ‖u‖), norm_nonneg u]

private lemma integrable_coulombForce {u v : L2R3} (hu : InH1 u) (hv : InH1 v) (j : Fin 3) :
    Integrable (fun x : R3 =>
      conj ((u : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (v : R3 → ℂ) x)) volume := by
  have hu_pot := (hardy_inH1 hu).1
  have hv_pot := (hardy_inH1 hv).1
  have hdom : Integrable (fun x : R3 => ‖(((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) * (u : R3 → ℂ) x‖ *
      ‖(((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) * (v : R3 → ℂ) x‖) volume :=
    hu_pot.norm.integrable_mul hv_pot.norm
  refine hdom.mono' ?_ ?_
  · exact (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).mul
      ((Complex.continuous_ofReal.measurable.comp
        ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.measurable.div (continuous_norm.pow 3).measurable)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable v))
  · filter_upwards [ae_ne_zero] with x hx
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (pow_pos hxp 3)]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hxp))]
    have hcoord : |x j| / ‖x‖ ^ 3 ≤ ‖x‖⁻¹ * ‖x‖⁻¹ := by
      have := norm_coord_le x j
      rw [div_le_iff₀ (pow_pos hxp 3)]
      have hcalc : ‖x‖⁻¹ * ‖x‖⁻¹ * ‖x‖ ^ 3 = ‖x‖ := by field_simp [ne_of_gt hxp]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoord
      (mul_nonneg (norm_nonneg ((u : R3 → ℂ) x)) (norm_nonneg ((v : R3 → ℂ) x)))
    linarith

private lemma norm_integral_coulombForce_le {u v : L2R3} (hu : InH1 u) (hv : InH1 v) (j : Fin 3) :
    ‖∫ x : R3, conj ((u : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (v : R3 → ℂ) x)‖ ≤
      4 * gradNorm u * gradNorm v := by
  have h1 : ‖∫ x : R3, conj ((u : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (v : R3 → ℂ) x)‖ ≤
      ∫ x : R3, ‖conj ((u : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (v : R3 → ℂ) x)‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have h2 : (∫ x : R3, ‖conj ((u : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (v : R3 → ℂ) x)‖) ≤
      ∫ x : R3, ‖(coulombPot u : R3 → ℂ) x‖ * ‖(coulombPot v : R3 → ℂ) x‖ := by
    refine MeasureTheory.integral_mono_ae (integrable_coulombForce hu hv j).norm
      ((Lp.memLp (coulombPot u)).norm.integrable_mul (Lp.memLp (coulombPot v)).norm) ?_
    filter_upwards [ae_ne_zero, coulombPot_ae hu, coulombPot_ae hv] with x hx hpu hpv
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [hpu, hpv, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (pow_pos hxp 3), Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hxp))]
    have hcoord : |x j| / ‖x‖ ^ 3 ≤ ‖x‖⁻¹ * ‖x‖⁻¹ := by
      have := norm_coord_le x j
      rw [div_le_iff₀ (pow_pos hxp 3)]
      have hcalc : ‖x‖⁻¹ * ‖x‖⁻¹ * ‖x‖ ^ 3 = ‖x‖ := by field_simp [ne_of_gt hxp]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoord
      (mul_nonneg (norm_nonneg ((u : R3 → ℂ) x)) (norm_nonneg ((v : R3 → ℂ) x)))
    linarith
  have h3 : (∫ x : R3, ‖(coulombPot u : R3 → ℂ) x‖ * ‖(coulombPot v : R3 → ℂ) x‖) ≤
      ‖coulombPot u‖ * ‖coulombPot v‖ := by
    let au : Lp ℝ 2 (volume : Measure R3) := (Lp.memLp (coulombPot u)).norm.toLp _
    let av : Lp ℝ 2 (volume : Measure R3) := (Lp.memLp (coulombPot v)).norm.toLp _
    have hinner : (∫ x : R3, ‖(coulombPot u : R3 → ℂ) x‖ * ‖(coulombPot v : R3 → ℂ) x‖) = ⟪au, av⟫_ℝ := by
      rw [L2.inner_def]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (Lp.memLp (coulombPot u)).norm,
        MemLp.coeFn_toLp (Lp.memLp (coulombPot v)).norm] with x h1 h2
      rw [h1, h2, RCLike.inner_apply]; simp [mul_comm]
    have hau : ‖au‖ = ‖coulombPot u‖ := by
      rw [Lp.norm_def, Lp.norm_def]; congr 1
      apply eLpNorm_congr_norm_ae
      filter_upwards [MemLp.coeFn_toLp (Lp.memLp (coulombPot u)).norm] with x hx
      rw [hx, Real.norm_of_nonneg (norm_nonneg _)]
    have hav : ‖av‖ = ‖coulombPot v‖ := by
      rw [Lp.norm_def, Lp.norm_def]; congr 1
      apply eLpNorm_congr_norm_ae
      filter_upwards [MemLp.coeFn_toLp (Lp.memLp (coulombPot v)).norm] with x hx
      rw [hx, Real.norm_of_nonneg (norm_nonneg _)]
    rw [hinner, ← hau, ← hav]
    exact (le_abs_self _).trans (abs_real_inner_le_norm au av)
  have h4 := coulombPot_norm_le hu
  have h5 := coulombPot_norm_le hv
  nlinarith [norm_nonneg (coulombPot u), norm_nonneg (coulombPot v), gradNorm_nonneg u, gradNorm_nonneg v]

private lemma coulomb_ibp_ccinfty {φ ψ : R3 → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ) (j : Fin 3) :
    (∫ x : R3, (((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) * (conj (φ x) * fderiv ℝ ψ x (eVec j) +
        conj (fderiv ℝ φ x (eVec j)) * ψ x)) =
      ∫ x : R3, conj (φ x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * ψ x) := by
  let φL := (memLp_of_continuous_hasCompactSupport hφ.continuous hφ_cs).toLp φ
  let ψL := (memLp_of_continuous_hasCompactSupport hψ.continuous hψ_cs).toLp ψ
  have hφ_h1 : InH1 φL := inH1_of_ccinfty hφ hφ_cs
  have hψ_h1 : InH1 ψL := inH1_of_ccinfty hψ hψ_cs
  have hφ_pot_mem : MemLp (fun x : R3 => ‖x‖⁻¹ * ‖φ x‖) 2 volume := by
    have hae : (fun x : R3 => ‖(((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) * (φL : R3 → ℂ) x‖) =ᵐ[volume]
        fun x : R3 => ‖x‖⁻¹ * ‖φ x‖ := by
      filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hφ.continuous hφ_cs)] with x hx
      rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
    exact (hardy_inH1 hφ_h1).1.norm.ae_eq hae
  have hψ_pot_mem : MemLp (fun x : R3 => ‖x‖⁻¹ * ‖ψ x‖) 2 volume := by
    have hae : (fun x : R3 => ‖(((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) * (ψL : R3 → ℂ) x‖) =ᵐ[volume]
        fun x : R3 => ‖x‖⁻¹ * ‖ψ x‖ := by
      filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hψ.continuous hψ_cs)] with x hx
      rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
    exact (hardy_inH1 hψ_h1).1.norm.ae_eq hae
  have hstep : ∀ n : ℕ,
      (∫ x : R3, (((‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          (conj (φ x) * fderiv ℝ ψ x (eVec j) + conj (fderiv ℝ φ x (eVec j)) * ψ x)) =
        ∫ x : R3, conj (φ x) *
          (((x j * (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * ψ x) := by
    intro n
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    have hden_pos : ∀ x : R3, 0 < ‖x‖ ^ 2 + ε ^ 2 := fun x => by positivity
    have hden_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => ‖x‖ ^ 2 + ε ^ 2) :=
      contDiff_norm_sq_add_const (ε ^ 2)
    let V : R3 → ℂ := fun x => (((‖x‖ ^ 2 + ε ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
    have hV_cd : ContDiff ℝ 1 V :=
      (Complex.ofRealCLM.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp
        ((hden_cd.of_le (WithTop.coe_le_coe.mpr le_top)).rpow_const_of_ne (fun x => ne_of_gt (hden_pos x)))
    have hV_deriv : ∀ x : R3, fderiv ℝ V x (eVec j) =
        -(((x j * (‖x‖ ^ 2 + ε ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ)) := by
      intro x
      have hpath : HasDerivAt (fun t : ℝ => x + t • eVec j) (eVec j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec j)).const_add x
      have hd_den := hasDerivAt_norm_sq_add_const (ε ^ 2) x j
      have hrp : HasDerivAt (fun z : ℝ => z ^ (-1 / 2 : ℝ))
          ((-1 / 2 : ℝ) * (‖x + (0 : ℝ) • eVec j‖ ^ 2 + ε ^ 2) ^ ((-1 / 2 : ℝ) - 1))
          (‖x + (0 : ℝ) • eVec j‖ ^ 2 + ε ^ 2) :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (hden_pos (x + (0 : ℝ) • eVec j))))
      have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hrp.comp 0 hd_den)
      have hdir : HasDerivAt (fun t : ℝ => V (x + t • eVec j))
          (fderiv ℝ V (x + (0 : ℝ) • eVec j) (eVec j)) 0 :=
        HasFDerivAt.comp_hasDerivAt 0
          ((hV_cd.differentiable one_ne_zero (x + (0 : ℝ) • eVec j)).hasFDerivAt) hpath
      have heq := hdir.unique hcomp
      simp only [zero_smul, add_zero, Complex.ofRealCLM_apply] at heq
      rw [heq]
      have hexp : (-1 / 2 : ℝ) - 1 = -3 / 2 := by norm_num
      rw [hexp, ← Complex.ofReal_neg]; congr 1; ring
    have hprod_cd : ContDiff ℝ 1 (fun x : R3 => conj (φ x) * ψ x) :=
      ((Complex.conjCLE.contDiff.comp hφ).mul hψ).of_le (WithTop.coe_le_coe.mpr le_top)
    have hprod_cs : HasCompactSupport (fun x : R3 => conj (φ x) * ψ x) := hψ_cs.mul_left
    have hprod_deriv : ∀ x : R3, fderiv ℝ (fun y : R3 => conj (φ y) * ψ y) x (eVec j) =
        conj (φ x) * fderiv ℝ ψ x (eVec j) + conj (fderiv ℝ φ x (eVec j)) * ψ x := by
      intro x
      change fderiv ℝ (Complex.conjCLE ∘ φ * ψ) x (eVec j) = _
      have hd := ((Complex.conjCLE.hasFDerivAt.comp x (hφ.differentiable (by simp) x).hasFDerivAt).mul
        (hψ.differentiable (by simp) x).hasFDerivAt).fderiv
      rw [hd]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Function.comp_apply, smul_eq_mul]
      ring
    have hibp := integral_ibp_C1_right hV_cd hprod_cd hprod_cs j
    simp_rw [hprod_deriv, hV_deriv, neg_mul, MeasureTheory.integral_neg, neg_neg] at hibp
    simpa [V, ε, mul_comm, mul_left_comm, mul_assoc] using hibp
  have hLHS_tendsto : Tendsto (fun n : ℕ =>
      ∫ x : R3, (((‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        (conj (φ x) * fderiv ℝ ψ x (eVec j) + conj (fderiv ℝ φ x (eVec j)) * ψ x)) atTop
      (𝓝 (∫ x : R3, (((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) *
        (conj (φ x) * fderiv ℝ ψ x (eVec j) + conj (fderiv ℝ φ x (eVec j)) * ψ x))) := by
    let bound : R3 → ℝ := fun x =>
      ‖x‖⁻¹ * (‖φ x‖ * ‖fderiv ℝ ψ x (eVec j)‖ + ‖fderiv ℝ φ x (eVec j)‖ * ‖ψ x‖)
    have hbound_int : Integrable bound volume := by
      have h1 : Integrable (fun x : R3 => (‖x‖⁻¹ * ‖φ x‖) * ‖fderiv ℝ ψ x (eVec j)‖) volume :=
        hφ_pot_mem.integrable_mul (memLp_of_continuous_hasCompactSupport
          ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
          (hasCompactSupport_fderiv_eVec hψ_cs j)).norm
      have h2 : Integrable (fun x : R3 => (‖x‖⁻¹ * ‖ψ x‖) * ‖fderiv ℝ φ x (eVec j)‖) volume :=
        hψ_pot_mem.integrable_mul (memLp_of_continuous_hasCompactSupport
          ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
          (hasCompactSupport_fderiv_eVec hφ_cs j)).norm
      refine (h1.add h2).congr (ae_of_all _ fun x => by dsimp [bound]; ring)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro n
      refine ((Complex.continuous_ofReal.comp (((continuous_norm.pow 2).add continuous_const).rpow_const
        (fun x => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < ‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2))))).mul ?_).aestronglyMeasurable
      exact ((Complex.conjCLE.continuous.comp hφ.continuous).mul
          ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)).add
        ((Complex.conjCLE.continuous.comp ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).mul
          hψ.continuous)
    · intro n
      filter_upwards [ae_ne_zero] with x hx
      have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hle_v : (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-1 / 2 : ℝ) ≤ ‖x‖⁻¹ := by
        have hstep := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxp)
          (le_add_of_nonneg_right (sq_nonneg (((n : ℝ) + 1)⁻¹))) (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        have hsq : (‖x‖ ^ 2) ^ (-1 / 2 : ℝ) = ‖x‖⁻¹ := by
          rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (le_of_lt hxp)]
          have : ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -(1 : ℝ) := by norm_num
          rw [this, Real.rpow_neg_one]
        rwa [hsq] at hstep
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have htri : ‖conj (φ x) * fderiv ℝ ψ x (eVec j) + conj (fderiv ℝ φ x (eVec j)) * ψ x‖ ≤
          ‖φ x‖ * ‖fderiv ℝ ψ x (eVec j)‖ + ‖fderiv ℝ φ x (eVec j)‖ * ‖ψ x‖ := by
        calc _ ≤ ‖conj (φ x) * fderiv ℝ ψ x (eVec j)‖ + ‖conj (fderiv ℝ φ x (eVec j)) * ψ x‖ := norm_add_le _ _
          _ = _ := by simp
      exact mul_le_mul hle_v htri (norm_nonneg _) (inv_nonneg.mpr (le_of_lt hxp))
    · filter_upwards [ae_ne_zero] with x hx
      have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hinv0 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [zero_pow (by norm_num : 2 ≠ 0)] using h1.pow 2
      have hden : Tendsto (fun n : ℕ => ‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add hinv0
      have hrp : Tendsto (fun n : ℕ => (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-1 / 2 : ℝ)) atTop
          (𝓝 (‖x‖⁻¹)) := by
        have hsq : (‖x‖ ^ 2) ^ (-1 / 2 : ℝ) = ‖x‖⁻¹ := by
          rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (le_of_lt hxp)]
          have : ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -(1 : ℝ) := by norm_num
          rw [this, Real.rpow_neg_one]
        rw [← hsq]
        exact (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (sq_pos_of_pos hxp)))).tendsto.comp hden
      exact ((Complex.continuous_ofReal.tendsto _).comp hrp).mul tendsto_const_nhds
  have hRHS_tendsto : Tendsto (fun n : ℕ =>
      ∫ x : R3, conj (φ x) *
        (((x j * (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * ψ x)) atTop
      (𝓝 (∫ x : R3, conj (φ x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * ψ x))) := by
    let bound : R3 → ℝ := fun x => (‖x‖⁻¹ * ‖φ x‖) * (‖x‖⁻¹ * ‖ψ x‖)
    have hbound_int : Integrable bound volume := hφ_pot_mem.integrable_mul hψ_pot_mem
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro n
      refine ((Complex.conjCLE.continuous.comp hφ.continuous).mul
        ((Complex.continuous_ofReal.comp ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.mul
          (((continuous_norm.pow 2).add continuous_const).rpow_const
            (fun x => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < ‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2)))))).mul
          hψ.continuous)).aestronglyMeasurable
    · intro n
      filter_upwards [ae_ne_zero] with x hx
      have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hle_v : (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-3 / 2 : ℝ) ≤ (‖x‖ ^ 3)⁻¹ := by
        have hstep := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxp)
          (le_add_of_nonneg_right (sq_nonneg (((n : ℝ) + 1)⁻¹))) (by norm_num : (-3 / 2 : ℝ) ≤ 0)
        have hsq : (‖x‖ ^ 2) ^ (-3 / 2 : ℝ) = (‖x‖ ^ 3)⁻¹ := by
          rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (le_of_lt hxp)]
          have : ((2 : ℕ) : ℝ) * (-3 / 2 : ℝ) = -((3 : ℕ) : ℝ) := by norm_num
          rw [this, Real.rpow_neg (le_of_lt hxp), Real.rpow_natCast]
        rwa [hsq] at hstep
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hcoord : |x j| * (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-3 / 2 : ℝ) ≤ ‖x‖⁻¹ * ‖x‖⁻¹ := by
        calc |x j| * (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-3 / 2 : ℝ)
            ≤ ‖x‖ * (‖x‖ ^ 3)⁻¹ := mul_le_mul (norm_coord_le x j) hle_v (Real.rpow_nonneg (by positivity) _) (le_of_lt hxp)
          _ = ‖x‖⁻¹ * ‖x‖⁻¹ := by field_simp [ne_of_gt hxp]
      have hmul := mul_le_mul_of_nonneg_right hcoord (mul_nonneg (norm_nonneg (φ x)) (norm_nonneg (ψ x)))
      dsimp [bound]; linarith
    · filter_upwards [ae_ne_zero] with x hx
      have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hinv0 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [zero_pow (by norm_num : 2 ≠ 0)] using h1.pow 2
      have hden : Tendsto (fun n : ℕ => ‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add hinv0
      have hrp : Tendsto (fun n : ℕ => x j * (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-3 / 2 : ℝ)) atTop
          (𝓝 (x j / ‖x‖ ^ 3)) := by
        have hsq : x j * (‖x‖ ^ 2) ^ (-3 / 2 : ℝ) = x j / ‖x‖ ^ 3 := by
          rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (le_of_lt hxp)]
          have : ((2 : ℕ) : ℝ) * (-3 / 2 : ℝ) = -((3 : ℕ) : ℝ) := by norm_num
          rw [this, Real.rpow_neg (le_of_lt hxp), Real.rpow_natCast, div_eq_mul_inv]
        rw [← hsq]
        exact tendsto_const_nhds.mul
          ((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (sq_pos_of_pos hxp)))).tendsto.comp hden)
      exact tendsto_const_nhds.mul (((Complex.continuous_ofReal.tendsto _).comp hrp).mul tendsto_const_nhds)
  have hRHS_eq : Tendsto (fun n : ℕ =>
      ∫ x : R3, (((‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        (conj (φ x) * fderiv ℝ ψ x (eVec j) + conj (fderiv ℝ φ x (eVec j)) * ψ x)) atTop
      (𝓝 (∫ x : R3, conj (φ x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * ψ x))) :=
    hRHS_tendsto.congr fun n => (hstep n).symm
  exact tendsto_nhds_unique hLHS_tendsto hRHS_eq

private lemma gradNorm_add_le {u v : L2R3} (hu : InH1 u) (hv : InH1 v) :
    gradNorm (u + v) ≤ gradNorm u + gradNorm v := by
  have hsq : gradNorm (u + v) ^ 2 ≤ (gradNorm u + gradNorm v) ^ 2 := by
    rw [gradNorm_sq, add_sq, gradNorm_sq, gradNorm_sq]
    have hcomp : ∀ k : Fin 3, ‖weakDeriv k (u + v)‖ ≤ ‖weakDeriv k u‖ + ‖weakDeriv k v‖ := fun k => by
      rw [weakDeriv_add hu hv]; exact norm_add_le _ _
    have hcs : (∑ k : Fin 3, ‖weakDeriv k u‖ * ‖weakDeriv k v‖) ≤ gradNorm u * gradNorm v := by
      have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k : Fin 3 => ‖weakDeriv k u‖)
        (fun k : Fin 3 => ‖weakDeriv k v‖)
      simpa [gradNorm] using this
    have hsum : (∑ k : Fin 3, ‖weakDeriv k (u + v)‖ ^ 2) ≤
        (∑ k : Fin 3, ‖weakDeriv k u‖ ^ 2) + 2 * (∑ k : Fin 3, ‖weakDeriv k u‖ * ‖weakDeriv k v‖) +
        (∑ k : Fin 3, ‖weakDeriv k v‖ ^ 2) := by
      have : ∀ k : Fin 3, ‖weakDeriv k (u + v)‖ ^ 2 ≤
          ‖weakDeriv k u‖ ^ 2 + 2 * (‖weakDeriv k u‖ * ‖weakDeriv k v‖) + ‖weakDeriv k v‖ ^ 2 := fun k => by
        have := pow_le_pow_left₀ (norm_nonneg _) (hcomp k) 2
        linarith
      calc _ ≤ ∑ k : Fin 3, (‖weakDeriv k u‖ ^ 2 + 2 * (‖weakDeriv k u‖ * ‖weakDeriv k v‖) +
            ‖weakDeriv k v‖ ^ 2) := Finset.sum_le_sum fun k _ => this k
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  nlinarith [gradNorm_nonneg (u + v), gradNorm_nonneg u, gradNorm_nonneg v]

private lemma gradNorm_neg {u : L2R3} (hu : InH1 u) : gradNorm (-u) = gradNorm u := by
  simp only [gradNorm]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  rw [weakDeriv_neg hu, norm_neg]

private lemma coulombForce_sub_bound {a₁ a₂ b₁ b₂ : L2R3}
    (ha₁ : InH1 a₁) (ha₂ : InH1 a₂) (hb₁ : InH1 b₁) (hb₂ : InH1 b₂) (j : Fin 3) :
    ‖(∫ x : R3, conj ((a₁ : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (b₁ : R3 → ℂ) x)) -
      (∫ x : R3, conj ((a₂ : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (b₂ : R3 → ℂ) x))‖ ≤
      4 * gradNorm (a₁ - a₂) * gradNorm b₁ + 4 * gradNorm a₂ * gradNorm (b₁ - b₂) := by
  have hi1 := integrable_coulombForce (inH1_sub ha₁ ha₂) hb₁ j
  have hi2 := integrable_coulombForce ha₂ (inH1_sub hb₁ hb₂) j
  have hsplit : (∫ x : R3, conj ((a₁ : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (b₁ : R3 → ℂ) x)) -
      (∫ x : R3, conj ((a₂ : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (b₂ : R3 → ℂ) x)) =
      (∫ x : R3, conj ((⇑(a₁ - a₂)) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (b₁ : R3 → ℂ) x)) +
      (∫ x : R3, conj ((a₂ : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (⇑(b₁ - b₂)) x)) := by
    rw [← MeasureTheory.integral_sub (integrable_coulombForce ha₁ hb₁ j) (integrable_coulombForce ha₂ hb₂ j),
        ← MeasureTheory.integral_add hi1 hi2]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [Lp.coeFn_sub a₁ a₂, Lp.coeFn_sub b₁ b₂] with x hx1 hx2
    rw [hx1, hx2, Pi.sub_apply, Pi.sub_apply, map_sub]; ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_integral_coulombForce_le (inH1_sub ha₁ ha₂) hb₁ j)
    (norm_integral_coulombForce_le ha₂ (inH1_sub hb₁ hb₂) j))

private lemma coulomb_ibp_inH1 {u v : L2R3} (hu : InH1 u) (hv : InH1 v) (j : Fin 3) :
    ⟪coulombPot u, weakDeriv j v⟫_ℂ + ⟪weakDeriv j u, coulombPot v⟫_ℂ =
      ∫ x : R3, conj ((u : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (v : R3 → ℂ) x) := by
  have hcc : ∀ (φ ψ : R3 → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
      (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ),
      let φL := (memLp_of_continuous_hasCompactSupport hφ.continuous hφ_cs).toLp φ
      let ψL := (memLp_of_continuous_hasCompactSupport hψ.continuous hψ_cs).toLp ψ
      ⟪coulombPot φL, weakDeriv j ψL⟫_ℂ + ⟪weakDeriv j φL, coulombPot ψL⟫_ℂ =
        ∫ x : R3, conj ((φL : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (ψL : R3 → ℂ) x) := by
    intro φ ψ hφ hφ_cs hψ hψ_cs φL ψL
    have hφ_h1 : InH1 φL := inH1_of_ccinfty hφ hφ_cs
    have hψ_h1 : InH1 ψL := inH1_of_ccinfty hψ hψ_cs
    rw [weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_of_ccinfty hψ hψ_cs j),
        weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_of_ccinfty hφ hφ_cs j),
        L2.inner_def, L2.inner_def, ← MeasureTheory.integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    have hL_ae : (fun x : R3 => ⟪(coulombPot φL : R3 → ℂ) x,
          ((memLp_of_continuous_hasCompactSupport ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
            (hasCompactSupport_fderiv_eVec hψ_cs j)).toLp (fun y => fderiv ℝ ψ y (eVec j)) : R3 → ℂ) x⟫_ℂ +
        ⟪((memLp_of_continuous_hasCompactSupport ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
            (hasCompactSupport_fderiv_eVec hφ_cs j)).toLp (fun y => fderiv ℝ φ y (eVec j)) : R3 → ℂ) x,
          (coulombPot ψL : R3 → ℂ) x⟫_ℂ) =ᵐ[volume]
        fun x : R3 => (((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) *
          (conj (φ x) * fderiv ℝ ψ x (eVec j) + conj (fderiv ℝ φ x (eVec j)) * ψ x) := by
      filter_upwards [coulombPot_ae hφ_h1, coulombPot_ae hψ_h1,
        MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hφ.continuous hφ_cs),
        MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hψ.continuous hψ_cs),
        MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
          (hasCompactSupport_fderiv_eVec hφ_cs j)),
        MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
          (hasCompactSupport_fderiv_eVec hψ_cs j))] with x hp1 hp2 h1 h2 hd1 hd2
      rw [hp1, hp2, h1, h2, hd1, hd2]
      simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    have hR_ae : (fun x : R3 => conj ((φL : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (ψL : R3 → ℂ) x)) =ᵐ[volume]
        fun x : R3 => conj (φ x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * ψ x) := by
      filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hφ.continuous hφ_cs),
        MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hψ.continuous hψ_cs)] with x h1 h2
      rw [h1, h2]
    rw [MeasureTheory.integral_congr_ae hL_ae, MeasureTheory.integral_congr_ae hR_ae]
    exact coulomb_ibp_ccinfty hφ hφ_cs hψ hψ_cs j
  have hgrad_le_of_all : ∀ {w : L2R3} {δ : ℝ}, 0 ≤ δ → (∀ k : Fin 3, ‖weakDeriv k w‖ ≤ δ) →
      gradNorm w ≤ 2 * δ := by
    intro w δ hδ hk
    have hsq : gradNorm w ^ 2 ≤ (2 * δ) ^ 2 := by
      rw [gradNorm_sq]
      have hsum : (∑ k : Fin 3, ‖weakDeriv k w‖ ^ 2) ≤ ∑ _ : Fin 3, δ ^ 2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hk k) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
      nlinarith
    nlinarith [gradNorm_nonneg w]
  apply eq_of_forall_dist_le
  intro ε hε
  let M : ℝ := 40 * (gradNorm u + gradNorm v + 1)
  have hM : 0 < M := by dsimp [M]; linarith [gradNorm_nonneg u, gradNorm_nonneg v]
  let δ : ℝ := min 1 (ε / M)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hM)
  obtain ⟨φ, hφ, hφ_cs, _, hφ_d⟩ := exists_ccinfty_approx_H1 hu hδ
  obtain ⟨ψ, hψ, hψ_cs, _, hψ_d⟩ := exists_ccinfty_approx_H1 hv hδ
  let φL := (memLp_of_continuous_hasCompactSupport hφ.continuous hφ_cs).toLp φ
  let ψL := (memLp_of_continuous_hasCompactSupport hψ.continuous hψ_cs).toLp ψ
  have hφ_h1 : InH1 φL := inH1_of_ccinfty hφ hφ_cs
  have hψ_h1 : InH1 ψL := inH1_of_ccinfty hψ hψ_cs
  have hgu : gradNorm (u - φL) ≤ 2 * δ := hgrad_le_of_all (le_of_lt hδ) fun k => by
    rw [weakDeriv_sub hu hφ_h1, norm_sub_rev]; exact le_of_lt (hφ_d k)
  have hgv : gradNorm (v - ψL) ≤ 2 * δ := hgrad_le_of_all (le_of_lt hδ) fun k => by
    rw [weakDeriv_sub hv hψ_h1, norm_sub_rev]; exact le_of_lt (hψ_d k)
  have hgφ_le : gradNorm φL ≤ gradNorm u + 2 * δ := by
    have htri := gradNorm_add_le hu (inH1_neg (inH1_sub hu hφ_h1))
    rw [show u + -(u - φL) = φL by abel, gradNorm_neg (inH1_sub hu hφ_h1)] at htri
    linarith
  have hL_diff : ‖(⟪coulombPot u, weakDeriv j v⟫_ℂ + ⟪weakDeriv j u, coulombPot v⟫_ℂ) -
      (⟪coulombPot φL, weakDeriv j ψL⟫_ℂ + ⟪weakDeriv j φL, coulombPot ψL⟫_ℂ)‖ ≤
      (6 * gradNorm v + 6 * gradNorm u + 16 * δ) * δ := by
    have ht1 : ⟪coulombPot u, weakDeriv j v⟫_ℂ - ⟪coulombPot φL, weakDeriv j ψL⟫_ℂ =
        ⟪coulombPot (u - φL), weakDeriv j v⟫_ℂ + ⟪coulombPot φL, weakDeriv j (v - ψL)⟫_ℂ := by
      rw [coulombPot_sub hu hφ_h1, weakDeriv_sub hv hψ_h1, inner_sub_left, inner_sub_right]; ring
    have ht2 : ⟪weakDeriv j u, coulombPot v⟫_ℂ - ⟪weakDeriv j φL, coulombPot ψL⟫_ℂ =
        ⟪weakDeriv j (u - φL), coulombPot v⟫_ℂ + ⟪weakDeriv j φL, coulombPot (v - ψL)⟫_ℂ := by
      rw [weakDeriv_sub hu hφ_h1, coulombPot_sub hv hψ_h1, inner_sub_left, inner_sub_right]; ring
    have h1 : ‖⟪coulombPot (u - φL), weakDeriv j v⟫_ℂ‖ ≤ 4 * δ * gradNorm v := by
      have hdv : ‖weakDeriv j v‖ ≤ gradNorm v := by
        have hsq : ‖weakDeriv j v‖ ^ 2 ≤ gradNorm v ^ 2 := by
          rw [gradNorm_sq]
          exact Finset.single_le_sum (f := fun k => ‖weakDeriv k v‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        nlinarith [norm_nonneg (weakDeriv j v), gradNorm_nonneg v]
      calc ‖⟪coulombPot (u - φL), weakDeriv j v⟫_ℂ‖
          ≤ ‖coulombPot (u - φL)‖ * ‖weakDeriv j v‖ := norm_inner_le_norm _ _
        _ ≤ (2 * (2 * δ)) * gradNorm v := mul_le_mul ((coulombPot_norm_le (inH1_sub hu hφ_h1)).trans (by linarith)) hdv (norm_nonneg _) (by positivity)
        _ = 4 * δ * gradNorm v := by ring
    have h2 : ‖⟪coulombPot φL, weakDeriv j (v - ψL)⟫_ℂ‖ ≤ 2 * (gradNorm u + 2 * δ) * δ := by
      have hdv : ‖weakDeriv j (v - ψL)‖ ≤ δ := by
        rw [weakDeriv_sub hv hψ_h1, norm_sub_rev]; exact le_of_lt (hψ_d j)
      calc ‖⟪coulombPot φL, weakDeriv j (v - ψL)⟫_ℂ‖
          ≤ ‖coulombPot φL‖ * ‖weakDeriv j (v - ψL)‖ := norm_inner_le_norm _ _
        _ ≤ (2 * (gradNorm u + 2 * δ)) * δ := mul_le_mul ((coulombPot_norm_le hφ_h1).trans (by linarith)) hdv (norm_nonneg _) (by linarith [gradNorm_nonneg u])
    have h3 : ‖⟪weakDeriv j (u - φL), coulombPot v⟫_ℂ‖ ≤ 2 * δ * gradNorm v := by
      have hdu : ‖weakDeriv j (u - φL)‖ ≤ δ := by
        rw [weakDeriv_sub hu hφ_h1, norm_sub_rev]; exact le_of_lt (hφ_d j)
      calc ‖⟪weakDeriv j (u - φL), coulombPot v⟫_ℂ‖
          ≤ ‖weakDeriv j (u - φL)‖ * ‖coulombPot v‖ := norm_inner_le_norm _ _
        _ ≤ δ * (2 * gradNorm v) := mul_le_mul hdu (coulombPot_norm_le hv) (norm_nonneg _) (le_of_lt hδ)
        _ = 2 * δ * gradNorm v := by ring
    have h4 : ‖⟪weakDeriv j φL, coulombPot (v - ψL)⟫_ℂ‖ ≤ 4 * (gradNorm u + 2 * δ) * δ := by
      have hdφ : ‖weakDeriv j φL‖ ≤ gradNorm φL := by
        have hsq : ‖weakDeriv j φL‖ ^ 2 ≤ gradNorm φL ^ 2 := by
          rw [gradNorm_sq]
          exact Finset.single_le_sum (f := fun k => ‖weakDeriv k φL‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        nlinarith [norm_nonneg (weakDeriv j φL), gradNorm_nonneg φL]
      calc ‖⟪weakDeriv j φL, coulombPot (v - ψL)⟫_ℂ‖
          ≤ ‖weakDeriv j φL‖ * ‖coulombPot (v - ψL)‖ := norm_inner_le_norm _ _
        _ ≤ (gradNorm u + 2 * δ) * (2 * (2 * δ)) := mul_le_mul (hdφ.trans hgφ_le)
            ((coulombPot_norm_le (inH1_sub hv hψ_h1)).trans (by linarith)) (norm_nonneg _) (by linarith [gradNorm_nonneg u])
        _ = 4 * (gradNorm u + 2 * δ) * δ := by ring
    have hsum_eq : (⟪coulombPot u, weakDeriv j v⟫_ℂ + ⟪weakDeriv j u, coulombPot v⟫_ℂ) -
        (⟪coulombPot φL, weakDeriv j ψL⟫_ℂ + ⟪weakDeriv j φL, coulombPot ψL⟫_ℂ) =
        (⟪coulombPot (u - φL), weakDeriv j v⟫_ℂ + ⟪coulombPot φL, weakDeriv j (v - ψL)⟫_ℂ) +
        (⟪weakDeriv j (u - φL), coulombPot v⟫_ℂ + ⟪weakDeriv j φL, coulombPot (v - ψL)⟫_ℂ) := by
      rw [← ht1, ← ht2]; ring
    rw [hsum_eq]
    calc ‖(⟪coulombPot (u - φL), weakDeriv j v⟫_ℂ + ⟪coulombPot φL, weakDeriv j (v - ψL)⟫_ℂ) +
          (⟪weakDeriv j (u - φL), coulombPot v⟫_ℂ + ⟪weakDeriv j φL, coulombPot (v - ψL)⟫_ℂ)‖
        ≤ ‖⟪coulombPot (u - φL), weakDeriv j v⟫_ℂ + ⟪coulombPot φL, weakDeriv j (v - ψL)⟫_ℂ‖ +
          ‖⟪weakDeriv j (u - φL), coulombPot v⟫_ℂ + ⟪weakDeriv j φL, coulombPot (v - ψL)⟫_ℂ‖ := norm_add_le _ _
      _ ≤ (‖⟪coulombPot (u - φL), weakDeriv j v⟫_ℂ‖ + ‖⟪coulombPot φL, weakDeriv j (v - ψL)⟫_ℂ‖) +
          (‖⟪weakDeriv j (u - φL), coulombPot v⟫_ℂ‖ + ‖⟪weakDeriv j φL, coulombPot (v - ψL)⟫_ℂ‖) :=
            add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ (6 * gradNorm v + 6 * gradNorm u + 16 * δ) * δ := by
            nlinarith [gradNorm_nonneg u, gradNorm_nonneg v]
  have hR_diff := coulombForce_sub_bound hu hφ_h1 hv hψ_h1 j
  have hR_le : ‖(∫ x : R3, conj ((u : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (v : R3 → ℂ) x)) -
      (∫ x : R3, conj ((φL : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (ψL : R3 → ℂ) x))‖ ≤
      (8 * gradNorm v + 8 * gradNorm u + 16 * δ) * δ := by
    have h1 : 4 * gradNorm (u - φL) * gradNorm v ≤ 8 * δ * gradNorm v := by
      have := mul_le_mul_of_nonneg_right hgu (gradNorm_nonneg v); linarith
    have h2 : 4 * gradNorm φL * gradNorm (v - ψL) ≤ 4 * (gradNorm u + 2 * δ) * (2 * δ) :=
      mul_le_mul (by linarith) hgv (gradNorm_nonneg _) (by linarith [gradNorm_nonneg u])
    linarith
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_leM : δ ≤ ε / M := min_le_right _ _
  rw [dist_eq_norm]
  have hsplit : (⟪coulombPot u, weakDeriv j v⟫_ℂ + ⟪weakDeriv j u, coulombPot v⟫_ℂ) -
      (∫ x : R3, conj ((u : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (v : R3 → ℂ) x)) =
      ((⟪coulombPot u, weakDeriv j v⟫_ℂ + ⟪weakDeriv j u, coulombPot v⟫_ℂ) -
        (⟪coulombPot φL, weakDeriv j ψL⟫_ℂ + ⟪weakDeriv j φL, coulombPot ψL⟫_ℂ)) -
      ((∫ x : R3, conj ((u : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (v : R3 → ℂ) x)) -
        (∫ x : R3, conj ((φL : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (ψL : R3 → ℂ) x))) := by
    rw [hcc φ ψ hφ hφ_cs hψ hψ_cs]; ring
  rw [hsplit]
  have htri : ‖((⟪coulombPot u, weakDeriv j v⟫_ℂ + ⟪weakDeriv j u, coulombPot v⟫_ℂ) -
        (⟪coulombPot φL, weakDeriv j ψL⟫_ℂ + ⟪weakDeriv j φL, coulombPot ψL⟫_ℂ)) -
      ((∫ x : R3, conj ((u : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (v : R3 → ℂ) x)) -
        (∫ x : R3, conj ((φL : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (ψL : R3 → ℂ) x)))‖ ≤
      (14 * gradNorm u + 14 * gradNorm v + 32 * δ) * δ := by
    have := norm_sub_le ((⟪coulombPot u, weakDeriv j v⟫_ℂ + ⟪weakDeriv j u, coulombPot v⟫_ℂ) -
        (⟪coulombPot φL, weakDeriv j ψL⟫_ℂ + ⟪weakDeriv j φL, coulombPot ψL⟫_ℂ))
      ((∫ x : R3, conj ((u : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (v : R3 → ℂ) x)) -
        (∫ x : R3, conj ((φL : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (ψL : R3 → ℂ) x)))
    linarith
  have hle_M : 14 * gradNorm u + 14 * gradNorm v + 32 * δ ≤ M := by
    dsimp [M]; nlinarith [gradNorm_nonneg u, gradNorm_nonneg v]
  have hprod : (14 * gradNorm u + 14 * gradNorm v + 32 * δ) * δ ≤ M * (ε / M) :=
    mul_le_mul hle_M hδ_leM (le_of_lt hδ) (le_of_lt hM)
  rw [mul_div_cancel₀ ε (ne_of_gt hM)] at hprod
  exact htri.trans hprod


/-! ### Module 4: `H¹` Hilbert Space, Resolvent `R_λ`, and Nirenberg Elliptic Regularity -/

/-! Pointwise complex conjugation on `L2R3` -/

private lemma conjL2_memLp (u : L2R3) :
    MemLp (fun x : R3 => conj ((u : R3 → ℂ) x)) 2 volume := by
  refine (Lp.memLp u).norm.mono'
    (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun x => ?_)
  simp

private noncomputable def conjL2 (u : L2R3) : L2R3 :=
  (conjL2_memLp u).toLp (fun x : R3 => conj ((u : R3 → ℂ) x))

private lemma conjL2_ae (u : L2R3) :
    (conjL2 u : R3 → ℂ) =ᵐ[volume] fun x : R3 => conj ((u : R3 → ℂ) x) :=
  MemLp.coeFn_toLp (conjL2_memLp u)

private lemma conjL2_conjL2 (u : L2R3) : conjL2 (conjL2 u) = u := by
  ext1
  filter_upwards [conjL2_ae (conjL2 u), conjL2_ae u] with x h1 h2
  rw [h1, h2, Complex.conj_conj]

private lemma conjL2_norm (u : L2R3) : ‖conjL2 u‖ = ‖u‖ := by
  have hsq : ‖conjL2 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_L2_eq_integral, norm_sq_L2_eq_integral]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [conjL2_ae u] with x hx
    rw [hx, Complex.norm_conj]
  nlinarith [norm_nonneg (conjL2 u), norm_nonneg u]

private lemma inner_conjL2_eq_integral (u v : L2R3) :
    ⟪conjL2 u, v⟫_ℂ = ∫ x : R3, (u : R3 → ℂ) x * (v : R3 → ℂ) x := by
  rw [L2.inner_def]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [conjL2_ae u] with x hx
  rw [hx, RCLike.inner_apply, Complex.conj_conj, mul_comm]

private lemma inner_conjL2_conjL2 (u v : L2R3) :
    ⟪conjL2 u, conjL2 v⟫_ℂ = conj ⟪u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) u v)
  change _ = Complex.conjCLE.toContinuousLinearMap (∫ x : R3, ⟪(u : R3 → ℂ) x, (v : R3 → ℂ) x⟫_ℂ)
  rw [← hcomm]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [conjL2_ae u, conjL2_ae v] with x hu hv
  rw [hu, hv, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul,
      Complex.conj_conj]

private lemma isWeakDeriv_conjL2 {j : Fin 3} {u v : L2R3} (h : IsWeakDeriv j u v) :
    IsWeakDeriv j (conjL2 u) (conjL2 v) := by
  intro φ hcd hcs
  let ψ : R3 → ℂ := fun x => conj (φ x)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := Complex.conjCLE.contDiff.comp hcd
  have hψ_cs : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact ?_
    intro x hx; apply subset_tsupport
    contrapose! hx; rw [Function.notMem_support] at hx ⊢; dsimp [ψ]; simp [hx]
  have hdψ : ∀ x : R3, fderiv ℝ ψ x (eVec j) = conj (fderiv ℝ φ x (eVec j)) := fun x => by
    have h1 := Complex.conjCLE.hasFDerivAt.comp x (hcd.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ (Complex.conjCLE ∘ φ) x (eVec j) = _
    rw [h1.fderiv]; rfl
  have hψ_mem := memLp_of_continuous_hasCompactSupport hψ_cd.continuous hψ_cs
  have hdψ_mem := memLp_of_continuous_hasCompactSupport
    ((hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hasCompactSupport_fderiv_eVec hψ_cs j)
  have hi1 : Integrable (fun x : R3 => (u : R3 → ℂ) x * fderiv ℝ ψ x (eVec j)) volume := by
    have := (L2.integrable_inner (𝕜 := ℂ) (conjL2 u) (hdψ_mem.toLp (fun x => fderiv ℝ ψ x (eVec j))))
    refine this.congr ?_
    filter_upwards [conjL2_ae u, MemLp.coeFn_toLp hdψ_mem] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, Complex.conj_conj, mul_comm]
  have hi2 : Integrable (fun x : R3 => (v : R3 → ℂ) x * ψ x) volume := by
    have := (L2.integrable_inner (𝕜 := ℂ) (conjL2 v) (hψ_mem.toLp ψ))
    refine this.congr ?_
    filter_upwards [conjL2_ae v, MemLp.coeFn_toLp hψ_mem] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, Complex.conj_conj, mul_comm]
  have hconj := congrArg (starRingEnd ℂ) (h ψ hψ_cd hψ_cs)
  rw [map_neg] at hconj
  have hc1 := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hi1
  have hc2 := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hi2
  change Complex.conjCLE.toContinuousLinearMap (∫ x : R3, (u : R3 → ℂ) x * fderiv ℝ ψ x (eVec j)) =
      -(Complex.conjCLE.toContinuousLinearMap (∫ x : R3, (v : R3 → ℂ) x * ψ x)) at hconj
  rw [← hc1, ← hc2] at hconj
  have hL : (∫ x : R3, (conjL2 u : R3 → ℂ) x * fderiv ℝ φ x (eVec j)) =
      ∫ x : R3, Complex.conjCLE.toContinuousLinearMap ((u : R3 → ℂ) x * fderiv ℝ ψ x (eVec j)) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [conjL2_ae u] with x hx
    rw [hx, hdψ, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, Complex.conj_conj]
  have hR : (∫ x : R3, (conjL2 v : R3 → ℂ) x * φ x) =
      ∫ x : R3, Complex.conjCLE.toContinuousLinearMap ((v : R3 → ℂ) x * ψ x) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [conjL2_ae v] with x hx
    rw [hx, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul]; dsimp [ψ]; rw [Complex.conj_conj]
  rw [hL, hR, hconj]

private lemma inH1_conjL2 {u : L2R3} (hu : InH1 u) : InH1 (conjL2 u) :=
  fun j => ⟨conjL2 (weakDeriv j u), isWeakDeriv_conjL2 (isWeakDeriv_weakDeriv hu)⟩

private lemma weakDeriv_conjL2 {u : L2R3} (hu : InH1 u) (j : Fin 3) :
    weakDeriv j (conjL2 u) = conjL2 (weakDeriv j u) :=
  weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_conjL2 (isWeakDeriv_weakDeriv hu))

/-! Sesquilinear Coulomb form `coulombInner` on `H¹(ℝ³)` -/

private noncomputable def coulombInner (lam : ℝ) (u v : L2R3) : ℂ :=
  (∑ j : Fin 3, ⟪weakDeriv j u, weakDeriv j v⟫_ℂ) + ⟪coulombPot u, v⟫_ℂ + (lam : ℂ) * ⟪u, v⟫_ℂ

private lemma inner_real_smul_left' (r : ℝ) (u v : L2R3) :
    ⟪r • u, v⟫_ℂ = (r : ℂ) * ⟪u, v⟫_ℂ := by
  rw [← algebraMap_smul ℂ r u, inner_smul_left]
  change conj (r : ℂ) * ⟪u, v⟫_ℂ = (r : ℂ) * ⟪u, v⟫_ℂ
  rw [Complex.conj_ofReal]

private lemma coulombInner_conj_symm (lam : ℝ) {u v : L2R3} (hu : InH1 u) (hv : InH1 v) :
    conj (coulombInner lam u v) = coulombInner lam v u := by
  dsimp [coulombInner]
  simp only [map_add, map_sum, map_mul, Complex.conj_ofReal, inner_conj_symm]
  rw [← inner_coulombPot_symm hv hu]

private lemma coulombInner_add_left (lam : ℝ) {u₁ u₂ v : L2R3}
    (hu₁ : InH1 u₁) (hu₂ : InH1 u₂) :
    coulombInner lam (u₁ + u₂) v = coulombInner lam u₁ v + coulombInner lam u₂ v := by
  dsimp [coulombInner]
  rw [coulombPot_add hu₁ hu₂]
  simp_rw [weakDeriv_add hu₁ hu₂, inner_add_left, Finset.sum_add_distrib]
  ring

private lemma coulombInner_smul_left (lam : ℝ) (c : ℂ) {u v : L2R3} (hu : InH1 u) :
    coulombInner lam (c • u) v = conj c * coulombInner lam u v := by
  dsimp [coulombInner]
  rw [coulombPot_smul c hu]
  simp_rw [weakDeriv_smul c hu, inner_smul_left, ← Finset.mul_sum]
  ring

private lemma coulombInner_add_right (lam : ℝ) {u v₁ v₂ : L2R3}
    (hv₁ : InH1 v₁) (hv₂ : InH1 v₂) :
    coulombInner lam u (v₁ + v₂) = coulombInner lam u v₁ + coulombInner lam u v₂ := by
  dsimp [coulombInner]
  simp_rw [weakDeriv_add hv₁ hv₂, inner_add_right, Finset.sum_add_distrib]
  ring

private lemma coulombInner_smul_right (lam : ℝ) (c : ℂ) {u v : L2R3} (hv : InH1 v) :
    coulombInner lam u (c • v) = c * coulombInner lam u v := by
  dsimp [coulombInner]
  simp_rw [weakDeriv_smul c hv, inner_smul_right, ← Finset.mul_sum]
  ring

private lemma coulombInner_sub_left (lam : ℝ) {u₁ u₂ v : L2R3}
    (hu₁ : InH1 u₁) (hu₂ : InH1 u₂) :
    coulombInner lam (u₁ - u₂) v = coulombInner lam u₁ v - coulombInner lam u₂ v := by
  have h := coulombInner_add_left lam hu₁ (inH1_neg hu₂) (v := v)
  have hneg : coulombInner lam (-u₂) v = -coulombInner lam u₂ v := by
    have := coulombInner_smul_left lam (-1 : ℂ) hu₂ (v := v)
    simpa using this
  rw [sub_eq_add_neg, h, hneg, sub_eq_add_neg]

private lemma coulombInner_self_re (lam : ℝ) (u : L2R3) :
    (coulombInner lam u u).re = gradNorm u ^ 2 + (⟪coulombPot u, u⟫_ℂ).re + lam * ‖u‖ ^ 2 := by
  dsimp [coulombInner]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [gradNorm_sq]
  have h1 : ∀ j : Fin 3, (⟪weakDeriv j u, weakDeriv j u⟫_ℂ).re = ‖weakDeriv j u‖ ^ 2 := fun j =>
    inner_self_eq_norm_sq (𝕜 := ℂ) (weakDeriv j u)
  have h2 : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  simp_rw [h1, h2]

private lemma coulombInner_lower (lam : ℝ) {u : L2R3} (hu : InH1 u) :
    gradNorm u ^ 2 + lam * ‖u‖ ^ 2 ≤ (coulombInner lam u u).re := by
  rw [coulombInner_self_re]
  linarith [(inner_coulombPot_nonneg hu).1]

private lemma coulombInner_upper (lam : ℝ) {u : L2R3} (hu : InH1 u) :
    (coulombInner lam u u).re ≤ 2 * gradNorm u ^ 2 + (lam + 1) * ‖u‖ ^ 2 := by
  rw [coulombInner_self_re]
  linarith [inner_coulombPot_re_le hu]

private lemma coulombInner_eq_inner_of_inH2 (lam : ℝ) {u v : L2R3} (hu : InH2 u) (hv : InH1 v) :
    coulombInner lam u v = ⟪coulombHam u + (lam : ℂ) • u, v⟫_ℂ := by
  unfold coulombInner coulombHam
  rw [inner_add_left, inner_add_left, inner_smul_left, Complex.conj_ofReal, inner_neg_laplacian_eq hu hv]

/-! Hilbert space `H1Space lam` equipped with inner product `coulombInner lam.1` -/

private abbrev PosReal := {r : ℝ // 0 < r}

private structure H1Space (lam : PosReal) where
  val : L2R3
  h1 : InH1 val

private lemma H1Space.ext {lam : PosReal} {u v : H1Space lam} (h : u.val = v.val) : u = v := by
  cases u; cases v; simp only [H1Space.mk.injEq]; exact h

section H1Hilbert

private noncomputable local instance instH1AddCommGroup (lam : PosReal) : AddCommGroup (H1Space lam) where
  add u v := ⟨u.val + v.val, inH1_add u.h1 v.h1⟩
  zero := ⟨0, inH1_zero⟩
  neg u := ⟨-u.val, inH1_neg u.h1⟩
  sub u v := ⟨u.val - v.val, inH1_sub u.h1 v.h1⟩
  add_assoc a b c := H1Space.ext (add_assoc a.val b.val c.val)
  zero_add a := H1Space.ext (zero_add a.val)
  add_zero a := H1Space.ext (add_zero a.val)
  nsmul n u := ⟨(n : ℂ) • u.val, inH1_smul (n : ℂ) u.h1⟩
  nsmul_zero u := H1Space.ext (by change ((0 : ℕ) : ℂ) • u.val = 0; simp)
  nsmul_succ n u := H1Space.ext (by
    change (((n + 1 : ℕ) : ℂ)) • u.val = (n : ℂ) • u.val + u.val
    push_cast; rw [add_smul, one_smul])
  zsmul n u := ⟨(n : ℂ) • u.val, inH1_smul (n : ℂ) u.h1⟩
  zsmul_zero' u := H1Space.ext (by change ((0 : ℤ) : ℂ) • u.val = 0; simp)
  zsmul_succ' n u := H1Space.ext (by
    change ((((n + 1 : ℕ) : ℤ) : ℂ)) • u.val = ((n : ℤ) : ℂ) • u.val + u.val
    push_cast; rw [add_smul, one_smul])
  zsmul_neg' n u := H1Space.ext (by
    change ((Int.negSucc n : ℤ) : ℂ) • u.val = -((((n + 1 : ℕ) : ℤ) : ℂ) • u.val)
    rw [Int.cast_negSucc, neg_smul]; push_cast; rfl)
  neg_add_cancel a := H1Space.ext (neg_add_cancel a.val)
  add_comm a b := H1Space.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := H1Space.ext (sub_eq_add_neg a.val b.val)

private noncomputable local instance instH1Module (lam : PosReal) : Module ℂ (H1Space lam) where
  smul c u := ⟨c • u.val, inH1_smul c u.h1⟩
  one_smul a := H1Space.ext (one_smul ℂ a.val)
  mul_smul c d a := H1Space.ext (mul_smul c d a.val)
  smul_zero c := H1Space.ext (smul_zero c)
  smul_add c a b := H1Space.ext (smul_add c a.val b.val)
  add_smul c d a := H1Space.ext (add_smul c d a.val)
  zero_smul a := H1Space.ext (zero_smul ℂ a.val)

private lemma h1_sub_val {lam : PosReal} (u v : H1Space lam) : (u - v).val = u.val - v.val := rfl

private noncomputable abbrev h1Core (lam : PosReal) : InnerProductSpace.Core ℂ (H1Space lam) where
  inner u v := coulombInner lam.1 u.val v.val
  conj_inner_symm u v := coulombInner_conj_symm lam.1 v.h1 u.h1
  re_inner_nonneg u := by
    change 0 ≤ (coulombInner lam.1 u.val u.val).re
    have hlow := coulombInner_lower lam.1 u.h1
    nlinarith [sq_nonneg (gradNorm u.val), sq_nonneg ‖u.val‖, lam.2]
  add_left u v w := coulombInner_add_left lam.1 u.h1 v.h1
  smul_left u v c := coulombInner_smul_left lam.1 c u.h1
  definite u hu := by
    have hre : (coulombInner lam.1 u.val u.val).re = 0 := by rw [hu]; simp
    have hlow := coulombInner_lower lam.1 u.h1
    rw [hre] at hlow
    have hnsq : ‖u.val‖ ^ 2 = 0 := by
      have : lam.1 * ‖u.val‖ ^ 2 ≤ 0 := by linarith [sq_nonneg (gradNorm u.val)]
      nlinarith [lam.2, sq_nonneg ‖u.val‖]
    have hn : ‖u.val‖ = 0 := by nlinarith [norm_nonneg u.val]
    exact H1Space.ext (norm_eq_zero.mp hn)

private noncomputable local instance instH1NormedAddCommGroup (lam : PosReal) :
    NormedAddCommGroup (H1Space lam) :=
  (h1Core lam).toNormedAddCommGroup

private noncomputable local instance instH1InnerProductSpace (lam : PosReal) :
    InnerProductSpace ℂ (H1Space lam) :=
  InnerProductSpace.ofCore (h1Core lam).toCore

private lemma h1_inner_eq {lam : PosReal} (u v : H1Space lam) :
    ⟪u, v⟫_ℂ = coulombInner lam.1 u.val v.val := rfl

private lemma h1_norm_sq_eq {lam : PosReal} (u : H1Space lam) :
    ‖u‖ ^ 2 = (coulombInner lam.1 u.val u.val).re := by
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm

private lemma h1_val_norm_le {lam : PosReal} (u : H1Space lam) :
    ‖u.val‖ ≤ (Real.sqrt lam.1)⁻¹ * ‖u‖ := by
  have hsq : lam.1 * ‖u.val‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [h1_norm_sq_eq]
    linarith [coulombInner_lower lam.1 u.h1, sq_nonneg (gradNorm u.val)]
  have hs : 0 < Real.sqrt lam.1 := Real.sqrt_pos.mpr lam.2
  have hmul : (Real.sqrt lam.1 * ‖u.val‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt lam.2)]; exact hsq
  have h1 : Real.sqrt lam.1 * ‖u.val‖ ≤ ‖u‖ := by
    nlinarith [norm_nonneg u.val, norm_nonneg u, hs]
  rw [inv_mul_eq_div, le_div_iff₀ hs]
  linarith

private lemma h1_gradNorm_le {lam : PosReal} (u : H1Space lam) :
    gradNorm u.val ≤ ‖u‖ := by
  have hsq : gradNorm u.val ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [h1_norm_sq_eq]
    linarith [coulombInner_lower lam.1 u.h1, mul_nonneg (le_of_lt lam.2) (sq_nonneg ‖u.val‖)]
  nlinarith [gradNorm_nonneg u.val, norm_nonneg u]

private lemma h1_weakDeriv_norm_le {lam : PosReal} (u : H1Space lam) (j : Fin 3) :
    ‖weakDeriv j u.val‖ ≤ ‖u‖ := by
  have hsq : ‖weakDeriv j u.val‖ ^ 2 ≤ gradNorm u.val ^ 2 := by
    rw [gradNorm_sq]
    exact Finset.single_le_sum (f := fun k => ‖weakDeriv k u.val‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h1 : ‖weakDeriv j u.val‖ ≤ gradNorm u.val := by
    nlinarith [norm_nonneg (weakDeriv j u.val), gradNorm_nonneg u.val]
  exact h1.trans (h1_gradNorm_le u)

private lemma isWeakDeriv_of_tendsto {j : Fin 3} {u v : ℕ → L2R3} {u₀ v₀ : L2R3}
    (hwd : ∀ n, IsWeakDeriv j (u n) (v n))
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    IsWeakDeriv j u₀ v₀ := by
  intro φ hcd hcs
  have hφ_mem := memLp_of_continuous_hasCompactSupport hcd.continuous hcs
  have hdφ_mem := memLp_of_continuous_hasCompactSupport
    ((hcd.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hasCompactSupport_fderiv_eVec hcs j)
  let φL : L2R3 := hφ_mem.toLp φ
  let dφL : L2R3 := hdφ_mem.toLp (fun x => fderiv ℝ φ x (eVec j))
  have hL_eq : ∀ w : L2R3, (∫ x : R3, (w : R3 → ℂ) x * fderiv ℝ φ x (eVec j)) = ⟪conjL2 dφL, w⟫_ℂ := by
    intro w
    rw [inner_conjL2_eq_integral]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hdφ_mem] with x hx
    rw [hx, mul_comm]
  have hR_eq : ∀ w : L2R3, (∫ x : R3, (w : R3 → ℂ) x * φ x) = ⟪conjL2 φL, w⟫_ℂ := by
    intro w
    rw [inner_conjL2_eq_integral]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hφ_mem] with x hx
    rw [hx, mul_comm]
  have ht1 : Tendsto (fun n => ⟪conjL2 dφL, u n⟫_ℂ) atTop (𝓝 ⟪conjL2 dφL, u₀⟫_ℂ) :=
    (continuous_const.inner continuous_id).tendsto u₀ |>.comp hu
  have ht2 : Tendsto (fun n => -⟪conjL2 φL, v n⟫_ℂ) atTop (𝓝 (-⟪conjL2 φL, v₀⟫_ℂ)) :=
    ((continuous_const.inner continuous_id).neg).tendsto v₀ |>.comp hv
  have heq_n : (fun n => ⟪conjL2 dφL, u n⟫_ℂ) = fun n => -⟪conjL2 φL, v n⟫_ℂ := by
    funext n; rw [← hL_eq, ← hR_eq]; exact hwd n φ hcd hcs
  rw [heq_n] at ht1
  rw [hL_eq, hR_eq]
  exact tendsto_nhds_unique ht1 ht2

private local instance instH1CompleteSpace (lam : PosReal) : CompleteSpace (H1Space lam) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu_val_cauchy : CauchySeq (fun n => (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    have hs : 0 < Real.sqrt lam.1 := Real.sqrt_pos.mpr lam.2
    obtain ⟨N, hN⟩ := hu (ε * Real.sqrt lam.1) (mul_pos hε hs)
    refine ⟨N, fun m hm n hn => ?_⟩
    simp_rw [dist_eq_norm] at hN ⊢
    have hle := h1_val_norm_le (u m - u n)
    have hlt := hN m hm n hn
    have : (Real.sqrt lam.1)⁻¹ * ‖u m - u n‖ < ε := by
      rw [inv_mul_eq_div, div_lt_iff₀ hs]; exact hlt
    exact lt_of_le_of_lt hle this
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hu_val_cauchy
  have hdj_cauchy : ∀ j : Fin 3, CauchySeq (fun n => weakDeriv j (u n).val) := by
    intro j
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    simp_rw [dist_eq_norm] at hN ⊢
    have hsub : weakDeriv j (u m).val - weakDeriv j (u n).val = weakDeriv j (u m - u n).val :=
      (weakDeriv_sub (u m).h1 (u n).h1 j).symm
    rw [hsub]
    exact lt_of_le_of_lt (h1_weakDeriv_norm_le (u m - u n) j) (hN m hm n hn)
  have hdj_lim : ∀ j : Fin 3, ∃ g : L2R3, Tendsto (fun n => weakDeriv j (u n).val) atTop (𝓝 g) :=
    fun j => cauchySeq_tendsto_of_complete (hdj_cauchy j)
  choose g hg using hdj_lim
  have hu₀_h1 : InH1 u₀ := fun j =>
    ⟨g j, isWeakDeriv_of_tendsto (fun n => isWeakDeriv_weakDeriv (u n).h1) hu₀ (hg j)⟩
  have hwd_u₀ : ∀ j : Fin 3, weakDeriv j u₀ = g j := fun j =>
    weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_of_tendsto (fun n => isWeakDeriv_weakDeriv (u n).h1) hu₀ (hg j))
  let uLim : H1Space lam := ⟨u₀, hu₀_h1⟩
  refine ⟨uLim, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hconv_sq : Tendsto (fun n => 2 * (∑ j : Fin 3, ‖weakDeriv j (u n).val - g j‖ ^ 2) +
      (lam.1 + 1) * ‖(u n).val - u₀‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ j : Fin 3, ‖weakDeriv j (u n).val - g j‖ ^ 2) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ =>
        ((hg j).sub (tendsto_const_nhds (x := g j))).norm.pow 2
      simpa using this
    have h2 : Tendsto (fun n => ‖(u n).val - u₀‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((hu₀.sub (tendsto_const_nhds (x := u₀))).norm.pow 2)
    simpa using (tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)
  rw [Metric.tendsto_atTop] at hconv_sq
  obtain ⟨N, hN⟩ := hconv_sq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖u n - uLim‖ ^ 2 ≤ 2 * (∑ j : Fin 3, ‖weakDeriv j (u n).val - g j‖ ^ 2) +
      (lam.1 + 1) * ‖(u n).val - u₀‖ ^ 2 := by
    rw [h1_norm_sq_eq]
    have hup := coulombInner_upper lam.1 (u n - uLim).h1
    rw [gradNorm_sq] at hup
    have hwd_eq : ∀ j : Fin 3, weakDeriv j (u n - uLim).val = weakDeriv j (u n).val - g j := fun j => by
      change weakDeriv j ((u n).val - u₀) = _
      rw [weakDeriv_sub (u n).h1 hu₀_h1, hwd_u₀]
    simp_rw [hwd_eq] at hup
    exact hup
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    have hnn1 : 0 ≤ ∑ j : Fin 3, ‖weakDeriv j (u n).val - g j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [lam.2, sq_nonneg ‖(u n).val - u₀‖])] at hlt
  have : ‖u n - uLim‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt hsq hlt
  nlinarith [norm_nonneg (u n - uLim)]

/-! Resolvent `resolventOp lam = (H + λ)⁻¹` via Riesz representation on `H1Space lam` -/

private noncomputable def resFunctional (lam : PosReal) (f : L2R3) : StrongDual ℂ (H1Space lam) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟪f, v.val⟫_ℂ
      map_add' := fun v₁ v₂ => inner_add_right _ _ _
      map_smul' := fun c v => inner_smul_right f v.val c }
    (‖f‖ * (Real.sqrt lam.1)⁻¹)
    (fun v => by
      calc ‖⟪f, v.val⟫_ℂ‖ ≤ ‖f‖ * ‖v.val‖ := norm_inner_le_norm f v.val
        _ ≤ ‖f‖ * ((Real.sqrt lam.1)⁻¹ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (h1_val_norm_le v) (norm_nonneg f)
        _ = ‖f‖ * (Real.sqrt lam.1)⁻¹ * ‖v‖ := by ring)

private noncomputable def resH1 (lam : PosReal) (f : L2R3) : H1Space lam :=
  (InnerProductSpace.toDual ℂ (H1Space lam)).symm (resFunctional lam f)

private lemma resH1_inner (lam : PosReal) (f : L2R3) (v : H1Space lam) :
    coulombInner lam.1 (resH1 lam f).val v.val = ⟪f, v.val⟫_ℂ :=
  InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := H1Space lam) (y := resFunctional lam f) (x := v)

private lemma resH1_add (lam : PosReal) (f₁ f₂ : L2R3) :
    resH1 lam (f₁ + f₂) = resH1 lam f₁ + resH1 lam f₂ := by
  apply ext_inner_right ℂ
  intro v
  rw [inner_add_left, h1_inner_eq, h1_inner_eq, h1_inner_eq, resH1_inner, resH1_inner, resH1_inner,
      inner_add_left]

private lemma resH1_smul (lam : PosReal) (c : ℂ) (f : L2R3) :
    resH1 lam (c • f) = c • resH1 lam f := by
  apply ext_inner_right ℂ
  intro v
  rw [inner_smul_left, h1_inner_eq, h1_inner_eq, resH1_inner, resH1_inner, inner_smul_left]

private lemma resH1_val_norm_le (lam : PosReal) (f : L2R3) :
    ‖(resH1 lam f).val‖ ≤ lam.1⁻¹ * ‖f‖ := by
  have h1 : lam.1 * ‖(resH1 lam f).val‖ ^ 2 ≤ (coulombInner lam.1 (resH1 lam f).val (resH1 lam f).val).re := by
    linarith [coulombInner_lower lam.1 (resH1 lam f).h1, sq_nonneg (gradNorm (resH1 lam f).val)]
  rw [resH1_inner] at h1
  have h2 : (⟪f, (resH1 lam f).val⟫_ℂ).re ≤ ‖f‖ * ‖(resH1 lam f).val‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h3 : lam.1 * ‖(resH1 lam f).val‖ ^ 2 ≤ ‖f‖ * ‖(resH1 lam f).val‖ := h1.trans h2
  by_cases h0 : ‖(resH1 lam f).val‖ = 0
  · rw [h0]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt lam.2)) (norm_nonneg f)
  · have hpos : 0 < ‖(resH1 lam f).val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h4 : lam.1 * ‖(resH1 lam f).val‖ ≤ ‖f‖ := by nlinarith
    rw [inv_mul_eq_div, le_div_iff₀ lam.2]; linarith

private noncomputable def resolventOp (lam : PosReal) : L2R3 →L[ℂ] L2R3 :=
  LinearMap.mkContinuous
    { toFun := fun f => (resH1 lam f).val
      map_add' := fun f₁ f₂ => by rw [resH1_add]; rfl
      map_smul' := fun c f => by rw [resH1_smul]; rfl }
    lam.1⁻¹
    (fun f => resH1_val_norm_le lam f)

private lemma resolventOp_inH1 (lam : PosReal) (f : L2R3) : InH1 (resolventOp lam f) :=
  (resH1 lam f).h1

private lemma resolventOp_form (lam : PosReal) (f : L2R3) {v : L2R3} (hv : InH1 v) :
    coulombInner lam.1 (resolventOp lam f) v = ⟪f, v⟫_ℂ :=
  resH1_inner lam f ⟨v, hv⟩

private lemma resolventOp_norm_le (lam : PosReal) (f : L2R3) :
    ‖resolventOp lam f‖ ≤ lam.1⁻¹ * ‖f‖ :=
  resH1_val_norm_le lam f

private lemma resolventOp_symm (lam : PosReal) (f g : L2R3) :
    ⟪resolventOp lam f, g⟫_ℂ = ⟪f, resolventOp lam g⟫_ℂ := by
  rw [← resolventOp_form lam f (resolventOp_inH1 lam g),
      ← coulombInner_conj_symm lam.1 (resolventOp_inH1 lam g) (resolventOp_inH1 lam f),
      resolventOp_form lam g (resolventOp_inH1 lam f), inner_conj_symm]

private lemma resolventOp_eq_of_form (lam : PosReal) {u f : L2R3} (hu : InH1 u)
    (h : ∀ v : L2R3, InH1 v → coulombInner lam.1 u v = ⟪f, v⟫_ℂ) :
    u = resolventOp lam f := by
  have h0 : coulombInner lam.1 (u - resolventOp lam f) (u - resolventOp lam f) = 0 := by
    rw [coulombInner_sub_left lam.1 hu (resolventOp_inH1 lam f),
        h _ (inH1_sub hu (resolventOp_inH1 lam f)),
        resolventOp_form lam f (inH1_sub hu (resolventOp_inH1 lam f)), sub_self]
  have hre : (coulombInner lam.1 (u - resolventOp lam f) (u - resolventOp lam f)).re = 0 := by
    rw [h0]; simp
  have hlow := coulombInner_lower lam.1 (inH1_sub hu (resolventOp_inH1 lam f))
  rw [hre] at hlow
  have hnsq : ‖u - resolventOp lam f‖ ^ 2 = 0 := by
    nlinarith [lam.2, sq_nonneg (gradNorm (u - resolventOp lam f)), sq_nonneg ‖u - resolventOp lam f‖]
  have hn : ‖u - resolventOp lam f‖ = 0 := by nlinarith [norm_nonneg (u - resolventOp lam f)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

private lemma resolventOp_identity (lam μ : PosReal) (f : L2R3) :
    resolventOp lam f - resolventOp μ f =
      ((μ.1 - lam.1 : ℝ) : ℂ) • resolventOp lam (resolventOp μ f) := by
  have h1 : InH1 (resolventOp lam f - resolventOp μ f) :=
    inH1_sub (resolventOp_inH1 lam f) (resolventOp_inH1 μ f)
  have h2 : resolventOp lam f - resolventOp μ f =
      resolventOp lam (((μ.1 - lam.1 : ℝ) : ℂ) • resolventOp μ f) := by
    apply resolventOp_eq_of_form lam h1
    intro v hv
    rw [coulombInner_sub_left lam.1 (resolventOp_inH1 lam f) (resolventOp_inH1 μ f),
        resolventOp_form lam f hv]
    have hdiff : coulombInner lam.1 (resolventOp μ f) v =
        coulombInner μ.1 (resolventOp μ f) v + ((lam.1 - μ.1 : ℝ) : ℂ) * ⟪resolventOp μ f, v⟫_ℂ := by
      dsimp [coulombInner]; push_cast; ring
    rw [hdiff, resolventOp_form μ f hv, inner_smul_left, Complex.conj_ofReal]
    push_cast; ring
  rw [h2, map_smul]

private lemma resolventOp_comm (lam μ : PosReal) (f : L2R3) :
    resolventOp lam (resolventOp μ f) = resolventOp μ (resolventOp lam f) := by
  by_cases hlm : lam.1 = μ.1
  · have heq : lam = μ := Subtype.ext hlm
    subst heq; rfl
  · have h1 := resolventOp_identity lam μ f
    have h2 := resolventOp_identity μ lam f
    have hne : ((μ.1 - lam.1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hlm))
    have hmul : ((μ.1 - lam.1 : ℝ) : ℂ) • resolventOp lam (resolventOp μ f) =
        ((μ.1 - lam.1 : ℝ) : ℂ) • resolventOp μ (resolventOp lam f) := by
      rw [← h1]
      have hneg := congrArg Neg.neg h2
      simp only [neg_sub] at hneg
      rw [hneg, ← neg_smul]
      congr 1; push_cast; ring
    exact smul_right_injective L2R3 hne hmul

/-! Difference quotients and Nirenberg elliptic regularity: `resolventOp lam f ∈ H²(ℝ³)` -/

private noncomputable def diffQuot (k : Fin 3) (h : ℝ) : L2R3 →L[ℂ] L2R3 :=
  ((h : ℂ)⁻¹) • ((translateL2 (h • eVec k)).toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℂ L2R3)

private lemma diffQuot_apply (k : Fin 3) (h : ℝ) (u : L2R3) :
    diffQuot k h u = ((h : ℂ)⁻¹) • (translateL2 (h • eVec k) u - u) := rfl

private lemma inner_diffQuot_adj (k : Fin 3) {h : ℝ} (hh : h ≠ 0) (u v : L2R3) :
    ⟪diffQuot k h u, v⟫_ℂ = -⟪u, diffQuot k (-h) v⟫_ℂ := by
  simp only [diffQuot_apply, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    map_inv₀, Complex.conj_ofReal]
  have htr : ⟪translateL2 (h • eVec k) u, v⟫_ℂ = ⟪u, translateL2 ((-h) • eVec k) v⟫_ℂ := by
    have := inner_translateL2 (h • eVec k) u v
    simpa [neg_smul] using this
  rw [htr]
  have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  push_cast
  field_simp [hne]

private lemma diffQuot_inH1 (k : Fin 3) (h : ℝ) {u : L2R3} (hu : InH1 u) :
    InH1 (diffQuot k h u) :=
  inH1_smul _ (inH1_sub (inH1_translateL2 _ hu) hu)

private lemma weakDeriv_diffQuot (k : Fin 3) (h : ℝ) {u : L2R3} (hu : InH1 u) (j : Fin 3) :
    weakDeriv j (diffQuot k h u) = diffQuot k h (weakDeriv j u) := by
  rw [diffQuot_apply, weakDeriv_smul _ (inH1_sub (inH1_translateL2 _ hu) hu),
      weakDeriv_sub (inH1_translateL2 _ hu) hu, weakDeriv_translateL2 _ hu, diffQuot_apply]

private lemma diffQuot_ccinfty_formula {φ : R3 → ℂ} (hcd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (k : Fin 3) {h : ℝ} (hh : h ≠ 0) (x : R3) :
    ((h : ℂ)⁻¹) * (φ (x + h • eVec k) - φ x) =
      ∫ t in (0 : ℝ)..1, fderiv ℝ φ (x + (t * h) • eVec k) (eVec k) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => φ (x + (s * h) • eVec k))
        ((h : ℂ) * fderiv ℝ φ (x + (t * h) • eVec k) (eVec k)) t := by
    intro t _
    have hp : HasDerivAt (fun s : ℝ => x + (s * h) • eVec k) (h • eVec k) t := by
      have h1 : HasDerivAt (fun s : ℝ => s * h) h t := by
        simpa using (hasDerivAt_id t).mul_const h
      exact (h1.smul_const (eVec k)).const_add x
    have hfd : HasFDerivAt φ (fderiv ℝ φ (x + (t * h) • eVec k)) (x + (t * h) • eVec k) :=
      (hcd.differentiable (by simp) _).hasFDerivAt
    have hc := hfd.comp_hasDerivAt t hp
    exact hc.congr_deriv (by rw [map_smul, Complex.real_smul])
  have hcont : Continuous (fun t : ℝ => (h : ℂ) * fderiv ℝ φ (x + (t * h) • eVec k) (eVec k)) := by
    refine continuous_const.mul ?_
    have hp : Continuous (fun t : ℝ => x + (t * h) • eVec k) :=
      continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    exact (((hcd.continuous_fderiv (by simp)).comp hp).clm_apply continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  simp only [one_mul, zero_mul, zero_smul, add_zero] at hftc
  have hmul := congrArg (fun z : ℂ => ((h : ℂ)⁻¹) * z) hftc.symm
  rw [← intervalIntegral.integral_const_mul] at hmul
  have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  refine hmul.trans ?_
  congr 1; funext t; field_simp [hne]

private lemma intervalIntegral_sq_le {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in (0 : ℝ)..1, g t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (g t) ^ 2 := by
  let m : ℝ := ∫ t in (0 : ℝ)..1, g t
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (g t - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have hexp : (fun t : ℝ => (g t - m) ^ 2) = fun t => (g t) ^ 2 - 2 * m * g t + m ^ 2 := by
    funext t; ring
  have hcont1 : Continuous (fun t : ℝ => (g t) ^ 2 - 2 * m * g t) := (hg.pow 2).sub (continuous_const.mul hg)
  have hcont2 : Continuous (fun t : ℝ => (g t) ^ 2) := hg.pow 2
  have hcont3 : Continuous (fun t : ℝ => 2 * m * g t) := continuous_const.mul hg
  rw [hexp,
      intervalIntegral.integral_add (hcont1.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_sub (hcont2.intervalIntegrable 0 1) (hcont3.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnn
  simp only [sub_zero, one_smul] at hnn
  dsimp only [m] at hnn
  nlinarith

private lemma diffQuot_norm_le_ccinfty {φ : R3 → ℂ} (hcd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcs : HasCompactSupport φ) (k : Fin 3) {h : ℝ} (hh : h ≠ 0) :
    let φL := (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ
    ‖diffQuot k h φL‖ ≤ ‖weakDeriv k φL‖ := by
  intro φL
  let dφ : R3 → ℂ := fun x => fderiv ℝ φ x (eVec k)
  have hdφ_cont : Continuous dφ := (hcd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_cs : HasCompactSupport dφ := hasCompactSupport_fderiv_eVec hcs k
  have hwd_eq : weakDeriv k φL = (memLp_of_continuous_hasCompactSupport hdφ_cont hdφ_cs).toLp dφ :=
    weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_of_ccinfty hcd hcs k)
  have hsq : ‖diffQuot k h φL‖ ^ 2 ≤ ‖weakDeriv k φL‖ ^ 2 := by
    rw [norm_sq_L2_eq_integral, hwd_eq, norm_sq_L2_eq_integral]
    have hae_L : (fun x : R3 => ‖(diffQuot k h φL : R3 → ℂ) x‖ ^ 2) =ᵐ[volume]
        fun x : R3 => ‖((h : ℂ)⁻¹) * (φ (x + h • eVec k) - φ x)‖ ^ 2 := by
      have hφ_ae := MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hcd.continuous hcs)
      filter_upwards [Lp.coeFn_smul ((h : ℂ)⁻¹) (translateL2 (h • eVec k) φL - φL),
        Lp.coeFn_sub (translateL2 (h • eVec k) φL) φL,
        translateL2_ae (h • eVec k) φL, hφ_ae,
        (MeasureTheory.measurePreserving_add_right volume (h • eVec k)).quasiMeasurePreserving.ae hφ_ae]
        with x h1 h2 h3 h4 h5
      rw [diffQuot_apply]
      rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h5, h4, smul_eq_mul]
    have hae_R : (fun x : R3 => ‖((memLp_of_continuous_hasCompactSupport hdφ_cont hdφ_cs).toLp dφ : R3 → ℂ) x‖ ^ 2) =ᵐ[volume]
        fun x : R3 => ‖dφ x‖ ^ 2 := by
      filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hdφ_cont hdφ_cs)] with x hx
      rw [hx]
    rw [MeasureTheory.integral_congr_ae hae_L, MeasureTheory.integral_congr_ae hae_R]
    let F : R3 × ℝ → ℝ := fun p => ‖dφ (p.1 + (p.2 * h) • eVec k)‖ ^ 2
    have hF_cont : Continuous F := by
      have hp : Continuous (fun p : R3 × ℝ => p.1 + (p.2 * h) • eVec k) :=
        continuous_fst.add ((continuous_snd.mul continuous_const).smul continuous_const)
      exact ((hdφ_cont.comp hp).norm).pow 2
    have hF_int : Integrable F (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      obtain ⟨R, hR⟩ := hdφ_cs.isCompact.isBounded.subset_closedBall (0 : R3)
      obtain ⟨M, hM⟩ := hdφ_cs.isCompact.exists_bound_of_continuousOn (hdφ_cont.norm.pow 2).continuousOn
      let M₀ : ℝ := max M 0
      have hbd : ∀ x : R3, ‖dφ x‖ ^ 2 ≤ M₀ := fun x => by
        by_cases hx : x ∈ tsupport dφ
        · have hm := hM x hx
          change ‖‖dφ x‖ ^ 2‖ ≤ M at hm
          rw [Real.norm_of_nonneg (sq_nonneg _)] at hm
          exact hm.trans (le_max_left M 0)
        · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, zero_pow (by norm_num)]; exact le_max_right M 0
      let B : Set (R3 × ℝ) := Metric.closedBall (0 : R3) (max R 0 + |h|) ×ˢ Set.Ioc (0 : ℝ) 1
      have hB_meas : MeasurableSet B := measurableSet_closedBall.prod measurableSet_Ioc
      have hB_fin : (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) B < ∞ := by
        rw [Measure.prod_prod, Measure.restrict_apply_self]
        have hball : volume (Metric.closedBall (0 : R3) (max R 0 + |h|)) < ∞ :=
          (measure_mono (Metric.closedBall_subset_ball (by linarith : max R 0 + |h| < max R 0 + |h| + 1))).trans_lt
            MeasureTheory.measure_ball_lt_top
        exact ENNReal.mul_lt_top hball (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      have hint_ind : Integrable (B.indicator (fun _ : R3 × ℝ => M₀))
          (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
        (integrable_indicator_iff hB_meas).mpr
          (integrableOn_const (C := M₀) hB_fin.ne)
      refine hint_ind.mono' hF_cont.aestronglyMeasurable ?_
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure R3))
        (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))).ae (ae_restrict_mem measurableSet_Ioc)] with p hp
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hmem : p ∈ B
      · rw [Set.indicator_of_mem hmem]; exact hbd _
      · rw [Set.indicator_of_notMem hmem]
        have hx_out : p.1 + (p.2 * h) • eVec k ∉ tsupport dφ := by
          intro hin
          apply hmem
          refine ⟨?_, hp⟩
          have hb := hR hin
          rw [Metric.mem_closedBall, dist_zero_right] at hb ⊢
          have hp_abs : |p.2| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
          have hsh : ‖(p.2 * h) • eVec k‖ ≤ |h| := by
            rw [norm_smul, norm_eVec, mul_one, Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg h) hp_abs
          have htri := norm_sub_le (p.1 + (p.2 * h) • eVec k) ((p.2 * h) • eVec k)
          simp only [add_sub_cancel_right] at htri
          linarith [le_max_left R 0]
        change ‖dφ (p.1 + (p.2 * h) • eVec k)‖ ^ 2 ≤ 0
        rw [image_eq_zero_of_notMem_tsupport hx_out, norm_zero, zero_pow (by norm_num)]
    have hpt : ∀ x : R3, ‖((h : ℂ)⁻¹) * (φ (x + h • eVec k) - φ x)‖ ^ 2 ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, F (x, t) := by
      intro x
      rw [diffQuot_ccinfty_formula hcd k hh x, ← intervalIntegral.integral_of_le zero_le_one]
      have h1 : ‖∫ t in (0 : ℝ)..1, dφ (x + (t * h) • eVec k)‖ ≤
          ∫ t in (0 : ℝ)..1, ‖dφ (x + (t * h) • eVec k)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      have h2 : (∫ t in (0 : ℝ)..1, ‖dφ (x + (t * h) • eVec k)‖) ^ 2 ≤
          ∫ t in (0 : ℝ)..1, ‖dφ (x + (t * h) • eVec k)‖ ^ 2 := by
        apply intervalIntegral_sq_le
        exact (hdφ_cont.comp (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))).norm
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have hL_int : Integrable (fun x : R3 => ‖((h : ℂ)⁻¹) * (φ (x + h • eVec k) - φ x)‖ ^ 2) volume := by
      have hmem := (Lp.memLp (diffQuot k h φL)).integrable_norm_rpow (by norm_num) (by norm_num)
      refine (hmem.congr (ae_of_all _ fun _ => by simp)).congr hae_L
    have hR_int : Integrable (fun x : R3 => ∫ t in Set.Ioc (0 : ℝ) 1, F (x, t)) volume :=
      hF_int.integral_prod_left
    calc (∫ x : R3, ‖((h : ℂ)⁻¹) * (φ (x + h • eVec k) - φ x)‖ ^ 2)
        ≤ ∫ x : R3, ∫ t in Set.Ioc (0 : ℝ) 1, F (x, t) :=
          MeasureTheory.integral_mono hL_int hR_int hpt
      _ = ∫ t in Set.Ioc (0 : ℝ) 1, ∫ x : R3, F (x, t) :=
          MeasureTheory.integral_integral_swap hF_int
      _ = ∫ _t in Set.Ioc (0 : ℝ) 1, ∫ x : R3, ‖dφ x‖ ^ 2 := by
          congr 1; funext t
          exact MeasureTheory.integral_add_right_eq_self (fun x => ‖dφ x‖ ^ 2) ((t * h) • eVec k)
      _ = ∫ x : R3, ‖dφ x‖ ^ 2 := by
          rw [MeasureTheory.setIntegral_const, Measure.real, Real.volume_Ioc]
          norm_num
  nlinarith [norm_nonneg (diffQuot k h φL), norm_nonneg (weakDeriv k φL)]

private lemma diffQuot_norm_le_inH1 (k : Fin 3) {h : ℝ} (hh : h ≠ 0) {u : L2R3} (hu : InH1 u) :
    ‖diffQuot k h u‖ ≤ ‖weakDeriv k u‖ := by
  by_contra hlt
  push Not at hlt
  set gap := ‖diffQuot k h u‖ - ‖weakDeriv k u‖ with hgap_def
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hden : 0 < ‖diffQuot k h‖ + 2 := by linarith [norm_nonneg (diffQuot k h)]
  set δ := gap / (‖diffQuot k h‖ + 2) with hδ_def
  have hδ : 0 < δ := div_pos hgap hden
  obtain ⟨φ, hcd, hcs, hφ_u, hφ_d⟩ := exists_ccinfty_approx_H1 hu hδ
  let φL := (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ
  have hbound := diffQuot_norm_le_ccinfty hcd hcs k hh
  have h1 : ‖diffQuot k h u‖ ≤ ‖diffQuot k h φL‖ + ‖diffQuot k h‖ * ‖φL - u‖ := by
    have hsp : diffQuot k h u = diffQuot k h φL - diffQuot k h (φL - u) := by
      rw [map_sub]; abel
    rw [hsp]
    linarith [norm_sub_le (diffQuot k h φL) (diffQuot k h (φL - u)), (diffQuot k h).le_opNorm (φL - u)]
  have h2 : ‖weakDeriv k φL‖ ≤ ‖weakDeriv k u‖ + ‖weakDeriv k φL - weakDeriv k u‖ := by
    calc ‖weakDeriv k φL‖ = ‖weakDeriv k u + (weakDeriv k φL - weakDeriv k u)‖ := by abel_nf
      _ ≤ ‖weakDeriv k u‖ + ‖weakDeriv k φL - weakDeriv k u‖ := norm_add_le _ _
  have h3 : ‖diffQuot k h‖ * ‖φL - u‖ ≤ ‖diffQuot k h‖ * δ :=
    mul_le_mul_of_nonneg_left (le_of_lt hφ_u) (norm_nonneg _)
  have h4 : ‖weakDeriv k φL - weakDeriv k u‖ < δ := hφ_d k
  have hmul : (‖diffQuot k h‖ + 2) * δ = gap := mul_div_cancel₀ gap (ne_of_gt hden)
  linarith

private lemma diffQuot_tendsto_weakDeriv_ccinfty {φ : R3 → ℂ} (hcd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcs : HasCompactSupport φ) (k : Fin 3) :
    let φL := (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ
    Tendsto (fun h : ℝ => diffQuot k h φL) (𝓝[≠] (0 : ℝ)) (𝓝 (weakDeriv k φL)) := by
  intro φL
  let dφ : R3 → ℂ := fun x => fderiv ℝ φ x (eVec k)
  have hdφ_cont : Continuous dφ := (hcd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_cs : HasCompactSupport dφ := hasCompactSupport_fderiv_eVec hcs k
  have hwd_eq : weakDeriv k φL = (memLp_of_continuous_hasCompactSupport hdφ_cont hdφ_cs).toLp dφ :=
    weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_of_ccinfty hcd hcs k)
  obtain ⟨R, hR⟩ := hdφ_cs.isCompact.isBounded.subset_closedBall (0 : R3)
  let B : Set R3 := Metric.closedBall (0 : R3) (max R 0 + 1)
  have hB_fin : volume B < ∞ := by
    have : B ⊆ Metric.ball (0 : R3) (max R 0 + 2) := Metric.closedBall_subset_ball (by linarith)
    exact (measure_mono this).trans_lt MeasureTheory.measure_ball_lt_top
  let V : ℝ := (volume B).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have huc : UniformContinuous dφ := hdφ_cs.uniformContinuous_of_continuous hdφ_cont
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε'_pos : 0 < ε / Real.sqrt (V + 1) := div_pos hε (Real.sqrt_pos.mpr (by linarith))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp huc (ε / Real.sqrt (V + 1)) hε'_pos
  refine ⟨min δ₀ 1, lt_min hδ₀_pos one_pos, fun h hh_ne hh_dist => ?_⟩
  rw [Real.dist_eq, sub_zero] at hh_dist
  have hh_lt_δ₀ : |h| < δ₀ := lt_of_lt_of_le hh_dist (min_le_left _ _)
  have hh_lt_1 : |h| < 1 := lt_of_lt_of_le hh_dist (min_le_right _ _)
  rw [dist_eq_norm]
  have hsq : ‖diffQuot k h φL - weakDeriv k φL‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_L2_eq_integral]
    have hae : (fun x : R3 => ‖((diffQuot k h φL - weakDeriv k φL : L2R3) : R3 → ℂ) x‖ ^ 2) =ᵐ[volume]
        fun x : R3 => ‖((h : ℂ)⁻¹) * (φ (x + h • eVec k) - φ x) - dφ x‖ ^ 2 := by
      have hφ_ae := MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hcd.continuous hcs)
      have hd_ae := MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hdφ_cont hdφ_cs)
      filter_upwards [Lp.coeFn_sub (diffQuot k h φL) (weakDeriv k φL),
        Lp.coeFn_smul ((h : ℂ)⁻¹) (translateL2 (h • eVec k) φL - φL),
        Lp.coeFn_sub (translateL2 (h • eVec k) φL) φL,
        translateL2_ae (h • eVec k) φL, hφ_ae,
        (MeasureTheory.measurePreserving_add_right volume (h • eVec k)).quasiMeasurePreserving.ae hφ_ae,
        hd_ae] with x h0 h1 h2 h3 h4 h5 h6
      rw [h0, Pi.sub_apply, hwd_eq, h6]
      change ‖(diffQuot k h φL : R3 → ℂ) x - dφ x‖ ^ 2 = _
      rw [diffQuot_apply, h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h5, h4, smul_eq_mul]
    rw [MeasureTheory.integral_congr_ae hae]
    have hpt : ∀ x : R3, ‖((h : ℂ)⁻¹) * (φ (x + h • eVec k) - φ x) - dφ x‖ ^ 2 ≤
        B.indicator (fun _ => (ε / Real.sqrt (V + 1)) ^ 2) x := by
      intro x
      rw [diffQuot_ccinfty_formula hcd k hh_ne x]
      have hsub_int : (∫ t in (0 : ℝ)..1, dφ (x + (t * h) • eVec k)) - dφ x =
          ∫ t in (0 : ℝ)..1, (dφ (x + (t * h) • eVec k) - dφ x) := by
        have hcont_t : Continuous (fun t : ℝ => dφ (x + (t * h) • eVec k)) :=
          hdφ_cont.comp (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
        have h1 : dφ x = ∫ _t in (0 : ℝ)..1, dφ x := by simp
        conv_lhs => rw [h1]
        rw [← intervalIntegral.integral_sub (hcont_t.intervalIntegrable 0 1)
          (continuous_const.intervalIntegrable 0 1)]
      rw [hsub_int]
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB]
        have hnorm_le : ‖∫ t in (0 : ℝ)..1, (dφ (x + (t * h) • eVec k) - dφ x)‖ ≤
            ε / Real.sqrt (V + 1) := by
          have h1 : ‖∫ t in (0 : ℝ)..1, (dφ (x + (t * h) • eVec k) - dφ x)‖ ≤
              ∫ t in (0 : ℝ)..1, ‖dφ (x + (t * h) • eVec k) - dφ x‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
          refine h1.trans ?_
          have h2 : ∫ t in (0 : ℝ)..1, ‖dφ (x + (t * h) • eVec k) - dφ x‖ ≤
              ∫ _t in (0 : ℝ)..1, (ε / Real.sqrt (V + 1)) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (((hdφ_cont.comp (continuous_const.add
                ((continuous_id.mul continuous_const).smul continuous_const))).sub
                continuous_const).norm.intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _) fun t ht => ?_
            have hd_lt : dist (x + (t * h) • eVec k) x < δ₀ := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eVec, mul_one,
                  Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
              exact (mul_le_of_le_one_left (abs_nonneg h) ht.2).trans_lt hh_lt_δ₀
            have := hδ₀ hd_lt
            rw [dist_eq_norm] at this
            exact le_of_lt this
          simpa using h2
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      · rw [Set.indicator_of_notMem hxB]
        have hzero : ∀ t ∈ Set.uIcc (0 : ℝ) 1, dφ (x + (t * h) • eVec k) - dφ x = 0 := by
          intro t ht
          rw [Set.uIcc_of_le zero_le_one] at ht
          have h1 : x ∉ tsupport dφ := fun hin => hxB <| by
            have hb := hR hin
            rw [Metric.mem_closedBall, dist_zero_right] at hb ⊢
            linarith [le_max_left R 0]
          have h2 : x + (t * h) • eVec k ∉ tsupport dφ := fun hin => hxB <| by
            have hb := hR hin
            rw [Metric.mem_closedBall, dist_zero_right] at hb ⊢
            have hsh : ‖(t * h) • eVec k‖ ≤ 1 := by
              rw [norm_smul, norm_eVec, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
              exact (mul_le_of_le_one_left (abs_nonneg h) ht.2).trans (le_of_lt hh_lt_1)
            have htri := norm_sub_le (x + (t * h) • eVec k) ((t * h) • eVec k)
            simp only [add_sub_cancel_right] at htri
            linarith [le_max_left R 0]
          rw [image_eq_zero_of_notMem_tsupport h2, image_eq_zero_of_notMem_tsupport h1, sub_zero]
        rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, norm_zero, zero_pow (by norm_num)]
    have hL_int : Integrable (fun x : R3 => ‖((h : ℂ)⁻¹) * (φ (x + h • eVec k) - φ x) - dφ x‖ ^ 2) volume := by
      have hmem := (Lp.memLp (diffQuot k h φL - weakDeriv k φL)).integrable_norm_rpow (by norm_num) (by norm_num)
      exact (hmem.congr (ae_of_all _ fun _ => by simp)).congr hae
    have hR_int : Integrable (B.indicator (fun _ => (ε / Real.sqrt (V + 1)) ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const hB_fin.ne)
    calc (∫ x : R3, ‖((h : ℂ)⁻¹) * (φ (x + h • eVec k) - φ x) - dφ x‖ ^ 2)
        ≤ ∫ x : R3, B.indicator (fun _ => (ε / Real.sqrt (V + 1)) ^ 2) x :=
          MeasureTheory.integral_mono hL_int hR_int hpt
      _ = V * (ε / Real.sqrt (V + 1)) ^ 2 := by
          rw [MeasureTheory.integral_indicator measurableSet_closedBall,
              MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
      _ = V / (V + 1) * ε ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by linarith)]; ring
      _ < 1 * ε ^ 2 := by
          have hfrac : V / (V + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          exact mul_lt_mul_of_pos_right hfrac (sq_pos_of_pos hε)
      _ = ε ^ 2 := one_mul _
  nlinarith [norm_nonneg (diffQuot k h φL - weakDeriv k φL)]

private lemma resolventOp_inH2 (lam : PosReal) (f : L2R3) : InH2 (resolventOp lam f) := by
  let u : L2R3 := resolventOp lam f
  have hu : InH1 u := resolventOp_inH1 lam f
  let w : L2R3 := f - coulombPot u - (lam.1 : ℂ) • u
  have hweak_lap : ∀ v : L2R3, InH1 v →
      (∑ j : Fin 3, ⟪weakDeriv j u, weakDeriv j v⟫_ℂ) = ⟪w, v⟫_ℂ := by
    intro v hv
    have hform := resolventOp_form lam f hv
    unfold coulombInner at hform
    change (∑ j : Fin 3, ⟪weakDeriv j u, weakDeriv j v⟫_ℂ) = ⟪f - coulombPot u - (lam.1 : ℂ) • u, v⟫_ℂ
    rw [inner_sub_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    linear_combination hform
  -- Nirenberg uniform L² bound on difference quotients of `weakDeriv j u`
  have hdq_bound : ∀ (j k : Fin 3) {h : ℝ}, h ≠ 0 →
      ‖diffQuot k h (weakDeriv j u)‖ ≤ ‖w‖ := by
    intro j k h hh
    let v : L2R3 := -diffQuot k (-h) (diffQuot k h u)
    have hv : InH1 v := inH1_neg (diffQuot_inH1 k (-h) (diffQuot_inH1 k h hu))
    have hsum_eq : (∑ i : Fin 3, ‖diffQuot k h (weakDeriv i u)‖ ^ 2) = (⟪w, v⟫_ℂ).re := by
      have h1 := congrArg Complex.re (hweak_lap v hv)
      rw [Complex.re_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hwd_v : weakDeriv i v = -diffQuot k (-h) (diffQuot k h (weakDeriv i u)) := by
        dsimp [v]
        rw [weakDeriv_neg (diffQuot_inH1 k (-h) (diffQuot_inH1 k h hu)),
            weakDeriv_diffQuot k (-h) (diffQuot_inH1 k h hu),
            weakDeriv_diffQuot k h hu]
      rw [hwd_v, inner_neg_right, ← inner_diffQuot_adj k hh]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    let S : ℝ := Real.sqrt (∑ i : Fin 3, ‖diffQuot k h (weakDeriv i u)‖ ^ 2)
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    have hS_sq : S ^ 2 = ∑ i : Fin 3, ‖diffQuot k h (weakDeriv i u)‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hv_norm : ‖v‖ ≤ S := by
      dsimp [v]
      rw [norm_neg]
      have h1 : ‖diffQuot k (-h) (diffQuot k h u)‖ ≤ ‖weakDeriv k (diffQuot k h u)‖ :=
        diffQuot_norm_le_inH1 k (neg_ne_zero.mpr hh) (diffQuot_inH1 k h hu)
      rw [weakDeriv_diffQuot k h hu] at h1
      have h2 : ‖diffQuot k h (weakDeriv k u)‖ ^ 2 ≤ S ^ 2 := by
        rw [hS_sq]
        exact Finset.single_le_sum (f := fun i => ‖diffQuot k h (weakDeriv i u)‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have h3 : ‖diffQuot k h (weakDeriv k u)‖ ≤ S := by nlinarith [norm_nonneg (diffQuot k h (weakDeriv k u))]
      exact h1.trans h3
    have hS_le_w : S ≤ ‖w‖ := by
      have hre_le : S ^ 2 ≤ ‖w‖ * S := by
        rw [hS_sq, hsum_eq]
        exact ((Complex.re_le_norm _).trans (norm_inner_le_norm w v)).trans
          (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg w))
      by_cases hS0 : S = 0
      · rw [hS0]; exact norm_nonneg w
      · have hSpos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
        nlinarith
    have hj_sq : ‖diffQuot k h (weakDeriv j u)‖ ^ 2 ≤ S ^ 2 := by
      rw [hS_sq]
      exact Finset.single_le_sum (f := fun i => ‖diffQuot k h (weakDeriv i u)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hj_le : ‖diffQuot k h (weakDeriv j u)‖ ≤ S := by
      nlinarith [norm_nonneg (diffQuot k h (weakDeriv j u))]
    exact hj_le.trans hS_le_w
  -- Construct `IsWeakDeriv k (weakDeriv j u) _` via Hahn-Banach + Riesz on `C_c^∞`
  have hex_second : ∀ j k : Fin 3, ∃ g : L2R3, IsWeakDeriv k (weakDeriv j u) g := by
    intro j k
    let S_cc : Subspace ℂ L2R3 :=
      { carrier := {v : L2R3 | ∃ (φ : R3 → ℂ) (hcd : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ),
          v = (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ}
        add_mem' := fun {a b} ⟨φ₁, h1, hc1, ha⟩ ⟨φ₂, h2, hc2, hb⟩ => by
          refine ⟨fun x => φ₁ x + φ₂ x, h1.add h2, hc1.add hc2, ?_⟩
          rw [ha, hb]; ext1
          filter_upwards [Lp.coeFn_add
              ((memLp_of_continuous_hasCompactSupport h1.continuous hc1).toLp φ₁)
              ((memLp_of_continuous_hasCompactSupport h2.continuous hc2).toLp φ₂),
            MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport h1.continuous hc1),
            MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport h2.continuous hc2),
            MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport (h1.add h2).continuous (hc1.add hc2))]
            with x h0 h1' h2' h3'
          rw [h0, Pi.add_apply, h1', h2', h3']
        zero_mem' := by
          refine ⟨fun _ => (0 : ℂ), contDiff_const, HasCompactSupport.zero, ?_⟩
          ext1
          filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure R3),
            MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport
              (continuous_const : Continuous (fun _ : R3 => (0 : ℂ))) HasCompactSupport.zero)]
            with x h1 h2
          rw [h1, h2]; rfl
        smul_mem' := fun c {a} ⟨φ, h1, hc1, ha⟩ => by
          refine ⟨fun x => c * φ x, contDiff_const.mul h1, hc1.mul_left, ?_⟩
          rw [ha]; ext1
          filter_upwards [Lp.coeFn_smul c ((memLp_of_continuous_hasCompactSupport h1.continuous hc1).toLp φ),
            MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport h1.continuous hc1),
            MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport (contDiff_const.mul h1).continuous hc1.mul_left)]
            with x h0 h1' h2'
          rw [h0, Pi.smul_apply, h1', h2', smul_eq_mul] }
    have hS_inH1 : ∀ v : S_cc, InH1 v.1 := fun ⟨v, φ, hcd, hcs, hv⟩ => by
      change InH1 v; rw [hv]; exact inH1_of_ccinfty hcd hcs
    have hL_bound : ∀ v : S_cc, ‖-⟪conjL2 (weakDeriv j u), weakDeriv k v.1⟫_ℂ‖ ≤ ‖w‖ * ‖v‖ := by
      intro ⟨v, φ, hcd, hcs, hv⟩
      rw [norm_neg]
      let ψ : R3 → ℂ := fun x => conj (φ x)
      have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := Complex.conjCLE.contDiff.comp hcd
      have hψ_cs : HasCompactSupport ψ := by
        refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact ?_
        intro x hx; apply subset_tsupport
        contrapose! hx; rw [Function.notMem_support] at hx ⊢; dsimp [ψ]; simp [hx]
      let ψL := (memLp_of_continuous_hasCompactSupport hψ_cd.continuous hψ_cs).toLp ψ
      have hconj_v : conjL2 v = ψL := by
        rw [hv]; ext1
        filter_upwards [conjL2_ae _, MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hcd.continuous hcs),
          MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hψ_cd.continuous hψ_cs)] with x h1 h2 h3
        rw [h1, h2, h3]
      have hnorm_eq : ‖⟪conjL2 (weakDeriv j u), weakDeriv k v⟫_ℂ‖ = ‖⟪weakDeriv j u, weakDeriv k ψL⟫_ℂ‖ := by
        have h1 : conjL2 (weakDeriv k v) = weakDeriv k ψL := by
          rw [← hconj_v, weakDeriv_conjL2 (hS_inH1 ⟨v, φ, hcd, hcs, hv⟩)]
        rw [← h1]
        have heq : ⟪conjL2 (weakDeriv j u), weakDeriv k v⟫_ℂ =
            conj ⟪weakDeriv j u, conjL2 (weakDeriv k v)⟫_ℂ := by
          conv_lhs => rw [← conjL2_conjL2 (weakDeriv k v)]
          exact inner_conjL2_conjL2 (weakDeriv j u) (conjL2 (weakDeriv k v))
        rw [heq, Complex.norm_conj]
      rw [hnorm_eq]
      have ht_dq : Tendsto (fun h : ℝ => diffQuot k (-h) ψL) (𝓝[≠] (0 : ℝ)) (𝓝 (weakDeriv k ψL)) := by
        have hneg : Tendsto (fun h : ℝ => -h) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨by simpa using continuous_neg.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ hx => neg_ne_zero.mpr hx⟩
        exact (diffQuot_tendsto_weakDeriv_ccinfty hψ_cd hψ_cs k).comp hneg
      have ht_in : Tendsto (fun h : ℝ => ‖⟪weakDeriv j u, diffQuot k (-h) ψL⟫_ℂ‖)
          (𝓝[≠] (0 : ℝ)) (𝓝 ‖⟪weakDeriv j u, weakDeriv k ψL⟫_ℂ‖) :=
        (((continuous_const.inner continuous_id).norm).tendsto _).comp ht_dq
      have hle_ev : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ),
          ‖⟪weakDeriv j u, diffQuot k (-h) ψL⟫_ℂ‖ ≤ ‖w‖ * ‖ψL‖ := by
        refine eventually_nhdsWithin_of_forall fun h hh => ?_
        have hadj : ⟪weakDeriv j u, diffQuot k (-h) ψL⟫_ℂ = -⟪diffQuot k h (weakDeriv j u), ψL⟫_ℂ := by
          rw [inner_diffQuot_adj k hh, neg_neg]
        rw [hadj, norm_neg]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hdq_bound j k hh) (norm_nonneg _))
      have hlim := le_of_tendsto ht_in hle_ev
      have hψ_norm : ‖ψL‖ = ‖v‖ := by rw [← hconj_v, conjL2_norm]
      rw [hψ_norm] at hlim
      exact hlim
    let L₀ : StrongDual ℂ S_cc :=
      LinearMap.mkContinuous
        { toFun := fun v => -⟪conjL2 (weakDeriv j u), weakDeriv k v.1⟫_ℂ
          map_add' := fun v₁ v₂ => by
            change -⟪conjL2 (weakDeriv j u), weakDeriv k (v₁.1 + v₂.1)⟫_ℂ = _
            rw [weakDeriv_add (hS_inH1 v₁) (hS_inH1 v₂), inner_add_right, neg_add]
          map_smul' := fun c v => by
            change -⟪conjL2 (weakDeriv j u), weakDeriv k (c • v.1)⟫_ℂ = _
            rw [weakDeriv_smul c (hS_inH1 v), inner_smul_right]; simp [mul_neg] }
        ‖w‖
        hL_bound
    obtain ⟨L, hL_ext, _⟩ := exists_extension_norm_eq S_cc L₀
    let v_tilde : L2R3 := (InnerProductSpace.toDual ℂ L2R3).symm L
    refine ⟨conjL2 v_tilde, fun φ hcd hcs => ?_⟩
    let φL : L2R3 := (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ
    have hφ_mem_S : φL ∈ S_cc := ⟨φ, hcd, hcs, rfl⟩
    have hwd_φ : weakDeriv k φL =
        (memLp_of_continuous_hasCompactSupport ((hcd.continuous_fderiv (by simp)).clm_apply continuous_const)
          (hasCompactSupport_fderiv_eVec hcs k)).toLp (fun x => fderiv ℝ φ x (eVec k)) :=
      weakDeriv_eq_of_isWeakDeriv (isWeakDeriv_of_ccinfty hcd hcs k)
    have h1 : ⟪v_tilde, φL⟫_ℂ = L φL :=
      InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := L2R3) (y := L) (x := φL)
    have h2 : L φL = -⟪conjL2 (weakDeriv j u), weakDeriv k φL⟫_ℂ := hL_ext ⟨φL, hφ_mem_S⟩
    have hL_int : (∫ x : R3, (weakDeriv j u : R3 → ℂ) x * fderiv ℝ φ x (eVec k)) =
        ⟪conjL2 (weakDeriv j u), weakDeriv k φL⟫_ℂ := by
      rw [inner_conjL2_eq_integral, hwd_φ]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport
        ((hcd.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hasCompactSupport_fderiv_eVec hcs k))] with x hx
      rw [hx]
    have hR_int : (∫ x : R3, (conjL2 v_tilde : R3 → ℂ) x * φ x) = ⟪v_tilde, φL⟫_ℂ := by
      rw [← conjL2_conjL2 v_tilde, inner_conjL2_eq_integral, conjL2_conjL2]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hcd.continuous hcs)] with x hx
      rw [hx]
    rw [hL_int, hR_int, h1, h2, neg_neg]
  exact ⟨fun j => weakDeriv j u, fun j => isWeakDeriv_weakDeriv hu, hex_second⟩

private lemma coulombHam_resolventOp (lam : PosReal) (f : L2R3) :
    coulombHam (resolventOp lam f) + (lam.1 : ℂ) • resolventOp lam f = f := by
  have h2 : InH2 (resolventOp lam f) := resolventOp_inH2 lam f
  apply sub_eq_zero.mp
  apply eq_zero_of_integral_ccinfty_eq_zero
  intro φ hcd hcs
  let φL := (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ
  have hφ_h1 : InH1 φL := inH1_of_ccinfty hcd hcs
  have hcc : (∫ x : R3, ((coulombHam (resolventOp lam f) + (lam.1 : ℂ) • resolventOp lam f - f : L2R3) : R3 → ℂ) x * φ x) =
      ⟪conjL2 (coulombHam (resolventOp lam f) + (lam.1 : ℂ) • resolventOp lam f - f), φL⟫_ℂ := by
    rw [inner_conjL2_eq_integral]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport hcd.continuous hcs)] with x hx
    rw [hx]
  rw [hcc, ← conjL2_conjL2 φL, inner_conjL2_conjL2, map_eq_zero]
  rw [inner_sub_left, ← coulombInner_eq_inner_of_inH2 lam.1 h2 (inH1_conjL2 hφ_h1),
      resolventOp_form lam f (inH1_conjL2 hφ_h1), sub_self]

private lemma resolventOp_coulombHam (lam : PosReal) {u : L2R3} (hu : InH2 u) :
    resolventOp lam (coulombHam u + (lam.1 : ℂ) • u) = u := by
  symm
  apply resolventOp_eq_of_form lam (inH1_of_inH2 hu)
  intro v hv
  exact coulombInner_eq_inner_of_inH2 lam.1 hu hv

/-! ### Module 5: Yosida Approximation, Unitary Group `coulombGroup`, and Uniqueness -/

private lemma hasDerivAt_inner_C {f g : ℝ → L2R3} {f' g' : L2R3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ => ⟪f s, g s⟫_ℂ) (⟪f', g t⟫_ℂ + ⟪f t, g'⟫_ℂ) t := by
  have hg_cont : Tendsto g (𝓝[≠] t) (𝓝 (g t)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope] at hf hg ⊢
  have h1 : Tendsto (fun s => ⟪slope f t s, g s⟫_ℂ + ⟪f t, slope g t s⟫_ℂ)
      (𝓝[≠] t) (𝓝 (⟪f', g t⟫_ℂ + ⟪f t, g'⟫_ℂ)) :=
    (hf.inner hg_cont).add (tendsto_const_nhds.inner hg)
  refine h1.congr' (eventually_nhdsWithin_of_forall fun s _ => ?_)
  simp only [slope_def_module]
  have hsm : ∀ (r : ℝ) (u v : L2R3), ⟪r • u, v⟫_ℂ = r • ⟪u, v⟫_ℂ := fun r u v => by
    rw [← algebraMap_smul ℂ r u, inner_smul_left]
    change conj (r : ℂ) * ⟪u, v⟫_ℂ = r • ⟪u, v⟫_ℂ
    rw [Complex.conj_ofReal, Complex.real_smul]
  have hsm' : ∀ (r : ℝ) (u v : L2R3), ⟪u, r • v⟫_ℂ = r • ⟪u, v⟫_ℂ := fun r u v => by
    rw [← algebraMap_smul ℂ r v, inner_smul_right]
    change (r : ℂ) * ⟪u, v⟫_ℂ = r • ⟪u, v⟫_ℂ
    rw [Complex.real_smul]
  rw [hsm, hsm', ← smul_add, inner_sub_left, inner_sub_right]
  congr 1; ring

private noncomputable def lam1 : PosReal := ⟨1, one_pos⟩

private noncomputable def lamN (n : ℕ) : PosReal := ⟨(n : ℝ) + 1, by positivity⟩

private noncomputable def yosidaJ (n : ℕ) : L2R3 →L[ℂ] L2R3 :=
  (((n : ℝ) + 1 : ℝ) : ℂ) • resolventOp (lamN n)

private noncomputable def yosidaH (n : ℕ) : L2R3 →L[ℂ] L2R3 :=
  (((n : ℝ) + 1 : ℝ) : ℂ) • (ContinuousLinearMap.id ℂ L2R3 - yosidaJ n)

private lemma clm_smul_apply (c : ℂ) (T : L2R3 →L[ℂ] L2R3) (x : L2R3) :
    (c • T) x = c • T x := rfl

private lemma yosidaJ_norm_le (n : ℕ) (x : L2R3) : ‖yosidaJ n x‖ ≤ ‖x‖ := by
  unfold yosidaJ
  rw [clm_smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h := resolventOp_norm_le (lamN n) x
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc ((n : ℝ) + 1) * ‖resolventOp (lamN n) x‖
      ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ‖x‖) := mul_le_mul_of_nonneg_left h (le_of_lt hpos)
    _ = ‖x‖ := by field_simp [ne_of_gt hpos]

private lemma yosidaJ_symm (n : ℕ) (x y : L2R3) :
    ⟪yosidaJ n x, y⟫_ℂ = ⟪x, yosidaJ n y⟫_ℂ := by
  unfold yosidaJ
  rw [clm_smul_apply, clm_smul_apply,
      inner_smul_left, inner_smul_right, resolventOp_symm, Complex.conj_ofReal]

private lemma yosidaH_symm (n : ℕ) (x y : L2R3) :
    ⟪yosidaH n x, y⟫_ℂ = ⟪x, yosidaH n y⟫_ℂ := by
  unfold yosidaH
  rw [clm_smul_apply, clm_smul_apply,
      sub_apply, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      Complex.conj_ofReal, yosidaJ_symm]

private lemma yosidaJ_comm_resolvent (n : ℕ) (lam : PosReal) :
    Commute (yosidaJ n) (resolventOp lam) := by
  change yosidaJ n * resolventOp lam = resolventOp lam * yosidaJ n
  apply ContinuousLinearMap.ext; intro x
  change yosidaJ n (resolventOp lam x) = resolventOp lam (yosidaJ n x)
  unfold yosidaJ
  rw [clm_smul_apply, clm_smul_apply, (resolventOp lam).map_smul, resolventOp_comm]

private lemma yosidaH_comm_resolvent (n : ℕ) (lam : PosReal) :
    Commute (yosidaH n) (resolventOp lam) := by
  change yosidaH n * resolventOp lam = resolventOp lam * yosidaH n
  apply ContinuousLinearMap.ext; intro x
  change yosidaH n (resolventOp lam x) = resolventOp lam (yosidaH n x)
  have hc : yosidaJ n (resolventOp lam x) = resolventOp lam (yosidaJ n x) :=
    congrArg (fun T : L2R3 →L[ℂ] L2R3 => T x) (yosidaJ_comm_resolvent n lam)
  unfold yosidaH
  rw [clm_smul_apply, clm_smul_apply,
      sub_apply, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      (resolventOp lam).map_smul, (resolventOp lam).map_sub, hc]

private lemma yosidaH_comm (m n : ℕ) : Commute (yosidaH m) (yosidaH n) := by
  change yosidaH m * yosidaH n = yosidaH n * yosidaH m
  apply ContinuousLinearMap.ext; intro x
  change yosidaH m (yosidaH n x) = yosidaH n (yosidaH m x)
  let Rm := resolventOp (lamN m)
  let Rn := resolventOp (lamN n)
  have h1 : Rm (Rn x) = Rn (Rm x) := resolventOp_comm (lamN m) (lamN n) x
  let cm : ℂ := (((m : ℝ) + 1 : ℝ) : ℂ)
  let cn : ℂ := (((n : ℝ) + 1 : ℝ) : ℂ)
  have hm_eq : ∀ y : L2R3, yosidaH m y = cm • (y - cm • Rm y) := fun y => by
    unfold yosidaH yosidaJ
    rw [clm_smul_apply, sub_apply, ContinuousLinearMap.id_apply, clm_smul_apply]
  have hn_eq : ∀ y : L2R3, yosidaH n y = cn • (y - cn • Rn y) := fun y => by
    unfold yosidaH yosidaJ
    rw [clm_smul_apply, sub_apply, ContinuousLinearMap.id_apply, clm_smul_apply]
  rw [hm_eq, hn_eq, hn_eq, hm_eq]
  have halg : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (A B : E →ₗ[ℂ] E) (a b : ℂ) (v : E),
      A (B v) = B (A v) →
      a • (b • (v - b • B v) - a • A (b • (v - b • B v))) =
        b • (a • (v - a • A v) - b • B (a • (v - a • A v))) := by
    intro E _ _ A B a b v hab
    rw [A.map_smul, A.map_sub, A.map_smul, B.map_smul, B.map_sub, B.map_smul, hab]
    simp only [smul_sub, smul_smul]
    have h1' : a * b = b * a := mul_comm _ _
    have h2' : a * (b * b) = b * (b * a) := by ring
    have h3' : a * (b * a) = b * (a * a) := by ring
    have h4' : a * (b * (b * a)) = b * (b * (a * a)) := by ring
    rw [h1', h2', h3', h4']
    abel
  exact halg Rm.toLinearMap Rn.toLinearMap cm cn x h1

private lemma yosidaH_eq_yosidaJ_coulombHam {u : L2R3} (hu : InH2 u) (n : ℕ) :
    yosidaH n u = yosidaJ n (coulombHam u) := by
  have hinv := resolventOp_coulombHam (lamN n) hu
  rw [(resolventOp (lamN n)).map_add, (resolventOp (lamN n)).map_smul] at hinv
  have hsub : u - yosidaJ n u = resolventOp (lamN n) (coulombHam u) := by
    have hj : yosidaJ n u = (((n : ℝ) + 1 : ℝ) : ℂ) • resolventOp (lamN n) u := by
      unfold yosidaJ; rw [clm_smul_apply]
    rw [hj]
    exact (eq_sub_of_add_eq hinv).symm
  unfold yosidaH
  rw [clm_smul_apply, sub_apply, ContinuousLinearMap.id_apply, hsub]
  unfold yosidaJ
  rw [clm_smul_apply]

private lemma yosidaJ_tendsto_of_inH2 {u : L2R3} (hu : InH2 u) :
    Tendsto (fun n : ℕ => yosidaJ n u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (‖coulombHam u‖ / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hinv := resolventOp_coulombHam (lamN n) hu
  rw [map_add, map_smul] at hinv
  have hsub : u - yosidaJ n u = resolventOp (lamN n) (coulombHam u) := by
    change u - (((n : ℝ) + 1 : ℝ) : ℂ) • resolventOp (lamN n) u = _
    exact (eq_sub_of_add_eq hinv).symm
  rw [hsub]
  have hle := resolventOp_norm_le (lamN n) (coulombHam u)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hgt : ‖coulombHam u‖ / ε < (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hlt : ((n : ℝ) + 1)⁻¹ * ‖coulombHam u‖ < ε := by
    rw [inv_mul_eq_div, div_lt_iff₀ hpos]
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  exact lt_of_le_of_lt hle hlt

private lemma yosidaJ_tendsto (x : L2R3) :
    Tendsto (fun n : ℕ => yosidaJ n x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨φ, hcd, hcs, happrox⟩ := exists_ccinfty_approx_L2 x (by linarith : 0 < ε / 3)
  let φL := (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ
  have hφ_h2 : InH2 φL := inH2_of_ccinfty hcd hcs
  have ht := Metric.tendsto_atTop.mp (yosidaJ_tendsto_of_inH2 hφ_h2) (ε / 3) (by linarith)
  obtain ⟨N, hN⟩ := ht
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hsplit : yosidaJ n x - x = (yosidaJ n (x - φL) + (yosidaJ n φL - φL)) + (φL - x) := by
    rw [map_sub]; abel
  rw [hsplit]
  have h1 : ‖yosidaJ n (x - φL)‖ < ε / 3 := by
    calc ‖yosidaJ n (x - φL)‖ ≤ ‖x - φL‖ := yosidaJ_norm_le n _
      _ = ‖φL - x‖ := norm_sub_rev _ _
      _ < ε / 3 := happrox
  have h2 : ‖yosidaJ n φL - φL‖ < ε / 3 := by
    have := hN n hn; rwa [dist_eq_norm] at this
  linarith [norm_add_le (yosidaJ n (x - φL) + (yosidaJ n φL - φL)) (φL - x),
    norm_add_le (yosidaJ n (x - φL)) (yosidaJ n φL - φL)]

private lemma yosidaH_tendsto {u : L2R3} (hu : InH2 u) :
    Tendsto (fun n : ℕ => yosidaH n u) atTop (𝓝 (coulombHam u)) := by
  have heq : (fun n : ℕ => yosidaH n u) = fun n : ℕ => yosidaJ n (coulombHam u) :=
    funext (yosidaH_eq_yosidaJ_coulombHam hu)
  rw [heq]
  exact yosidaJ_tendsto (coulombHam u)

/-! Bounded unitary Yosida groups `yosidaU n t = exp(-i t H_n)` -/

private noncomputable local instance instNormedAlgebraRatOp :
    NormedAlgebra ℚ (L2R3 →L[ℂ] L2R3) :=
  NormedAlgebra.restrictScalars ℚ ℂ (L2R3 →L[ℂ] L2R3)

private noncomputable def yosidaU (n : ℕ) (t : ℝ) : L2R3 →L[ℂ] L2R3 :=
  NormedSpace.exp (t • ((-Complex.I) • yosidaH n))

private lemma yosidaU_zero (n : ℕ) : yosidaU n 0 = 1 := by
  simp [yosidaU]

private lemma yosidaU_add (n : ℕ) (s t : ℝ) :
    yosidaU n (s + t) = yosidaU n s * yosidaU n t := by
  dsimp [yosidaU]
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)

private lemma yosidaU_comm_yosidaH (m n : ℕ) (t : ℝ) :
    Commute (yosidaU m t) (yosidaH n) := by
  dsimp [yosidaU]
  have hc : Commute (t • ((-Complex.I) • yosidaH m)) (yosidaH n) :=
    ((yosidaH_comm m n).smul_left (-Complex.I)).smul_left t
  exact hc.exp_left

private lemma yosidaU_comm_resolvent (n : ℕ) (t : ℝ) (lam : PosReal) :
    Commute (yosidaU n t) (resolventOp lam) := by
  dsimp [yosidaU]
  have hc : Commute (t • ((-Complex.I) • yosidaH n)) (resolventOp lam) :=
    ((yosidaH_comm_resolvent n lam).smul_left (-Complex.I)).smul_left t
  exact hc.exp_left

private lemma yosidaU_comm_yosidaU (m n : ℕ) (s t : ℝ) :
    Commute (yosidaU m s) (yosidaU n t) := by
  dsimp [yosidaU]
  have hc : Commute (s • ((-Complex.I) • yosidaH m)) (t • ((-Complex.I) • yosidaH n)) :=
    ((((yosidaH_comm m n).smul_left (-Complex.I)).smul_right (-Complex.I)).smul_left s).smul_right t
  exact hc.exp

private lemma hasDerivAt_yosidaU (n : ℕ) (t : ℝ) :
    HasDerivAt (yosidaU n) (((-Complex.I) • yosidaH n) * yosidaU n t) t :=
  hasDerivAt_exp_smul_const' ((-Complex.I) • yosidaH n) t

private lemma hasDerivAt_yosidaU_apply (n : ℕ) (t : ℝ) (x : L2R3) :
    HasDerivAt (fun s : ℝ => yosidaU n s x) ((-Complex.I) • yosidaH n (yosidaU n t x)) t := by
  let ev : (L2R3 →L[ℂ] L2R3) →L[ℝ] L2R3 :=
    (ContinuousLinearMap.apply ℂ L2R3 x).restrictScalars ℝ
  have h := ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_yosidaU n t)
  exact h

private lemma yosidaU_norm (n : ℕ) (t : ℝ) (x : L2R3) : ‖yosidaU n t x‖ = ‖x‖ := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ => ⟪yosidaU n r x, yosidaU n r x⟫_ℂ) 0 s := by
    intro s
    have hd := hasDerivAt_inner_C (hasDerivAt_yosidaU_apply n s x) (hasDerivAt_yosidaU_apply n s x)
    refine hd.congr_deriv ?_
    rw [inner_smul_left, inner_smul_right, yosidaH_symm]
    simp only [map_neg, Complex.conj_I]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  rw [yosidaU_zero] at hconst
  have hre := congrArg Complex.re hconst
  have h1 : (⟪yosidaU n t x, yosidaU n t x⟫_ℂ).re = ‖yosidaU n t x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h2 : (⟪(1 : L2R3 →L[ℂ] L2R3) x, (1 : L2R3 →L[ℂ] L2R3) x⟫_ℂ).re = ‖x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [h1, h2] at hre
  nlinarith [norm_nonneg (yosidaU n t x), norm_nonneg x]

private lemma yosidaU_sub_norm_le (m n : ℕ) (t : ℝ) (x : L2R3) :
    ‖yosidaU n t x - yosidaU m t x‖ ≤ |t| * ‖yosidaH n x - yosidaH m x‖ := by
  let A : ℝ → (L2R3 →L[ℂ] L2R3) := fun s => yosidaU m (t - s) * yosidaU n s
  let g : ℝ → L2R3 := fun s => A s x
  have hderiv_A : ∀ s : ℝ, HasDerivAt A
      (yosidaU m (t - s) * yosidaU n s * ((-Complex.I) • (yosidaH n - yosidaH m))) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => yosidaU m (t - r))
        (-(((-Complex.I) • yosidaH m) * yosidaU m (t - s))) s := by
      have hsub : HasDerivAt (fun r : ℝ => t - r) (-1) s :=
        (hasDerivAt_const s t).sub (hasDerivAt_id' s) |>.congr_deriv (by ring)
      have hc := (hasDerivAt_yosidaU m (t - s)).scomp s hsub
      exact hc.congr_deriv (by simp)
    have h2 : HasDerivAt (fun r : ℝ => yosidaU n r)
        (((-Complex.I) • yosidaH n) * yosidaU n s) s := hasDerivAt_yosidaU n s
    have hm := h1.mul h2
    refine hm.congr_deriv ?_
    apply ContinuousLinearMap.ext; intro y
    have hc1 : yosidaU m (t - s) (yosidaH m (yosidaU n s y)) =
        yosidaH m (yosidaU m (t - s) (yosidaU n s y)) :=
      congrArg (fun T : L2R3 →L[ℂ] L2R3 => T (yosidaU n s y)) (yosidaU_comm_yosidaH m m (t - s))
    have hc2 : yosidaU n s (yosidaH m y) = yosidaH m (yosidaU n s y) :=
      congrArg (fun T : L2R3 →L[ℂ] L2R3 => T y) (yosidaU_comm_yosidaH n m s)
    have hc3 : yosidaU n s (yosidaH n y) = yosidaH n (yosidaU n s y) :=
      congrArg (fun T : L2R3 →L[ℂ] L2R3 => T y) (yosidaU_comm_yosidaH n n s)
    change -((-Complex.I) • yosidaH m (yosidaU m (t - s) (yosidaU n s y))) +
        yosidaU m (t - s) ((-Complex.I) • yosidaH n (yosidaU n s y)) =
      yosidaU m (t - s) (yosidaU n s ((-Complex.I) • (yosidaH n y - yosidaH m y)))
    have halg : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (Um Un Hm Hn : E →ₗ[ℂ] E) (v : E),
        Um (Hm (Un v)) = Hm (Um (Un v)) → Un (Hm v) = Hm (Un v) → Un (Hn v) = Hn (Un v) →
        -((-Complex.I) • Hm (Um (Un v))) + Um ((-Complex.I) • Hn (Un v)) =
          Um (Un ((-Complex.I) • (Hn v - Hm v))) := by
      intro E _ _ Um Un Hm Hn v h1' h2' h3'
      rw [Un.map_smul, Un.map_sub, Um.map_smul, Um.map_smul, Um.map_sub,
          h2', h3', ← h1', smul_sub, neg_smul, neg_smul, neg_neg]
      abel
    exact halg (yosidaU m (t - s)).toLinearMap (yosidaU n s).toLinearMap
      (yosidaH m).toLinearMap (yosidaH n).toLinearMap y hc1 hc2 hc3
  have hderiv_g : ∀ s : ℝ, HasDerivAt g
      (yosidaU m (t - s) (yosidaU n s ((-Complex.I) • (yosidaH n x - yosidaH m x)))) s := by
    intro s
    let ev : (L2R3 →L[ℂ] L2R3) →L[ℝ] L2R3 :=
      (ContinuousLinearMap.apply ℂ L2R3 x).restrictScalars ℝ
    exact ev.hasFDerivAt.comp_hasDerivAt s (hderiv_A s)
  have hbound : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      ‖yosidaU m (t - s) (yosidaU n s ((-Complex.I) • (yosidaH n x - yosidaH m x)))‖ ≤
        ‖yosidaH n x - yosidaH m x‖ := by
    intro s _
    rw [yosidaU_norm, yosidaU_norm, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hderiv_g s).hasDerivWithinAt) hbound (convex_uIcc 0 t)
    (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  have hg_t : g t = yosidaU n t x := by
    dsimp [g, A]; rw [sub_self, yosidaU_zero]; rfl
  have hg_0 : g 0 = yosidaU m t x := by
    dsimp [g, A]; rw [sub_zero, yosidaU_zero]; rfl
  rw [hg_t, hg_0, sub_zero, Real.norm_eq_abs, mul_comm] at hmvt
  exact hmvt

private lemma yosidaU_cauchy (t : ℝ) (x : L2R3) :
    CauchySeq (fun n : ℕ => yosidaU n t x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨φ, hcd, hcs, happrox⟩ := exists_ccinfty_approx_L2 x (by linarith : 0 < ε / 3)
  let φL := (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ
  have hφ_h2 : InH2 φL := inH2_of_ccinfty hcd hcs
  have hcauchy_H : CauchySeq (fun n : ℕ => yosidaH n φL) := (yosidaH_tendsto hφ_h2).cauchySeq
  have hT_pos : 0 < |t| + 1 := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_H ((ε / 3) / (|t| + 1)) (div_pos (by linarith) hT_pos)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have hsplit : yosidaU m t x - yosidaU n t x =
      (yosidaU m t (x - φL) + (yosidaU m t φL - yosidaU n t φL)) + yosidaU n t (φL - x) := by
    rw [map_sub, map_sub]; abel
  rw [hsplit]
  have h1 : ‖yosidaU m t (x - φL)‖ < ε / 3 := by
    rw [yosidaU_norm, norm_sub_rev]; exact happrox
  have h3 : ‖yosidaU n t (φL - x)‖ < ε / 3 := by
    rw [yosidaU_norm]; exact happrox
  have h2 : ‖yosidaU m t φL - yosidaU n t φL‖ < ε / 3 := by
    have hle := yosidaU_sub_norm_le n m t φL
    have hlt := hN m hm n hn
    rw [dist_eq_norm] at hlt
    have hmul : |t| * ‖yosidaH m φL - yosidaH n φL‖ ≤ (|t| + 1) * ‖yosidaH m φL - yosidaH n φL‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hlt2 : (|t| + 1) * ‖yosidaH m φL - yosidaH n φL‖ < ε / 3 := by
      have := (lt_div_iff₀' hT_pos).mp hlt; linarith
    exact lt_of_le_of_lt (hle.trans hmul) hlt2
  linarith [norm_add_le (yosidaU m t (x - φL) + (yosidaU m t φL - yosidaU n t φL)) (yosidaU n t (φL - x)),
    norm_add_le (yosidaU m t (x - φL)) (yosidaU m t φL - yosidaU n t φL)]

private lemma yosidaU_tendsto_exists (t : ℝ) (x : L2R3) :
    ∃ y : L2R3, Tendsto (fun n : ℕ => yosidaU n t x) atTop (𝓝 y) :=
  cauchySeq_tendsto_of_complete (yosidaU_cauchy t x)

private noncomputable def coulombGroupFun (t : ℝ) (x : L2R3) : L2R3 :=
  (yosidaU_tendsto_exists t x).choose

private lemma yosidaU_tendsto (t : ℝ) (x : L2R3) :
    Tendsto (fun n : ℕ => yosidaU n t x) atTop (𝓝 (coulombGroupFun t x)) :=
  (yosidaU_tendsto_exists t x).choose_spec

private lemma coulombGroupFun_add (t : ℝ) (x y : L2R3) :
    coulombGroupFun t (x + y) = coulombGroupFun t x + coulombGroupFun t y := by
  have h1 := yosidaU_tendsto t (x + y)
  have h2 := (yosidaU_tendsto t x).add (yosidaU_tendsto t y)
  have heq : (fun n => yosidaU n t (x + y)) = fun n => yosidaU n t x + yosidaU n t y :=
    funext fun n => map_add _ _ _
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma coulombGroupFun_smul (t : ℝ) (c : ℂ) (x : L2R3) :
    coulombGroupFun t (c • x) = c • coulombGroupFun t x := by
  have h1 := yosidaU_tendsto t (c • x)
  have h2 := (yosidaU_tendsto t x).const_smul c
  have heq : (fun n => yosidaU n t (c • x)) = fun n => c • yosidaU n t x :=
    funext fun n => map_smul _ _ _
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma coulombGroupFun_norm (t : ℝ) (x : L2R3) :
    ‖coulombGroupFun t x‖ = ‖x‖ := by
  have h1 := (yosidaU_tendsto t x).norm
  have heq : (fun n => ‖yosidaU n t x‖) = fun _ => ‖x‖ := funext fun n => yosidaU_norm n t x
  rw [heq] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

private lemma coulombGroupFun_zero (x : L2R3) : coulombGroupFun 0 x = x := by
  have h1 := yosidaU_tendsto 0 x
  have heq : (fun n => yosidaU n 0 x) = fun _ => x := funext fun n => by rw [yosidaU_zero]; rfl
  rw [heq] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

private lemma coulombGroupFun_comp (s t : ℝ) (x : L2R3) :
    coulombGroupFun (s + t) x = coulombGroupFun s (coulombGroupFun t x) := by
  have h1 := yosidaU_tendsto (s + t) x
  have h2 : Tendsto (fun n => yosidaU n s (yosidaU n t x)) atTop
      (𝓝 (coulombGroupFun s (coulombGroupFun t x))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (yosidaU_tendsto t x) (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (yosidaU_tendsto s (coulombGroupFun t x)) (ε / 2) (by linarith)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hsp : yosidaU n s (yosidaU n t x) - coulombGroupFun s (coulombGroupFun t x) =
        yosidaU n s (yosidaU n t x - coulombGroupFun t x) +
        (yosidaU n s (coulombGroupFun t x) - coulombGroupFun s (coulombGroupFun t x)) := by
      rw [map_sub]; abel
    rw [hsp]
    have ha : ‖yosidaU n s (yosidaU n t x - coulombGroupFun t x)‖ < ε / 2 := by
      rw [yosidaU_norm]; have := hN₁ n (le_of_max_le_left hn); rwa [dist_eq_norm] at this
    have hb : ‖yosidaU n s (coulombGroupFun t x) - coulombGroupFun s (coulombGroupFun t x)‖ < ε / 2 := by
      have := hN₂ n (le_of_max_le_right hn); rwa [dist_eq_norm] at this
    linarith [norm_add_le (yosidaU n s (yosidaU n t x - coulombGroupFun t x))
      (yosidaU n s (coulombGroupFun t x) - coulombGroupFun s (coulombGroupFun t x))]
  have heq : (fun n => yosidaU n (s + t) x) = fun n => yosidaU n s (yosidaU n t x) :=
    funext fun n => by rw [yosidaU_add]; rfl
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private noncomputable def coulombGroup (t : ℝ) : L2R3 ≃ₗᵢ[ℂ] L2R3 where
  toLinearEquiv :=
    { toFun := coulombGroupFun t
      invFun := coulombGroupFun (-t)
      map_add' := coulombGroupFun_add t
      map_smul' := coulombGroupFun_smul t
      left_inv := fun x => by rw [← coulombGroupFun_comp, neg_add_cancel, coulombGroupFun_zero]
      right_inv := fun x => by rw [← coulombGroupFun_comp, add_neg_cancel, coulombGroupFun_zero] }
  norm_map' := coulombGroupFun_norm t

private lemma coulombGroup_zero : coulombGroup 0 = LinearIsometryEquiv.refl ℂ L2R3 :=
  LinearIsometryEquiv.ext fun x => coulombGroupFun_zero x

private lemma coulombGroup_add (s t : ℝ) (x : L2R3) :
    coulombGroup (s + t) x = coulombGroup s (coulombGroup t x) :=
  coulombGroupFun_comp s t x

private lemma coulombGroup_comm_resolvent (t : ℝ) (lam : PosReal) (x : L2R3) :
    coulombGroup t (resolventOp lam x) = resolventOp lam (coulombGroup t x) := by
  have h1 := yosidaU_tendsto t (resolventOp lam x)
  have h2 := ((resolventOp lam).continuous.tendsto _).comp (yosidaU_tendsto t x)
  have heq : (fun n => yosidaU n t (resolventOp lam x)) = fun n => resolventOp lam (yosidaU n t x) :=
    funext fun n => congrArg (fun T : L2R3 →L[ℂ] L2R3 => T x) (yosidaU_comm_resolvent n t lam)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma coulombGroup_inH2 (t : ℝ) {u : L2R3} (hu : InH2 u) : InH2 (coulombGroup t u) := by
  have hinv := resolventOp_coulombHam lam1 hu
  rw [← hinv, coulombGroup_comm_resolvent]
  exact resolventOp_inH2 lam1 _

private lemma coulombHam_coulombGroup (t : ℝ) {u : L2R3} (hu : InH2 u) :
    coulombHam (coulombGroup t u) = coulombGroup t (coulombHam u) := by
  have hinv := resolventOp_coulombHam lam1 hu
  have h1 : coulombHam (coulombGroup t u) + (lam1.1 : ℂ) • coulombGroup t u =
      coulombGroup t (coulombHam u + (lam1.1 : ℂ) • u) := by
    have hr := coulombHam_resolventOp lam1 (coulombGroup t (coulombHam u + (lam1.1 : ℂ) • u))
    rw [← coulombGroup_comm_resolvent, hinv] at hr
    exact hr
  rw [map_add, map_smul] at h1
  exact add_right_cancel h1

private lemma coulombGroup_sub_norm_le_inH2 (s t : ℝ) {u : L2R3} (hu : InH2 u) :
    ‖coulombGroup s u - coulombGroup t u‖ ≤ |s - t| * ‖coulombHam u‖ := by
  have hstep : ∀ n : ℕ, ‖yosidaU n s u - yosidaU n t u‖ ≤ |s - t| * ‖yosidaH n u‖ := by
    intro n
    have hbound : ∀ r ∈ Set.uIcc t s, ‖(-Complex.I) • yosidaH n (yosidaU n r u)‖ ≤ ‖yosidaH n u‖ := by
      intro r _
      have hc : yosidaH n (yosidaU n r u) = yosidaU n r (yosidaH n u) :=
        (congrArg (fun T : L2R3 →L[ℂ] L2R3 => T u) (yosidaU_comm_yosidaH n n r)).symm
      rw [hc, norm_smul, norm_neg, Complex.norm_I, one_mul, yosidaU_norm]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hasDerivAt_yosidaU_apply n r u).hasDerivWithinAt) hbound (convex_uIcc t s)
      Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [Real.norm_eq_abs, mul_comm] using hmvt
  have htL : Tendsto (fun n => ‖yosidaU n s u - yosidaU n t u‖) atTop
      (𝓝 ‖coulombGroup s u - coulombGroup t u‖) :=
    ((yosidaU_tendsto s u).sub (yosidaU_tendsto t u)).norm
  have htR : Tendsto (fun n => |s - t| * ‖yosidaH n u‖) atTop (𝓝 (|s - t| * ‖coulombHam u‖)) :=
    tendsto_const_nhds.mul (yosidaH_tendsto hu).norm
  exact le_of_tendsto_of_tendsto htL htR (Eventually.of_forall hstep)

private lemma coulombGroup_continuous (x : L2R3) :
    Continuous (fun t : ℝ => coulombGroup t x) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨φ, hcd, hcs, happrox⟩ := exists_ccinfty_approx_L2 x (by linarith : 0 < ε / 3)
  let φL := (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ
  have hφ_h2 : InH2 φL := inH2_of_ccinfty hcd hcs
  have hden : 0 < ‖coulombHam φL‖ + 1 := by positivity
  refine ⟨(ε / 3) / (‖coulombHam φL‖ + 1), div_pos (by linarith) hden, fun s hs => ?_⟩
  rw [Real.dist_eq] at hs
  rw [dist_eq_norm]
  have hsplit : coulombGroup s x - coulombGroup t x =
      (coulombGroup s (x - φL) + (coulombGroup s φL - coulombGroup t φL)) + coulombGroup t (φL - x) := by
    rw [map_sub, map_sub]; abel
  rw [hsplit]
  have h1 : ‖coulombGroup s (x - φL)‖ < ε / 3 := by
    rw [(coulombGroup s).norm_map, norm_sub_rev]; exact happrox
  have h3 : ‖coulombGroup t (φL - x)‖ < ε / 3 := by
    rw [(coulombGroup t).norm_map]; exact happrox
  have h2 : ‖coulombGroup s φL - coulombGroup t φL‖ < ε / 3 := by
    have hle := coulombGroup_sub_norm_le_inH2 s t hφ_h2
    have hmul : |s - t| * ‖coulombHam φL‖ ≤ |s - t| * (‖coulombHam φL‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have hlt := (lt_div_iff₀ hden).mp hs
    linarith
  linarith [norm_add_le (coulombGroup s (x - φL) + (coulombGroup s φL - coulombGroup t φL)) (coulombGroup t (φL - x)),
    norm_add_le (coulombGroup s (x - φL)) (coulombGroup s φL - coulombGroup t φL)]

private lemma coulombGroup_integral_eq {u : L2R3} (hu : InH2 u) (a b : ℝ) :
    coulombGroup b u - coulombGroup a u =
      ∫ s in a..b, (-Complex.I) • coulombGroup s (coulombHam u) := by
  have hftc_n : ∀ n : ℕ, yosidaU n b u - yosidaU n a u =
      ∫ s in a..b, (-Complex.I) • yosidaU n s (yosidaH n u) := by
    intro n
    have hderiv : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (fun r : ℝ => yosidaU n r u) ((-Complex.I) • yosidaU n s (yosidaH n u)) s := by
      intro s _
      have hc : yosidaH n (yosidaU n s u) = yosidaU n s (yosidaH n u) :=
        (congrArg (fun T : L2R3 →L[ℂ] L2R3 => T u) (yosidaU_comm_yosidaH n n s)).symm
      rw [← hc]
      exact hasDerivAt_yosidaU_apply n s u
    have hcont : Continuous (fun s : ℝ => (-Complex.I) • yosidaU n s (yosidaH n u)) :=
      (continuous_iff_continuousAt.mpr fun r =>
        ((ContinuousLinearMap.apply ℂ L2R3 (yosidaH n u)).continuous.continuousAt.comp
          (hasDerivAt_yosidaU n r).continuousAt)).const_smul (-Complex.I)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)).symm
  have hL_lim : Tendsto (fun n => yosidaU n b u - yosidaU n a u) atTop
      (𝓝 (coulombGroup b u - coulombGroup a u)) :=
    (yosidaU_tendsto b u).sub (yosidaU_tendsto a u)
  have hR_lim : Tendsto (fun n => ∫ s in a..b, (-Complex.I) • yosidaU n s (yosidaH n u)) atTop
      (𝓝 (∫ s in a..b, (-Complex.I) • coulombGroup s (coulombHam u))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let L : ℝ := |b - a| + 1
    have hL_pos : 0 < L := by positivity
    let δ : ℝ := ε / (2 * L)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (yosidaH_tendsto hu) δ hδ_pos
    -- Uniform convergence of `yosidaU n s (coulombHam u)` to `coulombGroup s (coulombHam u)` on `uIcc a b`
    obtain ⟨φ, hcd, hcs, happrox⟩ := exists_ccinfty_approx_L2 (coulombHam u) (by linarith : 0 < δ / 3)
    let φL := (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ
    have hφ_h2 : InH2 φL := inH2_of_ccinfty hcd hcs
    let T : ℝ := max |a| |b| + 1
    have hT_pos : 0 < T := by positivity
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp (yosidaH_tendsto hφ_h2).cauchySeq ((δ / 3) / T) (div_pos (by linarith) hT_pos)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hcont_n : Continuous (fun s : ℝ => (-Complex.I) • yosidaU n s (yosidaH n u)) :=
      (continuous_iff_continuousAt.mpr fun r =>
        (ContinuousLinearMap.apply ℂ L2R3 (yosidaH n u)).continuous.continuousAt.comp
          (hasDerivAt_yosidaU n r).continuousAt).const_smul (-Complex.I)
    have hcont_lim : Continuous (fun s : ℝ => (-Complex.I) • coulombGroup s (coulombHam u)) :=
      (coulombGroup_continuous (coulombHam u)).const_smul (-Complex.I)
    rw [← intervalIntegral.integral_sub (hcont_n.intervalIntegrable a b) (hcont_lim.intervalIntegrable a b)]
    have hpt : ∀ s ∈ Set.uIcc a b,
        ‖(-Complex.I) • yosidaU n s (yosidaH n u) - (-Complex.I) • coulombGroup s (coulombHam u)‖ ≤ 2 * δ := by
      intro s hs
      rw [← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
      have hsp : yosidaU n s (yosidaH n u) - coulombGroup s (coulombHam u) =
          yosidaU n s (yosidaH n u - coulombHam u) +
          (yosidaU n s (coulombHam u) - coulombGroup s (coulombHam u)) := by
        rw [map_sub]; abel
      rw [hsp]
      have hA : ‖yosidaU n s (yosidaH n u - coulombHam u)‖ < δ := by
        rw [yosidaU_norm]; have := hN₁ n (le_of_max_le_left hn); rwa [dist_eq_norm] at this
      have hB : ‖yosidaU n s (coulombHam u) - coulombGroup s (coulombHam u)‖ ≤ δ := by
        have hsp2 : yosidaU n s (coulombHam u) - coulombGroup s (coulombHam u) =
            (yosidaU n s (coulombHam u - φL) + (yosidaU n s φL - coulombGroup s φL)) +
            coulombGroup s (φL - coulombHam u) := by
          rw [map_sub, map_sub]; abel
        rw [hsp2]
        have hb1 : ‖yosidaU n s (coulombHam u - φL)‖ < δ / 3 := by
          rw [yosidaU_norm, norm_sub_rev]; exact happrox
        have hb3 : ‖coulombGroup s (φL - coulombHam u)‖ < δ / 3 := by
          rw [(coulombGroup s).norm_map]; exact happrox
        have hb2 : ‖yosidaU n s φL - coulombGroup s φL‖ ≤ δ / 3 := by
          have ht_m : Tendsto (fun m => ‖yosidaU n s φL - yosidaU m s φL‖) atTop
              (𝓝 ‖yosidaU n s φL - coulombGroup s φL‖) :=
            (tendsto_const_nhds.sub (yosidaU_tendsto s φL)).norm
          refine le_of_tendsto ht_m (Filter.eventually_atTop.mpr ⟨N₂, fun m hm => ?_⟩)
          have hle := yosidaU_sub_norm_le m n s φL
          have hs_abs : |s| ≤ T := by
            rw [Set.uIcc_eq_union] at hs
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have : |s| ≤ max |a| |b| := abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
                by linarith [le_abs_self b, le_max_right |a| |b|]⟩
              linarith
            · have : |s| ≤ max |a| |b| := abs_le.mpr ⟨by linarith [neg_abs_le b, le_max_right |a| |b|],
                by linarith [le_abs_self a, le_max_left |a| |b|]⟩
              linarith
          have hlt := hN₂ n (le_of_max_le_right hn) m hm
          rw [dist_eq_norm] at hlt
          have h1 : |s| * ‖yosidaH n φL - yosidaH m φL‖ ≤ T * ‖yosidaH n φL - yosidaH m φL‖ :=
            mul_le_mul_of_nonneg_right hs_abs (norm_nonneg _)
          have h2 : T * ‖yosidaH n φL - yosidaH m φL‖ < δ / 3 := by
            have := (lt_div_iff₀' hT_pos).mp hlt; linarith
          exact le_of_lt (lt_of_le_of_lt (hle.trans h1) h2)
        linarith [norm_add_le (yosidaU n s (coulombHam u - φL) + (yosidaU n s φL - coulombGroup s φL))
            (coulombGroup s (φL - coulombHam u)),
          norm_add_le (yosidaU n s (coulombHam u - φL)) (yosidaU n s φL - coulombGroup s φL)]
      linarith [norm_add_le (yosidaU n s (yosidaH n u - coulombHam u))
        (yosidaU n s (coulombHam u) - coulombGroup s (coulombHam u))]
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * δ)
      (fun s hs => hpt s (Set.uIoc_subset_uIcc hs))
    have hlt_eps : 2 * δ * |b - a| < ε := by
      have : 2 * δ * |b - a| < 2 * δ * L := mul_lt_mul_of_pos_left (by dsimp [L]; linarith) (by positivity)
      have hEq : 2 * δ * L = ε := by dsimp [δ]; field_simp [ne_of_gt hL_pos]
      linarith
    exact lt_of_le_of_lt hnorm_le hlt_eps
  simp_rw [hftc_n] at hL_lim
  exact tendsto_nhds_unique hL_lim hR_lim

private lemma coulombGroup_hasDerivAt {u : L2R3} (hu : InH2 u) (t : ℝ) :
    HasDerivAt (fun s : ℝ => coulombGroup s u) ((-Complex.I) • coulombHam (coulombGroup t u)) t := by
  have hcont : Continuous (fun s : ℝ => (-Complex.I) • coulombGroup s (coulombHam u)) :=
    (coulombGroup_continuous (coulombHam u)).const_smul (-Complex.I)
  have hd := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have heq : (fun s : ℝ => ∫ r in (0 : ℝ)..s, (-Complex.I) • coulombGroup r (coulombHam u)) =
      fun s : ℝ => coulombGroup s u - u := by
    funext s
    rw [← coulombGroup_integral_eq hu 0 s, coulombGroup_zero]; rfl
  rw [heq] at hd
  have hd2 := hd.add_const u
  simp only [sub_add_cancel] at hd2
  rw [coulombHam_coulombGroup t hu]
  exact hd2

private lemma generatesCoulombGroup_coulombGroup : GeneratesCoulombGroup coulombGroup :=
  ⟨coulombGroup_zero, coulombGroup_add, coulombGroup_continuous,
    fun t _ hu => coulombGroup_inH2 t hu, fun _ hu t => coulombGroup_hasDerivAt hu t⟩

/-! Uniqueness of any unitary group generated by `H` -/

private lemma coulombGroup_unique_hasDerivAt (V : ℝ → (L2R3 ≃ₗᵢ[ℂ] L2R3))
    (hV : GeneratesCoulombGroup V) (t : ℝ) {u : L2R3} (hu : InH2 u) (s : ℝ) :
    HasDerivAt (fun r : ℝ => coulombGroup (t - r) (V r u)) 0 s := by
  rcases hV with ⟨_, _, _, hVh2, hVderiv⟩
  rw [hasDerivAt_iff_tendsto_slope]
  have hVs_h2 : InH2 (V s u) := hVh2 s u hu
  have h1 : Tendsto (fun r => slope (fun r => V r u) s r) (𝓝[≠] s)
      (𝓝 ((-Complex.I) • coulombHam (V s u))) :=
    hasDerivAt_iff_tendsto_slope.mp (hVderiv u hu s)
  have h2_deriv : HasDerivAt (fun r : ℝ => coulombGroup (t - r) (V s u))
      (Complex.I • coulombHam (coulombGroup (t - s) (V s u))) s := by
    have hsub : HasDerivAt (fun r : ℝ => t - r) (-1) s :=
      (hasDerivAt_const s t).sub (hasDerivAt_id' s) |>.congr_deriv (by ring)
    have hc := (coulombGroup_hasDerivAt hVs_h2 (t - s)).scomp s hsub
    refine hc.congr_deriv ?_
    simp only [smul_neg, neg_smul, neg_neg, one_smul]
  have h2 : Tendsto (fun r => slope (fun r => coulombGroup (t - r) (V s u)) s r) (𝓝[≠] s)
      (𝓝 (Complex.I • coulombGroup (t - s) (coulombHam (V s u)))) := by
    rw [← coulombHam_coulombGroup (t - s) hVs_h2]
    exact hasDerivAt_iff_tendsto_slope.mp h2_deriv
  have h1_applied : Tendsto (fun r => coulombGroup (t - r) (slope (fun r => V r u) s r)) (𝓝[≠] s)
      (𝓝 (coulombGroup (t - s) ((-Complex.I) • coulombHam (V s u)))) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont_w : ContinuousAt (fun r : ℝ => coulombGroup (t - r) ((-Complex.I) • coulombHam (V s u))) s :=
      (coulombGroup_continuous _).continuousAt.comp (continuous_const.sub continuous_id).continuousAt
    obtain ⟨δ₁, hδ₁, h1'⟩ := Metric.tendsto_nhdsWithin_nhds.mp h1 (ε / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, h2'⟩ := Metric.continuousAt_iff.mp hcont_w (ε / 2) (by linarith)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr_ne hr_lt => ?_⟩
    rw [dist_eq_norm]
    have hsp : coulombGroup (t - r) (slope (fun r => V r u) s r) -
        coulombGroup (t - s) ((-Complex.I) • coulombHam (V s u)) =
        coulombGroup (t - r) (slope (fun r => V r u) s r - (-Complex.I) • coulombHam (V s u)) +
        (coulombGroup (t - r) ((-Complex.I) • coulombHam (V s u)) -
          coulombGroup (t - s) ((-Complex.I) • coulombHam (V s u))) := by
      have ha := (coulombGroup (t - r)).toLinearEquiv.map_add'
        (slope (fun r => V r u) s r - (-Complex.I) • coulombHam (V s u))
        ((-Complex.I) • coulombHam (V s u))
      change coulombGroup (t - r) (slope (fun r => V r u) s r - (-Complex.I) • coulombHam (V s u) +
        (-Complex.I) • coulombHam (V s u)) =
        coulombGroup (t - r) (slope (fun r => V r u) s r - (-Complex.I) • coulombHam (V s u)) +
        coulombGroup (t - r) ((-Complex.I) • coulombHam (V s u)) at ha
      rw [sub_add_cancel] at ha
      rw [ha]; abel
    rw [hsp]
    have ha : ‖coulombGroup (t - r) (slope (fun r => V r u) s r - (-Complex.I) • coulombHam (V s u))‖ < ε / 2 := by
      rw [(coulombGroup _).norm_map]
      have := h1' hr_ne (lt_of_lt_of_le hr_lt (min_le_left _ _))
      rwa [dist_eq_norm] at this
    have hb : ‖coulombGroup (t - r) ((-Complex.I) • coulombHam (V s u)) -
        coulombGroup (t - s) ((-Complex.I) • coulombHam (V s u))‖ < ε / 2 := by
      have := h2' (lt_of_lt_of_le hr_lt (min_le_right _ _))
      rwa [dist_eq_norm] at this
    linarith [norm_add_le (coulombGroup (t - r) (slope (fun r => V r u) s r - (-Complex.I) • coulombHam (V s u)))
      (coulombGroup (t - r) ((-Complex.I) • coulombHam (V s u)) -
        coulombGroup (t - s) ((-Complex.I) • coulombHam (V s u)))]
  have hsum := h1_applied.add h2
  have hzero_lim : coulombGroup (t - s) ((-Complex.I) • coulombHam (V s u)) +
      Complex.I • coulombGroup (t - s) (coulombHam (V s u)) = 0 := by
    have hs := (coulombGroup (t - s)).toLinearEquiv.map_smul' (-Complex.I) (coulombHam (V s u))
    change coulombGroup (t - s) ((-Complex.I) • coulombHam (V s u)) =
      (-Complex.I) • coulombGroup (t - s) (coulombHam (V s u)) at hs
    rw [hs, neg_smul, neg_add_cancel]
  rw [hzero_lim] at hsum
  refine hsum.congr' (eventually_nhdsWithin_of_forall fun r _ => ?_)
  simp only [slope_def_module]
  have hs_smul : coulombGroup (t - r) ((r - s)⁻¹ • (V r u - V s u)) =
      (r - s)⁻¹ • coulombGroup (t - r) (V r u - V s u) := by
    rw [← algebraMap_smul ℂ (r - s)⁻¹, ← algebraMap_smul ℂ (r - s)⁻¹]
    exact (coulombGroup (t - r)).toLinearEquiv.map_smul' (algebraMap ℝ ℂ (r - s)⁻¹) (V r u - V s u)
  have hs_add : coulombGroup (t - r) (V r u - V s u) + coulombGroup (t - r) (V s u) =
      coulombGroup (t - r) (V r u) := by
    have ha := (coulombGroup (t - r)).toLinearEquiv.map_add' (V r u - V s u) (V s u)
    change coulombGroup (t - r) (V r u - V s u + V s u) =
      coulombGroup (t - r) (V r u - V s u) + coulombGroup (t - r) (V s u) at ha
    rw [sub_add_cancel] at ha; exact ha.symm
  rw [hs_smul, ← smul_add]
  congr 1
  have hcomb : ∀ {E : Type} [AddCommGroup E] (a b c d : E), a + b = c → a + (b - d) = c - d := by
    intro E _ a b c d h; rw [← h]; abel
  exact hcomb _ _ _ _ hs_add

private lemma coulombGroup_unique_on_H2 (V : ℝ → (L2R3 ≃ₗᵢ[ℂ] L2R3)) (hV : GeneratesCoulombGroup V)
    (t : ℝ) {u : L2R3} (hu : InH2 u) : V t u = coulombGroup t u := by
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (coulombGroup_unique_hasDerivAt V hV t hu s).differentiableAt)
    (fun s => (coulombGroup_unique_hasDerivAt V hV t hu s).deriv) t 0
  rw [sub_self, sub_zero, coulombGroup_zero, hV.1] at hconst
  exact hconst

private lemma coulombGroup_unique (V : ℝ → (L2R3 ≃ₗᵢ[ℂ] L2R3)) (hV : GeneratesCoulombGroup V) :
    ∀ t : ℝ, V t = coulombGroup t := by
  intro t
  apply LinearIsometryEquiv.ext; intro x
  by_contra hne
  have hpos : 0 < ‖V t x - coulombGroup t x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨φ, hcd, hcs, happrox⟩ := exists_ccinfty_approx_L2 x (by linarith : 0 < ‖V t x - coulombGroup t x‖ / 3)
  let φL := (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ
  have hφ_eq := coulombGroup_unique_on_H2 V hV t (inH2_of_ccinfty hcd hcs)
  have hsp : V t x - coulombGroup t x = V t (x - φL) + coulombGroup t (φL - x) := by
    have h1 : V t (x - φL) + V t φL = V t x := by
      have ha := (V t).toLinearEquiv.map_add' (x - φL) φL
      change V t (x - φL + φL) = V t (x - φL) + V t φL at ha
      rw [sub_add_cancel] at ha; exact ha.symm
    have h2 : coulombGroup t (φL - x) + coulombGroup t x = coulombGroup t φL := by
      have ha := (coulombGroup t).toLinearEquiv.map_add' (φL - x) x
      change coulombGroup t (φL - x + x) = coulombGroup t (φL - x) + coulombGroup t x at ha
      rw [sub_add_cancel] at ha; exact ha.symm
    have h3 : ∀ {E : Type} [AddCommGroup E] (a b c d e f : E),
        e + b = a → f + c = d → b = d → a - c = e + f := by
      intro E _ a b c d e f h₁ h₂ h₃; rw [← h₁, h₃, ← h₂]; abel
    exact h3 _ _ _ _ _ _ h1 h2 hφ_eq
  have hle : ‖V t x - coulombGroup t x‖ ≤ ‖V t (x - φL)‖ + ‖coulombGroup t (φL - x)‖ := by
    rw [hsp]; exact norm_add_le _ _
  rw [(V t).norm_map, (coulombGroup t).norm_map, norm_sub_rev x φL] at hle
  linarith

/-! `H¹` preservation, energy conservation, and strong `H¹` continuity of `coulombGroup` -/

private lemma coulombGroup_energy_inH2 (t : ℝ) {u : L2R3} (hu : InH2 u) :
    coulombInner 1 (coulombGroup t u) (coulombGroup t u) = coulombInner 1 u u := by
  have ht_h2 := coulombGroup_inH2 t hu
  rw [coulombInner_eq_inner_of_inH2 1 ht_h2 (inH1_of_inH2 ht_h2),
      coulombInner_eq_inner_of_inH2 1 hu (inH1_of_inH2 hu),
      coulombHam_coulombGroup t hu, Complex.ofReal_one, one_smul, one_smul, ← map_add,
      (coulombGroup t).inner_map_map]

private lemma coulombGroup_inH1_and_energy (t : ℝ) {u : L2R3} (hu : InH1 u) :
    InH1 (coulombGroup t u) ∧
      coulombInner 1 (coulombGroup t u) (coulombGroup t u) = coulombInner 1 u u := by
  have hex_seq : ∀ n : ℕ, ∃ (φ : R3 → ℂ) (hcd : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ),
      let φL := (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ
      ‖φL - u‖ < ((n : ℝ) + 1)⁻¹ ∧ ∀ j : Fin 3, ‖weakDeriv j φL - weakDeriv j u‖ < ((n : ℝ) + 1)⁻¹ :=
    fun n => exists_ccinfty_approx_H1 hu (by positivity)
  choose φ hcd hcs hconv_u hconv_d using hex_seq
  let φL : ℕ → L2R3 := fun n => (memLp_of_continuous_hasCompactSupport (hcd n).continuous (hcs n)).toLp (φ n)
  have hφ_h2 : ∀ n, InH2 (φL n) := fun n => inH2_of_ccinfty (hcd n) (hcs n)
  let seqH1 : ℕ → H1Space lam1 := fun n => ⟨φL n, inH1_of_inH2 (hφ_h2 n)⟩
  let uH1 : H1Space lam1 := ⟨u, hu⟩
  have hseq_tendsto : Tendsto seqH1 atTop (𝓝 uH1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖seqH1 n - uH1‖ ^ 2 ≤ 2 * (∑ j : Fin 3, ‖weakDeriv j (φL n) - weakDeriv j u‖ ^ 2) +
        2 * ‖φL n - u‖ ^ 2 := by
      rw [h1_norm_sq_eq]
      have hup := coulombInner_upper 1 (seqH1 n - uH1).h1
      rw [gradNorm_sq] at hup
      have hwd : ∀ j : Fin 3, weakDeriv j (seqH1 n - uH1).val = weakDeriv j (φL n) - weakDeriv j u := fun j =>
        weakDeriv_sub (inH1_of_inH2 (hφ_h2 n)) hu j
      simp_rw [hwd] at hup
      change (coulombInner 1 (φL n - u) (φL n - u)).re ≤ _
      change (coulombInner 1 (φL n - u) (φL n - u)).re ≤
        2 * (∑ j : Fin 3, ‖weakDeriv j (φL n) - weakDeriv j u‖ ^ 2) + (1 + 1) * ‖φL n - u‖ ^ 2 at hup
      linarith
    have hinv_lt : ((n : ℝ) + 1)⁻¹ < ε / 4 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hgt : 4 / ε < (n : ℝ) + 1 := by linarith
      rw [inv_lt_iff_one_lt_mul₀ hpos]
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    have hsum_lt : (∑ j : Fin 3, ‖weakDeriv j (φL n) - weakDeriv j u‖ ^ 2) ≤ 3 * (ε / 4) ^ 2 := by
      calc (∑ j : Fin 3, ‖weakDeriv j (φL n) - weakDeriv j u‖ ^ 2)
          ≤ ∑ _j : Fin 3, (ε / 4) ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (le_of_lt ((hconv_d n j).trans hinv_lt)) 2
        _ = 3 * (ε / 4) ^ 2 := by simp
    have hu_sq : ‖φL n - u‖ ^ 2 ≤ (ε / 4) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_of_lt ((hconv_u n).trans hinv_lt)) 2
    have hlt : ‖seqH1 n - uH1‖ ^ 2 < ε ^ 2 := by nlinarith
    nlinarith [norm_nonneg (seqH1 n - uH1)]
  let Useq : ℕ → H1Space lam1 := fun n => ⟨coulombGroup t (φL n), inH1_of_inH2 (coulombGroup_inH2 t (hφ_h2 n))⟩
  have hUseq_iso : ∀ m n : ℕ, ‖Useq m - Useq n‖ = ‖seqH1 m - seqH1 n‖ := by
    intro m n
    have hsq : ‖Useq m - Useq n‖ ^ 2 = ‖seqH1 m - seqH1 n‖ ^ 2 := by
      rw [h1_norm_sq_eq, h1_norm_sq_eq]
      change (coulombInner 1 (coulombGroup t (φL m) - coulombGroup t (φL n))
        (coulombGroup t (φL m) - coulombGroup t (φL n))).re =
        (coulombInner 1 (φL m - φL n) (φL m - φL n)).re
      rw [← map_sub]
      have hsub_h2 : InH2 (φL m - φL n) := by
        refine ⟨fun j => weakDeriv j (φL m) - weakDeriv j (φL n),
          fun j => isWeakDeriv_sub (isWeakDeriv_weakDeriv (inH1_of_inH2 (hφ_h2 m)))
            (isWeakDeriv_weakDeriv (inH1_of_inH2 (hφ_h2 n))),
          fun j k => ⟨weakDeriv k (weakDeriv j (φL m)) - weakDeriv k (weakDeriv j (φL n)),
            isWeakDeriv_sub (isWeakDeriv_weakDeriv (inH1_weakDeriv_of_inH2 (hφ_h2 m) j))
              (isWeakDeriv_weakDeriv (inH1_weakDeriv_of_inH2 (hφ_h2 n) j))⟩⟩
      rw [coulombGroup_energy_inH2 t hsub_h2]
    nlinarith [norm_nonneg (Useq m - Useq n), norm_nonneg (seqH1 m - seqH1 n)]
  have hUseq_cauchy : CauchySeq Useq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hseq_tendsto.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, hUseq_iso m n, ← dist_eq_norm]
    exact hN m hm n hn
  obtain ⟨vH1, hvH1⟩ := cauchySeq_tendsto_of_complete hUseq_cauchy
  have hv_val : vH1.val = coulombGroup t u := by
    have ht1 : Tendsto (fun n => (Useq n).val) atTop (𝓝 vH1.val) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hvH1 ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have hle := h1_val_norm_le (Useq n - vH1)
      have h1 : (Real.sqrt lam1.1)⁻¹ = 1 := by simp [lam1]
      rw [h1, one_mul] at hle
      exact lt_of_le_of_lt hle (by have := hN n hn; rwa [dist_eq_norm] at this)
    have ht2 : Tendsto (fun n => coulombGroup t (φL n)) atTop (𝓝 (coulombGroup t u)) := by
      have hφ_lim : Tendsto φL atTop (𝓝 u) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn => ?_⟩
        rw [dist_eq_norm]
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hinv : ((n : ℝ) + 1)⁻¹ < ε := by
          rw [inv_lt_iff_one_lt_mul₀ hpos]
          have := (div_lt_iff₀ hε).mp (by linarith : 1 / ε < (n : ℝ) + 1)
          linarith
        exact (hconv_u n).trans hinv
      exact ((coulombGroup t).continuous.tendsto u).comp hφ_lim
    exact tendsto_nhds_unique ht1 ht2
  have hu_t_h1 : InH1 (coulombGroup t u) := by rw [← hv_val]; exact vH1.h1
  refine ⟨hu_t_h1, ?_⟩
  have hre : (coulombInner 1 (coulombGroup t u) (coulombGroup t u)).re = (coulombInner 1 u u).re := by
    have hnorm_v : ‖vH1‖ = ‖uH1‖ := by
      have ht1 := hvH1.norm
      have ht2 := hseq_tendsto.norm
      have heq : (fun n => ‖Useq n‖) = fun n => ‖seqH1 n‖ := by
        funext n
        have hsq : ‖Useq n‖ ^ 2 = ‖seqH1 n‖ ^ 2 := by
          rw [h1_norm_sq_eq, h1_norm_sq_eq]
          change (coulombInner 1 (coulombGroup t (φL n)) (coulombGroup t (φL n))).re =
            (coulombInner 1 (φL n) (φL n)).re
          rw [coulombGroup_energy_inH2 t (hφ_h2 n)]
        nlinarith [norm_nonneg (Useq n), norm_nonneg (seqH1 n)]
      rw [heq] at ht1
      exact tendsto_nhds_unique ht1 ht2
    have hsq : ‖vH1‖ ^ 2 = ‖uH1‖ ^ 2 := by rw [hnorm_v]
    rw [h1_norm_sq_eq, h1_norm_sq_eq, hv_val] at hsq
    exact hsq
  have him_L : (coulombInner 1 (coulombGroup t u) (coulombGroup t u)).im = 0 := by
    have hc := congrArg Complex.im (coulombInner_conj_symm 1 hu_t_h1 hu_t_h1)
    simp only [Complex.conj_im] at hc; linarith
  have him_R : (coulombInner 1 u u).im = 0 := by
    have hc := congrArg Complex.im (coulombInner_conj_symm 1 hu hu)
    simp only [Complex.conj_im] at hc; linarith
  exact Complex.ext hre (by rw [him_L, him_R])

private lemma coulombGroup_inH1 (t : ℝ) {u : L2R3} (hu : InH1 u) : InH1 (coulombGroup t u) :=
  (coulombGroup_inH1_and_energy t hu).1

private lemma coulombGroup_energy (t : ℝ) {u : L2R3} (hu : InH1 u) :
    coulombInner 1 (coulombGroup t u) (coulombGroup t u) = coulombInner 1 u u :=
  (coulombGroup_inH1_and_energy t hu).2

private lemma coulombGroup_gradNorm_sq_le (t : ℝ) {u : L2R3} (hu : InH1 u) :
    gradNorm (coulombGroup t u) ^ 2 ≤ 2 * gradNorm u ^ 2 + ‖u‖ ^ 2 := by
  have h1 := coulombInner_lower 1 (coulombGroup_inH1 t hu)
  have h2 := coulombInner_upper 1 hu
  have h3 := congrArg Complex.re (coulombGroup_energy t hu)
  rw [(coulombGroup t).norm_map] at h1
  linarith

private lemma coulombGroup_continuous_H1 {u : L2R3} (hu : InH1 u) :
    Continuous (fun t : ℝ => (⟨coulombGroup t u, coulombGroup_inH1 t hu⟩ : H1Space lam1)) := by
  have hcont_H2 : ∀ (w : L2R3) (hw : InH2 w),
      Continuous (fun t : ℝ => (⟨coulombGroup t w, coulombGroup_inH1 t (inH1_of_inH2 hw)⟩ : H1Space lam1)) := by
    intro w hw
    rw [Metric.continuous_iff]
    intro t ε hε
    have hc1 := Metric.continuous_iff.mp (coulombGroup_continuous w) t
    obtain ⟨δ, hδ, h1⟩ := hc1 (min 1 (ε ^ 2 / (2 * (‖coulombHam w‖ + ‖w‖ + 1))))
      (lt_min one_pos (div_pos (sq_pos_of_pos hε) (by positivity)))
    refine ⟨δ, hδ, fun s hs => ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖(⟨coulombGroup s w, coulombGroup_inH1 s (inH1_of_inH2 hw)⟩ : H1Space lam1) -
        (⟨coulombGroup t w, coulombGroup_inH1 t (inH1_of_inH2 hw)⟩ : H1Space lam1)‖ ^ 2 < ε ^ 2 := by
      rw [h1_norm_sq_eq]
      change (coulombInner 1 (coulombGroup s w - coulombGroup t w) (coulombGroup s w - coulombGroup t w)).re < ε ^ 2
      have hsub_h2 : InH2 (coulombGroup s w - coulombGroup t w) := by
        have hs2 := coulombGroup_inH2 s hw
        have ht2 := coulombGroup_inH2 t hw
        exact ⟨fun j => weakDeriv j (coulombGroup s w) - weakDeriv j (coulombGroup t w),
          fun j => isWeakDeriv_sub (isWeakDeriv_weakDeriv (inH1_of_inH2 hs2))
            (isWeakDeriv_weakDeriv (inH1_of_inH2 ht2)),
          fun j k => ⟨weakDeriv k (weakDeriv j (coulombGroup s w)) - weakDeriv k (weakDeriv j (coulombGroup t w)),
            isWeakDeriv_sub (isWeakDeriv_weakDeriv (inH1_weakDeriv_of_inH2 hs2 j))
              (isWeakDeriv_weakDeriv (inH1_weakDeriv_of_inH2 ht2 j))⟩⟩
      rw [coulombInner_eq_inner_of_inH2 1 hsub_h2 (inH1_of_inH2 hsub_h2)]
      have hH_sub : coulombHam (coulombGroup s w - coulombGroup t w) =
          coulombGroup s (coulombHam w) - coulombGroup t (coulombHam w) := by
        have hs2 := coulombGroup_inH2 s hw
        have ht2 := coulombGroup_inH2 t hw
        have hlap : laplacian (coulombGroup s w - coulombGroup t w) =
            laplacian (coulombGroup s w) - laplacian (coulombGroup t w) := by
          dsimp [laplacian]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [weakDeriv_sub (inH1_of_inH2 hs2) (inH1_of_inH2 ht2),
              weakDeriv_sub (inH1_weakDeriv_of_inH2 hs2 j) (inH1_weakDeriv_of_inH2 ht2 j)]
        rw [← coulombHam_coulombGroup s hw, ← coulombHam_coulombGroup t hw]
        dsimp [coulombHam]
        rw [hlap, coulombPot_sub (inH1_of_inH2 hs2) (inH1_of_inH2 ht2)]
        abel
      rw [hH_sub, Complex.ofReal_one, one_smul]
      have hre_le : (⟪coulombGroup s (coulombHam w) - coulombGroup t (coulombHam w) +
          (coulombGroup s w - coulombGroup t w), coulombGroup s w - coulombGroup t w⟫_ℂ).re ≤
          (‖coulombGroup s (coulombHam w) - coulombGroup t (coulombHam w)‖ +
            ‖coulombGroup s w - coulombGroup t w‖) * ‖coulombGroup s w - coulombGroup t w‖ := by
        refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      have hA : ‖coulombGroup s (coulombHam w) - coulombGroup t (coulombHam w)‖ ≤ 2 * ‖coulombHam w‖ := by
        calc ‖coulombGroup s (coulombHam w) - coulombGroup t (coulombHam w)‖
            ≤ ‖coulombGroup s (coulombHam w)‖ + ‖coulombGroup t (coulombHam w)‖ := norm_sub_le _ _
          _ = 2 * ‖coulombHam w‖ := by rw [(coulombGroup s).norm_map, (coulombGroup t).norm_map]; ring
      have hB : ‖coulombGroup s w - coulombGroup t w‖ < ε ^ 2 / (2 * (‖coulombHam w‖ + ‖w‖ + 1)) :=
        lt_of_lt_of_le (by have := h1 s hs; rwa [dist_eq_norm] at this) (min_le_right _ _)
      have hB2 : ‖coulombGroup s w - coulombGroup t w‖ ≤ 2 * ‖w‖ := by
        calc ‖coulombGroup s w - coulombGroup t w‖
            ≤ ‖coulombGroup s w‖ + ‖coulombGroup t w‖ := norm_sub_le _ _
          _ = 2 * ‖w‖ := by rw [(coulombGroup s).norm_map, (coulombGroup t).norm_map]; ring
      have hsum_bd : ‖coulombGroup s (coulombHam w) - coulombGroup t (coulombHam w)‖ +
          ‖coulombGroup s w - coulombGroup t w‖ < 2 * (‖coulombHam w‖ + ‖w‖ + 1) := by linarith
      have hden_pos : 0 < 2 * (‖coulombHam w‖ + ‖w‖ + 1) := by positivity
      have hmul : (‖coulombGroup s (coulombHam w) - coulombGroup t (coulombHam w)‖ +
          ‖coulombGroup s w - coulombGroup t w‖) * ‖coulombGroup s w - coulombGroup t w‖ <
          2 * (‖coulombHam w‖ + ‖w‖ + 1) * (ε ^ 2 / (2 * (‖coulombHam w‖ + ‖w‖ + 1))) := by
        by_cases h0 : ‖coulombGroup s w - coulombGroup t w‖ = 0
        · rw [h0, mul_zero]; positivity
        · exact mul_lt_mul'' hsum_bd hB (by positivity) (norm_nonneg _)
      rw [mul_div_cancel₀ _ (ne_of_gt hden_pos)] at hmul
      exact lt_of_le_of_lt hre_le hmul
    nlinarith [norm_nonneg ((⟨coulombGroup s w, coulombGroup_inH1 s (inH1_of_inH2 hw)⟩ : H1Space lam1) -
      (⟨coulombGroup t w, coulombGroup_inH1 t (inH1_of_inH2 hw)⟩ : H1Space lam1))]
  -- Extend from `C_c^∞ ⊆ H²` to all `u ∈ H¹` via `H¹` energy isometry
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨φ, hcd, hcs, hφ_u, hφ_d⟩ := exists_ccinfty_approx_H1 hu (by linarith : 0 < ε / 12)
  let φL := (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp φ
  have hφ_h2 : InH2 φL := inH2_of_ccinfty hcd hcs
  have hdiff_H1 : ‖(⟨φL - u, inH1_sub (inH1_of_inH2 hφ_h2) hu⟩ : H1Space lam1)‖ < ε / 3 := by
    have hsq : ‖(⟨φL - u, inH1_sub (inH1_of_inH2 hφ_h2) hu⟩ : H1Space lam1)‖ ^ 2 < (ε / 3) ^ 2 := by
      rw [h1_norm_sq_eq]
      have hup := coulombInner_upper 1 (inH1_sub (inH1_of_inH2 hφ_h2) hu)
      rw [gradNorm_sq] at hup
      have hwd : ∀ j : Fin 3, weakDeriv j (φL - u) = weakDeriv j φL - weakDeriv j u :=
        weakDeriv_sub (inH1_of_inH2 hφ_h2) hu
      simp_rw [hwd] at hup
      have hsum : (∑ j : Fin 3, ‖weakDeriv j φL - weakDeriv j u‖ ^ 2) ≤ 3 * (ε / 12) ^ 2 := by
        calc _ ≤ ∑ _j : Fin 3, (ε / 12) ^ 2 :=
              Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (le_of_lt (hφ_d j)) 2
          _ = 3 * (ε / 12) ^ 2 := by simp
      have h0 : ‖φL - u‖ ^ 2 ≤ (ε / 12) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hφ_u) 2
      change (coulombInner 1 (φL - u) (φL - u)).re < (ε / 3) ^ 2
      have : (coulombInner 1 (φL - u) (φL - u)).re ≤ 2 * (3 * (ε / 12) ^ 2) + 2 * (ε / 12) ^ 2 := by
        linarith
      nlinarith
    nlinarith [norm_nonneg (⟨φL - u, inH1_sub (inH1_of_inH2 hφ_h2) hu⟩ : H1Space lam1)]
  obtain ⟨δ, hδ, hφ_cont⟩ := Metric.continuous_iff.mp (hcont_H2 φL hφ_h2) t (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rw [dist_eq_norm]
  let Uu : ℝ → H1Space lam1 := fun r => ⟨coulombGroup r u, coulombGroup_inH1 r hu⟩
  let Uφ : ℝ → H1Space lam1 := fun r => ⟨coulombGroup r φL, coulombGroup_inH1 r (inH1_of_inH2 hφ_h2)⟩
  have hsp : Uu s - Uu t = ((Uu s - Uφ s) + (Uφ s - Uφ t)) + (Uφ t - Uu t) := by abel
  have hiso : ∀ r : ℝ, ‖Uφ r - Uu r‖ = ‖(⟨φL - u, inH1_sub (inH1_of_inH2 hφ_h2) hu⟩ : H1Space lam1)‖ := by
    intro r
    have hsq : ‖Uφ r - Uu r‖ ^ 2 = ‖(⟨φL - u, inH1_sub (inH1_of_inH2 hφ_h2) hu⟩ : H1Space lam1)‖ ^ 2 := by
      rw [h1_norm_sq_eq, h1_norm_sq_eq]
      change (coulombInner 1 (coulombGroup r φL - coulombGroup r u)
        (coulombGroup r φL - coulombGroup r u)).re = (coulombInner 1 (φL - u) (φL - u)).re
      rw [← map_sub, coulombGroup_energy r (inH1_sub (inH1_of_inH2 hφ_h2) hu)]
    nlinarith [norm_nonneg (Uφ r - Uu r),
      norm_nonneg (⟨φL - u, inH1_sub (inH1_of_inH2 hφ_h2) hu⟩ : H1Space lam1)]
  change ‖Uu s - Uu t‖ < ε
  rw [hsp]
  have h1 : ‖Uu s - Uφ s‖ < ε / 3 := by rw [norm_sub_rev, hiso s]; exact hdiff_H1
  have h3 : ‖Uφ t - Uu t‖ < ε / 3 := by rw [hiso t]; exact hdiff_H1
  have h2 : ‖Uφ s - Uφ t‖ < ε / 3 := by have := hφ_cont s hs; rwa [dist_eq_norm] at this
  linarith [norm_add_le (Uu s - Uφ s + (Uφ s - Uφ t)) (Uφ t - Uu t),
    norm_add_le (Uu s - Uφ s) (Uφ s - Uφ t)]

private lemma coulombGroup_continuous_momentum {u : L2R3} (hu : InH1 u) (j : Fin 3) :
    Continuous (fun t : ℝ => momentum j (coulombGroup t u)) := by
  have hc := coulombGroup_continuous_H1 hu
  rw [Metric.continuous_iff] at hc ⊢
  intro t ε hε
  obtain ⟨δ, hδ, h⟩ := hc t ε hε
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rw [dist_eq_norm]
  dsimp [momentum]
  rw [← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul,
      ← weakDeriv_sub (coulombGroup_inH1 s hu) (coulombGroup_inH1 t hu)]
  have hle := h1_weakDeriv_norm_le
    ((⟨coulombGroup s u, coulombGroup_inH1 s hu⟩ : H1Space lam1) -
      ⟨coulombGroup t u, coulombGroup_inH1 t hu⟩) j
  exact lt_of_le_of_lt hle (by have := h s hs; rwa [dist_eq_norm] at this)

private lemma coulombGroup_continuous_coulombForce {φ ψ : L2R3} (hφ : InH1 φ) (hψ : InH1 ψ) (j : Fin 3) :
    Continuous (fun s : ℝ => ∫ x : R3,
      conj ((coulombGroup s φ : R3 → ℂ) x) *
        (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (coulombGroup s ψ : R3 → ℂ) x)) := by
  have hc1 := coulombGroup_continuous_H1 hφ
  have hc2 := coulombGroup_continuous_H1 hψ
  let Mφ : ℝ := ‖(⟨φ, hφ⟩ : H1Space lam1)‖
  let Mψ : ℝ := ‖(⟨ψ, hψ⟩ : H1Space lam1)‖
  have hMφ : ∀ s : ℝ, gradNorm (coulombGroup s φ) ≤ Mφ := fun s => by
    have h1 := h1_gradNorm_le (⟨coulombGroup s φ, coulombGroup_inH1 s hφ⟩ : H1Space lam1)
    have h2 : ‖(⟨coulombGroup s φ, coulombGroup_inH1 s hφ⟩ : H1Space lam1)‖ = Mφ := by
      have hsq : ‖(⟨coulombGroup s φ, coulombGroup_inH1 s hφ⟩ : H1Space lam1)‖ ^ 2 = Mφ ^ 2 := by
        rw [h1_norm_sq_eq, h1_norm_sq_eq]
        exact congrArg Complex.re (coulombGroup_energy s hφ)
      nlinarith [norm_nonneg (⟨coulombGroup s φ, coulombGroup_inH1 s hφ⟩ : H1Space lam1),
        norm_nonneg (⟨φ, hφ⟩ : H1Space lam1)]
    linarith
  have hMψ : ∀ s : ℝ, gradNorm (coulombGroup s ψ) ≤ Mψ := fun s => by
    have h1 := h1_gradNorm_le (⟨coulombGroup s ψ, coulombGroup_inH1 s hψ⟩ : H1Space lam1)
    have h2 : ‖(⟨coulombGroup s ψ, coulombGroup_inH1 s hψ⟩ : H1Space lam1)‖ = Mψ := by
      have hsq : ‖(⟨coulombGroup s ψ, coulombGroup_inH1 s hψ⟩ : H1Space lam1)‖ ^ 2 = Mψ ^ 2 := by
        rw [h1_norm_sq_eq, h1_norm_sq_eq]
        exact congrArg Complex.re (coulombGroup_energy s hψ)
      nlinarith [norm_nonneg (⟨coulombGroup s ψ, coulombGroup_inH1 s hψ⟩ : H1Space lam1),
        norm_nonneg (⟨ψ, hψ⟩ : H1Space lam1)]
    linarith
  rw [Metric.continuous_iff]
  intro t ε hε
  have hden : 0 < 8 * (Mφ + Mψ + 1) := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuous_iff.mp hc1 t (ε / (8 * (Mφ + Mψ + 1))) (div_pos hε hden)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuous_iff.mp hc2 t (ε / (8 * (Mφ + Mψ + 1))) (div_pos hε hden)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs => ?_⟩
  rw [dist_eq_norm]
  have hbd := coulombForce_sub_bound (coulombGroup_inH1 s hφ) (coulombGroup_inH1 t hφ)
    (coulombGroup_inH1 s hψ) (coulombGroup_inH1 t hψ) j
  have hg1 : gradNorm (coulombGroup s φ - coulombGroup t φ) < ε / (8 * (Mφ + Mψ + 1)) := by
    have hle := h1_gradNorm_le
      ((⟨coulombGroup s φ, coulombGroup_inH1 s hφ⟩ : H1Space lam1) -
        ⟨coulombGroup t φ, coulombGroup_inH1 t hφ⟩)
    exact lt_of_le_of_lt hle (by have := h1 s (lt_of_lt_of_le hs (min_le_left _ _)); rwa [dist_eq_norm] at this)
  have hg2 : gradNorm (coulombGroup s ψ - coulombGroup t ψ) < ε / (8 * (Mφ + Mψ + 1)) := by
    have hle := h1_gradNorm_le
      ((⟨coulombGroup s ψ, coulombGroup_inH1 s hψ⟩ : H1Space lam1) -
        ⟨coulombGroup t ψ, coulombGroup_inH1 t hψ⟩)
    exact lt_of_le_of_lt hle (by have := h2 s (lt_of_lt_of_le hs (min_le_right _ _)); rwa [dist_eq_norm] at this)
  have hle1 : 4 * gradNorm (coulombGroup s φ - coulombGroup t φ) * gradNorm (coulombGroup s ψ) ≤
      4 * (ε / (8 * (Mφ + Mψ + 1))) * Mψ := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_of_lt hg1) (by norm_num)) (hMψ s)
      (gradNorm_nonneg _) (by positivity)
  have hle2 : 4 * gradNorm (coulombGroup t φ) * gradNorm (coulombGroup s ψ - coulombGroup t ψ) ≤
      4 * Mφ * (ε / (8 * (Mφ + Mψ + 1))) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hMφ t) (by norm_num)) (le_of_lt hg2)
      (gradNorm_nonneg _) (by positivity)
  have hsum_lt : 4 * (ε / (8 * (Mφ + Mψ + 1))) * Mψ + 4 * Mφ * (ε / (8 * (Mφ + Mψ + 1))) < ε := by
    have hEq : 4 * (ε / (8 * (Mφ + Mψ + 1))) * Mψ + 4 * Mφ * (ε / (8 * (Mφ + Mψ + 1))) =
        (4 * (Mφ + Mψ)) / (8 * (Mφ + Mψ + 1)) * ε := by ring
    rw [hEq]
    have hfrac : (4 * (Mφ + Mψ)) / (8 * (Mφ + Mψ + 1)) < 1 :=
      (div_lt_one hden).mpr (by linarith [norm_nonneg (⟨φ, hφ⟩ : H1Space lam1), norm_nonneg (⟨ψ, hψ⟩ : H1Space lam1)])
    linarith [mul_lt_mul_of_pos_right hfrac hε]
  linarith

/-! ### Module 6: Ehrenfest Integral Representation and Uniform Relative `p`-Boundedness -/

private lemma inner_neg_laplacian_momentum_symm {u v : L2R3} (hu : InH2 u) (hv : InH2 v) (j : Fin 3) :
    ⟪-laplacian u, momentum j v⟫_ℂ = ⟪momentum j u, -laplacian v⟫_ℂ := by
  have hmu : InH1 (momentum j u) := inH1_smul _ (inH1_weakDeriv_of_inH2 hu j)
  have hmv : InH1 (momentum j v) := inH1_smul _ (inH1_weakDeriv_of_inH2 hv j)
  rw [inner_neg_laplacian_eq hu hmv]
  have hstep : ∀ k : Fin 3,
      ⟪weakDeriv k u, weakDeriv k (momentum j v)⟫_ℂ = ⟪weakDeriv k (momentum j u), weakDeriv k v⟫_ℂ := by
    intro k
    have hw1 : weakDeriv k (momentum j v) = momentum j (weakDeriv k v) := by
      dsimp [momentum]
      rw [weakDeriv_smul _ (inH1_weakDeriv_of_inH2 hv j), weakDeriv_comm_of_inH2 hv j k]
    have hw2 : weakDeriv k (momentum j u) = momentum j (weakDeriv k u) := by
      dsimp [momentum]
      rw [weakDeriv_smul _ (inH1_weakDeriv_of_inH2 hu j), weakDeriv_comm_of_inH2 hu j k]
    rw [hw1, hw2, inner_momentum_symm (inH1_weakDeriv_of_inH2 hu k) (inH1_weakDeriv_of_inH2 hv k) j]
  simp_rw [hstep]
  have hconj : (∑ k : Fin 3, ⟪weakDeriv k (momentum j u), weakDeriv k v⟫_ℂ) =
      conj (∑ k : Fin 3, ⟪weakDeriv k v, weakDeriv k (momentum j u)⟫_ℂ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => (inner_conj_symm _ _).symm
  rw [hconj, ← inner_neg_laplacian_eq hv hmu, inner_conj_symm]

private lemma coulombHam_momentum_comm {u v : L2R3} (hu : InH2 u) (hv : InH2 v) (j : Fin 3) :
    Complex.I * ⟪coulombHam u, momentum j v⟫_ℂ - Complex.I * ⟪momentum j u, coulombHam v⟫_ℂ =
      ∫ x : R3, conj ((u : R3 → ℂ) x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (v : R3 → ℂ) x) := by
  dsimp [coulombHam]
  rw [inner_add_left, inner_add_right, inner_neg_laplacian_momentum_symm hu hv j]
  have hcancel : Complex.I * (⟪momentum j u, -laplacian v⟫_ℂ + ⟪coulombPot u, momentum j v⟫_ℂ) -
      Complex.I * (⟪momentum j u, -laplacian v⟫_ℂ + ⟪momentum j u, coulombPot v⟫_ℂ) =
      Complex.I * ⟪coulombPot u, momentum j v⟫_ℂ - Complex.I * ⟪momentum j u, coulombPot v⟫_ℂ := by ring
  rw [hcancel]
  dsimp [momentum]
  rw [inner_smul_right, inner_smul_left]
  simp only [map_neg, Complex.conj_I, neg_neg]
  have hI : Complex.I * (-Complex.I * ⟪coulombPot u, weakDeriv j v⟫_ℂ) -
      Complex.I * (Complex.I * ⟪weakDeriv j u, coulombPot v⟫_ℂ) =
      ⟪coulombPot u, weakDeriv j v⟫_ℂ + ⟪weakDeriv j u, coulombPot v⟫_ℂ := by
    have hsq : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-⟪coulombPot u, weakDeriv j v⟫_ℂ - ⟪weakDeriv j u, coulombPot v⟫_ℂ) * hsq
  rw [hI]
  exact coulomb_ibp_inH1 (inH1_of_inH2 hu) (inH1_of_inH2 hv) j

private lemma ehrenfest_hasDerivAt_inH2 {φ ψ : L2R3} (hφ : InH2 φ) (hψ : InH2 ψ) (j : Fin 3) (s : ℝ) :
    HasDerivAt (fun r : ℝ => ⟪coulombGroup r φ, momentum j (coulombGroup r ψ)⟫_ℂ)
      (∫ x : R3, conj ((coulombGroup s φ : R3 → ℂ) x) *
        (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (coulombGroup s ψ : R3 → ℂ) x)) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hdφ : Tendsto (fun r => slope (fun r => coulombGroup r φ) s r) (𝓝[≠] s)
      (𝓝 ((-Complex.I) • coulombHam (coulombGroup s φ))) :=
    hasDerivAt_iff_tendsto_slope.mp (coulombGroup_hasDerivAt hφ s)
  have hdψ : Tendsto (fun r => slope (fun r => coulombGroup r ψ) s r) (𝓝[≠] s)
      (𝓝 ((-Complex.I) • coulombHam (coulombGroup s ψ))) :=
    hasDerivAt_iff_tendsto_slope.mp (coulombGroup_hasDerivAt hψ s)
  have hcont_pψ : Tendsto (fun r => momentum j (coulombGroup r ψ)) (𝓝[≠] s)
      (𝓝 (momentum j (coulombGroup s ψ))) :=
    (coulombGroup_continuous_momentum (inH1_of_inH2 hψ) j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r => ⟪slope (fun r => coulombGroup r φ) s r, momentum j (coulombGroup r ψ)⟫_ℂ +
      ⟪momentum j (coulombGroup s φ), slope (fun r => coulombGroup r ψ) s r⟫_ℂ) (𝓝[≠] s)
      (𝓝 (⟪(-Complex.I) • coulombHam (coulombGroup s φ), momentum j (coulombGroup s ψ)⟫_ℂ +
        ⟪momentum j (coulombGroup s φ), (-Complex.I) • coulombHam (coulombGroup s ψ)⟫_ℂ)) :=
    (hdφ.inner hcont_pψ).add (tendsto_const_nhds.inner hdψ)
  have hval : ⟪(-Complex.I) • coulombHam (coulombGroup s φ), momentum j (coulombGroup s ψ)⟫_ℂ +
      ⟪momentum j (coulombGroup s φ), (-Complex.I) • coulombHam (coulombGroup s ψ)⟫_ℂ =
      ∫ x : R3, conj ((coulombGroup s φ : R3 → ℂ) x) *
        (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (coulombGroup s ψ : R3 → ℂ) x) := by
    rw [inner_smul_left, inner_smul_right]
    simp only [map_neg, Complex.conj_I, neg_neg]
    have hEq : Complex.I * ⟪coulombHam (coulombGroup s φ), momentum j (coulombGroup s ψ)⟫_ℂ +
        -Complex.I * ⟪momentum j (coulombGroup s φ), coulombHam (coulombGroup s ψ)⟫_ℂ =
        Complex.I * ⟪coulombHam (coulombGroup s φ), momentum j (coulombGroup s ψ)⟫_ℂ -
        Complex.I * ⟪momentum j (coulombGroup s φ), coulombHam (coulombGroup s ψ)⟫_ℂ := by ring
    rw [hEq]
    exact coulombHam_momentum_comm (coulombGroup_inH2 s hφ) (coulombGroup_inH2 s hψ) j
  rw [hval] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun r _ => ?_)
  simp only [slope_def_module]
  have hsm : ∀ (c : ℝ) (u v : L2R3), ⟪c • u, v⟫_ℂ = c • ⟪u, v⟫_ℂ := fun c u v => by
    rw [← algebraMap_smul ℂ c u, inner_smul_left]
    change conj (c : ℂ) * ⟪u, v⟫_ℂ = c • ⟪u, v⟫_ℂ
    rw [Complex.conj_ofReal, Complex.real_smul]
  have hsm' : ∀ (c : ℝ) (u v : L2R3), ⟪u, c • v⟫_ℂ = c • ⟪u, v⟫_ℂ := fun c u v => by
    rw [← algebraMap_smul ℂ c v, inner_smul_right]
    change (c : ℂ) * ⟪u, v⟫_ℂ = c • ⟪u, v⟫_ℂ
    rw [Complex.real_smul]
  rw [hsm, hsm', ← smul_add, inner_sub_left, inner_sub_right]
  congr 1
  have hsymm_r := inner_momentum_symm (coulombGroup_inH1 s (inH1_of_inH2 hφ))
    (coulombGroup_inH1 r (inH1_of_inH2 hψ)) j
  have hsymm_s := inner_momentum_symm (coulombGroup_inH1 s (inH1_of_inH2 hφ))
    (coulombGroup_inH1 s (inH1_of_inH2 hψ)) j
  rw [hsymm_r, hsymm_s]
  ring

private lemma ehrenfest_inH2 {φ ψ : L2R3} (hφ : InH2 φ) (hψ : InH2 ψ) (t : ℝ) (j : Fin 3) :
    ⟪φ, coulombGroup (-t) (momentum j (coulombGroup t ψ)) - momentum j ψ⟫_ℂ =
      ∫ s in (0 : ℝ)..t,
        ∫ x : R3, conj ((coulombGroup s φ : R3 → ℂ) x) *
          (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (coulombGroup s ψ : R3 → ℂ) x) := by
  have hcont := coulombGroup_continuous_coulombForce (inH1_of_inH2 hφ) (inH1_of_inH2 hψ) j
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => ehrenfest_hasDerivAt_inH2 hφ hψ j s) (hcont.intervalIntegrable 0 t)
  rw [hftc, coulombGroup_zero]
  change ⟪φ, coulombGroup (-t) (momentum j (coulombGroup t ψ)) - momentum j ψ⟫_ℂ =
      ⟪coulombGroup t φ, momentum j (coulombGroup t ψ)⟫_ℂ - ⟪φ, momentum j ψ⟫_ℂ
  rw [inner_sub_right]
  have hunit : ⟪φ, coulombGroup (-t) (momentum j (coulombGroup t ψ))⟫_ℂ =
      ⟪coulombGroup t φ, momentum j (coulombGroup t ψ)⟫_ℂ := by
    rw [← (coulombGroup t).inner_map_map, ← coulombGroup_add, add_neg_cancel, coulombGroup_zero]
    rfl
  rw [hunit]

private lemma ehrenfest_inH1 {φ ψ : L2R3} (hφ : InH1 φ) (hψ : InH1 ψ) (t : ℝ) (j : Fin 3) :
    ⟪φ, coulombGroup (-t) (momentum j (coulombGroup t ψ)) - momentum j ψ⟫_ℂ =
      ∫ s in (0 : ℝ)..t,
        ∫ x : R3, conj ((coulombGroup s φ : R3 → ℂ) x) *
          (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (coulombGroup s ψ : R3 → ℂ) x) := by
  have hex_seq : ∀ {u : L2R3} (hu : InH1 u),
      ∃ seq : ℕ → H1Space lam1, (∀ n, InH2 (seq n).val) ∧ Tendsto seq atTop (𝓝 ⟨u, hu⟩) := by
    intro u hu
    have hex : ∀ n : ℕ, ∃ (f : R3 → ℂ) (hcd : ContDiff ℝ (⊤ : ℕ∞) f) (hcs : HasCompactSupport f),
        let fL := (memLp_of_continuous_hasCompactSupport hcd.continuous hcs).toLp f
        ‖fL - u‖ < ((n : ℝ) + 1)⁻¹ ∧ ∀ k : Fin 3, ‖weakDeriv k fL - weakDeriv k u‖ < ((n : ℝ) + 1)⁻¹ :=
      fun n => exists_ccinfty_approx_H1 hu (by positivity)
    choose f hcd hcs hcu hcd' using hex
    refine ⟨fun n => ⟨(memLp_of_continuous_hasCompactSupport (hcd n).continuous (hcs n)).toLp (f n),
      inH1_of_ccinfty (hcd n) (hcs n)⟩, fun n => inH2_of_ccinfty (hcd n) (hcs n), ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    let fL := (memLp_of_continuous_hasCompactSupport (hcd n).continuous (hcs n)).toLp (f n)
    have hsq : ‖(⟨fL, inH1_of_ccinfty (hcd n) (hcs n)⟩ : H1Space lam1) - ⟨u, hu⟩‖ ^ 2 < ε ^ 2 := by
      rw [h1_norm_sq_eq]
      have hup := coulombInner_upper 1 (inH1_sub (inH1_of_ccinfty (hcd n) (hcs n)) hu)
      rw [gradNorm_sq] at hup
      change (coulombInner 1 (fL - u) (fL - u)).re ≤
        2 * (∑ k : Fin 3, ‖weakDeriv k (fL - u)‖ ^ 2) + (1 + 1) * ‖fL - u‖ ^ 2 at hup
      have hwd : ∀ k : Fin 3, weakDeriv k (fL - u) = weakDeriv k fL - weakDeriv k u :=
        weakDeriv_sub (inH1_of_ccinfty (hcd n) (hcs n)) hu
      simp_rw [hwd] at hup
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hinv : ((n : ℝ) + 1)⁻¹ < ε / 4 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have := (div_lt_iff₀ hε).mp (by linarith : 4 / ε < (n : ℝ) + 1)
        rw [inv_lt_iff_one_lt_mul₀ hpos]; linarith
      have hsum : (∑ k : Fin 3, ‖weakDeriv k fL - weakDeriv k u‖ ^ 2) ≤ 3 * (ε / 4) ^ 2 := by
        calc _ ≤ ∑ _k : Fin 3, (ε / 4) ^ 2 :=
              Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (le_of_lt ((hcd' n k).trans hinv)) 2
          _ = 3 * (ε / 4) ^ 2 := by simp
      have h0 : ‖fL - u‖ ^ 2 ≤ (ε / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt ((hcu n).trans hinv)) 2
      change (coulombInner 1 (fL - u) (fL - u)).re < ε ^ 2
      have : (coulombInner 1 (fL - u) (fL - u)).re ≤ 2 * (3 * (ε / 4) ^ 2) + 2 * (ε / 4) ^ 2 := by linarith
      nlinarith
    nlinarith [norm_nonneg ((⟨fL, inH1_of_ccinfty (hcd n) (hcs n)⟩ : H1Space lam1) - ⟨u, hu⟩)]
  obtain ⟨φs, hφs_h2, hφs_lim⟩ := hex_seq hφ
  obtain ⟨ψs, hψs_h2, hψs_lim⟩ := hex_seq hψ
  have heq_n : ∀ n : ℕ,
      ⟪(φs n).val, coulombGroup (-t) (momentum j (coulombGroup t (ψs n).val)) - momentum j (ψs n).val⟫_ℂ =
        ∫ s in (0 : ℝ)..t,
          ∫ x : R3, conj ((coulombGroup s (φs n).val : R3 → ℂ) x) *
            (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (coulombGroup s (ψs n).val : R3 → ℂ) x) :=
    fun n => ehrenfest_inH2 (hφs_h2 n) (hψs_h2 n) t j
  have hval_tendsto : ∀ {seq : ℕ → H1Space lam1} {u : H1Space lam1},
      Tendsto seq atTop (𝓝 u) → Tendsto (fun n => (seq n).val) atTop (𝓝 u.val) := by
    intro seq u hseq
    rw [Metric.tendsto_atTop] at hseq ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hseq ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hle := h1_val_norm_le (seq n - u)
    have h1 : (Real.sqrt lam1.1)⁻¹ = 1 := by simp [lam1]
    rw [h1, one_mul] at hle
    exact lt_of_le_of_lt hle (by have := hN n hn; rwa [dist_eq_norm] at this)
  have hmom_tendsto : ∀ {seq : ℕ → H1Space lam1} {u : H1Space lam1} (r : ℝ),
      Tendsto seq atTop (𝓝 u) →
        Tendsto (fun n => momentum j (coulombGroup r (seq n).val)) atTop
          (𝓝 (momentum j (coulombGroup r u.val))) := by
    intro seq u r hseq
    rw [Metric.tendsto_atTop] at hseq ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hseq ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    dsimp [momentum]
    rw [← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul,
        ← weakDeriv_sub (coulombGroup_inH1 r (seq n).h1) (coulombGroup_inH1 r u.h1),
        ← map_sub]
    have hle := h1_weakDeriv_norm_le
      (⟨coulombGroup r ((seq n).val - u.val), coulombGroup_inH1 r (inH1_sub (seq n).h1 u.h1)⟩ : H1Space lam1) j
    have hiso : ‖(⟨coulombGroup r ((seq n).val - u.val),
        coulombGroup_inH1 r (inH1_sub (seq n).h1 u.h1)⟩ : H1Space lam1)‖ = ‖seq n - u‖ := by
      have hsq : ‖(⟨coulombGroup r ((seq n).val - u.val),
          coulombGroup_inH1 r (inH1_sub (seq n).h1 u.h1)⟩ : H1Space lam1)‖ ^ 2 = ‖seq n - u‖ ^ 2 := by
        rw [h1_norm_sq_eq, h1_norm_sq_eq]
        exact congrArg Complex.re (coulombGroup_energy r (inH1_sub (seq n).h1 u.h1))
      nlinarith [norm_nonneg (⟨coulombGroup r ((seq n).val - u.val),
        coulombGroup_inH1 r (inH1_sub (seq n).h1 u.h1)⟩ : H1Space lam1), norm_nonneg (seq n - u)]
    rw [hiso] at hle
    exact lt_of_le_of_lt hle (by have := hN n hn; rwa [dist_eq_norm] at this)
  have hL_tendsto : Tendsto (fun n =>
      ⟪(φs n).val, coulombGroup (-t) (momentum j (coulombGroup t (ψs n).val)) - momentum j (ψs n).val⟫_ℂ)
      atTop (𝓝 ⟪φ, coulombGroup (-t) (momentum j (coulombGroup t ψ)) - momentum j ψ⟫_ℂ) := by
    have h1 := hval_tendsto hφs_lim
    have h2 := ((coulombGroup (-t)).continuous.tendsto _).comp (hmom_tendsto t hψs_lim)
    have h3 : Tendsto (fun n => momentum j (ψs n).val) atTop (𝓝 (momentum j ψ)) := by
      simpa [coulombGroup_zero] using hmom_tendsto 0 hψs_lim
    exact h1.inner (h2.sub h3)
  have hR_tendsto : Tendsto (fun n => ∫ s in (0 : ℝ)..t,
      ∫ x : R3, conj ((coulombGroup s (φs n).val : R3 → ℂ) x) *
        (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (coulombGroup s (ψs n).val : R3 → ℂ) x))
      atTop (𝓝 (∫ s in (0 : ℝ)..t,
        ∫ x : R3, conj ((coulombGroup s φ : R3 → ℂ) x) *
          (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (coulombGroup s ψ : R3 → ℂ) x))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Mφ : ℝ := ‖(⟨φ, hφ⟩ : H1Space lam1)‖
    let Mψ : ℝ := ‖(⟨ψ, hψ⟩ : H1Space lam1)‖
    let C : ℝ := 8 * (|t| + 1) * (Mφ + Mψ + 2)
    have hC_pos : 0 < C := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hφs_lim (min 1 (ε / C)) (lt_min one_pos (div_pos hε hC_pos))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hψs_lim (min 1 (ε / C)) (lt_min one_pos (div_pos hε hC_pos))
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hcn := coulombGroup_continuous_coulombForce (φs n).h1 (ψs n).h1 j
    have hc0 := coulombGroup_continuous_coulombForce hφ hψ j
    rw [← intervalIntegral.integral_sub (hcn.intervalIntegrable 0 t) (hc0.intervalIntegrable 0 t)]
    have hφ_err : ‖φs n - ⟨φ, hφ⟩‖ < min 1 (ε / C) := by
      have := hN₁ n (le_of_max_le_left hn); rwa [dist_eq_norm] at this
    have hψ_err : ‖ψs n - ⟨ψ, hψ⟩‖ < min 1 (ε / C) := by
      have := hN₂ n (le_of_max_le_right hn); rwa [dist_eq_norm] at this
    have hgrad_iso : ∀ (s : ℝ) (w : H1Space lam1), gradNorm (coulombGroup s w.val) ≤ ‖w‖ := fun s w => by
      have h1 := h1_gradNorm_le (⟨coulombGroup s w.val, coulombGroup_inH1 s w.h1⟩ : H1Space lam1)
      have h2 : ‖(⟨coulombGroup s w.val, coulombGroup_inH1 s w.h1⟩ : H1Space lam1)‖ = ‖w‖ := by
        have hsq : ‖(⟨coulombGroup s w.val, coulombGroup_inH1 s w.h1⟩ : H1Space lam1)‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [h1_norm_sq_eq, h1_norm_sq_eq]
          exact congrArg Complex.re (coulombGroup_energy s w.h1)
        nlinarith [norm_nonneg (⟨coulombGroup s w.val, coulombGroup_inH1 s w.h1⟩ : H1Space lam1), norm_nonneg w]
      linarith
    have hpt : ∀ s : ℝ,
        ‖(∫ x : R3, conj ((coulombGroup s (φs n).val : R3 → ℂ) x) *
            (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (coulombGroup s (ψs n).val : R3 → ℂ) x)) -
          (∫ x : R3, conj ((coulombGroup s φ : R3 → ℂ) x) *
            (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (coulombGroup s ψ : R3 → ℂ) x))‖ ≤
        4 * (ε / C) * (Mφ + Mψ + 1) := by
      intro s
      have hbd := coulombForce_sub_bound (coulombGroup_inH1 s (φs n).h1) (coulombGroup_inH1 s hφ)
        (coulombGroup_inH1 s (ψs n).h1) (coulombGroup_inH1 s hψ) j
      have hsub1 : gradNorm (coulombGroup s (φs n).val - coulombGroup s φ) ≤ ε / C := by
        rw [← map_sub]
        have h := hgrad_iso s (φs n - ⟨φ, hφ⟩)
        rw [h1_sub_val] at h
        exact h.trans (le_of_lt (lt_of_lt_of_le hφ_err (min_le_right _ _)))
      have hsub2 : gradNorm (coulombGroup s (ψs n).val - coulombGroup s ψ) ≤ ε / C := by
        rw [← map_sub]
        have h := hgrad_iso s (ψs n - ⟨ψ, hψ⟩)
        rw [h1_sub_val] at h
        exact h.trans (le_of_lt (lt_of_lt_of_le hψ_err (min_le_right _ _)))
      have h2 : gradNorm (coulombGroup s (ψs n).val) ≤ Mψ + 1 := by
        have hψn_norm : ‖ψs n‖ ≤ Mψ + 1 := by
          have htr : ‖ψs n‖ ≤ ‖ψs n - ⟨ψ, hψ⟩‖ + Mψ := by
            calc ‖ψs n‖ = ‖(ψs n - ⟨ψ, hψ⟩) + ⟨ψ, hψ⟩‖ := by abel_nf
              _ ≤ ‖ψs n - ⟨ψ, hψ⟩‖ + Mψ := norm_add_le _ _
          linarith [lt_of_lt_of_le hψ_err (min_le_left _ _)]
        exact (hgrad_iso s (ψs n)).trans hψn_norm
      have h3 : gradNorm (coulombGroup s φ) ≤ Mφ := hgrad_iso s ⟨φ, hφ⟩
      have ha : 4 * gradNorm (coulombGroup s (φs n).val - coulombGroup s φ) * gradNorm (coulombGroup s (ψs n).val) ≤
          4 * (ε / C) * (Mψ + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsub1 (by norm_num)) h2 (gradNorm_nonneg _) (by positivity)
      have hb : 4 * gradNorm (coulombGroup s φ) * gradNorm (coulombGroup s (ψs n).val - coulombGroup s ψ) ≤
          4 * Mφ * (ε / C) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) hsub2 (gradNorm_nonneg _) (by positivity)
      linarith
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := 4 * (ε / C) * (Mφ + Mψ + 1)) (fun s _ => hpt s)
    rw [sub_zero] at hnorm_le
    have hlt_eps : 4 * (ε / C) * (Mφ + Mψ + 1) * |t| < ε := by
      have hEq : 4 * (ε / C) * (Mφ + Mψ + 1) * |t| =
          (4 * |t| * (Mφ + Mψ + 1)) / C * ε := by ring
      rw [hEq]
      have hfrac : (4 * |t| * (Mφ + Mψ + 1)) / C < 1 := by
        rw [div_lt_one hC_pos]
        dsimp [C]
        nlinarith [abs_nonneg t, norm_nonneg (⟨φ, hφ⟩ : H1Space lam1), norm_nonneg (⟨ψ, hψ⟩ : H1Space lam1)]
      linarith [mul_lt_mul_of_pos_right hfrac hε]
    exact lt_of_le_of_lt hnorm_le hlt_eps
  simp_rw [heq_n] at hL_tendsto
  exact tendsto_nhds_unique hL_tendsto hR_tendsto

private lemma relative_p_bound (t : ℝ) (j : Fin 3) {ψ : L2R3} (hψ : InH1 ψ) :
    ‖coulombGroup (-t) (momentum j (coulombGroup t ψ)) - momentum j ψ‖ ≤
      (Real.sqrt 2 + 1) * momentumNorm ψ + 1 * ‖ψ‖ := by
  have h1 : ‖coulombGroup (-t) (momentum j (coulombGroup t ψ))‖ = ‖weakDeriv j (coulombGroup t ψ)‖ := by
    rw [(coulombGroup (-t)).norm_map]; dsimp [momentum]; rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have h2 : ‖momentum j ψ‖ = ‖weakDeriv j ψ‖ := by
    dsimp [momentum]; rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hle_grad_t : ‖weakDeriv j (coulombGroup t ψ)‖ ≤ gradNorm (coulombGroup t ψ) := by
    have hsq : ‖weakDeriv j (coulombGroup t ψ)‖ ^ 2 ≤ gradNorm (coulombGroup t ψ) ^ 2 := by
      rw [gradNorm_sq]
      exact Finset.single_le_sum (f := fun k => ‖weakDeriv k (coulombGroup t ψ)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith [norm_nonneg (weakDeriv j (coulombGroup t ψ)), gradNorm_nonneg (coulombGroup t ψ)]
  have hle_grad_0 : ‖weakDeriv j ψ‖ ≤ gradNorm ψ := by
    have hsq : ‖weakDeriv j ψ‖ ^ 2 ≤ gradNorm ψ ^ 2 := by
      rw [gradNorm_sq]
      exact Finset.single_le_sum (f := fun k => ‖weakDeriv k ψ‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith [norm_nonneg (weakDeriv j ψ), gradNorm_nonneg ψ]
  have hgrad_t : gradNorm (coulombGroup t ψ) ≤ Real.sqrt 2 * gradNorm ψ + ‖ψ‖ := by
    have hsq := coulombGroup_gradNorm_sq_le t hψ
    have hsq2 : (Real.sqrt 2 * gradNorm ψ + ‖ψ‖) ^ 2 =
        2 * gradNorm ψ ^ 2 + ‖ψ‖ ^ 2 + 2 * Real.sqrt 2 * gradNorm ψ * ‖ψ‖ := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hnn : 0 ≤ 2 * Real.sqrt 2 * gradNorm ψ * ‖ψ‖ :=
      mul_nonneg (mul_nonneg (by positivity) (gradNorm_nonneg ψ)) (norm_nonneg ψ)
    have hnn_sum : 0 ≤ Real.sqrt 2 * gradNorm ψ + ‖ψ‖ :=
      add_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (gradNorm_nonneg ψ)) (norm_nonneg ψ)
    nlinarith [gradNorm_nonneg (coulombGroup t ψ), hnn, hnn_sum, hsq, hsq2]
  have htri := norm_sub_le (coulombGroup (-t) (momentum j (coulombGroup t ψ))) (momentum j ψ)
  rw [h1, h2] at htri
  rw [momentumNorm_eq_gradNorm]
  linarith

end H1Hilbert

private theorem main_proof : type_of% @OMA.S_mo_487077.main := by
  refine ⟨⟨coulombGroup, generatesCoulombGroup_coulombGroup⟩, ?_⟩
  intro U hU
  have hU_eq : U = coulombGroup := funext (coulombGroup_unique U hU)
  subst hU_eq
  refine ⟨fun t _ hψ => coulombGroup_inH1 t hψ, ?_, ?_⟩
  · intro t j φ ψ hφ hψ
    exact ⟨fun s => integrable_coulombForce (coulombGroup_inH1 s hφ) (coulombGroup_inH1 s hψ) j,
      ehrenfest_inH1 hφ hψ t j⟩
  · refine ⟨Real.sqrt 2 + 1, 1, by positivity, by norm_num, fun t j ψ hψ => relative_p_bound t j hψ⟩

end OMA.P_mo_487077

theorem OMA.solution : type_of% @OMA.S_mo_487077.main :=
  OMA.P_mo_487077.main_proof

