import OMAStatements.S_mo_473417

open Function Filter MeasureTheory Set Topology
open scoped ContDiff Manifold Interval ENNReal Pointwise

namespace MO473417

open OMA.S_mo_473417
noncomputable section

universe u

-- The fundamental theorem of calculus gives a smooth factorization through
-- the coordinate differences, by averaging the ordinary derivative on a segment.
private def firstVariableDerivative {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E × ℝ → F) (p : E × ℝ) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)

private theorem contDiff_firstVariableDerivative {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (firstVariableDerivative f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_comp contDiff_const

private theorem hasFDerivAt_interval {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, f (y, t))
      (∫ t in (0 : ℝ)..1, firstVariableDerivative f (x, t)) x := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hc (y : E) : Continuous (fun t : ℝ => f (y, t)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hc' := (contDiff_firstVariableDerivative hf).continuous
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x (1 : ℝ)).prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := 1))).bddAbove_image hc'.norm.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (F' := fun y t => firstVariableDerivative f (y, t)) (bound := fun _ => C)
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (hc y).aestronglyMeasurable)
    ((hc x).intervalIntegrable _ _)
    ((hc'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun t ht y hy => ?_) (intervalIntegrable_const)
    (ae_of_all _ fun t _ y _ => ?_)
  · exact hC (mem_image_of_mem _ ⟨Metric.ball_subset_closedBall hy, uIoc_subset_uIcc ht⟩)
  · have h := (hf.differentiable (by simp) (y, t)).hasFDerivAt
    exact h.comp y (show HasFDerivAt (fun z : E => (z, t)) (ContinuousLinearMap.inl ℝ E ℝ) y by
      simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))

private theorem contDiff_interval_nat (n : ℕ) {E F : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ n (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) := by
  induction n generalizing F with
  | zero =>
    exact contDiff_zero.mpr
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun (x : E) (t : ℝ) => f (x, t)) hf.continuous 0 1)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_interval hf x).differentiableAt, by simp, ?_⟩
    have he := fun x => (hasFDerivAt_interval hf x).fderiv
    rw [funext he]
    exact ih (contDiff_firstVariableDerivative hf)

private theorem contDiff_interval {E F : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) :=
  contDiff_infty.mpr fun n => contDiff_interval_nat n hf

private def averagedDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x y : E) : E →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • (y - x))

private theorem contDiff_averagedDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) :
    ContDiff ℝ ∞ (averagedDerivative f x) := by
  apply contDiff_interval (f := fun p : E × ℝ => fderiv ℝ f (x + p.2 • (p.1 - x)))
  exact (contDiff_infty_iff_fderiv.mp hf).2.comp (by fun_prop)

private theorem averagedDerivative_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x y : E) :
    averagedDerivative f x y (y - x) = f y - f x := by
  have hc : Continuous (fun t : ℝ => fderiv ℝ f (x + t • (y - x))) :=
    (contDiff_infty_iff_fderiv.mp hf).2.continuous.comp (by fun_prop)
  have hderiv (t : ℝ) : HasDerivAt (fun r : ℝ => f (x + r • (y - x)))
      (fderiv ℝ f (x + t • (y - x)) (y - x)) t := by
    apply (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  change (ContinuousLinearMap.apply ℝ ℝ (y - x))
    (∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • (y - x))) = _
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hc.intervalIntegrable _ _)]
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (((ContinuousLinearMap.apply ℝ ℝ (y - x)).continuous.comp hc).intervalIntegrable 0 1)

section Geometry

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord d) M]
    [IsManifold 𝓘(ℝ, Coord d) ∞ M] [T2Space M] [SecondCountableTopology M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def chartDerivative (c : M) (f : M → F) (z : Coord d) : Coord d →L[ℝ] F :=
  fderiv ℝ (f ∘ (chartAt (Coord d) c).symm) z

omit [T2Space M] [SecondCountableTopology M] in
private theorem chartDerivative_smooth {f : M → F}
    (hf : ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, F) ∞ f) (c : M) :
    ContDiffOn ℝ ∞ (chartDerivative c f) (chartAt (Coord d) c).target := by
  have hg := (hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, Coord d)) (x := c))).contDiffOn
  refine fun z hz => ?_
  have hnh := (chartAt (Coord d) c).open_target.mem_nhds hz
  exact ((hg z hz).contDiffAt hnh).fderiv_right (by simp) |>.contDiffWithinAt

omit [T2Space M] [SecondCountableTopology M] in
private theorem chartDerivative_mfderiv {f : M → F}
    (hf : ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, F) ∞ f) {c x : M}
    (hx : x ∈ (chartAt (Coord d) c).source) :
    (chartDerivative c f (chartAt (Coord d) c x)).comp
      (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) (chartAt (Coord d) c) x) =
      mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, F) f x := by
  let e := chartAt (Coord d) c
  have hg := (hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, Coord d)) (x := c)))
  have hg' := (hg _ (e.map_source hx)).contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have he := (contMDiffOn_chart (I := 𝓘(ℝ, Coord d)) (n := ∞) (x := c) x hx).contMDiffAt
    (e.open_source.mem_nhds hx)
  have hcomp := mfderiv_comp x (hg'.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hcomp
  refine hcomp.symm.trans ?_
  apply Filter.EventuallyEq.mfderiv_eq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact congrArg f (e.left_inv hy)

private def chartDerivativeRange (f : M → F) (c : M) : Set F :=
  (fun p : Coord d × Coord d => chartDerivative c f p.1 p.2) ''
    ((chartAt (Coord d) c).target ×ˢ univ)

omit [T2Space M] [SecondCountableTopology M] in
private theorem chartDerivativeRange_dim {f : M → F}
    (hf : ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, F) ∞ f) (c : M) :
    dimH (chartDerivativeRange (d := d) f c) ≤ (2 * d : ℕ) := by
  let U := (chartAt (Coord d) c).target ×ˢ (univ : Set (Coord d))
  have hU : IsOpen U := (chartAt (Coord d) c).open_target.prod isOpen_univ
  have h : ContDiffOn ℝ 1 (fun p : Coord d × Coord d => chartDerivative c f p.1 p.2) U :=
    (((chartDerivative_smooth hf c).of_le (by simp)).comp contDiff_fst.contDiffOn
      fun _ hp => hp.1).clm_apply contDiff_snd.contDiffOn
  calc
    _ ≤ dimH U := dimH_image_le_of_locally_lipschitzOn fun p hp => by
      obtain ⟨C, t, ht, hCt⟩ := ((h p hp).contDiffAt (hU.mem_nhds hp)).exists_lipschitzOnWith
      exact ⟨C, t, nhdsWithin_le_nhds ht, hCt⟩
    _ ≤ dimH (univ : Set (Coord d × Coord d)) := dimH_mono (subset_univ _)
    _ = (2 * d : ℕ) := by
      rw [Real.dimH_univ_eq_finrank, Module.finrank_prod]
      simp [Coord, two_mul]

-- The image of each chart derivative has Hausdorff dimension at most twice the
-- model dimension. A projection along a line outside all these images preserves rank.
private theorem reduceTarget {k : ℕ} (hk : 2 * d < k + 1)
    {f : M → EuclideanSpace ℝ (Fin (k + 1))}
    (hf : ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞ f) :
    ∃ L : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k),
      ∀ x : M, Injective (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord (k + 1)) f x) →
        Injective (L.comp (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord (k + 1)) f x)) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Coord d) M
  obtain ⟨C, hCc, hC⟩ := countable_cover_nhds_of_sigmaCompact
    (fun c : M => chart_source_mem_nhds (Coord d) c)
  let bad := {0} ∪ ⋃ c ∈ C, chartDerivativeRange (d := d) f c
  have hbad : dimH bad ≤ (2 * d : ℕ) := by
    dsimp only [bad]
    rw [dimH_union, dimH_singleton, dimH_bUnion hCc, max_eq_right zero_le]
    exact iSup₂_le fun c _ => chartDerivativeRange_dim hf c
  have hdense : Dense badᶜ := dense_compl_of_dimH_lt_finrank
    (hbad.trans_lt (by simpa using (Nat.cast_lt.mpr hk : ((2 * d : ℕ) : ℝ≥0∞) < (k + 1 : ℕ))))
  obtain ⟨v, hv⟩ := hdense.nonempty
  have hv0 : v ≠ 0 := fun he => hv (Or.inl (by simp [he]))
  let K := Submodule.span ℝ {v}
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hK : Module.finrank ℝ Kᗮ = k := Submodule.finrank_orthogonal_span_singleton hv0
  let e : Kᗮ ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ContinuousLinearEquiv.ofFinrankEq (hK.trans finrank_euclideanSpace_fin.symm)
  refine ⟨e.toContinuousLinearMap.comp Kᗮ.orthogonalProjectionOnto, fun x hinj => ?_⟩
  let df : Coord d →L[ℝ] Coord (k + 1) := mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord (k + 1)) f x
  apply (injective_iff_map_eq_zero _).2
  intro w hw
  have he : e (Kᗮ.orthogonalProjectionOnto (df w)) = 0 := hw
  have hproj : Kᗮ.orthogonalProjectionOnto (df w) = 0 :=
    e.injective (he.trans e.map_zero.symm)
  have hmem : df w ∈ K := by
    simpa using (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hproj)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  suffices a = 0 by
    have hzero : df w = 0 := by simpa [this] using ha.symm
    exact (injective_iff_map_eq_zero df).mp (show Injective df from hinj) w hzero
  by_contra ha0
  have hx : x ∈ ⋃ c ∈ C, (chartAt (Coord d) c).source := hC ▸ mem_univ x
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
  have hr := chartDerivative_mfderiv hf hxc
  apply hv
  refine Or.inr (mem_iUnion₂.mpr ⟨c, hc, ?_⟩)
  refine ⟨(chartAt (Coord d) c x,
      mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) (chartAt (Coord d) c) x (a⁻¹ • w)),
    ⟨(chartAt (Coord d) c).map_source hxc, mem_univ _⟩, ?_⟩
  change ((chartDerivative c f (chartAt (Coord d) c x)).comp _) (a⁻¹ • w) = v
  have hr' : (chartDerivative c f (chartAt (Coord d) c x)).comp
      (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) (chartAt (Coord d) c) x) = df := hr
  rw [hr']
  let z : Coord d := w
  have hz : df (a⁻¹ • z) = v := by
    rw [map_smul, ← show a • v = df z from ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  exact hz

private theorem compressTarget (k : ℕ) {f : M → EuclideanSpace ℝ (Fin k)}
    (hf : ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ f) :
    ∃ L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d)),
      ∀ x : M, Injective (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord k) f x) →
        Injective (L.comp (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord k) f x)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k ≤ 2 * d
    · let h := Fin.castLEEmb hk
      let L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
        (show EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * d)) from
          { toFun := fun w => WithLp.toLp 2 (fun j => if hj : j.val < k then w ⟨j.val, hj⟩ else 0)
            map_add' := by intro a b; ext j; simp; split <;> simp_all
            map_smul' := by intro a b; ext j; simp }).toContinuousLinearMap
      have hi : Injective L := by
        intro a b hab
        ext i
        have he := congrArg (fun w : EuclideanSpace ℝ (Fin (2 * d)) => w (h i)) hab
        simpa [L, h] using he
      exact ⟨L, fun x hx => hi.comp hx⟩
    · cases k with
      | zero => simp at hk
      | succ k =>
        obtain ⟨L, hL⟩ := reduceTarget (Nat.lt_of_not_ge hk) hf
        have hLf := L.contDiff.contMDiff.comp hf
        have hdf (x : M) : mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord k) (L ∘ f) x =
            L.comp (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord (k + 1)) f x) := by
          rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt
            (hf.mdifferentiableAt (by simp)), L.mfderiv_eq]
          rfl
        obtain ⟨P, hP⟩ := ih k (Nat.lt_succ_self _) hLf
        exact ⟨P.comp L, fun x hx => by
          have h := hP x ((hdf x).symm ▸ hL x hx)
          rw [hdf] at h
          exact h⟩

omit [IsManifold 𝓘(ℝ, Coord d) ∞ M] [T2Space M] [SecondCountableTopology M] in
private theorem euclideanize {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {f : M → G}
    (hf : ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, G) ∞ f) :
    ∃ (k : ℕ) (g : M → Coord k), ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord k) ∞ g ∧
      support g ⊆ support f ∧ ∀ x : M,
        Injective (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, G) f x) →
        Injective (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord k) g x) := by
  let k := Module.finrank ℝ G
  let L : G ≃L[ℝ] Coord k := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  refine ⟨k, L ∘ f, L.contDiff.contMDiff.comp hf, ?_, fun x hx => ?_⟩
  · intro x hx h0
    exact hx (by simp [h0])
  · rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt
      (hf.mdifferentiableAt (by simp)), L.mfderiv_eq]
    exact L.injective.comp hx

private theorem compactImmersion {K U : Set M} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ f : M → Coord (2 * d),
      ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord (2 * d)) ∞ f ∧ support f ⊆ U ∧
      ∀ x ∈ K, Injective (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord (2 * d)) f x) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Coord d) M
  obtain ⟨ι, β, hβ⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ, Coord d) hK.isClosed
    (U := fun _ => U) (fun x hx => hU.mem_nhds (hKU hx))
  have hι : (univ : Set ι).Finite := (β.locallyFinite.finite_nonempty_inter_compact hK).subset
    (fun i _ => ⟨β.c i, (β i).support_mem_nhds |> mem_of_mem_nhds, β.c_mem' i⟩)
  have : Finite ι := finite_univ_iff.mp hι
  let : Fintype ι := Fintype.ofFinite ι
  let g : M → ι → Coord d := fun x i => β i x • chartAt (Coord d) (β.c i) x
  have hg : ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, ι → Coord d) ∞ g :=
    contMDiff_pi_space.mpr fun i => (β i).contMDiff_smul (contMDiffOn_chart (x := β.c i))
  have hgs : support g ⊆ U := by
    intro x hx
    by_contra h
    apply hx
    funext i
    have hz : β i x = 0 := notMem_support.mp (fun hsp => h (hβ.support_subset i hsp))
    simp [g, hz]
  have hgi (x : M) (hx : x ∈ K) :
      Injective (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, ι → Coord d) g x) := by
    let i := β.ind x hx
    let L : (ι → Coord d) →L[ℝ] Coord d := ContinuousLinearMap.proj i
    have key : mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) (L ∘ g) x =
        mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) (chartAt (Coord d) (β.c i)) x := by
      apply Filter.EventuallyEq.mfderiv_eq
      filter_upwards [β.eventuallyEq_one x hx] with y hy
      change β i y • chartAt (Coord d) (β.c i) y = _
      rw [show β i y = 1 from hy, one_smul]
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt
      (hg.mdifferentiableAt (by simp)), L.mfderiv_eq] at key
    have hj := (mdifferentiable_chart (I := 𝓘(ℝ, Coord d)) (β.c i)).mfderiv_injective
      (β.mem_chartAt_ind_source x hx)
    intro a b hab
    apply hj
    rw [← key]
    exact congrArg L hab
  obtain ⟨k, j, hj, hjs, hji⟩ := euclideanize hg
  obtain ⟨L, hL⟩ := compressTarget k hj
  refine ⟨L ∘ j, L.contDiff.contMDiff.comp hj, ?_, fun x hx => ?_⟩
  · intro x hx
    apply hgs (hjs _)
    exact fun hz => hx (by simp [hz])
  · rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt
      (hj.mdifferentiableAt (by simp)), L.mfderiv_eq]
    exact hL x (hji x (hgi x hx))

-- Compact shells have maps with injective differentials into a fixed target.
-- Three families of disjoint open shells suffice to assemble the maps globally.
private theorem globalImmersion : ∃ (k : ℕ) (f : M → Coord k),
    ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord k) ∞ f ∧
    ∀ x : M, Injective (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord k) f x) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Coord d) M
  let K₀ := CompactExhaustion.choice M
  let K := K₀.shiftr.shiftr
  let S := fun n : ℕ => K (n + 2) \ interior (K (n + 1))
  let U := fun n : ℕ => interior (K (n + 3)) \ K n
  have hS (n : ℕ) : IsCompact (S n) := (K.isCompact _).diff isOpen_interior
  have hU (n : ℕ) : IsOpen (U n) := isOpen_interior.sdiff (K.isClosed _)
  have hSU (n : ℕ) : S n ⊆ U n := fun x hx =>
    ⟨K.subset_interior_succ _ hx.1, fun h => hx.2 (K.subset_interior_succ _ h)⟩
  have hcov (x : M) : x ∈ S (K₀.find x) := by
    simpa only [S, K, CompactExhaustion.find_shiftr, Nat.add_assoc] using
      sdiff_subset_sdiff_right interior_subset (K₀.shiftr.mem_sdiff_shiftr_find x)
  have hlim : LocallyFinite U := by
    intro x
    obtain ⟨n, hn⟩ := K.exists_mem_nhds x
    refine ⟨K n, hn, (finite_lt_nat n).subset ?_⟩
    intro i hi
    obtain ⟨y, hy, hy'⟩ := hi
    exact lt_of_not_ge fun h => hy.2 (K.subset h hy')
  have hdis {i j : ℕ} (h : i % 3 = j % 3) (hne : i ≠ j) (x : M) (hx : x ∈ U i) :
      x ∉ U j := by
    intro hy
    have h₁ : i + 3 ≤ j ∨ j + 3 ≤ i := by omega
    rcases h₁ with a | a
    · exact hy.2 (K.subset a (interior_subset hx.1))
    · exact hx.2 (K.subset a (interior_subset hy.1))
  choose f hf hs hi using fun n => compactImmersion (d := d) (hS n) (hU n) (hSU n)
  let g : M → Fin 3 → Coord (2 * d) := fun x i => ∑ᶠ n : ℕ,
    if n % 3 = i.val then f n x else 0
  have hg : ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, Fin 3 → Coord (2 * d)) ∞ g := by
    apply contMDiff_pi_space.mpr
    intro i
    apply contMDiff_finsum
    · intro n
      by_cases hn : n % 3 = i.val
      · simpa [hn] using hf n
      · simp only [hn, if_false]
        exact contMDiff_const
    · apply hlim.subset
      intro n x hx
      have hfx : x ∈ support (f n) := by
        rw [mem_support] at hx ⊢
        intro hz
        simp [hz] at hx
      exact hs n hfx
  have hgi (x : M) :
      Injective (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Fin 3 → Coord (2 * d)) g x) := by
    let n := K₀.find x
    let i : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩
    let L : (Fin 3 → Coord (2 * d)) →L[ℝ] Coord (2 * d) := ContinuousLinearMap.proj i
    have hkey : (L ∘ g) =ᶠ[𝓝 x] f n := by
      filter_upwards [(hU n).mem_nhds (hSU n (hcov x))] with y hy
      change (∑ᶠ j : ℕ, if j % 3 = i.val then f j y else 0) = f n y
      have hterm (j : ℕ) (hj : j ≠ n) : (if j % 3 = i.val then f j y else 0) = 0 := by
        split
        next h =>
          exact notMem_support.mp (fun hy' => hdis h.symm hj.symm y hy (hs j hy'))
        next => rfl
      rw [finsum_eq_sum_of_support_subset _ (s := {n})]
      · simp [i]
      · intro j hj
        by_contra! hn
        exact hj (hterm j (by simpa using hn))
    have key := hkey.mfderiv_eq (I := 𝓘(ℝ, Coord d)) (I' := 𝓘(ℝ, Coord (2 * d)))
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt
      (hg.mdifferentiableAt (by simp)), L.mfderiv_eq] at key
    intro a b hab
    apply hi n x (hcov x)
    rw [← key]
    exact congrArg L hab
  obtain ⟨k, j, hj, _, hji⟩ := euclideanize hg
  exact ⟨k, j, hj, fun x => hji x (hgi x)⟩

-- A cutoff equal to one near x shows that evaluation of a derivation is local.
omit [SecondCountableTopology M] in
private theorem derivation_germ (D : SmoothDeriv d M) {f g : SmoothAlgebra d M} {x : M}
    (he : (f : M → ℝ) =ᶠ[𝓝 x] (g : M → ℝ)) : D f x = D g x := by
  classical
  let U := {y : M | f y = g y}
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, Coord d)) x).mem_iff.mp
    (show U ∈ 𝓝 x from he)
  let B : SmoothAlgebra d M := ⟨b, b.contMDiff⟩
  have heq : B * f = B * g := by
    ext y
    change B y * f y = B y * g y
    by_cases hy : y ∈ tsupport b
    · rw [show f y = g y from hb hy]
    · have hz : B y = 0 := notMem_support.mp (fun h => hy (subset_tsupport _ h))
      simp [hz]
  have hd := congrArg (fun h : SmoothAlgebra d M => D h x) heq
  change D (B * f) x = D (B * g) x at hd
  rw [D.leibniz, D.leibniz] at hd
  change B x * D f x + f x * D B x = B x * D g x + g x * D B x at hd
  simpa only [show B x = 1 from b.eq_one, one_mul, he.eq_of_nhds, add_left_inj] using hd

private def coordinateMap {k : ℕ} (f : M → Coord k)
    (hf : ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord k) ∞ f) (j : Fin k) : SmoothAlgebra d M :=
  ⟨fun y => f y j, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k => ℝ) j).contDiff.contMDiff.comp hf⟩

private theorem coord_expansion {k : ℕ} (L : Coord k →L[ℝ] ℝ) (v : Coord k) :
    L v = ∑ i : Fin k, v i * L (EuclideanSpace.basisFun (Fin k) ℝ i) := by
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  calc
    L v = L (∑ i, (b.repr v i) • b i) := by rw [b.sum_repr]
    _ = _ := by simp [map_sum, smul_eq_mul, b]

omit [IsManifold 𝓘(ℝ, Coord d) ∞ M] [T2Space M] [SecondCountableTopology M] in
private theorem derivation_comp (D : SmoothDeriv d M) (x : M) {k : ℕ}
    (p : M → Coord k) (hp : ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord k) ∞ p)
    (g : Coord k → ℝ) (hg : ContDiff ℝ ∞ g) :
    D ⟨g ∘ p, hg.contMDiff.comp hp⟩ x =
      fderiv ℝ g (p x) (WithLp.toLp 2 fun j => D (coordinateMap p hp j) x) := by
  let z := p x
  let G : SmoothAlgebra d M := ⟨g ∘ p, hg.contMDiff.comp hp⟩
  let c := coordinateMap p hp
  let b : Fin k → SmoothAlgebra d M := fun j =>
    ⟨fun y => averagedDerivative g z (p y) (EuclideanSpace.basisFun (Fin k) ℝ j),
      (((contDiff_averagedDerivative hg z).clm_apply contDiff_const).contMDiff.comp hp)⟩
  let const := algebraMap ℝ (SmoothAlgebra d M)
  let ev (y : M) : SmoothAlgebra d M →+* ℝ := ContMDiffMap.evalRingHom y
  have h : G - const (g z) = ∑ j : Fin k, (c j - const (z j)) * b j := by
    ext y
    change ev y (G - const (g z)) = ev y (∑ j, (c j - const (z j)) * b j)
    rw [map_sub, map_sum]
    simp only [map_mul, map_sub]
    have hmain := (averagedDerivative_apply hg z (p y)).symm
    rw [coord_expansion] at hmain
    exact hmain
  have hD := congrArg (fun f : SmoothAlgebra d M => ev x (D f)) h
  change ev x (D (G - const (g z))) = ev x (D (∑ j, (c j - const (z j)) * b j)) at hD
  rw [D.map_sub, D.map_algebraMap, sub_zero] at hD
  have hsum : ev x (D (∑ j, (c j - const (z j)) * b j)) =
      ∑ j, ev x (D ((c j - const (z j)) * b j)) :=
    map_sum ((ev x).toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom) _ _
  rw [hsum] at hD
  change D G x = ∑ j, D ((c j - const (z j)) * b j) x at hD
  change D G x = _
  rw [hD, coord_expansion]
  apply Finset.sum_congr rfl
  intro j _
  rw [D.leibniz, D.map_sub, D.map_algebraMap, sub_zero]
  change (p x j - z j) * D (b j) x + b j x * D (c j) x =
    D (c j) x * fderiv ℝ g (p x) (EuclideanSpace.basisFun (Fin k) ℝ j)
  have hb : b j x = fderiv ℝ g (p x) (EuclideanSpace.basisFun (Fin k) ℝ j) := by
    change averagedDerivative g z z _ = _
    simp [averagedDerivative, z]
  simp [z, hb, mul_comm]

omit [SecondCountableTopology M] in
private theorem derivation_in_chart (D : SmoothDeriv d M) {c x : M}
    (hx : x ∈ (chartAt (Coord d) c).source) :
    ∃ v : Coord d, ∀ f : SmoothAlgebra d M,
      D f x = chartDerivative c f (chartAt (Coord d) c x) v := by
  let e := chartAt (Coord d) c
  have hsource : e.source ∈ 𝓝 x := e.open_source.mem_nhds hx
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, Coord d)) x).mem_iff.mp hsource
  let p : M → Coord d := fun y => b y • e y
  have hp : ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) ∞ p := by
    refine contMDiff_of_tsupport fun y hy => b.contMDiffAt.smul ?_
    exact (contMDiffOn_chart (I := 𝓘(ℝ, Coord d)) (x := c)).contMDiffAt
      (e.open_source.mem_nhds (hb (tsupport_smul_subset_left b e hy)))
  have hpe : p =ᶠ[𝓝 x] e := b.eventuallyEq_one.mono fun y hy => by
    change b y = 1 at hy
    simp [p, hy]
  let z := e x
  have htarget : e.target ∈ 𝓝 z := e.open_target.mem_nhds (e.map_source hx)
  obtain ⟨a, -, ha⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, Coord d)) z).mem_iff.mp htarget
  refine ⟨WithLp.toLp 2 (fun j => D (coordinateMap p hp j) x), fun f => ?_⟩
  let g : Coord d → ℝ := fun y => a y • f (e.symm y)
  have hg : ContDiff ℝ ∞ g := by
    apply contMDiff_iff_contDiff.mp
    refine contMDiff_of_tsupport fun y hy => a.contMDiffAt.smul ?_
    have hy' := ha (tsupport_smul_subset_left a (f ∘ e.symm) hy)
    exact f.contMDiff.contMDiffAt.comp y
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Coord d)) (x := c)).contMDiffAt
        (e.open_target.mem_nhds hy'))
  have hge : g =ᶠ[𝓝 z] (f ∘ e.symm) := a.eventuallyEq_one.mono fun y hy => by
    change a y = 1 at hy
    simp [g, hy]
  have heq : (g ∘ p) =ᶠ[𝓝 x] f := by
    have ht : Tendsto p (𝓝 x) (𝓝 z) := by
      have hz : p x = z := hpe.eq_of_nhds
      rw [← hz]
      exact hp.continuous.continuousAt
    filter_upwards [ht.eventually hge, hpe, hsource] with y hga hpy hy
    exact hga.trans (congrArg f ((congrArg e.symm hpy).trans (e.left_inv hy)))
  have hd := derivation_comp D x p hp g hg
  rw [derivation_germ D (show ((⟨g ∘ p, hg.contMDiff.comp hp⟩ : SmoothAlgebra d M) : M → ℝ)
    =ᶠ[𝓝 x] f from heq)] at hd
  rw [hpe.eq_of_nhds, hge.fderiv_eq] at hd
  exact hd

omit [T2Space M] [SecondCountableTopology M] in
private theorem chartDerivative_injective {k : ℕ} {f : M → Coord k}
    (hf : ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord k) ∞ f)
    (hi : ∀ x : M, Injective (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord k) f x))
    {c x : M} (hx : x ∈ (chartAt (Coord d) c).source) :
    Injective (chartDerivative c f (chartAt (Coord d) c x)) := by
  let e := chartAt (Coord d) c
  have hsurj : Surjective (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) e x) :=
    (mdifferentiable_chart (I := 𝓘(ℝ, Coord d)) c).mfderiv_surjective hx
  have h := chartDerivative_mfderiv hf hx
  intro u v huv
  obtain ⟨a, rfl⟩ := hsurj u
  obtain ⟨b, rfl⟩ := hsurj v
  have huv' : (chartDerivative c f (e x)).comp
      (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) e x) a =
      (chartDerivative c f (e x)).comp (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) e x) b := huv
  rw [h] at huv'
  rw [hi x huv']

-- The left inverse of an injective coordinate differential varies smoothly
-- on the injective locus by inverting its Gram operator.
private def gram {k : ℕ} (a : Coord d →L[ℝ] Coord k) : Coord d →L[ℝ] Coord d :=
  a.adjoint.comp a

private theorem gram_invertible {k : ℕ} {a : Coord d →L[ℝ] Coord k} (ha : Injective a) :
    (gram a).IsInvertible := by
  have hker : (gram a).ker = ⊥ := (ContinuousLinearMap.ker_adjoint_comp_self a).trans
    (LinearMap.ker_eq_bot.mpr ha)
  have hi : Injective (gram a).toLinearMap := LinearMap.ker_eq_bot.mp hker
  let e := (LinearEquiv.ofBijective (gram a).toLinearMap
    ⟨hi, LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  exact ⟨e, rfl⟩

private def leftInverse {k : ℕ} (a : Coord d →L[ℝ] Coord k) : Coord k →L[ℝ] Coord d :=
  (gram a).inverse.comp a.adjoint

private theorem leftInverse_apply {k : ℕ} {a : Coord d →L[ℝ] Coord k} (ha : Injective a)
    (v : Coord d) : leftInverse a (a v) = v :=
  (gram_invertible ha).inverse_apply_self v

private theorem contDiffAt_leftInverse {k : ℕ} {a : Coord d →L[ℝ] Coord k} (ha : Injective a) :
    ContDiffAt ℝ ∞ (leftInverse (d := d) (k := k)) a := by
  let adj : (Coord d →L[ℝ] Coord k) →L[ℝ] (Coord k →L[ℝ] Coord d) :=
    { toLinearMap :=
        { toFun := ContinuousLinearMap.adjoint
          map_add' := map_add ContinuousLinearMap.adjoint
          map_smul' := fun r x => by simp }
      cont := ContinuousLinearMap.adjoint.isometry.continuous }
  have hgram : ContDiff ℝ ∞ (gram (d := d) (k := k)) :=
    adj.contDiff.clm_comp contDiff_id
  have hinv := (gram_invertible ha).contDiffAt_map_inverse (n := ∞)
  exact (hinv.comp a hgram.contDiffAt).clm_comp adj.contDiff.contDiffAt

omit [T2Space M] [SecondCountableTopology M] in
private theorem chart_hasFDerivAt {f : M → F}
    (hf : ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, F) ∞ f) {c : M} {z : Coord d}
    (hz : z ∈ (chartAt (Coord d) c).target) :
    HasFDerivAt (f ∘ (chartAt (Coord d) c).symm) (chartDerivative c f z) z := by
  have h := (hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, Coord d)) (x := c))).contDiffOn
  exact ((h z hz).contDiffAt ((chartAt (Coord d) c).open_target.mem_nhds hz)).differentiableAt
    (by simp) |>.hasFDerivAt

omit [T2Space M] [SecondCountableTopology M] in
private theorem chartDerivative_smoothAt {f : M → F}
    (hf : ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, F) ∞ f) {c x : M}
    (hx : x ∈ (chartAt (Coord d) c).source) :
    ContMDiffAt 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d →L[ℝ] F) ∞
      (fun y => chartDerivative c f (chartAt (Coord d) c y)) x := by
  let e := chartAt (Coord d) c
  have hd := (chartDerivative_smooth hf c).contDiffAt (e.open_target.mem_nhds (e.map_source hx))
  exact hd.contMDiffAt.comp x ((contMDiffOn_chart (I := 𝓘(ℝ, Coord d)) (x := c)).contMDiffAt
    (e.open_source.mem_nhds hx))

private def evaluateCoordinates {k : ℕ} (u : Fin k → SmoothAlgebra d M) (x : M) : Coord k :=
  WithLp.toLp 2 (fun j => u j x)

omit [IsManifold 𝓘(ℝ, Coord d) ∞ M] [T2Space M] [SecondCountableTopology M] in
private theorem evaluateCoordinates_smooth {k : ℕ} (u : Fin k → SmoothAlgebra d M) :
    ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord k) ∞ (evaluateCoordinates u) := by
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.contDiff.contMDiff.comp
    (contMDiff_pi_space.mpr fun j => (u j).contMDiff)

private def localOperation {k : ℕ} (p : M → Coord k) (u : Fin k → SmoothAlgebra d M)
    (f : SmoothAlgebra d M) (c x : M) : ℝ :=
  let z := chartAt (Coord d) c x
  chartDerivative c f z (leftInverse (chartDerivative c p z) (evaluateCoordinates u x))

variable {k : ℕ} {p : M → Coord k}
    (hp : ContMDiff 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord k) ∞ p)
    (hi : ∀ x : M, Injective (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord k) p x))

include hp hi in
private theorem localOperation_smoothAt (u : Fin k → SmoothAlgebra d M)
    (f : SmoothAlgebra d M) {c x : M} (hx : x ∈ (chartAt (Coord d) c).source) :
    ContMDiffAt 𝓘(ℝ, Coord d) 𝓘(ℝ) ∞ (localOperation p u f c) x := by
  have ha := chartDerivative_smoothAt hp hx
  have hL := (contDiffAt_leftInverse (chartDerivative_injective hp hi hx)).contMDiffAt.comp x ha
  exact (chartDerivative_smoothAt f.contMDiff hx).clm_apply
    (hL.clm_apply (evaluateCoordinates_smooth u).contMDiffAt)

private def weightedOperation (ρ : SmoothPartitionOfUnity M 𝓘(ℝ, Coord d) M)
    (hρ : ρ.IsSubordinate (fun c => (chartAt (Coord d) c).source))
    (u : Fin k → SmoothAlgebra d M) (f : SmoothAlgebra d M) : SmoothAlgebra d M :=
  ⟨fun x => ∑ᶠ c, ρ c x • localOperation p u f c x,
    ρ.contMDiff_finsum_smul fun c _ hx => localOperation_smoothAt hp hi u f (hρ c hx)⟩

private theorem weightedOperation_apply (ρ : SmoothPartitionOfUnity M 𝓘(ℝ, Coord d) M)
    (hρ : ρ.IsSubordinate (fun c => (chartAt (Coord d) c).source))
    (u : Fin k → SmoothAlgebra d M) (f : SmoothAlgebra d M) (x : M) :
    weightedOperation hp hi ρ hρ u f x = ∑ c ∈ ρ.finsupport x, ρ c x * localOperation p u f c x :=
  (ρ.sum_finsupport_smul_eq_finsum x (localOperation p u f)).symm

omit [IsManifold 𝓘(ℝ, Coord d) ∞ M] [T2Space M] [SecondCountableTopology M] in
private theorem mem_chart_of_finsupport
    {ρ : SmoothPartitionOfUnity M 𝓘(ℝ, Coord d) M}
    (hρ : ρ.IsSubordinate (fun c => (chartAt (Coord d) c).source))
    {c x : M} (hc : c ∈ ρ.finsupport x) : x ∈ (chartAt (Coord d) c).source :=
  hρ c (subset_tsupport _ (ρ.mem_finsupport x |>.mp hc))

omit [T2Space M] [SecondCountableTopology M] in
private theorem localOperation_arg_add (u : Fin k → SmoothAlgebra d M)
    (f g : SmoothAlgebra d M) {c x : M} (hx : x ∈ (chartAt (Coord d) c).source) :
    localOperation p u (f + g) c x = localOperation p u f c x + localOperation p u g c x := by
  have hz := (chartAt (Coord d) c).map_source hx
  have he : chartDerivative c (⇑(f + g)) (chartAt (Coord d) c x) =
      chartDerivative c f (chartAt (Coord d) c x) + chartDerivative c g (chartAt (Coord d) c x) :=
    ((chart_hasFDerivAt f.contMDiff hz).add (chart_hasFDerivAt g.contMDiff hz)).fderiv
  dsimp only [localOperation]
  rw [he]
  rfl

omit [T2Space M] [SecondCountableTopology M] in
private theorem localOperation_arg_smul (u : Fin k → SmoothAlgebra d M)
    (r : ℝ) (f : SmoothAlgebra d M) {c x : M} (hx : x ∈ (chartAt (Coord d) c).source) :
    localOperation p u (r • f) c x = r * localOperation p u f c x := by
  have hz := (chartAt (Coord d) c).map_source hx
  have he : chartDerivative c (⇑(r • f)) (chartAt (Coord d) c x) =
      r • chartDerivative c f (chartAt (Coord d) c x) :=
    ((chart_hasFDerivAt f.contMDiff hz).const_smul r).fderiv
  dsimp only [localOperation]
  rw [he]
  rfl

omit [T2Space M] [SecondCountableTopology M] in
private theorem localOperation_arg_mul (u : Fin k → SmoothAlgebra d M)
    (f g : SmoothAlgebra d M) {c x : M} (hx : x ∈ (chartAt (Coord d) c).source) :
    localOperation p u (f * g) c x = f x * localOperation p u g c x + g x * localOperation p u f c x := by
  let e := chartAt (Coord d) c
  have hz := e.map_source hx
  have he : chartDerivative c (⇑(f * g)) (e x) =
      f (e.symm (e x)) • chartDerivative c g (e x) +
      g (e.symm (e x)) • chartDerivative c f (e x) :=
    ((chart_hasFDerivAt f.contMDiff hz).mul (chart_hasFDerivAt g.contMDiff hz)).fderiv
  rw [e.left_inv hx] at he
  dsimp only [localOperation]
  rw [he]
  rfl

omit [IsManifold 𝓘(ℝ, Coord d) ∞ M] [T2Space M] [SecondCountableTopology M] in
private theorem localOperation_input_add (u v : Fin k → SmoothAlgebra d M)
    (f : SmoothAlgebra d M) (c x : M) :
    localOperation p (u + v) f c x = localOperation p u f c x + localOperation p v f c x := by
  have he : evaluateCoordinates (u + v) x = evaluateCoordinates u x + evaluateCoordinates v x := rfl
  dsimp only [localOperation]
  rw [he, map_add, map_add]

omit [IsManifold 𝓘(ℝ, Coord d) ∞ M] [T2Space M] [SecondCountableTopology M] in
private theorem localOperation_input_smul (a : SmoothAlgebra d M) (u : Fin k → SmoothAlgebra d M)
    (f : SmoothAlgebra d M) (c x : M) :
    localOperation p (a • u) f c x = a x * localOperation p u f c x := by
  have he : evaluateCoordinates (a • u) x = a x • evaluateCoordinates u x := rfl
  dsimp only [localOperation]
  rw [he, map_smul, map_smul]
  rfl

-- Evaluation on the global coordinates and the partition-weighted operation
-- give module maps into and out of the same finite free module.
private def readCoordinates :
    SmoothDeriv d M →ₗ[SmoothAlgebra d M] (Fin k → SmoothAlgebra d M) where
  toFun D j := D (coordinateMap p hp j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def reconstructDerivation (ρ : SmoothPartitionOfUnity M 𝓘(ℝ, Coord d) M)
    (hρ : ρ.IsSubordinate (fun c => (chartAt (Coord d) c).source))
    (u : Fin k → SmoothAlgebra d M) : SmoothDeriv d M :=
  Derivation.mk'
    { toFun := weightedOperation hp hi ρ hρ u
      map_add' := by
        intro f g
        ext x
        change weightedOperation hp hi ρ hρ u (f + g) x =
          weightedOperation hp hi ρ hρ u f x + weightedOperation hp hi ρ hρ u g x
        simp only [weightedOperation_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro c hc
        rw [localOperation_arg_add u f g (mem_chart_of_finsupport hρ hc), mul_add]
      map_smul' := by
        intro r f
        ext x
        change weightedOperation hp hi ρ hρ u (r • f) x =
          r * weightedOperation hp hi ρ hρ u f x
        simp only [weightedOperation_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c hc
        rw [localOperation_arg_smul u r f (mem_chart_of_finsupport hρ hc)]
        ring }
    (by
      intro f g
      ext x
      change weightedOperation hp hi ρ hρ u (f * g) x =
        f x * weightedOperation hp hi ρ hρ u g x + g x * weightedOperation hp hi ρ hρ u f x
      simp only [weightedOperation_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c hc
      rw [localOperation_arg_mul u f g (mem_chart_of_finsupport hρ hc)]
      ring)

private def restoreCoordinates (ρ : SmoothPartitionOfUnity M 𝓘(ℝ, Coord d) M)
    (hρ : ρ.IsSubordinate (fun c => (chartAt (Coord d) c).source)) :
    (Fin k → SmoothAlgebra d M) →ₗ[SmoothAlgebra d M] SmoothDeriv d M where
  toFun := reconstructDerivation hp hi ρ hρ
  map_add' u v := by
    ext f x
    change weightedOperation hp hi ρ hρ (u + v) f x =
      weightedOperation hp hi ρ hρ u f x + weightedOperation hp hi ρ hρ v f x
    simp only [weightedOperation_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [localOperation_input_add, mul_add]
  map_smul' a u := by
    ext f x
    change weightedOperation hp hi ρ hρ (a • u) f x =
      a x * weightedOperation hp hi ρ hρ u f x
    simp only [weightedOperation_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [localOperation_input_smul]
    ring

include hi in
private theorem localOperation_recover (D : SmoothDeriv d M) (f : SmoothAlgebra d M)
    {c x : M} (hx : x ∈ (chartAt (Coord d) c).source) :
    localOperation p (readCoordinates hp D) f c x = D f x := by
  let e := chartAt (Coord d) c
  let z := e x
  have hz := e.map_source hx
  obtain ⟨v, hv⟩ := derivation_in_chart D hx
  have huv : evaluateCoordinates (readCoordinates hp D) x = chartDerivative c p z v := by
    apply PiLp.ext
    intro j
    change D (coordinateMap p hp j) x = (chartDerivative c p z v) j
    rw [hv]
    let L : Coord k →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin k => ℝ) j
    have he : chartDerivative c (coordinateMap p hp j) z = L.comp (chartDerivative c p z) :=
      (L.hasFDerivAt.comp z (chart_hasFDerivAt hp hz)).fderiv
    rw [he]
    rfl
  dsimp only [localOperation]
  rw [huv, leftInverse_apply (chartDerivative_injective hp hi hx)]
  exact (hv f).symm

include hp hi in
private theorem restore_read (ρ : SmoothPartitionOfUnity M 𝓘(ℝ, Coord d) M)
    (hρ : ρ.IsSubordinate (fun c => (chartAt (Coord d) c).source)) :
    (restoreCoordinates hp hi ρ hρ).comp (readCoordinates hp) = LinearMap.id := by
  ext D f x
  change weightedOperation hp hi ρ hρ (readCoordinates hp D) f x = D f x
  rw [weightedOperation_apply]
  calc
    _ = ∑ c ∈ ρ.finsupport x, ρ c x * D f x := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [localOperation_recover hp hi D f (mem_chart_of_finsupport hρ hc)]
    _ = _ := by rw [← Finset.sum_mul, ρ.sum_finsupport x (mem_univ x), one_mul]

private theorem finite_projective :
    Module.Finite (SmoothAlgebra d M) (SmoothDeriv d M) ∧
    Module.Projective (SmoothAlgebra d M) (SmoothDeriv d M) := by
  obtain ⟨k, p, hp, hi⟩ := globalImmersion (d := d) (M := M)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Coord d) M
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, Coord d) M
  have h := restore_read hp hi ρ hρ
  have hsurj : Surjective (restoreCoordinates hp hi ρ hρ) :=
    fun D => ⟨readCoordinates hp D, DFunLike.congr_fun h D⟩
  exact ⟨Module.Finite.of_surjective _ hsurj, Module.Projective.of_split _ _ h⟩

end Geometry
end
end MO473417

theorem OMA.solution : type_of% @OMA.S_mo_473417.main := by
  intro d M _ _ _ _ _
  exact MO473417.finite_projective (d := d) (M := M)
