import OMAStatements.S_mo_413168
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_413168 Bundle Filter Manifold MeasureTheory
open scoped BigOperators Bundle ContDiff Manifold Topology

instance fact2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
abbrev C := AddCircle (2 * Real.pi)
instance scC : SecondCountableTopology C := inferInstance

noncomputable def L : ℝ ≃ₜ E 1 :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)).symm

lemma L_symm (y : E 1) : L.symm y = y 0 := rfl
lemma L_zero (r : ℝ) : (L r) 0 = r := rfl

noncomputable def pr (y : E 1) : C := ((y 0 : ℝ) : C)

noncomputable def ch (a : ℝ) : OpenPartialHomeomorph C (E 1) :=
  (AddCircle.openPartialHomeomorphCoe (2 * Real.pi) a).symm.trans L.toOpenPartialHomeomorph

lemma ch_symm (a : ℝ) : ((ch a).symm : E 1 → C) = pr := rfl

lemma ch_target (a : ℝ) : (ch a).target = {y | y 0 ∈ Set.Ioo a (a + 2 * Real.pi)} := by
  ext y
  simp [ch, L_symm]

lemma pr_add (y : E 1) (c : E 1) (h : pr (y + c) = pr y) (z : E 1) : pr (z + c) = pr z := by
  have hc : ((c 0 : ℝ) : C) = 0 := by
    simpa [pr] using h
  simp [pr, hc]

lemma ch_loc (a : ℝ) (y : E 1) (hy : pr y ∈ (ch a).source) :
    ((ch a) ∘ pr) =ᶠ[𝓝 y] fun z => z + ((ch a) (pr y) - y) := by
  set c := (ch a) (pr y) - y with hc
  have h1 : pr (y + c) = pr y := by
    have := (ch a).left_inv hy
    rw [ch_symm] at this
    rw [hc, add_sub_cancel, this]
  have h2 : ∀ᶠ z in 𝓝 y, z + c ∈ (ch a).target := by
    have hcont : ContinuousAt (fun z => z + c) y := by fun_prop
    apply hcont.eventually_mem
    apply (ch a).open_target.mem_nhds
    rw [hc, add_sub_cancel]
    exact (ch a).map_source hy
  filter_upwards [h2] with z hz
  have := (ch a).right_inv hz
  rw [ch_symm, pr_add y c h1 z] at this
  exact this

noncomputable def ctr (x : C) : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 x : ℝ) - Real.pi

lemma mem_ctr (x : C) : x ∈ (ch (ctr x)).source := by
  have h : L (AddCircle.equivIco (2 * Real.pi) 0 x : ℝ) ∈ (ch (ctr x)).target := by
    rw [ch_target]
    simp only [Set.mem_ofPred_eq, L_zero, ctr, Set.mem_Ioo]
    constructor <;> linarith [Real.pi_pos]
  have := (ch (ctr x)).map_target h
  rw [ch_symm] at this
  simpa [pr, L_zero] using this

noncomputable instance csC : ChartedSpace (E 1) C where
  atlas := Set.range ch
  chartAt x := ch (ctr x)
  mem_chart_source := mem_ctr
  chart_mem_atlas _ := ⟨_, rfl⟩

instance manC : IsManifold (𝓡 1) ∞ C := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  intro y hy
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
    Set.preimage_id, Set.range_id, Set.inter_univ] at hy ⊢
  apply ContDiffAt.contDiffWithinAt
  have hy2 : pr y ∈ (ch b).source := by
    have := hy.2
    simpa [ch_symm] using this
  exact ContDiffAt.congr_of_eventuallyEq (by fun_prop) (ch_loc b y hy2)

lemma ext_eq (x : C) : (extChartAt (𝓡 1) x : C → E 1) = ch (ctr x) := rfl
lemma ext_symm (x : C) : ((extChartAt (𝓡 1) x).symm : E 1 → C) = pr := rfl
lemma ext_target (x : C) : (extChartAt (𝓡 1) x).target = (ch (ctr x)).target := by
  simp only [extChartAt_target, modelWithCornersSelf_coe_symm, Set.preimage_id,
    modelWithCornersSelf_coe, Set.range_id, Set.inter_univ]
  rfl
lemma ext_source (x : C) : (extChartAt (𝓡 1) x).source = (ch (ctr x)).source := by
  rw [extChartAt_source]; rfl

lemma fd_loc (a : ℝ) (y : E 1) (hy : pr y ∈ (ch a).source) :
    fderiv ℝ ((ch a) ∘ pr) y = ContinuousLinearMap.id ℝ (E 1) := by
  rw [(ch_loc a y hy).fderiv_eq]
  simp

lemma mf_symm (x : C) (y : E 1) (hy : y ∈ (extChartAt (𝓡 1) x).target) :
    mfderiv (𝓡 1) (𝓡 1) (extChartAt (𝓡 1) x).symm y = ContinuousLinearMap.id ℝ (E 1) := by
  have h : MDifferentiableAt (𝓡 1) (𝓡 1) (extChartAt (𝓡 1) x).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hy)).mdifferentiableAt (by simp)
  rw [h.mfderiv, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  exact fd_loc (ctr (pr y)) y (mem_ctr _)

lemma pr_ch (x : C) : pr (ch (ctr x) x) = x := (ch (ctr x)).left_inv (mem_ctr x)

lemma mf_ext (x z : C) (hz : z ∈ (extChartAt (𝓡 1) x).source) :
    mfderiv (𝓡 1) (𝓡 1) (extChartAt (𝓡 1) x) z = ContinuousLinearMap.id ℝ (E 1) := by
  have h : MDifferentiableAt (𝓡 1) (𝓡 1) (extChartAt (𝓡 1) x) z :=
    (contMDiffAt_extChartAt' (n := ∞) (by simpa using hz)).mdifferentiableAt (by simp)
  rw [h.mfderiv, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  exact fd_loc (ctr x) (ch (ctr z) z) (by rw [pr_ch, ← ext_source]; exact hz)

noncomputable def g (x : C) : TangentSpace (𝓡 1) x →L[ℝ] TangentSpace (𝓡 1) x →L[ℝ] ℝ :=
  (innerSL ℝ (E := E 1) : E 1 →L[ℝ] E 1 →L[ℝ] ℝ)

lemma met_smooth : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, E 1 →L[ℝ] E 1 →L[ℝ] ℝ)) ∞
    (fun b : C ↦ TotalSpace.mk' (E 1 →L[ℝ] E 1 →L[ℝ] ℝ)
      (E := fun x : C => TangentSpace (𝓡 1) x →L[ℝ] TangentSpace (𝓡 1) x →L[ℝ] ℝ) b
      (g b)) := by
  intro x
  rw [contMDiffAt_section]
  let G : E 1 →L[ℝ] E 1 →L[ℝ] ℝ := innerSL ℝ
  refine (contMDiffAt_const (c := G)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (E 1) x).open_source.mem_nhds (mem_chart_source (E 1) x)] with z hz
  have hs : z ∈ (extChartAt (𝓡 1) x).source := by rwa [extChartAt_source]
  have ht := TangentBundle.symmL_trivializationAt (I := 𝓡 1) hz
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ,
    mf_symm _ _ ((extChartAt (𝓡 1) x).map_source hs)] at ht
  have hb : z ∈ (trivializationAt (E 1 →L[ℝ] ℝ)
      (fun x : C => TangentSpace (𝓡 1) x →L[ℝ] ℝ) x).baseSet := by
    simp [hom_trivializationAt_baseSet, hz]
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.linearMapAt_def_of_mem _ hb, ht]
  rfl

noncomputable def met : ContMDiffRiemannianMetric (𝓡 1) ∞ (E 1) (fun x : C => TangentSpace (𝓡 1) x) where
  inner := g
  symm _ _ _ := real_inner_comm (F := E 1) _ _
  pos _ _ hv := (real_inner_self_pos (F := E 1)).2 hv
  isVonNBounded _ := (riemannianMetricVectorSpace (E 1)).isVonNBounded 0
  contMDiff := met_smooth

noncomputable instance rbC : RiemannianBundle (fun x : C => TangentSpace (𝓡 1) x) :=
  ⟨met.toRiemannianMetric⟩

instance ic : IsContinuousRiemannianBundle (E 1) (fun x : C => TangentSpace (𝓡 1) x) :=
  ⟨g, met_smooth.continuous, fun _ _ _ => rfl⟩

lemma hasAtlas : Nonempty (OrientedAtlas 1 C) := by
  obtain ⟨ι, f, hf⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 1) (M := C) isClosed_univ
    (U := fun x => (extChartAt (𝓡 1) x).source)
    (fun x _ => extChartAt_source_mem_nhds x)
  refine ⟨⟨ι, f.fintype, f.c, Set.eq_univ_of_forall (fun x =>
    Set.mem_iUnion.mpr ⟨_, f.mem_extChartAt_ind_source x (Set.mem_univ _)⟩), ?_,
    f.toSmoothPartitionOfUnity, hf.toSmoothPartitionOfUnity⟩⟩
  intro i j y _ hy
  rw [ext_symm, ext_source] at hy
  rw [ext_symm, ext_eq, fd_loc _ _ hy]
  change 0 < (LinearMap.id : E 1 →ₗ[ℝ] E 1).det
  simp

noncomputable def zf (f : C → ℝ) : DiffForm 1 C 0 :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (E 1) (Fin 0) (f x)

lemma zf_chart (f : C → ℝ) (x : C) :
    chartForm (zf f) x = fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (E 1) (Fin 0) ((f ∘ pr) y) := by
  funext y
  ext v
  rfl

lemma zf_smooth (f : C → ℝ) (hf : ContDiff ℝ ∞ (f ∘ pr)) : IsSmoothForm (zf f) := by
  intro x
  rw [zf_chart]
  exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (E 1) ℝ (Fin 0)).contDiff.comp hf).contDiffOn

lemma d_zf (f : C → ℝ) (x : C) (v : Fin (0 + 1) → E 1) :
    formExtDeriv (zf f) x v = fderiv ℝ (f ∘ pr) (ch (ctr x) x) (v 0) := by
  simp only [formExtDeriv, zf_chart, extDeriv_constOfIsEmpty, mf_ext x x (mem_extChartAt_source x)]
  rfl

noncomputable def cs : C → ℝ := Real.cos_periodic.lift
noncomputable def sn : C → ℝ := Real.sin_periodic.lift
lemma cs_pr : cs ∘ pr = fun y => Real.cos (y 0) := by
  funext y; exact Real.cos_periodic.lift_coe (y 0)
lemma sn_pr : sn ∘ pr = fun y => Real.sin (y 0) := by
  funext y; exact Real.sin_periodic.lift_coe (y 0)
lemma cs_sm : ContDiff ℝ ∞ (cs ∘ pr) := by rw [cs_pr]; fun_prop
lemma sn_sm : ContDiff ℝ ∞ (sn ∘ pr) := by rw [sn_pr]; fun_prop

lemma co (y : E 1) : HasFDerivAt (fun y : E 1 => y 0) (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ) y :=
  (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).hasFDerivAt

lemma cos_eq (x : C) : cs x = Real.cos ((ch (ctr x) x) 0) := by
  conv_lhs => rw [← pr_ch x]
  exact congrFun cs_pr _

lemma d_sn (x : C) (v : Fin (0 + 1) → E 1) : formExtDeriv (zf sn) x v = cs x * v 0 0 := by
  rw [d_zf, sn_pr, ((co _).sin).fderiv, cos_eq]
  rfl

lemma d_cs (x : C) (v : Fin (0 + 1) → E 1) :
    formExtDeriv (zf cs) x v = - Real.sin ((ch (ctr x) x) 0) * v 0 0 := by
  rw [d_zf, cs_pr, ((co _).cos).fderiv]
  rfl

lemma wedge_val (β : DiffForm 1 C 0) (γ : DiffForm 1 C (0 + 1)) (x : C) (v : Fin (0 + (0 + 1)) → TangentSpace (𝓡 1) x) :
    wedgeForm β γ x v = β x (fun _ => 0) * γ x (fun j => v (Fin.natAdd 0 j)) := by
  have : Subsingleton (Equiv.Perm (Fin (0 + (0 + 1)))) := by
    change Subsingleton (Equiv.Perm (Fin 1)); infer_instance
  have e : (fun i : Fin 0 => v (Fin.castAdd (0 + 1) i)) = fun _ => 0 := by
    funext i; exact i.elim0
  change (((Nat.factorial 0 * Nat.factorial (0 + 1) : ℕ) : ℝ)⁻¹) •
      (ContinuousMultilinearMap.alternatization (tensorMul β γ x) v) = _
  rw [ContinuousMultilinearMap.alternatization_apply_apply, Fintype.sum_subsingleton _ 1]
  simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, Function.comp_id]
  norm_num
  change β x (fun i => v (Fin.castAdd 1 i)) * γ x (fun j => v (Fin.natAdd 0 j)) = _
  rw [e]; simp

theorem empty_of_triv (S : ClosedOrientedSubmanifold 1 C 0) (h : IsHomologicallyTrivial S) :
    IsEmpty S.N := by
  obtain ⟨chain, -, hc⟩ := h
  have h1 := hc (zf fun _ => 1) (zf_smooth _ (by exact contDiff_const))
  have h2 : formExtDeriv (zf fun _ => 1) = 0 := by
    funext x
    ext v
    refine (d_zf _ x v).trans ?_
    have : ((fun _ : C => (1 : ℝ)) ∘ pr) = fun _ => 1 := rfl
    rw [this]; simp; rfl
  have h3 : ∀ σ : (Fin (0 + 1) → ℝ) → C, integrateSimplex σ (0 : DiffForm 1 C (0 + 1)) = 0 := by
    intro σ
    simp [integrateSimplex]
  rw [h2] at h1
  simp only [h3, mul_zero, List.map_const', List.sum_replicate, smul_zero] at h1
  constructor
  intro n
  let := S.topN
  let := S.chartsN
  let := S.smoothN
  let : Fintype S.atlasN.ι := S.atlasN.fintype
  have h4 : ∑ i : S.atlasN.ι, ∫ y in (extChartAt (𝓡 0) (S.atlasN.center i)).target,
      S.atlasN.pou i ((extChartAt (𝓡 0) (S.atlasN.center i)).symm y) = 0 := by
    rw [← h1]
    simp only [submanifoldCurrent, integrateForm]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    funext y
    exact (mul_one _).symm
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    integral_nonneg (fun y => S.atlasN.pou.nonneg i _))).1 h4
  obtain ⟨i, hi⟩ : ∃ i, S.atlasN.pou i n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := S.atlasN.pou.sum_eq_one (Set.mem_univ n)
    simp [hcon] at this
  have hs : n ∈ (extChartAt (𝓡 0) (S.atlasN.center i)).source :=
    S.atlasN.subordinate i (subset_tsupport _ hi)
  have ht := (extChartAt (𝓡 0) (S.atlasN.center i)).map_source hs
  have hu : (extChartAt (𝓡 0) (S.atlasN.center i)).target = Set.univ :=
    Set.eq_univ_of_forall fun y => by convert ht using 1; exact Subsingleton.elim _ _
  have h6 := h5 i (Finset.mem_univ i)
  rw [hu, Measure.restrict_univ, integral_unique] at h6
  have hd (y : E 0) : (extChartAt (𝓡 0) (S.atlasN.center i)).symm y = n := by
    rw [Subsingleton.elim y (extChartAt (𝓡 0) (S.atlasN.center i) n)]
    exact (extChartAt (𝓡 0) (S.atlasN.center i)).left_inv hs
  rw [hd] at h6
  have h7 : (volume : Measure (E 0)).real Set.univ ≠ 0 := by
    simp [Measure.real, ENNReal.toReal_eq_zero_iff]
    exact NeZero.ne _
  exact (mul_ne_zero h7 hi) h6

lemma unit_zf : formSupNorm (zf cs) ≤ 1 := by
  apply csSup_le
  · exact ⟨_, 0, fun _ => 0, fun i => i.elim0, rfl⟩
  rintro _ ⟨x, v, -, rfl⟩
  change |cs x| ≤ 1
  rw [cos_eq]
  exact Real.abs_cos_le_one _

lemma unit_d : formSupNorm (formExtDeriv (zf cs)) ≤ 1 := by
  apply csSup_le
  · exact ⟨_, 0, fun _ => 0, fun i => by simp, rfl⟩
  rintro _ ⟨x, v, hv, rfl⟩
  let w : E 1 := v 0
  have hn : ‖w‖ ≤ 1 := by
    have H := hv 0
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq] at H ⊢
    exact H
  change |formExtDeriv (zf cs) x (show Fin 1 → E 1 from v)| ≤ 1
  rw [d_cs, abs_mul, abs_neg]
  refine mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) ?_
  exact (PiLp.norm_apply_le (p := 2) (v 0 : E 1) 0).trans hn

lemma current_zero (S : ClosedOrientedSubmanifold 1 C 0) (h : IsHomologicallyTrivial S)
    (β : DiffForm 1 C 0) : submanifoldCurrent S β = 0 := by
  let := S.topN
  let := S.chartsN
  let := S.smoothN
  have := empty_of_triv S h
  have : IsEmpty S.atlasN.ι := ⟨fun i => isEmptyElim (S.atlasN.center i)⟩
  simp [submanifoldCurrent, integrateForm]

noncomputable def val (β : DiffForm 1 C 0) (x : C) := β x (fun _ => 0)

lemma val_cont (β : DiffForm 1 C 0) (h : IsSmoothForm β) : Continuous (val β) := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := extChartAt (𝓡 1) x
  have hx : x ∈ e.source := mem_extChartAt_source _
  have hc := (h x).continuousOn.continuousAt
    ((isOpen_extChartAt_target x).mem_nhds (e.map_source hx))
  have hd := hc.comp (continuousAt_extChartAt x)
  let F := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (E 1) ℝ (Fin 0)).symm
  apply (F.continuous.continuousAt.comp hd).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 1) x] with z hz
  change val β z = β (e.symm (e z)) _
  rw [e.left_inv hz]
  exact congrArg (β z) (Subsingleton.elim _ _)

lemma val_le (β : DiffForm 1 C 0) (h : IsSmoothForm β) (hu : formSupNorm β ≤ 1) (x : C) :
    |val β x| ≤ 1 := by
  refine le_trans (le_csSup ?_ ?_) hu
  · obtain ⟨B,hB⟩ := (isCompact_range (val_cont β h).abs).bddAbove
    refine ⟨B, ?_⟩
    rintro _ ⟨z, v, -, rfl⟩
    rw [Subsingleton.elim v (fun _ => 0)]
    exact hB ⟨z, rfl⟩
  · exact ⟨x, fun _ => 0, fun i => i.elim0, rfl⟩

lemma target_compact (x : C) : ∃ K : Set (E 1), IsCompact K ∧ (extChartAt (𝓡 1) x).target ⊆ K := by
  refine ⟨L '' Set.Icc (ctr x) (ctr x + 2 * Real.pi), isCompact_Icc.image L.continuous, ?_⟩
  rw [ext_target, ch_target]
  intro y hy
  exact ⟨L.symm y, Set.Ioo_subset_Icc_self hy, L.apply_symm_apply _⟩

noncomputable def T (A : OrientedAtlas 1 C) (β : DiffForm 1 C 0) :=
  integrateForm A (wedgeForm β (formExtDeriv (zf sn)))

lemma T_eq (A : OrientedAtlas 1 C) (β : DiffForm 1 C 0) :
    T A β = letI := A.fintype
      ∑ i : A.ι, ∫ y in (extChartAt (𝓡 1) (A.center i)).target,
        A.pou i (pr y) * (val β (pr y) * Real.cos (y 0)) := by
  let := A.fintype
  unfold T integrateForm
  refine Finset.sum_congr rfl fun i _ => ?_
  refine setIntegral_congr_fun (isOpen_extChartAt_target _).measurableSet fun y hy => ?_
  simp only [chartForm, mf_symm _ y hy]
  change A.pou i (pr y) * wedgeForm β (formExtDeriv (zf sn)) (pr y)
    (fun k => EuclideanSpace.single k 1) = _
  apply congrArg (A.pou i (pr y) * ·)
  refine (wedge_val β _ (pr y) _).trans ?_
  refine congrArg (val β (pr y) * ·) ?_
  refine (d_sn (pr y) _).trans ?_
  change cs (pr y) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = _
  rw [show cs (pr y) = Real.cos (y 0) from congrFun cs_pr y]
  simp

lemma T_pos (A : OrientedAtlas 1 C) : 0 < T A (zf cs) := by
  let := A.fintype
  rw [T_eq]
  have he (y : E 1) : val (zf cs) (pr y) = Real.cos (y 0) := congrFun cs_pr y
  simp only [he]
  refine Finset.sum_pos' (fun i _ => integral_nonneg fun y =>
    mul_nonneg (A.pou.nonneg i _) (mul_self_nonneg _)) ?_
  obtain ⟨i, hi⟩ : ∃ i, A.pou i 0 ≠ 0 := by
    by_contra! h
    have := A.pou.sum_eq_one (Set.mem_univ (0 : C))
    simp [h] at this
  refine ⟨i, Finset.mem_univ _, ?_⟩
  let e := extChartAt (𝓡 1) (A.center i)
  have hs : (0 : C) ∈ e.source := A.subordinate i (subset_tsupport _ hi)
  have hp : pr (e 0) = 0 := e.left_inv hs
  have hc : Real.cos (e 0 0) = 1 := by
    rw [← he, hp]
    change Real.cos 0 = 1
    exact Real.cos_zero
  have hpr : Continuous pr :=
    (AddCircle.continuous_mk' _).comp (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).continuous
  have hcos : Continuous (fun y : E 1 => Real.cos (y 0)) := by fun_prop
  have hf := ((A.pou i).2.continuous.comp hpr).mul (hcos.mul hcos)
  obtain ⟨K, hK, hsub⟩ := target_compact (A.center i)
  refine (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun y =>
    mul_nonneg (A.pou.nonneg i _) (mul_self_nonneg _))
    ((hf.continuousOn.integrableOn_compact hK).mono_set hsub)).2 ?_
  apply IsOpen.measure_pos volume (hf.isOpen_support.inter (isOpen_extChartAt_target (I := 𝓡 1) (A.center i)))
  refine ⟨e 0, ?_, e.map_source hs⟩
  simp only [Function.mem_support, Pi.mul_apply, Function.comp_apply, hc, hp, mul_one]
  exact hi

lemma T_bdd (A : OrientedAtlas 1 C) :
    ∃ B, ∀ β : DiffForm 1 C 0, IsSmoothForm β → formSupNorm β ≤ 1 → |T A β| ≤ B := by
  let := A.fintype
  refine ⟨∑ i : A.ι, 1 * volume.real (extChartAt (𝓡 1) (A.center i)).target, ?_⟩
  intro β h hu
  rw [T_eq, ← Real.norm_eq_abs]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨K, hK, hsub⟩ := target_compact (A.center i)
  apply norm_setIntegral_le_of_norm_le_const (lt_of_le_of_lt (measure_mono hsub) hK.measure_lt_top)
  intro y _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (A.pou.nonneg i _)]
  exact mul_le_one₀ (A.pou.le_one i _) (by positivity)
    (mul_le_one₀ (val_le β h hu _) (abs_nonneg _) (Real.abs_cos_le_one _))

lemma flat_pos (A : OrientedAtlas 1 C) : 0 < flatNorm (fun β => - T A β) := by
  obtain ⟨B,hB⟩ := T_bdd A
  have hp : 0 < |-T A (zf cs)| := by rw [abs_neg, abs_of_pos (T_pos A)]; exact T_pos A
  refine hp.trans_le (le_csSup ?_ ?_)
  · refine ⟨B, ?_⟩
    rintro _ ⟨β, h, hu, -, rfl⟩
    rw [abs_neg]
    exact hB β h hu
  · exact ⟨zf cs, zf_smooth _ cs_sm, unit_zf, unit_d, rfl⟩

lemma no_seq (A : OrientedAtlas 1 C) (Ss : ℕ → ClosedOrientedSubmanifold 1 C 0)
    (hs : ∀ n, IsHomologicallyTrivial (Ss n))
    (hlim : Tendsto (fun N : ℕ => flatNorm (fun β =>
        ((∑ n ∈ Finset.range (N + 1), submanifoldCurrent (Ss n) β) /
          ((N + 1 : ℕ) : ℝ)) - T A β)) atTop (𝓝 0)) : False := by
  have hz : ∀ n β, submanifoldCurrent (Ss n) β = 0 := fun n => current_zero _ (hs n)
  simp only [hz, Finset.sum_const_zero, zero_div, zero_sub] at hlim
  have he : flatNorm (fun β => - T A β) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  exact (flat_pos A).ne' he

end OMA_Helpers
open OMA_Helpers OMA.S_mo_413168 Filter
open scoped Manifold Topology ContDiff Bundle
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413168.main) := by
  intro h
  obtain ⟨A⟩ := hasAtlas
  have hm : IsContMDiffRiemannianBundle (𝓡 1) ∞ (E 1) (fun x : C => TangentSpace (𝓡 1) x) := inferInstance
  obtain ⟨Ss, hs, hlim⟩ := @h 0 0 C _ _ _ _ _ csC manC rbC hm ic A (zf sn) (zf_smooth _ sn_sm)
  exact no_seq A Ss hs hlim
