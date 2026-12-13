import OMAStatements.S_mo_442914

/-
Crux. Construct a finite-dimensional family of compactly supported perturbations
whose joint k-jet coordinate maps have surjective differentials over interior L.
Here coordDomain imposes the source and target chart conditions, and coordFamily
is the triple consisting of the source coordinate, the target coordinate, and
the positive orders of partial derivatives indexed by the statement. Precisely:

exists_jet_perturbations
    {m n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (Euclid m) M]
    [TopologicalSpace N] [ChartedSpace (Euclid n) N]
    [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 m) ∞ M]
    [T2Space N] [SecondCountableTopology N] [IsManifold (𝓡 n) ∞ N]
    (k : ℕ) (L : Set M) (hL : IsCompact L) (f : SmoothMaps m n M N) :
    ∃ (d : ℕ) (g : Euclid d → SmoothMaps m n M N) (S : Set (Euclid d)),
      IsOpen S ∧ 0 ∈ S ∧ g 0 = f ∧
      (∀ p ∈ S, EqOn (g p) f (interior L)ᶜ) ∧
      ContMDiffOn ((𝓡 d).prod (𝓡 m)) (𝓡 n) ∞
        (fun q : Euclid d × M => g q.1 q.2) (S ×ˢ univ) ∧
      (∀ a b q, q ∈ coordDomain g S a b →
        (chartAt (Euclid m) a).symm q.2 ∈ interior L →
        Surjective (fderiv ℝ (coordFamily k g a b) q))
-/

open Set Filter Metric TopologicalSpace Function
open scoped Topology ContDiff NNReal ENNReal

namespace OMA.RelativeJet

section Straighten

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem straighten {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) {x : E} (hx : x ∈ s)
    (h : Surjective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph E (F × (fderiv ℝ f x).ker),
      x ∈ e.source ∧ e.source ⊆ s ∧ (∀ y, (e y).1 = f y) ∧
      (∀ y ∈ e.source, ∃ A : E ≃L[ℝ] (F × (fderiv ℝ f x).ker),
        HasFDerivAt e (A : E →L[ℝ] _) y) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  let B := fderiv ℝ f x
  haveI : CompleteSpace B.ker := FiniteDimensional.complete ℝ B.ker
  have hfx := (hf x hx).contDiffAt (hs.mem_nhds hx)
  have hb : HasStrictFDerivAt f B x := hfx.hasStrictFDerivAt (by simp)
  let P := B.ker_closedComplemented_of_finiteDimensional_range
  let D := HasStrictFDerivAt.implicitFunctionDataOfComplemented f B hb
    (LinearMap.range_eq_top.2 h) P
  let e₀ := D.toOpenPartialHomeomorph
  have hprod : ContDiffOn ℝ ∞ e₀ s := by
    change ContDiffOn ℝ ∞ (fun y => (f y, (Classical.choose P) (y - x))) s
    exact hf.prodMk (((Classical.choose P).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn)
  have hprodAt := (hprod x hx).contDiffAt (hs.mem_nhds hx)
  let A := D.leftDeriv.equivProdOfSurjectiveOfIsCompl D.rightDeriv D.range_leftDeriv
    D.range_rightDeriv D.isCompl_ker
  have hderiv : HasFDerivAt e₀ (A : E →L[ℝ] _) x := D.hasStrictFDerivAt.hasFDerivAt
  have hn : { y : E | ∃ A : E ≃L[ℝ] (F × B.ker), (A : E →L[ℝ] _) = fderiv ℝ e₀ y } ∈ 𝓝 x := by
    have ha := A.nhds
    rw [← hderiv.fderiv] at ha
    exact (hprodAt.continuousAt_fderiv (by simp)).preimage_mem_nhds ha
  rcases _root_.mem_nhds_iff.1 (inter_mem hn (hs.mem_nhds hx)) with ⟨u, hu, huopen, hxu⟩
  let e := e₀.restrOpen u huopen
  have hsub : e.source ⊆ s := fun y hy => (hu hy.2).2
  have hde : ∀ y ∈ e.source, ∃ A : E ≃L[ℝ] (F × B.ker), HasFDerivAt e (A : E →L[ℝ] _) y := by
    intro y hy
    obtain ⟨A, hA⟩ := (hu hy.2).1
    refine ⟨A, ?_⟩
    rw [hA]
    exact ((hprod y (hsub hy)).contDiffAt (hs.mem_nhds (hsub hy))).differentiableAt (by simp)
      |>.hasFDerivAt
  refine ⟨e, ⟨D.pt_mem_toOpenPartialHomeomorph_source, hxu⟩, hsub, fun _ => rfl,
    hde, hprod.mono hsub, ?_⟩
  intro y hy
  have hy' := e.map_target hy
  obtain ⟨A, hA⟩ := hde (e.symm y) hy'
  have hfwd : ContDiffAt ℝ ∞ e (e.symm y) :=
    (hprod _ (hsub hy')).contDiffAt (hs.mem_nhds (hsub hy'))
  exact (e.contDiffAt_symm hy hA hfwd).contDiffWithinAt

end Straighten
section Flat

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem flat_estimate {f : E → F} {s K : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hKs : K ⊆ s) (hK : Convex ℝ K)
    {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z ∈ K, ‖iteratedFDeriv ℝ d f z‖ ≤ C)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    (hflat : ∀ j, 0 < j → j < d → iteratedFDeriv ℝ j f x = 0) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ ^ d := by
  have aux (r j : ℕ) (hjd : j + r = d) (hr : 0 < r) (z : E) (hz : z ∈ K) :
      ‖iteratedFDeriv ℝ j f z - iteratedFDeriv ℝ j f x‖ ≤ C * ‖z - x‖ ^ r := by
    induction r generalizing j z with
    | zero => omega
    | succ r ih =>
      have hseg := hK.segment_subset hx hz
      have hball : segment ℝ x z ⊆ closedBall x ‖z - x‖ :=
        (convex_closedBall x _).segment_subset (mem_closedBall_self (norm_nonneg _))
          (by rw [mem_closedBall, dist_eq_norm])
      rw [pow_succ, ← mul_assoc]
      refine Convex.norm_image_sub_le_of_norm_fderiv_le
          (𝕜 := ℝ) (f := iteratedFDeriv ℝ j f) (s := segment ℝ x z) (fun w hw => ?_) (fun w hw => ?_)
          (convex_segment x z) (left_mem_segment ..) (right_mem_segment ..)
      · exact (hf w (hKs (hseg hw))).contDiffAt (hs.mem_nhds (hKs (hseg hw)))
          |>.differentiableAt_iteratedFDeriv (by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
      · rw [norm_fderiv_iteratedFDeriv]
        by_cases hr₀ : r = 0
        · subst r
          have he : j + 1 = d := by omega
          rw [he, pow_zero, mul_one]
          exact hbound w (hseg hw)
        · have hw' := ih (j + 1) (by omega) (by omega) w (hseg hw)
          rw [hflat (j + 1) (by omega) (by omega), sub_zero] at hw'
          have hb : ‖w - x‖ ≤ ‖z - x‖ := by simpa [dist_eq_norm] using hball hw
          exact hw'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb _) hC)
  have h := aux d 0 (Nat.zero_add d) hd y hy
  rwa [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply,
    ← map_sub, LinearIsometryEquiv.norm_map] at h

private theorem isMeagre_image_flat {f : E → F} [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (hF : 0 < Module.finrank ℝ F)
    {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    IsMeagre (f '' {x ∈ s | ∀ j : ℕ, 0 < j → iteratedFDeriv ℝ j f x = 0}) := by
  let A : Set E := {x ∈ s | ∀ j : ℕ, 0 < j → iteratedFDeriv ℝ j f x = 0}
  have hall (x : E) (hx : x ∈ A) : ∃ r > 0, closedBall x r ⊆ s := by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (hs.mem_nhds hx.1)
    exact ⟨r / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
  choose! r hr hsub using hall
  obtain ⟨t, htA, htc, ht⟩ := countable_cover_nhdsWithin
    (s := A) (f := fun x => closedBall x (r x))
    (fun x hx => mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (hr x hx)))
  change IsMeagre (f '' A)
  refine IsMeagre.mono (t := f '' A) (s := ⋃ x ∈ t, f '' (A ∩ closedBall x (r x))) ?_
    (isMeagre_biUnion htc (fun x hx => ?_))
  · rintro y ⟨z, hz, rfl⟩
    rcases mem_iUnion₂.1 (ht hz) with ⟨w, hw, hzw⟩
    exact mem_iUnion₂.2 ⟨w, hw, mem_image_of_mem f ⟨hz, hzw⟩⟩
  · let K := closedBall x (r x)
    have hKs : K ⊆ s := hsub x (htA hx)
    have hKc : IsCompact K := isCompact_closedBall _ _
    have hdcont (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ j f) K := by
      intro y hy
      have hny := hs.mem_nhds (hKs hy)
      exact (((hf y (hKs hy)).contDiffAt hny).continuousAt_iteratedFDeriv
        (k := j) (WithTop.coe_le_coe.mpr le_top)).continuousWithinAt
    have hAc : IsCompact (A ∩ K) := by
      have hclosed : IsClosed ((↑) ⁻¹' A : Set K) := by
        have he : ((↑) ⁻¹' A : Set K) =
            ⋂ j : {j : ℕ // 0 < j}, (fun y : K => iteratedFDeriv ℝ j.val f y.val) ⁻¹' {0} := by
          ext y
          simp only [mem_preimage, mem_iInter, mem_singleton_iff, Subtype.forall]
          exact and_iff_right (hKs y.property)
        rw [he]
        exact isClosed_iInter (fun j => isClosed_singleton.preimage
          (continuousOn_iff_continuous_restrict.mp (hdcont j.val)))
      haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc
      have him := hclosed.isCompact.image (continuous_subtype_val : Continuous (Subtype.val : K → E))
      simpa [image_preimage_eq_inter_range] using him
    have him : IsCompact (f '' (A ∩ K)) := hAc.image_of_continuousOn
      (hf.continuousOn.mono (inter_subset_right.trans hKs))
    let d := Module.finrank ℝ E + 1
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hdcont d)
    let Cpos : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
    have hco : ENNReal.ofReal (Cpos : ℝ) = (Cpos : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    have hholder : HolderOnWith Cpos (d : ℝ≥0) f (A ∩ K) := by
      intro y hy z hz
      have h := flat_estimate hs hf hKs (convex_closedBall _ _) (d := d) (by dsimp [d]; omega)
        Cpos.property (fun w hw => (hC w hw).trans (le_max_left _ _)) hz.2 hy.2
        (fun j hj _ => hz.1.2 j hj)
      have hh := ENNReal.ofReal_le_ofReal h
      rw [ENNReal.ofReal_mul Cpos.property] at hh
      erw [hco, ENNReal.ofReal_pow (norm_nonneg _)] at hh
      simpa only [edist_dist, dist_eq_norm, NNReal.coe_natCast, ENNReal.rpow_natCast] using hh
    have hdim : dimH (f '' (A ∩ K)) < Module.finrank ℝ F := by
      refine (hholder.dimH_image_le (by norm_cast; dsimp [d]; omega)).trans_lt ?_
      refine ENNReal.div_lt_of_lt_mul ?_
      rw [ENNReal.coe_natCast, ← Nat.cast_mul]
      apply (dimH_mono (subset_univ _)).trans_lt
      rw [Real.dimH_univ_eq_finrank]
      exact_mod_cast (show Module.finrank ℝ E < Module.finrank ℝ F * d by
        have h := Nat.mul_le_mul_right d (show 1 ≤ Module.finrank ℝ F by omega)
        rw [one_mul] at h
        exact (Nat.lt_succ_self _).trans_le h)
    exact (him.isClosed.isNowhereDense_iff.mpr
      (interior_eq_empty_iff_dense_compl.mpr (dense_compl_of_dimH_lt_finrank hdim))).isMeagre

end Flat

universe u

open Function
open ContinuousLinearMap (fst snd inl inr)

private def SardBelow (d : ℕ) : Prop :=
  ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    Module.finrank ℝ E < d →
    ∀ (s : Set E) (f : E → F), IsOpen s → ContDiffOn ℝ ∞ f s →
    IsMeagre (f '' {x ∈ s | ¬ Surjective (fderiv ℝ f x)})

private theorem meagre_image_of_locally {E F : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [TopologicalSpace F] {f : E → F} {A : Set E}
    (h : ∀ x ∈ A, ∃ K ∈ 𝓝 x, IsMeagre (f '' (A ∩ K))) : IsMeagre (f '' A) := by
  classical
  choose! K hKn hK using h
  obtain ⟨t, htA, htc, ht⟩ := countable_cover_nhdsWithin (s := A) (f := K)
    (fun x hx => mem_nhdsWithin_of_mem_nhds (hKn x hx))
  refine IsMeagre.mono (t := f '' A) (s := ⋃ x ∈ t, f '' (A ∩ K x)) ?_
    (isMeagre_biUnion htc (fun x hx => hK x (htA hx)))
  rintro y ⟨z, hz, rfl⟩
  rcases mem_iUnion₂.1 (ht hz) with ⟨w, hw, hzw⟩
  exact mem_iUnion₂.2 ⟨w, hw, mem_image_of_mem f ⟨hz, hzw⟩⟩

private theorem continuousLinear_surjective_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    IsOpen {L : E →L[ℝ] F | Surjective L} := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  refine isOpen_iff_mem_nhds.2 fun L hL => ?_
  obtain ⟨R, hR⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hL)
  have hc : Continuous fun A : E →L[ℝ] F => A.comp R :=
    ((ContinuousLinearMap.compL ℝ F E F).flip R).continuous
  have hunit : IsUnit (L.comp R) := by rw [hR]; exact isUnit_one
  refine Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds
    (Units.isOpen.mem_nhds (x := L.comp R) hunit)) ?_
  intro A hA
  change Surjective A
  intro y
  obtain ⟨z, hz⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hA).2 y
  exact ⟨R z, hz⟩

private theorem critical_compact {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {s K : Set E} {f : E → F} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hKc : IsCompact K) (hKs : K ⊆ s) :
    IsCompact ({x ∈ s | ¬ Surjective (fderiv ℝ f x)} ∩ K) := by
  let A := {x ∈ s | ¬ Surjective (fderiv ℝ f x)}
  have hcd : ContinuousOn (fderiv ℝ f) K :=
    (hf.fderiv_of_isOpen (m := 0) hs (by simp)).continuousOn.mono hKs
  have hclosed : IsClosed ((↑) ⁻¹' A : Set K) := by
    have he : ((↑) ⁻¹' A : Set K) =
        (fun y : K => fderiv ℝ f y.val) ⁻¹' {L : E →L[ℝ] F | Surjective L}ᶜ := by
      ext y
      exact and_iff_right (hKs y.property)
    rw [he]
    exact continuousLinear_surjective_open.isClosed_compl.preimage
      (continuousOn_iff_continuous_restrict.mp hcd)
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have him := hclosed.isCompact.image (continuous_subtype_val : Continuous (Subtype.val : K → E))
  simpa [image_preimage_eq_inter_range] using him

private theorem exists_detect_derivative {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E →L[ℝ] F} (hL : L ≠ 0) :
    ∃ p : F →L[ℝ] ℝ, Surjective p ∧ Surjective (p.comp L) := by
  have hy : ∃ y, L y ≠ 0 := by
    by_contra! h
    exact hL (ContinuousLinearMap.ext h)
  obtain ⟨y, hy⟩ := hy
  obtain ⟨p, _, hp⟩ := exists_dual_vector ℝ (L y) (norm_ne_zero_iff.mpr hy)
  have hp' : p (L y) ≠ 0 := hp ▸ norm_ne_zero_iff.mpr hy
  refine ⟨p, ?_, ?_⟩
  · exact LinearMap.surjective_iff_ne_zero.2 fun hz =>
      hp' (congrArg (fun A : F →ₗ[ℝ] ℝ => A (L y)) hz)
  · exact LinearMap.surjective_iff_ne_zero.2 fun hz =>
      hp' (congrArg (fun A : E →ₗ[ℝ] ℝ => A y) hz)

private noncomputable def splitLinear {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (p : E →L[ℝ] F)
    (hp : Surjective p) : E ≃L[ℝ] (F × p.ker) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  letI : CompleteSpace p.ker := FiniteDimensional.complete ℝ p.ker
  let P := p.ker_closedComplemented_of_finiteDimensional_range
  exact p.equivProdOfSurjectiveOfIsCompl (Classical.choose P) (LinearMap.range_eq_top.2 hp)
    (LinearMap.range_eq_of_proj (Classical.choose_spec P))
    (LinearMap.isCompl_of_proj (Classical.choose_spec P))

private theorem splitLinear_fst {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (p : E →L[ℝ] F)
    (hp : Surjective p) (x : E) : (splitLinear p hp x).1 = p x := rfl

private theorem finrank_ker_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : E →L[ℝ] ℝ) (hp : Surjective p) :
    Module.finrank ℝ p.ker < Module.finrank ℝ E := by
  have h := (splitLinear p hp).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at h
  omega

private theorem derivative_slice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × E → ℝ × F} {s : Set (ℝ × E)}
    (hs : IsOpen s) (hG : ContDiffOn ℝ ∞ G s) (hfst : ∀ q ∈ s, (G q).1 = q.1)
    {q : ℝ × E} (hq : q ∈ s)
    (hslice : Surjective (fderiv ℝ (fun y => (G (q.1, y)).2) q.2)) :
    Surjective (fderiv ℝ G q) := by
  let D := fderiv ℝ G q
  have hD : HasFDerivAt G D q := ((hG q hq).contDiffAt (hs.mem_nhds hq)).differentiableAt
    (by simp) |>.hasFDerivAt
  have hfirst : (fst ℝ ℝ F).comp D = fst ℝ ℝ E := by
    refine HasFDerivAt.unique (x := q) ?_ (fst ℝ ℝ E).hasFDerivAt
    exact ((fst ℝ ℝ F).hasFDerivAt.comp q hD).congr_of_eventuallyEq
      (Filter.mem_of_superset (hs.mem_nhds hq) fun z hz => (hfst z hz).symm)
  have hsecond : fderiv ℝ (fun y => (G (q.1, y)).2) q.2 =
      (snd ℝ ℝ F).comp (D.comp (inr ℝ ℝ E)) := by
    have hin : HasFDerivAt (fun y : E => (q.1, y)) (inr ℝ ℝ E) q.2 := by
      exact (hasFDerivAt_const q.2 (c := q.1)).prodMk (hasFDerivAt_id q.2)
    have hcomp := ((snd ℝ ℝ F).hasFDerivAt.comp q.2 (hD.comp q.2 hin)).fderiv
    simpa only [Function.comp_def, Prod.mk.eta, ContinuousLinearMap.coe_snd'] using hcomp
  intro p
  obtain ⟨v, hv⟩ := hslice (p.2 - (D (p.1, 0)).2)
  rw [hsecond] at hv
  refine ⟨(p.1, 0) + (0, v), ?_⟩
  change D ((p.1, 0) + (0, v)) = p
  rw [map_add]
  apply Prod.ext
  · have h (x : ℝ × E) : (D x).1 = x.1 := DFunLike.congr_fun hfirst x
    simp only [Prod.fst_add, h, add_zero]
  · simp only [Prod.snd_add]
    have hv' : (D (0, v)).2 = p.2 - (D (p.1, 0)).2 := hv
    rw [hv', add_sub_cancel]

section SardSteps

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem sard_positive_rank (ih : SardBelow.{u} (Module.finrank ℝ E))
    {s : Set E} {f : E → F} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    IsMeagre (f '' {x ∈ s | ¬ Surjective (fderiv ℝ f x) ∧ fderiv ℝ f x ≠ 0}) := by
  apply meagre_image_of_locally
  intro x hx
  obtain ⟨p, hp, hp'⟩ := exists_detect_derivative hx.2.2
  let A := {x ∈ s | ¬ Surjective (fderiv ℝ f x)}
  let g := p ∘ f
  have hg : ContDiffOn ℝ ∞ g s := p.contDiff.comp_contDiffOn hf
  have heq (z : E) (hz : z ∈ s) : fderiv ℝ g z = p.comp (fderiv ℝ f z) := by
    exact (p.hasFDerivAt.comp z
      (((hf z hz).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv
  obtain ⟨e, hxe, hes, hefst, hde, he, hesymm⟩ := straighten hs hg hx.1 (by rwa [heq x hx.1])
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds hxe)
  let K := closedBall x (r / 2)
  have hKe : K ⊆ e.source := (closedBall_subset_ball (by linarith)).trans hrsub
  refine ⟨K, closedBall_mem_nhds _ (by positivity), IsMeagre.mono (s := f '' (A ∩ K)) ?_ ?_⟩
  · exact image_mono (inter_subset_inter_left _ fun y hy => ⟨hy.1, hy.2.1⟩)
  let J := splitLinear p hp
  let B := (fderiv ℝ g x).ker
  let G : ℝ × B → ℝ × p.ker := J ∘ f ∘ e.symm
  have hG : ContDiffOn ℝ ∞ G e.target := J.contDiff.comp_contDiffOn
    (hf.comp hesymm (fun y hy => hes (e.map_target hy)))
  have hGfst (q : ℝ × B) (hq : q ∈ e.target) : (G q).1 = q.1 := by
    change (J (f (e.symm q))).1 = q.1
    rw [splitLinear_fst]
    change g (e.symm q) = q.1
    rw [← hefst (e.symm q), e.right_inv hq]
  have hcomp : IsCompact ((J ∘ f) '' (A ∩ K)) :=
    (critical_compact hs hf (isCompact_closedBall _ _) (hKe.trans hes)).image_of_continuousOn
      (J.continuous.comp_continuousOn (hf.continuousOn.mono (inter_subset_right.trans (hKe.trans hes))))
  have hmeagre : IsMeagre ((J ∘ f) '' (A ∩ K)) := by
    apply IsNowhereDense.isMeagre
    apply hcomp.isClosed.isNowhereDense_iff.mpr
    by_contra hnon
    obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr hnon
    let W := (fun y : p.ker => (q.1, y)) ⁻¹' interior ((J ∘ f) '' (A ∩ K))
    have hW : IsOpen W := isOpen_interior.preimage (continuous_const.prodMk continuous_id)
    have hWne : W.Nonempty := ⟨q.2, hq⟩
    let U := (fun y : B => (q.1, y)) ⁻¹' e.target
    have hU : IsOpen U := e.open_target.preimage (continuous_const.prodMk continuous_id)
    let Gq := fun y : B => (G (q.1, y)).2
    have hGq : ContDiffOn ℝ ∞ Gq U := contDiff_snd.comp_contDiffOn
      (hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy => hy)
    have hBd : Module.finrank ℝ B < Module.finrank ℝ E :=
      finrank_ker_lt (fderiv ℝ g x) (by rwa [heq x hx.1])
    have hm := ih B p.ker hBd U Gq hU hGq
    have hsub : W ⊆ Gq '' {y ∈ U | ¬ Surjective (fderiv ℝ Gq y)} := by
      intro y hy
      obtain ⟨z, hz, hzy⟩ := interior_subset hy
      have hzs : z ∈ s := hz.1.1
      have hze := hKe hz.2
      have hq' := e.map_source hze
      have heq1 : (e z).1 = q.1 := by
        rw [hefst, show g z = (J (f z)).1 from (splitLinear_fst p hp (f z)).symm]
        have hfst := congrArg (fun w : ℝ × p.ker => w.1) hzy
        exact hfst
      have hqeq : (q.1, (e z).2) = e z := Prod.ext heq1.symm rfl
      have hGe : G (e z) = (q.1, y) := by
        change J (f (e.symm (e z))) = _
        rwa [e.left_inv hze]
      refine ⟨(e z).2, ⟨show (q.1, (e z).2) ∈ e.target by rwa [hqeq], ?_⟩,
        show (G (q.1, (e z).2)).2 = y by rw [hqeq, hGe]⟩
      intro hsurj
      have hsurjG : Surjective (fderiv ℝ G (e z)) := by
        apply derivative_slice e.open_target hG hGfst hq'
        simpa only [heq1, Gq] using hsurj
      obtain ⟨D, hD⟩ := hde z hze
      have hDs : HasFDerivAt e.symm (D.symm : _ →L[ℝ] _) (e z) := by
        apply e.hasFDerivAt_symm hq'
        rwa [e.left_inv hze]
      have hdf : HasFDerivAt f (fderiv ℝ f z) (e.symm (e z)) := by
        rw [e.left_inv hze]
        exact ((hf z hzs).contDiffAt (hs.mem_nhds hzs)).differentiableAt (by simp)
          |>.hasFDerivAt
      let Jlin : F →L[ℝ] ℝ × p.ker := J
      have heqD : fderiv ℝ G (e z) = Jlin.comp
          ((fderiv ℝ f z).comp (D.symm : _ →L[ℝ] _)) :=
        (Jlin.hasFDerivAt.comp (e z) (hdf.comp (e z) hDs)).fderiv
      apply hz.1.2
      intro w
      obtain ⟨v, hv⟩ := hsurjG (J w)
      rw [heqD] at hv
      exact ⟨D.symm v, J.injective hv⟩
    obtain ⟨y, hyW, hyc⟩ := (dense_of_mem_residual hm).inter_open_nonempty W hW hWne
    exact hyc (hsub hyW)
  have heqim : J '' (f '' (A ∩ K)) = (J ∘ f) '' (A ∩ K) := image_image _ _ _
  rw [← heqim] at hmeagre
  simpa [image_image] using J.symm.toHomeomorph.isInducing.isMeagre_image hmeagre

private theorem sard_zero_rank_stratum (ih : SardBelow.{u} (Module.finrank ℝ E))
    [Nontrivial F] {s : Set E} {f : E → F} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {j : ℕ} (hj : 0 < j) :
    IsMeagre (f '' {x ∈ s | (∀ l : ℕ, 0 < l → l ≤ j → iteratedFDeriv ℝ l f x = 0) ∧
      iteratedFDeriv ℝ (j + 1) f x ≠ 0}) := by
  apply meagre_image_of_locally
  intro x hx
  let H := iteratedFDeriv ℝ j f
  have hH : ContDiffOn ℝ ∞ H s := by
    intro y hy
    exact (((hf y hy).contDiffAt (hs.mem_nhds hy)).iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  have hn : fderiv ℝ H x ≠ 0 := by
    intro h
    apply hx.2.2
    have hn := norm_fderiv_iteratedFDeriv (𝕜 := ℝ) (f := f) (x := x) (n := j)
    apply norm_eq_zero.mp
    rw [← hn]
    change ‖fderiv ℝ H x‖ = 0
    rw [h]
    exact @norm_zero (E →L[ℝ] E [×j]→L[ℝ] F) _
  obtain ⟨p, hp, hp'⟩ := exists_detect_derivative hn
  let g := p ∘ H
  have hg : ContDiffOn ℝ ∞ g s := p.contDiff.comp_contDiffOn hH
  have hg' : fderiv ℝ g x = p.comp (fderiv ℝ H x) :=
    (p.hasFDerivAt.comp x
      (((hH x hx.1).contDiffAt (hs.mem_nhds hx.1)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hsurg : Surjective (fderiv ℝ g x) := by rwa [hg']
  obtain ⟨e, hxe, hes, hefst, hde, he, hesymm⟩ := straighten hs hg hx.1 hsurg
  let B := (fderiv ℝ g x).ker
  let U := (fun y : B => ((0 : ℝ), y)) ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage (continuous_const.prodMk continuous_id)
  let Ψ := fun y : B => e.symm (0, y)
  have hΨ : ContDiffOn ℝ ∞ Ψ U :=
    hesymm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy => hy
  have hFΨ : ContDiffOn ℝ ∞ (f ∘ Ψ) U := hf.comp hΨ
    (fun _ hy => hes (e.map_target hy))
  have hm := ih B F (finrank_ker_lt _ hsurg) U (f ∘ Ψ) hU hFΨ
  refine ⟨e.source, e.open_source.mem_nhds hxe, hm.mono ?_⟩
  rintro y ⟨z, hz, rfl⟩
  have hz' : (e z).1 = 0 := by
    rw [hefst]
    change p (iteratedFDeriv ℝ j f z) = 0
    simp [hz.1.2.1 j hj le_rfl]
  have hze : (0, (e z).2) = e z := Prod.ext hz'.symm rfl
  have hzU : (e z).2 ∈ U := by
    change (0, (e z).2) ∈ e.target
    rw [hze]
    exact e.map_source hz.2
  have hΨz : Ψ (e z).2 = z := by change e.symm (0, (e z).2) = z; rw [hze, e.left_inv hz.2]
  refine ⟨(e z).2, ⟨hzU, ?_⟩, show f (Ψ (e z).2) = f z by rw [hΨz]⟩
  have hd : fderiv ℝ f z = 0 := by
    apply norm_eq_zero.mp
    rw [← norm_iteratedFDeriv_one, hz.1.2.1 1 (by decide) (by omega), norm_zero]
  have hdf : HasFDerivAt f (0 : E →L[ℝ] F) (Ψ (e z).2) := by
    rw [hΨz, ← hd]
    exact ((hf z hz.1.1).contDiffAt (hs.mem_nhds hz.1.1)).differentiableAt (by simp)
      |>.hasFDerivAt
  have hdΨ := ((hΨ _ hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
    |>.hasFDerivAt
  rw [(hdf.comp _ hdΨ).fderiv, ContinuousLinearMap.zero_comp]
  intro hsur
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  obtain ⟨w, hw⟩ := hsur v
  exact hv hw.symm

end SardSteps

private theorem sardBelow (d : ℕ) : SardBelow.{u} d := by
  classical
  induction d with
  | zero =>
    intro E F _ _ _ _ _ _ hd
    omega
  | succ d ih =>
    intro E F _ _ _ _ _ _ hd s f hs hf
    by_cases hlt : Module.finrank ℝ E < d
    · exact ih E F hlt s f hs hf
    have hdim : Module.finrank ℝ E = d := by omega
    rw [← hdim] at ih
    rcases subsingleton_or_nontrivial F with hF | hF
    · have hsurj (x : E) : Surjective (fderiv ℝ f x) :=
        fun y => ⟨0, Subsingleton.elim _ _⟩
      simpa only [hsurj, not_true, and_false, setOf_false, image_empty] using
        (IsMeagre.empty : IsMeagre (∅ : Set F))
    haveI : Nontrivial F := hF
    let A := {x ∈ s | ¬ Surjective (fderiv ℝ f x) ∧ fderiv ℝ f x ≠ 0}
    let B := {x ∈ s | ∀ l : ℕ, 0 < l → iteratedFDeriv ℝ l f x = 0}
    let C := fun j : {j : ℕ // 0 < j} =>
      {x ∈ s | (∀ l : ℕ, 0 < l → l ≤ j.val → iteratedFDeriv ℝ l f x = 0) ∧
        iteratedFDeriv ℝ (j.val + 1) f x ≠ 0}
    have hA : IsMeagre (f '' A) := sard_positive_rank ih hs hf
    have hB : IsMeagre (f '' B) := isMeagre_image_flat Module.finrank_pos hs hf
    have hC : IsMeagre (⋃ j, f '' C j) :=
      isMeagre_iUnion fun j => sard_zero_rank_stratum ih hs hf j.property
    refine ((hA.union hB).union hC).mono ?_
    rintro y ⟨x, hx, rfl⟩
    by_cases hz : fderiv ℝ f x = 0
    · by_cases hflat : ∀ l : ℕ, 0 < l → iteratedFDeriv ℝ l f x = 0
      · exact Or.inl (Or.inr (mem_image_of_mem f (show x ∈ B from ⟨hx.1, hflat⟩)))
      · have hex : ∃ l : ℕ, 0 < l ∧ iteratedFDeriv ℝ l f x ≠ 0 := by
          push_neg at hflat
          exact hflat
        have hone : iteratedFDeriv ℝ 1 f x = 0 := by
          apply norm_eq_zero.mp
          rw [norm_iteratedFDeriv_one, hz, norm_zero]
        let r := Nat.find hex
        have hr := Nat.find_spec hex
        change 0 < r ∧ iteratedFDeriv ℝ r f x ≠ 0 at hr
        have hr' : 1 < r := by
          by_contra! h
          have h : r = 1 := by omega
          exact hr.2 (h ▸ hone)
        let j : {j : ℕ // 0 < j} := ⟨r - 1, by omega⟩
        have hjs : j.val + 1 = r := by dsimp [j]; omega
        apply Or.inr
        refine mem_iUnion.mpr ⟨j, mem_image_of_mem f ?_⟩
        refine ⟨hx.1, ?_, ?_⟩
        ·
          intro l hl hlj
          by_contra hh
          exact Nat.find_min hex (show l < r by omega) ⟨hl, hh⟩
        · rw [hjs]
          exact hr.2
    · exact Or.inl (Or.inl (mem_image_of_mem f (show x ∈ A from ⟨hx.1, hx.2, hz⟩)))

private theorem smooth_sard {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {s : Set E} {f : E → F} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    IsMeagre (f '' {x ∈ s | ¬ Surjective (fderiv ℝ f x)}) :=
  sardBelow (Module.finrank ℝ E + 1) E F (Nat.lt_succ_self _) s f hs hf

section Parametric

open ContinuousLinearMap (fst inr)

variable {P E F : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem meagre_bad_parameters {s : Set (P × E)} {H : P × E → F}
    (hs : IsOpen s) (hH : ContDiffOn ℝ ∞ H s)
    (hsub : ∀ q ∈ s, H q = 0 → Surjective (fderiv ℝ H q)) :
    IsMeagre (Prod.fst '' {q ∈ s | H q = 0 ∧
      ¬ Surjective (fderiv ℝ (fun x => H (q.1, x)) q.2)}) := by
  apply meagre_image_of_locally
  intro q hq
  obtain ⟨e, hqe, hes, hefst, hde, he, hesymm⟩ :=
    straighten hs hH hq.1 (hsub q hq.1 hq.2.1)
  let B := (fderiv ℝ H q).ker
  let U := (fun y : B => ((0 : F), y)) ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage (continuous_const.prodMk continuous_id)
  let Ψ := fun y : B => e.symm (0, y)
  have hΨ : ContDiffOn ℝ ∞ Ψ U :=
    hesymm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy => hy
  let Φ := fun y : B => (Ψ y).1
  have hΦ : ContDiffOn ℝ ∞ Φ U := contDiff_fst.comp_contDiffOn hΨ
  refine ⟨e.source, e.open_source.mem_nhds hqe, (smooth_sard hU hΦ).mono ?_⟩
  rintro p ⟨z, hz, rfl⟩
  have hze : (0, (e z).2) = e z := Prod.ext ((hefst z).trans hz.1.2.1).symm rfl
  have hzt := e.map_source hz.2
  have hzU : (e z).2 ∈ U := by change (0, (e z).2) ∈ e.target; rwa [hze]
  have hΨz : Ψ (e z).2 = z := by change e.symm (0, (e z).2) = z; rw [hze, e.left_inv hz.2]
  refine ⟨(e z).2, ⟨hzU, ?_⟩, congrArg Prod.fst hΨz⟩
  intro hsur
  obtain ⟨A, hA⟩ := hde z hz.2
  have hin (R S : Type u) [NormedAddCommGroup R] [NormedSpace ℝ R]
      [NormedAddCommGroup S] [NormedSpace ℝ S] (r : R) (y : S) :
      HasFDerivAt (fun y' : S => (r, y')) (inr ℝ R S) y :=
    (hasFDerivAt_const y (c := r)).prodMk (hasFDerivAt_id y)
  have hAinv : HasFDerivAt e.symm (A.symm : (F × B) →L[ℝ] P × E) (e z) := by
    apply e.hasFDerivAt_symm hzt
    rwa [e.left_inv hz.2]
  have hAinv' : HasFDerivAt e.symm (A.symm : (F × B) →L[ℝ] P × E) (0, (e z).2) :=
    hze.symm ▸ hAinv
  have hΦD : fderiv ℝ Φ (e z).2 =
      (fst ℝ P E).comp ((A.symm : (F × B) →L[ℝ] P × E).comp (inr ℝ F B)) :=
    ((fst ℝ P E).hasFDerivAt.comp (e z).2 (hAinv'.comp (e z).2 (hin F B 0 (e z).2))).fderiv
  have hHD : HasFDerivAt H ((fst ℝ F B).comp (A : P × E →L[ℝ] F × B)) z := by
    have heq : (fun y => (e y).1) = H := funext hefst
    exact ((fst ℝ F B).hasFDerivAt.comp z hA).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq heq.symm)
  have hslice : fderiv ℝ (fun x => H (z.1, x)) z.2 =
      ((fst ℝ F B).comp (A : P × E →L[ℝ] F × B)).comp (inr ℝ P E) :=
    (hHD.comp z.2 (hin P E z.1 z.2)).fderiv
  apply hz.1.2.2
  intro w
  let v := A.symm (w, 0)
  obtain ⟨t, ht⟩ := hsur v.1
  rw [hΦD] at ht
  let k := A.symm (0, t)
  have htk : k.1 = v.1 := ht
  have hinr : (0, (v - k).2) = v - k := by
    refine Prod.ext ?_ rfl
    change 0 = v.1 - k.1
    rw [htk, sub_self]
  use (v - k).2
  rw [hslice]
  change (A (0, (v - k).2)).1 = w
  rw [hinr, map_sub]
  have hv : A v = (w, 0) := A.apply_symm_apply _
  have hk : A k = (0, t) := A.apply_symm_apply _
  rw [hv, hk]
  exact sub_zero _

end Parametric

open OMA.S_mo_442914
open scoped Manifold

section Transverse

variable {m n k c : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (Euclid m) M]
  [TopologicalSpace N] [ChartedSpace (Euclid n) N]
  [SecondCountableTopology M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private def coordDomain (g : P → SmoothMaps m n M N) (S : Set P) (a : M) (b : N) :
    Set (P × Euclid m) :=
  {q | q.1 ∈ S ∧ q.2 ∈ (chartAt (Euclid m) a).target ∧
    g q.1 ((chartAt (Euclid m) a).symm q.2) ∈ (chartAt (Euclid n) b).source}

private noncomputable def coordFamily (k : ℕ) (g : P → SmoothMaps m n M N) (a : M) (b : N)
    (q : P × Euclid m) : JetCoordinates m n k :=
  sectionCoordinates k a b (g q.1) q.2

private theorem jet_coordinates_some (g : SmoothMaps m n M N) {a : M} {b : N} {x : M}
    {z : JetCoordinates m n k} :
    (jet k g x).val.coordinates a b = some z ↔
      x ∈ (chartAt (Euclid m) a).source ∧ g x ∈ (chartAt (Euclid n) b).source ∧
      sectionCoordinates k a b g (chartAt (Euclid m) a x) = z := by
  classical
  by_cases h : x ∈ (chartAt (Euclid m) a).source ∧ g x ∈ (chartAt (Euclid n) b).source
  · simp [jet, jetData, h]
  · simp [jet, jetData, h, ← and_assoc]

private theorem meagre_jet_failure (g : P → SmoothMaps m n M N) (S : Set P)
    (Q : Set M) (V : Set (Jet m n k M N)) (hV : IsJetSubmanifold V c)
    (hopen : ∀ a b, IsOpen (coordDomain g S a b))
    (hdiff : ∀ a b, ContDiffOn ℝ ∞ (coordFamily k g a b) (coordDomain g S a b))
    (hfull : ∀ a b q, q ∈ coordDomain g S a b →
      (chartAt (Euclid m) a).symm q.2 ∈ Q →
      Surjective (fderiv ℝ (coordFamily k g a b) q)) :
    IsMeagre {p ∈ S | ∃ x ∈ Q, jet k (g p) x ∈ V ∧
      ¬ ∃ (a : M) (b : N) (z : JetCoordinates m n k) (h : JetCoordinates m n k → Euclid c),
        (jet k (g p) x).val.coordinates a b = some z ∧ DefinesJetSubmanifold V a b z h ∧
        Surjective (fderiv ℝ (h ∘ sectionCoordinates k a b (g p)) (chartAt (Euclid m) a x))} := by
  let Good := fun p x =>
    ∃ (a : M) (b : N) (z : JetCoordinates m n k) (h : JetCoordinates m n k → Euclid c),
        (jet k (g p) x).val.coordinates a b = some z ∧ DefinesJetSubmanifold V a b z h ∧
        Surjective (fderiv ℝ (h ∘ sectionCoordinates k a b (g p)) (chartAt (Euclid m) a x))
  let A := {q : P × M | q.1 ∈ S ∧ q.2 ∈ Q ∧ jet k (g q.1) q.2 ∈ V ∧ ¬ Good q.1 q.2}
  have hbad : IsMeagre (Prod.fst '' A) := by
    apply meagre_image_of_locally
    intro q hq
    obtain ⟨a, b, z, h, habz, hdef⟩ := hV _ hq.2.2.1
    obtain ⟨U, hUo, hzU, hhd, hsur, hiff⟩ := hdef
    let e := chartAt (Euclid m) a
    let C := coordFamily k g a b
    let D := coordDomain g S a b
    let t := (q.1, e q.2)
    let H := h ∘ C
    obtain ⟨hqa, hqb, hqz⟩ := (jet_coordinates_some (g q.1)).mp habz
    have ht : t ∈ D := by
      refine ⟨hq.1, e.map_source hqa, ?_⟩
      change g q.1 (e.symm (e q.2)) ∈ (chartAt (Euclid n) b).source
      rwa [e.left_inv hqa]
    have htC : C t = z := hqz
    let D' := D ∩ C ⁻¹' U
    have hoD' : IsOpen D' := (hdiff a b).continuousOn.isOpen_inter_preimage (hopen a b) hUo
    have htD' : t ∈ D' := ⟨ht, by change C t ∈ U; rwa [htC]⟩
    have hHd : ContDiffOn ℝ ∞ H D' :=
      hhd.comp ((hdiff a b).mono inter_subset_left) (fun _ hy => hy.2)
    have hDC : HasFDerivAt C (fderiv ℝ C t) t :=
      (((hdiff a b t ht).contDiffAt ((hopen a b).mem_nhds ht)).differentiableAt
        (by simp)).hasFDerivAt
    have hDh : HasFDerivAt h (fderiv ℝ h (C t)) (C t) :=
      (((hhd (C t) htD'.2).contDiffAt (hUo.mem_nhds htD'.2)).differentiableAt
        (by simp)).hasFDerivAt
    have hDt : Surjective (fderiv ℝ H t) := by
      rw [(hDh.comp t hDC).fderiv]
      apply (hsur (C t) htD'.2).comp
      apply hfull a b t ht
      change e.symm (e q.2) ∈ Q
      rw [e.left_inv hqa]
      exact hq.2.1
    let D'' := D' ∩ (fderiv ℝ H) ⁻¹' {L : P × Euclid m →L[ℝ] Euclid c | Surjective L}
    have htD'' : t ∈ D'' := ⟨htD', hDt⟩
    have hoD'' : IsOpen D'' :=
      ((hHd.fderiv_of_isOpen (m := 0) hoD' (by simp)).continuousOn).isOpen_inter_preimage
        hoD' continuousLinear_surjective_open
    let J := fun q' : P × M => (q'.1, e q'.2)
    let K := J ⁻¹' D'' ∩ (Prod.snd ⁻¹' e.source)
    have hJ : ContinuousAt J q := continuousAt_fst.prodMk ((e.continuousAt hqa).comp continuousAt_snd)
    have hK : K ∈ 𝓝 q := inter_mem (hJ.preimage_mem_nhds (hoD''.mem_nhds htD''))
      (continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hqa))
    refine ⟨K, hK, (meagre_bad_parameters hoD'' (hHd.mono inter_subset_left)
      (fun w hw _ => hw.2)).mono ?_⟩
    rintro p ⟨w, hw, rfl⟩
    have hwD'' : J w ∈ D'' := hw.2.1
    have hwV := hw.1.2.2.1
    have hwa : w.2 ∈ e.source := hw.2.2
    have hwb := hwD''.1.1.2.2
    change g w.1 (e.symm (e w.2)) ∈ (chartAt (Euclid n) b).source at hwb
    rw [e.left_inv hwa] at hwb
    have hwcoord : (jet k (g w.1) w.2).val.coordinates a b = some (C (J w)) :=
      (jet_coordinates_some (g w.1)).mpr ⟨hwa, hwb, rfl⟩
    have hwzU : C (J w) ∈ U := hwD''.1.2
    refine ⟨J w, ⟨hwD'', (hiff _ _ hwzU hwcoord).mp hwV, ?_⟩, rfl⟩
    intro hnorm
    exact hw.1.2.2.2 ⟨a, b, C (J w), h, hwcoord, ⟨U, hUo, hwzU, hhd, hsur, hiff⟩, hnorm⟩
  apply hbad.mono
  rintro p ⟨hp, x, hx, hv, hg⟩
  exact ⟨(p, x), ⟨hp, hx, hv, hg⟩, rfl⟩

end Transverse

end OMA.RelativeJet

open Set Filter Function TopologicalSpace
open scoped Topology ContDiff Manifold
open OMA.S_mo_442914

namespace OMA.RelativeJet

section JetRelative

variable {m n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (Euclid m) M]
  [TopologicalSpace N] [ChartedSpace (Euclid n) N]
  [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 n) ∞ N]

private theorem chart_rep_contDiffAt (g : SmoothMaps m n M N) {a : M} {b : N} {x : M}
    (ha : x ∈ (chartAt (Euclid m) a).source)
    (hb : g x ∈ (chartAt (Euclid n) b).source) :
    ContDiffAt ℝ ∞ (chartAt (Euclid n) b ∘ g ∘ (chartAt (Euclid m) a).symm)
      (chartAt (Euclid m) a x) := by
  let e := chartAt (Euclid m) a
  have ht : e x ∈ (extChartAt (𝓡 m) a).target := by
    simpa [extChartAt_target] using e.map_source ha
  have hi := (contMDiffOn_extChartAt_symm (I := 𝓡 m) (n := ∞) a _
    ht).contMDiffAt (extChartAt_target_mem_nhds' ht)
  have hix : (extChartAt (𝓡 m) a).symm (e x) = x := by
    simpa [e, extChartAt_coe_symm] using e.left_inv ha
  have hg := g.contMDiff.contMDiffAt (x := x)
  rw [← hix] at hg
  have htarg := contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) (x := b) hb
  rw [← hix] at htarg
  have hmid : ContMDiffAt (𝓡 m) (𝓡 n) ∞ (g ∘ (extChartAt (𝓡 m) a).symm) (e x) :=
    hg.comp (e x) hi
  have hcomp : ContMDiffAt (𝓡 m) (𝓡 n) ∞
      ((extChartAt (𝓡 n) b) ∘ g ∘ (extChartAt (𝓡 m) a).symm) (e x) :=
    htarg.comp (e x) hmid
  simpa [e, extChartAt_coe, extChartAt_coe_symm] using hcomp.contDiffAt

private theorem jet_eqOn_closure [T2Space N] (k : ℕ) {f g : SmoothMaps m n M N}
    {U : Set M} (hU : IsOpen U) (heq : EqOn f g U) :
    EqOn (jet k f) (jet k g) (closure U) := by
  classical
  intro x hx
  have hxv : f x = g x := heq.closure f.contMDiff.continuous g.contMDiff.continuous hx
  apply Subtype.ext
  let data := jetData (m := m) (n := n) (M := M) (N := N) k
  have hcoords : (data f x).coordinates = (data g x).coordinates := by
    funext a b
    by_cases hab : x ∈ (chartAt (Euclid m) a).source ∧ f x ∈ (chartAt (Euclid n) b).source
    · have hab' : x ∈ (chartAt (Euclid m) a).source ∧ g x ∈ (chartAt (Euclid n) b).source :=
        hxv ▸ hab
      simp only [data, jetData, if_pos hab, if_pos hab', Option.some.injEq]
      let e := chartAt (Euclid m) a
      let F := chartAt (Euclid n) b ∘ f ∘ e.symm
      let G := chartAt (Euclid n) b ∘ g ∘ e.symm
      have hF : ContDiffAt ℝ ∞ F (e x) := chart_rep_contDiffAt f hab.1 hab.2
      have hG : ContDiffAt ℝ ∞ G (e x) := chart_rep_contDiffAt g hab'.1 hab'.2
      have hext : F (e x) = G (e x) := by
        dsimp [F, G]
        rw [e.left_inv hab.1, hxv]
      have hjet (j : ℕ) : iteratedFDeriv ℝ j F (e x) = iteratedFDeriv ℝ j G (e x) := by
        haveI : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
        have he := e.continuousAt hab.1
        have hFc := (hF.continuousAt_iteratedFDeriv (k := j)
          (WithTop.coe_le_coe.mpr le_top)).comp he
        have hGc := (hG.continuousAt_iteratedFDeriv (k := j)
          (WithTop.coe_le_coe.mpr le_top)).comp he
        apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[U] x)
          hFc.continuousWithinAt hGc.continuousWithinAt
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hab.1)]
          with y hy hya
        have hpre : e.symm ⁻¹' U ∈ 𝓝 (e y) := (e.symm.continuousAt (e.map_source hya)).preimage_mem_nhds
          (hU.mem_nhds (by rwa [e.left_inv hya]))
        have hfg : F =ᶠ[𝓝 (e y)] G := Filter.mem_of_superset hpre fun w hw =>
          congrArg (chartAt (Euclid n) b) (heq hw)
        exact (hfg.iteratedFDeriv ℝ j).eq_of_nhds
      change (e x, F (e x), _) = (e x, G (e x), _)
      refine Prod.ext rfl (Prod.ext hext ?_)
      funext r i
      change iteratedFDeriv ℝ (r.val + 1) F (e x) (fun j => EuclideanSpace.single (i.val j) 1) =
        iteratedFDeriv ℝ (r.val + 1) G (e x) (fun j => EuclideanSpace.single (i.val j) 1)
      rw [hjet]
    · have hab' : ¬ (x ∈ (chartAt (Euclid m) a).source ∧ g x ∈ (chartAt (Euclid n) b).source) :=
        hxv ▸ hab
      simp only [data, jetData, if_neg hab, if_neg hab']
  change data f x = data g x
  cases hf : data f x with
  | mk s t u =>
    cases hg : data g x with
    | mk s' t' u' =>
      have hs : s = s' := (congrArg JetData.source hf).symm.trans (congrArg JetData.source hg)
      have ht : t = t' := (congrArg JetData.target hf).symm.trans
        (hxv.trans (congrArg JetData.target hg))
      rw [hf, hg] at hcoords
      cases hs
      cases ht
      cases hcoords
      rfl

private theorem jet_eqOn_fixed [T2Space M] [T2Space N] (k : ℕ) {f g : SmoothMaps m n M N}
    {L : Set M} (hL : IsCompact L) (heq : EqOn f g (interior L)ᶜ) :
    EqOn (jet k f) (jet k g) (interior L)ᶜ := by
  rw [← closure_compl]
  exact jet_eqOn_closure k hL.isClosed.isOpen_compl (heq.mono (compl_subset_compl.mpr interior_subset))

end JetRelative
end OMA.RelativeJet

namespace OMA.RelativeJet

section Whitney

variable {m n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (Euclid m) M]
  [TopologicalSpace N] [ChartedSpace (Euclid n) N]
  [T2Space M] [T2Space N] [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 n) ∞ N]
  {P : Type*} [TopologicalSpace P]

private theorem tendsto_strong_of_compact_support {L : Set M} (hL : IsCompact L)
    (g : P → SmoothMaps m n M N) (p₀ : P)
    (hfix : ∀ᶠ p in 𝓝 p₀, EqOn (g p) (g p₀) (interior L)ᶜ)
    (hcont : ∀ (r : ℕ) (x : M), x ∈ L →
      ContinuousAt (fun z : P × M => jet r (g z.1) z.2) (p₀, x)) :
    Tendsto g (𝓝 p₀) (@nhds _ strongWhitneyTopology (g p₀)) := by
  apply tendsto_nhds_generateFrom_iff.mpr
  rintro S ⟨r, U, hU, rfl⟩ h₀
  have hIn : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ L, jet r (g p) x ∈ U :=
    hL.eventually_forall_of_forall_eventually fun x hx =>
      (hcont r x hx).preimage_mem_nhds (hU.mem_nhds (h₀ x))
  filter_upwards [hfix, hIn] with p hp h
  intro x
  by_cases hx : x ∈ L
  · exact h x hx
  · have hjet := jet_eqOn_fixed r hL hp (fun hInt => hx (interior_subset hInt))
    rw [hjet]
    exact h₀ x

end Whitney
end OMA.RelativeJet


open OMA.S_mo_442914
open scoped Manifold


open Set Filter Function TopologicalSpace
open scoped Topology ContDiff Manifold
open OMA.S_mo_442914
open ContinuousLinearMap (inr)

namespace OMA.RelativeJet

section Joint

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem iteratedFDeriv_slice {s : Set (P × E)} {H : P × E → F}
    (hs : IsOpen s) (hH : ContDiffOn ℝ ∞ H s) {q : P × E} (hq : q ∈ s)
    (j : ℕ) :
    iteratedFDeriv ℝ j (fun x => H (q.1, x)) q.2 =
      (iteratedFDeriv ℝ j H q).compContinuousLinearMap (fun _ => inr ℝ P E) := by
  let T := fun z : P × E => (q.1, (0 : E)) + z
  let L := inr ℝ P E
  have hT : ContDiff ℝ ∞ T := contDiff_const.add contDiff_id
  have hS : IsOpen (T ⁻¹' s) := hs.preimage hT.continuous
  have hS' : IsOpen (L ⁻¹' (T ⁻¹' s)) := hS.preimage L.continuous
  have heq : T (L q.2) = q := Prod.ext (add_zero _) (zero_add _)
  have hq' : L q.2 ∈ T ⁻¹' s := by change T (L q.2) ∈ s; rwa [heq]
  have h := L.iteratedFDerivWithin_comp_right (hH.comp hT.contDiffOn (fun _ hz => hz))
    hS.uniqueDiffOn hS'.uniqueDiffOn hq' (i := j) (WithTop.coe_le_coe.mpr le_top)
  change iteratedFDerivWithin ℝ j ((H ∘ T) ∘ L) (L ⁻¹' (T ⁻¹' s)) q.2 =
    (iteratedFDerivWithin ℝ j (H ∘ T) (T ⁻¹' s) (L q.2)).compContinuousLinearMap (fun _ => L) at h
  rw [iteratedFDerivWithin_of_isOpen j hS' (show q.2 ∈ L ⁻¹' (T ⁻¹' s) from hq'),
    iteratedFDerivWithin_of_isOpen j hS hq'] at h
  have hcomp : (H ∘ T) ∘ L = fun x => H (q.1, x) := by
    funext x
    change H ((q.1, (0 : E)) + ((0 : P), x)) = H (q.1, x)
    simp
  rw [hcomp] at h
  have hshift : iteratedFDeriv ℝ j (H ∘ T) (L q.2) = iteratedFDeriv ℝ j H q :=
    (iteratedFDeriv_comp_add_left (f := H) j (q.1, (0 : E)) (L q.2)).trans
      (congrArg (iteratedFDeriv ℝ j H) heq)
  rwa [hshift] at h

private theorem contDiffOn_evaluated_slice {s : Set (P × E)} {H : P × E → F}
    (hs : IsOpen s) (hH : ContDiffOn ℝ ∞ H s) {j : ℕ} (v : Fin j → E) :
    ContDiffOn ℝ ∞ (fun q : P × E => iteratedFDeriv ℝ j (fun x => H (q.1, x)) q.2 v) s := by
  let w : Fin j → P × E := fun i => (0, v i)
  let A : ((P × E) [×j]→L[ℝ] F) →L[ℝ] F :=
    { toLinearMap :=
        { toFun := fun D => D w
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := continuous_eval_const w }
  have hD : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ j H) s := by
    intro q hq
    exact (((hH q hq).contDiffAt (hs.mem_nhds hq)).iteratedFDeriv_right
      (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  refine (A.contDiff.comp_contDiffOn hD).congr ?_
  intro q hq
  rw [iteratedFDeriv_slice hs hH hq]
  rfl

private theorem iteratedFDeriv_cons_eq_snoc {s : Set E} {f : E → F}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : E} (hx : x ∈ s)
    (a : E) (j : ℕ) (v : Fin j → E) :
    iteratedFDeriv ℝ (j + 1) f x (Fin.cons a v) =
      iteratedFDeriv ℝ (j + 1) f x (Fin.snoc v a) := by
  induction j generalizing x with
  | zero =>
    congr 1
    funext i
    fin_cases i
    rfl
  | succ j ih =>
    let b := v 0
    let w := Fin.tail v
    have hv : Fin.cons b w = v := Fin.cons_self_tail _
    rw [← hv]
    calc
      _ = iteratedFDeriv ℝ (j + 2) f x (Fin.cons b (Fin.cons a w)) := by
        have hd : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ j f) x :=
          ((hf x hx).contDiffAt (hs.mem_nhds hx)).iteratedFDeriv_right
            (WithTop.coe_le_coe.mpr le_top)
        have h₂ : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
          rw [minSmoothness, if_pos (inferInstance : IsRCLikeNormedField ℝ)]
          exact WithTop.coe_le_coe.mpr le_top
        have hs := (hd.isSymmSndFDerivAt h₂).eq a b
        have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ (j + 1) f) x :=
          (((hf x hx).contDiffAt (‹IsOpen s›.mem_nhds hx)).iteratedFDeriv_right
            (m := ∞) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by simp)
        have hd' : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ j f)) x :=
          (hd.fderiv_right (m := ∞) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by simp)
        have hstep (c d : E) :
            iteratedFDeriv ℝ (j + 2) f x (Fin.cons c (Fin.cons d w)) =
            fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ j f)) x c d w := by
          rw [hD.iteratedFDeriv_succ_apply_left']
          simp only [Fin.cons_zero, Fin.tail_cons]
          let A : (E →L[ℝ] (E [×j]→L[ℝ] F)) →L[ℝ] F :=
            { toLinearMap :=
                { toFun := fun K => K d w
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }
              cont := (continuous_eval_const w).comp (ContinuousLinearMap.apply ℝ _ d).continuous }
          have hfun : (fun y => iteratedFDeriv ℝ (j + 1) f y (Fin.cons d w)) =
              A ∘ fderiv ℝ (iteratedFDeriv ℝ j f) := by
            funext y
            rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
            rfl
          rw [hfun, (A.hasFDerivAt.comp x hd'.hasFDerivAt).fderiv]
          rfl
        rw [hstep, hstep]
        exact congrArg (fun D : E [×j]→L[ℝ] F => D w) hs
      _ = _ := by
        rw [← Fin.cons_snoc_eq_snoc_cons]
        have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (j + 1) f) x :=
          (((hf x hx).contDiffAt (hs.mem_nhds hx)).iteratedFDeriv_right
            (m := ∞) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by simp)
        rw [h1.iteratedFDeriv_succ_apply_left', h1.iteratedFDeriv_succ_apply_left']
        simp only [Fin.cons_zero, Fin.tail_cons]
        exact congrArg (fun D : E →L[ℝ] F => D b)
          (Filter.EventuallyEq.fderiv_eq (by
            filter_upwards [hs.mem_nhds hx] with y hy
            exact ih hy w))

private theorem fderiv_evaluated_slice {s : Set (P × E)} {H : P × E → F}
    (hs : IsOpen s) (hH : ContDiffOn ℝ ∞ H s) {q : P × E} (hq : q ∈ s)
    (a : P) {j : ℕ} (v : Fin j → E) :
    fderiv ℝ (fun t : P × E => iteratedFDeriv ℝ j (fun x => H (t.1, x)) t.2 v)
        q (a, 0) =
      iteratedFDeriv ℝ j (fun x => fderiv ℝ H (q.1, x) (a, 0)) q.2 v := by
  let w : Fin j → P × E := fun i => (0, v i)
  let u : P × E := (a, 0)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ H) s := by
    intro z hz
    exact (((hH z hz).contDiffAt (hs.mem_nhds hz)).fderiv_right
      (m := ∞) (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  have hDer : DifferentiableAt ℝ (iteratedFDeriv ℝ j H) q :=
    (((hH q hq).contDiffAt (hs.mem_nhds hq)).iteratedFDeriv_right
      (m := ∞) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by simp)
  calc
    _ = fderiv ℝ (fun z => iteratedFDeriv ℝ j H z w) q u := by
      congr 1
      exact Filter.EventuallyEq.fderiv_eq (by
        filter_upwards [hs.mem_nhds hq] with z hz
        rw [iteratedFDeriv_slice hs hH hz]
        rfl)
    _ = iteratedFDeriv ℝ (j + 1) H q (Fin.cons u w) := by
      rw [hDer.iteratedFDeriv_succ_apply_left', Fin.cons_zero, Fin.tail_cons]
    _ = iteratedFDeriv ℝ (j + 1) H q (Fin.snoc w u) :=
      iteratedFDeriv_cons_eq_snoc hs hH hq u j w
    _ = _ := by
      rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last,
        iteratedFDeriv_slice hs (hD.clm_apply contDiffOn_const) hq]
      have h := iteratedFDerivWithin_clm_apply_const_apply hs.uniqueDiffOn hD
        (WithTop.coe_le_coe.mpr le_top : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω)) hq (u := u) (m := w)
      rw [iteratedFDerivWithin_of_isOpen j hs hq, iteratedFDerivWithin_of_isOpen j hs hq] at h
      exact h.symm


end Joint
end OMA.RelativeJet


open Set Function
open scoped Topology ContDiff BigOperators
open OMA.S_mo_442914

namespace OMA.RelativeJet

private noncomputable def sortedDirection {m r : ℕ} (i : Fin r → Fin m) : Directions m r :=
  ⟨i ∘ Tuple.sort i, Tuple.monotone_sort i⟩

private theorem sortedDirection_perm {m r : ℕ} (i : Fin r → Fin m) (σ : Equiv.Perm (Fin r)) :
    sortedDirection (i ∘ σ) = sortedDirection i :=
  Subtype.ext (Tuple.comp_perm_comp_sort_eq_comp_sort)

private theorem sortedDirection_val {m r : ℕ} (i : Directions m r) :
    sortedDirection i.val = i := by
  apply Subtype.ext
  change i.val ∘ Tuple.sort i.val = i.val
  rw [Tuple.sort_eq_refl_iff_monotone.mpr i.property]
  rfl

private noncomputable def coordinateTensor {m n r : ℕ}
    (d : Directions m r → Euclid n) : (Euclid m) [×r]→L[ℝ] Euclid n :=
  ∑ i : Fin r → Fin m,
    (((ContinuousMultilinearMap.mkPiAlgebraFin ℝ r ℝ).compContinuousLinearMap
      fun j => EuclideanSpace.proj (i j)).smulRight (d (sortedDirection i)))

private theorem coordinateTensor_apply {m n r : ℕ} (d : Directions m r → Euclid n)
    (i : Fin r → Fin m) :
    coordinateTensor d (fun j => EuclideanSpace.single (i j) 1) = d (sortedDirection i) := by
  classical
  simp only [coordinateTensor, ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.smulRight_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, EuclideanSpace.coe_proj, List.prod_ofFn]
  rw [Finset.sum_eq_single i]
  · simp
  · intro v _ hv
    have hj : ∃ j, i j ≠ v j := by
      by_contra! hn
      exact hv (funext hn).symm
    obtain ⟨j, hj⟩ := hj
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj.symm]), zero_smul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private abbrev PolynomialCoeffs (m n k : ℕ) :=
  ∀ j : Fin (k + 1), (Euclid m) [×j.val]→L[ℝ] Euclid n

private noncomputable def asSeries {m n k : ℕ} (p : PolynomialCoeffs m n k) :
    FormalMultilinearSeries ℝ (Euclid m) (Euclid n) :=
  fun j => if hj : j < k + 1 then p ⟨j, hj⟩ else 0

private theorem asSeries_finite {m n k : ℕ} (p : PolynomialCoeffs m n k)
    (j : ℕ) (hj : k + 1 ≤ j) : asSeries p j = 0 := dif_neg (not_lt.mpr hj)

private theorem asSeries_of_finite {m n k : ℕ}
    (p : FormalMultilinearSeries ℝ (Euclid m) (Euclid n))
    (hp : ∀ j, k + 1 ≤ j → p j = 0) :
    asSeries (fun j : Fin (k + 1) => p j.val) = p := by
  funext j
  by_cases hj : j < k + 1
  · simp [asSeries, hj]
  · rw [asSeries_finite _ _ (le_of_not_gt hj), hp _ (le_of_not_gt hj)]

private theorem exists_polynomial_prescribed_jets {m n k : ℕ}
    (x : Euclid m) (d : ∀ j : Fin (k + 1), Directions m j.val → Euclid n) :
    ∃ p : PolynomialCoeffs m n k, ∀ (j : Fin (k + 1)) (i : Directions m j.val),
      iteratedFDeriv ℝ j.val (asSeries p).sum x
        (fun a => EuclideanSpace.single (i.val a) 1) = d j i := by
  classical
  let p : PolynomialCoeffs m n k := fun j =>
    ((j.val.factorial : ℝ)⁻¹) • coordinateTensor (d j)
  let A := asSeries p
  have hA := A.hasFiniteFPowerSeriesOnBall_of_finite (asSeries_finite p)
  let B := A.changeOrigin (-x)
  have hB (i : ℕ) (hi : k + 1 ≤ i) : B i = 0 :=
    A.changeOrigin_finite_of_finite (asSeries_finite p) hi
  refine ⟨fun j => B j.val, ?_⟩
  intro j i
  rw [asSeries_of_finite B hB]
  have hfun : B.sum = fun y => A.sum (-x + y) :=
    funext (A.changeOrigin_eval_of_finite (asSeries_finite p) (-x))
  rw [hfun, iteratedFDeriv_comp_add_left, neg_add_cancel]
  rw [hA.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace]
  have hterm (σ : Equiv.Perm (Fin j.val)) :
      A j.val (fun a => EuclideanSpace.single (i.val (σ a)) 1) =
        ((j.val.factorial : ℝ)⁻¹) • d j i := by
    have hAj : A j.val = p j := dif_pos j.isLt
    rw [hAj]
    change ((j.val.factorial : ℝ)⁻¹) •
      coordinateTensor (d j) (fun a => EuclideanSpace.single ((i.val ∘ σ) a) 1) = _
    rw [coordinateTensor_apply, sortedDirection_perm, sortedDirection_val]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

end OMA.RelativeJet

namespace OMA.RelativeJet

section JointCharts

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {m n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (Euclid m) M] [SecondCountableTopology M]
  [TopologicalSpace N] [ChartedSpace (Euclid n) N]
  [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 n) ∞ N]
  {g : P → SmoothMaps m n M N} {S : Set P}

private theorem chart_family_smooth (hSo : IsOpen S)
    (hg : ContMDiffOn ((𝓘(ℝ, P)).prod (𝓡 m)) (𝓡 n) ∞
      (fun q : P × M => g q.1 q.2) (S ×ˢ univ))
    (a : M) (b : N) :
    IsOpen (coordDomain g S a b) ∧
    ∀ k, ContDiffOn ℝ ∞ (coordFamily k g a b) (coordDomain g S a b) := by
  let e := chartAt (Euclid m) a
  let d := chartAt (Euclid n) b
  let B := fun q : P × Euclid m => (q.1, e.symm q.2)
  let D := coordDomain g S a b
  let H := fun q : P × Euclid m => d (g q.1 (e.symm q.2))
  have hG (q : P × Euclid m) (hq : q ∈ D) :
      ContMDiffAt 𝓘(ℝ, P × Euclid m) (𝓡 n) ∞ (fun q => g q.1 (e.symm q.2)) q := by
    have ht : q.2 ∈ (extChartAt (𝓡 m) a).target := by
      have hqa := hq.2.1
      simpa [e, extChartAt_target] using hqa
    have hi :=
      (contMDiffOn_extChartAt_symm (I := 𝓡 m) (n := ∞) a _ ht).contMDiffAt
        (extChartAt_target_mem_nhds' ht)
    have he : ContMDiffAt (𝓡 m) (𝓡 m) ∞ e.symm q.2 := by
      simpa [e, extChartAt_coe_symm] using hi
    have hB : ContMDiffAt 𝓘(ℝ, P × Euclid m) ((𝓘(ℝ, P)).prod (𝓡 m)) ∞ B q := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact contMDiffAt_fst.prodMk (he.comp q contMDiffAt_snd)
    have hu := (hSo.prod isOpen_univ).mem_nhds (show B q ∈ S ×ˢ univ from ⟨hq.1, trivial⟩)
    exact ((hg _ ⟨hq.1, trivial⟩).contMDiffAt hu).comp q hB
  have hoD : IsOpen D := by
    apply isOpen_iff_mem_nhds.2
    intro q hq
    have hqnh := (continuous_fst.continuousAt.preimage_mem_nhds (hSo.mem_nhds hq.1))
    have hqeh := (continuous_snd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hq.2.1))
    have hqdh := (hG q hq).continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hq.2.2)
    exact inter_mem hqnh (inter_mem hqeh hqdh)
  have hH : ContDiffOn ℝ ∞ H D := by
    intro q hq
    have h := (contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) (x := b) hq.2.2).comp q
      (hG q hq)
    simpa [H, d, extChartAt_coe, Function.comp_def] using h.contDiffAt.contDiffWithinAt (s := D)
  refine ⟨hoD, fun k => ?_⟩
  change ContDiffOn ℝ ∞ (fun q : P × Euclid m =>
    (q.2, H q, fun (r : Fin k) (i : Directions m (r.val + 1)) =>
      iteratedFDeriv ℝ (r.val + 1) (fun u => H (q.1, u)) q.2
        (fun j => EuclideanSpace.single (i.val j) 1))) D
  exact contDiff_snd.contDiffOn.prodMk (hH.prodMk
    (contDiffOn_pi.mpr fun r => contDiffOn_pi.mpr fun i => contDiffOn_evaluated_slice hoD hH _))

private theorem jet_family_continuousAt (hSo : IsOpen S)
    (hg : ContMDiffOn ((𝓘(ℝ, P)).prod (𝓡 m)) (𝓡 n) ∞
      (fun q : P × M => g q.1 q.2) (S ×ˢ univ))
    {p : P} (hp : p ∈ S) (x : M) (r : ℕ) :
    ContinuousAt (fun q : P × M => jet r (g q.1) q.2) (p, x) := by
  apply tendsto_nhds_generateFrom_iff.mpr
  rintro B ⟨a, b, U, hU, rfl⟩ ⟨z, hz, hcoord⟩
  let e := chartAt (Euclid m) a
  let t := (p, e x)
  let T := fun q : P × M => (q.1, e q.2)
  obtain ⟨ha, hb, heq⟩ := (jet_coordinates_some (g p)).mp hcoord
  have ht : t ∈ coordDomain g S a b := by
    refine ⟨hp, e.map_source ha, ?_⟩
    change g p (e.symm (e x)) ∈ (chartAt (Euclid n) b).source
    rwa [e.left_inv ha]
  obtain ⟨hoD, hdD⟩ := chart_family_smooth hSo hg a b
  have hT : ContinuousAt T (p, x) := continuousAt_fst.prodMk ((e.continuousAt ha).comp continuousAt_snd)
  have hCt : coordFamily r g a b t ∈ U := by
    change sectionCoordinates r a b (g p) (e x) ∈ U
    rw [heq]
    exact hz
  have hC : ContinuousAt (coordFamily r g a b ∘ T) (p, x) :=
    ContinuousAt.comp (f := T) ((hdD r t ht).contDiffAt (hoD.mem_nhds ht)).continuousAt hT
  filter_upwards [hC.preimage_mem_nhds (hU.mem_nhds hCt),
    hT.preimage_mem_nhds (hoD.mem_nhds ht),
    continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ha)] with q hqU hqD hqa
  have hqb := hqD.2.2
  change g q.1 (e.symm (e q.2)) ∈ (chartAt (Euclid n) b).source at hqb
  rw [e.left_inv hqa] at hqb
  exact ⟨coordFamily r g a b (T q), hqU, (jet_coordinates_some (g q.1)).mpr ⟨hqa, hqb, rfl⟩⟩

end JointCharts

end OMA.RelativeJet

open scoped BigOperators Manifold

namespace OMA.RelativeJet

private theorem finite_bump_cover
    {m n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (Euclid m) M]
    [TopologicalSpace N] [ChartedSpace (Euclid n) N]
    [T2Space M] [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 n) ∞ N]
    (L : Set M) (hL : IsCompact L) (f : SmoothMaps m n M N) :
    ∃ (r : ℕ) (a : Fin r → M) (β : ∀ i, SmoothBumpFunction (𝓡 m) (a i)),
      (∀ i, tsupport (β i) ⊆ f ⁻¹' (chartAt (Euclid n) (f (a i))).source) ∧
      ∀ x ∈ L, ∃ i, β i x ≠ 0 := by
  classical
  have h_f : Continuous f := f.2.continuous
  have hb (x : M) : ∃ β : SmoothBumpFunction (𝓡 m) x,
      tsupport β ⊆ f ⁻¹' (chartAt (Euclid n) (f x)).source := by
    have hnh : f ⁻¹' (chartAt (Euclid n) (f x)).source ∈ 𝓝 x :=
      h_f.continuousAt.preimage_mem_nhds
        ((chartAt (Euclid n) (f x)).open_source.mem_nhds (mem_chart_source _ _))
    obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 m) x).mem_iff.mp hnh
    exact ⟨β, hβ⟩
  choose β hβ using hb
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover (fun x => support (β x))
    (fun x => (β x).isOpen_support) (fun x _ => mem_iUnion.mpr ⟨x, (β x).c_mem_support⟩)
  let e : Fin t.card ≃ t := t.equivFin.symm
  let a := fun i => (e i).val
  refine ⟨t.card, a, fun i => β (a i), fun i => hβ (a i), ?_⟩
  intro x hx
  obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.mp (ht hx)
  refine ⟨e.symm ⟨y, hyt⟩, ?_⟩
  have he : a (e.symm ⟨y, hyt⟩) = y :=
    congrArg Subtype.val (e.apply_symm_apply ⟨y, hyt⟩)
  exact (congrArg (fun z => β z x ≠ 0) he).mpr hy

end OMA.RelativeJet

namespace OMA.RelativeJet
section ChartTranslation

variable {m n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (Euclid m) M]
  [TopologicalSpace N] [ChartedSpace (Euclid n) N]
  [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 n) ∞ N]

private noncomputable def localTranslate (β : M → ℝ) (b : N)
    (z : Euclid n × (M × N)) : N := by
  classical
  exact if z.2.1 ∈ tsupport β then
    (chartAt (Euclid n) b).symm ((chartAt (Euclid n) b) z.2.2 + β z.2.1 • z.1)
  else z.2.2

private def localTranslateDomain (β : M → ℝ) (b : N) :
    Set (Euclid n × (M × N)) :=
  {z | z.2.1 ∉ tsupport β} ∪
    {z | z.2.2 ∈ (chartAt (Euclid n) b).source ∧
      (chartAt (Euclid n) b) z.2.2 + β z.2.1 • z.1 ∈ (chartAt (Euclid n) b).target}

private theorem localTranslate_smooth {β : M → ℝ} (hβ : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ β)
    (b : N) :
    IsOpen (localTranslateDomain (n := n) β b) ∧
      ContMDiffOn ((𝓡 n).prod ((𝓡 m).prod (𝓡 n))) (𝓡 n) ∞
        (localTranslate (n := n) β b) (localTranslateDomain (n := n) β b) := by
  classical
  let e := chartAt (Euclid n) b
  let T : Euclid n × (M × N) → Euclid n := fun z => e z.2.2 + β z.2.1 • z.1
  have hT {z : Euclid n × (M × N)} (hz : z.2.2 ∈ e.source) :
      ContMDiffAt ((𝓡 n).prod ((𝓡 m).prod (𝓡 n))) (𝓡 n) ∞ T z := by
    have he : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e z.2.2 := by
      simpa [e, extChartAt_coe] using contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) (x := b) hz
    exact (he.comp z (contMDiffAt_snd.comp z contMDiffAt_snd)).add
      ((hβ.contMDiffAt.comp z (contMDiffAt_fst.comp z contMDiffAt_snd)).smul contMDiffAt_fst)
  have ho : IsOpen {z : Euclid n × (M × N) | z.2.2 ∈ e.source ∧ T z ∈ e.target} := by
    apply isOpen_iff_mem_nhds.2
    intro z hz
    exact inter_mem ((continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hz.1))
      ((hT hz.1).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hz.2))
  have ho₁ : IsOpen {z : Euclid n × (M × N) | z.2.1 ∉ tsupport β} :=
    (isClosed_closure : IsClosed (tsupport β)).isOpen_compl.preimage (continuous_fst.comp continuous_snd)
  refine ⟨ho₁.union ho, ?_⟩
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  rcases hz with hz | hz
  · apply ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_snd.comp z contMDiffAt_snd)
    filter_upwards [ho₁.mem_nhds hz] with w hw
    exact if_neg hw
  · have hz' : T z ∈ (extChartAt (𝓡 n) b).target := by
      simpa [e, extChartAt_target] using hz.2
    have hsym : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm (T z) := by
      simpa [e, extChartAt_coe_symm] using
        (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) b _ hz').contMDiffAt
          (extChartAt_target_mem_nhds' hz')
    apply (hsym.comp z (hT hz.1)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hz] with w hw
    by_cases h : w.2.1 ∈ tsupport β
    · exact if_pos h
    · have hzero : β w.2.1 = 0 := notMem_support.mp (fun h' => h (subset_tsupport _ h'))
      change _ = e.symm (T w)
      rw [localTranslate, if_neg h]
      simp only [T, hzero, zero_smul, add_zero]
      exact (e.left_inv hw.1).symm

private theorem localTranslate_zero {β : M → ℝ} {b : N} {x : M} {y : N}
    (h : x ∈ tsupport β → y ∈ (chartAt (Euclid n) b).source) :
    (0, (x, y)) ∈ localTranslateDomain (n := n) β b ∧ localTranslate (n := n) β b (0, (x, y)) = y := by
  classical
  by_cases hx : x ∈ tsupport β
  · have hy := h hx
    refine ⟨Or.inr ⟨hy, ?_⟩, ?_⟩
    · simpa only [smul_zero, add_zero] using (chartAt (Euclid n) b).map_source hy
    · rw [localTranslate, if_pos hx, smul_zero, add_zero]
      exact (chartAt (Euclid n) b).left_inv hy
  · exact ⟨Or.inl hx, if_neg hx⟩

end ChartTranslation
end OMA.RelativeJet

namespace OMA.RelativeJet

private theorem lift_localTranslate
    {m n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (Euclid m) M]
    [TopologicalSpace N] [ChartedSpace (Euclid n) N]
    [T2Space M] [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 n) ∞ N]
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : Set P} (hSo : IsOpen S) {p₀ : P} (hp₀ : p₀ ∈ S)
    (f : SmoothMaps m n M N) (G : P × M → N)
    (hG : ContMDiffOn ((𝓘(ℝ, P)).prod (𝓡 m)) (𝓡 n) ∞ G (S ×ˢ univ))
    (hbase : ∀ x, G (p₀, x) = f x)
    (a : M) (β : SmoothBumpFunction (𝓡 m) a)
    (hβ : tsupport β ⊆ f ⁻¹' (chartAt (Euclid n) (f a)).source) :
    ∃ T : Set (Euclid n × P), IsOpen T ∧ (0, p₀) ∈ T ∧ T ⊆ univ ×ˢ S ∧
      (∀ q ∈ T, ∀ x, (q.1, (x, G (q.2, x))) ∈
        localTranslateDomain (n := n) (β : M → ℝ) (f a)) ∧
      ContMDiffOn ((𝓘(ℝ, Euclid n × P)).prod (𝓡 m)) (𝓡 n) ∞
        (fun q : (Euclid n × P) × M =>
          localTranslate (n := n) β (f a) (q.1.1, (q.2, G (q.1.2, q.2)))) (T ×ˢ univ) := by
  let D := localTranslateDomain (n := n) (β : M → ℝ) (f a)
  let A : (Euclid n × P) × M → Euclid n × (M × N) :=
    fun q => (q.1.1, (q.2, G (q.1.2, q.2)))
  obtain ⟨hDo, hDiff⟩ := localTranslate_smooth (n := n) β.contMDiff (f a)
  have hA (q : (Euclid n × P) × M) (hq : q.1.2 ∈ S) :
      ContMDiffAt ((𝓘(ℝ, Euclid n × P)).prod (𝓡 m))
        ((𝓡 n).prod ((𝓡 m).prod (𝓡 n))) ∞ A q := by
    have hfst : ContMDiffAt 𝓘(ℝ, Euclid n × P) (𝓡 n) ∞ Prod.fst q.1 :=
      contDiff_fst.contDiffAt.contMDiffAt
    have hsnd : ContMDiffAt 𝓘(ℝ, Euclid n × P) 𝓘(ℝ, P) ∞ Prod.snd q.1 :=
      contDiff_snd.contDiffAt.contMDiffAt
    have hpair : ContMDiffAt ((𝓘(ℝ, Euclid n × P)).prod (𝓡 m))
        ((𝓘(ℝ, P)).prod (𝓡 m)) ∞ (fun q : (Euclid n × P) × M => (q.1.2, q.2)) q :=
      (hsnd.comp q contMDiffAt_fst).prodMk contMDiffAt_snd
    exact (hfst.comp q contMDiffAt_fst).prodMk (contMDiffAt_snd.prodMk
      (((hG _ ⟨hq, trivial⟩).contMDiffAt
        ((hSo.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩)).comp q hpair))
  have hnear : ∀ᶠ q in 𝓝 ((0 : Euclid n), p₀), ∀ x ∈ tsupport β, A (q, x) ∈ D := by
    apply β.hasCompactSupport.eventually_forall_of_forall_eventually
    intro x hx
    apply (hA ((0, p₀), x) hp₀).continuousAt.preimage_mem_nhds
    apply hDo.mem_nhds
    change (0, (x, G (p₀, x))) ∈ D
    rw [hbase]
    exact (localTranslate_zero (n := n) (fun _ => hβ hx)).1
  obtain ⟨T, hTsub, hTo, hT₀⟩ := _root_.mem_nhds_iff.mp (inter_mem
    ((isOpen_univ.prod hSo).mem_nhds (show ((0 : Euclid n), p₀) ∈ univ ×ˢ S from ⟨trivial, hp₀⟩)) hnear)
  have hT (q : Euclid n × P) (hq : q ∈ T) (x : M) : A (q, x) ∈ D := by
    by_cases hx : x ∈ tsupport β
    · exact (hTsub hq).2 x hx
    · exact Or.inl hx
  refine ⟨T, hTo, hT₀, fun _ h => (hTsub h).1, hT, ?_⟩
  intro q hq
  exact (((hDiff _ (hT q.1 hq.1 q.2)).contMDiffAt (hDo.mem_nhds (hT q.1 hq.1 q.2))).comp q
    (hA q (hTsub hq.1).1.2)).contMDiffWithinAt

end OMA.RelativeJet

namespace OMA.RelativeJet

private theorem localTranslate_zero_of_mem_domain
    {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Euclid n) N] [IsManifold (𝓡 n) ∞ N]
    {β : M → ℝ} {b : N} {x : M} {y : N}
    (h : ((0 : Euclid n), (x, y)) ∈ localTranslateDomain (n := n) β b) :
    localTranslate (n := n) β b (0, (x, y)) = y :=
  (localTranslate_zero (n := n) (fun hx =>
    h.elim (fun hn => False.elim (hn hx)) And.left)).2

-- At every step the translations are jointly smooth near zero. On any single
-- parameter block the composition agrees with the corresponding chart translation.
private theorem finite_smooth_translations
    {m n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (Euclid m) M]
    [TopologicalSpace N] [ChartedSpace (Euclid n) N]
    [T2Space M] [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 n) ∞ N]
    (f : SmoothMaps m n M N)
    (r : ℕ) (a : Fin r → M) (β : ∀ i, SmoothBumpFunction (𝓡 m) (a i))
    (hβ : ∀ i, tsupport (β i) ⊆ f ⁻¹' (chartAt (Euclid n) (f (a i))).source) :
    ∃ (S : Set (Fin r → Euclid n)) (G : (Fin r → Euclid n) × M → N),
      IsOpen S ∧ 0 ∈ S ∧ (∀ x, G (0, x) = f x) ∧
      ContMDiffOn ((𝓘(ℝ, Fin r → Euclid n)).prod (𝓡 m)) (𝓡 n) ∞ G (S ×ˢ univ) ∧
      (∀ (p : Fin r → Euclid n), p ∈ S → ∀ i, (∀ j, j ≠ i → p j = 0) →
        ∀ x ∈ tsupport (β i), G (p, x) =
          localTranslate (n := n) (β i) (f (a i)) (p i, (x, f x))) := by
  induction r with
  | zero =>
    exact ⟨univ, fun q => f q.2, isOpen_univ, trivial, fun _ => rfl,
      (f.2.comp contMDiff_snd).contMDiffOn, fun _ _ i => i.elim0⟩
  | succ r ih =>
    obtain ⟨S, G, hSo, hS₀, hbase, hG, hsingle⟩ :=
      ih (fun i => a i.succ) (fun i => β i.succ) (fun i => hβ i.succ)
    obtain ⟨T, hTo, hT₀, hTS, hvalid, hNext⟩ :=
      lift_localTranslate hSo hS₀ f G hG hbase (a 0) (β 0) (hβ 0)
    let R (p : Fin (r + 1) → Euclid n) := (p 0, Fin.tail p)
    have hR : ContDiff ℝ ∞ R :=
      (contDiff_pi.mp contDiff_id 0).prodMk
        (contDiff_pi.mpr fun i => contDiff_pi.mp contDiff_id i.succ)
    let H (q : (Fin (r + 1) → Euclid n) × M) :=
      localTranslate (n := n) (β 0) (f (a 0)) ((R q.1).1, (q.2, G ((R q.1).2, q.2)))
    have hA : ContMDiff ((𝓘(ℝ, Fin (r + 1) → Euclid n)).prod (𝓡 m))
        ((𝓘(ℝ, Euclid n × (Fin r → Euclid n))).prod (𝓡 m)) ∞
        (fun q : (Fin (r + 1) → Euclid n) × M => (R q.1, q.2)) :=
      (hR.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    refine ⟨R ⁻¹' T, H, hTo.preimage hR.continuous,
      show R 0 ∈ T from hT₀, ?_,
      hNext.comp hA.contMDiffOn (fun _ h => h), ?_⟩
    · intro x
      show localTranslate (n := n) (β 0) (f (a 0)) (0, (x, G (0, x))) = f x
      rw [hbase]
      exact (localTranslate_zero (n := n) (hβ 0 ·)).2
    · intro p hp i hpi x hx
      have hp' : R p ∈ T := hp
      have hps : Fin.tail p ∈ S := (hTS hp').2
      refine Fin.cases ?_ (fun j => ?_) i hpi hx
      · intro hp₀ _
        have hz : Fin.tail p = 0 := funext fun j => hp₀ j.succ j.succ_ne_zero
        change localTranslate (n := n) (β 0) (f (a 0)) (p 0, (x, G (Fin.tail p, x))) = _
        rw [hz, hbase]
      · intro hpj hxj
        have hz := hpj 0 (Fin.succ_ne_zero j).symm
        have hd := hvalid (R p) hp' x
        change (p 0, (x, G (Fin.tail p, x))) ∈
          localTranslateDomain (n := n) (β 0) (f (a 0)) at hd
        rw [hz] at hd
        change localTranslate (n := n) (β 0) (f (a 0)) (p 0, (x, G (Fin.tail p, x))) = _
        rw [hz, localTranslate_zero_of_mem_domain hd]
        exact hsingle (Fin.tail p) hps j (fun l hl => hpj l.succ (fun h => hl (Fin.succ_injective _ h))) x hxj

end OMA.RelativeJet

namespace OMA.RelativeJet

private theorem finite_translation_rank_zero
    {m n r : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (Euclid m) M]
    [TopologicalSpace N] [ChartedSpace (Euclid n) N]
    (f : SmoothMaps m n M N)
    (a : Fin r → M) (β : ∀ i, SmoothBumpFunction (𝓡 m) (a i))
    {S : Set (Fin r → Euclid n)} {G : (Fin r → Euclid n) × M → N}
    (hSo : IsOpen S) (h₀ : 0 ∈ S) (hbase : ∀ x, G (0, x) = f x)
    (hβ : ∀ i, tsupport (β i) ⊆ f ⁻¹' (chartAt (Euclid n) (f (a i))).source)
    (hsingle : ∀ (p : Fin r → Euclid n), p ∈ S → ∀ i, (∀ j, j ≠ i → p j = 0) →
        ∀ x ∈ tsupport (β i), G (p, x) =
          localTranslate (n := n) (β i) (f (a i)) (p i, (x, f x)))
    {x : M} (i : Fin r) (hxi : β i x ≠ 0)
    (hG : DifferentiableAt ℝ (fun p => (chartAt (Euclid n) (f (a i))) (G (p, x))) 0) :
    G (0, x) ∈ (chartAt (Euclid n) (f (a i))).source ∧
      Surjective (fderiv ℝ (fun p => (chartAt (Euclid n) (f (a i))) (G (p, x))) 0) := by
  classical
  let e := chartAt (Euclid n) (f (a i))
  let H := fun p : Fin r → Euclid n => e (G (p, x))
  let J := ContinuousLinearMap.single ℝ (fun _ : Fin r => Euclid n) i
  let C : Euclid n →L[ℝ] Euclid n := β i x • ContinuousLinearMap.id ℝ _
  let A := fun v : Euclid n => e (f x) + C v
  have hx : x ∈ tsupport (β i) := subset_tsupport _ hxi
  have hy : f x ∈ e.source := hβ i hx
  refine ⟨by rwa [hbase], ?_⟩
  have hJ₀ : J 0 = 0 := J.map_zero
  have hEq : H ∘ J =ᶠ[𝓝 0] A := by
    have hAz : A 0 ∈ e.target := by simpa [A] using e.map_source hy
    filter_upwards [J.continuous.continuousAt.preimage_mem_nhds
      (show S ∈ 𝓝 (J 0) by rw [hJ₀]; exact hSo.mem_nhds h₀),
      (continuous_const.add C.continuous).continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds hAz)] with v hv hv'
    have hsingle' := hsingle (J v) hv i (fun j hj => by
      simp [J, Pi.single_eq_of_ne hj]) x hx
    change e (G (J v, x)) = A v
    have hi : J v i = v := by simp [J]
    rw [hsingle', localTranslate, if_pos hx, hi]
    exact e.right_inv hv'
  have hd : HasFDerivAt (H ∘ J) ((fderiv ℝ H 0).comp J) 0 := by
    have h : HasFDerivAt H (fderiv ℝ H 0) (J 0) := by rw [hJ₀]; exact hG.hasFDerivAt
    exact h.comp (0 : Euclid n) J.hasFDerivAt
  have hA : HasFDerivAt A C 0 := C.hasFDerivAt.const_add _
  have heq := (hd.congr_of_eventuallyEq hEq.symm).fderiv.symm.trans hA.fderiv
  intro y
  refine ⟨J ((β i x)⁻¹ • y), ?_⟩
  change ((fderiv ℝ H 0).comp J) ((β i x)⁻¹ • y) = y
  rw [heq]
  simp [C, smul_smul, hxi]

end OMA.RelativeJet

namespace OMA.RelativeJet

section ChartLemmas
variable {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Euclid d) N]
  [IsManifold (𝓡 d) ∞ N]

private theorem smooth_chart {b y : N} (hy : y ∈ (chartAt (Euclid d) b).source) :
    ContMDiffAt (𝓡 d) (𝓡 d) ∞ (chartAt (Euclid d) b) y := by
  simpa [extChartAt_coe] using
    contMDiffAt_extChartAt' (I := 𝓡 d) (n := ∞) (x := b) hy

private theorem smooth_chart_symm {b : N} {u : Euclid d}
    (hu : u ∈ (chartAt (Euclid d) b).target) :
    ContMDiffAt (𝓡 d) (𝓡 d) ∞ (chartAt (Euclid d) b).symm u := by
  have hu' : u ∈ (extChartAt (𝓡 d) b).target := by
    simpa [extChartAt_target] using hu
  simpa [extChartAt_coe_symm] using
    (contMDiffOn_extChartAt_symm (I := 𝓡 d) (n := ∞) b _ hu').contMDiffAt
      (extChartAt_target_mem_nhds' hu')

private theorem chartTransition {a b y : N} (ha : y ∈ (chartAt (Euclid d) a).source)
    (hb : y ∈ (chartAt (Euclid d) b).source) :
    ContDiffAt ℝ ∞ ((chartAt (Euclid d) b) ∘ (chartAt (Euclid d) a).symm)
      ((chartAt (Euclid d) a) y) := by
  let e := chartAt (Euclid d) a
  have he' : e.symm (e y) ∈ (chartAt (Euclid d) b).source := by rwa [e.left_inv ha]
  have hc : ContMDiffAt (𝓡 d) (𝓡 d) ∞
      ((chartAt (Euclid d) b) ∘ e.symm) (e y) :=
    (smooth_chart he').comp (e y) (smooth_chart_symm (e.map_source ha))
  exact hc.contDiffAt

private theorem chartTransition_leftInverse {a b y : N}
    (ha : y ∈ (chartAt (Euclid d) a).source)
    (hb : y ∈ (chartAt (Euclid d) b).source) :
    ((chartAt (Euclid d) a) ∘ (chartAt (Euclid d) b).symm) ∘
      ((chartAt (Euclid d) b) ∘ (chartAt (Euclid d) a).symm) =ᶠ[
        𝓝 ((chartAt (Euclid d) a) y)] id := by
  let e := chartAt (Euclid d) a
  let e' := chartAt (Euclid d) b
  have he := e.map_source ha
  have hn : e.symm (e y) ∈ e'.source := by rwa [e.left_inv ha]
  filter_upwards [e.open_target.mem_nhds he,
    (e.symm.continuousAt he).preimage_mem_nhds (e'.open_source.mem_nhds hn)] with u hu hu'
  change e (e'.symm (e' (e.symm u))) = u
  rw [e'.left_inv hu', e.right_inv hu]

private theorem chartTransition_deriv_surj {a b y : N}
    (ha : y ∈ (chartAt (Euclid d) a).source)
    (hb : y ∈ (chartAt (Euclid d) b).source) :
    Surjective (fderiv ℝ ((chartAt (Euclid d) b) ∘ (chartAt (Euclid d) a).symm)
      ((chartAt (Euclid d) a) y)) := by
  let e := chartAt (Euclid d) a
  let e' := chartAt (Euclid d) b
  let F := e' ∘ e.symm
  let B := e ∘ e'.symm
  have hval : B (e' y) = e y := by simp only [B, comp_apply, e'.left_inv hb]
  have hF : DifferentiableAt ℝ F (B (e' y)) := by
    rw [hval]
    exact (chartTransition ha hb).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ B (e' y) := (chartTransition hb ha).differentiableAt (by simp)
  have h := hF.hasFDerivAt.comp (e' y) hB.hasFDerivAt
  have h' := h.congr_of_eventuallyEq (chartTransition_leftInverse hb ha).symm
  intro v
  refine ⟨fderiv ℝ B (e' y) v, ?_⟩
  have hid := congrArg (fun D : Euclid d →L[ℝ] Euclid d => D v) (h'.fderiv.symm.trans fderiv_id)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hval] using hid

end ChartLemmas

section RightInverse
variable {P F E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem eventually_surjective {A : P → E →L[ℝ] F} {p : P}
    (hA : ContinuousAt A p) (h : Surjective (A p)) :
    ∀ᶠ q in 𝓝 p, Surjective (A q) := by
  haveI := FiniteDimensional.complete ℝ F
  obtain ⟨R, hR⟩ := (A p).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 h)
  let B := fun q => (A q).comp R
  have hB : ContinuousAt B p :=
    ((ContinuousLinearMap.compL ℝ F E F).flip R).continuous.continuousAt.comp hA
  have hn := (ContinuousLinearEquiv.refl ℝ F).nhds
  change range ContinuousLinearEquiv.toContinuousLinearMap ∈ 𝓝 (ContinuousLinearMap.id ℝ F) at hn
  filter_upwards [hB.preimage_mem_nhds (show range ContinuousLinearEquiv.toContinuousLinearMap ∈ 𝓝 (B p)
    from (show B p = ContinuousLinearMap.id ℝ F from hR) ▸ hn)] with q hq
  obtain ⟨e, he⟩ := hq
  intro y
  exact ⟨R (e.symm y), by
    change B q (e.symm y) = y
    rw [← he]
    exact e.apply_symm_apply y⟩

private theorem exists_smooth_rightInverse {A : P → E →L[ℝ] F} {p : P}
    (hA : ContDiffAt ℝ ∞ A p) (h : Surjective (A p)) :
    ∃ R : P → F →L[ℝ] E, ContDiffAt ℝ ∞ R p ∧
      ∀ᶠ q in 𝓝 p, RightInverse (R q) (A q) := by
  haveI := FiniteDimensional.complete ℝ F
  obtain ⟨R, hR⟩ := (A p).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 h)
  let B := fun q => (A q).comp R
  have hB : ContDiffAt ℝ ∞ B p :=
    ((ContinuousLinearMap.compL ℝ F E F).flip R).contDiff.contDiffAt.comp p hA
  have hp : B p = ContinuousLinearMap.id ℝ F := hR
  have hi : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (F →L[ℝ] F) → F →L[ℝ] F) (B p) := by
    rw [hp]
    exact contDiffAt_map_inverse (ContinuousLinearEquiv.refl ℝ F)
  refine ⟨fun q => R.comp (B q).inverse,
    ((ContinuousLinearMap.compL ℝ F F E) R).contDiff.contDiffAt.comp p (hi.comp p hB), ?_⟩
  have hn := (ContinuousLinearEquiv.refl ℝ F).nhds
  change range ContinuousLinearEquiv.toContinuousLinearMap ∈ 𝓝 (ContinuousLinearMap.id ℝ F) at hn
  filter_upwards [hB.continuousAt.preimage_mem_nhds (show range ContinuousLinearEquiv.toContinuousLinearMap ∈
    𝓝 (B p) from hp ▸ hn)] with q hq
  obtain ⟨e, he⟩ := hq
  intro y
  change B q ((B q).inverse y) = y
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply y

end RightInverse

section RawFamily
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {m n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (Euclid m) M]
  [TopologicalSpace N] [ChartedSpace (Euclid n) N]
  [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 n) ∞ N]
  {S : Set P} {G : P × M → N}

private theorem raw_chart_smooth (hSo : IsOpen S)
    (hG : ContMDiffOn ((𝓘(ℝ, P)).prod (𝓡 m)) (𝓡 n) ∞ G (S ×ˢ univ))
    {a : M} {b : N} {p : P} {u : Euclid m} (hp : p ∈ S)
    (hu : u ∈ (chartAt (Euclid m) a).target)
    (hb : G (p, (chartAt (Euclid m) a).symm u) ∈ (chartAt (Euclid n) b).source) :
    ContDiffAt ℝ ∞ (fun q : P × Euclid m =>
      (chartAt (Euclid n) b) (G (q.1, (chartAt (Euclid m) a).symm q.2))) (p, u) := by
  let e := chartAt (Euclid m) a
  let B : P × Euclid m → P × M := fun q => (q.1, e.symm q.2)
  have hB : ContMDiffAt 𝓘(ℝ, P × Euclid m) ((𝓘(ℝ, P)).prod (𝓡 m)) ∞ B (p, u) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffAt_fst.prodMk ((smooth_chart_symm hu).comp (p, u) contMDiffAt_snd)
  have hq : B (p, u) ∈ S ×ˢ univ := ⟨hp, trivial⟩
  have hc : ContMDiffAt 𝓘(ℝ, P × Euclid m) (𝓡 n) ∞
      (fun q : P × Euclid m => (chartAt (Euclid n) b) (G (B q))) (p, u) :=
    (smooth_chart hb).comp (p, u) (((hG _ hq).contMDiffAt
      ((hSo.prod isOpen_univ).mem_nhds hq)).comp (p, u) hB)
  exact hc.contDiffAt

private theorem fderiv_slice_param {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : P × E → F}
    {p : P} {x : E} (h : DifferentiableAt ℝ H (p, x)) :
    fderiv ℝ (fun q => H (q, x)) p =
      (fderiv ℝ H (p, x)).comp (ContinuousLinearMap.inl ℝ P E) := by
  exact (h.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk (hasFDerivAt_const x p))).fderiv

private theorem raw_slice_manifold (hSo : IsOpen S)
    (hG : ContMDiffOn ((𝓘(ℝ, P)).prod (𝓡 m)) (𝓡 n) ∞ G (S ×ˢ univ))
    {p : P} (hp : p ∈ S) (x : M) :
    ContMDiffAt 𝓘(ℝ, P) (𝓡 n) ∞ (fun q => G (q, x)) p :=
  ((hG (p, x) ⟨hp, trivial⟩).contMDiffAt
    ((hSo.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).comp p
      (contMDiffAt_id.prodMk contMDiffAt_const)

private theorem raw_rank_change_chart {Y : P → N} {p : P}
    (hY : ContMDiffAt 𝓘(ℝ, P) (𝓡 n) ∞ Y p) {a b : N}
    (ha : Y p ∈ (chartAt (Euclid n) a).source)
    (hb : Y p ∈ (chartAt (Euclid n) b).source)
    (h : Surjective (fderiv ℝ ((chartAt (Euclid n) a) ∘ Y) p)) :
    Surjective (fderiv ℝ ((chartAt (Euclid n) b) ∘ Y) p) := by
  let e := chartAt (Euclid n) a
  let e' := chartAt (Euclid n) b
  have heq : (e' ∘ e.symm) ∘ (e ∘ Y) =ᶠ[𝓝 p] e' ∘ Y := by
    filter_upwards [hY.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ha)] with q hq
    change e' (e.symm (e (Y q))) = e' (Y q)
    rw [e.left_inv hq]
  rw [← heq.fderiv_eq, fderiv_comp p ((chartTransition ha hb).differentiableAt (by simp))
    (((smooth_chart ha).comp p hY).contDiffAt.differentiableAt (by simp))]
  exact (chartTransition_deriv_surj ha hb).comp h

private theorem raw_rank_uniform (hSo : IsOpen S) (h₀ : (0 : P) ∈ S)
    (hG : ContMDiffOn ((𝓘(ℝ, P)).prod (𝓡 m)) (𝓡 n) ∞ G (S ×ˢ univ))
    {L : Set M} (hL : IsCompact L)
    (hinit : ∀ x ∈ L, ∃ b : N, G (0, x) ∈ (chartAt (Euclid n) b).source ∧
      Surjective (fderiv ℝ (fun p => (chartAt (Euclid n) b) (G (p, x))) 0)) :
    ∃ U : Set P, IsOpen U ∧ 0 ∈ U ∧ U ⊆ S ∧
      ∀ p ∈ U, ∀ x ∈ L, ∀ b : N, G (p, x) ∈ (chartAt (Euclid n) b).source →
        Surjective (fderiv ℝ (fun q => (chartAt (Euclid n) b) (G (q, x))) p) := by
  let Good : P → M → Prop := fun p x => p ∈ S ∧ ∃ b : N,
    G (p, x) ∈ (chartAt (Euclid n) b).source ∧
      Surjective (fderiv ℝ (fun q => (chartAt (Euclid n) b) (G (q, x))) p)
  have hnear : ∀ᶠ p in 𝓝 (0 : P), ∀ x ∈ L, Good p x := by
    apply hL.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨b, hb, hsurj⟩ := hinit x hx
    let e := chartAt (Euclid m) x
    let d := chartAt (Euclid n) b
    let H := fun q : P × Euclid m => d (G (q.1, e.symm q.2))
    let z : P × Euclid m := (0, e x)
    have he : x ∈ e.source := mem_chart_source _ _
    have hu : e x ∈ e.target := e.map_source he
    have hH : ContDiffAt ℝ ∞ H z := raw_chart_smooth hSo hG h₀ hu
      (by change G (0, e.symm (e x)) ∈ d.source; rwa [e.left_inv he])
    let A := fun q : P × Euclid m => (fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ P (Euclid m))
    have hA : ContinuousAt A z :=
      ((ContinuousLinearMap.compL ℝ P (P × Euclid m) (Euclid n)).flip
        (ContinuousLinearMap.inl ℝ P (Euclid m))).continuous.continuousAt.comp
        (hH.continuousAt_fderiv (by simp))
    have haz : Surjective (A z) := by
      change Surjective ((fderiv ℝ H z).comp _)
      rw [← fderiv_slice_param (hH.differentiableAt (by simp))]
      simpa only [H, z, e.left_inv he] using hsurj
    let T := fun q : P × M => (q.1, e q.2)
    have hT : ContinuousAt T (0, x) :=
      continuousAt_fst.prodMk ((e.continuousAt he).comp continuousAt_snd)
    have hJ : ContinuousAt G (0, x) := ((hG _ ⟨h₀, trivial⟩).contMDiffAt
      ((hSo.prod isOpen_univ).mem_nhds ⟨h₀, trivial⟩)).continuousAt
    filter_upwards [hT.preimage_mem_nhds (eventually_surjective hA haz),
      continuousAt_fst.preimage_mem_nhds (hSo.mem_nhds h₀),
      continuousAt_snd.preimage_mem_nhds (e.open_source.mem_nhds he),
      hJ.preimage_mem_nhds (d.open_source.mem_nhds hb)] with q hsur hq heq hdq
    refine ⟨hq, b, hdq, ?_⟩
    have hQ : ContDiffAt ℝ ∞ H (T q) :=
      raw_chart_smooth hSo hG hq (e.map_source heq)
        (by change G (q.1, e.symm (e q.2)) ∈ d.source; rwa [e.left_inv heq])
    change Surjective ((fderiv ℝ H (T q)).comp _) at hsur
    rw [← fderiv_slice_param (hQ.differentiableAt (by simp))] at hsur
    simpa only [H, T, e.left_inv heq] using hsur
  obtain ⟨U, hU, hUo, hU₀⟩ := _root_.mem_nhds_iff.mp (inter_mem (hSo.mem_nhds h₀) hnear)
  refine ⟨U, hUo, hU₀, fun p hp => (hU hp).1, ?_⟩
  intro p hp x hx b hb
  obtain ⟨hps, b', hb', hs⟩ := (hU hp).2 x hx
  exact raw_rank_change_chart (raw_slice_manifold hSo hG hps x) hb' hb hs

end RawFamily

end OMA.RelativeJet

namespace OMA.RelativeJet

section Joint

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]


private theorem iteratedFDeriv_swap_first {s : Set E} {f : E → F}
    {l : ℕ} (hs : IsOpen s) (hf : ContDiffOn ℝ (l : ℕ∞ω) f s) {x : E} (hx : x ∈ s)
    (a b : E) (j : ℕ) (hj : j + 2 ≤ l) (w : Fin j → E) :
    iteratedFDeriv ℝ (j + 2) f x (Fin.cons a (Fin.cons b w)) =
      iteratedFDeriv ℝ (j + 2) f x (Fin.cons b (Fin.cons a w)) := by
  have hd : ContDiffAt ℝ 2 (iteratedFDeriv ℝ j f) x :=
    ((hf x hx).contDiffAt (hs.mem_nhds hx)).iteratedFDeriv_right
      (by exact_mod_cast (show 2 + j ≤ l by omega))
  have h₂ : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by
    rw [minSmoothness, if_pos (inferInstance : IsRCLikeNormedField ℝ)]
  have hs := (hd.isSymmSndFDerivAt h₂).eq a b
  have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ (j + 1) f) x :=
    (((hf x hx).contDiffAt (‹IsOpen s›.mem_nhds hx)).iteratedFDeriv_right
      (m := 1) (by exact_mod_cast (show 1 + (j + 1) ≤ l by omega))).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ j f)) x :=
    (hd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hstep (c d : E) :
      iteratedFDeriv ℝ (j + 2) f x (Fin.cons c (Fin.cons d w)) =
      fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ j f)) x c d w := by
    rw [hD.iteratedFDeriv_succ_apply_left']
    simp only [Fin.cons_zero, Fin.tail_cons]
    let A : (E →L[ℝ] (E [×j]→L[ℝ] F)) →L[ℝ] F :=
      { toLinearMap :=
          { toFun := fun K => K d w
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        cont := (continuous_eval_const w).comp (ContinuousLinearMap.apply ℝ _ d).continuous }
    have hfun : (fun y => iteratedFDeriv ℝ (j + 1) f y (Fin.cons d w)) =
        A ∘ fderiv ℝ (iteratedFDeriv ℝ j f) := by
      funext y
      rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
      rfl
    rw [hfun, (A.hasFDerivAt.comp x hd'.hasFDerivAt).fderiv]
    rfl
  rw [hstep, hstep]
  exact congrArg (fun D : E [×j]→L[ℝ] F => D w) hs

private theorem iteratedFDeriv_adjacent {s : Set E} {f : E → F}
    {l : ℕ} (hs : IsOpen s) (hf : ContDiffOn ℝ (l : ℕ∞ω) f s) {x : E} (hx : x ∈ s)
    (j : ℕ) (hj : j + 1 ≤ l) (i : Fin j) (v : Fin (j + 1) → E) :
    iteratedFDeriv ℝ (j + 1) f x (v ∘ Equiv.swap i.castSucc i.succ) =
      iteratedFDeriv ℝ (j + 1) f x v := by
  classical
  induction j generalizing x with
  | zero => exact i.elim0
  | succ j ih =>
    refine Fin.cases ?_ (fun i₀ => ?_) i
    · have hfun : v ∘ Equiv.swap (0 : Fin (j + 1)).castSucc (0 : Fin (j + 1)).succ =
          Fin.cons (v 1) (Fin.cons (v 0) (Fin.tail (Fin.tail v))) := by
        funext t
        refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun u => ?_) t) t
        · simp [Function.comp_def]
        · simp [Function.comp_def]
        · have h0 : (0 : Fin (j + 2)) ≠ u.succ.succ := (Fin.succ_ne_zero _).symm
          have h1 : (1 : Fin (j + 2)) ≠ u.succ.succ := by
            intro h
            have hz := congrArg Fin.val h
            simp at hz
          change v (Equiv.swap (0 : Fin (j + 2)) 1 u.succ.succ) = v u.succ.succ
          rw [Equiv.swap_apply_of_ne_of_ne h0.symm h1.symm]
      rw [hfun, iteratedFDeriv_swap_first hs hf hx _ _ _ hj]
      apply congrArg (iteratedFDeriv ℝ (j + 2) f x)
      have ht : Fin.cons (v 1) (Fin.tail (Fin.tail v)) = Fin.tail v :=
        Fin.cons_self_tail (Fin.tail v)
      rw [ht, Fin.cons_self_tail]
    · have hswap (t : Fin (j + 1)) :
          Equiv.swap i₀.succ.castSucc i₀.succ.succ t.succ =
            (Equiv.swap i₀.castSucc i₀.succ t).succ := by
        have he : i₀.succ.castSucc = i₀.castSucc.succ := rfl
        rw [he]
        by_cases h₁ : t = i₀.castSucc
        · simp [h₁]
        by_cases h₂ : t = i₀.succ
        · simp [h₂]
        rw [Equiv.swap_apply_of_ne_of_ne (fun h => h₁ (Fin.succ_injective _ h))
          (fun h => h₂ (Fin.succ_injective _ h)), Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      have hzero : Equiv.swap i₀.succ.castSucc i₀.succ.succ 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by
          intro h
          have hz := congrArg Fin.val h
          simp at hz) (Fin.succ_ne_zero _).symm
      have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ (j + 1) f) x :=
        (((hf x hx).contDiffAt (hs.mem_nhds hx)).iteratedFDeriv_right
          (m := 1) (by exact_mod_cast (show 1 + (j + 1) ≤ l by omega))).differentiableAt (by simp)
      rw [hD.iteratedFDeriv_succ_apply_left', hD.iteratedFDeriv_succ_apply_left']
      change fderiv ℝ (fun y => iteratedFDeriv ℝ (j + 1) f y
        (fun t => v (Equiv.swap i₀.succ.castSucc i₀.succ.succ t.succ))) x
          (v (Equiv.swap i₀.succ.castSucc i₀.succ.succ 0)) = _
      simp only [hswap, hzero]
      congr 1
      exact Filter.EventuallyEq.fderiv_eq (by
        filter_upwards [hs.mem_nhds hx] with y hy
        exact ih hy (by omega) i₀ (Fin.tail v))

private theorem iteratedFDeriv_perm {s : Set E} {f : E → F}
    {l : ℕ} (hs : IsOpen s) (hf : ContDiffOn ℝ (l : ℕ∞ω) f s) {x : E} (hx : x ∈ s)
    (j : ℕ) (hj : j ≤ l) (σ : Equiv.Perm (Fin j)) (v : Fin j → E) :
    iteratedFDeriv ℝ j f x (v ∘ σ) = iteratedFDeriv ℝ j f x v := by
  cases j with
  | zero => congr 1; funext i; exact i.elim0
  | succ j =>
    have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin j => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    revert v
    induction hσ using Submonoid.closure_induction with
    | mem p hp =>
      obtain ⟨i, rfl⟩ := hp
      exact iteratedFDeriv_adjacent hs hf hx j hj i
    | one => intro v; rfl
    | mul p q hp hq ihp ihq =>
      intro v
      exact (ihq (v ∘ p)).trans (ihp v)

end Joint
end OMA.RelativeJet

namespace OMA.RelativeJet

section FiniteJets

open scoped BigOperators
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev Coefficients (m k : ℕ) (F : Type*) :=
  ∀ j : Fin (k + 1), (Fin j.val → Fin m) → F

private noncomputable def evalPolynomial {m k : ℕ} (x : Euclid m) :
    Coefficients m k F →L[ℝ] F :=
  ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin m,
    (∏ t, x (i t)) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j.val → Fin m => F) i).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun t : Fin (k + 1) => (Fin t.val → Fin m) → F) j))

private theorem evalPolynomial_apply {m k : ℕ} (x : Euclid m) (p : Coefficients m k F) :
    evalPolynomial x p = ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin m,
      (∏ t, x (i t)) • p j i := by
  simp [evalPolynomial]

private theorem smooth_evalPolynomial {m k : ℕ} :
    ContDiff ℝ ∞ (evalPolynomial (m := m) (k := k) (F := F)) := by
  unfold evalPolynomial
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro i _
  have hp : ContDiff ℝ ∞ (fun x : Euclid m => ∏ t, x (i t)) :=
    contDiff_prod (fun t _ => by
      let L : Euclid m →L[ℝ] ℝ := (ContinuousLinearMap.proj (i t)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).toContinuousLinearMap
      exact L.contDiff)
  exact hp.smul_const _

private theorem evalPolynomial_series {m k : ℕ}
    (B : FormalMultilinearSeries ℝ (Euclid m) F) (hB : ∀ j, k + 1 ≤ j → B j = 0)
    (x : Euclid m) :
    evalPolynomial x (fun j i => B j.val (fun t => EuclideanSpace.single (i t) 1) :
      Coefficients m k F) = B.sum x := by
  classical
  let e := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have he : ∑ i, x i • e i = x := e.sum_repr x
  have hterm (j : Fin (k + 1)) :
      B j.val (fun _ => x) = ∑ i : Fin j.val → Fin m,
        (∏ t, x (i t)) • B j.val (fun t => EuclideanSpace.single (i t) 1) := by
    calc
      _ = B j.val (fun _ => ∑ i, x i • e i) := by rw [he]
      _ = ∑ i : Fin j.val → Fin m, B j.val (fun t => x (i t) • e (i t)) :=
        (B j.val).toMultilinearMap.map_sum (fun _ i => x i • e i)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ContinuousMultilinearMap.map_smul_univ]
        simp only [e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [evalPolynomial_apply, FormalMultilinearSeries.sum,
    tsum_eq_sum (s := Finset.range (k + 1))]
  · rw [← Fin.sum_univ_eq_sum_range (fun j => B j (fun _ => x))]
    exact Finset.sum_congr rfl (fun j _ => (hterm j).symm)
  · intro j hj
    rw [hB _ (le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))]
    rfl

private theorem iteratedFDeriv_symmetricAt {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (j : ℕ) (σ : Equiv.Perm (Fin j)) (v : Fin j → E) :
    iteratedFDeriv ℝ j f x (v ∘ σ) = iteratedFDeriv ℝ j f x v := by
  obtain ⟨s, hs, hsm⟩ := hf.contDiffOn (m := (j : ℕ∞ω)) (WithTop.coe_le_coe.mpr le_top) (by simp)
  obtain ⟨u, hu, huo, hxu⟩ := _root_.mem_nhds_iff.mp hs
  exact iteratedFDeriv_perm huo (hsm.mono hu) hxu j le_rfl σ v

private theorem exists_polynomial_matching {m k : ℕ} [CompleteSpace F]
    (x : Euclid m) {f : Euclid m → F} (hf : ContDiffAt ℝ ∞ f x) :
    ∃ p : Coefficients m k F, ∀ j ≤ k,
      iteratedFDeriv ℝ j (fun u => evalPolynomial u p) x = iteratedFDeriv ℝ j f x := by
  classical
  let A : FormalMultilinearSeries ℝ (Euclid m) F := fun j =>
    if j ≤ k then ((j.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ j f x else 0
  have hA (j : ℕ) (hj : k + 1 ≤ j) : A j = 0 := if_neg (by omega)
  let B := A.changeOrigin (-x)
  have hB : ∀ j, k + 1 ≤ j → B j = 0 := fun _ => A.changeOrigin_finite_of_finite hA
  refine ⟨fun j i => B j.val (fun t => EuclideanSpace.single (i t) 1), ?_⟩
  intro j hj
  have hfun : (fun u => evalPolynomial u
      (fun j i => B j.val (fun t => EuclideanSpace.single (i t) 1) :
        Coefficients m k F)) = fun u => A.sum (-x + u) := by
    funext u
    exact (evalPolynomial_series B hB u).trans (A.changeOrigin_eval_of_finite hA (-x) u)
  rw [hfun, iteratedFDeriv_comp_add_left, neg_add_cancel]
  ext v
  rw [(A.hasFiniteFPowerSeriesOnBall_of_finite hA).toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace]
  have he (σ : Equiv.Perm (Fin j)) :
      A j (fun i => v (σ i)) = ((j.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ j f x v := by
    have ha : A j = ((j.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ j f x := if_pos hj
    rw [ha, ContinuousMultilinearMap.smul_apply]
    exact congrArg (((j.factorial : ℝ)⁻¹) • ·) (iteratedFDeriv_symmetricAt hf j σ v)
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

private def SameDerivatives (k : ℕ) (x : E) (f g : E → F) : Prop :=
  ∀ j ≤ k, iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x

private theorem SameDerivatives.value {k : ℕ} {x : E} {f g : E → F}
    (h : SameDerivatives k x f g) : f x = g x := by
  simpa using congrArg (fun D : E [×0]→L[ℝ] F => D (fun _ => 0)) (h 0 (Nat.zero_le _))

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem SameDerivatives.prod {k : ℕ} {x : E} {f₁ f₂ : E → F} {g₁ g₂ : E → G}
    (h : SameDerivatives k x f₁ f₂) (h' : SameDerivatives k x g₁ g₂)
    (hf₁ : ContDiffAt ℝ ∞ f₁ x) (hf₂ : ContDiffAt ℝ ∞ f₂ x)
    (hg₁ : ContDiffAt ℝ ∞ g₁ x) (hg₂ : ContDiffAt ℝ ∞ g₂ x) :
    SameDerivatives k x (fun y => (f₁ y, g₁ y)) (fun y => (f₂ y, g₂ y)) := by
  intro j hj
  have hle : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  rw [iteratedFDeriv_prodMk hf₁ hg₁ hle, iteratedFDeriv_prodMk hf₂ hg₂ hle, h j hj, h' j hj]

private theorem SameDerivatives.comp {k : ℕ} {x : E} {f₁ f₂ : E → F} {g₁ g₂ : F → G}
    (h : SameDerivatives k x f₁ f₂) (h' : SameDerivatives k (f₁ x) g₁ g₂)
    (hf₁ : ContDiffAt ℝ ∞ f₁ x) (hf₂ : ContDiffAt ℝ ∞ f₂ x)
    (hg₁ : ContDiffAt ℝ ∞ g₁ (f₁ x)) (hg₂ : ContDiffAt ℝ ∞ g₂ (f₂ x)) :
    SameDerivatives k x (g₁ ∘ f₁) (g₂ ∘ f₂) := by
  intro j hj
  have hle : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  rw [iteratedFDeriv_comp hg₁ hf₁ hle, iteratedFDeriv_comp hg₂ hf₂ hle, ← h.value]
  unfold FormalMultilinearSeries.taylorComp
  apply Finset.sum_congr rfl
  intro c _
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  change c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g₁ (f₁ x))
      (fun m => iteratedFDeriv ℝ (c.partSize m) f₁ x) =
    c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g₂ (f₁ x))
      (fun m => iteratedFDeriv ℝ (c.partSize m) f₂ x)
  rw [h' _ (c.length_le.trans hj)]
  congr 1
  funext m
  exact h _ ((c.partSize_le m).trans hj)

end FiniteJets

end OMA.RelativeJet

namespace OMA.RelativeJet

section JetRank
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m n : ℕ}

private noncomputable def valueJet (k : ℕ) (H : P × Euclid m → Euclid n)
    (q : P × Euclid m) : JetCoordinates m n k :=
  (q.2, H q, fun r i => iteratedFDeriv ℝ (r.val + 1) (fun u => H (q.1, u)) q.2
    (fun j => EuclideanSpace.single (i.val j) 1))

private theorem valueJet_rank {k : ℕ} {H : P × Euclid m → Euclid n} {s : Set (P × Euclid m)}
    (hs : IsOpen s) (hH : ContDiffOn ℝ ∞ H s) {q : P × Euclid m} (hq : q ∈ s)
    (hvar : ∀ w : Euclid m → Euclid n, ContDiff ℝ ∞ w → ∃ p : P,
      SameDerivatives k q.2 (fun u => fderiv ℝ H (q.1, u) (p, 0)) w) :
    Surjective (fderiv ℝ (valueJet k H) q) := by
  let K := valueJet k H
  let E := Euclid m
  let F := Euclid n
  let J := ∀ r : Fin k, Directions m (r.val + 1) → F
  have hK : DifferentiableAt ℝ K q := by
    apply ContDiffAt.differentiableAt _ (n := ∞) (by simp)
    apply ContDiffOn.contDiffAt _ (hs.mem_nhds hq)
    exact contDiff_snd.contDiffOn.prodMk (hH.prodMk
      (contDiffOn_pi.mpr fun r => contDiffOn_pi.mpr fun i => contDiffOn_evaluated_slice hs hH _))
  let D := fderiv ℝ K q
  have proj_apply {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (L : JetCoordinates m n k →L[ℝ] Z) (v : P × E) :
      L (D v) = fderiv ℝ (L ∘ K) q v := by
    rw [(L.hasFDerivAt.comp q hK.hasFDerivAt).fderiv]
    rfl
  have hfst (v : P × E) : (D v).1 = v.2 := by
    change ContinuousLinearMap.fst ℝ E (F × J) (D v) = v.2
    rw [proj_apply (ContinuousLinearMap.fst ℝ E (F × J)) v]
    exact congrArg (fun L : P × E →L[ℝ] E => L v)
      (ContinuousLinearMap.snd ℝ P E).hasFDerivAt.fderiv
  have hfibre (y₀ : F) (ys : J) : ∃ p, D (p, 0) = (0, y₀, ys) := by
    let d : ∀ j : Fin (k + 1), Directions m j.val → F :=
      Fin.cases (fun _ => y₀) ys
    obtain ⟨c, hc⟩ := exists_polynomial_prescribed_jets (k := k) q.2 d
    let w := (asSeries c).sum
    have hw : ContDiff ℝ ∞ w := by
      have h := (asSeries c).hasFiniteFPowerSeriesOnBall_of_finite (asSeries_finite c)
      have hA : AnalyticOnNhd ℝ w univ := by simpa using h.toHasFPowerSeriesOnBall.analyticOnNhd
      exact hA.contDiff
    obtain ⟨p, hp⟩ := hvar w hw
    refine ⟨p, Prod.ext (hfst _) (Prod.ext ?_ ?_)⟩
    · let L := (ContinuousLinearMap.fst ℝ F J).comp (ContinuousLinearMap.snd ℝ E (F × J))
      change L (D (p, 0)) = y₀
      rw [proj_apply L (p, 0)]
      change fderiv ℝ H q (p, 0) = y₀
      rw [hp.value]
      have h := hc 0 ⟨fun j => j.elim0, fun j => j.elim0⟩
      change iteratedFDeriv ℝ 0 w q.2 _ = y₀ at h
      exact h
    · funext r i
      let L := ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.proj r)).comp
        ((ContinuousLinearMap.snd ℝ F J).comp (ContinuousLinearMap.snd ℝ E (F × J)))
      change L (D (p, 0)) = ys r i
      rw [proj_apply L (p, 0)]
      change fderiv ℝ (fun t : P × E =>
        iteratedFDeriv ℝ (r.val + 1) (fun u => H (t.1, u)) t.2
          (fun j => EuclideanSpace.single (i.val j) 1)) q (p, 0) = _
      rw [fderiv_evaluated_slice hs hH hq, hp _ (by omega)]
      exact hc r.succ i
  intro y
  let v : P × E := (0, y.1)
  obtain ⟨p, hp⟩ := hfibre (y.2.1 - (D v).2.1) (y.2.2 - (D v).2.2)
  refine ⟨v + (p, 0), ?_⟩
  rw [map_add, hp]
  exact Prod.ext (by change (D v).1 + 0 = y.1; rw [add_zero, hfst])
    (Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _))

end JetRank

end OMA.RelativeJet

namespace OMA.RelativeJet

section PolynomialLift
variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {m n : ℕ}

private theorem polynomial_jet_variations (k : ℕ)
    {J : V × Euclid m → Euclid n} {B : Euclid m → P →L[ℝ] V}
    {z : P × Euclid m} (hB : ContDiffAt ℝ ∞ B z.2)
    (hJ : ContDiffAt ℝ ∞ J (B z.2 z.1, z.2))
    (honto : Surjective (fderiv ℝ (fun v => J (v, z.2)) (B z.2 z.1)))
    {T U : Euclid m → Euclid m} (hT : ContDiffAt ℝ ∞ T z.2)
    (hU : ContDiffAt ℝ ∞ U (T z.2)) (hTU : U ∘ T =ᶠ[𝓝 z.2] id)
    {s : Euclid m → ℝ} (hs : ContDiffAt ℝ ∞ s z.2) (hs₀ : s z.2 ≠ 0)
    (ι : Coefficients m k V → P)
    (hι : ∀ c, (fun u => B u (ι c)) =ᶠ[𝓝 z.2]
      fun u => s u • evalPolynomial (T u) c)
    {w : Euclid m → Euclid n} (hw : ContDiff ℝ ∞ w) :
    ∃ p : P, SameDerivatives k z.2
      (fun u => fderiv ℝ (fun q : P × Euclid m => J (B q.2 q.1, q.2)) (z.1, u) (p, 0)) w := by
  let Q := fun u : Euclid m => (B u z.1, u)
  let A := fun u : Euclid m => (fderiv ℝ J (Q u)).comp
    (ContinuousLinearMap.inl ℝ V (Euclid m))
  have hQ : ContDiffAt ℝ ∞ Q z.2 := (hB.clm_apply contDiffAt_const).prodMk contDiffAt_id
  change ContDiffAt ℝ ∞ J (Q z.2) at hJ
  have hA : ContDiffAt ℝ ∞ A z.2 :=
    ((ContinuousLinearMap.compL ℝ V (V × Euclid m) (Euclid n)).flip
      (ContinuousLinearMap.inl ℝ V (Euclid m))).contDiff.contDiffAt.comp z.2
        ((hJ.fderiv_right (m := ∞) (WithTop.coe_le_coe.mpr le_top)).comp z.2 hQ)
  have hAz : Surjective (A z.2) := by
    change Surjective ((fderiv ℝ J (Q z.2)).comp _)
    rwa [← fderiv_slice_param (hJ.differentiableAt (by simp))]
  obtain ⟨R, hR, hright⟩ := exists_smooth_rightInverse hA hAz
  -- Lift the desired variation through the value derivative, then remove the
  -- bump factor before matching the Taylor polynomial in its source chart.
  let S := fun u => (s u)⁻¹ • R u (w u)
  have hS : ContDiffAt ℝ ∞ S z.2 :=
    (hs.inv hs₀).smul (hR.clm_apply hw.contDiffAt)
  have hval : U (T z.2) = z.2 := hTU.eq_of_nhds
  have hSU : ContDiffAt ℝ ∞ (S ∘ U) (T z.2) :=
    (show ContDiffAt ℝ ∞ S (U (T z.2)) by rwa [hval]).comp _ hU
  obtain ⟨c, hc⟩ := exists_polynomial_matching (k := k) (T z.2) hSU
  let C := fun u => evalPolynomial u c
  have hC : ContDiff ℝ ∞ C := smooth_evalPolynomial.clm_apply contDiff_const
  have hmatch₁ : SameDerivatives k z.2 (C ∘ T) ((S ∘ U) ∘ T) :=
    (show SameDerivatives k z.2 T T from fun _ _ => rfl).comp hc hT hT hC.contDiffAt hSU
  have hmatch : SameDerivatives k z.2 (C ∘ T) S := by
    intro j hj
    rw [hmatch₁ j hj]
    exact ((hTU.fun_comp S).iteratedFDeriv ℝ j).eq_of_nhds
  let D := fun u => s u • A u
  have hD : ContDiffAt ℝ ∞ D z.2 := hs.smul hA
  let Ev : (V →L[ℝ] Euclid n) × V → Euclid n := fun q => q.1 q.2
  have hEv : ContDiff ℝ ∞ Ev := contDiff_fst.clm_apply contDiff_snd
  have hpair := (show SameDerivatives k z.2 D D from fun _ _ => rfl).prod hmatch hD hD
    (hC.contDiffAt.comp _ hT) hS
  have hresult : SameDerivatives k z.2 (fun u => D u (C (T u))) (fun u => D u (S u)) :=
    hpair.comp (fun _ _ => rfl) (hD.prodMk (hC.contDiffAt.comp _ hT)) (hD.prodMk hS)
      hEv.contDiffAt hEv.contDiffAt
  have hnon : ∀ᶠ u in 𝓝 z.2, s u ≠ 0 :=
    hs.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hs₀)
  have htarget : (fun u => D u (S u)) =ᶠ[𝓝 z.2] w := by
    filter_upwards [hright, hnon] with u hu hsu
    change (s u • A u) ((s u)⁻¹ • R u (w u)) = w u
    rw [ContinuousLinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hsu, one_smul]
    exact hu (w u)
  let K := fun q : P × Euclid m => (B q.2 q.1, q.2)
  have hK (u : Euclid m) (hu : DifferentiableAt ℝ B u) :
      HasFDerivAt K
        (((B u).comp (ContinuousLinearMap.fst ℝ P (Euclid m)) +
          ((fderiv ℝ B u).comp (ContinuousLinearMap.snd ℝ P (Euclid m))).flip z.1).prod
            (ContinuousLinearMap.snd ℝ P (Euclid m))) (z.1, u) := by
    exact (((hu.hasFDerivAt.comp (z.1, u)
      (ContinuousLinearMap.snd ℝ P (Euclid m)).hasFDerivAt).clm_apply
        (ContinuousLinearMap.fst ℝ P (Euclid m)).hasFDerivAt).prodMk
          (ContinuousLinearMap.snd ℝ P (Euclid m)).hasFDerivAt)
  have hB' := (hB.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from by simp)).eventually (by simp)
  have hJ' := (hJ.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from by simp)).eventually (by simp)
  have htheta : (fun u => fderiv ℝ (J ∘ K) (z.1, u) (ι c, 0)) =ᶠ[𝓝 z.2]
      fun u => D u (C (T u)) := by
    filter_upwards [hB', hQ.continuousAt.preimage_mem_nhds hJ', hι c] with u hBu hJu hu
    change ContDiffAt ℝ 1 J (Q u) at hJu
    have h := (hJu.differentiableAt (by simp)).hasFDerivAt.comp (z.1, u)
      (hK u (hBu.differentiableAt (by simp)))
    rw [h.fderiv]
    change fderiv ℝ J (Q u) (B u (ι c) + (fderiv ℝ B u) 0 z.1, 0) =
      (s u • A u) (C (T u))
    simp only [map_zero, ContinuousLinearMap.zero_apply, add_zero]
    change B u (ι c) = s u • C (T u) at hu
    rw [hu, ContinuousLinearMap.smul_apply]
    change A u (s u • C (T u)) = s u • A u (C (T u))
    exact map_smul _ _ _
  exact ⟨ι c, fun j hj => ((htheta.iteratedFDeriv ℝ j).eq_of_nhds.trans (hresult j hj)).trans
    (htarget.iteratedFDeriv ℝ j).eq_of_nhds⟩

end PolynomialLift

end OMA.RelativeJet

namespace OMA.RelativeJet

section BumpPolynomial

open scoped BigOperators
variable {m r k : ℕ} {M V : Type*}
  [TopologicalSpace M] [ChartedSpace (Euclid m) M] [T2Space M] [IsManifold (𝓡 m) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a : Fin r → M} (β : ∀ i, SmoothBumpFunction (𝓡 m) (a i))

private noncomputable def bumpPolynomial (τ : M → ℝ) (x : M) :
    (Fin r → Coefficients m k V) →L[ℝ] V :=
  τ x • ∑ i : Fin r, β i x •
    (evalPolynomial (k := k) (F := V) ((chartAt (Euclid m) (a i)) x)).comp (ContinuousLinearMap.proj i)

private theorem smooth_bumpPolynomial {τ : M → ℝ}
    (hτ : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ τ) :
    ContMDiff (𝓡 m) 𝓘(ℝ, (Fin r → Coefficients m k V) →L[ℝ] V) ∞ (bumpPolynomial (k := k) (V := V) β τ) := by
  let C := Coefficients m k V
  have hsum : ContMDiff (𝓡 m) 𝓘(ℝ, (Fin r → C) →L[ℝ] V) ∞
      (fun x : M => ∑ i : Fin r, β i x •
        (evalPolynomial (k := k) (F := V) ((chartAt (Euclid m) (a i)) x)).comp (ContinuousLinearMap.proj i)) := by
    apply contMDiff_finsetSum
    intro i _
    let A : M → (Fin r → C) →L[ℝ] V := fun x => β i x •
      (evalPolynomial (k := k) (F := V) ((chartAt (Euclid m) (a i)) x)).comp (ContinuousLinearMap.proj i)
    change ContMDiff (𝓡 m) 𝓘(ℝ, (Fin r → C) →L[ℝ] V) ∞ A
    intro x
    by_cases hx : x ∈ tsupport (β i)
    · have hchart := smooth_chart ((β i).tsupport_subset_chartAt_source hx)
      have hs : ContMDiff 𝓘(ℝ, Euclid m) 𝓘(ℝ, C →L[ℝ] V) ∞
          (evalPolynomial (m := m) (k := k) (F := V)) := smooth_evalPolynomial.contMDiff
      have hE : ContMDiffAt (𝓡 m) 𝓘(ℝ, C →L[ℝ] V) ∞
          (fun x => evalPolynomial (k := k) (F := V) ((chartAt (Euclid m) (a i)) x)) x :=
        hs.contMDiffAt.comp x hchart
      let L := (ContinuousLinearMap.compL ℝ (Fin r → C) C V).flip
        (ContinuousLinearMap.proj i)
      have hL : ContMDiff 𝓘(ℝ, C →L[ℝ] V) 𝓘(ℝ, (Fin r → C) →L[ℝ] V) ∞ L :=
        L.contDiff.contMDiff
      exact (β i).contMDiff.contMDiffAt.smul (hL.contMDiffAt.comp x hE)
    · have hc : ContMDiffAt (𝓡 m) 𝓘(ℝ, (Fin r → C) →L[ℝ] V) ∞
          (fun _ : M => (0 : (Fin r → C) →L[ℝ] V)) x := contMDiffAt_const
      apply hc.congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      have hz : β i y = 0 := notMem_support.mp (fun hh => hy (subset_tsupport _ hh))
      simp [A, hz]
  exact hτ.smul hsum

omit [T2Space M] [IsManifold (𝓡 m) ∞ M] in
private theorem bumpPolynomial_single (τ : M → ℝ) (x : M) (i : Fin r)
    (c : Coefficients m k V) :
    bumpPolynomial β τ x (Pi.single i c) =
      (τ x * β i x) • evalPolynomial (k := k) (F := V) ((chartAt (Euclid m) (a i)) x) c := by
  classical
  simp only [bumpPolynomial, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single i, Pi.single_eq_same, mul_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero, smul_zero]
  · simp

end BumpPolynomial

end OMA.RelativeJet

namespace OMA.RelativeJet

private theorem exists_jet_perturbations
    {m n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (Euclid m) M]
    [TopologicalSpace N] [ChartedSpace (Euclid n) N]
    [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 m) ∞ M]
    [T2Space N] [SecondCountableTopology N] [IsManifold (𝓡 n) ∞ N]
    (k : ℕ) (L : Set M) (hL : IsCompact L) (f : SmoothMaps m n M N) :
    ∃ (d : ℕ) (g : Euclid d → SmoothMaps m n M N) (S : Set (Euclid d)),
      IsOpen S ∧ 0 ∈ S ∧ g 0 = f ∧
      (∀ p ∈ S, EqOn (g p) f (interior L)ᶜ) ∧
      ContMDiffOn ((𝓡 d).prod (𝓡 m)) (𝓡 n) ∞
        (fun q : Euclid d × M => g q.1 q.2) (S ×ˢ univ) ∧
      (∀ a b q, q ∈ coordDomain g S a b →
        (chartAt (Euclid m) a).symm q.2 ∈ interior L →
        Surjective (fderiv ℝ (coordFamily k g a b) q)) := by
  classical
  obtain ⟨r, a, β, hβ, hcover⟩ := finite_bump_cover L hL f
  obtain ⟨S₀, G, hS₀, hzero, hbase, hG, hsingle⟩ := finite_smooth_translations f r a β hβ
  have hinit (x : M) (hx : x ∈ L) :
      ∃ b : N, G (0, x) ∈ (chartAt (Euclid n) b).source ∧
        Surjective (fderiv ℝ (fun p => (chartAt (Euclid n) b) (G (p, x))) 0) := by
    obtain ⟨i, hi⟩ := hcover x hx
    have hys : G (0, x) ∈ (chartAt (Euclid n) (f (a i))).source := by
      rw [hbase]
      exact hβ i (subset_tsupport _ hi)
    have hs := raw_slice_manifold hS₀ hG hzero x
    have ht : ContDiffAt ℝ ∞ (fun p => (chartAt (Euclid n) (f (a i))) (G (p, x))) 0 :=
      ((smooth_chart hys).comp (0 : Fin r → Euclid n) hs).contDiffAt
    exact ⟨f (a i), finite_translation_rank_zero f a β hS₀ hzero hbase hβ hsingle i hi
      (ht.differentiableAt (by simp))⟩
  obtain ⟨U, hUo, hU₀, hUS, hrank⟩ := raw_rank_uniform hS₀ hzero hG hL hinit
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euclid m) M
  obtain ⟨τ, hτsupp, hτ, -⟩ :=
    isOpen_interior.exists_contMDiff_support_eq (𝓡 m) (n := ⊤) (s := interior L)
  let V := Fin r → Euclid n
  let C := Coefficients m k V
  let d := Module.finrank ℝ (Fin r → C)
  let I : Euclid d ≃L[ℝ] (Fin r → C) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  -- Each chart controls one polynomial block. The common cutoff makes the
  -- parameter field vanish on the complement of the interior.
  let B : M → Euclid d →L[ℝ] V := fun x => (bumpPolynomial β τ x).comp I.toContinuousLinearMap
  have hB : ContMDiff (𝓡 m) 𝓘(ℝ, Euclid d →L[ℝ] V) ∞ B :=
    (((ContinuousLinearMap.compL ℝ (Euclid d) (Fin r → C) V).flip
      I.toContinuousLinearMap).contDiff.contMDiff).comp (smooth_bumpPolynomial β hτ)
  have hfixB (x : M) (hx : x ∉ interior L) : B x = 0 := by
    have hτx : τ x = 0 := notMem_support.mp (by rwa [hτsupp])
    simp [B, bumpPolynomial, hτx]
  let F : Euclid d × M → V := fun q => B q.2 q.1
  have hF : ContMDiff ((𝓡 d).prod (𝓡 m)) 𝓘(ℝ, V) ∞ F :=
    (hB.comp contMDiff_snd).clm_apply contMDiff_fst
  have htube : ∀ᶠ p in 𝓝 (0 : Euclid d), ∀ x ∈ L, B x p ∈ U := by
    apply hL.eventually_forall_of_forall_eventually
    intro x _
    exact hF.continuous.continuousAt.preimage_mem_nhds
      (hUo.mem_nhds (by simpa [F] using hU₀))
  obtain ⟨S, hSU, hSo, hS⟩ := _root_.mem_nhds_iff.mp htube
  have hstay (p : Euclid d) (hp : p ∈ S) (x : M) : B x p ∈ U := by
    by_cases hx : x ∈ L
    · exact hSU hp x hx
    · simpa [hfixB x (fun hh => hx (interior_subset hh))] using hU₀
  let raw : Euclid d × M → N := fun q => G (F q, q.2)
  have hjoint : ContMDiffOn ((𝓡 d).prod (𝓡 m)) (𝓡 n) ∞ raw (S ×ˢ univ) :=
    hG.comp ((hF.prodMk contMDiff_snd).contMDiffOn)
      (fun q hq => ⟨hUS (hstay q.1 hq.1 q.2), trivial⟩)
  have hslice (p : Euclid d) (hp : p ∈ S) :
      ContMDiff (𝓡 m) (𝓡 n) ∞ (fun x => raw (p, x)) :=
    contMDiffOn_univ.mp (hjoint.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun _ hx => ⟨hp, hx⟩))
  let g (p : Euclid d) : SmoothMaps m n M N :=
    if hp : p ∈ S then ⟨fun x => raw (p, x), hslice p hp⟩ else f
  have hgr (p : Euclid d) (hp : p ∈ S) (x : M) : g p x = raw (p, x) := by
    have hg : g p = (⟨fun x => raw (p, x), hslice p hp⟩ : SmoothMaps m n M N) := by
      dsimp only [g]
      exact dif_pos hp
    exact congrArg (fun u : SmoothMaps m n M N => u x) hg
  refine ⟨d, g, S, hSo, hS, ?_, ?_, hjoint.congr (fun q hq => hgr q.1 hq.1 q.2), ?_⟩
  · ext x
    rw [hgr 0 hS]
    exact (congrArg (fun v => G (v, x)) ((B x).map_zero)).trans (hbase x)
  · intro p hp x hx
    rw [hgr p hp]
    change G (B x p, x) = f x
    rw [hfixB x hx, ContinuousLinearMap.zero_apply, hbase]
  · intro a' b q hq hqL
    let e := chartAt (Euclid m) a'
    let d' := chartAt (Euclid n) b
    let x := e.symm q.2
    let D := coordDomain g S a' b
    let H : Euclid d × Euclid m → Euclid n := fun z => d' (raw (z.1, e.symm z.2))
    let J : V × Euclid m → Euclid n := fun z => d' (G (z.1, e.symm z.2))
    have hD : IsOpen D := (chart_family_smooth hSo
      (hjoint.congr (fun q hq => hgr q.1 hq.1 q.2)) a' b).1
    have hH : ContDiffOn ℝ ∞ H D := by
      intro z hz
      have hb := hz.2.2
      rw [hgr _ hz.1] at hb
      exact (raw_chart_smooth hSo hjoint hz.1 hz.2.1 hb).contDiffWithinAt
    have heq : coordFamily k g a' b =ᶠ[𝓝 q] valueJet k H := by
      filter_upwards [continuousAt_fst.preimage_mem_nhds (hSo.mem_nhds hq.1)] with z hz
      have heq' : (g z.1 : M → N) = fun x => raw (z.1, x) := funext (hgr z.1 hz)
      change sectionCoordinates k a' b (g z.1) z.2 = _
      rw [heq']
      rfl
    rw [heq.fderiv_eq]
    apply valueJet_rank hD hH hq
    intro w hw
    have hx : x ∈ L := interior_subset hqL
    obtain ⟨i, hi⟩ := hcover x hx
    let e' := chartAt (Euclid m) (a i)
    let T : Euclid m → Euclid m := e' ∘ e.symm
    let Z : Euclid m → Euclid m := e ∘ e'.symm
    have hex : x ∈ e.source := e.map_target hq.2.1
    have heq₂ : e x = q.2 := e.right_inv hq.2.1
    have he'x : x ∈ e'.source := (β i).support_subset_source hi
    have hT : ContDiffAt ℝ ∞ T q.2 := by rw [← heq₂]; exact chartTransition hex he'x
    have hZ : ContDiffAt ℝ ∞ Z (T q.2) := chartTransition he'x hex
    have hZT : Z ∘ T =ᶠ[𝓝 q.2] id := by rw [← heq₂]; exact chartTransition_leftInverse hex he'x
    let A : Euclid m → Euclid d →L[ℝ] V := B ∘ e.symm
    let weight : Euclid m → ℝ := fun u => τ (e.symm u) * β i (e.symm u)
    have heM := smooth_chart_symm hq.2.1
    have hA : ContDiffAt ℝ ∞ A q.2 := (hB.contMDiffAt.comp _ heM).contDiffAt
    have hweight : ContDiffAt ℝ ∞ weight q.2 :=
      ((hτ.contMDiffAt.comp _ heM).mul ((β i).contMDiff.contMDiffAt.comp _ heM)).contDiffAt
    have hweight₀ : weight q.2 ≠ 0 :=
      mul_ne_zero (by change x ∈ support τ; rwa [hτsupp]) hi
    have hb := hq.2.2
    rw [hgr _ hq.1] at hb
    have hUSq : B x q.1 ∈ U := hstay q.1 hq.1 x
    have hJ : ContDiffAt ℝ ∞ J (A q.2 q.1, q.2) :=
      raw_chart_smooth hS₀ hG (hUS hUSq) hq.2.1 hb
    have hJrank : Surjective (fderiv ℝ (fun v => J (v, q.2)) (A q.2 q.1)) :=
      hrank (B x q.1) hUSq x hx b hb
    let ι : C → Euclid d := fun c => I.symm (Pi.single i c)
    have hι : ∀ c, (fun u => A u (ι c)) =ᶠ[𝓝 q.2]
        fun u => weight u • evalPolynomial (T u) c := by
      intro c
      apply Filter.Eventually.of_forall
      intro u
      change bumpPolynomial β τ (e.symm u) (I (I.symm (Pi.single i c))) = _
      rw [I.apply_symm_apply]
      exact bumpPolynomial_single β τ _ i c
    exact polynomial_jet_variations k hA hJ hJrank hT hZ hZT hweight hweight₀ ι hι hw

theorem solve
    {m n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (Euclid m) M]
    [TopologicalSpace N] [ChartedSpace (Euclid n) N]
    [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 m) ∞ M]
    [T2Space N] [SecondCountableTopology N] [IsManifold (𝓡 n) ∞ N]
    (k c : ℕ) (L : Set M) (hL : IsCompactFullDimensionalSubmanifold (m := m) L)
    (f : SmoothMaps m n M N) (V : Set (Jet m n k M N)) (hV : IsJetSubmanifold V c)
    (havoid : Disjoint (jet k f '' (interior L)ᶜ) V)
    (W : Set (SmoothMaps m n M N)) (hW : W ∈ @nhds _ strongWhitneyTopology f) :
    ∃ g ∈ W, JetTransverse g V c ∧ EqOn g f (interior L)ᶜ := by
  obtain ⟨d, g, S, hSo, h0, hbase, hfix, hjoint, hfull⟩ :=
    exists_jet_perturbations k L hL.1 f
  have hcont (r : ℕ) (x : M) (_ : x ∈ L) :=
    jet_family_continuousAt hSo hjoint h0 x r
  have hcharts (a : M) (b : N) := chart_family_smooth hSo hjoint a b
  have hagree : ∀ᶠ p in 𝓝 (0 : Euclid d), EqOn (g p) (g 0) (interior L)ᶜ := by
    rw [hbase]
    exact Filter.mem_of_superset (hSo.mem_nhds h0) hfix
  have hg := tendsto_strong_of_compact_support hL.1 g 0 hagree hcont
  rw [hbase] at hg
  have hnear : S ∩ g ⁻¹' W ∈ 𝓝 (0 : Euclid d) :=
    inter_mem (hSo.mem_nhds h0) (hg hW)
  have hdense := dense_of_mem_residual (meagre_jet_failure g S (interior L) V hV (fun a b => (hcharts a b).1)
    (fun a b => (hcharts a b).2 k) hfull)
  obtain ⟨p, hgood, hp⟩ := hdense.inter_nhds_nonempty hnear
  refine ⟨g p, hp.2, ?_, hfix p hp.1⟩
  intro x hx
  by_cases hxi : x ∈ interior L
  · by_contra hh
    exact hgood ⟨hp.1, x, hxi, hx, hh⟩
  · have heq := jet_eqOn_fixed k hL.1 (hfix p hp.1) hxi
    rw [heq] at hx
    exact False.elim (disjoint_left.1 havoid (mem_image_of_mem _ hxi) hx)

end OMA.RelativeJet

theorem OMA.solution : type_of% @OMA.S_mo_442914.main := by
  exact OMA.RelativeJet.solve
