import OMAStatements.S_mo_329975

/- Crux. For every compact set K, every neighborhood stage U of K, and
every x in the completed projective tensor square of that stage, if for every
z and w in K and every m and n in ℕ the double Taylor jet of x at (z,w) of
order (m,n) is zero, then there is a neighborhood stage V contained in U
such that the completed tensor restriction from U to V maps x to zero.
-/

open scoped TensorProduct Topology NNReal
open OMA.S_mo_329975 TopologicalSpace UniformSpace Filter

noncomputable section

private def common {K : Set ℂ} (U V : Neighborhood K) : Neighborhood K :=
  ⟨U.val ⊓ V.val, fun _ hz => ⟨U.property hz, V.property hz⟩⟩

private theorem le_common_left {K : Set ℂ} (U V : Neighborhood K) :
    U ≤ common U V := fun _ hz => hz.1

private theorem le_common_right {K : Set ℂ} (U V : Neighborhood K) :
    V ≤ common U V := fun _ hz => hz.2

private theorem common_le {K : Set ℂ} {U V W : Neighborhood K} (hU : U ≤ W) (hV : V ≤ W) :
    common U V ≤ W := fun _ hz => ⟨hU hz, hV hz⟩

local instance (K : Set ℂ) : Nonempty (Neighborhood K) := ⟨⟨⊤, Set.subset_univ K⟩⟩

local instance (K : Set ℂ) : IsDirectedOrder (Neighborhood K) :=
  ⟨fun U V => ⟨common U V, le_common_left U V, le_common_right U V⟩⟩

private def completionInclusion (E : Type*) [UniformSpace E] [AddCommGroup E]
    [IsUniformAddGroup E] [Module ℂ E] [UniformContinuousConstSMul ℂ E] :
    E →L[ℂ] Completion E where
  toFun := (↑)
  map_add' := Completion.coe_add
  map_smul' := Completion.coe_smul
  cont := Completion.continuous_coe _

@[simp]
private theorem completionInclusion_apply {E : Type*} [UniformSpace E] [AddCommGroup E]
    [IsUniformAddGroup E] [Module ℂ E] [UniformContinuousConstSMul ℂ E] (x : E) :
    completionInclusion E x = (x : Completion E) := rfl

private theorem completion_tensorMap {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (f : E →L[ℂ] F) (x y : E) :
    completedTensorMap f ((x ⊗ₜ[ℂ] y : ProjectiveTensor E) : CompletedTensor E) =
      ((f x ⊗ₜ[ℂ] f y : ProjectiveTensor F) : CompletedTensor F) := by
  rw [completedTensorMap, ContinuousLinearMap.completion_apply_coe]
  exact congrArg (fun t : ProjectiveTensor F => (t : CompletedTensor F))
    (TensorProduct.map_tmul f.toLinearMap f.toLinearMap x y)

private theorem completed_ext {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [T2Space F]
    {f g : CompletedTensor E →L[ℂ] F}
    (h : ∀ x y : E, f ((x ⊗ₜ[ℂ] y : ProjectiveTensor E) : CompletedTensor E) =
      g ((x ⊗ₜ[ℂ] y : ProjectiveTensor E) : CompletedTensor E)) : f = g := by
  have he : f.toLinearMap.comp (completionInclusion (ProjectiveTensor E)).toLinearMap =
      g.toLinearMap.comp (completionInclusion (ProjectiveTensor E)).toLinearMap := by
    apply TensorProduct.ext
    ext x y
    exact h x y
  ext x
  have hd : DenseRange (fun x : ProjectiveTensor E => (x : CompletedTensor E)) :=
    Completion.denseRange_coe
  exact congrFun (hd.equalizer f.continuous g.continuous
    (funext fun x => DFunLike.congr_fun he x)) x

private theorem restrict_comp {K : Set ℂ} {U V W : Neighborhood K}
    (hUV : U ≤ V) (hVW : V ≤ W) (x : HolomorphicStage U) :
    restrictStage V W hVW (restrictStage U V hUV x) = restrictStage U W (hUV.trans hVW) x := by
  rfl

private theorem toGerm_restrict {K : Set ℂ} {U V : Neighborhood K}
    (h : U ≤ V) (x : HolomorphicStage U) :
    toGerm V (restrictStage U V h x) = toGerm U x :=
  Module.DirectLimit.of_f

private def germTensorMap {K : Set ℂ} (U : Neighborhood K) :
    CompletedTensor (HolomorphicStage U) →L[ℂ] CompletedTensor (HolomorphicGerms K) :=
  completedTensorMap (E := HolomorphicStage U) (F := HolomorphicGerms K) (toGerm U)

private def restrictTensor {K : Set ℂ} {U V : Neighborhood K} (h : U ≤ V) :
    CompletedTensor (HolomorphicStage U) →L[ℂ] CompletedTensor (HolomorphicStage V) :=
  completedTensorMap (E := HolomorphicStage U) (F := HolomorphicStage V) (restrictStage U V h)

private def forwardLinear (K : Set ℂ) :
    TensorInductiveLimit K →ₗ[ℂ] CompletedTensor (HolomorphicGerms K) :=
  Module.DirectLimit.lift ℂ (Neighborhood K) (fun U => CompletedTensor (HolomorphicStage U))
    (@tensorTransition K) (fun U => (germTensorMap U).toLinearMap) <| by
      intro U V h z
      have he : (germTensorMap V).comp (restrictTensor (K := K) (U := U) (V := V) h) = germTensorMap U := by
        apply completed_ext
        intro x y
        simp only [ContinuousLinearMap.comp_apply, germTensorMap, restrictTensor,
          completion_tensorMap, toGerm_restrict]
      exact DFunLike.congr_fun he z

private theorem forwardLinear_inclusion {K : Set ℂ} (U : Neighborhood K)
    (x : CompletedTensor (HolomorphicStage U)) :
    forwardLinear K (limitInclusion (@tensorTransition K) U x) = germTensorMap U x :=
  Module.DirectLimit.lift_of _ _ _

private def stagePairAt {K : Set ℂ} (U V W : Neighborhood K) (hU : U ≤ W) (hV : V ≤ W) :
    HolomorphicStage U →ₗ[ℂ] HolomorphicStage V →ₗ[ℂ] TensorInductiveLimit K :=
  (((TensorProduct.mk ℂ (HolomorphicStage W) (HolomorphicStage W)).compr₂
    ((limitInclusion (@tensorTransition K) W).comp
      (completionInclusion (ProjectiveTensor (HolomorphicStage W))).toLinearMap)).comp
        (restrictStage U W hU).toLinearMap).compl₂ (restrictStage V W hV).toLinearMap

private theorem stagePairAt_apply {K : Set ℂ} (U V W : Neighborhood K)
    (hU : U ≤ W) (hV : V ≤ W) (x : HolomorphicStage U) (y : HolomorphicStage V) :
    stagePairAt U V W hU hV x y = limitInclusion (@tensorTransition K) W
      ((restrictStage U W hU x ⊗ₜ[ℂ] restrictStage V W hV y :
        ProjectiveTensor (HolomorphicStage W)) : CompletedTensor (HolomorphicStage W)) := rfl

set_option maxHeartbeats 800000 in
private theorem restrictTensor_tmul {K : Set ℂ} {W T : Neighborhood K} (h : W ≤ T)
    (x y : HolomorphicStage W) :
    restrictTensor (K := K) (U := W) (V := T) h ((x ⊗ₜ[ℂ] y : ProjectiveTensor (HolomorphicStage W)) :
        CompletedTensor (HolomorphicStage W)) =
      ((restrictStage W T h x ⊗ₜ[ℂ] restrictStage W T h y :
        ProjectiveTensor (HolomorphicStage T)) : CompletedTensor (HolomorphicStage T)) := by
  simp only [restrictTensor, completion_tensorMap]

private theorem inclusion_restrictTensor {K : Set ℂ} {W T : Neighborhood K} (h : W ≤ T)
    (x : CompletedTensor (HolomorphicStage W)) :
    limitInclusion (@tensorTransition K) T (restrictTensor (K := K) (U := W) (V := T) h x) =
      limitInclusion (@tensorTransition K) W x :=
  Module.DirectLimit.of_f (f := @tensorTransition K) (hij := h) (x := x)

set_option maxHeartbeats 800000 in
private theorem stagePairAt_transition {K : Set ℂ} {U V W T : Neighborhood K}
    (hU : U ≤ W) (hV : V ≤ W) (h : W ≤ T) (x : HolomorphicStage U) (y : HolomorphicStage V) :
    stagePairAt U V T (hU.trans h) (hV.trans h) x y = stagePairAt U V W hU hV x y := by
  simp only [stagePairAt_apply, ← restrict_comp hU h x, ← restrict_comp hV h y]
  rw [← restrictTensor_tmul (K := K) (W := W) (T := T) h
    (restrictStage U W hU x) (restrictStage V W hV y)]
  exact inclusion_restrictTensor (K := K) (W := W) (T := T) h _

private def stagePair {K : Set ℂ} (U V : Neighborhood K) :
    HolomorphicStage U →ₗ[ℂ] HolomorphicStage V →ₗ[ℂ] TensorInductiveLimit K :=
  stagePairAt U V (common U V) (le_common_left U V) (le_common_right U V)

private theorem stagePair_eq {K : Set ℂ} {U V W : Neighborhood K} (hU : U ≤ W) (hV : V ≤ W)
    (x : HolomorphicStage U) (y : HolomorphicStage V) :
    stagePair U V x y = stagePairAt U V W hU hV x y :=
  (stagePairAt_transition (le_common_left U V) (le_common_right U V) (common_le hU hV) x y).symm

private theorem stagePair_same {K : Set ℂ} (U : Neighborhood K) (x y : HolomorphicStage U) :
    stagePair U U x y = limitInclusion (@tensorTransition K) U
      ((x ⊗ₜ[ℂ] y : ProjectiveTensor (HolomorphicStage U)) : CompletedTensor (HolomorphicStage U)) := by
  rw [stagePair_eq le_rfl le_rfl]
  rfl

private def pairAux {K : Set ℂ} (U : Neighborhood K) :
    HolomorphicGerms K →ₗ[ℂ] HolomorphicStage U →ₗ[ℂ] TensorInductiveLimit K :=
  Module.DirectLimit.lift ℂ (Neighborhood K) (fun V => HolomorphicStage V) (@germTransition K)
    (fun V => (stagePair U V).flip) <| by
      intro V W h y
      apply LinearMap.ext
      intro x
      change stagePair U W x (restrictStage V W h y) = stagePair U V x y
      rw [stagePair_eq (le_common_left U W) (le_common_right U W),
        stagePair_eq (le_common_left U W) (h.trans (le_common_right U W))]
      rfl

private theorem pairAux_toGerm {K : Set ℂ} (U V : Neighborhood K) (x : HolomorphicStage U)
    (y : HolomorphicStage V) : pairAux U (toGerm V y) x = stagePair U V x y := by
  exact congrArg (fun f : HolomorphicStage U →ₗ[ℂ] TensorInductiveLimit K => f x)
    (Module.DirectLimit.lift_of _ _ _)

private def germPair (K : Set ℂ) :
    HolomorphicGerms K →ₗ[ℂ] HolomorphicGerms K →ₗ[ℂ] TensorInductiveLimit K :=
  Module.DirectLimit.lift ℂ (Neighborhood K) (fun U => HolomorphicStage U) (@germTransition K)
    (fun U => (pairAux U).flip) <| by
      intro U W h x
      apply LinearMap.ext
      intro y
      obtain ⟨V, y, rfl⟩ := Module.DirectLimit.exists_of y
      change pairAux W (toGerm V y) (restrictStage U W h x) = pairAux U (toGerm V y) x
      rw [pairAux_toGerm, pairAux_toGerm, stagePair_eq (le_common_left W V) (le_common_right W V),
        stagePair_eq (h.trans (le_common_left W V)) (le_common_right W V)]
      rfl

private theorem germPair_toGerm {K : Set ℂ} (U V : Neighborhood K) (x : HolomorphicStage U)
    (y : HolomorphicStage V) : germPair K (toGerm U x) (toGerm V y) = stagePair U V x y := by
  have he : germPair K (toGerm U x) = (pairAux U).flip x :=
    Module.DirectLimit.lift_of _ _ _
  rw [he]
  exact pairAux_toGerm U V x y

private def extendSeminorm {E : Type*} [UniformSpace E] [AddCommGroup E] [Module ℂ E]
    [IsUniformAddGroup E] [UniformContinuousConstSMul ℂ E]
    (p : Seminorm ℂ E) (hp : Continuous p) : Seminorm ℂ (Completion E) := by
  have he : ∀ x : E, Completion.extension (⇑p) (x : Completion E) = p x :=
    Completion.extension_coe (Seminorm.uniformContinuous_of_continuousAt_zero hp.continuousAt)
  have hc : Continuous (Completion.extension (⇑p)) := Completion.continuous_extension
  refine Seminorm.of (Completion.extension (⇑p)) ?_ ?_
  · intro x y
    refine Completion.induction_on₂ x y
      (isClosed_le (hc.comp (continuous_fst.add continuous_snd))
        ((hc.comp continuous_fst).add (hc.comp continuous_snd))) ?_
    intro a b
    rw [← Completion.coe_add, he, he, he]
    exact map_add_le_add p a b
  · intro c x
    refine Completion.induction_on x
      (isClosed_eq (hc.comp (continuous_const_smul c)) (continuous_const.mul hc)) ?_
    intro a
    rw [← Completion.coe_smul, he, he, map_smul_eq_mul]

private theorem extendSeminorm_apply_coe {E : Type*} [UniformSpace E] [AddCommGroup E]
    [Module ℂ E] [IsUniformAddGroup E] [UniformContinuousConstSMul ℂ E]
    (p : Seminorm ℂ E) (hp : Continuous p) (x : E) :
    extendSeminorm p hp (x : Completion E) = p x :=
  Completion.extension_coe (Seminorm.uniformContinuous_of_continuousAt_zero hp.continuousAt) x

private theorem extendSeminorm_continuous {E : Type*} [UniformSpace E] [AddCommGroup E]
    [Module ℂ E] [IsUniformAddGroup E] [UniformContinuousConstSMul ℂ E]
    (p : Seminorm ℂ E) (hp : Continuous p) : Continuous (extendSeminorm p hp) :=
  Completion.continuous_extension

private theorem completion_withSeminorms {E : Type*} [UniformSpace E] [AddCommGroup E]
    [Module ℂ E] [IsUniformAddGroup E] [UniformContinuousConstSMul ℂ E] {ι : Type*}
    {p : SeminormFamily ℂ E ι} (hp : WithSeminorms p) :
    WithSeminorms (fun q : {q : Seminorm ℂ (Completion E) // Continuous q} => q.val) := by
  classical
  let q : SeminormFamily ℂ (Completion E) {q : Seminorm ℂ (Completion E) // Continuous q} :=
    Subtype.val
  change WithSeminorms q
  apply (q.withSeminorms_iff_nhds_eq_iInf).2
  apply le_antisymm
  · refine le_iInf fun j => Filter.map_le_iff_le_comap.mp ?_
    change Tendsto (q j) (𝓝 0) (𝓝 0)
    simpa only [map_zero] using j.property.tendsto (0 : Completion E)
  · intro V hV
    obtain ⟨C, hC, hClosed, hCV⟩ := exists_mem_nhds_isClosed_subset hV
    have hpre : (fun x : E => (x : Completion E)) ⁻¹' C ∈ 𝓝 (0 : E) := by
      have hcoe : Continuous (fun x : E => (x : Completion E)) := Completion.continuous_coe E
      have ht := hcoe.tendsto (0 : E)
      rw [Completion.coe_zero] at ht
      exact ht hC
    obtain ⟨⟨s, r⟩, hr, hsub⟩ := hp.hasBasis_zero_ball.mem_iff.mp hpre
    let p' := s.sup p
    have hp' : Continuous p' := Seminorm.continuous_finsetSup fun i _ =>
      hp.continuous_seminorm i
    let j : {q : Seminorm ℂ (Completion E) // Continuous q} :=
      ⟨extendSeminorm p' hp', extendSeminorm_continuous p' hp'⟩
    let B := (q j).ball 0 r
    have hOpen : IsOpen B := by
      change IsOpen ((q j).ball 0 r)
      rw [Seminorm.ball_zero_eq]
      exact isOpen_lt j.property continuous_const
    have hBC : B ⊆ C := by
      refine (Completion.denseRange_coe.subset_closure_image_preimage_of_isOpen hOpen).trans ?_
      apply closure_minimal _ hClosed
      rintro _ ⟨x, hx, rfl⟩
      apply hsub
      change (x : Completion E) ∈ B at hx
      simpa only [B, Seminorm.mem_ball_zero, q, j, extendSeminorm_apply_coe] using hx
    refine Filter.mem_of_superset ((iInf_le (fun j => (𝓝 0).comap (q j)) j) ?_) (hBC.trans hCV)
    change (q j).ball 0 r ∈ (𝓝 0).comap (q j)
    rw [Seminorm.ball_zero_eq_preimage_ball]
    exact Filter.preimage_mem_comap (Metric.ball_mem_nhds 0 hr)

private theorem continuous_fromLimit {ι : Type*} [Preorder ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    [∀ i, TopologicalSpace (E i)]
    {transition : ∀ i j, i ≤ j → E i →ₗ[ℂ] E j}
    {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] {κ : Type*}
    {q : SeminormFamily ℂ F κ} (hq : WithSeminorms q) (f : InductiveLimit transition →ₗ[ℂ] F)
    (hf : ∀ i, Continuous (f.comp (limitInclusion transition i))) : Continuous f := by
  apply hq.continuous_of_continuous_comp
  intro j
  have h : WithSeminorms (limitSeminorms transition) := ⟨rfl⟩
  exact h.continuous_seminorm ⟨(q j).comp f, fun i => (hq.continuous_seminorm j).comp (hf i)⟩

private def forward (K : Set ℂ) :
    TensorInductiveLimit K →L[ℂ] CompletedTensor (HolomorphicGerms K) where
  toLinearMap := forwardLinear K
  cont := by
    have h : WithSeminorms (projectiveSeminorms (HolomorphicGerms K)) := ⟨rfl⟩
    refine continuous_fromLimit (completion_withSeminorms h) (forwardLinear K) ?_
    intro U
    have he : (forwardLinear K).comp (limitInclusion (@tensorTransition K) U) =
        (germTensorMap U).toLinearMap := by
      apply LinearMap.ext
      exact forwardLinear_inclusion U
    rw [he]
    exact (germTensorMap U).continuous

private theorem forward_inclusion {K : Set ℂ} (U : Neighborhood K)
    (x : CompletedTensor (HolomorphicStage U)) :
    forward K (limitInclusion (@tensorTransition K) U x) = germTensorMap U x :=
  forwardLinear_inclusion U x

local instance (K : Set ℂ) : UniformSpace (TensorInductiveLimit K) :=
  (limitSeminorms (@tensorTransition K)).addGroupFilterBasis.uniformSpace

local instance (K : Set ℂ) : IsUniformAddGroup (TensorInductiveLimit K) :=
  (limitSeminorms (@tensorTransition K)).addGroupFilterBasis.isUniformAddGroup

local instance (K : Set ℂ) : ContinuousSMul ℂ (TensorInductiveLimit K) :=
  (limitSeminorms (@tensorTransition K)).moduleFilterBasis.continuousSMul

private def inverseOnTensor (K : Set ℂ)
    (hpair : Continuous (fun xy : HolomorphicGerms K × HolomorphicGerms K => germPair K xy.1 xy.2)) :
    ProjectiveTensor (HolomorphicGerms K) →L[ℂ] TensorInductiveLimit K where
  toLinearMap := TensorProduct.lift (germPair K)
  cont := by
    have h : WithSeminorms (limitSeminorms (@tensorTransition K)) := ⟨rfl⟩
    have hs : WithSeminorms (projectiveSeminorms (HolomorphicGerms K)) := ⟨rfl⟩
    refine h.continuous_of_continuous_comp (TensorProduct.lift (germPair K)) fun j => ?_
    refine hs.continuous_seminorm ⟨(limitSeminorms (@tensorTransition K) j).comp
      (TensorProduct.lift (germPair K)), ?_⟩
    change Continuous (fun xy : HolomorphicGerms K × HolomorphicGerms K =>
      (limitSeminorms (@tensorTransition K) j) ((TensorProduct.lift (germPair K)) (xy.1 ⊗ₜ[ℂ] xy.2)))
    simp only [TensorProduct.lift.tmul]
    exact (h.continuous_seminorm j).comp hpair

set_option maxHeartbeats 1200000 in
private theorem comparison (K : Set ℂ) [hsep : T2Space (TensorInductiveLimit K)]
    [CompleteSpace (TensorInductiveLimit K)]
    (hpair : Continuous (fun xy : HolomorphicGerms K × HolomorphicGerms K => germPair K xy.1 xy.2)) :
    ∃ e : TensorInductiveLimit K ≃L[ℂ] CompletedTensor (HolomorphicGerms K),
      ∀ (U : Neighborhood K) (x : CompletedTensor (HolomorphicStage U)),
        e (limitInclusion (@tensorTransition K) U x) = completedTensorMap (toGerm U) x := by
  let G := HolomorphicGerms K
  let X := TensorInductiveLimit K
  letI : @T0Space (TensorInductiveLimit K)
      (show UniformSpace (TensorInductiveLimit K) from inferInstance).toTopologicalSpace :=
    @T1Space.t0Space (TensorInductiveLimit K) _ (@T2Space.t1Space (TensorInductiveLimit K) _ hsep)
  letI : @ContinuousConstSMul ℂ (TensorInductiveLimit K)
      (show UniformSpace (TensorInductiveLimit K) from inferInstance).toTopologicalSpace _ :=
    @ContinuousSMul.continuousConstSMul ℂ (TensorInductiveLimit K) _ _ _
      (limitSeminorms (@tensorTransition K)).moduleFilterBasis.continuousSMul
  let f := forward K
  let i := completionInclusion (ProjectiveTensor G)
  let g : CompletedTensor G →L[ℂ] X := (inverseOnTensor K hpair).extend i
  have hg (x y : G) :
      g ((x ⊗ₜ[ℂ] y : ProjectiveTensor G) : CompletedTensor G) = germPair K x y := by
    have he : DenseRange i := Completion.denseRange_coe
    have hi : IsUniformInducing i := Completion.isUniformInducing_coe (ProjectiveTensor G)
    change g (i (x ⊗ₜ[ℂ] y)) = _
    calc
      g (i (x ⊗ₜ[ℂ] y)) = inverseOnTensor K hpair (x ⊗ₜ[ℂ] y) :=
        (inverseOnTensor K hpair).extend_eq he hi (x ⊗ₜ[ℂ] y)
      _ = _ := TensorProduct.lift.tmul x y
  have hfg : f.comp g = ContinuousLinearMap.id ℂ (CompletedTensor G) := by
    apply completed_ext
    intro x y
    obtain ⟨U, a, b, ha, hb⟩ := Module.DirectLimit.exists_of₂ x y
    change toGerm U a = x at ha
    change toGerm U b = y at hb
    subst x
    subst y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hg, germPair_toGerm,
      stagePair_same, f, forward_inclusion, germTensorMap, completion_tensorMap]
  have hgf (x : X) : g (f x) = x := by
    obtain ⟨U, a, rfl⟩ := Module.DirectLimit.exists_of x
    let j := continuousLimitInclusion (@tensorTransition K) U
    have hj : (g.comp f).comp j = j := by
      apply completed_ext
      intro a b
      change g (forward K (limitInclusion (@tensorTransition K) U
        ((a ⊗ₜ[ℂ] b : ProjectiveTensor (HolomorphicStage U)) : CompletedTensor (HolomorphicStage U)))) = _
      simp only [forward_inclusion, germTensorMap, completion_tensorMap, hg,
        germPair_toGerm, stagePair_same]
      rfl
    exact DFunLike.congr_fun hj a
  let e : X ≃L[ℂ] CompletedTensor G :=
    { f with
      invFun := g
      left_inv := hgf
      right_inv := fun x => DFunLike.congr_fun hfg x
      continuous_invFun := g.continuous }
  exact ⟨e, fun U x => forward_inclusion U x⟩

open scoped Pointwise NNReal
open Set Metric



private theorem compact_add_subset_open {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] {S O : Set F} (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ V ∈ 𝓝 (0 : F), S + V ⊆ O := by
  have hpre : (fun z : F × F => z.1 + z.2) ⁻¹' O ∈ 𝓝ˢ (S ×ˢ ({0} : Set F)) := by
    apply (hO.preimage continuous_add).mem_nhdsSet.mpr
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change y ∈ ({0} : Set F) at hy
    change x + y ∈ O
    rw [Set.mem_singleton_iff.mp hy, add_zero]
    exact hSO hx
  rw [hS.nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton] at hpre
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hpre
  refine ⟨V, hV, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact hUV (show (x, y) ∈ U ×ˢ V from ⟨subset_of_mem_nhdsSet hU hx, hy⟩)

private theorem compact_smul_subset_nhds {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {D V : Set F} (hD : IsCompact D) (hV : V ∈ 𝓝 (0 : F)) :
    ∃ r : ℝ, 0 < r ∧ r • D ⊆ V := by
  obtain ⟨R, hR⟩ := absorbs_iff_norm.mp (hD.isVonNBounded ℝ hV)
  let a := max R 1
  have ha : 0 < a := zero_lt_one.trans_le (le_max_right R 1)
  have hsub := hR a (by simpa only [Real.norm_eq_abs, abs_of_pos ha] using le_max_left R 1)
  refine ⟨a⁻¹, inv_pos.mpr ha, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨v, hv, rfl⟩ := hsub hd
  simpa only [inv_smul_smul₀ ha.ne'] using hv

private structure CompactDisk (E : Type*) [AddCommGroup E] [Module ℝ E] [Module ℂ E]
    [TopologicalSpace E] where
  carrier : Set E
  compact : IsCompact carrier
  balanced : Balanced ℂ carrier
  convex : Convex ℝ carrier
  zero_mem : 0 ∈ carrier

private structure Avoidance {E F : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E]
    [TopologicalSpace E] [TopologicalSpace F] (f : E → F) where
  disk : CompactDisk E
  gate : Set F
  isOpen_gate : IsOpen gate
  image_subset_gate : f '' disk.carrier ⊆ gate

private theorem grow_disk {E F : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E]
    [SMulCommClass ℂ ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousConstSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [T2Space F] [ContinuousSMul ℝ F]
    (f : E →L[ℝ] F) (a : Avoidance (⇑f)) (D : CompactDisk E) {z : F}
    (hz : z ∉ Set.range f) :
    ∃ b : Avoidance (⇑f), a.disk.carrier ⊆ b.disk.carrier ∧
      (∃ r : ℝ, 0 < r ∧ r • D.carrier ⊆ b.disk.carrier) ∧
      b.gate ⊆ a.gate ∧ z ∉ closure b.gate := by
  have hK := a.disk.compact.image f.continuous
  have hzK : z ∈ (f '' a.disk.carrier)ᶜ := fun ⟨x, _, hx⟩ => hz ⟨x, hx⟩
  obtain ⟨C, hC, hClosed, hSub⟩ :=
    exists_mem_nhds_isClosed_subset (hK.isClosed.isOpen_compl.mem_nhds hzK)
  have hOpen : IsOpen (a.gate \ C) := a.isOpen_gate.sdiff hClosed
  have hImage : f '' a.disk.carrier ⊆ a.gate \ C := by
    intro x hx
    exact ⟨a.image_subset_gate hx, fun h => hSub h hx⟩
  obtain ⟨V, hV, hAdd⟩ := compact_add_subset_open hK hOpen hImage
  obtain ⟨r, hr, hrV⟩ := compact_smul_subset_nhds (D.compact.image f.continuous) hV
  have hZero : 0 ∈ r • D.carrier := ⟨0, D.zero_mem, smul_zero r⟩
  let D' : CompactDisk E :=
    ⟨a.disk.carrier + r • D.carrier, a.disk.compact.add (D.compact.smul r),
      a.disk.balanced.add (D.balanced.smul r), a.disk.convex.add (D.convex.smul r),
      by simpa only [add_zero] using Set.add_mem_add a.disk.zero_mem hZero⟩
  have hD' : f '' D'.carrier ⊆ a.gate \ C := by
    rintro _ ⟨_, ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    apply hAdd
    rw [map_add, map_smul]
    exact Set.add_mem_add ⟨x, hx, rfl⟩ (hrV ⟨f y, ⟨y, hy, rfl⟩, rfl⟩)
  refine ⟨⟨D', a.gate \ C, hOpen, hD'⟩, ?_, ⟨r, hr, ?_⟩, Set.diff_subset, ?_⟩
  · intro x hx
    exact ⟨x, hx, 0, hZero, add_zero x⟩
  · intro x hx
    exact ⟨0, a.disk.zero_mem, x, hx, zero_add x⟩
  · intro hz'
    have hClosure : closure (a.gate \ C) ⊆ (interior C)ᶜ :=
      closure_minimal (fun _ hx hi => hx.2 (interior_subset hi)) isOpen_interior.isClosed_compl
    exact hClosure hz' (mem_interior_iff_mem_nhds.mpr hC)

private theorem surjective_of_compact_disks {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [Module ℂ E] [SMulCommClass ℂ ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousConstSMul ℝ E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [T2Space F] [ContinuousSMul ℝ F]
    (f : E →L[ℝ] F) (hf : IsDenseInducing f) (D : ℕ → CompactDisk E)
    (hfinal : ∀ S : Set E, Balanced ℂ S → Convex ℝ S →
      (∀ n, ∃ r : ℝ, 0 < r ∧ r • (D n).carrier ⊆ S) → S ∈ 𝓝 (0 : E)) :
    Function.Surjective f := by
  intro y
  by_contra hy
  have hy' : y ∉ Set.range f := hy
  let z (n : ℕ) := ((n : ℝ) + 1)⁻¹ • y
  have hz (n : ℕ) : z n ∉ Set.range f := by
    rintro ⟨x, e⟩
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    apply hy'
    refine ⟨((n : ℝ) + 1) • x, ?_⟩
    rw [map_smul, e]
    exact smul_inv_smul₀ hn y
  let a₀ : Avoidance (⇑f) :=
    ⟨⟨{0}, isCompact_singleton, by
        intro c _ x hx
        obtain ⟨v, hv, rfl⟩ := hx
        change c • v ∈ ({0} : Set E)
        rw [Set.mem_singleton_iff.mp hv, smul_zero]
        exact Set.mem_singleton 0, convex_singleton 0, rfl⟩,
      Set.univ, isOpen_univ, Set.subset_univ _⟩
  let step (n : ℕ) (a : Avoidance (⇑f)) := grow_disk f a (D n) (hz n)
  let A : ℕ → Avoidance (⇑f) := Nat.rec a₀ (fun n a => (step n a).choose)
  have h₁ (n : ℕ) : (A n).disk.carrier ⊆ (A (n + 1)).disk.carrier :=
    (step n (A n)).choose_spec.1
  have h₂ (n : ℕ) : ∃ r : ℝ, 0 < r ∧ r • (D n).carrier ⊆ (A (n + 1)).disk.carrier :=
    (step n (A n)).choose_spec.2.1
  have h₃ (n : ℕ) : (A (n + 1)).gate ⊆ (A n).gate :=
    (step n (A n)).choose_spec.2.2.1
  have h₄ (n : ℕ) : z n ∉ closure (A (n + 1)).gate :=
    (step n (A n)).choose_spec.2.2.2
  have hmono : Monotone (fun n => (A n).disk.carrier) := monotone_nat_of_le_succ h₁
  have hanti : Antitone (fun n => (A n).gate) := antitone_nat_of_succ_le h₃
  let S := ⋃ n, (A n).disk.carrier
  have hS : S ∈ 𝓝 (0 : E) :=
    hfinal S (balanced_iUnion fun n => (A n).disk.balanced)
      (hmono.directed_le.convex_iUnion fun n => (A n).disk.convex) (fun n => by
        obtain ⟨r, hr, hs⟩ := h₂ n
        exact ⟨r, hr, hs.trans (Set.subset_iUnion (fun m => (A m).disk.carrier) (n + 1))⟩)
  have hSout (n : ℕ) : z n ∉ closure (f '' S) := by
    apply notMem_subset (closure_mono _) (h₄ n)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    have hm' : x ∈ (A (max m (n + 1))).disk.carrier := hmono (le_max_left _ _) hm
    exact hanti (le_max_right _ _) ((A _).image_subset_gate ⟨x, hm', rfl⟩)
  have hn : closure (f '' S) ∈ 𝓝 (0 : F) := by
    simpa only [map_zero] using hf.closure_image_mem_nhds hS
  have ht : Tendsto z atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa only [zero_smul] using
      hinv.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ => y) atTop (𝓝 y))
  have hev : ∀ᶠ n in atTop, z n ∈ closure (f '' S) := ht hn
  obtain ⟨n, hn⟩ := hev.exists
  exact hSout n hn


open scoped Topology Pointwise
open OMA.S_mo_329975 TopologicalSpace UniformSpace Filter Set

noncomputable section


private theorem continuous_real_smul_of_complex {E : Type*} [AddCommGroup E]
    [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E]
    [ContinuousSMul ℂ E] : ContinuousSMul ℝ E where
  continuous_smul := by
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

private theorem limit_mem_nhds_zero {ι : Type*} [Preorder ι] [DecidableEq ι]
    [Nonempty ι] [IsDirectedOrder ι]
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℂ (E i)]
    {transition : ∀ i j, i ≤ j → E i →ₗ[ℂ] E j}
    [Module ℝ (InductiveLimit transition)] [IsScalarTower ℝ ℂ (InductiveLimit transition)]
    {S : Set (InductiveLimit transition)} (hbal : Balanced ℂ S) (hconv : Convex ℝ S)
    (hS : ∀ i, limitInclusion transition i ⁻¹' S ∈ 𝓝 (0 : E i)) :
    S ∈ 𝓝 (0 : InductiveLimit transition) := by
  let L := InductiveLimit transition
  have h : WithSeminorms (limitSeminorms transition) := ⟨rfl⟩
  have hzero : (0 : L) ∈ S := by
    let i : ι := Classical.choice inferInstance
    have hz := mem_of_mem_nhds (hS i)
    change limitInclusion transition i 0 ∈ S at hz
    simpa only [map_zero] using hz
  have habs : Absorbent ℝ S := by
    apply absorbent_iff_eventually_nhdsNE_zero.mpr
    intro x
    obtain ⟨i, w, rfl⟩ := Module.DirectLimit.exists_of x
    have hc : Continuous (fun a : ℝ => (a : ℂ) • w) := Complex.continuous_ofReal.smul continuous_const
    have ht := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_smul] at ht
    have hev : ∀ᶠ a : ℝ in 𝓝[≠] 0, (a : ℂ) • w ∈ limitInclusion transition i ⁻¹' S :=
      (ht.mono_left nhdsWithin_le_nhds) (hS i)
    refine hev.mono fun a ha => ?_
    change limitInclusion transition i ((a : ℂ) • w) ∈ S at ha
    change a • limitInclusion transition i w ∈ S
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), ← map_smul]
    exact ha
  let p := gaugeSeminorm hbal hconv habs
  have hp (i : ι) : Continuous (p.comp (limitInclusion transition i)) := by
    refine Seminorm.continuous' (r := 1) (Filter.mem_of_superset (hS i) fun x hx => ?_)
    rw [Seminorm.mem_closedBall_zero]
    exact gauge_le_one_of_mem hx
  let j : {p : Seminorm ℂ L // ∀ i, Continuous (p.comp (limitInclusion transition i))} := ⟨p, hp⟩
  have hc : Continuous p := h.continuous_seminorm j
  have hball := (Seminorm.continuous_iff (p := p) zero_lt_one).mp hc
  refine Filter.mem_of_superset hball ?_
  intro x hx
  exact setOfPred_gauge_lt_one_subset_self hconv hzero habs (p.mem_ball_zero.mp hx)


open scoped Topology
open OMA.S_mo_329975 TopologicalSpace Filter

noncomputable section

private def radius (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private def diskNeighborhood (K : Set ℂ) (n : ℕ) : Neighborhood K :=
  ⟨⟨Metric.thickening (radius n) K, Metric.isOpen_thickening⟩,
    Metric.self_subset_thickening (radius_pos n) K⟩

private theorem diskNeighborhood_cofinal {K : Set ℂ} (hK : IsCompact K)
    (U : Neighborhood K) : ∃ n, U ≤ diskNeighborhood K n := by
  obtain ⟨r, hr, hsub⟩ := hK.exists_thickening_subset_open U.val.isOpen U.property
  have ht : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hr).exists
  exact ⟨n, (Metric.thickening_mono hn.le K).trans hsub⟩

private theorem diskNeighborhood_succ {K : Set ℂ} (n : ℕ) :
    diskNeighborhood K n ≤ diskNeighborhood K (n + 1) := by
  refine Metric.thickening_mono ?_ K
  have hn := radius_pos n
  unfold radius at hn
  simp only [radius, pow_succ]
  linarith

private theorem thickening_buffer {K : Set ℂ} (n : ℕ) :
    Metric.cthickening (radius (n + 1)) K ⊆ (diskNeighborhood K n).val := by
  refine Metric.cthickening_subset_thickening' (radius_pos n) ?_ K
  have hn := radius_pos n
  unfold radius at hn
  simp only [radius, pow_succ]
  linarith


open scoped Topology
open OMA.S_mo_329975 TopologicalSpace Filter Set Metric

noncomputable section

private theorem analytic_norm_sub_le {f : ℂ → ℂ} {U B : Set ℂ} {x y : ℂ} {r : ℝ}
    (hU : IsOpen U) (hd : DifferentiableOn ℂ f U) (hBU : B ⊆ U)
    (hb : ∀ z ∈ B, ‖f z‖ ≤ 1) (hr : 0 < r) (hB : closedBall x (2 * r) ⊆ B)
    (hy : dist y x < r) : ‖f y - f x‖ ≤ (1 / r) * ‖y - x‖ := by
  have hsub (w : ℂ) (hw : w ∈ ball x r) : closedBall w r ⊆ B := by
    intro z hz
    apply hB
    rw [mem_closedBall] at hz ⊢
    rw [mem_ball] at hw
    have ht := dist_triangle z w x
    linarith
  have hsmall : ball x r ⊆ U := fun w hw => hBU (hsub w hw (mem_closedBall_self hr.le))
  apply (convex_ball x r).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => hd.differentiableAt (hU.mem_nhds (hsmall hw))) ?_
    (mem_ball_self hr) (mem_ball.mpr hy)
  intro w hw
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd.diffContOnCl_ball ((hsub w hw).trans hBU))
  intro z hz
  exact hb z (hsub w hw (sphere_subset_closedBall hz))

private def compactRestriction {U : Opens ℂ} {C : Set ℂ} [CompactSpace C]
    (hCU : C ⊆ (U : Set ℂ)) (f : holomorphic U) : BoundedContinuousFunction C ℂ :=
  BoundedContinuousFunction.mkOfCompact (f.val.comp (ContinuousMap.inclusion hCU))

private theorem compact_analytic_restrictions {U : Opens ℂ} {C B : Set ℂ} [CompactSpace C]
    (hBU : B ⊆ (U : Set ℂ)) (hCB : C ⊆ B)
    {r : ℝ} (hr : 0 < r) (hB : ∀ x ∈ C, closedBall x (2 * r) ⊆ B) :
    IsCompact (closure (compactRestriction (hCB.trans hBU) ''
      {f : holomorphic U | ∀ z : B, ‖f.val ⟨z, hBU z.property⟩‖ ≤ 1})) := by
  let R := compactRestriction (hCB.trans hBU)
  let A := {f : holomorphic U | ∀ z : B, ‖f.val ⟨z, hBU z.property⟩‖ ≤ 1}
  change IsCompact (closure (R '' A))
  apply BoundedContinuousFunction.arzela_ascoli (closedBall 0 1) (isCompact_closedBall _ _)
  · rintro _ x ⟨f, hf, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact hf ⟨x, hCB x.property⟩
  · apply UniformEquicontinuous.equicontinuous
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    refine ⟨min r (ε * r), lt_min hr (mul_pos hε hr), ?_⟩
    rintro x y hxy ⟨_, f, hf, rfl⟩
    have hxy' : dist (x : ℂ) y < min r (ε * r) := hxy
    obtain ⟨g, hg, hgf⟩ := f.property
    have hnorm (z : ℂ) (hz : z ∈ B) : ‖g z‖ ≤ 1 := by
      rw [show g z = f.val ⟨z, hBU hz⟩ from hgf ⟨z, hBU hz⟩]
      exact hf ⟨z, hz⟩
    have hbound := analytic_norm_sub_le U.isOpen hg.differentiableOn hBU hnorm hr
      (hB y y.property) (hxy'.trans_le (min_le_left _ _))
    change dist (f.val ⟨x, hBU (hCB x.property)⟩) (f.val ⟨y, hBU (hCB y.property)⟩) < ε
    rw [← hgf ⟨x, hBU (hCB x.property)⟩, ← hgf ⟨y, hBU (hCB y.property)⟩, dist_eq_norm]
    refine hbound.trans_lt ?_
    rw [← dist_eq_norm, one_div, inv_mul_lt_iff₀ hr]
    simpa only [mul_comm r ε] using hxy'.trans_le (min_le_right _ _)

private noncomputable def extendBounded {C : Set ℂ}
    (f : BoundedContinuousFunction C ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : z ∈ C then f ⟨z, h⟩ else 0

private theorem analyticOn_closure_restriction {U V : Opens ℂ} {C : Set ℂ}
    [CompactSpace C] (hVU : (V : Set ℂ) ⊆ U) (hVC : (V : Set ℂ) ⊆ C)
    (hCU : C ⊆ (U : Set ℂ)) {A : Set (holomorphic U)}
    {f : BoundedContinuousFunction C ℂ}
    (hf : f ∈ closure (compactRestriction hCU '' A)) :
    AnalyticOnNhd ℂ (extendBounded f) (V : Set ℂ) := by
  classical
  let S := compactRestriction hCU '' A
  let l := 𝓝[S] f
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hf
  have ht : Tendsto id l (𝓝 f) := nhdsWithin_le_nhds
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht
  have hunif :
      TendstoUniformlyOn extendBounded (extendBounded f) l (V : Set ℂ) := by
    refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
    filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with g hg z hz
    simpa only [extendBounded, dif_pos (hVC hz), id_eq] using hg ⟨z, hVC hz⟩
  have hS : ∀ᶠ g in l, g ∈ S := self_mem_nhdsWithin
  apply (hunif.tendstoLocallyUniformlyOn.differentiableOn ?_ V.isOpen).analyticOnNhd V.isOpen
  filter_upwards [hS] with g hg
  obtain ⟨u, _, rfl⟩ := hg
  obtain ⟨F, hF, hFu⟩ := u.property
  refine (hF.differentiableOn.mono hVU).congr (fun z hz => ?_)
  rw [extendBounded, dif_pos (hVC hz)]
  change u.val ⟨z, hVU hz⟩ = F z
  exact (hFu ⟨z, hVU hz⟩).symm

private theorem restrict_image_precompact {U V : Opens ℂ} {C B : Set ℂ} [CompactSpace C]
    (hBU : B ⊆ (U : Set ℂ)) (hCB : C ⊆ B) (hVC : (V : Set ℂ) ⊆ C)
    {r : ℝ} (hr : 0 < r) (hB : ∀ x ∈ C, closedBall x (2 * r) ⊆ B) :
    IsCompact (closure (restrictHolomorphic (hVC.trans (hCB.trans hBU)) ''
      {f : holomorphic U | ∀ z : B, ‖f.val ⟨z, hBU z.property⟩‖ ≤ 1})) := by
  classical
  let A := {f : holomorphic U | ∀ z : B, ‖f.val ⟨z, hBU z.property⟩‖ ≤ 1}
  let S := closure (compactRestriction (hCB.trans hBU) '' A)
  have hS : IsCompact S := compact_analytic_restrictions hBU hCB hr hB
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let incl : C(V, C) := ContinuousMap.inclusion hVC
  let toStage (f : S) : holomorphic V :=
    ⟨f.val.toContinuousMap.comp incl,
      extendBounded f.val, analyticOn_closure_restriction
        (hVC.trans (hCB.trans hBU)) hVC (hCB.trans hBU) f.property,
      by
        intro z
        simp only [extendBounded, dif_pos (hVC z.property)]
        rfl⟩
  have hto : Continuous toStage := by
    apply Continuous.subtype_mk
    exact (ContinuousMap.compCLM ℂ ℂ incl).continuous.comp
      ((ContinuousMap.linearIsometryBoundedOfCompact C ℂ ℂ).symm.continuous.comp
        continuous_subtype_val)
  apply IsCompact.of_isClosed_subset (isCompact_range hto) isClosed_closure
  apply closure_minimal ?_ (isCompact_range hto).isClosed
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨⟨compactRestriction (hCB.trans hBU) f, subset_closure ⟨f, hf, rfl⟩⟩, ?_⟩
  rfl


private theorem diskNeighborhood_two {K : Set ℂ} (n : ℕ) :
    diskNeighborhood K n ≤ diskNeighborhood K (n + 2) :=
  (diskNeighborhood_succ n).trans (diskNeighborhood_succ (n + 1))

private def stageSeminorm {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    Seminorm ℂ (HolomorphicStage (diskNeighborhood K n)) := by
  let B := Metric.cthickening (radius (n + 1)) K
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hK.cthickening
  let L := (ContinuousMap.linearIsometryBoundedOfCompact B ℂ ℂ).toLinearEquiv.toLinearMap
  let C := ContinuousMap.compCLM ℂ ℂ (ContinuousMap.inclusion (thickening_buffer (K := K) n))
  exact (normSeminorm ℂ (BoundedContinuousFunction B ℂ)).comp
    (L.comp (C.toLinearMap.comp (holomorphic (diskNeighborhood K n).val).subtype))

private theorem stageSeminorm_continuous {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    Continuous (stageSeminorm hK n) := by
  let B := Metric.cthickening (radius (n + 1)) K
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hK.cthickening
  let L := ContinuousMap.linearIsometryBoundedOfCompact B ℂ ℂ
  let C := ContinuousMap.compCLM ℂ ℂ (ContinuousMap.inclusion (thickening_buffer (K := K) n))
  change Continuous (fun f : HolomorphicStage (diskNeighborhood K n) => ‖L (C f.val)‖)
  exact (L.continuous.comp (C.continuous.comp continuous_subtype_val)).norm

private theorem stageSeminorm_ball {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    (stageSeminorm hK n).closedBall 0 1 =
      {f | ∀ z : Metric.cthickening (radius (n + 1)) K,
        ‖f.val ⟨z, thickening_buffer (K := K) n z.property⟩‖ ≤ 1} := by
  let B := Metric.cthickening (radius (n + 1)) K
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hK.cthickening
  ext f
  rw [Seminorm.mem_closedBall_zero]
  change ‖compactRestriction (thickening_buffer (K := K) n) f‖ ≤ 1 ↔ _
  exact BoundedContinuousFunction.norm_le zero_le_one

private def restrictedStageBall {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    Set (HolomorphicStage (diskNeighborhood K (n + 2))) :=
  closure (restrictStage _ _ (diskNeighborhood_two n) '' (stageSeminorm hK n).closedBall 0 1)

private theorem restrictedStageBall_compact {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    IsCompact (restrictedStageBall hK n) := by
  let C := Metric.cthickening (radius (n + 2)) K
  let B := Metric.cthickening (radius (n + 1)) K
  have hc : 0 < radius (n + 2) := radius_pos _
  have he : radius (n + 1) = 2 * radius (n + 2) := by
    simp only [radius, pow_succ _ (n + 1)]
    ring
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hK.cthickening
  have hCB : C ⊆ B := cthickening_mono (by linarith) K
  have hVC : ((diskNeighborhood K (n + 2)).val : Set ℂ) ⊆ C :=
    thickening_subset_cthickening _ _
  have hbuf : ∀ x ∈ C, closedBall x (2 * (radius (n + 2) / 2)) ⊆ B := by
    intro x hx z hz
    have hx' : x ∈ ⋃ a ∈ K, closedBall a (radius (n + 2)) := by
      simpa only [C, hK.cthickening_eq_biUnion_closedBall hc.le] using hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx'
    obtain ⟨haK, hxa⟩ := mem_iUnion.mp ha
    change z ∈ cthickening (radius (n + 1)) K
    rw [hK.cthickening_eq_biUnion_closedBall (radius_pos (n + 1)).le]
    refine mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨haK, ?_⟩⟩
    rw [mem_closedBall] at hz hxa ⊢
    linarith [dist_triangle z x a]
  rw [restrictedStageBall, stageSeminorm_ball]
  exact restrict_image_precompact (thickening_buffer n) hCB hVC (by positivity) hbuf

private theorem balanced_linear_image {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] {S : Set E} (hS : Balanced ℂ S) (f : E →ₗ[ℂ] F) :
    Balanced ℂ (f '' S) := by
  rintro c hc _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨c • x, hS.smul_mem hc hx, map_smul f c x⟩

private def realLinear {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [AddCommGroup F] [Module ℂ F] [Module ℝ F]
    [IsScalarTower ℝ ℂ F] (f : E →ₗ[ℂ] F) : E →ₗ[ℝ] F where
  toFun := f
  map_add' := f.map_add
  map_smul' a x := by
    simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]

set_option maxHeartbeats 400000 in
private theorem restrictedStageBall_balanced {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    Balanced ℂ (restrictedStageBall hK n) := by
  let U := diskNeighborhood K n
  let V := diskNeighborhood K (n + 2)
  let f : HolomorphicStage U →L[ℂ] HolomorphicStage V :=
    restrictStage U V (diskNeighborhood_two n)
  change Balanced ℂ (closure (f '' (stageSeminorm hK n).closedBall 0 1))
  let A : Set (holomorphic V.val) := f '' (stageSeminorm hK n).closedBall 0 1
  intro a ha
  change (fun x : holomorphic V.val => a • x) '' closure A ⊆ closure A
  have hA : (fun x : holomorphic V.val => a • x) '' A ⊆ A := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨a • x, ((stageSeminorm hK n).balanced_closedBall_zero 1).smul_mem ha hx, f.map_smul a x⟩
  have hc : Continuous (fun x : holomorphic V.val => a • x) := continuous_const_smul a
  exact (image_closure_subset_closure_image hc).trans (closure_mono hA)

private def CompactDisk.linearImage {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace F] (f : E →L[ℂ] F) (D : CompactDisk E) : CompactDisk F :=
  ⟨f '' D.carrier, D.compact.image f.continuous,
    balanced_linear_image D.balanced f.toLinearMap,
    D.convex.linear_image (realLinear f.toLinearMap), ⟨0, D.zero_mem, f.map_zero⟩⟩

local instance germReal (K : Set ℂ) : Module ℝ (HolomorphicGerms K) :=
  Module.restrictScalars ℝ ℂ _
local instance germTower (K : Set ℂ) : IsScalarTower ℝ ℂ (HolomorphicGerms K) :=
  IsScalarTower.restrictScalars ℝ ℂ _
private def germUnitImage {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    Set (HolomorphicGerms K) :=
  toGerm (diskNeighborhood K n) '' (stageSeminorm hK n).closedBall 0 1

private theorem germUnitImage_balanced {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    Balanced ℂ (germUnitImage hK n) := by
  exact balanced_linear_image ((stageSeminorm hK n).balanced_closedBall_zero 1)
    (toGerm (diskNeighborhood K n)).toLinearMap

private theorem germUnitImage_nhds {K : Set ℂ} (hK : IsCompact K) (U : Neighborhood K) :
    ∃ n, toGerm U ⁻¹' germUnitImage hK n ∈ 𝓝 (0 : HolomorphicStage U) := by
  obtain ⟨n, hUn⟩ := diskNeighborhood_cofinal hK U
  let q := stageSeminorm hK n
  have hA : q.closedBall 0 1 ∈ 𝓝 (0 : HolomorphicStage (diskNeighborhood K n)) :=
    Filter.mem_of_superset ((Seminorm.continuous_iff zero_lt_one).mp
      (stageSeminorm_continuous hK n)) (q.ball_subset_closedBall _ _)
  let f := restrictStage U (diskNeighborhood K n) hUn
  refine ⟨n, Filter.mem_of_superset (f.continuous.tendsto' 0 0 f.map_zero hA) ?_⟩
  intro x hx
  exact ⟨f x, hx, toGerm_restrict hUn x⟩

private theorem germUnitImage_subset {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    germUnitImage hK n ⊆ toGerm (diskNeighborhood K (n + 2)) '' restrictedStageBall hK n := by
  rintro _ ⟨f, hf, rfl⟩
  let h := diskNeighborhood_two (K := K) n
  refine ⟨restrictStage _ _ h f, subset_closure ⟨f, hf, rfl⟩, toGerm_restrict h f⟩


private theorem bilinear_seminorm_bound {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (b : E →ₗ[ℂ] E →ₗ[ℂ] F)
    (p : Seminorm ℂ F) (q : Seminorm ℂ E)
    (h : ∀ x y, q x < 1 → q y < 1 → p (b x y) ≤ 1) (x y : E) :
    p (b x y) ≤ q x * q y := by
  have ht : Tendsto (fun ε : ℝ => (q x + ε) * (q y + ε)) (𝓝[>] 0) (𝓝 (q x * q y)) := by
    have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero] using
      (tendsto_const_nhds.add he : Tendsto (fun ε => q x + ε) _ _).mul
        (tendsto_const_nhds.add he : Tendsto (fun ε => q y + ε) _ _)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
  have hx : 0 < q x + ε := add_pos_of_nonneg_of_pos (apply_nonneg q x) hε
  have hy : 0 < q y + ε := add_pos_of_nonneg_of_pos (apply_nonneg q y) hε
  let a : ℂ := ((q x + ε : ℝ) : ℂ)
  let c : ℂ := ((q y + ε : ℝ) : ℂ)
  have ha : ‖a‖ = q x + ε := by dsimp only [a]; rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  have hc : ‖c‖ = q y + ε := by dsimp only [c]; rw [Complex.norm_real, Real.norm_of_nonneg hy.le]
  have ha0 : a ≠ 0 := by rw [← norm_pos_iff, ha]; exact hx
  have hc0 : c ≠ 0 := by rw [← norm_pos_iff, hc]; exact hy
  have hax : q (a⁻¹ • x) < 1 := by
    rw [map_smul_eq_mul, norm_inv, ha, inv_mul_lt_iff₀ hx, mul_one]
    exact lt_add_of_pos_right _ hε
  have hcy : q (c⁻¹ • y) < 1 := by
    rw [map_smul_eq_mul, norm_inv, hc, inv_mul_lt_iff₀ hy, mul_one]
    exact lt_add_of_pos_right _ hε
  calc
    p (b x y) = p (b (a • a⁻¹ • x) (c • c⁻¹ • y)) := by
      rw [smul_inv_smul₀ ha0, smul_inv_smul₀ hc0]
    _ = (q x + ε) * ((q y + ε) * p (b (a⁻¹ • x) (c⁻¹ • y))) := by
      rw [(b (a • a⁻¹ • x)).map_smul c (c⁻¹ • y), b.map_smul a (a⁻¹ • x),
        LinearMap.smul_apply, smul_comm c a, map_smul_eq_mul, map_smul_eq_mul, ha, hc]
    _ ≤ (q x + ε) * (q y + ε) := by
      have hbound := h _ _ hax hcy
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbound hy.le) hx.le

private theorem continuous_bilinear_seminorm_of_bound {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module ℂ F] (b : E →ₗ[ℂ] E →ₗ[ℂ] F)
    (p : Seminorm ℂ F) (q : Seminorm ℂ E) (hq : Continuous q)
    (h : ∀ x y, p (b x y) ≤ q x * q y) :
    Continuous (fun xy : E × E => p (b xy.1 xy.2)) := by
  refine continuous_iff_continuousAt.mpr fun ⟨a, c⟩ => ?_
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := q c + q a + 1
  have hA : 0 < A := by
    dsimp [A]
    positivity
  let δ := min 1 (ε / A)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hA)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : δ * A ≤ ε := (le_div_iff₀ hA).mp (min_le_right _ _)
  have hx : ∀ᶠ xy : E × E in 𝓝 (a, c), q (xy.1 - a) < δ := by
    have ht := (hq.comp ((continuous_fst (X := E) (Y := E)).sub (continuous_const (y := a)))).tendsto (a, c)
    simp only [Function.comp_apply, Pi.sub_apply, sub_self, map_zero] at ht
    exact ht (gt_mem_nhds hδ)
  have hy : ∀ᶠ xy : E × E in 𝓝 (a, c), q (xy.2 - c) < δ := by
    have ht := (hq.comp ((continuous_snd (X := E) (Y := E)).sub (continuous_const (y := c)))).tendsto (a, c)
    simp only [Function.comp_apply, Pi.sub_apply, sub_self, map_zero] at ht
    exact ht (gt_mem_nhds hδ)
  filter_upwards [hx, hy] with xy hxa hyc
  have hqy : q xy.2 ≤ q (xy.2 - c) + q c := by
    simpa only [sub_add_cancel] using map_add_le_add q (xy.2 - c) c
  have he : b xy.1 xy.2 - b a c = b (xy.1 - a) xy.2 + b a (xy.2 - c) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  change dist (p (b xy.1 xy.2)) (p (b a c)) < ε
  rw [Real.dist_eq]
  calc
    |p (b xy.1 xy.2) - p (b a c)| ≤ p (b xy.1 xy.2 - b a c) :=
      abs_sub_map_le_sub p _ _
    _ ≤ p (b (xy.1 - a) xy.2) + p (b a (xy.2 - c)) := by
      rw [he]
      exact map_add_le_add p _ _
    _ ≤ q (xy.1 - a) * q xy.2 + q a * q (xy.2 - c) :=
      add_le_add (h _ _) (h _ _)
    _ ≤ q (xy.1 - a) * (q c + 1) + q a * δ := by
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (apply_nonneg q _))
        (mul_le_mul_of_nonneg_left hyc.le (apply_nonneg q _))
    _ < δ * (q c + 1) + q a * δ := by
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hxa
        (add_pos_of_nonneg_of_pos (apply_nonneg q c) zero_lt_one)) le_rfl
    _ = δ * A := by dsimp [A]; ring
    _ ≤ ε := hδε

private theorem continuous_bilinear_seminorm {E F : Type*} {ι : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module ℂ F] (b : E →ₗ[ℂ] E →ₗ[ℂ] F)
    (p : Seminorm ℂ F) {q : SeminormFamily ℂ E ι} (hq : WithSeminorms q)
    (h : ∃ V ∈ 𝓝 (0 : E), ∀ x ∈ V, ∀ y ∈ V, p (b x y) ≤ 1) :
    Continuous (fun xy : E × E => p (b xy.1 xy.2)) := by
  obtain ⟨V, hV, hbound⟩ := h
  obtain ⟨⟨s, r⟩, hr, hsub⟩ := hq.hasBasis_zero_ball.mem_iff.mp hV
  let q' : Seminorm ℂ E := Seminorm.of (fun x => r⁻¹ * (s.sup q) x)
    (fun x y => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (map_add_le_add (s.sup q) x y) (inv_nonneg.mpr hr.le))
    (fun c x => by rw [map_smul_eq_mul, mul_left_comm])
  have hq' : Continuous q' := by
    change Continuous (fun x => r⁻¹ * (s.sup q) x)
    exact continuous_const.mul (Seminorm.continuous_finsetSup fun i _ => hq.continuous_seminorm i)
  apply continuous_bilinear_seminorm_of_bound b p q' hq'
  apply bilinear_seminorm_bound b p q'
  intro x y hx hy
  have hn (z : E) (hz : q' z < 1) : z ∈ V := by
    apply hsub
    apply (s.sup q).mem_ball_zero.mpr
    exact ((inv_mul_lt_iff₀ hr).mp hz).trans_eq (mul_one r)
  exact hbound x (hn x hx) y (hn y hy)
private theorem balanced_real_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module ℂ E] [IsScalarTower ℝ ℂ E] {S : Set E} (hS : Balanced ℂ S) :
    Balanced ℂ (convexHull ℝ S) := by
  intro a ha
  let A : E →ₗ[ℝ] E := (LinearMap.lsmul ℂ E a).restrictScalars ℝ
  change A '' convexHull ℝ S ⊆ convexHull ℝ S
  rw [A.image_convexHull]
  exact convexHull_mono (hS a ha)


private def pureSet {E : Type*} [AddCommGroup E] [Module ℂ E] (A : Set E) :
    Set (ProjectiveTensor E) :=
  (fun xy : E × E => xy.1 ⊗ₜ[ℂ] xy.2) '' (A ×ˢ A)

private theorem pureSet_balanced {E : Type*} [AddCommGroup E] [Module ℂ E]
    {A : Set E} (hA : Balanced ℂ A) : Balanced ℂ (pureSet A) := by
  rintro c hc _ ⟨_, ⟨⟨x, y⟩, hxy, rfl⟩, rfl⟩
  exact ⟨(c • x, y), ⟨hA.smul_mem hc hxy.1, hxy.2⟩, (TensorProduct.smul_tmul' c x y).symm⟩

local instance (priority := 2000) projectiveRealSMul (E : Type*) [AddCommGroup E] [Module ℂ E] :
    SMul ℝ (ProjectiveTensor E) := ⟨fun r x => (r : ℂ) • x⟩
local instance (priority := 2000) projectiveReal (E : Type*) [AddCommGroup E] [Module ℂ E] :
    Module ℝ (ProjectiveTensor E) := Module.restrictScalars ℝ ℂ _
local instance (priority := 2000) projectiveTower (E : Type*) [AddCommGroup E] [Module ℂ E] :
    IsScalarTower ℝ ℂ (ProjectiveTensor E) := IsScalarTower.restrictScalars ℝ ℂ _

private theorem pure_convexHull_nhds {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (q : Seminorm ℂ E) (hq : Continuous q) :
    convexHull ℝ (pureSet (q.closedBall 0 1)) ∈ 𝓝 (0 : ProjectiveTensor E) := by
  let A := q.closedBall 0 1
  let S := convexHull ℝ (pureSet A)
  have hA : Balanced ℂ A := q.balanced_closedBall_zero 1
  have hb : Balanced ℂ S := balanced_real_convexHull (pureSet_balanced hA)
  have hc : Convex ℝ S := convex_convexHull ℝ _
  have h0A : (0 : E) ∈ A := q.mem_closedBall_zero.mpr (by simp)
  have h0 : (0 : ProjectiveTensor E) ∈ S := subset_convexHull ℝ _
    ⟨(0, 0), ⟨h0A, h0A⟩, TensorProduct.zero_tmul _ _⟩
  have hw : ∀ t : ProjectiveTensor E, ∃ r : ℝ, 0 < r ∧ r⁻¹ • t ∈ S := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨1, zero_lt_one, by simpa⟩
    | tmul x y =>
        let a := q x + 1
        let c := q y + 1
        have ha : 0 < a := by dsimp [a]; positivity
        have hc' : 0 < c := by dsimp [c]; positivity
        have hm (v : E) : (q v + 1)⁻¹ • v ∈ A := by
          have hpos : 0 < q v + 1 := by positivity
          apply q.mem_closedBall_zero.mpr
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul_eq_mul]
          change ‖(((q v + 1)⁻¹ : ℝ) : ℂ)‖ * q v ≤ 1
          rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
            inv_mul_le_one₀ hpos]
          exact le_add_of_nonneg_right zero_le_one
        refine ⟨a * c, mul_pos ha hc', subset_convexHull ℝ _ ?_⟩
        refine ⟨(a⁻¹ • x, c⁻¹ • y), ⟨hm x, hm y⟩, ?_⟩
        simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, smul_smul, mul_inv_rev]
        change (((c⁻¹ : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ)) • x ⊗ₜ[ℂ] y =
          (↑(c⁻¹ * a⁻¹) : ℂ) • x ⊗ₜ[ℂ] y
        rw [← Complex.ofReal_mul]
    | add t u ht hu =>
        obtain ⟨r, hr, hrt⟩ := ht
        obtain ⟨s, hs, hsu⟩ := hu
        have hrs : 0 < r + s := add_pos hr hs
        have hh := hc hrt hsu (div_nonneg hr.le hrs.le) (div_nonneg hs.le hrs.le)
          (by rw [← add_div, div_self hrs.ne'])
        refine ⟨r + s, hrs, ?_⟩
        change ((↑((r + s)⁻¹) : ℂ) • (t + u)) ∈ S
        change (↑(r / (r + s)) : ℂ) • ((↑r⁻¹ : ℂ) • t) +
          (↑(s / (r + s)) : ℂ) • ((↑s⁻¹ : ℂ) • u) ∈ S at hh
        simp only [smul_add, smul_smul, ← Complex.ofReal_mul]
        have hr' : r / (r + s) * r⁻¹ = (r + s)⁻¹ := by field_simp
        have hs' : s / (r + s) * s⁻¹ = (r + s)⁻¹ := by field_simp
        simpa only [smul_smul, ← Complex.ofReal_mul, hr', hs'] using hh
  have hab : Absorbent ℝ S := by
    apply absorbent_iff_eventually_nhdsNE_zero.mpr
    intro t
    obtain ⟨r, hr, ht⟩ := hw t
    have hev : ∀ᶠ a : ℝ in 𝓝[≠] 0, ‖a‖ < r⁻¹ :=
      nhdsWithin_le_nhds (by simpa only [Metric.ball, dist_zero_right] using
        (Metric.ball_mem_nhds (0 : ℝ) (inv_pos.mpr hr)))
    filter_upwards [hev] with a ha
    have hh : ‖((a * r : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg hr.le]
      exact ((lt_div_iff₀ hr).mp (show ‖a‖ < 1 / r by simpa only [one_div] using ha)).le
    have hm := hb.smul_mem hh ht
    change (↑(a * r) : ℂ) • ((↑r⁻¹ : ℂ) • t) ∈ S at hm
    change (a : ℂ) • t ∈ S
    simpa only [smul_smul, ← Complex.ofReal_mul, mul_assoc,
      mul_inv_cancel₀ hr.ne', mul_one] using hm
  let p := gaugeSeminorm hb hc hab
  have hpair : Continuous (fun xy : E × E => p (xy.1 ⊗ₜ[ℂ] xy.2)) := by
    change Continuous (fun xy : E × E => p (TensorProduct.mk ℂ E E xy.1 xy.2))
    apply continuous_bilinear_seminorm_of_bound (TensorProduct.mk ℂ E E) p q hq
    apply bilinear_seminorm_bound
    intro x y hx hy
    apply gauge_le_one_of_mem
    apply subset_convexHull ℝ _
    exact ⟨(x, y), ⟨q.mem_closedBall_zero.mpr hx.le,
      q.mem_closedBall_zero.mpr hy.le⟩, rfl⟩
  have hws : WithSeminorms (projectiveSeminorms E) := ⟨rfl⟩
  have hp : Continuous p := hws.continuous_seminorm ⟨p, hpair⟩
  refine Filter.mem_of_superset ((Seminorm.continuous_iff zero_lt_one).mp hp) ?_
  intro t ht
  exact setOfPred_gauge_lt_one_subset_self hc h0 hab (p.mem_ball_zero.mp ht)

private theorem continuousAt_of_seminorm_zero {X F : Type*} {ι : Type*}
    [TopologicalSpace X] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F]
    {p : SeminormFamily ℂ F ι} (hp : WithSeminorms p) {g : X → F} {x : X} (hx : g x = 0)
    (hg : ∀ i, ContinuousAt (fun y => p i (g y)) x) : ContinuousAt g x := by
  change Tendsto g (𝓝 x) (𝓝 (g x))
  rw [hx, p.withSeminorms_iff_nhds_eq_iInf.mp hp]
  apply tendsto_iInf.mpr
  intro i
  apply tendsto_comap_iff.mpr
  have ht := hg i
  change Tendsto (fun y => p i (g y)) (𝓝 x) (𝓝 (p i (g x))) at ht
  rwa [hx, map_zero] at ht

private theorem continuous_bilinear_of_seminorm {E F : Type*} {ι : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    (b : E →ₗ[ℂ] E →ₗ[ℂ] F) {p : SeminormFamily ℂ F ι} (hp : WithSeminorms p)
    (h : ∀ i, Continuous (fun xy : E × E => p i (b xy.1 xy.2))) :
    Continuous (fun xy : E × E => b xy.1 xy.2) := by
  let B : E →+ E →+ F :=
    { toFun := fun x => (b x).toAddMonoidHom
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp }
  refine continuous_of_continuousAt_zero₂ B ?_ (fun x => ?_) (fun y => ?_)
  · change ContinuousAt (fun xy : E × E => b xy.1 xy.2) (0, 0)
    exact continuousAt_of_seminorm_zero hp (by simp) fun i => (h i).continuousAt
  · change ContinuousAt (fun y : E => b x y) 0
    exact continuousAt_of_seminorm_zero hp (map_zero (b x)) fun i =>
      ((h i).comp (continuous_const.prodMk continuous_id)).continuousAt
  · change ContinuousAt (fun x : E => b x y) 0
    exact continuousAt_of_seminorm_zero hp (by simp) fun i =>
      ((h i).comp (continuous_id.prodMk continuous_const)).continuousAt

private theorem continuous_completed_pair (E : Type*) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] :
    Continuous (fun xy : E × E =>
      ((xy.1 ⊗ₜ[ℂ] xy.2 : ProjectiveTensor E) : CompletedTensor E)) := by
  apply (Completion.continuous_coe (ProjectiveTensor E)).comp
  exact continuous_bilinear_of_seminorm (TensorProduct.mk ℂ E E)
    (show WithSeminorms (projectiveSeminorms E) from ⟨rfl⟩) (fun j => j.property)


private theorem bounded_bilinear_on_set_neighborhood
    {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℂ F]
    (b : E →ₗ[ℂ] E →ₗ[ℂ] F) (p : Seminorm ℂ F) (D : ℕ → Set E)
    (hbal : ∀ n, Balanced ℂ (D n))
    (hfinal : ∀ S : Set E, Balanced ℂ S → Convex ℝ S →
      (∀ n, ∃ r : ℝ, 0 < r ∧ r • (D n) ⊆ S) → S ∈ 𝓝 (0 : E))
    (hbound : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ (D i), ∀ y ∈ (D j), p (b x y) ≤ C) :
    ∃ V ∈ 𝓝 (0 : E), ∀ x ∈ V, ∀ y ∈ V, p (b x y) ≤ 1 := by
  classical
  choose C hC hCp using hbound
  let a (j : ℕ) : ℝ := 1 + ∑ i ∈ Finset.range (j + 1), (C i j + C j i)
  let r (j : ℕ) := (a j)⁻¹
  have ha (j : ℕ) : 1 ≤ a j := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => add_nonneg (hC i j) (hC j i))
  have ha' (j : ℕ) : 0 < a j := zero_lt_one.trans_le (ha j)
  have hr (j : ℕ) : 0 < r j := inv_pos.mpr (ha' j)
  have hr' (j : ℕ) : r j ≤ 1 := (inv_le_one₀ (ha' j)).mpr (ha j)
  have hterm {i j : ℕ} (hij : i ≤ j) : C i j + C j i ≤ a j := by
    have hi : i ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hij)
    have ht := Finset.single_le_sum (f := fun k => C k j + C j k)
      (fun k _ => add_nonneg (hC k j) (hC j k)) hi
    exact ht.trans (le_add_of_nonneg_left zero_le_one)
  have hweight (i j : ℕ) : r i * (r j * C i j) ≤ 1 := by
    rcases le_total i j with hij | hji
    · have hj : r j * C i j ≤ 1 := (inv_mul_le_one₀ (ha' j)).mpr
        ((le_add_of_nonneg_right (hC j i)).trans (hterm hij))
      exact (mul_le_of_le_one_left (mul_nonneg (hr j).le (hC i j)) (hr' i)).trans hj
    · have hi : r i * C i j ≤ 1 := (inv_mul_le_one₀ (ha' i)).mpr
        ((le_add_of_nonneg_left (hC j i)).trans (hterm hji))
      rw [mul_left_comm]
      exact (mul_le_of_le_one_left (mul_nonneg (hr i).le (hC i j)) (hr' j)).trans hi
  let S := ⋃ n, r n • (D n)
  let V := convexHull ℝ S
  have hV : V ∈ 𝓝 (0 : E) := by
    apply hfinal V (balanced_real_convexHull (balanced_iUnion fun n => (hbal n).smul (r n)))
      (convex_convexHull ℝ S)
    intro n
    exact ⟨r n, hr n, (Set.subset_iUnion (fun k => r k • (D k)) n).trans
      (subset_convexHull ℝ S)⟩
  have hS : ∀ x ∈ S, ∀ y ∈ S, p (b x y) ≤ 1 := by
    intro x hx y hy
    obtain ⟨i, x', hx', rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, y', hy', rfl⟩ := Set.mem_iUnion.mp hy
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, LinearMap.smul_apply,
      map_smul_eq_mul]
    change ‖(r j : ℂ)‖ * (‖(r i : ℂ)‖ * p (b x' y')) ≤ 1
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hr i).le,
      Real.norm_of_nonneg (hr j).le, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hCp i j x' hx' y' hy') (hr j).le) (hr i).le).trans (hweight i j)
  have hleft {y : E} (hy : y ∈ S) :
      V ⊆ ((b.flip y).restrictScalars ℝ) ⁻¹' p.closedBall 0 1 := by
    apply convexHull_min ?_ ((p.convex_closedBall 0 1).linear_preimage _)
    intro x hx
    exact p.mem_closedBall_zero.mpr (hS x hx y hy)
  refine ⟨V, hV, fun x hx y hy => ?_⟩
  have hright : V ⊆ ((b x).restrictScalars ℝ) ⁻¹' p.closedBall 0 1 := by
    apply convexHull_min ?_ ((p.convex_closedBall 0 1).linear_preimage _)
    intro y' hy'
    exact hleft hy' hx
  exact p.mem_closedBall_zero.mp (hright hy)


private theorem scaleSet_final {ι : Type*} [Preorder ι] [DecidableEq ι]
    [Nonempty ι] [IsDirectedOrder ι]
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℂ (E i)]
    {transition : ∀ i j, i ≤ j → E i →ₗ[ℂ] E j}
    [Module ℝ (InductiveLimit transition)] [IsScalarTower ℝ ℂ (InductiveLimit transition)]
    (D : ℕ → Set (InductiveLimit transition))
    (hD : ∀ i, ∃ n, limitInclusion transition i ⁻¹' (D n) ∈ 𝓝 (0 : E i))
    (S : Set (InductiveLimit transition)) (hbal : Balanced ℂ S) (hconv : Convex ℝ S)
    (hscale : ∀ n, ∃ r : ℝ, 0 < r ∧ r • (D n) ⊆ S) :
    S ∈ 𝓝 (0 : InductiveLimit transition) := by
  apply limit_mem_nhds_zero hbal hconv
  intro i
  obtain ⟨n, hn⟩ := hD i
  obtain ⟨r, hr, hrs⟩ := hscale n
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hc := (continuous_const_smul (r : ℂ)⁻¹).tendsto (0 : E i)
  simp only [smul_zero] at hc
  refine Filter.mem_of_superset (hc hn) ?_
  intro x hx
  change limitInclusion transition i ((r : ℂ)⁻¹ • x) ∈ (D n) at hx
  apply hrs
  refine ⟨_, hx, ?_⟩
  change r • (limitInclusion transition i ((r : ℂ)⁻¹ • x)) =
    limitInclusion transition i x
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  change (r : ℂ) • (r : ℂ)⁻¹ • limitInclusion transition i x = _
  exact smul_inv_smul₀ hrc _

set_option maxHeartbeats 1000000 in
private theorem continuous_germPair {K : Set ℂ} (hK : IsCompact K) :
    Continuous (fun xy : HolomorphicGerms K × HolomorphicGerms K => germPair K xy.1 xy.2) := by
  let G := HolomorphicGerms K
  let ws : WithSeminorms (limitSeminorms (E := fun U : Neighborhood K => HolomorphicStage U)
    (@germTransition K)) := ⟨rfl⟩
  let wt : WithSeminorms (limitSeminorms
    (E := fun U : Neighborhood K => CompletedTensor (HolomorphicStage U))
    (@tensorTransition K)) := ⟨rfl⟩
  apply continuous_bilinear_of_seminorm (germPair K) wt
  intro p
  apply continuous_bilinear_seminorm (germPair K) p.val ws
  let D := germUnitImage hK
  let scale : ∀ (S : Set (HolomorphicGerms K)), Balanced ℂ S → Convex ℝ S →
      (∀ n, ∃ r : ℝ, 0 < r ∧ r • D n ⊆ S) → S ∈ 𝓝 (0 : HolomorphicGerms K) := by
    refine scaleSet_final (E := fun U : Neighborhood K => HolomorphicStage U)
      (transition := @germTransition K) D ?_
    intro U
    change ∃ n, toGerm U ⁻¹' germUnitImage hK n ∈ 𝓝 (0 : HolomorphicStage U)
    exact germUnitImage_nhds hK U
  apply bounded_bilinear_on_set_neighborhood (germPair K) p.val D (germUnitImage_balanced hK) scale
  · intro i j
    let U := diskNeighborhood K (i + 2)
    let V := diskNeighborhood K (j + 2)
    let W := common U V
    let f := restrictStage U W (le_common_left U V)
    let g := restrictStage V W (le_common_right U V)
    let inc := continuousLimitInclusion (@tensorTransition K) W
    let F : HolomorphicStage U × HolomorphicStage V → ℝ :=
      fun xy => p.val (inc ((f xy.1 ⊗ₜ[ℂ] g xy.2 : ProjectiveTensor (HolomorphicStage W)) :
        CompletedTensor (HolomorphicStage W)))
    have hpair : Continuous (fun xy : HolomorphicStage U × HolomorphicStage V =>
        (f xy.1, g xy.2)) :=
      (f.continuous.comp continuous_fst).prodMk (g.continuous.comp continuous_snd)
    have hF : Continuous F := ((wt.continuous_seminorm p).comp inc.continuous).comp
      ((continuous_completed_pair (HolomorphicStage W)).comp hpair)
    have hR := ((restrictedStageBall_compact hK i).prod
      (restrictedStageBall_compact hK j)).image hF
    obtain ⟨C, hC⟩ := hR.bddAbove
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := germUnitImage_subset hK i ha
    obtain ⟨y, hy, rfl⟩ := germUnitImage_subset hK j hb
    rw [germPair_toGerm]
    change F (x, y) ≤ max C 0
    exact (hC (show F (x, y) ∈ F '' _ from ⟨(x, y), ⟨hx, hy⟩, rfl⟩)).trans (le_max_left _ _)

local instance (priority := 2000) completedReal (E : Type*) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] : Module ℝ (CompletedTensor E) := Module.restrictScalars ℝ ℂ _
local instance (priority := 2000) completedTower (E : Type*) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] : IsScalarTower ℝ ℂ (CompletedTensor E) :=
  IsScalarTower.restrictScalars ℝ ℂ _

local instance (K : Set ℂ) : Module ℝ (TensorInductiveLimit K) := Module.restrictScalars ℝ ℂ _
local instance (K : Set ℂ) : IsScalarTower ℝ ℂ (TensorInductiveLimit K) :=
  IsScalarTower.restrictScalars ℝ ℂ _

private theorem completed_complex_smul (E : Type*) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] : ContinuousSMul ℂ (CompletedTensor E) :=
  (completion_withSeminorms (show WithSeminorms (projectiveSeminorms E) from ⟨rfl⟩)).continuousSMul

local instance (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :
    ContinuousSMul ℂ (CompletedTensor E) :=
  completed_complex_smul E

local instance (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :
    ContinuousSMul ℝ (CompletedTensor E) := continuous_real_smul_of_complex

set_option maxHeartbeats 1200000 in
private def tensorStageDisk {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    CompactDisk (CompletedTensor (HolomorphicStage (diskNeighborhood K (n + 2)))) := by
  let E := HolomorphicStage (diskNeighborhood K (n + 2))
  let R := restrictedStageBall hK n
  let f := completionInclusion (ProjectiveTensor E)
  let P := f '' pureSet R
  have hP : IsCompact P := by
    rw [show P = (fun xy : E × E =>
      ((xy.1 ⊗ₜ[ℂ] xy.2 : ProjectiveTensor E) : CompletedTensor E)) '' (R ×ˢ R) by
        exact Set.image_image _ _ _]
    exact ((restrictedStageBall_compact hK n).prod (restrictedStageBall_compact hK n)).image
      (continuous_completed_pair E)
  let S := closure (convexHull ℝ P)
  let ws : WithSeminorms (fun q : {q : Seminorm ℂ (CompletedTensor E) // Continuous q} => q.val) :=
    completion_withSeminorms (show WithSeminorms (projectiveSeminorms E) from ⟨rfl⟩)
  letI : LocallyConvexSpace ℝ (CompletedTensor E) := by
    apply (locallyConvexSpace_iff_exists_convex_subset_zero ℝ (CompletedTensor E)).mpr
    intro U hU
    obtain ⟨⟨s, r⟩, hr, hrs⟩ := ws.hasBasis_zero_ball.mem_iff.mp hU
    let p := s.sup (fun q : {q : Seminorm ℂ (CompletedTensor E) // Continuous q} => q.val)
    exact ⟨p.ball 0 r, ws.hasBasis_zero_ball.mem_iff.mpr ⟨(s, r), hr, Subset.rfl⟩,
      p.convex_ball 0 r, hrs⟩
  have hS : IsCompact S := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(totallyBounded_convexHull.mpr hP.totallyBounded).closure, isClosed_closure.isComplete⟩
  have hbal : Balanced ℂ S :=
    (balanced_real_convexHull (balanced_linear_image
      (pureSet_balanced (restrictedStageBall_balanced hK n)) f.toLinearMap)).closure
  have hconv : Convex ℝ S := (convex_convexHull ℝ P).closure
  refine ⟨S, hS, hbal, hconv, subset_closure (subset_convexHull ℝ P ?_)⟩
  have hz : (0 : E) ∈ R := by
    apply subset_closure
    exact ⟨0, (stageSeminorm hK n).mem_closedBall_zero.mpr (by simp), map_zero _⟩
  exact ⟨0, ⟨(0, 0), ⟨hz, hz⟩, TensorProduct.zero_tmul _ _⟩, map_zero f⟩

set_option maxHeartbeats 1200000 in
private theorem tensorStageDisk_nhds {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    (restrictTensor (K := K) (U := diskNeighborhood K n) (V := diskNeighborhood K (n + 2))
      (diskNeighborhood_two n)) ⁻¹' (tensorStageDisk hK n).carrier ∈
      𝓝 (0 : CompletedTensor (HolomorphicStage (diskNeighborhood K n))) := by
  let U := diskNeighborhood K n
  let V := diskNeighborhood K (n + 2)
  let S := convexHull ℝ (pureSet ((stageSeminorm hK n).closedBall 0 1))
  let f := restrictTensor (K := K) (U := U) (V := V) (diskNeighborhood_two n)
  let g := completionInclusion (ProjectiveTensor (HolomorphicStage U))
  have hS : S ∈ 𝓝 (0 : ProjectiveTensor (HolomorphicStage U)) :=
    pure_convexHull_nhds (stageSeminorm hK n) (stageSeminorm_continuous hK n)
  have hg : IsDenseInducing g := Completion.isDenseInducing_coe
  have hSC := hg.closure_image_mem_nhds hS
  rw [map_zero g] at hSC
  refine Filter.mem_of_superset hSC (closure_minimal ?_ ?_)
  · let L := realLinear (f.comp g).toLinearMap
    have he : L '' S ⊆ (tensorStageDisk hK n).carrier := by
      unfold S
      rw [L.image_convexHull]
      apply convexHull_min _ (tensorStageDisk hK n).convex
      rintro _ ⟨_, ⟨⟨x, y⟩, hxy, rfl⟩, rfl⟩
      change f (g (x ⊗ₜ[ℂ] y)) ∈ _
      rw [completionInclusion_apply, restrictTensor_tmul]
      apply subset_closure
      apply subset_convexHull
      exact ⟨_, ⟨(_, _), ⟨subset_closure ⟨x, hxy.1, rfl⟩,
        subset_closure ⟨y, hxy.2, rfl⟩⟩, rfl⟩, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact he ⟨z, hz, rfl⟩
  · exact isClosed_closure.preimage f.continuous

set_option maxHeartbeats 800000 in
private def tensorDisk {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    CompactDisk (TensorInductiveLimit K) :=
  (tensorStageDisk hK n).linearImage
    (continuousLimitInclusion (E := fun U : Neighborhood K => CompletedTensor (HolomorphicStage U))
      (@tensorTransition K) (diskNeighborhood K (n + 2)))

private theorem tensorDisk_nhds {K : Set ℂ} (hK : IsCompact K) (U : Neighborhood K) :
    ∃ n, limitInclusion (@tensorTransition K) U ⁻¹' (tensorDisk hK n).carrier ∈
      𝓝 (0 : CompletedTensor (HolomorphicStage U)) := by
  obtain ⟨n, hUn⟩ := diskNeighborhood_cofinal hK U
  let f := restrictTensor (K := K) (U := U) (V := diskNeighborhood K n) hUn
  refine ⟨n, Filter.mem_of_superset (f.continuous.tendsto' 0 0 (map_zero _) (tensorStageDisk_nhds hK n)) ?_⟩
  intro x hx
  refine ⟨_, hx, ?_⟩
  change limitInclusion (@tensorTransition K) (diskNeighborhood K (n + 2))
    (restrictTensor (diskNeighborhood_two n) (f x)) = _
  rw [inclusion_restrictTensor]
  exact inclusion_restrictTensor (K := K) (W := U) (T := diskNeighborhood K n) hUn x


local instance {ι : Type*} [Preorder ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    [∀ i, TopologicalSpace (E i)]
    (transition : ∀ i j, i ≤ j → E i →ₗ[ℂ] E j) : UniformSpace (InductiveLimit transition) :=
  (limitSeminorms transition).addGroupFilterBasis.uniformSpace

local instance {ι : Type*} [Preorder ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    [∀ i, TopologicalSpace (E i)]
    (transition : ∀ i j, i ≤ j → E i →ₗ[ℂ] E j) : IsUniformAddGroup (InductiveLimit transition) :=
  (limitSeminorms transition).addGroupFilterBasis.isUniformAddGroup

private theorem complete_of_limit_disks {ι : Type*} [Preorder ι] [DecidableEq ι]
    [Nonempty ι] [IsDirectedOrder ι]
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℂ (E i)]
    {transition : ∀ i j, i ≤ j → E i →ₗ[ℂ] E j}
    [Module ℝ (InductiveLimit transition)] [IsScalarTower ℝ ℂ (InductiveLimit transition)]
    (D : ℕ → CompactDisk (InductiveLimit transition))
    (hD : ∀ i, ∃ n, limitInclusion transition i ⁻¹' (D n).carrier ∈ 𝓝 (0 : E i)) :
    CompleteSpace (InductiveLimit transition) := by
  let L := InductiveLimit transition
  have h : WithSeminorms (limitSeminorms transition) := ⟨rfl⟩
  letI : ContinuousSMul ℂ L := h.continuousSMul
  letI : ContinuousSMul ℝ L := continuous_real_smul_of_complex
  let constSMul : ContinuousConstSMul ℂ L :=
    @ContinuousSMul.continuousConstSMul ℂ L _ _ _ h.continuousSMul
  letI : UniformContinuousConstSMul ℂ L :=
    @uniformContinuousConstSMul_of_continuousConstSMul ℂ L _ _ _ _ constSMul
  let realModule : Module ℝ (Completion L) := Module.restrictScalars ℝ ℂ (Completion L)
  letI : Module ℝ (Completion L) := realModule
  letI : SMul ℝ (Completion L) := realModule.toSMul
  letI : IsScalarTower ℝ ℂ (Completion L) := IsScalarTower.restrictScalars ℝ ℂ (Completion L)
  letI : ContinuousSMul ℂ (Completion L) := (completion_withSeminorms h).continuousSMul
  letI : ContinuousSMul ℝ (Completion L) := continuous_real_smul_of_complex
  let c := completionInclusion L
  let f : L →L[ℝ] Completion L := ⟨realLinear c.toLinearMap, c.continuous⟩
  have hf : IsDenseInducing f := Completion.isDenseInducing_coe
  have hs : Function.Surjective f := by
    apply surjective_of_compact_disks f hf D
    exact scaleSet_final (fun n => (D n).carrier) hD
  exact ((Completion.isUniformInducing_coe L).completeSpace_congr hs).mpr inferInstance

private def stageExtension {U : Opens ℂ} (f : holomorphic U) (z : ℂ) : ℂ :=
  by classical exact if hz : z ∈ (U : Set ℂ) then f.val ⟨z, hz⟩ else 0

private theorem stageExtension_apply {U : Opens ℂ} (f : holomorphic U) (z : U) :
    stageExtension f z = f.val z := by
  unfold stageExtension
  exact dif_pos z.property

private theorem stageExtension_analytic {U : Opens ℂ} (f : holomorphic U) :
    AnalyticOnNhd ℂ (stageExtension f) (U : Set ℂ) := by
  obtain ⟨g, hg, he⟩ := f.property
  apply hg.congr U.isOpen
  intro z hz
  exact (he ⟨z, hz⟩).trans (stageExtension_apply f ⟨z, hz⟩).symm

private theorem stageExtension_add {U : Opens ℂ} (f g : holomorphic U) :
    stageExtension (f + g) = stageExtension f + stageExtension g := by
  funext z
  by_cases hz : z ∈ (U : Set ℂ)
  · simp only [stageExtension, hz, dif_pos, Pi.add_apply]
    rfl
  · simp [stageExtension, hz]

private theorem stageExtension_smul {U : Opens ℂ} (a : ℂ) (f : holomorphic U) :
    stageExtension (a • f) = a • stageExtension f := by
  funext z
  by_cases hz : z ∈ (U : Set ℂ)
  · simp only [stageExtension, hz, dif_pos, Pi.smul_apply]
    rfl
  · simp [stageExtension, hz]

private def stageJetLinear {U : Opens ℂ} (z : U) (n : ℕ) : holomorphic U →ₗ[ℂ] ℂ where
  toFun f := iteratedDeriv n (stageExtension f) z
  map_add' f g := by
    rw [stageExtension_add]
    exact iteratedDeriv_add ((stageExtension_analytic f z z.property).contDiffAt)
      ((stageExtension_analytic g z z.property).contDiffAt)
  map_smul' a f := by
    rw [stageExtension_smul]
    exact iteratedDeriv_const_smul ((stageExtension_analytic f z z.property).contDiffAt) a

private def stageJet {U : Opens ℂ} (z : U) (n : ℕ) : holomorphic U →L[ℂ] ℂ where
  toLinearMap := stageJetLinear z n
  cont := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp U.isOpen z z.property
    let ρ : ℝ := r / 2
    have hρ : 0 < ρ := half_pos hr
    let B := closedBall (z : ℂ) ρ
    have hBU : B ⊆ (U : Set ℂ) :=
      (closedBall_subset_ball (half_lt_self hr)).trans hsub
    letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let R : C(U, ℂ) →L[ℂ] C(B, ℂ) := ContinuousMap.compCLM ℂ ℂ (ContinuousMap.inclusion hBU)
    let M : ℝ := (n.factorial : ℝ) / ρ ^ n
    have hb (f : holomorphic U) : ‖stageJetLinear z n f‖ ≤ M * ‖R f.val‖ := by
      calc
        _ ≤ (n.factorial : ℝ) * ‖R f.val‖ / ρ ^ n := by
          apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ
            ((stageExtension_analytic f).differentiableOn.diffContOnCl_ball hBU)
          intro w hw
          let x : B := ⟨w, sphere_subset_closedBall hw⟩
          rw [show stageExtension f w = (R f.val) x from
            stageExtension_apply f ⟨w, hBU x.property⟩]
          exact (R f.val).norm_coe_le_norm x
        _ = _ := by rw [div_mul_eq_mul_div]
    let L : holomorphic U →ₗ[ℂ] ℂ := stageJetLinear z n
    letI : AddCommGroup (holomorphic U) := (holomorphic U).addCommGroup
    letI : IsTopologicalAddGroup (holomorphic U) := (holomorphic U).topologicalAddGroup
    change Continuous L.toAddMonoidHom
    apply continuous_of_tendsto_nhds_zero L.toAddMonoidHom
    have hc : Continuous (fun f : holomorphic U => M * ‖R f.val‖) :=
      continuous_const.mul (R.continuous.comp continuous_subtype_val).norm
    have ht := hc.tendsto (0 : holomorphic U)
    have ht' : Tendsto (fun f : holomorphic U => M * ‖R f.val‖) (𝓝 0) (𝓝 0) := by
      simpa only [Submodule.coe_zero, map_zero, norm_zero, mul_zero] using ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) hb ht'

private theorem stageJet_restrict {K : Set ℂ} {U V : Neighborhood K}
    (h : U ≤ V) (z : K) (n : ℕ) (f : HolomorphicStage U) :
    stageJet (U := V.val) ⟨z, V.property z.property⟩ n (restrictStage U V h f) =
      stageJet (U := U.val) ⟨z, U.property z.property⟩ n f := by
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [V.val.isOpen.mem_nhds (V.property z.property)] with w hw
  rw [stageExtension_apply (restrictStage U V h f) ⟨w, hw⟩,
    stageExtension_apply f ⟨w, h hw⟩]
  rfl

private def tensorScalarLinear {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (f g : E →L[ℂ] ℂ) : ProjectiveTensor E →ₗ[ℂ] ℂ :=
  TensorProduct.lift (((LinearMap.mul ℂ ℂ).comp f.toLinearMap).compl₂ g.toLinearMap)

private theorem tensorScalarLinear_tmul {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (f g : E →L[ℂ] ℂ) (x y : E) :
    tensorScalarLinear f g (x ⊗ₜ[ℂ] y) = f x * g y :=
  TensorProduct.lift.tmul x y

private def tensorScalar {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (f g : E →L[ℂ] ℂ) : ProjectiveTensor E →L[ℂ] ℂ where
  toLinearMap := tensorScalarLinear f g
  cont := by
    let p := (normSeminorm ℂ ℂ).comp (tensorScalarLinear f g)
    have hp : Continuous (fun xy : E × E => p (xy.1 ⊗ₜ[ℂ] xy.2)) := by
      change Continuous (fun xy : E × E => ‖tensorScalarLinear f g (xy.1 ⊗ₜ[ℂ] xy.2)‖)
      simp only [tensorScalarLinear_tmul]
      exact ((f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).norm
    have H : WithSeminorms (projectiveSeminorms E) := ⟨rfl⟩
    apply continuous_of_continuousAt_zero (tensorScalarLinear f g)
    rw [ContinuousAt, map_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    change Tendsto (fun x => p x) (𝓝 0) (𝓝 0)
    have hc : Continuous p := H.continuous_seminorm ⟨p, hp⟩
    simpa only [map_zero] using hc.tendsto 0

private def completedScalar {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (f g : E →L[ℂ] ℂ) : CompletedTensor E →L[ℂ] ℂ :=
  (tensorScalar f g).extend (completionInclusion (ProjectiveTensor E))

private theorem completedScalar_tmul {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (f g : E →L[ℂ] ℂ) (x y : E) :
    completedScalar f g ((x ⊗ₜ[ℂ] y : ProjectiveTensor E) : CompletedTensor E) = f x * g y := by
  let i := completionInclusion (ProjectiveTensor E)
  have hd : DenseRange i := Completion.denseRange_coe
  have hi : IsUniformInducing i := Completion.isUniformInducing_coe _
  change (tensorScalar f g).extend i (i (x ⊗ₜ[ℂ] y)) = _
  rw [(tensorScalar f g).extend_eq hd hi]
  exact tensorScalarLinear_tmul f g x y

private def doubleJet {K : Set ℂ} (U : Neighborhood K) (z w : K) (m n : ℕ) :
    CompletedTensor (HolomorphicStage U) →L[ℂ] ℂ :=
  completedScalar (stageJet (U := U.val) ⟨z, U.property z.property⟩ m)
    (stageJet (U := U.val) ⟨w, U.property w.property⟩ n)

private theorem doubleJet_restrict {K : Set ℂ} {U V : Neighborhood K} (h : U ≤ V)
    (z w : K) (m n : ℕ) :
    (doubleJet V z w m n).comp (restrictTensor (K := K) (U := U) (V := V) h) =
      doubleJet U z w m n := by
  apply completed_ext
  intro x y
  simp only [ContinuousLinearMap.comp_apply, restrictTensor_tmul, doubleJet, completedScalar_tmul,
    stageJet_restrict]

set_option synthInstance.maxHeartbeats 120000 in
private def limitJetLinear {K : Set ℂ} (z w : K) (m n : ℕ) :
    TensorInductiveLimit K →ₗ[ℂ] ℂ :=
  Module.DirectLimit.lift ℂ (Neighborhood K) (fun U => CompletedTensor (HolomorphicStage U))
    (@tensorTransition K) (fun U => (doubleJet U z w m n).toLinearMap) <| by
      intro U V h x
      exact DFunLike.congr_fun (doubleJet_restrict h z w m n) x

set_option synthInstance.maxHeartbeats 120000 in
private theorem limitJet_inclusion {K : Set ℂ} (z w : K) (m n : ℕ) (U : Neighborhood K)
    (x : CompletedTensor (HolomorphicStage U)) :
    limitJetLinear z w m n (limitInclusion (@tensorTransition K) U x) = doubleJet U z w m n x :=
  Module.DirectLimit.lift_of _ _ _

set_option synthInstance.maxHeartbeats 120000 in
private def limitJet {K : Set ℂ} (z w : K) (m n : ℕ) : TensorInductiveLimit K →L[ℂ] ℂ where
  toLinearMap := limitJetLinear z w m n
  cont := by
    apply continuous_fromLimit (norm_withSeminorms ℂ ℂ)
    intro U
    have h : (limitJetLinear z w m n).comp (limitInclusion (@tensorTransition K) U) =
        (doubleJet U z w m n).toLinearMap := LinearMap.ext (limitJet_inclusion z w m n U)
    rw [h]
    exact (doubleJet U z w m n).continuous

set_option synthInstance.maxHeartbeats 120000 in
private theorem tensorLimit_t2_of_doubleJets {K : Set ℂ}
    (hjet : ∀ (U : Neighborhood K) (x : CompletedTensor (HolomorphicStage U)),
      (∀ (z w : K) (m n : ℕ), doubleJet U z w m n x = 0) →
      ∃ (V : Neighborhood K) (h : U ≤ V), restrictTensor (K := K) (U := U) (V := V) h x = 0) :
    T2Space (TensorInductiveLimit K) := by
  let f : TensorInductiveLimit K →ₗ[ℂ] (K → K → ℕ → ℕ → ℂ) :=
    LinearMap.pi fun z => LinearMap.pi fun w => LinearMap.pi fun m =>
      LinearMap.pi fun n => (limitJet z w m n).toLinearMap
  have hc : Continuous f := by
    exact continuous_pi (fun z => continuous_pi (fun w => continuous_pi (fun m =>
      continuous_pi (fun n => (limitJet z w m n).continuous))))
  have hi : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro a ha
    obtain ⟨U, x, rfl⟩ := Module.DirectLimit.exists_of a
    have hx (z w : K) (m n : ℕ) : doubleJet U z w m n x = 0 := by
      rw [← limitJet_inclusion z w m n]
      exact congrFun (congrFun (congrFun (congrFun ha z) w) m) n
    obtain ⟨V, h, hv⟩ := hjet U x hx
    rw [← inclusion_restrictTensor (K := K) (W := U) (T := V) h, hv, map_zero]
  exact T2Space.of_injective_continuous hi hc


open scoped ENNReal BigOperators Classical

private abbrev Coefficients (ι : Type*) := lp (fun _ : ι => ℂ) 2

private def coefficientEval {ι : Type*} (i : ι) : Coefficients ι →L[ℂ] ℂ :=
  lp.evalCLM ℂ (fun _ : ι => ℂ) 2 i

private def coefficientSingle {ι : Type*} (i : ι) : ℂ →L[ℂ] Coefficients ι :=
  lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 i

private def truncateCoefficients {ι : Type*} (s : Finset ι) :
    Coefficients ι →L[ℂ] Coefficients ι :=
  ∑ i ∈ s, (coefficientSingle i).comp (coefficientEval i)

private theorem truncateCoefficients_apply {ι : Type*} (s : Finset ι)
    (x : Coefficients ι) (i : ι) :
    truncateCoefficients s x i = if i ∈ s then x i else 0 := by
  classical
  change coefficientEval i (truncateCoefficients s x) = _
  simp only [truncateCoefficients, ContinuousLinearMap.sum_apply, map_sum,
    ContinuousLinearMap.comp_apply]
  change (∑ j ∈ s, lp.single 2 j (x j) i) = _
  simp [lp.coeFn_single, Finset.sum_ite_eq', eq_comm]

private theorem truncateCoefficients_norm {ι : Type*} (s : Finset ι) (x : Coefficients ι) :
    ‖truncateCoefficients s x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro i
  classical
  rw [truncateCoefficients_apply]
  split_ifs <;> simp

private theorem truncateCoefficients_tendsto {ι : Type*} (x : Coefficients ι) :
    Tendsto (fun s : Finset ι => truncateCoefficients s x) atTop (𝓝 x) := by
  classical
  have he : (fun s : Finset ι => truncateCoefficients s x) =
      (fun s => ∑ i ∈ s, lp.single 2 i (x i)) := by
    funext s
    simp only [truncateCoefficients, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
    rfl
  rw [he]
  exact (lp.hasSum_single ENNReal.ofNat_ne_top x)

local instance coefficientTensorContinuousSMul {ι : Type*} :
    ContinuousSMul ℂ (CompletedTensor (Coefficients ι)) :=
  (completion_withSeminorms
    (show WithSeminorms (projectiveSeminorms (Coefficients ι)) from ⟨rfl⟩)).continuousSMul

private theorem completedTruncate_eq_sum {ι : Type*} (s : Finset ι) :
    completedTensorMap (truncateCoefficients s) =
      ∑ i ∈ s, ∑ j ∈ s,
        (completedScalar (coefficientEval j) (coefficientEval i)).smulRight
          ((lp.single 2 j 1 ⊗ₜ[ℂ] lp.single 2 i 1 : ProjectiveTensor (Coefficients ι)) :
            CompletedTensor (Coefficients ι)) := by
  classical
  apply completed_ext
  intro x y
  rw [completion_tensorMap]
  simp only [truncateCoefficients, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← completionInclusion_apply, map_sum,
    completedScalar_tmul, ContinuousLinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hsingle (k : ι) (v : ℂ) :
      coefficientSingle k v = v • lp.single 2 k 1 := by
    change coefficientSingle k v = v • coefficientSingle k 1
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hsingle j (coefficientEval j x), hsingle i (coefficientEval i y),
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, map_smul]
  simp only [completionInclusion_apply, completedScalar_tmul]

private theorem completedTruncate_tendsto {ι : Type*} (x : CompletedTensor (Coefficients ι)) :
    Tendsto (fun s : Finset ι => completedTensorMap (truncateCoefficients s) x) atTop (𝓝 x) := by
  classical
  let H := Coefficients ι
  let X := CompletedTensor H
  let T (s : Finset ι) := completedTensorMap (truncateCoefficients s)
  let i := completionInclusion (ProjectiveTensor H)
  let q : SeminormFamily ℂ X {p : Seminorm ℂ X // Continuous p} := Subtype.val
  have hs : WithSeminorms q :=
    completion_withSeminorms (show WithSeminorms (projectiveSeminorms H) from ⟨rfl⟩)
  letI : ContinuousSMul ℂ X := hs.continuousSMul
  let realModule := Module.restrictScalars ℝ ℂ X
  letI : Module ℝ X := realModule
  letI : SMul ℝ X := realModule.toSMul
  letI : IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X
  have heq : Equicontinuous (fun s => (T s : X → X)) := by
    apply UniformEquicontinuous.equicontinuous
    apply (hs.uniformEquicontinuous_iff_exists_continuous_seminorm
      (fun s => (T s).toLinearMap)).2
    intro j
    let b : H × H → ℝ := fun xy => q j (i (xy.1 ⊗ₜ[ℂ] xy.2))
    have hb : Continuous b := (hs.continuous_seminorm j).comp (continuous_completed_pair H)
    have hb0 : b (0, 0) = 0 := by simp [b]
    have hpre : b ⁻¹' Set.Iio 1 ∈ 𝓝 ((0, 0) : H × H) :=
      hb.tendsto' _ _ hb0 (Iio_mem_nhds zero_lt_one)
    rw [nhds_prod_eq] at hpre
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hpre
    obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.mp hA
    obtain ⟨v, hv, hvB⟩ := Metric.mem_nhds_iff.mp hB
    let d := min r v / 2
    have hd : 0 < d := half_pos (lt_min hr hv)
    let p : Seminorm ℂ H := Seminorm.of (fun x => ‖x‖ / d)
      (fun x y => by rw [← add_div]; exact div_le_div_of_nonneg_right (norm_add_le _ _) hd.le)
      (fun a v => by rw [norm_smul, mul_div_assoc])
    let S := convexHull ℝ (pureSet (p.closedBall 0 1))
    let D := closure (i '' S)
    have hD : D ∈ 𝓝 (0 : X) := by
      have hS : S ∈ 𝓝 (0 : ProjectiveTensor H) :=
        pure_convexHull_nhds p (continuous_norm.div_const d)
      have hi : IsDenseInducing i := Completion.isDenseInducing_coe
      have h := hi.closure_image_mem_nhds hS
      simpa only [map_zero] using h
    let P (s : Finset ι) := (q j).comp (T s).toLinearMap
    have hP (s : Finset ι) : D ⊆ (P s).closedBall 0 1 := by
      have hclosed : IsClosed ((P s).closedBall 0 1) := by
        rw [Seminorm.closedBall_zero_eq]
        exact isClosed_le ((hs.continuous_seminorm j).comp (T s).continuous) continuous_const
      apply closure_minimal _ hclosed
      let L := realLinear i.toLinearMap
      change L '' S ⊆ _
      unfold S
      rw [L.image_convexHull]
      apply convexHull_min _ ((P s).convex_closedBall 0 1)
      rintro _ ⟨_, ⟨⟨a, c⟩, hac, rfl⟩, rfl⟩
      apply (P s).mem_closedBall_zero.mpr
      change q j (T s (i (a ⊗ₜ[ℂ] c))) ≤ 1
      rw [completionInclusion_apply, completion_tensorMap]
      have hnorm (w : H) (hw : w ∈ p.closedBall 0 1) :
          ‖truncateCoefficients s w‖ ≤ d := by
        have h := p.mem_closedBall_zero.mp hw
        change ‖w‖ / d ≤ 1 at h
        exact (truncateCoefficients_norm s w).trans (by simpa using (div_le_iff₀ hd).mp h)
      have ha : truncateCoefficients s a ∈ A := hrA (by
        rw [mem_ball, dist_zero_right]
        exact (hnorm a hac.1).trans_lt (show min r v / 2 < r by linarith [min_le_left r v]))
      have hc : truncateCoefficients s c ∈ B := hvB (by
        rw [mem_ball, dist_zero_right]
        exact (hnorm c hac.2).trans_lt (show min r v / 2 < v by linarith [min_le_right r v]))
      exact (show b (truncateCoefficients s a, truncateCoefficients s c) < 1 from
        hAB ⟨ha, hc⟩).le
    have hbd : BddAbove (Set.range P) :=
      Seminorm.bddAbove_of_absorbent (absorbent_nhds_zero hD) fun z hz =>
        ⟨1, Set.forall_mem_range.mpr fun s => (P s).mem_closedBall_zero.mp (hP s hz)⟩
    refine ⟨⨆ s, P s, Seminorm.continuous' (r := 1) ?_, fun s => le_ciSup hbd s⟩
    filter_upwards [hD] with z hz
    rw [Seminorm.mem_closedBall_zero, Seminorm.coe_iSup_eq hbd]
    exact ciSup_le fun ⟨_, ⟨s, rfl⟩⟩ => (P s).mem_closedBall_zero.mp (hP s hz)
  have hclosed := heq.isClosed_setOfPred_tendsto (l := atTop) (f := id) continuous_id
  have hDense : DenseRange i := Completion.denseRange_coe
  have hSub : Set.range i ⊆ {y | Tendsto (fun s => T s y) atTop (𝓝 (id y))} := by
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
        change Tendsto (fun s => T s (i (a ⊗ₜ[ℂ] c))) atTop (𝓝 (i (a ⊗ₜ[ℂ] c)))
        have hp : ContinuousAt (fun xy : H × H =>
            ((xy.1 ⊗ₜ[ℂ] xy.2 : ProjectiveTensor H) : X)) (a, c) :=
          (continuous_completed_pair H).continuousAt
        have hfun : (fun s : Finset ι => T s (i (a ⊗ₜ[ℂ] c))) =
            (fun xy : H × H => ((xy.1 ⊗ₜ[ℂ] xy.2 : ProjectiveTensor H) : X)) ∘
              (fun s => (truncateCoefficients s a, truncateCoefficients s c)) := by
          funext s
          simp only [T, i, completionInclusion_apply, completion_tensorMap, Function.comp_apply]
        rw [hfun, completionInclusion_apply]
        exact hp.tendsto.comp
          ((truncateCoefficients_tendsto a).prodMk_nhds (truncateCoefficients_tendsto c))
    | add a c ha hc =>
        change Tendsto (fun s => T s (i (a + c))) atTop (𝓝 (i (a + c)))
        simpa only [id_eq, map_add] using ha.add hc
  exact (closure_minimal hSub hclosed) (hDense x)

private theorem coefficients_tensor_eq_zero {ι : Type*} (x : CompletedTensor (Coefficients ι))
    (hx : ∀ i j, completedScalar (coefficientEval i) (coefficientEval j) x = 0) :
    x = 0 := by
  classical
  have hzero (s : Finset ι) : completedTensorMap (truncateCoefficients s) x = 0 := by
    rw [completedTruncate_eq_sum]
    simp [hx]
  have h := completedTruncate_tendsto x
  simp only [hzero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

open scoped ENNReal BigOperators Classical

private def compactRestrictionCLM {U : Opens ℂ} {C : Set ℂ} [CompactSpace C]
    (hCU : C ⊆ (U : Set ℂ)) : holomorphic U →L[ℂ] BoundedContinuousFunction C ℂ where
  toLinearMap := (ContinuousMap.linearIsometryBoundedOfCompact C ℂ ℂ).toLinearEquiv.toLinearMap.comp
    ((ContinuousMap.compCLM ℂ ℂ (ContinuousMap.inclusion hCU)).toLinearMap.comp (holomorphic U).subtype)
  cont := (ContinuousMap.linearIsometryBoundedOfCompact C ℂ ℂ).continuous.comp
    ((ContinuousMap.compCLM ℂ ℂ (ContinuousMap.inclusion hCU)).continuous.comp continuous_subtype_val)

private def taylorWeight (R : ℝ) (n : ℕ) : ℂ := (↑(R / 2) : ℂ)^n / n.factorial

private def weightedJet {U : Opens ℂ} (R : ℝ) (z : U) (n : ℕ) : holomorphic U →L[ℂ] ℂ :=
  taylorWeight R n • stageJet z n

private theorem weightedJet_bound {U : Opens ℂ} {B : Set ℂ} [CompactSpace B] {R : ℝ}
    (hR : 0 < R) (hBU : B ⊆ (U : Set ℂ)) (z : U) (hB : closedBall (z : ℂ) R ⊆ B)
    (n : ℕ) (f : holomorphic U) :
    ‖weightedJet R z n f‖ ≤ ‖compactRestrictionCLM hBU f‖ * (1 / 2 : ℝ)^n := by
  let M := ‖compactRestrictionCLM hBU f‖
  have hb : ‖stageJet z n f‖ ≤ (n.factorial : ℝ) * M / R^n := by
    apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
      ((stageExtension_analytic f).differentiableOn.diffContOnCl_ball (hB.trans hBU))
    intro w hw
    let x : B := ⟨w, hB (sphere_subset_closedBall hw)⟩
    rw [show stageExtension f w = (compactRestrictionCLM hBU f) x from
      stageExtension_apply f ⟨w, hBU x.property⟩]
    exact (compactRestrictionCLM hBU f).norm_coe_le_norm x
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hR0 : R ≠ 0 := hR.ne'
  calc
    ‖weightedJet R z n f‖ = ((R / 2)^n / n.factorial) * ‖stageJet z n f‖ := by
      simp [weightedJet, taylorWeight, norm_pow, abs_of_pos hR]
    _ ≤ ((R / 2)^n / n.factorial) * ((n.factorial : ℝ) * M / R^n) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = M * (1 / 2 : ℝ)^n := by rw [div_pow, div_pow]; field_simp <;> ring

private def geometricCoefficients (ι : Type*) [Finite ι] : Coefficients (ι × ℕ) := by
  refine ⟨fun i => (1 / 2 : ℂ)^i.2, memℓp_gen ?_⟩
  have hnonneg : 0 ≤ (fun i : ι × ℕ => (1 / 4 : ℝ)^i.2) := fun i => by positivity
  have hs : Summable (fun i : ι × ℕ => (1 / 4 : ℝ)^i.2) := by
    refine (summable_prod_of_nonneg hnonneg).mpr ⟨fun _ => ?_, ?_⟩
    · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    · exact summable_of_hasFiniteSupport (Set.toFinite _)
  convert hs using 1
  ext i
  rw [norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num [norm_div],
    ENNReal.toReal_ofNat, Real.rpow_two, ← pow_mul, mul_comm, pow_mul]
  norm_num

private def taylorCoefficientsLinear {U : Opens ℂ} {B : Set ℂ} [CompactSpace B]
    {ι : Type*} [Finite ι] (z : ι → U) {R : ℝ} (hR : 0 < R)
    (hBU : B ⊆ (U : Set ℂ)) (hB : ∀ i, closedBall (z i : ℂ) R ⊆ B) :
    holomorphic U →ₗ[ℂ] Coefficients (ι × ℕ) where
  toFun f := ⟨fun i => weightedJet R (z i.1) i.2 f, by
    let G := (↑‖compactRestrictionCLM hBU f‖ : ℂ) • geometricCoefficients ι
    apply memℓp_gen
    refine ((lp.memℓp G).summable (by norm_num)).of_nonneg_of_le
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun i => ?_)
    apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
    convert weightedJet_bound hR hBU (z i.1) (hB i.1) i.2 f using 1
    change ‖(↑‖compactRestrictionCLM hBU f‖ : ℂ) * (1 / 2 : ℂ)^i.2‖ = _
    simp [norm_mul, norm_pow, norm_div, Real.norm_of_nonneg (norm_nonneg _)]⟩
  map_add' f g := by
    apply lp.ext
    funext i
    exact map_add (weightedJet R (z i.1) i.2) f g
  map_smul' a f := by
    apply lp.ext
    funext i
    exact map_smul (weightedJet R (z i.1) i.2) a f

private def taylorCoefficients {U : Opens ℂ} {B : Set ℂ} [CompactSpace B]
    {ι : Type*} [Finite ι] (z : ι → U) {R : ℝ} (hR : 0 < R)
    (hBU : B ⊆ (U : Set ℂ)) (hB : ∀ i, closedBall (z i : ℂ) R ⊆ B) :
    holomorphic U →L[ℂ] Coefficients (ι × ℕ) where
  toLinearMap := taylorCoefficientsLinear z hR hBU hB
  cont := by
    let J := taylorCoefficientsLinear z hR hBU hB
    letI : AddCommGroup (holomorphic U) := (holomorphic U).addCommGroup
    letI : IsTopologicalAddGroup (holomorphic U) := (holomorphic U).topologicalAddGroup
    change Continuous J.toAddMonoidHom
    apply continuous_of_tendsto_nhds_zero J.toAddMonoidHom
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hb (f : holomorphic U) :
        ‖J f‖ ≤ ‖compactRestrictionCLM hBU f‖ * ‖geometricCoefficients ι‖ := by
      let G := (↑‖compactRestrictionCLM hBU f‖ : ℂ) • geometricCoefficients ι
      have hG : ‖J f‖ ≤ ‖G‖ := by
        apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        intro i
        change ‖weightedJet R (z i.1) i.2 f‖ ≤
          ‖(↑‖compactRestrictionCLM hBU f‖ : ℂ) * (1 / 2 : ℂ)^i.2‖
        simpa [norm_mul, norm_pow, norm_div, Real.norm_of_nonneg (norm_nonneg _)] using
          weightedJet_bound hR hBU (z i.1) (hB i.1) i.2 f
      have hnormG : ‖G‖ = ‖compactRestrictionCLM hBU f‖ * ‖geometricCoefficients ι‖ := by
        dsimp only [G]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact hG.trans_eq hnormG
    have ht := ((compactRestrictionCLM hBU).continuous.norm.mul_const
      ‖geometricCoefficients ι‖).tendsto (0 : holomorphic U)
    exact squeeze_zero (fun _ => norm_nonneg _) hb (by simpa only [map_zero, norm_zero, zero_mul] using ht)

private theorem taylorCoefficients_apply {U : Opens ℂ} {B : Set ℂ} [CompactSpace B]
    {ι : Type*} [Finite ι] (z : ι → U) {R : ℝ} (hR : 0 < R)
    (hBU : B ⊆ (U : Set ℂ)) (hB : ∀ i, closedBall (z i : ℂ) R ⊆ B)
    (f : holomorphic U) (i : ι × ℕ) :
    taylorCoefficients z hR hBU hB f i = weightedJet R (z i.1) i.2 f := rfl

private theorem taylor_hasSum {U : Opens ℂ} {R : ℝ} (hR : 0 < R)
    (z : U) (hB : closedBall (z : ℂ) R ⊆ (U : Set ℂ)) (f : holomorphic U)
    {w : ℂ} (hw : ‖w‖ < R) :
    HasSum (fun n => weightedJet R z n f * (w / (↑(R / 2) : ℂ))^n)
      (stageExtension f ((z : ℂ) + w)) := by
  let ρ : ℝ≥0 := ⟨R, hR.le⟩
  have hd := ((stageExtension_analytic f).differentiableOn.mono hB).hasFPowerSeriesOnBall
    (R := ρ) hR
  have hp := (stageExtension_analytic f (z : ℂ) z.property).hasFPowerSeriesAt
  have heq := hd.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  rw [heq] at hd
  have hw' : w ∈ Metric.eball (0 : ℂ) (ρ : ℝ≥0∞) := by
    rw [Metric.eball_coe, mem_ball, dist_zero_right]
    exact hw
  have he : (fun n => weightedJet R z n f * (w / (↑(R / 2) : ℂ))^n) =
      (fun n => FormalMultilinearSeries.ofScalars ℂ
        (fun k => iteratedDeriv k (stageExtension f) z / k.factorial) n (fun _ => w)) := by
    funext n
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul,
      weightedJet, ContinuousLinearMap.smul_apply, taylorWeight, div_pow]
    have hs : (↑(R / 2) : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (half_pos hR).ne')
    change ((↑(R / 2) : ℂ) ^ n / n.factorial * iteratedDeriv n (stageExtension f) z) *
      (w ^ n / (↑(R / 2) : ℂ) ^ n) = w ^ n * (iteratedDeriv n (stageExtension f) z / n.factorial)
    field_simp <;> ring
  rw [he]
  exact hd.hasSum hw'

private theorem restriction_le_taylor {U : Opens ℂ} {B C : Set ℂ}
    [CompactSpace B] [CompactSpace C] {ι : Type*} [Finite ι]
    (z : ι → U) {R : ℝ} (hR : 0 < R) (hBU : B ⊆ (U : Set ℂ))
    (hB : ∀ i, closedBall (z i : ℂ) R ⊆ B)
    (hCU : C ⊆ (U : Set ℂ)) (hC : C ⊆ ⋃ i, closedBall (z i : ℂ) (R / 4))
    (f : holomorphic U) :
    ‖compactRestrictionCLM hCU f‖ ≤ 2 * ‖taylorCoefficients z hR hBU hB f‖ := by
  let J := taylorCoefficients z hR hBU hB f
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hC x.property)
  let w := (x : ℂ) - (z i : ℂ)
  have hw : ‖w‖ ≤ R / 4 := by simpa only [w, mem_closedBall, dist_eq_norm] using hi
  have hwR : ‖w‖ < R := hw.trans_lt (by linarith)
  have he : (z i : ℂ) + w = x := by dsimp [w]; ring
  have hsum := taylor_hasSum hR (z i) ((hB i).trans hBU) f hwR
  rw [he, show stageExtension f x = (compactRestrictionCLM hCU f) x from
    stageExtension_apply f ⟨x, hCU x.property⟩] at hsum
  have hgeom := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).hasSum
  have htwo : HasSum (fun n : ℕ => (1 / 2 : ℝ)^n) 2 := by
    convert hgeom using 1
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num
  have hn : ‖w / (↑(R / 2) : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (half_pos hR).le,
      div_le_iff₀ (half_pos hR)]
    linarith
  have hbound := hsum.norm_le_of_bounded (htwo.mul_left ‖J‖) (fun n => by
    rw [norm_mul, norm_pow, ← taylorCoefficients_apply z hR hBU hB f (i, n)]
    exact mul_le_mul (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) J (i, n))
      (pow_le_pow_left₀ (norm_nonneg _) hn _) (by positivity) (norm_nonneg _))
  simpa only [mul_comm] using hbound

private def stageFromRestrictionClosure {U V : Opens ℂ} {C : Set ℂ} [CompactSpace C]
    (hVC : (V : Set ℂ) ⊆ C) (hCU : C ⊆ (U : Set ℂ)) :
    (LinearMap.range (compactRestrictionCLM hCU).toLinearMap).topologicalClosure →L[ℂ] holomorphic V := by
  let B := (LinearMap.range (compactRestrictionCLM hCU).toLinearMap).topologicalClosure
  let F := (ContinuousMap.compCLM ℂ ℂ (ContinuousMap.inclusion hVC)).comp
    ((ContinuousMap.linearIsometryBoundedOfCompact C ℂ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      B.subtypeL)
  refine F.codRestrict (holomorphic V) (fun f => ?_)
  have hf : (f : BoundedContinuousFunction C ℂ) ∈ closure (compactRestriction hCU '' Set.univ) := by
    rw [Set.image_univ]
    exact f.property
  refine ⟨extendBounded f.val, analyticOn_closure_restriction (hVC.trans hCU) hVC hCU hf, ?_⟩
  intro x
  rw [extendBounded, dif_pos (hVC x.property)]
  rfl

private theorem factor_taylor {U V : Opens ℂ} {B C : Set ℂ}
    [CompactSpace B] [CompactSpace C] {ι : Type*} [Finite ι]
    (z : ι → U) {R : ℝ} (hR : 0 < R) (hBU : B ⊆ (U : Set ℂ))
    (hB : ∀ i, closedBall (z i : ℂ) R ⊆ B)
    (hVC : (V : Set ℂ) ⊆ C) (hCU : C ⊆ (U : Set ℂ))
    (hC : C ⊆ ⋃ i, closedBall (z i : ℂ) (R / 4)) :
    ∃ P : Coefficients (ι × ℕ) →L[ℂ] holomorphic V,
      P.comp (taylorCoefficients z hR hBU hB) = restrictHolomorphic (hVC.trans hCU) := by
  letI : AddCommGroup (holomorphic U) := (holomorphic U).addCommGroup
  let j := (taylorCoefficients z hR hBU hB).toLinearMap
  let r := (compactRestrictionCLM hCU).toLinearMap
  let J := (LinearMap.range j).topologicalClosure
  let D := (LinearMap.range r).topologicalClosure
  let j' := j.codRestrict J (fun x => subset_closure (LinearMap.mem_range_self j x))
  let r' := r.codRestrict D (fun x => subset_closure (LinearMap.mem_range_self r x))
  have hd : DenseRange j' := by
    intro x
    rw [closure_subtype, ← Set.range_comp]
    exact x.property
  letI : CompleteSpace J := completeSpace_coe_iff_isComplete.mpr
    (LinearMap.range j).isClosed_topologicalClosure.isComplete
  letI : CompleteSpace D := completeSpace_coe_iff_isComplete.mpr
    (LinearMap.range r).isClosed_topologicalClosure.isComplete
  have hbound : ∃ c : ℝ, ∀ x, ‖r' x‖ ≤ c * ‖j' x‖ :=
    ⟨2, restriction_le_taylor z hR hBU hB hCU hC⟩
  refine ⟨(stageFromRestrictionClosure hVC hCU).comp
    ((r'.extendOfNorm j').comp J.orthogonalProjectionOnto), ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply ContinuousMap.ext
  intro y
  change (stageFromRestrictionClosure hVC hCU
    (r'.extendOfNorm j' (J.orthogonalProjectionOnto (j x)))).val y = _
  have hp : J.orthogonalProjectionOnto (j x) = j' x :=
    J.orthogonalProjectionOnto_mem_subspace_eq_self (j' x)
  rw [hp, LinearMap.extendOfNorm_eq hd hbound]
  rfl

private theorem zero_doubleJets_restriction {K : Set ℂ} (hK : IsCompact K)
    (U : Neighborhood K) (x : CompletedTensor (HolomorphicStage U))
    (hx : ∀ (z w : K) (m n : ℕ), doubleJet U z w m n x = 0) :
    ∃ (V : Neighborhood K) (h : U ≤ V), restrictTensor h x = 0 := by
  obtain ⟨R, hR, hBU⟩ := hK.exists_cthickening_subset_open U.val.isOpen U.property
  let B := cthickening R K
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hK.cthickening
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : K => Metric.ball (z : ℂ) (R / 4))
    (fun _ => isOpen_ball) (fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩, mem_ball_self (by positivity)⟩)
  let ι := ↥s
  let center (i : ι) : K := i.val
  let z (i : ι) : U.val := ⟨center i, U.property (center i).property⟩
  let C := ⋃ i : ι, closedBall (z i : ℂ) (R / 4)
  letI : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_iUnion fun _ => isCompact_closedBall _ _)
  let V₀ : Opens ℂ := ⟨⋃ i : ι, Metric.ball (z i : ℂ) (R / 4), isOpen_iUnion fun _ => isOpen_ball⟩
  let V : Neighborhood K := ⟨V₀, by
    intro w hw
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hs hw)
    obtain ⟨has, hw'⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨⟨a, has⟩, hw'⟩⟩
  have hB (i : ι) : closedBall (z i : ℂ) R ⊆ B :=
    closedBall_subset_cthickening (center i).property _
  have hCU : C ⊆ (U.val : Set ℂ) :=
    iUnion_subset fun i => (closedBall_subset_closedBall (by linarith)).trans ((hB i).trans hBU)
  have hVC : (V.val : Set ℂ) ⊆ C :=
    iUnion_mono fun _ => ball_subset_closedBall
  let L := taylorCoefficients z hR hBU hB
  obtain ⟨P, hP⟩ := factor_taylor z hR hBU hB hVC hCU (subset_refl C)
  have hcoord (i j : ι × ℕ) :
      (completedScalar (coefficientEval i) (coefficientEval j)).comp (completedTensorMap L) =
        (taylorWeight R i.2 * taylorWeight R j.2) •
          doubleJet U (center i.1) (center j.1) i.2 j.2 := by
    apply completed_ext
    intro f g
    simp only [ContinuousLinearMap.comp_apply, completion_tensorMap, completedScalar_tmul,
      ContinuousLinearMap.smul_apply, smul_eq_mul, doubleJet]
    change weightedJet R (z i.1) i.2 f * weightedJet R (z j.1) j.2 g = _
    simp only [weightedJet, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hL : completedTensorMap L x = 0 := by
    apply coefficients_tensor_eq_zero
    intro i j
    change ((completedScalar (coefficientEval i) (coefficientEval j)).comp (completedTensorMap L)) x = 0
    rw [hcoord, ContinuousLinearMap.smul_apply, hx, smul_zero]
  have hcomp : restrictTensor (K := K) (U := U) (V := V) (hVC.trans hCU) =
      (completedTensorMap P).comp (completedTensorMap L) := by
    apply completed_ext
    intro f g
    simp only [restrictTensor, ContinuousLinearMap.comp_apply, completion_tensorMap]
    exact congrArg₂ (fun a b : HolomorphicStage V =>
      ((a ⊗ₜ[ℂ] b : ProjectiveTensor (HolomorphicStage V)) : CompletedTensor (HolomorphicStage V)))
      (DFunLike.congr_fun hP f).symm (DFunLike.congr_fun hP g).symm
  refine ⟨V, hVC.trans hCU, ?_⟩
  rw [hcomp, ContinuousLinearMap.comp_apply, hL, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_329975.main := by
  intro K hK
  letI : T2Space (TensorInductiveLimit K) :=
    tensorLimit_t2_of_doubleJets (zero_doubleJets_restriction hK)
  letI : CompleteSpace (TensorInductiveLimit K) :=
    complete_of_limit_disks (tensorDisk hK) (tensorDisk_nhds hK)
  exact comparison K (continuous_germPair hK)
