import OMAStatements.S_mo_490803

open scoped Quaternion ContDiff Manifold

open Set

namespace HolonomyGroupModel

noncomputable section

private theorem quatFlip_re (q : ℍ) : (quatFlip q).re = q.re := rfl
private theorem quatFlip_imI (q : ℍ) : (quatFlip q).imI = q.imI := rfl
private theorem quatFlip_imJ (q : ℍ) : (quatFlip q).imJ = -q.imJ := rfl
private theorem quatFlip_imK (q : ℍ) : (quatFlip q).imK = -q.imK := rfl

private def unitQuaternions : Set ℍ := {q | ‖q‖ = 1}

private theorem sphere_image :
    Quaternion.linearIsometryEquivTuple.symm ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 = unitQuaternions := by
  let e := Quaternion.linearIsometryEquivTuple
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    change ‖e.symm v‖ = 1
    rw [e.symm.norm_map]
    simpa only [Metric.mem_sphere, dist_zero_right] using hv
  · intro h
    refine ⟨e q, ?_, e.symm_apply_apply q⟩
    change dist (e q) 0 = 1
    rw [dist_zero_right, e.norm_map]
    exact h

private theorem unitQuaternions_connected : IsConnected unitQuaternions := by
  rw [← sphere_image]
  exact (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one).image _
      Quaternion.linearIsometryEquivTuple.symm.continuous.continuousOn

private theorem unitQuaternions_compact : IsCompact unitQuaternions := by
  rw [← sphere_image]
  exact (isCompact_sphere _ _).image Quaternion.linearIsometryEquivTuple.symm.continuous

theorem groupModel_connected : IsConnected groupModel := by
  have heq : groupModel = unitQuaternions ×ˢ (univ : Set ℂ) := by
    ext p
    simp [groupModel, unitQuaternions]
  rw [heq]
  exact unitQuaternions_connected.prod isConnected_univ

theorem groupOne_mem : groupOne ∈ groupModel := by
  change ‖(1 : ℍ)‖ = 1
  exact norm_one

theorem groupMul_mem {p q : A} (hp : p ∈ groupModel) (hq : q ∈ groupModel) :
    groupMul p q ∈ groupModel := by
  change ‖p.1 * q.1‖ = 1
  change ‖p.1‖ = 1 at hp
  change ‖q.1‖ = 1 at hq
  rw [norm_mul, hp, hq, mul_one]

theorem groupInv_mem {p : A} (hp : p ∈ groupModel) : groupInv p ∈ groupModel := by
  change ‖star p.1‖ = 1
  rw [Quaternion.norm_star]
  exact hp

theorem groupMul_assoc (p q r : A) :
    groupMul (groupMul p q) r = groupMul p (groupMul q r) := by
  simp [groupMul, mul_assoc, add_assoc]

theorem groupOne_mul (p : A) : groupMul groupOne p = p := by
  simp [groupMul, groupOne]

theorem groupMul_one (p : A) : groupMul p groupOne = p := by
  simp [groupMul, groupOne]

theorem groupInv_mul {p : A} (hp : p ∈ groupModel) :
    groupMul (groupInv p) p = groupOne := by
  change ‖p.1‖ = 1 at hp
  simp [groupMul, groupOne, groupInv, Quaternion.star_mul_self,
    Quaternion.normSq_eq_norm_mul_self, hp]

theorem groupMul_inv {p : A} (hp : p ∈ groupModel) :
    groupMul p (groupInv p) = groupOne := by
  change ‖p.1‖ = 1 at hp
  simp [groupMul, groupOne, groupInv, Quaternion.self_mul_star,
    Quaternion.normSq_eq_norm_mul_self, hp]

private theorem quatFlip_norm (q : ℍ) : ‖quatFlip q‖ = ‖q‖ := by
  have hsq : Quaternion.normSq (quatFlip q) = Quaternion.normSq q := by
    simp only [Quaternion.normSq_def', quatFlip_re, quatFlip_imI, quatFlip_imJ, quatFlip_imK, neg_sq]
  have hsquares : ‖quatFlip q‖ ^ 2 = ‖q‖ ^ 2 := by
    simpa only [Quaternion.normSq_eq_norm_mul_self, ← pow_two] using hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquares with h | h
  · exact h
  · linarith [norm_nonneg (quatFlip q), norm_nonneg q]

theorem sigma_mem {p : A} (hp : p ∈ groupModel) : sigma p ∈ groupModel := by
  change ‖quatFlip p.1‖ = 1
  rw [quatFlip_norm]
  exact hp

theorem sigma_involutive : Function.Involutive sigma := by
  intro p
  apply Prod.ext
  · apply QuaternionAlgebra.ext <;> simp [sigma, quatFlip]
  · simp [sigma]

theorem sigma_mul (p q : A) :
    sigma (groupMul p q) = groupMul (sigma p) (sigma q) := by
  apply Prod.ext
  · change quatFlip (p.1 * q.1) = quatFlip p.1 * quatFlip q.1
    apply QuaternionAlgebra.ext <;>
      simp only [quatFlip_re, quatFlip_imI, quatFlip_imJ, quatFlip_imK,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
  · simp [sigma, groupMul, add_comm]

private def quatFlipLinear : ℍ →ₗ[ℝ] ℍ where
  toFun := quatFlip
  map_add' p q := by
    apply QuaternionAlgebra.ext <;>
      simp only [quatFlip_re, quatFlip_imI, quatFlip_imJ, quatFlip_imK,
        Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add] <;> ring
  map_smul' c q := by
    apply QuaternionAlgebra.ext <;>
      simp only [quatFlip_re, quatFlip_imI, quatFlip_imJ, quatFlip_imK,
        Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
        smul_eq_mul, RingHom.id_apply] <;> ring

theorem sigma_smooth : ContDiff ℝ ∞ sigma := by
  exact (quatFlipLinear.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk
    contDiff_snd.neg

theorem groupMul_smooth : ContDiff ℝ ∞ (fun p : A × A => groupMul p.1 p.2) := by
  unfold groupMul
  exact ((contDiff_fst.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).prodMk
    ((contDiff_snd.comp contDiff_fst).add (contDiff_snd.comp contDiff_snd))

theorem groupInv_smooth : ContDiff ℝ ∞ groupInv := by
  let L : ℍ →ₗ[ℝ] ℍ := { toFun := star, map_add' := star_add, map_smul' := Quaternion.star_smul }
  exact (L.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk contDiff_snd.neg

theorem fixedModel_compact : IsCompact fixedModel := by
  have hclosed : IsClosed {p : A | sigma p = p} :=
    isClosed_eq sigma_smooth.continuous continuous_id
  have heq : fixedModel =
      (unitQuaternions ×ˢ ({0} : Set ℂ)) ∩ {p : A | sigma p = p} := by
    ext p
    change (p ∈ groupModel ∧ sigma p = p) ↔
      ((p.1 ∈ unitQuaternions ∧ p.2 ∈ ({0} : Set ℂ)) ∧ sigma p = p)
    constructor
    · rintro ⟨hp,h⟩
      refine ⟨⟨hp, ?_⟩, h⟩
      have hs : -p.2 = p.2 := congrArg Prod.snd h
      have hzero : p.2 = 0 := by
        have hr := congrArg Complex.re hs
        have hi := congrArg Complex.im hs
        apply Complex.ext
        · simp only [Complex.neg_re] at hr
          simp only [Complex.zero_re]
          linarith
        · simp only [Complex.neg_im] at hi
          simp only [Complex.zero_im]
          linarith
      simpa using hzero
    · rintro ⟨⟨hp,_⟩,h⟩
      exact ⟨hp,h⟩
  rw [heq]
  exact (unitQuaternions_compact.prod isCompact_singleton).inter_right hclosed

private theorem embed_mem (p : G) : embed p ∈ groupModel :=
  mem_sphere_zero_iff_norm.mp p.1.property

private def liftToGroup (p : A) (h : p ∈ groupModel) : G :=
  (⟨p.1, mem_sphere_zero_iff_norm.mpr h⟩, Multiplicative.ofAdd p.2)

private theorem embed_injective : Function.Injective embed := by
  intro p q h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun a : A => a.2) h)

private theorem embed_inv (p : G) : embed p⁻¹ = groupInv (embed p) := by
  have h : star (p.1 : ℍ) * (p.1 : ℍ) = 1 :=
    congrArg (fun a : A => a.1) (groupInv_mul (embed_mem p))
  exact Prod.ext (eq_inv_of_mul_eq_one_left h).symm rfl

private instance groupManifold : IsManifold groupCharts ∞ G := by
  letI : IsManifold (𝓡 3) ω UnitQuaternions := EuclideanSpace.instIsManifoldSphere
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ (Multiplicative ℂ) := inferInstanceAs (IsManifold 𝓘(ℝ, ℂ) ∞ ℂ)
  infer_instance

private theorem embed_smooth : ContMDiff groupCharts 𝓘(ℝ, A) ∞ embed :=
  (contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd

private theorem smooth_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → A} (hf : ContMDiff I 𝓘(ℝ, A) ∞ f) (h : ∀ p, f p ∈ groupModel) :
    ContMDiff I groupCharts ∞ (fun p => liftToGroup (f p) (h p)) := by
  obtain ⟨h₁, h₂⟩ := (contMDiff_prod_module_iff f).mp hf
  exact (h₁.codRestrict_sphere (fun p => mem_sphere_zero_iff_norm.mpr (h p))).prodMk h₂

private theorem symmetricPair : IsSymmetricPair := by
  letI : ConnectedSpace UnitQuaternions := isConnected_iff_connectedSpace.mp (by
    apply isConnected_sphere _ _ zero_le_one
    rw [← Module.finrank_eq_rank, quaternionFinrank.out]
    norm_num)
  letI : ConnectedSpace (Multiplicative ℂ) := inferInstanceAs (ConnectedSpace ℂ)
  have hRange : Set.range embed = groupModel := by
    ext p
    exact ⟨fun ⟨q, hq⟩ => hq ▸ embed_mem q, fun hp => ⟨liftToGroup p hp, rfl⟩⟩
  have hmul : ContMDiff (groupCharts.prod groupCharts) groupCharts ∞
      (fun pq : G × G => pq.1 * pq.2) := by
    exact smooth_lift (groupMul_smooth.contMDiff.comp
      ((embed_smooth.comp contMDiff_fst).prodMk_space (embed_smooth.comp contMDiff_snd)))
      (fun pq => groupMul_mem (embed_mem pq.1) (embed_mem pq.2))
  have hinv : ContMDiff groupCharts groupCharts ∞ (fun p : G => p⁻¹) := by
    have h := smooth_lift (groupInv_smooth.contMDiff.comp embed_smooth)
      (fun p => groupInv_mem (embed_mem p))
    convert h using 1
    funext p
    exact embed_injective (embed_inv p)
  let s : G ≃* G :=
    { toFun := fun p => liftToGroup _ (sigma_mem (embed_mem p))
      invFun := fun p => liftToGroup _ (sigma_mem (embed_mem p))
      left_inv := fun p => embed_injective (sigma_involutive (embed p))
      right_inv := fun p => embed_injective (sigma_involutive (embed p))
      map_mul' := fun p q => embed_injective (sigma_mul (embed p) (embed q)) }
  have hs (p : G) : embed (s p) = sigma (embed p) := rfl
  let K : Subgroup G := s.toMonoidHom.eqLocus (MonoidHom.id G)
  have hK : embed '' (K : Set G) = fixedModel := by
    ext a
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨embed_mem p, (hs p).symm.trans (congrArg embed hp)⟩
    · rintro ⟨ha, hfix⟩
      exact ⟨liftToGroup a ha, embed_injective hfix, rfl⟩
  have hemb : Topology.IsEmbedding embed :=
    Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id
  letI : ContMDiffMul groupCharts ∞ G := ⟨hmul⟩
  have hLie : LieGroup groupCharts ∞ G := ⟨hinv⟩
  refine ⟨inferInstance, groupManifold, hRange, hLie, rfl, fun _ _ => rfl, embed_inv, s, ?_, ?_, hs,
    K, ?_, rfl, hK⟩
  · exact smooth_lift (sigma_smooth.contMDiff.comp embed_smooth)
      (fun p => sigma_mem (embed_mem p))
  · exact fun p => embed_injective (sigma_involutive (embed p))
  · rw [hemb.isCompact_iff, hK]
    exact fixedModel_compact

private theorem sigma_derivative (c : ℝ → A) (v : A) (hc : HasDerivAt c v 0) :
    HasDerivAt (sigma ∘ c) (sigma v) 0 := by
  have hq : HasDerivAt (fun t => (c t).1) v.1 0 := by
    exact (ContinuousLinearMap.fst ℝ ℍ ℂ).hasFDerivAt.comp_hasDerivAt 0 hc
  have hz : HasDerivAt (fun t => (c t).2) v.2 0 := by
    exact (ContinuousLinearMap.snd ℝ ℍ ℂ).hasFDerivAt.comp_hasDerivAt 0 hc
  have hflip : HasDerivAt (fun t => quatFlip (c t).1) (quatFlip v.1) 0 := by
    exact quatFlipLinear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hq
  exact hflip.prodMk hz.neg

end

end HolonomyGroupModel

open scoped RealInnerProductSpace

namespace HolonomyTangent

noncomputable section

open HolonomyGroupModel
open OMA.S_mo_490803 (tangentAtOne)

private theorem inner_left_one (v : Quaternion ℝ) : ⟪(1 : Quaternion ℝ), v⟫ = v.re := by
  simp [Quaternion.inner_def]

private theorem inner_right_one (v : Quaternion ℝ) : ⟪v, (1 : Quaternion ℝ)⟫ = v.re := by
  simp [Quaternion.inner_def]

theorem tangent_witness (v : A) (hv : v.1.re = 0) :
    ∃ c : ℝ → A, c 0 = (1, 0) ∧ (∀ t, c t ∈ groupModel) ∧ HasDerivAt c v 0 ∧
      ((v.1.imJ = 0 ∧ v.1.imK = 0 ∧ v.2 = 0) →
        ∀ t, HolonomyGroupModel.sigma (c t) = c t) := by
  let q : ℝ → Quaternion ℝ := fun t => 1 + t • v.1
  let s : ℝ → ℝ := fun t => ⟪q t, q t⟫
  let w : ℝ → ℝ := fun t => (Real.sqrt (s t))⁻¹
  have hq0 : q 0 = 1 := by simp [q]
  have hs0 : s 0 = 1 := by simp [s, hq0, Quaternion.inner_self]
  have hq : HasDerivAt q v.1 0 := by
    simpa [q] using ((hasDerivAt_id (0 : ℝ)).smul_const v.1).const_add
      (1 : Quaternion ℝ)
  have hs : HasDerivAt s 0 0 := by
    simpa [s, hq0, inner_left_one, inner_right_one, hv] using HasDerivAt.inner ℝ hq hq
  have hroot : HasDerivAt (fun t => Real.sqrt (s t)) 0 0 := by
    have hn : s 0 ≠ 0 := by simp [hs0]
    simpa only [Function.comp_def, mul_zero] using (Real.hasDerivAt_sqrt hn).comp 0 hs
  have hw : HasDerivAt w 0 0 := by
    change HasDerivAt ((fun t => Real.sqrt (s t))⁻¹) 0 0
    simpa only [neg_zero, zero_div] using hroot.inv (by simp [hs0])
  have hw0 : w 0 = 1 := by simp [w, hs0]
  have hnorm (t : ℝ) : Real.sqrt (s t) = ‖q t‖ := by
    simp [s, Quaternion.inner_self, Quaternion.normSq_eq_norm_mul_self,
      ← pow_two, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hneq (t : ℝ) : q t ≠ 0 := by
    intro h
    have hre := congrArg QuaternionAlgebra.re h
    simpa [q, QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, hv] using hre
  refine ⟨fun t => (w t • q t, t • v.2), ?_, ?_, ?_, ?_⟩
  · simp [hw0, hq0]
  · intro t
    change ‖w t • q t‖ = 1
    rw [norm_smul]
    unfold w
    rw [hnorm, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hneq t))]
  · have hleft : HasDerivAt (fun t => w t • q t) v.1 0 := by
      change HasDerivAt (w • q) v.1 0
      simpa only [hw0, one_smul, zero_smul, add_zero] using hw.smul hq
    have hright : HasDerivAt (fun t : ℝ => t • v.2) v.2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v.2
    exact hleft.prodMk hright
  · rintro ⟨hj, hk, hz⟩ t
    apply Prod.ext
    · apply QuaternionAlgebra.ext <;>
        simp [HolonomyGroupModel.sigma, HolonomyGroupModel.quatFlip, q, hj, hk]
    · simp [HolonomyGroupModel.sigma, hz]

theorem tangent_iff (v : A) : v ∈ tangentAtOne ↔ v.1.re = 0 := by
  constructor
  · rintro ⟨c, hc0, hmem, hc⟩
    let q : ℝ → Quaternion ℝ := fun t => (c t).1
    have hq : HasDerivAt q v.1 0 := by
      simpa [q, Function.comp_def] using
        (((ContinuousLinearMap.fst ℝ (Quaternion ℝ) ℂ).hasFDerivAt).comp 0
          hc.hasFDerivAt).hasDerivAt
    have hq0 : q 0 = 1 := by simp [q, hc0, groupOne]
    have hderiv : HasDerivAt (fun t => ⟪q t, q t⟫) (v.1.re + v.1.re) 0 := by
      simpa [hq0, inner_left_one, inner_right_one] using HasDerivAt.inner ℝ hq hq
    have hone : (fun t => ⟪q t, q t⟫) = fun _ => (1 : ℝ) := by
      funext t
      have hm : ‖q t‖ = 1 := hmem t
      rw [Quaternion.inner_self, Quaternion.normSq_eq_norm_mul_self, hm, one_mul]
    rw [hone] at hderiv
    have hz := hderiv.unique (hasDerivAt_const 0 (1 : ℝ))
    linarith
  · intro hv
    obtain ⟨c, h₀, hc, hd, _⟩ := tangent_witness v hv
    exact ⟨c, h₀, hc, hd⟩

end

end HolonomyTangent

namespace OMA.HolonomyOrthogonal

noncomputable section

abbrev V := WithLp 2 (ℂ × ℂ)
abbrev O := V ≃ₗᵢ[ℝ] V

private def circleRotation (u : Circle) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := fun x => (u : ℂ) * x
      invFun := fun x => ((u⁻¹ : Circle) : ℂ) * x
      left_inv := by intro x; simp [← mul_assoc, Circle.coe_inv, Circle.coe_ne_zero]
      right_inv := by intro x; simp [← mul_assoc, Circle.coe_inv, Circle.coe_ne_zero]
      map_add' := by intro x y; exact mul_add (u : ℂ) x y
      map_smul' := by
        intro a x
        change (u : ℂ) * ((a : ℂ) * x) = (a : ℂ) * ((u : ℂ) * x)
        ring }
  norm_map' := by
    intro x
    change ‖(u : ℂ) * x‖ = ‖x‖
    rw [norm_mul, Circle.norm_coe, one_mul]

def rotFirst : Circle →* O where
  toFun u := (circleRotation u).withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ ℂ)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    change WithLp.toLp 2 (((1 : Circle) : ℂ) * x.fst, x.snd) = x
    simp only [Circle.coe_one, one_mul]
    exact WithLp.toLp_ofLp 2 x
  map_mul' u v := by
    apply LinearIsometryEquiv.ext
    intro x
    change WithLp.toLp 2 (((u * v : Circle) : ℂ) * x.fst, x.snd) =
      WithLp.toLp 2 ((u : ℂ) * ((v : ℂ) * x.fst), x.snd)
    simp [mul_assoc]

def rotSecond : Circle →* O where
  toFun u := (LinearIsometryEquiv.refl ℝ ℂ).withLpProdCongr 2 (circleRotation u)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    change WithLp.toLp 2 (x.fst, ((1 : Circle) : ℂ) * x.snd) = x
    simp only [Circle.coe_one, one_mul]
    exact WithLp.toLp_ofLp 2 x
  map_mul' u v := by
    apply LinearIsometryEquiv.ext
    intro x
    change WithLp.toLp 2 (x.fst, ((u * v : Circle) : ℂ) * x.snd) =
      WithLp.toLp 2 (x.fst, (u : ℂ) * ((v : ℂ) * x.snd))
    simp [mul_assoc]

@[simp] theorem rotFirst_apply (u : Circle) (x : V) :
    rotFirst u x = WithLp.toLp 2 ((u : ℂ) * x.fst, x.snd) := rfl

@[simp] theorem rotSecond_apply (u : Circle) (x : V) :
    rotSecond u x = WithLp.toLp 2 (x.fst, (u : ℂ) * x.snd) := rfl

private theorem rotations_commute (u v : Circle) :
    Commute (rotSecond u) (rotFirst v) := by
  show rotSecond u * rotFirst v = rotFirst v * rotSecond u
  apply LinearIsometryEquiv.ext
  intro x
  rfl

private theorem rotSecond_mem_normalizer (u : Circle) :
    rotSecond u ∈ Subgroup.normalizer (rotFirst.range : Set O) := by
  apply Subgroup.mem_normalizer_iff.2
  intro n
  have hconj (v : Circle) :
      rotSecond u * rotFirst v * (rotSecond u)⁻¹ = rotFirst v := by
    rw [(rotations_commute u v).eq, mul_assoc, mul_inv_cancel, mul_one]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, (hconj v).symm⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, mul_left_cancel (mul_right_cancel ((hconj v).trans hv))⟩

abbrev Normalizer := Subgroup.normalizer (rotFirst.range : Set O)
abbrev NormalizerQuotient := Normalizer ⧸ rotFirst.range.subgroupOf Normalizer

private def secondInNormalizer (u : Circle) : Normalizer :=
  ⟨rotSecond u, rotSecond_mem_normalizer u⟩

private def flatTest : V := WithLp.toLp 2 (0, 1)

theorem injectiveFlatCosets :
    Function.Injective (fun u : Circle => (secondInNormalizer u : NormalizerQuotient)) := by
  intro u v huv
  change (↑(secondInNormalizer u) : NormalizerQuotient) =
    (↑(secondInNormalizer v) : NormalizerQuotient) at huv
  have hquot := QuotientGroup.eq.mp huv
  change (rotSecond u)⁻¹ * rotSecond v ∈ rotFirst.range at hquot
  obtain ⟨w, hw⟩ := hquot
  have hmul : rotSecond u * rotFirst w = rotSecond v := by
    rw [hw, ← mul_assoc, mul_inv_cancel, one_mul]
  apply Circle.coe_injective
  have he := congrArg (fun e : O => (e flatTest).snd) hmul
  simpa [flatTest, LinearIsometryEquiv.coe_mul, Function.comp_def] using he

private theorem infiniteCircle : Infinite Circle := by
  let angle (n : ℕ) : ℝ := Real.pi / ((n : ℝ) + 1)
  have apos (n : ℕ) : 0 < angle n := by dsimp [angle]; positivity
  have ale (n : ℕ) : angle n ≤ Real.pi := by
    dsimp [angle]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
  refine Infinite.of_injective (fun n : ℕ => Circle.exp (angle n)) ?_
  intro n m h
  have he := congrArg (fun u : Circle => (u : ℂ).arg) h
  rw [Circle.arg_exp (by linarith [apos n, Real.pi_pos]) (ale n),
    Circle.arg_exp (by linarith [apos m, Real.pi_pos]) (ale m)] at he
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hcross := (div_eq_div_iff hn hm).mp he
  have hcast : (n : ℝ) = m := by
    have hh := mul_left_cancel₀ Real.pi_pos.ne' hcross
    linarith
  exact_mod_cast hcast

theorem infiniteNormalizerQuotient : Infinite NormalizerQuotient := by
  letI : Infinite Circle := infiniteCircle
  exact Infinite.of_injective _ injectiveFlatCosets

end

end OMA.HolonomyOrthogonal

namespace OMA.HolonomyQuaternions

noncomputable section

abbrev Q := Quaternion ℝ

def axis (z : ℂ) : Q := ⟨z.re, z.im, 0, 0⟩

def perpendicular (z : ℂ) : Q := ⟨0, 0, z.re, z.im⟩

theorem perpendicular_inj : Function.Injective perpendicular := by
  intro z w h
  exact Complex.ext (congrArg QuaternionAlgebra.imJ h) (congrArg QuaternionAlgebra.imK h)

theorem axis_norm (z : ℂ) : ‖axis z‖ = ‖z‖ := by
  have h₁ : ‖axis z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [axis]
  have h₂ : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  exact le_antisymm
    (le_of_not_gt fun h => (ne_of_lt (pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0))) (h₂.trans h₁.symm))
    (le_of_not_gt fun h => (ne_of_lt (pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0))) (h₁.trans h₂.symm))

private theorem axis_re (z : ℂ) : (axis z).re = z.re := rfl
private theorem perp_re (z : ℂ) : (perpendicular z).re = 0 := rfl
private theorem axis_imI (z : ℂ) : (axis z).imI = z.im := rfl
private theorem perp_imI (z : ℂ) : (perpendicular z).imI = 0 := rfl
private theorem axis_imJ (z : ℂ) : (axis z).imJ = 0 := rfl
private theorem perp_imJ (z : ℂ) : (perpendicular z).imJ = z.re := rfl
private theorem axis_imK (z : ℂ) : (axis z).imK = 0 := rfl
private theorem perp_imK (z : ℂ) : (perpendicular z).imK = z.im := rfl

theorem conjugation (a z : ℂ) :
    axis a * perpendicular z * star (axis a) = perpendicular (a ^ 2 * z) := by
  apply QuaternionAlgebra.ext
  all_goals
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      axis_re, axis_imI, axis_imJ, axis_imK, perp_re, perp_imI, perp_imJ, perp_imK,
      pow_two, Complex.mul_re, Complex.mul_im]
    ring

theorem circle_square (u : Circle) : ∃ v : Circle, (v : ℂ) ^ 2 = (u : ℂ) := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) (by decide : 0 < 2)
  have h₂ : ‖w‖ ^ 2 = 1 := by
    simpa only [norm_pow, Circle.norm_coe] using congrArg (fun z : ℂ => ‖z‖) hw
  have hn : ‖w‖ = 1 := by
    rcases le_total ‖w‖ (1 : ℝ) with h | h
    · by_contra! hne
      have hl := pow_lt_pow_left₀ (lt_of_le_of_ne h hne) (norm_nonneg _) (by decide : 2 ≠ 0)
      norm_num [h₂] at hl
    · by_contra! hne
      have hl := pow_lt_pow_left₀ (lt_of_le_of_ne h (Ne.symm hne)) (zero_le_one' ℝ) (by decide : 2 ≠ 0)
      norm_num [h₂] at hl
  exact ⟨⟨w, mem_sphere_zero_iff_norm.mpr hn⟩, hw⟩

end

end OMA.HolonomyQuaternions

namespace OMA.S_mo_490803

open HolonomyGroupModel OMA.HolonomyOrthogonal OMA.HolonomyQuaternions

noncomputable section

private theorem fixedTangent_eq :
    fixedTangent = {v | v ∈ tangentAtOne ∧ sigma v = v} := by
  ext v
  constructor
  · rintro ⟨c, h₀, hc, hd⟩
    refine ⟨⟨c, h₀, fun t => (hc t).1, hd⟩, ?_⟩
    have heq : sigma ∘ c = c := funext (fun t => (hc t).2)
    have h := HolonomyGroupModel.sigma_derivative c v hd
    rw [heq] at h
    exact h.unique hd
  · rintro ⟨hv, hs⟩
    have hJ := congrArg (fun a : A => a.1.imJ) hs
    have hK := congrArg (fun a : A => a.1.imK) hs
    have hflat := congrArg Prod.snd hs
    change -v.1.imJ = v.1.imJ at hJ
    change -v.1.imK = v.1.imK at hK
    change -v.2 = v.2 at hflat
    have hz : v.2 = 0 := by linear_combination -(1 / 2 : ℂ) * hflat
    obtain ⟨c, h₀, hc, hd, hf⟩ :=
      HolonomyTangent.tangent_witness v ((HolonomyTangent.tangent_iff v).mp hv)
    exact ⟨c, h₀, fun t => ⟨hc t, hf ⟨by linarith, by linarith, hz⟩ t⟩, hd⟩

private theorem adjoint_derivative (k : A) (c : ℝ → A) (v : A) (hc : HasDerivAt c v 0) :
    HasDerivAt (fun t => groupMul (groupMul k (c t)) (groupInv k)) (adjoint k v) 0 := by
  have hq : HasDerivAt (fun t => (c t).1) v.1 0 := by
    simpa [Function.comp_def] using
      (((ContinuousLinearMap.fst ℝ ℍ ℂ).hasFDerivAt).comp 0 hc.hasFDerivAt).hasDerivAt
  have hz : HasDerivAt (fun t => (c t).2) v.2 0 := by
    simpa [Function.comp_def] using
      (((ContinuousLinearMap.snd ℝ ℍ ℂ).hasFDerivAt).comp 0 hc.hasFDerivAt).hasDerivAt
  exact ((hq.const_mul k.1).mul_const (star k.1)).prodMk
    ((hz.const_add k.2).add_const (-k.2))

private theorem neg_iff (p : A) :
    p ∈ negativeTangent ↔ p.1.re = 0 ∧ p.1.imI = 0 := by
  change (p ∈ tangentAtOne ∧ sigma p = -p) ↔ _
  rw [show p ∈ tangentAtOne ↔ p.1.re = 0 from HolonomyTangent.tangent_iff p]
  constructor
  · rintro ⟨hr, hs⟩
    refine ⟨hr, ?_⟩
    have hi := congrArg (fun v : A => v.1.imI) hs
    change p.1.imI = -p.1.imI at hi
    linarith
  · rintro ⟨hr, hi⟩
    refine ⟨hr, ?_⟩
    apply Prod.ext
    · apply QuaternionAlgebra.ext <;> simp [sigma, quatFlip, hr, hi]
    · rfl

private theorem parameterization : Set.range tangentVector = negativeTangent := by
  ext p
  rw [neg_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨hr, hi⟩
    let z : ℂ := ⟨p.1.imJ, p.1.imK⟩
    refine ⟨WithLp.toLp 2 (z, p.2), ?_⟩
    apply Prod.ext
    · apply QuaternionAlgebra.ext <;> simp [tangentVector, z, hr, hi]
    · rfl

private theorem nonflat :
    ∃ x ∈ negativeTangent, ∃ y ∈ negativeTangent, x.1 * y.1 ≠ y.1 * x.1 := by
  let x : A := (⟨0,0,1,0⟩, 0)
  let y : A := (⟨0,0,0,1⟩, 0)
  refine ⟨x, (neg_iff x).mpr ⟨rfl,rfl⟩, y, (neg_iff y).mpr ⟨rfl,rfl⟩, ?_⟩
  intro h
  have h' := congrArg QuaternionAlgebra.imI h
  simp only [Quaternion.imI_mul] at h'
  norm_num [x, y] at h'

private theorem fixed_iff (k : A) :
    k ∈ fixedModel ↔ ∃ u : Circle, k = (axis (u : ℂ), 0) := by
  constructor
  · rintro ⟨hk, he⟩
    have hj := congrArg (fun a : A => a.1.imJ) he
    change -k.1.imJ = k.1.imJ at hj
    have hj0 : k.1.imJ = 0 := by linarith
    have hq := congrArg (fun a : A => a.1.imK) he
    change -k.1.imK = k.1.imK at hq
    have hq0 : k.1.imK = 0 := by linarith
    have hf : -k.2 = k.2 := congrArg Prod.snd he
    have hf0 : k.2 = 0 := by
      apply Complex.ext
      · have h := congrArg Complex.re hf
        simp only [Complex.neg_re] at h
        simp only [Complex.zero_re]
        linarith
      · have h := congrArg Complex.im hf
        simp only [Complex.neg_im] at h
        simp only [Complex.zero_im]
        linarith
    let a : ℂ := ⟨k.1.re, k.1.imI⟩
    have ha : k.1 = axis a := by
      apply QuaternionAlgebra.ext <;> simp [axis, a, hj0, hq0]
    have hn : ‖a‖ = 1 := by
      change ‖k.1‖ = 1 at hk
      rw [ha, axis_norm] at hk
      exact hk
    exact ⟨⟨a, mem_sphere_zero_iff_norm.mpr hn⟩, Prod.ext ha hf0⟩
  · rintro ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · change ‖axis (u : ℂ)‖ = 1
      rw [axis_norm, Circle.norm_coe]
    · apply Prod.ext
      · apply QuaternionAlgebra.ext <;> simp [sigma, quatFlip, axis]
      · simp [sigma]

private theorem tangent_adjoint (a : ℂ) (x : V) :
    adjoint (axis a, 0) (tangentVector x) =
      tangentVector (WithLp.toLp 2 (a ^ 2 * x.fst, x.snd)) := by
  exact Prod.ext (conjugation a x.fst) rfl

private theorem tangentVector_injective : Function.Injective tangentVector := by
  intro x y h
  change (perpendicular x.fst, x.snd) = (perpendicular y.fst, y.snd) at h
  have hf := perpendicular_inj (congrArg Prod.fst h)
  have hs := congrArg Prod.snd h
  exact WithLp.ofLp_injective 2 (Prod.ext hf hs)

private theorem adjoint_is_orthogonal (k : A) (hk : k ∈ fixedModel) :
    ∃ T : O, ∀ x, tangentVector (T x) = adjoint k (tangentVector x) := by
  obtain ⟨u, rfl⟩ := (fixed_iff k).mp hk
  refine ⟨rotFirst (u ^ 2), fun x => ?_⟩
  rw [tangent_adjoint, rotFirst_apply, Circle.coe_pow]

private theorem isotropy_range (T : O) : T ∈ rotFirst.range ↔ IsIsotropy T := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨v, hv⟩ := circle_square u
    refine ⟨(axis (v : ℂ), 0), (fixed_iff _).mpr ⟨v, rfl⟩, ?_⟩
    intro x
    rw [tangent_adjoint, rotFirst_apply, hv]
  · rintro ⟨k, hk, h⟩
    obtain ⟨v, rfl⟩ := (fixed_iff k).mp hk
    refine ⟨v ^ 2, ?_⟩
    apply LinearIsometryEquiv.ext
    intro x
    apply tangentVector_injective
    rw [h, tangent_adjoint, rotFirst_apply, Circle.coe_pow]

private theorem isotropy_nontrivial : ∃ T ∈ rotFirst.range, T ≠ 1 := by
  let u : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  refine ⟨rotFirst u, ⟨u, rfl⟩, ?_⟩
  intro h
  let x : V := WithLp.toLp 2 (1, 0)
  have hf := congrArg (fun T : O => (T x).fst) h
  have hi : Complex.I = 1 := by
    change (rotFirst u x).fst = x.fst at hf
    rw [rotFirst_apply] at hf
    change Complex.I * 1 = 1 at hf
    simpa only [mul_one] using hf
  have hf' := congrArg Complex.re hi
  norm_num at hf'

private theorem result : type_of% @OMA.S_mo_490803.main :=
  ⟨HolonomyGroupModel.symmetricPair, HolonomyGroupModel.sigma_derivative, fixedTangent_eq,
    fun k _ => adjoint_derivative k, parameterization, tangentVector_injective, adjoint_is_orthogonal,
    nonflat,
    rotFirst.range, isotropy_range, isotropy_nontrivial, infiniteNormalizerQuotient⟩

end

end OMA.S_mo_490803

theorem OMA.solution : type_of% @OMA.S_mo_490803.main := OMA.S_mo_490803.result
