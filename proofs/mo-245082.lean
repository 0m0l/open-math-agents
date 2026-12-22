import OMAStatements.S_mo_245082

/-!
Source: https://mathoverflow.net/questions/245082
Credit: @romechenko (Codex)

A sum of positive coefficients of the discrete left regular representation is
again a positive coefficient. The closed graph of convolution gives a bounded
injective intertwiner on the cyclic subspace. Its polar isometry transports
both the positive coefficient and all the mixed coefficients.
-/

open scoped lp InnerProductSpace ENNReal

noncomputable section
open Set Filter

namespace OMA.FourierCoefficient

private abbrev H (G : Type) := ℓ²(G, ℂ)
private abbrev Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

private theorem reindex_mem {G : Type} (e : G ≃ G) (x : H G) :
    Memℓp (fun g => x (e g)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  exact (e.summable_iff).mpr ((lp.memℓp x).summable (by norm_num))

private noncomputable def permute {G : Type} (e : G ≃ G) : H G ≃ₗᵢ[ℂ] H G where
  toFun x := ⟨fun g => x (e g), reindex_mem e x⟩
  invFun x := ⟨fun g => x (e.symm g), reindex_mem e.symm x⟩
  left_inv x := by ext g; exact congrArg x (e.apply_symm_apply g)
  right_inv x := by ext g; exact congrArg x (e.symm_apply_apply g)
  map_add' x y := by ext g; rfl
  map_smul' c x := by ext g; rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    exact congrArg (fun r : ℝ => r ^ (1 / (2 : ℝ≥0∞).toReal)) (e.tsum_eq (fun i => ‖x i‖ ^ (2 : ℝ≥0∞).toReal))

private noncomputable def leftShift {G : Type} [Group G] (s : G) : H G ≃ₗᵢ[ℂ] H G :=
  permute (Equiv.mulLeft s⁻¹)

private theorem leftShift_apply {G : Type} [Group G] (s : G) (x : H G) (t : G) :
    leftShift s x t = x (s⁻¹ * t) := rfl

private theorem leftShift_mul {G : Type} [Group G] (s t : G) (x : H G) :
    leftShift s (leftShift t x) = leftShift (s * t) x := by
  ext g
  simp [leftShift_apply, mul_assoc]

private theorem leftShift_one {G : Type} [Group G] (x : H G) :
    leftShift 1 x = x := by
  ext g
  simp [leftShift_apply]

private theorem leftShift_symm {G : Type} [Group G] (s : G) (x : H G) :
    (leftShift s).symm x = leftShift s⁻¹ x := by
  apply (leftShift s).injective
  rw [LinearIsometryEquiv.apply_symm_apply, leftShift_mul, mul_inv_cancel, leftShift_one]

private theorem coefficient_eq_inner {G : Type} [Group G] (x y : H G) (s : G) :
    OMA.S_mo_245082.coefficient x y s = ⟪y, leftShift s x⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  simp only [OMA.S_mo_245082.coefficient, leftShift_apply, RCLike.inner_apply']
  rfl

private noncomputable def vectorAt {G : Type} (s : G) : H G := by
  classical
  exact lp.single 2 s 1

private theorem inner_vectorAt {G : Type} (x : H G) (s : G) :
    ⟪x, vectorAt s⟫_ℂ = star (x s) := by
  classical
  simp [vectorAt, lp.inner_single_right]

private noncomputable def reversedConj {G : Type} [Group G] (x : H G) : H G :=
  star (permute (Equiv.inv G) x)

private theorem reversedConj_apply {G : Type} [Group G] (x : H G) (s : G) :
    reversedConj x s = star (x s⁻¹) := rfl

private theorem inner_row_vectorAt {G : Type} [Group G] (x : H G) (t s : G) :
    ⟪leftShift t (reversedConj x), vectorAt s⟫_ℂ = leftShift s x t := by
  simp [inner_vectorAt, leftShift_apply, reversedConj_apply]

private theorem unitary_inner_pull {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (a b : E) : ⟪a, U b⟫_ℂ = ⟪U.symm a, b⟫_ℂ := by
  simpa using (U.inner_map_map (U.symm a) b)

private theorem projection_intertwines {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : Submodule ℂ E) [M.HasOrthogonalProjection] (U : E ≃ₗᵢ[ℂ] E)
    (h : ∀ x ∈ M, U x ∈ M) (hs : ∀ x ∈ M, U.symm x ∈ M) (x : E) :
    M.starProjection (U x) = U (M.starProjection x) := by
  apply M.eq_starProjection_of_mem_orthogonal
  · exact h _ (M.starProjection_apply_mem x)
  · rw [Submodule.mem_orthogonal]
    intro z hz
    rw [← map_sub, unitary_inner_pull]
    exact (M.mem_orthogonal _).mp (M.sub_starProjection_mem_orthogonal x) _
      (hs _ hz)

private abbrev PairH (G : Type) := WithLp 2 (H G × H G)
private abbrev TripleH (G : Type) := WithLp 2 (H G × PairH G)

private noncomputable def pairShift {G : Type} [Group G] (s : G) :
    PairH G ≃ₗᵢ[ℂ] PairH G :=
  (leftShift s).withLpProdCongr 2 (leftShift s)

private noncomputable def tripleShift {G : Type} [Group G] (s : G) :
    TripleH G ≃ₗᵢ[ℂ] TripleH G :=
  (leftShift s).withLpProdCongr 2 (pairShift s)

private theorem pairShift_apply {G : Type} [Group G] (s : G) (a : PairH G) :
    pairShift s a = WithLp.toLp 2 (leftShift s a.fst, leftShift s a.snd) := rfl

private theorem tripleShift_apply {G : Type} [Group G] (s : G) (a : TripleH G) :
    tripleShift s a = WithLp.toLp 2 (leftShift s a.fst, pairShift s a.snd) := rfl

private theorem tripleShift_symm {G : Type} [Group G] (s : G) (a : TripleH G) :
    (tripleShift s).symm a = tripleShift s⁻¹ a := by
  apply (tripleShift s).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  simp only [tripleShift_apply, pairShift_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    leftShift_mul, mul_inv_cancel, leftShift_one]
  rfl

/-- The coordinate equations of the possibly unbounded convolution column. -/
private noncomputable def closedGraph {G : Type} [Group G] (x w : H G) :
    Submodule ℂ (TripleH G) :=
  (⨅ t : G, (lp.evalCLM ℂ (fun _ : G => ℂ) 2 t ∘L
    WithLp.fstL 2 ℂ (H G) (H G) ∘L WithLp.sndL 2 ℂ (H G) (PairH G) -
      (innerSL ℂ (leftShift t (reversedConj x))) ∘L
        WithLp.fstL 2 ℂ (H G) (PairH G)).ker) ⊓
  (⨅ t : G, (lp.evalCLM ℂ (fun _ : G => ℂ) 2 t ∘L
    WithLp.sndL 2 ℂ (H G) (H G) ∘L WithLp.sndL 2 ℂ (H G) (PairH G) -
      (innerSL ℂ (leftShift t (reversedConj w))) ∘L
        WithLp.fstL 2 ℂ (H G) (PairH G)).ker)

private theorem mem_closedGraph {G : Type} [Group G] {x w : H G} {a : TripleH G} :
    a ∈ closedGraph x w ↔
      (∀ t : G, a.snd.fst t = ⟪leftShift t (reversedConj x), a.fst⟫_ℂ) ∧
      (∀ t : G, a.snd.snd t = ⟪leftShift t (reversedConj w), a.fst⟫_ℂ) := by
  simp [closedGraph, sub_eq_zero, lp.evalCLM]

private theorem isClosed_closedGraph {G : Type} [Group G] (x w : H G) :
    IsClosed (closedGraph x w : Set (TripleH G)) := by
  unfold closedGraph
  rw [Submodule.coe_inf, Submodule.coe_iInf, Submodule.coe_iInf]
  exact (isClosed_iInter fun _ => ContinuousLinearMap.isClosed_ker _).inter
    (isClosed_iInter fun _ => ContinuousLinearMap.isClosed_ker _)

private theorem graph_fst_eq_zero {G : Type} [Group G] {x w : H G} {a : TripleH G}
    (ha : a ∈ closedGraph x w) (hz : a.fst = 0) : a = 0 := by
  obtain ⟨hx, hw⟩ := mem_closedGraph.mp ha
  have h1 : a.snd.fst = 0 := by
    ext t
    simp [hx, hz]
  have h2 : a.snd.snd = 0 := by
    ext t
    simp [hw, hz]
  apply WithLp.ofLp_injective 2
  exact Prod.ext hz (WithLp.ofLp_injective 2 (Prod.ext h1 h2))

private theorem graph_invariant {G : Type} [Group G] {x w : H G}
    (s : G) (a : TripleH G) (ha : a ∈ closedGraph x w) :
    tripleShift s a ∈ closedGraph x w := by
  obtain ⟨hx, hw⟩ := mem_closedGraph.mp ha
  apply mem_closedGraph.mpr
  simp only [tripleShift_apply, pairShift_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    leftShift_apply s]
  -- Move the shift in the inner product to the row of the convolution.
  constructor
  · intro t
    rw [hx, unitary_inner_pull, leftShift_symm, leftShift_mul]
  · intro t
    rw [hw, unitary_inner_pull, leftShift_symm, leftShift_mul]

private theorem graph_orbit {G : Type} [Group G] (x w : H G) (s : G) :
    WithLp.toLp 2 (vectorAt s, pairShift s (WithLp.toLp 2 (x, w))) ∈ closedGraph x w := by
  apply mem_closedGraph.mpr
  simp only [pairShift_apply, WithLp.toLp_fst, WithLp.toLp_snd, inner_row_vectorAt, implies_true,
    and_self]

private noncomputable def rightInclude {G : Type} : PairH G →L[ℂ] TripleH G :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (H G) (PairH G)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℂ (H G) (PairH G)

private theorem rightInclude_apply {G : Type} (y : PairH G) :
    rightInclude y = WithLp.toLp 2 (0, y) := rfl

/-- Project an output vector onto the graph and read off its input coordinate. -/
private noncomputable def graphIntertwiner {G : Type} [Group G] (x w : H G) :
    PairH G →L[ℂ] H G := by
  let M := closedGraph x w
  letI : CompleteSpace M := (isClosed_closedGraph x w).completeSpace_coe
  exact WithLp.fstL 2 ℂ (H G) (PairH G) ∘L M.starProjection ∘L rightInclude

private theorem graphIntertwiner_equivariant {G : Type} [Group G] (x w : H G) (s : G)
    (b : PairH G) :
    graphIntertwiner x w (pairShift s b) = leftShift s (graphIntertwiner x w b) := by
  let M := closedGraph x w
  let : CompleteSpace M := (isClosed_closedGraph x w).completeSpace_coe
  change (M.starProjection (rightInclude (pairShift s b))).fst =
    leftShift s (M.starProjection (rightInclude b)).fst
  have hr : rightInclude (pairShift s b) = tripleShift s (rightInclude b) := by
    simp [rightInclude_apply, tripleShift_apply]
  rw [hr, projection_intertwines M (tripleShift s) (graph_invariant s) ?_]
  · rfl
  · intro a ha
    rw [tripleShift_symm]
    exact graph_invariant _ _ ha

private theorem graphIntertwiner_orbit_orthogonal {G : Type} [Group G] (x w : H G) (s : G) :
    pairShift s (WithLp.toLp 2 (x, w)) ∈ (graphIntertwiner x w).kerᗮ := by
  let M := closedGraph x w
  let : CompleteSpace M := (isClosed_closedGraph x w).completeSpace_coe
  rw [Submodule.mem_orthogonal]
  intro b hb
  have hz : (M.starProjection (rightInclude b)).fst = 0 := hb
  have hp : M.starProjection (rightInclude b) = 0 :=
    graph_fst_eq_zero (M.starProjection_apply_mem _) hz
  have ho := M.starProjection_apply_eq_zero_iff.mp hp
  have hi := M.inner_left_of_mem_orthogonal (graph_orbit x w s) ho
  simpa [WithLp.prod_inner_apply, rightInclude_apply] using hi

private theorem adjoint_intertwines {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (B : E →L[ℂ] F) (U : E ≃ₗᵢ[ℂ] E) (V : F ≃ₗᵢ[ℂ] F)
    (h : ∀ x, B (U x) = V (B x)) :
    ∀ y, B.adjoint (V y) = U (B.adjoint y) := by
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right, unitary_inner_pull, unitary_inner_pull,
    ContinuousLinearMap.adjoint_inner_right]
  congr 1
  apply V.injective
  simp [← h]

/-- The partial isometry in the polar decomposition also intertwines the unitaries. -/
private theorem polar_transport {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (B : E →L[ℂ] F) :
    ∃ W : E →L[ℂ] F,
      (∀ x, ‖W x‖ ≤ ‖x‖) ∧
      (∀ x y, y ∈ B.kerᗮ → ⟪W x, W y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
      ∀ (U : E ≃ₗᵢ[ℂ] E) (V : F ≃ₗᵢ[ℂ] F), (∀ x, B (U x) = V (B x)) →
        ∀ x, W (U x) = V (W x) := by
  let A : Op E := B.adjoint ∘L B
  have hA : 0 ≤ A := by
    change 0 ≤ B.adjoint ∘L B
    exact (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self B)
  let S := CFC.sqrt A
  have hS : IsSelfAdjoint S := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hSa : S.adjoint = S := hS
  have hSsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA
  have hn (x : E) : ‖S x‖ = ‖B x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [S.apply_norm_sq_eq_inner_adjoint_right, B.apply_norm_sq_eq_inner_adjoint_right, hSa]
    change (⟪x, (S * S) x⟫_ℂ).re = (⟪x, A x⟫_ℂ).re
    rw [hSsq]
  have hk : S.ker = B.ker := by
    ext x
    change S x = 0 ↔ B x = 0
    rw [← norm_eq_zero, hn, norm_eq_zero]
  let C : Submodule ℂ E := B.kerᗮ
  have hC : S.range.topologicalClosure = C := by
    rw [← hSa, ← S.orthogonal_ker, hk]
  let e : E →ₗ[ℂ] C :=
    S.toLinearMap.codRestrict C (fun x => hC ▸ S.range.le_topologicalClosure ⟨x, rfl⟩)
  have he : DenseRange e := by
    intro c
    rw [closure_subtype]
    have hre : (Subtype.val : C → E) '' Set.range e = Set.range S := by
      ext x
      simp [e, Set.mem_range]
    rw [hre]
    change (c : E) ∈ S.range.topologicalClosure
    rw [hC]
    exact c.property
  let T : C →L[ℂ] F := B.toLinearMap.extendOfNorm e
  have heq (x : E) : T (e x) = B x :=
    LinearMap.extendOfNorm_eq he ⟨1, fun y => by simp [e, hn]⟩ x
  have hnorm (x : C) : ‖T x‖ = ‖x‖ := by
    refine he.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro y
    rw [heq]
    exact (hn y).symm
  let L : C →ₗᵢ[ℂ] F := { T.toLinearMap with norm_map' := hnorm }
  let W := T ∘L C.orthogonalProjectionOnto
  refine ⟨W, ?_, ?_, ?_⟩
  · intro x
    change ‖T (C.orthogonalProjectionOnto x)‖ ≤ ‖x‖
    rw [hnorm]
    exact C.norm_orthogonalProjectionOnto_apply_le x
  · intro x y hy
    change ⟪L (C.orthogonalProjectionOnto x), L (C.orthogonalProjectionOnto y)⟫_ℂ = _
    rw [L.inner_map_map]
    change ⟪C.starProjection x, C.starProjection y⟫_ℂ = _
    rw [C.starProjection_eq_self_iff.mpr hy]
    exact C.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨y, hy⟩ x
  · intro U V h x
    have hcomm : Commute A (U : Op E) := by
      ext y
      change B.adjoint (B (U y)) = U (B.adjoint (B y))
      rw [h, adjoint_intertwines B U V h]
    have hsc : Commute S (U : Op E) := by
      change Commute (CFC.sqrt A) (U : Op E)
      rw [CFC.sqrt_eq_cfc]
      exact hcomm.cfc_nnreal NNReal.sqrt
    have hScomm (a : E) : S (U a) = U (S a) :=
      DFunLike.congr_fun hsc.eq a
    have hmem (a : E) (ha : a ∈ C) : U a ∈ C := by
      rw [show C = B.kerᗮ from rfl, Submodule.mem_orthogonal] at ha ⊢
      intro b hb
      rw [unitary_inner_pull]
      apply ha
      change B (U.symm b) = 0
      apply V.injective
      simp [← h, show B b = 0 from hb]
    have hmems (a : E) (ha : a ∈ C) : U.symm a ∈ C := by
      rw [show C = B.kerᗮ from rfl, Submodule.mem_orthogonal] at ha ⊢
      intro b hb
      rw [unitary_inner_pull, LinearIsometryEquiv.symm_symm]
      apply ha
      change B (U b) = 0
      rw [h, show B b = 0 from hb, map_zero]
    let Uc : C →L[ℂ] C := (U : Op E).comp C.subtypeL |>.codRestrict C (fun a => hmem a a.property)
    have hp (a : E) : C.orthogonalProjectionOnto (U a) = Uc (C.orthogonalProjectionOnto a) := by
      apply Subtype.ext
      exact projection_intertwines C U hmem hmems a
    have ht (a : C) : T (Uc a) = V (T a) := by
      refine he.induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
      intro b
      have hs : Uc (e b) = e (U b) := Subtype.ext (hScomm b).symm
      rw [hs, heq, heq, h]
    change T (C.orthogonalProjectionOnto (U x)) = V (T (C.orthogonalProjectionOnto x))
    rw [hp, ht]

end OMA.FourierCoefficient

open OMA.FourierCoefficient in
theorem OMA.solution : type_of% @OMA.S_mo_245082.main := by
  intro G _ x w
  let a : PairH G := WithLp.toLp 2 (x, w)
  obtain ⟨W, hnorm, hinner, hintertwine⟩ := polar_transport (graphIntertwiner x w)
  have hcoeff (b : PairH G) (s : G) :
      ⟪W b, leftShift s (W a)⟫_ℂ = ⟪b, pairShift s a⟫_ℂ := by
    rw [← hintertwine (pairShift s) (leftShift s) (graphIntertwiner_equivariant x w s)]
    exact hinner _ _ (graphIntertwiner_orbit_orthogonal x w s)
  refine ⟨W a, ?_, ?_⟩
  · intro s
    simp only [coefficient_eq_inner]
    rw [hcoeff]
    rfl
  · intro y z
    let b : PairH G := WithLp.toLp 2 (y, -z)
    refine ⟨W b, ?_, ?_⟩
    · calc
        ‖W b‖ ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm b) _
        _ = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by simp [b, WithLp.prod_norm_sq_eq_of_L2]
    · intro s
      simp only [coefficient_eq_inner]
      rw [hcoeff, WithLp.prod_inner_apply]
      simp [a, b, pairShift_apply, sub_eq_add_neg]
