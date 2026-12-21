import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1_H1_R2

-- Proof of wp-hadwiger-conjecture.R1.H2.R1.H1.R2.H2
-- Credit: @barangaroo
-- Proof: https://doi.org/10.5281/zenodo.24734429; builds on the Lean formalization of arXiv:2611.32334
-- Segment-free directions on S^2 are measurable with normalized spherical measure 1.


section
open Set Metric MeasureTheory
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

/-- Standard 3-dimensional Euclidean space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `S² ⊂ ℝ³`. -/
abbrev S2 := Metric.sphere (0 : R3) 1

/-- Definition 2.1: A convex body in `ℝ³` is a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set R3) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- Definition 2.3 (standard cube): `[-1, 1]³ ⊂ ℝ³`. -/
def unitCube : Set R3 :=
  {x : R3 | ∀ i : Fin 3, |x i| ≤ 1}

/-- Definition 2.3: A parallelepiped is an invertible affine image of `[-1, 1]³`. -/
def IsParallelepiped (K : Set R3) : Prop :=
  ∃ (A : R3 ≃L[ℝ] R3) (b : R3), K = (fun x => A x + b) '' unitCube

/-- Definition 2.4: `u ∈ ℝ³ \ {0}` illuminates `x ∈ ∂K` if `x + t u ∈ int(K)` for some `t > 0`. -/
def Illuminates (K : Set R3) (u x : R3) : Prop :=
  u ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ x + t • u ∈ interior K

/-- Definition 2.4: A family `u : Fin m → ℝ³` illuminates `∂K`. -/
def IlluminatesBoundary (K : Set R3) {m : ℕ} (u : Fin m → R3) : Prop :=
  ∀ x ∈ frontier K, ∃ i : Fin m, Illuminates K (u i) x

/-- Definition 2.5: Support function `h_C(u) = sup_{x ∈ C} ⟨x, u⟩`. -/
noncomputable def supportFn (C : Set R3) (u : R3) : ℝ :=
  sSup ((fun x : R3 => inner ℝ x u) '' C)

/-- Definition 2.7: Halved difference body `S = ½(K - K)`. -/
def halvedDiff (K : Set R3) : Set R3 :=
  {z : R3 | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)}

/-- Normalized spherical probability measure `σ̃` on `S²`. -/
noncomputable def σSphere : Measure S2 :=
  ((volume : Measure R3).toSphere Set.univ)⁻¹ • (volume : Measure R3).toSphere

instance instIsProbabilityMeasure_σSphere : IsProbabilityMeasure σSphere := by
  refine ⟨?_⟩
  unfold σSphere
  rw [Measure.smul_apply, smul_eq_mul]
  have hne0 : (volume : Measure R3).toSphere Set.univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    have hfin : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    rw [hfin]
    have hball : (volume : Measure R3) (Metric.ball (0 : R3) 1) ≠ 0 :=
      (isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr zero_lt_one))
    exact mul_ne_zero (by norm_num) hball
  have hneTop : (volume : Measure R3).toSphere Set.univ ≠ ⊤ :=
    measure_ne_top _ _
  exact ENNReal.inv_mul_cancel hne0 hneTop

instance instIsOpenPosMeasure_σSphere : σSphere.IsOpenPosMeasure := by
  unfold σSphere
  have hne0 : ((volume : Measure R3).toSphere Set.univ)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  exact {
    open_pos := fun U hUo hUne => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact mul_ne_zero hne0 (Measure.IsOpenPosMeasure.open_pos U hUo hUne)
  }

/-- Definition 2.8: `C`-variation (or `C`-length) of `γ` on `[a, b]`, using Mathlib's `gauge C`. -/
noncomputable def curveVar (C : Set R3) (γ : ℝ → R3) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : Fin (n + 1) → ℝ) (_ : Monotone t) (_ : ∀ i, t i ∈ Set.Icc a b),
    ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc)))

/-- Orthogonal complement `w⊥` of `w ∈ ℝ³` as a closed submodule of `ℝ³`. -/
abbrev Perp (w : R3) : Submodule ℝ R3 :=
  (Submodule.span ℝ ({w} : Set R3))ᗮ

/-- Definition 2.9: Orthogonal projection `π_w : ℝ³ → w⊥`. -/
noncomputable def piW (w : R3) : R3 →L[ℝ] Perp w :=
  (Perp w).orthogonalProjectionOnto

/-- Definition 2.9: Shadow boundary `Σ(K, w) = ∂K ∩ π_w⁻¹(∂_{w⊥}(π_w(K)))`. -/
def shadowBoundary (K : Set R3) (w : R3) : Set R3 :=
  frontier K ∩ piW w ⁻¹' frontier (piW w '' K)

/-- Definition 2.10: `w` is segment-free for `K` if `∂K` has no nondegenerate segment parallel to `w`. -/
def IsSegmentFree (K : Set R3) (w : R3) : Prop :=
  ∀ a ∈ frontier K, ∀ b ∈ frontier K, a ≠ b → segment ℝ a b ⊆ frontier K →
    ¬ ∃ t : ℝ, b - a = t • w

/-- Definition 2.10: Set `S(K) ⊆ S²` of segment-free directions of `K`. -/
def segmentFreeSet (K : Set R3) : Set S2 :=
  {w : S2 | IsSegmentFree K w.1}

/-- Unit circle parameterization in `w⊥` given an orthonormal pair `(e1, e2)` in `w⊥`. -/
noncomputable def uVec {w : R3} (e1 e2 : Perp w) (θ : ℝ) : Perp w :=
  Real.cos θ • e1 + Real.sin θ • e2

/-- Radial boundary parameterization `z_w(θ) = μ_D(u_w(θ))⁻¹ u_w(θ)` of `∂_{w⊥}(π_w(K))`. -/
noncomputable def radialShadowProj (K : Set R3) (w : R3) (e1 e2 : Perp w) (θ : ℝ) : Perp w :=
  (gauge (piW w '' K) (uVec e1 e2 θ))⁻¹ • uVec e1 e2 θ

/-- Radial parameterization `γ_w(θ)` of `Σ(K, w)` lifting `z_w(θ)` into `K`. -/
noncomputable def radialShadowCurve (K : Set R3) (w : R3) (e1 e2 : Perp w) (θ : ℝ) : R3 :=
  Classical.epsilon (fun x : R3 => x ∈ K ∧ piW w x = radialShadowProj K w e1 e2 θ)

/-- Predicate that `(e1, e2)` is an orthonormal pair in `w⊥`. -/
def IsOrthonormalPair {w : R3} (e1 e2 : Perp w) : Prop :=
  ‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧ inner ℝ e1 e2 = 0

/-- Definition 6.1: Irredundant 3D polytope containing `0` in its interior. -/
structure IrredundantPolytope where
  M : ℕ
  hM : 4 ≤ M
  n : Fin M → R3
  hn : ∀ i, ‖n i‖ = 1
  b : Fin M → ℝ
  hb : ∀ i, 0 < b i
  compact : IsCompact {x : R3 | ∀ i, inner ℝ (n i) x ≤ b i}
  irredundant : ∀ i : Fin M,
    ∃ x : R3, (∀ j, j ≠ i → inner ℝ (n j) x ≤ b j) ∧ b i < inner ℝ (n i) x

/-- Underlying subset `P = ⋂_i {x : ⟨n_i, x⟩ ≤ b_i}` of an irredundant polytope. -/
def IrredundantPolytope.carrier (P : IrredundantPolytope) : Set R3 :=
  {x : R3 | ∀ i, inner ℝ (P.n i) x ≤ P.b i}

/-- Face intersection `e_{ij} = P ∩ {⟨n_i, x⟩ = b_i, ⟨n_j, x⟩ = b_j}`. -/
def IrredundantPolytope.edgeSegment (P : IrredundantPolytope) (i j : Fin P.M) : Set R3 :=
  P.carrier ∩ {x : R3 | inner ℝ (P.n i) x = P.b i ∧ inner ℝ (P.n j) x = P.b j}

/-- Predicate that `(i, j)` (`i < j`) defines a nondegenerate edge `[p, q]` of `P`. -/
def IrredundantPolytope.IsEdge (P : IrredundantPolytope) (i j : Fin P.M) : Prop :=
  i < j ∧ ∃ p q : R3, p ≠ q ∧ P.edgeSegment i j = segment ℝ p q

/-- Exterior dihedral angle `θ(e) = arccos ⟨n_i, n_j⟩`. -/
noncomputable def IrredundantPolytope.dihedralAngle (P : IrredundantPolytope) (i j : Fin P.M) : ℝ :=
  Real.arccos (inner ℝ (P.n i) (P.n j))

/-- Generic directions `G(P) ⊆ S²` not orthogonal to any facet normal or parallel to any edge. -/
def IrredundantPolytope.goodDirs (P : IrredundantPolytope) : Set S2 :=
  {w : S2 | (∀ i : Fin P.M, inner ℝ (P.n i) w.1 ≠ 0) ∧
    ∀ i j : Fin P.M, ∀ p q : R3, P.IsEdge i j → P.edgeSegment i j = segment ℝ p q →
      ¬ ∃ t : ℝ, q - p = t • w.1}

end

end Hadwiger3D
end

section
open Set Metric MeasureTheory
open scoped ENNReal Topology Pointwise

namespace Hadwiger3D

noncomputable section

/-- Standard basis vector `eᵢ` in `R3 = EuclideanSpace ℝ (Fin 3)`. -/
def stdBasisVec (i : Fin 3) : R3 :=
  EuclideanSpace.single i (1 : ℝ)

lemma norm_stdBasisVec (i : Fin 3) : ‖stdBasisVec i‖ = 1 := by
  simp [stdBasisVec]

lemma inner_stdBasisVec (i : Fin 3) (x : R3) : inner ℝ (stdBasisVec i) x = x i := by
  simp [stdBasisVec, EuclideanSpace.inner_single_left]

lemma inner_stdBasisVec_right (x : R3) (i : Fin 3) : inner ℝ x (stdBasisVec i) = x i := by
  simp [stdBasisVec, EuclideanSpace.inner_single_right]

lemma orthonormal_stdBasisVec : Orthonormal ℝ stdBasisVec := by
  rw [orthonormal_iff_ite]
  intro i j
  simp [stdBasisVec, EuclideanSpace.inner_single_left]

/-- Induced map on the unit sphere `S²` from an orthogonal transformation `Q : R3 ≃ₗᵢ[ℝ] R3`. -/
def sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) : S2 → S2 :=
  fun u => ⟨Q u.1, by simp [mem_sphere_zero_iff_norm.mp u.2]⟩

@[simp]
lemma sphereMap_coe (Q : R3 ≃ₗᵢ[ℝ] R3) (u : S2) : (sphereMap Q u : R3) = Q u.1 := rfl

lemma continuous_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) : Continuous (sphereMap Q) :=
  Continuous.subtype_mk (Q.continuous.comp continuous_subtype_val) _

/-- `sphereMap Q` as a homeomorphism `S2 ≃ₜ S2`. -/
def sphereHomeomorph (Q : R3 ≃ₗᵢ[ℝ] R3) : S2 ≃ₜ S2 where
  toFun := sphereMap Q
  invFun := sphereMap Q.symm
  left_inv u := Subtype.ext (Q.symm_apply_apply u.1)
  right_inv u := Subtype.ext (Q.apply_symm_apply u.1)
  continuous_toFun := continuous_sphereMap Q
  continuous_invFun := continuous_sphereMap Q.symm

/-- `sphereMap Q` as a measurable equivalence `S2 ≃ᵐ S2`. -/
def sphereMeasurableEquiv (Q : R3 ≃ₗᵢ[ℝ] R3) : S2 ≃ᵐ S2 :=
  (sphereHomeomorph Q).toMeasurableEquiv

@[simp]
lemma coe_sphereMeasurableEquiv (Q : R3 ≃ₗᵢ[ℝ] R3) :
    ⇑(sphereMeasurableEquiv Q) = sphereMap Q := rfl

lemma toSphere_univ_R3 :
    (volume : Measure R3).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

lemma toSphere_preimage_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) {s : Set S2} (hs : MeasurableSet s) :
    (volume : Measure R3).toSphere (sphereMap Q ⁻¹' s) = (volume : Measure R3).toSphere s := by
  have hs' : MeasurableSet (sphereMap Q ⁻¹' s) := (continuous_sphereMap Q).measurable hs
  rw [Measure.toSphere_apply' _ hs', Measure.toSphere_apply' _ hs]
  congr 1
  have hpre :
      Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' (sphereMap Q ⁻¹' s)) =
        Q ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨r, hr, (sphereMap Q u).1, ⟨sphereMap Q u, hu, rfl⟩, ?_⟩
      simp [sphereMap, map_smul]
    · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, hEq⟩
      refine ⟨r, hr, (sphereMap Q.symm v).1, ⟨sphereMap Q.symm v, ?_, rfl⟩, ?_⟩
      · simpa [sphereMap] using hv
      · apply Q.injective
        simpa [sphereMap, map_smul] using hEq
  rw [hpre]
  exact Q.measurePreserving.measure_preimage_emb Q.toMeasurableEquiv.measurableEmbedding _

/-- `O(3)`-invariance of `σSphere`: every linear isometry equivalence of `ℝ³` preserves `σSphere`. -/
theorem sphereMap_measurePreserving (Q : R3 ≃ₗᵢ[ℝ] R3) :
    MeasurePreserving (sphereMap Q) σSphere σSphere := by
  refine ⟨(continuous_sphereMap Q).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_sphereMap Q).measurable hs]
  simp only [σSphere, Measure.smul_apply, smul_eq_mul]
  rw [toSphere_preimage_sphereMap Q hs]

theorem σSphere_preimage_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) (A : Set S2) :
    σSphere (sphereMap Q ⁻¹' A) = σSphere A :=
  (sphereMap_measurePreserving Q).measure_preimage_emb
    (sphereMeasurableEquiv Q).measurableEmbedding A

theorem integral_comp_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) (g : S2 → ℝ) :
    ∫ u : S2, g (sphereMap Q u) ∂σSphere = ∫ u : S2, g u ∂σSphere :=
  (sphereMap_measurePreserving Q).integral_comp
    (sphereMeasurableEquiv Q).measurableEmbedding g

theorem lintegral_comp_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) (g : S2 → ℝ≥0∞) :
    ∫⁻ u : S2, g (sphereMap Q u) ∂σSphere = ∫⁻ u : S2, g u ∂σSphere :=
  (sphereMap_measurePreserving Q).lintegral_comp_emb
    (sphereMeasurableEquiv Q).measurableEmbedding g

/-- Great circles have `σSphere`-measure zero. -/
theorem σSphere_greatCircle_eq_zero {n : R3} (hn : n ≠ 0) :
    σSphere {u : S2 | inner ℝ n u.1 = 0} = 0 := by
  unfold σSphere
  rw [Measure.smul_apply, smul_eq_mul]
  suffices h0 : (volume : Measure R3).toSphere {u : S2 | inner ℝ n u.1 = 0} = 0 by
    simp [h0]
  have hmeas : MeasurableSet {u : S2 | inner ℝ n u.1 = 0} :=
    isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const |>.measurableSet
  rw [Measure.toSphere_apply' _ hmeas]
  have hsub :
      Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' {u : S2 | inner ℝ n u.1 = 0}) ⊆
        (Perp n : Set R3) := by
    rintro x ⟨r, _, _, ⟨u, hu, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [inner_smul_right, hu, mul_zero]
  have hneTop : Perp n ≠ ⊤ := by
    intro htop
    have hmem : n ∈ Perp n := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
    exact hn (inner_self_eq_zero.mp hmem)
  have hvol0 : (volume : Measure R3) (Perp n : Set R3) = 0 :=
    Measure.addHaar_submodule volume (Perp n) hneTop
  rw [measure_mono_null hsub hvol0, mul_zero]

/-- Given an orthonormal triple `f : Fin 3 → R3`, construct `Q : R3 ≃ₗᵢ[ℝ] R3` mapping `eᵢ ↦ f i`. -/
def linearIsometryEquivOfOrthonormal {f : Fin 3 → R3} (hf : Orthonormal ℝ f) :
    R3 ≃ₗᵢ[ℝ] R3 :=
  let b : OrthonormalBasis (Fin 3) ℝ R3 :=
    (basisOfLinearIndependentOfCardEqFinrank hf.linearIndependent
      (by simp)).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hf)
  b.repr.symm

lemma linearIsometryEquivOfOrthonormal_apply {f : Fin 3 → R3} (hf : Orthonormal ℝ f) (i : Fin 3) :
    linearIsometryEquivOfOrthonormal hf (stdBasisVec i) = f i := by
  unfold linearIsometryEquivOfOrthonormal stdBasisVec
  dsimp only
  set b : OrthonormalBasis (Fin 3) ℝ R3 :=
    (basisOfLinearIndependentOfCardEqFinrank hf.linearIndependent
      (by simp)).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hf)
  have hbi : b i = f i := by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [← hbi]
  apply b.repr.injective
  rw [b.repr.apply_symm_apply]
  ext j
  simp

/-- Every unit vector `w ∈ ℝ³` admits an orthonormal pair `(e1, e2)` in `Perp w`. -/
lemma exists_orthonormalPair_in_perp {w : R3} (hw : ‖w‖ = 1) :
    ∃ e1 e2 : Perp w, IsOrthonormalPair e1 e2 := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    norm_num at hw
  have hdim : Module.finrank ℝ (Perp w) = 2 := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({w} : Set R3)) +
        Module.finrank ℝ (Perp w) = Module.finrank ℝ R3 :=
      Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w} : Set R3))
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({w} : Set R3)) = 1 :=
      finrank_span_singleton hw0
    have h3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    omega
  let b : OrthonormalBasis (Fin 2) ℝ (Perp w) :=
    (stdOrthonormalBasis ℝ (Perp w)).reindex (finCongr hdim)
  refine ⟨b 0, b 1, ?_, ?_, ?_⟩
  · exact b.orthonormal.1 0
  · exact b.orthonormal.1 1
  · exact b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)

/-- Orthonormality of `![e1.1, e2.1, w]` given `‖w‖ = 1` and an orthonormal pair `(e1, e2)` in `Perp w`. -/
lemma orthonormal_triple_of_perp {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) :
    Orthonormal ℝ ![e1.1, e2.1, w] := by
  rcases h with ⟨h1, h2, h12⟩
  have h1w : inner ℝ e1.1 w = 0 := by
    have := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp e1.2
    exact this
  have h2w : inner ℝ e2.1 w = 0 := by
    have := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp e2.2
    exact this
  have hw1 : inner ℝ w e1.1 = 0 := by rw [real_inner_comm, h1w]
  have hw2 : inner ℝ w e2.1 = 0 := by rw [real_inner_comm, h2w]
  have h12' : inner ℝ e1.1 e2.1 = 0 := h12
  have h21' : inner ℝ e2.1 e1.1 = 0 := by rw [real_inner_comm, h12']
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using h1
    · simpa using h2
    · simpa using hw
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- Construct `Q : R3 ≃ₗᵢ[ℝ] R3` mapping `(e₁, e₂, e₃) ↦ (e1.1, e2.1, w)`. -/
def linearIsometryEquivOfPerpPair {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) : R3 ≃ₗᵢ[ℝ] R3 :=
  linearIsometryEquivOfOrthonormal (orthonormal_triple_of_perp hw h)

lemma linearIsometryEquivOfPerpPair_e0 {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) :
    linearIsometryEquivOfPerpPair hw h (stdBasisVec 0) = e1.1 := by
  simpa [linearIsometryEquivOfPerpPair] using
    linearIsometryEquivOfOrthonormal_apply (orthonormal_triple_of_perp hw h) 0

lemma linearIsometryEquivOfPerpPair_e1 {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) :
    linearIsometryEquivOfPerpPair hw h (stdBasisVec 1) = e2.1 := by
  simpa [linearIsometryEquivOfPerpPair] using
    linearIsometryEquivOfOrthonormal_apply (orthonormal_triple_of_perp hw h) 1

lemma linearIsometryEquivOfPerpPair_e2 {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) :
    linearIsometryEquivOfPerpPair hw h (stdBasisVec 2) = w := by
  simpa [linearIsometryEquivOfPerpPair] using
    linearIsometryEquivOfOrthonormal_apply (orthonormal_triple_of_perp hw h) 2

/-- For any unit vector `u₀`, there exists `Q : R3 ≃ₗᵢ[ℝ] R3` sending `e₃ ↦ u₀`. -/
lemma exists_linearIsometryEquiv_e2 {u₀ : R3} (hu : ‖u₀‖ = 1) :
    ∃ Q : R3 ≃ₗᵢ[ℝ] R3, Q (stdBasisVec 2) = u₀ := by
  obtain ⟨e1, e2, h⟩ := exists_orthonormalPair_in_perp hu
  exact ⟨linearIsometryEquivOfPerpPair hu h, linearIsometryEquivOfPerpPair_e2 hu h⟩

/-- Norm of `uVec e1 e2 α` is `1` for an orthonormal pair `(e1, e2)` in `Perp w`. -/
lemma norm_uVec {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (α : ℝ) :
    ‖(uVec e1 e2 α : R3)‖ = 1 := by
  rcases h with ⟨h1, h2, h12⟩
  have hsq : ‖(uVec e1 e2 α : R3)‖ ^ 2 = 1 := by
    rw [uVec, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have he1 : ‖(e1 : R3)‖ = 1 := h1
    have he2 : ‖(e2 : R3)‖ = 1 := h2
    have hinner : inner ℝ (Real.cos α • (e1 : R3)) (Real.sin α • (e2 : R3)) = 0 := by
      rw [inner_smul_left, inner_smul_right]
      have : inner ℝ (e1 : R3) (e2 : R3) = 0 := h12
      simp [this]
    rw [he1, he2, mul_one, mul_one, hinner, sq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hnonneg : 0 ≤ ‖(uVec e1 e2 α : R3)‖ := norm_nonneg _
  nlinarith

/-- `uVec e1 e2 α` viewed as a point of `S2`. -/
def uVecS2 {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (α : ℝ) : S2 :=
  ⟨(uVec e1 e2 α : R3), mem_sphere_zero_iff_norm.mpr (norm_uVec h α)⟩

/-- Norm squared of the orthogonal projection `piW w d` for a unit vector `w`. -/
lemma norm_piW_sq {w : R3} (hw : ‖w‖ = 1) (d : R3) :
    ‖piW w d‖ ^ 2 = ‖d‖ ^ 2 - (inner ℝ w d) ^ 2 := by
  have horth : inner ℝ ((piW w d : Perp w) : R3) (inner ℝ w d • w) = 0 := by
    rw [inner_smul_right]
    have hmem : ((piW w d : Perp w) : R3) ∈ Perp w := (piW w d).2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
    simp [hmem]
  have hdecomp : d = ((piW w d : Perp w) : R3) + inner ℝ w d • w := by
    have hsub : d - ((piW w d : Perp w) : R3) ∈ (Perp w)ᗮ := by
      simp [piW]
    rw [Submodule.orthogonal_orthogonal] at hsub
    rw [Submodule.mem_span_singleton] at hsub
    rcases hsub with ⟨c, hc⟩
    have hc_eq : c = inner ℝ w d := by
      have h1 : inner ℝ w (d - ((piW w d : Perp w) : R3)) = inner ℝ w (c • w) := by rw [hc]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one] at h1
      have h2 : inner ℝ w ((piW w d : Perp w) : R3) = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (piW w d).2
      linarith
    rw [hc_eq] at hc
    rw [hc]
    abel
  have hsq : ‖d‖ ^ 2 = ‖((piW w d : Perp w) : R3)‖ ^ 2 + ‖inner ℝ w d • w‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, horth]
    ring
  rw [norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs] at hsq
  have hnorm_coe : ‖((piW w d : Perp w) : R3)‖ = ‖piW w d‖ := rfl
  rw [hnorm_coe] at hsq
  linarith

end

end Hadwiger3D
end

section
open Set Metric MeasureTheory
open scoped ENNReal Topology Pointwise

namespace Hadwiger3D

noncomputable section

/-- Spherical coordinates parameterization of the unit sphere `S² ⊂ ℝ³`. -/
def sphericalPt (ψ ϕ : ℝ) : R3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![Real.sin ψ * Real.cos ϕ, Real.sin ψ * Real.sin ϕ, Real.cos ψ]

@[simp]
lemma sphericalPt_zero (ψ ϕ : ℝ) : sphericalPt ψ ϕ 0 = Real.sin ψ * Real.cos ϕ := rfl

@[simp]
lemma sphericalPt_one (ψ ϕ : ℝ) : sphericalPt ψ ϕ 1 = Real.sin ψ * Real.sin ϕ := rfl

@[simp]
lemma sphericalPt_two (ψ ϕ : ℝ) : sphericalPt ψ ϕ 2 = Real.cos ψ := rfl

lemma norm_sphericalPt (ψ ϕ : ℝ) : ‖sphericalPt ψ ϕ‖ = 1 := by
  have hsq : ‖sphericalPt ψ ϕ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [sphericalPt_zero, sphericalPt_one, sphericalPt_two, Real.norm_eq_abs, sq_abs]
    have h1 := Real.sin_sq_add_cos_sq ϕ
    have h2 := Real.sin_sq_add_cos_sq ψ
    nlinarith
  have hnonneg : 0 ≤ ‖sphericalPt ψ ϕ‖ := norm_nonneg _
  nlinarith

/-- `sphericalPt ψ ϕ` as a point on `S2`. -/
def sphericalPtS2 (ψ ϕ : ℝ) : S2 :=
  ⟨sphericalPt ψ ϕ, mem_sphere_zero_iff_norm.mpr (norm_sphericalPt ψ ϕ)⟩

@[simp]
lemma sphericalPtS2_coe (ψ ϕ : ℝ) : (sphericalPtS2 ψ ϕ : R3) = sphericalPt ψ ϕ := rfl

lemma continuous_sphericalPt : Continuous (fun p : ℝ × ℝ => sphericalPt p.1 p.2) := by
  unfold sphericalPt
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
  · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
  · exact Real.continuous_cos.comp continuous_fst

lemma continuous_sphericalPtS2 : Continuous (fun p : ℝ × ℝ => sphericalPtS2 p.1 p.2) :=
  Continuous.subtype_mk continuous_sphericalPt _

/-- The 3D spherical coordinate map `(r, ψ, ϕ) ↦ (r sin ψ cos ϕ, r sin ψ sin ϕ, r cos ψ)`. -/
private def sph3D (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * Real.sin (x 1) * Real.cos (x 2),
    x 0 * Real.sin (x 1) * Real.sin (x 2),
    x 0 * Real.cos (x 1)]

/-- The open parameter box `(0, 1) × (0, π) × (0, 2π)`. -/
private def sphBox : Set (Fin 3 → ℝ) :=
  {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) Real.pi ∧
       x 2 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)}

/-- Jacobian matrix of `sph3D` at `x = ![r, ψ, ϕ]`. -/
private def sphJacMat (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sin (x 1) * Real.cos (x 2),
     x 0 * Real.cos (x 1) * Real.cos (x 2),
     -(x 0 * Real.sin (x 1) * Real.sin (x 2));
     Real.sin (x 1) * Real.sin (x 2),
     x 0 * Real.cos (x 1) * Real.sin (x 2),
     x 0 * Real.sin (x 1) * Real.cos (x 2);
     Real.cos (x 1),
     -(x 0 * Real.sin (x 1)),
     0]

private def sphJac (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (Matrix.toLin' (sphJacMat x)).toContinuousLinearMap

private lemma det_sphJac (x : Fin 3 → ℝ) : (sphJac x).det = x 0 ^ 2 * Real.sin (x 1) := by
  change LinearMap.det (Matrix.toLin' (sphJacMat x)) = x 0 ^ 2 * Real.sin (x 1)
  rw [LinearMap.det_toLin', sphJacMat, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val]
  have hfac :
      Real.sin (x 1) * Real.cos (x 2) * (x 0 * Real.cos (x 1) * Real.sin (x 2)) * 0 -
        Real.sin (x 1) * Real.cos (x 2) * (x 0 * Real.sin (x 1) * Real.cos (x 2)) *
          -(x 0 * Real.sin (x 1)) -
        x 0 * Real.cos (x 1) * Real.cos (x 2) * (Real.sin (x 1) * Real.sin (x 2)) * 0 +
        x 0 * Real.cos (x 1) * Real.cos (x 2) * (x 0 * Real.sin (x 1) * Real.cos (x 2)) *
          Real.cos (x 1) +
        -(x 0 * Real.sin (x 1) * Real.sin (x 2)) * (Real.sin (x 1) * Real.sin (x 2)) *
          -(x 0 * Real.sin (x 1)) -
        -(x 0 * Real.sin (x 1) * Real.sin (x 2)) * (x 0 * Real.cos (x 1) * Real.sin (x 2)) *
          Real.cos (x 1) =
      x 0 ^ 2 * Real.sin (x 1) *
        ((Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2) *
          (Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2)) := by
    ring
  rw [hfac, Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq]
  ring

private lemma hasFDerivAt_sph3D (x : Fin 3 → ℝ) : HasFDerivAt sph3D (sphJac x) x := by
  have hpi : sphJac x = ContinuousLinearMap.pi
      (fun i : Fin 3 => (ContinuousLinearMap.proj (R := ℝ) i).comp (sphJac x)) := by
    ext v i
    rfl
  rw [hpi, hasFDerivAt_pi]
  intro i
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
  have hp0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0) p0 x := p0.hasFDerivAt
  have hsin1 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.sin (y 1)) (Real.cos (x 1) • p1) x := by
    simpa [p1, Function.comp_def] using (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x p1.hasFDerivAt
  have hcos1 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.cos (y 1)) (-(Real.sin (x 1) • p1)) x := by
    simpa [p1, Function.comp_def] using
      (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x p1.hasFDerivAt
  have hsin2 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.sin (y 2)) (Real.cos (x 2) • p2) x := by
    simpa [p2, Function.comp_def] using (Real.hasDerivAt_sin (x 2)).comp_hasFDerivAt x p2.hasFDerivAt
  have hcos2 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.cos (y 2)) (-(Real.sin (x 2) • p2)) x := by
    simpa [p2, Function.comp_def] using
      (Real.hasDerivAt_cos (x 2)).comp_hasFDerivAt x p2.hasFDerivAt
  fin_cases i
  · show HasFDerivAt (fun y => sph3D y 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp (sphJac x)) x
    have h := (hp0.mul hsin1).mul hcos2
    have heq_f : (fun y : Fin 3 → ℝ => sph3D y 0) =
        ((fun y : Fin 3 → ℝ => y 0) * (fun y : Fin 3 → ℝ => Real.sin (y 1))) *
          (fun y : Fin 3 → ℝ => Real.cos (y 2)) := by
      ext y; simp [sph3D]
    have hf : (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp (sphJac x) =
        (((fun y : Fin 3 → ℝ => y 0) * (fun y : Fin 3 → ℝ => Real.sin (y 1))) x) •
            -(Real.sin (x 2) • p2) +
          Real.cos (x 2) • (x 0 • Real.cos (x 1) • p1 + Real.sin (x 1) • p0) := by
      ext v
      simp [sphJac, sphJacMat, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three, p0, p1, p2]
      ring
    rw [heq_f, hf]
    exact h
  · show HasFDerivAt (fun y => sph3D y 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp (sphJac x)) x
    have h := (hp0.mul hsin1).mul hsin2
    have heq_f : (fun y : Fin 3 → ℝ => sph3D y 1) =
        ((fun y : Fin 3 → ℝ => y 0) * (fun y : Fin 3 → ℝ => Real.sin (y 1))) *
          (fun y : Fin 3 → ℝ => Real.sin (y 2)) := by
      ext y; simp [sph3D]
    have hf : (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp (sphJac x) =
        (((fun y : Fin 3 → ℝ => y 0) * (fun y : Fin 3 → ℝ => Real.sin (y 1))) x) •
            (Real.cos (x 2) • p2) +
          Real.sin (x 2) • (x 0 • Real.cos (x 1) • p1 + Real.sin (x 1) • p0) := by
      ext v
      simp [sphJac, sphJacMat, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three, p0, p1, p2]
      ring
    rw [heq_f, hf]
    exact h
  · show HasFDerivAt (fun y => sph3D y 2)
      ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp (sphJac x)) x
    have h := hp0.mul hcos1
    have heq_f : (fun y : Fin 3 → ℝ => sph3D y 2) =
        (fun y : Fin 3 → ℝ => y 0) * (fun y : Fin 3 → ℝ => Real.cos (y 1)) := by
      ext y; simp [sph3D]
    have hf : (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp (sphJac x) =
        x 0 • -(Real.sin (x 1) • p1) + Real.cos (x 1) • p0 := by
      ext v
      simp [sphJac, sphJacMat, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three, p0, p1]
      ring
    rw [heq_f, hf]
    exact h

private lemma injOn_sph3D : Set.InjOn sph3D sphBox := by
  intro x hx y hy hxy
  rcases hx with ⟨hx0, hx1, hx2⟩
  rcases hy with ⟨hy0, hy1, hy2⟩
  have h0 : x 0 * Real.sin (x 1) * Real.cos (x 2) = y 0 * Real.sin (y 1) * Real.cos (y 2) :=
    congr_fun hxy 0
  have h1 : x 0 * Real.sin (x 1) * Real.sin (x 2) = y 0 * Real.sin (y 1) * Real.sin (y 2) :=
    congr_fun hxy 1
  have h2 : x 0 * Real.cos (x 1) = y 0 * Real.cos (y 1) :=
    congr_fun hxy 2
  have hr_sq : x 0 ^ 2 = y 0 ^ 2 := by
    have hsum : ∀ z : Fin 3 → ℝ,
        (z 0 * Real.sin (z 1) * Real.cos (z 2)) ^ 2 +
        (z 0 * Real.sin (z 1) * Real.sin (z 2)) ^ 2 +
        (z 0 * Real.cos (z 1)) ^ 2 = z 0 ^ 2 := fun z => by
      have h1 :
          (z 0 * Real.sin (z 1) * Real.cos (z 2)) ^ 2 +
          (z 0 * Real.sin (z 1) * Real.sin (z 2)) ^ 2 +
          (z 0 * Real.cos (z 1)) ^ 2 =
          z 0 ^ 2 * (Real.sin (z 1) ^ 2 * (Real.sin (z 2) ^ 2 + Real.cos (z 2) ^ 2) +
            Real.cos (z 1) ^ 2) := by ring
      rw [h1, Real.sin_sq_add_cos_sq, mul_one, Real.sin_sq_add_cos_sq, mul_one]
    rw [← hsum x, ← hsum y, h0, h1, h2]
  have hr : x 0 = y 0 := by nlinarith [hx0.1, hy0.1]
  have hcos1 : Real.cos (x 1) = Real.cos (y 1) := by
    rw [hr] at h2
    exact mul_left_cancel₀ hy0.1.ne' h2
  have hψ : x 1 = y 1 :=
    Real.injOn_cos ⟨hx1.1.le, hx1.2.le⟩ ⟨hy1.1.le, hy1.2.le⟩ hcos1
  have hsin1_pos : 0 < Real.sin (y 1) := Real.sin_pos_of_pos_of_lt_pi hy1.1 hy1.2
  have hfac_ne : y 0 * Real.sin (y 1) ≠ 0 := mul_ne_zero hy0.1.ne' hsin1_pos.ne'
  rw [hr, hψ] at h0 h1
  have hcos2 : Real.cos (x 2) = Real.cos (y 2) := mul_left_cancel₀ hfac_ne h0
  have hsin2 : Real.sin (x 2) = Real.sin (y 2) := mul_left_cancel₀ hfac_ne h1
  have hϕ : x 2 = y 2 := by
    by_cases hxle : x 2 ≤ Real.pi
    · have hsx : 0 ≤ Real.sin (x 2) := Real.sin_nonneg_of_nonneg_of_le_pi hx2.1.le hxle
      have hyle : y 2 ≤ Real.pi := by
        by_contra hgt
        push Not at hgt
        have hsy : Real.sin (y 2) < 0 := by
          have : 0 < Real.sin (y 2 - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hy2.2])
          rw [Real.sin_sub_pi] at this
          linarith
        linarith
      exact Real.injOn_cos ⟨hx2.1.le, hxle⟩ ⟨hy2.1.le, hyle⟩ hcos2
    · push Not at hxle
      have hsx : Real.sin (x 2) < 0 := by
        have : 0 < Real.sin (x 2 - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx2.2])
        rw [Real.sin_sub_pi] at this
        linarith
      have hygt : Real.pi < y 2 := by
        by_contra hle
        push Not at hle
        have hsy : 0 ≤ Real.sin (y 2) := Real.sin_nonneg_of_nonneg_of_le_pi hy2.1.le hle
        linarith
      have hcos' : Real.cos (2 * Real.pi - x 2) = Real.cos (2 * Real.pi - y 2) := by
        rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos2]
      have heq := Real.injOn_cos
        ⟨by linarith [hx2.2], by linarith⟩ ⟨by linarith [hy2.2], by linarith⟩ hcos'
      linarith
  ext i
  fin_cases i
  · exact hr
  · exact hψ
  · exact hϕ

private lemma arccos_lt_pi_of_neg_one_lt {t : ℝ} (ht : -1 < t) : Real.arccos t < Real.pi :=
  lt_of_le_of_ne (Real.arccos_le_pi t) (mt Real.arccos_eq_pi.mp (not_le.mpr ht))

/-- Every unit vector away from the closed half-plane `{v 1 = 0 ∧ 0 ≤ v 0}` lies in the open
spherical coordinates patch `(0, π) × (0, 2π)`. -/
private lemma exists_sphericalPt_of_not_cut {u : S2} (hcut : ¬ (u.1 1 = 0 ∧ 0 ≤ u.1 0)) :
    ∃ ψ ∈ Set.Ioo (0 : ℝ) Real.pi, ∃ ϕ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      sphericalPt ψ ϕ = u.1 := by
  have hnorm : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := by
    have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have h2 : ‖u.1‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hxy_pos : 0 < u.1 0 ^ 2 + u.1 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : u.1 0 = 0 := by nlinarith [sq_nonneg (u.1 0), sq_nonneg (u.1 1)]
    have h1 : u.1 1 = 0 := by nlinarith [sq_nonneg (u.1 0), sq_nonneg (u.1 1)]
    exact hcut ⟨h1, by linarith⟩
  have hz_lt : u.1 2 ^ 2 < 1 := by linarith
  have hz1 : -1 < u.1 2 := by nlinarith
  have hz2 : u.1 2 < 1 := by nlinarith
  set ψ : ℝ := Real.arccos (u.1 2)
  have hψ_mem : ψ ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨Real.arccos_pos.mpr hz2, arccos_lt_pi_of_neg_one_lt hz1⟩
  have hcosψ : Real.cos ψ = u.1 2 := Real.cos_arccos hz1.le hz2.le
  have hsinψ_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_mem.1 hψ_mem.2
  have hsinψ_sq : Real.sin ψ ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 := by
    have := Real.sin_sq_add_cos_sq ψ
    rw [hcosψ] at this
    linarith
  set a : ℝ := u.1 0 / Real.sin ψ
  set b : ℝ := u.1 1 / Real.sin ψ
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    field_simp [hsinψ_pos.ne']
    linarith
  have hab_cut : ¬ (b = 0 ∧ 0 ≤ a) := by
    rintro ⟨hb, ha⟩
    have hu1 : u.1 1 = 0 := by
      have : u.1 1 = b * Real.sin ψ := by dsimp [b]; field_simp [hsinψ_pos.ne']
      rw [hb, zero_mul] at this
      exact this
    have hu0 : 0 ≤ u.1 0 := by
      have : u.1 0 = a * Real.sin ψ := by dsimp [a]; field_simp [hsinψ_pos.ne']
      rw [this]
      exact mul_nonneg ha hsinψ_pos.le
    exact hcut ⟨hu1, hu0⟩
  have hϕ_ex : ∃ ϕ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), Real.cos ϕ = a ∧ Real.sin ϕ = b := by
    rcases lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
    · have ha_lt : a ^ 2 < 1 := by nlinarith [sq_pos_of_neg hb_neg]
      have ha1 : -1 < a := by nlinarith
      have ha2 : a < 1 := by nlinarith
      refine ⟨2 * Real.pi - Real.arccos a, ?_, ?_, ?_⟩
      · have h1 : 0 < Real.arccos a := Real.arccos_pos.mpr ha2
        have h2 : Real.arccos a < Real.pi := arccos_lt_pi_of_neg_one_lt ha1
        exact ⟨by linarith, by linarith⟩
      · rw [Real.cos_two_pi_sub, Real.cos_arccos ha1.le ha2.le]
      · rw [Real.sin_two_pi_sub, Real.sin_arccos]
        have hsq : 1 - a ^ 2 = b ^ 2 := by linarith
        rw [hsq, Real.sqrt_sq_eq_abs, abs_of_neg hb_neg, neg_neg]
    · have ha_sq : a ^ 2 = 1 := by rw [hb_zero] at hab; linarith
      have ha_neg : a < 0 := by
        by_contra hge
        push Not at hge
        exact hab_cut ⟨hb_zero, hge⟩
      have ha_eq : a = -1 := by nlinarith
      refine ⟨Real.pi, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
      · rw [Real.cos_pi, ha_eq]
      · rw [Real.sin_pi, hb_zero]
    · have ha_lt : a ^ 2 < 1 := by nlinarith [sq_pos_of_pos hb_pos]
      have ha1 : -1 < a := by nlinarith
      have ha2 : a < 1 := by nlinarith
      refine ⟨Real.arccos a, ?_, ?_, ?_⟩
      · have h1 : 0 < Real.arccos a := Real.arccos_pos.mpr ha2
        have h2 : Real.arccos a < Real.pi := arccos_lt_pi_of_neg_one_lt ha1
        exact ⟨h1, by linarith [Real.pi_pos]⟩
      · exact Real.cos_arccos ha1.le ha2.le
      · rw [Real.sin_arccos]
        have hsq : 1 - a ^ 2 = b ^ 2 := by linarith
        rw [hsq, Real.sqrt_sq hb_pos.le]
  rcases hϕ_ex with ⟨ϕ, hϕ_mem, hcosϕ, hsinϕ⟩
  refine ⟨ψ, hψ_mem, ϕ, hϕ_mem, ?_⟩
  ext i
  fin_cases i
  · simp [sphericalPt, hcosϕ, a, mul_div_cancel₀ _ hsinψ_pos.ne']
  · simp [sphericalPt, hsinϕ, b, mul_div_cancel₀ _ hsinψ_pos.ne']
  · simp [sphericalPt, hcosψ]

/-- The spherical-coordinate measure on `ℝ × ℝ` (variables `(ϕ, ψ)`) with density
`(sin ψ) / (4π)` on `(0, 2π) × (0, π)`. -/
def sphMeasure : Measure (ℝ × ℝ) :=
  ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
    (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))).withDensity
      (fun p => ENNReal.ofReal (Real.sin p.2 / (4 * Real.pi)))

/-- Map `(ϕ, ψ) ↦ sphericalPtS2 ψ ϕ` from `ℝ × ℝ` to `S2`. -/
def sphMap : ℝ × ℝ → S2 := fun p => sphericalPtS2 p.2 p.1

lemma continuous_sphMap : Continuous sphMap :=
  Continuous.subtype_mk (continuous_sphericalPt.comp continuous_swap) _

/-- Volume-preserving equivalence `(Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ)` sending `x ↦ (x 0, (x 2, x 1))`. -/
private def fin3ToProd : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((@MeasurableEquiv.finTwoArrow ℝ _).trans MeasurableEquiv.prodComm))

private lemma fin3ToProd_apply (x : Fin 3 → ℝ) :
    fin3ToProd x = (x 0, (x 2, x 1)) := by
  simp [fin3ToProd, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow]
  rfl

private lemma volume_preserving_fin3ToProd :
    MeasurePreserving fin3ToProd (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  unfold fin3ToProd
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h2 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((@MeasurableEquiv.finTwoArrow ℝ _).trans MeasurableEquiv.prodComm))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (MeasurePreserving.id volume).prod
      ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
        (volume_preserving_finTwoArrow ℝ))
  exact h2.comp h1

private lemma lintegral_sq_Ioo_zero_one :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (1 / 3) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal ((continuous_pow 2).intervalIntegrable 0 1).1]
  · rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)

/-- `sphMap` pushes `sphMeasure` forward to `σSphere`. -/
theorem measurePreserving_sphMap : MeasurePreserving sphMap sphMeasure σSphere := by
  refine ⟨continuous_sphMap.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply continuous_sphMap.measurable hA]
  unfold σSphere
  rw [Measure.smul_apply, smul_eq_mul, toSphere_univ_R3, Measure.toSphere_apply' _ hA,
    finrank_euclideanSpace_fin]
  -- Define the null cut set `N = {v : R3 | v 1 = 0 ∧ 0 ≤ v 0}`
  let N : Set R3 := {v : R3 | v 1 = 0 ∧ 0 ≤ v 0}
  have hN0 : (volume : Measure R3) N = 0 := by
    have hsub : N ⊆ (Perp (stdBasisVec 1) : Set R3) := by
      intro v hv
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right,
        inner_stdBasisVec]
      exact hv.1
    have hneTop : Perp (stdBasisVec 1) ≠ ⊤ := by
      intro htop
      have hmem : stdBasisVec 1 ∈ Perp (stdBasisVec 1) := htop ▸ Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_stdBasisVec] at hmem
      simp [stdBasisVec] at hmem
    exact measure_mono_null hsub (Measure.addHaar_submodule volume _ hneTop)
  -- Define `sA ⊆ sphBox` corresponding to `A`
  let sA : Set (Fin 3 → ℝ) := {x | x ∈ sphBox ∧ sphericalPtS2 (x 1) (x 2) ∈ A}
  have hsA_meas : MeasurableSet sA := by
    have hbox : MeasurableSet sphBox := by
      refine (measurableSet_Ioo.preimage (measurable_pi_apply (0 : Fin 3))).inter ?_
      exact (measurableSet_Ioo.preimage (measurable_pi_apply (1 : Fin 3))).inter
        (measurableSet_Ioo.preimage (measurable_pi_apply (2 : Fin 3)))
    have hproj12 : Measurable (fun x : Fin 3 → ℝ => (x 1, x 2)) :=
      (measurable_pi_apply (1 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3))
    have hmeas_pt : Measurable (fun x : Fin 3 → ℝ => sphericalPtS2 (x 1) (x 2)) := by
      have heq : (fun x : Fin 3 → ℝ => sphericalPtS2 (x 1) (x 2)) =
          (fun p : ℝ × ℝ => sphericalPtS2 p.1 p.2) ∘ (fun x : Fin 3 → ℝ => (x 1, x 2)) := rfl
      rw [heq]
      exact continuous_sphericalPtS2.measurable.comp hproj12
    exact hbox.inter (hmeas_pt hA)
  -- Identify the radial sector minus `N` with `toLp 2 '' (sph3D '' sA)`
  have hImg :
      (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' A)) \ N =
        WithLp.toLp 2 '' (sph3D '' sA) := by
    ext v
    constructor
    · rintro ⟨⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩, hvN⟩
      have hcut : ¬ (u.1 1 = 0 ∧ 0 ≤ u.1 0) := by
        rintro ⟨h1, h0⟩
        apply hvN
        refine ⟨?_, ?_⟩
        · simp [h1]
        · exact mul_nonneg hr.1.le h0
      obtain ⟨ψ, hψ, ϕ, hϕ, hpt⟩ := exists_sphericalPt_of_not_cut hcut
      refine ⟨sph3D ![r, ψ, ϕ], ⟨![r, ψ, ϕ], ⟨⟨hr, hψ, hϕ⟩, ?_⟩, rfl⟩, ?_⟩
      · have hS2 : sphericalPtS2 ψ ϕ = u := Subtype.ext hpt
        simpa [hS2] using hu
      · rw [← hpt]
        ext i
        fin_cases i <;> simp [sph3D, sphericalPt, mul_assoc]
    · rintro ⟨_, ⟨x, ⟨⟨hx0, hx1, hx2⟩, hxA⟩, rfl⟩, rfl⟩
      have hvec : WithLp.toLp 2 (sph3D x) = x 0 • (sphericalPtS2 (x 1) (x 2) : R3) := by
        ext i
        fin_cases i <;> simp [sph3D, sphericalPtS2, sphericalPt, mul_assoc]
      refine ⟨⟨x 0, hx0, (sphericalPtS2 (x 1) (x 2) : R3),
        ⟨sphericalPtS2 (x 1) (x 2), hxA, rfl⟩, hvec.symm⟩, ?_⟩
      rintro ⟨h1, h0⟩
      simp only [sph3D, Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h0
      have hsin1 : 0 < Real.sin (x 1) := Real.sin_pos_of_pos_of_lt_pi hx1.1 hx1.2
      have hsin2 : Real.sin (x 2) = 0 := by
        have hfac : x 0 * Real.sin (x 1) ≠ 0 := mul_ne_zero hx0.1.ne' hsin1.ne'
        exact (mul_eq_zero.mp h1).resolve_left hfac
      have hx2_eq : x 2 = Real.pi := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (Real.sin_pos_of_pos_of_lt_pi hx2.1 hlt).ne' hsin2
        · have : 0 < Real.sin (x 2 - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx2.2])
          rw [Real.sin_sub_pi] at this
          linarith
      rw [hx2_eq, Real.cos_pi] at h0
      nlinarith [mul_pos hx0.1 hsin1]
  have hvol_eq :
      (volume : Measure R3) (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' A)) =
        (volume : Measure (Fin 3 → ℝ)) (sph3D '' sA) := by
    rw [← measure_sdiff_null hN0, hImg]
    have hmp := (PiLp.volume_preserving_toLp (Fin 3))
    rw [← hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
    congr 1
    exact Set.preimage_image_eq _ (WithLp.equiv 2 (Fin 3 → ℝ)).symm.injective
  rw [hvol_eq]
  -- Apply 3D change of variables `lintegral_abs_det_fderiv_eq_addHaar_image`
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hsA_meas
    (fun x _ => (hasFDerivAt_sph3D x).hasFDerivWithinAt)
    (injOn_sph3D.mono (fun _ hx => hx.1))]
  -- Simplify Jacobian determinant on `sA`
  have hJac_eq :
      ∫⁻ x in sA, ENNReal.ofReal |(sphJac x).det| ∂volume =
        ∫⁻ x in sA, ENNReal.ofReal (x 0 ^ 2) * ENNReal.ofReal (Real.sin (x 1)) ∂volume := by
    refine setLIntegral_congr_fun hsA_meas (fun x hx => ?_)
    rw [det_sphJac]
    have hsin : 0 ≤ Real.sin (x 1) :=
      (Real.sin_pos_of_pos_of_lt_pi hx.1.2.1.1 hx.1.2.1.2).le
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hsin), ENNReal.ofReal_mul (sq_nonneg _)]
  rw [hJac_eq]
  -- Push forward from `Fin 3 → ℝ` to `ℝ × (ℝ × ℝ)` via `fin3ToProd`
  let B : Set (ℝ × ℝ) :=
    (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) Real.pi) ∩ sphMap ⁻¹' A
  have hB_meas : MeasurableSet B :=
    (measurableSet_Ioo.prod measurableSet_Ioo).inter (continuous_sphMap.measurable hA)
  have hsA_pre : sA = fin3ToProd ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ B) := by
    ext x
    simp only [sA, sphBox, B, sphMap, fin3ToProd_apply, Set.mem_preimage, Set.mem_prod,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [hsA_pre]
  have hlint_prod :
      ∫⁻ x in fin3ToProd ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ B),
        ENNReal.ofReal (x 0 ^ 2) * ENNReal.ofReal (Real.sin (x 1)) ∂volume =
      ∫⁻ q in Set.Ioo (0 : ℝ) 1 ×ˢ B,
        ENNReal.ofReal (q.1 ^ 2) * ENNReal.ofReal (Real.sin q.2.2)
          ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
    have := volume_preserving_fin3ToProd.setLIntegral_comp_preimage_emb
      fin3ToProd.measurableEmbedding
      (fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (q.1 ^ 2) * ENNReal.ofReal (Real.sin q.2.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ B)
    simpa [fin3ToProd_apply] using this
  rw [hlint_prod, ← Measure.prod_restrict]
  have hprod_mul := lintegral_prod_mul
    (μ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))
    (ν := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict B)
    (f := fun r : ℝ => ENNReal.ofReal (r ^ 2))
    (g := fun p : ℝ × ℝ => ENNReal.ofReal (Real.sin p.2))
    ((measurable_id.pow_const 2).ennreal_ofReal.aemeasurable)
    ((Real.continuous_sin.comp continuous_snd).measurable.ennreal_ofReal.aemeasurable)
  rw [hprod_mul, lintegral_sq_Ioo_zero_one]
  -- Combine constants `(4π)⁻¹ * (3 * (1/3)) = (4π)⁻¹`
  have h3 : ((3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 3) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [← mul_assoc ((3 : ℕ) : ℝ≥0∞), h3, one_mul]
  -- Rewrite RHS as `sphMeasure (sphMap ⁻¹' A)`
  unfold sphMeasure
  rw [withDensity_apply _ (continuous_sphMap.measurable hA)]
  rw [Measure.prod_restrict, Measure.restrict_restrict (continuous_sphMap.measurable hA)]
  have hB_eq : sphMap ⁻¹' A ∩ Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) Real.pi = B :=
    Set.inter_comm _ _
  rw [hB_eq, ← lintegral_const_mul]
  · refine setLIntegral_congr_fun hB_meas (fun p hp => ?_)
    have h4pi : 0 < 4 * Real.pi := by positivity
    have hsin : 0 ≤ Real.sin p.2 := (Real.sin_pos_of_pos_of_lt_pi hp.1.2.1 hp.1.2.2).le
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr h4pi.le),
      ENNReal.ofReal_inv_of_pos h4pi]
  · exact (Real.continuous_sin.comp continuous_snd).measurable.ennreal_ofReal

/-- Spherical coordinates `lintegral` formula on `S²`. -/
theorem lintegral_σSphere_eq_spherical {g : S2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u : S2, g u ∂σSphere =
      (ENNReal.ofReal (4 * Real.pi))⁻¹ *
        ∫⁻ ϕ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫⁻ ψ in Set.Ioo (0 : ℝ) Real.pi,
            g (sphericalPtS2 ψ ϕ) * ENNReal.ofReal (Real.sin ψ) := by
  rw [← measurePreserving_sphMap.map_eq, lintegral_map hg continuous_sphMap.measurable]
  unfold sphMeasure
  rw [lintegral_withDensity_eq_lintegral_mul]
  · rw [lintegral_prod]
    · rw [← lintegral_const_mul]
      · refine setLIntegral_congr_fun measurableSet_Ioo (fun ϕ _ => ?_)
        rw [← lintegral_const_mul]
        · refine setLIntegral_congr_fun measurableSet_Ioo (fun ψ hψ => ?_)
          have h4pi : 0 < 4 * Real.pi := by positivity
          have hsin : 0 ≤ Real.sin ψ := (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).le
          rw [Pi.mul_apply, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr h4pi.le),
            ENNReal.ofReal_inv_of_pos h4pi, sphMap]
          ring
        · exact ((hg.comp (continuous_sphericalPtS2.comp
            (continuous_id.prodMk continuous_const)).measurable).mul
            Real.continuous_sin.measurable.ennreal_ofReal)
      · exact Measurable.lintegral_prod_right'
          ((hg.comp continuous_sphMap.measurable).mul
            (Real.continuous_sin.comp continuous_snd).measurable.ennreal_ofReal)
    · exact (((Real.continuous_sin.comp continuous_snd).div_const (4 * Real.pi)).measurable.ennreal_ofReal.mul
        (hg.comp continuous_sphMap.measurable)).aemeasurable
  · exact ((Real.continuous_sin.comp continuous_snd).div_const (4 * Real.pi)).measurable.ennreal_ofReal
  · exact hg.comp continuous_sphMap.measurable

/-- Spherical coordinates Bochner integral formula on `S²` for integrable functions. -/
theorem integral_σSphere_eq_spherical {g : S2 → ℝ} (hg : Integrable g σSphere) :
    ∫ u : S2, g u ∂σSphere =
      (1 / (4 * Real.pi)) *
        ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..Real.pi,
            g (sphericalPtS2 ψ ϕ) * Real.sin ψ := by
  have hmap := measurePreserving_sphMap.map_eq
  rw [← hmap,
    integral_map continuous_sphMap.measurable.aemeasurable (hmap.symm ▸ hg.aestronglyMeasurable)]
  have hint_sph : Integrable (fun p : ℝ × ℝ => g (sphMap p)) sphMeasure := by
    change Integrable (g ∘ sphMap) sphMeasure
    exact (integrable_map_measure (hmap.symm ▸ hg.aestronglyMeasurable)
      continuous_sphMap.measurable.aemeasurable).mp (hmap.symm ▸ hg)
  have hdens_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.sin p.2 / (4 * Real.pi))) :=
    ((Real.continuous_sin.comp continuous_snd).div_const (4 * Real.pi)).measurable.ennreal_ofReal
  have hdens_lt : ∀ᵐ p ∂((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
      (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))),
      ENNReal.ofReal (Real.sin p.2 / (4 * Real.pi)) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [sphMeasure, integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt]
  have hint_prod :
      Integrable (fun p : ℝ × ℝ =>
        (ENNReal.ofReal (Real.sin p.2 / (4 * Real.pi))).toReal • g (sphMap p))
        ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) :=
    (integrable_withDensity_iff_integrable_smul' hdens_meas hdens_lt).mp hint_sph
  rw [integral_prod _ hint_prod]
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun ϕ _ => ?_)
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun ψ hψ => ?_)
  have h4pi : 0 ≤ 4 * Real.pi := by positivity
  have hsin : 0 ≤ Real.sin ψ := (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).le
  rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hsin h4pi), sphMap]
  ring

/-- Spherical coordinates Bochner integral formula on `S²` for continuous functions. -/
theorem integral_σSphere_eq_spherical_of_continuous {g : S2 → ℝ} (hg : Continuous g) :
    ∫ u : S2, g u ∂σSphere =
      (1 / (4 * Real.pi)) *
        ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..Real.pi,
            g (sphericalPtS2 ψ ϕ) * Real.sin ψ :=
  integral_σSphere_eq_spherical (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))

end

end Hadwiger3D
end

section
open Set Metric MeasureTheory
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

/-- Helper: `σSphere` measure of a zonal set `{u : S2 | u.1 2 ∈ I}` equals
`(1 / 2) * ∫⁻ ψ in (0, π) ∩ Real.cos ⁻¹' I, ENNReal.ofReal (Real.sin ψ)`. -/
lemma σSphere_zonal_eq {I : Set ℝ} (hI : MeasurableSet I) :
    σSphere {u : S2 | u.1 2 ∈ I} =
      ENNReal.ofReal (1 / 2) *
        ∫⁻ ψ in Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' I, ENNReal.ofReal (Real.sin ψ) := by
  let A : Set S2 := {u : S2 | u.1 2 ∈ I}
  have hA : MeasurableSet A :=
    hI.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val).measurable
  rw [← lintegral_indicator_one hA]
  change ∫⁻ u : S2, A.indicator (fun _ => (1 : ℝ≥0∞)) u ∂σSphere = _
  rw [lintegral_σSphere_eq_spherical (measurable_const.indicator hA)]
  have hinner : ∀ ϕ : ℝ,
      ∫⁻ ψ in Set.Ioo (0 : ℝ) Real.pi,
        A.indicator (fun _ => (1 : ℝ≥0∞)) (sphericalPtS2 ψ ϕ) * ENNReal.ofReal (Real.sin ψ) =
      ∫⁻ ψ in Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' I, ENNReal.ofReal (Real.sin ψ) := by
    intro ϕ
    rw [← lintegral_indicator (measurableSet_Ioo.inter (Real.continuous_cos.measurable hI))]
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1
    ext ψ
    by_cases hψ : ψ ∈ Set.Ioo (0 : ℝ) Real.pi
    · by_cases hcos : Real.cos ψ ∈ I
      · have hmem : sphericalPtS2 ψ ϕ ∈ A := by simpa [A] using hcos
        simp [hψ, hcos, hmem]
      · have hmem : sphericalPtS2 ψ ϕ ∉ A := by simpa [A] using hcos
        simp [hψ, hcos, hmem]
    · simp [hψ]
  simp_rw [hinner]
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
    mul_comm _ (ENNReal.ofReal (2 * Real.pi)), ← mul_assoc]
  congr 1
  have h4pi : 0 < 4 * Real.pi := by positivity
  rw [← ENNReal.ofReal_inv_of_pos h4pi, ← ENNReal.ofReal_mul (inv_nonneg.mpr h4pi.le)]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  norm_num

/-- Helper: `∫⁻ ψ in Ioo a b, ENNReal.ofReal (Real.sin ψ) = ENNReal.ofReal (Real.cos a - Real.cos b)`
for `0 ≤ a ≤ b ≤ π`. -/
lemma lintegral_sin_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    ∫⁻ ψ in Set.Ioo a b, ENNReal.ofReal (Real.sin ψ) =
      ENNReal.ofReal (Real.cos a - Real.cos b) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal (Real.continuous_sin.intervalIntegrable a b).1]
  · rw [← intervalIntegral.integral_of_le hab, integral_sin]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ψ hψ
    exact Real.sin_nonneg_of_nonneg_of_le_pi (le_trans ha hψ.1.le) (le_trans hψ.2 hb)

/-- Equation (2.2): Spherical cap measure on `S²`.
For `u₀ : S2` and `0 ≤ δ ≤ 2`, `σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} = ENNReal.ofReal (δ ^ 2 / 4)`. -/
theorem σSphere_cap_eq (u₀ : S2) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} = ENNReal.ofReal (δ ^ 2 / 4) := by
  have hu₀ : ‖u₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e2 hu₀
  rw [← σSphere_preimage_sphereMap Q]
  have hpre :
      sphereMap Q ⁻¹' {u : S2 | dist u.1 u₀.1 ≤ δ} =
        {u : S2 | u.1 2 ∈ Set.Ici (1 - δ ^ 2 / 2)} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sphereMap_coe, Set.mem_Ici]
    have hdist : dist (Q u.1) u₀.1 = ‖u.1 - stdBasisVec 2‖ := by
      rw [← hQ, dist_eq_norm, ← map_sub, Q.norm_map]
    rw [hdist]
    have hnorm_u : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hsq : ‖u.1 - stdBasisVec 2‖ ^ 2 = 2 - 2 * u.1 2 := by
      rw [norm_sub_sq_real, hnorm_u, norm_stdBasisVec, inner_stdBasisVec_right]
      ring
    constructor
    · intro hle
      have hle2 : ‖u.1 - stdBasisVec 2‖ ^ 2 ≤ δ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (u.1 - stdBasisVec 2)]) hle
      linarith
    · intro hge
      have hle2 : ‖u.1 - stdBasisVec 2‖ ^ 2 ≤ δ ^ 2 := by linarith
      nlinarith [norm_nonneg (u.1 - stdBasisVec 2)]
  rw [hpre, σSphere_zonal_eq measurableSet_Ici]
  set c : ℝ := 1 - δ ^ 2 / 2
  have hc1 : -1 ≤ c := by dsimp [c]; nlinarith
  have hc2 : c ≤ 1 := by dsimp [c]; nlinarith
  set a : ℝ := Real.arccos c
  have ha0 : 0 ≤ a := Real.arccos_nonneg c
  have hapi : a ≤ Real.pi := Real.arccos_le_pi c
  have hset :
      (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c : Set ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) a := by
    have hsub1 : Set.Ioo (0 : ℝ) a ⊆ Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c := by
      intro ψ hψ
      refine ⟨⟨hψ.1, lt_of_lt_of_le hψ.2 hapi⟩, ?_⟩
      rw [Set.mem_preimage, Set.mem_Ici, ← Real.cos_arccos hc1 hc2]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hψ.1.le, (lt_of_lt_of_le hψ.2 hapi).le⟩
        ⟨ha0, hapi⟩ hψ.2.le
    have hsub2 : Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c ⊆ Set.Ioc (0 : ℝ) a := by
      intro ψ hψ
      refine ⟨hψ.1.1, ?_⟩
      have hcos : Real.cos a ≤ Real.cos ψ := by
        rw [Real.cos_arccos hc1 hc2]
        exact hψ.2
      by_contra hgt
      push Not at hgt
      have hlt := Real.strictAntiOn_cos ⟨ha0, hapi⟩ ⟨hψ.1.1.le, hψ.1.2.le⟩ hgt
      linarith
    have hae1 : (Set.Ioo (0 : ℝ) a : Set ℝ) ≤ᵐ[volume]
        (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub1 hx)
    have hae2a : (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c : Set ℝ) ≤ᵐ[volume]
        (Set.Ioc (0 : ℝ) a : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub2 hx)
    have hae2 : (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c : Set ℝ) ≤ᵐ[volume]
        (Set.Ioo (0 : ℝ) a : Set ℝ) :=
      hae2a.trans Ioo_ae_eq_Ioc.symm.le
    exact hae2.antisymm hae1
  rw [Measure.restrict_congr_set hset, lintegral_sin_Ioo le_rfl ha0 hapi]
  rw [Real.cos_zero, Real.cos_arccos hc1 hc2]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  dsimp [c]
  ring

/-- Equatorial band measure on `S²`: for unit `v` and `0 ≤ ε ≤ 1`,
`σSphere {u : S2 | |inner ℝ v u.1| ≤ ε} = ENNReal.ofReal ε`. -/
theorem σSphere_band_eq {v : R3} (hv : ‖v‖ = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    σSphere {u : S2 | |inner ℝ v u.1| ≤ ε} = ENNReal.ofReal ε := by
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e2 hv
  rw [← σSphere_preimage_sphereMap Q]
  have hpre :
      sphereMap Q ⁻¹' {u : S2 | |inner ℝ v u.1| ≤ ε} =
        {u : S2 | u.1 2 ∈ Set.Icc (-ε) ε} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sphereMap_coe, Set.mem_Icc]
    have hinner : inner ℝ v (Q u.1) = u.1 2 := by
      rw [← hQ, Q.inner_map_map, inner_stdBasisVec]
    rw [hinner, abs_le]
  rw [hpre, σSphere_zonal_eq measurableSet_Icc]
  set a : ℝ := Real.arccos ε
  have ha0 : 0 ≤ a := Real.arccos_nonneg ε
  have ha_half : a ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hε0
  have ha_le : a ≤ Real.pi - a := by linarith
  have hpi_sub_le : Real.pi - a ≤ Real.pi := by linarith
  have hset :
      (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε : Set ℝ) =ᵐ[volume]
        Set.Ioo a (Real.pi - a) := by
    have hsub1 : Set.Ioo a (Real.pi - a) ⊆
        Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε := by
      intro ψ hψ
      have hψ0 : 0 < ψ := lt_of_le_of_lt ha0 hψ.1
      have hψpi : ψ < Real.pi := lt_of_lt_of_le hψ.2 hpi_sub_le
      refine ⟨⟨hψ0, hψpi⟩, ?_, ?_⟩
      · have h1 := Real.strictAntiOn_cos.antitoneOn ⟨hψ0.le, hψpi.le⟩
          ⟨by linarith, hpi_sub_le⟩ hψ.2.le
        rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1] at h1
        exact h1
      · have h2 := Real.strictAntiOn_cos.antitoneOn ⟨ha0, by linarith⟩
          ⟨hψ0.le, hψpi.le⟩ hψ.1.le
        rw [Real.cos_arccos (by linarith) hε1] at h2
        exact h2
    have hsub2 : Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε ⊆
        Set.Icc a (Real.pi - a) := by
      intro ψ hψ
      constructor
      · by_contra hlt
        push Not at hlt
        have := Real.strictAntiOn_cos ⟨hψ.1.1.le, hψ.1.2.le⟩ ⟨ha0, by linarith⟩ hlt
        rw [Real.cos_arccos (by linarith) hε1] at this
        linarith [hψ.2.2]
      · by_contra hgt
        push Not at hgt
        have := Real.strictAntiOn_cos ⟨by linarith, hpi_sub_le⟩ ⟨hψ.1.1.le, hψ.1.2.le⟩ hgt
        rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1] at this
        linarith [hψ.2.1]
    have hae1 : (Set.Ioo a (Real.pi - a) : Set ℝ) ≤ᵐ[volume]
        (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub1 hx)
    have hae2a : (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε : Set ℝ) ≤ᵐ[volume]
        (Set.Icc a (Real.pi - a) : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub2 hx)
    have hae2 : (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε : Set ℝ) ≤ᵐ[volume]
        (Set.Ioo a (Real.pi - a) : Set ℝ) :=
      hae2a.trans Ioo_ae_eq_Icc.symm.le
    exact hae2.antisymm hae1
  rw [Measure.restrict_congr_set hset, lintegral_sin_Ioo ha0 ha_le hpi_sub_le]
  rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  ring

/-- Mean absolute inner product on `S²`: for unit `v`, `∫ u : S2, |inner ℝ v u.1| ∂σSphere = 1 / 2`. -/
theorem integral_abs_inner_σSphere {v : R3} (hv : ‖v‖ = 1) :
    ∫ u : S2, |inner ℝ v u.1| ∂σSphere = 1 / 2 := by
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e2 hv
  rw [← integral_comp_sphereMap Q]
  have hsimp : (fun u : S2 => |inner ℝ v (sphereMap Q u).1|) = fun u : S2 => |u.1 2| := by
    ext u
    simp only [sphereMap_coe]
    rw [← hQ, Q.inner_map_map, inner_stdBasisVec]
  rw [hsimp]
  have hcont : Continuous (fun u : S2 => |u.1 2|) :=
    continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val)
  rw [integral_σSphere_eq_spherical_of_continuous hcont]
  have hinner : ∫ ψ in (0 : ℝ)..Real.pi, |Real.cos ψ| * Real.sin ψ = 1 := by
    have hcont_int : Continuous (fun ψ : ℝ => |Real.cos ψ| * Real.sin ψ) :=
      (continuous_abs.comp Real.continuous_cos).mul Real.continuous_sin
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_int.intervalIntegrable 0 (Real.pi / 2))
      (hcont_int.intervalIntegrable (Real.pi / 2) Real.pi)]
    have h1 : ∫ ψ in (0 : ℝ)..(Real.pi / 2), |Real.cos ψ| * Real.sin ψ = 1 / 2 := by
      have hcongr : Set.EqOn (fun ψ : ℝ => |Real.cos ψ| * Real.sin ψ)
          (fun ψ : ℝ => Real.cos ψ * Real.sin ψ) (Set.uIcc 0 (Real.pi / 2)) := by
        intro ψ hψ
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hψ
        dsimp only
        rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hψ.1], hψ.2⟩)]
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ ψ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * Real.cos t ^ 2)
            (Real.cos ψ * Real.sin ψ) ψ := by
        intro ψ _
        have h := ((Real.hasDerivAt_cos ψ).mul (Real.hasDerivAt_cos ψ)).const_mul (-(1 / 2 : ℝ))
        have hf : (fun t : ℝ => -(1 / 2 : ℝ) * ((Real.cos * Real.cos) t)) =
            (fun t : ℝ => -(1 / 2 : ℝ) * Real.cos t ^ 2) := by
          ext t; simp only [Pi.mul_apply]; ring
        have hdf : -(1 / 2 : ℝ) * (-Real.sin ψ * Real.cos ψ + Real.cos ψ * -Real.sin ψ) =
            Real.cos ψ * Real.sin ψ := by ring
        rwa [hf, hdf] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]
      simp [Real.cos_pi_div_two, Real.cos_zero]
    have h2 : ∫ ψ in (Real.pi / 2)..Real.pi, |Real.cos ψ| * Real.sin ψ = 1 / 2 := by
      have hcongr : Set.EqOn (fun ψ : ℝ => |Real.cos ψ| * Real.sin ψ)
          (fun ψ : ℝ => -(Real.cos ψ * Real.sin ψ)) (Set.uIcc (Real.pi / 2) Real.pi) := by
        intro ψ hψ
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)] at hψ
        have hcos_le : Real.cos ψ ≤ 0 := by
          have := Real.cos_nonneg_of_mem_Icc (x := Real.pi - ψ)
            ⟨by linarith [Real.pi_pos, hψ.2], by linarith [Real.pi_pos, hψ.1]⟩
          rw [Real.cos_pi_sub] at this
          linarith
        dsimp only
        rw [abs_of_nonpos hcos_le]
        ring
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ ψ ∈ Set.uIcc (Real.pi / 2) Real.pi,
          HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.cos t ^ 2)
            (-(Real.cos ψ * Real.sin ψ)) ψ := by
        intro ψ _
        have h := ((Real.hasDerivAt_cos ψ).mul (Real.hasDerivAt_cos ψ)).const_mul (1 / 2 : ℝ)
        have hf : (fun t : ℝ => (1 / 2 : ℝ) * ((Real.cos * Real.cos) t)) =
            (fun t : ℝ => (1 / 2 : ℝ) * Real.cos t ^ 2) := by
          ext t; simp only [Pi.mul_apply]; ring
        have hdf : (1 / 2 : ℝ) * (-Real.sin ψ * Real.cos ψ + Real.cos ψ * -Real.sin ψ) =
            -(Real.cos ψ * Real.sin ψ) := by ring
        rwa [hf, hdf] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.mul Real.continuous_sin).neg.intervalIntegrable _ _)]
      simp [Real.cos_pi_div_two, Real.cos_pi]
    linarith
  simp only [sphericalPtS2_coe, sphericalPt_two, hinner]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  norm_num

end

end Hadwiger3D
end

section
open Set Metric MeasureTheory
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

/-- Chosen orthonormal pair `(e1, e2)` in `Perp w.1` for each `w : S2`. -/
private def chosenPerpPair (w : S2) : Perp w.1 × Perp w.1 :=
  let h := exists_orthonormalPair_in_perp (mem_sphere_zero_iff_norm.mp w.2)
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private lemma chosenPerpPair_spec (w : S2) :
    IsOrthonormalPair (chosenPerpPair w).1 (chosenPerpPair w).2 :=
  Classical.choose_spec
    (Classical.choose_spec (exists_orthonormalPair_in_perp (mem_sphere_zero_iff_norm.mp w.2)))

/-- Great-circle average `M_f(w) = (1 / 2π) ∫_0^{2π} f(cos α e₁ + sin α e₂) dα` (Lemma 6.3). -/
def greatCircleAvg (f : S2 → ℝ) (w : S2) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ α in (0 : ℝ)..(2 * Real.pi), f (uVecS2 (chosenPerpPair_spec w) α)

private lemma exists_cos_sin_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ α₀ : ℝ, Real.cos α₀ = a ∧ Real.sin α₀ = b := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  by_cases hb : 0 ≤ b
  · refine ⟨Real.arccos a, Real.cos_arccos ha1 ha2, ?_⟩
    rw [Real.sin_arccos]
    have hsq : 1 - a ^ 2 = b ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq hb]
  · push Not at hb
    refine ⟨-Real.arccos a, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos ha1 ha2]
    · rw [Real.sin_neg, Real.sin_arccos]
      have hsq : 1 - a ^ 2 = b ^ 2 := by linarith
      rw [hsq, Real.sqrt_sq_eq_abs, abs_of_neg hb, neg_neg]

/-- Expansion of any vector in `Perp w.1` in an orthonormal pair `(e1, e2)`. -/
private lemma perp_eq_inner_smul_add {w : S2} {e1 e2 : Perp w.1}
    (h : IsOrthonormalPair e1 e2) (v : Perp w.1) :
    v = inner ℝ e1 v • e1 + inner ℝ e2 v • e2 := by
  have hw0 : w.1 ≠ 0 := by
    intro h0
    have hnorm : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hdim : Module.finrank ℝ (Perp w.1) = 2 := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) +
        Module.finrank ℝ (Perp w.1) = Module.finrank ℝ R3 :=
      Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set R3))
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) = 1 :=
      finrank_span_singleton hw0
    have h3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    omega
  have horth : Orthonormal ℝ ![e1, e2] := by
    rcases h with ⟨h1, h2, h12⟩
    have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, h12]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · simpa using h1
      · simpa using h2
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  let b : OrthonormalBasis (Fin 2) ℝ (Perp w.1) :=
    (basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent
      (by simp [hdim])).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using horth)
  have hb0 : b 0 = e1 := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hb1 : b 1 = e2 := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hsum := b.sum_repr' v
  rw [Fin.sum_univ_two, hb0, hb1] at hsum
  exact hsum.symm

/-- Two orthonormal pairs in `Perp w.1` yield the same `2π`-integral of `f ∘ uVec`. -/
private lemma integral_uVecS2_eq_of_orthonormalPair (f : S2 → ℝ) {w : S2}
    {e1 e2 e1' e2' : Perp w.1} (h : IsOrthonormalPair e1 e2) (h' : IsOrthonormalPair e1' e2') :
    ∫ α in (0 : ℝ)..(2 * Real.pi), f (uVecS2 h' α) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), f (uVecS2 h α) := by
  let a : ℝ := inner ℝ e1 e1'
  let b : ℝ := inner ℝ e2 e1'
  let c : ℝ := inner ℝ e1 e2'
  let d : ℝ := inner ℝ e2 e2'
  have he1' : e1' = a • e1 + b • e2 := perp_eq_inner_smul_add h e1'
  have he2' : e2' = c • e1 + d • e2 := perp_eq_inner_smul_add h e2'
  rcases h with ⟨h1, h2, h12⟩
  rcases h' with ⟨h1', h2', h12'⟩
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, h12]
  have h11 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have h22 : inner ℝ e2 e2 = 1 := by rw [real_inner_self_eq_norm_sq, h2, one_pow]
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hnorm : inner ℝ e1' e1' = 1 := by rw [real_inner_self_eq_norm_sq, h1', one_pow]
    conv_lhs at hnorm => rw [he1']
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h11, h22, h12, h21] at hnorm
    linarith
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    have hnorm : inner ℝ e2' e2' = 1 := by rw [real_inner_self_eq_norm_sq, h2', one_pow]
    conv_lhs at hnorm => rw [he2']
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h11, h22, h12, h21] at hnorm
    linarith
  have habcd : a * c + b * d = 0 := by
    have h0 : inner ℝ e1' e2' = 0 := h12'
    conv_lhs at h0 => rw [he1', he2']
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h11, h22, h12, h21] at h0
    linarith
  obtain ⟨α₀, hcos0, hsin0⟩ := exists_cos_sin_of_sq_add_sq_eq_one hab
  have hdet_sq : (a * d - b * c) ^ 2 = 1 := by
    have hid : (a * d - b * c) ^ 2 =
        (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 := by ring
    rw [hid, hab, hcd, habcd]
    ring
  have hdet : a * d - b * c = 1 ∨ a * d - b * c = -1 := by
    have : (a * d - b * c - 1) * (a * d - b * c + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with hpos | hneg
    · left; linarith
    · right; linarith
  let g : ℝ → ℝ := fun α => f (uVecS2 ⟨h1, h2, h12⟩ α)
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro α
    dsimp [g]
    congr 1
    apply Subtype.ext
    simp [uVecS2, uVec, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rcases hdet with hdet1 | hdetm1
  · have hsum : (c + b) ^ 2 + (d - a) ^ 2 = 0 := by
      have hid : (c + b) ^ 2 + (d - a) ^ 2 =
          (c ^ 2 + d ^ 2) + (a ^ 2 + b ^ 2) - 2 * (a * d - b * c) := by ring
      rw [hid, hcd, hab, hdet1]
      ring
    have hcb : c = -b := by
      have h0 : (c + b) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (d - a)]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp h0]
    have hda : d = a := by
      have h0 : (d - a) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (c + b)]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp h0]
    have hfun : (fun α => f (uVecS2 ⟨h1', h2', h12'⟩ α)) = fun α => g (α + α₀) := by
      ext α
      dsimp [g]
      congr 1
      apply Subtype.ext
      change (uVec e1' e2' α : R3) = (uVec e1 e2 (α + α₀) : R3)
      congr 1
      rw [uVec, uVec, he1', he2', hcb, hda, ← hcos0, ← hsin0,
        Real.cos_add, Real.sin_add]
      module
    rw [hfun, intervalIntegral.integral_comp_add_right]
    simpa [zero_add, add_comm] using hg_per.intervalIntegral_add_eq α₀ 0
  · have hsum : (c - b) ^ 2 + (d + a) ^ 2 = 0 := by
      have hid : (c - b) ^ 2 + (d + a) ^ 2 =
          (c ^ 2 + d ^ 2) + (a ^ 2 + b ^ 2) + 2 * (a * d - b * c) := by ring
      rw [hid, hcd, hab, hdetm1]
      ring
    have hcb : c = b := by
      have h0 : (c - b) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (d + a)]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp h0]
    have hda : d = -a := by
      have h0 : (d + a) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (c - b)]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp h0]
    have hfun : (fun α => f (uVecS2 ⟨h1', h2', h12'⟩ α)) = fun α => g (α₀ - α) := by
      ext α
      dsimp [g]
      congr 1
      apply Subtype.ext
      change (uVec e1' e2' α : R3) = (uVec e1 e2 (α₀ - α) : R3)
      congr 1
      rw [uVec, uVec, he1', he2', hcb, hda, ← hcos0, ← hsin0,
        Real.cos_sub, Real.sin_sub]
      module
    rw [hfun, intervalIntegral.integral_comp_sub_left]
    have hshift : α₀ - 2 * Real.pi + 2 * Real.pi = α₀ := by ring
    simpa [hshift, zero_add] using hg_per.intervalIntegral_add_eq (α₀ - 2 * Real.pi) 0

/-- `greatCircleAvg f w` is independent of the choice of orthonormal pair `(e1, e2)` in `Perp w.1`. -/
theorem greatCircleAvg_eq_of_orthonormalPair (f : S2 → ℝ) (w : S2)
    {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2) :
    greatCircleAvg f w =
      (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), f (uVecS2 h α) := by
  unfold greatCircleAvg
  congr 1
  exact integral_uVecS2_eq_of_orthonormalPair f h (chosenPerpPair_spec w)

/-- Equatorial band approximation `M_{f, ε}(w) = ε⁻¹ ∫_{S²} f(u) 1_{|⟨w, u⟩| ≤ ε} dσ̃(u)`. -/
private def bandAvg (f : S2 → ℝ) (ε : ℝ) (w : S2) : ℝ :=
  ε⁻¹ * ∫ u : S2,
    Set.indicator {u : S2 | |inner ℝ w.1 u.1| ≤ ε} f u ∂σSphere

private lemma bandAvg_measurable_and_integral {f : S2 → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Measurable (bandAvg f ε) ∧
      ∫ w : S2, bandAvg f ε w ∂σSphere = ∫ u : S2, f u ∂σSphere := by
  let S : Set (S2 × S2) := {p | |inner ℝ p.1.1 p.2.1| ≤ ε}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun p : S2 × S2 => |inner ℝ p.1.1 p.2.1|) :=
      continuous_abs.comp
        ((continuous_subtype_val.comp continuous_fst).inner
          (continuous_subtype_val.comp continuous_snd))
    exact isClosed_le hcont continuous_const |>.measurableSet
  let F : S2 × S2 → ℝ := S.indicator (fun p => f p.2)
  have hF_meas : Measurable F :=
    (hf.measurable.comp measurable_snd).indicator hS_meas
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hF_bound : ∀ p : S2 × S2, ‖F p‖ ≤ max C 0 := by
    intro p
    by_cases hp : p ∈ S
    · simp only [F, Set.indicator_of_mem hp]
      exact (hC p.2 (Set.mem_univ _)).trans (le_max_left _ _)
    · simp only [F, Set.indicator_of_notMem hp, norm_zero]
      exact le_max_right _ _
  have hF_int : Integrable F (σSphere.prod σSphere) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (max C 0)
      (Filter.Eventually.of_forall hF_bound)
  have hF_eq : ∀ w u : S2,
      F (w, u) = Set.indicator {u : S2 | |inner ℝ w.1 u.1| ≤ ε} f u := by
    intro w u
    by_cases h : |inner ℝ w.1 u.1| ≤ ε
    · simp [F, S, h]
    · simp [F, S, h]
  have hmeas : Measurable (bandAvg f ε) := by
    have h1 : StronglyMeasurable (fun w : S2 => ∫ u : S2, F (w, u) ∂σSphere) :=
      hF_meas.stronglyMeasurable.integral_prod_right'
    have h2 : bandAvg f ε = fun w : S2 => ε⁻¹ * ∫ u : S2, F (w, u) ∂σSphere := by
      ext w
      simp [bandAvg, hF_eq]
    rw [h2]
    exact measurable_const.mul h1.measurable
  have hint : ∫ w : S2, bandAvg f ε w ∂σSphere = ∫ u : S2, f u ∂σSphere := by
    have h1 : ∫ w : S2, bandAvg f ε w ∂σSphere =
        ε⁻¹ * ∫ w : S2, ∫ u : S2, F (w, u) ∂σSphere ∂σSphere := by
      simp_rw [bandAvg, ← hF_eq]
      rw [integral_const_mul]
    rw [h1, integral_integral_swap (f := fun w u => F (w, u)) hF_int]
    have hinner : ∀ u : S2, ∫ w : S2, F (w, u) ∂σSphere = ε * f u := by
      intro u
      let B : Set S2 := {w : S2 | |inner ℝ u.1 w.1| ≤ ε}
      have hB_meas : MeasurableSet B :=
        isClosed_le (continuous_abs.comp (continuous_const.inner continuous_subtype_val))
          continuous_const |>.measurableSet
      have hfun : (fun w : S2 => F (w, u)) = B.indicator (fun _ => f u) := by
        ext w
        have hcomm : inner ℝ w.1 u.1 = inner ℝ u.1 w.1 := real_inner_comm _ _
        by_cases h : |inner ℝ u.1 w.1| ≤ ε
        · simp [F, S, B, hcomm, h]
        · simp [F, S, B, hcomm, h]
      rw [hfun, integral_indicator_const _ hB_meas, smul_eq_mul]
      rw [Measure.real, σSphere_band_eq (mem_sphere_zero_iff_norm.mp u.2) hε0.le hε1,
        ENNReal.toReal_ofReal hε0.le]
    simp_rw [hinner]
    rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hε0.ne', one_mul]
  exact ⟨hmeas, hint⟩

private lemma bandAvg_bound {f : S2 → ℝ} {C : ℝ}
    (hC : ∀ u : S2, ‖f u‖ ≤ C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : S2) :
    ‖bandAvg f ε w‖ ≤ C := by
  unfold bandAvg
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε0)]
  let B : Set S2 := {u : S2 | |inner ℝ w.1 u.1| ≤ ε}
  have hB_meas : MeasurableSet B :=
    isClosed_le (continuous_abs.comp (continuous_const.inner continuous_subtype_val))
      continuous_const |>.measurableSet
  have hle : ‖∫ u : S2, B.indicator f u ∂σSphere‖ ≤ ε * C := by
    calc ‖∫ u : S2, B.indicator f u ∂σSphere‖
        ≤ ∫ u : S2, ‖B.indicator f u‖ ∂σSphere := norm_integral_le_integral_norm _
      _ ≤ ∫ u : S2, B.indicator (fun _ => C) u ∂σSphere := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_
            (Filter.Eventually.of_forall (fun u => ?_))
          · exact (integrable_const C).indicator hB_meas
          · by_cases hu : u ∈ B
            · simp only [Set.indicator_of_mem hu]
              exact hC u
            · simp [Set.indicator_of_notMem hu]
      _ = ε * C := by
          rw [integral_indicator_const _ hB_meas, smul_eq_mul, Measure.real,
            σSphere_band_eq (mem_sphere_zero_iff_norm.mp w.2) hε0.le hε1,
            ENNReal.toReal_ofReal hε0.le]
  calc ε⁻¹ * ‖∫ u : S2, B.indicator f u ∂σSphere‖
      ≤ ε⁻¹ * (ε * C) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε0.le)
    _ = C := by field_simp [hε0.ne']

/-- Helper: `∫ ψ in 0..π, (if |cos ψ| ≤ ε then 1 else 0) * sin ψ = 2 * ε`. -/
private lemma integral_band_sin {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∫ ψ in (0 : ℝ)..Real.pi,
      (if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ = 2 * ε := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  set a : ℝ := Real.arccos ε
  have ha0 : 0 ≤ a := Real.arccos_nonneg ε
  have ha_half : a ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hε0
  have ha_le : a ≤ Real.pi - a := by linarith
  have hpi_sub_le : Real.pi - a ≤ Real.pi := by linarith
  let S : Set ℝ := Set.Ioo (0 : ℝ) Real.pi ∩ {ψ | |Real.cos ψ| ≤ ε}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioo.inter
      (isClosed_le (continuous_abs.comp Real.continuous_cos) continuous_const).measurableSet
  have hind :
      ∫ ψ in Set.Ioo (0 : ℝ) Real.pi,
        (if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ =
      ∫ ψ in S, Real.sin ψ := by
    rw [← integral_indicator hS_meas, ← integral_indicator measurableSet_Ioo]
    congr 1
    ext ψ
    by_cases h1 : ψ ∈ Set.Ioo (0 : ℝ) Real.pi
    · by_cases h2 : |Real.cos ψ| ≤ ε
      · simp [S, h1, h2]
      · simp [S, h1, h2]
    · simp [S, h1]
  rw [hind]
  have hset : (S : Set ℝ) =ᵐ[volume] Set.Ioo a (Real.pi - a) := by
    have hsub1 : Set.Ioo a (Real.pi - a) ⊆ S := by
      intro ψ hψ
      have hψ0 : 0 < ψ := lt_of_le_of_lt ha0 hψ.1
      have hψpi : ψ < Real.pi := lt_of_lt_of_le hψ.2 hpi_sub_le
      refine ⟨⟨hψ0, hψpi⟩, Set.mem_ofPred_eq.mpr (abs_le.mpr ⟨?_, ?_⟩)⟩
      · have h1 := Real.strictAntiOn_cos.antitoneOn ⟨hψ0.le, hψpi.le⟩
          ⟨by linarith, hpi_sub_le⟩ hψ.2.le
        rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1] at h1
        exact h1
      · have h2 := Real.strictAntiOn_cos.antitoneOn ⟨ha0, by linarith⟩
          ⟨hψ0.le, hψpi.le⟩ hψ.1.le
        rw [Real.cos_arccos (by linarith) hε1] at h2
        exact h2
    have hsub2 : S ⊆ Set.Icc a (Real.pi - a) := by
      intro ψ hψ
      have habs := abs_le.mp (Set.mem_ofPred_eq.mp hψ.2)
      constructor
      · by_contra hlt
        push Not at hlt
        have := Real.strictAntiOn_cos ⟨hψ.1.1.le, hψ.1.2.le⟩ ⟨ha0, by linarith⟩ hlt
        rw [Real.cos_arccos (by linarith) hε1] at this
        linarith [habs.2]
      · by_contra hgt
        push Not at hgt
        have := Real.strictAntiOn_cos ⟨by linarith, hpi_sub_le⟩ ⟨hψ.1.1.le, hψ.1.2.le⟩ hgt
        rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1] at this
        linarith [habs.1]
    have hae1 : (Set.Ioo a (Real.pi - a) : Set ℝ) ≤ᵐ[volume] (S : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub1 hx)
    have hae2a : (S : Set ℝ) ≤ᵐ[volume] (Set.Icc a (Real.pi - a) : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub2 hx)
    exact (hae2a.trans Ioo_ae_eq_Icc.symm.le).antisymm hae1
  rw [Measure.restrict_congr_set hset, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha_le, integral_sin,
    Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1]
  ring

/-- Helper: action of `linearIsometryEquivOfPerpPair` on `sphericalPt ψ ϕ`. -/
private lemma linearIsometryEquivOfPerpPair_sphericalPt {w : R3} (hw : ‖w‖ = 1)
    {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (ψ ϕ : ℝ) :
    linearIsometryEquivOfPerpPair hw h (sphericalPt ψ ϕ) =
      Real.sin ψ • (uVec e1 e2 ϕ : R3) + Real.cos ψ • w := by
  have hdecomp : sphericalPt ψ ϕ =
      (Real.sin ψ * Real.cos ϕ) • stdBasisVec 0 +
      (Real.sin ψ * Real.sin ϕ) • stdBasisVec 1 +
      Real.cos ψ • stdBasisVec 2 := by
    ext i
    fin_cases i <;> simp [sphericalPt, stdBasisVec]
  rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul,
    linearIsometryEquivOfPerpPair_e0, linearIsometryEquivOfPerpPair_e1,
    linearIsometryEquivOfPerpPair_e2]
  simp only [uVec, Submodule.coe_add, Submodule.coe_smul, smul_add, smul_smul]

/-- Uniform convergence of `bandAvg f ε w` to `greatCircleAvg f w` as `ε → 0⁺`. -/
private lemma bandAvg_dist_le {f : S2 → ℝ} (hf : Continuous f)
    {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ)
    (hunif : ∀ x y : S2, dist x y < δ → |f x - f y| ≤ η)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεd : 2 * ε < δ) (w : S2) :
    |bandAvg f ε w - greatCircleAvg f w| ≤ η := by
  let e1 := (chosenPerpPair w).1
  let e2 := (chosenPerpPair w).2
  have hp : IsOrthonormalPair e1 e2 := chosenPerpPair_spec w
  have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  let Q := linearIsometryEquivOfPerpPair hw hp
  -- Express `bandAvg f ε w` in spherical coordinates rotated by `Q`
  have hband_sph :
      bandAvg f ε w =
        (1 / (4 * Real.pi * ε)) *
          ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
            ∫ ψ in (0 : ℝ)..Real.pi,
              (if |Real.cos ψ| ≤ ε then f (sphereMap Q (sphericalPtS2 ψ ϕ)) else 0) * Real.sin ψ := by
    unfold bandAvg
    rw [← integral_comp_sphereMap Q]
    let g : S2 → ℝ := fun u =>
      Set.indicator {u : S2 | |inner ℝ w.1 u.1| ≤ ε} f (sphereMap Q u)
    have hg_int : Integrable g σSphere := by
      have hB_meas : MeasurableSet {u : S2 | |inner ℝ w.1 u.1| ≤ ε} :=
        isClosed_le (continuous_abs.comp (continuous_const.inner continuous_subtype_val))
          continuous_const |>.measurableSet
      have hmeas : Measurable g :=
        (hf.measurable.indicator hB_meas).comp (continuous_sphereMap Q).measurable
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
      refine Integrable.of_bound hmeas.aestronglyMeasurable (max C 0)
        (Filter.Eventually.of_forall (fun u => ?_))
      dsimp [g]
      by_cases hu : sphereMap Q u ∈ {u : S2 | |inner ℝ w.1 u.1| ≤ ε}
      · simp only [Set.indicator_of_mem hu]
        exact (hC _ (Set.mem_univ _)).trans (le_max_left _ _)
      · simp only [Set.indicator_of_notMem hu, abs_zero]
        exact le_max_right C 0
    change ε⁻¹ * ∫ u : S2, g u ∂σSphere = _
    rw [integral_σSphere_eq_spherical hg_int, ← mul_assoc]
    congr 1
    · field_simp [hε0.ne', Real.pi_pos.ne']
    · refine intervalIntegral.integral_congr (fun ϕ _ => ?_)
      refine intervalIntegral.integral_congr (fun ψ _ => ?_)
      dsimp [g]
      have hinner : inner ℝ w.1 (Q (sphericalPt ψ ϕ)) = Real.cos ψ := by
        rw [← linearIsometryEquivOfPerpPair_e2 hw hp, Q.inner_map_map, inner_stdBasisVec]
        exact sphericalPt_two ψ ϕ
      by_cases h : |Real.cos ψ| ≤ ε
      · have hmem : sphereMap Q (sphericalPtS2 ψ ϕ) ∈ {u : S2 | |inner ℝ w.1 u.1| ≤ ε} := by
          simpa [sphereMap_coe, hinner] using h
        simp [Set.indicator_of_mem hmem, h]
      · have hmem : sphereMap Q (sphericalPtS2 ψ ϕ) ∉ {u : S2 | |inner ℝ w.1 u.1| ≤ ε} := by
          simpa [sphereMap_coe, hinner] using h
        simp [Set.indicator_of_notMem hmem, h]
  -- Express `greatCircleAvg f w` in the same double integral form
  have hgc_sph :
      greatCircleAvg f w =
        (1 / (4 * Real.pi * ε)) *
          ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
            ∫ ψ in (0 : ℝ)..Real.pi,
              (if |Real.cos ψ| ≤ ε then f (uVecS2 hp ϕ) else 0) * Real.sin ψ := by
    unfold greatCircleAvg
    have hinner : ∀ ϕ : ℝ,
        ∫ ψ in (0 : ℝ)..Real.pi,
          (if |Real.cos ψ| ≤ ε then f (uVecS2 hp ϕ) else 0) * Real.sin ψ =
        (2 * ε) * f (uVecS2 hp ϕ) := by
      intro ϕ
      have heq :
          (fun ψ : ℝ => (if |Real.cos ψ| ≤ ε then f (uVecS2 hp ϕ) else 0) * Real.sin ψ) =
          fun ψ : ℝ => f (uVecS2 hp ϕ) * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ) := by
        ext ψ
        split_ifs <;> ring
      rw [heq, intervalIntegral.integral_const_mul, integral_band_sin hε0.le hε1]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc]
    congr 1
    field_simp [hε0.ne', Real.pi_pos.ne']
    norm_num
  rw [hband_sph, hgc_sph, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (4 * Real.pi * ε))]
  -- Bound the difference of double integrals
  let A_fn : ℝ → ℝ → ℝ := fun ϕ ψ =>
    (if |Real.cos ψ| ≤ ε then f (sphereMap Q (sphericalPtS2 ψ ϕ)) else 0) * Real.sin ψ
  let B_fn : ℝ → ℝ → ℝ := fun ϕ ψ =>
    (if |Real.cos ψ| ≤ ε then f (uVecS2 hp ϕ) else 0) * Real.sin ψ
  have hIntA_ψ : ∀ ϕ : ℝ, IntervalIntegrable (A_fn ϕ) volume 0 Real.pi := by
    intro ϕ
    have hmeas : Measurable (A_fn ϕ) := by
      have h1 : Measurable (fun ψ : ℝ => f (sphereMap Q (sphericalPtS2 ψ ϕ))) := by
        have heq : (fun ψ : ℝ => f (sphereMap Q (sphericalPtS2 ψ ϕ))) =
            (f ∘ sphereMap Q ∘ (fun p : ℝ × ℝ => sphericalPtS2 p.1 p.2)) ∘
              (fun ψ : ℝ => (ψ, ϕ)) := rfl
        rw [heq]
        exact ((hf.comp ((continuous_sphereMap Q).comp continuous_sphericalPtS2)).measurable).comp
          (measurable_id.prodMk measurable_const)
      have hS : MeasurableSet {ψ : ℝ | |Real.cos ψ| ≤ ε} :=
        (isClosed_le (continuous_abs.comp Real.continuous_cos) continuous_const).measurableSet
      exact (h1.piecewise hS measurable_const).mul Real.continuous_sin.measurable
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hmeas.aestronglyMeasurable (max C 0)
      (Filter.Eventually.of_forall (fun ψ => ?_))
    dsimp [A_fn]
    rw [abs_mul]
    have hsin1 : |Real.sin ψ| ≤ 1 := Real.abs_sin_le_one ψ
    split_ifs
    · calc |f (sphereMap Q (sphericalPtS2 ψ ϕ))| * |Real.sin ψ|
          ≤ max C 0 * 1 := mul_le_mul ((hC _ (Set.mem_univ _)).trans (le_max_left _ _))
            hsin1 (abs_nonneg _) (le_max_right _ _)
        _ = max C 0 := mul_one _
    · simp
  have hIntB_ψ : ∀ ϕ : ℝ, IntervalIntegrable (B_fn ϕ) volume 0 Real.pi := by
    intro ϕ
    have hmeas : Measurable (B_fn ϕ) := by
      have hS : MeasurableSet {ψ : ℝ | |Real.cos ψ| ≤ ε} :=
        (isClosed_le (continuous_abs.comp Real.continuous_cos) continuous_const).measurableSet
      exact (measurable_const.piecewise hS measurable_const).mul Real.continuous_sin.measurable
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hmeas.aestronglyMeasurable |f (uVecS2 hp ϕ)|
      (Filter.Eventually.of_forall (fun ψ => ?_))
    dsimp [B_fn]
    rw [abs_mul]
    split_ifs
    · calc |f (uVecS2 hp ϕ)| * |Real.sin ψ| ≤ |f (uVecS2 hp ϕ)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ψ) (abs_nonneg _)
        _ = |f (uVecS2 hp ϕ)| := mul_one _
    · simp
  -- Integrability in ϕ
  have hIntA_ϕ : IntervalIntegrable (fun ϕ => ∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) volume 0 (2 * Real.pi) := by
    have hcont : Continuous (fun p : ℝ × ℝ => f (sphereMap Q (sphericalPtS2 p.2 p.1))) := by
      have heq : (fun p : ℝ × ℝ => f (sphereMap Q (sphericalPtS2 p.2 p.1))) =
          (f ∘ sphereMap Q) ∘ sphMap := rfl
      rw [heq]
      exact (hf.comp (continuous_sphereMap Q)).comp continuous_sphMap
    have hS : MeasurableSet {p : ℝ × ℝ | |Real.cos p.2| ≤ ε} :=
      (isClosed_le (continuous_abs.comp (Real.continuous_cos.comp continuous_snd))
        continuous_const).measurableSet
    have hmeas : Measurable (fun p : ℝ × ℝ => A_fn p.1 p.2) :=
      (hcont.measurable.piecewise hS measurable_const).mul
        (Real.continuous_sin.comp continuous_snd).measurable
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    have hmeas_ϕ : Measurable (fun ϕ : ℝ => ∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) := by
      simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      exact hmeas.stronglyMeasurable.integral_prod_right'.measurable
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hmeas_ϕ.aestronglyMeasurable (Real.pi * max C 0)
      (Filter.Eventually.of_forall (fun ϕ => ?_))
    rw [Real.norm_eq_abs]
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) Real.pi_pos.le (f := A_fn ϕ)
    refine hle.trans ?_
    have hbound : ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi, |A_fn ϕ ψ| ≤ max C 0 := by
      intro ψ _
      dsimp [A_fn]
      rw [abs_mul]
      split_ifs
      · calc |f (sphereMap Q (sphericalPtS2 ψ ϕ))| * |Real.sin ψ|
            ≤ max C 0 * 1 := mul_le_mul ((hC _ (Set.mem_univ _)).trans (le_max_left _ _))
              (Real.abs_sin_le_one ψ) (abs_nonneg _) (le_max_right _ _)
          _ = max C 0 := mul_one _
      · simp
    calc ∫ ψ in (0 : ℝ)..Real.pi, |A_fn ϕ ψ|
        ≤ ∫ _ in (0 : ℝ)..Real.pi, max C 0 :=
          intervalIntegral.integral_mono_on Real.pi_pos.le (hIntA_ψ ϕ).abs
            intervalIntegrable_const hbound
      _ = Real.pi * max C 0 := by simp [smul_eq_mul]
  have hIntB_ϕ : IntervalIntegrable (fun ϕ => ∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ) volume 0 (2 * Real.pi) := by
    have heq : (fun ϕ => ∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ) =
        fun ϕ => (2 * ε) * f (uVecS2 hp ϕ) := by
      ext ϕ
      have h1 : B_fn ϕ = fun ψ => f (uVecS2 hp ϕ) * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ) := by
        ext ψ; dsimp [B_fn]; split_ifs <;> ring
      rw [h1, intervalIntegral.integral_const_mul, integral_band_sin hε0.le hε1]; ring
    rw [heq]
    have hcont_u : Continuous (fun ϕ : ℝ => uVecS2 hp ϕ) := by
      refine Continuous.subtype_mk ?_ _
      change Continuous (fun ϕ : ℝ => Real.cos ϕ • (e1 : R3) + Real.sin ϕ • (e2 : R3))
      exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    exact (continuous_const.mul (hf.comp hcont_u)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hIntA_ϕ hIntB_ϕ]
  -- Pointwise bound on the inner integral difference for each ϕ
  have hinner_diff : ∀ ϕ : ℝ,
      |(∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) - (∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ)| ≤
        (2 * ε) * η := by
    intro ϕ
    rw [← intervalIntegral.integral_sub (hIntA_ψ ϕ) (hIntB_ψ ϕ)]
    refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
    have hpt : ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi,
        |A_fn ϕ ψ - B_fn ϕ ψ| ≤
          η * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ) := by
      intro ψ hψ
      have hsin0 : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 hψ.2
      dsimp [A_fn, B_fn]
      by_cases hcos : |Real.cos ψ| ≤ ε
      · simp only [if_pos hcos, one_mul, ← sub_mul, abs_mul, abs_of_nonneg hsin0]
        -- Distance bound: `dist (Q (sphericalPt ψ ϕ)) (uVec e1 e2 ϕ) < δ`
        have hdist : dist (sphereMap Q (sphericalPtS2 ψ ϕ)) (uVecS2 hp ϕ) < δ := by
          change ‖Q (sphericalPt ψ ϕ) - (uVec e1 e2 ϕ : R3)‖ < δ
          rw [linearIsometryEquivOfPerpPair_sphericalPt hw hp ψ ϕ]
          have hsub :
              Real.sin ψ • (uVec e1 e2 ϕ : R3) + Real.cos ψ • w.1 - (uVec e1 e2 ϕ : R3) =
                (Real.sin ψ - 1) • (uVec e1 e2 ϕ : R3) + Real.cos ψ • w.1 := by
            rw [sub_smul, one_smul]; abel
          rw [hsub]
          have horth : inner ℝ ((Real.sin ψ - 1) • (uVec e1 e2 ϕ : R3)) (Real.cos ψ • w.1) = 0 := by
            rw [inner_smul_left, inner_smul_right]
            have hmem : (uVec e1 e2 ϕ : R3) ∈ Perp w.1 := (uVec e1 e2 ϕ).2
            rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
            simp [hmem]
          have hsq :
              ‖(Real.sin ψ - 1) • (uVec e1 e2 ϕ : R3) + Real.cos ψ • w.1‖ ^ 2 ≤ 2 * ε ^ 2 := by
            rw [norm_add_sq_real, horth, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              norm_uVec hp ϕ, hw, mul_one, mul_one, sq_abs, sq_abs]
            have hsc : Real.sin ψ ^ 2 + Real.cos ψ ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
            have hsin1 : Real.sin ψ ≤ 1 := Real.sin_le_one ψ
            have hcos_sq : Real.cos ψ ^ 2 ≤ ε ^ 2 := by
              rw [← sq_abs (Real.cos ψ)]
              exact sq_le_sq' (by linarith [abs_nonneg (Real.cos ψ)]) hcos
            nlinarith
          have hnonneg : 0 ≤ ‖(Real.sin ψ - 1) • (uVec e1 e2 ϕ : R3) + Real.cos ψ • w.1‖ :=
            norm_nonneg _
          nlinarith
        have hdiff : |f (sphereMap Q (sphericalPtS2 ψ ϕ)) - f (uVecS2 hp ϕ)| ≤ η :=
          hunif _ _ hdist
        exact mul_le_mul_of_nonneg_right hdiff hsin0
      · simp [hcos]
    have hIntRHS : IntervalIntegrable
        (fun ψ => η * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ))
        volume 0 Real.pi := by
      have hS : MeasurableSet {ψ : ℝ | |Real.cos ψ| ≤ ε} :=
        (isClosed_le (continuous_abs.comp Real.continuous_cos) continuous_const).measurableSet
      have hmeas : Measurable (fun ψ : ℝ =>
          η * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ)) :=
        measurable_const.mul ((measurable_const.piecewise hS measurable_const).mul
          Real.continuous_sin.measurable)
      rw [intervalIntegrable_iff]
      have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) Real.pi)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound hmeas.aestronglyMeasurable η
        (Filter.Eventually.of_forall (fun ψ => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hη, abs_mul]
      split_ifs
      · simp only [abs_one, one_mul]
        calc η * |Real.sin ψ| ≤ η * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ψ) hη
          _ = η := mul_one _
      · simp [hη]
    calc ∫ ψ in (0 : ℝ)..Real.pi, |A_fn ϕ ψ - B_fn ϕ ψ|
        ≤ ∫ ψ in (0 : ℝ)..Real.pi,
            η * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ) :=
          intervalIntegral.integral_mono_on Real.pi_pos.le ((hIntA_ψ ϕ).sub (hIntB_ψ ϕ)).abs
            hIntRHS hpt
      _ = η * (2 * ε) := by
          rw [intervalIntegral.integral_const_mul, integral_band_sin hε0.le hε1]
      _ = (2 * ε) * η := mul_comm _ _
  have houter :
      |∫ ϕ in (0 : ℝ)..(2 * Real.pi),
        ((∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) - (∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ))| ≤
        (2 * Real.pi) * ((2 * ε) * η) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans ?_
    calc ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
            |(∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) - (∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ)|
        ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 * ε) * η :=
          intervalIntegral.integral_mono_on (by positivity) (hIntA_ϕ.sub hIntB_ϕ).abs
            intervalIntegrable_const (fun ϕ _ => hinner_diff ϕ)
      _ = (2 * Real.pi) * ((2 * ε) * η) := by simp [smul_eq_mul]; ring
  calc (1 / (4 * Real.pi * ε)) *
        |∫ ϕ in (0 : ℝ)..(2 * Real.pi),
          ((∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) - (∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ))|
      ≤ (1 / (4 * Real.pi * ε)) * ((2 * Real.pi) * ((2 * ε) * η)) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
    _ = η := by field_simp [hε0.ne', Real.pi_pos.ne']; ring

/-- Lemma 6.3: For continuous `f : S2 → ℝ`, `greatCircleAvg f` is measurable, integrable, and
satisfies `∫ w : S2, greatCircleAvg f w ∂σSphere = ∫ u : S2, f u ∂σSphere`. -/
theorem greatCircleAvg_measurable_and_integral {f : S2 → ℝ} (hf : Continuous f) :
    Measurable (greatCircleAvg f) ∧
      Integrable (greatCircleAvg f) σSphere ∧
      ∫ w : S2, greatCircleAvg f w ∂σSphere = ∫ u : S2, f u ∂σSphere := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_le : ∀ n, ε n ≤ 1 := fun n => by
    dsimp [ε]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    convert h.comp (Filter.tendsto_add_atTop_nat 1) using 1
    ext n
    dsimp [ε]
    push_cast
    ring
  have hmeas_n : ∀ n, Measurable (bandAvg f (ε n)) := fun n =>
    (bandAvg_measurable_and_integral hf (hε_pos n) (hε_le n)).1
  have hint_n : ∀ n, ∫ w : S2, bandAvg f (ε n) w ∂σSphere = ∫ u : S2, f u ∂σSphere := fun n =>
    (bandAvg_measurable_and_integral hf (hε_pos n) (hε_le n)).2
  have hunif : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  have htendsto : ∀ w : S2,
      Filter.Tendsto (fun n => bandAvg f (ε n) w) Filter.atTop (𝓝 (greatCircleAvg f w)) := by
    intro w
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp hunif (η / 2) (half_pos hη)
    have hev : ∀ᶠ n in Filter.atTop, ε n < δ / 2 :=
      hε_tendsto.eventually (Iio_mem_nhds (half_pos hδ))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hle := bandAvg_dist_le hf (half_pos hη).le hδ
      (fun x y hxy => (hδ_unif hxy).le) (hε_pos n) (hε_le n) (by linarith [hN n hn]) w
    linarith
  have hmeas : Measurable (greatCircleAvg f) :=
    measurable_of_tendsto_metrizable hmeas_n (tendsto_pi_nhds.mpr htendsto)
  obtain ⟨C0, hC0⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let C : ℝ := max C0 0
  have hC_bound : ∀ u : S2, ‖f u‖ ≤ C := fun u => (hC0 u (Set.mem_univ _)).trans (le_max_left _ _)
  have hbound_n : ∀ n, ∀ᵐ w ∂σSphere, ‖bandAvg f (ε n) w‖ ≤ C := fun n =>
    Filter.Eventually.of_forall (fun w => bandAvg_bound hC_bound (hε_pos n) (hε_le n) w)
  have hbound_lim : ∀ w : S2, ‖greatCircleAvg f w‖ ≤ C := fun w =>
    le_of_tendsto (htendsto w).norm
      (Filter.Eventually.of_forall (fun n => bandAvg_bound hC_bound (hε_pos n) (hε_le n) w))
  have hint_gc : Integrable (greatCircleAvg f) σSphere :=
    Integrable.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall hbound_lim)
  have hlim_int : Filter.Tendsto (fun n => ∫ w : S2, bandAvg f (ε n) w ∂σSphere) Filter.atTop
      (𝓝 (∫ w : S2, greatCircleAvg f w ∂σSphere)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hmeas_n n).aestronglyMeasurable) (integrable_const C) hbound_n
      (Filter.Eventually.of_forall htendsto)
  have hconst_int : Filter.Tendsto (fun n => ∫ w : S2, bandAvg f (ε n) w ∂σSphere) Filter.atTop
      (𝓝 (∫ u : S2, f u ∂σSphere)) := by
    simp_rw [hint_n]
    exact tendsto_const_nhds
  exact ⟨hmeas, hint_gc, tendsto_nhds_unique hlim_int hconst_int⟩

theorem greatCircleAvg_measurable {f : S2 → ℝ} (hf : Continuous f) :
    Measurable (greatCircleAvg f) :=
  (greatCircleAvg_measurable_and_integral hf).1

theorem greatCircleAvg_integrable {f : S2 → ℝ} (hf : Continuous f) :
    Integrable (greatCircleAvg f) σSphere :=
  (greatCircleAvg_measurable_and_integral hf).2.1

theorem greatCircleAvg_integral {f : S2 → ℝ} (hf : Continuous f) :
    ∫ w : S2, greatCircleAvg f w ∂σSphere = ∫ u : S2, f u ∂σSphere :=
  (greatCircleAvg_measurable_and_integral hf).2.2

end

end Hadwiger3D
end

section
open Set Metric Topology
open scoped Pointwise

namespace Hadwiger3D.SegmentFreeAux

noncomputable section

section NormedHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lemma 2.11(i): Half-open segment from a point in `C` to an interior point lies in `interior C`. -/
lemma convex_interior_segment_mem {C : Set E} (hconv : Convex ℝ C)
    {p x : E} (hp : p ∈ interior C) (hx : x ∈ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior C := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp ⊢
  rcases hp with ⟨r, hr, hball⟩
  refine ⟨t * r, mul_pos ht0 hr, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let z : E := p + t⁻¹ • (y - ((1 - t) • x + t • p))
  have hz_ball : z ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - p = t⁻¹ • (y - ((1 - t) • x + t • p)) := by simp [z]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    calc
      t⁻¹ * ‖y - ((1 - t) • x + t • p)‖ < t⁻¹ * (t * r) :=
        mul_lt_mul_of_pos_left hy (inv_pos.mpr ht0)
      _ = r := by field_simp
  have hzC : z ∈ C := hball hz_ball
  have hy_eq : y = (1 - t) • x + t • z := by
    simp only [z, smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rw [hy_eq]
  exact hconv hx hzC (sub_nonneg.mpr ht1) ht0.le (by ring)

/-- Lemma 2.11(ii): A closed convex set with nonempty interior equals `closure (interior C)`. -/
lemma closure_interior_eq_of_convex {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hne : (interior C).Nonempty) : closure (interior C) = C := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset hclosed
  · intro x hx
    rcases hne with ⟨p, hp⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, ht0, ht1, htε⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * ‖p - x‖ < ε := by
      refine ⟨min 1 (ε / (2 * (‖p - x‖ + 1))), ?_, min_le_left _ _, ?_⟩
      · exact lt_min zero_lt_one (div_pos hε (by positivity))
      · have hle : min 1 (ε / (2 * (‖p - x‖ + 1))) ≤ ε / (2 * (‖p - x‖ + 1)) := min_le_right _ _
        have hpos : (0 : ℝ) < 2 * (‖p - x‖ + 1) := by positivity
        calc
          min 1 (ε / (2 * (‖p - x‖ + 1))) * ‖p - x‖
              ≤ (ε / (2 * (‖p - x‖ + 1))) * ‖p - x‖ :=
                mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ < (ε / (2 * (‖p - x‖ + 1))) * (2 * (‖p - x‖ + 1)) := by
                apply mul_lt_mul_of_pos_left _ (div_pos hε hpos)
                linarith [norm_nonneg (p - x)]
          _ = ε := by field_simp
    refine ⟨(1 - t) • x + t • p, convex_interior_segment_mem hconv hp hx ht0 ht1, ?_⟩
    rw [dist_eq_norm]
    have hdiff : x - ((1 - t) • x + t • p) = (-t) • (p - x) := by module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
    exact htε

/-- Frontier of a closed set is `C \ interior C`. -/
lemma frontier_eq_diff_interior_of_isClosed {X : Type*} [TopologicalSpace X] {C : Set X}
    (hclosed : IsClosed C) : frontier C = C \ interior C := by
  rw [frontier, hclosed.closure_eq]

omit [NormedSpace ℝ E] in
/-- A set containing `0` in its interior contains some positive closed ball around `0`. -/
lemma exists_closedBall_subset_of_zero_mem_interior {C : Set E} (h0 : (0 : E) ∈ interior C) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : E) r ⊆ C := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
  rcases h0 with ⟨r, hr, hball⟩
  refine ⟨r / 2, half_pos hr, Subset.trans ?_ hball⟩
  exact Metric.closedBall_subset_ball (half_lt_self hr)

/-- A set containing `0` in its interior is absorbent. -/
lemma absorbent_of_zero_mem_interior {C : Set E} (h0 : (0 : E) ∈ interior C) :
    Absorbent ℝ C :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)

/-- Nonemptiness of the gauge-defining set `{t > 0 | x ∈ t • C}` when `0 ∈ interior C`. -/
lemma gauge_set_nonempty_of_zero_mem_interior {C : Set E} (h0 : (0 : E) ∈ interior C) (x : E) :
    {t : ℝ | 0 < t ∧ x ∈ t • C}.Nonempty := by
  rcases exists_closedBall_subset_of_zero_mem_interior h0 with ⟨r, hr, hball⟩
  have hpos : 0 < (‖x‖ + 1) / r := div_pos (by positivity) hr
  refine ⟨(‖x‖ + 1) / r, hpos, ((‖x‖ + 1) / r)⁻¹ • x, hball ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos)]
    have h1 : ‖x‖ ≤ ‖x‖ + 1 := le_add_of_nonneg_right zero_le_one
    rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < ‖x‖ + 1)]
    nlinarith
  · dsimp only
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- `C` containing a closed ball around `0` implies `gauge C x ≤ ‖x‖ / r`. -/
lemma gauge_le_div_of_closedBall_subset {C : Set E} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : E) r ⊆ C) (x : E) :
    gauge C x ≤ ‖x‖ / r := by
  by_cases hx : x = 0
  · subst hx
    simp [gauge_zero]
  · have hpos : 0 < ‖x‖ / r := div_pos (norm_pos_iff.mpr hx) hr
    refine gauge_le_of_mem hpos.le ?_
    refine ⟨(‖x‖ / r)⁻¹ • x, ?_, ?_⟩
    · apply hball
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos)]
      have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      field_simp
      exact le_rfl
    · dsimp only
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- `C ⊆ closedBall 0 R` with `0 ∈ interior C` implies `‖x‖ / R ≤ gauge C x`. -/
lemma div_le_gauge_of_subset_closedBall {C : Set E} {R : ℝ} (hR : 0 < R)
    (h0 : (0 : E) ∈ interior C) (hsub : C ⊆ Metric.closedBall (0 : E) R) (x : E) :
    ‖x‖ / R ≤ gauge C x := by
  have hne := gauge_set_nonempty_of_zero_mem_interior h0 x
  refine le_csInf hne ?_
  rintro t ⟨ht, y, hyC, rfl⟩
  have hyR : ‖y‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hyC
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, div_le_iff₀ hR]
  exact mul_le_mul_of_nonneg_left hyR ht.le

/-- Positivity of `gauge C x` for `x ≠ 0` when `C` is compact and `0 ∈ interior C`. -/
lemma gauge_pos_of_ne_zero {C : Set E} (hcomp : IsCompact C) (h0 : (0 : E) ∈ interior C)
    {x : E} (hx : x ≠ 0) : 0 < gauge C x := by
  rcases hcomp.isBounded.subset_closedBall (0 : E) with ⟨R, hsub⟩
  let R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub' : C ⊆ Metric.closedBall (0 : E) R' :=
    hsub.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  have hlb := div_le_gauge_of_subset_closedBall hR' h0 hsub' x
  exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hx) hR') hlb

/-- Continuity of `gauge C` when `C` is convex with `0 ∈ interior C`. -/
lemma gauge_continuous_of_zero_mem_interior {C : Set E} (hconv : Convex ℝ C)
    (h0 : (0 : E) ∈ interior C) : Continuous (gauge C) := by
  rcases exists_closedBall_subset_of_zero_mem_interior h0 with ⟨r, hr, hball⟩
  have habs := absorbent_of_zero_mem_interior h0
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε * r, mul_pos hε hr, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have hxy : gauge C x - gauge C y ≤ gauge C (x - y) := by
    have h1 : gauge C x = gauge C ((x - y) + y) := by simp
    rw [h1]
    linarith [gauge_add_le hconv habs (x - y) y]
  have hyx : gauge C y - gauge C x ≤ gauge C (y - x) := by
    have h1 : gauge C y = gauge C ((y - x) + x) := by simp
    rw [h1]
    linarith [gauge_add_le hconv habs (y - x) x]
  have h1 : gauge C (x - y) ≤ ‖x - y‖ / r := gauge_le_div_of_closedBall_subset hr hball (x - y)
  have h2 : gauge C (y - x) ≤ ‖y - x‖ / r := gauge_le_div_of_closedBall_subset hr hball (y - x)
  rw [norm_sub_rev] at h2
  rw [dist_eq_norm, norm_sub_rev] at hy
  have hdiv : ‖x - y‖ / r < ε := (div_lt_iff₀ hr).mpr hy
  rw [abs_lt]
  constructor <;> linarith

/-- If `gauge C x < r` (`r > 0`) for convex `C` with `0 ∈ interior C`, then `r⁻¹ • x ∈ C`. -/
lemma inv_smul_mem_of_gauge_lt {C : Set E} (hconv : Convex ℝ C) (h0 : (0 : E) ∈ interior C)
    {x : E} {r : ℝ} (hr : 0 < r) (hlt : gauge C x < r) : r⁻¹ • x ∈ C := by
  have hne := gauge_set_nonempty_of_zero_mem_interior h0 x
  obtain ⟨t, ⟨ht, y, hyC, rfl⟩, htr⟩ := exists_lt_of_csInf_lt hne hlt
  have h0C : (0 : E) ∈ C := interior_subset h0
  have hcomb : r⁻¹ • (t • y) = (t / r) • y + (1 - t / r) • (0 : E) := by
    simp [smul_smul, div_eq_inv_mul]
  rw [hcomb]
  exact hconv hyC h0C (div_nonneg ht.le hr.le)
    (sub_nonneg.mpr ((div_le_one hr).mpr htr.le)) (by ring)

/-- Characterization `x ∈ C ↔ gauge C x ≤ 1` for closed convex `C` with `0 ∈ interior C`. -/
lemma mem_iff_gauge_le_one {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (h0 : (0 : E) ∈ interior C) (x : E) : x ∈ C ↔ gauge C x ≤ 1 := by
  constructor
  · exact gauge_le_one_of_mem
  · intro hle
    have hseq : ∀ n : ℕ, ((1 : ℝ) + 1 / ((n : ℝ) + 1))⁻¹ • x ∈ C := by
      intro n
      have hpos : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
      have ht : gauge C x < 1 + 1 / ((n : ℝ) + 1) := by
        have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      exact inv_smul_mem_of_gauge_lt hconv h0 hpos ht
    have htend : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) + 1 / ((n : ℝ) + 1))⁻¹ • x)
        Filter.atTop (𝓝 x) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) + 1 / ((n : ℝ) + 1))⁻¹)
          Filter.atTop (𝓝 (1 : ℝ)) := by
        have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
            Filter.atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hadd := hinv.const_add (1 : ℝ)
        simpa using hadd.inv₀ (by norm_num)
      simpa using h1.smul_const x
    exact hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hseq)

/-- Characterization `x ∈ interior C ↔ gauge C x < 1` for closed convex `C` with `0 ∈ interior C`. -/
lemma mem_interior_iff_gauge_lt_one {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (h0 : (0 : E) ∈ interior C) (x : E) : x ∈ interior C ↔ gauge C x < 1 := by
  constructor
  · intro hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    rcases hx with ⟨r, hr, hball⟩
    by_cases hx0 : x = 0
    · subst hx0; simp [gauge_zero]
    · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let ε : ℝ := r / (2 * ‖x‖)
      have hε : 0 < ε := div_pos hr (by positivity)
      have hmem : (1 + ε) • x ∈ C := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have : (1 + ε) • x - x = ε • x := by module
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        dsimp [ε]
        field_simp
        linarith
      have hle : gauge C ((1 + ε) • x) ≤ 1 := gauge_le_one_of_mem hmem
      rw [gauge_smul_of_nonneg (by linarith), smul_eq_mul] at hle
      have hg_nonneg : 0 ≤ gauge C x := gauge_nonneg x
      nlinarith
  · intro hlt
    have hopen : IsOpen {y : E | gauge C y < 1} :=
      isOpen_lt (gauge_continuous_of_zero_mem_interior hconv h0) continuous_const
    have hsub : {y : E | gauge C y < 1} ⊆ C := fun y hy =>
      (mem_iff_gauge_le_one hclosed hconv h0 y).mpr (le_of_lt hy)
    exact interior_maximal hsub hopen hlt

/-- Characterization `x ∈ frontier C ↔ gauge C x = 1` for closed convex `C` with `0 ∈ interior C`. -/
lemma mem_frontier_iff_gauge_eq_one {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (h0 : (0 : E) ∈ interior C) (x : E) : x ∈ frontier C ↔ gauge C x = 1 := by
  rw [frontier_eq_diff_interior_of_isClosed hclosed, mem_sdiff,
    mem_iff_gauge_le_one hclosed hconv h0, mem_interior_iff_gauge_lt_one hclosed hconv h0]
  constructor
  · rintro ⟨hle, hnotlt⟩; linarith
  · intro heq; exact ⟨heq.le, by linarith⟩

/-- For compact convex `C` with `0 ∈ interior C` and `u ≠ 0`, `(gauge C u)⁻¹ • u ∈ frontier C`. -/
lemma gauge_inv_smul_mem_frontier {C : Set E} (hcomp : IsCompact C) (hconv : Convex ℝ C)
    (h0 : (0 : E) ∈ interior C) {u : E} (hu : u ≠ 0) :
    (gauge C u)⁻¹ • u ∈ frontier C := by
  have hpos : 0 < gauge C u := gauge_pos_of_ne_zero hcomp h0 hu
  rw [mem_frontier_iff_gauge_eq_one hcomp.isClosed hconv h0,
    gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul, inv_mul_cancel₀ hpos.ne']

end NormedHelpers

section R3Helpers

/-- Lemma 2.12(ii): Supporting unit normal at every boundary point of a convex body in `ℝ³`. -/
lemma exists_supporting_normal_of_frontier {K : Set R3} (hK : IsConvexBody K)
    {x₀ : R3} (hx₀ : x₀ ∈ frontier K) :
    ∃ n : S2, ∀ x ∈ K, inner ℝ n.1 x ≤ inner ℝ n.1 x₀ := by
  rcases hK with ⟨hcomp, hconv, hne⟩
  have hx₀_not_int : x₀ ∉ interior K := by
    rw [frontier_eq_diff_interior_of_isClosed hcomp.isClosed] at hx₀
    exact hx₀.2
  obtain ⟨f, hsep⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hx₀_not_int
  let v : R3 := (InnerProductSpace.toDual ℝ R3).symm f
  have hv_apply : ∀ y : R3, f y = inner ℝ v y := by
    intro y
    rw [← (InnerProductSpace.toDual ℝ R3).apply_symm_apply f]
    rfl
  have hv_ne : v ≠ 0 := by
    intro hv0
    rcases hne with ⟨p, hp⟩
    have hlt := hsep p hp
    rw [hv_apply, hv_apply, hv0, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl _ hlt
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let n : R3 := ‖v‖⁻¹ • v
  have hn_norm : ‖n‖ = 1 := by
    simp [n, norm_smul, inv_mul_cancel₀ hnv.ne']
  refine ⟨⟨n, by simpa [Metric.mem_sphere, dist_zero_right] using hn_norm⟩, ?_⟩
  have hle_int : ∀ y ∈ interior K, inner ℝ n y ≤ inner ℝ n x₀ := by
    intro y hy
    have hlt := hsep y hy
    rw [hv_apply, hv_apply] at hlt
    simp only [n, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hnv.le)
  have hclosed_le : IsClosed {y : R3 | inner ℝ n y ≤ inner ℝ n x₀} :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  intro x hx
  have hx_cl : x ∈ closure (interior K) := by
    rwa [closure_interior_eq_of_convex hcomp.isClosed hconv hne]
  exact closure_minimal hle_int hclosed_le hx_cl

/-- `supportFn K n` equals `inner ℝ n x₀` if `x₀ ∈ K` maximizes `inner ℝ n` on `K`. -/
lemma supportFn_eq_of_max {K : Set R3} {n x₀ : R3} (hx₀ : x₀ ∈ K)
    (hmax : ∀ x ∈ K, inner ℝ n x ≤ inner ℝ n x₀) :
    supportFn K n = inner ℝ n x₀ := by
  unfold supportFn
  apply le_antisymm
  · refine csSup_le ⟨inner ℝ x₀ n, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [real_inner_comm n x]
    exact hmax x hx
  · refine le_csSup ?_ ⟨x₀, hx₀, real_inner_comm n x₀⟩
    refine ⟨inner ℝ n x₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [real_inner_comm n x]
    exact hmax x hx

/-- For compact `K` with `0 ∈ interior K` and `n ≠ 0`, `0 < supportFn K n`. -/
lemma supportFn_pos_of_zero_mem_interior {K : Set R3} (hcomp : IsCompact K)
    (h0 : (0 : R3) ∈ interior K) {n : R3} (hn : n ≠ 0) :
    0 < supportFn K n := by
  rcases exists_closedBall_subset_of_zero_mem_interior h0 with ⟨r, hr, hball⟩
  let x : R3 := (r / ‖n‖) • n
  have hxK : x ∈ K := by
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr (norm_pos_iff.mpr hn))]
    have hnn : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
    field_simp
    exact le_rfl
  have hbdd : BddAbove ((fun y : R3 => inner ℝ y n) '' K) :=
    (hcomp.image (continuous_id.inner continuous_const)).bddAbove
  have hle : inner ℝ x n ≤ supportFn K n := le_csSup hbdd ⟨x, hxK, rfl⟩
  have hval : inner ℝ x n = r * ‖n‖ := by
    simp only [x, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hnn : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
    field_simp
  have hpos : 0 < r * ‖n‖ := mul_pos hr (norm_pos_iff.mpr hn)
  linarith

/-- If `x ∈ K`, then `inner ℝ n x ≤ supportFn K n` for compact `K`. -/
lemma inner_le_supportFn {K : Set R3} (hcomp : IsCompact K) (n : R3) {x : R3} (hx : x ∈ K) :
    inner ℝ n x ≤ supportFn K n := by
  have hbdd : BddAbove ((fun y : R3 => inner ℝ y n) '' K) :=
    (hcomp.image (continuous_id.inner continuous_const)).bddAbove
  rw [real_inner_comm]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

end R3Helpers

end
end Hadwiger3D.SegmentFreeAux
end

section
open Set Metric Topology

namespace Hadwiger3D

open SegmentFreeAux

noncomputable section

section PiWBasics

namespace SegmentFreeAux

/-- `w` lies in the kernel of `piW w`. -/
lemma piW_self (w : R3) : piW w w = 0 := by
  apply Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
  intro x hx
  rw [real_inner_comm]
  exact hx w (Submodule.subset_span (mem_singleton w))

/-- `piW w` fixes elements of `Perp w`. -/
lemma piW_of_mem_perp {w : R3} (z : Perp w) : piW w (z : R3) = z :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z

/-- For unit `w : S2`, two points have the same `piW w` projection iff they differ by a multiple of `w`. -/
lemma piW_eq_iff_sub_smul (w : S2) (x y : R3) :
    piW w.1 x = piW w.1 y ↔ ∃ s : ℝ, x - y = s • w.1 := by
  have hw_norm : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  constructor
  · intro h
    let d : R3 := x - y
    have hd0 : piW w.1 d = 0 := by
      simp [d, h]
    let v : R3 := d - (inner ℝ w.1 d) • w.1
    have hv_perp : v ∈ Perp w.1 := by
      intro a ha
      rw [Submodule.mem_span_singleton] at ha
      rcases ha with ⟨c, rfl⟩
      simp only [v, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hw_norm]
      ring
    have hpv1 : piW w.1 v = ⟨v, hv_perp⟩ := piW_of_mem_perp ⟨v, hv_perp⟩
    have hpv2 : piW w.1 v = 0 := by
      simp [v, hd0, piW_self]
    have hv0 : v = 0 := congrArg Subtype.val (hpv1.symm.trans hpv2)
    refine ⟨inner ℝ w.1 d, ?_⟩
    exact sub_eq_zero.mp hv0
  · rintro ⟨s, hs⟩
    have hsub : piW w.1 (x - y) = 0 := by
      rw [hs, map_smul, piW_self, smul_zero]
    rw [map_sub] at hsub
    exact sub_eq_zero.mp hsub

/-- `piW w` maps every open ball around `p` onto a set containing the open ball of the same radius. -/
lemma ball_subset_piW_image_ball (w p : R3) {r : ℝ} :
    Metric.ball (piW w p) r ⊆ piW w '' Metric.ball p r := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let q : R3 := p + ((z - piW w p : Perp w) : R3)
  refine ⟨q, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - p = ((z - piW w p : Perp w) : R3) := by simp [q]
    rw [hsub]
    simpa using hz
  · simp [q, piW_of_mem_perp]

/-- `piW w` is an open map: the image of any open set is open in `Perp w`. -/
lemma isOpen_piW_image (w : R3) {U : Set R3} (hU : IsOpen U) : IsOpen (piW w '' U) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨p, hpU, rfl⟩
  rcases Metric.isOpen_iff.mp hU p hpU with ⟨r, hr, hball⟩
  exact ⟨r, hr, (ball_subset_piW_image_ball w p).trans (image_mono hball)⟩

end SegmentFreeAux

end PiWBasics

section Lemma41

/-- Lemma 4.1(i), part 1: For a convex body `K` and `w ∈ S²`, `π_w(int K) = int_{w⊥}(π_w(K))`. -/
theorem piW_image_interior {K : Set R3} (hK : IsConvexBody K) (w : S2) :
    piW w.1 '' interior K = interior (piW w.1 '' K) := by
  rcases hK with ⟨hcomp, hconv, hne⟩
  apply Subset.antisymm
  · exact interior_maximal (image_mono interior_subset) (isOpen_piW_image w.1 isOpen_interior)
  · intro z hz
    rcases hne with ⟨p₀, hp₀⟩
    by_cases hzeq : z = piW w.1 p₀
    · exact ⟨p₀, hp₀, hzeq.symm⟩
    · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
      rcases hz with ⟨δ, hδ, hball⟩
      have hdist_pos : 0 < ‖z - piW w.1 p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzeq)
      let ε : ℝ := δ / (δ + 2 * ‖z - piW w.1 p₀‖)
      have hden_pos : 0 < δ + 2 * ‖z - piW w.1 p₀‖ := by positivity
      have hε0 : 0 < ε := div_pos hδ hden_pos
      have hε1 : ε < 1 := (div_lt_one hden_pos).mpr (by linarith)
      have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
      have hratio : ε / (1 - ε) = δ / (2 * ‖z - piW w.1 p₀‖) := by
        dsimp [ε]
        have hne1 : δ + 2 * ‖z - piW w.1 p₀‖ ≠ 0 := hden_pos.ne'
        have hne2 : 2 * ‖z - piW w.1 p₀‖ ≠ 0 := by positivity
        field_simp
        ring
      let z' : Perp w.1 := z + (ε / (1 - ε)) • (z - piW w.1 p₀)
      have hz'_mem : z' ∈ piW w.1 '' K := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z' - z = (ε / (1 - ε)) • (z - piW w.1 p₀) := by simp [z']
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε0 h1mε), hratio]
        have hne2 : ‖z - piW w.1 p₀‖ ≠ 0 := hdist_pos.ne'
        field_simp
        linarith
      rcases hz'_mem with ⟨y', hy'K, hy'eq⟩
      let q : R3 := (1 - ε) • y' + ε • p₀
      refine ⟨q, convex_interior_segment_mem hconv hp₀ hy'K hε0 hε1.le, ?_⟩
      simp only [q, map_add, map_smul, hy'eq, z', smul_add, smul_smul,
        mul_div_cancel₀ _ h1mε.ne', smul_sub]
      rw [sub_smul, one_smul]
      abel

/-- Lemma 4.1(i), part 2: Every point in `∂K \ Σ(K, w)` is illuminated by `w` or `-w`. -/
theorem illuminate_outside_shadowBoundary {K : Set R3} (hK : IsConvexBody K) (w : S2)
    {x : R3} (hx : x ∈ frontier K \ shadowBoundary K w.1) :
    Illuminates K w.1 x ∨ Illuminates K (-w.1) x := by
  rcases hx with ⟨hx_fr, hx_not_sb⟩
  have hcompK := hK.1
  have hcompD : IsCompact (piW w.1 '' K) := hcompK.image (piW w.1).continuous
  have hxK : x ∈ K := by
    rw [frontier_eq_diff_interior_of_isClosed hcompK.isClosed] at hx_fr
    exact hx_fr.1
  have hx_not_int : x ∉ interior K := by
    rw [frontier_eq_diff_interior_of_isClosed hcompK.isClosed] at hx_fr
    exact hx_fr.2
  have hpx_not_fr : piW w.1 x ∉ frontier (piW w.1 '' K) := fun hfr =>
    hx_not_sb ⟨hx_fr, hfr⟩
  have hpx_int : piW w.1 x ∈ interior (piW w.1 '' K) := by
    rw [frontier_eq_diff_interior_of_isClosed hcompD.isClosed] at hpx_not_fr
    by_contra hnot
    exact hpx_not_fr ⟨⟨x, hxK, rfl⟩, hnot⟩
  rw [← piW_image_interior hK w] at hpx_int
  rcases hpx_int with ⟨q, hq_int, hq_eq⟩
  obtain ⟨s, hs⟩ := (piW_eq_iff_sub_smul w q x).mp hq_eq
  have hq_form : q = x + s • w.1 := eq_add_of_sub_eq' hs
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, zero_smul, add_zero] at hq_form
    exact hx_not_int (hq_form ▸ hq_int)
  have hw_ne : w.1 ≠ 0 := by
    intro h0
    have h1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    rw [h0, norm_zero] at h1
    norm_num at h1
  rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
  · right
    refine ⟨neg_ne_zero.mpr hw_ne, -s, neg_pos.mpr hs_neg, ?_⟩
    simpa [smul_neg, neg_smul, ← hq_form] using hq_int
  · left
    exact ⟨hw_ne, s, hs_pos, hq_form ▸ hq_int⟩

/-- Any point of `K` projecting to `∂(π_w(K))` lies in `Σ(K, w)`. -/
lemma mem_shadowBoundary_of_mem_K_of_piW_mem_frontier {K : Set R3} (hK : IsConvexBody K) (w : S2)
    {x : R3} (hxK : x ∈ K) (hpx : piW w.1 x ∈ frontier (piW w.1 '' K)) :
    x ∈ shadowBoundary K w.1 := by
  have hx_not_int : x ∉ interior K := by
    intro hx_int
    have hmem : piW w.1 x ∈ interior (piW w.1 '' K) := by
      rw [← piW_image_interior hK w]
      exact ⟨x, hx_int, rfl⟩
    exact hpx.2 hmem
  have hx_fr : x ∈ frontier K := by
    rw [frontier_eq_diff_interior_of_isClosed hK.1.isClosed]
    exact ⟨hxK, hx_not_int⟩
  exact ⟨hx_fr, hpx⟩

/-- Lemma 4.1(ii): For `w ∈ S(K)` and `z ∈ ∂_{w⊥}(π_w(K))`, the fiber `K ∩ π_w⁻¹(z)` is a singleton
    (and its unique point lies in `Σ(K, w)`). -/
theorem shadowBoundary_fiber_unique {K : Set R3} (hK : IsConvexBody K) {w : S2}
    (hw : w ∈ segmentFreeSet K) {z : Perp w.1} (hz : z ∈ frontier (piW w.1 '' K)) :
    ∃! x : R3, x ∈ K ∧ piW w.1 x = z := by
  have hcompD : IsCompact (piW w.1 '' K) := hK.1.image (piW w.1).continuous
  have hzD : z ∈ piW w.1 '' K := by
    rw [frontier_eq_diff_interior_of_isClosed hcompD.isClosed] at hz
    exact hz.1
  rcases hzD with ⟨x₀, hx₀K, hx₀eq⟩
  refine ⟨x₀, ⟨hx₀K, hx₀eq⟩, ?_⟩
  rintro x ⟨hxK, hxeq⟩
  by_contra hne
  have hx₀_fr : x₀ ∈ frontier K :=
    (mem_shadowBoundary_of_mem_K_of_piW_mem_frontier hK w hx₀K (hx₀eq.symm ▸ hz)).1
  have hx_fr : x ∈ frontier K :=
    (mem_shadowBoundary_of_mem_K_of_piW_mem_frontier hK w hxK (hxeq.symm ▸ hz)).1
  have hseg : segment ℝ x x₀ ⊆ frontier K := by
    intro y hy
    rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
    have hyK : a • x + b • x₀ ∈ K := hK.2.1 hxK hx₀K ha hb hab
    have hpy : piW w.1 (a • x + b • x₀) = z := by
      rw [map_add, map_smul, map_smul, hxeq, hx₀eq, ← add_smul, hab, one_smul]
    exact (mem_shadowBoundary_of_mem_K_of_piW_mem_frontier hK w hyK (hpy.symm ▸ hz)).1
  have hpar : ∃ t : ℝ, x₀ - x = t • w.1 :=
    (piW_eq_iff_sub_smul w x₀ x).mp (hx₀eq.trans hxeq.symm)
  exact hw x hx_fr x₀ hx₀_fr hne hseg hpar

/-- `Perp w` has dimension 2 for every unit vector `w : S2`. -/
lemma SegmentFreeAux.finrank_perp_eq_two (w : S2) : Module.finrank ℝ (Perp w.1) = 2 := by
  have hw_ne : w.1 ≠ 0 := by
    intro h0
    have h1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hspan : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) = 1 :=
    finrank_span_singleton hw_ne
  have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set R3))
  have hr3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  change Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3))ᗮ = 2
  omega

/-- Existence of an orthonormal pair in `w⊥` for any `w ∈ S²`. -/
theorem exists_orthonormalPair_perp (w : S2) :
    ∃ e1 e2 : Perp w.1, IsOrthonormalPair e1 e2 := by
  have hfin : Module.finrank ℝ (Perp w.1) = 2 := finrank_perp_eq_two w
  let b : OrthonormalBasis (Fin 2) ℝ (Perp w.1) :=
    (stdOrthonormalBasis ℝ (Perp w.1)).reindex (finCongr hfin)
  refine ⟨b 0, b 1, ?_, ?_, ?_⟩
  · exact b.orthonormal.1 0
  · exact b.orthonormal.1 1
  · exact b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)

/-- For an orthonormal pair `(e1, e2)` in `Perp w`, `uVec e1 e2 θ` has norm `1`. -/
lemma SegmentFreeAux.norm_uVec {w : R3} {e1 e2 : Perp w} (he : IsOrthonormalPair e1 e2) (θ : ℝ) :
    ‖uVec e1 e2 θ‖ = 1 := by
  rcases he with ⟨he1, he2, h12⟩
  have hsq : ‖uVec e1 e2 θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold uVec
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm e1 e2, h12, he1, he2]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  nlinarith [norm_nonneg (uVec e1 e2 θ)]

/-- Every unit vector in `Perp w` is of the form `uVec e1 e2 θ` for some `θ ∈ [0, 2π]`. -/
lemma SegmentFreeAux.exists_angle_uVec {w : S2} {e1 e2 : Perp w.1} (he : IsOrthonormalPair e1 e2)
    {u : Perp w.1} (hu : ‖u‖ = 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), uVec e1 e2 θ = u := by
  have hfin : Module.finrank ℝ (Perp w.1) = 2 := finrank_perp_eq_two w
  let v : Fin 2 → Perp w.1 := ![e1, e2]
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change inner ℝ e1 e1 = 1
      rw [real_inner_self_eq_norm_sq, he.1, one_pow]
    · change inner ℝ e1 e2 = 0
      exact he.2.2
    · change inner ℝ e2 e1 = 0
      rw [real_inner_comm e1 e2, he.2.2]
    · change inner ℝ e2 e2 = 1
      rw [real_inner_self_eq_norm_sq, he.2.1, one_pow]
  let b : Module.Basis (Fin 2) ℝ (Perp w.1) :=
    basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp [hfin])
  have hu_basis : u = (b.repr u 0) • e1 + (b.repr u 1) • e2 := by
    have hsum := (b.sum_repr u).symm
    rw [Fin.sum_univ_two] at hsum
    simpa [b, v] using hsum
  have hcoef0 : b.repr u 0 = inner ℝ e1 u := by
    conv_rhs => rw [hu_basis]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he.1, he.2.2]
    ring
  have hcoef1 : b.repr u 1 = inner ℝ e2 u := by
    conv_rhs => rw [hu_basis]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he.2.1, real_inner_comm e1 e2, he.2.2]
    ring
  have hu_repr : u = (inner ℝ e1 u) • e1 + (inner ℝ e2 u) • e2 := by
    rw [← hcoef0, ← hcoef1]; exact hu_basis
  let a : ℝ := inner ℝ e1 u
  let b' : ℝ := inner ℝ e2 u
  have hab : a ^ 2 + b' ^ 2 = 1 := by
    have hnorm : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [← real_inner_self_eq_norm_sq, hu_repr] at hnorm
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm e1 e2, he.2.2, he.1, he.2.1] at hnorm
    nlinarith
  let c : ℂ := ⟨a, b'⟩
  have hc_norm : ‖c‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [c]
    nlinarith [Real.sqrt_one]
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc_norm
    norm_num at hc_norm
  have hcos : Real.cos c.arg = a := by
    rw [Complex.cos_arg hc_ne, hc_norm, div_one]
  have hsin : Real.sin c.arg = b' := by
    rw [Complex.sin_arg, hc_norm, div_one]
  by_cases harg : 0 ≤ c.arg
  · refine ⟨c.arg, ⟨harg, le_trans (Complex.arg_le_pi c) (by linarith [Real.pi_pos])⟩, ?_⟩
    unfold uVec
    rw [hcos, hsin, ← hu_repr]
  · push Not at harg
    refine ⟨c.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg c, Real.pi_pos],
      by linarith⟩, ?_⟩
    unfold uVec
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi, hcos, hsin, ← hu_repr]

/-- Lemma 4.1(iii): Full specification of the radial shadow curve `γ_w(θ)` and projection `z_w(θ)`. -/
theorem radialShadowCurve_spec {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {w : S2} (hw : w ∈ segmentFreeSet K) {e1 e2 : Perp w.1} (he : IsOrthonormalPair e1 e2) :
    Continuous (radialShadowCurve K w.1 e1 e2) ∧
    radialShadowCurve K w.1 e1 e2 '' Set.Icc 0 (2 * Real.pi) = shadowBoundary K w.1 ∧
    (∀ θ, radialShadowCurve K w.1 e1 e2 θ ∈ shadowBoundary K w.1 ∧
          piW w.1 (radialShadowCurve K w.1 e1 e2 θ) = radialShadowProj K w.1 e1 e2 θ) ∧
    radialShadowCurve K w.1 e1 e2 0 = radialShadowCurve K w.1 e1 e2 (2 * Real.pi) ∧
    (∀ θ, radialShadowProj K w.1 e1 e2 θ ∈ frontier (piW w.1 '' K)) := by
  let D : Set (Perp w.1) := piW w.1 '' K
  have hcompD : IsCompact D := hK.1.image (piW w.1).continuous
  have hconvD : Convex ℝ D := hK.2.1.linear_image (piW w.1).toLinearMap
  have h0D : (0 : Perp w.1) ∈ interior D := by
    rw [← piW_image_interior hK w]
    exact ⟨0, h0, map_zero _⟩
  have hu_ne : ∀ θ, uVec e1 e2 θ ≠ 0 := fun θ h => by
    have := SegmentFreeAux.norm_uVec he θ
    rw [h, norm_zero] at this
    norm_num at this
  have hproj_fr : ∀ θ, radialShadowProj K w.1 e1 e2 θ ∈ frontier D := fun θ =>
    gauge_inv_smul_mem_frontier hcompD hconvD h0D (hu_ne θ)
  have hcurve_prop : ∀ θ, radialShadowCurve K w.1 e1 e2 θ ∈ K ∧
      piW w.1 (radialShadowCurve K w.1 e1 e2 θ) = radialShadowProj K w.1 e1 e2 θ := by
    intro θ
    have hex : ∃ x : R3, x ∈ K ∧ piW w.1 x = radialShadowProj K w.1 e1 e2 θ :=
      (shadowBoundary_fiber_unique hK hw (hproj_fr θ)).exists
    exact Classical.epsilon_spec hex
  have hcurve_sb : ∀ θ, radialShadowCurve K w.1 e1 e2 θ ∈ shadowBoundary K w.1 ∧
      piW w.1 (radialShadowCurve K w.1 e1 e2 θ) = radialShadowProj K w.1 e1 e2 θ := by
    intro θ
    rcases hcurve_prop θ with ⟨hKmem, hpeq⟩
    exact ⟨mem_shadowBoundary_of_mem_K_of_piW_mem_frontier hK w hKmem (hpeq.symm ▸ hproj_fr θ), hpeq⟩
  have hproj_cont : Continuous (radialShadowProj K w.1 e1 e2) := by
    unfold radialShadowProj
    have hu_cont : Continuous (uVec e1 e2) :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    have hg_cont : Continuous (fun θ => gauge D (uVec e1 e2 θ)) :=
      (gauge_continuous_of_zero_mem_interior hconvD h0D).comp hu_cont
    have hg_ne : ∀ θ, gauge D (uVec e1 e2 θ) ≠ 0 := fun θ =>
      (SegmentFreeAux.gauge_pos_of_ne_zero hcompD h0D (hu_ne θ)).ne'
    exact (hg_cont.inv₀ hg_ne).smul hu_cont
  -- Build homeomorphism `π_w|_{Σ(K,w)} : Σ(K, w) ≃ₜ ∂D`
  have hsb_closed : IsClosed (shadowBoundary K w.1) :=
    isClosed_frontier.inter (isClosed_frontier.preimage (piW w.1).continuous)
  have hsb_sub : shadowBoundary K w.1 ⊆ K := by
    intro x hx
    have hx_fr : x ∈ frontier K := hx.1
    rw [frontier_eq_diff_interior_of_isClosed hK.1.isClosed] at hx_fr
    exact hx_fr.1
  have hsb_comp : IsCompact (shadowBoundary K w.1) := hK.1.of_isClosed_subset hsb_closed hsb_sub
  have : CompactSpace (shadowBoundary K w.1) := isCompact_iff_compactSpace.mp hsb_comp
  let f : shadowBoundary K w.1 → frontier D := fun x => ⟨piW w.1 x.1, x.2.2⟩
  have hf_cont : Continuous f :=
    ((piW w.1).continuous.comp continuous_subtype_val).subtype_mk _
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfeq
      have hpeq : piW w.1 x₁ = piW w.1 x₂ := congrArg Subtype.val hfeq
      have huniq := shadowBoundary_fiber_unique hK hw hx₁.2
      exact Subtype.ext (huniq.unique ⟨hsb_sub hx₁, rfl⟩ ⟨hsb_sub hx₂, hpeq.symm⟩)
    · rintro ⟨z, hz⟩
      rcases (shadowBoundary_fiber_unique hK hw hz).exists with ⟨x, hxK, hpx⟩
      refine ⟨⟨x, mem_shadowBoundary_of_mem_K_of_piW_mem_frontier hK w hxK (hpx.symm ▸ hz)⟩, ?_⟩
      exact Subtype.ext hpx
  let homeo : shadowBoundary K w.1 ≃ₜ frontier D :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
  have hcurve_eq : radialShadowCurve K w.1 e1 e2 =
      fun θ => (homeo.symm ⟨radialShadowProj K w.1 e1 e2 θ, hproj_fr θ⟩).1 := by
    funext θ
    have h1 := hcurve_sb θ
    have h2 : homeo ⟨radialShadowCurve K w.1 e1 e2 θ, h1.1⟩ =
        ⟨radialShadowProj K w.1 e1 e2 θ, hproj_fr θ⟩ :=
      Subtype.ext h1.2
    have h3 := congrArg homeo.symm h2
    rw [Homeomorph.symm_apply_apply] at h3
    exact congrArg Subtype.val h3
  have hcurve_cont : Continuous (radialShadowCurve K w.1 e1 e2) := by
    rw [hcurve_eq]
    exact continuous_subtype_val.comp (homeo.symm.continuous.comp (hproj_cont.subtype_mk hproj_fr))
  have himg : radialShadowCurve K w.1 e1 e2 '' Set.Icc 0 (2 * Real.pi) = shadowBoundary K w.1 := by
    apply Subset.antisymm
    · rintro _ ⟨θ, _, rfl⟩
      exact (hcurve_sb θ).1
    · intro x hx
      have hpx_fr : piW w.1 x ∈ frontier D := hx.2
      have hpx_ne : piW w.1 x ≠ 0 := fun h0eq => hpx_fr.2 (h0eq.symm ▸ h0D)
      have hnorm_pos : 0 < ‖piW w.1 x‖ := norm_pos_iff.mpr hpx_ne
      let u : Perp w.1 := ‖piW w.1 x‖⁻¹ • piW w.1 x
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
          inv_mul_cancel₀ hnorm_pos.ne']
      obtain ⟨θ, hθ, hθeq⟩ := exists_angle_uVec he hu_norm
      have hz_eq : radialShadowProj K w.1 e1 e2 θ = piW w.1 x := by
        unfold radialShadowProj
        rw [hθeq]
        have hgz : gauge D (piW w.1 x) = 1 :=
          (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hcompD.isClosed hconvD h0D _).mp hpx_fr
        have hgu : gauge D u = ‖piW w.1 x‖⁻¹ := by
          dsimp only [u]
          rw [gauge_smul_of_nonneg (inv_nonneg.mpr hnorm_pos.le), hgz, smul_eq_mul, mul_one]
        rw [hgu, inv_inv]
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      refine ⟨θ, hθ, ?_⟩
      have huniq := shadowBoundary_fiber_unique hK hw hpx_fr
      exact huniq.unique ⟨(hcurve_prop θ).1, (hcurve_prop θ).2.trans hz_eq⟩ ⟨hsb_sub hx, rfl⟩
  have hper : radialShadowCurve K w.1 e1 e2 0 = radialShadowCurve K w.1 e1 e2 (2 * Real.pi) := by
    have hp0 : radialShadowProj K w.1 e1 e2 0 = radialShadowProj K w.1 e1 e2 (2 * Real.pi) := by
      simp [radialShadowProj, uVec]
    have huniq := shadowBoundary_fiber_unique hK hw (hproj_fr 0)
    exact huniq.unique (hcurve_prop 0) ⟨(hcurve_prop (2 * Real.pi)).1, (hcurve_prop (2 * Real.pi)).2.trans hp0.symm⟩
  exact ⟨hcurve_cont, himg, hcurve_sb, hper, hproj_fr⟩

end Lemma41

end
end Hadwiger3D
end

section
open Set Metric Topology MeasureTheory
open scoped ENNReal

namespace Hadwiger3D

open SegmentFreeAux

noncomputable section

section Lemma42

/-- Antipodal map on `S²`. -/
private def negS2 (u : S2) : S2 :=
  ⟨-u.1, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp u.2)⟩

/-- Subinterval covering `[a, b]` by `N + 1` equal intervals. -/
private lemma mem_subinterval_of_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) (N : ℕ) :
    ∃ k : Fin (N + 1),
      a + (k : ℝ) * ((b - a) / ((N : ℝ) + 1)) ≤ t ∧
      t ≤ a + ((k : ℝ) + 1) * ((b - a) / ((N : ℝ) + 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let h : ℝ := (b - a) / ((N : ℝ) + 1)
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hNpos
  by_cases htb : t = b
  · refine ⟨⟨N, Nat.lt_succ_self N⟩, ?_, ?_⟩
    · have h1 : ((N : ℝ) + 1) * h = b - a := mul_div_cancel₀ (b - a) hNpos.ne'
      nlinarith
    · have h1 : ((N : ℝ) + 1) * h = b - a := mul_div_cancel₀ (b - a) hNpos.ne'
      linarith
  · have hlt : t < b := lt_of_le_of_ne ht.2 htb
    let x : ℝ := (t - a) / h
    have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht.1) hh.le
    have hxN : x < (N : ℝ) + 1 := by
      rw [div_lt_iff₀ hh]
      have h1 : ((N : ℝ) + 1) * h = b - a := mul_div_cancel₀ (b - a) hNpos.ne'
      linarith
    let n : ℕ := ⌊x⌋₊
    have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx0
    have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have hn_lt : n < N + 1 := by
      have : (n : ℝ) < ((N + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_lt.mp this
    refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
    · have := (le_div_iff₀ hh).mp hn_le
      linarith
    · have := (div_lt_iff₀ hh).mp hx_lt
      linarith

/-- Lemma 4.2 (parameterized by spherical cap bound): Lipschitz image on `S²` (with antipodes)
    is contained in a Borel set of `σSphere`-measure `0`. -/
theorem lipschitz_sphere_measure_zero_of_cap
    (hcap : ∀ (u₀ : S2) (δ : ℝ), 0 ≤ δ → δ ≤ 2 →
      σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} ≤ ENNReal.ofReal (δ ^ 2 / 4))
    {a b L : ℝ} (hab : a < b) (hL : 0 ≤ L) {T : Set ℝ} (hT : T ⊆ Set.Icc a b)
    {F : ℝ → S2} (hLip : ∀ t₁ ∈ T, ∀ t₂ ∈ T, dist (F t₁).1 (F t₂).1 ≤ L * |t₁ - t₂|) :
    ∃ B : Set S2, MeasurableSet B ∧
      {u : S2 | ∃ t ∈ T, u = F t ∨ u.1 = -(F t).1} ⊆ B ∧ σSphere B = 0 := by
  classical
  let h : ℕ → ℝ := fun N => (b - a) / ((N : ℝ) + 1)
  let J : (N : ℕ) → Fin (N + 1) → Set ℝ := fun N k =>
    Set.Icc (a + (k : ℝ) * h N) (a + ((k : ℝ) + 1) * h N)
  let δ : ℕ → ℝ := fun N => L * h N
  let cap : S2 → ℝ → Set S2 := fun u₀ r => {u : S2 | dist u.1 u₀.1 ≤ r}
  have hcap_meas : ∀ u₀ r, MeasurableSet (cap u₀ r) := fun u₀ r =>
    (isClosed_le ((continuous_subtype_val).dist continuous_const) continuous_const).measurableSet
  let piece : (N : ℕ) → Fin (N + 1) → Set S2 := fun N k =>
    if hne : (T ∩ J N k).Nonempty then
      cap (F hne.some) (δ N) ∪ cap (negS2 (F hne.some)) (δ N)
    else ∅
  let E : ℕ → Set S2 := fun N => ⋃ k : Fin (N + 1), piece N k
  let B : Set S2 := ⋂ N : ℕ, E N
  have hE_meas : ∀ N, MeasurableSet (E N) := fun N => by
    refine MeasurableSet.iUnion (fun k => ?_)
    dsimp only [piece]
    split_ifs
    · exact (hcap_meas _ _).union (hcap_meas _ _)
    · exact MeasurableSet.empty
  have hB_meas : MeasurableSet B := MeasurableSet.iInter hE_meas
  have hsub : {u : S2 | ∃ t ∈ T, u = F t ∨ u.1 = -(F t).1} ⊆ B := by
    rintro u ⟨t, htT, hu⟩
    rw [mem_iInter]
    intro N
    obtain ⟨k, hk1, hk2⟩ := mem_subinterval_of_mem_Icc hab (hT htT) N
    have htk : t ∈ T ∩ J N k := ⟨htT, hk1, hk2⟩
    have hne : (T ∩ J N k).Nonempty := ⟨t, htk⟩
    rw [mem_iUnion]
    refine ⟨k, ?_⟩
    dsimp only [piece]
    rw [dif_pos hne]
    have ht0T : hne.some ∈ T := hne.some_mem.1
    have ht0J : hne.some ∈ J N k := hne.some_mem.2
    have htdist : |t - hne.some| ≤ h N := by
      rw [abs_le]
      constructor <;> linarith [ht0J.1, ht0J.2]
    have hFdist : dist (F t).1 (F hne.some).1 ≤ δ N := by
      calc
        dist (F t).1 (F hne.some).1 ≤ L * |t - hne.some| := hLip t htT hne.some ht0T
        _ ≤ L * h N := mul_le_mul_of_nonneg_left htdist hL
    rcases hu with rfl | hneg
    · left; exact hFdist
    · right
      change dist u.1 (-(F hne.some).1) ≤ δ N
      rw [hneg, dist_neg_neg]
      exact hFdist
  have hB_zero : σSphere B = 0 := by
    have hle_bound : ∀ N : ℕ, δ N ≤ 2 →
        σSphere B ≤ ENNReal.ofReal (L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1))) := by
      intro N hδ2
      have hδ0 : 0 ≤ δ N := mul_nonneg hL (div_nonneg (sub_nonneg.mpr hab.le) (by positivity))
      have hB_le : σSphere B ≤ σSphere (E N) := measure_mono (iInter_subset E N)
      have hE_le : σSphere (E N) ≤ ∑ k : Fin (N + 1), σSphere (piece N k) :=
        measure_iUnion_fintype_le σSphere (piece N)
      have hpiece_le : ∀ k : Fin (N + 1),
          σSphere (piece N k) ≤ ENNReal.ofReal ((δ N) ^ 2 / 4) + ENNReal.ofReal ((δ N) ^ 2 / 4) := by
        intro k
        dsimp only [piece]
        split_ifs with hne
        · exact (measure_union_le _ _).trans
            (add_le_add (hcap (F hne.some) (δ N) hδ0 hδ2)
              (hcap (negS2 (F hne.some)) (δ N) hδ0 hδ2))
        · simp
      have hsum_le : ∑ k : Fin (N + 1), σSphere (piece N k) ≤
          ∑ _k : Fin (N + 1), (ENNReal.ofReal ((δ N) ^ 2 / 4) + ENNReal.ofReal ((δ N) ^ 2 / 4)) :=
        Finset.sum_le_sum (fun k _ => hpiece_le k)
      have hcalc : ∑ _k : Fin (N + 1),
          (ENNReal.ofReal ((δ N) ^ 2 / 4) + ENNReal.ofReal ((δ N) ^ 2 / 4)) =
          ENNReal.ofReal (L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        rw [← ENNReal.ofReal_natCast (N + 1)]
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        have hNne : ((N : ℝ) + 1) ≠ 0 := by positivity
        dsimp only [δ, h]
        field_simp
        ring
      exact hB_le.trans (hE_le.trans (hsum_le.trans hcalc.le))
    have htend : Filter.Tendsto
        (fun N : ℕ => ENNReal.ofReal (L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1))))
        Filter.atTop (𝓝 0) := by
      have hreal : Filter.Tendsto
          (fun N : ℕ => L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1)))
          Filter.atTop (𝓝 0) := by
        have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) Filter.atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 := h1.const_mul (L ^ 2 * (b - a) ^ 2 / 2)
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h2
      have hcomp : Filter.Tendsto
          (fun N : ℕ => ENNReal.ofReal (L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1))))
          Filter.atTop (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      rwa [ENNReal.ofReal_zero] at hcomp
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        σSphere B ≤ ENNReal.ofReal (L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1))) := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L * (b - a) / 2)
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
      apply hle_bound N
      dsimp only [δ, h]
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      have hN' : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      linarith
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend hev)
  exact ⟨B, hB_meas, hsub, hB_zero⟩

/-- Direct outer-measure-0 corollary of Lemma 4.2. -/
theorem lipschitz_sphere_outer_measure_zero_of_cap
    (hcap : ∀ (u₀ : S2) (δ : ℝ), 0 ≤ δ → δ ≤ 2 →
      σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} ≤ ENNReal.ofReal (δ ^ 2 / 4))
    {a b L : ℝ} (hab : a < b) (hL : 0 ≤ L) {T : Set ℝ} (hT : T ⊆ Set.Icc a b)
    {F : ℝ → S2} (hLip : ∀ t₁ ∈ T, ∀ t₂ ∈ T, dist (F t₁).1 (F t₂).1 ≤ L * |t₁ - t₂|) :
    σSphere {u : S2 | ∃ t ∈ T, u = F t ∨ u.1 = -(F t).1} = 0 := by
  rcases lipschitz_sphere_measure_zero_of_cap hcap hab hL hT hLip with ⟨B, _, hsub, hB0⟩
  exact measure_mono_null hsub hB0

end Lemma42

section Lemma43

/-- Exposed face of `K` with outward normal `n`. -/
def SegmentFreeAux.exposedFace (K : Set R3) (n : R3) : Set R3 :=
  {x ∈ K | inner ℝ n x = supportFn K n}

/-- Unit outward normals of 2-dimensional exposed faces of `K`. -/
def flatFaceNormals (K : Set R3) : Set S2 :=
  {n : S2 | ∃ x₀ x₁ x₂ : R3,
    x₀ ∈ exposedFace K n.1 ∧ x₁ ∈ exposedFace K n.1 ∧ x₂ ∈ exposedFace K n.1 ∧
    AffineIndependent ℝ ![x₀, x₁, x₂]}

/-- Union `E_flat` of great circles orthogonal to 2D exposed face normals of `K`. -/
def flatFaceGreatCircles (K : Set R3) : Set S2 :=
  ⋃ n ∈ flatFaceNormals K, {u : S2 | inner ℝ n.1 u.1 = 0}

/-- Every point of an exposed face with nonzero normal lies in `frontier K`. -/
lemma SegmentFreeAux.exposedFace_subset_frontier {K : Set R3} (hcomp : IsCompact K) {n : R3} (hn : n ≠ 0) :
    exposedFace K n ⊆ frontier K := by
  rintro x ⟨hxK, hxval⟩
  rw [frontier_eq_diff_interior_of_isClosed hcomp.isClosed]
  refine ⟨hxK, fun hx_int => ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx_int
  rcases hx_int with ⟨r, hr, hball⟩
  have hnn : 0 < ‖n‖ := norm_pos_iff.mpr hn
  let y : R3 := x + (r / (2 * ‖n‖)) • n
  have hyK : y ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - x = (r / (2 * ‖n‖)) • n := by simp [y]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (by positivity))]
    field_simp
    linarith
  have hle := inner_le_supportFn hcomp n hyK
  have hval : inner ℝ n y = supportFn K n + r * ‖n‖ / 2 := by
    simp only [y, inner_add_right, real_inner_smul_right, hxval, real_inner_self_eq_norm_sq]
    have hne : ‖n‖ ≠ 0 := hnn.ne'
    field_simp
  have hpos : 0 < r * ‖n‖ / 2 := by positivity
  linarith

/-- Every 2D exposed face contains a relative open ball inside `Perp n`. -/
private lemma exists_relBall_in_exposedFace {K : Set R3} (hK : IsConvexBody K)
    {n : S2} (hn : n ∈ flatFaceNormals K) :
    ∃ (x_c : R3) (δ : ℝ), 0 < δ ∧ x_c ∈ exposedFace K n.1 ∧
      ∀ v : Perp n.1, ‖v‖ < δ → x_c + (v : R3) ∈ exposedFace K n.1 := by
  rcases hn with ⟨x₀, x₁, x₂, hx₀, hx₁, hx₂, haff⟩
  have hn_ne : n.1 ≠ 0 := by
    intro h0
    have h1 : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
    rw [h0, norm_zero] at h1
    norm_num at h1
  let v₁ : R3 := x₁ - x₀
  let v₂ : R3 := x₂ - x₀
  have hv₁ : v₁ ∈ Perp n.1 := by
    intro a ha
    rw [Submodule.mem_span_singleton] at ha
    rcases ha with ⟨c, rfl⟩
    simp only [v₁, inner_sub_right, real_inner_smul_left, hx₁.2, hx₀.2, sub_self]
  have hv₂ : v₂ ∈ Perp n.1 := by
    intro a ha
    rw [Submodule.mem_span_singleton] at ha
    rcases ha with ⟨c, rfl⟩
    simp only [v₂, inner_sub_right, real_inner_smul_left, hx₂.2, hx₀.2, sub_self]
  let wvec : Fin 2 → Perp n.1 := ![⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩]
  have hli : LinearIndependent ℝ wvec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg_val : g 0 • v₁ + g 1 • v₂ = 0 := by
      have h1 := congrArg Subtype.val hg
      rw [Fin.sum_univ_two] at h1
      simpa [wvec] using h1
    let c : Fin 3 → ℝ := ![-(g 0 + g 1), g 0, g 1]
    have hc_sum : ∑ i : Fin 3, c i = 0 := by
      rw [Fin.sum_univ_three]
      simp [c]
    have hc_comb : Finset.univ.weightedVSub ![x₀, x₁, x₂] c = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hc_sum, Fin.sum_univ_three]
      change -(g 0 + g 1) • x₀ + g 0 • x₁ + g 1 • x₂ = 0
      have heq : -(g 0 + g 1) • x₀ + g 0 • x₁ + g 1 • x₂ = g 0 • v₁ + g 1 • v₂ := by
        dsimp only [v₁, v₂]
        module
      rw [heq, hg_val]
    have hzero := haff Finset.univ c hc_sum hc_comb
    intro i
    fin_cases i
    · simpa [c] using hzero 1 (Finset.mem_univ _)
    · simpa [c] using hzero 2 (Finset.mem_univ _)
  have hfin : Module.finrank ℝ (Perp n.1) = 2 := finrank_perp_eq_two n
  let b : Module.Basis (Fin 2) ℝ (Perp n.1) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin])
  have hcont : Continuous b.equivFun := b.equivFun.toLinearMap.continuous_of_finiteDimensional
  have hcont0 := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (1 / 6) (by norm_num)
  rcases hcont0 with ⟨δ, hδ, hball⟩
  let x_c : R3 := (1 / 3 : ℝ) • x₀ + (1 / 3 : ℝ) • x₁ + (1 / 3 : ℝ) • x₂
  have hcomb3 : ∀ (a b' c' : ℝ), 0 < a → 0 < b' → 0 < c' → a + b' + c' = 1 →
      a • x₀ + b' • x₁ + c' • x₂ ∈ exposedFace K n.1 := by
    intro a b' c' ha hb' hc' hsum
    have hbc : 0 < b' + c' := add_pos hb' hc'
    have hmid : (b' / (b' + c')) • x₁ + (c' / (b' + c')) • x₂ ∈ K :=
      hK.2.1 hx₁.1 hx₂.1 (div_nonneg hb'.le hbc.le) (div_nonneg hc'.le hbc.le) (by field_simp)
    have hpt : a • x₀ + (b' + c') • ((b' / (b' + c')) • x₁ + (c' / (b' + c')) • x₂) ∈ K :=
      hK.2.1 hx₀.1 hmid ha.le hbc.le (by linarith)
    have heq : a • x₀ + (b' + c') • ((b' / (b' + c')) • x₁ + (c' / (b' + c')) • x₂) =
        a • x₀ + b' • x₁ + c' • x₂ := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc.ne', mul_div_cancel₀ _ hbc.ne',
        add_assoc]
    rw [heq] at hpt
    refine ⟨hpt, ?_⟩
    simp only [inner_add_right, real_inner_smul_right, hx₀.2, hx₁.2, hx₂.2]
    have : a * supportFn K n.1 + b' * supportFn K n.1 + c' * supportFn K n.1 =
        (a + b' + c') * supportFn K n.1 := by ring
    rw [this, hsum, one_mul]
  have hxc : x_c ∈ exposedFace K n.1 := hcomb3 (1/3) (1/3) (1/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨x_c, δ, hδ, hxc, ?_⟩
  intro v hv
  have hdist : dist (b.equivFun v) (b.equivFun 0) < 1 / 6 :=
    hball (by simpa [dist_zero_right] using hv)
  rw [map_zero, dist_zero_right] at hdist
  let α₁ : ℝ := b.equivFun v 0
  let α₂ : ℝ := b.equivFun v 1
  have hα₁ : |α₁| < 1 / 6 := lt_of_le_of_lt (norm_le_pi_norm (b.equivFun v) 0) hdist
  have hα₂ : |α₂| < 1 / 6 := lt_of_le_of_lt (norm_le_pi_norm (b.equivFun v) 1) hdist
  rw [abs_lt] at hα₁ hα₂
  have hv_repr : (v : R3) = α₁ • v₁ + α₂ • v₂ := by
    have hsum := (b.sum_repr v).symm
    rw [Fin.sum_univ_two] at hsum
    have hval := congrArg Subtype.val hsum
    simpa [b, wvec, α₁, α₂] using hval
  have heq : x_c + (v : R3) =
      (1 / 3 - α₁ - α₂) • x₀ + (1 / 3 + α₁) • x₁ + (1 / 3 + α₂) • x₂ := by
    rw [hv_repr]
    dsimp only [x_c, v₁, v₂]
    module
  rw [heq]
  exact hcomb3 _ _ _ (by linarith) (by linarith) (by linarith) (by ring)

/-- Lemma 4.3, part 1: The set of unit normals of 2D exposed faces of a convex body is countable. -/
theorem flatFaceNormals_countable {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K) :
    (flatFaceNormals K).Countable := by
  have hcone_data : ∀ n : flatFaceNormals K,
      ∃ (C : Set R3), IsOpen C ∧ C.Nonempty ∧
        ∀ z ∈ C, ∃ (τ : ℝ) (δ' : ℝ), 0 < τ ∧ 0 < δ' ∧
          τ • z ∈ exposedFace K n.1.1 ∧
          ∀ v : Perp n.1.1, ‖v‖ < δ' → τ • z + (v : R3) ∈ K := by
    rintro ⟨n, hn⟩
    obtain ⟨x_c, δ, hδ, hxc, hrel⟩ := exists_relBall_in_exposedFace hK hn
    have hn_ne : n.1 ≠ 0 := by
      intro h0eq
      have h1 : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
      rw [h0eq, norm_zero] at h1
      norm_num at h1
    let β : ℝ := supportFn K n.1
    have hβ : 0 < β := supportFn_pos_of_zero_mem_interior hK.1 h0 hn_ne
    let U : Set R3 := {z : R3 | 0 < inner ℝ n.1 z}
    let C : Set R3 := {z : R3 | 0 < inner ℝ n.1 z ∧ ‖(β / inner ℝ n.1 z) • z - x_c‖ < δ}
    have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_const.inner continuous_id)
    have hmap_cont : ContinuousOn (fun z : R3 => ‖(β / inner ℝ n.1 z) • z - x_c‖) U := by
      have hdiv : ContinuousOn (fun z : R3 => β / inner ℝ n.1 z) U :=
        ContinuousOn.div continuousOn_const (continuous_const.inner continuous_id).continuousOn
          (fun _ hz => ne_of_gt hz)
      exact ((hdiv.smul continuousOn_id).sub continuousOn_const).norm
    have hC_open : IsOpen C := by
      have heq : C = U ∩ (fun z : R3 => ‖(β / inner ℝ n.1 z) • z - x_c‖) ⁻¹' Set.Iio δ := by
        ext z; simp [C, U]
      rw [heq]
      exact hmap_cont.isOpen_inter_preimage hU_open isOpen_Iio
    have hC_ne : C.Nonempty := by
      refine ⟨x_c, ?_, ?_⟩
      · simpa [β, hxc.2] using hβ
      · simp [β, hxc.2, div_self hβ.ne', hδ]
    refine ⟨C, hC_open, hC_ne, ?_⟩
    rintro z ⟨hzpos, hzdist⟩
    let τ : ℝ := β / inner ℝ n.1 z
    have hτ : 0 < τ := div_pos hβ hzpos
    have hdiff_perp : τ • z - x_c ∈ Perp n.1 := by
      intro a ha
      rw [Submodule.mem_span_singleton] at ha
      rcases ha with ⟨c, rfl⟩
      simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right, hxc.2, τ, β]
      have hz_ne : inner ℝ n.1 z ≠ 0 := hzpos.ne'
      field_simp
      ring
    let d : Perp n.1 := ⟨τ • z - x_c, hdiff_perp⟩
    have hd_norm : ‖d‖ < δ := hzdist
    have htz_face : τ • z ∈ exposedFace K n.1 := by
      have := hrel d hd_norm
      simpa [d] using this
    refine ⟨τ, δ - ‖d‖, hτ, sub_pos.mpr hd_norm, htz_face, ?_⟩
    intro v hv
    have hdv : ‖d + v‖ < δ := by
      calc
        ‖d + v‖ ≤ ‖d‖ + ‖v‖ := norm_add_le d v
        _ < δ := by linarith
    have hmem := (hrel (d + v) hdv).1
    have heq : x_c + ((d + v : Perp n.1) : R3) = τ • z + (v : R3) := by
      change x_c + ((τ • z - x_c) + (v : R3)) = τ • z + (v : R3)
      abel
    rwa [heq] at hmem
  choose cone hcone_open hcone_ne hcone_prop using hcone_data
  have hdisj : Pairwise (fun n₁ n₂ : flatFaceNormals K => Disjoint (cone n₁) (cone n₂)) := by
    intro n₁ n₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨τ₁, δ₁, hτ₁, hδ₁, hface₁, hball₁⟩ := hcone_prop n₁ z hz₁
    obtain ⟨τ₂, δ₂, hτ₂, _, hface₂, _⟩ := hcone_prop n₂ z hz₂
    have hn₁_ne : n₁.1.1 ≠ 0 := by
      intro h0eq
      have h1 : ‖n₁.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp n₁.1.2
      rw [h0eq, norm_zero] at h1; norm_num at h1
    have hn₂_ne : n₂.1.1 ≠ 0 := by
      intro h0eq
      have h1 : ‖n₂.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp n₂.1.2
      rw [h0eq, norm_zero] at h1; norm_num at h1
    have hfr₁ : τ₁ • z ∈ frontier K := exposedFace_subset_frontier hK.1 hn₁_ne hface₁
    have hfr₂ : τ₂ • z ∈ frontier K := exposedFace_subset_frontier hK.1 hn₂_ne hface₂
    have hτ_eq : τ₁ = τ₂ := by
      by_contra hτne
      rcases lt_or_gt_of_ne hτne with hlt | hgt
      · have hcomb : τ₁ • z = (1 - (1 - τ₁ / τ₂)) • (τ₂ • z) + (1 - τ₁ / τ₂) • (0 : R3) := by
          simp only [sub_sub_cancel, smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ hτ₂.ne']
        have hint : τ₁ • z ∈ interior K := by
          rw [hcomb]
          exact convex_interior_segment_mem hK.2.1 h0 hface₂.1
            (sub_pos.mpr ((div_lt_one hτ₂).mpr hlt))
            (by linarith [div_pos hτ₁ hτ₂])
        exact hfr₁.2 hint
      · have hcomb : τ₂ • z = (1 - (1 - τ₂ / τ₁)) • (τ₁ • z) + (1 - τ₂ / τ₁) • (0 : R3) := by
          simp only [sub_sub_cancel, smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ hτ₁.ne']
        have hint : τ₂ • z ∈ interior K := by
          rw [hcomb]
          exact convex_interior_segment_mem hK.2.1 h0 hface₁.1
            (sub_pos.mpr ((div_lt_one hτ₁).mpr hgt))
            (by linarith [div_pos hτ₂ hτ₁])
        exact hfr₂.2 hint
    let xstar : R3 := τ₁ • z
    have hx₂ : xstar ∈ exposedFace K n₂.1.1 := by simpa [xstar, hτ_eq] using hface₂
    have horth : ∀ v : Perp n₁.1.1, inner ℝ n₂.1.1 (v : R3) = 0 := by
      intro v
      by_cases hv0 : v = 0
      · subst hv0; simp
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let t : ℝ := δ₁ / (2 * ‖v‖)
        have ht : 0 < t := div_pos hδ₁ (by positivity)
        have htv_norm : ‖t • v‖ < δ₁ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
          dsimp only [t]
          have : ‖v‖ ≠ 0 := hnv.ne'
          field_simp
          linarith
        have hp_mem : xstar + (t • v : Perp n₁.1.1) ∈ K := hball₁ (t • v) htv_norm
        have hm_mem : xstar + (-(t • v) : Perp n₁.1.1) ∈ K :=
          hball₁ (-(t • v)) (by simpa using htv_norm)
        have hp_le := inner_le_supportFn hK.1 n₂.1.1 hp_mem
        have hm_le := inner_le_supportFn hK.1 n₂.1.1 hm_mem
        simp only [Submodule.coe_smul_of_tower, Submodule.coe_neg, inner_add_right,
          inner_neg_right, real_inner_smul_right, hx₂.2] at hp_le hm_le
        have hmul0 : t * inner ℝ n₂.1.1 (v : R3) = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_left ht.ne'
    have hn₁_norm : ‖n₁.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp n₁.1.2
    have hn₂_norm : ‖n₂.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp n₂.1.2
    let u : R3 := n₂.1.1 - (inner ℝ n₁.1.1 n₂.1.1) • n₁.1.1
    have hu_perp : u ∈ Perp n₁.1.1 := by
      intro a ha
      rw [Submodule.mem_span_singleton] at ha
      rcases ha with ⟨c, rfl⟩
      simp only [u, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hn₁_norm]
      ring
    have hu0 := horth ⟨u, hu_perp⟩
    simp only [u, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn₂_norm, real_inner_comm n₁.1.1 n₂.1.1] at hu0
    have hsq : inner ℝ n₁.1.1 n₂.1.1 = 1 ∨ inner ℝ n₁.1.1 n₂.1.1 = -1 := by
      have : (inner ℝ n₁.1.1 n₂.1.1 - 1) * (inner ℝ n₁.1.1 n₂.1.1 + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h1 | h2
      · left; linarith
      · right; linarith
    rcases hsq with hpos1 | hneg1
    · have hnorm_sub : ‖n₁.1.1 - n₂.1.1‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_comm n₁.1.1 n₂.1.1, hn₁_norm, hn₂_norm, hpos1]
        norm_num
      have heq : n₁.1.1 = n₂.1.1 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub))
      exact hne (Subtype.ext (Subtype.ext heq))
    · have hnorm_add : ‖n₁.1.1 + n₂.1.1‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_comm n₁.1.1 n₂.1.1, hn₁_norm, hn₂_norm, hneg1]
        norm_num
      have hneg_eq : n₁.1.1 = -n₂.1.1 :=
        eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_add))
      have hβ₁ : 0 < supportFn K n₁.1.1 := supportFn_pos_of_zero_mem_interior hK.1 h0 hn₁_ne
      have hβ₂ : 0 < supportFn K n₂.1.1 := supportFn_pos_of_zero_mem_interior hK.1 h0 hn₂_ne
      have h1 : -supportFn K n₂.1.1 = supportFn K n₁.1.1 := by
        rw [← hface₁.2, hneg_eq, inner_neg_left, hx₂.2]
      linarith
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense R3
  have hpick : ∀ n : flatFaceNormals K, ∃ d ∈ D, d ∈ cone n := fun n => by
    rcases hD_dense.inter_open_nonempty (cone n) (hcone_open n) (hcone_ne n) with ⟨d, hdC, hdD⟩
    exact ⟨d, hdD, hdC⟩
  choose f hfD hfC using hpick
  have hf_inj : Function.Injective f := by
    intro n₁ n₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hfC n₁) (heq ▸ hfC n₂)
  have : Countable D := hD_count.to_subtype
  have : Countable (flatFaceNormals K) :=
    Function.Injective.countable (f := fun n => (⟨f n, hfD n⟩ : D))
      (fun n₁ n₂ h => hf_inj (congrArg Subtype.val h))
  exact Set.to_countable (flatFaceNormals K)

/-- Lemma 4.3, part 2 (parameterized by great-circle measure zero):
    `E_flat` is measurable and has `σSphere`-measure `0`. -/
theorem flat_faces_countable_measure_zero_of_gc
    (hgc : ∀ n : R3, n ≠ 0 → σSphere {u : S2 | inner ℝ n u.1 = 0} = 0)
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K) :
    MeasurableSet (flatFaceGreatCircles K) ∧ σSphere (flatFaceGreatCircles K) = 0 := by
  have hcount := flatFaceNormals_countable hK h0
  constructor
  · refine MeasurableSet.biUnion hcount (fun n _ => ?_)
    exact (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  · refine (measure_biUnion_null_iff hcount).mpr (fun n _ => ?_)
    have hn_ne : n.1 ≠ 0 := by
      intro h0eq
      have h1 : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
      rw [h0eq, norm_zero] at h1
      norm_num at h1
    exact hgc n.1 hn_ne

end Lemma43

end
end Hadwiger3D
end

section
open Set Metric Topology MeasureTheory
open scoped ENNReal

namespace Hadwiger3D.SegmentFreeAux

noncomputable section

/-- 2-dimensional Euclidean space `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Embed `x' ∈ ℝ²` at height `z` into `ℝ³`. -/
def embed3 (z : ℝ) (x : R2) : R3 :=
  WithLp.toLp 2 ![x 0, x 1, z]

/-- Project `x ∈ ℝ³` onto its first two coordinates in `ℝ²`. -/
def proj2 (x : R3) : R2 :=
  WithLp.toLp 2 ![x 0, x 1]

/-- 90-degree rotation of `e ∈ ℝ²`. -/
def rot90 (e : R2) : R2 :=
  WithLp.toLp 2 ![-(e 1), e 0]

@[simp] lemma embed3_zero (z : ℝ) (x : R2) : embed3 z x 0 = x 0 := rfl
@[simp] lemma embed3_one (z : ℝ) (x : R2) : embed3 z x 1 = x 1 := rfl
@[simp] lemma embed3_two (z : ℝ) (x : R2) : embed3 z x 2 = z := rfl

@[simp] lemma proj2_zero (x : R3) : proj2 x 0 = x 0 := rfl
@[simp] lemma proj2_one (x : R3) : proj2 x 1 = x 1 := rfl

@[simp] lemma rot90_zero (e : R2) : rot90 e 0 = -(e 1) := rfl
@[simp] lemma rot90_one (e : R2) : rot90 e 1 = e 0 := rfl

lemma embed3_proj2 (x : R3) : embed3 (x 2) (proj2 x) = x := by
  ext i
  fin_cases i <;> rfl

lemma proj2_embed3 (z : ℝ) (x : R2) : proj2 (embed3 z x) = x := by
  ext i
  fin_cases i <;> rfl

lemma embed3_add (z₁ z₂ : ℝ) (x₁ x₂ : R2) :
    embed3 (z₁ + z₂) (x₁ + x₂) = embed3 z₁ x₁ + embed3 z₂ x₂ := by
  ext i
  fin_cases i <;> simp [embed3]

lemma embed3_sub (z₁ z₂ : ℝ) (x₁ x₂ : R2) :
    embed3 (z₁ - z₂) (x₁ - x₂) = embed3 z₁ x₁ - embed3 z₂ x₂ := by
  ext i
  fin_cases i <;> simp [embed3]

lemma embed3_smul (a z : ℝ) (x : R2) :
    embed3 (a * z) (a • x) = a • embed3 z x := by
  ext i
  fin_cases i <;> simp [embed3]

lemma embed3_affine_comb (q : ℝ) {a b : ℝ} (hab : a + b = 1) (x₁ x₂ : R2) :
    embed3 q (a • x₁ + b • x₂) = a • embed3 q x₁ + b • embed3 q x₂ := by
  have hq : a * q + b * q = q := by
    calc
      a * q + b * q = (a + b) * q := by ring
      _ = q := by rw [hab, one_mul]
  rw [← embed3_smul, ← embed3_smul, ← embed3_add, hq]

lemma continuous_embed3 (z : ℝ) : Continuous (embed3 z) := by
  have h1 : Continuous (fun x : R2 => (![x 0, x 1, z] : Fin 3 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous
    · exact continuous_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp h1

lemma norm_sq_R2 (x : R2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_sq_R3 (x : R3) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

lemma inner_R2 (x y : R2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

lemma norm_rot90 (e : R2) : ‖rot90 e‖ = ‖e‖ := by
  have hsq : ‖rot90 e‖ ^ 2 = ‖e‖ ^ 2 := by
    rw [norm_sq_R2, norm_sq_R2]
    simp
    ring
  nlinarith [norm_nonneg (rot90 e), norm_nonneg e]

lemma inner_rot90 (e : R2) : inner ℝ e (rot90 e) = 0 := by
  rw [inner_R2]
  simp
  ring

lemma decomp_R2 {e : R2} (he : ‖e‖ = 1) (x : R2) :
    x = (inner ℝ x (rot90 e)) • rot90 e + (inner ℝ x e) • e := by
  have hesq : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    have := norm_sq_R2 e
    rw [he] at this
    linarith
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_zero, inner_R2, rot90_one]
    calc
      x 0 = x 0 * ((e 0) ^ 2 + (e 1) ^ 2) := by rw [hesq, mul_one]
      _ = (x 0 * -(e 1) + x 1 * e 0) * -(e 1) + (x 0 * e 0 + x 1 * e 1) * e 0 := by ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_zero, inner_R2, rot90_one]
    calc
      x 1 = x 1 * ((e 0) ^ 2 + (e 1) ^ 2) := by rw [hesq, mul_one]
      _ = (x 0 * -(e 1) + x 1 * e 0) * e 0 + (x 0 * e 0 + x 1 * e 1) * e 1 := by ring

lemma norm_sq_decomp_R2 {e : R2} (he : ‖e‖ = 1) (x : R2) :
    ‖x‖ ^ 2 = (inner ℝ x (rot90 e)) ^ 2 + (inner ℝ x e) ^ 2 := by
  have hesq : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    have := norm_sq_R2 e
    rw [he] at this
    linarith
  rw [norm_sq_R2, inner_R2, inner_R2]
  simp
  nlinarith

lemma norm_embed3_one_ge_one (v : R2) : 1 ≤ ‖embed3 1 v‖ := by
  have hsq : 1 ≤ ‖embed3 1 v‖ ^ 2 := by
    rw [norm_sq_R3]
    simp
    positivity
  nlinarith [norm_nonneg (embed3 1 v)]

/-- Normalization map `Φ(v) = (v, 1) / ‖(v, 1)‖ : ℝ² → S²`. -/
def slopeMap (v : R2) : S2 :=
  ⟨‖embed3 1 v‖⁻¹ • embed3 1 v, mem_sphere_zero_iff_norm.mpr (by
    have hpos : 0 < ‖embed3 1 v‖ := lt_of_lt_of_le zero_lt_one (norm_embed3_one_ge_one v)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'])⟩

/-- `Φ : ℝ² → S²` is 1-Lipschitz. -/
lemma slopeMap_lipschitz (v₁ v₂ : R2) :
    dist (slopeMap v₁).1 (slopeMap v₂).1 ≤ dist v₁ v₂ := by
  let z₁ : R3 := embed3 1 v₁
  let z₂ : R3 := embed3 1 v₂
  have hz₁ : 1 ≤ ‖z₁‖ := norm_embed3_one_ge_one v₁
  have hz₂ : 1 ≤ ‖z₂‖ := norm_embed3_one_ge_one v₂
  have hz₁_pos : 0 < ‖z₁‖ := by linarith
  have hz₂_pos : 0 < ‖z₂‖ := by linarith
  have hdiff_sq : ‖z₁ - z₂‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 := by
    rw [norm_sq_R3, norm_sq_R2]
    simp [z₁, z₂]
  have h1 : ‖z₁ - z₂‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 - 2 * inner ℝ z₁ z₂ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm z₁ z₂]
    ring
  have h2 : ‖(slopeMap v₁).1 - (slopeMap v₂).1‖ ^ 2 =
      2 - 2 * (‖z₁‖⁻¹ * ‖z₂‖⁻¹ * inner ℝ z₁ z₂) := by
    have hn₁ : ‖(slopeMap v₁).1‖ = 1 := mem_sphere_zero_iff_norm.mp (slopeMap v₁).2
    have hn₂ : ‖(slopeMap v₂).1‖ = 1 := mem_sphere_zero_iff_norm.mp (slopeMap v₂).2
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (slopeMap v₁).1 (slopeMap v₂).1, hn₁, hn₂]
    have hinner : inner ℝ (slopeMap v₁).1 (slopeMap v₂).1 = ‖z₁‖⁻¹ * ‖z₂‖⁻¹ * inner ℝ z₁ z₂ := by
      simp only [slopeMap, z₁, z₂, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hinner]
    ring
  have hprod : ‖z₁‖ * ‖z₂‖ * ‖(slopeMap v₁).1 - (slopeMap v₂).1‖ ^ 2 =
      ‖v₁ - v₂‖ ^ 2 - (‖z₁‖ - ‖z₂‖) ^ 2 := by
    rw [h2, ← hdiff_sq, h1]
    have hne1 : ‖z₁‖ ≠ 0 := hz₁_pos.ne'
    have hne2 : ‖z₂‖ ≠ 0 := hz₂_pos.ne'
    field_simp
    ring
  have hsq_le : ‖(slopeMap v₁).1 - (slopeMap v₂).1‖ ^ 2 ≤ ‖v₁ - v₂‖ ^ 2 := by
    have hge1 : 1 ≤ ‖z₁‖ * ‖z₂‖ := by nlinarith
    have hnn : 0 ≤ ‖(slopeMap v₁).1 - (slopeMap v₂).1‖ ^ 2 := sq_nonneg _
    have hsq0 : 0 ≤ (‖z₁‖ - ‖z₂‖) ^ 2 := sq_nonneg _
    nlinarith
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg ((slopeMap v₁).1 - (slopeMap v₂).1), norm_nonneg (v₁ - v₂)]

/-- Predicate that no two linearly independent symmetric directions exist inside `K` at `c`. -/
def NoTwoIndepSymmDirs (K : Set R3) (c : R3) : Prop :=
  ∀ w₁ w₂ : R3, LinearIndependent ℝ ![w₁, w₂] →
    c + w₁ ∈ K → c - w₁ ∈ K → c + w₂ ∈ K → c - w₂ ∈ K → False

/-- Set of sphere directions arising from boundary points at height `q` with symmetric slope
    step `1 / (m + 1)` and `NoTwoIndepSymmDirs`. -/
def sliceDirSet (K : Set R3) (m : ℕ) (q : ℝ) : Set S2 :=
  {u : S2 | ∃ c' : R2, ∃ v : R2,
    embed3 q c' ∈ frontier K ∧
    NoTwoIndepSymmDirs K (embed3 q c') ∧
    embed3 q c' + (1 / ((m : ℝ) + 1)) • embed3 1 v ∈ K ∧
    embed3 q c' - (1 / ((m : ℝ) + 1)) • embed3 1 v ∈ K ∧
    (u = slopeMap v ∨ u.1 = -(slopeMap v).1)}

/-- Two distinct vectors `(v₁, 1)` and `(v₂, 1)` scaled by `a ≠ 0` are linearly independent. -/
lemma linIndep_embed3_one {a : ℝ} (ha : a ≠ 0) {v₁ v₂ : R2} (hne : v₁ ≠ v₂) :
    LinearIndependent ℝ ![a • embed3 1 v₁, a • embed3 1 v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have h2 : g 0 * a + g 1 * a = 0 := by
    have := congrArg (fun x : R3 => x 2) hg
    simpa [embed3] using this
  have hsum : g 0 + g 1 = 0 := by
    have : (g 0 + g 1) * a = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right ha
  have h0 : g 0 * (a * (v₁ 0 - v₂ 0)) = 0 := by
    have := congrArg (fun x : R3 => x 0) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, embed3_zero, PiLp.zero_apply] at this
    have hg1 : g 1 = -g 0 := by linarith
    rw [hg1] at this
    linarith
  have h1 : g 0 * (a * (v₁ 1 - v₂ 1)) = 0 := by
    have := congrArg (fun x : R3 => x 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, embed3_one, PiLp.zero_apply] at this
    have hg1 : g 1 = -g 0 := by linarith
    rw [hg1] at this
    linarith
  have hg0 : g 0 = 0 := by
    by_contra hg0ne
    have hv0 : v₁ 0 = v₂ 0 := by
      have := (mul_eq_zero.mp h0).resolve_left hg0ne
      have := (mul_eq_zero.mp this).resolve_left ha
      linarith
    have hv1 : v₁ 1 = v₂ 1 := by
      have := (mul_eq_zero.mp h1).resolve_left hg0ne
      have := (mul_eq_zero.mp this).resolve_left ha
      linarith
    exact hne (by ext i; fin_cases i <;> assumption)
  intro i
  fin_cases i
  · exact hg0
  · change g 1 = 0; linarith

/-- A nonzero horizontal vector `(d, 0)` and a sloped vector `a • (v, 1)` (`a ≠ 0`) are linearly independent. -/
lemma linIndep_horiz_sloped {d : R2} (hd : d ≠ 0) {a : ℝ} (ha : a ≠ 0) (v : R2) :
    LinearIndependent ℝ ![embed3 0 d, a • embed3 1 v] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have h2 : g 1 * a = 0 := by
    have := congrArg (fun x : R3 => x 2) hg
    simpa [embed3] using this
  have hg1 : g 1 = 0 := (mul_eq_zero.mp h2).resolve_right ha
  have hg0 : g 0 = 0 := by
    by_contra hg0ne
    have h0 : g 0 * d 0 = 0 := by
      have := congrArg (fun x : R3 => x 0) hg
      simpa [hg1, embed3] using this
    have h1 : g 0 * d 1 = 0 := by
      have := congrArg (fun x : R3 => x 1) hg
      simpa [hg1, embed3] using this
    exact hd (by
      ext i
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left hg0ne
      · exact (mul_eq_zero.mp h1).resolve_left hg0ne)
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

section Profile2D

/-- Boundary profile function `ψ_e(t)` of a 2D convex body `Q` around `oq` in direction `e`. -/
def sliceProfile (Q : Set R2) (oq e : R2) (t : ℝ) : ℝ :=
  sSup {y : ℝ | oq + t • rot90 e + y • e ∈ Q}

/-- Open half-strip `W_e` of half-width `r₀ / 2` in direction `e`. -/
def sliceStrip (oq : R2) (r₀ : ℝ) (e : R2) : Set R2 :=
  {x : R2 | |inner ℝ (x - oq) (rot90 e)| < r₀ / 2} ∩ {x : R2 | 0 < inner ℝ (x - oq) e}

lemma isOpen_sliceStrip (oq : R2) (r₀ : ℝ) (e : R2) : IsOpen (sliceStrip oq r₀ e) := by
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt
      (Continuous.abs (Continuous.inner (continuous_id.sub continuous_const) continuous_const))
      continuous_const
  · exact isOpen_lt continuous_const
      (Continuous.inner (continuous_id.sub continuous_const) continuous_const)

lemma sliceProfile_strip_int {Q : Set R2} {oq e : R2} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q) (he : ‖e‖ = 1)
    {t y : ℝ} (ht : |t| ≤ 3 / 2 * r₀) (hy0 : 0 ≤ y) (hy1 : y ≤ r₀) :
    oq + t • rot90 e + y • e ∈ interior Q := by
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : oq + t • rot90 e + y • e - oq = t • rot90 e + y • e := by abel
  rw [hsub]
  have hsq : ‖t • rot90 e + y • e‖ ^ 2 = t ^ 2 + y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm e (rot90 e), inner_rot90 e, norm_rot90 e, he]
    ring
  have ht2 : t ^ 2 ≤ (3 / 2 * r₀) ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hy2 : y ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hy0 hy1 2
  have hlt : ‖t • rot90 e + y • e‖ ^ 2 < (2 * r₀) ^ 2 := by nlinarith
  nlinarith [norm_nonneg (t • rot90 e + y • e)]

lemma sliceProfile_bdd_nonempty {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {t : ℝ} (ht : |t| ≤ 3 / 2 * r₀) :
    BddAbove {y : ℝ | oq + t • rot90 e + y • e ∈ Q} ∧
    {y : ℝ | oq + t • rot90 e + y • e ∈ Q}.Nonempty := by
  constructor
  · refine ⟨R₀, fun y hy => ?_⟩
    have hnorm : ‖oq + t • rot90 e + y • e - oq‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hQ_sub hy
    have hsub : oq + t • rot90 e + y • e - oq = t • rot90 e + y • e := by abel
    rw [hsub] at hnorm
    have hinner : inner ℝ (t • rot90 e + y • e) e = y := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm e (rot90 e), inner_rot90 e, real_inner_self_eq_norm_sq, he]
      ring
    have hcs := abs_real_inner_le_norm (t • rot90 e + y • e) e
    rw [hinner, he, mul_one] at hcs
    linarith [(abs_le.mp hcs).2]
  · exact ⟨r₀, interior_subset (s := Q) (sliceProfile_strip_int hr₀ hball he ht hr₀.le le_rfl)⟩

lemma sliceProfile_mem {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hQ_closed : IsClosed Q) (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {t : ℝ} (ht : |t| ≤ 3 / 2 * r₀) :
    oq + t • rot90 e + sliceProfile Q oq e t • e ∈ Q := by
  obtain ⟨hbdd, hne⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he ht
  have hcl_set : IsClosed {y : ℝ | oq + t • rot90 e + y • e ∈ Q} := by
    have hcont : Continuous (fun y : ℝ => oq + t • rot90 e + y • e) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hQ_closed.preimage hcont
  exact hcl_set.csSup_mem hne hbdd

lemma sliceProfile_bounds {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {t : ℝ} (ht : |t| ≤ 3 / 2 * r₀) :
    r₀ ≤ sliceProfile Q oq e t ∧ sliceProfile Q oq e t ≤ R₀ := by
  obtain ⟨hbdd, hne⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he ht
  constructor
  · exact le_csSup hbdd (interior_subset (s := Q) (sliceProfile_strip_int hr₀ hball he ht hr₀.le le_rfl))
  · refine csSup_le hne (fun y hy => ?_)
    have hnorm : ‖oq + t • rot90 e + y • e - oq‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hQ_sub hy
    have hsub : oq + t • rot90 e + y • e - oq = t • rot90 e + y • e := by abel
    rw [hsub] at hnorm
    have hinner : inner ℝ (t • rot90 e + y • e) e = y := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm e (rot90 e), inner_rot90 e, real_inner_self_eq_norm_sq, he]
      ring
    have hcs := abs_real_inner_le_norm (t • rot90 e + y • e) e
    rw [hinner, he, mul_one] at hcs
    linarith [(abs_le.mp hcs).2]

lemma sliceProfile_concave {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {t₁ t₂ α β : ℝ} (ht₁ : |t₁| ≤ 3 / 2 * r₀) (ht₂ : |t₂| ≤ 3 / 2 * r₀)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    α * sliceProfile Q oq e t₁ + β * sliceProfile Q oq e t₂ ≤
      sliceProfile Q oq e (α * t₁ + β * t₂) := by
  have ht_mid : |α * t₁ + β * t₂| ≤ 3 / 2 * r₀ := by
    calc
      |α * t₁ + β * t₂| ≤ |α * t₁| + |β * t₂| := abs_add_le _ _
      _ = α * |t₁| + β * |t₂| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
      _ ≤ α * (3 / 2 * r₀) + β * (3 / 2 * r₀) := by nlinarith
      _ = 3 / 2 * r₀ := by nlinarith
  obtain ⟨hbdd, _⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he ht_mid
  apply le_csSup hbdd
  have hpt1 := sliceProfile_mem hQ_closed hr₀ hball hQ_sub he ht₁
  have hpt2 := sliceProfile_mem hQ_closed hr₀ hball hQ_sub he ht₂
  have hcomb : oq + (α * t₁ + β * t₂) • rot90 e +
      (α * sliceProfile Q oq e t₁ + β * sliceProfile Q oq e t₂) • e =
      α • (oq + t₁ • rot90 e + sliceProfile Q oq e t₁ • e) +
      β • (oq + t₂ • rot90 e + sliceProfile Q oq e t₂ • e) := by
    have h1 : α • oq + β • oq = oq := by rw [← add_smul, hαβ, one_smul]
    calc
      oq + (α * t₁ + β * t₂) • rot90 e +
          (α * sliceProfile Q oq e t₁ + β * sliceProfile Q oq e t₂) • e
          = (α • oq + β • oq) + (α * t₁ + β * t₂) • rot90 e +
            (α * sliceProfile Q oq e t₁ + β * sliceProfile Q oq e t₂) • e := by rw [h1]
      _ = α • (oq + t₁ • rot90 e + sliceProfile Q oq e t₁ • e) +
          β • (oq + t₂ • rot90 e + sliceProfile Q oq e t₂ • e) := by module
  show oq + (α * t₁ + β * t₂) • rot90 e +
    (α * sliceProfile Q oq e t₁ + β * sliceProfile Q oq e t₂) • e ∈ Q
  rw [hcomb]
  exact hQ_conv hpt1 hpt2 hα hβ hαβ

lemma sliceProfile_lip {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {t₁ t₂ : ℝ} (ht₁ : |t₁| ≤ r₀) (ht₂ : |t₂| ≤ r₀) :
    |sliceProfile Q oq e t₂ - sliceProfile Q oq e t₁| ≤ (2 * R₀ / r₀) * |t₂ - t₁| := by
  have h_one_side : ∀ {s₁ s₂ : ℝ}, |s₁| ≤ r₀ → |s₂| ≤ r₀ → s₁ ≠ s₂ →
      sliceProfile Q oq e s₂ - sliceProfile Q oq e s₁ ≤ (2 * R₀ / r₀) * |s₂ - s₁| := by
    intro s₁ s₂ hs₁ hs₂ hne
    let δ : ℝ := |s₂ - s₁|
    have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    let sgn : ℝ := if s₁ < s₂ then 1 else -1
    let s₀ : ℝ := s₁ - (r₀ / 2) * sgn
    have hs₀_abs : |s₀| ≤ 3 / 2 * r₀ := by
      have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      calc
        |s₀| ≤ |s₁| + |(r₀ / 2) * sgn| := abs_sub s₁ ((r₀ / 2) * sgn)
        _ = |s₁| + r₀ / 2 := by rw [abs_mul, hsgn_abs, mul_one, abs_of_pos (half_pos hr₀)]
        _ ≤ 3 / 2 * r₀ := by linarith
    have hs₁_eq : s₁ = (δ / (δ + r₀ / 2)) * s₀ + ((r₀ / 2) / (δ + r₀ / 2)) * s₂ := by
      have hden_pos : 0 < δ + r₀ / 2 := by positivity
      have hsgn_diff : s₂ - s₁ = sgn * δ := by
        dsimp only [sgn, δ]
        split_ifs with hlt
        · rw [one_mul, abs_of_pos (sub_pos.mpr hlt)]
        · push Not at hlt
          have hlt' : s₂ < s₁ := lt_of_le_of_ne hlt hne.symm
          rw [abs_of_neg (sub_neg.mpr hlt')]; ring
      dsimp only [s₀]
      field_simp
      nlinarith [hsgn_diff]
    have hden_pos : 0 < δ + r₀ / 2 := by positivity
    have hconc := sliceProfile_concave hQ_closed hQ_conv hr₀ hball hQ_sub he (t₁ := s₀) (t₂ := s₂)
      hs₀_abs (by linarith) (div_nonneg hδ.le hden_pos.le) (div_nonneg (half_pos hr₀).le hden_pos.le)
      (by field_simp)
    rw [← hs₁_eq] at hconc
    have hb0 := sliceProfile_bounds hr₀ hball hQ_sub he hs₀_abs
    have hb1 := sliceProfile_bounds hr₀ hball hQ_sub he (by linarith : |s₁| ≤ 3 / 2 * r₀)
    have hmul := mul_le_mul_of_nonneg_right hconc hden_pos.le
    have hsimp : ((δ / (δ + r₀ / 2)) * sliceProfile Q oq e s₀ +
        (r₀ / 2) / (δ + r₀ / 2) * sliceProfile Q oq e s₂) * (δ + r₀ / 2) =
        δ * sliceProfile Q oq e s₀ + (r₀ / 2) * sliceProfile Q oq e s₂ := by
      field_simp
    rw [hsimp] at hmul
    have hstep1 : (r₀ / 2) * (sliceProfile Q oq e s₂ - sliceProfile Q oq e s₁) ≤
        δ * (sliceProfile Q oq e s₁ - sliceProfile Q oq e s₀) := by linarith
    have hstep2 : δ * (sliceProfile Q oq e s₁ - sliceProfile Q oq e s₀) ≤ δ * R₀ := by nlinarith
    have hstep3 : (r₀ / 2) * (sliceProfile Q oq e s₂ - sliceProfile Q oq e s₁) ≤ δ * R₀ :=
      le_trans hstep1 hstep2
    have hr2 : 0 < r₀ / 2 := half_pos hr₀
    have hdiv : sliceProfile Q oq e s₂ - sliceProfile Q oq e s₁ ≤ (δ * R₀) / (r₀ / 2) :=
      (le_div_iff₀ hr2).mpr (by linarith)
    have heq : (δ * R₀) / (r₀ / 2) = (2 * R₀ / r₀) * δ := by field_simp
    linarith
  by_cases heq : t₁ = t₂
  · subst heq; simp
  · rw [abs_le]
    constructor
    · have h1 := h_one_side ht₂ ht₁ (Ne.symm heq)
      rw [abs_sub_comm] at h1
      linarith
    · exact h_one_side ht₁ ht₂ heq

lemma sliceProfile_graph {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {p : R2} (hp_fr : p ∈ frontier Q) (hpW : p ∈ sliceStrip oq r₀ e) :
    let t := inner ℝ (p - oq) (rot90 e)
    |t| < r₀ / 2 ∧ p = oq + t • rot90 e + sliceProfile Q oq e t • e := by
  dsimp only
  refine ⟨hpW.1, ?_⟩
  let t := inner ℝ (p - oq) (rot90 e)
  let y := inner ℝ (p - oq) e
  have hp_eq : p = oq + t • rot90 e + y • e := by
    have hdec := decomp_R2 he (p - oq)
    have : p = oq + (p - oq) := by abel
    rw [this, hdec, add_assoc]
  have ht_lt : |t| < r₀ / 2 := hpW.1
  have ht_bound : |t| ≤ 3 / 2 * r₀ := by linarith
  have hpQ : p ∈ Q := by
    rw [frontier_eq_diff_interior_of_isClosed hQ_closed] at hp_fr
    exact hp_fr.1
  obtain ⟨hbdd, _⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he ht_bound
  have hy_le : y ≤ sliceProfile Q oq e t := le_csSup hbdd (by simpa [← hp_eq] using hpQ)
  have hy_pos : 0 < y := hpW.2
  have hy_eq : y = sliceProfile Q oq e t := by
    by_contra hne
    have hy_lt : y < sliceProfile Q oq e t := lt_of_le_of_ne hy_le hne
    have hψ_pos : 0 < sliceProfile Q oq e t := lt_trans hy_pos hy_lt
    have hbase_int : oq + t • rot90 e ∈ interior Q := by
      simpa using sliceProfile_strip_int hr₀ hball he ht_bound le_rfl hr₀.le
    have htop_Q : oq + t • rot90 e + sliceProfile Q oq e t • e ∈ Q :=
      sliceProfile_mem hQ_closed hr₀ hball hQ_sub he ht_bound
    let s : ℝ := 1 - y / sliceProfile Q oq e t
    have hs0 : 0 < s := sub_pos.mpr ((div_lt_one hψ_pos).mpr hy_lt)
    have hs1 : s ≤ 1 := by
      have : 0 ≤ y / sliceProfile Q oq e t := div_nonneg hy_pos.le hψ_pos.le
      linarith
    have hcomb : p = (1 - s) • (oq + t • rot90 e + sliceProfile Q oq e t • e) +
        s • (oq + t • rot90 e) := by
      have h1ms : 1 - s = y / sliceProfile Q oq e t := by ring
      rw [hp_eq, h1ms, smul_add, smul_smul, div_mul_cancel₀ _ hψ_pos.ne']
      have hadd : (y / sliceProfile Q oq e t) • (oq + t • rot90 e) + s • (oq + t • rot90 e) =
          oq + t • rot90 e := by
        rw [← add_smul]
        have : y / sliceProfile Q oq e t + s = 1 := by ring
        rw [this, one_smul]
      calc
        oq + t • rot90 e + y • e = (oq + t • rot90 e) + y • e := rfl
        _ = ((y / sliceProfile Q oq e t) • (oq + t • rot90 e) + s • (oq + t • rot90 e)) + y • e := by
          rw [hadd]
        _ = (y / sliceProfile Q oq e t) • (oq + t • rot90 e) + y • e + s • (oq + t • rot90 e) := by
          abel
    have hp_int : p ∈ interior Q := by
      rw [hcomb]
      exact convex_interior_segment_mem hQ_conv hbase_int htop_Q hs0 hs1
    exact hp_fr.2 hp_int
  rw [← hy_eq]
  exact hp_eq

lemma sliceStrip_finite_cover {Q : Set R2} {oq : R2} {r₀ : ℝ}
    (hQ_comp : IsCompact Q) (hoq_int : oq ∈ interior Q) (hr₀ : 0 < r₀) :
    ∃ E_fin : Set R2, E_fin.Finite ∧ (∀ e ∈ E_fin, ‖e‖ = 1) ∧
      frontier Q ⊆ ⋃ e ∈ E_fin, sliceStrip oq r₀ e := by
  have hfrQ_comp : IsCompact (frontier Q) :=
    hQ_comp.of_isClosed_subset isClosed_frontier (by
      rw [frontier_eq_diff_interior_of_isClosed hQ_comp.isClosed]; exact sdiff_subset)
  have hcover_all : frontier Q ⊆ ⋃ e ∈ {e : R2 | ‖e‖ = 1}, sliceStrip oq r₀ e := by
    intro p hp
    have hp_ne : p ≠ oq := fun h => hp.2 (h ▸ hoq_int)
    have hnorm_pos : 0 < ‖p - oq‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne)
    let e : R2 := ‖p - oq‖⁻¹ • (p - oq)
    have he : ‖e‖ = 1 := by
      dsimp only [e]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    rw [mem_iUnion₂]
    refine ⟨e, he, ?_, ?_⟩
    · show |inner ℝ (p - oq) (rot90 e)| < r₀ / 2
      have horth : inner ℝ (p - oq) (rot90 e) = 0 := by
        have hpe : p - oq = ‖p - oq‖ • e := by
          dsimp only [e]
          rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        rw [hpe, real_inner_smul_left, inner_rot90 e, mul_zero]
      rw [horth, abs_zero]
      exact half_pos hr₀
    · show 0 < inner ℝ (p - oq) e
      have hpe : p - oq = ‖p - oq‖ • e := by
        dsimp only [e]
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      rw [hpe, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
      exact hnorm_pos
  obtain ⟨E_fin, hE_sub, hE_fin, hE_cover⟩ :=
    hfrQ_comp.elim_finite_subcover_image (fun e _ => isOpen_sliceStrip oq r₀ e) hcover_all
  exact ⟨E_fin, hE_fin, fun e he => hE_sub he, hE_cover⟩

end Profile2D

end
end Hadwiger3D.SegmentFreeAux
end

section
open Set Metric Topology MeasureTheory
open scoped ENNReal

namespace Hadwiger3D.SegmentFreeAux

noncomputable section

/-- Extract an interior basepoint `oq` and slice properties when `sliceDirSet K m q` is nonempty. -/
private lemma slice_setup {K : Set R3} (hK : IsConvexBody K) {m : ℕ} {q : ℝ}
    (hne : (sliceDirSet K m q).Nonempty) :
    let Q : Set R2 := {x' : R2 | embed3 q x' ∈ K}
    ∃ oq : R2,
      IsCompact Q ∧ Convex ℝ Q ∧ oq ∈ interior Q ∧
      (∀ x' : R2, embed3 q x' ∈ frontier K → x' ∈ frontier Q) := by
  dsimp only
  let Q : Set R2 := {x' : R2 | embed3 q x' ∈ K}
  let step : ℝ := 1 / ((m : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  obtain ⟨u₀, c₀', v₀, _, _, hp_plus, hp_minus, _⟩ := hne
  let p_plus := embed3 q c₀' + step • embed3 1 v₀
  let p_minus := embed3 q c₀' - step • embed3 1 v₀
  have hp_plus_2 : q < p_plus 2 := by
    have : p_plus 2 = q + step := by simp [p_plus, embed3]
    linarith
  have hp_minus_2 : p_minus 2 < q := by
    have : p_minus 2 = q - step := by simp [p_minus, embed3]
    linarith
  have hcl : closure (interior K) = K := closure_interior_eq_of_convex hK.1.isClosed hK.2.1 hK.2.2
  have exists_int_lt : ∃ y_lo ∈ interior K, y_lo 2 < q := by
    have hmem : p_minus ∈ closure (interior K) := hcl.symm ▸ hp_minus
    rcases Metric.mem_closure_iff.mp hmem (q - p_minus 2) (sub_pos.mpr hp_minus_2) with
      ⟨y, hy_int, hydist⟩
    refine ⟨y, hy_int, ?_⟩
    have hcoord : |p_minus 2 - y 2| ≤ dist p_minus y := by
      rw [dist_eq_norm]
      have hsq := norm_sq_R3 (p_minus - y)
      have hle : (p_minus 2 - y 2) ^ 2 ≤ ‖p_minus - y‖ ^ 2 := by
        simp only [PiLp.sub_apply] at hsq
        nlinarith [sq_nonneg (p_minus 0 - y 0), sq_nonneg (p_minus 1 - y 1)]
      nlinarith [abs_nonneg (p_minus 2 - y 2), sq_abs (p_minus 2 - y 2), norm_nonneg (p_minus - y)]
    rw [abs_le] at hcoord
    linarith
  have exists_int_gt : ∃ y_hi ∈ interior K, q < y_hi 2 := by
    have hmem : p_plus ∈ closure (interior K) := hcl.symm ▸ hp_plus
    rcases Metric.mem_closure_iff.mp hmem (p_plus 2 - q) (sub_pos.mpr hp_plus_2) with
      ⟨y, hy_int, hydist⟩
    refine ⟨y, hy_int, ?_⟩
    have hcoord : |p_plus 2 - y 2| ≤ dist p_plus y := by
      rw [dist_eq_norm]
      have hsq := norm_sq_R3 (p_plus - y)
      have hle : (p_plus 2 - y 2) ^ 2 ≤ ‖p_plus - y‖ ^ 2 := by
        simp only [PiLp.sub_apply] at hsq
        nlinarith [sq_nonneg (p_plus 0 - y 0), sq_nonneg (p_plus 1 - y 1)]
      nlinarith [abs_nonneg (p_plus 2 - y 2), sq_abs (p_plus 2 - y 2), norm_nonneg (p_plus - y)]
    rw [abs_le] at hcoord
    linarith
  rcases exists_int_lt with ⟨y_lo, hy_lo_int, hy_lo_2⟩
  rcases exists_int_gt with ⟨y_hi, hy_hi_int, hy_hi_2⟩
  let lam : ℝ := (q - y_lo 2) / (y_hi 2 - y_lo 2)
  have hden : 0 < y_hi 2 - y_lo 2 := by linarith
  have hlam0 : 0 < lam := div_pos (by linarith) hden
  have hlam1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
  let p_q : R3 := (1 - lam) • y_lo + lam • y_hi
  have hpq_int : p_q ∈ interior K :=
    hK.2.1.interior hy_lo_int hy_hi_int (sub_nonneg.mpr hlam1.le) hlam0.le (by ring)
  have hpq_2 : p_q 2 = q := by
    simp only [p_q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lam]
    field_simp
    ring
  let oq : R2 := proj2 p_q
  have hoq_embed : embed3 q oq = p_q := by
    rw [← hpq_2]; exact embed3_proj2 p_q
  have hQ_closed : IsClosed Q := hK.1.isClosed.preimage (continuous_embed3 q)
  have hQ_conv : Convex ℝ Q := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    change embed3 q (a • x₁ + b • x₂) ∈ K
    rw [embed3_affine_comb q hab x₁ x₂]
    exact hK.2.1 hx₁ hx₂ ha hb hab
  have hQ_bdd : Bornology.IsBounded Q := by
    rcases hK.1.isBounded.subset_closedBall (0 : R3) with ⟨R, hR⟩
    rw [Metric.isBounded_iff_subset_closedBall oq]
    refine ⟨R + ‖oq‖, fun x' hx' => ?_⟩
    have hnorm3 : ‖embed3 q x'‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hx'
    have hnorm2 : ‖x'‖ ≤ ‖embed3 q x'‖ := by
      have hsq3 := norm_sq_R3 (embed3 q x')
      have hsq2 := norm_sq_R2 x'
      simp only [embed3_zero, embed3_one, embed3_two] at hsq3
      nlinarith [sq_nonneg q, norm_nonneg x', norm_nonneg (embed3 q x')]
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖x' - oq‖ ≤ ‖x'‖ + ‖oq‖ := norm_sub_le x' oq
      _ ≤ R + ‖oq‖ := by linarith
  have hQ_comp : IsCompact Q := Metric.isCompact_of_isClosed_isBounded hQ_closed hQ_bdd
  have hoq_int : oq ∈ interior Q := by
    have hopen : IsOpen (embed3 q ⁻¹' interior K) := isOpen_interior.preimage (continuous_embed3 q)
    have hsub : embed3 q ⁻¹' interior K ⊆ Q := fun x hx => interior_subset (s := K) hx
    have hmem : oq ∈ embed3 q ⁻¹' interior K := by
      show embed3 q oq ∈ interior K
      rwa [hoq_embed]
    exact interior_maximal hsub hopen hmem
  refine ⟨oq, hQ_comp, hQ_conv, hoq_int, ?_⟩
  intro x' hx'
  have hx'Q : x' ∈ Q := by
    rw [frontier_eq_diff_interior_of_isClosed hK.1.isClosed] at hx'
    exact hx'.1
  rw [frontier_eq_diff_interior_of_isClosed hQ_closed]
  refine ⟨hx'Q, fun hx'int => ?_⟩
  have hx'notint : embed3 q x' ∉ interior K := hx'.2
  by_cases heq : x' = oq
  · subst heq
    exact hx'notint (hoq_embed.symm ▸ hpq_int)
  · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx'int
    rcases hx'int with ⟨r, hr, hball⟩
    have hpos : 0 < ‖x' - oq‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    let η : ℝ := r / (2 * ‖x' - oq‖)
    have hη : 0 < η := div_pos hr (by positivity)
    let z' : R2 := x' + η • (x' - oq)
    have hz'Q : z' ∈ Q := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z' - x' = η • (x' - oq) := by simp [z']
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
      dsimp only [η]
      have : ‖x' - oq‖ ≠ 0 := hpos.ne'
      field_simp
      linarith
    have hden1 : (0 : ℝ) < 1 + η := by positivity
    have hx'_comb : x' = (1 - η / (1 + η)) • z' + (η / (1 + η)) • oq := by
      have h1 : 1 - η / (1 + η) = 1 / (1 + η) := by field_simp; ring
      rw [h1]
      dsimp only [z']
      rw [smul_add, smul_smul, smul_sub]
      have hc1 : 1 / (1 + η) + 1 / (1 + η) * η = 1 := by field_simp
      have hc2 : 1 / (1 + η) * η = η / (1 + η) := by ring
      rw [hc2]
      calc
        x' = (1 : ℝ) • x' := (one_smul ℝ x').symm
        _ = (1 / (1 + η) + η / (1 + η)) • x' := by rw [← hc2, hc1]
        _ = (1 / (1 + η)) • x' + ((η / (1 + η)) • x' - (η / (1 + η)) • oq) +
            (η / (1 + η)) • oq := by rw [add_smul]; abel
    have hcomb : embed3 q x' =
        (1 - η / (1 + η)) • embed3 q z' + (η / (1 + η)) • embed3 q oq := by
      conv_lhs => rw [hx'_comb]
      exact embed3_affine_comb q (by ring) z' oq
    have hint : embed3 q x' ∈ interior K := by
      rw [hcomb]
      exact convex_interior_segment_mem hK.2.1 (hoq_embed.symm ▸ hpq_int) hz'Q
        (div_pos hη hden1) (by rw [div_le_one hden1]; linarith)
    exact hx'notint hint

private lemma convex_comb_symm_left {t₁ t₂ u : ℝ} (hu : u ≠ 0) :
    (1 / 2 + (t₂ - t₁) / (4 * u)) * ((t₁ + t₂) / 2 - u) +
    (1 - (1 / 2 + (t₂ - t₁) / (4 * u))) * ((t₁ + t₂) / 2 + u) = t₁ := by
  field_simp
  ring

private lemma convex_comb_symm_right {t₁ t₂ u : ℝ} (hu : u ≠ 0) :
    (1 - (1 / 2 + (t₂ - t₁) / (4 * u))) * ((t₁ + t₂) / 2 - u) +
    (1 / 2 + (t₂ - t₁) / (4 * u)) * ((t₁ + t₂) / 2 + u) = t₂ := by
  field_simp
  ring

private lemma h_upper_of_bounds {a b c h M t₁ t₂ x : ℝ}
    (h1 : (a + b) / 2 + h ≤ c) (h2 : c - a ≤ M * (x - t₁)) (h3 : c - b ≤ M * (t₂ - x)) :
    h ≤ M * (t₂ - t₁) / 2 := by
  linarith

private lemma h_lower_of_bounds {a b c h M t₁ t₂ x : ℝ}
    (h1 : (a + b) / 2 - h ≤ c) (h2 : c - a ≤ M * (x - t₁)) (h3 : c - b ≤ M * (t₂ - x)) :
    -(M * (t₂ - t₁) / 2) ≤ h := by
  linarith

private lemma norm_sq_bound_of_sh {s h M m1 d L : ℝ}
    (hs2 : s ^ 2 ≤ (d / 2) ^ 2) (hh2 : h ^ 2 ≤ (M * d / 2) ^ 2)
    (hLsq : L ^ 2 = m1 ^ 2 * (1 + M ^ 2)) :
    (2 * m1 * s) ^ 2 + (2 * m1 * h) ^ 2 ≤ (L * d) ^ 2 := by
  nlinarith [sq_nonneg m1]

private lemma slice_slope_s_le {K : Set R3}
    {m : ℕ} {q r₀ R₀ : ℝ} {oq e : R2}
    (hQ_closed : IsClosed {x' : R2 | embed3 q x' ∈ K})
    (hQ_conv : Convex ℝ {x' : R2 | embed3 q x' ∈ K})
    (hr₀ : 0 < r₀)
    (hball : Metric.ball oq (2 * r₀) ⊆ interior {x' : R2 | embed3 q x' ∈ K})
    (hQ_sub : {x' : R2 | embed3 q x' ∈ K} ⊆ Metric.closedBall oq R₀)
    (he : ‖e‖ = 1)
    {t₁ t₂ s : ℝ} (hlt : t₁ < t₂)
    (hts_plus_abs : |(t₁ + t₂) / 2 + s| < r₀)
    (hts_minus_abs : |(t₁ + t₂) / 2 - s| < r₀)
    (hsum_le : sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ +
      sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₂ ≤
      sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e ((t₁ + t₂) / 2 + s) +
      sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e ((t₁ + t₂) / 2 - s))
    {v₁ : R2}
    (hno2 : NoTwoIndepSymmDirs K (embed3 q (oq + t₁ • rot90 e +
      sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e)))
    (hv₁p : embed3 q (oq + t₁ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e) +
      (1 / ((m : ℝ) + 1)) • embed3 1 v₁ ∈ K)
    (hv₁m : embed3 q (oq + t₁ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e) -
      (1 / ((m : ℝ) + 1)) • embed3 1 v₁ ∈ K) :
    |s| ≤ (t₂ - t₁) / 2 := by
  by_contra hs_gt
  push Not at hs_gt
  have hs_pos : 0 < |s| := lt_trans (by linarith) hs_gt
  set Q : Set R2 := {x' : R2 | embed3 q x' ∈ K}
  set ψ : ℝ → ℝ := sliceProfile Q oq e
  set step : ℝ := 1 / ((m : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  set tbar : ℝ := (t₁ + t₂) / 2
  set a_lo : ℝ := tbar - |s|
  set a_hi : ℝ := tbar + |s|
  have ha_lo_abs : |a_lo| ≤ 3 / 2 * r₀ := by
    rcases le_or_gt 0 s with hs0 | hs0
    · have : a_lo = tbar - s := by simp only [a_lo, abs_of_nonneg hs0]
      rw [this]; linarith [hts_minus_abs]
    · have : a_lo = tbar + s := by simp only [a_lo, abs_of_neg hs0, sub_neg_eq_add]
      rw [this]; linarith [hts_plus_abs]
  have ha_hi_abs : |a_hi| ≤ 3 / 2 * r₀ := by
    rcases le_or_gt 0 s with hs0 | hs0
    · have : a_hi = tbar + s := by simp only [a_hi, abs_of_nonneg hs0]
      rw [this]; linarith [hts_plus_abs]
    · have : a_hi = tbar - s := by simp only [a_hi, abs_of_neg hs0, ← sub_eq_add_neg]
      rw [this]; linarith [hts_minus_abs]
  have hsum_eq : ψ a_lo + ψ a_hi = ψ (tbar + s) + ψ (tbar - s) := by
    rcases le_or_gt 0 s with hs0 | hs0
    · have h1 : a_lo = tbar - s := by simp only [a_lo, abs_of_nonneg hs0]
      have h2 : a_hi = tbar + s := by simp only [a_hi, abs_of_nonneg hs0]
      rw [h1, h2, add_comm]
    · have h1 : a_lo = tbar + s := by simp only [a_lo, abs_of_neg hs0, sub_neg_eq_add]
      have h2 : a_hi = tbar - s := by simp only [a_hi, abs_of_neg hs0, ← sub_eq_add_neg]
      rw [h1, h2]
  set μ : ℝ := 1 / 2 + (t₂ - t₁) / (4 * |s|) with hμ_def
  have hμ_gt : 1 / 2 < μ := by
    have : 0 < (t₂ - t₁) / (4 * |s|) := div_pos (by linarith) (by positivity)
    linarith
  have hμ_lt : μ < 1 := by
    have : (t₂ - t₁) / (4 * |s|) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have ht1_comb : μ * a_lo + (1 - μ) * a_hi = t₁ :=
    convex_comb_symm_left hs_pos.ne'
  have ht2_comb : (1 - μ) * a_lo + μ * a_hi = t₂ :=
    convex_comb_symm_right hs_pos.ne'
  have hconc1 : μ * ψ a_lo + (1 - μ) * ψ a_hi ≤ ψ t₁ := by
    rw [← ht1_comb]
    exact sliceProfile_concave hQ_closed hQ_conv hr₀ hball hQ_sub he
      (t₁ := a_lo) (t₂ := a_hi) (α := μ) (β := 1 - μ) ha_lo_abs ha_hi_abs
      (by linarith) (by linarith) (by ring)
  have hconc2 : (1 - μ) * ψ a_lo + μ * ψ a_hi ≤ ψ t₂ := by
    rw [← ht2_comb]
    exact sliceProfile_concave hQ_closed hQ_conv hr₀ hball hQ_sub he
      (t₁ := a_lo) (t₂ := a_hi) (α := 1 - μ) (β := μ) ha_lo_abs ha_hi_abs
      (by linarith) (by linarith) (by ring)
  have hψ1_eq : ψ t₁ = μ * ψ a_lo + (1 - μ) * ψ a_hi := by linarith
  let c₁ : R2 := oq + t₁ • rot90 e + ψ t₁ • e
  let p_lo : R2 := oq + a_lo • rot90 e + ψ a_lo • e
  let p_hi : R2 := oq + a_hi • rot90 e + ψ a_hi • e
  have hp_lo_Q : p_lo ∈ Q := sliceProfile_mem hQ_closed hr₀ hball hQ_sub he ha_lo_abs
  have hp_hi_Q : p_hi ∈ Q := sliceProfile_mem hQ_closed hr₀ hball hQ_sub he ha_hi_abs
  have hc1_eq : c₁ = μ • p_lo + (1 - μ) • p_hi := by
    dsimp only [c₁, p_lo, p_hi]
    rw [hψ1_eq, ← ht1_comb]
    have h1 : μ • oq + (1 - μ) • oq = oq := by rw [← add_smul]; simp
    calc
      oq + (μ * a_lo + (1 - μ) * a_hi) • rot90 e + (μ * ψ a_lo + (1 - μ) * ψ a_hi) • e
          = (μ • oq + (1 - μ) • oq) + (μ * a_lo + (1 - μ) * a_hi) • rot90 e +
            (μ * ψ a_lo + (1 - μ) * ψ a_hi) • e := by rw [h1]
      _ = μ • (oq + a_lo • rot90 e + ψ a_lo • e) +
          (1 - μ) • (oq + a_hi • rot90 e + ψ a_hi • e) := by module
  let d : R2 := (1 - μ) • (p_hi - p_lo)
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hinner := congrArg (fun x : R2 => inner ℝ x (rot90 e)) hd0
    have hcalc : inner ℝ (p_hi - p_lo) (rot90 e) = 2 * |s| := by
      have hsub : p_hi - p_lo = (a_hi - a_lo) • rot90 e + (ψ a_hi - ψ a_lo) • e := by
        dsimp only [p_hi, p_lo]; module
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_rot90 e, he, inner_rot90 e]
      have ha_diff : a_hi - a_lo = 2 * |s| := by
        simp only [a_hi, a_lo]; ring
      rw [ha_diff]
      ring
    simp only [d, real_inner_smul_left, hcalc, inner_zero_left] at hinner
    have h1mμ : 0 < 1 - μ := by linarith
    nlinarith
  have hc1_plus_Q : c₁ + d ∈ Q := by
    have hrew : c₁ + d = (2 * μ - 1) • p_lo + (2 - 2 * μ) • p_hi := by
      rw [hc1_eq]; dsimp only [d]; module
    rw [hrew]
    exact hQ_conv hp_lo_Q hp_hi_Q (by linarith) (by linarith) (by ring)
  have hc1_minus_Q : c₁ - d ∈ Q := by
    have hrew : c₁ - d = p_lo := by
      rw [hc1_eq]; dsimp only [d]; module
    rw [hrew]
    exact hp_lo_Q
  have hc1_plus_K : embed3 q c₁ + embed3 0 d ∈ K := by
    rw [← embed3_add, add_zero]; exact hc1_plus_Q
  have hc1_minus_K : embed3 q c₁ - embed3 0 d ∈ K := by
    rw [← embed3_sub, sub_zero]; exact hc1_minus_Q
  exact hno2 (embed3 0 d) (step • embed3 1 v₁)
    (linIndep_horiz_sloped hd_ne hstep_pos.ne' v₁)
    hc1_plus_K hc1_minus_K hv₁p hv₁m

private lemma slice_midpoint_mem {K : Set R3} (hK_conv : Convex ℝ K)
    {q step t₁ t₂ y₁ y₂ s h : ℝ} {oq e v₁ v₂ : R2} (he : ‖e‖ = 1)
    (h1 : embed3 q (oq + t₁ • rot90 e + y₁ • e) + step • embed3 1 v₁ ∈ K)
    (h2 : embed3 q (oq + t₂ • rot90 e + y₂ • e) - step • embed3 1 v₂ ∈ K)
    (hs : s = (1 / 2 * step) * inner ℝ (v₁ - v₂) (rot90 e))
    (hh : h = (1 / 2 * step) * inner ℝ (v₁ - v₂) e) :
    embed3 q (oq + ((t₁ + t₂) / 2 + s) • rot90 e + ((y₁ + y₂) / 2 + h) • e) ∈ K := by
  have hmidK : (1 / 2 : ℝ) • (embed3 q (oq + t₁ • rot90 e + y₁ • e) + step • embed3 1 v₁) +
      (1 / 2 : ℝ) • (embed3 q (oq + t₂ • rot90 e + y₂ • e) - step • embed3 1 v₂) ∈ K :=
    hK_conv h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have hdv_eq : (1 / 2 : ℝ) • (step • (v₁ - v₂)) = s • rot90 e + h • e := by
    rw [smul_smul, hs, hh]
    conv_lhs => rw [decomp_R2 he (v₁ - v₂)]
    rw [smul_add, smul_smul, smul_smul]
  have hpt2 : oq + ((t₁ + t₂) / 2 + s) • rot90 e + ((y₁ + y₂) / 2 + h) • e =
      (1 / 2 : ℝ) • (oq + t₁ • rot90 e + y₁ • e) +
      (1 / 2 : ℝ) • (oq + t₂ • rot90 e + y₂ • e) + (1 / 2 : ℝ) • (step • (v₁ - v₂)) := by
    rw [hdv_eq]
    module
  have heq : embed3 q (oq + ((t₁ + t₂) / 2 + s) • rot90 e + ((y₁ + y₂) / 2 + h) • e) =
      (1 / 2 : ℝ) • (embed3 q (oq + t₁ • rot90 e + y₁ • e) + step • embed3 1 v₁) +
      (1 / 2 : ℝ) • (embed3 q (oq + t₂ • rot90 e + y₂ • e) - step • embed3 1 v₂) := by
    rw [hpt2]
    ext i
    fin_cases i
    · simp [embed3]; ring
    · simp [embed3]; ring
    · simp [embed3]; ring
  rwa [heq]

/-- Lipschitz bound on slopes for two points `t₁ < t₂` on the same strip `W_e` and slope ball. -/
private lemma slice_slope_lip_lt {K : Set R3} (hK : IsConvexBody K)
    {m : ℕ} {q r₀ R₀ : ℝ} {oq e : R2}
    (hQ_closed : IsClosed {x' : R2 | embed3 q x' ∈ K})
    (hQ_conv : Convex ℝ {x' : R2 | embed3 q x' ∈ K})
    (hr₀ : 0 < r₀) (hR₀ : 0 < R₀)
    (hball : Metric.ball oq (2 * r₀) ⊆ interior {x' : R2 | embed3 q x' ∈ K})
    (hQ_sub : {x' : R2 | embed3 q x' ∈ K} ⊆ Metric.closedBall oq R₀)
    (he : ‖e‖ = 1)
    {t₁ t₂ : ℝ} (hlt : t₁ < t₂)
    (ht₁ : t₁ ∈ Set.Ioo (-(r₀ / 2)) (r₀ / 2)) (ht₂ : t₂ ∈ Set.Ioo (-(r₀ / 2)) (r₀ / 2))
    {v₁ v₂ : R2}
    (hno2 : NoTwoIndepSymmDirs K (embed3 q (oq + t₁ • rot90 e +
      sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e)))
    (hv₁p : embed3 q (oq + t₁ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e) +
      (1 / ((m : ℝ) + 1)) • embed3 1 v₁ ∈ K)
    (hv₁m : embed3 q (oq + t₁ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e) -
      (1 / ((m : ℝ) + 1)) • embed3 1 v₁ ∈ K)
    (hv₂p : embed3 q (oq + t₂ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₂ • e) +
      (1 / ((m : ℝ) + 1)) • embed3 1 v₂ ∈ K)
    (hv₂m : embed3 q (oq + t₂ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₂ • e) -
      (1 / ((m : ℝ) + 1)) • embed3 1 v₂ ∈ K)
    (hdv_norm : ‖v₁ - v₂‖ < ((m : ℝ) + 1) * r₀) :
    dist (slopeMap v₁).1 (slopeMap v₂).1 ≤
      (((m : ℝ) + 1) * Real.sqrt (1 + (2 * R₀ / r₀) ^ 2)) * (t₂ - t₁) := by
  let Q : Set R2 := {x' : R2 | embed3 q x' ∈ K}
  let ψ : ℝ → ℝ := sliceProfile Q oq e
  let M : ℝ := 2 * R₀ / r₀
  let L : ℝ := ((m : ℝ) + 1) * Real.sqrt (1 + M ^ 2)
  let tbar : ℝ := (t₁ + t₂) / 2
  have ht₁_abs : |t₁| < r₀ / 2 := abs_lt.mpr ht₁
  have ht₂_abs : |t₂| < r₀ / 2 := abs_lt.mpr ht₂
  have htbar_abs : |tbar| < r₀ / 2 := by
    dsimp only [tbar]
    rw [abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have hden_pos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  let s : ℝ := inner ℝ (v₁ - v₂) (rot90 e) / (2 * ((m : ℝ) + 1))
  let h : ℝ := inner ℝ (v₁ - v₂) e / (2 * ((m : ℝ) + 1))
  have hs_abs : |s| < r₀ / 2 := by
    have hcs := abs_real_inner_le_norm (v₁ - v₂) (rot90 e)
    rw [norm_rot90 e, he, mul_one] at hcs
    dsimp only [s]
    rw [abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
    linarith
  have hts_plus_abs : |tbar + s| < r₀ := by
    calc
      |tbar + s| ≤ |tbar| + |s| := abs_add_le _ _
      _ < r₀ / 2 + r₀ / 2 := add_lt_add htbar_abs hs_abs
      _ = r₀ := by ring
  have hts_minus_abs : |tbar - s| < r₀ := by
    calc
      |tbar - s| ≤ |tbar| + |s| := abs_sub _ _
      _ < r₀ / 2 + r₀ / 2 := add_lt_add htbar_abs hs_abs
      _ = r₀ := by ring
  have hz_plus_Q : oq + (tbar + s) • rot90 e + ((ψ t₁ + ψ t₂) / 2 + h) • e ∈ Q := by
    apply slice_midpoint_mem hK.2.1 he hv₁p hv₂m
    · dsimp only [s]; simp only [div_eq_mul_inv, mul_inv]; ring
    · dsimp only [h]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hz_minus_Q : oq + (tbar - s) • rot90 e + ((ψ t₁ + ψ t₂) / 2 - h) • e ∈ Q := by
    have hmem := slice_midpoint_mem hK.2.1 he hv₂p hv₁m
      (s := -s) (h := -h)
      (by dsimp only [s]; rw [← neg_sub v₁ v₂, inner_neg_left]; simp only [div_eq_mul_inv, mul_inv]; ring)
      (by dsimp only [h]; rw [← neg_sub v₁ v₂, inner_neg_left]; simp only [div_eq_mul_inv, mul_inv]; ring)
    have ht_eq : (t₂ + t₁) / 2 + -s = tbar - s := by dsimp only [tbar]; ring
    have hy_eq : (ψ t₂ + ψ t₁) / 2 + -h = (ψ t₁ + ψ t₂) / 2 - h := by ring
    change embed3 q _ ∈ K
    rwa [← ht_eq, ← hy_eq]
  have hle_plus : (ψ t₁ + ψ t₂) / 2 + h ≤ ψ (tbar + s) := by
    obtain ⟨hbdd, _⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he
      (by linarith : |tbar + s| ≤ 3 / 2 * r₀)
    exact le_csSup hbdd hz_plus_Q
  have hle_minus : (ψ t₁ + ψ t₂) / 2 - h ≤ ψ (tbar - s) := by
    obtain ⟨hbdd, _⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he
      (by linarith : |tbar - s| ≤ 3 / 2 * r₀)
    exact le_csSup hbdd hz_minus_Q
  have hs_le : |s| ≤ (t₂ - t₁) / 2 :=
    slice_slope_s_le hQ_closed hQ_conv hr₀ hball hQ_sub he hlt hts_plus_abs hts_minus_abs
      (by linarith only [hle_plus, hle_minus] : ψ t₁ + ψ t₂ ≤ ψ (tbar + s) + ψ (tbar - s))
      hno2 hv₁p hv₁m
  have htbar_p_lo : t₁ ≤ tbar + s := by dsimp only [tbar]; linarith [(abs_le.mp hs_le).1]
  have htbar_p_hi : tbar + s ≤ t₂ := by dsimp only [tbar]; linarith [(abs_le.mp hs_le).2]
  have htbar_m_lo : t₁ ≤ tbar - s := by dsimp only [tbar]; linarith [(abs_le.mp hs_le).2]
  have htbar_m_hi : tbar - s ≤ t₂ := by dsimp only [tbar]; linarith [(abs_le.mp hs_le).1]
  have hlip_p1 := sliceProfile_lip hQ_closed hQ_conv hr₀ hball hQ_sub he
    (t₁ := t₁) (t₂ := tbar + s) (by linarith) (by linarith)
  have hlip_p2 := sliceProfile_lip hQ_closed hQ_conv hr₀ hball hQ_sub he
    (t₁ := t₂) (t₂ := tbar + s) (by linarith) (by linarith)
  have hlip_m1 := sliceProfile_lip hQ_closed hQ_conv hr₀ hball hQ_sub he
    (t₁ := t₁) (t₂ := tbar - s) (by linarith) (by linarith)
  have hlip_m2 := sliceProfile_lip hQ_closed hQ_conv hr₀ hball hQ_sub he
    (t₁ := t₂) (t₂ := tbar - s) (by linarith) (by linarith)
  have hh_upper : h ≤ M * (t₂ - t₁) / 2 := by
    have hp1 : ψ (tbar + s) - ψ t₁ ≤ M * ((tbar + s) - t₁) := by
      have := (abs_le.mp hlip_p1).2
      rw [abs_of_nonneg (sub_nonneg.mpr htbar_p_lo)] at this
      exact this
    have hp2 : ψ (tbar + s) - ψ t₂ ≤ M * (t₂ - (tbar + s)) := by
      have := (abs_le.mp hlip_p2).2
      rw [abs_of_nonpos (sub_nonpos.mpr htbar_p_hi), neg_sub] at this
      exact this
    exact h_upper_of_bounds hle_plus hp1 hp2
  have hh_lower : -(M * (t₂ - t₁) / 2) ≤ h := by
    have hm1 : ψ (tbar - s) - ψ t₁ ≤ M * ((tbar - s) - t₁) := by
      have := (abs_le.mp hlip_m1).2
      rw [abs_of_nonneg (sub_nonneg.mpr htbar_m_lo)] at this
      exact this
    have hm2 : ψ (tbar - s) - ψ t₂ ≤ M * (t₂ - (tbar - s)) := by
      have := (abs_le.mp hlip_m2).2
      rw [abs_of_nonpos (sub_nonpos.mpr htbar_m_hi), neg_sub] at this
      exact this
    exact h_lower_of_bounds hle_minus hm1 hm2
  have hh_abs : |h| ≤ M * (t₂ - t₁) / 2 := abs_le.mpr ⟨hh_lower, hh_upper⟩
  have hdv_sq : ‖v₁ - v₂‖ ^ 2 ≤ (L * (t₂ - t₁)) ^ 2 := by
    rw [norm_sq_decomp_R2 he (v₁ - v₂)]
    have h1 : inner ℝ (v₁ - v₂) (rot90 e) = 2 * ((m : ℝ) + 1) * s := by
      dsimp only [s]; exact (mul_div_cancel₀ _ hden_pos.ne').symm
    have h2 : inner ℝ (v₁ - v₂) e = 2 * ((m : ℝ) + 1) * h := by
      dsimp only [h]; exact (mul_div_cancel₀ _ hden_pos.ne').symm
    rw [h1, h2]
    have hs2 : s ^ 2 ≤ ((t₂ - t₁) / 2) ^ 2 := by
      rw [← sq_abs s]
      exact pow_le_pow_left₀ (abs_nonneg s) hs_le 2
    have hh2 : h ^ 2 ≤ (M * (t₂ - t₁) / 2) ^ 2 := by
      rw [← sq_abs h]
      exact pow_le_pow_left₀ (abs_nonneg h) hh_abs 2
    have hLsq : L ^ 2 = ((m : ℝ) + 1) ^ 2 * (1 + M ^ 2) := by
      dsimp only [L]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact norm_sq_bound_of_sh hs2 hh2 hLsq
  have hL_nonneg : 0 ≤ L := by positivity
  have hdv_le : ‖v₁ - v₂‖ ≤ L * (t₂ - t₁) := by
    have hnn : 0 ≤ L * (t₂ - t₁) := mul_nonneg hL_nonneg (sub_nonneg.mpr hlt.le)
    exact le_of_sq_le_sq hdv_sq hnn
  calc
    dist (slopeMap v₁).1 (slopeMap v₂).1 ≤ dist v₁ v₂ := slopeMap_lipschitz v₁ v₂
    _ = ‖v₁ - v₂‖ := dist_eq_norm v₁ v₂
    _ ≤ L * (t₂ - t₁) := hdv_le

/-- Main slice lemma (Step 4 of Theorem 4.4): `sliceDirSet K m q` has `σSphere`-measure `0`. -/
theorem sliceDirSet_measure_zero
    (hcap : ∀ (u₀ : S2) (δ : ℝ), 0 ≤ δ → δ ≤ 2 →
      σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} ≤ ENNReal.ofReal (δ ^ 2 / 4))
    {K : Set R3} (hK : IsConvexBody K) (m : ℕ) (q : ℝ) :
    σSphere (sliceDirSet K m q) = 0 := by
  by_cases hempty : (sliceDirSet K m q).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty]
  let Q : Set R2 := {x' : R2 | embed3 q x' ∈ K}
  obtain ⟨oq, hQ_comp, hQ_conv, hoq_int, hfr_of_embed_fr⟩ := slice_setup hK hempty
  have hQ_closed : IsClosed Q := hQ_comp.isClosed
  have hr₀_ex : ∃ r₀ : ℝ, 0 < r₀ ∧ Metric.ball oq (2 * r₀) ⊆ interior Q := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hoq_int
    rcases hoq_int with ⟨r, hr, hball⟩
    refine ⟨r / 4, by positivity, ?_⟩
    have hsub1 : Metric.ball oq (2 * (r / 4)) ⊆ Metric.ball oq r :=
      Metric.ball_subset_ball (by linarith)
    exact interior_maximal (hsub1.trans hball) isOpen_ball
  rcases hr₀_ex with ⟨r₀, hr₀, hball_int⟩
  rcases hQ_comp.isBounded.subset_closedBall oq with ⟨R₁, hQ_sub1⟩
  let R₀ : ℝ := max R₁ (2 * r₀)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hQ_sub : Q ⊆ Metric.closedBall oq R₀ :=
    hQ_sub1.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨E_fin, hE_fin, hE_sub, hE_cover⟩ := sliceStrip_finite_cover hQ_comp hoq_int hr₀
  let step : ℝ := 1 / ((m : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  let GoodPt : R2 → Prop := fun c' =>
    embed3 q c' ∈ frontier K ∧
    NoTwoIndepSymmDirs K (embed3 q c') ∧
    ∃ v : R2,
      embed3 q c' + step • embed3 1 v ∈ K ∧
      embed3 q c' - step • embed3 1 v ∈ K
  let vFn : R2 → R2 := fun c' =>
    Classical.epsilon (fun v : R2 =>
      embed3 q c' + step • embed3 1 v ∈ K ∧
      embed3 q c' - step • embed3 1 v ∈ K)
  have hvFn_spec : ∀ {c' : R2}, GoodPt c' →
      embed3 q c' + step • embed3 1 (vFn c') ∈ K ∧
      embed3 q c' - step • embed3 1 (vFn c') ∈ K := fun hc =>
    Classical.epsilon_spec hc.2.2
  have hvFn_uniq : ∀ {c' v : R2}, GoodPt c' →
      embed3 q c' + step • embed3 1 v ∈ K →
      embed3 q c' - step • embed3 1 v ∈ K →
      v = vFn c' := by
    intro c' v hc hp hm
    by_contra hne
    have hsp := hvFn_spec hc
    exact hc.2.1 (step • embed3 1 v) (step • embed3 1 (vFn c'))
      (linIndep_embed3_one hstep_pos.ne' hne) hp hm hsp.1 hsp.2
  let rad : ℝ := ((m : ℝ) + 1) * r₀ / 2
  have hrad_pos : 0 < rad := by positivity
  let ratPt : ℚ × ℚ → R2 := fun p => WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]
  have hrat_cover : ∀ v : R2, ∃ p : ℚ × ℚ, v ∈ Metric.ball (ratPt p) rad := by
    intro v
    have hε : 0 < rad / 2 := half_pos hrad_pos
    obtain ⟨q₀, hq₀l, hq₀r⟩ := exists_rat_btwn (sub_lt_self (v 0) hε)
    obtain ⟨q₁, hq₁l, hq₁r⟩ := exists_rat_btwn (sub_lt_self (v 1) hε)
    refine ⟨(q₀, q₁), ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖v - ratPt (q₀, q₁)‖ ^ 2 < rad ^ 2 := by
      rw [norm_sq_R2]
      change (v 0 - (q₀ : ℝ)) ^ 2 + (v 1 - (q₁ : ℝ)) ^ 2 < rad ^ 2
      have h0 : (v 0 - (q₀ : ℝ)) ^ 2 < (rad / 2) ^ 2 := by nlinarith
      have h1 : (v 1 - (q₁ : ℝ)) ^ 2 < (rad / 2) ^ 2 := by nlinarith
      nlinarith
    nlinarith [norm_nonneg (v - ratPt (q₀, q₁))]
  let cCurve : R2 → ℝ → R2 := fun e t => oq + t • rot90 e + sliceProfile Q oq e t • e
  let Tset : R2 → ℚ × ℚ → Set ℝ := fun e p =>
    {t : ℝ | t ∈ Set.Ioo (-(r₀ / 2)) (r₀ / 2) ∧ GoodPt (cCurve e t) ∧
      vFn (cCurve e t) ∈ Metric.ball (ratPt p) rad}
  let Fmap : R2 → ℝ → S2 := fun e t => slopeMap (vFn (cCurve e t))
  have hpiece_zero : ∀ e ∈ E_fin, ∀ p : ℚ × ℚ,
      σSphere {u : S2 | ∃ t ∈ Tset e p, u = Fmap e t ∨ u.1 = -(Fmap e t).1} = 0 := by
    intro e he_mem p
    have he : ‖e‖ = 1 := hE_sub e he_mem
    let L : ℝ := ((m : ℝ) + 1) * Real.sqrt (1 + (2 * R₀ / r₀) ^ 2)
    have hL : 0 ≤ L := by positivity
    have hT_sub : Tset e p ⊆ Set.Icc (-(r₀ / 2)) (r₀ / 2) := fun t ht =>
      ⟨ht.1.1.le, ht.1.2.le⟩
    have hLip : ∀ t₁ ∈ Tset e p, ∀ t₂ ∈ Tset e p,
        dist (Fmap e t₁).1 (Fmap e t₂).1 ≤ L * |t₁ - t₂| := by
      have hLip_lt : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Tset e p → t₂ ∈ Tset e p → t₁ < t₂ →
          dist (Fmap e t₁).1 (Fmap e t₂).1 ≤ L * (t₂ - t₁) := by
        intro t₁ t₂ ht₁ ht₂ hlt
        have hdv_norm : ‖vFn (cCurve e t₁) - vFn (cCurve e t₂)‖ < ((m : ℝ) + 1) * r₀ := by
          have h1 : dist (vFn (cCurve e t₁)) (ratPt p) < rad := ht₁.2.2
          have h2 : dist (vFn (cCurve e t₂)) (ratPt p) < rad := ht₂.2.2
          have htri := dist_triangle (vFn (cCurve e t₁)) (ratPt p) (vFn (cCurve e t₂))
          rw [dist_comm (ratPt p), dist_eq_norm] at htri
          dsimp only [rad] at h1 h2
          linarith
        have hsp₁ := hvFn_spec ht₁.2.1
        have hsp₂ := hvFn_spec ht₂.2.1
        exact slice_slope_lip_lt hK hQ_closed hQ_conv hr₀ hR₀_pos hball_int hQ_sub he hlt
          ht₁.1 ht₂.1 ht₁.2.1.2.1 hsp₁.1 hsp₁.2 hsp₂.1 hsp₂.2 hdv_norm
      intro t₁ ht₁ t₂ ht₂
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · have := hLip_lt ht₁ ht₂ hlt
        rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
      · simp
      · have := hLip_lt ht₂ ht₁ hgt
        rw [dist_comm, abs_of_pos (sub_pos.mpr hgt)]
        exact this
    exact lipschitz_sphere_outer_measure_zero_of_cap hcap (by linarith : -(r₀ / 2) < r₀ / 2)
      hL hT_sub hLip
  have hsub_union : sliceDirSet K m q ⊆
      ⋃ e ∈ E_fin, ⋃ p : ℚ × ℚ, {u : S2 | ∃ t ∈ Tset e p, u = Fmap e t ∨ u.1 = -(Fmap e t).1} := by
    rintro u ⟨c', v, hc'_fr, hc'_no2, hp, hm, hu⟩
    have hc'_good : GoodPt c' := ⟨hc'_fr, hc'_no2, v, hp, hm⟩
    have hv_eq : v = vFn c' := hvFn_uniq hc'_good hp hm
    have hc'_frQ : c' ∈ frontier Q := hfr_of_embed_fr c' hc'_fr
    have hmem_cover := hE_cover hc'_frQ
    rw [mem_iUnion₂] at hmem_cover
    rcases hmem_cover with ⟨e, he_mem, hc'_W⟩
    have he : ‖e‖ = 1 := hE_sub e he_mem
    obtain ⟨ht_abs, hc'_eq⟩ := sliceProfile_graph hQ_closed hQ_conv hr₀ hball_int hQ_sub he
      hc'_frQ hc'_W
    let t := inner ℝ (c' - oq) (rot90 e)
    obtain ⟨p, hp_ball⟩ := hrat_cover (vFn c')
    rw [mem_iUnion₂]
    refine ⟨e, he_mem, ?_⟩
    rw [mem_iUnion]
    refine ⟨p, t, ?_, ?_⟩
    · refine ⟨abs_lt.mp ht_abs, ?_, ?_⟩
      · simpa [cCurve, t, ← hc'_eq] using hc'_good
      · simpa [cCurve, t, ← hc'_eq] using hp_ball
    · simpa [Fmap, cCurve, t, ← hc'_eq, ← hv_eq] using hu
  have hnull_union : σSphere (⋃ e ∈ E_fin, ⋃ p : ℚ × ℚ,
      {u : S2 | ∃ t ∈ Tset e p, u = Fmap e t ∨ u.1 = -(Fmap e t).1}) = 0 := by
    refine (measure_biUnion_null_iff hE_fin.countable).mpr (fun e he => ?_)
    exact measure_iUnion_null (fun p => hpiece_zero e he p)
  exact measure_mono_null hsub_union hnull_union

end
end Hadwiger3D.SegmentFreeAux
end

section
open Set Metric Topology MeasureTheory
open scoped ENNReal

namespace Hadwiger3D

open SegmentFreeAux

noncomputable section

section Measurability

/-- Step 1 of Theorem 4.4: `segmentFreeSet K` is measurable (in fact `Gδ`) for every convex body `K`. -/
theorem segmentFreeSet_measurable {K : Set R3} (hK : IsConvexBody K) :
    MeasurableSet (segmentFreeSet K) := by
  let B : ℕ → Set S2 := fun m =>
    {u : S2 | ∃ a ∈ frontier K, ∃ b ∈ frontier K, ∃ ℓ : ℝ,
      1 / ((m : ℝ) + 1) ≤ ℓ ∧ b - a = ℓ • u.1 ∧ segment ℝ a b ⊆ frontier K}
  have hcompl : (segmentFreeSet K)ᶜ = ⋃ m : ℕ, B m := by
    ext u
    simp only [mem_compl_iff, segmentFreeSet, mem_ofPred_eq, IsSegmentFree, not_forall,
      Classical.not_not, mem_iUnion]
    constructor
    · rintro ⟨a, ha, b, hb, hne, hseg, t, ht⟩
      have ht_ne : t ≠ 0 := by
        intro ht0
        rw [ht0, zero_smul] at ht
        exact hne (sub_eq_zero.mp ht).symm
      rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
      · obtain ⟨m, hm⟩ := exists_nat_gt (1 / (-t))
        refine ⟨m, b, hb, a, ha, -t, ?_, ?_, ?_⟩
        · have hpos : 0 < -t := neg_pos.mpr ht_neg
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
          have h1 : 1 / (-t) < (m : ℝ) + 1 := by linarith
          have h2 := (div_lt_iff₀ hpos).mp h1
          linarith
        · rw [neg_smul, ← ht]; abel
        · rwa [segment_symm]
      · obtain ⟨m, hm⟩ := exists_nat_gt (1 / t)
        refine ⟨m, a, ha, b, hb, t, ?_, ht, hseg⟩
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        have h1 : 1 / t < (m : ℝ) + 1 := by linarith
        have h2 := (div_lt_iff₀ ht_pos).mp h1
        linarith
    · rintro ⟨m, a, ha, b, hb, ℓ, hℓ, hba, hseg⟩
      have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
      have hne : a ≠ b := by
        intro heq
        subst heq
        have h0 : ℓ • u.1 = 0 := by simpa using hba.symm
        rcases smul_eq_zero.mp h0 with hℓ0 | hu0
        · exact hℓ_pos.ne' hℓ0
        · have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
          rw [hu0, norm_zero] at h1
          norm_num at h1
      exact ⟨a, ha, b, hb, hne, hseg, ℓ, hba⟩
  have hfr_comp : IsCompact (frontier K) :=
    hK.1.of_isClosed_subset isClosed_frontier (by
      rw [frontier_eq_diff_interior_of_isClosed hK.1.isClosed]; exact sdiff_subset)
  have hB_closed : ∀ m : ℕ, IsClosed (B m) := by
    intro m
    rw [← isSeqClosed_iff_isClosed]
    intro us u hus hu_tend
    choose a ha b hb ℓ hℓ hba hseg using hus
    have hpair_mem : ∀ k : ℕ, (a k, b k) ∈ frontier K ×ˢ frontier K := fun k => ⟨ha k, hb k⟩
    obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, φ, hφ_mono, hφ_tend⟩ :=
      (hfr_comp.prod hfr_comp).tendsto_subseq hpair_mem
    have ha_tend : Filter.Tendsto (fun k => a (φ k)) Filter.atTop (𝓝 a₀) :=
      (continuous_fst.tendsto _).comp hφ_tend
    have hb_tend : Filter.Tendsto (fun k => b (φ k)) Filter.atTop (𝓝 b₀) :=
      (continuous_snd.tendsto _).comp hφ_tend
    have hu_sub : Filter.Tendsto (fun k => (us (φ k)).1) Filter.atTop (𝓝 u.1) :=
      (continuous_subtype_val.tendsto u).comp (hu_tend.comp hφ_mono.tendsto_atTop)
    have hℓ_eq : ∀ k, ℓ k = ‖b k - a k‖ := by
      intro k
      have hℓ0 : 0 ≤ ℓ k := le_trans (by positivity) (hℓ k)
      have hu1 : ‖(us k).1‖ = 1 := mem_sphere_zero_iff_norm.mp (us k).2
      rw [hba k, norm_smul, Real.norm_eq_abs, abs_of_nonneg hℓ0, hu1, mul_one]
    have hℓ_tend : Filter.Tendsto (fun k => ℓ (φ k)) Filter.atTop (𝓝 ‖b₀ - a₀‖) := by
      have h1 := (hb_tend.sub ha_tend).norm
      simpa [← hℓ_eq] using h1
    have hℓ₀_ge : 1 / ((m : ℝ) + 1) ≤ ‖b₀ - a₀‖ :=
      ge_of_tendsto hℓ_tend (Filter.Eventually.of_forall (fun k => hℓ (φ k)))
    have hba₀ : b₀ - a₀ = ‖b₀ - a₀‖ • u.1 := by
      have h1 : Filter.Tendsto (fun k => b (φ k) - a (φ k)) Filter.atTop (𝓝 (b₀ - a₀)) :=
        hb_tend.sub ha_tend
      have h2 : Filter.Tendsto (fun k => ℓ (φ k) • (us (φ k)).1) Filter.atTop (𝓝 (‖b₀ - a₀‖ • u.1)) :=
        hℓ_tend.smul hu_sub
      have h1' : Filter.Tendsto (fun k => ℓ (φ k) • (us (φ k)).1) Filter.atTop (𝓝 (b₀ - a₀)) := by
        simpa [← hba] using h1
      exact tendsto_nhds_unique h1' h2
    have hseg₀ : segment ℝ a₀ b₀ ⊆ frontier K := by
      rintro x ⟨s, t, hs, ht, hst, rfl⟩
      have hseq_mem : ∀ k, s • a (φ k) + t • b (φ k) ∈ frontier K := fun k =>
        hseg (φ k) ⟨s, t, hs, ht, hst, rfl⟩
      have hseq_tend : Filter.Tendsto (fun k => s • a (φ k) + t • b (φ k))
          Filter.atTop (𝓝 (s • a₀ + t • b₀)) :=
        (ha_tend.const_smul s).add (hb_tend.const_smul t)
      exact isClosed_frontier.mem_of_tendsto hseq_tend (Filter.Eventually.of_forall hseq_mem)
    exact ⟨a₀, ha₀, b₀, hb₀, ‖b₀ - a₀‖, hℓ₀_ge, hba₀, hseg₀⟩
  have hcompl_meas : MeasurableSet (segmentFreeSet K)ᶜ := by
    rw [hcompl]
    exact MeasurableSet.iUnion (fun m => (hB_closed m).measurableSet)
  exact MeasurableSet.of_compl hcompl_meas

end Measurability

section TranslationAndSymmetry

namespace SegmentFreeAux

/-- Translating a convex body preserves `segmentFreeSet`. -/
lemma segmentFreeSet_translate (K : Set R3) (p : R3) :
    segmentFreeSet ((fun x => x + p) '' K) = segmentFreeSet K := by
  let h : R3 ≃ₜ R3 := Homeomorph.addRight p
  have hfr : frontier ((fun x => x + p) '' K) = (fun x => x + p) '' frontier K := by
    simpa [h] using (h.image_frontier K).symm
  ext w
  simp only [segmentFreeSet, mem_ofPred_eq, IsSegmentFree]
  constructor
  · intro hw a ha b hb hne hseg hpar
    have ha' : a + p ∈ frontier ((fun x => x + p) '' K) := hfr ▸ ⟨a, ha, rfl⟩
    have hb' : b + p ∈ frontier ((fun x => x + p) '' K) := hfr ▸ ⟨b, hb, rfl⟩
    have hne' : a + p ≠ b + p := fun h => hne (add_right_cancel h)
    have hseg' : segment ℝ (a + p) (b + p) ⊆ frontier ((fun x => x + p) '' K) := by
      rintro y ⟨s, t, hs, ht, hst, rfl⟩
      rw [hfr]
      refine ⟨s • a + t • b, hseg ⟨s, t, hs, ht, hst, rfl⟩, ?_⟩
      rw [smul_add, smul_add]
      have hp : s • p + t • p = p := by rw [← add_smul, hst, one_smul]
      calc
        s • a + t • b + p = s • a + t • b + (s • p + t • p) := by rw [hp]
        _ = s • a + s • p + (t • b + t • p) := by abel
    have hpar' : ∃ t : ℝ, (b + p) - (a + p) = t • w.1 := by
      simpa [add_sub_add_right_eq_sub] using hpar
    exact hw (a + p) ha' (b + p) hb' hne' hseg' hpar'
  · intro hw a' ha' b' hb' hne' hseg' hpar'
    rw [hfr] at ha' hb'
    rcases ha' with ⟨a, ha, rfl⟩
    rcases hb' with ⟨b, hb, rfl⟩
    have hne : a ≠ b := fun h => hne' (congrArg (· + p) h)
    have hseg : segment ℝ a b ⊆ frontier K := by
      rintro x ⟨s, t, hs, ht, hst, rfl⟩
      have hmem : s • (a + p) + t • (b + p) ∈ frontier ((fun x => x + p) '' K) :=
        hseg' ⟨s, t, hs, ht, hst, rfl⟩
      rw [hfr] at hmem
      rcases hmem with ⟨y, hy, hy_eq⟩
      have hcalc : s • (a + p) + t • (b + p) = (s • a + t • b) + p := by
        rw [smul_add, smul_add]
        have hp : s • p + t • p = p := by rw [← add_smul, hst, one_smul]
        calc
          s • a + s • p + (t • b + t • p) = (s • a + t • b) + (s • p + t • p) := by abel
          _ = (s • a + t • b) + p := by rw [hp]
      rw [hcalc] at hy_eq
      rwa [← add_right_cancel hy_eq]
    have hpar : ∃ t : ℝ, b - a = t • w.1 := by
      simpa [add_sub_add_right_eq_sub] using hpar'
    exact hw a ha b hb hne hseg hpar

/-- Translating a convex body yields a convex body, and shifts interior points accordingly. -/
lemma isConvexBody_translate {K : Set R3} (hK : IsConvexBody K) (p : R3) :
    IsConvexBody ((fun x => x + p) '' K) := by
  let h : R3 ≃ₜ R3 := Homeomorph.addRight p
  refine ⟨hK.1.image h.continuous, by simpa [add_comm] using hK.2.1.translate p, ?_⟩
  rcases hK.2.2 with ⟨x₀, hx₀⟩
  refine ⟨x₀ + p, ?_⟩
  have hint : interior ((fun x => x + p) '' K) = (fun x => x + p) '' interior K := by
    simpa [h] using (h.image_interior K).symm
  rw [hint]
  exact ⟨x₀, hx₀, rfl⟩

/-- Coordinate-swap linear isometry equivalence on `ℝ³` swapping index `j` and index `2`. -/
def coordSwap (j : Fin 3) : R3 ≃ₗᵢ[ℝ] R3 where
  toFun x := WithLp.toLp 2 (fun i => x (Equiv.swap j 2 i))
  invFun x := WithLp.toLp 2 (fun i => x (Equiv.swap j 2 i))
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i => x (Equiv.swap j 2 i))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun i => x (Equiv.swap j 2 i))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Equiv.sum_comp (Equiv.swap j 2) (fun i => ‖x i‖ ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => x (Equiv.swap j 2 i))), norm_nonneg x]

lemma coordSwap_apply (j : Fin 3) (x : R3) (i : Fin 3) :
    coordSwap j x i = x (Equiv.swap j 2 i) := rfl

lemma coordSwap_involutive (j : Fin 3) (x : R3) :
    coordSwap j (coordSwap j x) = x := by
  ext i
  simp [coordSwap_apply]

lemma isConvexBody_image_isometry {K : Set R3} (hK : IsConvexBody K) (Q : R3 ≃ₗᵢ[ℝ] R3) :
    IsConvexBody (Q '' K) := by
  refine ⟨hK.1.image Q.continuous, hK.2.1.linear_image Q.toLinearMap, ?_⟩
  rcases hK.2.2 with ⟨x₀, hx₀⟩
  refine ⟨Q x₀, ?_⟩
  have hint : interior (Q '' K) = Q '' interior K := by
    simpa using (Q.toHomeomorph.image_interior K).symm
  rw [hint]
  exact ⟨x₀, hx₀, rfl⟩

end SegmentFreeAux

end TranslationAndSymmetry

section Theorem44

/-- Step 2 of Theorem 4.4: If `u ∉ E_flat` is witnessed by `[a, b] ⊆ ∂K` and `c ∈ (a, b)`,
    then `c` does not admit two linearly independent symmetric directions in `K`. -/
lemma SegmentFreeAux.no_two_indep_symm_dirs_of_not_flat {K : Set R3} (hK : IsConvexBody K)
    {u : S2} (hu_not_flat : u ∉ flatFaceGreatCircles K)
    {a b c : R3} (ha : a ∈ frontier K) (hb : b ∈ frontier K) (hne : a ≠ b)
    (hseg : segment ℝ a b ⊆ frontier K) {t : ℝ} (hpar : b - a = t • u.1)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hc_eq : c = (1 - lam) • a + lam • b) :
    NoTwoIndepSymmDirs K c := by
  intro w₁ w₂ hli hp₁ hm₁ hp₂ hm₂
  have hc_fr : c ∈ frontier K := hseg ⟨1 - lam, lam, by linarith, hlam0.le, by ring, hc_eq.symm⟩
  have hc_K : c ∈ K := by
    rw [frontier_eq_diff_interior_of_isClosed hK.1.isClosed] at hc_fr
    exact hc_fr.1
  obtain ⟨n, hn_max⟩ := exists_supporting_normal_of_frontier hK hc_fr
  have hsup : supportFn K n.1 = inner ℝ n.1 c := supportFn_eq_of_max hc_K hn_max
  have hw₁_orth : inner ℝ n.1 w₁ = 0 := by
    have h1 := hn_max (c + w₁) hp₁
    have h2 := hn_max (c - w₁) hm₁
    rw [inner_add_right] at h1
    rw [inner_sub_right] at h2
    linarith
  have hw₂_orth : inner ℝ n.1 w₂ = 0 := by
    have h1 := hn_max (c + w₂) hp₂
    have h2 := hn_max (c - w₂) hm₂
    rw [inner_add_right] at h1
    rw [inner_sub_right] at h2
    linarith
  have hc_face : c ∈ exposedFace K n.1 := ⟨hc_K, hsup.symm⟩
  have hp₁_face : c + w₁ ∈ exposedFace K n.1 := ⟨hp₁, by rw [inner_add_right, hw₁_orth, add_zero, hsup]⟩
  have hp₂_face : c + w₂ ∈ exposedFace K n.1 := ⟨hp₂, by rw [inner_add_right, hw₂_orth, add_zero, hsup]⟩
  have haff : AffineIndependent ℝ ![c, c + w₁, c + w₂] := by
    intro s f hf_sum hf_comb
    let g : Fin 3 → ℝ := fun i => if i ∈ s then f i else 0
    have hg_sum : ∑ i : Fin 3, g i = 0 := by
      have : ∑ i : Fin 3, g i = ∑ i ∈ s, f i := by
        rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [g, hi])]
        exact Finset.sum_congr rfl (fun i hi => by simp [g, hi])
      rw [this, hf_sum]
    have hg_comb : ∑ i : Fin 3, g i • ![c, c + w₁, c + w₂] i = 0 := by
      have h1 := Finset.weightedVSub_eq_linear_combination s (p := ![c, c + w₁, c + w₂]) hf_sum
      rw [hf_comb] at h1
      have h2 : ∑ i : Fin 3, g i • ![c, c + w₁, c + w₂] i =
          ∑ i ∈ s, f i • ![c, c + w₁, c + w₂] i := by
        rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [g, hi])]
        exact Finset.sum_congr rfl (fun i hi => by simp [g, hi])
      rw [h2, ← h1]
    rw [Fin.sum_univ_three] at hg_sum hg_comb
    change g 0 • c + g 1 • (c + w₁) + g 2 • (c + w₂) = 0 at hg_comb
    have hw_comb : g 1 • w₁ + g 2 • w₂ = 0 := by
      have hrew : g 0 • c + g 1 • (c + w₁) + g 2 • (c + w₂) =
          (g 0 + g 1 + g 2) • c + g 1 • w₁ + g 2 • w₂ := by module
      rw [hrew, hg_sum, zero_smul, zero_add] at hg_comb
      exact hg_comb
    have hli_app := Fintype.linearIndependent_iff.mp hli ![g 1, g 2] (by
      rw [Fin.sum_univ_two]; simpa using hw_comb)
    have hg1 : g 1 = 0 := hli_app 0
    have hg2 : g 2 = 0 := hli_app 1
    have hg0 : g 0 = 0 := by linarith
    intro i hi
    have hgi : g i = f i := by simp [g, hi]
    rw [← hgi]
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  have hn_flat : n ∈ flatFaceNormals K := ⟨c, c + w₁, c + w₂, hc_face, hp₁_face, hp₂_face, haff⟩
  have haK : a ∈ K := by
    rw [frontier_eq_diff_interior_of_isClosed hK.1.isClosed] at ha; exact ha.1
  have hbK : b ∈ K := by
    rw [frontier_eq_diff_interior_of_isClosed hK.1.isClosed] at hb; exact hb.1
  have ha_le : inner ℝ n.1 a ≤ inner ℝ n.1 c := hn_max a haK
  have hb_le : inner ℝ n.1 b ≤ inner ℝ n.1 c := hn_max b hbK
  have hcomb_inner : inner ℝ n.1 c = (1 - lam) * inner ℝ n.1 a + lam * inner ℝ n.1 b := by
    conv_lhs => rw [hc_eq]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have ha_eq : inner ℝ n.1 a = inner ℝ n.1 c := by nlinarith
  have hb_eq : inner ℝ n.1 b = inner ℝ n.1 c := by nlinarith
  have hsub_zero : inner ℝ n.1 (b - a) = 0 := by
    rw [inner_sub_right, ha_eq, hb_eq, sub_self]
  rw [hpar, real_inner_smul_right] at hsub_zero
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_smul] at hpar
    exact hne (sub_eq_zero.mp hpar).symm
  have hu_orth : inner ℝ n.1 u.1 = 0 := (mul_eq_zero.mp hsub_zero).resolve_left ht_ne
  exact hu_not_flat (mem_biUnion hn_flat hu_orth)

/-- `coordSwap j` preserves `flatFaceGreatCircles`. -/
private lemma coordSwap_not_mem_flatFaceGreatCircles {K : Set R3} (j : Fin 3) {u : S2}
    (hu : u ∉ flatFaceGreatCircles K) :
    (⟨coordSwap j u.1, mem_sphere_zero_iff_norm.mpr (by
      rw [(coordSwap j).norm_map]; exact mem_sphere_zero_iff_norm.mp u.2)⟩ : S2) ∉
      flatFaceGreatCircles (coordSwap j '' K) := by
  intro hmem
  rw [flatFaceGreatCircles, mem_iUnion₂] at hmem
  rcases hmem with ⟨n', hn'_flat, hn'_orth⟩
  rcases hn'_flat with ⟨y₀, y₁, y₂, hy₀, hy₁, hy₂, haff'⟩
  let Q := coordSwap j
  let n : S2 := ⟨Q n'.1, mem_sphere_zero_iff_norm.mpr (by
    rw [Q.norm_map]; exact mem_sphere_zero_iff_norm.mp n'.2)⟩
  have hsup_eq : supportFn (Q '' K) n'.1 = supportFn K n.1 := by
    unfold supportFn
    congr 1
    ext r
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      have := Q.inner_map_map x (Q n'.1)
      simpa [Q, n, coordSwap_involutive] using this.symm
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Q x, ⟨x, hx, rfl⟩, ?_⟩
      have := Q.inner_map_map x (Q n'.1)
      simpa [Q, n, coordSwap_involutive] using this
  have hpull : ∀ y ∈ exposedFace (Q '' K) n'.1, Q y ∈ exposedFace K n.1 := by
    rintro y ⟨⟨x, hxK, rfl⟩, hval⟩
    refine ⟨by simpa [Q, coordSwap_involutive] using hxK, ?_⟩
    rw [← hsup_eq, ← hval]
    have := Q.inner_map_map n'.1 (Q x)
    simpa [Q, n, coordSwap_involutive] using this
  have haff : AffineIndependent ℝ ![Q y₀, Q y₁, Q y₂] := by
    intro s f hf_sum hf_comb
    apply haff' s f hf_sum
    rw [Finset.weightedVSub_eq_linear_combination s hf_sum] at hf_comb ⊢
    apply Q.injective
    rw [map_sum, map_zero]
    rw [← hf_comb]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    fin_cases i <;> simp [map_smul]
  have hn_flat : n ∈ flatFaceNormals K :=
    ⟨Q y₀, Q y₁, Q y₂, hpull y₀ hy₀, hpull y₁ hy₁, hpull y₂ hy₂, haff⟩
  have hu_orth : inner ℝ n.1 u.1 = 0 := by
    change inner ℝ (Q n'.1) u.1 = 0
    rw [← Q.inner_map_map (Q n'.1) u.1, coordSwap_involutive]
    exact hn'_orth
  exact hu (mem_biUnion hn_flat hu_orth)

/-- Theorem 4.4 (parameterized by spherical cap bound, great circle nullity, and `O(3)` invariance):
    For every convex body `K ⊂ ℝ³`, `segmentFreeSet K` is measurable and has `σSphere`-measure `1`. -/
theorem segmentFreeSet_measurable_and_measure_one_of_hyp
    (hcap : ∀ (u₀ : S2) (δ : ℝ), 0 ≤ δ → δ ≤ 2 →
      σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} ≤ ENNReal.ofReal (δ ^ 2 / 4))
    (hgc : ∀ n : R3, n ≠ 0 → σSphere {u : S2 | inner ℝ n u.1 = 0} = 0)
    (hO3 : ∀ Q : R3 ≃ₗᵢ[ℝ] R3, ∀ A : Set S2,
      σSphere ((fun u : S2 => (⟨Q u.1, mem_sphere_zero_iff_norm.mpr (by
        rw [Q.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2)⟩ : S2)) ⁻¹' A) =
      σSphere A)
    {K : Set R3} (hK : IsConvexBody K) :
    MeasurableSet (segmentFreeSet K) ∧ σSphere (segmentFreeSet K) = 1 := by
  have hmeas : MeasurableSet (segmentFreeSet K) := segmentFreeSet_measurable hK
  -- Translate `K` so `0 ∈ interior K₀`
  rcases hK.2.2 with ⟨p₀, hp₀⟩
  let K₀ : Set R3 := (fun x => x + (-p₀)) '' K
  have hK₀ : IsConvexBody K₀ := isConvexBody_translate hK (-p₀)
  have h0K₀ : (0 : R3) ∈ interior K₀ := by
    let h : R3 ≃ₜ R3 := Homeomorph.addRight (-p₀)
    have hint : interior K₀ = (fun x => x + (-p₀)) '' interior K := by
      simpa [K₀, h] using (h.image_interior K).symm
    rw [hint]
    exact ⟨p₀, hp₀, add_neg_cancel p₀⟩
  have hsf_eq : segmentFreeSet K₀ = segmentFreeSet K := segmentFreeSet_translate K (-p₀)
  -- Show `σSphere (segmentFreeSet K₀)ᶜ = 0`
  let sphereSwap : Fin 3 → S2 → S2 := fun j u =>
    ⟨coordSwap j u.1, mem_sphere_zero_iff_norm.mpr (by
      rw [(coordSwap j).norm_map]; exact mem_sphere_zero_iff_norm.mp u.2)⟩
  have hcover : (segmentFreeSet K₀)ᶜ \ flatFaceGreatCircles K₀ ⊆
      ⋃ (j : Fin 3) (m : ℕ) (q : ℚ),
        (sphereSwap j) ⁻¹' sliceDirSet (coordSwap j '' K₀) m (q : ℝ) := by
    rintro u ⟨hu_not_sf, hu_not_flat⟩
    simp only [mem_compl_iff, segmentFreeSet, mem_ofPred_eq, IsSegmentFree, not_forall,
      Classical.not_not] at hu_not_sf
    rcases hu_not_sf with ⟨a, ha, b, hb, hne, hseg, t, hpar⟩
    have hex_j : ∃ j : Fin 3, a j ≠ b j := by
      by_contra hall
      push Not at hall
      exact hne (by ext i; exact hall i)
    rcases hex_j with ⟨j, hj⟩
    let Q := coordSwap j
    let K' := Q '' K₀
    have hK' : IsConvexBody K' := isConvexBody_image_isometry hK₀ Q
    have hfr' : frontier K' = Q '' frontier K₀ := (Q.toHomeomorph.image_frontier K₀).symm
    let u' : S2 := sphereSwap j u
    have hu'_not_flat : u' ∉ flatFaceGreatCircles K' :=
      coordSwap_not_mem_flatFaceGreatCircles j hu_not_flat
    -- Ensure `a' 2 < b' 2` by swapping if necessary
    obtain ⟨a', b', ha', hb', hseg', t', hpar', hlt2⟩ :
        ∃ a' b' : R3, a' ∈ frontier K' ∧ b' ∈ frontier K' ∧
          segment ℝ a' b' ⊆ frontier K' ∧
          ∃ t' : ℝ, b' - a' = t' • u'.1 ∧ a' 2 < b' 2 := by
      have hQa : Q a ∈ frontier K' := hfr' ▸ ⟨a, ha, rfl⟩
      have hQb : Q b ∈ frontier K' := hfr' ▸ ⟨b, hb, rfl⟩
      have hQseg : segment ℝ (Q a) (Q b) ⊆ frontier K' := by
        rintro y ⟨r, s, hr, hs, hrs, rfl⟩
        rw [hfr']
        refine ⟨r • a + s • b, hseg ⟨r, s, hr, hs, hrs, rfl⟩, ?_⟩
        simp [map_add, map_smul]
      have hQpar : Q b - Q a = t • u'.1 := by
        rw [← map_sub, hpar, map_smul]
      have hne2 : Q a 2 ≠ Q b 2 := by
        simpa [Q, coordSwap_apply] using hj
      rcases lt_or_gt_of_ne hne2 with hlt | hgt
      · exact ⟨Q a, Q b, hQa, hQb, hQseg, t, hQpar, hlt⟩
      · refine ⟨Q b, Q a, hQb, hQa, ?_, -t, ?_, hgt⟩
        · rwa [segment_symm]
        · rw [neg_smul, ← hQpar]; abel
    have hne' : a' ≠ b' := fun h => ne_of_lt hlt2 (congrArg (fun x : R3 => x 2) h)
    have hdiff_pos : 0 < b' 2 - a' 2 := sub_pos.mpr hlt2
    obtain ⟨m, hm⟩ := exists_nat_gt (3 / (b' 2 - a' 2))
    let step : ℝ := 1 / ((m : ℝ) + 1)
    have hstep_pos : 0 < step := by positivity
    have h3step : 3 * step < b' 2 - a' 2 := by
      have h1 : 3 / (b' 2 - a' 2) < (m : ℝ) + 1 := by linarith
      have h2 := (div_lt_iff₀ hdiff_pos).mp h1
      dsimp only [step]
      have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [mul_one_div, div_lt_iff₀ hden]
      linarith
    obtain ⟨q, hql, hqr⟩ := exists_rat_btwn (by linarith : a' 2 + step < b' 2 - step)
    rw [mem_iUnion]
    refine ⟨j, ?_⟩
    rw [mem_iUnion]
    refine ⟨m, ?_⟩
    rw [mem_iUnion]
    refine ⟨q, ?_⟩
    change u' ∈ sliceDirSet K' m (q : ℝ)
    let lam : ℝ := ((q : ℝ) - a' 2) / (b' 2 - a' 2)
    have hlam0 : 0 < lam := div_pos (by linarith) hdiff_pos
    have hlam1 : lam < 1 := (div_lt_one hdiff_pos).mpr (by linarith)
    let c : R3 := (1 - lam) • a' + lam • b'
    have hc_2 : c 2 = (q : ℝ) := by
      simp only [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lam]
      field_simp
      ring
    let c' : R2 := proj2 c
    have hc'_eq : embed3 (q : ℝ) c' = c := by
      rw [← hc_2]; exact embed3_proj2 c
    let v : R2 := (b' 2 - a' 2)⁻¹ • (proj2 b' - proj2 a')
    have hv_embed : (b' 2 - a' 2) • embed3 1 v = b' - a' := by
      ext i
      fin_cases i
      · simp [embed3, v, proj2, mul_inv_cancel_left₀ hdiff_pos.ne']
      · simp [embed3, v, proj2, mul_inv_cancel_left₀ hdiff_pos.ne']
      · simp [embed3]
    have hc_fr : embed3 (q : ℝ) c' ∈ frontier K' := by
      rw [hc'_eq]
      exact hseg' ⟨1 - lam, lam, by linarith, hlam0.le, by ring, rfl⟩
    have hc_no2 : NoTwoIndepSymmDirs K' (embed3 (q : ℝ) c') := by
      rw [hc'_eq]
      exact no_two_indep_symm_dirs_of_not_flat hK' hu'_not_flat ha' hb' hne' hseg' hpar'
        hlam0 hlam1 rfl
    have hc_plus_K : embed3 (q : ℝ) c' + step • embed3 1 v ∈ K' := by
      let μ : ℝ := ((q : ℝ) + step - a' 2) / (b' 2 - a' 2)
      have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hdiff_pos.le
      have hμ1 : μ ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
      have heq : embed3 (q : ℝ) c' + step • embed3 1 v = (1 - μ) • a' + μ • b' := by
        rw [hc'_eq]
        have hstep_v : step • embed3 1 v = (step / (b' 2 - a' 2)) • (b' - a') := by
          rw [← hv_embed, smul_smul, div_mul_cancel₀ _ hdiff_pos.ne']
        rw [hstep_v]
        have hμ_eq : μ = lam + step / (b' 2 - a' 2) := by
          dsimp only [μ, lam]; field_simp; ring
        rw [hμ_eq]
        dsimp only [c]
        module
      rw [heq]
      have hfr_mem := hseg' ⟨1 - μ, μ, by linarith, hμ0, by ring, rfl⟩
      rw [frontier_eq_diff_interior_of_isClosed hK'.1.isClosed] at hfr_mem
      exact hfr_mem.1
    have hc_minus_K : embed3 (q : ℝ) c' - step • embed3 1 v ∈ K' := by
      let μ : ℝ := ((q : ℝ) - step - a' 2) / (b' 2 - a' 2)
      have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hdiff_pos.le
      have hμ1 : μ ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
      have heq : embed3 (q : ℝ) c' - step • embed3 1 v = (1 - μ) • a' + μ • b' := by
        rw [hc'_eq]
        have hstep_v : step • embed3 1 v = (step / (b' 2 - a' 2)) • (b' - a') := by
          rw [← hv_embed, smul_smul, div_mul_cancel₀ _ hdiff_pos.ne']
        rw [hstep_v]
        have hμ_eq : μ = lam - step / (b' 2 - a' 2) := by
          dsimp only [μ, lam]; field_simp; ring
        rw [hμ_eq]
        dsimp only [c]
        module
      rw [heq]
      have hfr_mem := hseg' ⟨1 - μ, μ, by linarith, hμ0, by ring, rfl⟩
      rw [frontier_eq_diff_interior_of_isClosed hK'.1.isClosed] at hfr_mem
      exact hfr_mem.1
    have hu'_eq : u' = slopeMap v ∨ u'.1 = -(slopeMap v).1 := by
      have heq : t' • u'.1 = (b' 2 - a' 2) • embed3 1 v := hpar'.symm.trans hv_embed.symm
      have ht'_ne : t' ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hpar'
        exact hne' (sub_eq_zero.mp hpar').symm
      have hu'_norm : ‖u'.1‖ = 1 := mem_sphere_zero_iff_norm.mp u'.2
      have hnorm_eq : |t'| = (b' 2 - a' 2) * ‖embed3 1 v‖ := by
        have := congrArg norm heq
        simp only [norm_smul, Real.norm_eq_abs, hu'_norm, mul_one, abs_of_pos hdiff_pos] at this
        exact this
      have hne_v : ‖embed3 1 v‖ ≠ 0 :=
        (lt_of_lt_of_le zero_lt_one (norm_embed3_one_ge_one v)).ne'
      rcases lt_or_gt_of_ne ht'_ne with ht'_neg | ht'_pos
      · right
        have ht'_val : t' = -((b' 2 - a' 2) * ‖embed3 1 v‖) := by
          rw [abs_of_neg ht'_neg] at hnorm_eq; linarith
        have hu1 : u'.1 = t'⁻¹ • ((b' 2 - a' 2) • embed3 1 v) := by
          rw [← heq, inv_smul_smul₀ ht'_ne]
        rw [hu1, ht'_val, smul_smul]
        have hcoef : (-((b' 2 - a' 2) * ‖embed3 1 v‖))⁻¹ * (b' 2 - a' 2) = -(‖embed3 1 v‖⁻¹) := by
          have hne_d : b' 2 - a' 2 ≠ 0 := hdiff_pos.ne'
          field_simp
        rw [hcoef, neg_smul]
        rfl
      · left
        apply Subtype.ext
        have ht'_val : t' = (b' 2 - a' 2) * ‖embed3 1 v‖ := by
          rw [abs_of_pos ht'_pos] at hnorm_eq; exact hnorm_eq
        have hu1 : u'.1 = t'⁻¹ • ((b' 2 - a' 2) • embed3 1 v) := by
          rw [← heq, inv_smul_smul₀ ht'_ne]
        rw [hu1, ht'_val, smul_smul]
        have hcoef : ((b' 2 - a' 2) * ‖embed3 1 v‖)⁻¹ * (b' 2 - a' 2) = ‖embed3 1 v‖⁻¹ := by
          have hne_d : b' 2 - a' 2 ≠ 0 := hdiff_pos.ne'
          field_simp
        rw [hcoef]
        rfl
    exact ⟨c', v, hc_fr, hc_no2, hc_plus_K, hc_minus_K, hu'_eq⟩
  have hunion_zero : σSphere (⋃ (j : Fin 3) (m : ℕ) (q : ℚ),
      (sphereSwap j) ⁻¹' sliceDirSet (coordSwap j '' K₀) m (q : ℝ)) = 0 := by
    refine measure_iUnion_null (fun j => ?_)
    refine measure_iUnion_null (fun m => ?_)
    refine measure_iUnion_null (fun q => ?_)
    rw [hO3 (coordSwap j) _]
    exact sliceDirSet_measure_zero hcap (isConvexBody_image_isometry hK₀ (coordSwap j)) m (q : ℝ)
  have hdiff_zero : σSphere ((segmentFreeSet K₀)ᶜ \ flatFaceGreatCircles K₀) = 0 :=
    measure_mono_null hcover hunion_zero
  have hflat_zero : σSphere (flatFaceGreatCircles K₀) = 0 :=
    (flat_faces_countable_measure_zero_of_gc hgc hK₀ h0K₀).2
  have hcompl_zero : σSphere (segmentFreeSet K)ᶜ = 0 := by
    rw [← hsf_eq]
    have hsub : (segmentFreeSet K₀)ᶜ ⊆
        ((segmentFreeSet K₀)ᶜ \ flatFaceGreatCircles K₀) ∪ flatFaceGreatCircles K₀ := by
      intro u hu
      by_cases h : u ∈ flatFaceGreatCircles K₀
      · exact Or.inr h
      · exact Or.inl ⟨hu, h⟩
    have hle : σSphere (segmentFreeSet K₀)ᶜ ≤
        σSphere ((segmentFreeSet K₀)ᶜ \ flatFaceGreatCircles K₀) + σSphere (flatFaceGreatCircles K₀) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [hdiff_zero, hflat_zero, add_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  refine ⟨hmeas, ?_⟩
  have h1 := measure_compl hmeas (measure_ne_top σSphere (segmentFreeSet K))
  rw [measure_univ, hcompl_zero] at h1
  have h2 := congrArg (· + σSphere (segmentFreeSet K)) h1
  have hle1 : σSphere (segmentFreeSet K) ≤ 1 := by
    calc
      σSphere (segmentFreeSet K) ≤ σSphere Set.univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  rw [zero_add, tsub_add_cancel_of_le hle1] at h2
  exact h2

end Theorem44

end
end Hadwiger3D
end

section
open Set Metric MeasureTheory
open scoped ENNReal

namespace Hadwiger3D

noncomputable section

/-- Lemma 4.2 (Borel measure-zero cover): A Lipschitz image on `S²` (with antipodes) is contained
    in a Borel subset of `S²` of `σSphere`-measure `0`. -/
theorem lipschitz_sphere_measurable_null_cover
    {a b L : ℝ} (hab : a < b) (hL : 0 ≤ L) {T : Set ℝ} (hT : T ⊆ Set.Icc a b)
    {F : ℝ → S2} (hLip : ∀ t₁ ∈ T, ∀ t₂ ∈ T, dist (F t₁).1 (F t₂).1 ≤ L * |t₁ - t₂|) :
    ∃ B : Set S2, MeasurableSet B ∧
      {u : S2 | ∃ t ∈ T, u = F t ∨ u.1 = -(F t).1} ⊆ B ∧ σSphere B = 0 :=
  lipschitz_sphere_measure_zero_of_cap
    (fun u₀ _ hδ0 hδ2 => (σSphere_cap_eq u₀ hδ0 hδ2).le) hab hL hT hLip

/-- Lemma 4.2: A Lipschitz image on `S²` (with antipodes) has `σSphere`-measure `0`. -/
theorem lipschitz_sphere_measure_zero
    {a b L : ℝ} (hab : a < b) (hL : 0 ≤ L) {T : Set ℝ} (hT : T ⊆ Set.Icc a b)
    {F : ℝ → S2} (hLip : ∀ t₁ ∈ T, ∀ t₂ ∈ T, dist (F t₁).1 (F t₂).1 ≤ L * |t₁ - t₂|) :
    σSphere {u : S2 | ∃ t ∈ T, u = F t ∨ u.1 = -(F t).1} = 0 :=
  lipschitz_sphere_outer_measure_zero_of_cap
    (fun u₀ _ hδ0 hδ2 => (σSphere_cap_eq u₀ hδ0 hδ2).le) hab hL hT hLip

/-- Lemma 4.3: For a convex body `K` with `0 ∈ interior K`, the union `flatFaceGreatCircles K` of
    great circles orthogonal to 2D exposed faces is measurable and has `σSphere`-measure `0`. -/
theorem flat_faces_countable_measure_zero
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K) :
    MeasurableSet (flatFaceGreatCircles K) ∧ σSphere (flatFaceGreatCircles K) = 0 :=
  flat_faces_countable_measure_zero_of_gc (fun _ hn => σSphere_greatCircle_eq_zero hn) hK h0

/-- Theorem 4.4: For every convex body `K ⊂ ℝ³`, `segmentFreeSet K` is measurable and has
    `σSphere`-measure `1`. -/
theorem segmentFreeSet_measurable_and_measure_one
    {K : Set R3} (hK : IsConvexBody K) :
    MeasurableSet (segmentFreeSet K) ∧ σSphere (segmentFreeSet K) = 1 :=
  segmentFreeSet_measurable_and_measure_one_of_hyp
    (fun u₀ _ hδ0 hδ2 => (σSphere_cap_eq u₀ hδ0 hδ2).le)
    (fun _ hn => σSphere_greatCircle_eq_zero hn)
    (fun Q A => σSphere_preimage_sphereMap Q A)
    hK

end
end Hadwiger3D
end


theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H1_R2.H2 := by
  intro K hc hv hi
  exact Hadwiger3D.segmentFreeSet_measurable_and_measure_one ⟨hc, hv, hi⟩
