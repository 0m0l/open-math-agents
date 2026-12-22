import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1_H1_R2

-- Proof of wp-hadwiger-conjecture.R1.H2.R1.H1.R2.H1
-- Credit: @barangaroo
-- Proof: https://doi.org/10.5281/zenodo.24734429; builds on the Lean formalization of arXiv:2611.32334
-- John position and strict spherical mean-width bound (< 3/2) for symmetric non-parallelepipeds.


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
open Set Metric Finset
open scoped Topology

namespace Hadwiger3D

namespace John

noncomputable section

/-! ### Euclidean 3×3 matrix helpers for John's ellipsoid theorem -/

/-- `3 × 3` real matrices equipped with the Frobenius Euclidean norm and inner product. -/
abbrev Mat3 := EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- Convert `M : Mat3` to `Matrix (Fin 3) (Fin 3) ℝ`. -/
def toMat (M : Mat3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => M (i, j)

/-- Convert `Matrix (Fin 3) (Fin 3) ℝ` to `Mat3`. -/
def ofMat (M : Matrix (Fin 3) (Fin 3) ℝ) : Mat3 :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => M p.1 p.2)

/-- Identity matrix in `Mat3`. -/
def matOne : Mat3 := ofMat 1

/-- Matrix determinant on `Mat3`. -/
def matDet (M : Mat3) : ℝ := (toMat M).det

/-- Matrix trace on `Mat3`. -/
def matTrace (M : Mat3) : ℝ := (toMat M).trace

/-- Action of `M : Mat3` on `R3` as a continuous linear map. -/
def matApply (M : Mat3) : R3 →L[ℝ] R3 :=
  (Matrix.toEuclideanLin (toMat M)).toContinuousLinearMap

/-- Rank-1 matrix `v vᵀ` in `Mat3`. -/
def rankOne (v : R3) : Mat3 :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => v p.1 * v p.2)

@[simp] lemma toMat_ofMat (M : Matrix (Fin 3) (Fin 3) ℝ) : toMat (ofMat M) = M := by
  ext i j
  rfl

@[simp] lemma ofMat_toMat (M : Mat3) : ofMat (toMat M) = M := by
  ext ⟨i, j⟩
  rfl

lemma toMat_add (M N : Mat3) : toMat (M + N) = toMat M + toMat N := by
  ext i j
  rfl

lemma toMat_sub (M N : Mat3) : toMat (M - N) = toMat M - toMat N := by
  ext i j
  rfl

lemma toMat_smul (c : ℝ) (M : Mat3) : toMat (c • M) = c • toMat M := by
  ext i j
  rfl

lemma toMat_matOne : toMat matOne = 1 := toMat_ofMat 1

lemma matApply_apply_coord (M : Mat3) (x : R3) (i : Fin 3) :
    (matApply M x) i = ∑ j : Fin 3, M (i, j) * x j := by
  simp [matApply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, toMat]

lemma matApply_matOne (x : R3) : matApply matOne x = x := by
  ext i
  rw [matApply_apply_coord]
  simp [matOne, ofMat, Matrix.one_apply]

lemma matApply_add (M N : Mat3) (x : R3) :
    matApply (M + N) x = matApply M x + matApply N x := by
  ext i
  simp only [matApply_apply_coord, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma matApply_smul (c : ℝ) (M : Mat3) (x : R3) :
    matApply (c • M) x = c • matApply M x := by
  ext i
  simp only [matApply_apply_coord, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma matApply_mul (M N : Mat3) (x : R3) :
    matApply (ofMat (toMat M * toMat N)) x = matApply M (matApply N x) := by
  ext i
  simp only [matApply_apply_coord, ofMat, toMat, Matrix.mul_apply, Matrix.of_apply]
  change ∑ j : Fin 3, (∑ k : Fin 3, M (i, k) * N (k, j)) * x j =
    ∑ k : Fin 3, M (i, k) * ∑ j : Fin 3, N (k, j) * x j
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

lemma matDet_matOne : matDet matOne = 1 := by
  simp [matDet, toMat_matOne]

lemma matDet_smul (c : ℝ) (M : Mat3) : matDet (c • M) = c ^ 3 * matDet M := by
  simp [matDet, toMat_smul, Fintype.card_fin]

lemma matDet_mul (M N : Mat3) :
    matDet (ofMat (toMat M * toMat N)) = matDet M * matDet N := by
  simp [matDet, Matrix.det_mul]

lemma continuous_matDet : Continuous matDet := by
  have hcoord : ∀ i j : Fin 3, Continuous (fun M : Mat3 => toMat M i j) := fun i j =>
    (EuclideanSpace.proj (i, j) : Mat3 →L[ℝ] ℝ).continuous
  have heq : matDet = fun M =>
      toMat M 0 0 * toMat M 1 1 * toMat M 2 2 -
      toMat M 0 0 * toMat M 1 2 * toMat M 2 1 -
      toMat M 0 1 * toMat M 1 0 * toMat M 2 2 +
      toMat M 0 1 * toMat M 1 2 * toMat M 2 0 +
      toMat M 0 2 * toMat M 1 0 * toMat M 2 1 -
      toMat M 0 2 * toMat M 1 1 * toMat M 2 0 := by
    funext M
    exact Matrix.det_fin_three (toMat M)
  rw [heq]
  fun_prop

lemma continuous_matApply_fst (x : R3) : Continuous (fun M : Mat3 => matApply M x) := by
  have hpi : Continuous (fun M : Mat3 => fun i : Fin 3 => ∑ j : Fin 3, M (i, j) * x j) :=
    continuous_pi fun i => continuous_finsetSum _ fun j _ =>
      ((EuclideanSpace.proj (i, j) : Mat3 →L[ℝ] ℝ).continuous).mul continuous_const
  have heq : (fun M : Mat3 => matApply M x) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ (fun M : Mat3 => fun i : Fin 3 => ∑ j : Fin 3, M (i, j) * x j) := by
    funext M
    ext i
    exact matApply_apply_coord M x i
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

lemma continuous_rankOne : Continuous rankOne := by
  have hpi : Continuous (fun v : R3 => fun p : Fin 3 × Fin 3 => v p.1 * v p.2) :=
    continuous_pi fun p =>
      ((EuclideanSpace.proj p.1 : R3 →L[ℝ] ℝ).continuous).mul
        ((EuclideanSpace.proj p.2 : R3 →L[ℝ] ℝ).continuous)
  exact (EuclideanSpace.equiv (Fin 3 × Fin 3) ℝ).symm.continuous.comp hpi

lemma inner_mat3_eq (A B : Mat3) :
    inner ℝ A B = ∑ i : Fin 3, ∑ j : Fin 3, A (i, j) * B (i, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

lemma inner_mat3_matOne (A : Mat3) : inner ℝ A matOne = matTrace A := by
  rw [inner_mat3_eq]
  unfold matTrace Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [matOne, ofMat, toMat, Matrix.one_apply]

lemma inner_mat3_rankOne (A : Mat3) (v : R3) :
    inner ℝ A (rankOne v) = inner ℝ v (matApply A v) := by
  rw [inner_mat3_eq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matApply_apply_coord]
  change ∑ j : Fin 3, A (i, j) * (v i * v j) = (∑ j : Fin 3, A (i, j) * v j) * v i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma matTrace_matOne : matTrace matOne = 3 := by
  unfold matTrace Matrix.trace Matrix.diag
  simp [toMat_matOne]

lemma matTrace_sub (A B : Mat3) : matTrace (A - B) = matTrace A - matTrace B := by
  unfold matTrace
  rw [toMat_sub, Matrix.trace_sub]

lemma matTrace_smul (c : ℝ) (A : Mat3) : matTrace (c • A) = c * matTrace A := by
  unfold matTrace
  rw [toMat_smul, Matrix.trace_smul, smul_eq_mul]

lemma matDet_one_add_smul_expansion (A : Mat3) :
    ∃ c₂ c₃ : ℝ, ∀ ε : ℝ,
      matDet (matOne + ε • A) = 1 + ε * matTrace A + ε ^ 2 * c₂ + ε ^ 3 * c₃ := by
  let a := toMat A
  refine ⟨a 0 0 * a 1 1 + a 0 0 * a 2 2 + a 1 1 * a 2 2 -
            a 0 1 * a 1 0 - a 0 2 * a 2 0 - a 1 2 * a 2 1,
          a 0 0 * a 1 1 * a 2 2 - a 0 0 * a 1 2 * a 2 1 -
            a 0 1 * a 1 0 * a 2 2 + a 0 1 * a 1 2 * a 2 0 +
            a 0 2 * a 1 0 * a 2 1 - a 0 2 * a 1 1 * a 2 0, fun ε => ?_⟩
  unfold matDet matTrace Matrix.trace Matrix.diag
  rw [Matrix.det_fin_three, toMat_add, toMat_matOne, toMat_smul, Fin.sum_univ_three]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, a]
  simp only [Fin.reduceEq, ↓reduceIte]
  ring

/-- Invertible `Mat3` yields a continuous linear equivalence `R3 ≃L[ℝ] R3`. -/
def matEquiv (M : Mat3) (hdet : matDet M ≠ 0) : R3 ≃L[ℝ] R3 :=
  let hunit : IsUnit (toMat M).det := isUnit_iff_ne_zero.mpr hdet
  let e : R3 ≃ₗ[ℝ] R3 :=
    { toFun := matApply M
      map_add' := map_add (matApply M)
      map_smul' := map_smul (matApply M)
      invFun := matApply (ofMat (toMat M)⁻¹)
      left_inv := fun x => by
        rw [← matApply_mul, toMat_ofMat, Matrix.nonsing_inv_mul _ hunit, ← matOne, matApply_matOne]
      right_inv := fun x => by
        rw [← matApply_mul, toMat_ofMat, Matrix.mul_nonsing_inv _ hunit, ← matOne, matApply_matOne] }
  e.toContinuousLinearEquiv

@[simp] lemma matEquiv_apply (M : Mat3) (hdet : matDet M ≠ 0) (x : R3) :
    matEquiv M hdet x = matApply M x := rfl

@[simp] lemma matEquiv_symm_apply (M : Mat3) (hdet : matDet M ≠ 0) (x : R3) :
    (matEquiv M hdet).symm x = matApply (ofMat (toMat M)⁻¹) x := rfl

lemma rankOne_eq_iff {u v : R3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    rankOne u = rankOne v ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have hcoord : ∀ i j : Fin 3, u i * u j = v i * v j := fun i j =>
      congr_arg (fun M : Mat3 => M (i, j)) h
    have hu_sq : ∑ j : Fin 3, u j * u j = 1 := by
      have h1 : inner ℝ u u = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, hu]; norm_num
      rw [PiLp.inner_apply] at h1
      simpa only [RCLike.inner_apply, conj_trivial] using h1
    have hlin : u = (inner ℝ v u) • v := by
      ext i
      change u i = (∑ j : Fin 3, u j * v j) * v i
      calc u i = u i * ∑ j : Fin 3, u j * u j := by rw [hu_sq, mul_one]
        _ = ∑ j : Fin 3, (u i * u j) * u j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin 3, (v i * v j) * u j := by
            refine Finset.sum_congr rfl fun j _ => by rw [hcoord i j]
        _ = (∑ j : Fin 3, u j * v j) * v i := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
    have hnorm : |inner ℝ v u| = 1 := by
      have h1 := congr_arg norm hlin
      rw [hu, norm_smul, hv, mul_one, Real.norm_eq_abs] at h1
      exact h1.symm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with h1 | h1
    · left; simpa [h1] using hlin
    · right; simpa [h1] using hlin
  · rintro (rfl | rfl)
    · rfl
    · ext ⟨i, j⟩
      change (-v i) * (-v j) = v i * v j
      ring

/-- Carathéodory compactness: the convex hull of a compact subset of `Mat3` is compact. -/
lemma isCompact_convexHull_mat3 {s : Set Mat3} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  by_cases hne : s.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    let d := Module.finrank ℝ Mat3
    let K : Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → Mat3)) :=
      stdSimplex ℝ (Fin (d + 1)) ×ˢ Set.pi Set.univ (fun _ => s)
    let Φ : (Fin (d + 1) → ℝ) × (Fin (d + 1) → Mat3) → Mat3 :=
      fun p => ∑ i : Fin (d + 1), p.1 i • p.2 i
    have hK_comp : IsCompact K :=
      IsCompact.prod (isCompact_stdSimplex ℝ (Fin (d + 1)))
        (isCompact_univ_pi fun _ => hs)
    have hΦ_cont : Continuous Φ :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
    have hEq : convexHull ℝ s = Φ '' K := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ι, hfin, z, w, hz, hind, hwpos, hwsum, hcomb⟩ :=
          eq_pos_convex_span_of_mem_convexHull hx
        have hcard : Fintype.card ι ≤ d + 1 :=
          (AffineIndependent.card_le_finrank_succ hind).trans
            (Nat.add_le_add_right (Submodule.finrank_le _) 1)
        let e := Fintype.equivFin ι
        let w' : Fin (d + 1) → ℝ := fun k =>
          if hk : k.1 < Fintype.card ι then w (e.symm ⟨k.1, hk⟩) else 0
        let z' : Fin (d + 1) → Mat3 := fun k =>
          if hk : k.1 < Fintype.card ι then z (e.symm ⟨k.1, hk⟩) else x₀
        refine ⟨(w', z'), ⟨?_, ?_⟩, ?_⟩
        · refine ⟨fun k => ?_, ?_⟩
          · dsimp only [w']
            split_ifs with hk
            · exact le_of_lt (hwpos _)
            · exact le_refl 0
          · have hsum_eq : ∑ k : Fin (d + 1), w' k = ∑ j : Fin (Fintype.card ι), w (e.symm j) := by
              rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
                (p := fun k : Fin (d + 1) => k.1 < Fintype.card ι)]
              have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => ¬ k.1 < Fintype.card ι), w' k = 0 := by
                refine Finset.sum_eq_zero fun k hk => ?_
                have hnk : ¬ k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
                simp [w', hnk]
              rw [hzero, add_zero]
              refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (Fintype.card ι)))
                (fun _ _ => Finset.mem_univ _)
                (fun k₁ _ k₂ _ h => Fin.ext (congr_arg (Fin.val : Fin (Fintype.card ι) → ℕ) h))
                (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hcard⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
                (fun k hk => by
                  have hk' : k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
                  simp [w', hk'])
            rw [hsum_eq, Equiv.sum_comp e.symm w, hwsum]
        · intro k _
          dsimp only [z']
          split_ifs with hk
          · exact hz (Set.mem_range_self _)
          · exact hx₀
        · dsimp only [Φ]
          have hsum_eq : ∑ k : Fin (d + 1), w' k • z' k =
              ∑ j : Fin (Fintype.card ι), w (e.symm j) • z (e.symm j) := by
            rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
              (p := fun k : Fin (d + 1) => k.1 < Fintype.card ι)]
            have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => ¬ k.1 < Fintype.card ι),
                w' k • z' k = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hnk : ¬ k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
              simp [w', hnk]
            rw [hzero, add_zero]
            refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (Fintype.card ι)))
              (fun _ _ => Finset.mem_univ _)
              (fun k₁ _ k₂ _ h => Fin.ext (congr_arg (Fin.val : Fin (Fintype.card ι) → ℕ) h))
              (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hcard⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              (fun k hk => by
                have hk' : k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
                simp [w', z', hk'])
          rw [hsum_eq, Equiv.sum_comp e.symm (fun i => w i • z i), hcomb]
      · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
        exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
          (fun i _ => subset_convexHull ℝ s (hz i (mem_univ i)))
    rw [hEq]
    exact hK_comp.image hΦ_cont
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, convexHull_empty]
    exact isCompact_empty

end

end John

end Hadwiger3D
end

section
open Set Metric
open scoped Topology

namespace Hadwiger3D

namespace John

noncomputable section

/-! ### Basic properties of `unitCube`, `halvedDiff`, and affine images -/

lemma unitCube_eq_pi :
    unitCube = (WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
  ext x
  simp only [unitCube, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
  rfl

lemma isCompact_unitCube : IsCompact unitCube := by
  rw [unitCube_eq_pi]
  have hpi : IsCompact (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr hpi

lemma convex_unitCube : Convex ℝ unitCube := by
  intro x hx y hy a b ha hb hab i
  have hx' : |x i| ≤ 1 := hx i
  have hy' : |y i| ≤ 1 := hy i
  have h1 : |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
    calc |(a • x + b • y) i|
        = |a * x i + b * y i| := rfl
      _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc |(a • x + b • y) i|
      ≤ a * |x i| + b * |y i| := h1
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

lemma closedBall_subset_unitCube : Metric.closedBall (0 : R3) 1 ⊆ unitCube := by
  intro x hx i
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact (PiLp.norm_apply_le x i).trans hx

lemma halvedDiff_symm (K : Set R3) (z : R3) : z ∈ halvedDiff K ↔ -z ∈ halvedDiff K := by
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨y, hy, x, hx, ?_⟩
    rw [← smul_neg, neg_sub]
  · rintro ⟨x, hx, y, hy, hz⟩
    refine ⟨y, hy, x, hx, ?_⟩
    have h : z = -(-z) := (neg_neg z).symm
    rw [h, hz, ← smul_neg, neg_sub]

lemma halvedDiff_unitCube : halvedDiff unitCube = unitCube := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩ i
    have hxi : |x i| ≤ 1 := hx i
    have hyi : |y i| ≤ 1 := hy i
    change |(1 / 2 : ℝ) * (x i - y i)| ≤ 1
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsub : |x i - y i| ≤ |x i| + |y i| := abs_sub _ _
    linarith
  · intro hz
    refine ⟨z, hz, -z, ?_, ?_⟩
    · intro i
      simpa using hz i
    · ext i
      change z i = (1 / 2 : ℝ) * (z i - -z i)
      ring

lemma halvedDiff_image_affine (K : Set R3) (A : R3 ≃L[ℝ] R3) (b : R3) :
    halvedDiff ((fun x => A x + b) '' K) = A '' halvedDiff K := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(1 / 2 : ℝ) • (x - y), ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [map_smul, map_sub]
    congr 1
    rw [add_sub_add_right_eq_sub]
  · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨A x + b, ⟨x, hx, rfl⟩, A y + b, ⟨y, hy, rfl⟩, ?_⟩
    rw [map_smul, map_sub]
    congr 1
    rw [add_sub_add_right_eq_sub]

lemma halvedDiff_image_linearEquiv (K : Set R3) (A : R3 ≃L[ℝ] R3) :
    halvedDiff (A '' K) = A '' halvedDiff K := by
  simpa using halvedDiff_image_affine K A 0

lemma halvedDiff_translate (K : Set R3) (p₀ : R3) :
    halvedDiff ((fun x => x - p₀) '' K) = halvedDiff K := by
  have h := halvedDiff_image_affine K (ContinuousLinearEquiv.refl ℝ R3) (-p₀)
  simpa [sub_eq_add_neg] using h

lemma isConvexBody_image_affine {K : Set R3} (hK : IsConvexBody K)
    (A : R3 ≃L[ℝ] R3) (b : R3) :
    IsConvexBody ((fun x => A x + b) '' K) := by
  rcases hK with ⟨hcomp, hconv, hint⟩
  let e : R3 ≃ₜ R3 := A.toHomeomorph.trans (Homeomorph.addRight b)
  have he : (fun x => A x + b) = e := rfl
  refine ⟨?_, ?_, ?_⟩
  · exact hcomp.image e.continuous
  · intro x hx y hy c d hc hd hcd
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    refine ⟨c • x' + d • y', hconv hx' hy' hc hd hcd, ?_⟩
    dsimp only
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    have hb : c • b + d • b = b := by rw [← add_smul, hcd, one_smul]
    calc c • A x' + d • A y' + b
        = c • A x' + d • A y' + (c • b + d • b) := by rw [hb]
      _ = c • A x' + c • b + (d • A y' + d • b) := by abel
  · rw [he, ← e.image_interior]
    exact hint.image e

lemma isConvexBody_image_linearEquiv {K : Set R3} (hK : IsConvexBody K)
    (A : R3 ≃L[ℝ] R3) :
    IsConvexBody (A '' K) := by
  simpa using isConvexBody_image_affine hK A 0

lemma zero_mem_interior_halvedDiff {K : Set R3} (hK : IsConvexBody K) :
    (0 : R3) ∈ interior (halvedDiff K) := by
  rcases hK.2.2 with ⟨p, hp⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
  rcases hp with ⟨r, hr, hball⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r, hr, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hpz1 : p + z ∈ K := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  have hpz2 : p - z ∈ K := hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_neg] using hz)
  refine ⟨p + z, hpz1, p - z, hpz2, ?_⟩
  ext i
  change z i = (1 / 2 : ℝ) * (p i + z i - (p i - z i))
  ring

lemma halvedDiff_isConvexBody {K : Set R3} (hK : IsConvexBody K) :
    IsConvexBody (halvedDiff K) := by
  refine ⟨?_, ?_, ⟨0, zero_mem_interior_halvedDiff hK⟩⟩
  · have hEq : halvedDiff K = (fun p : R3 × R3 => (1 / 2 : ℝ) • (p.1 - p.2)) '' (K ×ˢ K) := by
      ext z
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨x, hx, y, hy, rfl⟩
    rw [hEq]
    exact (hK.1.prod hK.1).image
      (((continuous_const : Continuous fun _ : R3 × R3 => (1 / 2 : ℝ))).smul
        (continuous_fst.sub continuous_snd))
  · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    rcases hz₁ with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
    rcases hz₂ with ⟨x₂, hx₂, y₂, hy₂, rfl⟩
    refine ⟨a • x₁ + b • x₂, hK.2.1 hx₁ hx₂ ha hb hab,
            a • y₁ + b • y₂, hK.2.1 hy₁ hy₂ ha hb hab, ?_⟩
    ext i
    change a * ((1 / 2 : ℝ) * (x₁ i - y₁ i)) + b * ((1 / 2 : ℝ) * (x₂ i - y₂ i)) =
      (1 / 2 : ℝ) * (a * x₁ i + b * x₂ i - (a * y₁ i + b * y₂ i))
    ring

lemma isParallelepiped_image_affine_iff (K : Set R3) (A : R3 ≃L[ℝ] R3) (b : R3) :
    IsParallelepiped ((fun x => A x + b) '' K) ↔ IsParallelepiped K := by
  constructor
  · rintro ⟨B, c, h⟩
    refine ⟨B.trans A.symm, A.symm (c - b), ?_⟩
    ext x
    constructor
    · intro hx
      have hAx : A x + b ∈ (fun y => B y + c) '' unitCube := by
        rw [← h]
        exact ⟨x, hx, rfl⟩
      rcases hAx with ⟨u, hu, huEq⟩
      refine ⟨u, hu, ?_⟩
      change A.symm (B u) + A.symm (c - b) = x
      rw [← map_add]
      have h1 : B u + (c - b) = A x := by
        have : B u + c = A x + b := huEq
        calc B u + (c - b) = (B u + c) - b := by abel
          _ = (A x + b) - b := by rw [this]
          _ = A x := by abel
      rw [h1, A.symm_apply_apply]
    · rintro ⟨u, hu, rfl⟩
      have hmem : B u + c ∈ (fun y => A y + b) '' K := by
        rw [h]
        exact ⟨u, hu, rfl⟩
      rcases hmem with ⟨y, hy, hyEq⟩
      have hxy : y = A.symm (B u) + A.symm (c - b) := by
        have h1 : A y = B u + (c - b) := by
          have : A y + b = B u + c := hyEq
          calc A y = (A y + b) - b := by abel
            _ = (B u + c) - b := by rw [this]
            _ = B u + (c - b) := by abel
        calc y = A.symm (A y) := (A.symm_apply_apply y).symm
          _ = A.symm (B u + (c - b)) := by rw [h1]
          _ = A.symm (B u) + A.symm (c - b) := map_add _ _ _
      change A.symm (B u) + A.symm (c - b) ∈ K
      rwa [← hxy]
  · rintro ⟨B, c, rfl⟩
    refine ⟨B.trans A, A c + b, ?_⟩
    ext x
    simp only [mem_image, ContinuousLinearEquiv.trans_apply]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by rw [map_add]; abel⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨B u + c, ⟨u, hu, rfl⟩, by rw [map_add]; abel⟩

lemma isParallelepiped_image_linearEquiv_iff (K : Set R3) (A : R3 ≃L[ℝ] R3) :
    IsParallelepiped (A '' K) ↔ IsParallelepiped K := by
  simpa using isParallelepiped_image_affine_iff K A 0

/-! ### Lemma 5.1: Parallelepipeds and the halved difference body -/

private lemma unitCube_subset_of_signs_mem {K₀ : Set R3} (hconv : Convex ℝ K₀)
    (hsigns : ∀ σ : R3, (∀ i : Fin 3, σ i = 1 ∨ σ i = -1) → σ ∈ K₀) :
    unitCube ⊆ K₀ := by
  let mk : ℝ → ℝ → ℝ → R3 := fun a b c => WithLp.toLp 2 ![a, b, c]
  have hmk_signs : ∀ a b c : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
      mk a b c ∈ K₀ := by
    intro a b c ha hb hc
    apply hsigns
    intro i
    fin_cases i <;> assumption
  have hcombo : ∀ {u v : R3}, u ∈ K₀ → v ∈ K₀ → ∀ t : ℝ, |t| ≤ 1 →
      ((1 + t) / 2) • u + ((1 - t) / 2) • v ∈ K₀ := by
    intro u v hu hv t ht
    rw [abs_le] at ht
    exact hconv hu hv (by linarith) (by linarith) (by ring)
  have step1 : ∀ a b t : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → |t| ≤ 1 →
      mk a b t ∈ K₀ := by
    intro a b t ha hb ht
    have h1 := hcombo (hmk_signs a b 1 ha hb (Or.inl rfl))
      (hmk_signs a b (-1) ha hb (Or.inr rfl)) t ht
    convert h1 using 1
    ext i
    fin_cases i <;> simp [mk] <;> ring
  have step2 : ∀ a t₁ t₂ : ℝ, (a = 1 ∨ a = -1) → |t₁| ≤ 1 → |t₂| ≤ 1 →
      mk a t₁ t₂ ∈ K₀ := by
    intro a t₁ t₂ ha ht₁ ht₂
    have h1 := hcombo (step1 a 1 t₂ ha (Or.inl rfl) ht₂)
      (step1 a (-1) t₂ ha (Or.inr rfl) ht₂) t₁ ht₁
    convert h1 using 1
    ext i
    fin_cases i <;> simp [mk] <;> ring
  intro x hx
  have h1 := hcombo (step2 1 (x 1) (x 2) (Or.inl rfl) (hx 1) (hx 2))
    (step2 (-1) (x 1) (x 2) (Or.inr rfl) (hx 1) (hx 2)) (x 0) (hx 0)
  convert h1 using 1
  ext i
  fin_cases i <;> simp [mk] <;> ring

/-- **Lemma 5.1**: For a convex body `K ⊂ ℝ³`, `halvedDiff K` is a parallelepiped if and only if
`K` is a parallelepiped. -/
theorem _root_.Hadwiger3D.halvedDiff_isParallelepiped_iff {K : Set R3} (hK : IsConvexBody K) :
    IsParallelepiped (halvedDiff K) ↔ IsParallelepiped K := by
  constructor
  · rintro ⟨A, c₀, hS⟩
    -- Step 1: Symmetry of `halvedDiff K` forces `c₀ = 0`.
    have hc₀ : c₀ = 0 := by
      let u : R3 := A.symm c₀
      let y : R3 := WithLp.toLp 2 (fun i => if 0 ≤ u i then (1 : ℝ) else -1)
      have hy : y ∈ unitCube := by
        intro i
        change |if 0 ≤ u i then (1 : ℝ) else -1| ≤ 1
        split_ifs <;> norm_num
      have hmem : A y + c₀ ∈ halvedDiff K := by
        rw [hS]
        exact ⟨y, hy, rfl⟩
      have hneg : -(A y + c₀) ∈ halvedDiff K := (halvedDiff_symm K _).mp hmem
      rw [hS] at hneg
      rcases hneg with ⟨y', hy', hy'Eq⟩
      have hy'_eq : y' = -y - (2 : ℝ) • u := by
        have h1 : A y' = A (-y - (2 : ℝ) • u) := by
          rw [map_sub, map_neg, map_smul, show A u = c₀ from A.apply_symm_apply c₀]
          have : A y' + c₀ = -(A y + c₀) := hy'Eq
          ext i
          have hi := congr_arg (fun v : R3 => v i) this
          change A y' i + c₀ i = -(A y i + c₀ i) at hi
          change A y' i = -A y i - 2 * c₀ i
          linarith
        exact A.injective h1
      have hu0 : u = 0 := by
        ext i
        change u i = 0
        have hi : |y' i| ≤ 1 := hy' i
        rw [hy'_eq] at hi
        change |-y i - 2 * u i| ≤ 1 at hi
        have hyi : y i = if 0 ≤ u i then (1 : ℝ) else -1 := rfl
        rw [hyi] at hi
        split_ifs at hi with hge
        · rw [abs_le] at hi
          linarith
        · push Not at hge
          rw [abs_le] at hi
          linarith
      calc c₀ = A u := (A.apply_symm_apply c₀).symm
        _ = A 0 := by rw [hu0]
        _ = 0 := map_zero A
    -- Step 2: Set `Khat := A.symm '' K`, so `halvedDiff Khat = unitCube`.
    have hS0 : halvedDiff K = A '' unitCube := by
      simpa [hc₀] using hS
    let Khat : Set R3 := A.symm '' K
    have hKhat : IsConvexBody Khat := isConvexBody_image_linearEquiv hK A.symm
    have hKhat_ne : Khat.Nonempty := hKhat.2.2.mono interior_subset
    have hKhat_hd : halvedDiff Khat = unitCube := by
      rw [halvedDiff_image_linearEquiv, hS0, ← Set.image_comp]
      have hcomp : (⇑A.symm ∘ ⇑A) = id := funext A.symm_apply_apply
      rw [hcomp, Set.image_id]
    -- Step 3: For each coordinate `j`, find `min` `a j` and `max` `b j` on `Khat` and prove `b j - a j = 2`.
    have hex_min : ∀ j : Fin 3, ∃ p ∈ Khat, ∀ x ∈ Khat, p j ≤ x j := fun j =>
      hKhat.1.exists_isMinOn hKhat_ne (EuclideanSpace.proj j).continuous.continuousOn
    have hex_max : ∀ j : Fin 3, ∃ q ∈ Khat, ∀ x ∈ Khat, x j ≤ q j := fun j =>
      hKhat.1.exists_isMaxOn hKhat_ne (EuclideanSpace.proj j).continuous.continuousOn
    choose p hp_mem hp_min using hex_min
    choose q hq_mem hq_max using hex_max
    let a : Fin 3 → ℝ := fun j => p j j
    let b : Fin 3 → ℝ := fun j => q j j
    have hba : ∀ j : Fin 3, b j - a j = 2 := by
      intro j
      have hle : b j - a j ≤ 2 := by
        have hmem : (1 / 2 : ℝ) • (q j - p j) ∈ unitCube := by
          rw [← hKhat_hd]
          exact ⟨q j, hq_mem j, p j, hp_mem j, rfl⟩
        have hj := hmem j
        change |(1 / 2 : ℝ) * (q j j - p j j)| ≤ 1 at hj
        rw [abs_le] at hj
        dsimp [a, b]
        linarith
      have hge : 2 ≤ b j - a j := by
        let ej : R3 := WithLp.toLp 2 (Pi.single j (1 : ℝ))
        have hej : ej ∈ unitCube := by
          intro i
          change |(Pi.single j (1 : ℝ) : Fin 3 → ℝ) i| ≤ 1
          by_cases hij : i = j
          · subst hij; simp
          · simp [Pi.single_eq_of_ne hij]
        rw [← hKhat_hd] at hej
        rcases hej with ⟨x, hx, y, hy, hxy⟩
        have hj := congr_arg (fun v : R3 => v j) hxy
        change (Pi.single j (1 : ℝ) : Fin 3 → ℝ) j = (1 / 2 : ℝ) * (x j - y j) at hj
        simp only [Pi.single_eq_same] at hj
        have hxb : x j ≤ b j := hq_max j x hx
        have hay : a j ≤ y j := hp_min j y hy
        linarith
      linarith
    -- Step 4: Translate `Khat` by `t₀ = ((a + b) / 2)` to get `K₀ ⊆ unitCube` containing all `±1` vertices.
    let t₀ : R3 := WithLp.toLp 2 (fun j => (a j + b j) / 2)
    let K₀ : Set R3 := (fun x => x - t₀) '' Khat
    have hK₀_conv : Convex ℝ K₀ := by
      have h := (isConvexBody_image_affine hKhat (ContinuousLinearEquiv.refl ℝ R3) (-t₀)).2.1
      simpa [K₀, sub_eq_add_neg] using h
    have hK₀_sub : K₀ ⊆ unitCube := by
      rintro _ ⟨x, hx, rfl⟩ j
      have hlo : a j ≤ x j := hp_min j x hx
      have hhi : x j ≤ b j := hq_max j x hx
      have hdiff : b j - a j = 2 := hba j
      change |x j - (a j + b j) / 2| ≤ 1
      rw [abs_le]
      constructor <;> linarith
    have hK₀_hd : halvedDiff K₀ = unitCube := by
      rw [halvedDiff_translate, hKhat_hd]
    have hK₀_signs : ∀ σ : R3, (∀ i : Fin 3, σ i = 1 ∨ σ i = -1) → σ ∈ K₀ := by
      intro σ hσ
      have hσ_cube : σ ∈ unitCube := by
        intro i
        rcases hσ i with h | h <;> simp [h]
      rw [← hK₀_hd] at hσ_cube
      rcases hσ_cube with ⟨x, hx, y, hy, hxy⟩
      have hx_eq : x = σ := by
        ext i
        have hi := congr_arg (fun v : R3 => v i) hxy
        change σ i = (1 / 2 : ℝ) * (x i - y i) at hi
        have hxi := abs_le.mp (hK₀_sub hx i)
        have hyi := abs_le.mp (hK₀_sub hy i)
        rcases hσ i with h | h <;> linarith
      rwa [← hx_eq]
    have hK₀_eq : K₀ = unitCube :=
      Subset.antisymm hK₀_sub (unitCube_subset_of_signs_mem hK₀_conv hK₀_signs)
    -- Step 5: Recover `K = A (unitCube + t₀)`.
    refine ⟨A, A t₀, ?_⟩
    ext x
    constructor
    · intro hx
      have hx' : A.symm x - t₀ ∈ unitCube := by
        rw [← hK₀_eq]
        exact ⟨A.symm x, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨A.symm x - t₀, hx', ?_⟩
      dsimp only
      rw [map_sub, A.apply_symm_apply]
      abel
    · rintro ⟨u, hu, rfl⟩
      rw [← hK₀_eq] at hu
      rcases hu with ⟨y, ⟨z, hz, rfl⟩, hyu⟩
      have hzu : z = A u + A t₀ := by
        have hyu' : A.symm z - t₀ = u := hyu
        have h1 : A.symm z = u + t₀ := by
          calc A.symm z = (A.symm z - t₀) + t₀ := by abel
            _ = u + t₀ := by rw [hyu']
        calc z = A (A.symm z) := (A.apply_symm_apply z).symm
          _ = A (u + t₀) := by rw [h1]
          _ = A u + A t₀ := map_add _ _ _
      dsimp only
      rwa [← hzu]
  · rintro ⟨A, b, rfl⟩
    refine ⟨A, 0, ?_⟩
    rw [halvedDiff_image_affine, halvedDiff_unitCube]
    simp

/-! ### Support function properties for compact convex sets -/

lemma supportFn_bddAbove {C : Set R3} (hC : IsCompact C) (u : R3) :
    BddAbove ((fun x : R3 => inner ℝ x u) '' C) := by
  have hcomp : IsCompact ((fun x : R3 => inner ℝ x u) '' C) :=
    hC.image (continuous_id.inner continuous_const)
  exact hcomp.bddAbove

lemma inner_le_supportFn {C : Set R3} (hC : IsCompact C) {x : R3} (hx : x ∈ C) (u : R3) :
    inner ℝ x u ≤ supportFn C u :=
  le_csSup (supportFn_bddAbove hC u) ⟨x, hx, rfl⟩

lemma supportFn_le_iff {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) (u : R3) (M : ℝ) :
    supportFn C u ≤ M ↔ ∀ x ∈ C, inner ℝ x u ≤ M := by
  unfold supportFn
  rw [csSup_le_iff (supportFn_bddAbove hC u) (hCne.image _)]
  simp

lemma supportFn_continuous {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) :
    Continuous (supportFn C) := by
  rcases hC.isBounded.subset_closedBall (0 : R3) with ⟨R, hR⟩
  have hR_nonneg : 0 ≤ R := by
    rcases hCne with ⟨x₀, hx₀⟩
    have h0 := hR hx₀
    rw [Metric.mem_closedBall, dist_zero_right] at h0
    exact (norm_nonneg x₀).trans h0
  refine Metric.continuous_iff.mpr fun u ε hε => ?_
  refine ⟨ε / (R + 1), div_pos hε (by linarith), fun w hw => ?_⟩
  have hstep : ∀ a b : R3, supportFn C a - supportFn C b ≤ R * ‖a - b‖ := by
    intro a b
    have hle : supportFn C a ≤ supportFn C b + R * ‖a - b‖ := by
      rw [supportFn_le_iff hC hCne]
      intro x hx
      have hxR : ‖x‖ ≤ R := by
        have := hR hx
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hcs : inner ℝ x (a - b) ≤ R * ‖a - b‖ := by
        calc inner ℝ x (a - b)
            ≤ |inner ℝ x (a - b)| := le_abs_self _
          _ ≤ ‖x‖ * ‖a - b‖ := abs_real_inner_le_norm x (a - b)
          _ ≤ R * ‖a - b‖ := by gcongr
      have hxb : inner ℝ x b ≤ supportFn C b := inner_le_supportFn hC hx b
      have hsplit : inner ℝ x a = inner ℝ x b + inner ℝ x (a - b) := by
        rw [inner_sub_right]
        ring
      linarith
    linarith
  rw [Real.dist_eq]
  have h1 := hstep w u
  have h2 := hstep u w
  rw [norm_sub_rev] at h2
  have hdist : ‖w - u‖ < ε / (R + 1) := by simpa [dist_eq_norm] using hw
  have hbound : R * ‖w - u‖ < ε := by
    calc R * ‖w - u‖ ≤ R * (ε / (R + 1)) := by gcongr
      _ < (R + 1) * (ε / (R + 1)) := by
          have : 0 < ε / (R + 1) := div_pos hε (by linarith)
          linarith
      _ = ε := mul_div_cancel₀ ε (by linarith)
  rw [abs_lt]
  constructor <;> linarith

lemma supportFn_smul_nonneg {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (u : R3) :
    supportFn C (t • u) = t * supportFn C u := by
  apply le_antisymm
  · rw [supportFn_le_iff hC hCne]
    intro x hx
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFn hC hx u) ht
  · rcases hC.exists_isMaxOn hCne
      (continuous_id.inner (𝕜 := ℝ) (continuous_const (y := u))).continuousOn with
      ⟨x₀, hx₀, hx₀max⟩
    have hsup : supportFn C u ≤ inner ℝ x₀ u := by
      rw [supportFn_le_iff hC hCne]
      exact fun x hx => hx₀max hx
    calc t * supportFn C u
        ≤ t * inner ℝ x₀ u := mul_le_mul_of_nonneg_left hsup ht
      _ = inner ℝ x₀ (t • u) := (inner_smul_right x₀ u t).symm
      _ ≤ supportFn C (t • u) := inner_le_supportFn hC hx₀ (t • u)

lemma eq_of_supportFn_eq {C₁ C₂ : Set R3}
    (hC₁ : IsCompact C₁) (hC₁_conv : Convex ℝ C₁) (hC₁_ne : C₁.Nonempty)
    (hC₂ : IsCompact C₂) (hC₂_conv : Convex ℝ C₂) (hC₂_ne : C₂.Nonempty)
    (heq : ∀ u : R3, supportFn C₁ u = supportFn C₂ u) :
    C₁ = C₂ := by
  have hsub : ∀ {A B : Set R3}, IsCompact A → Convex ℝ A → A.Nonempty →
      IsCompact B → B.Nonempty → (∀ u : R3, supportFn B u ≤ supportFn A u) → B ⊆ A := by
    intro A B hA hAconv hAne hB hBne hle x hxB
    by_contra hxA
    obtain ⟨f, u, hfu, hux⟩ :=
      geometric_hahn_banach_closed_point hAconv hA.isClosed hxA
    let n : R3 := (InnerProductSpace.toDual ℝ R3).symm f
    have hfn : ∀ y : R3, f y = inner ℝ y n := fun y => by
      have h1 : (InnerProductSpace.toDual ℝ R3 n) y = inner ℝ n y :=
        InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := R3) (x := n) (y := y)
      have h2 : InnerProductSpace.toDual ℝ R3 n = f :=
        (InnerProductSpace.toDual ℝ R3).apply_symm_apply f
      rw [h2] at h1
      rw [h1, real_inner_comm]
    have hA_le : supportFn A n ≤ u := by
      rw [supportFn_le_iff hA hAne]
      intro y hy
      rw [← hfn y]
      exact le_of_lt (hfu y hy)
    have hx_le : inner ℝ x n ≤ supportFn B n := inner_le_supportFn hB hxB n
    have hBn : supportFn B n ≤ supportFn A n := hle n
    rw [hfn x] at hux
    linarith
  exact Subset.antisymm
    (hsub hC₂ hC₂_conv hC₂_ne hC₁ hC₁_ne (fun u => (heq u).le))
    (hsub hC₁ hC₁_conv hC₁_ne hC₂ hC₂_ne (fun u => (heq u).ge))

end

end John

end Hadwiger3D
end

section
open Set Metric Finset Filter
open scoped Topology

namespace Hadwiger3D

open John

noncomputable section

/-! ### Theorem 5.2: John's decomposition for centrally symmetric convex bodies -/

/-- Supporting normal at a unit-sphere contact point of a convex body containing the unit ball
must coincide with the contact point itself. -/
private lemma contact_abs_inner_le_one {S' : Set R3}
    (hS' : IsConvexBody S')
    (hS'_symm : ∀ x : R3, x ∈ S' ↔ -x ∈ S')
    (hS'_zero : (0 : R3) ∈ interior S')
    (hB : Metric.closedBall (0 : R3) 1 ⊆ S')
    {v : R3} (hv_norm : ‖v‖ = 1) (hv_fr : v ∈ frontier S') :
    ∀ x ∈ S', |inner ℝ v x| ≤ 1 := by
  have hv_not_int : v ∉ interior S' := hv_fr.2
  obtain ⟨f, hf⟩ :=
    geometric_hahn_banach_open_point hS'.2.1.interior isOpen_interior hv_not_int
  let n : R3 := (InnerProductSpace.toDual ℝ R3).symm f
  have hfn : ∀ y : R3, f y = inner ℝ n y := fun y => by
    have h1 := InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := R3) (x := n) (y := y)
    have h2 : InnerProductSpace.toDual ℝ R3 n = f :=
      (InnerProductSpace.toDual ℝ R3).apply_symm_apply f
    rw [h2] at h1
    exact h1
  have hf0 : 0 < inner ℝ n v := by
    have h := hf 0 hS'_zero
    rw [hfn 0, hfn v, inner_zero_right] at h
    exact h
  have hn_ne : n ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hf0
    exact lt_irrefl 0 hf0
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
  let u : R3 := ‖n‖⁻¹ • n
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_cancel₀ hn_pos.ne']
  have hu_int : ∀ y ∈ interior S', inner ℝ u y < inner ℝ u v := by
    intro y hy
    have h := hf y hy
    rw [hfn y, hfn v] at h
    simp only [u, inner_smul_left, RCLike.conj_to_real]
    exact mul_lt_mul_of_pos_left h (inv_pos.mpr hn_pos)
  have hu_le : ∀ x ∈ S', inner ℝ u x ≤ inner ℝ u v := by
    intro x hx
    have ht : ∀ k : ℕ, inner ℝ u (((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x) < inner ℝ u v := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hk_le : 1 / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        linarith
      have hmem : (1 / ((k : ℝ) + 2)) • (0 : R3) + (1 - 1 / ((k : ℝ) + 2)) • x ∈ interior S' :=
        hS'.2.1.combo_interior_self_mem_interior hS'_zero hx hk_pos (by linarith) (by ring)
      rw [smul_zero, zero_add] at hmem
      exact hu_int _ hmem
    have htend : Tendsto (fun k : ℕ => inner ℝ u (((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x))
        atTop (𝓝 (inner ℝ u x)) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        have h0_raw : Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have h0_eq : (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) =
            fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by
          funext k
          push_cast
          ring
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          rw [h0_eq]
          exact h0_raw
        simpa using tendsto_const_nhds.sub h0
      have h2 : Tendsto (fun k : ℕ => ((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x) atTop (𝓝 ((1 : ℝ) • x)) :=
        h1.smul_const x
      rw [one_smul] at h2
      exact (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousAt.tendsto.comp h2
    exact le_of_tendsto htend (Eventually.of_forall fun k => le_of_lt (ht k))
  have hu_mem : u ∈ S' := hB (by rw [Metric.mem_closedBall, dist_zero_right, hu_norm])
  have h1 : (1 : ℝ) ≤ inner ℝ u v := by
    have h := hu_le u hu_mem
    rwa [real_inner_self_eq_norm_sq, hu_norm, one_pow] at h
  have h2 : inner ℝ u v ≤ 1 := by
    calc inner ℝ u v ≤ |inner ℝ u v| := le_abs_self _
      _ ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      _ = 1 := by rw [hu_norm, hv_norm, mul_one]
  have huv_eq : inner ℝ u v = 1 := le_antisymm h2 h1
  have huv : u = v := by
    have hsq : ‖u - v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu_norm, hv_norm, huv_eq]
      ring
    have hzero : ‖u - v‖ = 0 := sq_eq_zero_iff.mp hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  rw [huv] at hu_le
  intro x hx
  have hpos : inner ℝ v x ≤ 1 := by
    have h := hu_le x hx
    rwa [real_inner_self_eq_norm_sq, hv_norm, one_pow] at h
  have hneg : -inner ℝ v x ≤ 1 := by
    have h := hu_le (-x) ((hS'_symm x).mp hx)
    rwa [inner_neg_right, real_inner_self_eq_norm_sq, hv_norm, one_pow] at h
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- If `B³ ⊆ S'` is maximal-volume inscribed in a convex body `S'`, then `S² ∩ ∂S'` is nonempty. -/
private lemma contact_nonempty_of_maximal {S' : Set R3}
    (hS' : IsConvexBody S')
    (hS'_zero : (0 : R3) ∈ interior S')
    (hB : Metric.closedBall (0 : R3) 1 ⊆ S')
    (hmax : ∀ T : Mat3, matApply T '' Metric.closedBall (0 : R3) 1 ⊆ S' → |matDet T| ≤ 1) :
    (Metric.sphere (0 : R3) 1 ∩ frontier S').Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hball_int : Metric.closedBall (0 : R3) 1 ⊆ interior S' := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    by_cases h1 : ‖x‖ = 1
    · have hxs : x ∈ Metric.sphere (0 : R3) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]; exact h1
      have hxS : x ∈ S' := hB (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx)
      have hx_nfr : x ∉ frontier S' := by
        intro hfr
        have : x ∈ Metric.sphere (0 : R3) 1 ∩ frontier S' := ⟨hxs, hfr⟩
        rw [hemp] at this
        exact this
      rw [frontier, hS'.1.isClosed.closure_eq] at hx_nfr
      simp only [Set.mem_sdiff, hxS, true_and, not_not] at hx_nfr
      exact hx_nfr
    · by_cases h0 : x = 0
      · rwa [h0]
      · have hlt : ‖x‖ < 1 := lt_of_le_of_ne hx h1
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr h0
        let u : R3 := ‖x‖⁻¹ • x
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
        have huS : u ∈ S' := hB (by rw [Metric.mem_closedBall, dist_zero_right, hu_norm])
        have hcombo : (1 - ‖x‖) • (0 : R3) + ‖x‖ • u ∈ interior S' :=
          hS'.2.1.combo_interior_self_mem_interior hS'_zero huS (by linarith) (le_of_lt hpos) (by ring)
        have hx_eq : (1 - ‖x‖) • (0 : R3) + ‖x‖ • u = x := by
          rw [smul_zero, zero_add]
          simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']
        rwa [hx_eq] at hcombo
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_closedBall (0 : R3) 1).exists_thickening_subset_open isOpen_interior hball_int
  let α : ℝ := 1 + δ / 2
  have hα_gt : 1 < α := by dsimp only [α]; linarith
  have hT_sub : matApply (α • matOne) '' Metric.closedBall (0 : R3) 1 ⊆ S' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [matApply_smul, matApply_matOne]
    have hx_norm : ‖x‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hx
    have hmem_thick : α • x ∈ Metric.thickening δ (Metric.closedBall (0 : R3) 1) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨x, hx, ?_⟩
      rw [dist_eq_norm]
      have hsub : α • x - x = (δ / 2) • x := by
        simp only [α, add_smul, one_smul, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < δ / 2)]
      nlinarith
    exact interior_subset (hthick hmem_thick)
  have hdet_le := hmax (α • matOne) hT_sub
  rw [matDet_smul, matDet_matOne, mul_one, abs_of_pos (by positivity : 0 < α ^ 3)] at hdet_le
  have hα2 : (1 : ℝ) < α ^ 2 := by nlinarith
  have hgt : (1 : ℝ) < α ^ 3 := by nlinarith
  linarith

/-- Separation step of John's theorem: `(1/3) • I₃` lies in the convex hull of `{v vᵀ | v ∈ S² ∩ ∂S'}`. -/
private lemma one_third_matOne_mem_convexHull_contact {S' : Set R3}
    (hS' : IsConvexBody S')
    (hS'_zero : (0 : R3) ∈ interior S')
    (hB : Metric.closedBall (0 : R3) 1 ⊆ S')
    (hmax : ∀ T : Mat3, matApply T '' Metric.closedBall (0 : R3) 1 ⊆ S' → |matDet T| ≤ 1) :
    (1 / 3 : ℝ) • matOne ∈
      convexHull ℝ (rankOne '' (Metric.sphere (0 : R3) 1 ∩ frontier S')) := by
  let C : Set R3 := Metric.sphere (0 : R3) 1 ∩ frontier S'
  have hC_comp : IsCompact C :=
    (isCompact_sphere (0 : R3) 1).inter_right isClosed_frontier
  let Q : Set Mat3 := convexHull ℝ (rankOne '' C)
  have hQ_comp : IsCompact Q :=
    isCompact_convexHull_mat3 (hC_comp.image continuous_rankOne)
  by_contra hnotmem
  obtain ⟨f, u, hfu, huI⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hQ_comp.isClosed hnotmem
  let A : Mat3 := (InnerProductSpace.toDual ℝ Mat3).symm f
  have hfA : ∀ X : Mat3, f X = inner ℝ A X := fun X => by
    have h1 := InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Mat3) (x := A) (y := X)
    have h2 : InnerProductSpace.toDual ℝ Mat3 A = f :=
      (InnerProductSpace.toDual ℝ Mat3).apply_symm_apply f
    rw [h2] at h1
    exact h1
  let δ : ℝ := f ((1 / 3 : ℝ) • matOne) - u
  have hδ : 0 < δ := sub_pos.mpr huI
  have hfI : f ((1 / 3 : ℝ) • matOne) = (1 / 3 : ℝ) * matTrace A := by
    rw [hfA, inner_smul_right, inner_mat3_matOne]
  let A₀ : Mat3 := A - ((1 / 3 : ℝ) * matTrace A - δ / 2) • matOne
  have htrA₀ : matTrace A₀ = (3 / 2 : ℝ) * δ := by
    dsimp only [A₀]
    rw [matTrace_sub, matTrace_smul, matTrace_matOne]
    ring
  have hneg_C : ∀ v ∈ C, inner ℝ v (matApply A₀ v) < -δ / 2 := by
    intro v hv
    have hv_norm : ‖v‖ = 1 := by
      have := hv.1
      rwa [Metric.mem_sphere, dist_zero_right] at this
    have hvQ : rankOne v ∈ Q := subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    have hfv : inner ℝ A (rankOne v) < u := by
      rw [← hfA]
      exact hfu _ hvQ
    have h1 : inner ℝ matOne (rankOne v) = 1 := by
      rw [inner_mat3_rankOne, matApply_matOne, real_inner_self_eq_norm_sq, hv_norm, one_pow]
    rw [← inner_mat3_rankOne]
    dsimp only [A₀]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, h1, mul_one]
    have hu_eq : u = (1 / 3 : ℝ) * matTrace A - δ := by linarith [hfI]
    linarith
  -- Perturbation claim: `(I + ε A₀)(B³) ⊆ S'` for all sufficiently small `ε > 0`.
  have hperturb : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      matApply (matOne + ε • A₀) '' Metric.closedBall (0 : R3) 1 ⊆ S' := by
    by_contra hfail
    push Not at hfail
    have hex : ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / ((k : ℝ) + 1) ∧
        ∃ u : R3, u ∈ Metric.sphere (0 : R3) 1 ∧ matApply (matOne + ε • A₀) u ∉ S' := by
      intro k
      obtain ⟨ε, hεpos, hεle, hnsub⟩ := hfail (1 / ((k : ℝ) + 1)) (by positivity)
      rw [Set.not_subset] at hnsub
      rcases hnsub with ⟨_, ⟨x, hx, rfl⟩, hx_nmem⟩
      have hx_ne : x ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hx_nmem
        exact hx_nmem (interior_subset hS'_zero)
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hx_le : ‖x‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hx
      let w : R3 := ‖x‖⁻¹ • x
      have hw_sph : w ∈ Metric.sphere (0 : R3) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      have hw_nmem : matApply (matOne + ε • A₀) w ∉ S' := by
        intro hw_mem
        have hcombo : (1 - ‖x‖) • (0 : R3) + ‖x‖ • matApply (matOne + ε • A₀) w ∈ S' :=
          hS'.2.1 (interior_subset hS'_zero) hw_mem (by linarith) (le_of_lt hx_pos) (by ring)
        rw [smul_zero, zero_add, ← map_smul] at hcombo
        have hxw : ‖x‖ • w = x := by simp [w, smul_smul, mul_inv_cancel₀ hx_pos.ne']
        rw [hxw] at hcombo
        exact hx_nmem hcombo
      exact ⟨ε, hεpos, hεle, w, hw_sph, hw_nmem⟩
    choose ε hεpos hεle u hu_sph hu_nmem using hex
    obtain ⟨u_star, hu_star_sph, φ, hφ_mono, hu_tend⟩ :=
      (isCompact_sphere (0 : R3) 1).tendsto_subseq hu_sph
    have hε_tend : Tendsto (fun k => ε (φ k)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => le_of_lt (hεpos (φ k))) (fun k => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      calc ε (φ k) ≤ 1 / ((φ k : ℝ) + 1) := hεle (φ k)
        _ ≤ 1 / ((k : ℝ) + 1) := by
            gcongr
            exact_mod_cast hφ_mono.id_le k
    let y : ℕ → R3 := fun k => matApply (matOne + ε (φ k) • A₀) (u (φ k))
    have hy_eq : ∀ k, y k = u (φ k) + ε (φ k) • matApply A₀ (u (φ k)) := fun k => by
      simp only [y, matApply_add, matApply_matOne, matApply_smul]
    have hy_tend : Tendsto y atTop (𝓝 u_star) := by
      have hA_tend : Tendsto (fun k => matApply A₀ (u (φ k))) atTop (𝓝 (matApply A₀ u_star)) :=
        (matApply A₀).continuous.continuousAt.tendsto.comp hu_tend
      have hterm : Tendsto (fun k => ε (φ k) • matApply A₀ (u (φ k))) atTop (𝓝 (0 : R3)) := by
        simpa using hε_tend.smul hA_tend
      have hy_fn : y = fun k => u (φ k) + ε (φ k) • matApply A₀ (u (φ k)) := funext hy_eq
      rw [hy_fn]
      simpa using hu_tend.add hterm
    have hu_star_C : u_star ∈ C := by
      refine ⟨hu_star_sph, ?_⟩
      rw [frontier, hS'.1.isClosed.closure_eq]
      refine ⟨hB (Metric.sphere_subset_closedBall hu_star_sph), ?_⟩
      intro hint
      have hev : ∀ᶠ k in atTop, y k ∈ interior S' :=
        hy_tend.eventually (isOpen_interior.mem_nhds hint)
      rcases hev.exists with ⟨k, hk⟩
      exact hu_nmem (φ k) (interior_subset hk)
    have hneg_star : inner ℝ u_star (matApply A₀ u_star) < -δ / 2 := hneg_C u_star hu_star_C
    let q : ℕ → ℝ := fun k =>
      2 * inner ℝ (u (φ k)) (matApply A₀ (u (φ k))) + ε (φ k) * ‖matApply A₀ (u (φ k))‖ ^ 2
    have hq_tend : Tendsto q atTop (𝓝 (2 * inner ℝ u_star (matApply A₀ u_star))) := by
      have hA_tend : Tendsto (fun k => matApply A₀ (u (φ k))) atTop (𝓝 (matApply A₀ u_star)) :=
        (matApply A₀).continuous.continuousAt.tendsto.comp hu_tend
      have h1 : Tendsto (fun k => 2 * inner ℝ (u (φ k)) (matApply A₀ (u (φ k)))) atTop
          (𝓝 (2 * inner ℝ u_star (matApply A₀ u_star))) :=
        tendsto_const_nhds.mul (hu_tend.inner hA_tend)
      have h2 : Tendsto (fun k => ε (φ k) * ‖matApply A₀ (u (φ k))‖ ^ 2) atTop (𝓝 0) := by
        simpa using hε_tend.mul ((hA_tend.norm).pow 2)
      simpa [q] using h1.add h2
    have hq_neg : ∀ᶠ k in atTop, q k < 0 :=
      hq_tend.eventually (Iio_mem_nhds (by linarith))
    rcases hq_neg.exists with ⟨k, hk⟩
    have hy_norm_sq : ‖y k‖ ^ 2 < 1 := by
      rw [hy_eq k, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hεpos (φ k))]
      have hun : ‖u (φ k)‖ = 1 := by
        have := hu_sph (φ k)
        rwa [Metric.mem_sphere, dist_zero_right] at this
      rw [hun, one_pow]
      have hcalc : 1 + 2 * (ε (φ k) * inner ℝ (u (φ k)) (matApply A₀ (u (φ k)))) +
          (ε (φ k) * ‖matApply A₀ (u (φ k))‖) ^ 2 = 1 + ε (φ k) * q k := by
        dsimp only [q]; ring
      rw [hcalc]
      nlinarith [hεpos (φ k)]
    have hy_norm : ‖y k‖ ≤ 1 := by
      nlinarith [norm_nonneg (y k)]
    have hy_mem : y k ∈ S' := hB (by rw [Metric.mem_closedBall, dist_zero_right]; exact hy_norm)
    exact hu_nmem (φ k) hy_mem
  -- Choose small `ε ∈ (0, ε₀]` where `det (I + ε A₀) > 1`, contradicting maximality.
  rcases hperturb with ⟨ε₀, hε₀, hpert⟩
  rcases matDet_one_add_smul_expansion A₀ with ⟨c₂, c₃, hdet_exp⟩
  let M : ℝ := |c₂| + |c₃| + 1
  have hM_pos : 0 < M := by positivity
  have htr_pos : 0 < matTrace A₀ := by linarith
  let ε : ℝ := min ε₀ (min 1 (matTrace A₀ / (2 * M)))
  have hε_pos : 0 < ε := lt_min hε₀ (lt_min one_pos (by positivity))
  have hε_le₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_leM : ε ≤ matTrace A₀ / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
  have hdet_gt : 1 < matDet (matOne + ε • A₀) := by
    rw [hdet_exp ε]
    have hrem : |ε ^ 2 * c₂ + ε ^ 3 * c₃| ≤ ε ^ 2 * M := by
      calc |ε ^ 2 * c₂ + ε ^ 3 * c₃|
          ≤ |ε ^ 2 * c₂| + |ε ^ 3 * c₃| := abs_add_le _ _
        _ = ε ^ 2 * |c₂| + ε ^ 3 * |c₃| := by
            rw [abs_mul, abs_mul, abs_of_pos (pow_pos hε_pos 2), abs_of_pos (pow_pos hε_pos 3)]
        _ ≤ ε ^ 2 * |c₂| + ε ^ 2 * |c₃| := by
            have : ε ^ 3 ≤ ε ^ 2 := by nlinarith
            gcongr
        _ ≤ ε ^ 2 * M := by
            dsimp only [M]
            nlinarith
    have hrem_lt : ε ^ 2 * M ≤ ε * (matTrace A₀ / 2) := by
      have h1 : ε * M ≤ matTrace A₀ / 2 := by
        have := mul_le_mul_of_nonneg_right hε_leM (le_of_lt hM_pos)
        calc ε * M ≤ matTrace A₀ / (2 * M) * M := this
          _ = matTrace A₀ / 2 := by field_simp
      nlinarith
    have hlo : -(ε ^ 2 * M) ≤ ε ^ 2 * c₂ + ε ^ 3 * c₃ := (abs_le.mp hrem).1
    nlinarith
  have hdet_le := hmax (matOne + ε • A₀) (hpert ε hε_pos hε_le₀)
  have hgt_abs : 1 < |matDet (matOne + ε • A₀)| :=
    lt_of_lt_of_le hdet_gt (le_abs_self _)
  linarith

/-- **Theorem 5.2 (John's decomposition for centrally symmetric bodies)**:
Every centrally symmetric convex body `S ⊂ ℝ³` (`0 ∈ int S`) admits an invertible linear
normalization `S̃ = M⁻¹(S)` containing `B³` together with `r ≥ 3` pairwise noncollinear
unit contact vectors `v_s ∈ S² ∩ ∂S̃` and positive weights `c_s > 0` summing to `3`
giving a resolution of the identity `⟨x, y⟩ = ∑ c_s ⟨v_s, x⟩ ⟨v_s, y⟩` and `|⟨v_s, x⟩| ≤ 1`
on `S̃`. -/
theorem john_decomposition_symm {S : Set R3}
    (hS : IsConvexBody S)
    (hS_symm : ∀ x : R3, x ∈ S ↔ -x ∈ S)
    (hS_zero : (0 : R3) ∈ interior S) :
    ∃ (M : R3 ≃L[ℝ] R3),
      let S' := M.symm '' S
      Metric.closedBall (0 : R3) 1 ⊆ S' ∧
      IsConvexBody S' ∧
      (∀ x : R3, x ∈ S' ↔ -x ∈ S') ∧
      (0 : R3) ∈ interior S' ∧
      ∃ (r : ℕ) (v : Fin r → R3) (c : Fin r → ℝ),
        3 ≤ r ∧
        (∀ s : Fin r, ‖v s‖ = 1 ∧ v s ∈ frontier S') ∧
        (∀ s t : Fin r, s ≠ t → v s ≠ v t ∧ v s ≠ -(v t)) ∧
        (∀ s : Fin r, 0 < c s) ∧
        (∑ s : Fin r, c s = 3) ∧
        (∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y) ∧
        (∀ s : Fin r, ∀ x ∈ S', |inner ℝ (v s) x| ≤ 1) := by
  -- Step 1: Compactness of `ℳ = {M : Mat3 | M(B³) ⊆ S}` and maximization of `|det M|`.
  let ℳ : Set Mat3 := {M : Mat3 | matApply M '' Metric.closedBall (0 : R3) 1 ⊆ S}
  have hℳ_closed : IsClosed ℳ := by
    have hEq : ℳ = ⋂ x ∈ Metric.closedBall (0 : R3) 1, (fun M : Mat3 => matApply M x) ⁻¹' S := by
      ext M
      simp [ℳ, Set.subset_def]
    rw [hEq]
    exact isClosed_biInter fun x _ => hS.1.isClosed.preimage (continuous_matApply_fst x)
  have hℳ_bdd : Bornology.IsBounded ℳ := by
    rcases hS.1.isBounded.subset_closedBall (0 : R3) with ⟨R₀, hR₀⟩
    have hR₀_nonneg : 0 ≤ R₀ := by
      have := hR₀ (interior_subset hS_zero)
      rw [Metric.mem_closedBall, dist_zero_right, norm_zero] at this
      exact this
    refine (Metric.isBounded_closedBall (x := (0 : Mat3)) (r := 3 * R₀)).subset fun M hM => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ i j : Fin 3, |M (i, j)| ≤ R₀ := by
      intro i j
      let ej : R3 := WithLp.toLp 2 (Pi.single j (1 : ℝ))
      have hej_norm : ‖ej‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ k : Fin 3, ‖(Pi.single j (1 : ℝ) : Fin 3 → ℝ) k‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        change Real.sqrt (∑ k : Fin 3, ‖(Pi.single j (1 : ℝ) : Fin 3 → ℝ) k‖ ^ 2) = 1
        rw [hsum, Real.sqrt_one]
      have hej_mem : ej ∈ Metric.closedBall (0 : R3) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, hej_norm]
      have hMej_S : matApply M ej ∈ S := hM ⟨ej, hej_mem, rfl⟩
      have hMej_norm : ‖matApply M ej‖ ≤ R₀ := by
        have := hR₀ hMej_S
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hval : (matApply M ej) i = M (i, j) := by
        rw [matApply_apply_coord]
        rw [Finset.sum_eq_single j]
        · change M (i, j) * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) j = M (i, j)
          simp
        · intro k _ hkj
          change M (i, k) * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k = 0
          simp [Pi.single_eq_of_ne hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      calc |M (i, j)| = |(matApply M ej) i| := by rw [hval]
        _ ≤ ‖matApply M ej‖ := PiLp.norm_apply_le (matApply M ej) i
        _ ≤ R₀ := hMej_norm
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2 ≤ (3 * R₀) ^ 2 := by
      have hterm : ∀ p : Fin 3 × Fin 3, ‖M p‖ ^ 2 ≤ R₀ ^ 2 := fun p => by
        rw [Real.norm_eq_abs]
        have := hcoord p.1 p.2
        nlinarith [abs_nonneg (M p)]
      calc ∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2
          ≤ ∑ _p : Fin 3 × Fin 3, R₀ ^ 2 := Finset.sum_le_sum fun p _ => hterm p
        _ = 9 * R₀ ^ 2 := by simp
        _ = (3 * R₀) ^ 2 := by ring
    calc Real.sqrt (∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2)
        ≤ Real.sqrt ((3 * R₀) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 3 * R₀ := Real.sqrt_sq (by linarith)
  have hℳ_comp : IsCompact ℳ := Metric.isCompact_of_isClosed_isBounded hℳ_closed hℳ_bdd
  -- Exhibit a positive-determinant matrix in `ℳ`.
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hS_zero
  rcases hS_zero with ⟨r₀, hr₀, hr₀_ball⟩
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_mem : r₁ • matOne ∈ ℳ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [matApply_smul, matApply_matOne]
    apply hr₀_ball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr₁_pos]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    dsimp only [r₁]
    nlinarith [norm_nonneg x]
  obtain ⟨Mstar, hMstar_mem, hMstar_max⟩ :=
    hℳ_comp.exists_isMaxOn ⟨r₁ • matOne, hr₁_mem⟩ (continuous_abs.comp continuous_matDet).continuousOn
  have hdet_pos : 0 < |matDet Mstar| := by
    have h1 : |matDet (r₁ • matOne)| ≤ |matDet Mstar| := hMstar_max hr₁_mem
    rw [matDet_smul, matDet_matOne, mul_one, abs_of_pos (by positivity : 0 < r₁ ^ 3)] at h1
    exact lt_of_lt_of_le (by positivity) h1
  have hdet_ne : matDet Mstar ≠ 0 := abs_pos.mp hdet_pos
  -- Step 2: Normalize `S' := M.symm '' S`.
  let M : R3 ≃L[ℝ] R3 := matEquiv Mstar hdet_ne
  let S' : Set R3 := M.symm '' S
  have hB : Metric.closedBall (0 : R3) 1 ⊆ S' := by
    intro x hx
    exact ⟨M x, hMstar_mem ⟨x, hx, rfl⟩, M.symm_apply_apply x⟩
  have hS' : IsConvexBody S' := isConvexBody_image_linearEquiv hS M.symm
  have hS'_symm : ∀ x : R3, x ∈ S' ↔ -x ∈ S' := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨-y, (hS_symm y).mp hy, map_neg M.symm y⟩
    · rintro ⟨y, hy, hyx⟩
      refine ⟨-y, (hS_symm y).mp hy, ?_⟩
      rw [map_neg, hyx, neg_neg]
  have hS'_zero : (0 : R3) ∈ interior S' := by
    have hsub : Metric.ball (0 : R3) 1 ⊆ S' := Metric.ball_subset_closedBall.trans hB
    exact mem_interior.mpr ⟨Metric.ball (0 : R3) 1, hsub, isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have hmax_S' : ∀ T : Mat3, matApply T '' Metric.closedBall (0 : R3) 1 ⊆ S' → |matDet T| ≤ 1 := by
    intro T hT
    have hMT_mem : ofMat (toMat Mstar * toMat T) ∈ ℳ := by
      rintro _ ⟨x, hx, rfl⟩
      rw [matApply_mul]
      have hTx : matApply T x ∈ S' := hT ⟨x, hx, rfl⟩
      rcases hTx with ⟨y, hy, hyEq⟩
      have : matApply Mstar (matApply T x) = y := by
        change M (matApply T x) = y
        rw [← hyEq, M.apply_symm_apply]
      rwa [this]
    have hle : |matDet (ofMat (toMat Mstar * toMat T))| ≤ |matDet Mstar| := hMstar_max hMT_mem
    rw [matDet_mul, abs_mul] at hle
    nlinarith
  -- Step 3: Apply separation to obtain `(1/3) • matOne ∈ convexHull (rankOne '' C)`.
  have hmem_hull := one_third_matOne_mem_convexHull_contact hS' hS'_zero hB hmax_S'
  obtain ⟨ι, hfin, z, w, hz_range, hz_ind, hw_pos, hw_sum, hz_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem_hull
  let r : ℕ := Fintype.card ι
  let e : Fin r ≃ ι := (Fintype.equivFin ι).symm
  have hex_v : ∀ s : Fin r, ∃ u : R3, u ∈ Metric.sphere (0 : R3) 1 ∩ frontier S' ∧
      rankOne u = z (e s) := fun s => hz_range ⟨e s, rfl⟩
  choose v hv_mem hv_eq using hex_v
  let c : Fin r → ℝ := fun s => 3 * w (e s)
  have hc_pos : ∀ s : Fin r, 0 < c s := fun s => by
    dsimp only [c]; linarith [hw_pos (e s)]
  have hc_sum : ∑ s : Fin r, c s = 3 := by
    dsimp only [c]
    rw [← Finset.mul_sum, Equiv.sum_comp e w, hw_sum, mul_one]
  have hmat_sum : ∑ s : Fin r, c s • rankOne (v s) = matOne := by
    have h1 : ∑ s : Fin r, c s • rankOne (v s) = (3 : ℝ) • ∑ s : Fin r, w (e s) • z (e s) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [c]
      rw [hv_eq s, mul_smul]
    rw [h1, Equiv.sum_comp e (fun i => w i • z i), hz_comb, smul_smul]
    norm_num
  have hv_spec : ∀ s : Fin r, ‖v s‖ = 1 ∧ v s ∈ frontier S' := fun s =>
    ⟨by have := (hv_mem s).1; rwa [Metric.mem_sphere, dist_zero_right] at this, (hv_mem s).2⟩
  have hv_noncol : ∀ s t : Fin r, s ≠ t → v s ≠ v t ∧ v s ≠ -(v t) := by
    intro s t hst
    have hneq : rankOne (v s) ≠ rankOne (v t) := by
      rw [hv_eq s, hv_eq t]
      exact fun h => hst (e.injective (hz_ind.injective h))
    rw [ne_eq, rankOne_eq_iff (hv_spec s).1 (hv_spec t).1, not_or] at hneq
    exact hneq
  have hdecomp : ∀ x y : R3,
      inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y := by
    intro x y
    have hcoord : ∀ i j : Fin 3,
        ∑ s : Fin r, c s * (v s i * v s j) = if i = j then (1 : ℝ) else 0 := by
      intro i j
      have h := congr_arg (fun X : Mat3 => X (i, j)) hmat_sum
      have hlhs : (∑ s : Fin r, c s • rankOne (v s)) (i, j) =
          ∑ s : Fin r, c s * (v s i * v s j) := by
        simp [rankOne]
      have hrhs : matOne (i, j) = if i = j then (1 : ℝ) else 0 := by
        simp [matOne, ofMat, Matrix.one_apply]
      dsimp only at h
      rw [hlhs, hrhs] at h
      exact h
    calc inner ℝ x y
        = ∑ i : Fin 3, x i * y i := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, (if i = j then (1 : ℝ) else 0) * (x i * y j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp
      _ = ∑ i : Fin 3, ∑ j : Fin 3, (∑ s : Fin r, c s * (v s i * v s j)) * (x i * y j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hcoord i j]
      _ = ∑ s : Fin r, c s * (∑ i : Fin 3, v s i * x i) * (∑ j : Fin 3, v s j * y j) := by
            simp_rw [Finset.sum_mul]
            trans (∑ i : Fin 3, ∑ s : Fin r, ∑ j : Fin 3, c s * (v s i * v s j) * (x i * y j))
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => ?_
              simp only [Fin.sum_univ_three]
              ring
      _ = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have hx : inner ℝ (v s) x = ∑ i : Fin 3, v s i * x i := by
              rw [PiLp.inner_apply]
              refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
            have hy : inner ℝ (v s) y = ∑ j : Fin 3, v s j * y j := by
              rw [PiLp.inner_apply]
              refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
            rw [hx, hy]
  have hr_ge : 3 ≤ r := by
    by_contra hlt
    push Not at hlt
    let L : R3 →ₗ[ℝ] (Fin r → ℝ) :=
      { toFun := fun x s => inner ℝ (v s) x
        map_add' := fun x y => by ext s; exact inner_add_right (v s) x y
        map_smul' := fun a x => by ext s; simp [inner_smul_right] }
    have hker : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
      have hle : Module.finrank ℝ R3 ≤ Module.finrank ℝ (Fin r → ℝ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
      rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun] at hle
      omega
    obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hzero : ∀ s : Fin r, inner ℝ (v s) x = 0 := fun s =>
      congr_fun (LinearMap.mem_ker.mp hxker) s
    have hxx : inner ℝ x x = 0 := by
      rw [hdecomp x x]
      exact Finset.sum_eq_zero fun s _ => by simp [hzero s]
    exact hxne (inner_self_eq_zero.mp hxx)
  have hsupport : ∀ s : Fin r, ∀ x ∈ S', |inner ℝ (v s) x| ≤ 1 := fun s =>
    contact_abs_inner_le_one hS' hS'_symm hS'_zero hB (hv_spec s).1 (hv_spec s).2
  exact ⟨M, hB, hS', hS'_symm, hS'_zero, r, v, c, hr_ge, hv_spec, hv_noncol, hc_pos, hc_sum,
    hdecomp, hsupport⟩

end

end Hadwiger3D
end

section
open Set Metric Finset MeasureTheory
open scoped Topology

namespace Hadwiger3D

open John

noncomputable section

/-! ### Theorem 5.3: Mean width in John's position -/

private lemma supportFn_zero {C : Set R3} (hCne : C.Nonempty) :
    supportFn C 0 = 0 := by
  unfold supportFn
  have hImg : (fun x : R3 => inner ℝ x (0 : R3)) '' C = {0} := by
    ext r
    simp only [mem_image, inner_zero_right, mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; rcases hCne with ⟨x, hx⟩; exact ⟨x, hx, rfl⟩
  rw [hImg, csSup_singleton]

/-- Upper bound and rigidity for the mean width of a convex body `S'` in John's position:
`∫ u : S², supportFn S' u ∂σSphere ≤ 3 / 2`, and equality forces `IsParallelepiped S'`. -/
theorem meanWidth_john_le_and_rigidity {S' : Set R3}
    (hS' : IsConvexBody S')
    (hB : Metric.closedBall (0 : R3) 1 ⊆ S')
    {r : ℕ} {v : Fin r → R3} {c : Fin r → ℝ}
    (hr : 3 ≤ r)
    (hv_norm : ∀ s : Fin r, ‖v s‖ = 1)
    (hv_noncol : ∀ s t : Fin r, s ≠ t → v s ≠ v t ∧ v s ≠ -(v t))
    (hc_pos : ∀ s : Fin r, 0 < c s)
    (hc_sum : ∑ s : Fin r, c s = 3)
    (hdecomp : ∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y)
    (hsupport : ∀ s : Fin r, ∀ x ∈ S', |inner ℝ (v s) x| ≤ 1)
    (h_half : ∀ w : R3, ‖w‖ = 1 → ∫ u : S2, |inner ℝ w u.1| ∂σSphere = 1 / 2) :
    Continuous (fun u : S2 => supportFn S' u.1) ∧
    (∫ u : S2, supportFn S' u.1 ∂σSphere ≤ 3 / 2) ∧
    (∫ u : S2, supportFn S' u.1 ∂σSphere = 3 / 2 → IsParallelepiped S') := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  have hS'_ne : S'.Nonempty := ⟨0, hB (Metric.mem_closedBall_self zero_le_one)⟩
  have hcont_h : Continuous (fun u : S2 => supportFn S' u.1) :=
    (supportFn_continuous hS'.1 hS'_ne).comp continuous_subtype_val
  let F : R3 → ℝ := fun u => ∑ s : Fin r, c s * |inner ℝ (v s) u|
  have hcont_F : Continuous (fun u : S2 => F u.1) :=
    continuous_finsetSum _ fun s _ =>
      continuous_const.mul
        (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val))
  have hpt : ∀ u : R3, supportFn S' u ≤ F u := by
    intro u
    rw [supportFn_le_iff hS'.1 hS'_ne]
    intro x hx
    rw [hdecomp x u]
    refine Finset.sum_le_sum fun s _ => ?_
    have hcs := le_abs_self (inner ℝ (v s) x * inner ℝ (v s) u)
    rw [abs_mul] at hcs
    have hx_le : |inner ℝ (v s) x| ≤ 1 := hsupport s x hx
    have hc_le : 0 ≤ c s := le_of_lt (hc_pos s)
    calc c s * inner ℝ (v s) x * inner ℝ (v s) u
        = c s * (inner ℝ (v s) x * inner ℝ (v s) u) := by ring
      _ ≤ c s * (|inner ℝ (v s) x| * |inner ℝ (v s) u|) :=
          mul_le_mul_of_nonneg_left hcs hc_le
      _ ≤ c s * (1 * |inner ℝ (v s) u|) := by
          gcongr
      _ = c s * |inner ℝ (v s) u| := by ring
  have hint_h : Integrable (fun u : S2 => supportFn S' u.1) σSphere :=
    hcont_h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_term : ∀ s : Fin r, Integrable (fun u : S2 => c s * |inner ℝ (v s) u.1|) σSphere :=
    fun s =>
      (continuous_const.mul
        (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_F : Integrable (fun u : S2 => F u.1) σSphere :=
    hcont_F.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt_F : ∫ u : S2, F u.1 ∂σSphere = 3 / 2 := by
    dsimp only [F]
    rw [integral_finsetSum _ fun s _ => hint_term s]
    have hterm : ∀ s : Fin r, ∫ u : S2, c s * |inner ℝ (v s) u.1| ∂σSphere = c s * (1 / 2) := by
      intro s
      rw [integral_const_mul, h_half (v s) (hv_norm s)]
    simp_rw [hterm, ← Finset.sum_mul, hc_sum]
    norm_num
  have hle : ∫ u : S2, supportFn S' u.1 ∂σSphere ≤ 3 / 2 := by
    calc ∫ u : S2, supportFn S' u.1 ∂σSphere
        ≤ ∫ u : S2, F u.1 ∂σSphere := integral_mono hint_h hint_F fun u => hpt u.1
      _ = 3 / 2 := hInt_F
  refine ⟨hcont_h, hle, fun heq_int => ?_⟩
  -- Equality case: `F u = supportFn S' u` everywhere on `S²`, hence on all of `ℝ³`.
  let g : S2 → ℝ := fun u => F u.1 - supportFn S' u.1
  have hg_cont : Continuous g := hcont_F.sub hcont_h
  have hg_nonneg : 0 ≤ g := fun u => sub_nonneg.mpr (hpt u.1)
  have hg_int : Integrable g σSphere := hint_F.sub hint_h
  have hg_int_zero : ∫ u : S2, g u ∂σSphere = 0 := by
    dsimp only [g]
    rw [integral_sub hint_F hint_h, hInt_F, heq_int, sub_self]
  have hg_ae : g =ᵐ[σSphere] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hg_int_zero
  have hg_zero : g = 0 :=
    (Continuous.ae_eq_iff_eq σSphere hg_cont continuous_const).mp hg_ae
  have hEq_S2 : ∀ u : S2, supportFn S' u.1 = F u.1 := fun u => by
    have h0 : g u = 0 := congr_fun hg_zero u
    dsimp only [g] at h0
    linarith
  have hEq_R3 : ∀ u : R3, supportFn S' u = F u := by
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [supportFn_zero hS'_ne]
      simp [F]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let u0 : S2 := ⟨‖u‖⁻¹ • u, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
      have hu_eq : u = ‖u‖ • u0.1 := by
        simp [u0, smul_smul, mul_inv_cancel₀ hpos.ne']
      rw [hu_eq, supportFn_smul_nonneg hS'.1 hS'_ne (le_of_lt hpos), hEq_S2 u0]
      dsimp only [F]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      conv_rhs => rw [inner_smul_right, abs_mul, abs_of_pos hpos]
      ring
  -- Step 2: Orthonormality of `v`, hence `r = 3` and `c s = 1`.
  have hv_ortho : Orthonormal ℝ v := by
    refine ⟨hv_norm, fun {t s} hts => ?_⟩
    have hvt_supp : supportFn S' (v t) = 1 := by
      apply le_antisymm
      · rw [supportFn_le_iff hS'.1 hS'_ne]
        intro x hx
        rw [real_inner_comm]
        exact (le_abs_self _).trans (hsupport t x hx)
      · have hvt_mem : v t ∈ S' :=
          hB (by rw [Metric.mem_closedBall, dist_zero_right, hv_norm t])
        calc (1 : ℝ) = inner ℝ (v t) (v t) := by
                rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow]
          _ ≤ supportFn S' (v t) := inner_le_supportFn hS'.1 hvt_mem (v t)
    have hF_vt : F (v t) = 1 := by rw [← hEq_R3 (v t), hvt_supp]
    have hsq_vt : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 = 1 := by
      have h1 := hdecomp (v t) (v t)
      rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow] at h1
      calc ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2
          = ∑ i : Fin r, c i * inner ℝ (v i) (v t) * inner ℝ (v i) (v t) := by
              refine Finset.sum_congr rfl fun i _ => by rw [sq_abs]; ring
        _ = 1 := h1.symm
    have hsum_zero : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) = 0 := by
      have hsub : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) =
          F (v t) - ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 := by
        dsimp only [F]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, hF_vt, hsq_vt, sub_self]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin r)),
        0 ≤ c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) := by
      intro i _
      have habs_le : |inner ℝ (v i) (v t)| ≤ 1 := by
        calc |inner ℝ (v i) (v t)| ≤ ‖v i‖ * ‖v t‖ := abs_real_inner_le_norm (v i) (v t)
          _ = 1 := by rw [hv_norm i, hv_norm t, mul_one]
      have h1 : 0 ≤ 1 - |inner ℝ (v i) (v t)| := sub_nonneg.mpr habs_le
      exact mul_nonneg (mul_nonneg (le_of_lt (hc_pos i)) (abs_nonneg _)) h1
    have hterm_s : c s * |inner ℝ (v s) (v t)| * (1 - |inner ℝ (v s) (v t)|) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero s (Finset.mem_univ s)
    have hcs_ne : c s ≠ 0 := (hc_pos s).ne'
    have hne1 : 1 - |inner ℝ (v s) (v t)| ≠ 0 := by
      intro h0
      have habs1 : |inner ℝ (v s) (v t)| = 1 := by linarith
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs1 with hpos1 | hneg1
      · have hsq : ‖v s - v t‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hv_norm s, hv_norm t, hpos1]; ring
        have heq : v s = v t := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
        exact (hv_noncol s t hts.symm).1 heq
      · have hsq : ‖v s + v t‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, hv_norm s, hv_norm t, hneg1]; ring
        have heq : v s = -(v t) := eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
        exact (hv_noncol s t hts.symm).2 heq
    have habs0 : |inner ℝ (v s) (v t)| = 0 := by
      rcases mul_eq_zero.mp hterm_s with h1 | h2
      · rcases mul_eq_zero.mp h1 with h1a | h1b
        · exact absurd h1a hcs_ne
        · exact h1b
      · exact absurd h2 hne1
    dsimp only
    rw [real_inner_comm]
    exact abs_eq_zero.mp habs0
  have hr_le : r ≤ 3 := by
    have hli := hv_ortho.linearIndependent
    have hcard := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  have hr_eq : r = 3 := le_antisymm hr_le hr
  have hc_one : ∀ t : Fin r, c t = 1 := by
    intro t
    have h1 := hdecomp (v t) (v t)
    rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow] at h1
    rw [Finset.sum_eq_single t] at h1
    · rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow, mul_one, mul_one] at h1
      exact h1.symm
    · intro s _ hst
      simp [hv_ortho.2 hst]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  -- Step 3: Build `Q : R3 ≃L[ℝ] R3` mapping `unitCube` to `S'`.
  let e : Fin 3 ≃ Fin r := finCongr hr_eq.symm
  let w : Fin 3 → R3 := fun i => v (e i)
  have hw_ortho : Orthonormal ℝ w := hv_ortho.comp e e.injective
  have hdecomp_w : ∀ x y : R3, inner ℝ x y = ∑ i : Fin 3, inner ℝ (w i) x * inner ℝ (w i) y := by
    intro x y
    rw [hdecomp x y, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [w, hc_one (e i)]
  let Qlin : R3 ≃ₗ[ℝ] R3 :=
    { toFun := fun x => ∑ i : Fin 3, x i • w i
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp [add_smul]
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [smul_smul]
      invFun := fun y => WithLp.toLp 2 (fun i : Fin 3 => inner ℝ (w i) y)
      left_inv := fun x => by
        ext j
        change inner ℝ (w j) (∑ i : Fin 3, x i • w i) = x j
        rw [inner_sum]
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, hw_ortho.1 j, one_pow, mul_one]
        · intro i _ hij
          rw [inner_smul_right, hw_ortho.2 hij.symm, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      right_inv := fun y => by
        have hinner : ∀ z : R3, inner ℝ (∑ i : Fin 3, inner ℝ (w i) y • w i) z = inner ℝ y z := by
          intro z
          rw [sum_inner, hdecomp_w y z]
          refine Finset.sum_congr rfl fun i _ => by
            rw [inner_smul_left, RCLike.conj_to_real]
        have hzero : inner ℝ ((∑ i : Fin 3, inner ℝ (w i) y • w i) - y)
            ((∑ i : Fin 3, inner ℝ (w i) y • w i) - y) = 0 := by
          rw [inner_sub_left, hinner, sub_self]
        exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero) }
  let Q : R3 ≃L[ℝ] R3 := Qlin.toContinuousLinearEquiv
  have hQ_apply : ∀ x : R3, Q x = ∑ i : Fin 3, x i • w i := fun _ => rfl
  have hQ_supp : ∀ u : R3, supportFn (Q '' unitCube) u = ∑ i : Fin 3, |inner ℝ (w i) u| := by
    intro u
    have hcompQ : IsCompact (Q '' unitCube) := isCompact_unitCube.image Q.continuous
    have hneQ : (Q '' unitCube).Nonempty := ⟨Q 0, ⟨0, fun i => by simp, rfl⟩⟩
    apply le_antisymm
    · rw [supportFn_le_iff hcompQ hneQ]
      rintro _ ⟨x, hx, rfl⟩
      rw [hQ_apply, sum_inner]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [inner_smul_left, RCLike.conj_to_real]
      calc x i * inner ℝ (w i) u
          ≤ |x i * inner ℝ (w i) u| := le_abs_self _
        _ = |x i| * |inner ℝ (w i) u| := abs_mul _ _
        _ ≤ 1 * |inner ℝ (w i) u| := by gcongr; exact hx i
        _ = |inner ℝ (w i) u| := one_mul _
    · let x₀ : R3 := WithLp.toLp 2 (fun i : Fin 3 => if 0 ≤ inner ℝ (w i) u then (1 : ℝ) else -1)
      have hx₀ : x₀ ∈ unitCube := fun i => by
        change |if 0 ≤ inner ℝ (w i) u then (1 : ℝ) else -1| ≤ 1
        split_ifs <;> norm_num
      have hval : inner ℝ (Q x₀) u = ∑ i : Fin 3, |inner ℝ (w i) u| := by
        rw [hQ_apply, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_left, RCLike.conj_to_real]
        change (if 0 ≤ inner ℝ (w i) u then (1 : ℝ) else -1) * inner ℝ (w i) u = |inner ℝ (w i) u|
        split_ifs with hge
        · rw [one_mul, abs_of_nonneg hge]
        · push Not at hge
          rw [neg_one_mul, abs_of_neg hge]
      rw [← hval]
      exact inner_le_supportFn hcompQ ⟨x₀, hx₀, rfl⟩ u
  have hSupp_eq : ∀ u : R3, supportFn S' u = supportFn (Q '' unitCube) u := by
    intro u
    rw [hEq_R3 u, hQ_supp u]
    dsimp only [F]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => by simp [w, hc_one (e i)]
  have hS'_eq : S' = Q '' unitCube := by
    have hcompQ : IsCompact (Q '' unitCube) := isCompact_unitCube.image Q.continuous
    have hconvQ : Convex ℝ (Q '' unitCube) := convex_unitCube.linear_image Q.toLinearMap
    have hneQ : (Q '' unitCube).Nonempty := ⟨Q 0, ⟨0, fun i => by simp, rfl⟩⟩
    exact eq_of_supportFn_eq hS'.1 hS'.2.1 hS'_ne hcompQ hconvQ hneQ hSupp_eq
  refine ⟨Q, 0, ?_⟩
  simpa using hS'_eq

/-- **Theorem 5.3 (Conditional on `integral_abs_inner_σSphere`)**:
If `K ⊂ ℝ³` is a convex body that is not a parallelepiped, then there exist `M : R3 ≃L[ℝ] R3`
and `p₀ ∈ interior K` such that `K̃ := M.symm '' ((fun x => x - p₀) '' K)` and
`S̃ := M.symm '' halvedDiff K = halvedDiff K̃` satisfy `0 ∈ interior K̃`, `B³ ⊆ S̃`,
`Continuous (fun u : S2 => supportFn S̃ u.1)`, and `∫ u : S2, supportFn S̃ u.1 ∂σSphere < 3 / 2`. -/
theorem meanWidth_john_strict_lt_of_integral_abs_inner {K : Set R3}
    (hK : IsConvexBody K)
    (hNotP : ¬ IsParallelepiped K)
    (h_half : ∀ w : R3, ‖w‖ = 1 → ∫ u : S2, |inner ℝ w u.1| ∂σSphere = 1 / 2) :
    ∃ (M : R3 ≃L[ℝ] R3) (p₀ : R3),
      let K' := M.symm '' ((fun x => x - p₀) '' K)
      let S' := M.symm '' halvedDiff K
      IsConvexBody K' ∧
      (0 : R3) ∈ interior K' ∧
      halvedDiff K' = S' ∧
      Metric.closedBall (0 : R3) 1 ⊆ S' ∧
      Continuous (fun u : S2 => supportFn S' u.1) ∧
      ∫ u : S2, supportFn S' u.1 ∂σSphere < 3 / 2 := by
  have hS : IsConvexBody (halvedDiff K) := halvedDiff_isConvexBody hK
  have hS_symm : ∀ x : R3, x ∈ halvedDiff K ↔ -x ∈ halvedDiff K := halvedDiff_symm K
  have hS_zero : (0 : R3) ∈ interior (halvedDiff K) := zero_mem_interior_halvedDiff hK
  obtain ⟨M, hB, hS', hS'_symm, hS'_zero, r, v, c, hr, hv_spec, hv_noncol, hc_pos, hc_sum,
      hdecomp, hsupport⟩ := john_decomposition_symm hS hS_symm hS_zero
  rcases hK.2.2 with ⟨p₀, hp₀⟩
  let K0 : Set R3 := (fun x => x - p₀) '' K
  let K' : Set R3 := M.symm '' K0
  have hK0 : IsConvexBody K0 := by
    have h := isConvexBody_image_affine hK (ContinuousLinearEquiv.refl ℝ R3) (-p₀)
    simpa [K0, sub_eq_add_neg] using h
  have hK' : IsConvexBody K' := isConvexBody_image_linearEquiv hK0 M.symm
  have h0_K0 : (0 : R3) ∈ interior K0 := by
    let e : R3 ≃ₜ R3 := Homeomorph.addRight (-p₀)
    have hEq : K0 = e '' K := by
      ext x; simp [K0, e, sub_eq_add_neg]
    rw [hEq, ← e.image_interior]
    exact ⟨p₀, hp₀, by simp [e]⟩
  have h0_K' : (0 : R3) ∈ interior K' := by
    change (0 : R3) ∈ interior (M.symm.toHomeomorph '' K0)
    rw [← M.symm.toHomeomorph.image_interior]
    exact ⟨0, h0_K0, map_zero M.symm⟩
  have hhd_K' : halvedDiff K' = M.symm '' halvedDiff K := by
    dsimp only [K', K0]
    rw [halvedDiff_image_linearEquiv, halvedDiff_translate]
  obtain ⟨hcont, hle, hrig⟩ :=
    meanWidth_john_le_and_rigidity hS' hB hr (fun s => (hv_spec s).1) hv_noncol
      hc_pos hc_sum hdecomp hsupport h_half
  have hne : ∫ u : S2, supportFn (M.symm '' halvedDiff K) u.1 ∂σSphere ≠ 3 / 2 := by
    intro heq
    have hP_S' : IsParallelepiped (M.symm '' halvedDiff K) := hrig heq
    have hP_S : IsParallelepiped (halvedDiff K) :=
      (isParallelepiped_image_linearEquiv_iff (halvedDiff K) M.symm).mp hP_S'
    exact hNotP ((halvedDiff_isParallelepiped_iff hK).mp hP_S)
  exact ⟨M, p₀, hK', h0_K', hhd_K', hB, hcont, lt_of_le_of_ne hle hne⟩

/-- **Theorem 5.3 (Mean width in John's position, strict inequality for non-parallelepipeds)**:
If `K ⊂ ℝ³` is a convex body that is not a parallelepiped, then there exist `M : R3 ≃L[ℝ] R3`
and `p₀ : R3` such that `K̃ := M.symm '' ((fun x => x - p₀) '' K)` and
`S̃ := M.symm '' halvedDiff K = halvedDiff K̃` satisfy `IsConvexBody K̃`, `0 ∈ interior K̃`,
`B³ ⊆ S̃`, `Continuous (fun u : S2 => supportFn S̃ u.1)`, and
`∫ u : S2, supportFn S̃ u.1 ∂σSphere < 3 / 2`. -/
theorem meanWidth_john_strict_lt {K : Set R3}
    (hK : IsConvexBody K)
    (hNotP : ¬ IsParallelepiped K) :
    ∃ (M : R3 ≃L[ℝ] R3) (p₀ : R3),
      let K' := M.symm '' ((fun x => x - p₀) '' K)
      let S' := M.symm '' halvedDiff K
      IsConvexBody K' ∧
      (0 : R3) ∈ interior K' ∧
      halvedDiff K' = S' ∧
      Metric.closedBall (0 : R3) 1 ⊆ S' ∧
      Continuous (fun u : S2 => supportFn S' u.1) ∧
      ∫ u : S2, supportFn S' u.1 ∂σSphere < 3 / 2 :=
  meanWidth_john_strict_lt_of_integral_abs_inner hK hNotP
    (fun _ hw => integral_abs_inner_σSphere hw)

/-- Convenience identity rewriting the John normalization `M.symm '' ((fun x => x - p₀) '' K)`
as a single invertible affine map `(fun x => M.symm x + (-M.symm p₀)) '' K`. -/
theorem john_normalize_eq_affine (K : Set R3) (M : R3 ≃L[ℝ] R3) (p₀ : R3) :
    M.symm '' ((fun x => x - p₀) '' K) = (fun x => M.symm x + (-M.symm p₀)) '' K := by
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by rw [map_sub, sub_eq_add_neg]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x - p₀, ⟨x, hx, rfl⟩, by rw [map_sub, sub_eq_add_neg]⟩

end

end Hadwiger3D
end


theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H1_R2.H1 := by
  intro K hc hv hi hsymm hNotP
  have hK : Hadwiger3D.IsConvexBody K := ⟨hc, hv, hi⟩
  have h0 : (0 : Hadwiger3D.R3) ∈ interior K := by
    obtain ⟨p, hp⟩ := hi
    have hneg : -p ∈ interior K := by
      have heq : (Homeomorph.neg Hadwiger3D.R3) '' K = K := by
        ext y; simp only [Set.mem_image]
        exact ⟨fun ⟨x, hx, hxy⟩ => by change -x = y at hxy; exact hxy ▸ (hsymm x).mp hx,
          fun hy => ⟨-y, (hsymm y).mp hy, neg_neg y⟩⟩
      have h1 := (Homeomorph.neg Hadwiger3D.R3).image_interior K
      rw [heq] at h1; rw [← h1]; exact ⟨p, hp, rfl⟩
    have h0eq : (0 : Hadwiger3D.R3) = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (-p) := by
      rw [smul_neg, add_neg_cancel]
    rw [h0eq]
    exact hv.interior hp hneg (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨M, hB, hK', _, _, r, v, c, hr, hv_spec, hv_noncol, hc_pos, hc_sum,
      hdecomp, hsupport⟩ := Hadwiger3D.john_decomposition_symm hK hsymm h0
  obtain ⟨_, hle, hrig⟩ := Hadwiger3D.meanWidth_john_le_and_rigidity hK' hB hr
    (fun s => (hv_spec s).1) hv_noncol hc_pos hc_sum hdecomp hsupport
    (fun _ hw => Hadwiger3D.integral_abs_inner_σSphere hw)
  refine ⟨M, hB, lt_of_le_of_ne hle ?_⟩
  intro heq
  exact hNotP ((Hadwiger3D.John.isParallelepiped_image_linearEquiv_iff K M.symm).mp (hrig heq))
