import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1_H1_R2

-- Proof of wp-hadwiger-conjecture.R1.H2.R1.H1.R2.H3
-- Credit: @barangaroo
-- Proof: https://doi.org/10.5281/zenodo.24734429; builds on the Lean formalization of arXiv:2611.32334
-- Polytope Cauchy formula and existence of a segment-free direction with shadow variation < 12.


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
open Set Metric Filter
open scoped Topology

namespace Hadwiger3D

noncomputable section

/-! ### Basic properties of convex bodies (Lemma 2.11) -/

lemma IsConvexBody.isCompact {C : Set R3} (hC : IsConvexBody C) : IsCompact C := hC.1

lemma IsConvexBody.convex {C : Set R3} (hC : IsConvexBody C) : Convex ℝ C := hC.2.1

lemma IsConvexBody.interior_nonempty {C : Set R3} (hC : IsConvexBody C) :
    (interior C).Nonempty := hC.2.2

lemma IsConvexBody.isClosed {C : Set R3} (hC : IsConvexBody C) : IsClosed C :=
  hC.1.isClosed

lemma IsConvexBody.isBounded {C : Set R3} (hC : IsConvexBody C) : Bornology.IsBounded C :=
  hC.1.isBounded

lemma IsConvexBody.nonempty {C : Set R3} (hC : IsConvexBody C) : C.Nonempty :=
  hC.2.2.mono interior_subset

lemma IsConvexBody.convex_interior {C : Set R3} (hC : IsConvexBody C) :
    Convex ℝ (interior C) :=
  hC.2.1.interior

/-- Lemma 2.11(i): If `C` is convex with `p ∈ int(C)` and `x ∈ closure C`, then for every
`t ∈ (0, 1]`, `(1 - t) • x + t • p ∈ int(C)`. -/
theorem convex_interior_segment {C : Set R3} (hC : Convex ℝ C) {p x : R3}
    (hp : p ∈ interior C) (hx : x ∈ closure C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior C :=
  hC.combo_closure_interior_mem_interior hx hp (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- Corollary of Lemma 2.11(i) when `x ∈ C`. -/
theorem convex_interior_segment_of_mem {C : Set R3} (hC : Convex ℝ C) {p x : R3}
    (hp : p ∈ interior C) (hx : x ∈ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior C :=
  convex_interior_segment hC hp (subset_closure hx) ht0 ht1

/-- Lemma 2.11(ii) (closure of interior): For a convex body `C`, `closure (interior C) = C`. -/
theorem convexBody_closure_interior {C : Set R3} (hC : IsConvexBody C) :
    closure (interior C) = C := by
  rw [hC.convex.closure_interior_eq_closure_of_nonempty_interior hC.interior_nonempty,
    hC.isClosed.closure_eq]

/-- Lemma 2.11(ii) (frontier): For a convex body `C`, `frontier C = C \ interior C`. -/
theorem convexBody_frontier_eq {C : Set R3} (hC : IsConvexBody C) :
    frontier C = C \ interior C := by
  rw [frontier, hC.isClosed.closure_eq]

/-- Lemma 2.11(ii) (compactness & nonemptiness of frontier): For a convex body `C`,
`frontier C` is compact and nonempty. -/
theorem convexBody_frontier_compact_nonempty {C : Set R3} (hC : IsConvexBody C) :
    IsCompact (frontier C) ∧ (frontier C).Nonempty := by
  refine ⟨hC.isCompact.of_isClosed_subset isClosed_frontier (by rw [convexBody_frontier_eq hC]; exact sdiff_subset), ?_⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hopen : IsOpen C := by
    have hsub : C ⊆ interior C := by
      intro x hx
      by_contra hnot
      have : x ∈ frontier C := by
        rw [convexBody_frontier_eq hC]
        exact ⟨hx, hnot⟩
      rw [hne] at this
      exact this
    exact interior_eq_iff_isOpen.mp (subset_antisymm interior_subset hsub)
  have hclopen : IsClopen C := ⟨hC.isClosed, hopen⟩
  rcases isClopen_iff.mp hclopen with hCempty | hCuniv
  · exact hC.nonempty.ne_empty hCempty
  · obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : R3)
    let e0 : R3 := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let y : R3 := (|R| + 1) • e0
    have hy : y ∈ C := by rw [hCuniv]; trivial
    have hle : ‖y‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    have hy_norm : ‖y‖ = |R| + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he0, mul_one]
    linarith [le_abs_self R]

/-- Invertible affine image of a convex body is a convex body. -/
theorem IsConvexBody.affine_image {K : Set R3} (hK : IsConvexBody K)
    (A : R3 ≃L[ℝ] R3) (b : R3) :
    IsConvexBody ((fun x => A x + b) '' K) := by
  let f : R3 ≃ₜ R3 := A.toHomeomorph.trans (Homeomorph.addRight b)
  have hf_eq : (fun x => A x + b) = f := rfl
  refine ⟨hK.isCompact.image f.continuous, ?_, ?_⟩
  · have hlin : Convex ℝ (A '' K) := hK.convex.linear_image A.toLinearMap
    simpa [Set.image_image, Function.comp, add_comm] using hlin.translate b
  · rw [hf_eq, ← f.image_interior]
    exact hK.interior_nonempty.image f

/-- Translation of a convex body is a convex body. -/
theorem IsConvexBody.translate {K : Set R3} (hK : IsConvexBody K) (b : R3) :
    IsConvexBody ((fun x => x + b) '' K) := by
  simpa using hK.affine_image (ContinuousLinearEquiv.refl ℝ R3) b

/-! ### Separation and supporting hyperplanes (Lemma 2.12) -/

/-- Lemma 2.12(i): Closest-point separation in a finite-dimensional real inner-product space. -/
theorem exists_closest_point_sep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {Q : Set V} (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {y₀ : V} (hy₀ : y₀ ∉ Q) :
    ∃ q₀ ∈ Q, (∀ q ∈ Q, ‖y₀ - q₀‖ ≤ ‖y₀ - q‖) ∧
      y₀ - q₀ ≠ 0 ∧ ∀ q ∈ Q, inner ℝ (y₀ - q₀) q ≤ inner ℝ (y₀ - q₀) y₀ - ‖y₀ - q₀‖ ^ 2 := by
  obtain ⟨q₁, hq₁⟩ := hQ_ne
  let R : ℝ := ‖y₀ - q₁‖
  let Q₀ : Set V := Q ∩ Metric.closedBall y₀ R
  have hQ₀_compact : IsCompact Q₀ := (isCompact_closedBall y₀ R).inter_left hQ_closed
  have hQ₀_ne : Q₀.Nonempty := ⟨q₁, hq₁, by simp [Metric.mem_closedBall, dist_eq_norm, R, norm_sub_rev]⟩
  have hcont : ContinuousOn (fun q : V => ‖y₀ - q‖) Q₀ :=
    (continuous_const.sub continuous_id).norm.continuousOn
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hQ₀_compact.exists_isMinOn hQ₀_ne hcont
  have hq₀ : q₀ ∈ Q := hq₀_mem.1
  have hmin : ∀ q ∈ Q, ‖y₀ - q₀‖ ≤ ‖y₀ - q‖ := by
    intro q hq
    by_cases hqR : ‖y₀ - q‖ ≤ R
    · exact hq₀_min ⟨hq, by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hqR⟩
    · push Not at hqR
      have hq₀R : ‖y₀ - q₀‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hq₀_mem.2
      exact hq₀R.trans hqR.le
  set w : V := y₀ - q₀
  have hw_ne : w ≠ 0 := by
    intro h0
    have : y₀ = q₀ := sub_eq_zero.mp h0
    exact hy₀ (this ▸ hq₀)
  refine ⟨q₀, hq₀, hmin, hw_ne, ?_⟩
  intro q hq
  have hinner_le : inner ℝ w (q - q₀) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hdiff_sq : ∀ t : ℝ, 0 < t → t < 1 →
        2 * inner ℝ w (q - q₀) ≤ t * ‖q - q₀‖ ^ 2 := by
      intro t ht0 ht1
      have hqt : (1 - t) • q₀ + t • q ∈ Q :=
        hQ_conv hq₀ hq (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      have hle : ‖w‖ ≤ ‖y₀ - ((1 - t) • q₀ + t • q)‖ := hmin _ hqt
      have hvec : y₀ - ((1 - t) • q₀ + t • q) = w - t • (q - q₀) := by
        simp only [w, sub_smul, one_smul, smul_sub]
        abel
      rw [hvec] at hle
      have hsq : ‖w‖ ^ 2 ≤ ‖w - t • (q - q₀)‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg w, norm_nonneg (w - t • (q - q₀))]) hle
      rw [norm_sub_sq_real w (t • (q - q₀)), inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0, mul_pow] at hsq
      have h1 : 2 * t * inner ℝ w (q - q₀) ≤ t ^ 2 * ‖q - q₀‖ ^ 2 := by linarith
      have h2 : t * (2 * inner ℝ w (q - q₀)) ≤ t * (t * ‖q - q₀‖ ^ 2) := by
        calc t * (2 * inner ℝ w (q - q₀)) = 2 * t * inner ℝ w (q - q₀) := by ring
        _ ≤ t ^ 2 * ‖q - q₀‖ ^ 2 := h1
        _ = t * (t * ‖q - q₀‖ ^ 2) := by ring
      exact le_of_mul_le_mul_left h2 ht0
    set M : ℝ := ‖q - q₀‖ ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    let t : ℝ := min (1 / 2) (inner ℝ w (q - q₀) / M)
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hpos hM_pos)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have htM : t ≤ inner ℝ w (q - q₀) / M := min_le_right _ _
    have hbound := hdiff_sq t ht0 ht1
    have hmul : t * ‖q - q₀‖ ^ 2 ≤ inner ℝ w (q - q₀) := by
      calc t * ‖q - q₀‖ ^ 2 ≤ (inner ℝ w (q - q₀) / M) * M := by
            apply mul_le_mul htM (by simp [M]) (sq_nonneg _) (div_nonneg hpos.le hM_pos.le)
      _ = inner ℝ w (q - q₀) := div_mul_cancel₀ _ hM_pos.ne'
    linarith
  have hsub : inner ℝ w q - inner ℝ w q₀ = inner ℝ w (q - q₀) := by
    rw [inner_sub_right]
  have hwy : inner ℝ w y₀ - inner ℝ w q₀ = ‖w‖ ^ 2 := by
    rw [← inner_sub_right, ← real_inner_self_eq_norm_sq]
  linarith

/-- Lemma 2.12(i) (strict separating vector form). -/
theorem exists_strict_separating_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {Q : Set V} (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {y₀ : V} (hy₀ : y₀ ∉ Q) :
    ∃ w : V, w ≠ 0 ∧ ∀ q ∈ Q, inner ℝ w q ≤ inner ℝ w y₀ - ‖w‖ ^ 2 := by
  obtain ⟨q₀, _, _, hw_ne, hsep⟩ := exists_closest_point_sep hQ_ne hQ_closed hQ_conv hy₀
  exact ⟨y₀ - q₀, hw_ne, hsep⟩

/-- Lemma 2.12(ii): Existence of a unit outward supporting normal at any boundary point of a
convex body. -/
theorem exists_supporting_normal {C : Set R3} (hC : IsConvexBody C) {x₀ : R3}
    (hx₀ : x₀ ∈ frontier C) :
    ∃ n : R3, ‖n‖ = 1 ∧ ∀ x ∈ C, inner ℝ n x ≤ inner ℝ n x₀ := by
  have hx₀_not_int : x₀ ∉ interior C := hx₀.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.convex_interior isOpen_interior hx₀_not_int
  let v : R3 := (InnerProductSpace.toDual ℝ R3).symm f
  have hv_apply : ∀ z : R3, inner ℝ v z = f z := fun z => by
    simp [v]
  obtain ⟨p, hp⟩ := hC.interior_nonempty
  have hv_ne : v ≠ 0 := by
    intro h0
    have hlt := hf p hp
    rw [← hv_apply, ← hv_apply, h0, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  · have h_on_int : ∀ x ∈ interior C, inner ℝ (‖v‖⁻¹ • v) x ≤ inner ℝ (‖v‖⁻¹ • v) x₀ := by
      intro x hx
      rw [inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hnorm_pos.le)
      rw [hv_apply, hv_apply]
      exact (hf x hx).le
    intro x hx
    rw [← convexBody_closure_interior hC] at hx
    have hcont : Continuous (fun z : R3 => inner ℝ (‖v‖⁻¹ • v) z) :=
      continuous_const.inner continuous_id
    exact le_on_closure h_on_int hcont.continuousOn continuousOn_const hx

end

end Hadwiger3D
end

section
open Set Metric Filter
open scoped Topology NNReal

namespace Hadwiger3D

noncomputable section

/-! ### Minkowski gauge of convex bodies (Lemma 2.13(i)-(ii)) -/

/-- A convex body containing `0` in its interior contains a small closed ball around `0`
and is contained in a large closed ball around `0`. -/
theorem convexBody_exists_balls {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ Metric.closedBall (0 : R3) r ⊆ C ∧
      C ⊆ Metric.closedBall (0 : R3) R := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨R₀, hR₀⟩ := hC.isBounded.subset_closedBall (0 : R3)
  let r : ℝ := r₀ / 2
  let R : ℝ := max r R₀
  have hr : 0 < r := half_pos hr₀
  refine ⟨r, R, hr, le_max_left r R₀, ?_, ?_⟩
  · exact (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball
  · exact hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right r R₀))

/-- A convex body with `0 ∈ interior C` is absorbent. -/
lemma convexBody_absorbent {C : Set R3} (h0 : (0 : R3) ∈ interior C) : Absorbent ℝ C :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)

/-- Lemma 2.13(i) (norm equivalence bounds): if `ball 0 r ⊆ C ⊆ closedBall 0 R`, then
`‖x‖ / R ≤ gauge C x ≤ ‖x‖ / r`. -/
theorem gauge_bounds_of_balls {C : Set R3} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hball : Metric.ball (0 : R3) r ⊆ C) (hclosed : C ⊆ Metric.closedBall (0 : R3) R) (x : R3) :
    ‖x‖ / R ≤ gauge C x ∧ gauge C x ≤ ‖x‖ / r := by
  refine ⟨?_, ?_⟩
  · exact le_gauge_of_subset_closedBall ((absorbent_ball_zero hr).mono hball) hR.le hclosed
  · rw [le_div_iff₀ hr, mul_comm]
    exact mul_gauge_le_norm hball

/-- Lemma 2.13(i) (subadditivity): `gauge C (x + y) ≤ gauge C x + gauge C y`. -/
theorem convexBody_gauge_add_le {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    (x y : R3) :
    gauge C (x + y) ≤ gauge C x + gauge C y :=
  gauge_add_le hC.convex (convexBody_absorbent h0) x y

/-- Lemma 2.13(i) (positive homogeneity): `gauge C (α • x) = α * gauge C x` for `α ≥ 0`. -/
theorem convexBody_gauge_smul_of_nonneg (C : Set R3) {α : ℝ} (hα : 0 ≤ α) (x : R3) :
    gauge C (α • x) = α * gauge C x := by
  simpa [smul_eq_mul] using gauge_smul_of_nonneg (s := C) hα x

/-- Lemma 2.13(i) (Lipschitz continuity): if `ball 0 r ⊆ C`, then `gauge C` is `(1 / r)`-Lipschitz. -/
theorem convexBody_gauge_lipschitz {C : Set R3} (hC : IsConvexBody C) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : R3) r ⊆ C) (x y : R3) :
    |gauge C x - gauge C y| ≤ (1 / r) * ‖x - y‖ := by
  let r' : ℝ≥0 := ⟨r, hr.le⟩
  have hr' : (0 : ℝ≥0) < r' := hr
  have hlip : LipschitzWith r'⁻¹ (gauge C) := hC.convex.lipschitzWith_gauge hr' hball
  have hdist := hlip.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_inv] at hdist
  change |gauge C x - gauge C y| ≤ r⁻¹ * ‖x - y‖ at hdist
  simpa [one_div] using hdist

/-- Continuity of `gauge C` for a convex body with `0 ∈ interior C`. -/
theorem convexBody_gauge_continuous {C : Set R3} (hC : IsConvexBody C)
    (h0 : (0 : R3) ∈ interior C) : Continuous (gauge C) :=
  continuous_gauge hC.convex (mem_interior_iff_mem_nhds.mp h0)

/-- Lemma 2.13(ii) (body characterization): `x ∈ C ↔ gauge C x ≤ 1`. -/
theorem mem_iff_gauge_le_one {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    (x : R3) :
    x ∈ C ↔ gauge C x ≤ 1 := by
  have h := gauge_le_one_iff_mem_closure hC.convex (mem_interior_iff_mem_nhds.mp h0) (x := x)
  rw [hC.isClosed.closure_eq] at h
  exact h.symm

/-- Lemma 2.13(ii) (interior characterization): `x ∈ interior C ↔ gauge C x < 1`. -/
theorem mem_interior_iff_gauge_lt_one {C : Set R3} (hC : IsConvexBody C)
    (h0 : (0 : R3) ∈ interior C) (x : R3) :
    x ∈ interior C ↔ gauge C x < 1 :=
  (gauge_lt_one_iff_mem_interior hC.convex (mem_interior_iff_mem_nhds.mp h0)).symm

/-- Lemma 2.13(ii) (frontier characterization): `x ∈ frontier C ↔ gauge C x = 1`. -/
theorem mem_frontier_iff_gauge_eq_one {C : Set R3} (hC : IsConvexBody C)
    (h0 : (0 : R3) ∈ interior C) (x : R3) :
    x ∈ frontier C ↔ gauge C x = 1 :=
  (gauge_eq_one_iff_mem_frontier hC.convex (mem_interior_iff_mem_nhds.mp h0)).symm

/-- For a convex body with `0 ∈ interior C`, `gauge C x > 0` whenever `x ≠ 0`. -/
theorem gauge_pos_of_ne_zero {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {x : R3} (hx : x ≠ 0) :
    0 < gauge C x := by
  obtain ⟨r, R, hr, hrR, hball, hclosed⟩ := convexBody_exists_balls hC h0
  have hR : 0 < R := hr.trans_le hrR
  have hlb := (gauge_bounds_of_balls hr hR (Metric.ball_subset_closedBall.trans hball) hclosed x).1
  exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hx) hR) hlb

/-- For a convex body with `0 ∈ interior C`, `gauge C x = 0 ↔ x = 0`. -/
theorem gauge_eq_zero_iff {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    (x : R3) :
    gauge C x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact (gauge_pos_of_ne_zero hC h0 hx).ne' h
  · rintro rfl
    exact gauge_zero

/-- Symmetry of the gauge for centrally symmetric sets. -/
theorem gauge_neg_of_symm {C : Set R3} (hsymm : ∀ x, x ∈ C ↔ -x ∈ C) (x : R3) :
    gauge C (-x) = gauge C x :=
  gauge_neg (fun y hy => (hsymm y).mp hy) x

/-- Difference symmetry of the gauge for centrally symmetric sets. -/
theorem gauge_sub_symm {C : Set R3} (hsymm : ∀ x, x ∈ C ↔ -x ∈ C) (x y : R3) :
    gauge C (x - y) = gauge C (y - x) := by
  rw [← neg_sub y x, gauge_neg_of_symm hsymm]

/-! ### Halved difference body (Lemma 2.13(iii)) -/

/-- `halvedDiff K` as the image of `K × K` under `(x, y) ↦ ½ (x - y)`. -/
lemma halvedDiff_eq_image (K : Set R3) :
    halvedDiff K = (fun p : R3 × R3 => (1 / 2 : ℝ) • (p.1 - p.2)) '' (K ×ˢ K) := by
  ext z
  simp only [halvedDiff, mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩

/-- `halvedDiff K` is centrally symmetric. -/
theorem halvedDiff_symm (K : Set R3) (z : R3) :
    z ∈ halvedDiff K ↔ -z ∈ halvedDiff K := by
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨y, hy, x, hx, ?_⟩
    rw [← smul_neg, neg_sub]
  · rintro ⟨x, hx, y, hy, h⟩
    refine ⟨y, hy, x, hx, ?_⟩
    have h' : z = -((1 / 2 : ℝ) • (x - y)) := by
      have := congrArg Neg.neg h
      simpa using this
    rw [h', ← smul_neg, neg_sub]

/-- `0 ∈ interior (halvedDiff K)` for any convex body `K`. -/
theorem zero_mem_interior_halvedDiff {K : Set R3} (hK : IsConvexBody K) :
    (0 : R3) ∈ interior (halvedDiff K) := by
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀)
  have hsub : Metric.ball (0 : R3) r ⊆ halvedDiff K := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hplus : p₀ + z ∈ K := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    have hminus : p₀ - z ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hz)
    refine ⟨p₀ + z, hplus, p₀ - z, hminus, ?_⟩
    have hdiff : (p₀ + z) - (p₀ - z) = (2 : ℝ) • z := by
      rw [two_smul]
      abel
    rw [hdiff, smul_smul]
    norm_num
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hsub)

/-- Lemma 2.13(iii): `halvedDiff K` is a convex body for any convex body `K`. -/
theorem halvedDiff_isConvexBody {K : Set R3} (hK : IsConvexBody K) :
    IsConvexBody (halvedDiff K) := by
  let L : R3 × R3 →ₗ[ℝ] R3 :=
    { toFun := fun p => (1 / 2 : ℝ) • (p.1 - p.2)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, add_sub_add_comm, smul_add]
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, ← smul_sub, smul_comm c, RingHom.id_apply] }
  have himg : halvedDiff K = L '' (K ×ˢ K) := halvedDiff_eq_image K
  have hcont : Continuous (fun p : R3 × R3 => (1 / 2 : ℝ) • (p.1 - p.2)) :=
    ((continuous_const : Continuous fun _ : R3 × R3 => (1 / 2 : ℝ))).smul
      (continuous_fst.sub continuous_snd)
  refine ⟨?_, ?_, ⟨0, zero_mem_interior_halvedDiff hK⟩⟩
  · rw [halvedDiff_eq_image]
    exact (hK.isCompact.prod hK.isCompact).image hcont
  · rw [himg]
    exact (hK.convex.prod hK.convex).linear_image L

/-- Symmetry of the gauge of `halvedDiff K`. -/
theorem gauge_halvedDiff_neg (K : Set R3) (x : R3) :
    gauge (halvedDiff K) (-x) = gauge (halvedDiff K) x :=
  gauge_neg_of_symm (halvedDiff_symm K) x

/-- Difference symmetry of the gauge of `halvedDiff K`. -/
theorem gauge_halvedDiff_sub_symm (K : Set R3) (x y : R3) :
    gauge (halvedDiff K) (x - y) = gauge (halvedDiff K) (y - x) :=
  gauge_sub_symm (halvedDiff_symm K) x y

/-- Positivity of `gauge (halvedDiff K)` on nonzero vectors. -/
theorem gauge_halvedDiff_pos {K : Set R3} (hK : IsConvexBody K) {x : R3} (hx : x ≠ 0) :
    0 < gauge (halvedDiff K) x :=
  gauge_pos_of_ne_zero (halvedDiff_isConvexBody hK) (zero_mem_interior_halvedDiff hK) hx

/-- Definiteness of `gauge (halvedDiff K)`. -/
theorem gauge_halvedDiff_eq_zero_iff {K : Set R3} (hK : IsConvexBody K) (x : R3) :
    gauge (halvedDiff K) x = 0 ↔ x = 0 :=
  gauge_eq_zero_iff (halvedDiff_isConvexBody hK) (zero_mem_interior_halvedDiff hK) x

/-! ### Support function basic properties -/

lemma supportFn_bddAbove {C : Set R3} (hC : IsCompact C) (u : R3) :
    BddAbove ((fun x : R3 => inner ℝ x u) '' C) :=
  (hC.image (continuous_id.inner continuous_const)).bddAbove

/-- For a nonempty compact set `C`, the support function `supportFn C u` is attained on `C`. -/
theorem exists_mem_supportFn_eq {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) (u : R3) :
    ∃ x ∈ C, inner ℝ x u = supportFn C u := by
  have hcont : Continuous (fun x : R3 => inner ℝ x u) := continuous_id.inner continuous_const
  obtain ⟨x, hxC, hxmax⟩ := hC.exists_isMaxOn hCne hcont.continuousOn
  refine ⟨x, hxC, le_antisymm ?_ ?_⟩
  · exact le_csSup (supportFn_bddAbove hC u) (mem_image_of_mem _ hxC)
  · refine csSup_le (hCne.image _) ?_
    rintro _ ⟨y, hyC, rfl⟩
    exact hxmax hyC

/-- Every point `x ∈ C` satisfies `⟨x, u⟩ ≤ supportFn C u`. -/
theorem inner_le_supportFn {C : Set R3} (hC : IsCompact C) {x : R3} (hx : x ∈ C) (u : R3) :
    inner ℝ x u ≤ supportFn C u :=
  le_csSup (supportFn_bddAbove hC u) (mem_image_of_mem _ hx)

/-- Characterization of upper bounds on `supportFn C u`. -/
theorem supportFn_le_iff {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) (u : R3) (c : ℝ) :
    supportFn C u ≤ c ↔ ∀ x ∈ C, inner ℝ x u ≤ c := by
  constructor
  · intro h x hx
    exact (inner_le_supportFn hC hx u).trans h
  · intro h
    refine csSup_le (hCne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

/-- Monotonicity of the support function with respect to set inclusion. -/
theorem supportFn_mono {C₁ C₂ : Set R3} (hC₁ne : C₁.Nonempty) (hC₂ : IsCompact C₂)
    (hsub : C₁ ⊆ C₂) (u : R3) :
    supportFn C₁ u ≤ supportFn C₂ u := by
  refine csSup_le (hC₁ne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact inner_le_supportFn hC₂ (hsub hx) u

/-- Lipschitz continuity of the support function of a nonempty compact set. -/
theorem supportFn_continuous {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) :
    Continuous (supportFn C) := by
  obtain ⟨R₀, hR₀⟩ := hC.isBounded.subset_closedBall (0 : R3)
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hbound : ∀ x ∈ C, ‖x‖ ≤ R := by
    intro x hx
    have hle : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx
    exact hle.trans (le_max_left R₀ 0)
  let R_nn : ℝ≥0 := ⟨R, hR_nonneg⟩
  have hlip : LipschitzWith R_nn (supportFn C) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.dist_eq, dist_eq_norm]
    change |supportFn C u - supportFn C v| ≤ R * ‖u - v‖
    have hstep : ∀ a b : R3, supportFn C a - supportFn C b ≤ R * ‖a - b‖ := by
      intro a b
      obtain ⟨x, hxC, hxa⟩ := exists_mem_supportFn_eq hC hCne a
      have hxb : inner ℝ x b ≤ supportFn C b := inner_le_supportFn hC hxC b
      have hdiff : inner ℝ x a - inner ℝ x b = inner ℝ x (a - b) := by rw [inner_sub_right]
      have hcs : inner ℝ x (a - b) ≤ ‖x‖ * ‖a - b‖ := real_inner_le_norm x (a - b)
      calc supportFn C a - supportFn C b
          ≤ inner ℝ x a - inner ℝ x b := by linarith
        _ = inner ℝ x (a - b) := hdiff
        _ ≤ ‖x‖ * ‖a - b‖ := hcs
        _ ≤ R * ‖a - b‖ := mul_le_mul_of_nonneg_right (hbound x hxC) (norm_nonneg _)
    rw [abs_le]
    refine ⟨?_, hstep u v⟩
    have := hstep v u
    rw [norm_sub_rev] at this
    linarith
  exact hlip.continuous

/-- Support function of the halved difference body `½(K - K)`. -/
theorem supportFn_halvedDiff {K : Set R3} (hK : IsCompact K) (hKne : K.Nonempty) (u : R3) :
    supportFn (halvedDiff K) u = (supportFn K u + supportFn K (-u)) / 2 := by
  have hS_compact : IsCompact (halvedDiff K) := by
    rw [halvedDiff_eq_image]
    exact (hK.prod hK).image
      (((continuous_const : Continuous fun _ : R3 × R3 => (1 / 2 : ℝ))).smul
        (continuous_fst.sub continuous_snd))
  have hSne : (halvedDiff K).Nonempty := by
    obtain ⟨x, hx⟩ := hKne
    exact ⟨0, x, hx, x, hx, by simp⟩
  apply le_antisymm
  · rw [supportFn_le_iff hS_compact hSne]
    rintro z ⟨x, hx, y, hy, rfl⟩
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    rw [inner_sub_left]
    have hx' : inner ℝ x u ≤ supportFn K u := inner_le_supportFn hK hx u
    have hy' : -inner ℝ y u ≤ supportFn K (-u) := by
      rw [← inner_neg_right]
      exact inner_le_supportFn hK hy (-u)
    linarith
  · obtain ⟨x, hx, hxu⟩ := exists_mem_supportFn_eq hK hKne u
    obtain ⟨y, hy, hyu⟩ := exists_mem_supportFn_eq hK hKne (-u)
    have hz : (1 / 2 : ℝ) • (x - y) ∈ halvedDiff K := ⟨x, hx, y, hy, rfl⟩
    have hle := inner_le_supportFn hS_compact hz u
    rw [inner_smul_left] at hle
    simp only [RCLike.conj_to_real] at hle
    rw [inner_sub_left] at hle
    have hyu' : inner ℝ y u = -supportFn K (-u) := by
      rw [← hyu, inner_neg_right, neg_neg]
    linarith

/-- Positive homogeneity of the support function. -/
theorem supportFn_smul_nonneg {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty)
    {α : ℝ} (hα : 0 ≤ α) (u : R3) :
    supportFn C (α • u) = α * supportFn C u := by
  apply le_antisymm
  · rw [supportFn_le_iff hC hCne]
    intro x hx
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFn hC hx u) hα
  · obtain ⟨x, hx, hxu⟩ := exists_mem_supportFn_eq hC hCne u
    have hle := inner_le_supportFn hC hx (α • u)
    rw [inner_smul_right, hxu] at hle
    exact hle

/-- Subadditivity of the support function. -/
theorem supportFn_add_le {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) (u v : R3) :
    supportFn C (u + v) ≤ supportFn C u + supportFn C v := by
  rw [supportFn_le_iff hC hCne]
  intro x hx
  rw [inner_add_right]
  exact add_le_add (inner_le_supportFn hC hx u) (inner_le_supportFn hC hx v)

/-- If `supportFn C₁ ≤ supportFn C₂` everywhere and `C₂` is compact and convex, then `C₁ ⊆ C₂`. -/
theorem subset_of_supportFn_le {C₁ C₂ : Set R3} (hC₁ : IsCompact C₁)
    (hC₂ : IsCompact C₂) (hC₂ne : C₂.Nonempty) (hC₂conv : Convex ℝ C₂)
    (hle : ∀ u : R3, supportFn C₁ u ≤ supportFn C₂ u) :
    C₁ ⊆ C₂ := by
  intro y₀ hy₀
  by_contra hnot
  obtain ⟨w, hw_ne, hsep⟩ :=
    exists_strict_separating_vector hC₂ne hC₂.isClosed hC₂conv hnot
  have h2 : supportFn C₂ w ≤ inner ℝ y₀ w - ‖w‖ ^ 2 := by
    rw [supportFn_le_iff hC₂ hC₂ne]
    intro q hq
    rw [real_inner_comm w q, real_inner_comm w y₀]
    exact hsep q hq
  have h1 : inner ℝ y₀ w ≤ supportFn C₁ w := inner_le_supportFn hC₁ hy₀ w
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  linarith [hle w]

/-- Two nonempty compact convex sets with equal support functions are equal. -/
theorem eq_of_supportFn_eq {C₁ C₂ : Set R3}
    (hC₁ : IsCompact C₁) (hC₁ne : C₁.Nonempty) (hC₁conv : Convex ℝ C₁)
    (hC₂ : IsCompact C₂) (hC₂ne : C₂.Nonempty) (hC₂conv : Convex ℝ C₂)
    (heq : ∀ u : R3, supportFn C₁ u = supportFn C₂ u) :
    C₁ = C₂ :=
  subset_antisymm
    (subset_of_supportFn_le hC₁ hC₂ hC₂ne hC₂conv fun u => (heq u).le)
    (subset_of_supportFn_le hC₂ hC₁ hC₁ne hC₁conv fun u => (heq u).ge)

/-- At a boundary point `x₀` with outward unit normal `n`, `supportFn C n = ⟨x₀, n⟩`. -/
theorem supportFn_eq_of_supporting_normal {C : Set R3} (hC : IsCompact C) {x₀ n : R3}
    (hx₀ : x₀ ∈ C) (hsup : ∀ x ∈ C, inner ℝ n x ≤ inner ℝ n x₀) :
    supportFn C n = inner ℝ x₀ n := by
  apply le_antisymm
  · rw [supportFn_le_iff hC ⟨x₀, hx₀⟩]
    intro x hx
    rw [real_inner_comm n x, real_inner_comm n x₀]
    exact hsup x hx
  · exact inner_le_supportFn hC hx₀ n

end

end Hadwiger3D
end

section
open Set Metric Filter
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

/-! ### Curve variation (Lemma 3.3) -/

/-- Each partition sum is bounded above by `curveVar`. -/
theorem curveVar_sum_le (C : Set R3) (γ : ℝ → R3) {a b : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} (ht : Monotone t) (htab : ∀ i, t i ∈ Set.Icc a b) :
    ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤ curveVar C γ a b :=
  le_iSup_of_le n <| le_iSup_of_le t <| le_iSup_of_le ht <| le_iSup_of_le htab le_rfl

/-- Universal property of `curveVar`. -/
theorem curveVar_le_iff (C : Set R3) (γ : ℝ → R3) (a b : ℝ) (M : ℝ≥0∞) :
    curveVar C γ a b ≤ M ↔
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), Monotone t → (∀ i, t i ∈ Set.Icc a b) →
        ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤ M := by
  simp only [curveVar, iSup_le_iff]

/-- Curve variation on a degenerate interval `[a, a]` is zero. -/
theorem curveVar_self (C : Set R3) (γ : ℝ → R3) (a : ℝ) :
    curveVar C γ a a = 0 := by
  apply nonpos_iff_eq_zero.mp
  rw [curveVar_le_iff]
  intro n t _ htaa
  have hzero : ∀ i : Fin n,
      ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) = 0 := by
    intro i
    have h1 : t i.succ = a := le_antisymm (htaa i.succ).2 (htaa i.succ).1
    have h2 : t i.castSucc = a := le_antisymm (htaa i.castSucc).2 (htaa i.castSucc).1
    rw [h1, h2, sub_self, gauge_zero, ENNReal.ofReal_zero]
  simp [hzero]

/-- Curve variation is monotone with respect to subintervals. -/
theorem curveVar_mono_subinterval (C : Set R3) (γ : ℝ → R3) {a a' b' b : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) :
    curveVar C γ a' b' ≤ curveVar C γ a b := by
  rw [curveVar_le_iff]
  intro n t ht htab
  exact curveVar_sum_le C γ ht fun i => ⟨ha.trans (htab i).1, (htab i).2.trans hb⟩

/-- Bundled partition of `[a, b]` for convenient `iSup` manipulation. -/
private structure VarPartition (a b : ℝ) where
  n : ℕ
  t : Fin (n + 1) → ℝ
  mono : Monotone t
  mem : ∀ i, t i ∈ Set.Icc a b

private noncomputable def VarPartition.sum (C : Set R3) (γ : ℝ → R3) {a b : ℝ}
    (p : VarPartition a b) : ℝ≥0∞ :=
  ∑ i : Fin p.n, ENNReal.ofReal (gauge C (γ (p.t i.succ) - γ (p.t i.castSucc)))

private lemma curveVar_eq_iSup_partition (C : Set R3) (γ : ℝ → R3) (a b : ℝ) :
    curveVar C γ a b = ⨆ p : VarPartition a b, p.sum C γ := by
  apply le_antisymm
  · rw [curveVar_le_iff]
    intro n t ht htab
    exact le_iSup (fun p : VarPartition a b => p.sum C γ) ⟨n, t, ht, htab⟩
  · exact iSup_le fun p => curveVar_sum_le C γ p.mono p.mem

/-- Lemma 3.3 (additivity): For `a ≤ b ≤ c`, `curveVar C γ a c = curveVar C γ a b + curveVar C γ b c`. -/
theorem curveVar_add {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    (γ : ℝ → R3) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    curveVar C γ a c = curveVar C γ a b + curveVar C γ b c := by
  apply le_antisymm
  · rw [curveVar_le_iff]
    intro n t ht htac
    let tL : Fin (n + 1) → ℝ := fun i => min (t i) b
    let tR : Fin (n + 1) → ℝ := fun i => max (t i) b
    have htL_mono : Monotone tL := fun i j hij => min_le_min_right b (ht hij)
    have htR_mono : Monotone tR := fun i j hij => max_le_max_right b (ht hij)
    have htL_mem : ∀ i, tL i ∈ Set.Icc a b := fun i => ⟨le_min (htac i).1 hab, min_le_right _ _⟩
    have htR_mem : ∀ i, tR i ∈ Set.Icc b c := fun i => ⟨le_max_right _ _, max_le (htac i).2 hbc⟩
    have hterm : ∀ i : Fin n,
        ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤
          ENNReal.ofReal (gauge C (γ (tL i.succ) - γ (tL i.castSucc))) +
          ENNReal.ofReal (gauge C (γ (tR i.succ) - γ (tR i.castSucc))) := by
      intro i
      rw [← ENNReal.ofReal_add (gauge_nonneg _) (gauge_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      set x : ℝ := t i.castSucc
      set y : ℝ := t i.succ
      have hxy : x ≤ y := ht (Fin.castSucc_le_succ i)
      change gauge C (γ y - γ x) ≤
        gauge C (γ (min y b) - γ (min x b)) + gauge C (γ (max y b) - γ (max x b))
      by_cases hyb : y ≤ b
      · have hxb : x ≤ b := hxy.trans hyb
        rw [min_eq_left hyb, min_eq_left hxb, max_eq_right hyb, max_eq_right hxb,
          sub_self, gauge_zero, add_zero]
      · push Not at hyb
        by_cases hbx : b ≤ x
        · rw [min_eq_right hyb.le, min_eq_right hbx, max_eq_left hyb.le, max_eq_left hbx,
            sub_self, gauge_zero, zero_add]
        · push Not at hbx
          rw [min_eq_right hyb.le, min_eq_left hbx.le, max_eq_left hyb.le, max_eq_right hbx.le]
          have hsplit : γ y - γ x = (γ b - γ x) + (γ y - γ b) := by abel
          rw [hsplit]
          exact convexBody_gauge_add_le hC h0 (γ b - γ x) (γ y - γ b)
    calc ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc)))
        ≤ ∑ i : Fin n, (ENNReal.ofReal (gauge C (γ (tL i.succ) - γ (tL i.castSucc))) +
            ENNReal.ofReal (gauge C (γ (tR i.succ) - γ (tR i.castSucc)))) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin n, ENNReal.ofReal (gauge C (γ (tL i.succ) - γ (tL i.castSucc)))) +
          (∑ i : Fin n, ENNReal.ofReal (gauge C (γ (tR i.succ) - γ (tR i.castSucc)))) :=
          Finset.sum_add_distrib
      _ ≤ curveVar C γ a b + curveVar C γ b c :=
          add_le_add (curveVar_sum_le C γ htL_mono htL_mem) (curveVar_sum_le C γ htR_mono htR_mem)
  · rw [curveVar_eq_iSup_partition C γ a b, curveVar_eq_iSup_partition C γ b c]
    have : Nonempty (VarPartition a b) := ⟨⟨0, fun _ => a, monotone_const, fun _ => ⟨le_rfl, hab⟩⟩⟩
    have : Nonempty (VarPartition b c) := ⟨⟨0, fun _ => b, monotone_const, fun _ => ⟨le_rfl, hbc⟩⟩⟩
    rw [ENNReal.iSup_add]
    refine iSup_le fun p₁ => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun p₂ => ?_
    let N : ℕ := (p₁.n + 1) + p₂.n
    let t : Fin (N + 1) → ℝ := fun i =>
      if h : i.val ≤ p₁.n then p₁.t ⟨i.val, by omega⟩
      else p₂.t ⟨i.val - (p₁.n + 1), by omega⟩
    have ht_mono : Monotone t := by
      intro i j hij
      dsimp only [t]
      split_ifs with hi hj hj
      · exact p₁.mono (show (⟨i.val, _⟩ : Fin (p₁.n + 1)) ≤ ⟨j.val, _⟩ from hij)
      · exact (p₁.mem _).2.trans (p₂.mem _).1
      · omega
      · exact p₂.mono (show (⟨i.val - (p₁.n + 1), _⟩ : Fin (p₂.n + 1)) ≤ ⟨j.val - (p₁.n + 1), _⟩ from
          Nat.sub_le_sub_right hij _)
    have ht_mem : ∀ i, t i ∈ Set.Icc a c := by
      intro i
      dsimp only [t]
      split_ifs with hi
      · exact ⟨(p₁.mem _).1, (p₁.mem _).2.trans hbc⟩
      · exact ⟨hab.trans (p₂.mem _).1, (p₂.mem _).2⟩
    have hsum_le : p₁.sum C γ + p₂.sum C γ ≤
        ∑ i : Fin N, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) := by
      let f : Fin ((p₁.n + 1) + p₂.n) → ℝ≥0∞ := fun i =>
        ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc)))
      change p₁.sum C γ + p₂.sum C γ ≤ ∑ i : Fin ((p₁.n + 1) + p₂.n), f i
      rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]
      have hleft : ∑ i : Fin p₁.n, f (Fin.castAdd p₂.n i.castSucc) = p₁.sum C γ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (Fin.castAdd p₂.n i.castSucc).succ.val ≤ p₁.n := by
          simp only [Fin.val_succ, Fin.val_castAdd, Fin.val_castSucc]; omega
        have h2 : (Fin.castAdd p₂.n i.castSucc).castSucc.val ≤ p₁.n := by
          simp only [Fin.val_castSucc, Fin.val_castAdd]; omega
        simp only [f, t, h1, h2, ↓reduceDIte]
        rfl
      have hright : ∑ j : Fin p₂.n, f (Fin.natAdd (p₁.n + 1) j) = p₂.sum C γ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : ¬ ((Fin.natAdd (p₁.n + 1) j).succ.val ≤ p₁.n) := by
          simp only [Fin.val_succ, Fin.val_natAdd]; omega
        have h2 : ¬ ((Fin.natAdd (p₁.n + 1) j).castSucc.val ≤ p₁.n) := by
          simp only [Fin.val_castSucc, Fin.val_natAdd]; omega
        simp only [f, t, h1, h2, ↓reduceDIte]
        have hs1 : (⟨(Fin.natAdd (p₁.n + 1) j).succ.val - (p₁.n + 1), by omega⟩ : Fin (p₂.n + 1)) =
            j.succ := by
          ext; simp only [Fin.val_succ, Fin.val_natAdd]; omega
        have hs2 : (⟨(Fin.natAdd (p₁.n + 1) j).castSucc.val - (p₁.n + 1), by omega⟩ : Fin (p₂.n + 1)) =
            j.castSucc := by
          ext; simp only [Fin.val_castSucc, Fin.val_natAdd]; omega
        rw [hs1, hs2]
      rw [hleft, hright]
      calc p₁.sum C γ + p₂.sum C γ
          = (p₁.sum C γ + 0) + p₂.sum C γ := by rw [add_zero]
        _ ≤ (p₁.sum C γ + f (Fin.castAdd p₂.n (Fin.last p₁.n))) + p₂.sum C γ :=
          add_le_add (add_le_add le_rfl bot_le) le_rfl
    exact hsum_le.trans (curveVar_sum_le C γ ht_mono ht_mem)

/-- Helper: right-continuity of curve variation at `t₀ ∈ [a, b]`. -/
private lemma curveVar_right_cont {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℝ → R3} {a b : ℝ} (hγ : ContinuousOn γ (Set.Icc a b))
    (hfin : curveVar C γ a b < ⊤) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Icc a b, t₀ ≤ t → t < t₀ + δ →
      (curveVar C γ a t).toReal - (curveVar C γ a t₀).toReal < ε := by
  have hfin_rb : curveVar C γ t₀ b < ⊤ :=
    (curveVar_mono_subinterval C γ ht₀.1 le_rfl).trans_lt hfin
  let L : ℝ := (curveVar C γ t₀ b).toReal
  have hL_eq : ENNReal.ofReal L = curveVar C γ t₀ b := ENNReal.ofReal_toReal hfin_rb.ne
  by_cases hL : L ≤ ε / 2
  · refine ⟨1, zero_lt_one, fun t ht ht₀t _ => ?_⟩
    have hadd1 := curveVar_add hC h0 γ ht₀.1 ht₀t
    have hfin_t : curveVar C γ a t ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl ht.2).trans_lt hfin).ne
    have hfin_t₀ : curveVar C γ a t₀ ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl ht₀.2).trans_lt hfin).ne
    have hfin_mid : curveVar C γ t₀ t ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ ht₀.1 ht.2).trans_lt hfin).ne
    have hdiff : (curveVar C γ a t).toReal - (curveVar C γ a t₀).toReal =
        (curveVar C γ t₀ t).toReal := by
      rw [hadd1, ENNReal.toReal_add hfin_t₀ hfin_mid]
      ring
    rw [hdiff]
    have hle : (curveVar C γ t₀ t).toReal ≤ L :=
      ENNReal.toReal_mono hfin_rb.ne (curveVar_mono_subinterval C γ le_rfl ht.2)
    linarith
  · push Not at hL
    have hlt : ENNReal.ofReal (L - ε / 2) < curveVar C γ t₀ b := by
      rw [← hL_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hex : ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ) (_ : Monotone τ) (_ : ∀ i, τ i ∈ Set.Icc t₀ b),
        ENNReal.ofReal (L - ε / 2) <
          ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc))) := by
      by_contra hno
      push Not at hno
      have : curveVar C γ t₀ b ≤ ENNReal.ofReal (L - ε / 2) :=
        (curveVar_le_iff C γ t₀ b _).mpr hno
      exact hlt.not_ge this
    obtain ⟨n, τ, hτ_mono, hτ_mem, hτ_gt⟩ := hex
    have hgt_real : L - ε / 2 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at hτ_gt
      have hpos_sum : 0 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
        by_contra hle
        push Not at hle
        rw [ENNReal.ofReal_eq_zero.mpr hle] at hτ_gt
        exact not_lt_of_ge bot_le hτ_gt
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_sum).mp hτ_gt
    have hex_gt : ∃ i : Fin (n + 1), t₀ < τ i := by
      by_contra hall
      push Not at hall
      have hzero : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : τ i.succ = t₀ := le_antisymm (hall i.succ) (hτ_mem i.succ).1
        have h2 : τ i.castSucc = t₀ := le_antisymm (hall i.castSucc) (hτ_mem i.castSucc).1
        rw [h1, h2, sub_self, gauge_zero]
      linarith
    classical
    let S_gt : Finset (Fin (n + 1)) := Finset.univ.filter fun i => t₀ < τ i
    have hS_ne : S_gt.Nonempty := by
      obtain ⟨i, hi⟩ := hex_gt
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let j : Fin (n + 1) := S_gt.min' hS_ne
    have hj_gt : t₀ < τ j := (Finset.mem_filter.mp (Finset.min'_mem S_gt hS_ne)).2
    have hj_min : ∀ i : Fin (n + 1), t₀ < τ i → j ≤ i := fun i hi =>
      Finset.min'_le S_gt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hcont_g : ContinuousOn (fun t => gauge C (γ t - γ t₀)) (Set.Icc a b) :=
      (convexBody_gauge_continuous hC h0).comp_continuousOn (hγ.sub continuousOn_const)
    have hcont_at := Metric.continuousOn_iff.mp hcont_g t₀ ht₀ (ε / 2) (half_pos hε)
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := hcont_at
    let δ : ℝ := min δ₁ (τ j - t₀)
    have hδ_pos : 0 < δ := lt_min hδ₁ (sub_pos.mpr hj_gt)
    refine ⟨δ, hδ_pos, fun t ht ht₀t ht_lt => ?_⟩
    have ht_lt_τj : t < τ j := by
      have : δ ≤ τ j - t₀ := min_le_right _ _
      linarith
    have hg_small : gauge C (γ t - γ t₀) < ε / 2 := by
      have hdist : dist t t₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₀t)]
        exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
      have hbnd := hδ₁_bound t ht hdist
      rw [sub_self, gauge_zero, Real.dist_eq, sub_zero, abs_of_nonneg (gauge_nonneg _)] at hbnd
      exact hbnd
    let τ' : Fin (n + 1) → ℝ := fun i => max t (τ i)
    have hτ'_mono : Monotone τ' := fun i₁ i₂ h => max_le_max_left t (hτ_mono h)
    have hτ'_mem : ∀ i, τ' i ∈ Set.Icc t b := fun i => ⟨le_max_left _ _, max_le ht.2 (hτ_mem i).2⟩
    have hsum_cmp : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
        (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t - γ t₀) := by
      have hterm_le : ∀ i : Fin n,
          gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
            gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.succ = j then gauge C (γ t - γ t₀) else 0 := by
        intro i
        by_cases h1 : t₀ < τ i.castSucc
        · have hj1 : j ≤ i.castSucc := hj_min i.castSucc h1
          have h1' : t ≤ τ i.castSucc := ht_lt_τj.le.trans (hτ_mono hj1)
          have h2' : t ≤ τ i.succ := h1'.trans (hτ_mono (Fin.castSucc_le_succ i))
          have hne : i.succ ≠ j := by
            intro heq
            have : i.succ.val ≤ i.castSucc.val := heq.symm ▸ hj1
            simp only [Fin.val_succ, Fin.val_castSucc] at this
            omega
          simp only [τ', max_eq_right h1', max_eq_right h2', hne, ↓reduceIte, add_zero, le_rfl]
        · push Not at h1
          have hτ_cast : τ i.castSucc = t₀ := le_antisymm h1 (hτ_mem i.castSucc).1
          by_cases h2 : t₀ < τ i.succ
          · have hj2 : j ≤ i.succ := hj_min i.succ h2
            have heq : i.succ = j := by
              by_contra hne
              have hj_lt : j < i.succ := lt_of_le_of_ne hj2 (Ne.symm hne)
              have hj_le_cast : j ≤ i.castSucc := by
                change j.val ≤ i.val
                have : j.val < i.val + 1 := hj_lt
                omega
              have : t₀ < τ i.castSucc := lt_of_lt_of_le hj_gt (hτ_mono hj_le_cast)
              linarith
            simp only [τ', hτ_cast, max_eq_left ht₀t, heq, max_eq_right ht_lt_τj.le, ↓reduceIte]
            have hsplit : γ (τ j) - γ t₀ = (γ (τ j) - γ t) + (γ t - γ t₀) := by abel
            rw [hsplit]
            exact convexBody_gauge_add_le hC h0 _ _
          · push Not at h2
            have hτ_succ : τ i.succ = t₀ := le_antisymm h2 (hτ_mem i.succ).1
            simp only [τ', hτ_cast, hτ_succ, sub_self, gauge_zero, max_eq_left ht₀t, zero_add]
            split_ifs
            · exact gauge_nonneg _
            · exact le_rfl
      calc ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc))
          ≤ ∑ i : Fin n, (gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.succ = j then gauge C (γ t - γ t₀) else 0) :=
            Finset.sum_le_sum fun i _ => hterm_le i
        _ = (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) +
            ∑ i : Fin n, (if i.succ = j then gauge C (γ t - γ t₀) else 0) :=
            Finset.sum_add_distrib
        _ ≤ (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t - γ t₀) := by
            apply add_le_add le_rfl
            by_cases hj0 : j.val = 0
            · have hnone : ∀ i : Fin n, i.succ ≠ j := fun i heq => by
                have := congrArg Fin.val heq; simp [hj0] at this
              simp [hnone, gauge_nonneg]
            · let i₀ : Fin n := ⟨j.val - 1, by omega⟩
              have hi₀ : i₀.succ = j := by ext; simp [i₀]; omega
              rw [Finset.sum_eq_single i₀]
              · simp [hi₀]
              · intro i _ hine
                have hne : i.succ ≠ j := fun heq => hine (Fin.succ_injective n (heq.trans hi₀.symm))
                simp [hne]
              · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
    have hfin_tb : curveVar C γ t b ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ ht.1 le_rfl).trans_lt hfin).ne
    have hτ'_le : ∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) ≤
        (curveVar C γ t b).toReal := by
      have h1 := curveVar_sum_le C γ hτ'_mono hτ'_mem
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hfin_tb).mp h1
    have hadd_at := curveVar_add hC h0 γ ht₀.1 ht₀t
    have hadd_tb := curveVar_add hC h0 γ ht₀t ht.2
    have hfin_t₀ : curveVar C γ a t₀ ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl ht₀.2).trans_lt hfin).ne
    have hfin_mid : curveVar C γ t₀ t ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ ht₀.1 ht.2).trans_lt hfin).ne
    have hdiff1 : (curveVar C γ a t).toReal - (curveVar C γ a t₀).toReal =
        (curveVar C γ t₀ t).toReal := by
      rw [hadd_at, ENNReal.toReal_add hfin_t₀ hfin_mid]
      ring
    have hdiff2 : L = (curveVar C γ t₀ t).toReal + (curveVar C γ t b).toReal := by
      dsimp only [L]
      rw [hadd_tb, ENNReal.toReal_add hfin_mid hfin_tb]
    linarith

/-- Helper: left-continuity of curve variation at `t₀ ∈ [a, b]`. -/
private lemma curveVar_left_cont {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℝ → R3} {a b : ℝ} (hγ : ContinuousOn γ (Set.Icc a b))
    (hfin : curveVar C γ a b < ⊤) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Icc a b, t ≤ t₀ → t₀ - δ < t →
      (curveVar C γ a t₀).toReal - (curveVar C γ a t).toReal < ε := by
  have hfin_lt : curveVar C γ a t₀ < ⊤ :=
    (curveVar_mono_subinterval C γ le_rfl ht₀.2).trans_lt hfin
  let L : ℝ := (curveVar C γ a t₀).toReal
  have hL_eq : ENNReal.ofReal L = curveVar C γ a t₀ := ENNReal.ofReal_toReal hfin_lt.ne
  by_cases hL : L ≤ ε / 2
  · refine ⟨1, zero_lt_one, fun t ht _ _ => ?_⟩
    have hnonneg : 0 ≤ (curveVar C γ a t).toReal := ENNReal.toReal_nonneg
    linarith
  · push Not at hL
    have hlt : ENNReal.ofReal (L - ε / 2) < curveVar C γ a t₀ := by
      rw [← hL_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hex : ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ) (_ : Monotone τ) (_ : ∀ i, τ i ∈ Set.Icc a t₀),
        ENNReal.ofReal (L - ε / 2) <
          ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc))) := by
      by_contra hno
      push Not at hno
      have : curveVar C γ a t₀ ≤ ENNReal.ofReal (L - ε / 2) :=
        (curveVar_le_iff C γ a t₀ _).mpr hno
      exact hlt.not_ge this
    obtain ⟨n, τ, hτ_mono, hτ_mem, hτ_gt⟩ := hex
    have hgt_real : L - ε / 2 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at hτ_gt
      have hpos_sum : 0 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
        by_contra hle
        push Not at hle
        rw [ENNReal.ofReal_eq_zero.mpr hle] at hτ_gt
        exact not_lt_of_ge bot_le hτ_gt
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_sum).mp hτ_gt
    have hex_lt : ∃ i : Fin (n + 1), τ i < t₀ := by
      by_contra hall
      push Not at hall
      have hzero : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : τ i.succ = t₀ := le_antisymm (hτ_mem i.succ).2 (hall i.succ)
        have h2 : τ i.castSucc = t₀ := le_antisymm (hτ_mem i.castSucc).2 (hall i.castSucc)
        rw [h1, h2, sub_self, gauge_zero]
      linarith
    classical
    let S_lt : Finset (Fin (n + 1)) := Finset.univ.filter fun i => τ i < t₀
    have hS_ne : S_lt.Nonempty := by
      obtain ⟨i, hi⟩ := hex_lt
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let j : Fin (n + 1) := S_lt.max' hS_ne
    have hj_lt : τ j < t₀ := (Finset.mem_filter.mp (Finset.max'_mem S_lt hS_ne)).2
    have hj_max : ∀ i : Fin (n + 1), τ i < t₀ → i ≤ j := fun i hi =>
      Finset.le_max' S_lt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hcont_g : ContinuousOn (fun t => gauge C (γ t₀ - γ t)) (Set.Icc a b) :=
      (convexBody_gauge_continuous hC h0).comp_continuousOn (continuousOn_const.sub hγ)
    have hcont_at := Metric.continuousOn_iff.mp hcont_g t₀ ht₀ (ε / 2) (half_pos hε)
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := hcont_at
    let δ : ℝ := min δ₁ (t₀ - τ j)
    have hδ_pos : 0 < δ := lt_min hδ₁ (sub_pos.mpr hj_lt)
    refine ⟨δ, hδ_pos, fun t ht htt₀ ht_gt => ?_⟩
    have hτj_lt_t : τ j < t := by
      have : δ ≤ t₀ - τ j := min_le_right _ _
      linarith
    have hg_small : gauge C (γ t₀ - γ t) < ε / 2 := by
      have hdist : dist t t₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htt₀)]
        exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
      have hbnd := hδ₁_bound t ht hdist
      rw [sub_self, gauge_zero, Real.dist_eq, sub_zero, abs_of_nonneg (gauge_nonneg _)] at hbnd
      exact hbnd
    let τ' : Fin (n + 1) → ℝ := fun i => min t (τ i)
    have hτ'_mono : Monotone τ' := fun i₁ i₂ h => min_le_min_left t (hτ_mono h)
    have hτ'_mem : ∀ i, τ' i ∈ Set.Icc a t := fun i => ⟨le_min ht.1 (hτ_mem i).1, min_le_left _ _⟩
    have hsum_cmp : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
        (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t₀ - γ t) := by
      have hterm_le : ∀ i : Fin n,
          gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
            gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.castSucc = j then gauge C (γ t₀ - γ t) else 0 := by
        intro i
        by_cases h2 : τ i.succ < t₀
        · have hj2 : i.succ ≤ j := hj_max i.succ h2
          have h2' : τ i.succ ≤ t := (hτ_mono hj2).trans hτj_lt_t.le
          have h1' : τ i.castSucc ≤ t := (hτ_mono (Fin.castSucc_le_succ i)).trans h2'
          have hne : i.castSucc ≠ j := by
            intro heq
            have : i.succ.val ≤ i.castSucc.val := heq ▸ hj2
            simp only [Fin.val_succ, Fin.val_castSucc] at this
            omega
          simp only [τ', min_eq_right h1', min_eq_right h2', hne, ↓reduceIte, add_zero, le_rfl]
        · push Not at h2
          have hτ_succ : τ i.succ = t₀ := le_antisymm (hτ_mem i.succ).2 h2
          by_cases h1 : τ i.castSucc < t₀
          · have hj1 : i.castSucc ≤ j := hj_max i.castSucc h1
            have heq : i.castSucc = j := by
              by_contra hne
              have hcast_lt : i.castSucc < j := lt_of_le_of_ne hj1 hne
              have hsucc_le : i.succ ≤ j := by
                change i.val + 1 ≤ j.val
                have : i.val < j.val := hcast_lt
                omega
              have : τ i.succ < t₀ := lt_of_le_of_lt (hτ_mono hsucc_le) hj_lt
              linarith
            simp only [τ', hτ_succ, min_eq_left htt₀, heq, min_eq_right hτj_lt_t.le, ↓reduceIte]
            have hsplit : γ t₀ - γ (τ j) = (γ t - γ (τ j)) + (γ t₀ - γ t) := by abel
            rw [hsplit]
            exact convexBody_gauge_add_le hC h0 _ _
          · push Not at h1
            have hτ_cast : τ i.castSucc = t₀ := le_antisymm (hτ_mem i.castSucc).2 h1
            simp only [τ', hτ_cast, hτ_succ, sub_self, gauge_zero, min_eq_left htt₀, zero_add]
            split_ifs
            · exact gauge_nonneg _
            · exact le_rfl
      calc ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc))
          ≤ ∑ i : Fin n, (gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.castSucc = j then gauge C (γ t₀ - γ t) else 0) :=
            Finset.sum_le_sum fun i _ => hterm_le i
        _ = (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) +
            ∑ i : Fin n, (if i.castSucc = j then gauge C (γ t₀ - γ t) else 0) :=
            Finset.sum_add_distrib
        _ ≤ (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t₀ - γ t) := by
            apply add_le_add le_rfl
            by_cases hjn : j.val < n
            · let i₀ : Fin n := ⟨j.val, hjn⟩
              have hi₀ : i₀.castSucc = j := by ext; rfl
              rw [Finset.sum_eq_single i₀]
              · simp [hi₀]
              · intro i _ hine
                have hne : i.castSucc ≠ j := fun heq =>
                  hine (Fin.castSucc_injective n (heq.trans hi₀.symm))
                simp [hne]
              · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
            · have hnone : ∀ i : Fin n, i.castSucc ≠ j := fun i heq => by
                have := congrArg Fin.val heq; simp at this; omega
              simp [hnone, gauge_nonneg]
    have hfin_at : curveVar C γ a t ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl ht.2).trans_lt hfin).ne
    have hτ'_le : ∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) ≤
        (curveVar C γ a t).toReal := by
      have h1 := curveVar_sum_le C γ hτ'_mono hτ'_mem
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hfin_at).mp h1
    linarith

/-- Lemma 3.3 (continuity & monotonicity): If `γ` is continuous on `[a, b]` and has finite
`C`-variation on `[a, b]`, then `θ ↦ (curveVar C γ a θ).toReal` is continuous and monotone
on `[a, b]`. -/
theorem curveVar_continuousOn {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℝ → R3} {a b : ℝ} (hγ : ContinuousOn γ (Set.Icc a b))
    (hfin : curveVar C γ a b < ⊤) :
    ContinuousOn (fun θ => (curveVar C γ a θ).toReal) (Set.Icc a b) ∧
      MonotoneOn (fun θ => (curveVar C γ a θ).toReal) (Set.Icc a b) := by
  have hmono : MonotoneOn (fun θ => (curveVar C γ a θ).toReal) (Set.Icc a b) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hle
    have hfin2 : curveVar C γ a θ₂ ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl hθ₂.2).trans_lt hfin).ne
    exact ENNReal.toReal_mono hfin2 (curveVar_mono_subinterval C γ le_rfl hle)
  refine ⟨?_, hmono⟩
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨δR, hδR, hR⟩ := curveVar_right_cont hC h0 hγ hfin ht₀ hε
  obtain ⟨δL, hδL, hL⟩ := curveVar_left_cont hC h0 hγ hfin ht₀ hε
  refine ⟨min δR δL, lt_min hδR hδL, fun t ht hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_total t₀ t with hle | hle
  · have ht_lt : t < t₀ + δR := by
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
      have : min δR δL ≤ δR := min_le_left _ _
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr (hmono ht₀ ht hle))]
    exact hR t ht hle ht_lt
  · have ht_gt : t₀ - δL < t := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdist
      have : min δR δL ≤ δL := min_le_right _ _
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr (hmono ht ht₀ hle)), neg_sub]
    exact hL t ht hle ht_gt

/-- Lemma 3.3 (lower semicontinuity): Pointwise convergence of curves on `[a, b]` implies
`curveVar C γ₀ a b ≤ liminf_k curveVar C (γ k) a b`. -/
theorem curveVar_le_liminf {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℕ → ℝ → R3} {γ₀ : ℝ → R3} {a b : ℝ}
    (hconv : ∀ θ ∈ Set.Icc a b, Tendsto (fun k => γ k θ) atTop (𝓝 (γ₀ θ))) :
    curveVar C γ₀ a b ≤ Filter.liminf (fun k => curveVar C (γ k) a b) atTop := by
  rw [curveVar_le_iff]
  intro n t ht htab
  let S : ℕ → ℝ≥0∞ := fun k =>
    ∑ i : Fin n, ENNReal.ofReal (gauge C (γ k (t i.succ) - γ k (t i.castSucc)))
  let S₀ : ℝ≥0∞ :=
    ∑ i : Fin n, ENNReal.ofReal (gauge C (γ₀ (t i.succ) - γ₀ (t i.castSucc)))
  have hS_tendsto : Tendsto S atTop (𝓝 S₀) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have hdiff : Tendsto (fun k => γ k (t i.succ) - γ k (t i.castSucc)) atTop
        (𝓝 (γ₀ (t i.succ) - γ₀ (t i.castSucc))) :=
      (hconv _ (htab i.succ)).sub (hconv _ (htab i.castSucc))
    have hgauge : Tendsto (fun k => gauge C (γ k (t i.succ) - γ k (t i.castSucc))) atTop
        (𝓝 (gauge C (γ₀ (t i.succ) - γ₀ (t i.castSucc)))) :=
      (convexBody_gauge_continuous hC h0).continuousAt.tendsto.comp hdiff
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hgauge
  calc S₀ = Filter.liminf S atTop := hS_tendsto.liminf_eq.symm
    _ ≤ Filter.liminf (fun k => curveVar C (γ k) a b) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall fun k => curveVar_sum_le C (γ k) ht htab)

/-! ### Covering and illuminating short curves (Lemma 3.4) -/

/-- Lemma 3.4 (homothet covering): A curve `γ` on `[a, b]` (`a < b`) with halved-difference
variation `< 2` is contained in a single smaller positive homothet `λ₀ • K + v` (`λ₀ ∈ (0, 1)`). -/
theorem exists_homothet_covering_short_curve {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K) {γ : ℝ → R3} {a b : ℝ} (hab : a < b)
    (hlen : curveVar (halvedDiff K) γ a b < 2) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : R3, ∀ θ ∈ Set.Icc a b, ∃ q ∈ K, γ θ = r • q + v := by
  set S : Set R3 := halvedDiff K
  have hS : IsConvexBody S := halvedDiff_isConvexBody hK
  have hS0 : (0 : R3) ∈ interior S := zero_mem_interior_halvedDiff hK
  have hfin : curveVar S γ a b ≠ ⊤ := ne_top_of_lt (hlen.trans (by norm_num : (2 : ℝ≥0∞) < ⊤))
  let L : ℝ := (curveVar S γ a b).toReal
  have hL_eq : ENNReal.ofReal L = curveVar S γ a b := ENNReal.ofReal_toReal hfin
  have hL_lt2 : L < 2 := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [← hL_eq, h2] at hlen
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hlen
  let lam : ℝ := max (L / 2) (1 / 2)
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hlam_lt1 : lam < 1 := max_lt (by linarith) (by norm_num)
  have hL_le : L ≤ 2 * lam := by
    have : L / 2 ≤ lam := le_max_left _ _
    linarith
  let F : Set.Icc a b → Set R3 := fun θ => (fun x => γ θ.1 - lam • x) '' K
  have hF_convex : ∀ θ : Set.Icc a b, Convex ℝ (F θ) := by
    intro θ
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ α β hα hβ hαβ
    refine ⟨α • x + β • y, hK.convex hx hy hα hβ hαβ, ?_⟩
    dsimp only
    rw [smul_sub, smul_sub, smul_add, smul_comm lam α, smul_comm lam β]
    have hadd : α • γ θ.1 + β • γ θ.1 = γ θ.1 := by
      rw [← add_smul, hαβ, one_smul]
    calc γ θ.1 - (α • lam • x + β • lam • y)
        = (α • γ θ.1 + β • γ θ.1) - (α • lam • x + β • lam • y) := by rw [hadd]
      _ = (α • γ θ.1 - α • lam • x) + (β • γ θ.1 - β • lam • y) := by abel
  have hF_compact : ∀ θ : Set.Icc a b, IsCompact (F θ) := fun θ =>
    hK.isCompact.image
      (continuous_const.sub (((continuous_const : Continuous fun _ : R3 => lam)).smul continuous_id))
  have h_inf : Infinite (Set.Icc a b) :=
    Set.infinite_coe_iff.mpr ((Set.Ioo_infinite hab).mono Set.Ioo_subset_Icc_self)
  have h_card : Module.finrank ℝ R3 + 1 ≤ ENat.card (Set.Icc a b) := by
    rw [ENat.card_eq_top_of_infinite]
    exact le_top
  have h_inter : ∀ I : Finset (Set.Icc a b),
      I.card = Module.finrank ℝ R3 + 1 → (⋂ θ ∈ I, F θ).Nonempty := by
    intro I hIcard
    have hpos : 0 < I.card := by omega
    let k : ℕ := I.card - 1
    have hcard_eq : I.card = k + 1 := by omega
    let e : Fin (k + 1) ↪o Set.Icc a b := I.orderEmbOfFin hcard_eq
    let t : Fin (k + 1) → ℝ := fun j => (e j).1
    have ht_mono : Monotone t := fun j₁ j₂ h => e.monotone h
    have ht_mem : ∀ j, t j ∈ Set.Icc a b := fun j => (e j).2
    have hsum_le_L : ∑ r : Fin k, gauge S (γ (t r.succ) - γ (t r.castSucc)) ≤ L := by
      have h1 := curveVar_sum_le S γ ht_mono ht_mem
      rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => gauge_nonneg _)] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1
    let c : Fin k → ℝ := fun r => (1 / 2 : ℝ) * gauge S (γ (t r.succ) - γ (t r.castSucc))
    have hc_nonneg : ∀ r : Fin k, 0 ≤ c r := fun r => mul_nonneg (by norm_num) (gauge_nonneg _)
    let A : ℝ := ∑ r : Fin k, c r
    have hA_le : A ≤ lam := by
      have hsum_c : A = (1 / 2 : ℝ) * ∑ r : Fin k, gauge S (γ (t r.succ) - γ (t r.castSucc)) := by
        simp only [A, c, ← Finset.mul_sum]
      linarith
    have hchord : ∀ r : Fin k, ∃ u ∈ K, ∃ w ∈ K,
        γ (t r.succ) - γ (t r.castSucc) = c r • (w - u) := by
      intro r
      set d : R3 := γ (t r.succ) - γ (t r.castSucc)
      by_cases hcr : c r = 0
      · have hg0 : gauge S d = 0 := by
          simp only [c] at hcr
          linarith
        have hd0 : d = 0 := (gauge_halvedDiff_eq_zero_iff hK d).mp hg0
        exact ⟨0, interior_subset h0, 0, interior_subset h0, by simp [hd0]⟩
      · have hcr_pos : 0 < c r := lt_of_le_of_ne (hc_nonneg r) (Ne.symm hcr)
        have h2c_pos : 0 < 2 * c r := by positivity
        have hmemS : (2 * c r)⁻¹ • d ∈ S := by
          rw [mem_iff_gauge_le_one hS hS0,
            convexBody_gauge_smul_of_nonneg S (inv_nonneg.mpr h2c_pos.le)]
          have h2c_eq : 2 * c r = gauge S d := by simp only [c]; ring
          rw [← h2c_eq, inv_mul_cancel₀ h2c_pos.ne']
        obtain ⟨w, hwK, u, huK, hwu⟩ := hmemS
        refine ⟨u, huK, w, hwK, ?_⟩
        have hmul := congrArg (fun z : R3 => (2 * c r) • z) hwu
        simp only [smul_smul] at hmul
        rw [mul_inv_cancel₀ h2c_pos.ne', one_smul] at hmul
        rw [hmul]
        congr 1
        ring
    choose u huK w hwK hdiff using hchord
    let v : R3 := γ (t 0) - ∑ r : Fin k, c r • u r
    refine ⟨v, ?_⟩
    rw [Set.mem_iInter₂]
    intro θ hθI
    have hθ_range : θ ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hθI
    obtain ⟨j, rfl⟩ := hθ_range
    let p : Fin (k + 1) → Fin k → R3 := fun j r => if r.val < j.val then w r else u r
    have hpK : ∀ j r, p j r ∈ K := fun j r => by
      dsimp only [p]
      split_ifs
      · exact hwK r
      · exact huK r
    have htelescope : ∀ j : Fin (k + 1), γ (t j) - v = ∑ r : Fin k, c r • p j r := by
      intro j
      induction j using Fin.induction with
      | zero =>
        simp only [v, p, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, sub_sub_cancel]
      | succ j ih =>
        have hstep : γ (t j.succ) - v =
            (γ (t j.castSucc) - v) + (γ (t j.succ) - γ (t j.castSucc)) := by abel
        rw [hstep, ih, hdiff j]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ (fun r => c r • p j.succ r) (Finset.mem_univ j)]
        have hrest : ∑ r ∈ Finset.univ.erase j, c r • p j.castSucc r =
            ∑ r ∈ Finset.univ.erase j, c r • p j.succ r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrne : r.val ≠ j.val := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
          have hiff : r.val < j.castSucc.val ↔ r.val < j.succ.val := by
            simp only [Fin.val_castSucc, Fin.val_succ]; omega
          simp only [p, hiff]
        rw [hrest]
        have hp_cast : p j.castSucc j = u j := by simp [p]
        have hp_succ : p j.succ j = w j := by simp [p]
        rw [hp_cast, hp_succ, smul_sub]
        abel
    let q : R3 := ∑ r : Fin k, (c r / lam) • p j r
    have hqK : q ∈ K := by
      let wt : Option (Fin k) → ℝ := fun o =>
        match o with
        | none => (lam - A) / lam
        | some r => c r / lam
      let pt : Option (Fin k) → R3 := fun o =>
        match o with
        | none => 0
        | some r => p j r
      have hwt_nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin k))), 0 ≤ wt o := by
        intro o _
        cases o with
        | none => exact div_nonneg (sub_nonneg.mpr hA_le) hlam_pos.le
        | some r => exact div_nonneg (hc_nonneg r) hlam_pos.le
      have hwt_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin k))), wt o = 1 := by
        rw [Fintype.sum_option]
        simp only [wt, ← Finset.sum_div]
        change (lam - A) / lam + A / lam = 1
        rw [← add_div, sub_add_cancel, div_self hlam_pos.ne']
      have hpt_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin k))), pt o ∈ K := by
        intro o _
        cases o with
        | none => exact interior_subset h0
        | some r => exact hpK j r
      have hmem := hK.convex.sum_mem hwt_nonneg hwt_sum hpt_mem
      rw [Fintype.sum_option] at hmem
      simpa [wt, pt, q] using hmem
    refine ⟨q, hqK, ?_⟩
    have hmul : lam • q = γ (t j) - v := by
      rw [htelescope j]
      simp only [q, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_div_cancel₀ _ hlam_pos.ne']
    change γ (t j) - lam • q = v
    rw [hmul, sub_sub_cancel]
  obtain ⟨v, hv⟩ := Convex.helly_theorem_compact (𝕜 := ℝ) h_card hF_convex hF_compact h_inter
  refine ⟨lam, hlam_pos, hlam_lt1, v, ?_⟩
  intro θ hθ
  have hvθ : v ∈ F ⟨θ, hθ⟩ := Set.mem_iInter.mp hv ⟨θ, hθ⟩
  obtain ⟨q, hqK, hqv⟩ := hvθ
  refine ⟨q, hqK, ?_⟩
  have : γ θ - lam • q = v := hqv
  calc γ θ = lam • q + (γ θ - lam • q) := by abel
    _ = lam • q + v := by rw [this]

/-- Lemma 3.4: A continuous boundary curve on `[a, b]` (`a < b`) with halved-difference
variation `< 2` is illuminated by a single nonzero direction `u ∈ ℝ³`. -/
theorem illuminate_short_curve {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {γ : ℝ → R3} {a b : ℝ} (hab : a < b) (_hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_fr : ∀ θ ∈ Set.Icc a b, γ θ ∈ frontier K)
    (hlen : curveVar (halvedDiff K) γ a b < 2) :
    ∃ u : R3, ∀ θ ∈ Set.Icc a b, Illuminates K u (γ θ) := by
  obtain ⟨r, hr0, hr1, v, hv⟩ := exists_homothet_covering_short_curve hK h0 hab hlen
  have hscaled_int : ∀ q ∈ K, r • q ∈ interior K := by
    intro q hqK
    have h1 : (1 - (1 - r)) • q + (1 - r) • (0 : R3) = r • q := by
      simp [sub_sub_cancel]
    rw [← h1]
    exact convex_interior_segment_of_mem hK.convex h0 hqK (sub_pos.mpr hr1) (by linarith)
  have hv_ne : v ≠ 0 := by
    intro hv0
    obtain ⟨q, hqK, hqa⟩ := hv a ⟨le_rfl, hab.le⟩
    rw [hv0, add_zero] at hqa
    have hint : γ a ∈ interior K := hqa ▸ hscaled_int q hqK
    exact (hγ_fr a ⟨le_rfl, hab.le⟩).2 hint
  refine ⟨-v, fun θ hθ => ⟨neg_ne_zero.mpr hv_ne, 1, zero_lt_one, ?_⟩⟩
  obtain ⟨q, hqK, hqθ⟩ := hv θ hθ
  have heq : γ θ + (1 : ℝ) • (-v) = r • q := by
    rw [hqθ, one_smul]
    abel
  rw [heq]
  exact hscaled_int q hqK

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
open Set Metric MeasureTheory
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

/-- Helper: given unit vectors `n₁, n₂` with `n₁ ≠ ±n₂`, construct an orthonormal triple
`(f₁, f₂, f₃)` with `f₁ = n₁`, `n₂ = cos θ f₁ + sin θ f₂`, where `θ = arccos ⟨n₁, n₂⟩ ∈ (0, π)`. -/
private lemma dihedral_orthonormal_frame {n₁ n₂ : R3} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hne : n₁ ≠ n₂) (hneg : n₁ ≠ -n₂) :
    let θ := Real.arccos (inner ℝ n₁ n₂)
    0 < θ ∧ θ < Real.pi ∧
      ∃ Q : R3 ≃ₗᵢ[ℝ] R3,
        Q (stdBasisVec 0) = n₁ ∧
        Q (Real.cos θ • stdBasisVec 0 + Real.sin θ • stdBasisVec 1) = n₂ ∧
        ∀ d : R3, inner ℝ n₁ d = 0 → inner ℝ n₂ d = 0 →
          d = inner ℝ (Q (stdBasisVec 2)) d • Q (stdBasisVec 2) := by
  have hlt1 : inner ℝ n₁ n₂ < 1 := by
    have hsub_ne : n₁ - n₂ ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < ‖n₁ - n₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsub_ne)
    rw [norm_sub_sq_real, hn₁, hn₂] at hpos
    linarith
  have hgt_m1 : -1 < inner ℝ n₁ n₂ := by
    have hadd_ne : n₁ + n₂ ≠ 0 := by
      intro h
      exact hneg (eq_neg_of_add_eq_zero_left h)
    have hpos : 0 < ‖n₁ + n₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hadd_ne)
    rw [norm_add_sq_real, hn₁, hn₂] at hpos
    linarith
  set θ : ℝ := Real.arccos (inner ℝ n₁ n₂)
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hlt1
  have hθpi : θ < Real.pi :=
    lt_of_le_of_ne (Real.arccos_le_pi _) (mt Real.arccos_eq_pi.mp (not_le.mpr hgt_m1))
  have hcosθ : Real.cos θ = inner ℝ n₁ n₂ := Real.cos_arccos hgt_m1.le hlt1.le
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  let f₁ : R3 := n₁
  let f₂ : R3 := (Real.sin θ)⁻¹ • (n₂ - Real.cos θ • n₁)
  have hf₁ : ‖f₁‖ = 1 := hn₁
  have hf₁₂ : inner ℝ f₁ f₂ = 0 := by
    dsimp [f₁, f₂]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn₁,
      one_pow, mul_one, hcosθ]
    ring
  have hf₂ : ‖f₂‖ = 1 := by
    dsimp [f₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsinθ_pos)]
    have hsq : ‖n₂ - Real.cos θ • n₁‖ ^ 2 = Real.sin θ ^ 2 := by
      rw [norm_sub_sq_real, hn₂, norm_smul, Real.norm_eq_abs, hn₁, mul_one, sq_abs,
        inner_smul_right, real_inner_comm n₁ n₂, ← hcosθ]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hnorm : ‖n₂ - Real.cos θ • n₁‖ = Real.sin θ := by
      nlinarith [norm_nonneg (n₂ - Real.cos θ • n₁), hsinθ_pos]
    rw [hnorm, inv_mul_cancel₀ hsinθ_pos.ne']
  -- Pick a unit vector `f₃` orthogonal to both `f₁` and `f₂`
  let S : Submodule ℝ R3 := Submodule.span ℝ (Set.range ![f₁, f₂])
  have hdim_S : Module.finrank ℝ S ≤ 2 := by
    calc Module.finrank ℝ S
        ≤ Fintype.card (Fin 2) := finrank_span_le_card (Set.range ![f₁, f₂]) |>.trans (by
          rw [Set.toFinset_range]
          exact Finset.card_image_le)
      _ = 2 := by simp
  have hdim_orth : 1 ≤ Module.finrank ℝ Sᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    have h3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    omega
  have hnt : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : Sᗮ)
  have hv_ne' : (v : R3) ≠ 0 := by
    intro h0
    exact hv_ne (Subtype.ext h0)
  let f₃ : R3 := ‖(v : R3)‖⁻¹ • (v : R3)
  have hf₃ : ‖f₃‖ = 1 := by
    dsimp [f₃]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne')),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne')]
  have hf₁₃ : inner ℝ f₁ f₃ = 0 := by
    dsimp [f₃]
    rw [inner_smul_right]
    have hv_orth : inner ℝ f₁ (v : R3) = 0 := by
      have hf₁_mem : f₁ ∈ S := Submodule.subset_span ⟨0, rfl⟩
      exact Submodule.inner_right_of_mem_orthogonal hf₁_mem v.2
    rw [hv_orth, mul_zero]
  have hf₂₃ : inner ℝ f₂ f₃ = 0 := by
    dsimp [f₃]
    rw [inner_smul_right]
    have hv_orth : inner ℝ f₂ (v : R3) = 0 := by
      have hf₂_mem : f₂ ∈ S := Submodule.subset_span ⟨1, rfl⟩
      exact Submodule.inner_right_of_mem_orthogonal hf₂_mem v.2
    rw [hv_orth, mul_zero]
  have horth : Orthonormal ℝ ![f₁, f₂, f₃] := by
    have hf₂₁ : inner ℝ f₂ f₁ = 0 := by rw [real_inner_comm, hf₁₂]
    have hf₃₁ : inner ℝ f₃ f₁ = 0 := by rw [real_inner_comm, hf₁₃]
    have hf₃₂ : inner ℝ f₃ f₂ = 0 := by rw [real_inner_comm, hf₂₃]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · simpa using hf₁
      · simpa using hf₂
      · simpa using hf₃
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  let Q : R3 ≃ₗᵢ[ℝ] R3 := linearIsometryEquivOfOrthonormal horth
  have hQ0 : Q (stdBasisVec 0) = f₁ := by
    simpa using linearIsometryEquivOfOrthonormal_apply horth 0
  have hQ1 : Q (stdBasisVec 1) = f₂ := by
    simpa using linearIsometryEquivOfOrthonormal_apply horth 1
  have hQ2 : Q (stdBasisVec 2) = f₃ := by
    simpa using linearIsometryEquivOfOrthonormal_apply horth 2
  refine ⟨hθ0, hθpi, Q, hQ0, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, hQ0, hQ1]
    dsimp [f₁, f₂]
    rw [smul_smul, mul_inv_cancel₀ hsinθ_pos.ne', one_smul]
    abel
  · intro d hd₁ hd₂
    have hdf₁ : inner ℝ f₁ d = 0 := hd₁
    have hdf₂ : inner ℝ f₂ d = 0 := by
      dsimp [f₂]
      rw [inner_smul_left, inner_sub_left, inner_smul_left, hd₁, hd₂]
      simp
    -- Expand `d` in the orthonormal basis `![f₁, f₂, f₃]`
    let b : OrthonormalBasis (Fin 3) ℝ R3 :=
      (basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent
        (by simp)).toOrthonormalBasis
        (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using horth)
    have hb0 : b 0 = f₁ := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hb1 : b 1 = f₂ := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hb2 : b 2 = f₃ := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hsum := b.sum_repr' d
    rw [Fin.sum_univ_three, hb0, hb1, hb2, hdf₁, hdf₂, zero_smul, zero_smul,
      zero_add, zero_add, ← hQ2] at hsum
    exact hsum.symm

/-- Helper: azimuthal wedge integral `∫ ϕ in 0..2π, 1_{cos ϕ cos(ϕ - θ) < 0} = 2 θ` for `θ ∈ (0, π)`. -/
private lemma integral_wedge_phi {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
      (if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) = 2 * θ := by
  let g : ℝ → ℝ := fun ϕ => if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0
  have hg_meas : Measurable g := by
    have hS : MeasurableSet {ϕ : ℝ | Real.cos ϕ * Real.cos (ϕ - θ) < 0} :=
      (isOpen_lt (Real.continuous_cos.mul (Real.continuous_cos.comp (continuous_id.sub continuous_const)))
        continuous_const).measurableSet
    exact measurable_const.piecewise hS measurable_const
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun ϕ => ?_))
    dsimp [g]
    split_ifs <;> norm_num
  have hg_pi : Function.Periodic g Real.pi := by
    intro ϕ
    dsimp [g]
    have h1 : Real.cos (ϕ + Real.pi) = -Real.cos ϕ := Real.cos_add_pi ϕ
    have h2 : Real.cos (ϕ + Real.pi - θ) = -Real.cos (ϕ - θ) := by
      have : ϕ + Real.pi - θ = (ϕ - θ) + Real.pi := by ring
      rw [this, Real.cos_add_pi]
    rw [h1, h2, neg_mul_neg]
  change ∫ ϕ in (0 : ℝ)..(2 * Real.pi), g ϕ = 2 * θ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int 0 Real.pi)
    (hg_int Real.pi (2 * Real.pi))]
  have hsecond : ∫ ϕ in Real.pi..(2 * Real.pi), g ϕ = ∫ ϕ in (0 : ℝ)..Real.pi, g ϕ := by
    have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
    simpa [h2pi, zero_add] using hg_pi.intervalIntegral_add_eq Real.pi 0
  have hshift : ∫ ϕ in (0 : ℝ)..Real.pi, g ϕ =
      ∫ ϕ in (-Real.pi / 2)..(Real.pi / 2), g ϕ := by
    have hhalf : -Real.pi / 2 + Real.pi = Real.pi / 2 := by ring
    simpa [hhalf, zero_add] using hg_pi.intervalIntegral_add_eq 0 (-Real.pi / 2)
  rw [hsecond, hshift]
  have hmain : ∫ ϕ in (-Real.pi / 2)..(Real.pi / 2), g ϕ = θ := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2),
      integral_Ioc_eq_integral_Ioo]
    have hcongr :
        ∫ ϕ in Set.Ioo (-Real.pi / 2) (Real.pi / 2), g ϕ =
        ∫ ϕ in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
          (Set.Ioo (-Real.pi / 2) (θ - Real.pi / 2)).indicator (fun _ => (1 : ℝ)) ϕ := by
      refine setIntegral_congr_fun measurableSet_Ioo (fun ϕ hϕ => ?_)
      have hcos_pos : 0 < Real.cos ϕ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hϕ.1], hϕ.2⟩
      have hiff : Real.cos ϕ * Real.cos (ϕ - θ) < 0 ↔ ϕ < θ - Real.pi / 2 := by
        rw [mul_neg_iff]
        constructor
        · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
          · by_contra hge
            push Not at hge
            have hnn : 0 ≤ Real.cos (ϕ - θ) :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [hϕ.2, hθ0]⟩
            linarith
          · linarith
        · intro hlt
          left
          refine ⟨hcos_pos, ?_⟩
          have hpos : 0 < Real.cos ((ϕ - θ) + Real.pi) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hϕ.1, hθpi], by linarith⟩
          rw [Real.cos_add_pi] at hpos
          linarith
      by_cases hlt : ϕ < θ - Real.pi / 2
      · have h1 : Real.cos ϕ * Real.cos (ϕ - θ) < 0 := hiff.mpr hlt
        have h2 : ϕ ∈ Set.Ioo (-Real.pi / 2) (θ - Real.pi / 2) := ⟨hϕ.1, hlt⟩
        simp [g, h1, h2]
      · have h1 : ¬ (Real.cos ϕ * Real.cos (ϕ - θ) < 0) := mt hiff.mp hlt
        have h2 : ϕ ∉ Set.Ioo (-Real.pi / 2) (θ - Real.pi / 2) := fun hm => hlt hm.2
        simp [g, h1, h2]
    rw [hcongr, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have hinter :
        Set.Ioo (-Real.pi / 2) (θ - Real.pi / 2) ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2) =
          Set.Ioo (-Real.pi / 2) (θ - Real.pi / 2) :=
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right (by linarith))
    rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  linarith

/-- Lemma 6.4(iii), part 1: Dihedral-angle spherical wedge measure.
For unit vectors `n₁, n₂` with `n₁ ≠ ±n₂`,
`σSphere {w : S2 | inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0} = ENNReal.ofReal (Real.arccos (inner ℝ n₁ n₂) / Real.pi)`. -/
theorem σSphere_dihedral_wedge {n₁ n₂ : R3} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hne : n₁ ≠ n₂) (hneg : n₁ ≠ -n₂) :
    σSphere {w : S2 | inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0} =
      ENNReal.ofReal (Real.arccos (inner ℝ n₁ n₂) / Real.pi) := by
  obtain ⟨hθ0, hθpi, Q, hQ0, hQ12, _⟩ := dihedral_orthonormal_frame hn₁ hn₂ hne hneg
  set θ : ℝ := Real.arccos (inner ℝ n₁ n₂)
  let W : Set S2 := {w : S2 | inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0}
  have hW_meas : MeasurableSet W := by
    have hcont : Continuous (fun w : S2 => inner ℝ n₁ w.1 * inner ℝ n₂ w.1) :=
      (continuous_const.inner continuous_subtype_val).mul
        (continuous_const.inner continuous_subtype_val)
    exact (isOpen_lt hcont continuous_const).measurableSet
  have htoReal : (σSphere W).toReal = θ / Real.pi := by
    have h1 : (σSphere W).toReal = ∫ w : S2, W.indicator (fun _ => (1 : ℝ)) w ∂σSphere := by
      rw [integral_indicator_const _ hW_meas, smul_eq_mul, mul_one, Measure.real]
    rw [h1, ← integral_comp_sphereMap Q]
    let g : S2 → ℝ := fun u => W.indicator (fun _ => (1 : ℝ)) (sphereMap Q u)
    have hg_int : Integrable g σSphere := by
      have hmeas : Measurable g :=
        (measurable_const.indicator hW_meas).comp (continuous_sphereMap Q).measurable
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun u => ?_))
      dsimp [g]
      by_cases hu : sphereMap Q u ∈ W
      · simp [Set.indicator_of_mem hu]
      · simp [Set.indicator_of_notMem hu]
    change ∫ u : S2, g u ∂σSphere = θ / Real.pi
    rw [integral_σSphere_eq_spherical hg_int]
    have hinner : ∀ ϕ : ℝ,
        ∫ ψ in (0 : ℝ)..Real.pi, g (sphericalPtS2 ψ ϕ) * Real.sin ψ =
        (if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) * 2 := by
      intro ϕ
      have hcongr :
          ∫ ψ in (0 : ℝ)..Real.pi, g (sphericalPtS2 ψ ϕ) * Real.sin ψ =
          ∫ ψ in (0 : ℝ)..Real.pi,
            (if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) * Real.sin ψ := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le,
          intervalIntegral.integral_of_le Real.pi_pos.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo (fun ψ hψ => ?_)
        have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
        have hn1_in : inner ℝ n₁ (Q (sphericalPt ψ ϕ)) = Real.sin ψ * Real.cos ϕ := by
          rw [← hQ0, Q.inner_map_map, inner_stdBasisVec, sphericalPt_zero]
        have hn2_in : inner ℝ n₂ (Q (sphericalPt ψ ϕ)) = Real.sin ψ * Real.cos (ϕ - θ) := by
          rw [← hQ12, Q.inner_map_map, inner_add_left, inner_smul_left, inner_smul_left,
            conj_trivial, conj_trivial, inner_stdBasisVec, inner_stdBasisVec,
            sphericalPt_zero, sphericalPt_one, Real.cos_sub]
          ring
        have hprod :
            inner ℝ n₁ (Q (sphericalPt ψ ϕ)) * inner ℝ n₂ (Q (sphericalPt ψ ϕ)) =
              Real.sin ψ ^ 2 * (Real.cos ϕ * Real.cos (ϕ - θ)) := by
          rw [hn1_in, hn2_in]; ring
        have hiff :
            sphereMap Q (sphericalPtS2 ψ ϕ) ∈ W ↔ Real.cos ϕ * Real.cos (ϕ - θ) < 0 := by
          simp only [W, Set.mem_ofPred_eq, sphereMap_coe, sphericalPtS2_coe, hprod]
          exact mul_neg_iff.trans (by
            have hsq_pos : 0 < Real.sin ψ ^ 2 := sq_pos_of_pos hsin_pos
            constructor
            · rintro (⟨_, h⟩ | ⟨h, _⟩)
              · exact h
              · linarith
            · intro h
              exact Or.inl ⟨hsq_pos, h⟩)
        dsimp [g]
        by_cases hc : Real.cos ϕ * Real.cos (ϕ - θ) < 0
        · simp [Set.indicator_of_mem (hiff.mpr hc), hc]
        · simp [Set.indicator_of_notMem (mt hiff.mp hc), hc]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_mul_const, integral_wedge_phi hθ0 hθpi]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    norm_num
  rw [← ENNReal.ofReal_toReal (measure_ne_top σSphere W), htoReal]

private lemma integrable_proj_norm_dihedral_wedge (n₁ n₂ d : R3) (Q : R3 ≃ₗᵢ[ℝ] R3) :
    Integrable
      (fun u : S2 =>
        if inner ℝ n₁ (sphereMap Q u).1 * inner ℝ n₂ (sphereMap Q u).1 < 0 then
          ‖piW (sphereMap Q u).1 d‖
        else 0) σSphere := by
  have hnorm_piW_eq : ∀ w : S2, ‖piW w.1 d‖ = Real.sqrt (‖d‖ ^ 2 - (inner ℝ w.1 d) ^ 2) := by
    intro w
    have hsq := norm_piW_sq (mem_sphere_zero_iff_norm.mp w.2) d
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hcont_norm : Continuous (fun w : S2 => ‖piW w.1 d‖) := by
    simp_rw [hnorm_piW_eq]
    exact Real.continuous_sqrt.comp
      (continuous_const.sub ((continuous_subtype_val.inner continuous_const).pow 2))
  have hW_meas : MeasurableSet {w : S2 | inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0} :=
    (isOpen_lt ((continuous_const.inner continuous_subtype_val).mul
      (continuous_const.inner continuous_subtype_val)) continuous_const).measurableSet
  let F : S2 → ℝ := fun w => if inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0 then ‖piW w.1 d‖ else 0
  have hmeas : Measurable (fun u : S2 => F (sphereMap Q u)) :=
    (hcont_norm.measurable.piecewise hW_meas measurable_const).comp
      (continuous_sphereMap Q).measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable ‖d‖
    (Filter.Eventually.of_forall (fun u => ?_))
  change ‖if inner ℝ n₁ (sphereMap Q u).1 * inner ℝ n₂ (sphereMap Q u).1 < 0 then
      ‖piW (sphereMap Q u).1 d‖ else 0‖ ≤ ‖d‖
  by_cases hlt : inner ℝ n₁ (sphereMap Q u).1 * inner ℝ n₂ (sphereMap Q u).1 < 0
  · rw [if_pos hlt, Real.norm_of_nonneg (norm_nonneg _)]
    have hsq := norm_piW_sq (mem_sphere_zero_iff_norm.mp (sphereMap Q u).2) d
    nlinarith [norm_nonneg (piW (sphereMap Q u).1 d), norm_nonneg d,
      sq_nonneg (inner ℝ (sphereMap Q u).1 d)]
  · rw [if_neg hlt, norm_zero]
    exact norm_nonneg d

/-- Lemma 6.4(iii), part 2: Dihedral-angle projected norm integral.
For unit vectors `n₁, n₂` with `n₁ ≠ ±n₂`, and `d` orthogonal to both `n₁` and `n₂`,
`∫ w : S2, (if inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0 then ‖piW w.1 d‖ else 0) ∂σSphere = (1 / 4) * ‖d‖ * Real.arccos (inner ℝ n₁ n₂)`. -/
theorem integral_proj_norm_dihedral_wedge {n₁ n₂ d : R3} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hne : n₁ ≠ n₂) (hneg : n₁ ≠ -n₂) (hd₁ : inner ℝ n₁ d = 0) (hd₂ : inner ℝ n₂ d = 0) :
    ∫ w : S2,
      (if inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0 then ‖piW w.1 d‖ else 0) ∂σSphere =
      (1 / 4) * ‖d‖ * Real.arccos (inner ℝ n₁ n₂) := by
  obtain ⟨hθ0, hθpi, Q, hQ0, hQ12, hd_span⟩ := dihedral_orthonormal_frame hn₁ hn₂ hne hneg
  set θ : ℝ := Real.arccos (inner ℝ n₁ n₂)
  let f₃ : R3 := Q (stdBasisVec 2)
  have hf₃_norm : ‖f₃‖ = 1 := by simp [f₃, norm_stdBasisVec]
  have hd_eq : d = inner ℝ f₃ d • f₃ := hd_span d hd₁ hd₂
  have hd_norm : ‖d‖ = |inner ℝ f₃ d| := by
    conv_lhs => rw [hd_eq]
    rw [norm_smul, Real.norm_eq_abs, hf₃_norm, mul_one]
  let F : S2 → ℝ := fun w => if inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0 then ‖piW w.1 d‖ else 0
  change ∫ w : S2, F w ∂σSphere = (1 / 4) * ‖d‖ * θ
  rw [← integral_comp_sphereMap Q]
  have hF_int : Integrable (fun u : S2 => F (sphereMap Q u)) σSphere :=
    integrable_proj_norm_dihedral_wedge n₁ n₂ d Q
  rw [integral_σSphere_eq_spherical hF_int]
  have hinner : ∀ ϕ : ℝ,
      ∫ ψ in (0 : ℝ)..Real.pi, F (sphereMap Q (sphericalPtS2 ψ ϕ)) * Real.sin ψ =
      (if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) * (‖d‖ * (Real.pi / 2)) := by
    intro ϕ
    have hcongr :
        ∫ ψ in (0 : ℝ)..Real.pi, F (sphereMap Q (sphericalPtS2 ψ ϕ)) * Real.sin ψ =
        ∫ ψ in (0 : ℝ)..Real.pi,
          ((if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) * ‖d‖) * Real.sin ψ ^ 2 := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun ψ hψ => ?_)
      have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
      have hn1_in : inner ℝ n₁ (Q (sphericalPt ψ ϕ)) = Real.sin ψ * Real.cos ϕ := by
        rw [← hQ0, Q.inner_map_map, inner_stdBasisVec, sphericalPt_zero]
      have hn2_in : inner ℝ n₂ (Q (sphericalPt ψ ϕ)) = Real.sin ψ * Real.cos (ϕ - θ) := by
        rw [← hQ12, Q.inner_map_map, inner_add_left, inner_smul_left, inner_smul_left,
          conj_trivial, conj_trivial, inner_stdBasisVec, inner_stdBasisVec,
          sphericalPt_zero, sphericalPt_one, Real.cos_sub]
        ring
      have hprod :
          inner ℝ n₁ (Q (sphericalPt ψ ϕ)) * inner ℝ n₂ (Q (sphericalPt ψ ϕ)) =
            Real.sin ψ ^ 2 * (Real.cos ϕ * Real.cos (ϕ - θ)) := by
        rw [hn1_in, hn2_in]; ring
      have hiff :
          inner ℝ n₁ (Q (sphericalPt ψ ϕ)) * inner ℝ n₂ (Q (sphericalPt ψ ϕ)) < 0 ↔
            Real.cos ϕ * Real.cos (ϕ - θ) < 0 := by
        rw [hprod, mul_neg_iff]
        have hsq_pos : 0 < Real.sin ψ ^ 2 := sq_pos_of_pos hsin_pos
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact h
          · linarith
        · intro h
          exact Or.inl ⟨hsq_pos, h⟩
      have hpiW_norm : ‖piW (Q (sphericalPt ψ ϕ)) d‖ = ‖d‖ * Real.sin ψ := by
        have hQnorm : ‖Q (sphericalPt ψ ϕ)‖ = 1 := by
          rw [Q.norm_map, norm_sphericalPt]
        have hsq := norm_piW_sq hQnorm d
        have hin : inner ℝ (Q (sphericalPt ψ ϕ)) d = inner ℝ f₃ d * Real.cos ψ := by
          conv_lhs => rw [hd_eq]
          rw [inner_smul_right]
          have h1 : inner ℝ (Q (sphericalPt ψ ϕ)) f₃ = Real.cos ψ := by
            dsimp [f₃]
            rw [Q.inner_map_map, inner_stdBasisVec_right, sphericalPt_two]
          rw [h1]
        rw [hin, hd_norm, sq_abs] at hsq
        have hsq2 : ‖piW (Q (sphericalPt ψ ϕ)) d‖ ^ 2 = (‖d‖ * Real.sin ψ) ^ 2 := by
          rw [hd_norm, mul_pow, sq_abs]
          nlinarith [Real.sin_sq_add_cos_sq ψ]
        have hnn1 : 0 ≤ ‖piW (Q (sphericalPt ψ ϕ)) d‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖d‖ * Real.sin ψ := mul_nonneg (norm_nonneg _) hsin_pos.le
        nlinarith
      change (if inner ℝ n₁ (sphereMap Q (sphericalPtS2 ψ ϕ)).1 *
          inner ℝ n₂ (sphereMap Q (sphericalPtS2 ψ ϕ)).1 < 0 then
          ‖piW (sphereMap Q (sphericalPtS2 ψ ϕ)).1 d‖ else 0) * Real.sin ψ =
        ((if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) * ‖d‖) * Real.sin ψ ^ 2
      have hiff' :
          inner ℝ n₁ (sphereMap Q (sphericalPtS2 ψ ϕ)).1 *
            inner ℝ n₂ (sphereMap Q (sphericalPtS2 ψ ϕ)).1 < 0 ↔
          Real.cos ϕ * Real.cos (ϕ - θ) < 0 := hiff
      by_cases hc : Real.cos ϕ * Real.cos (ϕ - θ) < 0
      · rw [if_pos (hiff'.mpr hc), if_pos hc]
        change ‖piW (Q (sphericalPt ψ ϕ)) d‖ * Real.sin ψ = _
        rw [hpiW_norm]
        ring
      · rw [if_neg (mt hiff'.mp hc), if_neg hc]
        ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_sq]
    simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_zero, zero_add]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_wedge_phi hθ0 hθpi]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

end

end Hadwiger3D
end

section
open Set Metric
open scoped Topology

namespace Hadwiger3D

noncomputable section

/-- Characterization of the interior of an irredundant polytope via strict inequalities. -/
lemma IrredundantPolytope.mem_interior_iff (P : IrredundantPolytope) (x : R3) :
    x ∈ interior P.carrier ↔ ∀ i : Fin P.M, inner ℝ (P.n i) x < P.b i := by
  constructor
  · intro hx i
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    rcases hx with ⟨r, hr, hball⟩
    have hy : x + (r / 2) • P.n i ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by linarith), P.hn i, mul_one]
      linarith
    have hmem : x + (r / 2) • P.n i ∈ P.carrier := hball hy
    have hi := hmem i
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, P.hn i] at hi
    linarith
  · intro hlt
    have hopen : IsOpen {y : R3 | ∀ i : Fin P.M, inner ℝ (P.n i) y < P.b i} := by
      have heq : {y : R3 | ∀ i : Fin P.M, inner ℝ (P.n i) y < P.b i} =
          ⋂ i : Fin P.M, {y : R3 | inner ℝ (P.n i) y < P.b i} := by
        ext y; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hsub : {y : R3 | ∀ i : Fin P.M, inner ℝ (P.n i) y < P.b i} ⊆ P.carrier := by
      intro y hy i
      exact le_of_lt (hy i)
    exact interior_maximal hsub hopen hlt

/-- `0` lies in the interior of any irredundant polytope. -/
lemma IrredundantPolytope.zero_mem_interior (P : IrredundantPolytope) :
    (0 : R3) ∈ interior P.carrier := by
  rw [P.mem_interior_iff]
  intro i
  rw [inner_zero_right]
  exact P.hb i

/-- The carrier of an irredundant polytope is a convex body. -/
lemma IrredundantPolytope.carrier_isConvexBody (P : IrredundantPolytope) :
    IsConvexBody P.carrier := by
  refine ⟨P.compact, ?_, ⟨0, P.zero_mem_interior⟩⟩
  intro x hx y hy a b ha hb hab i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc a * inner ℝ (P.n i) x + b * inner ℝ (P.n i) y
      ≤ a * P.b i + b * P.b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = (a + b) * P.b i := by ring
    _ = P.b i := by rw [hab, one_mul]

/-- Characterization of the frontier of an irredundant polytope. -/
lemma IrredundantPolytope.mem_frontier_iff (P : IrredundantPolytope) (x : R3) :
    x ∈ frontier P.carrier ↔ x ∈ P.carrier ∧ ∃ i : Fin P.M, inner ℝ (P.n i) x = P.b i := by
  have hcl : IsClosed P.carrier := P.compact.isClosed
  rw [frontier, hcl.closure_eq, mem_sdiff, P.mem_interior_iff]
  constructor
  · rintro ⟨hx, hnot⟩
    push Not at hnot
    rcases hnot with ⟨i, hi⟩
    exact ⟨hx, i, le_antisymm (hx i) hi⟩
  · rintro ⟨hx, i, hi⟩
    refine ⟨hx, ?_⟩
    push Not
    exact ⟨i, le_of_eq hi.symm⟩

/-- Strict separation of a compact convex set `K` from a point `y ∉ K` in `ℝ³` by a unit normal. -/
private lemma exists_unit_strict_sep {K : Set R3} (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (hKne : K.Nonempty) {y : R3} (hy : y ∉ K) :
    ∃ (n : R3) (b : ℝ), ‖n‖ = 1 ∧ (∀ x ∈ K, inner ℝ n x < b) ∧ b < inner ℝ n y := by
  obtain ⟨f, u, hfu, huy⟩ := geometric_hahn_banach_closed_point hKconv hKc hy
  let v : R3 := (InnerProductSpace.toDual ℝ R3).symm f
  have hfv : ∀ z : R3, f z = inner ℝ v z := fun z => by
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := R3) (y := f) (x := z)
    exact this.symm
  have hv_ne : v ≠ 0 := by
    intro hv0
    rcases hKne with ⟨x₀, hx₀⟩
    have h1 : f y = 0 := by rw [hfv, hv0, inner_zero_left]
    have h2 : f x₀ = 0 := by rw [hfv, hv0, inner_zero_left]
    linarith [hfu x₀ hx₀]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ‖v‖⁻¹ * u, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  · intro x hx
    rw [inner_smul_left, RCLike.conj_to_real, ← hfv x]
    exact mul_lt_mul_of_pos_left (hfu x hx) (inv_pos.mpr hv_pos)
  · rw [inner_smul_left, RCLike.conj_to_real, ← hfv y]
    exact mul_lt_mul_of_pos_left huy (inv_pos.mpr hv_pos)

/-- An intersection of at most 3 closed halfspaces containing `0` in its interior cannot be bounded. -/
private lemma four_le_of_compact_halfspaces {m : ℕ} (n : Fin m → R3) (b : Fin m → ℝ)
    (hb : ∀ i, 0 < b i) (hcomp : IsCompact {x : R3 | ∀ i, inner ℝ (n i) x ≤ b i}) :
    4 ≤ m := by
  by_contra hlt
  push Not at hlt
  let L : R3 →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x i => inner ℝ (n i) x
      map_add' := fun x y => by ext i; exact inner_add_right _ _ _
      map_smul' := fun r x => by ext i; exact inner_smul_right _ _ _ }
  have hex : ∃ v : R3, v ≠ 0 ∧ ∀ i : Fin m, inner ℝ (n i) v ≤ 0 := by
    by_cases hinj : Function.Injective L
    · have hle : Module.finrank ℝ R3 ≤ Module.finrank ℝ (Fin m → ℝ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
      rw [finrank_euclideanSpace_fin, Module.finrank_pi] at hle
      simp only [Fintype.card_fin] at hle
      have hm3 : m = 3 := by omega
      have hsurj : Function.Surjective L := by
        rw [← LinearMap.range_eq_top]
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin, Module.finrank_pi]
        simp [hm3]
      obtain ⟨v, hv⟩ := hsurj (fun _ => -1)
      have hv0 : v ≠ 0 := by
        intro h
        have h0 : L v ⟨0, by omega⟩ = -1 := congrFun hv ⟨0, by omega⟩
        rw [h, map_zero] at h0
        norm_num at h0
      refine ⟨v, hv0, fun i => ?_⟩
      have hi : L v i = -1 := congrFun hv i
      change inner ℝ (n i) v = -1 at hi
      linarith
    · rw [← LinearMap.ker_eq_bot] at hinj
      rw [← ne_eq, Submodule.ne_bot_iff] at hinj
      rcases hinj with ⟨v, hvker, hv0⟩
      refine ⟨v, hv0, fun i => ?_⟩
      have hi : L v i = 0 := congrFun hvker i
      change inner ℝ (n i) v = 0 at hi
      linarith
  rcases hex with ⟨v, hv0, hvle⟩
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : R3)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := (max R 0 + 1) / ‖v‖
  have htpos : 0 < t := div_pos (by positivity) hvpos
  have hmem : t • v ∈ {x : R3 | ∀ i, inner ℝ (n i) x ≤ b i} := by
    intro i
    rw [inner_smul_right]
    have h1 : t * inner ℝ (n i) v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htpos.le (hvle i)
    linarith [hb i]
  have hnorm : ‖t • v‖ ≤ R := by
    have := hR hmem
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  rw [norm_smul, Real.norm_of_nonneg htpos.le] at hnorm
  have heq : t * ‖v‖ = max R 0 + 1 := div_mul_cancel₀ _ hvpos.ne'
  linarith [le_max_left R 0]

/-- Prune a finite compact halfspace intersection to an irredundant polytope with identical carrier. -/
private lemma prune_to_irredundant :
    ∀ (m : ℕ) (n : Fin m → R3) (_ : ∀ i, ‖n i‖ = 1) (b : Fin m → ℝ) (_ : ∀ i, 0 < b i),
      IsCompact {x : R3 | ∀ i, inner ℝ (n i) x ≤ b i} →
      ∃ P : IrredundantPolytope, P.carrier = {x : R3 | ∀ i, inner ℝ (n i) x ≤ b i} := by
  intro m
  induction m with
  | zero =>
    intro n _ b hb hcomp
    exfalso
    have := four_le_of_compact_halfspaces n b hb hcomp
    omega
  | succ m ih =>
    intro n hn b hb hcomp
    by_cases hirr : ∀ i : Fin (m + 1),
        ∃ x : R3, (∀ j, j ≠ i → inner ℝ (n j) x ≤ b j) ∧ b i < inner ℝ (n i) x
    · refine ⟨⟨m + 1, four_le_of_compact_halfspaces n b hb hcomp, n, hn, b, hb, hcomp, hirr⟩,
        rfl⟩
    · push Not at hirr
      rcases hirr with ⟨i₀, hi₀⟩
      let n' : Fin m → R3 := fun j => n (i₀.succAbove j)
      let b' : Fin m → ℝ := fun j => b (i₀.succAbove j)
      have heq : {x : R3 | ∀ j : Fin m, inner ℝ (n' j) x ≤ b' j} =
          {x : R3 | ∀ i : Fin (m + 1), inner ℝ (n i) x ≤ b i} := by
        ext x
        constructor
        · intro hx i
          by_cases h : i = i₀
          · subst h
            exact hi₀ x fun j hj => by
              obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
              exact hx k
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
            exact hx k
        · intro hx j
          exact hx (i₀.succAbove j)
      have hcomp' : IsCompact {x : R3 | ∀ j : Fin m, inner ℝ (n' j) x ≤ b' j} := by
        rwa [heq]
      obtain ⟨P, hP⟩ := ih n' (fun j => hn _) b' (fun j => hb _) hcomp'
      exact ⟨P, hP.trans heq⟩

/-- Lemma 6.2 (Outer polytope approximation): for every convex body `K ⊂ ℝ³` with `0 ∈ int(K)` and
`ε > 0`, there exists an irredundant polytope `P` with `K ⊆ P.carrier` and
`∀ x ∈ P.carrier, (1 + ε)⁻¹ • x ∈ K`. -/
theorem exists_outer_irredundant_polytope {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : IrredundantPolytope, K ⊆ P.carrier ∧ ∀ x ∈ P.carrier, (1 + ε)⁻¹ • x ∈ K := by
  have h1ε : 0 < 1 + ε := by linarith
  let K' : Set R3 := (fun x : R3 => (1 + ε) • x) '' K
  have hK'comp : IsCompact K' := hK.1.image (continuous_const_smul (1 + ε))
  have hK'closed : IsClosed K' := hK'comp.isClosed
  have hK'conv : Convex ℝ K' := hK.2.1.smul (1 + ε)
  -- Step 1: `K ⊆ interior K'`
  have hK_sub_int : K ⊆ interior K' := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
    rcases h0 with ⟨δ, hδ, hball⟩
    intro x hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨ε * δ, mul_pos hε hδ, ?_⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hz : ε⁻¹ • (y - x) ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      calc ε⁻¹ * ‖y - x‖ < ε⁻¹ * (ε * δ) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hε)
        _ = δ := by field_simp
    have hconv : (1 + ε)⁻¹ • x + (ε / (1 + ε)) • (ε⁻¹ • (y - x)) ∈ K := by
      refine hK.2.1 hx hz (inv_nonneg.mpr h1ε.le) (div_nonneg hε.le h1ε.le) ?_
      field_simp
    refine ⟨(1 + ε)⁻¹ • x + (ε / (1 + ε)) • (ε⁻¹ • (y - x)), hconv, ?_⟩
    dsimp only
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    have h1 : (1 + ε) * (1 + ε)⁻¹ = 1 := mul_inv_cancel₀ h1ε.ne'
    have h2 : (1 + ε) * (ε / (1 + ε)) * ε⁻¹ = 1 := by field_simp
    rw [h1, h2, one_smul, one_smul, add_sub_cancel]
  have h0K : (0 : R3) ∈ K := interior_subset h0
  have h0K'_int : (0 : R3) ∈ interior K' := hK_sub_int h0K
  -- Step 2: Cover `frontier K'` by open halfspaces separating `y ∈ frontier K'` from `K`
  have hfr_comp : IsCompact (frontier K') := hK'comp.of_isClosed_subset isClosed_frontier
    (by rw [frontier, hK'closed.closure_eq]; exact sdiff_subset)
  have hsep : ∀ y ∈ frontier K', ∃ (n : R3) (b : ℝ),
      ‖n‖ = 1 ∧ 0 < b ∧ (∀ x ∈ K, inner ℝ n x < b) ∧ b < inner ℝ n y := by
    intro y hy
    have hy_notK : y ∉ K := fun h => hy.2 (hK_sub_int h)
    obtain ⟨n, b, hn, hKb, hby⟩ := exists_unit_strict_sep hK.1.isClosed hK.2.1 ⟨0, h0K⟩ hy_notK
    have hbpos : 0 < b := by
      have := hKb 0 h0K
      rwa [inner_zero_right] at this
    exact ⟨n, b, hn, hbpos, hKb, hby⟩
  choose nf bf hnf hbf hKbf hbyf using fun y : frontier K' => hsep y.1 y.2
  have hcover : frontier K' ⊆ ⋃ y : frontier K', {z : R3 | bf y < inner ℝ (nf y) z} := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hbyf ⟨y, hy⟩⟩
  have hopen : ∀ y : frontier K', IsOpen {z : R3 | bf y < inner ℝ (nf y) z} := fun y =>
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  obtain ⟨s, hs⟩ := hfr_comp.elim_finite_subcover _ hopen hcover
  -- Reindex the finite subcover `s` by `Fin s.card`
  let e : Fin s.card ≃ s := s.equivFin.symm
  let n0 : Fin s.card → R3 := fun i => nf (e i).1
  let b0 : Fin s.card → ℝ := fun i => bf (e i).1
  have hn0 : ∀ i, ‖n0 i‖ = 1 := fun i => hnf (e i).1
  have hb0 : ∀ i, 0 < b0 i := fun i => hbf (e i).1
  let Q : Set R3 := {z : R3 | ∀ i : Fin s.card, inner ℝ (n0 i) z ≤ b0 i}
  have hK_sub_Q : K ⊆ Q := fun x hx i => le_of_lt (hKbf (e i).1 x hx)
  -- Step 3: Show `Q ⊆ K'`
  have hQ_sub_K' : Q ⊆ K' := by
    intro z hz
    by_contra hz_not
    let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ t • z ∈ K'}
    have h0T : (0 : ℝ) ∈ T := ⟨le_refl 0, zero_le_one, by simpa using interior_subset h0K'_int⟩
    have hTbdd : BddAbove T := ⟨1, fun t ht => ht.2.1⟩
    let tstar : ℝ := sSup T
    have htstar_pos : 0 < tstar := by
      have h0K' : (0 : R3) ∈ K' := interior_subset h0K'_int
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0K'_int
      rcases h0K'_int with ⟨r, hr, hbr⟩
      have hz0 : z ≠ 0 := by
        intro h0z; rw [h0z] at hz_not; exact hz_not h0K'
      let t₁ : ℝ := min (1 / 2) (r / (2 * ‖z‖))
      have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (div_pos hr (by positivity))
      have ht₁_mem : t₁ ∈ T := by
        refine ⟨ht₁_pos.le, le_trans (min_le_left _ _) (by norm_num), hbr ?_⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht₁_pos.le]
        have hle : t₁ ≤ r / (2 * ‖z‖) := min_le_right _ _
        have hmul : t₁ * ‖z‖ ≤ r / 2 := by
          calc t₁ * ‖z‖ ≤ (r / (2 * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg z)
            _ = r / 2 := by field_simp
        linarith
      exact lt_of_lt_of_le ht₁_pos (le_csSup hTbdd ht₁_mem)
    have htstar_le1 : tstar ≤ 1 := csSup_le ⟨0, h0T⟩ (fun t ht => ht.2.1)
    have htstar_mem_K' : tstar • z ∈ K' := by
      have hTclosed : IsClosed T := by
        have h1 : IsClosed {t : ℝ | 0 ≤ t ∧ t ≤ 1} := isClosed_Icc
        have h2 : IsClosed {t : ℝ | t • z ∈ K'} := hK'closed.preimage (continuous_id.smul continuous_const)
        convert h1.inter h2 using 1
        ext t; simp [T, and_assoc]
      have hmemT : tstar ∈ T := hTclosed.csSup_mem ⟨0, h0T⟩ hTbdd
      exact hmemT.2.2
    have htstar_lt1 : tstar < 1 := by
      refine lt_of_le_of_ne htstar_le1 ?_
      intro h1
      rw [h1, one_smul] at htstar_mem_K'
      exact hz_not htstar_mem_K'
    have htstar_fr : tstar • z ∈ frontier K' := by
      rw [frontier, hK'closed.closure_eq]
      refine ⟨htstar_mem_K', ?_⟩
      intro hint
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
      rcases hint with ⟨r, hr, hbr⟩
      have hz0 : z ≠ 0 := by
        intro h0z; rw [h0z] at hz_not; exact hz_not (interior_subset h0K'_int)
      let δ : ℝ := min ((1 - tstar) / 2) (r / (2 * ‖z‖))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hr (by positivity))
      have hmemT : tstar + δ ∈ T := by
        refine ⟨by linarith, by linarith [min_le_left ((1 - tstar) / 2) (r / (2 * ‖z‖))], hbr ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, add_smul, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ_pos.le]
        have hle : δ ≤ r / (2 * ‖z‖) := min_le_right _ _
        have hmul : δ * ‖z‖ ≤ r / 2 := by
          calc δ * ‖z‖ ≤ (r / (2 * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg z)
            _ = r / 2 := by field_simp
        linarith
      linarith [le_csSup hTbdd hmemT]
    have hcov := hs htstar_fr
    simp only [mem_iUnion, exists_prop] at hcov
    rcases hcov with ⟨y, hys, hygt⟩
    let i : Fin s.card := e.symm ⟨y, hys⟩
    have hi_eq : e i = ⟨y, hys⟩ := e.apply_symm_apply ⟨y, hys⟩
    have hgt : b0 i < inner ℝ (n0 i) (tstar • z) := by
      simpa [b0, n0, hi_eq] using hygt
    rw [inner_smul_right] at hgt
    have hle := hz i
    have hbpos := hb0 i
    nlinarith
  -- Step 4: `Q` is compact, so prune to an irredundant polytope `P`
  have hQclosed : IsClosed Q := by
    have heq : Q = ⋂ i : Fin s.card, {z : R3 | inner ℝ (n0 i) z ≤ b0 i} := by
      ext z; simp [Q]
    rw [heq]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hQcomp : IsCompact Q := hK'comp.of_isClosed_subset hQclosed hQ_sub_K'
  obtain ⟨P, hPeq⟩ := prune_to_irredundant s.card n0 hn0 b0 hb0 hQcomp
  refine ⟨P, ?_, ?_⟩
  · rwa [hPeq]
  · intro x hx
    rw [hPeq] at hx
    rcases hQ_sub_K' hx with ⟨w, hwK, rfl⟩
    rwa [smul_smul, inv_mul_cancel₀ h1ε.ne', one_smul]

end

end Hadwiger3D
end

section
open Set Metric
open scoped Topology

namespace Hadwiger3D

noncomputable section

/-- Set of active facet indices at `x ∈ ℝ³`. -/
def IrredundantPolytope.activeSet (P : IrredundantPolytope) (x : R3) : Finset (Fin P.M) :=
  Finset.univ.filter (fun i => inner ℝ (P.n i) x = P.b i)

lemma IrredundantPolytope.mem_activeSet (P : IrredundantPolytope) (x : R3) (i : Fin P.M) :
    i ∈ P.activeSet x ↔ inner ℝ (P.n i) x = P.b i := by
  simp [IrredundantPolytope.activeSet]

/-- Vertices `V(P) = {x ∈ P | |I(x)| ≥ 3}` of an irredundant polytope. -/
def IrredundantPolytope.vertices (P : IrredundantPolytope) : Set R3 :=
  {x ∈ P.carrier | 3 ≤ (P.activeSet x).card}

/-- By irredundancy, the facet unit normals `P.n i` are pairwise distinct. -/
lemma IrredundantPolytope.n_injective (P : IrredundantPolytope) : Function.Injective P.n := by
  intro i j hij
  by_contra hne
  rcases le_total (P.b i) (P.b j) with hle | hle
  · obtain ⟨x, hx, hgt⟩ := P.irredundant j
    have hxi := hx i hne
    rw [hij] at hxi
    linarith
  · obtain ⟨x, hx, hgt⟩ := P.irredundant i
    have hxj := hx j (Ne.symm hne)
    rw [← hij] at hxj
    linarith

/-- Antipodal facet hyperplanes have empty intersection since `b_i + b_j > 0`. -/
lemma IrredundantPolytope.n_ne_neg_of_nonempty_edgeSegment (P : IrredundantPolytope)
    {i j : Fin P.M} (hne : (P.edgeSegment i j).Nonempty) :
    P.n i ≠ -P.n j := by
  intro hneg
  rcases hne with ⟨x, _, hxi, hxj⟩
  have h0 : inner ℝ (P.n i) x + inner ℝ (P.n j) x = 0 := by
    rw [hneg, inner_neg_left]; ring
  linarith [P.hb i, P.hb j]

/-- For distinct facets meeting in `P`, `|⟨n_i, n_j⟩| < 1`. -/
lemma IrredundantPolytope.abs_inner_lt_one_of_nonempty_edgeSegment (P : IrredundantPolytope)
    {i j : Fin P.M} (hij : i ≠ j) (hne : (P.edgeSegment i j).Nonempty) :
    |inner ℝ (P.n i) (P.n j)| < 1 := by
  have h1 : P.n i ≠ P.n j := fun h => hij (P.n_injective h)
  have h2 : P.n i ≠ -P.n j := P.n_ne_neg_of_nonempty_edgeSegment hne
  have hsub : 0 < ‖P.n i - P.n j‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr h1)
  have hadd : 0 < ‖P.n i + P.n j‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
    intro h0; exact h2 (eq_neg_of_add_eq_zero_left h0)
  rw [norm_sub_sq_real, P.hn i, P.hn j] at hsub
  rw [norm_add_sq_real, P.hn i, P.hn j] at hadd
  rw [abs_lt]
  constructor <;> linarith

/-- The dihedral angle `θ(e) = arccos ⟨n_i, n_j⟩` lies in `(0, π)` for any intersecting distinct facets. -/
lemma IrredundantPolytope.dihedralAngle_pos_and_lt_pi (P : IrredundantPolytope)
    {i j : Fin P.M} (hij : i ≠ j) (hne : (P.edgeSegment i j).Nonempty) :
    0 < P.dihedralAngle i j ∧ P.dihedralAngle i j < Real.pi := by
  have habs := P.abs_inner_lt_one_of_nonempty_edgeSegment hij hne
  rw [abs_lt] at habs
  refine ⟨Real.arccos_pos.mpr habs.2, ?_⟩
  refine lt_of_le_of_ne (Real.arccos_le_pi _) fun heq => ?_
  have hcos := congrArg Real.cos heq
  dsimp only [IrredundantPolytope.dihedralAngle] at hcos
  rw [Real.cos_arccos habs.1.le habs.2.le, Real.cos_pi] at hcos
  linarith

/-- Helper: given 3 pairwise distinct real numbers indexed by 3 elements of a finset, we can order
them strictly `t k₁ < t k₃ < t k₂`. -/
private lemma exists_triple_ordered {α : Type*} {s : Finset α} (hs : 3 ≤ s.card)
    {t : α → ℝ} (ht : Set.InjOn t s) :
    ∃ k₁ ∈ s, ∃ k₂ ∈ s, ∃ k₃ ∈ s, k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧ t k₁ < t k₃ ∧ t k₃ < t k₂ := by
  have hlt : 2 < s.card := by omega
  rw [Finset.two_lt_card] at hlt
  rcases hlt with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  have htab : t a ≠ t b := fun h => hab (ht ha hb h)
  have htac : t a ≠ t c := fun h => hac (ht ha hc h)
  have htbc : t b ≠ t c := fun h => hbc (ht hb hc h)
  rcases lt_or_gt_of_ne htab with h1 | h1
  · rcases lt_or_gt_of_ne htbc with h2 | h2
    · exact ⟨a, ha, c, hc, b, hb, hab, hbc.symm, h1, h2⟩
    · rcases lt_or_gt_of_ne htac with h3 | h3
      · exact ⟨a, ha, b, hb, c, hc, hac, hbc, h3, h2⟩
      · exact ⟨c, hc, b, hb, a, ha, hac.symm, hab.symm, h3, h1⟩
  · rcases lt_or_gt_of_ne htac with h2 | h2
    · exact ⟨b, hb, c, hc, a, ha, hab.symm, hac.symm, h1, h2⟩
    · rcases lt_or_gt_of_ne htbc with h3 | h3
      · exact ⟨b, hb, a, ha, c, hc, hbc, hac, h3, h2⟩
      · exact ⟨c, hc, a, ha, b, hb, hbc.symm, hab, h3, h1⟩

/-- Helper: orthonormal triple in `ℝ³` expands every vector orthogonal to the first basis vector. -/
private lemma expand_of_orthonormal_triple {v₀ u₁ u₂ z : R3}
    (hv₀ : ‖v₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (h01 : inner ℝ v₀ u₁ = 0) (h02 : inner ℝ v₀ u₂ = 0) (h12 : inner ℝ u₁ u₂ = 0)
    (hz : inner ℝ z v₀ = 0) :
    z = inner ℝ z u₁ • u₁ + inner ℝ z u₂ • u₂ := by
  let f : Fin 3 → R3 := ![v₀, u₁, u₂]
  have horth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, hv₀, hu₁, hu₂, h01, h02, h12, real_inner_comm]
  have hli : LinearIndependent ℝ f := horth.linearIndependent
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  let r : R3 := z - inner ℝ z u₁ • u₁ - inner ℝ z u₂ • u₂
  have hr_orth : ∀ i : Fin 3, inner ℝ r (f i) = 0 := by
    intro i
    fin_cases i
    · change inner ℝ r v₀ = 0
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hz]
      rw [real_inner_comm v₀ u₁, h01, real_inner_comm v₀ u₂, h02]; ring
    · change inner ℝ r u₁ = 0
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hu₁]
      rw [real_inner_comm u₁ u₂, h12]; ring
    · change inner ℝ r u₂ = 0
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hu₂, h12]
      ring
  have hr_mem : r ∈ (Submodule.span ℝ (Set.range f))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      rw [real_inner_comm]
      exact hr_orth i
    | zero => exact inner_zero_left r
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hr_mem
  have : z - (inner ℝ z u₁ • u₁ + inner ℝ z u₂ • u₂) = 0 := by
    rw [sub_add_eq_sub_sub]; exact hr_mem
  exact sub_eq_zero.mp this

/-- If `x ∈ P` has `|I(x)| ≥ 3`, then the active facet normals span `ℝ³`. -/
lemma IrredundantPolytope.span_activeSet_eq_top (P : IrredundantPolytope) {x : R3}
    (_hx : x ∈ P.carrier) (hcard : 3 ≤ (P.activeSet x).card) :
    Submodule.span ℝ (P.n '' (P.activeSet x : Set (Fin P.M))) = ⊤ := by
  by_contra hne
  let S : Submodule ℝ R3 := Submodule.span ℝ (P.n '' (P.activeSet x : Set (Fin P.M)))
  have hSorth : Sᗮ ≠ ⊥ := by
    intro hbot
    apply hne
    have := Submodule.finrank_add_finrank_orthogonal S
    rw [hbot, finrank_bot, add_zero] at this
    exact Submodule.eq_top_of_finrank_eq this
  rw [Submodule.ne_bot_iff] at hSorth
  rcases hSorth with ⟨v, hvS, hv0⟩
  let v₀ : R3 := ‖v‖⁻¹ • v
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
  have hv₀_orth : ∀ i ∈ P.activeSet x, inner ℝ (P.n i) v₀ = 0 := by
    intro i hi
    have hmem : P.n i ∈ S := Submodule.subset_span ⟨i, hi, rfl⟩
    have hv_inner : inner ℝ (P.n i) v = 0 := (Submodule.mem_orthogonal S v).mp hvS (P.n i) hmem
    rw [inner_smul_right, hv_inner, mul_zero]
  -- Project `x` orthogonally to `v₀`
  let x' : R3 := x - inner ℝ v₀ x • v₀
  have hx'_orth : inner ℝ x' v₀ = 0 := by
    simp only [x', inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hv₀_norm, one_pow, mul_one, real_inner_comm x v₀, sub_self]
  have hx'_inner : ∀ i ∈ P.activeSet x, inner ℝ (P.n i) x' = P.b i := by
    intro i hi
    simp only [x', inner_sub_right, inner_smul_right, hv₀_orth i hi, mul_zero, sub_zero]
    exact (P.mem_activeSet x i).mp hi
  have hx'_ne : x' ≠ 0 := by
    intro h0
    have hne_s : (P.activeSet x).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne_s with ⟨i₀, hi₀⟩
    have := hx'_inner i₀ hi₀
    rw [h0, inner_zero_right] at this
    linarith [P.hb i₀]
  let u₁ : R3 := ‖x'‖⁻¹ • x'
  have hx'_pos : 0 < ‖x'‖ := norm_pos_iff.mpr hx'_ne
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx'_pos.le), inv_mul_cancel₀ hx'_pos.ne']
  have h01 : inner ℝ v₀ u₁ = 0 := by
    rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real, hx'_orth, mul_zero]
  -- Pick unit vector `u₂` orthogonal to `v₀` and `u₁`
  let W : Submodule ℝ R3 := Submodule.span ℝ ({v₀, u₁} : Set R3)
  have hWorth : Wᗮ ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hsum
    have hle : Module.finrank ℝ W ≤ 2 := by
      have hcardW : ({v₀, u₁} : Finset R3).card ≤ 2 := Finset.card_le_two
      have hspan_eq : W = Submodule.span ℝ (({v₀, u₁} : Finset R3) : Set R3) := by
        simp [W]
      rw [hspan_eq]
      exact (finrank_span_le_card _).trans (by simpa using hcardW)
    omega
  rw [Submodule.ne_bot_iff] at hWorth
  rcases hWorth with ⟨w, hwW, hw0⟩
  let u₂ : R3 := ‖w‖⁻¹ • w
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le), inv_mul_cancel₀ hwpos.ne']
  have h02 : inner ℝ v₀ u₂ = 0 := by
    have : inner ℝ v₀ w = 0 := (Submodule.mem_orthogonal W w).mp hwW v₀ (Submodule.subset_span (by simp))
    rw [inner_smul_right, this, mul_zero]
  have h12 : inner ℝ u₁ u₂ = 0 := by
    have : inner ℝ u₁ w = 0 := (Submodule.mem_orthogonal W w).mp hwW u₁ (Submodule.subset_span (by simp))
    rw [inner_smul_right, this, mul_zero]
  -- Expand every active normal `P.n i = c i • u₁ + s i • u₂` with `c i > 0`
  let c : Fin P.M → ℝ := fun i => inner ℝ (P.n i) u₁
  let s : Fin P.M → ℝ := fun i => inner ℝ (P.n i) u₂
  let t : Fin P.M → ℝ := fun i => s i / c i
  have hc_pos : ∀ i ∈ P.activeSet x, 0 < c i := by
    intro i hi
    simp only [c, u₁, inner_smul_right, hx'_inner i hi]
    exact mul_pos (inv_pos.mpr hx'_pos) (P.hb i)
  have hexpand : ∀ i ∈ P.activeSet x, P.n i = c i • u₁ + s i • u₂ := fun i hi =>
    expand_of_orthonormal_triple hv₀_norm hu₁_norm hu₂_norm h01 h02 h12 (hv₀_orth i hi)
  have ht_inj : Set.InjOn t (P.activeSet x) := by
    intro i hi j hj htij
    have hci : 0 < c i := hc_pos i hi
    have hcj : 0 < c j := hc_pos j hj
    have hsj : s j = (c j / c i) * s i := by
      have : s i / c i = s j / c j := htij
      field_simp [hci.ne', hcj.ne'] at this ⊢
      linarith
    have hnj : P.n j = (c j / c i) • P.n i := by
      rw [hexpand j hj, hexpand i hi]
      have hmul : c j / c i * c i = c j := div_mul_cancel₀ _ hci.ne'
      calc c j • u₁ + s j • u₂
          = (c j / c i * c i) • u₁ + (c j / c i * s i) • u₂ := by rw [hmul, hsj]
        _ = (c j / c i) • (c i • u₁ + s i • u₂) := by module
    have hnorm := congrArg norm hnj
    rw [P.hn j, norm_smul, P.hn i, mul_one,
      Real.norm_of_nonneg (div_nonneg hcj.le hci.le)] at hnorm
    rw [← hnorm, one_smul] at hnj
    exact P.n_injective hnj.symm
  obtain ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h13, h23, ht13, ht32⟩ :=
    exists_triple_ordered hcard ht_inj
  have h12t : 0 < t k₂ - t k₁ := by linarith
  have hc1 : 0 < c k₁ := hc_pos k₁ hk₁
  have hc2 : 0 < c k₂ := hc_pos k₂ hk₂
  have hc3 : 0 < c k₃ := hc_pos k₃ hk₃
  let α₁ : ℝ := c k₃ * (t k₂ - t k₃) / (c k₁ * (t k₂ - t k₁))
  let α₂ : ℝ := c k₃ * (t k₃ - t k₁) / (c k₂ * (t k₂ - t k₁))
  have hα₁ : 0 < α₁ := div_pos (mul_pos hc3 (by linarith)) (mul_pos hc1 h12t)
  have hα₂ : 0 < α₂ := div_pos (mul_pos hc3 (by linarith)) (mul_pos hc2 h12t)
  have hn_comb : P.n k₃ = α₁ • P.n k₁ + α₂ • P.n k₂ := by
    have hcoef1 : α₁ * c k₁ + α₂ * c k₂ = c k₃ := by
      simp only [α₁, α₂]; field_simp [hc1.ne', hc2.ne', h12t.ne']; ring
    have hcoef2 : α₁ * s k₁ + α₂ * s k₂ = s k₃ := by
      have hs1 : s k₁ = c k₁ * t k₁ := by simp only [t]; field_simp [hc1.ne']
      have hs2 : s k₂ = c k₂ * t k₂ := by simp only [t]; field_simp [hc2.ne']
      have hs3 : s k₃ = c k₃ * t k₃ := by simp only [t]; field_simp [hc3.ne']
      rw [hs1, hs2, hs3]
      simp only [α₁, α₂]
      field_simp [hc1.ne', hc2.ne', h12t.ne']
      ring
    rw [hexpand k₃ hk₃, hexpand k₁ hk₁, hexpand k₂ hk₂]
    calc c k₃ • u₁ + s k₃ • u₂
        = (α₁ * c k₁ + α₂ * c k₂) • u₁ + (α₁ * s k₁ + α₂ * s k₂) • u₂ := by rw [hcoef1, hcoef2]
      _ = α₁ • (c k₁ • u₁ + s k₁ • u₂) + α₂ • (c k₂ • u₁ + s k₂ • u₂) := by module
  have hb_comb : P.b k₃ = α₁ * P.b k₁ + α₂ * P.b k₂ := by
    have h := congrArg (fun z : R3 => inner ℝ z x) hn_comb
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at h
    rw [(P.mem_activeSet x k₃).mp hk₃, (P.mem_activeSet x k₁).mp hk₁,
      (P.mem_activeSet x k₂).mp hk₂] at h
    exact h
  obtain ⟨y, hy, hygt⟩ := P.irredundant k₃
  have hy1 := hy k₁ h13
  have hy2 := hy k₂ h23
  have hy3 : inner ℝ (P.n k₃) y = α₁ * inner ℝ (P.n k₁) y + α₂ * inner ℝ (P.n k₂) y := by
    rw [hn_comb, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
  have hle : α₁ * inner ℝ (P.n k₁) y + α₂ * inner ℝ (P.n k₂) y ≤ α₁ * P.b k₁ + α₂ * P.b k₂ :=
    add_le_add (mul_le_mul_of_nonneg_left hy1 hα₁.le) (mul_le_mul_of_nonneg_left hy2 hα₂.le)
  linarith

/-- The set of vertices `V(P) = {x ∈ P | |I(x)| ≥ 3}` is finite. -/
lemma IrredundantPolytope.vertices_finite (P : IrredundantPolytope) : P.vertices.Finite := by
  have hinj : Set.InjOn P.activeSet P.vertices := by
    intro x hx y hy hxy
    have hspan := P.span_activeSet_eq_top hx.1 hx.2
    have horth : x - y ∈ (Submodule.span ℝ (P.n '' (P.activeSet x : Set (Fin P.M))))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      induction hw using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨i, hi, rfl⟩
        have hxi := (P.mem_activeSet x i).mp hi
        have hyi := (P.mem_activeSet y i).mp (hxy ▸ hi)
        rw [inner_sub_right, hxi, hyi, sub_self]
      | zero => exact inner_zero_left _
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
    rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact sub_eq_zero.mp horth
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

/-- Finite set of edges `(i, j)` (`i < j`) of an irredundant polytope. -/
noncomputable def IrredundantPolytope.edgeFinset (P : IrredundantPolytope) :
    Finset (Fin P.M × Fin P.M) :=
  letI := Classical.decPred (fun e : Fin P.M × Fin P.M => P.IsEdge e.1 e.2)
  Finset.univ.filter (fun e => P.IsEdge e.1 e.2)

lemma IrredundantPolytope.mem_edgeFinset (P : IrredundantPolytope) (e : Fin P.M × Fin P.M) :
    e ∈ P.edgeFinset ↔ P.IsEdge e.1 e.2 := by
  simp [IrredundantPolytope.edgeFinset]

/-- Chosen first endpoint `p_e` of an edge `e`. -/
noncomputable def IrredundantPolytope.edgeP (P : IrredundantPolytope) (e : Fin P.M × Fin P.M) : R3 :=
  letI := Classical.dec (P.IsEdge e.1 e.2)
  if h : P.IsEdge e.1 e.2 then Classical.choose h.2 else 0

/-- Chosen second endpoint `q_e` of an edge `e`. -/
noncomputable def IrredundantPolytope.edgeQ (P : IrredundantPolytope) (e : Fin P.M × Fin P.M) : R3 :=
  letI := Classical.dec (P.IsEdge e.1 e.2)
  if h : P.IsEdge e.1 e.2 then Classical.choose (Classical.choose_spec h.2) else 0

lemma IrredundantPolytope.edgeP_ne_edgeQ (P : IrredundantPolytope) {e : Fin P.M × Fin P.M}
    (he : e ∈ P.edgeFinset) : P.edgeP e ≠ P.edgeQ e := by
  have h : P.IsEdge e.1 e.2 := (P.mem_edgeFinset e).mp he
  simp only [IrredundantPolytope.edgeP, IrredundantPolytope.edgeQ, dif_pos h]
  exact (Classical.choose_spec (Classical.choose_spec h.2)).1

lemma IrredundantPolytope.edgeSegment_eq_segment (P : IrredundantPolytope) {e : Fin P.M × Fin P.M}
    (he : e ∈ P.edgeFinset) :
    P.edgeSegment e.1 e.2 = segment ℝ (P.edgeP e) (P.edgeQ e) := by
  have h : P.IsEdge e.1 e.2 := (P.mem_edgeFinset e).mp he
  simp only [IrredundantPolytope.edgeP, IrredundantPolytope.edgeQ, dif_pos h]
  exact (Classical.choose_spec (Classical.choose_spec h.2)).2

lemma IrredundantPolytope.edgeP_mem_edgeSegment (P : IrredundantPolytope) {e : Fin P.M × Fin P.M}
    (he : e ∈ P.edgeFinset) : P.edgeP e ∈ P.edgeSegment e.1 e.2 := by
  rw [P.edgeSegment_eq_segment he]; exact left_mem_segment ℝ _ _

lemma IrredundantPolytope.edgeQ_mem_edgeSegment (P : IrredundantPolytope) {e : Fin P.M × Fin P.M}
    (he : e ∈ P.edgeFinset) : P.edgeQ e ∈ P.edgeSegment e.1 e.2 := by
  rw [P.edgeSegment_eq_segment he]; exact right_mem_segment ℝ _ _

lemma IrredundantPolytope.inner_n_edgeQ_sub_edgeP (P : IrredundantPolytope) {e : Fin P.M × Fin P.M}
    (he : e ∈ P.edgeFinset) :
    inner ℝ (P.n e.1) (P.edgeQ e - P.edgeP e) = 0 ∧
      inner ℝ (P.n e.2) (P.edgeQ e - P.edgeP e) = 0 := by
  have hp := (P.edgeP_mem_edgeSegment he).2
  have hq := (P.edgeQ_mem_edgeSegment he).2
  constructor <;> rw [inner_sub_right] <;> linarith [hp.1, hp.2, hq.1, hq.2]

/-- Every point in the open segment of an edge `e = (i, j)` has exact active set `{i, j}`. -/
lemma IrredundantPolytope.activeSet_eq_pair_of_mem_openSegment (P : IrredundantPolytope)
    {e : Fin P.M × Fin P.M} (he : e ∈ P.edgeFinset)
    {z : R3} (hz : z ∈ openSegment ℝ (P.edgeP e) (P.edgeQ e)) :
    P.activeSet z = {e.1, e.2} := by
  have hz_seg : z ∈ P.edgeSegment e.1 e.2 := by
    rw [P.edgeSegment_eq_segment he]; exact openSegment_subset_segment ℝ _ _ hz
  ext k
  rw [P.mem_activeSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hk
    by_contra hnot
    push Not at hnot
    -- If `⟨n_k, z⟩ = b_k` at an interior point `z`, then `⟨n_k, ·⟩ = b_k` on the entire segment!
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have hp_le := (P.edgeP_mem_edgeSegment he).1 k
    have hq_le := (P.edgeQ_mem_edgeSegment he).1 k
    rw [inner_add_right, inner_smul_right, inner_smul_right] at hk
    have hpk : inner ℝ (P.n k) (P.edgeP e) = P.b k := by
      refine le_antisymm hp_le ?_
      by_contra hlt
      push Not at hlt
      have h1 : a * inner ℝ (P.n k) (P.edgeP e) < a * P.b k := mul_lt_mul_of_pos_left hlt ha
      have h2 : b * inner ℝ (P.n k) (P.edgeQ e) ≤ b * P.b k := mul_le_mul_of_nonneg_left hq_le hb.le
      linarith [show (a + b) * P.b k = P.b k by rw [hab, one_mul]]
    have hqk : inner ℝ (P.n k) (P.edgeQ e) = P.b k := by
      refine le_antisymm hq_le ?_
      by_contra hlt
      push Not at hlt
      have h1 : a * inner ℝ (P.n k) (P.edgeP e) ≤ a * P.b k := mul_le_mul_of_nonneg_left hp_le ha.le
      have h2 : b * inner ℝ (P.n k) (P.edgeQ e) < b * P.b k := mul_lt_mul_of_pos_left hlt hb
      linarith [show (a + b) * P.b k = P.b k by rw [hab, one_mul]]
    -- Therefore EVERY point of `openSegment ℝ (P.edgeP e) (P.edgeQ e)` lies in `P.vertices`!
    have hsub : openSegment ℝ (P.edgeP e) (P.edgeQ e) ⊆ P.vertices := by
      intro w hw
      have hw_seg : w ∈ P.edgeSegment e.1 e.2 := by
        rw [P.edgeSegment_eq_segment he]; exact openSegment_subset_segment ℝ _ _ hw
      refine ⟨hw_seg.1, ?_⟩
      have hsub3 : ({e.1, e.2, k} : Finset (Fin P.M)) ⊆ P.activeSet w := by
        intro m hm
        rw [P.mem_activeSet]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact hw_seg.2.1
        · exact hw_seg.2.2
        · rcases hw with ⟨a', b', _, _, hab', rfl⟩
          rw [inner_add_right, inner_smul_right, inner_smul_right, hpk, hqk]
          calc a' * P.b m + b' * P.b m = (a' + b') * P.b m := by ring
            _ = P.b m := by rw [hab', one_mul]
      have hlt : e.1 < e.2 := ((P.mem_edgeFinset e).mp he).1
      have hcard3 : ({e.1, e.2, k} : Finset (Fin P.M)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm hnot.2]
        · simp [ne_of_lt hlt, Ne.symm hnot.1]
      exact hcard3 ▸ Finset.card_le_card hsub3
    have hfin : (openSegment ℝ (P.edgeP e) (P.edgeQ e)).Finite :=
      P.vertices_finite.subset hsub
    -- Contradiction: `openSegment ℝ p q` is infinite when `p ≠ q`!
    have hne := P.edgeP_ne_edgeQ he
    have hinj : Function.Injective (fun t : ℝ => (1 - t) • P.edgeP e + t • P.edgeQ e) := by
      intro t₁ t₂ ht
      have hsub0 : (t₁ - t₂) • (P.edgeQ e - P.edgeP e) = 0 := by
        have := sub_eq_zero.mpr ht
        calc (t₁ - t₂) • (P.edgeQ e - P.edgeP e)
            = ((1 - t₁) • P.edgeP e + t₁ • P.edgeQ e) -
                ((1 - t₂) • P.edgeP e + t₂ • P.edgeQ e) := by module
          _ = 0 := this
      rcases smul_eq_zero.mp hsub0 with h0 | h0
      · linarith
      · exact absurd (sub_eq_zero.mp h0).symm hne
    have himg : (fun t : ℝ => (1 - t) • P.edgeP e + t • P.edgeQ e) '' Set.Ioo 0 1 ⊆
        openSegment ℝ (P.edgeP e) (P.edgeQ e) := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
    have hinf : ((fun t : ℝ => (1 - t) • P.edgeP e + t • P.edgeQ e) '' Set.Ioo 0 1).Infinite :=
      (Set.Ioo_infinite zero_lt_one).image hinj.injOn
    exact hinf (hfin.subset himg)
  · rintro (rfl | rfl)
    · exact hz_seg.2.1
    · exact hz_seg.2.2

/-- Distinct edges of `P` have pairwise disjoint open segments. -/
lemma IrredundantPolytope.openSegment_disjoint (P : IrredundantPolytope)
    {e₁ e₂ : Fin P.M × Fin P.M} (he₁ : e₁ ∈ P.edgeFinset) (he₂ : e₂ ∈ P.edgeFinset)
    (hne : e₁ ≠ e₂) :
    Disjoint (openSegment ℝ (P.edgeP e₁) (P.edgeQ e₁))
      (openSegment ℝ (P.edgeP e₂) (P.edgeQ e₂)) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have h1 := P.activeSet_eq_pair_of_mem_openSegment he₁ hz₁
  have h2 := P.activeSet_eq_pair_of_mem_openSegment he₂ hz₂
  have heq : ({e₁.1, e₁.2} : Finset (Fin P.M)) = {e₂.1, e₂.2} := h1.symm.trans h2
  have hlt₁ : e₁.1 < e₁.2 := ((P.mem_edgeFinset e₁).mp he₁).1
  have hlt₂ : e₂.1 < e₂.2 := ((P.mem_edgeFinset e₂).mp he₂).1
  have hmem₁ : e₁.1 ∈ ({e₂.1, e₂.2} : Finset (Fin P.M)) := heq ▸ by simp
  have hmem₂ : e₁.2 ∈ ({e₂.1, e₂.2} : Finset (Fin P.M)) := heq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem₁ hmem₂
  have hpair : e₁ = e₂ := by
    apply Prod.ext
    · rcases hmem₁ with h | h
      · exact h
      · rcases hmem₂ with h' | h'
        · omega
        · omega
    · rcases hmem₂ with h | h
      · rcases hmem₁ with h' | h' <;> omega
      · exact h
  exact hne hpair

/-- If two closed segments in `ℝ³` coincide and the first is nondegenerate, their open segments coincide. -/
private lemma openSegment_eq_of_segment_eq {p q p' q' : R3} (hpq : p ≠ q)
    (hseg : segment ℝ p q = segment ℝ p' q') :
    openSegment ℝ p q = openSegment ℝ p' q' := by
  have hp_in : p' ∈ segment ℝ p q := hseg ▸ left_mem_segment ℝ _ _
  have hq_in : q' ∈ segment ℝ p q := hseg ▸ right_mem_segment ℝ _ _
  have hp'_in : p ∈ segment ℝ p' q' := hseg.symm ▸ left_mem_segment ℝ _ _
  have hq'_in : q ∈ segment ℝ p' q' := hseg.symm ▸ right_mem_segment ℝ _ _
  rcases hp_in with ⟨a₁, b₁, ha₁, hb₁, hab₁, hP_eq⟩
  rcases hq_in with ⟨a₂, b₂, ha₂, hb₂, hab₂, hQ_eq⟩
  rcases hp'_in with ⟨c₁, d₁, hc₁, hd₁, hcd₁, hp_eq⟩
  rcases hq'_in with ⟨c₂, d₂, hc₂, hd₂, hcd₂, hq_eq⟩
  have hsub_ne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hcomb_p : (c₁ * b₁ + d₁ * b₂) • (q - p) = 0 := by
    have h0 : c₁ • (a₁ • p + b₁ • q) + d₁ • (a₂ • p + b₂ • q) = p := by
      rw [hP_eq, hQ_eq]; exact hp_eq
    have hcoeff : c₁ * a₁ + d₁ * a₂ - 1 = -(c₁ * b₁ + d₁ * b₂) := by
      linear_combination c₁ * hab₁ + d₁ * hab₂ + hcd₁
    calc (c₁ * b₁ + d₁ * b₂) • (q - p)
        = (-(c₁ * b₁ + d₁ * b₂)) • p + (c₁ * b₁ + d₁ * b₂) • q := by module
      _ = (c₁ * a₁ + d₁ * a₂ - 1) • p + (c₁ * b₁ + d₁ * b₂) • q := by rw [hcoeff]
      _ = (c₁ • (a₁ • p + b₁ • q) + d₁ • (a₂ • p + b₂ • q)) - p := by module
      _ = 0 := sub_eq_zero.mpr h0
  have hcomb_q : (c₂ * a₁ + d₂ * a₂) • (p - q) = 0 := by
    have h0 : c₂ • (a₁ • p + b₁ • q) + d₂ • (a₂ • p + b₂ • q) = q := by
      rw [hP_eq, hQ_eq]; exact hq_eq
    have hcoeff : c₂ * b₁ + d₂ * b₂ - 1 = -(c₂ * a₁ + d₂ * a₂) := by
      linear_combination c₂ * hab₁ + d₂ * hab₂ + hcd₂
    calc (c₂ * a₁ + d₂ * a₂) • (p - q)
        = (c₂ * a₁ + d₂ * a₂) • p + (-(c₂ * a₁ + d₂ * a₂)) • q := by module
      _ = (c₂ * a₁ + d₂ * a₂) • p + (c₂ * b₁ + d₂ * b₂ - 1) • q := by rw [hcoeff]
      _ = (c₂ • (a₁ • p + b₁ • q) + d₂ • (a₂ • p + b₂ • q)) - q := by module
      _ = 0 := sub_eq_zero.mpr h0
  have hzero1 : c₁ * b₁ + d₁ * b₂ = 0 := (smul_eq_zero.mp hcomb_p).resolve_right hsub_ne
  have hzero2 : c₂ * a₁ + d₂ * a₂ = 0 :=
    (smul_eq_zero.mp hcomb_q).resolve_right (sub_ne_zero.mpr hpq)
  have hcb1 : c₁ * b₁ = 0 := by linarith [mul_nonneg hc₁ hb₁, mul_nonneg hd₁ hb₂]
  have hdb2 : d₁ * b₂ = 0 := by linarith [mul_nonneg hc₁ hb₁, mul_nonneg hd₁ hb₂]
  have hca1 : c₂ * a₁ = 0 := by linarith [mul_nonneg hc₂ ha₁, mul_nonneg hd₂ ha₂]
  have hda2 : d₂ * a₂ = 0 := by linarith [mul_nonneg hc₂ ha₁, mul_nonneg hd₂ ha₂]
  have hb_or : b₁ = 0 ∨ b₂ = 0 := by
    rcases mul_eq_zero.mp hcb1 with hc | hb
    · right; exact (mul_eq_zero.mp hdb2).resolve_left (by linarith)
    · left; exact hb
  have ha_or : a₁ = 0 ∨ a₂ = 0 := by
    rcases mul_eq_zero.mp hca1 with hc | ha
    · right; exact (mul_eq_zero.mp hda2).resolve_left (by linarith)
    · left; exact ha
  rcases hb_or with hb1 | hb2 <;> rcases ha_or with ha1 | ha2
  · linarith
  · have ha1' : a₁ = 1 := by linarith
    have hb2' : b₂ = 1 := by linarith
    rw [ha1', hb1, one_smul, zero_smul, add_zero] at hP_eq
    rw [ha2, hb2', zero_smul, one_smul, zero_add] at hQ_eq
    rw [hP_eq, hQ_eq]
  · have hb1' : b₁ = 1 := by linarith
    have ha2' : a₂ = 1 := by linarith
    rw [ha1, hb1', zero_smul, one_smul, zero_add] at hP_eq
    rw [ha2', hb2, one_smul, zero_smul, add_zero] at hQ_eq
    rw [← hP_eq, ← hQ_eq, openSegment_symm]
  · linarith

/-- Helper: for `x ∈ P.edgeSegment i j` (`i < j`), there is a nonzero direction `d` orthogonal to
`P.n i` and `P.n j` such that `P.edgeSegment i j` lies in the line `x + ℝ • d`. -/
private lemma IrredundantPolytope.exists_edge_line_dir (P : IrredundantPolytope)
    {x : R3} {i j : Fin P.M} (hij : i < j) (hx_edge : x ∈ P.edgeSegment i j) :
    ∃ d : R3, d ≠ 0 ∧ inner ℝ (P.n i) d = 0 ∧ inner ℝ (P.n j) d = 0 ∧
      ∀ y ∈ P.edgeSegment i j, ∃ t : ℝ, y = x + t • d := by
  have hxi : inner ℝ (P.n i) x = P.b i := hx_edge.2.1
  have hxj : inner ℝ (P.n j) x = P.b j := hx_edge.2.2
  let W : Submodule ℝ R3 := Submodule.span ℝ ({P.n i, P.n j} : Set R3)
  have hWorth : Wᗮ ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hsum
    have hle : Module.finrank ℝ W ≤ 2 := by
      have hspan_eq : W = Submodule.span ℝ (({P.n i, P.n j} : Finset R3) : Set R3) := by
        simp [W]
      rw [hspan_eq]
      exact (finrank_span_le_card _).trans (by simpa using Finset.card_le_two)
    omega
  rw [Submodule.ne_bot_iff] at hWorth
  rcases hWorth with ⟨d, hdW, hd0⟩
  have hdi : inner ℝ (P.n i) d = 0 :=
    (Submodule.mem_orthogonal W d).mp hdW (P.n i) (Submodule.subset_span (by simp))
  have hdj : inner ℝ (P.n j) d = 0 :=
    (Submodule.mem_orthogonal W d).mp hdW (P.n j) (Submodule.subset_span (by simp))
  have hli : LinearIndependent ℝ ![P.n i, P.n j] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have habs := P.abs_inner_lt_one_of_nonempty_edgeSegment (ne_of_lt hij) ⟨x, hx_edge⟩
    have hsum : g 0 • P.n i + g 1 • P.n j = 0 := by simpa [Fin.sum_univ_two] using hg
    have h0 := congrArg (fun v => inner ℝ (P.n i) v) hsum
    have h1 := congrArg (fun v => inner ℝ (P.n j) v) hsum
    simp only [inner_add_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, P.hn i, P.hn j, one_pow, mul_one] at h0 h1
    rw [real_inner_comm (P.n i) (P.n j)] at h1
    have hsq : inner ℝ (P.n i) (P.n j) ^ 2 < 1 := by nlinarith [abs_lt.mp habs]
    have hprod : g 0 * (1 - inner ℝ (P.n i) (P.n j) ^ 2) = 0 := by
      linear_combination h0 - inner ℝ (P.n i) (P.n j) * h1
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hprod).resolve_right (by linarith)
    have hg1 : g 1 = 0 := by rw [hg0, zero_mul, zero_add] at h1; exact h1
    intro k; fin_cases k <;> assumption
  have hWorth_dim : Module.finrank ℝ Wᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    have hWdim : Module.finrank ℝ W = 2 := by
      have hrange : Set.range (![P.n i, P.n j] : Fin 2 → R3) = {P.n i, P.n j} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          mem_insert_iff, mem_singleton_iff]
        tauto
      change Module.finrank ℝ (Submodule.span ℝ ({P.n i, P.n j} : Set R3)) = 2
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
    rw [hWdim, finrank_euclideanSpace_fin] at hsum
    omega
  have hWorth_eq_span : Wᗮ = Submodule.span ℝ ({d} : Set R3) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact hdW
    · rw [finrank_span_singleton hd0, hWorth_dim]
  refine ⟨d, hd0, hdi, hdj, fun y hy => ?_⟩
  have hyx : y - x ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · rw [inner_sub_right, hy.2.1, hxi, sub_self]
      · rw [inner_sub_right, hy.2.2, hxj, sub_self]
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [hWorth_eq_span, Submodule.mem_span_singleton] at hyx
  rcases hyx with ⟨t, ht⟩
  exact ⟨t, eq_add_of_sub_eq' ht.symm⟩

/-- Any point `x ∈ P` with exact active set `{i, j}` (`i < j`) lies in the open segment of the edge
`(i, j) ∈ P.edgeFinset`. -/
lemma IrredundantPolytope.isEdge_of_activeSet_eq_pair (P : IrredundantPolytope)
    {x : R3} (hx : x ∈ P.carrier) {i j : Fin P.M} (hij : i < j)
    (hact : P.activeSet x = {i, j}) :
    (i, j) ∈ P.edgeFinset ∧ x ∈ openSegment ℝ (P.edgeP (i, j)) (P.edgeQ (i, j)) := by
  have hxi : inner ℝ (P.n i) x = P.b i := (P.mem_activeSet x i).mp (hact ▸ by simp)
  have hxj : inner ℝ (P.n j) x = P.b j := (P.mem_activeSet x j).mp (hact ▸ by simp)
  obtain ⟨d, hd0, hdi, hdj, hline⟩ := P.exists_edge_line_dir hij ⟨hx, hxi, hxj⟩
  -- Define the 1D parameter set `T = {t : ℝ | x + t • d ∈ P.carrier}`
  let T : Set ℝ := {t : ℝ | x + t • d ∈ P.carrier}
  have hT_iff : ∀ t : ℝ, t ∈ T ↔ x + t • d ∈ P.edgeSegment i j := by
    intro t
    refine ⟨fun ht => ⟨ht, ?_, ?_⟩, fun ht => ht.1⟩
    · rw [inner_add_right, inner_smul_right, hxi, hdi, mul_zero, add_zero]
    · rw [inner_add_right, inner_smul_right, hxj, hdj, mul_zero, add_zero]
  have hT_closed : IsClosed T :=
    P.compact.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hT_bdd : Bornology.IsBounded T := by
    obtain ⟨R, hR⟩ := P.compact.isBounded.subset_closedBall x
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R / ‖d‖, fun t ht => ?_⟩
    have hnorm : ‖t • d‖ ≤ R := by
      have := hR ht
      rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] at this
    rw [norm_smul, Real.norm_eq_abs] at hnorm
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact (le_div_iff₀ (norm_pos_iff.mpr hd0)).mpr hnorm
  have hT_comp : IsCompact T := Metric.isCompact_of_isClosed_isBounded hT_closed hT_bdd
  have hT_conv : Convex ℝ T := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    have hcomb : x + (a * t₁ + b * t₂) • d = a • (x + t₁ • d) + b • (x + t₂ • d) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, hab, one_smul,
        add_smul]
    change x + (a * t₁ + b * t₂) • d ∈ P.carrier
    rw [hcomb]
    exact P.carrier_isConvexBody.2.1 ht₁ ht₂ ha hb hab
  have h0T : (0 : ℝ) ∈ T := by simpa [T] using hx
  -- For small `δ > 0`, `[-δ, δ] ⊆ T` since all `k ∉ {i, j}` have strict inequality at `x`
  have h0_int : ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → t ∈ T := by
    have hstrict : ∀ k : Fin P.M, k ≠ i → k ≠ j → inner ℝ (P.n k) x < P.b k := by
      intro k hki hkj
      refine lt_of_le_of_ne (hx k) ?_
      intro heq
      have hmem : k ∈ P.activeSet x := (P.mem_activeSet x k).mpr heq
      rw [hact] at hmem
      simp [hki, hkj] at hmem
    have hopen : ∀ k : Fin P.M, ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ →
        inner ℝ (P.n k) (x + t • d) ≤ P.b k := by
      intro k
      by_cases hki : k = i
      · subst hki; refine ⟨1, one_pos, fun t _ => ?_⟩
        rw [inner_add_right, inner_smul_right, hxi, hdi, mul_zero, add_zero]
      · by_cases hkj : k = j
        · subst hkj; refine ⟨1, one_pos, fun t _ => ?_⟩
          rw [inner_add_right, inner_smul_right, hxj, hdj, mul_zero, add_zero]
        · have hlt := hstrict k hki hkj
          have hpos : 0 < P.b k - inner ℝ (P.n k) x := by linarith
          refine ⟨(P.b k - inner ℝ (P.n k) x) / (‖d‖ + 1), div_pos hpos (by positivity), fun t ht => ?_⟩
          rw [inner_add_right, inner_smul_right]
          have hcs : |inner ℝ (P.n k) d| ≤ ‖d‖ := by
            simpa [P.hn k] using abs_real_inner_le_norm (P.n k) d
          have h1 : t * inner ℝ (P.n k) d ≤ |t| * ‖d‖ :=
            (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcs (abs_nonneg t))
          have h2 : |t| * ‖d‖ ≤ (P.b k - inner ℝ (P.n k) x) / (‖d‖ + 1) * (‖d‖ + 1) :=
            mul_le_mul ht (by linarith) (norm_nonneg d) (div_nonneg hpos.le (by positivity))
          rw [div_mul_cancel₀ _ (by positivity)] at h2
          linarith
    choose δf hδf_pos hδf using hopen
    have hne_fin : (Finset.univ : Finset (Fin P.M)).Nonempty := ⟨i, Finset.mem_univ i⟩
    let δ := Finset.univ.inf' hne_fin δf
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne_fin).mpr fun k _ => hδf_pos k
    exact ⟨δ, hδ_pos, fun t ht k => hδf k t (ht.trans (Finset.inf'_le δf (Finset.mem_univ k)))⟩
  rcases h0_int with ⟨δ, hδ_pos, hδT⟩
  -- `T = Icc tMin tMax` with `tMin < 0 < tMax`
  let tMin : ℝ := sInf T
  let tMax : ℝ := sSup T
  have htMin_mem : tMin ∈ T := hT_comp.isClosed.csInf_mem ⟨0, h0T⟩ hT_comp.bddBelow
  have htMax_mem : tMax ∈ T := hT_comp.isClosed.csSup_mem ⟨0, h0T⟩ hT_comp.bddAbove
  have htMin_neg : tMin < 0 := by
    have hle : tMin ≤ -δ := csInf_le hT_comp.bddBelow (hδT (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]))
    linarith
  have htMax_pos : 0 < tMax := by
    have hle : δ ≤ tMax := le_csSup hT_comp.bddAbove (hδT δ (by rw [abs_of_pos hδ_pos]))
    linarith
  have hT_eq : T = Set.Icc tMin tMax := by
    ext t
    constructor
    · intro ht
      exact ⟨csInf_le hT_comp.bddBelow ht, le_csSup hT_comp.bddAbove ht⟩
    · intro ht
      exact hT_conv.ordConnected.out htMin_mem htMax_mem ht
  let p := x + tMin • d
  let q := x + tMax • d
  have hpq : p ≠ q := by
    intro h
    have h0 : (tMax - tMin) • d = 0 := by
      have := sub_eq_zero.mpr h.symm
      calc (tMax - tMin) • d = (x + tMax • d) - (x + tMin • d) := by module
        _ = 0 := this
    rcases smul_eq_zero.mp h0 with h1 | h1
    · linarith
    · exact hd0 h1
  have hedge_eq : P.edgeSegment i j = segment ℝ p q := by
    ext y
    constructor
    · intro hy
      obtain ⟨t, rfl⟩ := hline y hy
      have ht : t ∈ Set.Icc tMin tMax := hT_eq ▸ (hT_iff t).mpr hy
      have hlen : 0 < tMax - tMin := by linarith
      refine ⟨(tMax - t) / (tMax - tMin), (t - tMin) / (tMax - tMin),
        div_nonneg (by linarith [ht.2]) hlen.le, div_nonneg (by linarith [ht.1]) hlen.le,
        by field_simp; ring, ?_⟩
      simp only [p, q]
      have h1 : (tMax - t) / (tMax - tMin) + (t - tMin) / (tMax - tMin) = 1 := by
        field_simp; ring
      have h2 : (tMax - t) / (tMax - tMin) * tMin + (t - tMin) / (tMax - tMin) * tMax = t := by
        field_simp; ring
      calc ((tMax - t) / (tMax - tMin)) • (x + tMin • d) +
            ((t - tMin) / (tMax - tMin)) • (x + tMax • d)
          = ((tMax - t) / (tMax - tMin) + (t - tMin) / (tMax - tMin)) • x +
            ((tMax - t) / (tMax - tMin) * tMin + (t - tMin) / (tMax - tMin) * tMax) • d := by
            module
        _ = x + t • d := by rw [h1, h2, one_smul]
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      have hcomb : a • p + b • q = x + (a * tMin + b * tMax) • d := by
        simp only [p, q]
        calc a • (x + tMin • d) + b • (x + tMax • d)
            = (a + b) • x + (a * tMin + b * tMax) • d := by module
          _ = x + (a * tMin + b * tMax) • d := by rw [hab, one_smul]
      rw [hcomb, ← hT_iff, hT_eq]
      have h1 : tMin ≤ a * tMin + b * tMax := by
        have hlt : tMin ≤ tMax := by linarith
        have hbm : b * tMin ≤ b * tMax := mul_le_mul_of_nonneg_left hlt hb
        calc tMin = (a + b) * tMin := by rw [hab, one_mul]
          _ = a * tMin + b * tMin := by ring
          _ ≤ a * tMin + b * tMax := by linarith
      have h2 : a * tMin + b * tMax ≤ tMax := by
        have hlt : tMin ≤ tMax := by linarith
        have ham : a * tMin ≤ a * tMax := mul_le_mul_of_nonneg_left hlt ha
        calc a * tMin + b * tMax ≤ a * tMax + b * tMax := by linarith
          _ = (a + b) * tMax := by ring
          _ = tMax := by rw [hab, one_mul]
      exact ⟨h1, h2⟩
  have hisEdge : (i, j) ∈ P.edgeFinset := (P.mem_edgeFinset (i, j)).mpr ⟨hij, p, q, hpq, hedge_eq⟩
  refine ⟨hisEdge, ?_⟩
  -- Since `segment ℝ p q = segment ℝ (P.edgeP (i, j)) (P.edgeQ (i, j))`, their endpoints match up to swap!
  have hseg_eq : segment ℝ p q = segment ℝ (P.edgeP (i, j)) (P.edgeQ (i, j)) :=
    hedge_eq.symm.trans (P.edgeSegment_eq_segment hisEdge)
  have hx_open_pq : x ∈ openSegment ℝ p q := by
    have hlen : 0 < tMax - tMin := by linarith
    refine ⟨tMax / (tMax - tMin), (-tMin) / (tMax - tMin),
      div_pos htMax_pos hlen, div_pos (by linarith) hlen, by field_simp; ring, ?_⟩
    simp only [p, q]
    have h1 : tMax / (tMax - tMin) + (-tMin) / (tMax - tMin) = 1 := by field_simp; ring
    have h2 : tMax / (tMax - tMin) * tMin + (-tMin) / (tMax - tMin) * tMax = 0 := by
      field_simp; ring
    calc (tMax / (tMax - tMin)) • (x + tMin • d) + ((-tMin) / (tMax - tMin)) • (x + tMax • d)
        = (tMax / (tMax - tMin) + (-tMin) / (tMax - tMin)) • x +
          (tMax / (tMax - tMin) * tMin + (-tMin) / (tMax - tMin) * tMax) • d := by module
      _ = x := by rw [h1, h2, one_smul, zero_smul, add_zero]
  have hopen_eq : openSegment ℝ p q = openSegment ℝ (P.edgeP (i, j)) (P.edgeQ (i, j)) :=
    openSegment_eq_of_segment_eq hpq hseg_eq
  rwa [← hopen_eq]

end

end Hadwiger3D
end

section
open Set Metric
open scoped Topology

namespace Hadwiger3D

noncomputable section

/-- Orthogonal projection `π_w` maps interiors into interiors (it is an open map onto `Perp w`). -/
lemma piW_image_interior_subset (w : R3) (K : Set R3) :
    piW w '' interior K ⊆ interior (piW w '' K) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx ⊢
  rcases hx with ⟨r, hr, hball⟩
  refine ⟨r, hr, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let y : R3 := x + ((z : R3) - (piW w x : R3))
  have hy : y ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - x = (z : R3) - (piW w x : R3) := by simp [y]
    rw [hsub]
    exact hz
  refine ⟨y, hy, ?_⟩
  have hpi_z : piW w (z : R3) = z := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z
  have hpi_x : piW w (piW w x : R3) = piW w x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (piW w x)
  simp only [y, map_add, map_sub, hpi_z, hpi_x, add_sub_cancel]

/-- `piW w w = 0`. -/
lemma polytope_piW_self (w : R3) : piW w w = 0 := by
  rw [piW, Submodule.orthogonalProjectionOnto_eq_zero_iff]
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp hu w (Submodule.subset_span (mem_singleton w))

/-- For any `u ∈ Perp w` and `y : R3`, `⟨u, π_w y⟩ = ⟨u, y⟩`. -/
lemma inner_perp_piW (w : R3) (u : Perp w) (y : R3) :
    inner ℝ u (piW w y) = inner ℝ (u : R3) y := by
  change inner ℝ (u : R3) (piW w y : R3) = inner ℝ (u : R3) y
  have horth : y - (piW w y : R3) ∈ (Perp w)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal y
  have h0 : inner ℝ (u : R3) (y - (piW w y : R3)) = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth u.1 u.2
  rw [inner_sub_right] at h0
  linarith

/-- The edge-direction condition in `P.goodDirs` is automatically implied by `⟨n_i, w⟩ ≠ 0`
since every edge `e_{ij}` lies in the hyperplane `{⟨n_i, x⟩ = b_i}` orthogonal to `n_i`. -/
lemma IrredundantPolytope.mem_goodDirs_iff (P : IrredundantPolytope) (w : S2) :
    w ∈ P.goodDirs ↔ ∀ i : Fin P.M, inner ℝ (P.n i) w.1 ≠ 0 := by
  constructor
  · exact fun hw => hw.1
  · intro hw
    refine ⟨hw, ?_⟩
    intro i j p q hedge hseg ⟨t, ht⟩
    have hpq : p ≠ q := by
      rcases hedge.2 with ⟨p₀, q₀, hp₀q₀, hseg₀⟩
      intro heq
      subst heq
      have h1 : p₀ ∈ segment ℝ p p := hseg ▸ hseg₀.symm ▸ left_mem_segment ℝ p₀ q₀
      have h2 : q₀ ∈ segment ℝ p p := hseg ▸ hseg₀.symm ▸ right_mem_segment ℝ p₀ q₀
      rw [segment_same, mem_singleton_iff] at h1 h2
      exact hp₀q₀ (h1.trans h2.symm)
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at ht
      exact hpq (sub_eq_zero.mp ht).symm
    have hp : p ∈ P.edgeSegment i j := hseg ▸ left_mem_segment ℝ p q
    have hq : q ∈ P.edgeSegment i j := hseg ▸ right_mem_segment ℝ p q
    have h0 : inner ℝ (P.n i) (q - p) = 0 := by
      rw [inner_sub_right, hq.2.1, hp.2.1, sub_self]
    rw [ht, inner_smul_right] at h0
    exact hw i ((mul_eq_zero.mp h0).resolve_left ht0)

/-- Lemma 6.4(i), part 1: `P.goodDirs` is open in `S²`. -/
lemma IrredundantPolytope.goodDirs_isOpen (P : IrredundantPolytope) :
    IsOpen P.goodDirs := by
  have heq : P.goodDirs = ⋂ i : Fin P.M, {w : S2 | inner ℝ (P.n i) w.1 ≠ 0} := by
    ext w; simp [P.mem_goodDirs_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne.preimage (continuous_const.inner continuous_subtype_val)

/-- Complement of `P.goodDirs` is the finite union of the facet great circles. -/
lemma IrredundantPolytope.goodDirs_compl (P : IrredundantPolytope) :
    P.goodDirsᶜ = ⋃ i : Fin P.M, {w : S2 | inner ℝ (P.n i) w.1 = 0} := by
  ext w
  simp [P.mem_goodDirs_iff]

/-- Lemma 6.4(i), part 3: every good direction is segment-free for `P.carrier`. -/
lemma IrredundantPolytope.goodDirs_subset_segmentFreeSet (P : IrredundantPolytope) :
    P.goodDirs ⊆ segmentFreeSet P.carrier := by
  intro w hw a ha b hb hab hseg ⟨t, ht⟩
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ht
    exact hab (sub_eq_zero.mp ht).symm
  let z : R3 := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hz_seg : z ∈ segment ℝ a b :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hz_fr : z ∈ frontier P.carrier := hseg hz_seg
  rw [P.mem_frontier_iff] at hz_fr
  rcases hz_fr.2 with ⟨i, hi⟩
  have haP : a ∈ P.carrier := (P.mem_frontier_iff a).mp ha |>.1
  have hbP : b ∈ P.carrier := (P.mem_frontier_iff b).mp hb |>.1
  simp only [z, inner_add_right, inner_smul_right] at hi
  have hai : inner ℝ (P.n i) a = P.b i := by linarith [haP i, hbP i]
  have hbi : inner ℝ (P.n i) b = P.b i := by linarith [haP i, hbP i]
  have h0 : inner ℝ (P.n i) (b - a) = 0 := by rw [inner_sub_right, hbi, hai, sub_self]
  rw [ht, inner_smul_right] at h0
  exact ((P.mem_goodDirs_iff w).mp hw i) ((mul_eq_zero.mp h0).resolve_left ht0)

/-- The finite set of shadow edges `E_w` of `P` in direction `w`. -/
noncomputable def IrredundantPolytope.shadowEdges (P : IrredundantPolytope) (w : S2) :
    Finset (Fin P.M × Fin P.M) :=
  P.edgeFinset.filter (fun e => inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0)

lemma IrredundantPolytope.mem_shadowEdges (P : IrredundantPolytope) (w : S2)
    (e : Fin P.M × Fin P.M) :
    e ∈ P.shadowEdges w ↔
      e ∈ P.edgeFinset ∧ inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 := by
  simp [IrredundantPolytope.shadowEdges]

/-- For a shadow edge `e ∈ E_w`, construct a nonzero outward supporting normal `nStar ∈ w⊥`
for `π_w(P)` that attains its strict positive maximum along `π_w(e_{ij})`. -/
lemma IrredundantPolytope.exists_perp_normal_of_shadowEdge (P : IrredundantPolytope) {w : S2}
    {e : Fin P.M × Fin P.M} (he : e ∈ P.shadowEdges w) :
    ∃ nStar : Perp w.1, nStar ≠ 0 ∧
      0 < inner ℝ nStar (piW w.1 (P.edgeP e)) ∧
      (∀ x ∈ P.edgeSegment e.1 e.2,
        inner ℝ nStar (piW w.1 x) = inner ℝ nStar (piW w.1 (P.edgeP e))) ∧
      (∀ y ∈ P.carrier,
        inner ℝ nStar (piW w.1 y) ≤ inner ℝ nStar (piW w.1 (P.edgeP e))) := by
  have he_edge : e ∈ P.edgeFinset := ((P.mem_shadowEdges w e).mp he).1
  have hneg : inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 :=
    ((P.mem_shadowEdges w e).mp he).2
  set s₁ : ℝ := inner ℝ (P.n e.1) w.1
  set s₂ : ℝ := inner ℝ (P.n e.2) w.1
  have hs₁ : s₁ ≠ 0 := fun h => by simp [h] at hneg
  have hs₂ : s₂ ≠ 0 := fun h => by simp [h] at hneg
  have ha : 0 < |s₂| := abs_pos.mpr hs₂
  have hb : 0 < |s₁| := abs_pos.mpr hs₁
  have hcancel : |s₂| * s₁ + |s₁| * s₂ = 0 := by
    rcases lt_or_gt_of_ne hs₁ with h1 | h1
    · have h2 : 0 < s₂ := by nlinarith
      rw [abs_of_pos h2, abs_of_neg h1]; ring
    · have h2 : s₂ < 0 := by nlinarith
      rw [abs_of_neg h2, abs_of_pos h1]; ring
  let v : R3 := |s₂| • P.n e.1 + |s₁| • P.n e.2
  have hv_mem : v ∈ Perp w.1 := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨t, rfl⟩
    rw [real_inner_comm, inner_smul_right]
    have hvw : inner ℝ v w.1 = 0 := by
      simp only [v, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      exact hcancel
    rw [hvw, mul_zero]
  let nStar : Perp w.1 := ⟨v, hv_mem⟩
  have hval : ∀ x ∈ P.edgeSegment e.1 e.2,
      inner ℝ nStar (piW w.1 x) = |s₂| * P.b e.1 + |s₁| * P.b e.2 := by
    intro x hx
    rw [inner_perp_piW]
    simp only [nStar, v, inner_add_left, inner_smul_left, RCLike.conj_to_real, hx.2.1, hx.2.2]
  have hpos : 0 < inner ℝ nStar (piW w.1 (P.edgeP e)) := by
    rw [hval (P.edgeP e) (P.edgeP_mem_edgeSegment he_edge)]
    exact add_pos (mul_pos ha (P.hb e.1)) (mul_pos hb (P.hb e.2))
  have hne0 : nStar ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨nStar, hne0, hpos, ?_, ?_⟩
  · intro x hx
    rw [hval x hx, hval (P.edgeP e) (P.edgeP_mem_edgeSegment he_edge)]
  · intro y hy
    rw [hval (P.edgeP e) (P.edgeP_mem_edgeSegment he_edge), inner_perp_piW]
    simp only [nStar, v, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    exact add_le_add (mul_le_mul_of_nonneg_left (hy e.1) ha.le)
      (mul_le_mul_of_nonneg_left (hy e.2) hb.le)

/-- Every shadow edge `e ∈ E_w` lies in `shadowBoundary P.carrier w.1`. -/
lemma IrredundantPolytope.edgeSegment_subset_shadowBoundary (P : IrredundantPolytope) {w : S2}
    {e : Fin P.M × Fin P.M} (he : e ∈ P.shadowEdges w) :
    P.edgeSegment e.1 e.2 ⊆ shadowBoundary P.carrier w.1 := by
  obtain ⟨nStar, hne0, _, hconst, hmax⟩ := P.exists_perp_normal_of_shadowEdge he
  intro x hx
  have hx_fr : x ∈ frontier P.carrier := by
    rw [P.mem_frontier_iff]
    exact ⟨hx.1, e.1, hx.2.1⟩
  have hcompD : IsCompact (piW w.1 '' P.carrier) := P.compact.image (piW w.1).continuous
  have hx_proj_fr : piW w.1 x ∈ frontier (piW w.1 '' P.carrier) := by
    rw [frontier, hcompD.isClosed.closure_eq, mem_sdiff]
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    intro hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    rcases hint with ⟨r, hr, hball⟩
    have hnpos : 0 < ‖nStar‖ := norm_pos_iff.mpr hne0
    let z' : Perp w.1 := piW w.1 x + (r / (2 * ‖nStar‖)) • nStar
    have hz'_mem : z' ∈ piW w.1 '' P.carrier := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z' - piW w.1 x = (r / (2 * ‖nStar‖)) • nStar := by simp [z']
      rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (by positivity))]
      have : r / (2 * ‖nStar‖) * ‖nStar‖ = r / 2 := by field_simp
      rw [this]; linarith
    rcases hz'_mem with ⟨y, hyP, hyz⟩
    have hle := hmax y hyP
    rw [hyz, ← hconst x hx] at hle
    simp only [z', inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < r / (2 * ‖nStar‖) * ‖nStar‖ ^ 2 := by positivity
    linarith
  exact ⟨hx_fr, hx_proj_fr⟩

/-- Helper: given `x ∈ P` and a direction `d` such that `⟨n_i, d⟩ < 0` for every `i ∈ I(x)`,
for sufficiently small `δ > 0` we have `x + δ • d ∈ interior P.carrier`. -/
private lemma IrredundantPolytope.exists_shift_mem_interior (P : IrredundantPolytope)
    {x d : R3} (hx : x ∈ P.carrier) (hd : ∀ i ∈ P.activeSet x, inner ℝ (P.n i) d < 0) :
    ∃ δ : ℝ, 0 < δ ∧ x + δ • d ∈ interior P.carrier := by
  have hper : ∀ i : Fin P.M, ∃ δ > 0, ∀ t : ℝ, 0 < t → t ≤ δ →
      inner ℝ (P.n i) (x + t • d) < P.b i := by
    intro i
    by_cases hi : i ∈ P.activeSet x
    · refine ⟨1, one_pos, fun t ht _ => ?_⟩
      rw [inner_add_right, inner_smul_right, (P.mem_activeSet x i).mp hi]
      have hneg := hd i hi
      nlinarith
    · have hlt : inner ℝ (P.n i) x < P.b i :=
        lt_of_le_of_ne (hx i) (fun h => hi ((P.mem_activeSet x i).mpr h))
      have hpos : 0 < P.b i - inner ℝ (P.n i) x := by linarith
      refine ⟨(P.b i - inner ℝ (P.n i) x) / (2 * (‖d‖ + 1)), div_pos hpos (by positivity),
        fun t ht htle => ?_⟩
      rw [inner_add_right, inner_smul_right]
      have hcs : inner ℝ (P.n i) d ≤ ‖d‖ :=
        (le_abs_self _).trans (by simpa [P.hn i] using abs_real_inner_le_norm (P.n i) d)
      have h1 : t * inner ℝ (P.n i) d ≤ t * (‖d‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) ht.le
      have h2 : t * (‖d‖ + 1) ≤ (P.b i - inner ℝ (P.n i) x) / 2 := by
        calc t * (‖d‖ + 1) ≤ (P.b i - inner ℝ (P.n i) x) / (2 * (‖d‖ + 1)) * (‖d‖ + 1) :=
              mul_le_mul_of_nonneg_right htle (by positivity)
          _ = (P.b i - inner ℝ (P.n i) x) / 2 := by field_simp
      linarith
  choose δf hδf_pos hδf using hper
  have hMpos : 0 < P.M := by have := P.hM; omega
  have hne : (Finset.univ : Finset (Fin P.M)).Nonempty := ⟨⟨0, hMpos⟩, Finset.mem_univ _⟩
  let δ := Finset.univ.inf' hne δf
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ => hδf_pos i
  refine ⟨δ, hδ_pos, ?_⟩
  rw [P.mem_interior_iff]
  intro i
  exact hδf i δ hδ_pos (Finset.inf'_le δf (Finset.mem_univ i))

/-- Upper inclusion for `Σ(P, w)`: every shadow boundary point is either a vertex `∈ V(P)` or lies
in the relative interior of a shadow edge `e ∈ E_w`. -/
lemma IrredundantPolytope.shadowBoundary_subset_vertices_union_shadowEdges
    (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.goodDirs) :
    shadowBoundary P.carrier w.1 ⊆
      P.vertices ∪ ⋃ e ∈ P.shadowEdges w, openSegment ℝ (P.edgeP e) (P.edgeQ e) := by
  intro x hx
  have hx_fr : x ∈ frontier P.carrier := hx.1
  have hx_proj_fr : piW w.1 x ∈ frontier (piW w.1 '' P.carrier) := hx.2
  have hx_P : x ∈ P.carrier := ((P.mem_frontier_iff x).mp hx_fr).1
  by_cases h3 : 3 ≤ (P.activeSet x).card
  · exact Or.inl ⟨hx_P, h3⟩
  · right
    have h1 : 1 ≤ (P.activeSet x).card := by
      rcases ((P.mem_frontier_iff x).mp hx_fr).2 with ⟨i, hi⟩
      exact Finset.card_pos.mpr ⟨i, (P.mem_activeSet x i).mpr hi⟩
    have hcard : (P.activeSet x).card = 1 ∨ (P.activeSet x).card = 2 := by omega
    rcases hcard with hc1 | hc2
    · -- Impossible: `|I(x)| = 1` gives an interior shift along `±w` with same projection!
      exfalso
      rcases Finset.card_eq_one.mp hc1 with ⟨i, hi_eq⟩
      have hne0 : inner ℝ (P.n i) w.1 ≠ 0 := (P.mem_goodDirs_iff w).mp hw i
      let s : ℝ := if 0 < inner ℝ (P.n i) w.1 then -1 else 1
      have hneg : inner ℝ (P.n i) (s • w.1) < 0 := by
        rw [inner_smul_right]
        by_cases hpos : 0 < inner ℝ (P.n i) w.1
        · simp [s, hpos]
        · simp only [s, if_neg hpos, one_mul]
          exact lt_of_le_of_ne (not_lt.mp hpos) hne0
      obtain ⟨δ, hδ_pos, hint⟩ := P.exists_shift_mem_interior hx_P (d := s • w.1) (fun k hk => by
        rw [hi_eq, Finset.mem_singleton] at hk; subst hk; exact hneg)
      have hpi : piW w.1 (x + δ • (s • w.1)) = piW w.1 x := by
        rw [map_add, map_smul, map_smul, polytope_piW_self, smul_zero, smul_zero, add_zero]
      have hmem_int : piW w.1 x ∈ interior (piW w.1 '' P.carrier) :=
        hpi ▸ piW_image_interior_subset w.1 P.carrier ⟨_, hint, rfl⟩
      exact hx_proj_fr.2 hmem_int
    · -- `|I(x)| = 2`: write `I(x) = {i, j}` with `i < j`
      rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab, hab_eq⟩
      have hor : (a < b ∧ P.activeSet x = {a, b}) ∨ (b < a ∧ P.activeSet x = {b, a}) := by
        rcases lt_or_gt_of_ne hab with h | h
        · exact Or.inl ⟨h, hab_eq⟩
        · exact Or.inr ⟨h, by rw [hab_eq, Finset.pair_comm]⟩
      obtain ⟨i, j, hij, hact⟩ : ∃ i j : Fin P.M, i < j ∧ P.activeSet x = {i, j} := by
        rcases hor with ⟨h, heq⟩ | ⟨h, heq⟩
        · exact ⟨a, b, h, heq⟩
        · exact ⟨b, a, h, heq⟩
      have hneg : inner ℝ (P.n i) w.1 * inner ℝ (P.n j) w.1 < 0 := by
        by_contra hnot
        push Not at hnot
        have hi0 : inner ℝ (P.n i) w.1 ≠ 0 := (P.mem_goodDirs_iff w).mp hw i
        have hj0 : inner ℝ (P.n j) w.1 ≠ 0 := (P.mem_goodDirs_iff w).mp hw j
        let s : ℝ := if 0 < inner ℝ (P.n i) w.1 then -1 else 1
        have hlt_i : inner ℝ (P.n i) (s • w.1) < 0 := by
          rw [inner_smul_right]
          by_cases hpos : 0 < inner ℝ (P.n i) w.1
          · simp [s, hpos]
          · simp only [s, if_neg hpos, one_mul]
            exact lt_of_le_of_ne (not_lt.mp hpos) hi0
        have hlt_j : inner ℝ (P.n j) (s • w.1) < 0 := by
          rw [inner_smul_right]
          by_cases hpos : 0 < inner ℝ (P.n i) w.1
          · simp only [s, if_pos hpos, neg_one_mul, Left.neg_neg_iff]
            have hge : 0 ≤ inner ℝ (P.n j) w.1 := nonneg_of_mul_nonneg_right hnot hpos
            exact lt_of_le_of_ne hge hj0.symm
          · simp only [s, if_neg hpos, one_mul]
            have hlt0 : inner ℝ (P.n i) w.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hi0
            have hle : inner ℝ (P.n j) w.1 ≤ 0 := nonpos_of_mul_nonneg_right hnot hlt0
            exact lt_of_le_of_ne hle hj0
        obtain ⟨δ, _, hint⟩ := P.exists_shift_mem_interior hx_P (d := s • w.1) (fun k hk => by
          rw [hact, Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption)
        have hpi : piW w.1 (x + δ • (s • w.1)) = piW w.1 x := by
          rw [map_add, map_smul, map_smul, polytope_piW_self, smul_zero, smul_zero, add_zero]
        have hmem_int : piW w.1 x ∈ interior (piW w.1 '' P.carrier) :=
          hpi ▸ piW_image_interior_subset w.1 P.carrier ⟨_, hint, rfl⟩
        exact hx_proj_fr.2 hmem_int
      obtain ⟨hedge, hopen⟩ := P.isEdge_of_activeSet_eq_pair hx_P hij hact
      refine mem_biUnion ?_ hopen
      exact (P.mem_shadowEdges w (i, j)).mpr ⟨hedge, hneg⟩

/-- For `w ∈ P.goodDirs` and `e ∈ P.edgeFinset`, the projected endpoints are distinct. -/
lemma IrredundantPolytope.piW_edgeP_ne_edgeQ (P : IrredundantPolytope) {w : S2}
    (hw : w ∈ P.goodDirs) {e : Fin P.M × Fin P.M} (he : e ∈ P.edgeFinset) :
    piW w.1 (P.edgeP e) ≠ piW w.1 (P.edgeQ e) := by
  intro heq
  have h0 : piW w.1 (P.edgeQ e - P.edgeP e) = 0 := by rw [map_sub, heq, sub_self]
  rw [piW, Submodule.orthogonalProjectionOnto_eq_zero_iff] at h0
  have hmem : P.edgeQ e - P.edgeP e ∈ Submodule.span ℝ ({w.1} : Set R3) := by
    have hclosed : (Submodule.span ℝ ({w.1} : Set R3))ᗮᗮ = Submodule.span ℝ ({w.1} : Set R3) :=
      Submodule.orthogonal_orthogonal _
    rwa [← hclosed]
  rw [Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨t, ht⟩
  exact hw.2 e.1 e.2 (P.edgeP e) (P.edgeQ e) ((P.mem_edgeFinset e).mp he)
    (P.edgeSegment_eq_segment he) ⟨t, ht.symm⟩

/-- For `w ∈ P.goodDirs` and `e ∈ P.shadowEdges w`, the projected endpoints `π_w(p_e)` and
`π_w(q_e)` are linearly independent in `w⊥`. -/
lemma IrredundantPolytope.piW_edge_linIndep (P : IrredundantPolytope) {w : S2}
    (hw : w ∈ P.goodDirs) {e : Fin P.M × Fin P.M} (he : e ∈ P.shadowEdges w) :
    ∀ a b : ℝ, a • piW w.1 (P.edgeP e) + b • piW w.1 (P.edgeQ e) = 0 → a = 0 ∧ b = 0 := by
  have he_edge : e ∈ P.edgeFinset := ((P.mem_shadowEdges w e).mp he).1
  obtain ⟨nStar, _, hpos, hconst, _⟩ := P.exists_perp_normal_of_shadowEdge he
  have hq_eq : inner ℝ nStar (piW w.1 (P.edgeQ e)) = inner ℝ nStar (piW w.1 (P.edgeP e)) :=
    hconst (P.edgeQ e) (P.edgeQ_mem_edgeSegment he_edge)
  intro a b hab
  have h0 := congrArg (fun z : Perp w.1 => inner ℝ nStar z) hab
  simp only [inner_add_right, inner_smul_right, inner_zero_right, hq_eq] at h0
  have hab0 : a + b = 0 := by
    have : (a + b) * inner ℝ nStar (piW w.1 (P.edgeP e)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hpos.ne'
  have hb : b = -a := by linarith
  rw [hb, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hab
  have hsub_ne : piW w.1 (P.edgeP e) - piW w.1 (P.edgeQ e) ≠ 0 :=
    sub_ne_zero.mpr (P.piW_edgeP_ne_edgeQ hw he_edge)
  have ha0 : a = 0 := (smul_eq_zero.mp hab).resolve_right hsub_ne
  exact ⟨ha0, by linarith⟩

end

end Hadwiger3D
end

section
open Set Metric
open scoped Topology Pointwise

namespace Hadwiger3D

noncomputable section

/-- For any convex set `D` with `0 ∈ interior D`, scaling any `y ∈ D` by `0 ≤ r < 1` lands in
`interior D`. -/
lemma convex_smul_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hDconv : Convex ℝ D) (h0 : (0 : E) ∈ interior D)
    {y : E} (hy : y ∈ D) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r • y ∈ interior D := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0 ⊢
  rcases h0 with ⟨δ, hδ, hball⟩
  refine ⟨(1 - r) * δ, mul_pos (by linarith) hδ, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h1r : 0 < 1 - r := by linarith
  have hw : (1 - r)⁻¹ • (z - r • y) ∈ D := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1r.le)]
    calc (1 - r)⁻¹ * ‖z - r • y‖ < (1 - r)⁻¹ * ((1 - r) * δ) :=
          mul_lt_mul_of_pos_left hz (inv_pos.mpr h1r)
      _ = δ := by field_simp
  have hcomb := hDconv hy hw hr0 h1r.le (by ring)
  have heq : r • y + (1 - r) • ((1 - r)⁻¹ • (z - r • y)) = z := by
    rw [smul_smul, mul_inv_cancel₀ h1r.ne', one_smul, add_sub_cancel]
  rwa [heq] at hcomb

/-- For `w ∈ P.goodDirs`, `piW w.1` is injective on `shadowBoundary P.carrier w.1`. -/
lemma IrredundantPolytope.piW_injOn_shadowBoundary (P : IrredundantPolytope) {w : S2}
    (hw : w ∈ P.goodDirs) :
    Set.InjOn (piW w.1) (shadowBoundary P.carrier w.1) := by
  intro x hx y hy hxy
  by_contra hne
  have h0 : piW w.1 (y - x) = 0 := by rw [map_sub, hxy, sub_self]
  rw [piW, Submodule.orthogonalProjectionOnto_eq_zero_iff] at h0
  have hmem : y - x ∈ Submodule.span ℝ ({w.1} : Set R3) := by
    have hcl : (Submodule.span ℝ ({w.1} : Set R3))ᗮᗮ = Submodule.span ℝ ({w.1} : Set R3) :=
      Submodule.orthogonal_orthogonal _
    rwa [← hcl]
  rw [Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨t, ht⟩
  have hseg : segment ℝ x y ⊆ frontier P.carrier := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hxP : x ∈ P.carrier := ((P.mem_frontier_iff x).mp hx.1).1
    have hyP : y ∈ P.carrier := ((P.mem_frontier_iff y).mp hy.1).1
    have hzP : a • x + b • y ∈ P.carrier := P.carrier_isConvexBody.2.1 hxP hyP ha hb hab
    have hcl : IsClosed P.carrier := P.compact.isClosed
    rw [frontier, hcl.closure_eq]
    refine ⟨hzP, fun hint => ?_⟩
    have hpi : piW w.1 (a • x + b • y) = piW w.1 x := by
      rw [map_add, map_smul, map_smul, ← hxy, ← add_smul, hab, one_smul]
    have hmem_int : piW w.1 x ∈ interior (piW w.1 '' P.carrier) :=
      hpi ▸ piW_image_interior_subset w.1 P.carrier ⟨_, hint, rfl⟩
    exact hx.2.2 hmem_int
  exact P.goodDirs_subset_segmentFreeSet hw x hx.1 y hy.1 hne hseg ⟨t, ht.symm⟩

lemma uVec_add_two_pi {w : R3} (e1 e2 : Perp w) (θ : ℝ) :
    uVec e1 e2 (θ + 2 * Real.pi) = uVec e1 e2 θ := by
  simp [uVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma uVec_add_pi {w : R3} (e1 e2 : Perp w) (θ : ℝ) :
    uVec e1 e2 (θ + Real.pi) = -uVec e1 e2 θ := by
  simp only [uVec, Real.cos_add_pi, Real.sin_add_pi]
  module

lemma uVec_add_int_mul_two_pi {w : R3} (e1 e2 : Perp w) (θ : ℝ) (k : ℤ) :
    uVec e1 e2 (θ + k * (2 * Real.pi)) = uVec e1 e2 θ := by
  simp [uVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma radialShadowProj_periodic (K : Set R3) (w : R3) (e1 e2 : Perp w) (θ : ℝ) :
    radialShadowProj K w e1 e2 (θ + 2 * Real.pi) = radialShadowProj K w e1 e2 θ := by
  simp [radialShadowProj, uVec_add_two_pi]

lemma radialShadowCurve_periodic (K : Set R3) (w : R3) (e1 e2 : Perp w) (θ : ℝ) :
    radialShadowCurve K w e1 e2 (θ + 2 * Real.pi) = radialShadowCurve K w e1 e2 θ := by
  simp [radialShadowCurve, radialShadowProj_periodic]

lemma radialShadowCurve_add_int_mul_two_pi (K : Set R3) (w : R3) (e1 e2 : Perp w)
    (θ : ℝ) (k : ℤ) :
    radialShadowCurve K w e1 e2 (θ + k * (2 * Real.pi)) = radialShadowCurve K w e1 e2 θ := by
  simp [radialShadowCurve, radialShadowProj, uVec_add_int_mul_two_pi]

lemma inner_uVec_e1 {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (θ : ℝ) :
    inner ℝ (uVec e1 e2 θ) e1 = Real.cos θ := by
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h.2.2
  simp [uVec, inner_add_left, inner_smul_left, h.1, h21]

lemma inner_uVec_e2 {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (θ : ℝ) :
    inner ℝ (uVec e1 e2 θ) e2 = Real.sin θ := by
  simp [uVec, inner_add_left, inner_smul_left, h.2.1, h.2.2]

lemma polytope_norm_uVec {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (θ : ℝ) :
    ‖uVec e1 e2 θ‖ = 1 := by
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h.2.2
  have hsq : ‖uVec e1 e2 θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [uVec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, h.1, h.2.1, h.2.2, h21,
      one_pow, mul_one, mul_zero, add_zero, zero_add]
    have := Real.cos_sq_add_sin_sq θ
    linarith
  nlinarith [norm_nonneg (uVec e1 e2 θ)]

lemma uVec_eq_iff {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (α β : ℝ) :
    uVec e1 e2 α = uVec e1 e2 β ↔ ∃ k : ℤ, β - α = k * (2 * Real.pi) := by
  constructor
  · intro heq
    have hc : Real.cos α = Real.cos β := by
      have := congrArg (fun z : Perp w => inner ℝ z e1) heq
      rwa [inner_uVec_e1 h, inner_uVec_e1 h] at this
    have hs : Real.sin α = Real.sin β := by
      have := congrArg (fun z : Perp w => inner ℝ z e2) heq
      rwa [inner_uVec_e2 h, inner_uVec_e2 h] at this
    have hcos1 : Real.cos (β - α) = 1 := by
      rw [Real.cos_sub, ← hc, ← hs]
      have := Real.cos_sq_add_sin_sq α
      linarith
    have hsin0 : Real.sin ((β - α) / 2) = 0 := by
      have h2 := Real.cos_two_mul ((β - α) / 2)
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h2
      have hsq := Real.cos_sq_add_sin_sq ((β - α) / 2)
      nlinarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    have hβ : β = α + k * (2 * Real.pi) := by linarith
    rw [hβ, uVec_add_int_mul_two_pi]

lemma uVec_eq_of_abs_sub_lt {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2)
    {α β : ℝ} (hdist : |β - α| < 2 * Real.pi) (heq : uVec e1 e2 α = uVec e1 e2 β) :
    α = β := by
  obtain ⟨k, hk⟩ := (uVec_eq_iff h α β).mp heq
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_abs : |(k : ℝ)| < 1 := by
    rw [hk, abs_mul, abs_of_pos hpi] at hdist
    nlinarith
  have hk0 : k = 0 := by
    rw [← Int.cast_abs] at hk_abs
    have hlt : |k| < 1 := by exact_mod_cast hk_abs
    have h2 := abs_lt.mp hlt
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  linarith

/-- Any vector in `Perp w` expands in any orthonormal pair `(e1, e2)` of `Perp w` (for `w ∈ S²`). -/
lemma perp_expand {w : S2} {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2) (z : Perp w.1) :
    z = inner ℝ z e1 • e1 + inner ℝ z e2 • e2 := by
  have hw0 : w.1 ≠ 0 := by
    intro h0; have := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at this; norm_num at this
  have hdim : Module.finrank ℝ (Perp w.1) = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set R3))
    rw [finrank_span_singleton hw0, finrank_euclideanSpace_fin] at hsum
    change Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3))ᗮ = 2
    omega
  let f : Fin 2 → Perp w.1 := ![e1, e2]
  have h12 : inner ℝ (e1 : R3) (e2 : R3) = 0 := h.2.2
  have h21 : inner ℝ (e2 : R3) (e1 : R3) = 0 := by rw [real_inner_comm]; exact h12
  have horth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, h.1, h.2.1, h12, h21]
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin, hdim]
  let r : Perp w.1 := z - inner ℝ z e1 • e1 - inner ℝ z e2 • e2
  have hr_orth : ∀ i : Fin 2, inner ℝ r (f i) = 0 := by
    intro i
    fin_cases i
    · change inner ℝ r e1 = 0
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, h.1]
      rw [real_inner_comm e1 e2, h.2.2]; ring
    · change inner ℝ r e2 = 0
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, h.2.1, h.2.2]
      ring
  have hr_mem : r ∈ (Submodule.span ℝ (Set.range f))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨i, rfl⟩; rw [real_inner_comm]; exact hr_orth i
    | zero => exact inner_zero_left r
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hr_mem
  have : z - (inner ℝ z e1 • e1 + inner ℝ z e2 • e2) = 0 := by
    rw [sub_add_eq_sub_sub]; exact hr_mem
  exact sub_eq_zero.mp this

lemma norm_sq_perp_expand {w : S2} {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2)
    (z : Perp w.1) :
    ‖z‖ ^ 2 = inner ℝ z e1 ^ 2 + inner ℝ z e2 ^ 2 := by
  have h1 := perp_expand h z
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h.2.2
  conv_lhs => rw [← real_inner_self_eq_norm_sq, h1]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, h.1, h.2.1, h.2.2, h21,
    one_pow, mul_one, mul_zero, add_zero, zero_add]
  ring

/-- Polar representation of any nonzero vector `z ∈ Perp w` in the orthonormal basis `(e1, e2)`. -/
lemma exists_angle_of_ne_zero {w : S2} {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2)
    {z : Perp w.1} (hz : z ≠ 0) :
    ∃ α : ℝ, z = ‖z‖ • uVec e1 e2 α := by
  let c : ℂ := ⟨inner ℝ z e1, inner ℝ z e2⟩
  have hcnorm : ‖c‖ = ‖z‖ := by
    have h1 : ‖c‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_perp_expand h z]
      simp [c, sq]
    nlinarith [norm_nonneg c, norm_nonneg z]
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hcnorm; exact hz (norm_eq_zero.mp hcnorm.symm)
  have hnpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨Complex.arg c, ?_⟩
  conv_lhs => rw [perp_expand h z]
  simp only [uVec, smul_add, smul_smul]
  have hcos : ‖z‖ * Real.cos (Complex.arg c) = inner ℝ z e1 := by
    rw [Complex.cos_arg hc0, hcnorm]; field_simp [hnpos.ne']; rfl
  have hsin : ‖z‖ * Real.sin (Complex.arg c) = inner ℝ z e2 := by
    rw [Complex.sin_arg, hcnorm]; field_simp [hnpos.ne']; rfl
  rw [hcos, hsin]

/-- Signed 2D cross product (determinant) in `Perp w` with respect to `(e1, e2)`. -/
def cross2D {w : R3} (e1 e2 : Perp w) (a b : Perp w) : ℝ :=
  inner ℝ a e1 * inner ℝ b e2 - inner ℝ a e2 * inner ℝ b e1

lemma cross2D_uVec {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (α β : ℝ) :
    cross2D e1 e2 (uVec e1 e2 α) (uVec e1 e2 β) = Real.sin (β - α) := by
  simp only [cross2D, inner_uVec_e1 h, inner_uVec_e2 h, Real.sin_sub]
  ring

lemma cross2D_swap {w : R3} (e1 e2 a b : Perp w) :
    cross2D e1 e2 b a = -cross2D e1 e2 a b := by
  simp only [cross2D]; ring

lemma cross2D_smul_left {w : R3} (e1 e2 : Perp w) (r : ℝ) (a b : Perp w) :
    cross2D e1 e2 (r • a) b = r * cross2D e1 e2 a b := by
  simp only [cross2D, inner_smul_left, RCLike.conj_to_real]; ring

lemma cross2D_smul_right {w : R3} (e1 e2 : Perp w) (r : ℝ) (a b : Perp w) :
    cross2D e1 e2 a (r • b) = r * cross2D e1 e2 a b := by
  simp only [cross2D, inner_smul_left, RCLike.conj_to_real]; ring

lemma cross2D_ne_zero_of_linIndep {w : S2} {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2)
    {a b : Perp w.1} (hli : ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0) :
    cross2D e1 e2 a b ≠ 0 := by
  intro h0
  have ha0 : a ≠ 0 := fun ha => by
    have := hli 1 0 (by simp [ha]); norm_num at this
  set a₁ := inner ℝ a e1
  set a₂ := inner ℝ a e2
  set b₁ := inner ℝ b e1
  set b₂ := inner ℝ b e2
  have ha_exp : a = a₁ • e1 + a₂ • e2 := perp_expand h a
  have hb_exp : b = b₁ • e1 + b₂ • e2 := perp_expand h b
  have hpair : a₁ ≠ 0 ∨ a₂ ≠ 0 := by
    by_contra hboth; push Not at hboth
    rw [hboth.1, hboth.2, zero_smul, zero_smul, add_zero] at ha_exp
    exact ha0 ha_exp
  rcases hpair with ha1 | ha2
  · have hcomb : (-b₁) • a + a₁ • b = 0 := by
      rw [ha_exp, hb_exp]
      have hdet : (-b₁) * a₂ + a₁ * b₂ = 0 := by
        simp only [cross2D] at h0; linarith
      calc (-b₁) • (a₁ • e1 + a₂ • e2) + a₁ • (b₁ • e1 + b₂ • e2)
          = ((-b₁) * a₁ + a₁ * b₁) • e1 + ((-b₁) * a₂ + a₁ * b₂) • e2 := by module
        _ = 0 := by rw [hdet]; simp [mul_comm]
    exact ha1 (hli _ _ hcomb).2
  · have hcomb : (-b₂) • a + a₂ • b = 0 := by
      rw [ha_exp, hb_exp]
      have hdet : (-b₂) * a₁ + a₂ * b₁ = 0 := by
        simp only [cross2D] at h0; linarith
      calc (-b₂) • (a₁ • e1 + a₂ • e2) + a₂ • (b₁ • e1 + b₂ • e2)
          = ((-b₂) * a₁ + a₂ * b₁) • e1 + ((-b₂) * a₂ + a₂ * b₂) • e2 := by module
        _ = 0 := by rw [hdet]; simp [mul_comm]
    exact ha2 (hli _ _ hcomb).2

/-- For `w : S²`, the projected polytope `D = π_w(P)` has `0 ∈ interior D` and positive gauge on
every nonzero vector `u ∈ w⊥`. -/
lemma IrredundantPolytope.gauge_piW_pos (P : IrredundantPolytope) (w : S2) {u : Perp w.1}
    (hu : u ≠ 0) :
    0 < gauge (piW w.1 '' P.carrier) u := by
  let D : Set (Perp w.1) := piW w.1 '' P.carrier
  have hDcomp : IsCompact D := P.compact.image (piW w.1).continuous
  have h0int : (0 : Perp w.1) ∈ interior D := by
    have h0 := P.zero_mem_interior
    have := piW_image_interior_subset w.1 P.carrier ⟨0, h0, map_zero _⟩
    exact this
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0int
  rcases h0int with ⟨r, hr, hball⟩
  obtain ⟨R, hR⟩ := hDcomp.isBounded.subset_closedBall (0 : Perp w.1)
  have hRpos : 0 < max R 1 := by positivity
  have hne : {t : ℝ | 0 < t ∧ u ∈ t • D}.Nonempty := by
    let t : ℝ := 2 * ‖u‖ / r
    have htpos : 0 < t := div_pos (mul_pos two_pos (norm_pos_iff.mpr hu)) hr
    refine ⟨t, htpos, t⁻¹ • u, hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
      have heq : t⁻¹ * ‖u‖ = r / 2 := by simp only [t]; field_simp [hr.ne', (norm_pos_iff.mpr hu).ne']
      rw [heq]; linarith
    · dsimp only
      rw [smul_inv_smul₀ htpos.ne']
  have hlb : ‖u‖ / max R 1 ≤ gauge D u := by
    apply le_csInf hne
    rintro t ⟨htpos, y, hyD, rfl⟩
    have hyR : ‖y‖ ≤ max R 1 := by
      have := hR hyD
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left R 1)
    rw [norm_smul, Real.norm_of_nonneg htpos.le]
    rw [div_le_iff₀ hRpos]
    exact mul_le_mul_of_nonneg_left hyR htpos.le
  exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hu) hRpos) hlb

/-- If `z ∈ frontier (π_w(P))` is a positive multiple `c • u` (`c > 0`), then `gauge (π_w(P)) u = c⁻¹`. -/
lemma IrredundantPolytope.gauge_piW_eq_inv_of_mem_frontier (P : IrredundantPolytope) (w : S2)
    {z u : Perp w.1} (hz : z ∈ frontier (piW w.1 '' P.carrier)) {c : ℝ} (hc : 0 < c)
    (hzu : z = c • u) :
    gauge (piW w.1 '' P.carrier) u = c⁻¹ := by
  let D : Set (Perp w.1) := piW w.1 '' P.carrier
  have hDcomp : IsCompact D := P.compact.image (piW w.1).continuous
  have hDconv : Convex ℝ D := P.carrier_isConvexBody.2.1.linear_image (piW w.1).toLinearMap
  have h0int : (0 : Perp w.1) ∈ interior D :=
    piW_image_interior_subset w.1 P.carrier ⟨0, P.zero_mem_interior, map_zero _⟩
  have hzD : z ∈ D := by
    have := hz.1; rwa [hDcomp.isClosed.closure_eq] at this
  have hle : gauge D u ≤ c⁻¹ := by
    apply csInf_le ⟨0, fun t ht => le_of_lt ht.1⟩
    refine ⟨inv_pos.mpr hc, z, hzD, ?_⟩
    dsimp only
    rw [hzu, inv_smul_smul₀ hc.ne']
  have hge : c⁻¹ ≤ gauge D u := by
    by_contra hlt
    push Not at hlt
    have hne : {t : ℝ | 0 < t ∧ u ∈ t • D}.Nonempty :=
      ⟨c⁻¹, inv_pos.mpr hc, z, hzD, by dsimp only; rw [hzu, inv_smul_smul₀ hc.ne']⟩
    obtain ⟨t, ⟨htpos, y, hyD, hty⟩, htc⟩ := exists_lt_of_csInf_lt hne hlt
    have hct1 : c * t < 1 := by
      have := mul_lt_mul_of_pos_left htc hc
      rwa [mul_inv_cancel₀ hc.ne'] at this
    have hz_eq : z = (c * t) • y := by rw [hzu, ← hty, smul_smul]
    have hz_int : z ∈ interior D :=
      hz_eq ▸ convex_smul_mem_interior hDconv h0int hyD (mul_nonneg hc.le htpos.le) hct1
    exact hz.2 hz_int
  exact le_antisymm hle hge

/-- Consequently, if `z ∈ frontier (π_w(P))` lies on ray `c • uVec e1 e2 θ` (`c > 0`), then
`radialShadowProj P.carrier w.1 e1 e2 θ = z`. -/
lemma IrredundantPolytope.radialShadowProj_eq_of_mem_frontier (P : IrredundantPolytope) (w : S2)
    {e1 e2 : Perp w.1} {z : Perp w.1} (hz : z ∈ frontier (piW w.1 '' P.carrier))
    {θ c : ℝ} (hc : 0 < c) (hzu : z = c • uVec e1 e2 θ) :
    radialShadowProj P.carrier w.1 e1 e2 θ = z := by
  simp only [radialShadowProj, P.gauge_piW_eq_inv_of_mem_frontier w hz hc hzu, inv_inv]
  exact hzu.symm

/-- `radialShadowProj` is injective on any open interval of length `≤ 2π`. -/
lemma IrredundantPolytope.radialShadowProj_injOn_of_diam_lt (P : IrredundantPolytope) (w : S2)
    {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2) {S : Set ℝ}
    (hS : ∀ α ∈ S, ∀ β ∈ S, |β - α| < 2 * Real.pi) :
    Set.InjOn (radialShadowProj P.carrier w.1 e1 e2) S := by
  intro α hα β hβ heq
  have huα : uVec e1 e2 α ≠ 0 := by
    intro h0; have := polytope_norm_uVec h α; rw [h0, norm_zero] at this; norm_num at this
  have huβ : uVec e1 e2 β ≠ 0 := by
    intro h0; have := polytope_norm_uVec h β; rw [h0, norm_zero] at this; norm_num at this
  have hgα : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 α))⁻¹ :=
    inv_pos.mpr (P.gauge_piW_pos w huα)
  have hgβ : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 β))⁻¹ :=
    inv_pos.mpr (P.gauge_piW_pos w huβ)
  have hnorm := congrArg norm heq
  simp only [radialShadowProj, norm_smul, Real.norm_of_nonneg hgα.le, Real.norm_of_nonneg hgβ.le,
    polytope_norm_uVec h, mul_one] at hnorm
  have hu_eq : uVec e1 e2 α = uVec e1 e2 β := by
    simp only [radialShadowProj] at heq
    rw [hnorm] at heq
    exact smul_right_injective (Perp w.1) hgβ.ne' heq
  exact uVec_eq_of_abs_sub_lt h (hS α hα β hβ) hu_eq

/-- Exact decomposition `Σ(P, w) = ⋃_{e ∈ E_w} e_{ij}` for `w ∈ P.goodDirs`, given continuity
and image properties of `radialShadowCurve`. -/
lemma IrredundantPolytope.shadowBoundary_eq_biUnion_shadowEdges (P : IrredundantPolytope)
    {w : S2} (hw : w ∈ P.goodDirs) {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2)
    (hγ_cont : Continuous (radialShadowCurve P.carrier w.1 e1 e2))
    (hγ_img : radialShadowCurve P.carrier w.1 e1 e2 '' Set.Icc 0 (2 * Real.pi) =
      shadowBoundary P.carrier w.1)
    (hγ_mem : ∀ θ, radialShadowCurve P.carrier w.1 e1 e2 θ ∈ shadowBoundary P.carrier w.1 ∧
      piW w.1 (radialShadowCurve P.carrier w.1 e1 e2 θ) =
        radialShadowProj P.carrier w.1 e1 e2 θ) :
    shadowBoundary P.carrier w.1 = ⋃ e ∈ P.shadowEdges w, P.edgeSegment e.1 e.2 := by
  let γ := radialShadowCurve P.carrier w.1 e1 e2
  let U : Set R3 := ⋃ e ∈ P.shadowEdges w, P.edgeSegment e.1 e.2
  apply Subset.antisymm
  · intro x hx
    have hUclosed : IsClosed U := by
      apply (P.shadowEdges w).finite_toSet.isClosed_biUnion
      intro e _
      exact P.compact.isClosed.inter
        ((isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter
          (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
    have hx_img : x ∈ γ '' Set.Icc 0 (2 * Real.pi) := hγ_img.symm ▸ hx
    rcases hx_img with ⟨θ₀, _, rfl⟩
    -- On `Ioo θ₀ (θ₀ + 1)`, `γ` is injective, so `{θ ∈ Ioo θ₀ (θ₀ + 1) | γ θ ∈ P.vertices}` is finite!
    have hγ_inj : Set.InjOn γ (Set.Ioo θ₀ (θ₀ + 1)) := by
      intro α hα β hβ heq
      have hproj : radialShadowProj P.carrier w.1 e1 e2 α =
          radialShadowProj P.carrier w.1 e1 e2 β := by
        rw [← (hγ_mem α).2, ← (hγ_mem β).2]
        exact congrArg (piW w.1) heq
      apply P.radialShadowProj_injOn_of_diam_lt w h (S := Set.Ioo θ₀ (θ₀ + 1)) _ hα hβ hproj
      intro a ha b hb
      rw [abs_lt]
      have hpi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    let B : Set ℝ := {θ ∈ Set.Ioo θ₀ (θ₀ + 1) | γ θ ∈ P.vertices}
    have hBfin : B.Finite := by
      have himg : (γ '' B).Finite := P.vertices_finite.subset (by rintro _ ⟨θ, hθ, rfl⟩; exact hθ.2)
      exact Set.Finite.of_finite_image himg (hγ_inj.mono fun _ hθ => hθ.1)
    -- Pick `δ ∈ (0, 1]` such that `Ioo θ₀ (θ₀ + δ)` is disjoint from `B`
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ θ ∈ Set.Ioo θ₀ (θ₀ + δ), γ θ ∉ P.vertices := by
      by_cases hBne : B.Nonempty
      · let Bf : Finset ℝ := hBfin.toFinset
        have hBfne : Bf.Nonempty := by rcases hBne with ⟨b, hb⟩; exact ⟨b, hBfin.mem_toFinset.mpr hb⟩
        let bMin := Bf.min' hBfne
        have hbMin_mem : bMin ∈ B := hBfin.mem_toFinset.mp (Finset.min'_mem Bf hBfne)
        refine ⟨min 1 (bMin - θ₀), lt_min one_pos (by linarith [hbMin_mem.1.1]),
          min_le_left _ _, fun θ hθ hv => ?_⟩
        have hθB : θ ∈ B := ⟨⟨hθ.1, by linarith [hθ.2, min_le_left 1 (bMin - θ₀)]⟩, hv⟩
        have hle : bMin ≤ θ := Finset.min'_le Bf θ (hBfin.mem_toFinset.mpr hθB)
        linarith [hθ.2, min_le_right 1 (bMin - θ₀)]
      · rw [Set.not_nonempty_iff_eq_empty] at hBne
        refine ⟨1, one_pos, le_refl 1, fun θ hθ hv => ?_⟩
        have : θ ∈ B := ⟨hθ, hv⟩
        rw [hBne] at this; exact this
    rcases hδ_ex with ⟨δ, hδpos, _, hnoV⟩
    -- Take the sequence `θ_n = θ₀ + δ / (n + 2) → θ₀`; each `γ θ_n ∈ U`
    let seq : ℕ → ℝ := fun n => θ₀ + δ / ((n : ℝ) + 2)
    have hseq_tendsto : Filter.Tendsto seq Filter.atTop (𝓝 θ₀) := by
      have h0 : Filter.Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add h0
    have hγ_tendsto : Filter.Tendsto (fun n => γ (seq n)) Filter.atTop (𝓝 (γ θ₀)) :=
      (hγ_cont.tendsto θ₀).comp hseq_tendsto
    have hmemU : ∀ n : ℕ, γ (seq n) ∈ U := by
      intro n
      have hθ : seq n ∈ Set.Ioo θ₀ (θ₀ + δ) := by
        have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        refine ⟨by simp [seq]; positivity, ?_⟩
        simp only [seq, add_lt_add_iff_left]
        exact div_lt_self hδpos hn2
      have hsub := P.shadowBoundary_subset_vertices_union_shadowEdges hw (hγ_mem (seq n)).1
      rcases hsub with hv | hopen
      · exact absurd hv (hnoV (seq n) hθ)
      · rcases mem_iUnion₂.mp hopen with ⟨e, he, hze⟩
        have he_edge : e ∈ P.edgeFinset := ((P.mem_shadowEdges w e).mp he).1
        refine mem_biUnion he ?_
        rw [P.edgeSegment_eq_segment he_edge]
        exact openSegment_subset_segment ℝ _ _ hze
    exact hUclosed.mem_of_tendsto hγ_tendsto (Filter.Eventually.of_forall hmemU)
  · intro x hx
    rcases mem_iUnion₂.mp hx with ⟨e, he, hxe⟩
    exact P.edgeSegment_subset_shadowBoundary he hxe

end

end Hadwiger3D
end

section
open Set Metric
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

/-- Shifting the argument of a curve shifts the interval of `curveVar`. -/
lemma curveVar_comp_add (C : Set R3) (γ : ℝ → R3) (d a b : ℝ) :
    curveVar C (fun θ => γ (θ + d)) a b = curveVar C γ (a + d) (b + d) := by
  unfold curveVar
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun hmem => ?_
    let t' : Fin (n + 1) → ℝ := fun i => t i + d
    have ht' : Monotone t' := fun i j hij => by dsimp only [t']; linarith [ht hij]
    have hmem' : ∀ i, t' i ∈ Set.Icc (a + d) (b + d) := fun i =>
      ⟨by dsimp only [t']; linarith [(hmem i).1], by dsimp only [t']; linarith [(hmem i).2]⟩
    exact le_iSup_of_le n <| le_iSup_of_le t' <| le_iSup_of_le ht' <| le_iSup_of_le hmem' le_rfl
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun hmem => ?_
    let t' : Fin (n + 1) → ℝ := fun i => t i - d
    have ht' : Monotone t' := fun i j hij => sub_le_sub_right (ht hij) d
    have hmem' : ∀ i, t' i ∈ Set.Icc a b := fun i =>
      ⟨by linarith [(hmem i).1], by linarith [(hmem i).2]⟩
    have heq : (∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc)))) =
        ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t' i.succ + d) - γ (t' i.castSucc + d))) := by
      congr 1; ext i; simp [t']
    rw [heq]
    exact le_iSup_of_le n <| le_iSup_of_le t' <| le_iSup_of_le ht' <| le_iSup_of_le hmem' le_rfl

/-- For a `2π`-periodic curve `γ`, `curveVar` over `[θ₀, θ₀ + 2π]` equals `curveVar` over `[0, 2π]`. -/
lemma curveVar_periodic_shift {C : Set R3} {γ : ℝ → R3}
    (hper : ∀ θ, γ (θ + 2 * Real.pi) = γ θ)
    (hadd : ∀ a b c, a ≤ b → b ≤ c → curveVar C γ a c = curveVar C γ a b + curveVar C γ b c)
    (θ₀ : ℝ) :
    curveVar C γ θ₀ (θ₀ + 2 * Real.pi) = curveVar C γ 0 (2 * Real.pi) := by
  have hper_int : ∀ (k : ℤ) (θ : ℝ), γ (θ + k * (2 * Real.pi)) = γ θ := by
    intro k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      have : θ + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) = (θ + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [this, hper, ih]
    | pred n ih =>
      intro θ
      have h1 : γ (θ + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi) =
          γ (θ + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi)) := hper _
      have h2 : θ + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi =
          θ + (-(n : ℤ) : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [← h1, h2, ih]
  have hpi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ₀ / (2 * Real.pi)⌋
  let r : ℝ := θ₀ - k * (2 * Real.pi)
  have hr0 : 0 ≤ r := by
    have := Int.floor_le (θ₀ / (2 * Real.pi))
    have := (le_div_iff₀ hpi).mp this
    linarith
  have hr1 : r < 2 * Real.pi := by
    have := Int.lt_floor_add_one (θ₀ / (2 * Real.pi))
    have := (div_lt_iff₀ hpi).mp this
    linarith
  have hshift1 : curveVar C γ θ₀ (θ₀ + 2 * Real.pi) = curveVar C γ r (r + 2 * Real.pi) := by
    have h1 : curveVar C (fun θ => γ (θ + k * (2 * Real.pi))) r (r + 2 * Real.pi) =
        curveVar C γ (r + k * (2 * Real.pi)) (r + 2 * Real.pi + k * (2 * Real.pi)) :=
      curveVar_comp_add C γ (k * (2 * Real.pi)) r (r + 2 * Real.pi)
    have hfn : (fun θ => γ (θ + k * (2 * Real.pi))) = γ := funext (hper_int k)
    rw [hfn] at h1
    have hle1 : r + k * (2 * Real.pi) = θ₀ := by simp [r]
    have hle2 : r + 2 * Real.pi + k * (2 * Real.pi) = θ₀ + 2 * Real.pi := by simp [r]; ring
    rw [hle1, hle2] at h1
    exact h1.symm
  have hshift2 : curveVar C γ (2 * Real.pi) (2 * Real.pi + r) = curveVar C γ 0 r := by
    have h1 := curveVar_comp_add C γ (2 * Real.pi) 0 r
    have hfn : (fun θ => γ (θ + 2 * Real.pi)) = γ := funext hper
    rw [hfn, zero_add, add_comm r (2 * Real.pi)] at h1
    exact h1.symm
  rw [hshift1, hadd r (2 * Real.pi) (r + 2 * Real.pi) hr1.le (by linarith),
    add_comm r (2 * Real.pi), hshift2, add_comm, hadd 0 r (2 * Real.pi) hr0 hr1.le]

/-- Helper: telescoping sum over `Fin n`. -/
private lemma sum_fin_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hsucc : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun i => rfl
    simp_rw [hsucc]
    rw [ih (fun i => f i.castSucc)]
    rw [Fin.succ_last, Fin.castSucc_zero]
    ring

/-- Exact `curveVar` along a collinear monotone parameterization `γ θ = p + s θ • v`. -/
lemma curveVar_monotone_segment {C : Set R3} {γ : ℝ → R3} {p v : R3} {s : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hg_nonneg : ∀ x, 0 ≤ gauge C x)
    (hg_smul : ∀ r : ℝ, 0 ≤ r → ∀ x, gauge C (r • x) = r * gauge C x)
    (hγ : ∀ θ ∈ Set.Icc a b, γ θ = p + s θ • v)
    (hs : MonotoneOn s (Set.Icc a b)) :
    curveVar C γ a b = ENNReal.ofReal ((s b - s a) * gauge C v) := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun hmem => ?_
    have hterm : ∀ i : Fin n,
        gauge C (γ (t i.succ) - γ (t i.castSucc)) =
          (s (t i.succ) - s (t i.castSucc)) * gauge C v := by
      intro i
      rw [hγ _ (hmem i.succ), hγ _ (hmem i.castSucc)]
      have hdiff : (p + s (t i.succ) • v) - (p + s (t i.castSucc) • v) =
          (s (t i.succ) - s (t i.castSucc)) • v := by module
      rw [hdiff]
      have hds : 0 ≤ s (t i.succ) - s (t i.castSucc) :=
        sub_nonneg.mpr (hs (hmem i.castSucc) (hmem i.succ) (ht (Fin.castSucc_le_succ i)))
      exact hg_smul _ hds v
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hs (hmem i.castSucc) (hmem i.succ) (ht (Fin.castSucc_le_succ i))))
        (hg_nonneg v)]
    rw [← Finset.sum_mul, sum_fin_sub (fun i => s (t i))]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (hg_nonneg v)
    have h1 : s a ≤ s (t 0) := hs (left_mem_Icc.mpr hab) (hmem 0) (hmem 0).1
    have h2 : s (t (Fin.last n)) ≤ s b := hs (hmem _) (right_mem_Icc.mpr hab) (hmem _).2
    linarith
  · let t : Fin 2 → ℝ := ![a, b]
    have ht : Monotone t := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [t, hab] at hij ⊢
    have hmem : ∀ i : Fin 2, t i ∈ Set.Icc a b := by
      intro i; fin_cases i
      · exact left_mem_Icc.mpr hab
      · exact right_mem_Icc.mpr hab
    refine le_trans ?_ (le_iSup_of_le 1 <| le_iSup_of_le t <| le_iSup_of_le ht <|
      le_iSup_of_le hmem le_rfl)
    simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero]
    change ENNReal.ofReal ((s b - s a) * gauge C v) ≤ ENNReal.ofReal (gauge C (γ b - γ a))
    rw [hγ b (right_mem_Icc.mpr hab), hγ a (left_mem_Icc.mpr hab)]
    have hdiff : (p + s b • v) - (p + s a • v) = (s b - s a) • v := by module
    rw [hdiff, hg_smul _ (sub_nonneg.mpr (hs (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)) v]

/-- Additivity of `curveVar` over a finite tiling of `[A, B]` by closed intervals with pairwise
disjoint interiors. -/
lemma curveVar_tiling {α : Type*} [DecidableEq α] {C : Set R3} {γ : ℝ → R3}
    (hadd : ∀ a b c, a ≤ b → b ≤ c → curveVar C γ a c = curveVar C γ a b + curveVar C γ b c)
    {l r : α → ℝ} :
    ∀ (k : ℕ) (S : Finset α) (A B : ℝ),
      S.card = k → A < B →
      (∀ e ∈ S, A ≤ l e ∧ l e < r e ∧ r e ≤ B) →
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint (Set.Ioo (l e₁) (r e₁)) (Set.Ioo (l e₂) (r e₂))) →
      (⋃ e ∈ S, Set.Icc (l e) (r e) = Set.Icc A B) →
      curveVar C γ A B = ∑ e ∈ S, curveVar C γ (l e) (r e) := by
  intro k
  induction k with
  | zero =>
    intro S A B hcard hAB _ _ hcov
    rw [Finset.card_eq_zero.mp hcard] at hcov
    have hA : A ∈ Set.Icc A B := left_mem_Icc.mpr hAB.le
    rw [← hcov] at hA
    simp at hA
  | succ m ih =>
    intro S A B hcard hAB hbounds hdisj hcov
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e₀, he₀, hmin⟩ := Finset.exists_min_image S l hSne
    -- Show `l e₀ = A`
    have hl0 : l e₀ = A := by
      have hA : A ∈ ⋃ e ∈ S, Set.Icc (l e) (r e) := hcov ▸ left_mem_Icc.mpr hAB.le
      rcases mem_iUnion₂.mp hA with ⟨e₁, he₁, hAe₁⟩
      exact le_antisymm ((hmin e₁ he₁).trans hAe₁.1) (hbounds e₀ he₀).1
    -- For every other `e ∈ S.erase e₀`, `r e₀ ≤ l e`
    have hright : ∀ e ∈ S.erase e₀, r e₀ ≤ l e := by
      intro e he
      have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
      have heS : e ∈ S := (Finset.mem_erase.mp he).2
      by_contra hlt
      push Not at hlt
      have hle0 : l e₀ ≤ l e := hmin e heS
      have hlt_r : l e < min (r e₀) (r e) := lt_min hlt (hbounds e heS).2.1
      let mid : ℝ := (l e + min (r e₀) (r e)) / 2
      have h1 : mid ∈ Set.Ioo (l e₀) (r e₀) :=
        ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith [min_le_left (r e₀) (r e)]⟩
      have h2 : mid ∈ Set.Ioo (l e) (r e) :=
        ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith [min_le_right (r e₀) (r e)]⟩
      exact Set.disjoint_left.mp (hdisj e₀ he₀ e heS hne.symm) h1 h2
    rcases eq_or_lt_of_le (hbounds e₀ he₀).2.2 with hrB | hrB
    · -- `r e₀ = B`: then `S = {e₀}`
      have herase : S.erase e₀ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have h1 := hright e he
        have h2 := hbounds e (Finset.mem_erase.mp he).2
        linarith
      rw [← Finset.add_sum_erase S _ he₀, herase, Finset.sum_empty, add_zero, hl0, hrB]
    · -- `r e₀ < B`: recurse on `S' = S.erase e₀` tiling `[r e₀, B]`
      let S' := S.erase e₀
      have hcard' : S'.card = m := by rw [Finset.card_erase_of_mem he₀, hcard]; omega
      have hcov' : ⋃ e ∈ S', Set.Icc (l e) (r e) = Set.Icc (r e₀) B := by
        apply Subset.antisymm
        · intro t ht
          rcases mem_iUnion₂.mp ht with ⟨e, he, hte⟩
          exact ⟨(hright e he).trans hte.1, hte.2.trans (hbounds e (Finset.mem_erase.mp he).2).2.2⟩
        · intro t ht
          rcases eq_or_lt_of_le ht.1 with rfl | hgt
          · -- `t = r e₀`: approach from the right inside `(r e₀, B)` using closedness of finite union
            have hcl : IsClosed (⋃ e ∈ S', Set.Icc (l e) (r e)) :=
              S'.finite_toSet.isClosed_biUnion fun e _ => isClosed_Icc
            let seq : ℕ → ℝ := fun n => r e₀ + (B - r e₀) / ((n : ℝ) + 2)
            have htend : Filter.Tendsto seq Filter.atTop (𝓝 (r e₀)) := by
              have h0 : Filter.Tendsto (fun n : ℕ => (B - r e₀) / ((n : ℝ) + 2))
                  Filter.atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop
                  (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
              simpa using tendsto_const_nhds.add h0
            refine hcl.mem_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
            have hpos : 0 < B - r e₀ := by linarith
            have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hltB : seq n < B := by
              simp only [seq]
              linarith [div_lt_self hpos hn2]
            have hgt0 : r e₀ < seq n := by simp only [seq]; linarith [div_pos hpos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
            have hmemAB : seq n ∈ Set.Icc A B := ⟨(hbounds e₀ he₀).1.trans ((hbounds e₀ he₀).2.1.le.trans hgt0.le), hltB.le⟩
            rcases mem_iUnion₂.mp (hcov.symm ▸ hmemAB) with ⟨e, heS, hte⟩
            have hne : e ≠ e₀ := by intro heq; subst heq; linarith [hte.2]
            exact mem_biUnion (Finset.mem_erase.mpr ⟨hne, heS⟩) hte
          · have hmemAB : t ∈ Set.Icc A B :=
              ⟨(hbounds e₀ he₀).1.trans ((hbounds e₀ he₀).2.1.le.trans hgt.le), ht.2⟩
            rcases mem_iUnion₂.mp (hcov.symm ▸ hmemAB) with ⟨e, heS, hte⟩
            have hne : e ≠ e₀ := by intro heq; subst heq; linarith [hte.2]
            exact mem_biUnion (Finset.mem_erase.mpr ⟨hne, heS⟩) hte
      have hih := ih S' (r e₀) B hcard' hrB
        (fun e he => ⟨hright e he, (hbounds e (Finset.mem_erase.mp he).2).2.1,
          (hbounds e (Finset.mem_erase.mp he).2).2.2⟩)
        (fun e₁ he₁ e₂ he₂ hne => hdisj e₁ (Finset.mem_erase.mp he₁).2 e₂
          (Finset.mem_erase.mp he₂).2 hne)
        hcov'
      rw [← Finset.add_sum_erase S _ he₀, ← hih, hl0]
      exact hadd A (r e₀) B (hl0 ▸ (hbounds e₀ he₀).2.1.le) hrB.le

/-- Algebraic ray-segment parameterization lemma: given `0 < Δ < π`, `ra > 0`, `rb > 0`, and
vectors `za = ra • uVec α`, `zb = rb • uVec (α + Δ)`, the explicit monotone parameter `s φ` maps
`φ ∈ [0, Δ]` onto `[za, zb]` along the positive ray `uVec (α + φ)`. -/
private lemma oriented_segment_ray_param {w : S2} {e1 e2 : Perp w.1}
    (h : IsOrthonormalPair e1 e2) {za zb : Perp w.1} {α Δ ra rb : ℝ}
    (hra : 0 < ra) (hrb : 0 < rb) (hΔ0 : 0 < Δ) (hΔpi : Δ < Real.pi)
    (hza : za = ra • uVec e1 e2 α) (hzb : zb = rb • uVec e1 e2 (α + Δ)) :
    let s : ℝ → ℝ := fun φ =>
      (ra * Real.sin φ) / (ra * Real.sin φ + rb * Real.sin (Δ - φ))
    s 0 = 0 ∧ s Δ = 1 ∧ MonotoneOn s (Set.Icc 0 Δ) ∧
    (∀ φ ∈ Set.Icc 0 Δ, s φ ∈ Set.Icc 0 1) ∧
    (∀ φ ∈ Set.Ioo 0 Δ, s φ ∈ Set.Ioo 0 1) ∧
    (∀ φ ∈ Set.Icc 0 Δ, ∃ r : ℝ, 0 < r ∧ (1 - s φ) • za + s φ • zb = r • uVec e1 e2 (α + φ)) := by
  intro s
  have hsinΔ : 0 < Real.sin Δ := Real.sin_pos_of_pos_of_lt_pi hΔ0 hΔpi
  have hden_pos : ∀ φ ∈ Set.Icc 0 Δ, 0 < ra * Real.sin φ + rb * Real.sin (Δ - φ) := by
    intro φ hφ
    have h1 : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (hφ.2.trans hΔpi.le)
    have h2 : 0 ≤ Real.sin (Δ - φ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.2]) (by linarith [hφ.1, hΔpi])
    rcases eq_or_lt_of_le hφ.1 with rfl | hpos
    · simp only [Real.sin_zero, mul_zero, zero_add, sub_zero]
      exact mul_pos hrb hsinΔ
    · have h1' : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi hpos (lt_of_le_of_lt hφ.2 hΔpi)
      have : 0 < ra * Real.sin φ := mul_pos hra h1'
      have : 0 ≤ rb * Real.sin (Δ - φ) := mul_nonneg hrb.le h2
      linarith
  have hs0 : s 0 = 0 := by simp [s]
  have hsΔ : s Δ = 1 := by
    simp only [s, sub_self, Real.sin_zero, mul_zero, add_zero]
    exact div_self (mul_pos hra hsinΔ).ne'
  have hs_mono : MonotoneOn s (Set.Icc 0 Δ) := by
    intro φ₁ hφ₁ φ₂ hφ₂ h12
    have hd1 := hden_pos φ₁ hφ₁
    have hd2 := hden_pos φ₂ hφ₂
    have hdiff : s φ₂ - s φ₁ =
        ra * rb * Real.sin Δ * Real.sin (φ₂ - φ₁) /
          ((ra * Real.sin φ₁ + rb * Real.sin (Δ - φ₁)) *
           (ra * Real.sin φ₂ + rb * Real.sin (Δ - φ₂))) := by
      simp only [s]
      rw [div_sub_div _ _ hd2.ne' hd1.ne']
      have htrig : Real.sin φ₂ * Real.sin (Δ - φ₁) - Real.sin φ₁ * Real.sin (Δ - φ₂) =
          Real.sin Δ * Real.sin (φ₂ - φ₁) := by
        simp only [Real.sin_sub]; ring
      have hnum : ra * Real.sin φ₂ * (ra * Real.sin φ₁ + rb * Real.sin (Δ - φ₁)) -
          (ra * Real.sin φ₂ + rb * Real.sin (Δ - φ₂)) * (ra * Real.sin φ₁) =
          ra * rb * (Real.sin φ₂ * Real.sin (Δ - φ₁) - Real.sin φ₁ * Real.sin (Δ - φ₂)) := by ring
      rw [hnum, htrig]
      ring
    have hsin12 : 0 ≤ Real.sin (φ₂ - φ₁) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hφ₁.1, hφ₂.2, hΔpi])
    have hnn : 0 ≤ s φ₂ - s φ₁ := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hra.le hrb.le) hsinΔ.le) hsin12)
        (mul_pos hd1 hd2).le
    linarith
  have hs_Icc : ∀ φ ∈ Set.Icc 0 Δ, s φ ∈ Set.Icc 0 1 := fun φ hφ =>
    ⟨hs0 ▸ hs_mono (left_mem_Icc.mpr hΔ0.le) hφ hφ.1,
     hsΔ ▸ hs_mono hφ (right_mem_Icc.mpr hΔ0.le) hφ.2⟩
  have hs_Ioo : ∀ φ ∈ Set.Ioo 0 Δ, s φ ∈ Set.Ioo 0 1 := by
    intro φ hφ
    have h1 : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 (hφ.2.trans hΔpi)
    have h2 : 0 < Real.sin (Δ - φ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.2]) (by linarith [hφ.1, hΔpi])
    have hd := hden_pos φ (Ioo_subset_Icc_self hφ)
    refine ⟨div_pos (mul_pos hra h1) hd, ?_⟩
    rw [div_lt_one hd]
    linarith [mul_pos hrb h2]
  have hray : ∀ φ ∈ Set.Icc 0 Δ, ∃ r : ℝ, 0 < r ∧ (1 - s φ) • za + s φ • zb = r • uVec e1 e2 (α + φ) := by
    intro φ hφ
    have hd := hden_pos φ hφ
    refine ⟨ra * rb * Real.sin Δ / (ra * Real.sin φ + rb * Real.sin (Δ - φ)),
      div_pos (mul_pos (mul_pos hra hrb) hsinΔ) hd, ?_⟩
    have h1s : 1 - s φ = (rb * Real.sin (Δ - φ)) / (ra * Real.sin φ + rb * Real.sin (Δ - φ)) := by
      simp only [s]; field_simp [hd.ne']; ring
    rw [hza, hzb, h1s]
    -- Verify equality in the orthonormal basis `(e1, e2)`
    set lhs : Perp w.1 :=
      (rb * Real.sin (Δ - φ) / (ra * Real.sin φ + rb * Real.sin (Δ - φ))) • (ra • uVec e1 e2 α) +
        s φ • (rb • uVec e1 e2 (α + Δ))
    set rhs : Perp w.1 :=
      (ra * rb * Real.sin Δ / (ra * Real.sin φ + rb * Real.sin (Δ - φ))) • uVec e1 e2 (α + φ)
    have hcomb1 : inner ℝ lhs e1 = inner ℝ rhs e1 := by
      simp only [lhs, rhs, s, inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_uVec_e1 h]
      field_simp [hd.ne']
      simp only [Real.sin_sub, Real.cos_add]; ring
    have hcomb2 : inner ℝ lhs e2 = inner ℝ rhs e2 := by
      simp only [lhs, rhs, s, inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_uVec_e2 h]
      field_simp [hd.ne']
      simp only [Real.sin_sub, Real.sin_add]; ring
    rw [perp_expand h lhs, perp_expand h rhs, hcomb1, hcomb2]
  exact ⟨hs0, hsΔ, hs_mono, hs_Icc, hs_Ioo, hray⟩

/-- Every point on a positively-oriented projected segment `[ra • uVec α, rb • uVec (α + Δ)]`
lies on a positive ray `uVec (α + φ)` for some `φ ∈ [0, Δ]`. -/
private lemma mem_segment_exists_ray_angle {w : S2} {e1 e2 : Perp w.1}
    (h : IsOrthonormalPair e1 e2) {za zb z : Perp w.1} {α Δ ra rb : ℝ}
    (hra : 0 < ra) (hrb : 0 < rb) (hΔ0 : 0 < Δ) (hΔpi : Δ < Real.pi)
    (hza : za = ra • uVec e1 e2 α) (hzb : zb = rb • uVec e1 e2 (α + Δ))
    (hz : z ∈ segment ℝ za zb) :
    ∃ φ ∈ Set.Icc 0 Δ, ∃ r : ℝ, 0 < r ∧ z = r • uVec e1 e2 (α + φ) := by
  have hsinΔ : 0 < Real.sin Δ := Real.sin_pos_of_pos_of_lt_pi hΔ0 hΔpi
  have hcross_pos : 0 < cross2D e1 e2 za zb := by
    rw [hza, hzb, cross2D_smul_left, cross2D_smul_right, cross2D_uVec h]
    have : α + Δ - α = Δ := by ring
    rw [this]; positivity
  rcases hz with ⟨c₁, c₂, hc₁, hc₂, hc12, rfl⟩
  have hz0 : c₁ • za + c₂ • zb ≠ 0 := by
    intro h0
    have hca : cross2D e1 e2 za (c₁ • za + c₂ • zb) = 0 := by simp [h0, cross2D]
    have hcb : cross2D e1 e2 (c₁ • za + c₂ • zb) zb = 0 := by simp [h0, cross2D]
    have h1 : cross2D e1 e2 za (c₁ • za + c₂ • zb) = c₂ * cross2D e1 e2 za zb := by
      simp only [cross2D, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
    have h2 : cross2D e1 e2 (c₁ • za + c₂ • zb) zb = c₁ * cross2D e1 e2 za zb := by
      simp only [cross2D, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
    rw [h1] at hca; rw [h2] at hcb
    have : c₂ = 0 := (mul_eq_zero.mp hca).resolve_right hcross_pos.ne'
    have : c₁ = 0 := (mul_eq_zero.mp hcb).resolve_right hcross_pos.ne'
    linarith
  obtain ⟨θ₀, hθ₀⟩ := exists_angle_of_ne_zero h hz0
  have hpi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(θ₀ - α) / (2 * Real.pi)⌋
  let φ : ℝ := θ₀ - α - k * (2 * Real.pi)
  have hφ0 : 0 ≤ φ := by
    have := (le_div_iff₀ hpi).mp (Int.floor_le ((θ₀ - α) / (2 * Real.pi)))
    linarith
  have hφ2pi : φ < 2 * Real.pi := by
    have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((θ₀ - α) / (2 * Real.pi)))
    linarith
  have hnorm_pos : 0 < ‖c₁ • za + c₂ • zb‖ := norm_pos_iff.mpr hz0
  have hz_eq : c₁ • za + c₂ • zb = ‖c₁ • za + c₂ • zb‖ • uVec e1 e2 (α + φ) := by
    have heq : θ₀ = (α + φ) + k * (2 * Real.pi) := by simp [φ]; ring
    conv_lhs => rw [hθ₀]
    rw [heq, uVec_add_int_mul_two_pi]
  have hsin_φ : 0 ≤ Real.sin φ := by
    have h1 : 0 ≤ cross2D e1 e2 za (c₁ • za + c₂ • zb) := by
      have : cross2D e1 e2 za (c₁ • za + c₂ • zb) = c₂ * cross2D e1 e2 za zb := by
        simp only [cross2D, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
      rw [this]; exact mul_nonneg hc₂ hcross_pos.le
    rw [hz_eq, hza, cross2D_smul_left, cross2D_smul_right, cross2D_uVec h] at h1
    have hsub : α + φ - α = φ := by ring
    rw [hsub] at h1
    have hpos : 0 < ra * ‖c₁ • za + c₂ • zb‖ := mul_pos hra hnorm_pos
    have h1' : 0 ≤ (ra * ‖c₁ • za + c₂ • zb‖) * Real.sin φ := by
      have hnorm_eq : ‖c₁ • ra • uVec e1 e2 α + c₂ • zb‖ = ‖c₁ • za + c₂ • zb‖ := by rw [← hza]
      rw [hnorm_eq] at h1; linarith
    exact nonneg_of_mul_nonneg_right h1' hpos
  have hφ_le_pi : φ ≤ Real.pi := by
    by_contra hgt; push Not at hgt
    have hneg : Real.sin φ < 0 := by
      have : Real.sin (φ - Real.pi) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    linarith
  have hsin_Δφ : 0 ≤ Real.sin (Δ - φ) := by
    have h1 : 0 ≤ cross2D e1 e2 (c₁ • za + c₂ • zb) zb := by
      have : cross2D e1 e2 (c₁ • za + c₂ • zb) zb = c₁ * cross2D e1 e2 za zb := by
        simp only [cross2D, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
      rw [this]; exact mul_nonneg hc₁ hcross_pos.le
    rw [hz_eq, hzb, cross2D_smul_left, cross2D_smul_right, cross2D_uVec h] at h1
    have hsub : α + Δ - (α + φ) = Δ - φ := by ring
    rw [hsub] at h1
    have hpos : 0 < ‖c₁ • za + c₂ • zb‖ * rb := mul_pos hnorm_pos hrb
    have h1' : 0 ≤ (‖c₁ • za + c₂ • zb‖ * rb) * Real.sin (Δ - φ) := by
      have hnorm_eq : ‖c₁ • za + c₂ • rb • uVec e1 e2 (α + Δ)‖ = ‖c₁ • za + c₂ • zb‖ := by rw [← hzb]
      rw [hnorm_eq] at h1; linarith
    exact nonneg_of_mul_nonneg_right h1' hpos
  have hφ_le_Δ : φ ≤ Δ := by
    by_contra hgt; push Not at hgt
    have hneg : Real.sin (Δ - φ) < 0 := by
      have : Real.sin (φ - Δ) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hneg' : Real.sin (Δ - φ) = -Real.sin (φ - Δ) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
    linarith
  exact ⟨φ, ⟨hφ0, hφ_le_Δ⟩, ‖c₁ • za + c₂ • zb‖, hnorm_pos, hz_eq⟩

/-- Lemma 6.4(ii) (parameterized by `Prelims` gauge/curveVar properties and `SegmentFree`
`radialShadowCurve_spec` properties): for `w ∈ P.goodDirs`, orthonormal `(e1, e2)` in `Perp w.1`,
the `C`-variation of `radialShadowCurve P.carrier w.1 e1 e2` on `[0, 2π]` equals the sum of
`gauge C (P.edgeQ e - P.edgeP e)` over `e ∈ P.shadowEdges w`. -/
theorem polytope_shadowCurve_var_aux (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.goodDirs)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) {C : Set R3}
    (hg_nonneg : ∀ x, 0 ≤ gauge C x)
    (hg_smul : ∀ r : ℝ, 0 ≤ r → ∀ x, gauge C (r • x) = r * gauge C x)
    (hg_sym : ∀ x, gauge C (-x) = gauge C x)
    (hvar_add : ∀ a b c, a ≤ b → b ≤ c →
      curveVar C (radialShadowCurve P.carrier w.1 e1 e2) a c =
        curveVar C (radialShadowCurve P.carrier w.1 e1 e2) a b +
        curveVar C (radialShadowCurve P.carrier w.1 e1 e2) b c)
    (hγ_cont : Continuous (radialShadowCurve P.carrier w.1 e1 e2))
    (hγ_img : radialShadowCurve P.carrier w.1 e1 e2 '' Set.Icc 0 (2 * Real.pi) =
      shadowBoundary P.carrier w.1)
    (hγ_mem : ∀ θ, radialShadowCurve P.carrier w.1 e1 e2 θ ∈ shadowBoundary P.carrier w.1 ∧
      piW w.1 (radialShadowCurve P.carrier w.1 e1 e2 θ) =
        radialShadowProj P.carrier w.1 e1 e2 θ) :
    curveVar C (radialShadowCurve P.carrier w.1 e1 e2) 0 (2 * Real.pi) =
      ENNReal.ofReal (∑ e ∈ P.edgeFinset,
        if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
          gauge C (P.edgeQ e - P.edgeP e)
        else 0) := by
  let γ := radialShadowCurve P.carrier w.1 e1 e2
  have hSigma := P.shadowBoundary_eq_biUnion_shadowEdges hw horth hγ_cont hγ_img hγ_mem
  have hpi_inj := P.piW_injOn_shadowBoundary hw
  -- `P.shadowEdges w` is nonempty since `γ 0 ∈ Σ(P, w)`
  have hEw_ne : (P.shadowEdges w).Nonempty := by
    have h0 := (hγ_mem 0).1
    rw [hSigma] at h0
    rcases mem_iUnion₂.mp h0 with ⟨e, he, _⟩
    exact ⟨e, he⟩
  -- For each `e ∈ P.shadowEdges w`, construct oriented endpoints `(a, b)` and angle data `(α, Δ)`
  have hedge_data : ∀ e ∈ P.shadowEdges w,
      ∃ (a b : R3) (α Δ : ℝ),
        0 < Δ ∧ Δ < Real.pi ∧
        segment ℝ a b = P.edgeSegment e.1 e.2 ∧
        openSegment ℝ a b = openSegment ℝ (P.edgeP e) (P.edgeQ e) ∧
        gauge C (b - a) = gauge C (P.edgeQ e - P.edgeP e) ∧
        0 < ‖piW w.1 a‖ ∧ 0 < ‖piW w.1 b‖ ∧
        piW w.1 a = ‖piW w.1 a‖ • uVec e1 e2 α ∧
        piW w.1 b = ‖piW w.1 b‖ • uVec e1 e2 (α + Δ) := by
    intro e he
    have he_edge : e ∈ P.edgeFinset := ((P.mem_shadowEdges w e).mp he).1
    have hli := P.piW_edge_linIndep hw he
    have hcr_ne : cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e)) ≠ 0 :=
      cross2D_ne_zero_of_linIndep horth hli
    let a : R3 := if 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      then P.edgeP e else P.edgeQ e
    let b : R3 := if 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      then P.edgeQ e else P.edgeP e
    have hcr_pos : 0 < cross2D e1 e2 (piW w.1 a) (piW w.1 b) := by
      by_cases hpos : 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      · simp [a, b, hpos]
      · simp only [a, b, if_neg hpos]
        rw [cross2D_swap]
        exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hcr_ne)
    have hseg : segment ℝ a b = P.edgeSegment e.1 e.2 := by
      by_cases hpos : 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      · simp [a, b, hpos, P.edgeSegment_eq_segment he_edge]
      · simp [a, b, hpos, segment_symm, P.edgeSegment_eq_segment he_edge]
    have hopen : openSegment ℝ a b = openSegment ℝ (P.edgeP e) (P.edgeQ e) := by
      by_cases hpos : 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      · simp [a, b, hpos]
      · simp [a, b, hpos, openSegment_symm]
    have hgauge : gauge C (b - a) = gauge C (P.edgeQ e - P.edgeP e) := by
      by_cases hpos : 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      · simp [a, b, hpos]
      · simp only [a, b, if_neg hpos]
        rw [← neg_sub (P.edgeQ e) (P.edgeP e), hg_sym]
    have ha0 : piW w.1 a ≠ 0 := fun h0 => by simp [h0, cross2D] at hcr_pos
    have hb0 : piW w.1 b ≠ 0 := fun h0 => by simp [h0, cross2D] at hcr_pos
    obtain ⟨α, hα⟩ := exists_angle_of_ne_zero horth ha0
    obtain ⟨β₀, hβ₀⟩ := exists_angle_of_ne_zero horth hb0
    have hpi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := ⌊(β₀ - α) / (2 * Real.pi)⌋
    let Δ : ℝ := β₀ - α - k * (2 * Real.pi)
    have hΔ0_ge : 0 ≤ Δ := by
      have := (le_div_iff₀ hpi).mp (Int.floor_le ((β₀ - α) / (2 * Real.pi)))
      linarith
    have hΔ2pi : Δ < 2 * Real.pi := by
      have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((β₀ - α) / (2 * Real.pi)))
      linarith
    have hβ : piW w.1 b = ‖piW w.1 b‖ • uVec e1 e2 (α + Δ) := by
      have : β₀ = (α + Δ) + k * (2 * Real.pi) := by simp [Δ]; ring
      conv_lhs => rw [hβ₀]
      rw [this, uVec_add_int_mul_two_pi]
    have hsinΔ : 0 < Real.sin Δ := by
      rw [hα, hβ, cross2D_smul_left, cross2D_smul_right, cross2D_uVec horth] at hcr_pos
      have : α + Δ - α = Δ := by ring
      rw [this] at hcr_pos
      have hna : 0 < ‖piW w.1 a‖ := norm_pos_iff.mpr ha0
      have hnb : 0 < ‖piW w.1 b‖ := norm_pos_iff.mpr hb0
      nlinarith [mul_pos hna hnb]
    have hΔ0 : 0 < Δ := lt_of_le_of_ne hΔ0_ge (fun h0 => by rw [← h0, Real.sin_zero] at hsinΔ; exact lt_irrefl 0 hsinΔ)
    have hΔpi : Δ < Real.pi := by
      by_contra hge; push Not at hge
      have hnonpos : Real.sin Δ ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := Δ - Real.pi) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this; linarith
      linarith
    exact ⟨a, b, α, Δ, hΔ0, hΔpi, hseg, hopen, hgauge, norm_pos_iff.mpr ha0,
      norm_pos_iff.mpr hb0, hα, hβ⟩
  -- Choose `a, b, α₀, Δ` for every `e : P.shadowEdges w`
  choose af bf αf Δf hΔ0 hΔpi hseg hopen hgauge hna hnb hα hβ using
    fun (e : P.shadowEdges w) => hedge_data e.1 e.2
  -- Pick base edge `e₀` and shift every `αf` into `[θ₀, θ₀ + 2π)`
  rcases hEw_ne with ⟨e₀_raw, he₀_raw⟩
  let e₀ : P.shadowEdges w := ⟨e₀_raw, he₀_raw⟩
  let θ₀ : ℝ := αf e₀
  have hpi : 0 < 2 * Real.pi := by positivity
  let l : P.shadowEdges w → ℝ := fun e =>
    αf e - (⌊(αf e - θ₀) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi)
  let r : P.shadowEdges w → ℝ := fun e => l e + Δf e
  have hl_ge : ∀ e, θ₀ ≤ l e := fun e => by
    have := (le_div_iff₀ hpi).mp (Int.floor_le ((αf e - θ₀) / (2 * Real.pi)))
    dsimp only [l]; linarith
  have hl_lt : ∀ e, l e < θ₀ + 2 * Real.pi := fun e => by
    have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((αf e - θ₀) / (2 * Real.pi)))
    dsimp only [l]; linarith
  have hu_l : ∀ e θ, uVec e1 e2 (l e + θ) = uVec e1 e2 (αf e + θ) := fun e θ => by
    have heq : αf e + θ = (l e + θ) + (⌊(αf e - θ₀) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
      simp [l]; ring
    rw [heq, uVec_add_int_mul_two_pi]
  -- Key evaluation lemma: on `[l e, r e]`, `γ (l e + φ) = (1 - s φ) • af e + s φ • bf e`!
  have hγ_edge : ∀ e : P.shadowEdges w,
      ∃ s : ℝ → ℝ, s 0 = 0 ∧ s (Δf e) = 1 ∧ MonotoneOn s (Set.Icc 0 (Δf e)) ∧
        (∀ φ ∈ Set.Icc 0 (Δf e), γ (l e + φ) = af e + s φ • (bf e - af e)) ∧
        (∀ φ ∈ Set.Ioo 0 (Δf e), γ (l e + φ) ∈ openSegment ℝ (P.edgeP e.1) (P.edgeQ e.1)) := by
    intro e
    have hα_l : piW w.1 (af e) = ‖piW w.1 (af e)‖ • uVec e1 e2 (l e) := by
      have := hu_l e 0; rw [add_zero, add_zero] at this; rw [this]; exact hα e
    have hβ_l : piW w.1 (bf e) = ‖piW w.1 (bf e)‖ • uVec e1 e2 (l e + Δf e) := by
      rw [hu_l e (Δf e)]; exact hβ e
    have hparam := oriented_segment_ray_param horth (hna e) (hnb e) (hΔ0 e) (hΔpi e) hα_l hβ_l
    rcases hparam with ⟨hs0, hsΔ, hs_mono, hs_Icc, hs_Ioo, hray⟩
    let s : ℝ → ℝ := fun φ =>
      (‖piW w.1 (af e)‖ * Real.sin φ) /
        (‖piW w.1 (af e)‖ * Real.sin φ + ‖piW w.1 (bf e)‖ * Real.sin (Δf e - φ))
    refine ⟨s, hs0, hsΔ, hs_mono, ?_, ?_⟩
    · intro φ hφ
      obtain ⟨c, hc_pos, hray_eq⟩ := hray φ hφ
      let x : R3 := (1 - s φ) • af e + s φ • bf e
      have hx_seg : x ∈ P.edgeSegment e.1.1 e.1.2 := by
        rw [← hseg e]
        exact ⟨1 - s φ, s φ, by linarith [(hs_Icc φ hφ).2], (hs_Icc φ hφ).1, by ring, rfl⟩
      have hx_Sigma : x ∈ shadowBoundary P.carrier w.1 :=
        P.edgeSegment_subset_shadowBoundary e.2 hx_seg
      have hpi_x : piW w.1 x = c • uVec e1 e2 (l e + φ) := by
        simp only [x, map_add, map_smul]; exact hray_eq
      have hproj := P.radialShadowProj_eq_of_mem_frontier w hx_Sigma.2 hc_pos hpi_x
      have hγ_eq : γ (l e + φ) = x :=
        hpi_inj (hγ_mem (l e + φ)).1 hx_Sigma ((hγ_mem (l e + φ)).2.trans hproj)
      rw [hγ_eq]
      simp only [x]; module
    · intro φ hφ
      have hφ' := Ioo_subset_Icc_self hφ
      obtain ⟨c, hc_pos, hray_eq⟩ := hray φ hφ'
      let x : R3 := (1 - s φ) • af e + s φ • bf e
      have hx_open : x ∈ openSegment ℝ (P.edgeP e.1) (P.edgeQ e.1) := by
        rw [← hopen e]
        exact ⟨1 - s φ, s φ, by linarith [(hs_Ioo φ hφ).2], (hs_Ioo φ hφ).1, by ring, rfl⟩
      have hx_seg : x ∈ P.edgeSegment e.1.1 e.1.2 := by
        rw [← hseg e]; exact openSegment_subset_segment ℝ _ _ (hopen e ▸ hx_open)
      have hx_Sigma : x ∈ shadowBoundary P.carrier w.1 :=
        P.edgeSegment_subset_shadowBoundary e.2 hx_seg
      have hpi_x : piW w.1 x = c • uVec e1 e2 (l e + φ) := by
        simp only [x, map_add, map_smul]; exact hray_eq
      have hproj := P.radialShadowProj_eq_of_mem_frontier w hx_Sigma.2 hc_pos hpi_x
      have hγ_eq : γ (l e + φ) = x :=
        hpi_inj (hγ_mem (l e + φ)).1 hx_Sigma ((hγ_mem (l e + φ)).2.trans hproj)
      rwa [hγ_eq]
  -- Evaluate `γ θ₀ = af e₀`
  have hl_e0 : l e₀ = θ₀ := by simp [l, θ₀]
  have hγ_θ₀ : γ θ₀ = af e₀ := by
    rcases hγ_edge e₀ with ⟨s, hs0, _, _, hγ_s, _⟩
    have := hγ_s 0 (left_mem_Icc.mpr (hΔ0 e₀).le)
    rw [hl_e0, add_zero, hs0, zero_smul, add_zero] at this
    exact this
  -- No wrap-around: `r e ≤ θ₀ + 2π` for EVERY `e`!
  have hr_le : ∀ e : P.shadowEdges w, r e ≤ θ₀ + 2 * Real.pi := by
    intro e
    by_contra hgt; push Not at hgt
    let φ : ℝ := θ₀ + 2 * Real.pi - l e
    have hφ : φ ∈ Set.Ioo 0 (Δf e) := ⟨by linarith [hl_lt e], by simp [φ, r] at hgt ⊢; linarith⟩
    rcases hγ_edge e with ⟨_, _, _, _, _, hγ_open⟩
    have hopen_mem := hγ_open φ hφ
    have hle_eq : l e + φ = θ₀ + 2 * Real.pi := by simp [φ]
    have hper : γ (θ₀ + 2 * Real.pi) = γ θ₀ := radialShadowCurve_periodic P.carrier w.1 e1 e2 θ₀
    rw [hle_eq, hper, hγ_θ₀] at hopen_mem
    have he_edge : e.1 ∈ P.edgeFinset := ((P.mem_shadowEdges w e.1).mp e.2).1
    have hact := P.activeSet_eq_pair_of_mem_openSegment he_edge hopen_mem
    -- `af e₀ ∈ P.edgeSegment e₀.1.1 e₀.1.2`, so `{e₀.1.1, e₀.1.2} ⊆ activeSet (af e₀) = {e.1.1, e.1.2}`
    have ha0_seg : af e₀ ∈ P.edgeSegment e₀.1.1 e₀.1.2 := hseg e₀ ▸ left_mem_segment ℝ _ _
    have h1 : e₀.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin P.M)) :=
      hact ▸ (P.mem_activeSet _ _).mpr ha0_seg.2.1
    have h2 : e₀.1.2 ∈ ({e.1.1, e.1.2} : Finset (Fin P.M)) :=
      hact ▸ (P.mem_activeSet _ _).mpr ha0_seg.2.2
    have hlt0 : e₀.1.1 < e₀.1.2 := ((P.mem_edgeFinset e₀.1).mp ((P.mem_shadowEdges w e₀.1).mp e₀.2).1).1
    have hlte : e.1.1 < e.1.2 := ((P.mem_edgeFinset e.1).mp he_edge).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hee0 : e = e₀ := by
      apply Subtype.ext; apply Prod.ext
      · rcases h1 with h | h
        · exact h.symm
        · rcases h2 with h' | h' <;> omega
      · rcases h2 with h | h
        · rcases h1 with h' | h' <;> omega
        · exact h.symm
    subst hee0
    -- Now `af e₀ ∈ openSegment ℝ (af e₀) (bf e₀)`, impossible since `af e₀ ≠ bf e₀`!
    rw [← hopen e₀] at hopen_mem
    rcases hopen_mem with ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩
    have h0 : c₂ • (bf e₀ - af e₀) = 0 := by
      have : (c₁ - 1) = -c₂ := by linarith
      calc c₂ • (bf e₀ - af e₀)
          = (-c₂) • af e₀ + c₂ • bf e₀ := by module
        _ = (c₁ - 1) • af e₀ + c₂ • bf e₀ := by rw [this]
        _ = (c₁ • af e₀ + c₂ • bf e₀) - af e₀ := by module
        _ = 0 := sub_eq_zero.mpr hcomb
    have hba0 : bf e₀ - af e₀ = 0 := (smul_eq_zero.mp h0).resolve_left hc₂.ne'
    have hne : af e₀ ≠ bf e₀ := by
      intro heq
      have hseg0 := hseg e₀
      rw [heq, segment_same] at hseg0
      have hp := hseg0 ▸ P.edgeP_mem_edgeSegment he_edge
      have hq := hseg0 ▸ P.edgeQ_mem_edgeSegment he_edge
      rw [mem_singleton_iff] at hp hq
      exact P.edgeP_ne_edgeQ he_edge (hp.trans hq.symm)
    exact hne (sub_eq_zero.mp hba0).symm
  -- Pairwise disjoint open intervals `Ioo (l e) (r e)`
  have hdisj : ∀ e₁ ∈ (Finset.univ : Finset (P.shadowEdges w)),
      ∀ e₂ ∈ (Finset.univ : Finset (P.shadowEdges w)), e₁ ≠ e₂ →
      Disjoint (Set.Ioo (l e₁) (r e₁)) (Set.Ioo (l e₂) (r e₂)) := by
    intro e₁ _ e₂ _ hne
    rw [Set.disjoint_left]
    intro θ hθ₁ hθ₂
    rcases hγ_edge e₁ with ⟨_, _, _, _, _, hopen₁⟩
    rcases hγ_edge e₂ with ⟨_, _, _, _, _, hopen₂⟩
    have h1 := hopen₁ (θ - l e₁) ⟨by linarith [hθ₁.1], by simp [r] at hθ₁; linarith [hθ₁.2]⟩
    have h2 := hopen₂ (θ - l e₂) ⟨by linarith [hθ₂.1], by simp [r] at hθ₂; linarith [hθ₂.2]⟩
    rw [add_sub_cancel] at h1 h2
    have hdisj_seg := P.openSegment_disjoint
      ((P.mem_shadowEdges w e₁.1).mp e₁.2).1 ((P.mem_shadowEdges w e₂.1).mp e₂.2).1
      (fun h => hne (Subtype.ext h))
    exact Set.disjoint_left.mp hdisj_seg h1 h2
  -- Coverage: `⋃ e : P.shadowEdges w, Icc (l e) (r e) = Icc θ₀ (θ₀ + 2π)`
  have hcov : ⋃ e ∈ (Finset.univ : Finset (P.shadowEdges w)), Set.Icc (l e) (r e) =
      Set.Icc θ₀ (θ₀ + 2 * Real.pi) := by
    apply Subset.antisymm
    · intro θ hθ
      rcases mem_iUnion₂.mp hθ with ⟨e, _, hθe⟩
      exact ⟨(hl_ge e).trans hθe.1, hθe.2.trans (hr_le e)⟩
    · intro θ hθ
      -- First prove coverage for interior points `θ ∈ Ioo θ₀ (θ₀ + 2π)`, then extend by closedness!
      have hcov_ioo : ∀ θ' ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi),
          θ' ∈ ⋃ e ∈ (Finset.univ : Finset (P.shadowEdges w)), Set.Icc (l e) (r e) := by
        intro θ' hθ'
        have hmemSigma := (hγ_mem θ').1
        rw [hSigma] at hmemSigma
        rcases mem_iUnion₂.mp hmemSigma with ⟨e_raw, he_raw, hxe⟩
        let e : P.shadowEdges w := ⟨e_raw, he_raw⟩
        have hproj_seg : piW w.1 (γ θ') ∈ segment ℝ (piW w.1 (af e)) (piW w.1 (bf e)) := by
          rw [← hseg e] at hxe
          rcases hxe with ⟨c₁, c₂, hc₁, hc₂, hc12, hx⟩
          exact ⟨c₁, c₂, hc₁, hc₂, hc12, by rw [← map_smul, ← map_smul, ← map_add, hx]⟩
        have hα_l : piW w.1 (af e) = ‖piW w.1 (af e)‖ • uVec e1 e2 (l e) := by
          have := hu_l e 0; rw [add_zero, add_zero] at this; rw [this]; exact hα e
        have hβ_l : piW w.1 (bf e) = ‖piW w.1 (bf e)‖ • uVec e1 e2 (l e + Δf e) := by
          rw [hu_l e (Δf e)]; exact hβ e
        obtain ⟨φ, hφ, c, hc_pos, hray⟩ := mem_segment_exists_ray_angle horth (hna e) (hnb e)
          (hΔ0 e) (hΔpi e) hα_l hβ_l hproj_seg
        have hproj_eq := P.radialShadowProj_eq_of_mem_frontier w (hγ_mem θ').1.2 hc_pos hray
        have hproj_same : radialShadowProj P.carrier w.1 e1 e2 (l e + φ) =
            radialShadowProj P.carrier w.1 e1 e2 θ' :=
          hproj_eq.trans (hγ_mem θ').2
        -- Both `θ'` and `l e + φ` lie in `[θ₀, θ₀ + 2π]`, and `θ' ∈ (θ₀, θ₀ + 2π)`, so `|l e + φ - θ'| < 2π`!
        have hdist : |(l e + φ) - θ'| < 2 * Real.pi := by
          rw [abs_lt]
          have h1 : θ₀ ≤ l e + φ := by linarith [hl_ge e, hφ.1]
          have h2 : l e + φ ≤ θ₀ + 2 * Real.pi := by
            have := hr_le e; dsimp only [r] at this; linarith [hφ.2]
          constructor <;> linarith [hθ'.1, hθ'.2]
        have hu1 : uVec e1 e2 (l e + φ) ≠ 0 := fun h0 => by
          have := polytope_norm_uVec horth (l e + φ); rw [h0, norm_zero] at this; norm_num at this
        have hu2 : uVec e1 e2 θ' ≠ 0 := fun h0 => by
          have := polytope_norm_uVec horth θ'; rw [h0, norm_zero] at this; norm_num at this
        have hg1 : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 (l e + φ)))⁻¹ :=
          inv_pos.mpr (P.gauge_piW_pos w hu1)
        have hg2 : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 θ'))⁻¹ :=
          inv_pos.mpr (P.gauge_piW_pos w hu2)
        have hnorm := congrArg norm hproj_same
        simp only [radialShadowProj, norm_smul, Real.norm_of_nonneg hg1.le,
          Real.norm_of_nonneg hg2.le, polytope_norm_uVec horth, mul_one] at hnorm
        have hu_eq : uVec e1 e2 (l e + φ) = uVec e1 e2 θ' := by
          simp only [radialShadowProj] at hproj_same
          rw [hnorm] at hproj_same
          exact smul_right_injective (Perp w.1) hg2.ne' hproj_same
        have hθ'_eq : θ' = l e + φ :=
          (uVec_eq_of_abs_sub_lt horth (by rw [abs_sub_comm]; exact hdist) hu_eq).symm
        exact mem_biUnion (Finset.mem_univ e) ⟨by linarith [hφ.1], by simp [r]; linarith [hφ.2]⟩
      have hcl : IsClosed (⋃ e ∈ (Finset.univ : Finset (P.shadowEdges w)), Set.Icc (l e) (r e)) :=
        (Finset.univ : Finset (P.shadowEdges w)).finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc
      have hsub_cl : closure (Set.Ioo θ₀ (θ₀ + 2 * Real.pi)) ⊆
          ⋃ e ∈ (Finset.univ : Finset (P.shadowEdges w)), Set.Icc (l e) (r e) :=
        closure_minimal hcov_ioo hcl
      rw [closure_Ioo (by linarith)] at hsub_cl
      exact hsub_cl hθ
  -- Compute `curveVar` on each interval `[l e, r e]`
  have hvar_edge : ∀ e : P.shadowEdges w,
      curveVar C γ (l e) (r e) = ENNReal.ofReal (gauge C (P.edgeQ e.1 - P.edgeP e.1)) := by
    intro e
    rcases hγ_edge e with ⟨s, hs0, hsΔ, hs_mono, hγ_s, _⟩
    let s' : ℝ → ℝ := fun θ => s (θ - l e)
    have hγ' : ∀ θ ∈ Set.Icc (l e) (r e), γ θ = af e + s' θ • (bf e - af e) := by
      intro θ hθ
      have hφ : θ - l e ∈ Set.Icc 0 (Δf e) := ⟨by linarith [hθ.1], by simp [r] at hθ; linarith [hθ.2]⟩
      have := hγ_s (θ - l e) hφ
      rwa [add_sub_cancel] at this
    have hs'_mono : MonotoneOn s' (Set.Icc (l e) (r e)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ h12
      exact hs_mono ⟨by linarith [hθ₁.1], by simp [r] at hθ₁; linarith [hθ₁.2]⟩
        ⟨by linarith [hθ₂.1], by simp [r] at hθ₂; linarith [hθ₂.2]⟩ (by linarith)
    rw [curveVar_monotone_segment (by simp [r]; linarith [hΔ0 e]) hg_nonneg hg_smul hγ' hs'_mono]
    have hsr : s' (r e) = 1 := by simp [s', r, hsΔ]
    have hsl : s' (l e) = 0 := by simp [s', hs0]
    rw [hsr, hsl, sub_zero, one_mul, hgauge e]
  -- Apply `curveVar_periodic_shift` + `curveVar_tiling`!
  rw [← curveVar_periodic_shift (radialShadowCurve_periodic P.carrier w.1 e1 e2) hvar_add θ₀]
  rw [curveVar_tiling hvar_add Finset.univ.card Finset.univ θ₀ (θ₀ + 2 * Real.pi) rfl
    (by linarith) (fun e _ => ⟨hl_ge e, by simp [r, hΔ0 e], hr_le e⟩) hdisj hcov]
  change ∑ e : P.shadowEdges w, curveVar C γ (l e) (r e) = _
  simp_rw [hvar_edge]
  rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => hg_nonneg _]
  congr 1
  rw [Finset.sum_coe_sort (P.shadowEdges w) (fun e => gauge C (P.edgeQ e - P.edgeP e))]
  simp only [IrredundantPolytope.shadowEdges, Finset.sum_filter]

end

end Hadwiger3D
end

section
open Set Metric MeasureTheory
open scoped Topology

namespace Hadwiger3D

noncomputable section

/-- Convexity interior segment lemma for any normed space: if `a ∈ interior D` and `b ∈ D` with
`D` convex and `0 < λ ≤ 1`, then `λ • a + (1 - λ) • b ∈ interior D`. -/
private lemma convex_mem_interior_comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hDconv : Convex ℝ D) {a b : E} (ha : a ∈ interior D) (hb : b ∈ D)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t • a + (1 - t) • b ∈ interior D := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ha ⊢
  rcases ha with ⟨r, hr, hball⟩
  refine ⟨t * r, mul_pos ht0 hr, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let a' : E := a + t⁻¹ • (z - (t • a + (1 - t) • b))
  have ha' : a' ∈ D := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : a' - a = t⁻¹ • (z - (t • a + (1 - t) • b)) := by simp [a']
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    calc t⁻¹ * ‖z - (t • a + (1 - t) • b)‖ < t⁻¹ * (t * r) :=
          mul_lt_mul_of_pos_left hz (inv_pos.mpr ht0)
      _ = r := by field_simp [ht0.ne']
  have hcomb := hDconv ha' hb ht0.le (show 0 ≤ 1 - t by linarith) (by ring)
  have heq : t • a' + (1 - t) • b = z := by
    simp only [a', smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rwa [heq] at hcomb

/-- `∫_0^{2π} |cos (α - α₀)| dα = 4`. -/
lemma integral_abs_cos_sub (α₀ : ℝ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), |Real.cos (α - α₀)| = 4 := by
  have hper : Function.Periodic (fun α : ℝ => |Real.cos α|) (2 * Real.pi) := fun α => by
    simp [Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right (fun α => |Real.cos α|) α₀]
  have heq_shift : ∫ α in (0 - α₀)..(2 * Real.pi - α₀), |Real.cos α| =
      ∫ α in (0 : ℝ)..(2 * Real.pi), |Real.cos α| := by
    have h1 := hper.intervalIntegral_add_eq (-α₀) 0
    have h2 : -α₀ + 2 * Real.pi = 2 * Real.pi - α₀ := by ring
    simpa [h2] using h1
  rw [heq_shift]
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun α => |Real.cos α|) volume a b := fun a b =>
    (Real.continuous_cos.abs).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi / 2))
    (hint (Real.pi / 2) (2 * Real.pi))]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (Real.pi / 2) (3 * Real.pi / 2))
    (hint (3 * Real.pi / 2) (2 * Real.pi))]
  -- Piece 1: `[0, π/2]`, `cos α ≥ 0`
  have h1 : ∫ α in (0 : ℝ)..(Real.pi / 2), |Real.cos α| = 1 := by
    have hcongr : ∫ α in (0 : ℝ)..(Real.pi / 2), |Real.cos α| =
        ∫ α in (0 : ℝ)..(Real.pi / 2), Real.cos α := by
      apply intervalIntegral.integral_congr
      intro α hα
      rw [Set.uIcc_of_le (by positivity)] at hα
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩)
    rw [hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  -- Piece 2: `[π/2, 3π/2]`, `cos α ≤ 0`
  have h2 : ∫ α in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos α| = 2 := by
    have hcongr : ∫ α in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos α| =
        ∫ α in (Real.pi / 2)..(3 * Real.pi / 2), -Real.cos α := by
      apply intervalIntegral.integral_congr
      intro α hα
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hα
      have hle : Real.cos α ≤ 0 := by
        have hpos : 0 ≤ Real.cos (α - Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith [hα.2]⟩
        rw [Real.cos_sub_pi] at hpos; linarith
      exact abs_of_nonpos hle
    rw [hcongr, intervalIntegral.integral_neg, integral_cos]
    have h3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [h3, Real.sin_pi_div_two]; norm_num
  -- Piece 3: `[3π/2, 2π]`, `cos α ≥ 0`
  have h3 : ∫ α in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos α| = 1 := by
    have hcongr : ∫ α in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos α| =
        ∫ α in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos α := by
      apply intervalIntegral.integral_congr
      intro α hα
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hα
      have hge : 0 ≤ Real.cos α := by
        have hpos : 0 ≤ Real.cos (α - 2 * Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith [hα.2, Real.pi_pos]⟩
        rwa [Real.cos_sub_two_pi] at hpos
      exact abs_of_nonneg hge
    rw [hcongr, integral_cos, Real.sin_two_pi]
    have hs3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hs3]; norm_num
  linarith

/-- Indicator integral of an open subinterval `(lo, hi) ⊆ [a, b]` equals `hi - lo`. -/
private lemma intervalIntegral_indicator_Ioo {a b lo hi : ℝ}
    (halo : a ≤ lo) (hlohi : lo ≤ hi) (hhib : hi ≤ b) :
    ∫ t in a..b, (Set.Ioo lo hi).indicator (fun _ => (1 : ℝ)) t = hi - lo := by
  have hab : a ≤ b := halo.trans (hlohi.trans hhib)
  rw [intervalIntegral.integral_of_le hab]
  rw [MeasureTheory.integral_indicator measurableSet_Ioo]
  rw [Measure.restrict_restrict measurableSet_Ioo]
  have hinter : Set.Ioo lo hi ∩ Set.Ioc a b = Set.Ioo lo hi := by
    ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ioc, and_iff_left_iff_imp]
    intro ht; exact ⟨lt_of_le_of_lt halo ht.1, ht.2.le.trans hhib⟩
  rw [hinter, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hlohi]

/-- Support function of a compact nonempty set is continuous. -/
private lemma supportFn_continuous_of_compact {K : Set R3} (hKcomp : IsCompact K)
    (hKne : K.Nonempty) : Continuous (supportFn K) := by
  obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : R3)
  have hRnn : 0 ≤ max R 0 := le_max_right R 0
  have hbdd : ∀ u : R3, BddAbove ((fun x : R3 => inner ℝ x u) '' K) := fun u =>
    (hKcomp.image (continuous_id.inner continuous_const)).bddAbove
  have hlip : ∀ u v : R3, |supportFn K u - supportFn K v| ≤ max R 0 * ‖u - v‖ := by
    have hle : ∀ u v : R3, supportFn K u - supportFn K v ≤ max R 0 * ‖u - v‖ := by
      intro u v
      have hsup : supportFn K u ≤ supportFn K v + max R 0 * ‖u - v‖ := by
        apply csSup_le (hKne.image _)
        rintro _ ⟨x, hx, rfl⟩
        have hxR : ‖x‖ ≤ max R 0 := by
          have := hR hx
          rw [Metric.mem_closedBall, dist_zero_right] at this
          exact this.trans (le_max_left R 0)
        have h1 : inner ℝ x v ≤ supportFn K v := le_csSup (hbdd v) ⟨x, hx, rfl⟩
        have h2 : inner ℝ x (u - v) ≤ max R 0 * ‖u - v‖ :=
          (le_abs_self _).trans <| (abs_real_inner_le_norm x (u - v)).trans <|
            mul_le_mul_of_nonneg_right hxR (norm_nonneg _)
        rw [inner_sub_right] at h2
        linarith
      linarith
    intro u v
    rw [abs_le]
    refine ⟨?_, hle u v⟩
    have := hle v u
    rw [norm_sub_rev] at this
    linarith
  refine Metric.continuous_iff.mpr fun u ε hε => ?_
  refine ⟨ε / (max R 0 + 1), div_pos hε (by positivity), fun v hv => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hv
  calc |supportFn K v - supportFn K u|
      ≤ max R 0 * ‖v - u‖ := hlip v u
    _ ≤ (max R 0 + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (max R 0 + 1) * (ε / (max R 0 + 1)) := mul_lt_mul_of_pos_left hv (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- Helper: for a compact convex set `D ⊆ Perp w.1`, an orthonormal pair `(u, u')` in `Perp w.1`,
and a point `q ∈ interior D` with `⟨q, u⟩ = t`, the slice `{z ∈ frontier D | ⟨z, u⟩ = t}` has
exact cardinality 2. -/
private lemma slice_frontier_card_two {w : S2} {D : Set (Perp w.1)}
    (hDcomp : IsCompact D) (hDconv : Convex ℝ D)
    {u u' : Perp w.1} (horth_u : IsOrthonormalPair u u')
    {q : Perp w.1} (hq_int : q ∈ interior D) {t : ℝ} (hq_t : inner ℝ q u = t) :
    ∃ z₁ z₂ : Perp w.1, z₁ ≠ z₂ ∧
      ∀ z : Perp w.1, (z ∈ frontier D ∧ inner ℝ z u = t) ↔ (z = z₁ ∨ z = z₂) := by
  have hu'_norm : ‖u'‖ = 1 := horth_u.2.1
  have hu'_orth : inner ℝ u u' = 0 := horth_u.2.2
  have hu'u_orth : inner ℝ u' u = 0 := by rw [real_inner_comm]; exact hu'_orth
  let S : Set ℝ := {s : ℝ | q + s • u' ∈ D}
  have hSclosed : IsClosed S :=
    hDcomp.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hSbdd : Bornology.IsBounded S := by
    obtain ⟨R, hR⟩ := hDcomp.isBounded.subset_closedBall q
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, fun s hs => ?_⟩
    have h1 := hR hs
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu'_norm, mul_one,
      Real.norm_eq_abs] at h1
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have hScomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSclosed hSbdd
  have h0S : (0 : ℝ) ∈ S := by simpa [S] using interior_subset hq_int
  let sMin : ℝ := sInf S
  let sMax : ℝ := sSup S
  have hsMin_mem : sMin ∈ S := hSclosed.csInf_mem ⟨0, h0S⟩ hScomp.bddBelow
  have hsMax_mem : sMax ∈ S := hSclosed.csSup_mem ⟨0, h0S⟩ hScomp.bddAbove
  have h0_nbhd : ∃ δ : ℝ, 0 < δ ∧ (-δ) ∈ S ∧ δ ∈ S := by
    have hq' := hq_int
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq'
    rcases hq' with ⟨r, hr, hball⟩
    refine ⟨r / 2, by linarith, hball ?_, hball ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu'_norm, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]; linarith
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu'_norm, mul_one,
        Real.norm_of_nonneg (by linarith)]; linarith
  rcases h0_nbhd with ⟨δ, hδ, hnegδ, hposδ⟩
  have hsMin_neg : sMin < 0 := lt_of_le_of_lt (csInf_le hScomp.bddBelow hnegδ) (by linarith)
  have hsMax_pos : 0 < sMax := lt_of_lt_of_le hδ (le_csSup hScomp.bddAbove hposδ)
  refine ⟨q + sMin • u', q + sMax • u', ?_, ?_⟩
  · intro heq
    have h0 : (sMax - sMin) • u' = 0 := by
      have := sub_eq_zero.mpr heq.symm
      calc (sMax - sMin) • u' = (q + sMax • u') - (q + sMin • u') := by module
        _ = 0 := this
    rcases smul_eq_zero.mp h0 with h1 | h1
    · linarith
    · rw [h1, norm_zero] at hu'_norm; norm_num at hu'_norm
  · intro z
    constructor
    · rintro ⟨hz_fr, hzu⟩
      have hzD : z ∈ D := by have := hz_fr.1; rwa [hDcomp.isClosed.closure_eq] at this
      have hz_eq : z = q + inner ℝ (z - q) u' • u' := by
        have hexp := perp_expand horth_u (z - q)
        have h0 : inner ℝ (z - q) u = 0 := by rw [inner_sub_left, hzu, hq_t, sub_self]
        rw [h0, zero_smul, zero_add] at hexp
        exact eq_add_of_sub_eq' hexp
      set s : ℝ := inner ℝ (z - q) u'
      have hsS : s ∈ S := by change q + s • u' ∈ D; rwa [← hz_eq]
      have hs_lo : sMin ≤ s := csInf_le hScomp.bddBelow hsS
      have hs_hi : s ≤ sMax := le_csSup hScomp.bddAbove hsS
      by_contra hnot
      push Not at hnot
      have hs_gt : sMin < s := lt_of_le_of_ne hs_lo (fun h => hnot.1 (by rw [hz_eq, h]))
      have hs_lt : s < sMax := lt_of_le_of_ne hs_hi (fun h => hnot.2 (by rw [hz_eq, h]))
      have hz_int : z ∈ interior D := by
        rcases lt_trichotomy s 0 with hsneg | hs0 | hspos
        · have hcomb : z = (1 - s / sMin) • q + (1 - (1 - s / sMin)) • (q + sMin • u') := by
            rw [hz_eq]
            have hmul : (s / sMin) * sMin = s := div_mul_cancel₀ s hsMin_neg.ne
            calc q + s • u'
                = q + ((s / sMin) * sMin) • u' := by rw [hmul]
              _ = (1 - s / sMin) • q + (1 - (1 - s / sMin)) • (q + sMin • u') := by module
          rw [hcomb]
          have hfrac_pos : 0 < s / sMin := div_pos_of_neg_of_neg hsneg hsMin_neg
          have hfrac_lt : s / sMin < 1 := (div_lt_one_of_neg hsMin_neg).mpr hs_gt
          exact convex_mem_interior_comb hDconv hq_int hsMin_mem (by linarith) (by linarith)
        · rw [hz_eq, hs0, zero_smul, add_zero]; exact hq_int
        · have hcomb : z = (1 - s / sMax) • q + (1 - (1 - s / sMax)) • (q + sMax • u') := by
            rw [hz_eq]
            have hmul : (s / sMax) * sMax = s := div_mul_cancel₀ s hsMax_pos.ne'
            calc q + s • u'
                = q + ((s / sMax) * sMax) • u' := by rw [hmul]
              _ = (1 - s / sMax) • q + (1 - (1 - s / sMax)) • (q + sMax • u') := by module
          rw [hcomb]
          have hfrac_pos : 0 < s / sMax := div_pos hspos hsMax_pos
          have hfrac_lt : s / sMax < 1 := (div_lt_one hsMax_pos).mpr hs_lt
          exact convex_mem_interior_comb hDconv hq_int hsMax_mem (by linarith) (by linarith)
      exact hz_fr.2 hz_int
    · rintro (rfl | rfl)
      · refine ⟨?_, ?_⟩
        · rw [frontier, hDcomp.isClosed.closure_eq]
          refine ⟨hsMin_mem, fun hint => ?_⟩
          rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
          rcases hint with ⟨r, hr, hball⟩
          have hmem : sMin - r / 2 ∈ S := by
            change q + (sMin - r / 2) • u' ∈ D
            apply hball
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : (q + (sMin - r / 2) • u') - (q + sMin • u') = (-(r / 2)) • u' := by module
            rw [hsub, norm_smul, hu'_norm, mul_one, Real.norm_eq_abs, abs_neg,
              abs_of_pos (by linarith)]; linarith
          linarith [csInf_le hScomp.bddBelow hmem]
        · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hq_t, hu'u_orth, mul_zero,
            add_zero]
      · refine ⟨?_, ?_⟩
        · rw [frontier, hDcomp.isClosed.closure_eq]
          refine ⟨hsMax_mem, fun hint => ?_⟩
          rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
          rcases hint with ⟨r, hr, hball⟩
          have hmem : sMax + r / 2 ∈ S := by
            change q + (sMax + r / 2) • u' ∈ D
            apply hball
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : (q + (sMax + r / 2) • u') - (q + sMax • u') = (r / 2) • u' := by module
            rw [hsub, norm_smul, hu'_norm, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
          linarith [le_csSup hScomp.bddAbove hmem]
        · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hq_t, hu'u_orth, mul_zero,
            add_zero]

/-- For a fixed unit direction `u ∈ w⊥`, the sum of projected edge lengths along `u` equals
`2 * (h_P(u) + h_P(-u))`. -/
lemma polytope_proj_sum_along_dir (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.goodDirs)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    (hSigma : shadowBoundary P.carrier w.1 = ⋃ e ∈ P.shadowEdges w, P.edgeSegment e.1 e.2)
    (u : Perp w.1) (hu : ‖u‖ = 1) :
    ∑ e ∈ P.shadowEdges w, |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) u| =
      2 * (supportFn P.carrier (u : R3) + supportFn P.carrier (-(u : R3))) := by
  let D : Set (Perp w.1) := piW w.1 '' P.carrier
  have hDcomp : IsCompact D := P.compact.image (piW w.1).continuous
  have hDconv : Convex ℝ D := P.carrier_isConvexBody.2.1.linear_image (piW w.1).toLinearMap
  have h0int : (0 : Perp w.1) ∈ interior D :=
    piW_image_interior_subset w.1 P.carrier ⟨0, P.zero_mem_interior, map_zero _⟩
  have hPne : P.carrier.Nonempty := ⟨0, interior_subset P.zero_mem_interior⟩
  have hpi_inner : ∀ y : R3, inner ℝ (piW w.1 y) u = inner ℝ y (u : R3) := fun y => by
    rw [real_inner_comm, inner_perp_piW, real_inner_comm]
  -- Support values `b = h_P(u) > 0` and `a = -h_P(-u) < 0`
  let b : ℝ := supportFn P.carrier (u : R3)
  let a : ℝ := -supportFn P.carrier (-(u : R3))
  have hbdd_pos : BddAbove ((fun x : R3 => inner ℝ x (u : R3)) '' P.carrier) :=
    (P.compact.image (continuous_id.inner continuous_const)).bddAbove
  have hbdd_neg : BddAbove ((fun x : R3 => inner ℝ x (-(u : R3))) '' P.carrier) :=
    (P.compact.image (continuous_id.inner continuous_const)).bddAbove
  obtain ⟨x_max, hx_maxP, hx_max_eq⟩ : ∃ x ∈ P.carrier, inner ℝ x (u : R3) = b := by
    have hcont : Continuous (fun x : R3 => inner ℝ x (u : R3)) :=
      continuous_id.inner continuous_const
    obtain ⟨x, hx, hmax⟩ := P.compact.exists_isMaxOn hPne hcont.continuousOn
    refine ⟨x, hx, le_antisymm (le_csSup hbdd_pos ⟨x, hx, rfl⟩) ?_⟩
    exact csSup_le (hPne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)
  obtain ⟨x_min, hx_minP, hx_min_eq⟩ : ∃ x ∈ P.carrier, inner ℝ x (u : R3) = a := by
    have hcont : Continuous (fun x : R3 => inner ℝ x (-(u : R3))) :=
      continuous_id.inner continuous_const
    obtain ⟨x, hx, hmax⟩ := P.compact.exists_isMaxOn hPne hcont.continuousOn
    have hsup : inner ℝ x (-(u : R3)) = supportFn P.carrier (-(u : R3)) := by
      refine le_antisymm (le_csSup hbdd_neg ⟨x, hx, rfl⟩) ?_
      exact csSup_le (hPne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)
    rw [inner_neg_right] at hsup
    exact ⟨x, hx, by simp only [a]; linarith⟩
  have hbounds_D : ∀ z ∈ D, a ≤ inner ℝ z u ∧ inner ℝ z u ≤ b := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hpi_inner]
    refine ⟨?_, le_csSup hbdd_pos ⟨y, hy, rfl⟩⟩
    have h1 : inner ℝ y (-(u : R3)) ≤ supportFn P.carrier (-(u : R3)) :=
      le_csSup hbdd_neg ⟨y, hy, rfl⟩
    rw [inner_neg_right] at h1
    simp only [a]; linarith
  have ha_neg : a < 0 := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0int
    rcases h0int with ⟨r, hr, hball⟩
    have hz : (-(r / 2)) • u ∈ D := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by linarith), hu, mul_one]; linarith)
    have hle := (hbounds_D _ hz).1
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu] at hle
    linarith
  have hb_pos : 0 < b := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0int
    rcases h0int with ⟨r, hr, hball⟩
    have hz : (r / 2) • u ∈ D := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith),
        hu, mul_one]; linarith)
    have hge := (hbounds_D _ hz).2
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu] at hge
    linarith
  -- Construct an orthogonal unit vector `u' ∈ Perp w.1` so `(u, u')` is an orthonormal pair
  let u' : Perp w.1 := (-inner ℝ u e2) • e1 + (inner ℝ u e1) • e2
  have hu'_orth : inner ℝ u u' = 0 := by
    simp only [u', inner_add_right, inner_smul_right]; ring
  have hu'_norm : ‖u'‖ = 1 := by
    have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact horth.2.2
    have hsq : ‖u'‖ ^ 2 = 1 := by
      rw [norm_sq_perp_expand horth u']
      have h1 : inner ℝ u' e1 = -inner ℝ u e2 := by
        simp [u', inner_add_left, inner_smul_left, horth.1, h21]
      have h2 : inner ℝ u' e2 = inner ℝ u e1 := by
        simp [u', inner_add_left, inner_smul_left, horth.2.1, horth.2.2]
      rw [h1, h2]
      have hu_sq := norm_sq_perp_expand horth u
      rw [hu, one_pow] at hu_sq
      linarith
    nlinarith [norm_nonneg u']
  have horth_u : IsOrthonormalPair u u' := ⟨hu, hu'_norm, hu'_orth⟩
  -- Define endpoint projections for each shadow edge
  let tp : Fin P.M × Fin P.M → ℝ := fun e => inner ℝ (piW w.1 (P.edgeP e)) u
  let tq : Fin P.M × Fin P.M → ℝ := fun e => inner ℝ (piW w.1 (P.edgeQ e)) u
  let lo : Fin P.M × Fin P.M → ℝ := fun e => min (tp e) (tq e)
  let hi : Fin P.M × Fin P.M → ℝ := fun e => max (tp e) (tq e)
  -- For every `t ∈ (a, b)`, the horizontal slice `frontier D ∩ {⟨z, u⟩ = t}` has exact cardinality 2!
  have hslice_two : ∀ t ∈ Set.Ioo a b,
      ∃ z₁ z₂ : Perp w.1, z₁ ≠ z₂ ∧
        ∀ z : Perp w.1, (z ∈ frontier D ∧ inner ℝ z u = t) ↔ (z = z₁ ∨ z = z₂) := by
    intro t ht
    have hqt : ∃ q : Perp w.1, q ∈ interior D ∧ inner ℝ q u = t := by
      rcases lt_trichotomy t 0 with hneg | rfl | hpos
      · refine ⟨(t / a) • piW w.1 x_min, ?_, ?_⟩
        · exact convex_smul_mem_interior hDconv h0int ⟨x_min, hx_minP, rfl⟩
            (div_nonneg_of_nonpos hneg.le ha_neg.le)
            ((div_lt_one_of_neg ha_neg).mpr ht.1)
        · rw [inner_smul_left, RCLike.conj_to_real, hpi_inner, hx_min_eq]
          exact div_mul_cancel₀ t ha_neg.ne
      · exact ⟨0, h0int, inner_zero_left u⟩
      · refine ⟨(t / b) • piW w.1 x_max, ?_, ?_⟩
        · exact convex_smul_mem_interior hDconv h0int ⟨x_max, hx_maxP, rfl⟩
            (div_nonneg hpos.le hb_pos.le)
            ((div_lt_one hb_pos).mpr ht.2)
        · rw [inner_smul_left, RCLike.conj_to_real, hpi_inner, hx_max_eq]
          exact div_mul_cancel₀ t hb_pos.ne'
    rcases hqt with ⟨q, hq_int, hq_t⟩
    exact slice_frontier_card_two hDcomp hDconv horth_u hq_int hq_t
  -- Finite bad set `B` of projected edge endpoints
  let B : Finset ℝ := (P.shadowEdges w).biUnion fun e => {tp e, tq e}
  -- For every `t ∈ (a, b) \ B`, the indicator sum over `e ∈ E_w` equals 2!
  have hsum_two : ∀ t ∈ Set.Ioo a b, t ∉ (B : Set ℝ) →
      ∑ e ∈ P.shadowEdges w, (Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)) t = 2 := by
    intro t ht htB
    obtain ⟨z₁, z₂, hz12, hslice⟩ := hslice_two t ht
    let F : Finset (Fin P.M × Fin P.M) :=
      (P.shadowEdges w).filter (fun e => t ∈ Set.Ioo (lo e) (hi e))
    have hsum_eq_card :
        ∑ e ∈ P.shadowEdges w, (Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)) t =
          (F.card : ℝ) := by
      simp only [Set.indicator_apply, F, Finset.sum_boole]
    rw [hsum_eq_card]
    -- Bijection between `F` and `{z₁, z₂}`
    let φ : Fin P.M × Fin P.M → Perp w.1 := fun e =>
      (1 - (t - tp e) / (tq e - tp e)) • piW w.1 (P.edgeP e) +
      ((t - tp e) / (tq e - tp e)) • piW w.1 (P.edgeQ e)
    have hlam : ∀ e ∈ F, let μ := (t - tp e) / (tq e - tp e); 0 < μ ∧ μ < 1 := by
      intro e he
      have hmem := (Finset.mem_filter.mp he).2
      dsimp only [lo, hi] at hmem
      rcases lt_or_gt_of_ne (show tp e ≠ tq e by
        intro heq; rw [heq, min_self, max_self] at hmem; linarith [hmem.1, hmem.2]) with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hmem
        exact ⟨div_pos (by linarith [hmem.1]) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith [hmem.2])⟩
      · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hmem
        exact ⟨div_pos_of_neg_of_neg (by linarith [hmem.2]) (by linarith),
          (div_lt_one_of_neg (by linarith)).mpr (by linarith [hmem.1])⟩
    have hcard_eq : F.card = ({z₁, z₂} : Finset (Perp w.1)).card := by
      refine Finset.card_bij (fun e _ => φ e) ?_ ?_ ?_
      · intro e he
        have heEw : e ∈ P.shadowEdges w := (Finset.mem_filter.mp he).1
        have he_edge : e ∈ P.edgeFinset := ((P.mem_shadowEdges w e).mp heEw).1
        obtain ⟨hμ0, hμ1⟩ := hlam e he
        set μ : ℝ := (t - tp e) / (tq e - tp e)
        let x : R3 := (1 - μ) • P.edgeP e + μ • P.edgeQ e
        have hx_open : x ∈ openSegment ℝ (P.edgeP e) (P.edgeQ e) :=
          ⟨1 - μ, μ, by linarith, hμ0, by ring, rfl⟩
        have hx_seg : x ∈ P.edgeSegment e.1 e.2 := by
          rw [P.edgeSegment_eq_segment he_edge]; exact openSegment_subset_segment ℝ _ _ hx_open
        have hx_Sigma : x ∈ shadowBoundary P.carrier w.1 := P.edgeSegment_subset_shadowBoundary heEw hx_seg
        have hpi_x : piW w.1 x = φ e := by simp only [x, φ, map_add, map_smul, μ]
        have hfr : φ e ∈ frontier D := hpi_x ▸ hx_Sigma.2
        have hinner : inner ℝ (φ e) u = t := by
          have hne : tq e - tp e ≠ 0 := by
            intro h0
            have hmem := (Finset.mem_filter.mp he).2
            have heq : tp e = tq e := by linarith
            simp only [lo, hi, heq, min_self, max_self] at hmem
            linarith [hmem.1, hmem.2]
          simp only [φ, inner_add_left, inner_smul_left, RCLike.conj_to_real]
          change (1 - (t - tp e) / (tq e - tp e)) * tp e + ((t - tp e) / (tq e - tp e)) * tq e = t
          field_simp [hne]; ring
        have hor := (hslice (φ e)).mp ⟨hfr, hinner⟩
        simpa [Finset.mem_insert, Finset.mem_singleton] using hor
      · intro e₁ he₁ e₂ he₂ heq
        have he₁Ew : e₁ ∈ P.shadowEdges w := (Finset.mem_filter.mp he₁).1
        have he₂Ew : e₂ ∈ P.shadowEdges w := (Finset.mem_filter.mp he₂).1
        have he₁_edge := ((P.mem_shadowEdges w e₁).mp he₁Ew).1
        have he₂_edge := ((P.mem_shadowEdges w e₂).mp he₂Ew).1
        obtain ⟨hμ₁0, hμ₁1⟩ := hlam e₁ he₁
        obtain ⟨hμ₂0, hμ₂1⟩ := hlam e₂ he₂
        let x₁ : R3 := (1 - (t - tp e₁) / (tq e₁ - tp e₁)) • P.edgeP e₁ +
          ((t - tp e₁) / (tq e₁ - tp e₁)) • P.edgeQ e₁
        let x₂ : R3 := (1 - (t - tp e₂) / (tq e₂ - tp e₂)) • P.edgeP e₂ +
          ((t - tp e₂) / (tq e₂ - tp e₂)) • P.edgeQ e₂
        have hx₁_open : x₁ ∈ openSegment ℝ (P.edgeP e₁) (P.edgeQ e₁) :=
          ⟨_, _, by linarith, hμ₁0, by ring, rfl⟩
        have hx₂_open : x₂ ∈ openSegment ℝ (P.edgeP e₂) (P.edgeQ e₂) :=
          ⟨_, _, by linarith, hμ₂0, by ring, rfl⟩
        have hx₁_Sigma : x₁ ∈ shadowBoundary P.carrier w.1 :=
          P.edgeSegment_subset_shadowBoundary he₁Ew
            (P.edgeSegment_eq_segment he₁_edge ▸ openSegment_subset_segment ℝ _ _ hx₁_open)
        have hx₂_Sigma : x₂ ∈ shadowBoundary P.carrier w.1 :=
          P.edgeSegment_subset_shadowBoundary he₂Ew
            (P.edgeSegment_eq_segment he₂_edge ▸ openSegment_subset_segment ℝ _ _ hx₂_open)
        have hpi_eq : piW w.1 x₁ = piW w.1 x₂ := by
          have h1 : piW w.1 x₁ = φ e₁ := by simp [x₁, φ, map_add, map_smul]
          have h2 : piW w.1 x₂ = φ e₂ := by simp [x₂, φ, map_add, map_smul]
          rw [h1, h2]; exact heq
        have hx12 : x₁ = x₂ := P.piW_injOn_shadowBoundary hw hx₁_Sigma hx₂_Sigma hpi_eq
        by_contra hne
        exact Set.disjoint_left.mp (P.openSegment_disjoint he₁_edge he₂_edge hne) hx₁_open (hx12 ▸ hx₂_open)
      · intro z hz
        have hzor : z = z₁ ∨ z = z₂ := by simpa [Finset.mem_insert, Finset.mem_singleton] using hz
        obtain ⟨hz_fr, hzu⟩ := (hslice z).mpr hzor
        have hzD : z ∈ D := by have := hz_fr.1; rwa [hDcomp.isClosed.closure_eq] at this
        rcases hzD with ⟨x, hxP, rfl⟩
        have hx_fr : x ∈ frontier P.carrier := by
          have hcl : IsClosed P.carrier := P.compact.isClosed
          rw [frontier, hcl.closure_eq]
          exact ⟨hxP, fun hint => hz_fr.2 (piW_image_interior_subset w.1 P.carrier ⟨x, hint, rfl⟩)⟩
        have hx_Sigma : x ∈ shadowBoundary P.carrier w.1 := ⟨hx_fr, hz_fr⟩
        rw [hSigma] at hx_Sigma
        rcases mem_iUnion₂.mp hx_Sigma with ⟨e, heEw, hxe⟩
        have he_edge := ((P.mem_shadowEdges w e).mp heEw).1
        rw [P.edgeSegment_eq_segment he_edge] at hxe
        rcases hxe with ⟨c₁, c₂, hc₁, hc₂, hc12, rfl⟩
        have htp_ne : t ≠ tp e := fun heq => htB (by
          rw [Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨e, heEw, by simp [heq]⟩)
        have htq_ne : t ≠ tq e := fun heq => htB (by
          rw [Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨e, heEw, by simp [heq]⟩)
        have ht_comb : t = c₁ * tp e + c₂ * tq e := by
          have h1 := hzu.symm
          simp only [map_add, map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real] at h1
          exact h1
        have hc1_pos : 0 < c₁ := lt_of_le_of_ne hc₁ fun h0 => by
          have hc2_1 : c₂ = 1 := by linarith
          rw [← h0, hc2_1, zero_mul, one_mul, zero_add] at ht_comb
          exact htq_ne ht_comb
        have hc2_pos : 0 < c₂ := lt_of_le_of_ne hc₂ fun h0 => by
          have hc1_1 : c₁ = 1 := by linarith
          rw [← h0, hc1_1, one_mul, zero_mul, add_zero] at ht_comb
          exact htp_ne ht_comb
        have hne_pq : tq e - tp e ≠ 0 := by
          intro h0
          have heq : tq e = tp e := by linarith
          rw [heq] at ht_comb
          have : c₁ * tp e + c₂ * tp e = tp e := by
            calc c₁ * tp e + c₂ * tp e = (c₁ + c₂) * tp e := by ring
              _ = tp e := by rw [hc12, one_mul]
          exact htp_ne (ht_comb.trans this)
        have hc2_eq : c₂ = (t - tp e) / (tq e - tp e) := by
          have hc1_eq : c₁ = 1 - c₂ := by linarith
          rw [hc1_eq] at ht_comb
          have : c₂ * (tq e - tp e) = t - tp e := by linarith
          exact eq_div_of_mul_eq hne_pq this
        have ht_ioo : t ∈ Set.Ioo (lo e) (hi e) := by
          dsimp only [lo, hi]
          have h3 : c₁ * tp e + c₂ * tp e = tp e := by linear_combination hc12 * tp e
          have h4 : c₁ * tq e + c₂ * tq e = tq e := by linear_combination hc12 * tq e
          rcases lt_or_gt_of_ne (sub_ne_zero.mp hne_pq).symm with hlt | hgt
          · rw [min_eq_left hlt.le, max_eq_right hlt.le]
            have h1 : c₂ * tp e < c₂ * tq e := mul_lt_mul_of_pos_left hlt hc2_pos
            have h2 : c₁ * tp e < c₁ * tq e := mul_lt_mul_of_pos_left hlt hc1_pos
            exact ⟨by linarith, by linarith⟩
          · rw [min_eq_right hgt.le, max_eq_left hgt.le]
            have h1 : c₁ * tq e < c₁ * tp e := mul_lt_mul_of_pos_left hgt hc1_pos
            have h2 : c₂ * tq e < c₂ * tp e := mul_lt_mul_of_pos_left hgt hc2_pos
            exact ⟨by linarith, by linarith⟩
        refine ⟨e, Finset.mem_filter.mpr ⟨heEw, ht_ioo⟩, ?_⟩
        simp only [φ, ← hc2_eq, map_add, map_smul]
        have h1c : 1 - c₂ = c₁ := by linarith
        rw [h1c]
    rw [hcard_eq, Finset.card_pair hz12]
    norm_num
  -- Integrate `t` over `[a, b]`
  have hB_null : volume (B : Set ℝ) = 0 := B.finite_toSet.measure_zero volume
  have hae : ∀ᵐ t ∂volume.restrict (Set.uIoc a b),
      (∑ e ∈ P.shadowEdges w, (Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)) t) = 2 := by
    have h1 : ∀ᵐ t ∂volume.restrict (Set.uIoc a b), t ∉ (B : Set ℝ) := by
      rw [ae_iff]; simp only [not_not]
      exact nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le (Set.uIoc a b) (B : Set ℝ)).trans_eq hB_null)
    have h2 : ∀ᵐ t ∂volume.restrict (Set.uIoc a b), t ≠ b := by
      rw [ae_iff]; simp only [not_not]
      exact nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le (Set.uIoc a b) {b}).trans_eq (measure_singleton b))
    have h3 : ∀ᵐ t ∂volume.restrict (Set.uIoc a b), t ∈ Set.Ioc a b := by
      rw [Set.uIoc_of_le (by linarith : a ≤ b)]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [h1, h2, h3] with t htB htb htIoc
    exact hsum_two t ⟨htIoc.1, lt_of_le_of_ne htIoc.2 htb⟩ htB
  have hint_eq : ∫ t in a..b,
      (∑ e ∈ P.shadowEdges w, (Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)) t) =
      ∫ t in a..b, (2 : ℝ) :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_imp_of_ae_restrict hae] with t ht hmem
      exact ht hmem)
  have hint_ind : ∀ e ∈ P.shadowEdges w,
      IntervalIntegrable ((Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ))) volume a b := by
    intro e _
    have hI : IntegrableOn ((Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ))) (Set.uIoc a b) volume :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioo
    rw [intervalIntegrable_iff]
    exact hI
  rw [intervalIntegral.integral_finsetSum hint_ind, intervalIntegral.integral_const, smul_eq_mul] at hint_eq
  have hterm : ∀ e ∈ P.shadowEdges w,
      ∫ t in a..b, (Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)) t =
        |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) u| := by
    intro e he
    have he_edge := ((P.mem_shadowEdges w e).mp he).1
    have hpD : piW w.1 (P.edgeP e) ∈ D := ⟨P.edgeP e, (P.edgeP_mem_edgeSegment he_edge).1, rfl⟩
    have hqD : piW w.1 (P.edgeQ e) ∈ D := ⟨P.edgeQ e, (P.edgeQ_mem_edgeSegment he_edge).1, rfl⟩
    have hpb := hbounds_D _ hpD
    have hqb := hbounds_D _ hqD
    rw [intervalIntegral_indicator_Ioo (le_min hpb.1 hqb.1) (min_le_max) (max_le hpb.2 hqb.2)]
    rw [map_sub, inner_sub_left]
    change max (tp e) (tq e) - min (tp e) (tq e) = |tq e - tp e|
    rcases le_total (tp e) (tq e) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring
  rw [Finset.sum_congr rfl hterm] at hint_eq
  rw [hint_eq]
  simp only [a, b]; ring

/-- 2D Cauchy perimeter formula for an irredundant polytope in a good direction `w ∈ P.goodDirs`. -/
theorem polytope_cauchy_2d_aux (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.goodDirs)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    (hSigma : shadowBoundary P.carrier w.1 = ⋃ e ∈ P.shadowEdges w, P.edgeSegment e.1 e.2) :
    ∑ e ∈ P.edgeFinset,
      (if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
        ‖piW w.1 (P.edgeQ e - P.edgeP e)‖ else 0) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (uVec e1 e2 α : R3) := by
  have hcont_h : Continuous (supportFn P.carrier) :=
    supportFn_continuous_of_compact P.compact ⟨0, interior_subset P.zero_mem_interior⟩
  have hcont_u : Continuous (fun α : ℝ => (uVec e1 e2 α : R3)) := by
    have : (fun α : ℝ => (uVec e1 e2 α : R3)) =
        fun α : ℝ => Real.cos α • (e1 : R3) + Real.sin α • (e2 : R3) := by
      ext α; simp [uVec]
    rw [this]
    exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  -- Integrate `polytope_proj_sum_along_dir` over `α ∈ [0, 2π]`
  have hpt : ∀ α : ℝ,
      ∑ e ∈ P.shadowEdges w, |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)| =
        2 * (supportFn P.carrier (uVec e1 e2 α : R3) +
          supportFn P.carrier (-(uVec e1 e2 α : R3))) := fun α =>
    polytope_proj_sum_along_dir P hw horth hSigma (uVec e1 e2 α) (polytope_norm_uVec horth α)
  have hint_eq : ∫ α in (0 : ℝ)..(2 * Real.pi),
      (∑ e ∈ P.shadowEdges w, |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)|) =
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        2 * (supportFn P.carrier (uVec e1 e2 α : R3) +
          supportFn P.carrier (-(uVec e1 e2 α : R3))) :=
    intervalIntegral.integral_congr fun α _ => hpt α
  -- Evaluate LHS
  have hlhs_int : ∀ e ∈ P.shadowEdges w,
      IntervalIntegrable (fun α => |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)|)
        volume 0 (2 * Real.pi) := fun e _ => by
    have hcont : Continuous (fun α => |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)|) :=
      ((continuous_const.inner ((Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const)))).abs
    exact hcont.intervalIntegrable _ _
  have hlhs_term : ∀ e ∈ P.shadowEdges w,
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)| =
        4 * ‖piW w.1 (P.edgeQ e - P.edgeP e)‖ := by
    intro e he
    have he_edge := ((P.mem_shadowEdges w e).mp he).1
    have hv_ne : piW w.1 (P.edgeQ e - P.edgeP e) ≠ 0 := by
      rw [map_sub]; exact sub_ne_zero.mpr (P.piW_edgeP_ne_edgeQ hw he_edge).symm
    obtain ⟨α₀, hα₀⟩ := exists_angle_of_ne_zero horth hv_ne
    have hrew : ∀ α : ℝ, |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)| =
        ‖piW w.1 (P.edgeQ e - P.edgeP e)‖ * |Real.cos (α - α₀)| := by
      intro α
      conv_lhs => rw [hα₀]
      rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg (norm_nonneg _)]
      congr 1
      have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact horth.2.2
      have hdot : inner ℝ (uVec e1 e2 α₀) (uVec e1 e2 α) = Real.cos (α - α₀) := by
        simp only [uVec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, horth.1, horth.2.1, horth.2.2,
          h21, one_pow, mul_one, mul_zero, add_zero, zero_add, Real.cos_sub]
      rw [hdot]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, integral_abs_cos_sub α₀]
    ring
  rw [intervalIntegral.integral_finsetSum hlhs_int, Finset.sum_congr rfl hlhs_term,
    ← Finset.mul_sum] at hint_eq
  -- Evaluate RHS using `2π`-periodicity and `uVec (α + π) = -uVec α`
  have hrhs_int1 : IntervalIntegrable (fun α => supportFn P.carrier (uVec e1 e2 α : R3))
      volume 0 (2 * Real.pi) := (hcont_h.comp hcont_u).intervalIntegrable _ _
  have hrhs_int2 : IntervalIntegrable (fun α => supportFn P.carrier (-(uVec e1 e2 α : R3)))
      volume 0 (2 * Real.pi) := (hcont_h.comp hcont_u.neg).intervalIntegrable _ _
  have hneg_eq : ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (-(uVec e1 e2 α : R3)) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (uVec e1 e2 α : R3) := by
    have h1 : ∀ α : ℝ, supportFn P.carrier (-(uVec e1 e2 α : R3)) =
        supportFn P.carrier (uVec e1 e2 (α + Real.pi) : R3) := fun α => by
      congr 1; simp [uVec_add_pi]
    simp_rw [h1]
    rw [intervalIntegral.integral_comp_add_right (fun α => supportFn P.carrier (uVec e1 e2 α : R3)) Real.pi]
    have hper : Function.Periodic (fun α => supportFn P.carrier (uVec e1 e2 α : R3)) (2 * Real.pi) :=
      fun α => by simp [uVec_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq Real.pi 0
    have hsum : Real.pi + 2 * Real.pi = 2 * Real.pi + Real.pi := by ring
    simpa [hsum] using hshift
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hrhs_int1 hrhs_int2,
    hneg_eq] at hint_eq
  have hfinal : ∑ e ∈ P.shadowEdges w, ‖piW w.1 (P.edgeQ e - P.edgeP e)‖ =
      ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (uVec e1 e2 α : R3) := by
    linarith
  simpa only [IrredundantPolytope.shadowEdges, Finset.sum_filter] using hfinal

end

end Hadwiger3D
end

section
open Set Metric MeasureTheory
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

/-! ### Lemma 6.4(i): Generic directions `G(P)` -/

/-- `σSphere P.goodDirs = 1` for every irredundant polytope `P`. -/
theorem IrredundantPolytope.goodDirs_measure_one (P : IrredundantPolytope) :
    σSphere P.goodDirs = 1 := by
  have hcompl_zero : σSphere P.goodDirsᶜ = 0 := by
    rw [P.goodDirs_compl]
    refine measure_iUnion_null fun i => ?_
    have hne : P.n i ≠ 0 := by
      intro h0; have := P.hn i; rw [h0, norm_zero] at this; norm_num at this
    exact σSphere_greatCircle_eq_zero hne
  have hmeas : MeasurableSet P.goodDirs := P.goodDirs_isOpen.measurableSet
  have hsum : σSphere P.goodDirs + σSphere P.goodDirsᶜ = 1 := by
    rw [measure_add_measure_compl hmeas, measure_univ]
  rw [hcompl_zero, add_zero] at hsum
  exact hsum

/-- Almost every direction on `S²` lies in `P.goodDirs`. -/
lemma IrredundantPolytope.goodDirs_ae (P : IrredundantPolytope) :
    ∀ᵐ w ∂σSphere, w ∈ P.goodDirs := by
  rw [ae_iff]
  have hmeas : MeasurableSet P.goodDirs := P.goodDirs_isOpen.measurableSet
  have hsum : σSphere P.goodDirs + σSphere P.goodDirsᶜ = 1 := by
    rw [measure_add_measure_compl hmeas, measure_univ]
  rw [P.goodDirs_measure_one] at hsum
  have h0 : σSphere P.goodDirsᶜ = 0 := by
    by_contra hne
    have hpos : (0 : ℝ≥0∞) < σSphere P.goodDirsᶜ := pos_iff_ne_zero.mpr hne
    have hgt : (1 : ℝ≥0∞) < 1 + σSphere P.goodDirsᶜ :=
      ENNReal.lt_add_right ENNReal.one_ne_top hne
    rw [hsum] at hgt
    exact lt_irrefl 1 hgt
  exact h0

/-- Lemma 6.4(i): For any irredundant polytope `P`, `P.goodDirs` is open in `S²`, has spherical
measure `1`, and is contained in `segmentFreeSet P.carrier`. -/
theorem goodDirs_isOpen_and_measure_one (P : IrredundantPolytope) :
    IsOpen P.goodDirs ∧ σSphere P.goodDirs = 1 ∧ P.goodDirs ⊆ segmentFreeSet P.carrier :=
  ⟨P.goodDirs_isOpen, P.goodDirs_measure_one, P.goodDirs_subset_segmentFreeSet⟩

/-! ### Self-contained radial curve specification for `P.carrier` in good directions -/

/-- Self-contained specification of `radialShadowCurve P.carrier w.1 e1 e2` for `w ∈ P.goodDirs`. -/
private lemma polytope_radialShadowCurve_spec (P : IrredundantPolytope) {w : S2}
    (hw : w ∈ P.goodDirs) {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) :
    Continuous (radialShadowCurve P.carrier w.1 e1 e2) ∧
    radialShadowCurve P.carrier w.1 e1 e2 '' Set.Icc 0 (2 * Real.pi) =
      shadowBoundary P.carrier w.1 ∧
    (∀ θ, radialShadowCurve P.carrier w.1 e1 e2 θ ∈ shadowBoundary P.carrier w.1 ∧
      piW w.1 (radialShadowCurve P.carrier w.1 e1 e2 θ) =
        radialShadowProj P.carrier w.1 e1 e2 θ) := by
  let D : Set (Perp w.1) := piW w.1 '' P.carrier
  have hDcomp : IsCompact D := P.compact.image (piW w.1).continuous
  have hDconv : Convex ℝ D := P.carrier_isConvexBody.2.1.linear_image (piW w.1).toLinearMap
  have h0D : (0 : Perp w.1) ∈ interior D :=
    piW_image_interior_subset w.1 P.carrier ⟨0, P.zero_mem_interior, map_zero _⟩
  have h0nhds : D ∈ 𝓝 (0 : Perp w.1) := mem_interior_iff_mem_nhds.mp h0D
  have hu_ne : ∀ θ, uVec e1 e2 θ ≠ 0 := fun θ h0 => by
    have := polytope_norm_uVec horth θ; rw [h0, norm_zero] at this; norm_num at this
  have hproj_fr : ∀ θ, radialShadowProj P.carrier w.1 e1 e2 θ ∈ frontier D := by
    intro θ
    have hgpos : 0 < gauge D (uVec e1 e2 θ) := P.gauge_piW_pos w (hu_ne θ)
    have hgeq : gauge D (radialShadowProj P.carrier w.1 e1 e2 θ) = 1 := by
      simp only [radialShadowProj]
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgpos.le), smul_eq_mul, inv_mul_cancel₀ hgpos.ne']
    exact (gauge_eq_one_iff_mem_frontier hDconv h0nhds).mp hgeq
  have hmem_sb : ∀ x ∈ P.carrier, piW w.1 x ∈ frontier D → x ∈ shadowBoundary P.carrier w.1 := by
    intro x hxP hpx
    have hcl : IsClosed P.carrier := P.compact.isClosed
    refine ⟨?_, hpx⟩
    rw [frontier, hcl.closure_eq]
    exact ⟨hxP, fun hint => hpx.2 (piW_image_interior_subset w.1 P.carrier ⟨x, hint, rfl⟩)⟩
  have hfib_ex : ∀ z ∈ frontier D, ∃ x : R3, x ∈ P.carrier ∧ piW w.1 x = z := by
    intro z hz
    have hzD : z ∈ D := by have := hz.1; rwa [hDcomp.isClosed.closure_eq] at this
    exact hzD
  have hcurve_prop : ∀ θ, radialShadowCurve P.carrier w.1 e1 e2 θ ∈ P.carrier ∧
      piW w.1 (radialShadowCurve P.carrier w.1 e1 e2 θ) =
        radialShadowProj P.carrier w.1 e1 e2 θ := fun θ =>
    Classical.epsilon_spec (hfib_ex _ (hproj_fr θ))
  have hcurve_sb : ∀ θ, radialShadowCurve P.carrier w.1 e1 e2 θ ∈ shadowBoundary P.carrier w.1 ∧
      piW w.1 (radialShadowCurve P.carrier w.1 e1 e2 θ) =
        radialShadowProj P.carrier w.1 e1 e2 θ := fun θ =>
    ⟨hmem_sb _ (hcurve_prop θ).1 ((hcurve_prop θ).2.symm ▸ hproj_fr θ), (hcurve_prop θ).2⟩
  have hproj_cont : Continuous (radialShadowProj P.carrier w.1 e1 e2) := by
    unfold radialShadowProj
    have hu_cont : Continuous (uVec e1 e2) :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    have hg_cont : Continuous (fun θ => gauge D (uVec e1 e2 θ)) :=
      (continuous_gauge hDconv h0nhds).comp hu_cont
    have hg_ne : ∀ θ, gauge D (uVec e1 e2 θ) ≠ 0 := fun θ => (P.gauge_piW_pos w (hu_ne θ)).ne'
    exact (hg_cont.inv₀ hg_ne).smul hu_cont
  -- Compact-to-Hausdorff homeomorphism `π_w : Σ(P, w) ≃ₜ ∂D`
  have hsb_closed : IsClosed (shadowBoundary P.carrier w.1) :=
    isClosed_frontier.inter (isClosed_frontier.preimage (piW w.1).continuous)
  have hsb_sub : shadowBoundary P.carrier w.1 ⊆ P.carrier := fun x hx =>
    ((P.mem_frontier_iff x).mp hx.1).1
  have : CompactSpace (shadowBoundary P.carrier w.1) :=
    isCompact_iff_compactSpace.mp (P.compact.of_isClosed_subset hsb_closed hsb_sub)
  let f : shadowBoundary P.carrier w.1 → frontier D := fun x => ⟨piW w.1 x.1, x.2.2⟩
  have hf_cont : Continuous f :=
    ((piW w.1).continuous.comp continuous_subtype_val).subtype_mk _
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfeq
      exact Subtype.ext (P.piW_injOn_shadowBoundary hw hx₁ hx₂ (congrArg Subtype.val hfeq))
    · rintro ⟨z, hz⟩
      rcases hfib_ex z hz with ⟨x, hxP, hpx⟩
      exact ⟨⟨x, hmem_sb x hxP (hpx.symm ▸ hz)⟩, Subtype.ext hpx⟩
  let homeo : shadowBoundary P.carrier w.1 ≃ₜ frontier D :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
  have hcurve_eq : radialShadowCurve P.carrier w.1 e1 e2 =
      fun θ => (homeo.symm ⟨radialShadowProj P.carrier w.1 e1 e2 θ, hproj_fr θ⟩).1 := by
    funext θ
    have h1 : homeo ⟨radialShadowCurve P.carrier w.1 e1 e2 θ, (hcurve_sb θ).1⟩ =
        ⟨radialShadowProj P.carrier w.1 e1 e2 θ, hproj_fr θ⟩ :=
      Subtype.ext (hcurve_sb θ).2
    have h2 := congrArg homeo.symm h1
    rw [Homeomorph.symm_apply_apply] at h2
    exact congrArg Subtype.val h2
  have hcont : Continuous (radialShadowCurve P.carrier w.1 e1 e2) := by
    rw [hcurve_eq]
    exact continuous_subtype_val.comp (homeo.symm.continuous.comp (hproj_cont.subtype_mk hproj_fr))
  have himg : radialShadowCurve P.carrier w.1 e1 e2 '' Set.Icc 0 (2 * Real.pi) =
      shadowBoundary P.carrier w.1 := by
    apply Subset.antisymm
    · rintro _ ⟨θ, _, rfl⟩; exact (hcurve_sb θ).1
    · intro x hx
      have hpx_ne : piW w.1 x ≠ 0 := fun h0 => hx.2.2 (h0.symm ▸ h0D)
      obtain ⟨α, hα⟩ := exists_angle_of_ne_zero horth hpx_ne
      have hpi : 0 < 2 * Real.pi := by positivity
      let k : ℤ := ⌊α / (2 * Real.pi)⌋
      let θ : ℝ := α - k * (2 * Real.pi)
      have hθ_mem : θ ∈ Set.Icc 0 (2 * Real.pi) := by
        have h1 := (le_div_iff₀ hpi).mp (Int.floor_le (α / (2 * Real.pi)))
        have h2 := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (α / (2 * Real.pi)))
        exact ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith⟩
      have hα_eq : piW w.1 x = ‖piW w.1 x‖ • uVec e1 e2 θ := by
        have : α = θ + k * (2 * Real.pi) := by simp [θ]
        conv_lhs => rw [hα]
        rw [this, uVec_add_int_mul_two_pi]
      have hproj_eq := P.radialShadowProj_eq_of_mem_frontier w hx.2 (norm_pos_iff.mpr hpx_ne) hα_eq
      refine ⟨θ, hθ_mem, ?_⟩
      exact P.piW_injOn_shadowBoundary hw (hcurve_sb θ).1 hx ((hcurve_sb θ).2.trans hproj_eq)
  exact ⟨hcont, himg, hcurve_sb⟩

/-! ### Lemma 6.4(ii): Shadow boundary decomposition & curve variation -/

/-- Exact decomposition `Σ(P, w) = ⋃_{e ∈ E_w} e_{ij}` for every `w ∈ P.goodDirs`. -/
theorem polytope_shadowBoundary_eq (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.goodDirs) :
    shadowBoundary P.carrier w.1 = ⋃ e ∈ P.shadowEdges w, P.edgeSegment e.1 e.2 := by
  obtain ⟨e1, e2, horth⟩ := exists_orthonormalPair_in_perp (mem_sphere_zero_iff_norm.mp w.2)
  obtain ⟨hcont, himg, hmem⟩ := polytope_radialShadowCurve_spec P hw horth
  exact P.shadowBoundary_eq_biUnion_shadowEdges hw horth hcont himg hmem

/-- Lemma 6.4(ii): For every `w ∈ P.goodDirs`, orthonormal `(e1, e2)` in `Perp w.1`, and centrally
symmetric convex body `C` with `0 ∈ interior C`, the `C`-variation of the radial shadow curve
equals the sum of `C`-lengths of the shadow edges. -/
theorem polytope_shadowCurve_var (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.goodDirs)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {C : Set R3} (hC : IsConvexBody C) (hC0 : (0 : R3) ∈ interior C)
    (hCsym : ∀ x, x ∈ C ↔ -x ∈ C) :
    curveVar C (radialShadowCurve P.carrier w.1 e1 e2) 0 (2 * Real.pi) =
      ENNReal.ofReal (∑ e ∈ P.edgeFinset,
        if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
          gauge C (P.edgeQ e - P.edgeP e)
        else 0) := by
  obtain ⟨hcont, himg, hmem⟩ := polytope_radialShadowCurve_spec P hw horth
  exact polytope_shadowCurve_var_aux P hw horth
    (fun x => gauge_nonneg x)
    (fun r hr x => convexBody_gauge_smul_of_nonneg C hr x)
    (fun x => gauge_neg_of_symm hCsym x)
    (fun a b c hab hbc => curveVar_add hC hC0 _ hab hbc)
    hcont himg hmem

/-! ### Lemma 6.4(iii): Spherical expectation & Euclidean mean-width identity -/

/-- Step function giving the `C`-length of the shadow boundary of `P` in direction `w ∈ S²`. -/
noncomputable def polytopeShadowVar (P : IrredundantPolytope) (C : Set R3) (w : S2) : ℝ :=
  ∑ e ∈ P.edgeFinset,
    if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
      gauge C (P.edgeQ e - P.edgeP e)
    else 0

lemma polytopeShadowVar_nonneg (P : IrredundantPolytope) (C : Set R3) (w : S2) :
    0 ≤ polytopeShadowVar P C w := by
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact gauge_nonneg _
  · exact le_rfl

lemma polytopeShadowVar_measurable (P : IrredundantPolytope) (C : Set R3) :
    Measurable (polytopeShadowVar P C) := by
  unfold polytopeShadowVar
  refine Finset.measurable_sum P.edgeFinset fun e _ => ?_
  have hopen : IsOpen {w : S2 | inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0} :=
    isOpen_lt ((continuous_const.inner continuous_subtype_val).mul
      (continuous_const.inner continuous_subtype_val)) continuous_const
  exact measurable_const.ite hopen.measurableSet measurable_const

lemma polytopeShadowVar_integrable (P : IrredundantPolytope) (C : Set R3) :
    Integrable (polytopeShadowVar P C) σSphere := by
  refine Integrable.of_bound (polytopeShadowVar_measurable P C).aestronglyMeasurable
    (∑ e ∈ P.edgeFinset, gauge C (P.edgeQ e - P.edgeP e)) (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (polytopeShadowVar_nonneg P C w)]
  apply Finset.sum_le_sum
  intro e _
  split_ifs
  · exact le_rfl
  · exact gauge_nonneg _

/-- Lemma 6.4(iii), part 1: Exact spherical integral of `polytopeShadowVar P C`. -/
theorem polytopeShadowVar_integral (P : IrredundantPolytope) (C : Set R3) :
    ∫ w : S2, polytopeShadowVar P C w ∂σSphere =
      (1 / Real.pi) * ∑ e ∈ P.edgeFinset, gauge C (P.edgeQ e - P.edgeP e) * P.dihedralAngle e.1 e.2 := by
  unfold polytopeShadowVar
  have hint : ∀ e ∈ P.edgeFinset,
      Integrable (fun w : S2 =>
        if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
          gauge C (P.edgeQ e - P.edgeP e)
        else 0) σSphere := by
    intro e _
    have hopen : IsOpen {w : S2 | inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0} :=
      isOpen_lt ((continuous_const.inner continuous_subtype_val).mul
        (continuous_const.inner continuous_subtype_val)) continuous_const
    refine Integrable.of_bound
      (measurable_const.ite hopen.measurableSet measurable_const).aestronglyMeasurable
      (gauge C (P.edgeQ e - P.edgeP e)) (Filter.Eventually.of_forall fun w => ?_)
    split_ifs
    · rw [Real.norm_of_nonneg (gauge_nonneg _)]
    · rw [norm_zero]; exact gauge_nonneg _
  rw [integral_finsetSum P.edgeFinset hint]
  have hterm : ∀ e ∈ P.edgeFinset,
      (∫ w : S2,
        (if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
          gauge C (P.edgeQ e - P.edgeP e)
        else 0) ∂σSphere) =
        (1 / Real.pi) * (gauge C (P.edgeQ e - P.edgeP e) * P.dihedralAngle e.1 e.2) := by
    intro e he
    let W : Set S2 := {w : S2 | inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0}
    have hWmeas : MeasurableSet W :=
      (isOpen_lt ((continuous_const.inner continuous_subtype_val).mul
        (continuous_const.inner continuous_subtype_val)) continuous_const).measurableSet
    have hind : (fun w : S2 =>
        if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
          gauge C (P.edgeQ e - P.edgeP e)
        else 0) = W.indicator (fun _ => gauge C (P.edgeQ e - P.edgeP e)) := by
      ext w; simp [Set.indicator_apply, W]
    rw [hind, integral_indicator_const _ hWmeas, smul_eq_mul, Measure.real]
    have hlt : e.1 < e.2 := ((P.mem_edgeFinset e).mp he).1
    have hne : P.n e.1 ≠ P.n e.2 := fun h => (ne_of_lt hlt) (P.n_injective h)
    have hne_neg : P.n e.1 ≠ -P.n e.2 :=
      P.n_ne_neg_of_nonempty_edgeSegment ⟨P.edgeP e, P.edgeP_mem_edgeSegment he⟩
    have hmeas_W : σSphere W = ENNReal.ofReal (P.dihedralAngle e.1 e.2 / Real.pi) :=
      σSphere_dihedral_wedge (P.hn e.1) (P.hn e.2) hne hne_neg
    have hnn : 0 ≤ P.dihedralAngle e.1 e.2 / Real.pi :=
      div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    rw [hmeas_W, ENNReal.toReal_ofReal hnn]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- `ENNReal` (`lintegral`) form of `polytopeShadowVar_integral`, convenient for Fatou's lemma. -/
theorem polytope_avg_shadow_length (P : IrredundantPolytope) (C : Set R3) :
    ∫⁻ w : S2, ENNReal.ofReal (polytopeShadowVar P C w) ∂σSphere =
      ENNReal.ofReal
        ((1 / Real.pi) * ∑ e ∈ P.edgeFinset,
          gauge C (P.edgeQ e - P.edgeP e) * P.dihedralAngle e.1 e.2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (polytopeShadowVar_integrable P C)
    (Filter.Eventually.of_forall (polytopeShadowVar_nonneg P C))]
  rw [polytopeShadowVar_integral P C]

/-- 2D Cauchy perimeter formula for an irredundant polytope in any good direction `w ∈ P.goodDirs`. -/
theorem polytope_cauchy_2d (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.goodDirs) :
    ∑ e ∈ P.edgeFinset,
      (if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
        ‖piW w.1 (P.edgeQ e - P.edgeP e)‖ else 0) =
      2 * Real.pi * greatCircleAvg (fun u : S2 => supportFn P.carrier u.1) w := by
  obtain ⟨e1, e2, horth⟩ := exists_orthonormalPair_in_perp (mem_sphere_zero_iff_norm.mp w.2)
  rw [greatCircleAvg_eq_of_orthonormalPair (fun u : S2 => supportFn P.carrier u.1) w horth]
  have hcancel : 2 * Real.pi * ((1 / (2 * Real.pi)) *
      ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (uVecS2 horth α).1) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (uVec e1 e2 α : R3) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]
    rfl
  rw [hcancel]
  exact polytope_cauchy_2d_aux P hw horth (polytope_shadowBoundary_eq P hw)

/-- Lemma 6.4(iii), part 2 (Euclidean mean-width identity):
`(1 / π) * ∑ e ∈ E(P), ‖q_e - p_e‖ * θ(e) = 8 * ∫_{S²} h_{S_P}(u) dσ̃(u)`. -/
theorem polytope_euclid_meanWidth_identity (P : IrredundantPolytope) :
    (1 / Real.pi) * ∑ e ∈ P.edgeFinset, ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2 =
      8 * ∫ u : S2, supportFn (halvedDiff P.carrier) u.1 ∂σSphere := by
  let lhsFn : S2 → ℝ := fun w =>
    ∑ e ∈ P.edgeFinset,
      if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
        ‖piW w.1 (P.edgeQ e - P.edgeP e)‖
      else 0
  let rhsFn : S2 → ℝ := fun w =>
    2 * Real.pi * greatCircleAvg (fun u : S2 => supportFn P.carrier u.1) w
  have hae : lhsFn =ᵐ[σSphere] rhsFn := by
    filter_upwards [P.goodDirs_ae] with w hw
    exact polytope_cauchy_2d P hw
  have hint_eq : ∫ w : S2, lhsFn w ∂σSphere = ∫ w : S2, rhsFn w ∂σSphere :=
    integral_congr_ae hae
  -- Evaluate LHS by summing `integral_proj_norm_dihedral_wedge` over `e ∈ P.edgeFinset`
  have hlhs_int : ∀ e ∈ P.edgeFinset,
      Integrable (fun w : S2 =>
        if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
          ‖piW w.1 (P.edgeQ e - P.edgeP e)‖
        else 0) σSphere := by
    intro e _
    set d : R3 := P.edgeQ e - P.edgeP e
    have hnorm_eq : ∀ w : S2, ‖piW w.1 d‖ = Real.sqrt (‖d‖ ^ 2 - (inner ℝ w.1 d) ^ 2) := by
      intro w
      have hsq := norm_piW_sq (mem_sphere_zero_iff_norm.mp w.2) d
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hcont_norm : Continuous (fun w : S2 => ‖piW w.1 d‖) := by
      simp_rw [hnorm_eq]
      exact Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_subtype_val.inner continuous_const).pow 2))
    have hWmeas : MeasurableSet {w : S2 | inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0} :=
      (isOpen_lt ((continuous_const.inner continuous_subtype_val).mul
        (continuous_const.inner continuous_subtype_val)) continuous_const).measurableSet
    refine Integrable.of_bound
      (hcont_norm.measurable.ite hWmeas measurable_const).aestronglyMeasurable
      ‖d‖ (Filter.Eventually.of_forall fun w => ?_)
    split_ifs
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hsq := norm_piW_sq (mem_sphere_zero_iff_norm.mp w.2) d
      nlinarith [norm_nonneg (piW w.1 d), norm_nonneg d, sq_nonneg (inner ℝ w.1 d)]
    · rw [norm_zero]; exact norm_nonneg d
  have hlhs_val : ∫ w : S2, lhsFn w ∂σSphere =
      (1 / 4 : ℝ) * ∑ e ∈ P.edgeFinset, ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2 := by
    dsimp only [lhsFn]
    rw [integral_finsetSum P.edgeFinset hlhs_int]
    have hterm : ∀ e ∈ P.edgeFinset,
        (∫ w : S2,
          (if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
            ‖piW w.1 (P.edgeQ e - P.edgeP e)‖
          else 0) ∂σSphere) =
          (1 / 4 : ℝ) * (‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2) := by
      intro e he
      have hlt : e.1 < e.2 := ((P.mem_edgeFinset e).mp he).1
      have hne : P.n e.1 ≠ P.n e.2 := fun h => (ne_of_lt hlt) (P.n_injective h)
      have hne_neg : P.n e.1 ≠ -P.n e.2 :=
        P.n_ne_neg_of_nonempty_edgeSegment ⟨P.edgeP e, P.edgeP_mem_edgeSegment he⟩
      have hd := P.inner_n_edgeQ_sub_edgeP he
      rw [integral_proj_norm_dihedral_wedge (P.hn e.1) (P.hn e.2) hne hne_neg hd.1 hd.2]
      dsimp only [IrredundantPolytope.dihedralAngle]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  -- Evaluate RHS via Lemma 6.3 (`greatCircleAvg_integral`) and `O(3)`-invariance under `-I`
  have hPne : P.carrier.Nonempty := ⟨0, interior_subset P.zero_mem_interior⟩
  have hsupp_cont : Continuous (fun u : S2 => supportFn P.carrier u.1) :=
    (supportFn_continuous P.compact hPne).comp continuous_subtype_val
  have hrhs_val : ∫ w : S2, rhsFn w ∂σSphere =
      2 * Real.pi * ∫ u : S2, supportFn (halvedDiff P.carrier) u.1 ∂σSphere := by
    dsimp only [rhsFn]
    rw [integral_const_mul, greatCircleAvg_integral hsupp_cont]
    congr 1
    have hneg_eq : ∫ u : S2, supportFn P.carrier (-u.1) ∂σSphere =
        ∫ u : S2, supportFn P.carrier u.1 ∂σSphere := by
      let Q : R3 ≃ₗᵢ[ℝ] R3 := LinearIsometryEquiv.neg ℝ
      have := integral_comp_sphereMap Q (fun u : S2 => supportFn P.carrier u.1)
      simpa [Q, sphereMap] using this
    have hhalf_eq : (fun u : S2 => supportFn (halvedDiff P.carrier) u.1) =
        fun u : S2 => (supportFn P.carrier u.1 + supportFn P.carrier (-u.1)) / 2 := by
      ext u; exact supportFn_halvedDiff P.compact hPne u.1
    have hint1 : Integrable (fun u : S2 => supportFn P.carrier u.1) σSphere :=
      hsupp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun u : S2 => supportFn P.carrier (-u.1)) σSphere :=
      ((supportFn_continuous P.compact hPne).comp continuous_subtype_val.neg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hhalf_eq, integral_div, integral_add hint1 hint2, hneg_eq]
    ring
  rw [hlhs_val, hrhs_val] at hint_eq
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi] at hint_eq ⊢
  linarith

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
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology Pointwise

namespace Hadwiger3D

noncomputable section

/-! ### Comparison and approximation helpers for Theorem 6.5 -/

/-- General gauge scaling comparison: if `B` is absorbent and `c⁻¹ • B ⊆ A` (`c > 0`),
then `gauge A v ≤ c * gauge B v` for all `v`. -/
private lemma gauge_le_mul_of_inv_smul_subset {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (h0B : (0 : E) ∈ interior B) {c : ℝ} (hc : 0 < c)
    (hsub : ∀ x ∈ B, c⁻¹ • x ∈ A) (v : E) :
    gauge A v ≤ c * gauge B v := by
  have hle : c⁻¹ * gauge A v ≤ gauge B v := by
    unfold gauge
    have hne : {r : ℝ | 0 < r ∧ v ∈ r • B}.Nonempty := by
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0B)
      let r : ℝ := (2 * ‖v‖ + 1) / δ
      have hr : 0 < r := div_pos (by positivity) hδ
      refine ⟨r, hr, r⁻¹ • v, hball ?_, by dsimp only; rw [smul_inv_smul₀ hr.ne']⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      dsimp only [r]
      rw [inv_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ‖v‖ + 1)]
      nlinarith [norm_nonneg v]
    refine le_csInf hne ?_
    rintro r ⟨hr_pos, hr_mem⟩
    rcases hr_mem with ⟨x, hxB, rfl⟩
    have hxA : c⁻¹ • x ∈ A := hsub x hxB
    have hmemA : r • x ∈ (c * r) • A := by
      refine ⟨c⁻¹ • x, hxA, ?_⟩
      dsimp only
      rw [smul_smul, mul_comm c r, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
    have hg : gauge A (r • x) ≤ c * r :=
      gauge_le_of_mem (mul_nonneg hc.le hr_pos.le) hmemA
    calc c⁻¹ * gauge A (r • x) ≤ c⁻¹ * (c * r) :=
          mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hc.le)
      _ = r := by field_simp [hc.ne']
  calc gauge A v = c * (c⁻¹ * gauge A v) := by field_simp [hc.ne']
    _ ≤ c * gauge B v := mul_le_mul_of_nonneg_left hle hc.le

/-- Comparison inequalities between `S = halvedDiff K` and `SP = halvedDiff P.carrier`
for an outer irredundant polytope `P` satisfying `K ⊆ P.carrier` and `(1 + ε)⁻¹ • P.carrier ⊆ K`. -/
private lemma outer_polytope_comparisons {K : Set R3} (hK : IsConvexBody K)
    (hB : Metric.closedBall (0 : R3) 1 ⊆ halvedDiff K)
    {ε : ℝ} (hε : 0 < ε) {P : IrredundantPolytope}
    (hKsub : K ⊆ P.carrier) (hPsub : ∀ x ∈ P.carrier, (1 + ε)⁻¹ • x ∈ K) :
    (∀ v : R3, gauge (halvedDiff K) v ≤ (1 + ε) * ‖v‖) ∧
    (∀ u : R3, supportFn (halvedDiff P.carrier) u ≤ (1 + ε) * supportFn (halvedDiff K) u) := by
  have h1ε : 0 < 1 + ε := by linarith
  have hS_sub_SP : halvedDiff K ⊆ halvedDiff P.carrier := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hKsub hx, y, hKsub hy, rfl⟩
  have hSP_inv_sub : ∀ z ∈ halvedDiff P.carrier, (1 + ε)⁻¹ • z ∈ halvedDiff K := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    refine ⟨(1 + ε)⁻¹ • x, hPsub x hx, (1 + ε)⁻¹ • y, hPsub y hy, ?_⟩
    rw [← smul_sub, smul_comm]
  have hSP_body : IsConvexBody (halvedDiff P.carrier) :=
    halvedDiff_isConvexBody P.carrier_isConvexBody
  have hSP_0 : (0 : R3) ∈ interior (halvedDiff P.carrier) :=
    zero_mem_interior_halvedDiff P.carrier_isConvexBody
  have hS_body : IsConvexBody (halvedDiff K) := halvedDiff_isConvexBody hK
  constructor
  · intro v
    have h1 : gauge (halvedDiff K) v ≤ (1 + ε) * gauge (halvedDiff P.carrier) v :=
      gauge_le_mul_of_inv_smul_subset hSP_0 h1ε hSP_inv_sub v
    have hball : Metric.ball (0 : R3) 1 ⊆ halvedDiff P.carrier :=
      Metric.ball_subset_closedBall.trans (hB.trans hS_sub_SP)
    have h2 : gauge (halvedDiff P.carrier) v ≤ ‖v‖ := by
      simpa using mul_gauge_le_norm (s := halvedDiff P.carrier) (r := (1 : ℝ)) (x := v) hball
    exact h1.trans (mul_le_mul_of_nonneg_left h2 h1ε.le)
  · intro u
    rw [supportFn_le_iff hSP_body.isCompact hSP_body.nonempty]
    intro z hz
    have hzS : (1 + ε)⁻¹ • z ∈ halvedDiff K := hSP_inv_sub z hz
    have hin : inner ℝ ((1 + ε)⁻¹ • z) u ≤ supportFn (halvedDiff K) u :=
      inner_le_supportFn hS_body.isCompact hzS u
    rw [real_inner_smul_left] at hin
    calc inner ℝ z u = (1 + ε) * ((1 + ε)⁻¹ * inner ℝ z u) := by field_simp [h1ε.ne']
      _ ≤ (1 + ε) * supportFn (halvedDiff K) u := mul_le_mul_of_nonneg_left hin h1ε.le

/-- Pointwise convergence `γ_k(θ) → γ(θ)` for outer polytopes `P_k` with `K ⊆ P_k ⊆ (1 + ε_k) K`,
`ε_k = 1 / (k + 1)`, along a direction `w ∈ S(K) ∩ ⋂_k G(P_k)`. -/
private lemma radialShadowCurve_tendsto_of_outer_polytopes
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {P : ℕ → IrredundantPolytope}
    (hKsub : ∀ k, K ⊆ (P k).carrier)
    (hPsub : ∀ k, ∀ x ∈ (P k).carrier, (1 + (1 : ℝ) / ((k : ℝ) + 1))⁻¹ • x ∈ K)
    {w : S2} (hwK : w ∈ segmentFreeSet K) (hwP : ∀ k, w ∈ (P k).goodDirs)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) (θ : ℝ) :
    Tendsto (fun k => radialShadowCurve (P k).carrier w.1 e1 e2 θ) atTop
      (𝓝 (radialShadowCurve K w.1 e1 e2 θ)) := by
  let ε : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have h1ε_pos : ∀ k, 0 < 1 + ε k := fun k => by linarith [hε_pos k]
  have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1ε_lim : Tendsto (fun k => 1 + ε k) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.add hε_lim
  have h1ε_inv_lim : Tendsto (fun k => (1 + ε k)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using h1ε_lim.inv₀ one_ne_zero
  let D : Set (Perp w.1) := piW w.1 '' K
  let Dk : ℕ → Set (Perp w.1) := fun k => piW w.1 '' (P k).carrier
  have hDcomp : IsCompact D := hK.isCompact.image (piW w.1).continuous
  have h0D : (0 : Perp w.1) ∈ interior D := by
    rw [← piW_image_interior hK w]
    exact ⟨0, h0, map_zero _⟩
  have hDabs : Absorbent ℝ D := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0D)
  have h0Dk : ∀ k, (0 : Perp w.1) ∈ interior (Dk k) := fun k => by
    rw [← piW_image_interior (P k).carrier_isConvexBody w]
    exact ⟨0, (P k).zero_mem_interior, map_zero _⟩
  -- Step 1: Convergence of the radial gauge `gauge (Dk k) (uVec e1 e2 θ) → gauge D (uVec e1 e2 θ)`
  let u : Perp w.1 := uVec e1 e2 θ
  have hu_norm : ‖u‖ = 1 := norm_uVec horth θ
  have hgauge_D_pos : 0 < gauge D u := by
    obtain ⟨R₀, hR₀⟩ := hDcomp.isBounded.subset_closedBall (0 : Perp w.1)
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hD_ball : D ⊆ Metric.closedBall (0 : Perp w.1) R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    have hlb : ‖u‖ / R ≤ gauge D u := le_gauge_of_subset_closedBall hDabs hR_pos.le hD_ball
    rw [hu_norm] at hlb
    exact lt_of_lt_of_le (div_pos one_pos hR_pos) hlb
  have hgauge_lim : Tendsto (fun k => gauge (Dk k) u) atTop (𝓝 (gauge D u)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k => (1 + ε k)⁻¹ * gauge D u) (h := fun _ => gauge D u)
      (by simpa using h1ε_inv_lim.mul_const (gauge D u)) tendsto_const_nhds ?_ ?_
    · intro k
      have hinv : ∀ z ∈ Dk k, (1 + ε k)⁻¹ • z ∈ D := by
        rintro _ ⟨x, hxP, rfl⟩
        exact ⟨(1 + ε k)⁻¹ • x, hPsub k x hxP, map_smul (piW w.1) _ x⟩
      have hle := gauge_le_mul_of_inv_smul_subset (h0Dk k) (h1ε_pos k) hinv u
      calc (1 + ε k)⁻¹ * gauge D u ≤ (1 + ε k)⁻¹ * ((1 + ε k) * gauge (Dk k) u) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (h1ε_pos k).le)
        _ = gauge (Dk k) u := by field_simp [(h1ε_pos k).ne']
    · intro k
      exact gauge_mono hDabs (image_mono (hKsub k)) u
  -- Step 2: Convergence of projections `π_w(γ_k(θ)) → z_w(θ)`
  have hproj_lim : Tendsto (fun k => piW w.1 (radialShadowCurve (P k).carrier w.1 e1 e2 θ)) atTop
      (𝓝 (radialShadowProj K w.1 e1 e2 θ)) := by
    have heq : (fun k => piW w.1 (radialShadowCurve (P k).carrier w.1 e1 e2 θ)) =
        fun k => (gauge (Dk k) u)⁻¹ • u := by
      funext k
      have hwPk : w ∈ segmentFreeSet (P k).carrier :=
        (goodDirs_isOpen_and_measure_one (P k)).2.2 (hwP k)
      have hspec := radialShadowCurve_spec (P k).carrier_isConvexBody (P k).zero_mem_interior
        hwPk horth
      exact (hspec.2.2.1 θ).2
    rw [heq]
    exact (hgauge_lim.inv₀ hgauge_D_pos.ne').smul_const u
  -- Step 3: Compactness argument for `x_k = (1 + ε_k)⁻¹ • γ_k(θ) ∈ K`
  let x : ℕ → R3 := fun k => (1 + ε k)⁻¹ • radialShadowCurve (P k).carrier w.1 e1 e2 θ
  have hxK : ∀ k, x k ∈ K := fun k => by
    have hwPk : w ∈ segmentFreeSet (P k).carrier :=
      (goodDirs_isOpen_and_measure_one (P k)).2.2 (hwP k)
    have hspec := radialShadowCurve_spec (P k).carrier_isConvexBody (P k).zero_mem_interior
      hwPk horth
    have hfr : radialShadowCurve (P k).carrier w.1 e1 e2 θ ∈ frontier (P k).carrier :=
      (hspec.2.2.1 θ).1.1
    have hmemP : radialShadowCurve (P k).carrier w.1 e1 e2 θ ∈ (P k).carrier := by
      rw [convexBody_frontier_eq (P k).carrier_isConvexBody] at hfr
      exact hfr.1
    exact hPsub k _ hmemP
  have hspecK := radialShadowCurve_spec hK h0 hwK horth
  have hx_lim : Tendsto x atTop (𝓝 (radialShadowCurve K w.1 e1 e2 θ)) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨δ, hδ, hfreq⟩ := hnot
    have hchoose : ∀ n : ℕ, ∃ m ≥ n, δ ≤ dist (x m) (radialShadowCurve K w.1 e1 e2 θ) := hfreq
    -- Build a strictly increasing subsequence `φ` staying at distance ≥ δ from `γ(θ)`
    let next : ℕ → ℕ := fun n => Classical.choose (hchoose n)
    have hnext_ge : ∀ n, n ≤ next n := fun n => (Classical.choose_spec (hchoose n)).1
    have hnext_dist : ∀ n, δ ≤ dist (x (next n)) (radialShadowCurve K w.1 e1 e2 θ) :=
      fun n => (Classical.choose_spec (hchoose n)).2
    let φ : ℕ → ℕ := fun j => Nat.rec (next 0) (fun _ prev => next (prev + 1)) j
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
      Nat.lt_of_succ_le (hnext_ge (φ j + 1))
    have hφ_dist : ∀ j, δ ≤ dist (x (φ j)) (radialShadowCurve K w.1 e1 e2 θ) := fun j => by
      cases j with
      | zero => exact hnext_dist 0
      | succ j => exact hnext_dist (φ j + 1)
    obtain ⟨a, haK, ψ, hψ_strict, ha_lim⟩ := hK.isCompact.tendsto_subseq (fun j => hxK (φ j))
    let σ : ℕ → ℕ := φ ∘ ψ
    have hσ_tendsto : Tendsto σ atTop atTop := (hφ_strict.comp hψ_strict).tendsto_atTop
    have hγσ_lim : Tendsto (fun j => radialShadowCurve (P (σ j)).carrier w.1 e1 e2 θ) atTop (𝓝 a) := by
      have heq : (fun j => radialShadowCurve (P (σ j)).carrier w.1 e1 e2 θ) =
          fun j => (1 + ε (σ j)) • x (σ j) := by
        funext j
        dsimp only [x]
        rw [smul_smul, mul_inv_cancel₀ (h1ε_pos (σ j)).ne', one_smul]
      rw [heq]
      simpa [σ] using (h1ε_lim.comp hσ_tendsto).smul ha_lim
    have hpi_a : Tendsto (fun j => piW w.1 (radialShadowCurve (P (σ j)).carrier w.1 e1 e2 θ)) atTop
        (𝓝 (piW w.1 a)) :=
      (piW w.1).continuous.continuousAt.tendsto.comp hγσ_lim
    have hpi_z : Tendsto (fun j => piW w.1 (radialShadowCurve (P (σ j)).carrier w.1 e1 e2 θ)) atTop
        (𝓝 (radialShadowProj K w.1 e1 e2 θ)) :=
      hproj_lim.comp hσ_tendsto
    have hpi_eq : piW w.1 a = radialShadowProj K w.1 e1 e2 θ := tendsto_nhds_unique hpi_a hpi_z
    have hγ_memK : radialShadowCurve K w.1 e1 e2 θ ∈ K := by
      have hfr := (hspecK.2.2.1 θ).1.1
      rw [convexBody_frontier_eq hK] at hfr
      exact hfr.1
    have huniq := shadowBoundary_fiber_unique hK hwK (hspecK.2.2.2.2 θ)
    have ha_eq : a = radialShadowCurve K w.1 e1 e2 θ :=
      huniq.unique ⟨haK, hpi_eq⟩ ⟨hγ_memK, (hspecK.2.2.1 θ).2⟩
    rw [ha_eq] at ha_lim
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_lim) δ hδ
    have hlt : dist (x (φ (ψ N))) (radialShadowCurve K w.1 e1 e2 θ) < δ := hN N le_rfl
    linarith [hφ_dist (ψ N)]
  have hγ_eq : (fun k => radialShadowCurve (P k).carrier w.1 e1 e2 θ) =
      fun k => (1 + ε k) • x k := by
    funext k
    dsimp only [x]
    rw [smul_smul, mul_inv_cancel₀ (h1ε_pos k).ne', one_smul]
  rw [hγ_eq]
  simpa using h1ε_lim.smul hx_lim

/-! ### Theorem 6.5: Existence of a short shadow boundary -/

/-- **Theorem 6.5**: If `K ⊂ ℝ³` is a convex body with `0 ∈ int(K)`, `B³ ⊆ S = ½(K - K)`,
and `∫_{S²} h_S dσ̃ < 3 / 2`, then there exists a segment-free direction `w* ∈ S(K)` and
an orthonormal pair `(e1, e2)` in `w*⊥` such that the radial shadow-boundary curve `γ_{w*}`
satisfies `0 < L_S(γ_{w*}|_{[0, 2π]}) < 12`. -/
theorem exists_short_shadow_boundary
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hB : Metric.closedBall (0 : R3) 1 ⊆ halvedDiff K)
    (hmean : ∫ u : S2, supportFn (halvedDiff K) u.1 ∂σSphere < 3 / 2)
    (hsf : MeasurableSet (segmentFreeSet K) ∧ σSphere (segmentFreeSet K) = 1) :
    ∃ (w : S2) (e1 e2 : Perp w.1),
      w ∈ segmentFreeSet K ∧
      IsOrthonormalPair e1 e2 ∧
      0 < curveVar (halvedDiff K) (radialShadowCurve K w.1 e1 e2) 0 (2 * Real.pi) ∧
      curveVar (halvedDiff K) (radialShadowCurve K w.1 e1 e2) 0 (2 * Real.pi) < 12 := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  let S : Set R3 := halvedDiff K
  have hS : IsConvexBody S := halvedDiff_isConvexBody hK
  have hS0 : (0 : R3) ∈ interior S := zero_mem_interior_halvedDiff hK
  have hSsym : ∀ x, x ∈ S ↔ -x ∈ S := halvedDiff_symm K
  let ε : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have h1ε_pos : ∀ k, 0 < 1 + ε k := fun k => by linarith [hε_pos k]
  -- Step 1: Choose outer irredundant polytopes `P k` via Lemma 6.2
  have hexP : ∀ k : ℕ, ∃ P : IrredundantPolytope,
      K ⊆ P.carrier ∧ ∀ x ∈ P.carrier, (1 + ε k)⁻¹ • x ∈ K :=
    fun k => exists_outer_irredundant_polytope hK h0 (hε_pos k)
  choose P hKsub hPsub using hexP
  -- Step 2: Full-measure set `Ω = S(K) ∩ ⋂_k G(P_k)`
  let Ω : Set S2 := segmentFreeSet K ∩ ⋂ k : ℕ, (P k).goodDirs
  have hΩ_compl_zero : σSphere Ωᶜ = 0 := by
    have hcompl : Ωᶜ = (segmentFreeSet K)ᶜ ∪ ⋃ k : ℕ, ((P k).goodDirs)ᶜ := by
      simp only [Ω, compl_inter, compl_iInter]
    rw [hcompl]
    have hsf_meas := hsf.1
    have hsf_one := hsf.2
    have hsf_compl : σSphere (segmentFreeSet K)ᶜ = 0 := by
      have hsum : σSphere (segmentFreeSet K) + σSphere (segmentFreeSet K)ᶜ = 1 := by
        rw [measure_add_measure_compl hsf_meas, measure_univ]
      rw [hsf_one] at hsum
      by_contra hne
      have hgt : (1 : ℝ≥0∞) < 1 + σSphere (segmentFreeSet K)ᶜ :=
        ENNReal.lt_add_right ENNReal.one_ne_top hne
      rw [hsum] at hgt
      exact lt_irrefl 1 hgt
    refine measure_union_null hsf_compl (measure_iUnion_null fun k => ?_)
    have hg_open := (goodDirs_isOpen_and_measure_one (P k)).1
    have hg_one := (goodDirs_isOpen_and_measure_one (P k)).2.1
    have hsum : σSphere (P k).goodDirs + σSphere ((P k).goodDirs)ᶜ = 1 := by
      rw [measure_add_measure_compl hg_open.measurableSet, measure_univ]
    rw [hg_one] at hsum
    by_contra hne
    have hgt : (1 : ℝ≥0∞) < 1 + σSphere ((P k).goodDirs)ᶜ :=
      ENNReal.lt_add_right ENNReal.one_ne_top hne
    rw [hsum] at hgt
    exact lt_irrefl 1 hgt
  -- Step 3: Integral upper bound for `F k w = ENNReal.ofReal (polytopeShadowVar (P k) S w)`
  let I_S : ℝ := ∫ u : S2, supportFn S u.1 ∂σSphere
  have hIS_lt : 8 * I_S < 12 := by linarith
  have hIS_nonneg : 0 ≤ I_S := by
    refine integral_nonneg fun u => ?_
    have h0S : (0 : R3) ∈ S := interior_subset hS0
    have := inner_le_supportFn hS.isCompact h0S u.1
    rwa [inner_zero_left] at this
  have hS_cont : Continuous (fun u : S2 => supportFn S u.1) :=
    (supportFn_continuous hS.isCompact hS.nonempty).comp continuous_subtype_val
  have hS_int : Integrable (fun u : S2 => supportFn S u.1) σSphere :=
    hS_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let F : ℕ → S2 → ℝ≥0∞ := fun k w => ENNReal.ofReal (polytopeShadowVar (P k) S w)
  have hF_meas : ∀ k, Measurable (F k) := fun k =>
    ENNReal.continuous_ofReal.measurable.comp (polytopeShadowVar_measurable (P k) S)
  have hF_lint : ∀ k, ∫⁻ w : S2, F k w ∂σSphere ≤
      ENNReal.ofReal ((1 + ε k) ^ 2 * (8 * I_S)) := by
    intro k
    rw [polytope_avg_shadow_length (P k) S]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨hg_le, hsupp_le⟩ := outer_polytope_comparisons hK hB (hε_pos k) (hKsub k) (hPsub k)
    have hsum_le : (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
        gauge S ((P k).edgeQ e - (P k).edgeP e) * (P k).dihedralAngle e.1 e.2 ≤
        (1 + ε k) * ((1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
          ‖(P k).edgeQ e - (P k).edgeP e‖ * (P k).dihedralAngle e.1 e.2) := by
      have hpi_nn : (0 : ℝ) ≤ 1 / Real.pi := by positivity
      calc (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
              gauge S ((P k).edgeQ e - (P k).edgeP e) * (P k).dihedralAngle e.1 e.2
          ≤ (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
              ((1 + ε k) * ‖(P k).edgeQ e - (P k).edgeP e‖) * (P k).dihedralAngle e.1 e.2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) hpi_nn
            exact mul_le_mul_of_nonneg_right (hg_le _) (Real.arccos_nonneg _)
        _ = (1 + ε k) * ((1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
              ‖(P k).edgeQ e - (P k).edgeP e‖ * (P k).dihedralAngle e.1 e.2) := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
            ring
    have hSP_body : IsConvexBody (halvedDiff (P k).carrier) :=
      halvedDiff_isConvexBody (P k).carrier_isConvexBody
    have hSP_cont : Continuous (fun u : S2 => supportFn (halvedDiff (P k).carrier) u.1) :=
      (supportFn_continuous hSP_body.isCompact hSP_body.nonempty).comp continuous_subtype_val
    have hSP_int : Integrable (fun u : S2 => supportFn (halvedDiff (P k).carrier) u.1) σSphere :=
      hSP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_le : ∫ u : S2, supportFn (halvedDiff (P k).carrier) u.1 ∂σSphere ≤
        (1 + ε k) * I_S := by
      calc ∫ u : S2, supportFn (halvedDiff (P k).carrier) u.1 ∂σSphere
          ≤ ∫ u : S2, (1 + ε k) * supportFn S u.1 ∂σSphere :=
            integral_mono hSP_int (hS_int.const_mul (1 + ε k)) fun u => hsupp_le u.1
        _ = (1 + ε k) * I_S := integral_const_mul (1 + ε k) _
    calc (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
            gauge S ((P k).edgeQ e - (P k).edgeP e) * (P k).dihedralAngle e.1 e.2
        ≤ (1 + ε k) * ((1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
            ‖(P k).edgeQ e - (P k).edgeP e‖ * (P k).dihedralAngle e.1 e.2) := hsum_le
      _ = (1 + ε k) * (8 * ∫ u : S2, supportFn (halvedDiff (P k).carrier) u.1 ∂σSphere) := by
            rw [polytope_euclid_meanWidth_identity (P k)]
      _ ≤ (1 + ε k) * (8 * ((1 + ε k) * I_S)) := by
            have h8 : (0 : ℝ) ≤ 8 := by norm_num
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le h8) (h1ε_pos k).le
      _ = (1 + ε k) ^ 2 * (8 * I_S) := by ring
  -- Step 4: Fatou's lemma gives `w* ∈ Ω` with `liminf_k F k w* < M < 12`
  have hfatou : ∫⁻ w : S2, Filter.liminf (fun k => F k w) atTop ∂σSphere ≤
      ENNReal.ofReal (8 * I_S) := by
    have h1 : ∫⁻ w : S2, Filter.liminf (fun k => F k w) atTop ∂σSphere ≤
        Filter.liminf (fun k => ∫⁻ w : S2, F k w ∂σSphere) atTop :=
      lintegral_liminf_le hF_meas
    have hlim_rhs : Tendsto (fun k => ENNReal.ofReal ((1 + ε k) ^ 2 * (8 * I_S))) atTop
        (𝓝 (ENNReal.ofReal (8 * I_S))) := by
      have hreal : Tendsto (fun k => (1 + ε k) ^ 2 * (8 * I_S)) atTop (𝓝 (8 * I_S)) := by
        have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
        have h1ε_lim : Tendsto (fun k => 1 + ε k) atTop (𝓝 (1 : ℝ)) := by
          simpa using tendsto_const_nhds.add hε_lim
        simpa using (h1ε_lim.pow 2).mul_const (8 * I_S)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    have h2 : Filter.liminf (fun k => ∫⁻ w : S2, F k w ∂σSphere) atTop ≤
        ENNReal.ofReal (8 * I_S) := by
      rw [← hlim_rhs.liminf_eq]
      exact Filter.liminf_le_liminf (Eventually.of_forall hF_lint)
    exact h1.trans h2
  let M : ℝ := (8 * I_S + 12) / 2
  have hM_gt : 8 * I_S < M := by dsimp only [M]; linarith
  have hM_lt : M < 12 := by dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hex_w : ∃ w ∈ Ω, Filter.liminf (fun k => F k w) atTop < ENNReal.ofReal M := by
    by_contra hno
    push Not at hno
    have hae : ∀ᵐ w ∂σSphere, ENNReal.ofReal M ≤ Filter.liminf (fun k => F k w) atTop := by
      have haeΩ : ∀ᵐ w ∂σSphere, w ∈ Ω := by
        rw [ae_iff]
        exact hΩ_compl_zero
      filter_upwards [haeΩ] with w hw
      exact hno w hw
    have hle : ENNReal.ofReal M ≤ ∫⁻ w : S2, Filter.liminf (fun k => F k w) atTop ∂σSphere := by
      calc ENNReal.ofReal M = ∫⁻ _ : S2, ENNReal.ofReal M ∂σSphere := by
            rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ w : S2, Filter.liminf (fun k => F k w) atTop ∂σSphere := lintegral_mono_ae hae
    have hlt : ENNReal.ofReal (8 * I_S) < ENNReal.ofReal M :=
      (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr hM_gt
    exact (lt_of_le_of_lt (hle.trans hfatou) hlt).false
  obtain ⟨w, hwΩ, hw_liminf⟩ := hex_w
  have hwK : w ∈ segmentFreeSet K := hwΩ.1
  have hwP : ∀ k, w ∈ (P k).goodDirs := fun k => (mem_iInter.mp hwΩ.2) k
  -- Step 5: Pick orthonormal pair `(e1, e2)` in `Perp w.1` and apply `curveVar_le_liminf`
  obtain ⟨e1, e2, horth⟩ := exists_orthonormalPair_perp w
  refine ⟨w, e1, e2, hwK, horth, ?_, ?_⟩
  · -- Lower bound: `0 < curveVar S γ 0 (2π)` via the single chord `[0, π]`
    let γ : ℝ → R3 := radialShadowCurve K w.1 e1 e2
    have hspec := radialShadowCurve_spec hK h0 hwK horth
    let D : Set (Perp w.1) := piW w.1 '' K
    have hDcomp : IsCompact D := hK.isCompact.image (piW w.1).continuous
    have h0D : (0 : Perp w.1) ∈ interior D := by
      rw [← piW_image_interior hK w]
      exact ⟨0, h0, map_zero _⟩
    have hDabs : Absorbent ℝ D := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0D)
    have hgauge_pos : ∀ z : Perp w.1, ‖z‖ = 1 → 0 < gauge D z := fun z hz => by
      obtain ⟨R₀, hR₀⟩ := hDcomp.isBounded.subset_closedBall (0 : Perp w.1)
      let R : ℝ := max R₀ 1
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hlb : ‖z‖ / R ≤ gauge D z :=
        le_gauge_of_subset_closedBall hDabs hR_pos.le
          (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
      rw [hz] at hlb
      exact lt_of_lt_of_le (div_pos one_pos hR_pos) hlb
    have hg1 : 0 < gauge D e1 := hgauge_pos e1 horth.1
    have hg2 : 0 < gauge D (-e1) := hgauge_pos (-e1) (by rw [norm_neg]; exact horth.1)
    have hdiff_ne : γ Real.pi - γ 0 ≠ 0 := by
      intro h0eq
      have hpi0 : piW w.1 (γ Real.pi) - piW w.1 (γ 0) = 0 := by
        rw [← map_sub, h0eq, map_zero]
      rw [(hspec.2.2.1 Real.pi).2, (hspec.2.2.1 0).2] at hpi0
      simp only [radialShadowProj, uVec, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero,
        zero_smul, add_zero, one_smul, neg_smul] at hpi0
      have hcomb : -(((gauge D (-e1))⁻¹ + (gauge D e1)⁻¹) • e1) = 0 := by
        rw [add_smul, neg_add]
        simpa [sub_eq_add_neg] using hpi0
      have hsum_pos : 0 < (gauge D (-e1))⁻¹ + (gauge D e1)⁻¹ :=
        add_pos (inv_pos.mpr hg2) (inv_pos.mpr hg1)
      have he1_ne : e1 ≠ 0 := fun h => by have := horth.1; rw [h, norm_zero] at this; norm_num at this
      have hsc_ne : -((gauge D (-e1))⁻¹ + (gauge D e1)⁻¹) ≠ 0 := neg_ne_zero.mpr hsum_pos.ne'
      rw [← neg_smul] at hcomb
      exact (smul_ne_zero hsc_ne he1_ne) hcomb
    have hgS_pos : 0 < gauge S (γ Real.pi - γ 0) := gauge_halvedDiff_pos hK hdiff_ne
    let t : Fin 2 → ℝ := ![0, Real.pi]
    have ht_mono : Monotone t := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [t, Real.pi_pos.le] at hij ⊢
    have ht_mem : ∀ i : Fin 2, t i ∈ Set.Icc 0 (2 * Real.pi) := fun i => by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, t, Matrix.cons_val_zero, Set.mem_Icc]
        exact ⟨le_rfl, by positivity⟩
      · simp only [Fin.mk_one, Fin.isValue, t, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc]
        exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    have hstep := curveVar_sum_le S γ ht_mono ht_mem
    simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero, t,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hstep
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hgS_pos) hstep
  · -- Upper bound: `curveVar S γ 0 (2π) ≤ liminf_k curveVar S γ_k 0 (2π) < M < 12`
    have hconv : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        Tendsto (fun k => radialShadowCurve (P k).carrier w.1 e1 e2 θ) atTop
          (𝓝 (radialShadowCurve K w.1 e1 e2 θ)) :=
      fun θ _ => radialShadowCurve_tendsto_of_outer_polytopes hK h0 hKsub hPsub hwK hwP horth θ
    have hlsc := curveVar_le_liminf hS hS0 hconv
    have hvar_eq : (fun k => curveVar S (radialShadowCurve (P k).carrier w.1 e1 e2) 0 (2 * Real.pi)) =
        fun k => F k w := by
      funext k
      exact polytope_shadowCurve_var (P k) (hwP k) horth hS hS0 hSsym
    rw [hvar_eq] at hlsc
    have h12 : (12 : ℝ≥0∞) = ENNReal.ofReal 12 := by norm_num
    rw [h12]
    exact lt_of_le_of_lt hlsc (hw_liminf.trans ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hM_lt))

end
end Hadwiger3D
end


theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H1_R2.H3 := by
  intro K hc hv hi hsymm hB hsf hmean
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
  have hhd : Hadwiger3D.halvedDiff K = K := by
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      have hny : -y ∈ K := (hsymm y).mp hy
      have heq : (1 / 2 : ℝ) • (x - y) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-y) := by
        rw [smul_sub, smul_neg, sub_eq_add_neg]
      rw [heq]
      exact hv hx hny (by norm_num) (by norm_num) (by norm_num)
    · intro hz
      exact ⟨z, hz, -z, (hsymm z).mp hz, by rw [sub_neg_eq_add, ← two_smul ℝ z, smul_smul]; norm_num⟩
  obtain ⟨w, e1, e2, hw, horth, _, hlt⟩ :=
    Hadwiger3D.exists_short_shadow_boundary hK h0 (by rwa [hhd]) (by rwa [hhd]) hsf
  rw [hhd] at hlt
  exact ⟨w, e1, e2, hw, horth, hlt⟩
