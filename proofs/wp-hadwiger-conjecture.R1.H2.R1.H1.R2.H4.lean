import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1_H1_R2

-- Proof of wp-hadwiger-conjecture.R1.H2.R1.H1.R2.H4
-- Credit: @barangaroo
-- Proof: https://doi.org/10.5281/zenodo.24734429; builds on the Lean formalization of arXiv:2611.32334
-- Three-opposite-pair illumination and 6-homothet covering from shadow variation < 12.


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
open scoped Topology

namespace Hadwiger3D

noncomputable section

/-! ### Equivalence of illumination and covering (Proposition 2.14) -/

/-- Helper: finite infimum of continuous real-valued functions on a nonempty finset is continuous. -/
private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcont_a : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have hcont_s : Continuous (fun x => s.inf' hs (fun i => f i x)) :=
      ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))
    have heq : (fun x => (s.cons a ha).inf' (Finset.cons_nonempty ha) (fun i => f i x)) =
        fun x => min (f a x) (s.inf' hs (fun i => f i x)) := by
      ext x
      rw [Finset.inf'_cons]
    rw [heq]
    exact hcont_a.min hcont_s

/-- Proposition 2.14 ((iv) ⇒ (iii)): If `u : Fin m → ℝ³` (`m > 0`) illuminates `∂K`, then
`K` is covered by `m` translates of `int(K)`. -/
theorem exists_interior_translate_cover_of_illuminatesBoundary
    {K : Set R3} (hK : IsConvexBody K) {m : ℕ} (hm : 0 < m) {u : Fin m → R3}
    (hillum : IlluminatesBoundary K u) :
    ∃ w : Fin m → R3, K ⊆ ⋃ i : Fin m, (fun x => x + w i) '' interior K := by
  let W : ℕ → Set R3 := fun n =>
    ⋃ i : Fin m, (fun x : R3 => x + ((1 : ℝ) / ((n : ℝ) + 1)) • u i) ⁻¹' interior K
  have hW_open : ∀ n : ℕ, IsOpen (W n) := fun n =>
    isOpen_iUnion fun i => isOpen_interior.preimage (continuous_id.add continuous_const)
  have hW_mono : ∀ {n N : ℕ}, n ≤ N → ∀ {x : R3}, x ∈ K → x ∈ W n → x ∈ W N := by
    intro n N hnN x hxK hxW
    simp only [W, mem_iUnion, mem_preimage] at hxW ⊢
    obtain ⟨i, hi⟩ := hxW
    refine ⟨i, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let θ : ℝ := ((n : ℝ) + 1) / ((N : ℝ) + 1)
    have hθ0 : 0 < θ := div_pos hn_pos hN_pos
    have hθ1 : θ ≤ 1 := by
      rw [div_le_one hN_pos]
      exact_mod_cast Nat.add_le_add_right hnN 1
    have hcombo : (1 - θ) • x + θ • (x + ((1 : ℝ) / ((n : ℝ) + 1)) • u i) =
        x + ((1 : ℝ) / ((N : ℝ) + 1)) • u i := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
      congr 2
      dsimp only [θ]
      field_simp [hn_pos.ne', hN_pos.ne']
    rw [← hcombo]
    exact convex_interior_segment_of_mem hK.convex hi hxK hθ0 hθ1
  have hcover : K ⊆ ⋃ n : ℕ, W n := by
    intro x hxK
    rw [mem_iUnion]
    by_cases hxint : x ∈ interior K
    · let i₀ : Fin m := ⟨0, hm⟩
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
      obtain ⟨n, hn⟩ := exists_nat_gt (‖u i₀‖ / ρ)
      refine ⟨n, ?_⟩
      simp only [W, mem_iUnion, mem_preimage]
      refine ⟨i₀, ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdist : dist (x + ((1 : ℝ) / ((n : ℝ) + 1)) • u i₀) x < ρ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hn_pos), one_div]
        have hlt : ‖u i₀‖ / ρ < (n : ℝ) + 1 := hn.trans (lt_add_one _)
        have hmul : ‖u i₀‖ < ((n : ℝ) + 1) * ρ := (div_lt_iff₀ hρ).mp hlt
        rw [inv_mul_lt_iff₀ hn_pos]
        linarith
      exact interior_maximal hball isOpen_ball (Metric.mem_ball.mpr hdist)
    · have hxfr : x ∈ frontier K := by
        rw [convexBody_frontier_eq hK]
        exact ⟨hxK, hxint⟩
      obtain ⟨i, _, t, ht, hxt⟩ := hillum x hxfr
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / t)
      refine ⟨n, ?_⟩
      simp only [W, mem_iUnion, mem_preimage]
      refine ⟨i, ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hs_lt_t : (1 : ℝ) / ((n : ℝ) + 1) < t := by
        have h1 : 1 / t < (n : ℝ) + 1 := hn.trans (lt_add_one _)
        have h2 : 1 < ((n : ℝ) + 1) * t := (div_lt_iff₀ ht).mp h1
        rw [div_lt_iff₀ hn_pos]
        linarith
      let θ : ℝ := ((1 : ℝ) / ((n : ℝ) + 1)) / t
      have hθ0 : 0 < θ := div_pos (div_pos one_pos hn_pos) ht
      have hθ1 : θ ≤ 1 := (div_le_one ht).mpr hs_lt_t.le
      have hcombo : (1 - θ) • x + θ • (x + t • u i) =
          x + ((1 : ℝ) / ((n : ℝ) + 1)) • u i := by
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
        congr 2
        dsimp only [θ]
        field_simp [ht.ne', hn_pos.ne']
      rw [← hcombo]
      exact convex_interior_segment_of_mem hK.convex hxt hxK hθ0 hθ1
  obtain ⟨s, hs⟩ := hK.isCompact.elim_finite_subcover W hW_open hcover
  let N : ℕ := s.sup id
  refine ⟨fun i => -(((1 : ℝ) / ((N : ℝ) + 1)) • u i), ?_⟩
  intro x hxK
  have hx_union := hs hxK
  simp only [mem_iUnion, exists_prop] at hx_union
  obtain ⟨n, hns, hxn⟩ := hx_union
  have hxN : x ∈ W N := hW_mono (Finset.le_sup (f := id) hns) hxK hxn
  simp only [W, mem_iUnion, mem_preimage] at hxN
  obtain ⟨i, hi⟩ := hxN
  rw [mem_iUnion]
  refine ⟨i, x + ((1 : ℝ) / ((N : ℝ) + 1)) • u i, hi, ?_⟩
  dsimp only
  abel

/-- Proposition 2.14 ((iii) ⇒ (ii)): If `K` is covered by `m` translates of `int(K)`, then
`K` is covered by `m` uniform smaller positive homothets `r • K + v i` with `r ∈ (0, 1)`. -/
theorem covering_of_interior_translate_cover
    {K : Set R3} (hK : IsConvexBody K) {m : ℕ} (hm : 0 < m) {w : Fin m → R3}
    (hcov : K ⊆ ⋃ i : Fin m, (fun x => x + w i) '' interior K) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → R3,
      K ⊆ ⋃ i : Fin m, (fun x => r • x + v i) '' K := by
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  let T : R3 ≃ₜ R3 := Homeomorph.addRight (-p₀)
  let K₀ : Set R3 := T '' K
  have hK₀ : IsConvexBody K₀ := by
    simpa [K₀, T, sub_eq_add_neg] using hK.translate (-p₀)
  have hK₀_int : interior K₀ = T '' interior K := (T.image_interior K).symm
  have h0_int : (0 : R3) ∈ interior K₀ := by
    rw [hK₀_int]
    exact ⟨p₀, hp₀, by simp [T]⟩
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let f : R3 → ℝ := fun y =>
    (Finset.univ : Finset (Fin m)).inf' hne_fin (fun i => gauge K₀ (y - w i))
  have hf_cont : Continuous f := by
    refine continuous_finset_inf' Finset.univ hne_fin _ fun i _ => ?_
    exact (convexBody_gauge_continuous hK₀ h0_int).comp (continuous_id.sub continuous_const)
  have hf_lt_one : ∀ y ∈ K₀, f y < 1 := by
    rintro y ⟨x, hxK, rfl⟩
    have hx_cov := hcov hxK
    rw [mem_iUnion] at hx_cov
    obtain ⟨i, z, hz_int, hzx⟩ := hx_cov
    have hmem : T x - w i ∈ interior K₀ := by
      rw [hK₀_int]
      refine ⟨z, hz_int, ?_⟩
      change z + -p₀ = (x + -p₀) - w i
      dsimp only at hzx
      rw [← hzx]
      abel
    have hlt : gauge K₀ (T x - w i) < 1 := (mem_interior_iff_gauge_lt_one hK₀ h0_int _).mp hmem
    exact lt_of_le_of_lt (Finset.inf'_le (f := fun j => gauge K₀ (T x - w j)) (Finset.mem_univ i)) hlt
  obtain ⟨y_max, hy_max_mem, hy_max⟩ :=
    hK₀.isCompact.exists_isMaxOn hK₀.nonempty hf_cont.continuousOn
  let r : ℝ := max (1 / 2) (f y_max)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (hf_lt_one y_max hy_max_mem)
  refine ⟨r, hr0, hr1, fun i => w i + (1 - r) • p₀, ?_⟩
  intro x hxK
  have hyK₀ : T x ∈ K₀ := mem_image_of_mem T hxK
  have hfle : f (T x) ≤ r := (hy_max hyK₀).trans (le_max_right _ _)
  obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_inf' hne_fin (fun j => gauge K₀ (T x - w j))
  have hgi : gauge K₀ (T x - w i) ≤ r := by
    change f (T x) = gauge K₀ (T x - w i) at hi_eq
    linarith
  have hscaled : r⁻¹ • (T x - w i) ∈ K₀ := by
    rw [mem_iff_gauge_le_one hK₀ h0_int,
      convexBody_gauge_smul_of_nonneg K₀ (inv_nonneg.mpr hr0.le)]
    calc r⁻¹ * gauge K₀ (T x - w i) ≤ r⁻¹ * r :=
          mul_le_mul_of_nonneg_left hgi (inv_nonneg.mpr hr0.le)
      _ = 1 := inv_mul_cancel₀ hr0.ne'
  obtain ⟨q, hqK, hq_eq⟩ := hscaled
  rw [mem_iUnion]
  refine ⟨i, q, hqK, ?_⟩
  have hmul : r • (q + -p₀) = (x + -p₀) - w i := by
    change r • T q = T x - w i
    rw [hq_eq, smul_inv_smul₀ hr0.ne']
  have hx_eq : x = r • q + (w i + (1 - r) • p₀) := by
    rw [smul_add, smul_neg] at hmul
    rw [sub_smul, one_smul]
    calc x = (x + -p₀ - w i) + w i + p₀ := by abel
      _ = (r • q + -(r • p₀)) + w i + p₀ := by rw [← hmul]
      _ = r • q + (w i + (p₀ - r • p₀)) := by abel
  exact hx_eq.symm

/-- Proposition 2.14: If `K` is a convex body and `u : Fin m → ℝ³` (`0 < m`) illuminates `∂K`,
then `K` can be covered by `m` uniform smaller positive homothets `r • K + v i` with `r ∈ (0, 1)`. -/
theorem covering_of_illuminatesBoundary
    {K : Set R3} (hK : IsConvexBody K) {m : ℕ} (hm : 0 < m) {u : Fin m → R3}
    (hillum : IlluminatesBoundary K u) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → R3,
      K ⊆ ⋃ i : Fin m, (fun x => r • x + v i) '' K := by
  obtain ⟨w, hw⟩ := exists_interior_translate_cover_of_illuminatesBoundary hK hm hillum
  exact covering_of_interior_translate_cover hK hm hw

/-! ### Affine invariance and parallelepipeds (Lemma 2.15) -/

/-- Lemma 2.15(i) (fixed ratio): covering `(fun x => A x + b) '' K` by `m` homothets of ratio `r`
implies covering `K` by `m` homothets of the same ratio `r`. -/
theorem covering_affine_invariant_fixed_ratio
    {K : Set R3} (A : R3 ≃L[ℝ] R3) (b : R3) {m : ℕ} {r : ℝ} {v : Fin m → R3}
    (hcov : (fun x => A x + b) '' K ⊆
      ⋃ i : Fin m, (fun y => r • y + v i) '' ((fun x => A x + b) '' K)) :
    ∃ w : Fin m → R3, K ⊆ ⋃ i : Fin m, (fun x => r • x + w i) '' K := by
  refine ⟨fun i => A.symm (v i + (r - 1) • b), ?_⟩
  intro x hxK
  have hmem := hcov (mem_image_of_mem (fun z => A z + b) hxK)
  rw [mem_iUnion] at hmem
  obtain ⟨i, _, ⟨y, hyK, rfl⟩, heq⟩ := hmem
  rw [mem_iUnion]
  refine ⟨i, y, hyK, ?_⟩
  apply A.injective
  have hmap : A (r • y + A.symm (v i + (r - 1) • b)) = r • A y + v i + (r - 1) • b := by
    rw [map_add, map_smul, A.apply_symm_apply]
    abel
  have h1 : r • (A y + b) + v i = A x + b := heq
  rw [smul_add] at h1
  rw [hmap, sub_smul, one_smul]
  have h2 : A x = r • A y + r • b + v i - b := by
    calc A x = (A x + b) - b := by abel
      _ = (r • A y + r • b + v i) - b := by rw [← h1]
  rw [h2]
  abel

/-- Lemma 2.15(i): covering `(fun x => A x + b) '' K` by `m` uniform smaller homothets implies
covering `K` by `m` uniform smaller homothets. -/
theorem covering_affine_invariant
    {K : Set R3} (A : R3 ≃L[ℝ] R3) (b : R3) {m : ℕ}
    (hcov : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → R3,
      (fun x => A x + b) '' K ⊆
        ⋃ i : Fin m, (fun y => r • y + v i) '' ((fun x => A x + b) '' K)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → R3,
      K ⊆ ⋃ i : Fin m, (fun x => r • x + v i) '' K := by
  obtain ⟨r, hr0, hr1, v, hcov⟩ := hcov
  obtain ⟨w, hw⟩ := covering_affine_invariant_fixed_ratio A b hcov
  exact ⟨r, hr0, hr1, w, hw⟩

/-- Forward direction of Lemma 2.15(i): covering `K` implies covering `(fun x => A x + b) '' K`. -/
theorem covering_affine_invariant_forward
    {K : Set R3} (A : R3 ≃L[ℝ] R3) (b : R3) {m : ℕ}
    (hcov : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → R3,
      K ⊆ ⋃ i : Fin m, (fun x => r • x + v i) '' K) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → R3,
      (fun x => A x + b) '' K ⊆
        ⋃ i : Fin m, (fun y => r • y + v i) '' ((fun x => A x + b) '' K) := by
  obtain ⟨r, hr0, hr1, v, hcov⟩ := hcov
  refine ⟨r, hr0, hr1, fun i => A (v i) + (1 - r) • b, ?_⟩
  rintro _ ⟨x, hxK, rfl⟩
  have hmem := hcov hxK
  rw [mem_iUnion] at hmem
  obtain ⟨i, y, hyK, rfl⟩ := hmem
  rw [mem_iUnion]
  refine ⟨i, A y + b, mem_image_of_mem _ hyK, ?_⟩
  dsimp only
  rw [smul_add, map_add, map_smul, sub_smul, one_smul]
  abel

/-- The standard unit cube `[-1, 1]³` is covered by `8` homothets of ratio `2 / 3`. -/
theorem unitCube_covered_by_eight :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin 8 → R3,
      unitCube ⊆ ⋃ i : Fin 8, (fun x => r • x + v i) '' unitCube := by
  let signBit : Fin 8 → Fin 3 → ℝ := fun k j =>
    if (k.val / 2 ^ j.val) % 2 = 0 then -1 else 1
  let v : Fin 8 → R3 := fun k =>
    (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j => (1 / 3 : ℝ) * signBit k j)
  refine ⟨2 / 3, by norm_num, by norm_num, v, ?_⟩
  intro x hx
  let b0 : ℕ := if x 0 ≤ 0 then 0 else 1
  let b1 : ℕ := if x 1 ≤ 0 then 0 else 1
  let b2 : ℕ := if x 2 ≤ 0 then 0 else 1
  have hb0 : b0 ≤ 1 := by dsimp [b0]; split_ifs <;> omega
  have hb1 : b1 ≤ 1 := by dsimp [b1]; split_ifs <;> omega
  have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
  let k : Fin 8 := ⟨b0 + 2 * b1 + 4 * b2, by omega⟩
  have hsign : ∀ j : Fin 3, signBit k j = if x j ≤ 0 then -1 else 1 := by
    intro j
    fin_cases j <;>
      by_cases h0 : x 0 ≤ 0 <;> by_cases h1 : x 1 ≤ 0 <;> by_cases h2 : x 2 ≤ 0 <;>
      simp [signBit, k, b0, b1, b2, h0, h1, h2]
  let y : R3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j => (3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * signBit k j))
  have hy : y ∈ unitCube := by
    intro j
    have hxj : |x j| ≤ 1 := hx j
    rw [abs_le] at hxj
    change |(3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * signBit k j)| ≤ 1
    rw [hsign j, abs_le]
    split_ifs with hle <;> constructor <;> linarith
  rw [mem_iUnion]
  refine ⟨k, y, hy, ?_⟩
  ext j
  change (2 / 3 : ℝ) * ((3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * signBit k j)) +
    (1 / 3 : ℝ) * signBit k j = x j
  ring

/-- Lemma 2.15(ii): Every parallelepiped can be covered by 8 uniform smaller positive homothets. -/
theorem parallelepiped_covered_by_eight {K : Set R3} (hK : IsParallelepiped K) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin 8 → R3,
      K ⊆ ⋃ i : Fin 8, (fun x => r • x + v i) '' K := by
  obtain ⟨A, b, rfl⟩ := hK
  exact covering_affine_invariant_forward A b unitCube_covered_by_eight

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
open Set Metric Filter Finset
open scoped Topology Pointwise

namespace Hadwiger3D
namespace Lassak

noncomputable section

/-- Polar body `K° = {y ∈ ℝ³ : ∀ x ∈ K, ⟨y, x⟩ ≤ 1}`. -/
def polarBody (K : Set R3) : Set R3 :=
  {y : R3 | ∀ x ∈ K, inner ℝ y x ≤ 1}

/-- Active dual face `F_x(K) = {y ∈ K° : ⟨y, x⟩ = 1}` at a boundary point `x`. -/
def activeFace (K : Set R3) (x : R3) : Set R3 :=
  {y : R3 | y ∈ polarBody K ∧ inner ℝ y x = 1}

/-- Active dual faces over a subset `A ⊆ ∂K`. -/
def activeFaceUnion (K A : Set R3) : Set R3 :=
  ⋃ x ∈ A, activeFace K x

lemma polarBody_symm {K : Set R3} (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) (y : R3) :
    y ∈ polarBody K ↔ -y ∈ polarBody K := by
  constructor
  · intro hy x hx
    have h := hy (-x) ((hsymm x).mp hx)
    simpa [inner_neg_left, inner_neg_right] using h
  · intro hy x hx
    have h := hy (-x) ((hsymm x).mp hx)
    simpa [inner_neg_left, inner_neg_right] using h

lemma polarBody_abs_le {K : Set R3} (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    {y : R3} (hy : y ∈ polarBody K) {x : R3} (hx : x ∈ K) :
    |inner ℝ y x| ≤ 1 := by
  rw [abs_le]
  refine ⟨?_, hy x hx⟩
  have h := hy (-x) ((hsymm x).mp hx)
  rw [inner_neg_right] at h
  linarith

lemma polarBody_convex (K : Set R3) : Convex ℝ (polarBody K) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab x hx
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith [hy₁ x hx, hy₂ x hx]

lemma polarBody_isClosed (K : Set R3) : IsClosed (polarBody K) := by
  have heq : polarBody K = ⋂ x ∈ K, {y : R3 | inner ℝ y x ≤ 1} := by
    ext y; simp [polarBody]
  rw [heq]
  exact isClosed_biInter fun x _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

lemma polarBody_isCompact {K : Set R3} (h0 : (0 : R3) ∈ interior K) :
    IsCompact (polarBody K) := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hsub : polarBody K ⊆ Metric.closedBall (0 : R3) (2 / r) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hy0 : y = 0
    · rw [hy0, norm_zero]; positivity
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let x : R3 := (r / (2 * ‖y‖)) • y
      have hxK : x ∈ K := by
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        have : r / (2 * ‖y‖) * ‖y‖ = r / 2 := by field_simp [hyn.ne']
        linarith
      have hin := hy x hxK
      dsimp only [x] at hin
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hin
      have h1 : r / (2 * ‖y‖) * ‖y‖ ^ 2 = r * ‖y‖ / 2 := by field_simp [hyn.ne']
      rw [h1] at hin
      rw [le_div_iff₀ hr_pos]
      linarith
  exact (isCompact_closedBall (0 : R3) (2 / r)).of_isClosed_subset (polarBody_isClosed K) hsub

lemma activeFace_convex (K : Set R3) (x : R3) : Convex ℝ (activeFace K x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨polarBody_convex K hy₁.1 hy₂.1 ha hb hab, ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hy₁.2, hy₂.2]
  linarith

lemma activeFace_neg {K : Set R3} (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) (x y : R3) :
    y ∈ activeFace K x ↔ -y ∈ activeFace K (-x) := by
  simp only [activeFace, Set.mem_ofPred_eq, inner_neg_left, inner_neg_right, neg_neg]
  exact and_congr_left' (polarBody_symm hsymm y)

lemma activeFace_nonempty {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {x : R3} (hx : x ∈ frontier K) : (activeFace K x).Nonempty := by
  obtain ⟨n, hn1, hnsup⟩ := exists_supporting_normal hK hx
  have hpos : 0 < inner ℝ n x := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    have hrn : (r / 2) • n ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), hn1, mul_one]
      linarith
    have hle := hnsup _ hrn
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hn1] at hle
    linarith
  refine ⟨(inner ℝ n x)⁻¹ • n, ?_, ?_⟩
  · intro z hz
    rw [real_inner_smul_left]
    have hle := hnsup z hz
    calc (inner ℝ n x)⁻¹ * inner ℝ n z ≤ (inner ℝ n x)⁻¹ * inner ℝ n x :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · rw [real_inner_smul_left, inv_mul_cancel₀ hpos.ne']

/-- Exact polar characterization of illumination at a boundary point `x ∈ ∂K`. -/
theorem illuminates_iff_activeFace {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {x : R3} (hx : x ∈ frontier K) {u : R3} (hu : u ≠ 0) :
    Illuminates K u x ↔ ∀ y ∈ activeFace K x, inner ℝ y u < 0 := by
  constructor
  · rintro ⟨_, t, ht, hxt⟩ y hy
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxt)
    have hyn : y ≠ 0 := fun h => by have := hy.2; rw [h, inner_zero_left] at this; norm_num at this
    have hyn_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyn
    let z : R3 := (x + t • u) + (r / (2 * ‖y‖)) • y
    have hzK : z ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have : r / (2 * ‖y‖) * ‖y‖ = r / 2 := by field_simp [hyn_pos.ne']
      linarith
    have hle := hy.1 z hzK
    dsimp only [z] at hle
    rw [inner_add_right, inner_add_right, hy.2, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hle
    have hpos_term : 0 < r / (2 * ‖y‖) * ‖y‖ ^ 2 := by positivity
    by_contra hge
    push Not at hge
    have : 0 ≤ t * inner ℝ y u := mul_nonneg ht.le hge
    linarith
  · intro hneg
    refine ⟨hu, ?_⟩
    by_contra hno
    push Not at hno
    have hex_y : ∀ n : ℕ, ∃ y ∈ polarBody K,
        1 ≤ inner ℝ y (x + ((1 : ℝ) / ((n : ℝ) + 1)) • u) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      let p : R3 := x + ((1 : ℝ) / ((n : ℝ) + 1)) • u
      have hp_not_int : p ∉ interior K := hno _ hpos
      obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK.convex_interior isOpen_interior hp_not_int
      let v : R3 := (InnerProductSpace.toDual ℝ R3).symm f
      have hv : ∀ z : R3, inner ℝ v z = f z := fun z => by simp [v]
      have hfp_pos : 0 < inner ℝ v p := by
        have hlt := hf 0 h0
        rw [← hv 0, ← hv p, inner_zero_right] at hlt
        exact hlt
      let M : ℝ := supportFn K v
      have hM_le : M ≤ inner ℝ v p := by
        rw [supportFn_le_iff hK.isCompact hK.nonempty]
        intro z hz
        rw [← convexBody_closure_interior hK] at hz
        have hcont : Continuous (fun w : R3 => inner ℝ v w) :=
          continuous_const.inner continuous_id
        have hle_int : ∀ w ∈ interior K, inner ℝ v w ≤ inner ℝ v p := fun w hw => by
          rw [hv w, hv p]; exact (hf w hw).le
        rw [real_inner_comm]
        exact le_on_closure hle_int hcont.continuousOn continuousOn_const hz
      have hM_pos : 0 < M := by
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
        have hv_ne : v ≠ 0 := fun h => by rw [h, inner_zero_left] at hfp_pos; exact lt_irrefl 0 hfp_pos
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        have hmem : (r / (2 * ‖v‖)) • v ∈ K := by
          apply hball
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
          have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hvn.ne']
          linarith
        have hin := inner_le_supportFn hK.isCompact hmem v
        rw [real_inner_comm] at hin
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hin
        exact lt_of_lt_of_le (by positivity) hin
      refine ⟨M⁻¹ • v, ?_, ?_⟩
      · intro z hz
        rw [real_inner_smul_left]
        have hin : inner ℝ v z ≤ M := by
          rw [real_inner_comm]
          exact inner_le_supportFn hK.isCompact hz v
        calc M⁻¹ * inner ℝ v z ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hin (inv_nonneg.mpr hM_pos.le)
          _ = 1 := inv_mul_cancel₀ hM_pos.ne'
      · rw [real_inner_smul_left]
        calc (1 : ℝ) = M⁻¹ * M := (inv_mul_cancel₀ hM_pos.ne').symm
          _ ≤ M⁻¹ * inner ℝ v p := mul_le_mul_of_nonneg_left hM_le (inv_nonneg.mpr hM_pos.le)
    choose y hy_pol hy_ge using hex_y
    obtain ⟨y₀, hy₀_pol, φ, hφ_strict, hy_lim⟩ := (polarBody_isCompact h0).tendsto_subseq hy_pol
    have hε_lim : Tendsto (fun k : ℕ => ((1 : ℝ) / ((φ k : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_strict.tendsto_atTop
    have hp_lim : Tendsto (fun k : ℕ => x + ((1 : ℝ) / ((φ k : ℝ) + 1)) • u) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (hε_lim.smul_const u)
    have hin_lim : Tendsto (fun k : ℕ => inner ℝ (y (φ k)) (x + ((1 : ℝ) / ((φ k : ℝ) + 1)) • u))
        atTop (𝓝 (inner ℝ y₀ x)) := hy_lim.inner hp_lim
    have hge1 : 1 ≤ inner ℝ y₀ x :=
      ge_of_tendsto hin_lim (Eventually.of_forall fun k => hy_ge (φ k))
    have hxK : x ∈ K := by
      rw [convexBody_frontier_eq hK] at hx; exact hx.1
    have hy₀_face : y₀ ∈ activeFace K x :=
      ⟨hy₀_pol, le_antisymm (hy₀_pol x hxK) hge1⟩
    have hnonneg_k : ∀ k : ℕ, 0 ≤ inner ℝ (y (φ k)) u := by
      intro k
      have h1 := hy_ge (φ k)
      rw [inner_add_right, real_inner_smul_right] at h1
      have h2 := hy_pol (φ k) x hxK
      have hpos : (0 : ℝ) < 1 / ((φ k : ℝ) + 1) := by positivity
      nlinarith
    have hnonneg : 0 ≤ inner ℝ y₀ u :=
      ge_of_tendsto (hy_lim.inner tendsto_const_nhds) (Eventually.of_forall hnonneg_k)
    linarith [hneg y₀ hy₀_face]

/-- Compactness of `⋃_{x ∈ A} F_x(K)` for compact `A ⊆ ∂K`. -/
lemma activeFaceUnion_isCompact {K A : Set R3} (h0 : (0 : R3) ∈ interior K) (hA : IsCompact A) :
    IsCompact (activeFaceUnion K A) := by
  have hsub : activeFaceUnion K A ⊆ polarBody K := by
    rintro y ⟨_, ⟨x, rfl⟩, ⟨_, ⟨_, rfl⟩, hy⟩⟩
    exact hy.1
  refine (polarBody_isCompact h0).of_isClosed_subset ?_ hsub
  rw [← isSeqClosed_iff_isClosed]
  intro y y₀ hy hlim
  have hex : ∀ n, ∃ x ∈ A, y n ∈ activeFace K x := fun n => by
    simpa [activeFaceUnion] using hy n
  choose x hxA hyx using hex
  obtain ⟨x₀, hx₀A, φ, hφ_strict, hx_lim⟩ := hA.tendsto_subseq hxA
  have hy_sub : Tendsto (y ∘ φ) atTop (𝓝 y₀) := hlim.comp hφ_strict.tendsto_atTop
  have hpol : y₀ ∈ polarBody K :=
    (polarBody_isClosed K).mem_of_tendsto hlim (Eventually.of_forall fun n => (hyx n).1)
  have heq1 : inner ℝ y₀ x₀ = 1 :=
    tendsto_nhds_unique (hy_sub.inner hx_lim) (by simpa [Function.comp] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr fun k =>
        ((hyx (φ k)).2).symm)
  exact mem_biUnion hx₀A ⟨hpol, heq1⟩

/-- Openness of illumination around a compact subset `A ⊆ ∂K`. -/
lemma illuminates_open_nhds {K A : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hA : IsCompact A) (hAfr : A ⊆ frontier K) {u : R3}
    (hu : ∀ x ∈ A, Illuminates K u x) :
    ∃ δ > 0, ∀ x ∈ frontier K, (∃ a ∈ A, dist x a < δ) → Illuminates K u x := by
  by_cases hAne : A.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hAne
    have hu_ne : u ≠ 0 := (hu a₀ ha₀).1
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ x ∈ frontier K, (∃ a ∈ A, dist x a < 1 / ((n : ℝ) + 1)) ∧
        ¬ Illuminates K u x := fun n => hno (1 / ((n : ℝ) + 1)) (by positivity)
    choose x hxfr hxa hnot using hex
    choose a haA hdist using hxa
    have hex_y : ∀ n : ℕ, ∃ y ∈ activeFace K (x n), 0 ≤ inner ℝ y u := by
      intro n
      have h := (illuminates_iff_activeFace hK h0 (hxfr n) hu_ne).not.mp (hnot n)
      push Not at h
      exact h
    choose y hyface hyge using hex_y
    obtain ⟨a₀', ha₀'A, φ, hφ_strict, ha_lim⟩ := hA.tendsto_subseq haA
    obtain ⟨y₀, hy₀_pol, ψ, hψ_strict, hy_lim⟩ :=
      (polarBody_isCompact h0).tendsto_subseq (fun k => (hyface (φ k)).1)
    let σ : ℕ → ℕ := φ ∘ ψ
    have hσ_tendsto : Tendsto σ atTop atTop := (hφ_strict.comp hψ_strict).tendsto_atTop
    have haσ_lim : Tendsto (fun j => a (σ j)) atTop (𝓝 a₀') := ha_lim.comp hψ_strict.tendsto_atTop
    have hxσ_lim : Tendsto (fun j => x (σ j)) atTop (𝓝 a₀') := by
      rw [Metric.tendsto_atTop] at haσ_lim ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := haσ_lim (ε / 2) (by linarith)
      obtain ⟨N₂, hN₂⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_tendsto).eventually
        (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < ε / 2 by linarith)) |>.exists_forall_of_atTop
      refine ⟨max N₁ N₂, fun j hj => ?_⟩
      have h1 := hN₁ j (le_of_max_le_left hj)
      have h2 := hN₂ j (le_of_max_le_right hj)
      simp only [Function.comp_apply, Real.dist_eq, sub_zero,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / ((σ j : ℝ) + 1))] at h2
      have h3 := hdist (σ j)
      calc dist (x (σ j)) a₀' ≤ dist (x (σ j)) (a (σ j)) + dist (a (σ j)) a₀' := dist_triangle _ _ _
        _ < 1 / ((σ j : ℝ) + 1) + ε / 2 := add_lt_add h3 h1
        _ < ε := by linarith
    have heq1 : inner ℝ y₀ a₀' = 1 :=
      tendsto_nhds_unique (hy_lim.inner hxσ_lim)
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr fun j =>
          ((hyface (σ j)).2).symm)
    have hge0 : 0 ≤ inner ℝ y₀ u :=
      ge_of_tendsto (hy_lim.inner tendsto_const_nhds) (Eventually.of_forall fun j => hyge (σ j))
    have hlt0 := (illuminates_iff_activeFace hK h0 (hAfr ha₀'A) hu_ne).mp (hu a₀' ha₀'A)
      y₀ ⟨hy₀_pol, heq1⟩
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hAne
    refine ⟨1, zero_lt_one, fun x _ ⟨a, ha, _⟩ => ?_⟩
    rw [hAne] at ha
    exact ha.elim

/-- Carathéodory compactness: in a finite-dimensional real normed space, the convex hull of a
compact set is compact. -/
lemma isCompact_convexHull_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  by_cases hSne : S.Nonempty
  · let d : ℕ := Module.finrank ℝ E + 1
    let Φ : (Fin d → ℝ) × (Fin d → E) → E := fun p => ∑ i : Fin d, p.1 i • p.2 i
    have hΦ_cont : Continuous Φ :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
    have hdom_comp : IsCompact (stdSimplex ℝ (Fin d) ×ˢ Set.pi Set.univ (fun _ : Fin d => S)) :=
      (isCompact_stdSimplex ℝ (Fin d)).prod (isCompact_univ_pi fun _ => hS)
    have heq : convexHull ℝ S = Φ '' (stdSimplex ℝ (Fin d) ×ˢ Set.pi Set.univ (fun _ : Fin d => S)) := by
      apply Set.Subset.antisymm
      · intro z hz
        rw [convexHull_eq_union] at hz
        simp only [Set.mem_iUnion, exists_prop] at hz
        obtain ⟨t, ht_sub, ht_ind, hz_t⟩ := hz
        have ht_card : t.card ≤ d := by
          have hle := ht_ind.card_le_finrank_succ
          rw [Fintype.card_coe] at hle
          exact le_trans hle (Nat.add_le_add_right (Submodule.finrank_le _) 1)
        rw [Finset.convexHull_eq] at hz_t
        obtain ⟨w, hw0, hw1, hsum⟩ := hz_t
        rw [Finset.centerMass_eq_of_sum_1 t id hw1] at hsum
        obtain ⟨x₀, hx₀⟩ := hSne
        let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
        let lam : Fin d → ℝ := fun i =>
          if h : i.val < t.card then w (e ⟨i.val, h⟩).1 else 0
        let pts : Fin d → E := fun i =>
          if h : i.val < t.card then (e ⟨i.val, h⟩).1 else x₀
        have himg_inj : Set.InjOn (Fin.castLE ht_card) (Finset.univ : Finset (Fin t.card)) :=
          fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)
        refine ⟨(lam, pts), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro i
          dsimp only [lam]
          split_ifs with h
          · exact hw0 _ (e ⟨i.val, h⟩).2
          · exact le_rfl
        · change ∑ i : Fin d, lam i = 1
          have hsub : ∑ i : Fin d, lam i =
              ∑ i ∈ Finset.univ.image (Fin.castLE ht_card), lam i := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hni => ?_
            dsimp only [lam]
            rw [dif_neg]
            intro hlt
            exact hni (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          rw [hsub, Finset.sum_image himg_inj]
          have h1 : ∑ j : Fin t.card, lam (Fin.castLE ht_card j) = ∑ j : Fin t.card, w (e j).1 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [lam, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta]
          rw [h1, Equiv.sum_comp e (fun x : t => w x.1), Finset.sum_coe_sort t w]
          exact hw1
        · intro i _
          dsimp only [pts]
          split_ifs with h
          · exact ht_sub (e ⟨i.val, h⟩).2
          · exact hx₀
        · change ∑ i : Fin d, lam i • pts i = z
          have hsub : ∑ i : Fin d, lam i • pts i =
              ∑ i ∈ Finset.univ.image (Fin.castLE ht_card), lam i • pts i := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hni => ?_
            have hnot : ¬ i.val < t.card := fun hlt =>
              hni (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp only [lam, dif_neg hnot, zero_smul]
          rw [hsub, Finset.sum_image himg_inj]
          have h1 : ∑ j : Fin t.card, lam (Fin.castLE ht_card j) • pts (Fin.castLE ht_card j) =
              ∑ j : Fin t.card, w (e j).1 • (e j).1 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [lam, pts, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta]
          rw [h1, Equiv.sum_comp e (fun x : t => w x.1 • x.1), Finset.sum_coe_sort t (fun x => w x • x)]
          simpa using hsum
      · rintro _ ⟨⟨lam, pts⟩, ⟨⟨hlam0, hlam1⟩, hpts⟩, rfl⟩
        dsimp only [Φ]
        rw [← Finset.centerMass_eq_of_sum_1 Finset.univ pts hlam1]
        exact (convex_convexHull ℝ S).centerMass_mem (fun i _ => hlam0 i) (by rw [hlam1]; exact zero_lt_one)
          (fun i _ => subset_convexHull ℝ S (hpts i trivial))
    rw [heq]
    exact hdom_comp.image hΦ_cont
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    rw [hSne, convexHull_empty]
    exact isCompact_empty

/-- Compact-set unilluminability criterion: a nonempty compact subset `A ⊆ ∂K` admits no single
illuminating direction iff `0 ∈ conv(⋃_{x ∈ A} F_x(K))`. -/
theorem not_exists_illuminates_iff_zero_mem_convexHull {K A : Set R3}
    (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hA : IsCompact A) (hAne : A.Nonempty) (hAfr : A ⊆ frontier K) :
    (¬ ∃ u : R3, ∀ x ∈ A, Illuminates K u x) ↔
      (0 : R3) ∈ convexHull ℝ (activeFaceUnion K A) := by
  let F : Set R3 := activeFaceUnion K A
  have hFcomp : IsCompact F := activeFaceUnion_isCompact h0 hA
  have hFne : F.Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨y, hy⟩ := activeFace_nonempty hK h0 (hAfr ha)
    exact ⟨y, mem_biUnion ha hy⟩
  have hCcomp : IsCompact (convexHull ℝ F) := isCompact_convexHull_of_isCompact hFcomp
  have hCconv : Convex ℝ (convexHull ℝ F) := convex_convexHull ℝ F
  have hCne : (convexHull ℝ F).Nonempty := hFne.mono (subset_convexHull ℝ F)
  constructor
  · intro hno
    by_contra h0not
    obtain ⟨w, hw_ne, hsep⟩ :=
      exists_strict_separating_vector hCne hCcomp.isClosed hCconv h0not
    apply hno
    refine ⟨w, fun x hx => ?_⟩
    rw [illuminates_iff_activeFace hK h0 (hAfr hx) hw_ne]
    intro y hy
    have hyC : y ∈ convexHull ℝ F := subset_convexHull ℝ F (mem_biUnion hx hy)
    have hle := hsep y hyC
    rw [inner_zero_right, zero_sub, real_inner_comm] at hle
    have hpos : 0 < ‖w‖ ^ 2 := by positivity
    linarith
  · rintro h0mem ⟨u, hu⟩
    obtain ⟨a₀, ha₀⟩ := hAne
    have hu_ne : u ≠ 0 := (hu a₀ ha₀).1
    have hneg_F : ∀ y ∈ F, inner ℝ y u < 0 := by
      rintro y hy
      dsimp only [F, activeFaceUnion] at hy
      rw [mem_iUnion₂] at hy
      obtain ⟨x, hxA, hyx⟩ := hy
      exact (illuminates_iff_activeFace hK h0 (hAfr hxA) hu_ne).mp (hu x hxA) y hyx
    have hsub : F ⊆ {y : R3 | inner ℝ y u < 0} := hneg_F
    have hconv_half : Convex ℝ {y : R3 | inner ℝ y u < 0} := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      have h1 : inner ℝ y₁ u < 0 := hy₁
      have h2 : inner ℝ y₂ u < 0 := hy₂
      change inner ℝ (a • y₁ + b • y₂) u < 0
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      by_cases ha0 : a = 0
      · subst ha0; simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact h2
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    have h0neg : inner ℝ (0 : R3) u < 0 := convexHull_min hsub hconv_half h0mem
    rw [inner_zero_left] at h0neg
    exact lt_irrefl 0 h0neg

/-- Extracting a finite strictly positive convex combination `∑ y ∈ t, w y • y = 0` from
`0 ∈ conv(S)`. -/
lemma exists_finset_pos_combo_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {z : E} (hz : z ∈ convexHull ℝ S) :
    ∃ (t : Finset E) (w : E → ℝ),
      t.Nonempty ∧ (∀ y ∈ t, y ∈ S) ∧ (∀ y ∈ t, 0 < w y) ∧
      (∑ y ∈ t, w y = 1) ∧ ∑ y ∈ t, w y • y = z := by
  classical
  rw [_root_.convexHull_eq] at hz
  obtain ⟨ι, s, w, p, hw0, hw1, hp, hsum⟩ := hz
  rw [Finset.centerMass_eq_of_sum_1 s p hw1] at hsum
  let s' : Finset ι := s.filter (fun i => 0 < w i)
  have hs'_sub : s' ⊆ s := Finset.filter_subset _ _
  have hw_zero_off : ∀ i ∈ s, i ∉ s' → w i = 0 := by
    intro i hi hni
    simp only [s', Finset.mem_filter, not_and, not_lt] at hni
    exact le_antisymm (hni hi) (hw0 i hi)
  have hsum_w : ∑ i ∈ s', w i = 1 := by
    rw [← hw1]
    exact (Finset.sum_subset hs'_sub fun i hi hni => hw_zero_off i hi hni)
  have hsum_v : ∑ i ∈ s', w i • p i = z := by
    rw [← hsum]
    exact Finset.sum_subset hs'_sub fun i hi hni => by rw [hw_zero_off i hi hni, zero_smul]
  let t : Finset E := s'.image p
  let wt : E → ℝ := fun y => ∑ i ∈ s'.filter (fun i => p i = y), w i
  have ht_ne : t.Nonempty := by
    have hs'_ne : s'.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hsum_w
      norm_num at hsum_w
    exact hs'_ne.image p
  refine ⟨t, wt, ht_ne, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact hp i (hs'_sub hi)
  · intro y hy
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hy
    have hpos_i₀ : 0 < w i₀ := (Finset.mem_filter.mp hi₀).2
    have hmem_fib : i₀ ∈ s'.filter (fun i => p i = p i₀) :=
      Finset.mem_filter.mpr ⟨hi₀, rfl⟩
    exact Finset.sum_pos' (fun i hi => le_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
      ⟨i₀, hmem_fib, hpos_i₀⟩
  · dsimp only [wt, t]
    rw [Finset.sum_fiberwise_of_maps_to (g := p) (fun i hi => Finset.mem_image_of_mem p hi)]
    exact hsum_w
  · dsimp only [wt, t]
    have heq : ∑ y ∈ s'.image p, (∑ i ∈ s'.filter (fun i => p i = y), w i) • y =
        ∑ y ∈ s'.image p, ∑ i ∈ s'.filter (fun i => p i = y), w i • p i := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [heq, Finset.sum_fiberwise_of_maps_to (g := p) (fun i hi => Finset.mem_image_of_mem p hi)]
    exact hsum_v

end

end Lassak
end Hadwiger3D
end

section
open Set Metric Filter Finset
open scoped ENNReal Topology Pointwise

namespace Hadwiger3D
namespace Lassak

noncomputable section

/-! ### Central symmetry of the radial shadow curve -/

lemma symm_zero_mem_interior {K : Set R3} (hK : IsConvexBody K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) : (0 : R3) ∈ interior K := by
  obtain ⟨p, hp⟩ := hK.interior_nonempty
  have hneg : -p ∈ interior K := by
    have heq : (Homeomorph.neg R3) '' K = K := by
      ext y; simp only [Set.mem_image]
      exact ⟨fun ⟨x, hx, hxy⟩ => by change -x = y at hxy; exact hxy ▸ (hsymm x).mp hx,
        fun hy => ⟨-y, (hsymm y).mp hy, neg_neg y⟩⟩
    have h1 := (Homeomorph.neg R3).image_interior K
    rw [heq] at h1
    rw [← h1]
    exact ⟨p, hp, rfl⟩
  have h0 : (0 : R3) = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (-p) := by
    rw [smul_neg, add_neg_cancel]
  rw [h0]
  exact hK.convex_interior hp hneg (by norm_num) (by norm_num) (by norm_num)

lemma halvedDiff_eq_self_of_symm {K : Set R3} (hK : IsConvexBody K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) : halvedDiff K = K := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hny : -y ∈ K := (hsymm y).mp hy
    have heq : (1 / 2 : ℝ) • (x - y) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-y) := by
      rw [smul_sub, smul_neg, sub_eq_add_neg]
    rw [heq]
    exact hK.convex hx hny (by norm_num) (by norm_num) (by norm_num)
  · intro hz
    exact ⟨z, hz, -z, (hsymm z).mp hz, by rw [sub_neg_eq_add, ← two_smul ℝ z, smul_smul]; norm_num⟩

lemma piW_symm {K : Set R3} (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) (w : R3) (p : Perp w) :
    p ∈ piW w '' K ↔ -p ∈ piW w '' K := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, (hsymm x).mp hx, map_neg (piW w) x⟩
  · rintro ⟨x, hx, hpx⟩
    exact ⟨-x, (hsymm x).mp hx, by rw [map_neg, hpx, neg_neg]⟩

lemma gauge_neg_of_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hsymm : ∀ x, x ∈ C ↔ -x ∈ C) (v : E) :
    gauge C (-v) = gauge C v := by
  have heq : {r : ℝ | 0 < r ∧ -v ∈ r • C} = {r : ℝ | 0 < r ∧ v ∈ r • C} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
    constructor
    · rintro ⟨hr, x, hx, hrx⟩
      exact ⟨hr, -x, (hsymm x).mp hx, by rw [smul_neg, hrx, neg_neg]⟩
    · rintro ⟨hr, x, hx, hrx⟩
      exact ⟨hr, -x, (hsymm x).mp hx, by rw [smul_neg, hrx]⟩
  unfold gauge
  rw [heq]

lemma radialShadowProj_add_pi {K : Set R3} (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    (w : R3) (e1 e2 : Perp w) (θ : ℝ) :
    radialShadowProj K w e1 e2 (θ + Real.pi) = -radialShadowProj K w e1 e2 θ := by
  unfold radialShadowProj uVec
  rw [Real.cos_add_pi, Real.sin_add_pi]
  have hneg : (-Real.cos θ) • e1 + (-Real.sin θ) • e2 = -(Real.cos θ • e1 + Real.sin θ • e2) := by
    rw [neg_smul, neg_smul, neg_add]
  rw [hneg, gauge_neg_of_symm (piW_symm hsymm w), smul_neg]

lemma radialShadowCurve_add_pi {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) (θ : ℝ) :
    radialShadowCurve K w.1 e1 e2 (θ + Real.pi) = -radialShadowCurve K w.1 e1 e2 θ := by
  have hspec := radialShadowCurve_spec hK h0 hw horth
  have hmem1 : radialShadowCurve K w.1 e1 e2 (θ + Real.pi) ∈ K := by
    have hfr := (hspec.2.2.1 (θ + Real.pi)).1.1
    rw [convexBody_frontier_eq hK] at hfr; exact hfr.1
  have hmem2 : radialShadowCurve K w.1 e1 e2 θ ∈ K := by
    have hfr := (hspec.2.2.1 θ).1.1
    rw [convexBody_frontier_eq hK] at hfr; exact hfr.1
  have huniq := shadowBoundary_fiber_unique hK hw (hspec.2.2.2.2 (θ + Real.pi))
  refine huniq.unique ⟨hmem1, (hspec.2.2.1 (θ + Real.pi)).2⟩ ⟨(hsymm _).mp hmem2, ?_⟩
  rw [map_neg, (hspec.2.2.1 θ).2, radialShadowProj_add_pi hsymm]

lemma radialShadowCurve_add_two_pi {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) (θ : ℝ) :
    radialShadowCurve K w.1 e1 e2 (θ + 2 * Real.pi) = radialShadowCurve K w.1 e1 e2 θ := by
  have heq : θ + 2 * Real.pi = (θ + Real.pi) + Real.pi := by ring
  rw [heq, radialShadowCurve_add_pi hK h0 hsymm hw horth,
    radialShadowCurve_add_pi hK h0 hsymm hw horth, neg_neg]

lemma curveVar_shift_pi {K : Set R3} (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    {γ : ℝ → R3} (hγ : ∀ θ, γ (θ + Real.pi) = -γ θ) (a b : ℝ) :
    curveVar K γ (a + Real.pi) (b + Real.pi) = curveVar K γ a b := by
  apply le_antisymm
  · rw [curveVar_le_iff]
    intro n t ht htab
    let t' : Fin (n + 1) → ℝ := fun i => t i - Real.pi
    have ht'_mono : Monotone t' := fun i j hij => sub_le_sub_right (ht hij) _
    have ht'_mem : ∀ i, t' i ∈ Set.Icc a b := fun i =>
      ⟨by linarith [(htab i).1], by linarith [(htab i).2]⟩
    have hsum : ∑ i : Fin n, ENNReal.ofReal (gauge K (γ (t i.succ) - γ (t i.castSucc))) =
        ∑ i : Fin n, ENNReal.ofReal (gauge K (γ (t' i.succ) - γ (t' i.castSucc))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : t i.succ = t' i.succ + Real.pi := by simp [t']
      have h2 : t i.castSucc = t' i.castSucc + Real.pi := by simp [t']
      rw [h1, h2, hγ, hγ]
      have hsub : -γ (t' i.succ) - -γ (t' i.castSucc) = -(γ (t' i.succ) - γ (t' i.castSucc)) := by abel
      rw [hsub, gauge_neg_of_symm hsymm]
    rw [hsum]
    exact curveVar_sum_le K γ ht'_mono ht'_mem
  · rw [curveVar_le_iff]
    intro n t ht htab
    let t' : Fin (n + 1) → ℝ := fun i => t i + Real.pi
    have ht'_mono : Monotone t' := fun i j hij => by dsimp only [t']; linarith [ht hij]
    have ht'_mem : ∀ i, t' i ∈ Set.Icc (a + Real.pi) (b + Real.pi) := fun i =>
      ⟨by dsimp only [t']; linarith [(htab i).1], by dsimp only [t']; linarith [(htab i).2]⟩
    have hsum : ∑ i : Fin n, ENNReal.ofReal (gauge K (γ (t i.succ) - γ (t i.castSucc))) =
        ∑ i : Fin n, ENNReal.ofReal (gauge K (γ (t' i.succ) - γ (t' i.castSucc))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [t', hγ]
      have hsub : -γ (t i.succ) - -γ (t i.castSucc) = -(γ (t i.succ) - γ (t i.castSucc)) := by abel
      rw [hsub, gauge_neg_of_symm hsymm]
    rw [hsum]
    exact curveVar_sum_le K γ ht'_mono ht'_mem

lemma curveVar_period_eq {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    {γ : ℝ → R3} (hγ : ∀ θ, γ (θ + Real.pi) = -γ θ) (t₀ : ℝ) :
    curveVar K γ t₀ (t₀ + Real.pi) + curveVar K γ t₀ (t₀ + Real.pi) =
      curveVar K γ 0 (2 * Real.pi) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hshift_k : ∀ (k : ℤ) (a b : ℝ),
      curveVar K γ (a + (k : ℝ) * Real.pi) (b + (k : ℝ) * Real.pi) = curveVar K γ a b := by
    intro k a b
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : a + ((n : ℤ) + 1 : ℤ) * Real.pi = (a + (n : ℝ) * Real.pi) + Real.pi := by push_cast; ring
      have h2 : b + ((n : ℤ) + 1 : ℤ) * Real.pi = (b + (n : ℝ) * Real.pi) + Real.pi := by push_cast; ring
      rw [h1, h2, curveVar_shift_pi hsymm hγ]; exact ih
    | pred n ih =>
      have h1 : a + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi = a + ((-(n : ℤ) : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      have h2 : b + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi = b + ((-(n : ℤ) : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [← curveVar_shift_pi hsymm hγ, h1, h2]; exact ih
  -- Shift t₀ into `[0, π)` by subtracting `k * π`
  let k : ℤ := ⌊t₀ / Real.pi⌋
  let s : ℝ := t₀ - (k : ℝ) * Real.pi
  have hs0 : 0 ≤ s := by
    dsimp only [s, k]
    have := Int.floor_le (t₀ / Real.pi)
    rw [le_div_iff₀ hpi] at this
    linarith
  have hs1 : s < Real.pi := by
    dsimp only [s, k]
    have := Int.lt_floor_add_one (t₀ / Real.pi)
    rw [div_lt_iff₀ hpi] at this
    linarith
  have hteq : curveVar K γ t₀ (t₀ + Real.pi) = curveVar K γ s (s + Real.pi) := by
    have h1 : t₀ = s + (k : ℝ) * Real.pi := by dsimp only [s]; ring
    have h2 : s + (k : ℝ) * Real.pi + Real.pi = (s + Real.pi) + (k : ℝ) * Real.pi := by ring
    rw [h1, h2, hshift_k k s (s + Real.pi)]
  rw [hteq]
  have h1 : curveVar K γ s (s + Real.pi) = curveVar K γ s Real.pi + curveVar K γ Real.pi (s + Real.pi) :=
    curveVar_add hK h0 γ hs1.le (by linarith)
  have h2 : curveVar K γ Real.pi (s + Real.pi) = curveVar K γ 0 s := by
    have := curveVar_shift_pi hsymm hγ 0 s
    simpa [add_comm] using this
  have h3 : curveVar K γ 0 Real.pi = curveVar K γ 0 s + curveVar K γ s Real.pi :=
    curveVar_add hK h0 γ hs0 hs1.le
  have h4 : curveVar K γ 0 (2 * Real.pi) = curveVar K γ 0 Real.pi + curveVar K γ Real.pi (2 * Real.pi) :=
    curveVar_add hK h0 γ hpi.le (by linarith)
  have h5 : curveVar K γ Real.pi (2 * Real.pi) = curveVar K γ 0 Real.pi := by
    have := curveVar_shift_pi hsymm hγ 0 Real.pi
    have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
    simpa [h2pi] using this
  rw [h4, h5, h3, h1, h2, add_comm (curveVar K γ s Real.pi) (curveVar K γ 0 s)]

/-! ### Lemma 2: Flat-Side Affineness -/

/-- Lemma 2: If a segment `[p₁, p₂]` lies in `∂_{w⊥}(π_w(K))` and `x₁, x₂ ∈ K` lift `p₁, p₂`,
then `(1 - t) • x₁ + t • x₂` is the unique point of `K` lifting `(1 - t) • p₁ + t • p₂`. -/
lemma flat_side_affine {K : Set R3} (hK : IsConvexBody K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {x₁ x₂ x : R3} (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K) (hx : x ∈ K)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hproj_eq : piW w.1 x = (1 - t) • piW w.1 x₁ + t • piW w.1 x₂)
    (hproj_fr : piW w.1 x ∈ frontier (piW w.1 '' K)) :
    x = (1 - t) • x₁ + t • x₂ := by
  have hcombo_K : (1 - t) • x₁ + t • x₂ ∈ K :=
    hK.convex hx₁ hx₂ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have hcombo_proj : piW w.1 ((1 - t) • x₁ + t • x₂) = piW w.1 x := by
    rw [map_add, map_smul, map_smul, hproj_eq]
  have huniq := shadowBoundary_fiber_unique hK hw hproj_fr
  exact huniq.unique ⟨hx, rfl⟩ ⟨hcombo_K, hcombo_proj⟩

/-! ### Lemma 1: Planar Shadow Boundary admits 2-pair illumination -/

/-- Every centrally symmetric convex body `D ⊂ w⊥` (`0 ∈ int D`) is illuminated by 2 opposite pairs
of directions in `w⊥`. -/
lemma two_pair_illuminate_2d {w : S2} {D : Set (Perp w.1)}
    (hD_comp : IsCompact D) (_hD_conv : Convex ℝ D) (_h0D : (0 : Perp w.1) ∈ interior D)
    (hD_symm : ∀ p, p ∈ D ↔ -p ∈ D)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) :
    ∃ v₁ v₂ : Perp w.1, v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
      ∀ p ∈ frontier D,
        (∀ q : Perp w.1, (∀ z ∈ D, inner ℝ q z ≤ 1) → inner ℝ q p = 1 → inner ℝ q v₁ < 0) ∨
        (∀ q : Perp w.1, (∀ z ∈ D, inner ℝ q z ≤ 1) → inner ℝ q p = 1 → inner ℝ q (-v₁) < 0) ∨
        (∀ q : Perp w.1, (∀ z ∈ D, inner ℝ q z ≤ 1) → inner ℝ q p = 1 → inner ℝ q v₂ < 0) ∨
        (∀ q : Perp w.1, (∀ z ∈ D, inner ℝ q z ≤ 1) → inner ℝ q p = 1 → inner ℝ q (-v₂) < 0) := by
  have he1_ne : e1 ≠ 0 := fun h => by have := horth.1; rw [h, norm_zero] at this; norm_num at this
  have he2_ne : e2 ≠ 0 := fun h => by have := horth.2.1; rw [h, norm_zero] at this; norm_num at this
  -- Every vector `z ∈ Perp w` expands in the orthonormal basis `(e1, e2)`
  have hexpand : ∀ z : Perp w.1, z = inner ℝ e1 z • e1 + inner ℝ e2 z • e2 := by
    intro z
    have hdiff_perp : ∀ a : Perp w.1, inner ℝ e1 a = 0 → inner ℝ e2 a = 0 → a = 0 := by
      intro a ha1 ha2
      -- Dimension of `Perp w` is 2, and `{e1, e2}` is an orthonormal basis!
      have hfin : Module.finrank ℝ (Perp w.1) = 2 := by
        have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set R3))
        have hR3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
        have hspan : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) = 1 := by
          have hw_ne : w.1 ≠ 0 := fun h => by
            have := mem_sphere_zero_iff_norm.mp w.2; rw [h, norm_zero] at this; norm_num at this
          exact finrank_span_singleton hw_ne
        change Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) +
          Module.finrank ℝ (Perp w.1) = Module.finrank ℝ R3 at h1
        omega
      have horth21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, horth.2.2]
      have hli : LinearIndependent ℝ ![e1, e2] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have h1 := congrArg (inner ℝ e1) hg
        have h2 := congrArg (inner ℝ e2) hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          horth.1, horth.2.1, horth.2.2, horth21, inner_zero_right] at h1 h2
        intro i
        match i with
        | 0 => linarith
        | 1 => linarith
      have hspan_top : Submodule.span ℝ (Set.range ![e1, e2]) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hli, Fintype.card_fin, hfin]
      have ha_mem : a ∈ Submodule.span ℝ (Set.range ![e1, e2]) := hspan_top ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at ha_mem
      obtain ⟨c, hc⟩ := ha_mem
      have hc1 : c 0 = 0 := by
        have h := congrArg (inner ℝ e1) hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          horth.1, horth.2.2, ha1] at h
        linarith
      have hc2 : c 1 = 0 := by
        have h := congrArg (inner ℝ e2) hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          horth.2.1, horth21, ha2] at h
        linarith
      rw [← hc, Fin.sum_univ_two, hc1, hc2]; simp
    have horth21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, horth.2.2]
    apply sub_eq_zero.mp
    apply hdiff_perp
    · simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, horth.1, horth.2.2]; ring
    · simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, horth.2.1, horth21]; ring
  have horth21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, horth.2.2]
  -- 90-degree rotation in `Perp w`: `rot z` is orthogonal to `z` with same norm
  let rot : Perp w.1 → Perp w.1 := fun z => (-inner ℝ e2 z) • e1 + (inner ℝ e1 z) • e2
  have hrot_orth : ∀ z : Perp w.1, inner ℝ z (rot z) = 0 := fun z => by
    conv_lhs => rw [hexpand z]
    simp only [rot, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, horth.1, horth.2.1, horth.2.2, horth21]
    ring
  have hrot_ne : ∀ z : Perp w.1, z ≠ 0 → rot z ≠ 0 := fun z hz h0 => by
    apply hz
    have h1 := congrArg (inner ℝ e1) h0
    have h2 := congrArg (inner ℝ e2) h0
    simp only [rot, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      horth.1, horth.2.1, horth.2.2, horth21, inner_zero_right] at h1 h2
    rw [hexpand z]
    have ha : inner ℝ e1 z = 0 := by linarith
    have hb : inner ℝ e2 z = 0 := by linarith
    rw [ha, hb]; simp
  have hcollinear_of_orth_rot : ∀ (v q : Perp w.1), v ≠ 0 → inner ℝ q (rot v) = 0 →
      ∃ lam : ℝ, q = lam • v := by
    intro v q hv hq
    have hvnorm : inner ℝ e1 v ^ 2 + inner ℝ e2 v ^ 2 ≠ 0 := by
      intro h0
      apply hv
      have h1 : inner ℝ e1 v = 0 := by nlinarith [sq_nonneg (inner ℝ e1 v), sq_nonneg (inner ℝ e2 v)]
      have h2 : inner ℝ e2 v = 0 := by nlinarith [sq_nonneg (inner ℝ e1 v), sq_nonneg (inner ℝ e2 v)]
      rw [hexpand v, h1, h2]; simp
    have hdet : inner ℝ e1 q * (-inner ℝ e2 v) + inner ℝ e2 q * inner ℝ e1 v = 0 := by
      rw [hexpand q] at hq
      simp only [rot, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, horth.1, horth.2.1, horth.2.2, horth21] at hq
      linarith
    let lam : ℝ := (inner ℝ e1 q * inner ℝ e1 v + inner ℝ e2 q * inner ℝ e2 v) /
      (inner ℝ e1 v ^ 2 + inner ℝ e2 v ^ 2)
    refine ⟨lam, ?_⟩
    rw [hexpand q, hexpand v, smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1; dsimp only [lam]; field_simp [hvnorm]; linear_combination -inner ℝ e2 v * hdet
    · congr 1; dsimp only [lam]; field_simp [hvnorm]; linear_combination inner ℝ e1 v * hdet
  -- Case split: does some `p₁ ∈ frontier D` have two distinct supporting functionals?
  by_cases hcorner : ∃ p₁ ∈ frontier D, ∃ q₁ q₂ : Perp w.1,
      (∀ z ∈ D, inner ℝ q₁ z ≤ 1) ∧ inner ℝ q₁ p₁ = 1 ∧
      (∀ z ∈ D, inner ℝ q₂ z ≤ 1) ∧ inner ℝ q₂ p₁ = 1 ∧ q₁ ≠ q₂
  · obtain ⟨p₁, hp₁_fr, q₁, q₂, hq₁D, hq₁p, hq₂D, hq₂p, hqne⟩ := hcorner
    have hp₁_ne : p₁ ≠ 0 := fun h => by rw [h, inner_zero_right] at hq₁p; norm_num at hq₁p
    let v_mid : Perp w.1 := (1 / 2 : ℝ) • (q₁ + q₂)
    have hvmid_p₁ : inner ℝ v_mid p₁ = 1 := by
      dsimp only [v_mid]; rw [real_inner_smul_left, inner_add_left, hq₁p, hq₂p]; ring
    have hvmid_ne : v_mid ≠ 0 := fun h => by rw [h, inner_zero_left] at hvmid_p₁; norm_num at hvmid_p₁
    have hvmid_D : ∀ z ∈ D, inner ℝ v_mid z ≤ 1 := fun z hz => by
      dsimp only [v_mid]; rw [real_inner_smul_left, inner_add_left]; linarith [hq₁D z hz, hq₂D z hz]
    -- `q₁` and `q₂` are linearly independent, so `q₁ · p = 1 ∧ q₂ · p = 1 → p = p₁`
    have huniq_p₁ : ∀ p : Perp w.1, inner ℝ q₁ p = 1 → inner ℝ q₂ p = 1 → p = p₁ := by
      intro p hp1 hp2
      by_contra hne
      let d : Perp w.1 := p - p₁
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
      have hd1 : inner ℝ q₁ d = 0 := by simp [d, inner_sub_right, hp1, hq₁p]
      have hd2 : inner ℝ q₂ d = 0 := by simp [d, inner_sub_right, hp2, hq₂p]
      -- In 2D, any two vectors orthogonal to `d ≠ 0` are proportional
      have hrot_d_ne : rot d ≠ 0 := hrot_ne d hd_ne
      have hrot_rot : rot (rot d) = -d := by
        have h1 : inner ℝ e1 (rot d) = -inner ℝ e2 d := by
          simp only [rot, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
            horth.1, horth.2.2]; ring
        have h2 : inner ℝ e2 (rot d) = inner ℝ e1 d := by
          simp only [rot, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
            horth.2.1, horth21]; ring
        dsimp only [rot]; rw [h1, h2]
        conv_rhs => rw [hexpand d]
        simp only [neg_smul, neg_add]
      have hq1_orth : inner ℝ q₁ (rot (rot d)) = 0 := by rw [hrot_rot, inner_neg_right, hd1, neg_zero]
      have hq2_orth : inner ℝ q₂ (rot (rot d)) = 0 := by rw [hrot_rot, inner_neg_right, hd2, neg_zero]
      obtain ⟨c₁, hc₁⟩ := hcollinear_of_orth_rot (rot d) q₁ hrot_d_ne hq1_orth
      obtain ⟨c₂, hc₂⟩ := hcollinear_of_orth_rot (rot d) q₂ hrot_d_ne hq2_orth
      have hc₁_ne : c₁ ≠ 0 := fun h => by
        rw [h, zero_smul] at hc₁; rw [hc₁, inner_zero_left] at hq₁p; norm_num at hq₁p
      have hrat : q₂ = (c₂ / c₁) • q₁ := by
        rw [hc₁, hc₂, smul_smul, div_mul_cancel₀ _ hc₁_ne]
      have h1 : c₂ / c₁ = 1 := by
        have := hq₂p; rw [hrat, real_inner_smul_left, hq₁p, mul_one] at this; exact this
      rw [h1, one_smul] at hrat
      exact hqne hrat.symm
    let u₁ : Perp w.1 := -p₁
    let u₂ : Perp w.1 := rot v_mid
    refine ⟨u₁, u₂, neg_ne_zero.mpr hp₁_ne, hrot_ne v_mid hvmid_ne, ?_⟩
    intro p hp_fr
    have hpD : p ∈ D := (hD_comp.isClosed.frontier_eq ▸ hp_fr).1
    have hp₁D : p₁ ∈ D := (hD_comp.isClosed.frontier_eq ▸ hp₁_fr).1
    by_cases hp_pos : p = p₁
    · left; intro q _ hqp; subst hp_pos; simp [u₁, inner_neg_right, hqp]
    · by_cases hp_neg : p = -p₁
      · right; left; intro q _ hqp; subst hp_neg
        have : inner ℝ q p₁ = -1 := by rw [inner_neg_right] at hqp; linarith
        simp [u₁, neg_neg, this]
      · -- Show `inner q u₂ ≠ 0` for every supporting functional `q` at `p`
        have hne0 : ∀ q : Perp w.1, (∀ z ∈ D, inner ℝ q z ≤ 1) → inner ℝ q p = 1 →
            inner ℝ q u₂ ≠ 0 := by
          intro q hqD hqp h0
          obtain ⟨lam, hlam⟩ := hcollinear_of_orth_rot v_mid q hvmid_ne h0
          have hlam_ne : lam ≠ 0 := fun h => by
            rw [h, zero_smul] at hlam; rw [hlam, inner_zero_left] at hqp; norm_num at hqp
          rcases lt_or_gt_of_ne hlam_ne with hneg | hpos
          · -- `lam < 0`: then `(-lam) > 0` and `-p ∈ D` gives `p = -p₁`
            have hnpD : -p ∈ D := (hD_symm p).mp hpD
            have h1 : (-lam) * inner ℝ v_mid (-p) = 1 := by
              rw [hlam, real_inner_smul_left] at hqp
              rw [inner_neg_right]; linarith
            have h2 : (-lam) ≤ 1 := by
              have hle := hqD (-p₁) ((hD_symm p₁).mp hp₁D)
              rw [hlam, real_inner_smul_left, inner_neg_right, hvmid_p₁] at hle
              linarith
            have h3 : inner ℝ v_mid (-p) ≤ 1 := hvmid_D (-p) hnpD
            have hlam_eq : -lam = 1 := by nlinarith
            have hvmid_np : inner ℝ v_mid (-p) = 1 := by nlinarith
            have hq1_np : inner ℝ q₁ (-p) = 1 := by
              dsimp only [v_mid] at hvmid_np; rw [real_inner_smul_left, inner_add_left] at hvmid_np
              linarith [hq₁D (-p) hnpD, hq₂D (-p) hnpD]
            have hq2_np : inner ℝ q₂ (-p) = 1 := by
              dsimp only [v_mid] at hvmid_np; rw [real_inner_smul_left, inner_add_left] at hvmid_np
              linarith [hq₁D (-p) hnpD, hq₂D (-p) hnpD]
            have := huniq_p₁ (-p) hq1_np hq2_np
            exact hp_neg (by rw [← this, neg_neg])
          · have h1 : lam * inner ℝ v_mid p = 1 := by
              rw [hlam, real_inner_smul_left] at hqp; exact hqp
            have h2 : lam ≤ 1 := by
              have hle := hqD p₁ hp₁D
              rw [hlam, real_inner_smul_left, hvmid_p₁, mul_one] at hle; exact hle
            have h3 : inner ℝ v_mid p ≤ 1 := hvmid_D p hpD
            have hvmid_p : inner ℝ v_mid p = 1 := by nlinarith
            have hq1_p : inner ℝ q₁ p = 1 := by
              dsimp only [v_mid] at hvmid_p; rw [real_inner_smul_left, inner_add_left] at hvmid_p
              linarith [hq₁D p hpD, hq₂D p hpD]
            have hq2_p : inner ℝ q₂ p = 1 := by
              dsimp only [v_mid] at hvmid_p; rw [real_inner_smul_left, inner_add_left] at hvmid_p
              linarith [hq₁D p hpD, hq₂D p hpD]
            exact hp_pos (huniq_p₁ p hq1_p hq2_p)
        -- By convexity of supporting functionals at `p`, `inner · u₂` has constant strict sign!
        by_cases hall_neg : ∀ q : Perp w.1, (∀ z ∈ D, inner ℝ q z ≤ 1) → inner ℝ q p = 1 →
            inner ℝ q u₂ < 0
        · right; right; left; exact hall_neg
        · right; right; right
          push Not at hall_neg
          obtain ⟨q₀, hq₀D, hq₀p, hq₀ge⟩ := hall_neg
          have hq₀pos : 0 < inner ℝ q₀ u₂ := lt_of_le_of_ne hq₀ge (Ne.symm (hne0 q₀ hq₀D hq₀p))
          intro q hqD hqp
          rw [inner_neg_right, neg_lt_zero]
          by_contra hle
          push Not at hle
          have hqneg : inner ℝ q u₂ < 0 := lt_of_le_of_ne hle (hne0 q hqD hqp)
          let t : ℝ := inner ℝ q₀ u₂ / (inner ℝ q₀ u₂ - inner ℝ q u₂)
          have hden : 0 < inner ℝ q₀ u₂ - inner ℝ q u₂ := by linarith
          have ht0 : 0 ≤ t := div_nonneg hq₀pos.le hden.le
          have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
          let qm : Perp w.1 := (1 - t) • q₀ + t • q
          have hqmD : ∀ z ∈ D, inner ℝ qm z ≤ 1 := fun z hz => by
            dsimp only [qm]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
            nlinarith [hq₀D z hz, hqD z hz]
          have hqmp : inner ℝ qm p = 1 := by
            dsimp only [qm]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hq₀p, hqp]
            ring
          have hqm0 : inner ℝ qm u₂ = 0 := by
            dsimp only [qm, t]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
            field_simp [hden.ne']; ring
          exact hne0 qm hqmD hqmp hqm0
  · -- Smooth case: every `p ∈ frontier D` has at most one supporting functional!
    push Not at hcorner
    refine ⟨e1, e2, he1_ne, he2_ne, ?_⟩
    intro p hp_fr
    by_cases hex : ∃ q₀ : Perp w.1, (∀ z ∈ D, inner ℝ q₀ z ≤ 1) ∧ inner ℝ q₀ p = 1
    · obtain ⟨q₀, hq₀D, hq₀p⟩ := hex
      have huniq : ∀ q : Perp w.1, (∀ z ∈ D, inner ℝ q z ≤ 1) → inner ℝ q p = 1 → q = q₀ := by
        intro q hqD hqp
        by_contra hne
        exact hne (hcorner p hp_fr q q₀ hqD hqp hq₀D hq₀p)
      have hq₀_ne : q₀ ≠ 0 := fun h => by rw [h, inner_zero_left] at hq₀p; norm_num at hq₀p
      by_cases h1 : inner ℝ q₀ e1 < 0
      · left; intro q hqD hqp; rw [huniq q hqD hqp]; exact h1
      · by_cases h2 : 0 < inner ℝ q₀ e1
        · right; left; intro q hqD hqp; rw [huniq q hqD hqp, inner_neg_right]; linarith
        · have he10 : inner ℝ e1 q₀ = 0 := by rw [real_inner_comm]; linarith
          have he2_ne0 : inner ℝ q₀ e2 ≠ 0 := by
            intro h0
            apply hq₀_ne
            rw [hexpand q₀, he10, real_inner_comm q₀ e2, h0]; simp
          rcases lt_or_gt_of_ne he2_ne0 with h3 | h4
          · right; right; left; intro q hqD hqp; rw [huniq q hqD hqp]; exact h3
          · right; right; right; intro q hqD hqp; rw [huniq q hqD hqp, inner_neg_right]; linarith
    · left; intro q hqD hqp; exact (hex ⟨q, hqD, hqp⟩).elim

/-- Lemma 1: If `0 ∉ interior (convexHull ℝ (shadowBoundary K w))`, then `Σ(K, w)` is illuminated
by two pairs of opposite directions `{±u₁, ±u₂}`. -/
theorem planar_shadow_two_pair_illum {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    (hnot0 : (0 : R3) ∉ interior (convexHull ℝ (shadowBoundary K w.1))) :
    ∃ u₁ u₂ : R3, u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      ∀ x ∈ shadowBoundary K w.1,
        Illuminates K u₁ x ∨ Illuminates K (-u₁) x ∨
        Illuminates K u₂ x ∨ Illuminates K (-u₂) x := by
  let S : Set R3 := shadowBoundary K w.1
  let Kγ : Set R3 := convexHull ℝ S
  have hS_symm : ∀ x, x ∈ S ↔ -x ∈ S := by
    intro x
    have hfr_symm : ∀ z, z ∈ frontier K ↔ -z ∈ frontier K := by
      intro z
      rw [convexBody_frontier_eq hK]
      have hint : z ∈ interior K ↔ -z ∈ interior K := by
        have heq : (Homeomorph.neg R3) '' K = K := by
          ext y; simp only [Set.mem_image]
          exact ⟨fun ⟨a, ha, hya⟩ => by change -a = y at hya; exact hya ▸ (hsymm a).mp ha,
            fun hy => ⟨-y, (hsymm y).mp hy, neg_neg y⟩⟩
        have h1 := (Homeomorph.neg R3).image_interior K
        rw [heq] at h1
        constructor
        · intro hz; rw [← h1]; exact ⟨z, hz, rfl⟩
        · intro hnz; rw [← h1] at hnz; obtain ⟨a, ha, hae⟩ := hnz
          change -a = -z at hae
          have : a = z := by simpa using congrArg Neg.neg hae
          exact this ▸ ha
      exact and_congr (hsymm z) (not_congr hint)
    have hD_symm_fr : ∀ p : Perp w.1, p ∈ frontier (piW w.1 '' K) ↔ -p ∈ frontier (piW w.1 '' K) := by
      intro p
      have hDc : IsCompact (piW w.1 '' K) := hK.isCompact.image (piW w.1).continuous
      rw [hDc.isClosed.frontier_eq]
      have hDs := piW_symm hsymm w.1
      have heq : (Homeomorph.neg (Perp w.1)) '' (piW w.1 '' K) = piW w.1 '' K := by
        ext y; simp only [Set.mem_image]
        exact ⟨fun ⟨a, ha, hya⟩ => by change -a = y at hya; exact hya ▸ (hDs a).mp ha,
          fun hy => ⟨-y, (hDs y).mp hy, neg_neg y⟩⟩
      have h1 := (Homeomorph.neg (Perp w.1)).image_interior (piW w.1 '' K)
      rw [heq] at h1
      have hint : p ∈ interior (piW w.1 '' K) ↔ -p ∈ interior (piW w.1 '' K) := by
        constructor
        · intro hp; rw [← h1]; exact ⟨p, hp, rfl⟩
        · intro hnp; rw [← h1] at hnp; obtain ⟨a, ha, hae⟩ := hnp
          change -a = -p at hae
          have : a = p := by simpa using congrArg Neg.neg hae
          exact this ▸ ha
      exact and_congr (hDs p) (not_congr hint)
    simp only [S, shadowBoundary, mem_inter_iff, Set.mem_preimage, map_neg]
    exact and_congr (hfr_symm x) (hD_symm_fr (piW w.1 x))
  -- Since `0 ∉ interior Kγ` and `Kγ = -Kγ`, `span ℝ S ≠ ⊤`, so `∃ n ≠ 0, ∀ x ∈ S, ⟨n, x⟩ = 0`!
  have hspan_ne : Submodule.span ℝ S ≠ ⊤ := by
    intro htop
    -- Pick a basis of `R3` from `S`; then `0 ∈ interior Kγ`
    have hmem_span : ∀ i : Fin 3, (EuclideanSpace.single i (1 : ℝ) : R3) ∈ Submodule.span ℝ S :=
      fun i => htop ▸ Submodule.mem_top
    -- Write each basis vector as a finite linear combination of elements of `S`,
    -- yielding a bounded ball around `0` inside `Kγ`!
    have hex_comb' : ∀ i : Fin 3, ∃ (r : ℝ), 0 < r ∧
        (r • (EuclideanSpace.single i (1 : ℝ) : R3)) ∈ Kγ ∧
        (-(r • (EuclideanSpace.single i (1 : ℝ) : R3))) ∈ Kγ := by
      intro i
      have hi := hmem_span i
      rw [Submodule.mem_span_set] at hi
      obtain ⟨f, hf_supp, hf_sum⟩ := hi
      let M : ℝ := (∑ x ∈ f.support, |f x|) + 1
      have hM_pos : 0 < M := by
        have : 0 ≤ ∑ x ∈ f.support, |f x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have hKγ_symm : ∀ z, z ∈ Kγ ↔ -z ∈ Kγ := by
        intro z
        have himg := LinearMap.image_convexHull (-LinearMap.id : R3 →ₗ[ℝ] R3) S
        have heq' : (-LinearMap.id : R3 →ₗ[ℝ] R3) '' S = S := by
          ext y; simp only [Set.mem_image, LinearMap.neg_apply, LinearMap.id_coe, id_eq]
          exact ⟨fun ⟨a, ha, hya⟩ => hya ▸ (hS_symm a).mp ha,
            fun hy => ⟨-y, (hS_symm y).mp hy, neg_neg y⟩⟩
        rw [heq'] at himg
        dsimp only [Kγ]
        constructor
        · intro hz; rw [← himg]; exact ⟨z, hz, by simp⟩
        · intro hnz; rw [← himg] at hnz; obtain ⟨a, ha, hae⟩ := hnz
          have : a = z := by simpa using congrArg Neg.neg hae
          exact this ▸ ha
      have h0Kγ : (0 : R3) ∈ Kγ := by
        have hspec := radialShadowCurve_spec hK h0 hw horth
        have hx0 : radialShadowCurve K w.1 e1 e2 0 ∈ Kγ :=
          subset_convexHull ℝ S (hspec.2.2.1 0).1
        have hnx0 : -radialShadowCurve K w.1 e1 e2 0 ∈ Kγ := (hKγ_symm _).mp hx0
        have : (0 : R3) = (1 / 2 : ℝ) • radialShadowCurve K w.1 e1 e2 0 +
            (1 / 2 : ℝ) • (-radialShadowCurve K w.1 e1 e2 0) := by rw [smul_neg, add_neg_cancel]
        rw [this]
        exact (convex_convexHull ℝ S) hx0 hnx0 (by norm_num) (by norm_num) (by norm_num)
      have hmem_pos : M⁻¹ • (EuclideanSpace.single i (1 : ℝ) : R3) ∈ Kγ := by
        rw [← hf_sum, Finsupp.sum, Finset.smul_sum]
        -- Write as convex combination of `±x ∈ Kγ` and `0 ∈ Kγ`
        let s : Finset R3 := f.support
        let w_rem : ℝ := 1 - M⁻¹ * ∑ x ∈ s, |f x|
        have hw_rem : 0 ≤ w_rem := by
          dsimp only [w_rem, M]
          have hnn : 0 ≤ ∑ x ∈ s, |f x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          rw [sub_nonneg, inv_mul_le_iff₀ hM_pos]; linarith
        let g : Option R3 → R3 := fun o => match o with
          | none => 0
          | some x => if 0 ≤ f x then x else -x
        let wt : Option R3 → ℝ := fun o => match o with
          | none => w_rem
          | some x => M⁻¹ * |f x|
        let s_opt : Finset (Option R3) := insert none (s.image some)
        have hsum_wt : ∑ o ∈ s_opt, wt o = 1 := by
          rw [Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
          simp only [wt, w_rem, ← Finset.mul_sum]; ring
        have hsum_vec : ∑ o ∈ s_opt, wt o • g o = ∑ x ∈ s, M⁻¹ • (f x • x) := by
          rw [Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
          simp only [wt, g, smul_zero, zero_add]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [smul_smul]
          split_ifs with hfx
          · rw [abs_of_nonneg hfx]
          · push Not at hfx; rw [abs_of_neg hfx, smul_neg, mul_neg, neg_smul, neg_neg]
        rw [← hsum_vec, ← Finset.centerMass_eq_of_sum_1 s_opt g hsum_wt]
        refine (convex_convexHull ℝ S).centerMass_mem ?_ (by rw [hsum_wt]; exact zero_lt_one) ?_
        · intro o _
          cases o with
          | none => exact hw_rem
          | some x => exact mul_nonneg (inv_nonneg.mpr hM_pos.le) (abs_nonneg _)
        · intro o ho
          cases o with
          | none => exact h0Kγ
          | some x =>
            have hxs : x ∈ S := by
              have hmem : x ∈ s := by simpa [s_opt] using ho
              exact hf_supp (Finsupp.mem_support_iff.mp hmem |> fun _ => by exact hmem)
            dsimp only [g]
            split_ifs
            · exact subset_convexHull ℝ S hxs
            · exact subset_convexHull ℝ S ((hS_symm x).mp hxs)
      exact ⟨M⁻¹, inv_pos.mpr hM_pos, hmem_pos, (hKγ_symm _).mp hmem_pos⟩
    choose r hr_pos hr_pos_mem hr_neg_mem using hex_comb'
    let ρ : ℝ := min (r 0) (min (r 1) (r 2)) / 3
    have hρ_pos : 0 < ρ := by
      dsimp only [ρ]
      have : 0 < min (r 0) (min (r 1) (r 2)) := lt_min (hr_pos 0) (lt_min (hr_pos 1) (hr_pos 2))
      linarith
    have hball_sub : Metric.ball (0 : R3) ρ ⊆ Kγ := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hcoord : ∀ i : Fin 3, |x i| ≤ r i / 3 := fun i => by
        have h1 : |x i| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        have h2 : ρ ≤ r i / 3 := by
          dsimp only [ρ]
          match i with
          | 0 => linarith [min_le_left (r 0) (min (r 1) (r 2))]
          | 1 => linarith [min_le_right (r 0) (min (r 1) (r 2)), min_le_left (r 1) (r 2)]
          | 2 => linarith [min_le_right (r 0) (min (r 1) (r 2)), min_le_right (r 1) (r 2)]
        linarith
      -- Express `x` as `(1/3) • (3 x_0 e_0) + (1/3) • (3 x_1 e_1) + (1/3) • (3 x_2 e_2)`
      have hterm : ∀ i : Fin 3, (3 * x i) • (EuclideanSpace.single i (1 : ℝ) : R3) ∈ Kγ := by
        intro i
        have hle : |3 * x i| ≤ r i := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [hcoord i]
        let t : ℝ := (1 + (3 * x i) / r i) / 2
        have ht0 : 0 ≤ t := by
          dsimp only [t]; rw [div_nonneg_iff]; left
          refine ⟨?_, by norm_num⟩
          have h1 : -(r i) ≤ 3 * x i := (abs_le.mp hle).1
          have : -1 ≤ 3 * x i / r i := (le_div_iff₀ (hr_pos i)).mpr (by linarith)
          linarith
        have ht1 : t ≤ 1 := by
          dsimp only [t]; rw [div_le_one (by norm_num)]
          have h2 : 3 * x i ≤ r i := (abs_le.mp hle).2
          have : 3 * x i / r i ≤ 1 := (div_le_one (hr_pos i)).mpr h2
          linarith
        have hcomb : (3 * x i) • (EuclideanSpace.single i (1 : ℝ) : R3) =
            t • (r i • EuclideanSpace.single i (1 : ℝ)) +
            (1 - t) • (-(r i • EuclideanSpace.single i (1 : ℝ))) := by
          rw [smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul]
          congr 1
          dsimp only [t]
          field_simp [(hr_pos i).ne']; ring
        rw [hcomb]
        exact (convex_convexHull ℝ S) (hr_pos_mem i) (hr_neg_mem i) ht0 (sub_nonneg.mpr ht1)
          (add_sub_cancel _ _)
      have hx_eq : x = (1 / 3 : ℝ) • ((3 * x 0) • EuclideanSpace.single 0 (1 : ℝ)) +
          (2 / 3 : ℝ) • ((1 / 2 : ℝ) • ((3 * x 1) • EuclideanSpace.single 1 (1 : ℝ)) +
          (1 / 2 : ℝ) • ((3 * x 2) • EuclideanSpace.single 2 (1 : ℝ))) := by
        ext i; fin_cases i <;> simp <;> ring
      rw [hx_eq]
      exact (convex_convexHull ℝ S) (hterm 0)
        ((convex_convexHull ℝ S) (hterm 1) (hterm 2) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num)
    exact hnot0 (interior_maximal hball_sub isOpen_ball (Metric.mem_ball_self hρ_pos))
  -- Extract nonzero normal `n ⊥ span ℝ S`
  have horth_ne : (Submodule.span ℝ S)ᗮ ≠ ⊥ := by
    intro hbot
    apply hspan_ne
    have h1 := Submodule.orthogonal_orthogonal (Submodule.span ℝ S)
    rw [hbot, Submodule.bot_orthogonal_eq_top] at h1
    exact h1.symm
  obtain ⟨n, hn_mem, hn_ne'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hn_zero : ∀ x ∈ S, inner ℝ n x = 0 := fun x hx => by
    rw [real_inner_comm]
    exact hn_mem x (Submodule.subset_span hx)
  -- Show `inner ℝ n w.1 ≠ 0`
  have hnw_ne : inner ℝ n w.1 ≠ 0 := by
    intro hnw0
    have hn_perp : n ∈ Perp w.1 := by
      intro z hz; rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      rw [real_inner_smul_left, real_inner_comm, hnw0, mul_zero]
    let n_p : Perp w.1 := ⟨n, hn_perp⟩
    have hD_0 : (0 : Perp w.1) ∈ interior (piW w.1 '' K) := by
      rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
    have hD_comp : IsCompact (piW w.1 '' K) := hK.isCompact.image (piW w.1).continuous
    have hD_conv : Convex ℝ (piW w.1 '' K) := hK.convex.linear_image (piW w.1).toLinearMap
    have hnp_ne : n_p ≠ 0 := fun h => hn_ne' (congrArg Subtype.val h)
    have hfr_mem : (gauge (piW w.1 '' K) n_p)⁻¹ • n_p ∈ frontier (piW w.1 '' K) :=
      SegmentFreeAux.gauge_inv_smul_mem_frontier hD_comp hD_conv hD_0 hnp_ne
    obtain ⟨x, hxK, hpx⟩ := (shadowBoundary_fiber_unique hK hw hfr_mem).exists
    have hxS : x ∈ S := by
      have hpx_fr : piW w.1 x ∈ frontier (piW w.1 '' K) := hpx.symm ▸ hfr_mem
      have hx_not_int : x ∉ interior K := fun hx_int =>
        hpx_fr.2 ((piW_image_interior hK w) ▸ ⟨x, hx_int, rfl⟩)
      exact ⟨(convexBody_frontier_eq hK).symm ▸ ⟨hxK, hx_not_int⟩, hpx_fr⟩
    have h0x : inner ℝ n x = 0 := hn_zero x hxS
    have hproj_eq : inner ℝ n x = inner ℝ n_p (piW w.1 x) := by
      have hdecomp : x = (piW w.1 x : R3) + (inner ℝ w.1 x) • w.1 := by
        have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
        have h := SegmentFreeAux.piW_eq_iff_sub_smul w x (piW w.1 x : R3)
        have hsame : piW w.1 x = piW w.1 (piW w.1 x : R3) := (SegmentFreeAux.piW_of_mem_perp _).symm
        obtain ⟨s, hs⟩ := h.mp hsame
        have hs_eq : s = inner ℝ w.1 x := by
          have h1 := congrArg (inner ℝ w.1) hs
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw1, one_pow, mul_one] at h1
          have h2 : inner ℝ w.1 (piW w.1 x : R3) = 0 :=
            (piW w.1 x).2 w.1 (Submodule.subset_span (mem_singleton w.1))
          linarith
        rw [hs_eq] at hs
        exact eq_add_of_sub_eq' hs
      conv_lhs => rw [hdecomp]
      rw [inner_add_right, real_inner_smul_right, hnw0, mul_zero, add_zero]
      rfl
    rw [hproj_eq, hpx, real_inner_smul_right, real_inner_self_eq_norm_sq] at h0x
    have hgpos : 0 < gauge (piW w.1 '' K) n_p :=
      SegmentFreeAux.gauge_pos_of_ne_zero hD_comp hD_0 hnp_ne
    have hnormpos : 0 < ‖n_p‖ ^ 2 := by positivity
    have hpos : 0 < (gauge (piW w.1 '' K) n_p)⁻¹ * ‖n_p‖ ^ 2 := by positivity
    linarith
  -- Define linear lift `L : Perp w → R3` onto `n⊥`, mapping `frontier D` into `S` and `D` into `K`
  let L : Perp w.1 →ₗ[ℝ] R3 :=
    { toFun := fun q => (q : R3) - (inner ℝ n (q : R3) / inner ℝ n w.1) • w.1
      map_add' := fun q₁ q₂ => by
        simp only [Submodule.coe_add, inner_add_right, add_div, add_smul]; abel
      map_smul' := fun c q => by
        simp only [SetLike.val_smul, real_inner_smul_right, mul_div_assoc, smul_sub, smul_smul,
          RingHom.id_apply] }
  have hL_eq_on_S : ∀ x ∈ S, L (piW w.1 x) = x := by
    intro x hxS
    have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hsame : piW w.1 x = piW w.1 (piW w.1 x : R3) := (SegmentFreeAux.piW_of_mem_perp _).symm
    obtain ⟨s, hs⟩ := (SegmentFreeAux.piW_eq_iff_sub_smul w x (piW w.1 x : R3)).mp hsame
    have hx_form : x = (piW w.1 x : R3) + s • w.1 := eq_add_of_sub_eq' hs
    have h0n : inner ℝ n x = 0 := hn_zero x hxS
    rw [hx_form, inner_add_right, real_inner_smul_right] at h0n
    have hs_eq : s = -(inner ℝ n (piW w.1 x : R3) / inner ℝ n w.1) := by
      field_simp [hnw_ne]; linarith
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    conv_rhs => rw [hx_form, hs_eq]
    rw [neg_smul, sub_eq_add_neg]
  have hL_maps_D_to_K : ∀ p ∈ piW w.1 '' K, L p ∈ K := by
    -- Every `p ∈ D = piW w '' K` lies in `convexHull ℝ (frontier D)` (radial segment to `±p_fr`),
    -- and `L (frontier D) ⊆ S ⊆ K`, so `L p ∈ K` by convexity of `K`!
    intro p hpD
    have hD_comp : IsCompact (piW w.1 '' K) := hK.isCompact.image (piW w.1).continuous
    have hD_conv : Convex ℝ (piW w.1 '' K) := hK.convex.linear_image (piW w.1).toLinearMap
    have h0D : (0 : Perp w.1) ∈ interior (piW w.1 '' K) := by
      rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
    by_cases hp0 : p = 0
    · rw [hp0, map_zero]; exact interior_subset h0
    · have hg_pos : 0 < gauge (piW w.1 '' K) p := SegmentFreeAux.gauge_pos_of_ne_zero hD_comp h0D hp0
      have hg_le1 : gauge (piW w.1 '' K) p ≤ 1 := gauge_le_one_of_mem hpD
      let q : Perp w.1 := (gauge (piW w.1 '' K) p)⁻¹ • p
      have hq_fr : q ∈ frontier (piW w.1 '' K) :=
        SegmentFreeAux.gauge_inv_smul_mem_frontier hD_comp hD_conv h0D hp0
      obtain ⟨x, hxK, hpx⟩ := (shadowBoundary_fiber_unique hK hw hq_fr).exists
      have hxS : x ∈ S := by
        have hpx_fr : piW w.1 x ∈ frontier (piW w.1 '' K) := hpx.symm ▸ hq_fr
        have hx_not_int : x ∉ interior K := fun hx_int =>
          hpx_fr.2 ((piW_image_interior hK w) ▸ ⟨x, hx_int, rfl⟩)
        exact ⟨(convexBody_frontier_eq hK).symm ▸ ⟨hxK, hx_not_int⟩, hpx_fr⟩
      have hLq : L q = x := by rw [← hpx]; exact hL_eq_on_S x hxS
      have hp_eq : p = gauge (piW w.1 '' K) p • q := by
        dsimp only [q]; rw [smul_smul, mul_inv_cancel₀ hg_pos.ne', one_smul]
      rw [hp_eq, map_smul, hLq]
      have hcomb : gauge (piW w.1 '' K) p • x =
          (1 - gauge (piW w.1 '' K) p) • (0 : R3) + gauge (piW w.1 '' K) p • x := by simp
      rw [hcomb]
      exact hK.convex (interior_subset h0) hxK (sub_nonneg.mpr hg_le1) hg_pos.le
        (sub_add_cancel 1 _)
  -- Apply 2D 2-pair illumination to `D = piW w '' K`!
  have hD_comp : IsCompact (piW w.1 '' K) := hK.isCompact.image (piW w.1).continuous
  have hD_conv : Convex ℝ (piW w.1 '' K) := hK.convex.linear_image (piW w.1).toLinearMap
  have h0D : (0 : Perp w.1) ∈ interior (piW w.1 '' K) := by
    rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
  obtain ⟨v₁, v₂, hv₁, hv₂, h2d⟩ :=
    two_pair_illuminate_2d hD_comp hD_conv h0D (piW_symm hsymm w.1) horth
  have hL_inj : ∀ v : Perp w.1, L v = 0 → v = 0 := fun v hv => by
    have h1 := congrArg (piW w.1) hv
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, map_zero,
      SegmentFreeAux.piW_of_mem_perp, SegmentFreeAux.piW_self, smul_zero, sub_zero] at h1
    exact h1
  refine ⟨L v₁, L v₂, fun h => hv₁ (hL_inj v₁ h), fun h => hv₂ (hL_inj v₂ h), ?_⟩
  intro x hxS
  have hx_fr : x ∈ frontier K := hxS.1
  have hpx_fr : piW w.1 x ∈ frontier (piW w.1 '' K) := hxS.2
  -- Adjoint pullback: for `y ∈ R3`, `q_y ∈ Perp w` with `inner q_y v = inner y (L v)`
  let pull : R3 → Perp w.1 := fun y =>
    piW w.1 y - ((inner ℝ y w.1) / (inner ℝ n w.1)) • piW w.1 n
  have hpull_eq : ∀ (y : R3) (v : Perp w.1), inner ℝ (pull y) v = inner ℝ y (L v) := by
    intro y v
    have hpiW_adj : ∀ (a : R3) (b : Perp w.1), inner ℝ (piW w.1 a) b = inner ℝ a (b : R3) := by
      intro a b
      have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      have hsame : piW w.1 a = piW w.1 (piW w.1 a : R3) := (SegmentFreeAux.piW_of_mem_perp _).symm
      obtain ⟨s, hs⟩ := (SegmentFreeAux.piW_eq_iff_sub_smul w a (piW w.1 a : R3)).mp hsame
      have ha : a = (piW w.1 a : R3) + s • w.1 := eq_add_of_sub_eq' hs
      conv_rhs => rw [ha]
      rw [inner_add_left, real_inner_smul_left]
      have hbw : inner ℝ w.1 (b : R3) = 0 :=
        b.2 w.1 (Submodule.subset_span (mem_singleton w.1))
      rw [hbw, mul_zero, add_zero]; rfl
    simp only [pull, L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sub_left, real_inner_smul_left, hpiW_adj y v, hpiW_adj n v,
      inner_sub_right, real_inner_smul_right]
    ring
  have hpull_supp : ∀ y ∈ activeFace K x,
      (∀ z ∈ piW w.1 '' K, inner ℝ (pull y) z ≤ 1) ∧ inner ℝ (pull y) (piW w.1 x) = 1 := by
    intro y hy
    refine ⟨fun z hz => ?_, ?_⟩
    · rw [hpull_eq]; exact hy.1 (L z) (hL_maps_D_to_K z hz)
    · rw [hpull_eq, hL_eq_on_S x hxS]; exact hy.2
  rcases h2d (piW w.1 x) hpx_fr with h1 | h2 | h3 | h4
  · left
    rw [illuminates_iff_activeFace hK h0 hx_fr (fun h => hv₁ (hL_inj v₁ h))]
    intro y hy; rw [← hpull_eq]
    exact h1 (pull y) (hpull_supp y hy).1 (hpull_supp y hy).2
  · right; left
    rw [illuminates_iff_activeFace hK h0 hx_fr (neg_ne_zero.mpr (fun h => hv₁ (hL_inj v₁ h)))]
    intro y hy; rw [← map_neg L v₁, ← hpull_eq]
    exact h2 (pull y) (hpull_supp y hy).1 (hpull_supp y hy).2
  · right; right; left
    rw [illuminates_iff_activeFace hK h0 hx_fr (fun h => hv₂ (hL_inj v₂ h))]
    intro y hy; rw [← hpull_eq]
    exact h3 (pull y) (hpull_supp y hy).1 (hpull_supp y hy).2
  · right; right; right
    rw [illuminates_iff_activeFace hK h0 hx_fr (neg_ne_zero.mpr (fun h => hv₂ (hL_inj v₂ h)))]
    intro y hy; rw [← map_neg L v₂, ← hpull_eq]
    exact h4 (pull y) (hpull_supp y hy).1 (hpull_supp y hy).2

/-! ### Lemma 4: The Reach Function `R` -/

/-- Predicate that the closed arc `γ([a, b])` is illuminated by a single direction in `K`. -/
def ArcIllum (K : Set R3) (γ : ℝ → R3) (a b : ℝ) : Prop :=
  ∃ u : R3, ∀ θ ∈ Set.Icc a b, Illuminates K u (γ θ)

/-- Reach function `R(a) = sup {b ∈ [a, a + π] : ArcIllum K γ a b}`. -/
def reach (K : Set R3) (γ : ℝ → R3) (a : ℝ) : ℝ :=
  sSup {b : ℝ | b ∈ Set.Icc a (a + Real.pi) ∧ ArcIllum K γ a b}

lemma arcIllum_mono {K : Set R3} {γ : ℝ → R3} {a a' b' b : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) (h : ArcIllum K γ a b) : ArcIllum K γ a' b' := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, fun θ hθ => hu θ ⟨ha.trans hθ.1, hθ.2.trans hb⟩⟩

lemma arcIllum_shift_pi {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    {γ : ℝ → R3} (hγ_fr : ∀ θ, γ θ ∈ frontier K) (hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ)
    (a b : ℝ) : ArcIllum K γ (a + Real.pi) (b + Real.pi) ↔ ArcIllum K γ a b := by
  have hill_neg : ∀ u θ, Illuminates K u (γ θ) ↔ Illuminates K (-u) (-γ θ) := by
    intro u θ
    by_cases hu : u = 0
    · subst hu; simp [Illuminates]
    · rw [illuminates_iff_activeFace hK h0 (hγ_fr θ) hu,
          illuminates_iff_activeFace hK h0 (hγ_pi θ ▸ hγ_fr (θ + Real.pi)) (neg_ne_zero.mpr hu)]
      constructor
      · intro h y hy
        have hny : -y ∈ activeFace K (γ θ) := by
          have := (activeFace_neg hsymm (γ θ) (-y)).mpr (by simpa using hy); exact this
        have hlt := h (-y) hny
        simpa [inner_neg_left, inner_neg_right] using hlt
      · intro h y hy
        have hlt := h (-y) ((activeFace_neg hsymm (γ θ) y).mp hy)
        simpa [inner_neg_left, inner_neg_right] using hlt
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨-u, fun θ hθ => ?_⟩
    have h1 := hu (θ + Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [hγ_pi θ] at h1
    simpa [neg_neg] using (hill_neg (-u) θ).mpr (by simpa [neg_neg] using h1)
  · rintro ⟨u, hu⟩
    refine ⟨-u, fun θ hθ => ?_⟩
    have h1 := hu (θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h2 : γ θ = -γ (θ - Real.pi) := by
      have := hγ_pi (θ - Real.pi); simpa using this
    rw [h2]
    exact (hill_neg u (θ - Real.pi)).mp h1

lemma not_arcIllum_half {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    {γ : ℝ → R3} (hγ_fr : ∀ θ, γ θ ∈ frontier K) (hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ)
    (a : ℝ) : ¬ ArcIllum K γ a (a + Real.pi) := by
  rintro ⟨u, hu⟩
  have h1 := hu a ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have h2 := hu (a + Real.pi) ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hu_ne : u ≠ 0 := h1.1
  obtain ⟨y, hy⟩ := activeFace_nonempty hK h0 (hγ_fr a)
  have hlt1 := (illuminates_iff_activeFace hK h0 (hγ_fr a) hu_ne).mp h1 y hy
  have hny : -y ∈ activeFace K (γ (a + Real.pi)) := by
    rw [hγ_pi a]; exact (activeFace_neg hsymm (γ a) y).mp hy
  have hlt2 := (illuminates_iff_activeFace hK h0 (hγ_fr (a + Real.pi)) hu_ne).mp h2 (-y) hny
  rw [inner_neg_left] at hlt2
  linarith

lemma arcIllum_self {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {γ : ℝ → R3} (hγ_fr : ∀ θ, γ θ ∈ frontier K) (a : ℝ) : ArcIllum K γ a a := by
  have hx_ne : γ a ≠ 0 := fun h => (hγ_fr a).2 (h ▸ h0)
  refine ⟨-γ a, fun θ hθ => ?_⟩
  have hθa : θ = a := le_antisymm hθ.2 hθ.1
  subst hθa
  rw [illuminates_iff_activeFace hK h0 (hγ_fr θ) (neg_ne_zero.mpr hx_ne)]
  intro y hy
  rw [inner_neg_right, hy.2]; norm_num

lemma arcIllum_open_extend {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {γ : ℝ → R3} (hγ_cont : Continuous γ) (hγ_fr : ∀ θ, γ θ ∈ frontier K)
    {a b : ℝ} (hab : a ≤ b) (h : ArcIllum K γ a b) :
    ∃ δ > 0, ArcIllum K γ (a - δ) (b + δ) := by
  obtain ⟨u, hu⟩ := h
  have hA_comp : IsCompact (γ '' Set.Icc a b) := isCompact_Icc.image hγ_cont
  have hA_fr : γ '' Set.Icc a b ⊆ frontier K := by rintro _ ⟨θ, _, rfl⟩; exact hγ_fr θ
  have huA : ∀ x ∈ γ '' Set.Icc a b, Illuminates K u x := by
    rintro _ ⟨θ, hθ, rfl⟩; exact hu θ hθ
  obtain ⟨ε, hε, hopen⟩ := illuminates_open_nhds hK h0 hA_comp hA_fr huA
  have hca := Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := a)) ε hε
  have hcb := Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := b)) ε hε
  obtain ⟨δ₁, hδ₁, hda⟩ := hca
  obtain ⟨δ₂, hδ₂, hdb⟩ := hcb
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ, u, fun θ hθ => ?_⟩
  by_cases h1 : θ < a
  · apply hopen (γ θ) (hγ_fr θ) ⟨γ a, mem_image_of_mem γ ⟨le_rfl, hab⟩, ?_⟩
    apply hda
    rw [Real.dist_eq, abs_lt]
    dsimp only [δ] at hθ
    constructor <;> linarith [hθ.1, min_le_left δ₁ δ₂, hδ₁]
  · by_cases h2 : b < θ
    · apply hopen (γ θ) (hγ_fr θ) ⟨γ b, mem_image_of_mem γ ⟨hab, le_rfl⟩, ?_⟩
      apply hdb
      rw [Real.dist_eq, abs_lt]
      dsimp only [δ] at hθ
      constructor <;> linarith [hθ.2, min_le_right δ₁ δ₂, hδ₂]
    · exact hu θ ⟨le_of_not_gt h1, le_of_not_gt h2⟩

lemma reach_spec {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    {γ : ℝ → R3} (hγ_cont : Continuous γ) (hγ_fr : ∀ θ, γ θ ∈ frontier K)
    (hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ) :
    (∀ a, a < reach K γ a ∧ reach K γ a ≤ a + Real.pi) ∧
    (Monotone (reach K γ)) ∧
    (∀ a, reach K γ (a + Real.pi) = reach K γ a + Real.pi) ∧
    (∀ a, ¬ ArcIllum K γ a (reach K γ a)) ∧
    (∀ a b, a ≤ b → b < reach K γ a → ArcIllum K γ a b) ∧
    (∀ a c, c < reach K γ a → ∃ δ > 0, c < reach K γ (a - δ)) := by
  let S : ℝ → Set ℝ := fun a => {b : ℝ | b ∈ Set.Icc a (a + Real.pi) ∧ ArcIllum K γ a b}
  have hSne : ∀ a, (S a).Nonempty := fun a =>
    ⟨a, ⟨le_rfl, by linarith [Real.pi_pos]⟩, arcIllum_self hK h0 hγ_fr a⟩
  have hSbdd : ∀ a, BddAbove (S a) := fun a => ⟨a + Real.pi, fun b hb => hb.1.2⟩
  have hlt_reach : ∀ a, a < reach K γ a := fun a => by
    obtain ⟨δ, hδ, hδ_ill⟩ := arcIllum_open_extend hK h0 hγ_cont hγ_fr le_rfl (arcIllum_self hK h0 hγ_fr a)
    let b : ℝ := a + min δ Real.pi
    have hb_gt : a < b := by dsimp only [b]; linarith [lt_min hδ Real.pi_pos]
    have hb_mem : b ∈ S a := by
      refine ⟨⟨hb_gt.le, by dsimp only [b]; linarith [min_le_right δ Real.pi]⟩, ?_⟩
      exact arcIllum_mono (by linarith) (by dsimp only [b]; linarith [min_le_left δ Real.pi]) hδ_ill
    exact lt_of_lt_of_le hb_gt (le_csSup (hSbdd a) hb_mem)
  have hle_pi : ∀ a, reach K γ a ≤ a + Real.pi := fun a =>
    csSup_le (hSne a) fun b hb => hb.1.2
  have hill_of_lt : ∀ a b, a ≤ b → b < reach K γ a → ArcIllum K γ a b := by
    intro a b hab hlt
    obtain ⟨b', hb'_mem, hb'_gt⟩ := exists_lt_of_lt_csSup (hSne a) hlt
    exact arcIllum_mono le_rfl hb'_gt.le hb'_mem.2
  have hmono : Monotone (reach K γ) := by
    intro a₁ a₂ ha
    apply csSup_le (hSne a₁)
    intro b hb
    by_cases hba₂ : b ≤ a₂
    · exact hba₂.trans (hlt_reach a₂).le
    · push Not at hba₂
      apply le_csSup (hSbdd a₂)
      exact ⟨⟨hba₂.le, by linarith [hb.1.2, ha]⟩, arcIllum_mono ha le_rfl hb.2⟩
  have hadd_pi : ∀ a, reach K γ (a + Real.pi) = reach K γ a + Real.pi := by
    intro a
    have heq : S (a + Real.pi) = (fun b => b + Real.pi) '' S a := by
      ext y; simp only [S, Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hill⟩
        refine ⟨y - Real.pi, ⟨⟨by linarith, by linarith⟩, ?_⟩, by ring⟩
        have heq1 : y = (y - Real.pi) + Real.pi := by ring
        rw [heq1] at hill
        exact (arcIllum_shift_pi hK h0 hsymm hγ_fr hγ_pi a (y - Real.pi)).mp hill
      · rintro ⟨b, ⟨⟨h1, h2⟩, hill⟩, rfl⟩
        exact ⟨⟨by linarith, by linarith⟩,
          (arcIllum_shift_pi hK h0 hsymm hγ_fr hγ_pi a b).mpr hill⟩
    change sSup (S (a + Real.pi)) = sSup (S a) + Real.pi
    rw [heq]
    apply le_antisymm
    · apply csSup_le ((hSne a).image _)
      rintro _ ⟨b, hb, rfl⟩
      linarith [le_csSup (hSbdd a) hb]
    · rw [← le_sub_iff_add_le]
      apply csSup_le (hSne a)
      intro b hb
      rw [le_sub_iff_add_le]
      exact le_csSup (by rw [← heq]; exact hSbdd (a + Real.pi)) (mem_image_of_mem _ hb)
  have hnot_reach : ∀ a, ¬ ArcIllum K γ a (reach K γ a) := by
    intro a hill
    have hlt_pi : reach K γ a < a + Real.pi := by
      apply lt_of_le_of_ne (hle_pi a)
      intro heq
      rw [heq] at hill
      exact not_arcIllum_half hK h0 hsymm hγ_fr hγ_pi a hill
    obtain ⟨δ, hδ, hδ_ill⟩ := arcIllum_open_extend hK h0 hγ_cont hγ_fr (hlt_reach a).le hill
    let b : ℝ := min (reach K γ a + δ) (a + Real.pi)
    have hb_gt : reach K γ a < b := lt_min (by linarith) hlt_pi
    have hb_mem : b ∈ S a :=
      ⟨⟨(hlt_reach a).le.trans hb_gt.le, min_le_right _ _⟩,
       arcIllum_mono (by linarith) (min_le_left _ _) hδ_ill⟩
    have hle : b ≤ reach K γ a := le_csSup (hSbdd a) hb_mem
    linarith
  have hleft_cont : ∀ a c, c < reach K γ a → ∃ δ > 0, c < reach K γ (a - δ) := by
    intro a c hc
    let b : ℝ := max a ((c + reach K γ a) / 2)
    have hba : a ≤ b := le_max_left _ _
    have hbc : c < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hbr : b < reach K γ a := max_lt (hlt_reach a) (by linarith)
    have hill : ArcIllum K γ a b := hill_of_lt a b hba hbr
    obtain ⟨δ, hδ, hδ_ill⟩ := arcIllum_open_extend hK h0 hγ_cont hγ_fr hba hill
    let δ' : ℝ := min δ ((a + Real.pi - b) / 2)
    have hδ' : 0 < δ' := lt_min hδ (by linarith [hle_pi a])
    refine ⟨δ', hδ', ?_⟩
    have hb_mem : b ∈ S (a - δ') := by
      refine ⟨⟨by linarith, by dsimp only [δ']; linarith [min_le_right δ ((a + Real.pi - b) / 2)]⟩, ?_⟩
      exact arcIllum_mono (by dsimp only [δ']; linarith [min_le_left δ ((a + Real.pi - b) / 2)])
        (by linarith) hδ_ill
    exact lt_of_lt_of_le hbc (le_csSup (hSbdd (a - δ')) hb_mem)
  exact ⟨fun a => ⟨hlt_reach a, hle_pi a⟩, hmono, hadd_pi, hnot_reach, hill_of_lt, hleft_cont⟩

/-- Lemma 4(3): If `R(R(t₀)) > t₀ + π`, then `Σ(K, w)` is illuminated by 2 opposite pairs. -/
theorem two_pair_illum_of_reach_two_gt {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {t₀ : ℝ} (hgt : t₀ + Real.pi < reach K (radialShadowCurve K w.1 e1 e2)
      (reach K (radialShadowCurve K w.1 e1 e2) t₀)) :
    ∃ u₁ u₂ : R3, u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      ∀ x ∈ shadowBoundary K w.1,
        Illuminates K u₁ x ∨ Illuminates K (-u₁) x ∨
        Illuminates K u₂ x ∨ Illuminates K (-u₂) x := by
  let γ := radialShadowCurve K w.1 e1 e2
  have hspec := radialShadowCurve_spec hK h0 hw horth
  have hγ_fr : ∀ θ, γ θ ∈ frontier K := fun θ => (hspec.2.2.1 θ).1.1
  have hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ := radialShadowCurve_add_pi hK h0 hsymm hw horth
  obtain ⟨hbnd, hmono, _, _, hill_of_lt, hleft⟩ := reach_spec hK h0 hsymm hspec.1 hγ_fr hγ_pi
  let b₀ : ℝ := reach K γ t₀
  have hb₀_gt : t₀ < b₀ := (hbnd t₀).1
  obtain ⟨δ, hδ, hδ_gt⟩ := hleft b₀ (t₀ + Real.pi) hgt
  let s₁ : ℝ := max ((t₀ + b₀) / 2) (b₀ - δ)
  have hs₁_gt : t₀ < s₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs₁_lt : s₁ < b₀ := max_lt (by linarith) (by linarith)
  have hs₁_Rgt : t₀ + Real.pi < reach K γ s₁ :=
    lt_of_lt_of_le hδ_gt (hmono (le_max_right _ _))
  obtain ⟨u₁, hu₁⟩ := hill_of_lt t₀ s₁ hs₁_gt.le hs₁_lt
  obtain ⟨u₂, hu₂⟩ := hill_of_lt s₁ (t₀ + Real.pi) (hs₁_lt.le.trans (hbnd t₀).2) hs₁_Rgt
  have hu₁_ne : u₁ ≠ 0 := (hu₁ t₀ ⟨le_rfl, hs₁_gt.le⟩).1
  have hu₂_ne : u₂ ≠ 0 := (hu₂ s₁ ⟨le_rfl, hs₁_lt.le.trans (hbnd t₀).2⟩).1
  have hill_neg : ∀ u θ, Illuminates K u (γ θ) → Illuminates K (-u) (γ (θ + Real.pi)) := by
    intro u θ hu
    rw [illuminates_iff_activeFace hK h0 (hγ_fr (θ + Real.pi)) (neg_ne_zero.mpr hu.1)]
    intro y hy
    have hny : -y ∈ activeFace K (γ θ) := by
      have := (activeFace_neg hsymm (γ θ) (-y)).mpr (by simpa [hγ_pi θ] using hy); exact this
    have hlt := (illuminates_iff_activeFace hK h0 (hγ_fr θ) hu.1).mp hu (-y) hny
    simpa [inner_neg_left, inner_neg_right] using hlt
  refine ⟨u₁, u₂, hu₁_ne, hu₂_ne, ?_⟩
  intro x hx
  rw [← hspec.2.1] at hx
  obtain ⟨θ, _, rfl⟩ := hx
  -- Shift `θ` by an integer multiple of `2π` into `[t₀, t₀ + 2π)`
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(θ - t₀) / (2 * Real.pi)⌋
  let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ'_eq : γ θ' = γ θ := by
    have hper : ∀ m : ℤ, ∀ t : ℝ, γ (t + (m : ℝ) * (2 * Real.pi)) = γ t := by
      intro m t
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have : t + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) = (t + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
          push_cast; ring
        rw [this]
        dsimp only [γ]
        rw [radialShadowCurve_add_two_pi hK h0 hsymm hw horth]; exact ih
      | pred n ih =>
        have : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
            t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        dsimp only [γ]
        rw [← radialShadowCurve_add_two_pi hK h0 hsymm hw horth, this]; exact ih
    have : θ = θ' + (k : ℝ) * (2 * Real.pi) := by dsimp only [θ']; ring
    rw [this, hper k θ']
  have hθ'_lo : t₀ ≤ θ' := by
    dsimp only [θ', k]
    have := Int.floor_le ((θ - t₀) / (2 * Real.pi))
    rw [le_div_iff₀ h2pi] at this; linarith
  have hθ'_hi : θ' ≤ t₀ + 2 * Real.pi := by
    dsimp only [θ', k]
    have := Int.lt_floor_add_one ((θ - t₀) / (2 * Real.pi))
    rw [div_lt_iff₀ h2pi] at this; linarith
  change Illuminates K u₁ (γ θ) ∨ Illuminates K (-u₁) (γ θ) ∨
    Illuminates K u₂ (γ θ) ∨ Illuminates K (-u₂) (γ θ)
  rw [← hθ'_eq]
  by_cases h1 : θ' ≤ s₁
  · left; exact hu₁ θ' ⟨hθ'_lo, h1⟩
  · by_cases h2 : θ' ≤ t₀ + Real.pi
    · right; right; left; exact hu₂ θ' ⟨le_of_not_ge h1, h2⟩
    · by_cases h3 : θ' ≤ s₁ + Real.pi
      · right; left
        have heq : θ' = (θ' - Real.pi) + Real.pi := by ring
        rw [heq]; exact hill_neg u₁ (θ' - Real.pi) (hu₁ _ ⟨by linarith, by linarith⟩)
      · right; right; right
        have heq : θ' = (θ' - Real.pi) + Real.pi := by ring
        rw [heq]; exact hill_neg u₂ (θ' - Real.pi) (hu₂ _ ⟨by linarith, by linarith⟩)

/-! ### Lemma 6: Circle-Map Dichotomy -/

/-- Lemma 6: Under `(H1) ∀ t, R(R(t)) ≤ t + π` and `(H2) ∀ t, t + π < R(R(R(t)))`, for any
`t₁ < t₂ < t₃ < t₁ + π`, at least one of the three open intervals `(t₂, t₁ + π)`, `(t₃, t₂ + π)`,
`(t₁, t₃)` contains a compact unilluminable subinterval `[a, b]`. -/
theorem circle_map_dichotomy {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    {γ : ℝ → R3} (hγ_cont : Continuous γ) (hγ_fr : ∀ θ, γ θ ∈ frontier K)
    (hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ)
    (hH1 : ∀ t, reach K γ (reach K γ t) ≤ t + Real.pi)
    (hH2 : ∀ t, t + Real.pi < reach K γ (reach K γ (reach K γ t)))
    {t₁ t₂ t₃ : ℝ} (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h31 : t₃ < t₁ + Real.pi) :
    (∃ a b, t₂ < a ∧ a ≤ b ∧ b < t₁ + Real.pi ∧ ¬ ArcIllum K γ a b) ∨
    (∃ a b, t₃ < a ∧ a ≤ b ∧ b < t₂ + Real.pi ∧ ¬ ArcIllum K γ a b) ∨
    (∃ a b, t₁ < a ∧ a ≤ b ∧ b < t₃ ∧ ¬ ArcIllum K γ a b) := by
  obtain ⟨hbnd, hmono, hadd_pi, _, _, hleft⟩ := reach_spec hK h0 hsymm hγ_cont hγ_fr hγ_pi
  by_contra hnone
  push Not at hnone
  obtain ⟨hI1, hI2, hI3⟩ := hnone
  -- From `hI1, hI2, hI3`: for every `s > u`, `R(s) ≥ v`!
  have hge_of_no_unillum : ∀ u v : ℝ, u < v → v ≤ u + Real.pi →
      (∀ a b, u < a → a ≤ b → b < v → ArcIllum K γ a b) →
      ∀ s, u < s → v ≤ reach K γ s := by
    intro u v huv hvpi hall s hs
    by_cases hsv : s < v
    · apply le_of_forall_pos_le_add
      intro ε hε
      let b : ℝ := max s (v - ε)
      have hbs : s ≤ b := le_max_left _ _
      have hbv : b < v := max_lt hsv (by linarith)
      have hbill : ArcIllum K γ s b := hall s b hs hbs hbv
      have hb_le_R : b ≤ reach K γ s :=
        le_csSup ⟨s + Real.pi, fun x hx => hx.1.2⟩
          ⟨⟨hbs, hbv.le.trans (hvpi.trans (by linarith))⟩, hbill⟩
      linarith [le_max_right s (v - ε)]
    · linarith [(hbnd s).1]
  have hR_t1 : ∀ s, t₁ < s → t₃ ≤ reach K γ s :=
    hge_of_no_unillum t₁ t₃ (h12.trans h23) h31.le hI3
  have hR_t2 : ∀ s, t₂ < s → t₁ + Real.pi ≤ reach K γ s :=
    hge_of_no_unillum t₂ (t₁ + Real.pi) (h23.trans h31) (by linarith) hI1
  have hR_t3 : ∀ s, t₃ < s → t₂ + Real.pi ≤ reach K γ s :=
    hge_of_no_unillum t₃ (t₂ + Real.pi) (by linarith) (by linarith) hI2
  -- At least one of `R(t₁) > t₂`, `R(t₂) > t₃`, `R(t₃) > t₁ + π` must hold by (H2)
  have hgt_one : t₂ < reach K γ t₁ ∨ t₃ < reach K γ t₂ ∨ t₁ + Real.pi < reach K γ t₃ := by
    by_contra hall
    push Not at hall
    obtain ⟨h1, h2, h3⟩ := hall
    have hr3 : reach K γ (reach K γ (reach K γ t₁)) ≤ t₁ + Real.pi :=
      (hmono (hmono h1)).trans ((hmono h2).trans h3)
    linarith [hH2 t₁]
  rcases hgt_one with h1 | h2 | h3
  · obtain ⟨δ, hδ, hδ_gt⟩ := hleft t₁ t₂ h1
    have hR2 := hR_t2 (reach K γ (t₁ - δ)) hδ_gt
    linarith [hH1 (t₁ - δ)]
  · obtain ⟨δ, hδ, hδ_gt⟩ := hleft t₂ t₃ h2
    have hR2 := hR_t3 (reach K γ (t₂ - δ)) hδ_gt
    linarith [hH1 (t₂ - δ)]
  · obtain ⟨δ, hδ, hδ_gt⟩ := hleft t₃ (t₁ + Real.pi) h3
    have hR2 : t₃ + Real.pi ≤ reach K γ (reach K γ (t₃ - δ)) := by
      have hshifted : t₁ < reach K γ (t₃ - δ) - Real.pi := by linarith
      have h := hR_t1 (reach K γ (t₃ - δ) - Real.pi) hshifted
      have heq : reach K γ (reach K γ (t₃ - δ)) =
          reach K γ (reach K γ (t₃ - δ) - Real.pi) + Real.pi := by
        have h' := hadd_pi (reach K γ (t₃ - δ) - Real.pi)
        simpa using h'
      linarith
    linarith [hH1 (t₃ - δ)]

end

end Lassak
end Hadwiger3D
end

section
open Set Metric Filter Finset
open scoped ENNReal Topology Pointwise

namespace Hadwiger3D
namespace Lassak

noncomputable section

/-! ### 2D determinant helper on `Perp w` -/

/-- Oriented 2D determinant in `Perp w` with respect to orthonormal pair `(e1, e2)`. -/
def det2 {w : R3} (e1 e2 : Perp w) (a b : Perp w) : ℝ :=
  inner ℝ e1 a * inner ℝ e2 b - inner ℝ e2 a * inner ℝ e1 b

lemma det2_antisymm {w : R3} (e1 e2 a b : Perp w) : det2 e1 e2 b a = -det2 e1 e2 a b := by
  unfold det2; ring

lemma det2_self {w : R3} (e1 e2 a : Perp w) : det2 e1 e2 a a = 0 := by
  unfold det2; ring

lemma det2_add_left {w : R3} (e1 e2 a₁ a₂ b : Perp w) :
    det2 e1 e2 (a₁ + a₂) b = det2 e1 e2 a₁ b + det2 e1 e2 a₂ b := by
  unfold det2; simp only [inner_add_right]; ring

lemma det2_add_right {w : R3} (e1 e2 a b₁ b₂ : Perp w) :
    det2 e1 e2 a (b₁ + b₂) = det2 e1 e2 a b₁ + det2 e1 e2 a b₂ := by
  unfold det2; simp only [inner_add_right]; ring

lemma det2_smul_left {w : R3} (e1 e2 : Perp w) (c : ℝ) (a b : Perp w) :
    det2 e1 e2 (c • a) b = c * det2 e1 e2 a b := by
  unfold det2; simp only [real_inner_smul_right]; ring

lemma det2_smul_right {w : R3} (e1 e2 : Perp w) (c : ℝ) (a b : Perp w) :
    det2 e1 e2 a (c • b) = c * det2 e1 e2 a b := by
  unfold det2; simp only [real_inner_smul_right]; ring

lemma det2_neg_left {w : R3} (e1 e2 a b : Perp w) : det2 e1 e2 (-a) b = -det2 e1 e2 a b := by
  unfold det2; simp only [inner_neg_right]; ring

lemma det2_neg_right {w : R3} (e1 e2 a b : Perp w) : det2 e1 e2 a (-b) = -det2 e1 e2 a b := by
  unfold det2; simp only [inner_neg_right]; ring

lemma det2_uVec {w : R3} {e1 e2 : Perp w} (horth : IsOrthonormalPair e1 e2) (θ₁ θ₂ : ℝ) :
    det2 e1 e2 (uVec e1 e2 θ₁) (uVec e1 e2 θ₂) = Real.sin (θ₂ - θ₁) := by
  unfold det2 uVec
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    horth.1, horth.2.1, horth.2.2]
  rw [Real.sin_sub]
  ring

lemma det2_radialShadowProj {K : Set R3} (_hK : IsConvexBody K) (_h0 : (0 : R3) ∈ interior K)
    {w : S2} {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) (θ₁ θ₂ : ℝ) :
    det2 e1 e2 (radialShadowProj K w.1 e1 e2 θ₁) (radialShadowProj K w.1 e1 e2 θ₂) =
      (gauge (piW w.1 '' K) (uVec e1 e2 θ₁))⁻¹ * (gauge (piW w.1 '' K) (uVec e1 e2 θ₂))⁻¹ *
        Real.sin (θ₂ - θ₁) := by
  unfold radialShadowProj
  rw [det2_smul_left, det2_smul_right, det2_uVec horth]
  ring

lemma gauge_piW_uVec_pos {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {w : S2} {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) (θ : ℝ) :
    0 < gauge (piW w.1 '' K) (uVec e1 e2 θ) := by
  have hD_comp : IsCompact (piW w.1 '' K) := hK.isCompact.image (piW w.1).continuous
  have h0D : (0 : Perp w.1) ∈ interior (piW w.1 '' K) := by
    rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
  have hu_ne : uVec e1 e2 θ ≠ 0 := fun h => by
    have := SegmentFreeAux.norm_uVec horth θ; rw [h, norm_zero] at this; norm_num at this
  exact SegmentFreeAux.gauge_pos_of_ne_zero hD_comp h0D hu_ne

lemma det2_proj_pos_of_lt {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {w : S2} {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {θ₁ θ₂ : ℝ} (h1 : θ₁ < θ₂) (h2 : θ₂ < θ₁ + Real.pi) :
    0 < det2 e1 e2 (radialShadowProj K w.1 e1 e2 θ₁) (radialShadowProj K w.1 e1 e2 θ₂) := by
  rw [det2_radialShadowProj hK h0 horth]
  have hg1 := inv_pos.mpr (gauge_piW_uVec_pos hK h0 horth θ₁)
  have hg2 := inv_pos.mpr (gauge_piW_uVec_pos hK h0 horth θ₂)
  have hsin : 0 < Real.sin (θ₂ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

/-- Expansion in `Perp w` along two basis vectors `(p₁, p₂)` with `det2 e1 e2 p₁ p₂ ≠ 0`. -/
lemma perp_cramer_decomp {w : S2} {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {p₁ p₂ : Perp w.1} (hΔ : det2 e1 e2 p₁ p₂ ≠ 0) (p : Perp w.1) :
    p = (det2 e1 e2 p p₂ / det2 e1 e2 p₁ p₂) • p₁ +
        (det2 e1 e2 p₁ p / det2 e1 e2 p₁ p₂) • p₂ := by
  -- Check inner products with both `e1` and `e2` (an orthonormal basis of the 2D space `Perp w`)
  have hfin : Module.finrank ℝ (Perp w.1) = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set R3))
    have hR3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    have hspan : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) = 1 := by
      have hw_ne : w.1 ≠ 0 := fun h => by
        have := mem_sphere_zero_iff_norm.mp w.2; rw [h, norm_zero] at this; norm_num at this
      exact finrank_span_singleton hw_ne
    change Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) +
      Module.finrank ℝ (Perp w.1) = Module.finrank ℝ R3 at h1
    omega
  have horth21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, horth.2.2]
  have hli : LinearIndependent ℝ ![e1, e2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 := congrArg (inner ℝ e1) hg
    have h2 := congrArg (inner ℝ e2) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      horth.1, horth.2.1, horth.2.2, horth21, inner_zero_right] at h1 h2
    intro i
    match i with
    | 0 => linarith
    | 1 => linarith
  have hspan_top : Submodule.span ℝ (Set.range ![e1, e2]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hfin]
  have heq_of_inners : ∀ a b : Perp w.1,
      inner ℝ e1 a = inner ℝ e1 b → inner ℝ e2 a = inner ℝ e2 b → a = b := by
    intro a b h1 h2
    apply sub_eq_zero.mp
    have hmem : a - b ∈ Submodule.span ℝ (Set.range ![e1, e2]) := hspan_top ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc1 : c 0 = 0 := by
      have h := congrArg (inner ℝ e1) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        horth.1, horth.2.2] at h
      linarith
    have hc2 : c 1 = 0 := by
      have h := congrArg (inner ℝ e2) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        horth.2.1, horth21] at h
      linarith
    rw [← hc, Fin.sum_univ_two, hc1, hc2]; simp
  apply heq_of_inners
  · simp only [inner_add_right, real_inner_smul_right]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔ]
    unfold det2; ring
  · simp only [inner_add_right, real_inner_smul_right]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔ]
    unfold det2; ring

/-! ### Lemma 5: Three-Point Supporting Plane of `K_γ = conv(Σ(K, w))` -/

/-- Lemma 5: If `0 ∈ interior (convexHull ℝ (shadowBoundary K w))`, there exists
`n₀ ∈ polarBody (convexHull ℝ (shadowBoundary K w))` with `⟨n₀, w⟩ > 0` and three parameters
`t₁ < t₂ < t₃ < t₁ + π` such that `⟨n₀, γ t₁⟩ = 1`, `⟨n₀, γ t₂⟩ = -1`, `⟨n₀, γ t₃⟩ = 1`. -/
theorem three_point_supporting_plane_Kgamma
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    (h0Kγ : (0 : R3) ∈ interior (convexHull ℝ (shadowBoundary K w.1))) :
    ∃ n₀ : R3, n₀ ∈ polarBody (convexHull ℝ (shadowBoundary K w.1)) ∧
      0 < inner ℝ n₀ w.1 ∧
      ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + Real.pi ∧
        inner ℝ n₀ (radialShadowCurve K w.1 e1 e2 t₁) = 1 ∧
        inner ℝ n₀ (radialShadowCurve K w.1 e1 e2 t₂) = -1 ∧
        inner ℝ n₀ (radialShadowCurve K w.1 e1 e2 t₃) = 1 := by
  let S : Set R3 := shadowBoundary K w.1
  let Kγ : Set R3 := convexHull ℝ S
  let γ : ℝ → R3 := radialShadowCurve K w.1 e1 e2
  have hspec := radialShadowCurve_spec hK h0 hw horth
  have hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ := radialShadowCurve_add_pi hK h0 hsymm hw horth
  have hS_comp : IsCompact S := by
    dsimp only [S]; rw [← hspec.2.1]; exact isCompact_Icc.image hspec.1
  have hKγ_comp : IsCompact Kγ := isCompact_convexHull_of_isCompact hS_comp
  have hKγ_body : IsConvexBody Kγ := ⟨hKγ_comp, convex_convexHull ℝ S, ⟨0, h0Kγ⟩⟩
  have hw_ne : w.1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp w.2; rw [h, norm_zero] at this; norm_num at this
  -- Take `z_max • w.1 ∈ frontier Kγ` and supporting functional `n₀ ∈ activeFace Kγ (z_max • w.1)`
  have hg_pos : 0 < gauge Kγ w.1 := by
    obtain ⟨R, hR⟩ := hKγ_comp.isBounded.subset_closedBall (0 : R3)
    have hR1 : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have habs : Absorbent ℝ Kγ := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0Kγ)
    have hlb : ‖w.1‖ / max R 1 ≤ gauge Kγ w.1 :=
      le_gauge_of_subset_closedBall habs hR1.le
        (hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
    have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    rw [hw1] at hlb
    exact lt_of_lt_of_le (div_pos one_pos hR1) hlb
  let ztop : R3 := (gauge Kγ w.1)⁻¹ • w.1
  have hztop_fr : ztop ∈ frontier Kγ := by
    rw [convexBody_frontier_eq hKγ_body, Set.mem_sdiff, mem_iff_gauge_le_one hKγ_body h0Kγ,
        mem_interior_iff_gauge_lt_one hKγ_body h0Kγ]
    have hgz : gauge Kγ ztop = 1 := by
      dsimp only [ztop]
      rw [convexBody_gauge_smul_of_nonneg Kγ (inv_nonneg.mpr hg_pos.le),
        inv_mul_cancel₀ hg_pos.ne']
    exact ⟨hgz.le, not_lt.mpr hgz.ge⟩
  obtain ⟨n₀, hn₀_face⟩ := activeFace_nonempty hKγ_body h0Kγ hztop_fr
  have hn₀_pol : n₀ ∈ polarBody Kγ := hn₀_face.1
  have hn₀_top : inner ℝ n₀ ztop = 1 := hn₀_face.2
  have hn₀_w_pos : 0 < inner ℝ n₀ w.1 := by
    dsimp only [ztop] at hn₀_top
    rw [real_inner_smul_right] at hn₀_top
    have : inner ℝ n₀ w.1 = gauge Kγ w.1 := by
      have h1 := congrArg (fun x => gauge Kγ w.1 * x) hn₀_top
      rw [← mul_assoc, mul_inv_cancel₀ hg_pos.ne', one_mul, mul_one] at h1
      exact h1
    linarith
  -- Express `ztop ∈ Kγ = conv(S)` as positive combination of points in `E_+ = {x ∈ S | ⟨n₀, x⟩ = 1}`
  have hztop_mem : ztop ∈ Kγ := (convexBody_frontier_eq hKγ_body ▸ hztop_fr).1
  obtain ⟨t_fin, wt, ht_ne, ht_S, hwt_pos, hwt_sum, hwt_combo⟩ :=
    exists_finset_pos_combo_of_mem_convexHull hztop_mem
  have ht_eq1 : ∀ x ∈ t_fin, inner ℝ n₀ x = 1 := by
    intro x hx
    have hle_all : ∀ y ∈ t_fin, inner ℝ n₀ y ≤ 1 := fun y hy =>
      hn₀_pol y (subset_convexHull ℝ S (ht_S y hy))
    by_contra hne
    have hlt : inner ℝ n₀ x < 1 := lt_of_le_of_ne (hle_all x hx) hne
    have hsum_lt : ∑ y ∈ t_fin, wt y * inner ℝ n₀ y < ∑ y ∈ t_fin, wt y * 1 := by
      apply Finset.sum_lt_sum
      · intro y hy; exact mul_le_mul_of_nonneg_left (hle_all y hy) (hwt_pos y hy).le
      · exact ⟨x, hx, mul_lt_mul_of_pos_left hlt (hwt_pos x hx)⟩
    have hsum_eq : ∑ y ∈ t_fin, wt y * inner ℝ n₀ y = 1 := by
      have h1 := congrArg (inner ℝ n₀) hwt_combo
      rw [inner_sum] at h1
      simp only [real_inner_smul_right] at h1
      rw [h1, hn₀_top]
    simp only [mul_one, hwt_sum] at hsum_lt
    linarith
  -- Project to `Perp w`: `0 ∈ convexHull ℝ (piW w '' E_+)`
  let Eplus : Set R3 := {x ∈ S | inner ℝ n₀ x = 1}
  have h0_mem_proj : (0 : Perp w.1) ∈ convexHull ℝ (piW w.1 '' Eplus) := by
    have hsum0 : ∑ x ∈ t_fin, wt x • piW w.1 x = 0 := by
      have h1 := congrArg (piW w.1) hwt_combo
      rw [map_sum] at h1
      simp only [map_smul, ztop, SegmentFreeAux.piW_self, smul_zero] at h1
      exact h1
    rw [← hsum0, ← Finset.centerMass_eq_of_sum_1 t_fin (piW w.1) hwt_sum]
    exact (convex_convexHull ℝ _).centerMass_mem (fun x hx => (hwt_pos x hx).le)
      (by rw [hwt_sum]; exact zero_lt_one)
      (fun x hx => subset_convexHull ℝ _ ⟨x, ⟨ht_S x hx, ht_eq1 x hx⟩, rfl⟩)
  -- Apply Carathéodory in `Perp w` (dimension 2) to get an affinely independent `s` with `s.card ≤ 3`
  rw [convexHull_eq_union] at h0_mem_proj
  simp only [Set.mem_iUnion, exists_prop] at h0_mem_proj
  obtain ⟨s, hs_sub, hs_ind, h0_s⟩ := h0_mem_proj
  have hfin2 : Module.finrank ℝ (Perp w.1) = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set R3))
    have hR3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    have hspan : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) = 1 := finrank_span_singleton hw_ne
    change Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) +
      Module.finrank ℝ (Perp w.1) = Module.finrank ℝ R3 at h1
    omega
  have hs_card : s.card ≤ 3 := by
    have hle := hs_ind.card_le_finrank_succ
    rw [Fintype.card_coe] at hle
    exact le_trans hle (Nat.add_le_add_right ((Submodule.finrank_le _).trans hfin2.le) 1)
  obtain ⟨s', α, hs'_ne, hs'_sub_s, hα_pos, hα_sum, hα_combo⟩ :=
    exists_finset_pos_combo_of_mem_convexHull h0_s
  have hs'_sub_fin : s' ⊆ s := fun p hp => hs'_sub_s p hp
  have hs'_card_le3 : s'.card ≤ 3 := (Finset.card_le_card hs'_sub_fin).trans hs_card
  have hD_comp : IsCompact (piW w.1 '' K) := hK.isCompact.image (piW w.1).continuous
  have hD_conv : Convex ℝ (piW w.1 '' K) := hK.convex.linear_image (piW w.1).toLinearMap
  have h0D : (0 : Perp w.1) ∈ interior (piW w.1 '' K) := by
    rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
  -- Every `p ∈ s'` lifts to a unique point in `E_+`, and `p ∈ frontier D` (so `p ≠ 0`, `gauge D p = 1`)
  have hs'_lift : ∀ p ∈ s', ∃ x ∈ Eplus, piW w.1 x = p := fun p hp => hs_sub (hs'_sub_fin hp)
  have hs'_fr : ∀ p ∈ s', p ∈ frontier (piW w.1 '' K) := fun p hp => by
    obtain ⟨x, hxE, hpx⟩ := hs'_lift p hp
    exact hpx ▸ hxE.1.2
  have hs'_ne0 : ∀ p ∈ s', p ≠ 0 := fun p hp h0p => (hs'_fr p hp).2 (h0p ▸ h0D)
  -- Rule out `s'.card = 1` and `s'.card = 2`!
  have hs'_card_eq3 : s'.card = 3 := by
    have hge1 : 1 ≤ s'.card := Finset.Nonempty.card_pos hs'_ne
    by_contra hne3
    have hle2 : s'.card ≤ 2 := by omega
    rcases Nat.lt_or_eq_of_le hle2 with hlt2 | heq2
    · have heq1 : s'.card = 1 := by omega
      obtain ⟨p₁, hp₁⟩ := Finset.card_eq_one.mp heq1
      rw [hp₁, Finset.sum_singleton] at hα_sum hα_combo
      rw [hα_sum, one_smul] at hα_combo
      exact hs'_ne0 p₁ (hp₁ ▸ Finset.mem_singleton_self p₁) hα_combo
    · obtain ⟨p₁, p₂, hpne, hp12⟩ := Finset.card_eq_two.mp heq2
      have hp₁ : p₁ ∈ s' := hp12 ▸ Finset.mem_insert_self p₁ {p₂}
      have hp₂ : p₂ ∈ s' := hp12 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
      rw [hp12, Finset.sum_pair hpne] at hα_combo
      have hα1 : 0 < α p₁ := hα_pos p₁ hp₁
      have hα2 : 0 < α p₂ := hα_pos p₂ hp₂
      have hp2_eq : p₂ = (-(α p₁ / α p₂)) • p₁ := by
        have h1 : α p₂ • p₂ = -(α p₁ • p₁) := eq_neg_of_add_eq_zero_right hα_combo
        have h2 := congrArg (fun z : Perp w.1 => (α p₂)⁻¹ • z) h1
        rw [smul_smul, inv_mul_cancel₀ hα2.ne', one_smul, smul_neg, smul_smul] at h2
        exact h2.trans (by rw [neg_smul, div_eq_inv_mul])
      have hg1 : gauge (piW w.1 '' K) p₁ = 1 :=
        (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hD_comp.isClosed hD_conv h0D p₁).mp (hs'_fr p₁ hp₁)
      have hg2 : gauge (piW w.1 '' K) p₂ = 1 :=
        (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hD_comp.isClosed hD_conv h0D p₂).mp (hs'_fr p₂ hp₂)
      have hratio : α p₁ / α p₂ = 1 := by
        have h := hg2
        rw [hp2_eq, neg_smul, gauge_neg_of_symm (piW_symm hsymm w.1),
            gauge_smul_of_nonneg (div_nonneg hα1.le hα2.le), hg1, smul_eq_mul, mul_one] at h
        exact h
      rw [hratio, neg_one_smul] at hp2_eq
      obtain ⟨x₁, hx₁E, hpx₁⟩ := hs'_lift p₁ hp₁
      obtain ⟨x₂, hx₂E, hpx₂⟩ := hs'_lift p₂ hp₂
      have hx₁K : x₁ ∈ K := (convexBody_frontier_eq hK ▸ hx₁E.1.1).1
      have hx₂K : x₂ ∈ K := (convexBody_frontier_eq hK ▸ hx₂E.1.1).1
      have huniq := shadowBoundary_fiber_unique hK hw (hs'_fr p₂ hp₂)
      have hx2_neg : x₂ = -x₁ := huniq.unique ⟨hx₂K, hpx₂⟩
        ⟨(hsymm x₁).mp hx₁K, by rw [map_neg, hpx₁, hp2_eq]⟩
      have h1 := hx₁E.2
      have h2 := hx₂E.2
      rw [hx2_neg, inner_neg_right, h1] at h2
      norm_num at h2
  -- Extract the 3 distinct elements `p₁, p₂, p₃ ∈ s'`
  obtain ⟨p₁, p₂, p₃, h12ne, h13ne, h23ne, hs'3⟩ := Finset.card_eq_three.mp hs'_card_eq3
  have hp₁ : p₁ ∈ s' := hs'3 ▸ by simp
  have hp₂ : p₂ ∈ s' := hs'3 ▸ by simp
  have hp₃ : p₃ ∈ s' := hs'3 ▸ by simp
  have hcomb3 : α p₁ • p₁ + α p₂ • p₂ + α p₃ • p₃ = 0 := by
    rw [hs'3, Finset.sum_insert (by simp [h12ne, h13ne]), Finset.sum_pair h23ne] at hα_combo
    simpa [add_assoc] using hα_combo
  have hα1 : 0 < α p₁ := hα_pos p₁ hp₁
  have hα2 : 0 < α p₂ := hα_pos p₂ hp₂
  have hα3 : 0 < α p₃ := hα_pos p₃ hp₃
  -- Lift `p₁, p₂, p₃` to `v₁, v₂, v₃ ∈ E_+` and then to angles `θ₁, θ₂, θ₃` via `γ`
  obtain ⟨v₁, hv₁E, hpv₁⟩ := hs'_lift p₁ hp₁
  obtain ⟨v₂, hv₂E, hpv₂⟩ := hs'_lift p₂ hp₂
  obtain ⟨v₃, hv₃E, hpv₃⟩ := hs'_lift p₃ hp₃
  have hget_angle : ∀ v ∈ S, ∃ θ : ℝ, γ θ = v := fun v hv => by
    dsimp only [S] at hv
    rw [← hspec.2.1] at hv; obtain ⟨θ, _, hθ⟩ := hv; exact ⟨θ, hθ⟩
  obtain ⟨θ₁, hθ₁⟩ := hget_angle v₁ hv₁E.1
  obtain ⟨θ₂, hθ₂⟩ := hget_angle v₂ hv₂E.1
  obtain ⟨θ₃, hθ₃⟩ := hget_angle v₃ hv₃E.1
  have hp_eq_proj : ∀ (θ : ℝ) (v : R3) (p : Perp w.1), γ θ = v → piW w.1 v = p →
      radialShadowProj K w.1 e1 e2 θ = p := fun θ v p h1 h2 => by
    rw [← h2, ← h1]; exact (hspec.2.2.1 θ).2.symm
  have hproj1 : radialShadowProj K w.1 e1 e2 θ₁ = p₁ := hp_eq_proj θ₁ v₁ p₁ hθ₁ hpv₁
  have hproj2 : radialShadowProj K w.1 e1 e2 θ₂ = p₂ := hp_eq_proj θ₂ v₂ p₂ hθ₂ hpv₂
  have hproj3 : radialShadowProj K w.1 e1 e2 θ₃ = p₃ := hp_eq_proj θ₃ v₃ p₃ hθ₃ hpv₃
  -- Helper: shift any `θ` by `k * π` into `[θ₁, θ₁ + π)`, giving signed representative `σ ∈ {1, -1}`
  have hshift_half : ∀ θ : ℝ, ∃ (s : ℝ) (σ : ℝ),
      θ₁ ≤ s ∧ s < θ₁ + Real.pi ∧ (σ = 1 ∨ σ = -1) ∧
      γ s = σ • γ θ ∧ radialShadowProj K w.1 e1 e2 s = σ • radialShadowProj K w.1 e1 e2 θ := by
    intro θ
    let k : ℤ := ⌊(θ - θ₁) / Real.pi⌋
    let s : ℝ := θ - (k : ℝ) * Real.pi
    have hs_lo : θ₁ ≤ s := by
      dsimp only [s, k]; have := Int.floor_le ((θ - θ₁) / Real.pi)
      rw [le_div_iff₀ Real.pi_pos] at this; linarith
    have hs_hi : s < θ₁ + Real.pi := by
      dsimp only [s, k]; have := Int.lt_floor_add_one ((θ - θ₁) / Real.pi)
      rw [div_lt_iff₀ Real.pi_pos] at this; linarith
    have hstep : ∀ m : ℤ, ∀ a : ℝ,
        γ (a + (m : ℝ) * Real.pi) = ((-1 : ℝ) ^ m) • γ a := by
      intro m a
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have h1 : a + ((n : ℤ) + 1 : ℤ) * Real.pi = (a + ((n : ℤ) : ℝ) * Real.pi) + Real.pi := by push_cast; ring
        rw [h1, hγ_pi, ih, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        rw [mul_comm, mul_smul, neg_one_smul]
      | pred n ih =>
        have h1 : a + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi = a + ((-(n : ℤ) : ℤ) : ℝ) * Real.pi := by
          push_cast; ring
        have h2 := congrArg Neg.neg (hγ_pi (a + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi))
        rw [h1, ih, neg_neg] at h2
        rw [← h2, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        have hinv : (-1 : ℝ)⁻¹ = -1 := by norm_num
        rw [hinv, mul_comm, mul_smul, neg_one_smul]
    let σ : ℝ := (-1 : ℝ) ^ (-k)
    have hσ_pm : σ = 1 ∨ σ = -1 := by
      rcases Int.even_or_odd (-k) with ⟨m, hm⟩ | ⟨m, hm⟩
      · left; dsimp only [σ]; rw [hm, ← two_mul, zpow_mul]; norm_num
      · right; dsimp only [σ]; rw [hm, zpow_add_one₀ (by norm_num), zpow_mul]; norm_num
    have hγs : γ s = σ • γ θ := by
      have h1 : s = θ + ((-k : ℤ) : ℝ) * Real.pi := by dsimp only [s]; push_cast; ring
      rw [h1]; exact hstep (-k) θ
    have hps : radialShadowProj K w.1 e1 e2 s = σ • radialShadowProj K w.1 e1 e2 θ := by
      rw [← (hspec.2.2.1 s).2]
      change piW w.1 (γ s) = σ • radialShadowProj K w.1 e1 e2 θ
      rw [hγs, map_smul]
      exact congrArg (σ • ·) (hspec.2.2.1 θ).2
    exact ⟨s, σ, hs_lo, hs_hi, hσ_pm, hγs, hps⟩
  obtain ⟨s₂, σ₂, hs₂_lo, hs₂_hi, hσ₂_pm, hγs₂, hps₂⟩ := hshift_half θ₂
  obtain ⟨s₃, σ₃, hs₃_lo, hs₃_hi, hσ₃_pm, hγs₃, hps₃⟩ := hshift_half θ₃
  -- No two of `{p₁, p₂, p₃}` can be proportional (else the 3rd is also on the same line, impossible!)
  have hno_prop : ∀ a b : Perp w.1, a ∈ s' → b ∈ s' → a ≠ b →
      ∀ c : ℝ, a ≠ c • b := by
    intro a b ha hb hab c hcab
    have hga : gauge (piW w.1 '' K) a = 1 :=
      (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hD_comp.isClosed hD_conv h0D a).mp (hs'_fr a ha)
    have hgb : gauge (piW w.1 '' K) b = 1 :=
      (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hD_comp.isClosed hD_conv h0D b).mp (hs'_fr b hb)
    have habs_c : |c| = 1 := by
      rcases le_or_gt 0 c with hc | hc
      · rw [abs_of_nonneg hc]
        have h := hga; rw [hcab, gauge_smul_of_nonneg hc, hgb, smul_eq_mul, mul_one] at h; exact h
      · rw [abs_of_neg hc]
        have h := hga
        have h1 : c • b = (-c) • (-b) := by rw [smul_neg, neg_smul, neg_neg]
        rw [hcab, h1, gauge_smul_of_nonneg (by linarith), gauge_neg_of_symm (piW_symm hsymm w.1),
          hgb, smul_eq_mul, mul_one] at h
        exact h
    rcases eq_or_eq_neg_of_abs_eq habs_c with rfl | rfl
    · rw [one_smul] at hcab; exact hab hcab
    · rw [neg_one_smul] at hcab
      obtain ⟨xa, hxaE, hpxa⟩ := hs'_lift a ha
      obtain ⟨xb, hxbE, hpxb⟩ := hs'_lift b hb
      have huniq := shadowBoundary_fiber_unique hK hw (hs'_fr a ha)
      have hxaK : xa ∈ K := (convexBody_frontier_eq hK ▸ hxaE.1.1).1
      have hxbK : xb ∈ K := (convexBody_frontier_eq hK ▸ hxbE.1.1).1
      have hnegx : xa = -xb := huniq.unique ⟨hxaK, hpxa⟩
        ⟨(hsymm xb).mp hxbK, by rw [map_neg, hpxb, ← hcab]⟩
      have h1 := hxaE.2; have h2 := hxbE.2
      rw [hnegx, inner_neg_right, h2] at h1; norm_num at h1
  -- Therefore `θ₁ < s₂`, `θ₁ < s₃`, and `s₂ ≠ s₃`!
  have hs₂_gt : θ₁ < s₂ := lt_of_le_of_ne hs₂_lo fun heq => by
    rw [← heq, hproj1, hproj2] at hps₂
    exact hno_prop p₁ p₂ hp₁ hp₂ h12ne σ₂ hps₂
  have hs₃_gt : θ₁ < s₃ := lt_of_le_of_ne hs₃_lo fun heq => by
    rw [← heq, hproj1, hproj3] at hps₃
    exact hno_prop p₁ p₃ hp₁ hp₃ h13ne σ₃ hps₃
  have hs₂₃_ne : s₂ ≠ s₃ := fun heq => by
    have h1 := hps₂
    rw [heq, hps₃, hproj2, hproj3] at h1
    have hσ₂_inv : σ₂ * σ₂ = 1 := by rcases hσ₂_pm with rfl | rfl <;> norm_num
    have h2 : p₂ = (σ₂ * σ₃) • p₃ := by
      have := congrArg (fun z : Perp w.1 => σ₂ • z) h1
      rw [smul_smul, smul_smul, hσ₂_inv, one_smul] at this
      exact this.symm
    exact hno_prop p₂ p₃ hp₂ hp₃ h23ne (σ₂ * σ₃) h2
  -- Rewrite `hcomb3` in terms of `q₁ = proj θ₁`, `q₂ = proj s₂`, `q₃ = proj s₃`
  have hσ₂_sq : σ₂ * σ₂ = 1 := by rcases hσ₂_pm with rfl | rfl <;> norm_num
  have hσ₃_sq : σ₃ * σ₃ = 1 := by rcases hσ₃_pm with rfl | rfl <;> norm_num
  have hp2_q2 : p₂ = σ₂ • radialShadowProj K w.1 e1 e2 s₂ := by
    rw [hps₂, hproj2, smul_smul, hσ₂_sq, one_smul]
  have hp3_q3 : p₃ = σ₃ • radialShadowProj K w.1 e1 e2 s₃ := by
    rw [hps₃, hproj3, smul_smul, hσ₃_sq, one_smul]
  -- Order `s₂, s₃` by `lt_or_gt_of_ne hs₂₃_ne` and read off `σ = -1, +1` from `det2`!
  have hfinish : ∀ (sa sb σa σb : ℝ) (αa αb : ℝ),
      θ₁ < sa → sa < sb → sb < θ₁ + Real.pi →
      (σa = 1 ∨ σa = -1) → (σb = 1 ∨ σb = -1) →
      0 < αa → 0 < αb →
      inner ℝ n₀ (γ sa) = σa → inner ℝ n₀ (γ sb) = σb →
      α p₁ • radialShadowProj K w.1 e1 e2 θ₁ +
        (αa * σa) • radialShadowProj K w.1 e1 e2 sa +
        (αb * σb) • radialShadowProj K w.1 e1 e2 sb = 0 →
      ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + Real.pi ∧
        inner ℝ n₀ (γ t₁) = 1 ∧ inner ℝ n₀ (γ t₂) = -1 ∧ inner ℝ n₀ (γ t₃) = 1 := by
    intro sa sb σa σb αa αb h1a hab hb1 hσa hσb hαa hαb hna hnb hlin
    let q1 := radialShadowProj K w.1 e1 e2 θ₁
    let qa := radialShadowProj K w.1 e1 e2 sa
    let qb := radialShadowProj K w.1 e1 e2 sb
    have hd1a : 0 < det2 e1 e2 q1 qa := det2_proj_pos_of_lt hK h0 horth h1a (hab.trans hb1)
    have hd1b : 0 < det2 e1 e2 q1 qb := det2_proj_pos_of_lt hK h0 horth (h1a.trans hab) hb1
    have hdab : 0 < det2 e1 e2 qa qb := det2_proj_pos_of_lt hK h0 horth hab (by linarith)
    have hdet0 : ∀ q : Perp w.1, det2 e1 e2 q 0 = 0 := fun q => by simp [det2]
    -- Apply `det2 qa ·` to `hlin`:
    have heq_a : α p₁ * det2 e1 e2 qa q1 + (αb * σb) * det2 e1 e2 qa qb = 0 := by
      have h := congrArg (det2 e1 e2 qa) hlin
      rw [det2_add_right, det2_add_right, det2_smul_right, det2_smul_right, det2_smul_right,
        det2_self, mul_zero, add_zero, hdet0] at h
      exact h
    rw [det2_antisymm e1 e2 q1 qa] at heq_a
    have hσb_eq : σb = 1 := by
      rcases hσb with rfl | rfl
      · rfl
      · linarith [mul_pos hα1 hd1a, mul_pos hαb hdab]
    -- Apply `det2 q1 ·` to `hlin`:
    have heq_1 : (αa * σa) * det2 e1 e2 q1 qa + (αb * σb) * det2 e1 e2 q1 qb = 0 := by
      have h := congrArg (det2 e1 e2 q1) hlin
      rw [det2_add_right, det2_add_right, det2_smul_right, det2_smul_right, det2_smul_right,
        det2_self, mul_zero, zero_add, hdet0] at h
      exact h
    have hσa_eq : σa = -1 := by
      rcases hσa with rfl | rfl
      · rw [hσb_eq] at heq_1
        linarith [mul_pos hαa hd1a, mul_pos hαb hd1b]
      · rfl
    refine ⟨θ₁, sa, sb, h1a, hab, hb1, ?_, ?_, ?_⟩
    · rw [hθ₁]; exact hv₁E.2
    · rw [hna, hσa_eq]
    · rw [hnb, hσb_eq]
  refine ⟨n₀, hn₀_pol, hn₀_w_pos, ?_⟩
  have hn_s2 : inner ℝ n₀ (γ s₂) = σ₂ := by
    rw [hγs₂, real_inner_smul_right, hθ₂, hv₂E.2, mul_one]
  have hn_s3 : inner ℝ n₀ (γ s₃) = σ₃ := by
    rw [hγs₃, real_inner_smul_right, hθ₃, hv₃E.2, mul_one]
  rcases lt_or_gt_of_ne hs₂₃_ne with h23 | h32
  · apply hfinish s₂ s₃ σ₂ σ₃ (α p₂) (α p₃) hs₂_gt h23 hs₃_hi hσ₂_pm hσ₃_pm hα2 hα3 hn_s2 hn_s3
    rw [hproj1, ← smul_smul, ← hp2_q2, ← smul_smul, ← hp3_q3]; exact hcomb3
  · apply hfinish s₃ s₂ σ₃ σ₂ (α p₃) (α p₂) hs₃_gt h32 hs₂_hi hσ₃_pm hσ₂_pm hα3 hα2 hn_s3 hn_s2
    rw [hproj1, ← smul_smul, ← hp3_q3, ← smul_smul, ← hp2_q2]
    calc α p₁ • p₁ + α p₃ • p₃ + α p₂ • p₂ = α p₁ • p₁ + α p₂ • p₂ + α p₃ • p₃ := by abel
      _ = 0 := hcomb3

/-! ### Lemma 7: Horizontal Rigidity Lemma -/

/-- Lemma 7: If `n₀ ∈ polarBody (conv(Σ(K, w)))` satisfies `⟨n₀, w⟩ > 0`, `⟨n₀, γ s₁⟩ = 1`,
`⟨n₀, γ s₂⟩ = -1` with `s₁ < s₂ < s₁ + π`, and some compact subarc `[a, b] ⊂ (s₂, s₁ + π)` is
unilluminable in `K`, then `n₀ ∈ polarBody K`. -/
theorem horizontal_rigidity_lemma
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {n₀ : R3} (hn₀_pol : n₀ ∈ polarBody (convexHull ℝ (shadowBoundary K w.1)))
    (hn₀_w : 0 < inner ℝ n₀ w.1)
    {s₁ s₂ a b : ℝ} (hs12 : s₁ < s₂) (hs2a : s₂ < a) (hab : a ≤ b) (hb1 : b < s₁ + Real.pi)
    (hc1 : inner ℝ n₀ (radialShadowCurve K w.1 e1 e2 s₁) = 1)
    (hc2 : inner ℝ n₀ (radialShadowCurve K w.1 e1 e2 s₂) = -1)
    (hunillum : ¬ ArcIllum K (radialShadowCurve K w.1 e1 e2) a b) :
    n₀ ∈ polarBody K := by
  let γ : ℝ → R3 := radialShadowCurve K w.1 e1 e2
  let D : Set (Perp w.1) := piW w.1 '' K
  have hspec := radialShadowCurve_spec hK h0 hw horth
  have hγ_fr : ∀ θ, γ θ ∈ frontier K := fun θ => (hspec.2.2.1 θ).1.1
  have hγ_K : ∀ θ, γ θ ∈ K := fun θ => (convexBody_frontier_eq hK ▸ hγ_fr θ).1
  have hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ := radialShadowCurve_add_pi hK h0 hsymm hw horth
  have hD_comp : IsCompact D := hK.isCompact.image (piW w.1).continuous
  have hD_conv : Convex ℝ D := hK.convex.linear_image (piW w.1).toLinearMap
  have h0D : (0 : Perp w.1) ∈ interior D := by
    rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
  let c₁ : R3 := γ s₁
  let c₂ : R3 := γ s₂
  let p₁ : Perp w.1 := radialShadowProj K w.1 e1 e2 s₁
  let p₂ : Perp w.1 := radialShadowProj K w.1 e1 e2 s₂
  have hpc₁ : piW w.1 c₁ = p₁ := (hspec.2.2.1 s₁).2
  have hpc₂ : piW w.1 c₂ = p₂ := (hspec.2.2.1 s₂).2
  have hΔ_pos : 0 < det2 e1 e2 p₁ p₂ :=
    det2_proj_pos_of_lt hK h0 horth hs12 (hs2a.trans (lt_of_le_of_lt hab hb1))
  -- Coordinates `(fx p, fy p)` in `Perp w` mapping `p₁ ↦ (-1, -1)` and `p₂ ↦ (+1, -1)`
  let αf : Perp w.1 → ℝ := fun p => det2 e1 e2 p p₂ / det2 e1 e2 p₁ p₂
  let βf : Perp w.1 → ℝ := fun p => det2 e1 e2 p₁ p / det2 e1 e2 p₁ p₂
  let fx : Perp w.1 → ℝ := fun p => βf p - αf p
  let fy : Perp w.1 → ℝ := fun p => -(αf p + βf p)
  -- Basis `(ex, ey, ez)` of `R3` dual to `(fx ∘ piW, fy ∘ piW, inner n₀)`
  let ez : R3 := (inner ℝ n₀ w.1)⁻¹ • w.1
  let ex : R3 := (1 / 2 : ℝ) • (c₂ - c₁) + ez
  let ey : R3 := (-(1 / 2 : ℝ)) • (c₁ + c₂)
  have hpiW_ez : piW w.1 ez = 0 := by dsimp only [ez]; rw [map_smul, SegmentFreeAux.piW_self, smul_zero]
  have hpiW_ex : piW w.1 ex = (1 / 2 : ℝ) • (p₂ - p₁) := by
    dsimp only [ex]; rw [map_add, map_smul, map_sub, hpc₁, hpc₂, hpiW_ez, add_zero]
  have hpiW_ey : piW w.1 ey = (-(1 / 2 : ℝ)) • (p₁ + p₂) := by
    dsimp only [ey]; rw [map_smul, map_add, hpc₁, hpc₂]
  have hn_ez : inner ℝ n₀ ez = 1 := by
    dsimp only [ez]; rw [real_inner_smul_right, inv_mul_cancel₀ hn₀_w.ne']
  have hn_ex : inner ℝ n₀ ex = 0 := by
    dsimp only [ex]; rw [inner_add_right, real_inner_smul_right, inner_sub_right, hc1, hc2, hn_ez]; ring
  have hn_ey : inner ℝ n₀ ey = 0 := by
    dsimp only [ey]; rw [real_inner_smul_right, inner_add_right, hc1, hc2]; ring
  -- Exact decomposition: EVERY `v ∈ R3` equals `fx(π v) • ex + fy(π v) • ey + ⟨n₀, v⟩ • ez`!
  have hdecomp_R3 : ∀ v : R3,
      v = fx (piW w.1 v) • ex + fy (piW w.1 v) • ey + inner ℝ n₀ v • ez := by
    intro v
    let rhs : R3 := fx (piW w.1 v) • ex + fy (piW w.1 v) • ey + inner ℝ n₀ v • ez
    have hsame_pi : piW w.1 v = piW w.1 rhs := by
      dsimp only [rhs]
      rw [map_add, map_add, map_smul, hpiW_ex, map_smul, hpiW_ey, map_smul, hpiW_ez, smul_zero, add_zero]
      have h1 : fx (piW w.1 v) • ((1 / 2 : ℝ) • (p₂ - p₁)) +
          fy (piW w.1 v) • ((-(1 / 2 : ℝ)) • (p₁ + p₂)) =
          αf (piW w.1 v) • p₁ + βf (piW w.1 v) • p₂ := by
        dsimp only [fx, fy]
        module
      rw [h1]
      exact perp_cramer_decomp horth hΔ_pos.ne' (piW w.1 v)
    obtain ⟨t, ht⟩ := (SegmentFreeAux.piW_eq_iff_sub_smul w v rhs).mp hsame_pi
    have hsame_n : inner ℝ n₀ (v - rhs) = 0 := by
      rw [inner_sub_right]
      dsimp only [rhs]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, hn_ex,
        real_inner_smul_right, hn_ey, real_inner_smul_right, hn_ez]
      ring
    rw [ht, real_inner_smul_right] at hsame_n
    have ht0 : t = 0 := (mul_eq_zero.mp hsame_n).resolve_right hn₀_w.ne'
    rw [ht0, zero_smul] at ht
    exact sub_eq_zero.mp ht
  -- Properties of `(αf, βf, fx, fy)` on `[a, b] ⊂ (s₂, s₁ + π)`
  have hα_neg : ∀ θ ∈ Set.Icc a b, αf (piW w.1 (γ θ)) < 0 := by
    intro θ hθ
    rw [(hspec.2.2.1 θ).2]
    dsimp only [αf]
    rw [det2_antisymm e1 e2 p₂]
    have hpos : 0 < det2 e1 e2 p₂ (radialShadowProj K w.1 e1 e2 θ) :=
      det2_proj_pos_of_lt hK h0 horth (hs2a.trans_le hθ.1) (by linarith [hθ.2, hb1, hs12])
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hΔ_pos
  have hβ_pos : ∀ θ ∈ Set.Icc a b, 0 < βf (piW w.1 (γ θ)) := by
    intro θ hθ
    rw [(hspec.2.2.1 θ).2]
    dsimp only [βf]
    have hpos : 0 < det2 e1 e2 p₁ (radialShadowProj K w.1 e1 e2 θ) :=
      det2_proj_pos_of_lt hK h0 horth (hs12.trans (hs2a.trans_le hθ.1)) (hθ.2.trans_lt hb1)
    exact div_pos hpos hΔ_pos
  have hfx_ge1 : ∀ θ ∈ Set.Icc a b, 1 ≤ fx (piW w.1 (γ θ)) := by
    intro θ hθ
    set p : Perp w.1 := piW w.1 (γ θ)
    have hαn : αf p < 0 := hα_neg θ hθ
    have hβp : 0 < βf p := hβ_pos θ hθ
    have hxpos : 0 < fx p := by dsimp only [fx]; linarith
    have hp_eq : p = (-αf p) • (-p₁) + βf p • p₂ := by
      have h := perp_cramer_decomp horth hΔ_pos.ne' p
      change p = αf p • p₁ + βf p • p₂ at h
      conv_lhs => rw [h]
      rw [smul_neg, neg_smul, neg_neg]
    have hscaled_mem : (fx p)⁻¹ • p ∈ D := by
      have hcombo : (fx p)⁻¹ • p = ((-αf p) / fx p) • (-p₁) + (βf p / fx p) • p₂ := by
        have h := congrArg (fun z : Perp w.1 => (fx p)⁻¹ • z) hp_eq
        rw [smul_add, smul_smul, smul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul] at h
        exact h
      rw [hcombo]
      have hnp₁D : -p₁ ∈ D := (piW_symm hsymm w.1 p₁).mp ⟨c₁, hγ_K s₁, hpc₁⟩
      have hp₂D : p₂ ∈ D := ⟨c₂, hγ_K s₂, hpc₂⟩
      refine hD_conv hnp₁D hp₂D (div_nonneg (by linarith) hxpos.le) (div_nonneg hβp.le hxpos.le) ?_
      have hfx_ne : βf p - αf p ≠ 0 := hxpos.ne'
      dsimp only [fx]
      rw [← add_div, div_eq_one_iff_eq hfx_ne]; ring
    have hg_le1 : gauge D ((fx p)⁻¹ • p) ≤ 1 := gauge_le_one_of_mem hscaled_mem
    have hg_p : gauge D p = 1 :=
      (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hD_comp.isClosed hD_conv h0D p).mp (hspec.2.2.1 θ).1.2
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hxpos.le), hg_p, smul_eq_mul, mul_one] at hg_le1
    exact (inv_le_one₀ hxpos).mp hg_le1
  -- Step 1: Strictly `1 < fx (piW w (γ θ))` on `[a, b]`!
  have hfx_gt1 : ∀ θ ∈ Set.Icc a b, 1 < fx (piW w.1 (γ θ)) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨θ₀, hθ₀, hle1⟩ := hnot
    have heq1 : fx (piW w.1 (γ θ₀)) = 1 := le_antisymm hle1 (hfx_ge1 θ₀ hθ₀)
    -- Show `fx z ≤ 1` for ALL `z ∈ D`!
    have hfx_D_le1 : ∀ z ∈ D, fx z ≤ 1 := by
      -- Since `p₀ = (-α₀) • (-p₁) + β₀ • p₂ ∈ frontier D` with `-α₀, β₀ > 0, -α₀ + β₀ = 1`,
      -- any supporting functional `q` of `D` at `p₀` satisfies `q · (-p₁) = 1` and `q · p₂ = 1`,
      -- so `q · z = fx z` for all `z ∈ Perp w`!
      set p₀ : Perp w.1 := piW w.1 (γ θ₀)
      have hp₀_fr : p₀ ∈ frontier D := (hspec.2.2.1 θ₀).1.2
      obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hD_conv.interior isOpen_interior hp₀_fr.2
      have hf0_lt : f 0 < f p₀ := hf 0 h0D
      rw [map_zero] at hf0_lt
      have hf_le_D : ∀ z ∈ D, f z ≤ f p₀ := by
        intro z hz
        have hcl : closure (interior D) = D := by
          rw [hD_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0D⟩,
            hD_comp.isClosed.closure_eq]
        rw [← hcl] at hz
        exact le_on_closure (fun y hy => (hf y hy).le) f.continuous.continuousOn continuousOn_const hz
      have hα0 : αf p₀ < 0 := hα_neg θ₀ hθ₀
      have hβ0 : 0 < βf p₀ := hβ_pos θ₀ hθ₀
      have hp₀_eq : p₀ = (-αf p₀) • (-p₁) + βf p₀ • p₂ := by
        have h := perp_cramer_decomp horth hΔ_pos.ne' p₀
        change p₀ = αf p₀ • p₁ + βf p₀ • p₂ at h
        conv_lhs => rw [h]
        rw [smul_neg, neg_smul, neg_neg]
      have hnp₁D : -p₁ ∈ D := (piW_symm hsymm w.1 p₁).mp ⟨c₁, hγ_K s₁, hpc₁⟩
      have hp₂D : p₂ ∈ D := ⟨c₂, hγ_K s₂, hpc₂⟩
      have hsum_f : f p₀ = (-αf p₀) * f (-p₁) + βf p₀ * f p₂ := by
        have hsum := congrArg f hp₀_eq
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hsum
        exact hsum
      have h1f : f (-p₁) ≤ f p₀ := hf_le_D (-p₁) hnp₁D
      have h2f : f p₂ ≤ f p₀ := hf_le_D p₂ hp₂D
      have hsum_coef : (-αf p₀) + βf p₀ = 1 := by dsimp only [fx] at heq1; linarith
      have hf_np₁ : f (-p₁) = f p₀ := by
        by_contra hne
        have hlt : f (-p₁) < f p₀ := lt_of_le_of_ne h1f hne
        have hm1 : (-αf p₀) * f (-p₁) < (-αf p₀) * f p₀ := mul_lt_mul_of_pos_left hlt (by linarith)
        have hm2 : βf p₀ * f p₂ ≤ βf p₀ * f p₀ := mul_le_mul_of_nonneg_left h2f hβ0.le
        have hsum_eq : (-αf p₀) * f p₀ + βf p₀ * f p₀ = f p₀ := by
          rw [← add_mul, hsum_coef, one_mul]
        linarith
      have hf_p₂ : f p₂ = f p₀ := by
        by_contra hne
        have hlt : f p₂ < f p₀ := lt_of_le_of_ne h2f hne
        have hm1 : (-αf p₀) * f (-p₁) ≤ (-αf p₀) * f p₀ := mul_le_mul_of_nonneg_left h1f (by linarith)
        have hm2 : βf p₀ * f p₂ < βf p₀ * f p₀ := mul_lt_mul_of_pos_left hlt hβ0
        have hsum_eq : (-αf p₀) * f p₀ + βf p₀ * f p₀ = f p₀ := by
          rw [← add_mul, hsum_coef, one_mul]
        linarith
      intro z hz
      have hz_dec := perp_cramer_decomp horth hΔ_pos.ne' z
      change z = αf z • p₁ + βf z • p₂ at hz_dec
      have hfz : f z = fx z * f p₀ := by
        conv_lhs => rw [hz_dec]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hf_p₁ : f p₁ = -f p₀ := by
          have := hf_np₁; rw [map_neg] at this; linarith
        rw [hf_p₁, hf_p₂]; dsimp only [fx]; ring
      have hle := hf_le_D z hz
      rw [hfz] at hle
      exact le_of_mul_le_mul_right (by linarith) hf0_lt
    -- Hence EVERY `θ ∈ [a, b]` has `fx (piW w (γ θ)) = 1`, so `γ θ` lies on the segment `[-c₁, c₂]`,
    -- illuminated by `u_flat = -(c₂ - c₁)`!
    apply hunillum
    have hu_ne : -(c₂ - c₁) ≠ 0 := by
      intro h0eq
      have h1 : c₁ = c₂ := (sub_eq_zero.mp (neg_eq_zero.mp h0eq)).symm
      have hc1' : inner ℝ n₀ c₁ = 1 := hc1
      have hc2' : inner ℝ n₀ c₂ = -1 := hc2
      rw [h1, hc2'] at hc1'; norm_num at hc1'
    refine ⟨-(c₂ - c₁), fun θ hθ => ?_⟩
    rw [illuminates_iff_activeFace hK h0 (hγ_fr θ) hu_ne]
    intro u hu
    have hfx1 : fx (piW w.1 (γ θ)) = 1 :=
      le_antisymm (hfx_D_le1 _ ⟨γ θ, hγ_K θ, rfl⟩) (hfx_ge1 θ hθ)
    have hαn : αf (piW w.1 (γ θ)) < 0 := hα_neg θ hθ
    have hβp : 0 < βf (piW w.1 (γ θ)) := hβ_pos θ hθ
    have hproj_seg : piW w.1 (γ θ) = (1 - βf (piW w.1 (γ θ))) • piW w.1 (-c₁) +
        βf (piW w.1 (γ θ)) • piW w.1 c₂ := by
      have h := perp_cramer_decomp horth hΔ_pos.ne' (piW w.1 (γ θ))
      change piW w.1 (γ θ) = αf (piW w.1 (γ θ)) • p₁ + βf (piW w.1 (γ θ)) • p₂ at h
      have h1 : 1 - βf (piW w.1 (γ θ)) = -αf (piW w.1 (γ θ)) := by dsimp only [fx] at hfx1; linarith
      rw [h1, map_neg, hpc₁, hpc₂, smul_neg, neg_smul, neg_neg]
      exact h
    have hγ_seg : γ θ = (1 - βf (piW w.1 (γ θ))) • (-c₁) + βf (piW w.1 (γ θ)) • c₂ :=
      flat_side_affine hK hw ((hsymm c₁).mp (hγ_K s₁)) (hγ_K s₂) (hγ_K θ)
        hβp.le (by dsimp only [fx] at hfx1; linarith) hproj_seg (hspec.2.2.1 θ).1.2
    have hact := hu.2
    rw [hγ_seg, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hact
    have hle1' : inner ℝ u (-c₁) ≤ 1 := hu.1 (-c₁) ((hsymm c₁).mp (hγ_K s₁))
    have hle2' : inner ℝ u c₂ ≤ 1 := hu.1 c₂ (hγ_K s₂)
    have h1mβ : 0 < 1 - βf (piW w.1 (γ θ)) := by dsimp only [fx] at hfx1; linarith
    have heq_nc1 : inner ℝ u (-c₁) = 1 := by
      by_contra hne
      have hlt : inner ℝ u (-c₁) < 1 := lt_of_le_of_ne hle1' hne
      have hm1 : (1 - βf (piW w.1 (γ θ))) * inner ℝ u (-c₁) < (1 - βf (piW w.1 (γ θ))) * 1 :=
        mul_lt_mul_of_pos_left hlt h1mβ
      have hm2 : βf (piW w.1 (γ θ)) * inner ℝ u c₂ ≤ βf (piW w.1 (γ θ)) * 1 :=
        mul_le_mul_of_nonneg_left hle2' hβp.le
      linarith
    have heq_c2 : inner ℝ u c₂ = 1 := by
      by_contra hne
      have hlt : inner ℝ u c₂ < 1 := lt_of_le_of_ne hle2' hne
      have hm1 : (1 - βf (piW w.1 (γ θ))) * inner ℝ u (-c₁) ≤ (1 - βf (piW w.1 (γ θ))) * 1 :=
        mul_le_mul_of_nonneg_left hle1' h1mβ.le
      have hm2 : βf (piW w.1 (γ θ)) * inner ℝ u c₂ < βf (piW w.1 (γ θ)) * 1 :=
        mul_lt_mul_of_pos_left hlt hβp
      linarith
    rw [inner_neg_right, inner_sub_right]
    rw [inner_neg_right] at heq_nc1
    linarith
  -- Step 2: Strictly `|fy (piW w (γ θ))| < 1` on `[a, b]`!
  have hfy_lt1 : ∀ θ ∈ Set.Icc a b, |fy (piW w.1 (γ θ))| < 1 := by
    intro θ hθ
    set p : Perp w.1 := piW w.1 (γ θ)
    have hαn : αf p < 0 := hα_neg θ hθ
    have hβp : 0 < βf p := hβ_pos θ hθ
    have hxgt : 1 < fx p := hfx_gt1 θ hθ
    have hp_dec : p = αf p • p₁ + βf p • p₂ := perp_cramer_decomp horth hΔ_pos.ne' p
    have hγ_n0_abs : |inner ℝ n₀ (γ θ)| ≤ 1 := by
      have h1 : inner ℝ n₀ (γ θ) ≤ 1 := hn₀_pol (γ θ) (subset_convexHull ℝ _ (hspec.2.2.1 θ).1)
      have h2 : inner ℝ n₀ (-γ θ) ≤ 1 := by
        rw [← hγ_pi θ]; exact hn₀_pol _ (subset_convexHull ℝ _ (hspec.2.2.1 (θ + Real.pi)).1)
      rw [inner_neg_right] at h2
      exact abs_le.mpr ⟨by linarith, h1⟩
    rw [abs_lt]
    constructor
    · -- Show `-1 < fy p`, i.e., `αf p + βf p < 1`, i.e., `βf p < 1 + (-αf p)`
      by_contra hle
      push Not at hle
      have hge1 : 1 - αf p ≤ βf p := by dsimp only [fy] at hle; linarith
      have hp2_combo : p₂ = (1 / βf p) • p + ((-αf p) / βf p) • p₁ := by
        have h1 : βf p • p₂ = p + (-αf p) • p₁ := by
          rw [neg_smul, ← sub_eq_add_neg]
          exact eq_sub_of_add_eq' hp_dec.symm
        have h2 := congrArg (fun z : Perp w.1 => (βf p)⁻¹ • z) h1
        rw [smul_smul, inv_mul_cancel₀ hβp.ne', one_smul, smul_add, smul_smul,
          ← div_eq_inv_mul, ← one_div] at h2
        exact h2
      rcases lt_or_eq_of_le hge1 with hgt | heq
      · -- Strict: `gauge D p₂ < 1`, contradicting `p₂ ∈ frontier D`!
        let s : ℝ := (1 + (-αf p)) / βf p
        have hs0 : 0 < s := div_pos (by linarith) hβp
        have hs1 : s < 1 := (div_lt_one hβp).mpr (by linarith)
        have hp2_in : p₂ ∈ interior D := by
          have hmid_D : (s⁻¹ • p₂) ∈ D := by
            have heq_m : s⁻¹ • p₂ = (1 / (1 + (-αf p))) • p + ((-αf p) / (1 + (-αf p))) • p₁ := by
              rw [hp2_combo, smul_add, smul_smul, smul_smul]
              dsimp only [s]
              have h1a : (0 : ℝ) < 1 + -αf p := by linarith
              congr 2 <;> field_simp [hβp.ne', h1a.ne']
            rw [heq_m]
            have h1a : (0 : ℝ) < 1 + -αf p := by linarith
            exact hD_conv ⟨γ θ, hγ_K θ, rfl⟩ ⟨c₁, hγ_K s₁, hpc₁⟩
              (div_nonneg zero_le_one h1a.le) (div_nonneg (by linarith) h1a.le)
              (by field_simp [h1a.ne'])
          have hseg : p₂ = (1 - (1 - s)) • (s⁻¹ • p₂) + (1 - s) • (0 : Perp w.1) := by
            rw [smul_zero, add_zero, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
          rw [hseg]
          exact hD_conv.combo_closure_interior_mem_interior (subset_closure hmid_D) h0D
            (by linarith) (sub_pos.mpr hs1) (by ring)
        exact (hspec.2.2.2.2 s₂).2 hp2_in
      · -- Equality: `βf p = 1 - αf p`, Lemma 2 gives `c₂ = (1/β) γ θ + (-α/β) c₁`!
        have h1m : 1 - (-αf p) / βf p = 1 / βf p := by field_simp [hβp.ne']; linarith
        have hc2_eq : c₂ = (1 - (-αf p) / βf p) • γ θ + ((-αf p) / βf p) • c₁ := by
          apply flat_side_affine hK hw (hγ_K θ) (hγ_K s₁) (hγ_K s₂)
            (div_nonneg (by linarith) hβp.le) ((div_le_one hβp).mpr (by linarith))
            (by rw [hpc₂, hpc₁, h1m]; exact hp2_combo)
            (by rw [hpc₂]; exact hspec.2.2.2.2 s₂)
        have hn := congrArg (inner ℝ n₀) hc2_eq
        rw [hc2, inner_add_right, real_inner_smul_right, real_inner_smul_right, hc1, h1m, mul_one] at hn
        have hnz : inner ℝ n₀ (γ θ) = -βf p + αf p := by
          have h2 := congrArg (fun z => βf p * z) hn
          field_simp [hβp.ne'] at h2
          linarith
        have hlb := (abs_le.mp hγ_n0_abs).1
        dsimp only [fx] at hxgt
        linarith
    · -- Show `fy p < 1`, i.e., `-αf p - βf p < 1`, i.e., `-αf p < 1 + βf p`
      by_contra hle
      push Not at hle
      have hge1 : 1 + βf p ≤ -αf p := by dsimp only [fy] at hle; linarith
      have hna : 0 < -αf p := by linarith
      have hnp1_combo : -p₁ = (1 / (-αf p)) • p + (βf p / (-αf p)) • (-p₂) := by
        have h1 : (-αf p) • (-p₁) = p + βf p • (-p₂) := by
          rw [smul_neg, neg_smul, neg_neg, smul_neg, ← sub_eq_add_neg]
          exact eq_sub_of_add_eq hp_dec.symm
        have h2 := congrArg (fun z : Perp w.1 => (-αf p)⁻¹ • z) h1
        rw [smul_smul, inv_mul_cancel₀ hna.ne', one_smul, smul_add, smul_smul,
          ← div_eq_inv_mul, ← one_div] at h2
        exact h2
      have hnp1_fr : -p₁ ∈ frontier D := by
        have := hspec.2.2.2.2 (s₁ + Real.pi)
        rwa [radialShadowProj_add_pi hsymm] at this
      rcases lt_or_eq_of_le hge1 with hgt | heq
      · let s : ℝ := (1 + βf p) / (-αf p)
        have hs0 : 0 < s := div_pos (by linarith) hna
        have hs1 : s < 1 := (div_lt_one hna).mpr hgt
        have hnp1_in : -p₁ ∈ interior D := by
          have hmid_D : s⁻¹ • (-p₁) ∈ D := by
            have heq_m : s⁻¹ • (-p₁) = (1 / (1 + βf p)) • p + (βf p / (1 + βf p)) • (-p₂) := by
              rw [hnp1_combo, smul_add, smul_smul, smul_smul]
              dsimp only [s]
              have h1b : (0 : ℝ) < 1 + βf p := by linarith
              congr 2 <;> field_simp [hαn.ne, hna.ne', h1b.ne']
            rw [heq_m]
            have h1b : (0 : ℝ) < 1 + βf p := by linarith
            exact hD_conv ⟨γ θ, hγ_K θ, rfl⟩ ((piW_symm hsymm w.1 p₂).mp ⟨c₂, hγ_K s₂, hpc₂⟩)
              (div_nonneg zero_le_one h1b.le) (div_nonneg hβp.le h1b.le)
              (by field_simp [h1b.ne'])
          have hseg : -p₁ = (1 - (1 - s)) • (s⁻¹ • (-p₁)) + (1 - s) • (0 : Perp w.1) := by
            rw [smul_zero, add_zero, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
          rw [hseg]
          exact hD_conv.combo_closure_interior_mem_interior (subset_closure hmid_D) h0D
            (by linarith) (sub_pos.mpr hs1) (by ring)
        exact hnp1_fr.2 hnp1_in
      · have h1m : 1 - βf p / (-αf p) = 1 / (-αf p) := by field_simp [hαn.ne, hna.ne']; linarith
        have hnc1_eq : -c₁ = (1 - βf p / (-αf p)) • γ θ + (βf p / (-αf p)) • (-c₂) := by
          apply flat_side_affine hK hw (hγ_K θ) ((hsymm c₂).mp (hγ_K s₂)) ((hsymm c₁).mp (hγ_K s₁))
            (div_nonneg hβp.le hna.le) ((div_le_one hna).mpr (by linarith))
            (by rw [map_neg, map_neg, hpc₁, hpc₂, h1m]; exact hnp1_combo)
            (by rw [map_neg, hpc₁]; exact hnp1_fr)
        have hn := congrArg (inner ℝ n₀) hnc1_eq
        rw [inner_neg_right, hc1, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          inner_neg_right, hc2, neg_neg, h1m, mul_one] at hn
        have hnz : inner ℝ n₀ (γ θ) = αf p - βf p := by
          have h2 := congrArg (fun z => (-αf p) * z) hn
          field_simp [hαn.ne, hna.ne'] at h2
          linarith
        have hlb := (abs_le.mp hγ_n0_abs).1
        dsimp only [fx] at hxgt
        linarith
  -- Step 3: The 6-line core inequality: for EVERY `θ ∈ [a, b]` and `u ∈ activeFace K (γ θ)`,
  -- `inner u ex ≥ 0`, and `inner u ex = 0 → (u = n₀ ∨ u = -n₀)`!
  have hux_nonneg_and_eq : ∀ θ ∈ Set.Icc a b, ∀ u ∈ activeFace K (γ θ),
      0 ≤ inner ℝ u ex ∧ (inner ℝ u ex = 0 → u = n₀ ∨ u = -n₀) := by
    intro θ hθ u hu
    set x : ℝ := fx (piW w.1 (γ θ))
    set y : ℝ := fy (piW w.1 (γ θ))
    set z : ℝ := inner ℝ n₀ (γ θ)
    have hx_gt : 1 < x := hfx_gt1 θ hθ
    have hy_lt : |y| < 1 := hfy_lt1 θ hθ
    have hz_le : |z| ≤ 1 := by
      have h1 : inner ℝ n₀ (γ θ) ≤ 1 := hn₀_pol (γ θ) (subset_convexHull ℝ _ (hspec.2.2.1 θ).1)
      have h2 : inner ℝ n₀ (-γ θ) ≤ 1 := by
        rw [← hγ_pi θ]; exact hn₀_pol _ (subset_convexHull ℝ _ (hspec.2.2.1 (θ + Real.pi)).1)
      rw [inner_neg_right] at h2
      exact abs_le.mpr ⟨by linarith, h1⟩
    set ux : ℝ := inner ℝ u ex
    set uy : ℝ := inner ℝ u ey
    set uz : ℝ := inner ℝ u ez
    set W : ℝ := ux - uz
    -- Bound `|uy| + |W| ≤ 1` from `|⟨u, c₁⟩| ≤ 1` and `|⟨u, c₂⟩| ≤ 1`!
    have huc1 : |inner ℝ u c₁| ≤ 1 := polarBody_abs_le hsymm hu.1 (hγ_K s₁)
    have huc2 : |inner ℝ u c₂| ≤ 1 := polarBody_abs_le hsymm hu.1 (hγ_K s₂)
    have hW_uy_1 : uy + W = -inner ℝ u c₁ := by
      simp only [uy, W, ux, uz, ex, ey, inner_add_right, inner_sub_right, real_inner_smul_right]; ring
    have hW_uy_2 : W - uy = inner ℝ u c₂ := by
      simp only [uy, W, ux, uz, ex, ey, inner_add_right, inner_sub_right, real_inner_smul_right]; ring
    have hL1 : |uy| + |W| ≤ 1 := by
      have h1 : |uy + W| ≤ 1 := by rw [hW_uy_1, abs_neg]; exact huc1
      have h2 : |W - uy| ≤ 1 := by rw [hW_uy_2]; exact huc2
      rw [abs_le] at h1 h2
      rcases le_or_gt 0 uy with huy | huy <;> rcases le_or_gt 0 W with hW | hW
      · rw [abs_of_nonneg huy, abs_of_nonneg hW]; linarith
      · rw [abs_of_nonneg huy, abs_of_neg hW]; linarith
      · rw [abs_of_neg huy, abs_of_nonneg hW]; linarith
      · rw [abs_of_neg huy, abs_of_neg hW]; linarith
    -- Fundamental active identity `1 = (x + z) * ux + y * uy - z * W`!
    have hact : (x + z) * ux + y * uy - z * W = 1 := by
      have h := hu.2
      conv_lhs at h => rw [hdecomp_R3 (γ θ)]
      rw [inner_add_right, inner_add_right] at h
      have h1 : inner ℝ u (x • ex) = x * ux := real_inner_smul_right _ _ _
      have h2 : inner ℝ u (y • ey) = y * uy := real_inner_smul_right _ _ _
      have h3 : inner ℝ u (z • ez) = z * uz := real_inner_smul_right _ _ _
      rw [h1, h2, h3] at h
      dsimp only [W]
      linarith
    have hxz_pos : 0 < x + z := by linarith [(abs_le.mp hz_le).1]
    have hyuy : y * uy ≤ |y| * |uy| := by
      calc y * uy ≤ |y * uy| := le_abs_self _
        _ = |y| * |uy| := abs_mul y uy
    have hnegzW : -z * W ≤ |z| * |W| := by
      calc -z * W ≤ |(-z) * W| := le_abs_self _
        _ = |z| * |W| := by rw [abs_mul, abs_neg]
    have hux_ge0 : 0 ≤ ux := by
      have h1 : 1 - (x + z) * ux ≤ |uy| + |W| := by
        have h2 : |y| * |uy| ≤ |uy| := mul_le_of_le_one_left (abs_nonneg _) hy_lt.le
        have h3 : |z| * |W| ≤ |W| := mul_le_of_le_one_left (abs_nonneg _) hz_le
        linarith
      by_contra hneg
      push Not at hneg
      have hmul : (x + z) * ux < 0 := mul_neg_of_pos_of_neg hxz_pos hneg
      linarith
    refine ⟨hux_ge0, fun hux0 => ?_⟩
    -- Equality case `ux = 0`: forces `uy = 0` and `uz = ±1`, hence `u = ±n₀`!
    have huy0 : uy = 0 := by
      by_contra hne
      have habs_pos : 0 < |uy| := abs_pos.mpr hne
      have hstrict : |y| * |uy| < |uy| := mul_lt_of_lt_one_left habs_pos hy_lt
      have h3 : |z| * |W| ≤ |W| := mul_le_of_le_one_left (abs_nonneg _) hz_le
      rw [hux0, mul_zero, zero_add] at hact
      linarith
    have huz_eq : uz = 1 ∨ uz = -1 := by
      rw [hux0, huy0] at hact
      rw [huy0] at hL1
      simp only [W, hux0, zero_sub, abs_neg, mul_zero, zero_add, abs_zero] at hact hL1
      -- Now `z * uz = 1`, `|z| ≤ 1`, `|uz| ≤ 1`!
      have habs1 : |uz| = 1 := by
        have h1 : (1 : ℝ) = |z * uz| := by rw [show z * uz = 1 by linarith, abs_one]
        rw [abs_mul] at h1
        have hle1 : |z| * |uz| ≤ |uz| := mul_le_of_le_one_left (abs_nonneg _) hz_le
        linarith
      exact eq_or_eq_neg_of_abs_eq habs1
    -- Reconstruct `u = uz • n₀` from `inner u ex = 0, inner u ey = 0, inner u ez = uz`!
    have hu_eq_smul : u = uz • n₀ := by
      apply ext_inner_right ℝ
      intro v
      conv_lhs => rw [hdecomp_R3 v]
      rw [inner_add_right, inner_add_right, real_inner_smul_left]
      have h1 : inner ℝ u (fx (piW w.1 v) • ex) = fx (piW w.1 v) * ux := real_inner_smul_right _ _ _
      have h2 : inner ℝ u (fy (piW w.1 v) • ey) = fy (piW w.1 v) * uy := real_inner_smul_right _ _ _
      have h3 : inner ℝ u (inner ℝ n₀ v • ez) = inner ℝ n₀ v * uz := real_inner_smul_right _ _ _
      rw [h1, h2, h3, hux0, huy0]; ring
    rcases huz_eq with h1 | hm1
    · left; rw [hu_eq_smul, h1, one_smul]
    · right; rw [hu_eq_smul, hm1, neg_one_smul]
  -- Step 4: Use unilluminability of `A = γ '' Icc a b` to get a finite positive combo `∑ wt u • u = 0`,
  -- force `inner u ex = 0` on EVERY element of the support, and conclude `n₀ ∈ polarBody K`!
  let A : Set R3 := γ '' Set.Icc a b
  have hA_comp : IsCompact A := isCompact_Icc.image hspec.1
  have hA_ne : A.Nonempty := ⟨γ a, mem_image_of_mem γ ⟨le_rfl, hab⟩⟩
  have hA_fr : A ⊆ frontier K := by rintro _ ⟨θ, _, rfl⟩; exact hγ_fr θ
  have hnot_A : ¬ ∃ u : R3, ∀ x ∈ A, Illuminates K u x := by
    rintro ⟨u, hu⟩
    exact hunillum ⟨u, fun θ hθ => hu (γ θ) (mem_image_of_mem γ hθ)⟩
  have h0_conv : (0 : R3) ∈ convexHull ℝ (activeFaceUnion K A) :=
    (not_exists_illuminates_iff_zero_mem_convexHull hK h0 hA_comp hA_ne hA_fr).mp hnot_A
  obtain ⟨t, wt, ht_ne, ht_mem, hwt_pos, _, hwt_sum0⟩ :=
    exists_finset_pos_combo_of_mem_convexHull h0_conv
  have ht_nonneg : ∀ u ∈ t, 0 ≤ inner ℝ u ex := fun u hu => by
    have hmem := ht_mem u hu
    dsimp only [activeFaceUnion] at hmem
    rw [mem_iUnion₂] at hmem
    obtain ⟨_, ⟨θ, hθ, rfl⟩, hface⟩ := hmem
    exact (hux_nonneg_and_eq θ hθ u hface).1
  have hsum_x : ∑ u ∈ t, wt u * inner ℝ u ex = 0 := by
    have h1 := congrArg (fun z : R3 => inner ℝ z ex) hwt_sum0
    rw [sum_inner, inner_zero_left] at h1
    simp only [real_inner_smul_left] at h1
    exact h1
  obtain ⟨u₀, hu₀_t⟩ := ht_ne
  have hu₀_x0 : inner ℝ u₀ ex = 0 := by
    by_contra hne
    have hpos : 0 < inner ℝ u₀ ex := lt_of_le_of_ne (ht_nonneg u₀ hu₀_t) (Ne.symm hne)
    have hsum_pos : 0 < ∑ u ∈ t, wt u * inner ℝ u ex :=
      Finset.sum_pos' (fun u hu => mul_nonneg (hwt_pos u hu).le (ht_nonneg u hu))
        ⟨u₀, hu₀_t, mul_pos (hwt_pos u₀ hu₀_t) hpos⟩
    linarith
  have hmem0 := ht_mem u₀ hu₀_t
  dsimp only [activeFaceUnion] at hmem0
  rw [mem_iUnion₂] at hmem0
  obtain ⟨_, ⟨θ₀, hθ₀, rfl⟩, hface0⟩ := hmem0
  rcases (hux_nonneg_and_eq θ₀ hθ₀ u₀ hface0).2 hu₀_x0 with rfl | rfl
  · exact hface0.1
  · exact (polarBody_symm hsymm n₀).mpr hface0.1

/-! ### Theorem 1: Sharp 12-Length 2-Cut Shadow Theorem -/

/-- **Theorem 1 (Sharp 12-Length 2-Cut Shadow Theorem)**:
Let `K = -K ⊂ ℝ³` (`0 ∈ interior K`) and `w ∈ S(K)` be any segment-free direction.
If `curveVar K γ 0 (2π) < 12`, then there exist two nonzero directions `u₁, u₂` such that
`{±u₁, ±u₂}` illuminates `Σ(K, w)` in `K`. -/
theorem sharp_12_two_cut_shadow
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    (hlen_lt12 : curveVar K (radialShadowCurve K w.1 e1 e2) 0 (2 * Real.pi) < 12) :
    ∃ u₁ u₂ : R3, u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      ∀ x ∈ shadowBoundary K w.1,
        Illuminates K u₁ x ∨ Illuminates K (-u₁) x ∨
        Illuminates K u₂ x ∨ Illuminates K (-u₂) x := by
  by_cases h0Kγ : (0 : R3) ∈ interior (convexHull ℝ (shadowBoundary K w.1))
  · let γ : ℝ → R3 := radialShadowCurve K w.1 e1 e2
    have hspec := radialShadowCurve_spec hK h0 hw horth
    have hγ_fr : ∀ θ, γ θ ∈ frontier K := fun θ => (hspec.2.2.1 θ).1.1
    have hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ := radialShadowCurve_add_pi hK h0 hsymm hw horth
    by_cases h2cut : ∃ t₀ : ℝ, t₀ + Real.pi < reach K γ (reach K γ t₀)
    · obtain ⟨t₀, ht₀⟩ := h2cut
      exact two_pair_illum_of_reach_two_gt hK h0 hsymm hw horth ht₀
    · exfalso
      push Not at h2cut
      -- Show `(H2): ∀ t, t + π < R(R(R(t)))` from `curveVar K γ 0 (2π) < 12`!
      obtain ⟨hbnd, hmono, _, hnot_reach, _, _⟩ :=
        reach_spec hK h0 hsymm hspec.1 hγ_fr hγ_pi
      have hvar_ge2_of_unillum : ∀ a b : ℝ, a < b → ¬ ArcIllum K γ a b →
          (2 : ℝ≥0∞) ≤ curveVar K γ a b := by
        intro a b hab hunill
        by_contra hlt
        push Not at hlt
        have hhd : halvedDiff K = K := halvedDiff_eq_self_of_symm hK hsymm
        rw [← hhd] at hlt
        exact hunill (illuminate_short_curve hK h0 hab hspec.1.continuousOn (fun θ _ => hγ_fr θ) hlt)
      have hH2 : ∀ t : ℝ, t + Real.pi < reach K γ (reach K γ (reach K γ t)) := by
        intro t
        by_contra hle
        push Not at hle
        let s₁ := reach K γ t
        let s₂ := reach K γ s₁
        let s₃ := reach K γ s₂
        have ht1 : t < s₁ := (hbnd t).1
        have h12 : s₁ < s₂ := (hbnd s₁).1
        have h23 : s₂ < s₃ := (hbnd s₂).1
        have hv1 : (2 : ℝ≥0∞) ≤ curveVar K γ t s₁ := hvar_ge2_of_unillum t s₁ ht1 (hnot_reach t)
        have hv2 : (2 : ℝ≥0∞) ≤ curveVar K γ s₁ s₂ := hvar_ge2_of_unillum s₁ s₂ h12 (hnot_reach s₁)
        have hv3 : (2 : ℝ≥0∞) ≤ curveVar K γ s₂ s₃ := hvar_ge2_of_unillum s₂ s₃ h23 (hnot_reach s₂)
        have hhalf : (6 : ℝ≥0∞) ≤ curveVar K γ t (t + Real.pi) := by
          have hadd1 := curveVar_add hK h0 γ ht1.le h12.le
          have hadd2 := curveVar_add hK h0 γ (ht1.le.trans h12.le) h23.le
          have hsub : curveVar K γ t s₃ ≤ curveVar K γ t (t + Real.pi) :=
            curveVar_mono_subinterval K γ le_rfl hle
          calc (6 : ℝ≥0∞) = 2 + 2 + 2 := by norm_num
            _ ≤ curveVar K γ t s₁ + curveVar K γ s₁ s₂ + curveVar K γ s₂ s₃ :=
                add_le_add (add_le_add hv1 hv2) hv3
            _ = curveVar K γ t s₃ := by rw [← hadd1, ← hadd2]
            _ ≤ curveVar K γ t (t + Real.pi) := hsub
        have hfull : (12 : ℝ≥0∞) ≤ curveVar K γ 0 (2 * Real.pi) := by
          rw [← curveVar_period_eq hK h0 hsymm hγ_pi t]
          calc (12 : ℝ≥0∞) = 6 + 6 := by norm_num
            _ ≤ curveVar K γ t (t + Real.pi) + curveVar K γ t (t + Real.pi) := add_le_add hhalf hhalf
        exact (not_lt_of_ge hfull) hlen_lt12
      -- Apply Lemma 5 + Lemma 6 + Lemma 7 to force `n₀ ∈ polarBody K`!
      obtain ⟨n₀, hn₀_pol, hn₀_w, t₁, t₂, t₃, h12, h23, h31, hc1, hc2, hc3⟩ :=
        three_point_supporting_plane_Kgamma hK h0 hsymm hw horth h0Kγ
      have hn₀_K : n₀ ∈ polarBody K := by
        rcases circle_map_dichotomy hK h0 hsymm hspec.1 hγ_fr hγ_pi h2cut hH2 h12 h23 h31 with
          ⟨a, b, ha, hab, hb, hun⟩ | ⟨a, b, ha, hab, hb, hun⟩ | ⟨a, b, ha, hab, hb, hun⟩
        · exact horizontal_rigidity_lemma hK h0 hsymm hw horth hn₀_pol hn₀_w h12 ha hab hb hc1 hc2 hun
        · -- Shift `[a, b] ⊂ (t₃, t₂ + π)` by `+π` so `⟨n₀, γ(t₂ + π)⟩ = +1, ⟨n₀, γ(t₃ + π)⟩ = -1`!
          have hun' : ¬ ArcIllum K γ (a + Real.pi) (b + Real.pi) :=
            fun h => hun ((arcIllum_shift_pi hK h0 hsymm hγ_fr hγ_pi a b).mp h)
          exact horizontal_rigidity_lemma hK h0 hsymm hw horth hn₀_pol hn₀_w
            (by linarith : t₂ + Real.pi < t₃ + Real.pi)
            (by linarith : t₃ + Real.pi < a + Real.pi)
            (by linarith : a + Real.pi ≤ b + Real.pi)
            (by linarith : b + Real.pi < (t₂ + Real.pi) + Real.pi)
            (by change inner ℝ n₀ (γ (t₂ + Real.pi)) = 1; rw [hγ_pi, inner_neg_right, hc2]; norm_num)
            (by change inner ℝ n₀ (γ (t₃ + Real.pi)) = -1; rw [hγ_pi, inner_neg_right, hc3]) hun'
        · -- Shift `[a, b] ⊂ (t₁, t₃)` by `+π` into `(t₁ + π, t₃ + π)` with `t₃ < t₁ + π < t₃ + π`!
          have hun' : ¬ ArcIllum K γ (a + Real.pi) (b + Real.pi) :=
            fun h => hun ((arcIllum_shift_pi hK h0 hsymm hγ_fr hγ_pi a b).mp h)
          exact horizontal_rigidity_lemma hK h0 hsymm hw horth hn₀_pol hn₀_w
            h31
            (by linarith : t₁ + Real.pi < a + Real.pi)
            (by linarith : a + Real.pi ≤ b + Real.pi)
            (by linarith : b + Real.pi < t₃ + Real.pi)
            hc3
            (by change inner ℝ n₀ (γ (t₁ + Real.pi)) = -1; rw [hγ_pi, inner_neg_right, hc1]) hun'
      -- Now `±n₀ ∈ polarBody K` makes `[t₁, t₂], [t₂, t₃], [t₃, t₁ + π]` all unilluminable!
      have hunill_pair : ∀ u v : ℝ, u < v → inner ℝ n₀ (γ u) = 1 → inner ℝ n₀ (γ v) = -1 →
          reach K γ u ≤ v := by
        intro u v huv hu1 hv1
        by_contra hgt
        push Not at hgt
        have hill : ArcIllum K γ u v :=
          (reach_spec hK h0 hsymm hspec.1 hγ_fr hγ_pi).2.2.2.2.1 u v huv.le hgt
        obtain ⟨d, hd⟩ := hill
        have hd_ne : d ≠ 0 := (hd u ⟨le_rfl, huv.le⟩).1
        have hlt1 := (illuminates_iff_activeFace hK h0 (hγ_fr u) hd_ne).mp
          (hd u ⟨le_rfl, huv.le⟩) n₀ ⟨hn₀_K, hu1⟩
        have hlt2 := (illuminates_iff_activeFace hK h0 (hγ_fr v) hd_ne).mp
          (hd v ⟨huv.le, le_rfl⟩) (-n₀) ⟨(polarBody_symm hsymm n₀).mp hn₀_K, by rw [inner_neg_left, hv1]; norm_num⟩
        rw [inner_neg_left] at hlt2
        linarith
      have hR1 : reach K γ t₁ ≤ t₂ := hunill_pair t₁ t₂ h12 hc1 hc2
      have hR2 : reach K γ t₂ ≤ t₃ := by
        have h' := hunill_pair (t₂ + Real.pi) (t₃ + Real.pi) (by linarith : t₂ + Real.pi < t₃ + Real.pi)
          (by rw [hγ_pi, inner_neg_right, hc2]; norm_num) (by rw [hγ_pi, inner_neg_right, hc3])
        rw [(reach_spec hK h0 hsymm hspec.1 hγ_fr hγ_pi).2.2.1 t₂] at h'
        linarith
      have hR3 : reach K γ t₃ ≤ t₁ + Real.pi :=
        hunill_pair t₃ (t₁ + Real.pi) h31 hc3 (by rw [hγ_pi, inner_neg_right, hc1])
      have hR123 : reach K γ (reach K γ (reach K γ t₁)) ≤ t₁ + Real.pi :=
        (hmono (hmono hR1)).trans ((hmono hR2).trans hR3)
      linarith [hH2 t₁]
  · exact planar_shadow_two_pair_illum hK h0 hsymm hw horth h0Kγ

/-! ### Theorem 2: three opposite pairs for centrally symmetric bodies -/

/-- Symmetric Boltyanski equivalence: if 3 opposite pairs `{±d₁, ±d₂, ±d₃}` illuminate `∂K` for a
centrally symmetric convex body `K = -K`, then `K` is covered by 3 symmetric pairs of smaller
positive homothetic copies `(r • K + v i) ∪ (r • K - v i)` with a single `r ∈ (0, 1)`. -/
theorem symmetric_covering_of_three_pairs {K : Set R3} (hK : IsConvexBody K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {d : Fin 3 → R3}
    (hill : ∀ x ∈ frontier K, ∃ i : Fin 3, Illuminates K (d i) x ∨ Illuminates K (-d i) x) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin 3 → R3,
      K ⊆ ⋃ i : Fin 3, ((fun x => r • x + v i) '' K ∪ (fun x => r • x - v i) '' K) := by
  have h0 : (0 : R3) ∈ interior K := symm_zero_mem_interior hK hsymm
  let u6 : Fin 6 → R3 := fun j =>
    if h : j.val < 3 then d ⟨j.val, h⟩ else -d ⟨j.val - 3, by omega⟩
  have hill6 : IlluminatesBoundary K u6 := by
    intro x hx
    obtain ⟨i, hi | hi⟩ := hill x hx
    · refine ⟨⟨i.val, by omega⟩, ?_⟩; simpa [u6, i.isLt] using hi
    · refine ⟨⟨i.val + 3, by omega⟩, ?_⟩
      have hnot : ¬ (i.val + 3 < 3) := by omega
      simpa [u6, hnot] using hi
  -- Step 1: Compactness of `K` gives `N : ℕ` with `K ⊆ ⋃_{j:Fin 6} (int K - (1/(N+1)) u6 j)`
  let W : ℕ → Set R3 := fun n =>
    ⋃ j : Fin 6, (fun x : R3 => x + ((1 : ℝ) / ((n : ℝ) + 1)) • u6 j) ⁻¹' interior K
  have hW_open : ∀ n, IsOpen (W n) := fun n =>
    isOpen_iUnion fun j => isOpen_interior.preimage (continuous_id.add continuous_const)
  have hW_mono : ∀ {n N : ℕ}, n ≤ N → ∀ {x : R3}, x ∈ K → x ∈ W n → x ∈ W N := by
    intro n N hnN x hxK hxW
    simp only [W, mem_iUnion, Set.mem_preimage] at hxW ⊢
    obtain ⟨j, hj⟩ := hxW
    refine ⟨j, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let θ : ℝ := ((n : ℝ) + 1) / ((N : ℝ) + 1)
    have hcombo : (1 - θ) • x + θ • (x + ((1 : ℝ) / ((n : ℝ) + 1)) • u6 j) =
        x + ((1 : ℝ) / ((N : ℝ) + 1)) • u6 j := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
      congr 2; dsimp only [θ]; field_simp [hn_pos.ne', hN_pos.ne']
    rw [← hcombo]
    exact convex_interior_segment_of_mem hK.convex hj hxK (div_pos hn_pos hN_pos)
      ((div_le_one hN_pos).mpr (by exact_mod_cast Nat.add_le_add_right hnN 1))
  have hcoverW : K ⊆ ⋃ n : ℕ, W n := by
    intro x hxK
    rw [mem_iUnion]
    by_cases hxint : x ∈ interior K
    · obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
      obtain ⟨n, hn⟩ := exists_nat_gt (‖u6 0‖ / ρ)
      refine ⟨n, ?_⟩
      simp only [W, mem_iUnion, Set.mem_preimage]
      refine ⟨0, ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdist : dist (x + ((1 : ℝ) / ((n : ℝ) + 1)) • u6 0) x < ρ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hn_pos), one_div]
        have hlt : ‖u6 0‖ / ρ < (n : ℝ) + 1 := hn.trans (lt_add_one _)
        have hmul : ‖u6 0‖ < ((n : ℝ) + 1) * ρ := (div_lt_iff₀ hρ).mp hlt
        rw [inv_mul_lt_iff₀ hn_pos]; linarith
      exact interior_maximal hball isOpen_ball (Metric.mem_ball.mpr hdist)
    · have hxfr : x ∈ frontier K := by rw [convexBody_frontier_eq hK]; exact ⟨hxK, hxint⟩
      obtain ⟨j, _, t, ht, hxt⟩ := hill6 x hxfr
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / t)
      refine ⟨n, ?_⟩
      simp only [W, mem_iUnion, Set.mem_preimage]
      refine ⟨j, ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hs_lt_t : (1 : ℝ) / ((n : ℝ) + 1) < t := by
        have h1 : 1 / t < (n : ℝ) + 1 := hn.trans (lt_add_one _)
        have h2 : 1 < ((n : ℝ) + 1) * t := (div_lt_iff₀ ht).mp h1
        rw [div_lt_iff₀ hn_pos]; linarith
      let θ : ℝ := ((1 : ℝ) / ((n : ℝ) + 1)) / t
      have hcombo : (1 - θ) • x + θ • (x + t • u6 j) =
          x + ((1 : ℝ) / ((n : ℝ) + 1)) • u6 j := by
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
        congr 2; dsimp only [θ]; field_simp [ht.ne', hn_pos.ne']
      rw [← hcombo]
      exact convex_interior_segment_of_mem hK.convex hxt hxK
        (div_pos (div_pos one_pos hn_pos) ht) ((div_le_one ht).mpr hs_lt_t.le)
  obtain ⟨s, hs⟩ := hK.isCompact.elim_finite_subcover W hW_open hcoverW
  let N : ℕ := s.sup id
  let v : Fin 3 → R3 := fun i => ((1 : ℝ) / ((N : ℝ) + 1)) • d i
  let w6 : Fin 6 → R3 := fun j => -(((1 : ℝ) / ((N : ℝ) + 1)) • u6 j)
  have hcov_int : ∀ x ∈ K, ∃ j : Fin 6, x - w6 j ∈ interior K := by
    intro x hxK
    have hx_union := hs hxK
    simp only [mem_iUnion, exists_prop] at hx_union
    obtain ⟨n, hns, hxn⟩ := hx_union
    have hxN := hW_mono (Finset.le_sup (f := id) hns) hxK hxn
    simp only [W, mem_iUnion, Set.mem_preimage] at hxN
    obtain ⟨j, hj⟩ := hxN
    exact ⟨j, by simpa [w6, sub_neg_eq_add] using hj⟩
  -- Step 2: Uniform contraction factor `r ∈ (0, 1)` centered at `0`!
  have hne6 : (Finset.univ : Finset (Fin 6)).Nonempty := ⟨0, Finset.mem_univ _⟩
  let f : R3 → ℝ := fun x =>
    (Finset.univ : Finset (Fin 6)).inf' hne6 (fun j => gauge K (x - w6 j))
  have hf_cont : Continuous f := by
    have hfin_cont : ∀ (t : Finset (Fin 6)) (ht : t.Nonempty),
        Continuous (fun x : R3 => t.inf' ht (fun j => gauge K (x - w6 j))) := by
      intro t ht
      induction ht using Finset.Nonempty.cons_induction with
      | singleton a =>
        have h1 : Continuous (fun x : R3 => gauge K (x - w6 a)) :=
          (convexBody_gauge_continuous hK h0).comp (continuous_id.sub continuous_const)
        simpa using h1
      | cons a s ha hs ih =>
        have h1 : Continuous (fun x : R3 => gauge K (x - w6 a)) :=
          (convexBody_gauge_continuous hK h0).comp (continuous_id.sub continuous_const)
        have heq : (fun x : R3 => (s.cons a ha).inf' (Finset.cons_nonempty ha) (fun j => gauge K (x - w6 j))) =
            fun x => min (gauge K (x - w6 a)) (s.inf' hs (fun j => gauge K (x - w6 j))) := by
          ext x; rw [Finset.inf'_cons]
        rw [heq]; exact h1.min ih
    exact hfin_cont Finset.univ hne6
  have hf_lt1 : ∀ x ∈ K, f x < 1 := by
    intro x hxK
    obtain ⟨j, hj⟩ := hcov_int x hxK
    exact lt_of_le_of_lt (Finset.inf'_le (f := fun k => gauge K (x - w6 k)) (Finset.mem_univ j))
      ((mem_interior_iff_gauge_lt_one hK h0 _).mp hj)
  obtain ⟨xmax, hxmax_K, hxmax⟩ := hK.isCompact.exists_isMaxOn hK.nonempty hf_cont.continuousOn
  let r : ℝ := max (1 / 2) (f xmax)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (hf_lt1 xmax hxmax_K)
  refine ⟨r, hr0, hr1, v, ?_⟩
  intro x hxK
  have hfle : f x ≤ r := (hxmax hxK).trans (le_max_right _ _)
  obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_inf' hne6 (fun k => gauge K (x - w6 k))
  have hgj : gauge K (x - w6 j) ≤ r := by change f x = gauge K (x - w6 j) at hj_eq; linarith
  have hqK : r⁻¹ • (x - w6 j) ∈ K := by
    rw [mem_iff_gauge_le_one hK h0, convexBody_gauge_smul_of_nonneg K (inv_nonneg.mpr hr0.le)]
    calc r⁻¹ * gauge K (x - w6 j) ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hgj (inv_nonneg.mpr hr0.le)
      _ = 1 := inv_mul_cancel₀ hr0.ne'
  rw [mem_iUnion]
  by_cases hj3 : j.val < 3
  · refine ⟨⟨j.val, hj3⟩, Or.inr ⟨r⁻¹ • (x - w6 j), hqK, ?_⟩⟩
    dsimp only [v, w6, u6]
    simp only [hj3, ↓reduceDIte]
    rw [smul_inv_smul₀ hr0.ne']; abel
  · refine ⟨⟨j.val - 3, by omega⟩, Or.inl ⟨r⁻¹ • (x - w6 j), hqK, ?_⟩⟩
    dsimp only [v, w6, u6]
    simp only [hj3, ↓reduceDIte, smul_neg, neg_neg]
    rw [smul_inv_smul₀ hr0.ne']; abel

end
end Lassak
end Hadwiger3D
end


theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H1_R2.H4 := by
  intro K hc hv hi hsymm w e1 e2 hw horth hvar
  have hK : Hadwiger3D.IsConvexBody K := ⟨hc, hv, hi⟩
  have h0 : (0 : Hadwiger3D.R3) ∈ interior K := Hadwiger3D.Lassak.symm_zero_mem_interior hK hsymm
  obtain ⟨u₁, u₂, _, _, h2pair⟩ :=
    Hadwiger3D.Lassak.sharp_12_two_cut_shadow hK h0 hsymm hw horth hvar
  let d : Fin 3 → Hadwiger3D.R3 := ![w.1, u₁, u₂]
  have hill : ∀ x ∈ frontier K,
      ∃ i : Fin 3, Hadwiger3D.Illuminates K (d i) x ∨ Hadwiger3D.Illuminates K (-d i) x := by
    intro x hx_fr
    by_cases hxsb : x ∈ Hadwiger3D.shadowBoundary K w.1
    · rcases h2pair x hxsb with h1 | h2 | h3 | h4
      · exact ⟨1, Or.inl h1⟩
      · exact ⟨1, Or.inr h2⟩
      · exact ⟨2, Or.inl h3⟩
      · exact ⟨2, Or.inr h4⟩
    · rcases Hadwiger3D.illuminate_outside_shadowBoundary hK w ⟨hx_fr, hxsb⟩ with hw1 | hw2
      · exact ⟨0, Or.inl hw1⟩
      · exact ⟨0, Or.inr hw2⟩
  obtain ⟨r, hr0, hr1, v, hcov⟩ :=
    Hadwiger3D.Lassak.symmetric_covering_of_three_pairs hK hsymm hill
  refine ⟨r, hr0, hr1, fun j => if h : j.val < 3 then v ⟨j.val, h⟩ else -v ⟨j.val - 3, by omega⟩, ?_⟩
  intro x hx
  obtain ⟨i, hi_mem⟩ := Set.mem_iUnion.1 (hcov hx)
  rcases hi_mem with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · refine Set.mem_iUnion.2 ⟨⟨i.val, by omega⟩, y, hy, ?_⟩
    simp [i.isLt]
  · refine Set.mem_iUnion.2 ⟨⟨i.val + 3, by omega⟩, y, hy, ?_⟩
    have hnot : ¬ (i.val + 3 < 3) := by omega
    simp [hnot, sub_eq_add_neg]
