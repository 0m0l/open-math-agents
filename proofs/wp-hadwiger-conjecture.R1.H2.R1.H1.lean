import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1

-- Step wp-hadwiger-conjecture.R1.H2.R1.H1
-- Credit: @dywsy21

/-
Centrally symmetric convex bodies in three dimensions

The eight half-size subcubes cover the cube. In the other direction, every
smaller positive homothet of the cube contains at most one of its eight
vertices. Both facts transfer along affine equivalences.

The main work here is the stronger six-copy bound for every other body.
The argument proceeds as follows.

1. Translate the centre to zero and put the body in John position. The
   contact decomposition bounds the mean support function. Equality forces
   a cube, so we have a strict inequality.
2. Project onto the plane perpendicular to a direction w. Except on a null
   set, no boundary segment is parallel to w. The boundary of the projected
   body then lifts to a single closed curve, the shadow boundary.
3. Approximate by outer polytopes. Compute a weighted average of projected
   edge lengths and use Fatou's lemma to obtain a shadow of variation < 12
   in the norm whose unit ball is the body.
4. Two pairs of opposite directions illuminate this shadow. The pair ±w
   handles the rest of the boundary. Compactness turns the six directions
   into a cover by six translates of a single strictly smaller copy.

The last section, Cover3, transfers the result between EuclideanSpace and
the coordinate space in the statement, including the change of cube from
[-1,1]³ to [0,1]³.

Sources and provenance

Much of this file adapts the Lean code in the MIT-licensed v5 archive of
Aditya Reddy Pullagurla, Hadwiger's Covering Problem for Centrally Symmetric
Bodies in R³, https://doi.org/10.5281/zenodo.24877834
(concept DOI https://doi.org/10.5281/zenodo.24734429).
The polar, reach and rigidity arguments are from his Theorems 1 and 2.
The archive also contains the formalization of D. Aiger, S. Har-Peled and
G. Žužić, Hadwiger's Covering Conjecture in Three Dimensions,
https://arxiv.org/abs/2611.32334. We use their John decomposition,
polytope geometry and passage to the limit. The names containing lassak
follow the source project. Lassak's 1984 theorem gives the eight-copy bound.

This version uses a different proof of the nullity of segment directions
via a one-dimensional critical image, and a rotation and Fubini argument
on pairs of sphere points in place of spherical coordinate integration.
It also gives direct proofs for planar shadows, short arcs and the affine
cube cases. All the geometric and analytic lemmas used below are proved
in this file or come from the imported mathematics library.

MIT License for the adapted code
Copyright (c) 2026 Aditya Reddy Pullagurla and respective contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- 1. Convex bodies, shadows, and polytopes in Euclidean three-space -/

section
open Set Metric MeasureTheory
open scoped ENNReal Topology
namespace Hadwiger3D
noncomputable section

abbrev R3 := EuclideanSpace ℝ (Fin 3)

abbrev S2 := Metric.sphere (0 : R3) 1

def IsConvexBody (K : Set R3) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

def unitCube : Set R3 :=
  {x : R3 | ∀ i : Fin 3, |x i| ≤ 1}

def IsParallelepiped (K : Set R3) : Prop :=
  ∃ (A : R3 ≃L[ℝ] R3) (b : R3), K = (fun x => A x + b) '' unitCube

-- A ray from x in direction u reaches the interior.
def Illuminates (K : Set R3) (u x : R3) : Prop :=
  u ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ x + t • u ∈ interior K

def IlluminatesBoundary (K : Set R3) {m : ℕ} (u : Fin m → R3) : Prop :=
  ∀ x ∈ frontier K, ∃ i : Fin m, Illuminates K (u i) x

noncomputable def supportFn (C : Set R3) (u : R3) : ℝ :=
  sSup ((fun x : R3 => inner ℝ x u) '' C)

-- The symmetric body (K − K)/2 equals K when K is symmetric about zero.
def halvedDiff (K : Set R3) : Set R3 :=
  {z : R3 | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)}

-- Normalize the angular measure of Lebesgue measure to total mass one.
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

-- Take the supremum over all finite increasing samples. We allow repeated sample points
-- and infinite variation.
noncomputable def curveVar (C : Set R3) (γ : ℝ → R3) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : Fin (n + 1) → ℝ) (_ : Monotone t) (_ : ∀ i, t i ∈ Set.Icc a b),
    ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc)))

abbrev Perp (w : R3) : Submodule ℝ R3 :=
  (Submodule.span ℝ ({w} : Set R3))ᗮ

noncomputable def piW (w : R3) : R3 →L[ℝ] Perp w :=
  (Perp w).orthogonalProjectionOnto

-- Those frontier points that project to the frontier of the planar image.
def shadowBoundary (K : Set R3) (w : R3) : Set R3 :=
  frontier K ∩ piW w ⁻¹' frontier (piW w '' K)

-- A direction is excluded if it is parallel to a nontrivial segment in the frontier.
def IsSegmentFree (K : Set R3) (w : R3) : Prop :=
  ∀ a ∈ frontier K, ∀ b ∈ frontier K, a ≠ b → segment ℝ a b ⊆ frontier K →
    ¬ ∃ t : ℝ, b - a = t • w

def segmentFreeSet (K : Set R3) : Set S2 :=
  {w : S2 | IsSegmentFree K w.1}

noncomputable def uVec {w : R3} (e1 e2 : Perp w) (θ : ℝ) : Perp w :=
  Real.cos θ • e1 + Real.sin θ • e2

-- Radial parametrization of the frontier in the projection plane.
noncomputable def radialShadowProj (K : Set R3) (w : R3) (e1 e2 : Perp w) (θ : ℝ) : Perp w :=
  (gauge (piW w '' K) (uVec e1 e2 θ))⁻¹ • uVec e1 e2 θ

-- Select a lift in K. We prove uniqueness on the projected frontier for segment-free
-- directions before using this parametrization.
noncomputable def radialShadowCurve (K : Set R3) (w : R3) (e1 e2 : Perp w) (θ : ℝ) : R3 :=
  Classical.epsilon (fun x : R3 => x ∈ K ∧ piW w x = radialShadowProj K w e1 e2 θ)

def IsOrthonormalPair {w : R3} (e1 e2 : Perp w) : Prop :=
  ‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧ inner ℝ e1 e2 = 0

-- Each inequality has a witness which violates it alone. Unit normals and positive offsets
-- keep zero in the interior.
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

def IrredundantPolytope.carrier (P : IrredundantPolytope) : Set R3 :=
  {x : R3 | ∀ i, inner ℝ (P.n i) x ≤ P.b i}

def IrredundantPolytope.edgeSegment (P : IrredundantPolytope) (i j : Fin P.M) : Set R3 :=
  P.carrier ∩ {x : R3 | inner ℝ (P.n i) x = P.b i ∧ inner ℝ (P.n j) x = P.b j}

def IrredundantPolytope.IsEdge (P : IrredundantPolytope) (i j : Fin P.M) : Prop :=
  i < j ∧ ∃ p q : R3, p ≠ q ∧ P.edgeSegment i j = segment ℝ p q

def IrredundantPolytope.goodDirs (P : IrredundantPolytope) : Set S2 :=
  {w : S2 | (∀ i : Fin P.M, inner ℝ (P.n i) w.1 ≠ 0) ∧
    ∀ i j : Fin P.M, ∀ p q : R3, P.IsEdge i j → P.edgeSegment i j = segment ℝ p q →
      ¬ ∃ t : ℝ, q - p = t • w.1}

end
end Hadwiger3D
end

/- 2. Separation by supporting planes -/

section
open Set Metric Filter
open scoped Topology
namespace Hadwiger3D
noncomputable section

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

theorem convex_interior_segment {C : Set R3} (hC : Convex ℝ C) {p x : R3}
    (hp : p ∈ interior C) (hx : x ∈ closure C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior C :=
  hC.combo_closure_interior_mem_interior hx hp (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

theorem convex_interior_segment_of_mem {C : Set R3} (hC : Convex ℝ C) {p x : R3}
    (hp : p ∈ interior C) (hx : x ∈ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior C :=
  convex_interior_segment hC hp (subset_closure hx) ht0 ht1

theorem convexBody_closure_interior {C : Set R3} (hC : IsConvexBody C) :
    closure (interior C) = C := by
  rw [hC.convex.closure_interior_eq_closure_of_nonempty_interior hC.interior_nonempty,
    hC.isClosed.closure_eq]

theorem convexBody_frontier_eq {C : Set R3} (hC : IsConvexBody C) :
    frontier C = C \ interior C := by
  rw [frontier, hC.isClosed.closure_eq]

-- The difference from a closest point to an exterior point separates the latter from the
-- convex set.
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

theorem exists_strict_separating_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {Q : Set V} (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {y₀ : V} (hy₀ : y₀ ∉ Q) :
    ∃ w : V, w ≠ 0 ∧ ∀ q ∈ Q, inner ℝ w q ≤ inner ℝ w y₀ - ‖w‖ ^ 2 := by
  obtain ⟨q₀, _, _, hw_ne, hsep⟩ := exists_closest_point_sep hQ_ne hQ_closed hQ_conv hy₀
  exact ⟨y₀ - q₀, hw_ne, hsep⟩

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

/- 3. Gauges, support functions, and the halved difference body -/

section
open Set Metric Filter
open scoped Topology NNReal
namespace Hadwiger3D
noncomputable section

lemma convexBody_absorbent {C : Set R3} (h0 : (0 : R3) ∈ interior C) : Absorbent ℝ C :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)

theorem convexBody_gauge_add_le {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    (x y : R3) :
    gauge C (x + y) ≤ gauge C x + gauge C y :=
  gauge_add_le hC.convex (convexBody_absorbent h0) x y

theorem convexBody_gauge_smul_of_nonneg (C : Set R3) {α : ℝ} (hα : 0 ≤ α) (x : R3) :
    gauge C (α • x) = α * gauge C x := by
  simpa [smul_eq_mul] using gauge_smul_of_nonneg (s := C) hα x

theorem convexBody_gauge_continuous {C : Set R3} (hC : IsConvexBody C)
    (h0 : (0 : R3) ∈ interior C) : Continuous (gauge C) :=
  continuous_gauge hC.convex (mem_interior_iff_mem_nhds.mp h0)

theorem mem_iff_gauge_le_one {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    (x : R3) :
    x ∈ C ↔ gauge C x ≤ 1 := by
  have h := gauge_le_one_iff_mem_closure hC.convex (mem_interior_iff_mem_nhds.mp h0) (x := x)
  rw [hC.isClosed.closure_eq] at h
  exact h.symm

theorem mem_interior_iff_gauge_lt_one {C : Set R3} (hC : IsConvexBody C)
    (h0 : (0 : R3) ∈ interior C) (x : R3) :
    x ∈ interior C ↔ gauge C x < 1 :=
  (gauge_lt_one_iff_mem_interior hC.convex (mem_interior_iff_mem_nhds.mp h0)).symm

theorem gauge_neg_of_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hsymm : ∀ x, x ∈ C ↔ -x ∈ C) (x : E) :
    gauge C (-x) = gauge C x :=
  gauge_neg (fun y hy => (hsymm y).mp hy) x

lemma halvedDiff_eq_image (K : Set R3) :
    halvedDiff K = (fun p : R3 × R3 => (1 / 2 : ℝ) • (p.1 - p.2)) '' (K ×ˢ K) := by
  ext z
  simp only [halvedDiff, mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩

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

lemma supportFn_bddAbove {C : Set R3} (hC : IsCompact C) (u : R3) :
    BddAbove ((fun x : R3 => inner ℝ x u) '' C) :=
  (hC.image (continuous_id.inner continuous_const)).bddAbove

theorem exists_mem_supportFn_eq {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) (u : R3) :
    ∃ x ∈ C, inner ℝ x u = supportFn C u := by
  have hcont : Continuous (fun x : R3 => inner ℝ x u) := continuous_id.inner continuous_const
  obtain ⟨x, hxC, hxmax⟩ := hC.exists_isMaxOn hCne hcont.continuousOn
  refine ⟨x, hxC, le_antisymm ?_ ?_⟩
  · exact le_csSup (supportFn_bddAbove hC u) (mem_image_of_mem _ hxC)
  · refine csSup_le (hCne.image _) ?_
    rintro _ ⟨y, hyC, rfl⟩
    exact hxmax hyC

theorem inner_le_supportFn {C : Set R3} (hC : IsCompact C) {x : R3} (hx : x ∈ C) (u : R3) :
    inner ℝ x u ≤ supportFn C u :=
  le_csSup (supportFn_bddAbove hC u) (mem_image_of_mem _ hx)

theorem supportFn_le_iff {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) (u : R3) (c : ℝ) :
    supportFn C u ≤ c ↔ ∀ x ∈ C, inner ℝ x u ≤ c := by
  constructor
  · intro h x hx
    exact (inner_le_supportFn hC hx u).trans h
  · intro h
    refine csSup_le (hCne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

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

-- The support of (K − K)/2 in direction u is half the width in that direction.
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

theorem eq_of_supportFn_eq {C₁ C₂ : Set R3}
    (hC₁ : IsCompact C₁) (hC₁ne : C₁.Nonempty) (hC₁conv : Convex ℝ C₁)
    (hC₂ : IsCompact C₂) (hC₂ne : C₂.Nonempty) (hC₂conv : Convex ℝ C₂)
    (heq : ∀ u : R3, supportFn C₁ u = supportFn C₂ u) :
    C₁ = C₂ :=
  subset_antisymm
    (subset_of_supportFn_le hC₁ hC₂ hC₂ne hC₂conv fun u => (heq u).le)
    (subset_of_supportFn_le hC₂ hC₁ hC₁ne hC₁conv fun u => (heq u).ge)

end
end Hadwiger3D
end

/- 4. Variation of a curve in the gauge of a convex body -/

section
open Set Metric Filter
open scoped ENNReal Topology
namespace Hadwiger3D
noncomputable section

theorem curveVar_sum_le (C : Set R3) (γ : ℝ → R3) {a b : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} (ht : Monotone t) (htab : ∀ i, t i ∈ Set.Icc a b) :
    ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤ curveVar C γ a b :=
  le_iSup_of_le n <| le_iSup_of_le t <| le_iSup_of_le ht <| le_iSup_of_le htab le_rfl

theorem curveVar_le_iff (C : Set R3) (γ : ℝ → R3) (a b : ℝ) (M : ℝ≥0∞) :
    curveVar C γ a b ≤ M ↔
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), Monotone t → (∀ i, t i ∈ Set.Icc a b) →
        ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤ M := by
  simp only [curveVar, iSup_le_iff]

theorem curveVar_mono_subinterval (C : Set R3) (γ : ℝ → R3) {a a' b' b : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) :
    curveVar C γ a' b' ≤ curveVar C γ a b := by
  rw [curveVar_le_iff]
  intro n t ht htab
  exact curveVar_sum_le C γ ht fun i => ⟨ha.trans (htab i).1, (htab i).2.trans hb⟩

structure VarPartition (a b : ℝ) where
  n : ℕ
  t : Fin (n + 1) → ℝ
  mono : Monotone t
  mem : ∀ i, t i ∈ Set.Icc a b

noncomputable def VarPartition.sum (C : Set R3) (γ : ℝ → R3) {a b : ℝ}
    (p : VarPartition a b) : ℝ≥0∞ :=
  ∑ i : Fin p.n, ENNReal.ofReal (gauge C (γ (p.t i.succ) - γ (p.t i.castSucc)))

lemma curveVar_eq_iSup_partition (C : Set R3) (γ : ℝ → R3) (a b : ℝ) :
    curveVar C γ a b = ⨆ p : VarPartition a b, p.sum C γ := by
  apply le_antisymm
  · rw [curveVar_le_iff]
    intro n t ht htab
    exact le_iSup (fun p : VarPartition a b => p.sum C γ) ⟨n, t, ht, htab⟩
  · exact iSup_le fun p => curveVar_sum_le C γ p.mono p.mem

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

-- For each fixed partition, the sum of the chord lengths is continuous under pointwise
-- convergence. Take the supremum afterwards.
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

-- Translate by minus the midpoint of the two endpoints. For a point x on the arc the new
-- vector is half the sum of the two vectors from the endpoints to x. The partition through
-- x bounds the sum of their gauges by the variation. Strict inequality puts the whole
-- translated arc in the interior.
theorem illuminate_short_curve {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {γ : ℝ → R3} {a b : ℝ} (hab : a < b)
    (hγ_fr : ∀ θ ∈ Icc a b, γ θ ∈ frontier K) (hlen : curveVar K γ a b < 2) :
    ∃ u : R3, ∀ θ ∈ Icc a b, Illuminates K u (γ θ) := by
  let u := -(1/2:ℝ) • (γ a + γ b)
  have hu : ∀ θ ∈ Icc a b, γ θ + u ∈ interior K := by
    intro θ hθ
    let t : Fin 3 → ℝ := ![a, θ, b]
    have ht : Monotone t := Fin.monotone_iff_le_succ.mpr (by
      intro i; fin_cases i; exact hθ.1; exact hθ.2)
    have ht' : ∀ i, t i ∈ Icc a b := by
      intro i; fin_cases i; exact ⟨le_rfl, hab.le⟩; exact hθ; exact ⟨hab.le, le_rfl⟩
    have hsum := lt_of_le_of_lt (curveVar_sum_le K γ ht ht') hlen
    rw [Fin.sum_univ_two] at hsum
    change ENNReal.ofReal (gauge K (γ θ - γ a)) + ENNReal.ofReal (gauge K (γ b - γ θ)) < 2 at hsum
    rw [← ENNReal.ofReal_add (gauge_nonneg _) (gauge_nonneg _)] at hsum
    replace hsum := hsum.trans_eq (show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num)
    have h := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 2)).mp hsum
    rw [mem_interior_iff_gauge_lt_one hK h0, show γ θ + u =
      (1/2:ℝ) • ((γ θ - γ a) + -(γ b - γ θ)) by dsimp [u]; module,
      convexBody_gauge_smul_of_nonneg K (by norm_num : (0:ℝ) ≤ 1/2)]
    have hadd := convexBody_gauge_add_le hK h0 (γ θ - γ a) (-(γ b - γ θ))
    rw [gauge_neg_of_symm hsymm] at hadd
    linarith
  have hn : u ≠ 0 := by
    intro he
    exact (hγ_fr a ⟨le_rfl, hab.le⟩).2 (by simpa [he] using hu a ⟨le_rfl, hab.le⟩)
  exact ⟨u, fun θ hθ => ⟨hn, 1, zero_lt_one, by simpa using hu θ hθ⟩⟩

end
end Hadwiger3D
end

/- 5. Polar description of illumination -/

section
open Set Metric Filter Finset
open scoped Topology Pointwise
namespace Hadwiger3D
namespace Lassak
noncomputable section

def polarBody (K : Set R3) : Set R3 :=
  {y : R3 | ∀ x ∈ K, inner ℝ y x ≤ 1}

-- The supporting functionals at x, scaled so that their value at x is one.
def activeFace (K : Set R3) (x : R3) : Set R3 :=
  {y : R3 | y ∈ polarBody K ∧ inner ℝ y x = 1}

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

-- A direction points strictly inward exactly when all active functionals take strictly
-- negative values on it.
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

-- A single direction illuminates a compact set of frontier points precisely when the
-- active functionals can be strictly separated from zero.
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

/- 6. Invariance of the probability measure on the sphere -/

section
open Set Metric MeasureTheory
open scoped ENNReal Topology Pointwise
namespace Hadwiger3D
noncomputable section

def stdBasisVec (i : Fin 3) : R3 :=
  EuclideanSpace.single i (1 : ℝ)

lemma norm_stdBasisVec (i : Fin 3) : ‖stdBasisVec i‖ = 1 := by
  simp [stdBasisVec]

lemma inner_stdBasisVec (i : Fin 3) (x : R3) : inner ℝ (stdBasisVec i) x = x i := by
  simp [stdBasisVec, EuclideanSpace.inner_single_left]

lemma inner_stdBasisVec_right (x : R3) (i : Fin 3) : inner ℝ x (stdBasisVec i) = x i := by
  simp [stdBasisVec, EuclideanSpace.inner_single_right]

def sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) : S2 → S2 :=
  fun u => ⟨Q u.1, by simp [mem_sphere_zero_iff_norm.mp u.2]⟩

@[simp] lemma sphereMap_coe (Q : R3 ≃ₗᵢ[ℝ] R3) (u : S2) : (sphereMap Q u : R3) = Q u.1 := rfl

lemma continuous_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) : Continuous (sphereMap Q) :=
  Continuous.subtype_mk (Q.continuous.comp continuous_subtype_val) _

def sphereHomeomorph (Q : R3 ≃ₗᵢ[ℝ] R3) : S2 ≃ₜ S2 where
  toFun := sphereMap Q
  invFun := sphereMap Q.symm
  left_inv u := Subtype.ext (Q.symm_apply_apply u.1)
  right_inv u := Subtype.ext (Q.apply_symm_apply u.1)
  continuous_toFun := continuous_sphereMap Q
  continuous_invFun := continuous_sphereMap Q.symm

def sphereMeasurableEquiv (Q : R3 ≃ₗᵢ[ℝ] R3) : S2 ≃ᵐ S2 :=
  (sphereHomeomorph Q).toMeasurableEquiv

@[simp] lemma coe_sphereMeasurableEquiv (Q : R3 ≃ₗᵢ[ℝ] R3) :
    ⇑(sphereMeasurableEquiv Q) = sphereMap Q := rfl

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

theorem sphereMap_measurePreserving (Q : R3 ≃ₗᵢ[ℝ] R3) :
    MeasurePreserving (sphereMap Q) σSphere σSphere := by
  refine ⟨(continuous_sphereMap Q).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_sphereMap Q).measurable hs]
  simp only [σSphere, Measure.smul_apply, smul_eq_mul]
  rw [toSphere_preimage_sphereMap Q hs]

theorem integral_comp_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) (g : S2 → ℝ) :
    ∫ u : S2, g (sphereMap Q u) ∂σSphere = ∫ u : S2, g u ∂σSphere :=
  (sphereMap_measurePreserving Q).integral_comp
    (sphereMeasurableEquiv Q).measurableEmbedding g

-- The cone over a great circle is contained in a proper linear subspace.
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

def linearIsometryEquivOfPerpPair {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) : R3 ≃ₗᵢ[ℝ] R3 :=
  linearIsometryEquivOfOrthonormal (orthonormal_triple_of_perp hw h)

lemma linearIsometryEquivOfPerpPair_e2 {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) :
    linearIsometryEquivOfPerpPair hw h (stdBasisVec 2) = w := by
  simpa [linearIsometryEquivOfPerpPair] using
    linearIsometryEquivOfOrthonormal_apply (orthonormal_triple_of_perp hw h) 2

lemma exists_linearIsometryEquiv_e2 {u₀ : R3} (hu : ‖u₀‖ = 1) :
    ∃ Q : R3 ≃ₗᵢ[ℝ] R3, Q (stdBasisVec 2) = u₀ := by
  obtain ⟨e1, e2, h⟩ := exists_orthonormalPair_in_perp hu
  exact ⟨linearIsometryEquivOfPerpPair hu h, linearIsometryEquivOfPerpPair_e2 hu h⟩

end
end Hadwiger3D
end

/- 7. Averaging with a second, independent point on the sphere -/

section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology Pointwise
namespace Hadwiger3D
noncomputable section

abbrev Duo := S2 × S2

abbrev μD : Measure Duo := σSphere.prod σSphere

-- For z = (w,v) project v onto the plane perpendicular to w. Keeping its length makes this
-- a continuous function even at the poles.
def sight (z : Duo) : R3 :=
  z.2.1 - inner ℝ z.1.1 z.2.1 • z.1.1

lemma sight_cont : Continuous sight := by
  unfold sight
  fun_prop

lemma sight_perp (z : Duo) : sight z ∈ Perp z.1.1 := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  rw [sight, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp z.1.2, one_pow, mul_one, sub_self]

-- Every unit vector is in the image. This lets us turn equality of continuous functions
-- almost everywhere into equality on the sphere.
lemma sight_hits (v : S2) : ∃ z : Duo, sight z = v.1 := by
  obtain ⟨w, _, hw, _⟩ := exists_orthonormalPair_in_perp (mem_sphere_zero_iff_norm.mp v.2)
  refine ⟨(⟨w.1, mem_sphere_zero_iff_norm.mpr hw⟩, v), ?_⟩
  have h : inner ℝ w.1 v.1 = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
  simp [sight, h]

def turn (Q : R3 ≃ₗᵢ[ℝ] R3) : Duo → Duo := Prod.map (sphereMap Q) (sphereMap Q)

lemma sight_turn (Q : R3 ≃ₗᵢ[ℝ] R3) (z : Duo) : sight (turn Q z) = Q (sight z) := by
  simp [sight, turn, Q.inner_map_map]

lemma integral_turn (Q : R3 ≃ₗᵢ[ℝ] R3) (f : Duo → ℝ) :
    ∫ z, f (turn Q z) ∂μD = ∫ z, f z ∂μD :=
  ((sphereMap_measurePreserving Q).prod (sphereMap_measurePreserving Q)).integral_comp
    ((sphereMeasurableEquiv Q).prodCongr (sphereMeasurableEquiv Q)).measurableEmbedding f

-- The expected absolute component of the random projected vector along one fixed unit
-- axis. Its numerical value cancels from the proof.
def avgCos : ℝ := ∫ z, |inner ℝ (stdBasisVec 2) (sight z)| ∂μD

lemma sight_unit_integral {d : R3} (hd : ‖d‖ = 1) :
    ∫ z, |inner ℝ d (sight z)| ∂μD = avgCos := by
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e2 hd
  rw [← integral_turn Q (fun z => |inner ℝ d (sight z)|)]
  simp only [← hQ, sight_turn, Q.inner_map_map, avgCos]

-- Construct a rotation through its orthonormal rows so that it fixes the last axis.
lemma planar_rotation {a b : ℝ} (h : a^2 + b^2 = 1) :
    ∃ R : R3 ≃ₗᵢ[ℝ] R3, R (stdBasisVec 2) = stdBasisVec 2 ∧
      ∀ x : R3, R x 0 = a * x 0 - b * x 1 ∧ R x 1 = b * x 0 + a * x 1 := by
  let f : Fin 3 → R3 := ![a • stdBasisVec 0 - b • stdBasisVec 1,
    b • stdBasisVec 0 + a • stdBasisVec 1, stdBasisVec 2]
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    have hb (i j : Fin 3) : inner ℝ (stdBasisVec i) (stdBasisVec j) =
        if i = j then 1 else 0 := by
      rw [inner_stdBasisVec]
      exact PiLp.single_apply 2 ℝ j (1:ℝ) i
    fin_cases i <;> fin_cases j <;>
      dsimp [f] <;> simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, hb] <;> simp +decide <;> nlinarith
  let T := linearIsometryEquivOfOrthonormal hf
  have hT : ∀ i, T (stdBasisVec i) = f i := linearIsometryEquivOfOrthonormal_apply hf
  refine ⟨T.symm, T.symm_apply_eq.mpr (hT 2).symm, fun x => ?_⟩
  have hx (i : Fin 3) : T.symm x i = inner ℝ (f i) x := by
    rw [← inner_stdBasisVec, ← T.inner_map_map, T.apply_symm_apply, hT]
  rw [hx, hx]
  simp [f, inner_add_left, inner_sub_left, real_inner_smul_left, inner_stdBasisVec]

-- In coordinates given by Q, multiply the first two coordinates of x and y as complex
-- numbers. Pair the product with the planar part of n.
def spin (Q : R3 ≃ₗᵢ[ℝ] R3) (n x y : R3) : ℝ :=
  (Q.symm n) 0 * ((Q.symm x) 0 * (Q.symm y) 0 - (Q.symm x) 1 * (Q.symm y) 1) +
  (Q.symm n) 1 * ((Q.symm x) 0 * (Q.symm y) 1 + (Q.symm x) 1 * (Q.symm y) 0)

lemma spin_comm (Q : R3 ≃ₗᵢ[ℝ] R3) (n x y : R3) : spin Q n x y = spin Q n y x := by
  unfold spin
  ring

-- For almost every fixed y, multiplication by its planar component is a rotation about the
-- final axis followed by a positive dilation. One exceptional great circle suffices here.
lemma spin_ae (Q : R3 ≃ₗᵢ[ℝ] R3) :
    ∀ᵐ y : S2 ∂σSphere, ∃ (R : R3 ≃ₗᵢ[ℝ] R3) (r : ℝ), 0 < r ∧
      R (Q (stdBasisVec 2)) = Q (stdBasisVec 2) ∧ ∀ n : R3, inner ℝ n (Q (stdBasisVec 2)) = 0 →
      ∀ x : R3, spin Q n x y.1 = r * inner ℝ n (R x) := by
  have hn : Q (stdBasisVec 0) ≠ 0 := by
    rw [← norm_pos_iff, Q.norm_map, norm_stdBasisVec]
    exact zero_lt_one
  have hy0 : ∀ᵐ y : S2 ∂σSphere, inner ℝ (Q (stdBasisVec 0)) y.1 ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using σSphere_greatCircle_eq_zero hn
  filter_upwards [hy0] with y hy
  rw [← Q.symm.inner_map_map, Q.symm_apply_apply, inner_stdBasisVec] at hy
  let a := Q.symm y.1 0
  let b := Q.symm y.1 1
  let r := Real.sqrt (a^2 + b^2)
  have hp : 0 < a^2 + b^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy) (sq_nonneg b)
  have hr : 0 < r := Real.sqrt_pos_of_pos hp
  have hab : (a/r)^2 + (b/r)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, show r^2 = _ from Real.sq_sqrt hp.le, div_self hp.ne']
  obtain ⟨T, hT, hxy⟩ := planar_rotation hab
  refine ⟨(Q.symm.trans T).trans Q, r, hr, by simp [hT], ?_⟩
  intro n hn x
  rw [← Q.symm.inner_map_map, Q.symm_apply_apply, inner_stdBasisVec_right] at hn
  rw [← Q.symm.inner_map_map n, LinearIsometryEquiv.trans_apply, Q.symm_apply_apply,
    LinearIsometryEquiv.trans_apply, PiLp.inner_apply, Fin.sum_univ_three, hn, (hxy _).1, (hxy _).2]
  simp only [Real.inner_apply, spin]
  change (Q.symm n) 0 * (Q.symm x 0 * a - Q.symm x 1 * b) +
      (Q.symm n) 1 * (Q.symm x 0 * b + Q.symm x 1 * a) = _
  field_simp
  ring

lemma masked_integrable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {g f : X → ℝ}
    (hg : Continuous g) (hf : Continuous f) :
    Integrable (fun x => if g x < 0 then f x else 0) μ := by
  have hm : MeasurableSet {x | g x < 0} := (isOpen_lt hg continuous_const).measurableSet
  rw [show (fun x => if g x < 0 then f x else 0) = {x | g x < 0}.indicator f by
    funext x; by_cases h : g x < 0 <;> simp [h]]
  exact
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := μ)).indicator hm

lemma sight_integral (d : R3) :
    ∫ z, |inner ℝ d (sight z)| ∂μD = ‖d‖ * avgCos := by
  by_cases h : d = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  have hn : ‖‖d‖⁻¹ • d‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne']
  rw [← sight_unit_integral hn, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [real_inner_smul_left, abs_mul, abs_of_pos (by positivity : 0 < ‖d‖⁻¹), mul_inv_cancel_left₀ hp.ne']

-- The edge direction d is perpendicular to both facet normals n and m. A viewing direction
-- sees the edge when it gives the two normals opposite signs. Average that test after
-- multiplying the horizontal coordinates by those of an independent y. For fixed y the
-- simultaneous rotation of both points preserves the absolute component along d. In the
-- reverse order, commutativity of multiplication gives the ordinary probability of the
-- test, independent of the component. Fubini identifies the two answers.
lemma wedge_mean (d n m : R3) (hd : d ≠ 0)
    (hn : inner ℝ n d = 0) (hm : inner ℝ m d = 0) :
    (∫ z : Duo, if inner ℝ n z.1.1 * inner ℝ m z.1.1 < 0 then |inner ℝ d (sight z)| else 0 ∂μD) =
      (∫ w : S2, if inner ℝ n w.1 * inner ℝ m w.1 < 0 then (1:ℝ) else 0 ∂σSphere) *
        (‖d‖ * avgCos) := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  have hp := norm_pos_iff.mpr hd
  have hunit : ‖‖d‖⁻¹ • d‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne']
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e2 hunit
  let W (x : S2) : ℝ := inner ℝ n x.1 * inner ℝ m x.1
  let V (x y : S2) : ℝ := spin Q n x.1 y.1 * spin Q m x.1 y.1
  let A (z : Duo) := |inner ℝ d (sight z)|
  have hrot : ∀ᵐ y : S2 ∂σSphere, ∃ R : R3 ≃ₗᵢ[ℝ] R3, R d = d ∧
      ∀ x : S2, V x y < 0 ↔ W (sphereMap R x) < 0 := by
    filter_upwards [spin_ae Q] with y hy
    obtain ⟨R, r, hr, hR, hspin⟩ := hy
    have hRd : R d = d := by
      have he : ‖d‖ • Q (stdBasisVec 2) = d := by rw [hQ, smul_inv_smul₀ hp.ne']
      calc R d = R (‖d‖ • Q (stdBasisVec 2)) := congrArg R he.symm
        _ = d := by rw [map_smul, hR, he]
    refine ⟨R, hRd, fun x => ?_⟩
    dsimp only [V, W, sphereMap_coe]
    rw [hspin n (by rw [hQ, real_inner_smul_right, hn, mul_zero]),
      hspin m (by rw [hQ, real_inner_smul_right, hm, mul_zero]), mul_mul_mul_comm]
    have ht : r * r * W (sphereMap R x) < r * r * 0 ↔ W (sphereMap R x) < 0 :=
      mul_lt_mul_iff_of_pos_left (mul_pos hr hr)
    rw [mul_zero] at ht
    exact ht
  let F (p : Duo × S2) := if V p.1.1 p.2 < 0 then A p.1 else 0
  have hF : Integrable F (μD.prod σSphere) := by
    apply masked_integrable
    · unfold V spin
      fun_prop
    · exact ((continuous_const.inner sight_cont).abs).comp continuous_fst
  let B (z : Duo) : ℝ := if W z.1 < 0 then A z else 0
  let C (x : S2) : ℝ := if W x < 0 then 1 else 0
  change (∫ z, B z ∂μD) = (∫ x, C x ∂σSphere) * (‖d‖ * avgCos)
  calc
    _ = ∫ p, F p ∂μD.prod σSphere := by
      rw [integral_prod_symm _ hF]
      have h : ∀ᵐ y ∂σSphere, (∫ z, F (z, y) ∂μD) = ∫ z, B z ∂μD := by
        filter_upwards [hrot] with y hy
        obtain ⟨R, hdR, h⟩ := hy
        rw [← integral_turn R B]
        apply integral_congr_ae
        filter_upwards with z
        have hA : A (turn R z) = A z := by
          unfold A
          rw [sight_turn, ← R.inner_map_map d (sight z), hdR]
        change (if V z.1 y < 0 then A z else 0) =
          if W (sphereMap R z.1) < 0 then A (turn R z) else 0
        simp only [h, hA]
      rw [integral_congr_ae h]
      simp
    _ = _ := by
      rw [integral_prod _ hF, ← sight_integral, ← integral_const_mul]
      apply integral_congr_ae
      have hrot' : ∀ᵐ z ∂μD, ∃ R : R3 ≃ₗᵢ[ℝ] R3, R d = d ∧
          ∀ x : S2, V x z.1 < 0 ↔ W (sphereMap R x) < 0 :=
        Measure.quasiMeasurePreserving_fst.ae hrot
      filter_upwards [hrot'] with z hz
      obtain ⟨R, _, h⟩ := hz
      rw [← integral_comp_sphereMap R C, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      have he : V z.1 y = V y z.1 := by unfold V; rw [spin_comm Q n, spin_comm Q m]
      change (if V z.1 y < 0 then A z else 0) = C (sphereMap R y) * A z
      simp only [he, h, C, ite_mul, one_mul, zero_mul]

end
end Hadwiger3D
end

/- 8. Convexity in a projection plane -/

section
open Set Metric Topology
open scoped Pointwise
namespace Hadwiger3D.SegmentFreeAux
noncomputable section
section NormedHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma convex_interior_segment_mem {C : Set E} (hconv : Convex ℝ C)
    {p x : E} (hp : p ∈ interior C) (hx : x ∈ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior C := by
  exact hconv.combo_self_interior_mem_interior hx hp (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

lemma frontier_eq_diff_interior_of_isClosed {X : Type*} [TopologicalSpace X] {C : Set X}
    (hclosed : IsClosed C) : frontier C = C \ interior C := by
  rw [frontier, hclosed.closure_eq]

lemma gauge_pos_of_ne_zero {C : Set E} (hcomp : IsCompact C) (h0 : (0 : E) ∈ interior C)
    {x : E} (hx : x ≠ 0) : 0 < gauge C x := by
  exact (gauge_pos (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)) (hcomp.isVonNBounded ℝ)).mpr hx

lemma gauge_continuous_of_zero_mem_interior {C : Set E} (hconv : Convex ℝ C)
    (h0 : (0 : E) ∈ interior C) : Continuous (gauge C) := by
  exact continuous_gauge hconv (mem_interior_iff_mem_nhds.mp h0)

lemma mem_frontier_iff_gauge_eq_one {C : Set E} (_hclosed : IsClosed C) (hconv : Convex ℝ C)
    (h0 : (0 : E) ∈ interior C) (x : E) : x ∈ frontier C ↔ gauge C x = 1 := by
  exact (gauge_eq_one_iff_mem_frontier hconv (mem_interior_iff_mem_nhds.mp h0)).symm

lemma gauge_inv_smul_mem_frontier {C : Set E} (hcomp : IsCompact C) (hconv : Convex ℝ C)
    (h0 : (0 : E) ∈ interior C) {u : E} (hu : u ≠ 0) :
    (gauge C u)⁻¹ • u ∈ frontier C := by
  have hpos : 0 < gauge C u := gauge_pos_of_ne_zero hcomp h0 hu
  rw [mem_frontier_iff_gauge_eq_one hcomp.isClosed hconv h0,
    gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul, inv_mul_cancel₀ hpos.ne']

end NormedHelpers
section R3Helpers

lemma exists_supporting_normal_of_frontier {K : Set R3} (hK : IsConvexBody K)
    {x₀ : R3} (hx₀ : x₀ ∈ frontier K) :
    ∃ n : S2, ∀ x ∈ K, inner ℝ n.1 x ≤ inner ℝ n.1 x₀ := by
  obtain ⟨n, hn, hs⟩ := exists_supporting_normal hK hx₀
  exact ⟨⟨n, mem_sphere_zero_iff_norm.mpr hn⟩, hs⟩

end R3Helpers

end
end Hadwiger3D.SegmentFreeAux
end

/- 9. Lifting the projected boundary and illuminating its complement -/

section
open Set Metric Topology
namespace Hadwiger3D
open SegmentFreeAux
noncomputable section
section PiWBasics
namespace SegmentFreeAux

lemma piW_self (w : R3) : piW w w = 0 := by
  apply Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
  intro x hx
  rw [real_inner_comm]
  exact hx w (Submodule.subset_span (mem_singleton w))

lemma piW_of_mem_perp {w : R3} (z : Perp w) : piW w (z : R3) = z :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z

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

lemma isOpen_piW_image (w : R3) {U : Set R3} (hU : IsOpen U) : IsOpen (piW w '' U) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨p, hpU, rfl⟩
  rcases Metric.isOpen_iff.mp hU p hpU with ⟨r, hr, hball⟩
  exact ⟨r, hr, (ball_subset_piW_image_ball w p).trans (image_mono hball)⟩

end SegmentFreeAux

end PiWBasics
section Lemma41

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

-- A point projecting into the planar interior has an interior point in its fibre, so one
-- of the two viewing directions illuminates it.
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

-- Two distinct lifts of a projected boundary point would give a forbidden boundary
-- segment.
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

theorem exists_orthonormalPair_perp (w : S2) :
    ∃ e1 e2 : Perp w.1, IsOrthonormalPair e1 e2 := by
  exact exists_orthonormalPair_in_perp (mem_sphere_zero_iff_norm.mp w.2)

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

/- 10. Boundary segments have a null set of directions -/

section
open Set MeasureTheory Metric Filter
open scoped Pointwise Topology
namespace Hadwiger3D
noncomputable section

-- An injective parameter on T with a quadratic inverse modulus makes T a critical image.
-- The derivative of the inverse within the parameter set is zero at every point, even when
-- the set is not an interval.
lemma quadratic_null {T : Set ℝ} (v : T → ℝ)
    (h : ∀ x y : T, (x : ℝ) - y ≤ (v x - v y)^2) : volume T = 0 := by
  classical
  rcases T.eq_empty_or_nonempty with hT | hT
  · simp [hT]
  have := hT.to_subtype
  have hi : Function.Injective v := by
    intro x y he
    apply Subtype.ext
    have h1 := h x y
    have h2 := h y x
    rw [he] at h1 h2
    linarith
  let f : ℝ → ℝ := fun t => (Function.invFun v t : T)
  have hf : ∀ x : T, f (v x) = x :=
    fun x => congrArg Subtype.val (Function.leftInverse_invFun hi x)
  have hd : ∀ x ∈ range v, HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℝ) (range v) x := by
    rintro _ ⟨x,rfl⟩
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (v x) hc)]
      with t ht hd
    obtain ⟨y,rfl⟩ := ht
    simp only [zero_apply, sub_zero, hf, Real.norm_eq_abs]
    rw [mem_ball, Real.dist_eq] at hd
    calc |(y : ℝ) - x| ≤ (v y - v x)^2 := abs_le.mpr ⟨by linarith [h x y], h y x⟩
      _ ≤ c * |v y-v x| := by
        simpa [sq_abs,← sq] using mul_le_mul_of_nonneg_right hd.le (abs_nonneg (v y-v x))
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) volume hd ?_)
  · intro u hu
    exact ⟨v ⟨u,hu⟩, mem_range_self _, hf ⟨u,hu⟩⟩
  · intro _ _
    change LinearMap.det (0 : ℝ →ₗ[ℝ] ℝ) = 0
    simp

-- Maximality of the linear functional with coefficients c and p on two coordinates of a
-- slice.
def topAt (A : Set R3) (i j : Fin 3) (c p : ℝ) (x : R3) : Prop :=
  x ∈ A ∧ ∀ z ∈ A, c * z i + p * z j ≤ c * x i + p * x j

-- Fix the j-coordinate displacement u between supporting points in two parallel slices,
-- and collect the possible signed i-coordinate displacements.
def jumps (A B : Set R3) (i j : Fin 3) (c u : ℝ) : Set ℝ :=
  {t | ∃ (p : ℝ) (x y : R3), topAt A i j c p x ∧ topAt B i j c p y ∧
    y j - x j = u ∧ c * (y i - x i) = t}

-- Choose witnesses for each displacement. Comparing their support inequalities in opposite
-- orders in the two slices bounds the change of displacement by the square of the change
-- in p + xⱼ. This works with flat faces as well as unique support points.
lemma jumps_null (A B : Set R3) (i j : Fin 3) (c u : ℝ) :
    volume (jumps A B i j c u) = 0 := by
  let T := jumps A B i j c u
  have h : ∀ t : T, ∃ (p : ℝ) (x y : R3), topAt A i j c p x ∧ topAt B i j c p y ∧
      y j - x j = u ∧ c * (y i - x i) = t := fun t => t.2
  choose p x y hx hy hj hi using h
  refine quadratic_null (T := T) (fun t => p t + x t j) ?_
  intro a b
  have h1 := (hx a).2 _ (hx b).1
  have h2 := (hy b).2 _ (hy a).1
  rw [show y a j = u + x a j by linarith [hj a],
    show y b j = u + x b j by linarith [hj b]] at h2
  linarith only [h1,h2,hi a,hi b,sq_nonneg (p a - p b - (x a j - x b j)),
    sq_nonneg (p a - p b + (x a j - x b j))]

def cones (A B : Set R3) (i j : Fin 3) (c : ℝ) : Set R3 :=
  (fun z : (ℝ × ℝ) × R3 × R3 => z.1.2 • (z.2.2 - z.2.1)) ''
    {z | topAt A i j c z.1.1 z.2.1 ∧ topAt B i j c z.1.1 z.2.2}

-- The support conditions define a closed set in a finite-dimensional space. Its continuous
-- image is a countable union of compact sets.
lemma cones_meas {A B : Set R3} (hA : IsClosed A) (hB : IsClosed B)
    (i j : Fin 3) (c : ℝ) : MeasurableSet (cones A B i j c) := by
  have ht : ∀ (D : Set R3), IsClosed D → ∀ x : ((ℝ × ℝ) × R3 × R3) → R3,
      Continuous x → IsClosed {z | topAt D i j c z.1.1 (x z)} := by
    intro D hD x h
    unfold topAt
    simp only [ofPred_and, ofPred_forall]
    exact (hD.preimage h).inter (isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop))
  have hs : IsSigmaCompact (cones A B i j c) := by
    apply IsSigmaCompact.image (by fun_prop)
    exact isSigmaCompact_univ.of_isClosed_subset
      ((ht A hA (fun z => z.2.1) (by fun_prop)).inter
        (ht B hB (fun z => z.2.2) (by fun_prop))) (subset_univ _)
  obtain ⟨V,hV,he⟩ := hs
  rw [← he]
  exact MeasurableSet.iUnion (fun n => (hV n).measurableSet)

-- In a fibre with all coordinates except i fixed, the height determines the dilation
-- factor. For nonzero dilation the j-coordinate then fixes u. This fibre is contained in a
-- rescaling of a null set of jumps together with zero.
lemma cones_null {A B : Set R3} (hA : IsClosed A) (hB : IsClosed B)
    {a b : ℝ} (ha : ∀ x ∈ A, x 2 = a) (hb : ∀ y ∈ B, y 2 = b) (hab : a < b)
    {i j : Fin 3} (hj : j ≠ i) (hi : (2 : Fin 3) ≠ i) {c : ℝ} (hc : c ≠ 0) :
    volume (cones A B i j c) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  let f := (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) ∘ e.symm
  have hf : MeasurePreserving f ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).comp
      (MeasurePreserving.symm e (volume_preserving_piFinSuccAbove _ i))
  have hm := cones_meas hA hB i j c
  rw [← hf.measure_preimage hm.nullMeasurableSet, Measure.prod_apply_symm (hf.measurable hm)]
  suffices H : ∀ v : Fin 2 → ℝ, volume {r : ℝ | f (r,v) ∈ cones A B i j c} = 0 by
    simp only [show (fun v : Fin 2 → ℝ =>
      volume ((fun x : ℝ => (x,v)) ⁻¹' (f ⁻¹' cones A B i j c))) = fun _ => 0 from funext H,
      lintegral_zero]
  intro v
  have hfi : ∀ r : ℝ, f (r,v) i = r := fun r =>
    Fin.insertNth_apply_same (α := fun _ => ℝ) i r v
  have hfj : ∀ (k : Fin 3), k ≠ i → ∀ r : ℝ, f (r,v) k = f (0,v) k := by
    intro k hk r
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
    exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i r v l).trans
      (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i 0 v l).symm
  let d := f (0,v) 2 / (b-a)
  have hd : volume ((d / c) • jumps A B i j c (f (0,v) j / d)) = 0 := by
    rw [Measure.addHaar_smul, jumps_null, mul_zero]
  refine measure_mono_null ?_ (measure_union_null (measure_singleton (0 : ℝ)) hd)
  rintro r ⟨⟨⟨p,t⟩,x,y⟩, ⟨hx,hy⟩, he⟩
  change t • (y - x) = f (r,v) at he
  have eq (k : Fin 3) : t * (y k - x k) = f (r,v) k := congrArg (fun z : R3 => z k) he
  have e2 := eq 2
  rw [hfj 2 hi,hb y hy.1,ha x hx.1] at e2
  have et : t = d := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mpr e2
  have ei := eq i
  rw [hfi] at ei
  by_cases ht : t = 0
  · exact Or.inl (show r = 0 by rw [← ei,ht,zero_mul])
  have ej := eq j
  rw [hfj j hj] at ej
  refine Or.inr ⟨c * (y i - x i), ⟨p,x,y,hx,hy,?_,rfl⟩, ?_⟩
  · rw [← et, ← ej, mul_div_cancel_left₀ _ ht]
  · change d / c * (c * (y i - x i)) = r
    rw [← et, ← ei]
    field_simp

def slice (K : Set R3) (a : ℚ) := {x ∈ K | x 2 = a}

def bad (K : Set R3) (a b : ℚ) (i j : Fin 3) (s : Bool) : Set S2 :=
  Subtype.val ⁻¹' cones (slice K a) (slice K b) i j (if s then 1 else -1)

lemma bad_null {K : Set R3} (hK : IsCompact K) {a b : ℚ} (hab : a < b)
    {i j : Fin 3} (hj : j ≠ i) (hi : (2 : Fin 3) ≠ i) (s : Bool) :
    σSphere (bad K a b i j s) = 0 := by
  let c : ℝ := if s then 1 else -1
  let C := cones (slice K a) (slice K b) i j c
  have hA : ∀ q : ℚ, IsClosed (slice K q) := fun _ =>
    hK.isClosed.inter (isClosed_eq (by fun_prop) continuous_const)
  have hm : MeasurableSet (bad K a b i j s) :=
    measurable_subtype_coe (cones_meas (hA a) (hA b) i j c)
  have hn : volume C = 0 :=
    cones_null (hA a) (hA b) (fun _ h => h.2) (fun _ h => h.2)
      (by exact_mod_cast hab) hj hi (by simp [c]; split <;> norm_num)
  have hs : Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' bad K a b i j s) ⊆ C := by
    rintro _ ⟨r,_,_,⟨w,hw,rfl⟩,rfl⟩
    change w.val ∈ C at hw
    obtain ⟨⟨⟨p,t⟩,x,y⟩, h, he⟩ := hw
    refine ⟨((p,r*t),x,y), h, ?_⟩
    change (r*t) • (y-x) = r • w.val
    rw [mul_smul, show t • (y-x) = w.val from he]
  rw [σSphere,Measure.smul_apply,smul_eq_mul,Measure.toSphere_apply' _ hm,
    measure_mono_null hs hn,mul_zero,mul_zero]

lemma rational_pair {x y : R3} (h : x 2 ≠ y 2) :
    ∃ (a b : ℚ) (z v : R3), a < b ∧ z ∈ segment ℝ x y ∧ v ∈ segment ℝ x y ∧
      z 2 = a ∧ v 2 = b := by
  have H : Icc (min (x 2) (y 2)) (max (x 2) (y 2)) ⊆
      (fun z : R3 => z 2) '' segment ℝ x y := by
    have ht := (convex_segment (𝕜 := ℝ) x y).isPreconnected
    have hc : ContinuousOn (fun z : R3 => z 2) (segment ℝ x y) :=
      (PiLp.continuous_apply 2 _ 2).continuousOn
    rcases le_total (x 2) (y 2) with he | he
    · rw [min_eq_left he,max_eq_right he]
      exact ht.intermediate_value (left_mem_segment ..) (right_mem_segment ..) hc
    · rw [min_eq_right he,max_eq_left he]
      exact ht.intermediate_value (right_mem_segment ..) (left_mem_segment ..) hc
  obtain ⟨a,ha,hb⟩ := exists_rat_btwn (min_lt_max.mpr h)
  obtain ⟨b,hc,hd⟩ := exists_rat_btwn hb
  obtain ⟨z,hz,hza⟩ := H ⟨ha.le,hb.le⟩
  obtain ⟨v,hv,hvb⟩ := H ⟨(ha.trans hc).le,hd.le⟩
  exact ⟨a,b,z,v,by exact_mod_cast hc,hz,hv,hza,hvb⟩

lemma select_axes (n : S2) {z v : R3} (h : inner ℝ n.1 z = inner ℝ n.1 v)
    (hne : z 2 ≠ v 2) :
    ∃ i j : Fin 3, j ≠ i ∧ (2 : Fin 3) ≠ i ∧ n.val i ≠ 0 ∧
      ∀ x : R3, inner ℝ n.val x = n.val i * x i + n.val j * x j + n.val 2 * x 2 := by
  have H : ∀ x : R3, inner ℝ n.val x = n.val 0 * x 0 + n.val 1 * x 1 + n.val 2 * x 2 := by
    intro x
    simp only [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply]
  by_cases h0 : n.val 0 = 0
  · refine ⟨1,0,by decide,by decide,?_,fun x => (H x).trans (by ring)⟩
    intro h1
    simp only [H,h0,h1,zero_mul,add_zero,zero_add] at h
    have h2 := (mul_eq_mul_left_iff.mp h).resolve_left hne
    have hz : n.val = 0 := by
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hen := mem_sphere_zero_iff_norm.mp n.2
    simp [hz] at hen
  · exact ⟨0,1,by decide,by decide,h0,H⟩

-- A nonhorizontal boundary segment crosses two rational levels. A supporting plane through
-- its midpoint supports the entire segment. Restrict to the two slices and normalize one
-- horizontal coefficient to ±1. The exceptional directions now lie in countably many null
-- cones and the horizontal great circle.
lemma segmentFree_compl {K : Set R3} (hK : IsConvexBody K) :
    σSphere (segmentFreeSet K)ᶜ = 0 := by
  have hg : σSphere {w : S2 | w.val 2 = 0} = 0 := by
    simpa only [inner_stdBasisVec] using σSphere_greatCircle_eq_zero
      (show stdBasisVec 2 ≠ 0 by intro H; have := norm_stdBasisVec 2; simp [H] at this)
  let B := ⋃ (a : ℚ) (b : ℚ) (_ : a < b) (i : Fin 3) (j : Fin 3) (_ : j ≠ i) (_ : (2 : Fin 3) ≠ i)
    (s : Bool), bad K a b i j s
  have hB : σSphere B = 0 :=
    measure_iUnion_null fun _ => measure_iUnion_null fun _ => measure_iUnion_null fun hab =>
      measure_iUnion_null fun _ => measure_iUnion_null fun _ => measure_iUnion_null fun hj =>
        measure_iUnion_null fun hi => measure_iUnion_null (bad_null hK.1 hab hj hi)
  refine measure_mono_null ?_ (measure_union_null hg hB)
  intro w hw
  by_cases hw2 : w.val 2 = 0
  · exact Or.inl hw2
  right
  simp only [mem_compl_iff,segmentFreeSet,mem_ofPred_eq,IsSegmentFree] at hw
  push Not at hw
  obtain ⟨x,hx,y,hy,hxy,hs,t,he⟩ := hw
  have ht : t ≠ 0 := by
    intro ht
    rw [ht,zero_smul] at he
    exact hxy (sub_eq_zero.mp he).symm
  have h2 : x 2 ≠ y 2 := by
    have hh : y 2 - x 2 = t * w.val 2 := congrArg (fun u : R3 => u 2) he
    exact (sub_ne_zero.mp (hh.trans_ne (mul_ne_zero ht hw2))).symm
  obtain ⟨a,b,z,v,hab,hz,hv,hza,hvb⟩ := rational_pair h2
  have hlt : (a : ℝ) < b := by exact_mod_cast hab
  have hne : z 2 ≠ v 2 := by rw [hza,hvb]; exact hlt.ne
  have hmid : (1/2:ℝ) • x + (1/2:ℝ) • y ∈ segment ℝ x y :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  obtain ⟨n,hn⟩ := SegmentFreeAux.exists_supporting_normal_of_frontier hK (hs hmid)
  simp only [inner_add_right,real_inner_smul_right] at hn
  have hfront : frontier K ⊆ K := hK.1.isClosed.frontier_subset
  have hx' := hn x (hfront hx)
  have hy' := hn y (hfront hy)
  have hsup : ∀ u ∈ segment ℝ x y, ∀ r ∈ K, inner ℝ n.1 r ≤ inner ℝ n.1 u := by
    rintro _ ⟨s,l,_,_,heq,rfl⟩ r hr
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
      show inner ℝ n.1 x = inner ℝ n.1 y by linarith, ← add_mul, heq,one_mul]
    linarith [hn r hr]
  have hnz := le_antisymm (hsup v hv _ (hfront (hs hz))) (hsup z hz _ (hfront (hs hv)))
  obtain ⟨i,j,hj,hi,hni,hdec⟩ := select_axes n hnz hne
  obtain ⟨s,hsign⟩ : ∃ s : Bool, (if s then (1:ℝ) else -1) = n.val i / |n.val i| := by
    rcases lt_or_gt_of_ne hni with h | h
    · exact ⟨false, by simp [abs_of_neg h, div_neg, div_self hni]⟩
    · exact ⟨true, by simp [abs_of_pos h, div_self hni]⟩
  let p := n.val j / |n.val i|
  have htop : ∀ u ∈ segment ℝ x y, ∀ q : ℚ, u 2 = q →
      topAt (slice K q) i j (if s then 1 else -1) p u := by
    intro u hu q hq
    refine ⟨⟨hfront (hs hu),hq⟩, ?_⟩
    rintro r ⟨hr,hrq⟩
    have h := hsup u hu r hr
    rw [hdec,hdec,hrq,hq] at h
    rw [hsign]
    dsimp [p]
    simp only [div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)
  have hline : ∀ u ∈ segment ℝ x y, ∃ d : ℝ, u = x + d • w.val := by
    rintro _ ⟨s,l,_,_,heq,rfl⟩
    refine ⟨l*t,?_⟩
    rw [mul_smul,← he,show s = 1-l by linarith]
    module
  obtain ⟨d,hd⟩ := hline z hz
  obtain ⟨e,he'⟩ := hline v hv
  have hed : e-d ≠ 0 := by
    intro h
    apply hne
    rw [hd,he',sub_eq_zero.mp h]
  simp only [B,mem_iUnion]
  refine ⟨a,b,hab,i,j,hj,hi,s, ((p,(e-d)⁻¹),z,v), ⟨htop z hz a hza,htop v hv b hvb⟩, ?_⟩
  change (e-d)⁻¹ • (v-z) = w.val
  rw [hd,he',add_sub_add_left_eq_sub, ← sub_smul, inv_smul_smul₀ hed]

end
end Hadwiger3D
end

/- 11. Symmetry, planar shadows, and the reach of an illuminable arc -/

section
open Set Metric Filter Finset
open scoped ENNReal Topology Pointwise
namespace Hadwiger3D
namespace Lassak
noncomputable section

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

-- Symmetry forces the span of this shadow to be proper. Choose p of maximal Euclidean norm
-- on it. Its span and the orthogonal line in the plane give the two pairs of directions.
-- Projecting any point off the first line onto it lands strictly between −p and p.
theorem planar_shadow_two_pair_illum {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    (hnot0 : (0 : R3) ∉ interior (convexHull ℝ (shadowBoundary K w.1))) :
    ∃ u₁ u₂ : R3, u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      ∀ x ∈ shadowBoundary K w.1,
        Illuminates K u₁ x ∨ Illuminates K (-u₁) x ∨
        Illuminates K u₂ x ∨ Illuminates K (-u₂) x := by
  let S := shadowBoundary K w.1
  let C := convexHull ℝ S
  have hs := radialShadowCurve_spec hK h0 hw horth
  have hcomp : IsCompact S := by
    unfold S
    rw [← hs.2.1]
    exact isCompact_Icc.image hs.1
  have hne : S.Nonempty := ⟨_, (hs.2.2.1 0).1⟩
  have hneg : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := (show x ∈ radialShadowCurve K w.1 e1 e2 '' Icc 0 (2 * Real.pi)
      from hs.2.1.symm ▸ hx)
    rw [← radialShadowCurve_add_pi hK h0 hsymm hw horth]
    exact (hs.2.2.1 _).1
  have hc := convex_convexHull ℝ S
  have hnegC : C ⊆ -C :=
    convexHull_min (fun x hx => Set.mem_neg.mpr (subset_convexHull ℝ S (hneg x hx))) hc.neg
  let H := vectorSpan ℝ C
  have hproper : H ≠ ⊤ := by
    intro ht
    have hai := (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ R3 R3
      (s := C)).mpr ht
    obtain ⟨x, hx⟩ := hc.interior_nonempty_iff_affineSpan_eq_top.mpr hai
    apply hnot0
    have hx' := hc.combo_interior_closure_mem_interior hx
      (subset_closure (Set.mem_neg.mp (hnegC (interior_subset hx))))
      (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa only [smul_neg, add_neg_cancel] using hx'
  have hH : ∀ x ∈ S, x ∈ H := by
    intro x hx
    have hh := vsub_mem_vectorSpan ℝ (subset_convexHull ℝ S hx)
      (subset_convexHull ℝ S (hneg _ hx))
    have hg := H.smul_mem (1/2:ℝ) hh
    rwa [vsub_eq_sub, sub_neg_eq_add, ← two_smul ℝ x, smul_smul,
      show (1/2:ℝ)*2 = 1 by norm_num, one_smul] at hg
  obtain ⟨p, hp, hmax⟩ := hcomp.exists_isMaxOn hne continuous_norm.continuousOn
  have hp0 : p ≠ 0 := fun he => hp.1.2 (he.symm ▸ h0)
  let W := H ⊓ Perp p
  have hdim : Module.finrank ℝ W ≤ 1 := by
    have hn := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hproper)
    rw [finrank_top, finrank_euclideanSpace_fin] at hn
    have hw' : W < H := lt_of_le_not_ge inf_le_left fun h => hp0 (inner_self_eq_zero.mp
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h (hH _ hp)).2))
    have hlt := Submodule.finrank_lt_finrank_of_lt hw'
    omega
  obtain ⟨u, hu, huW⟩ : ∃ u : R3, u ≠ 0 ∧ ∀ y ∈ W, ∃ c : ℝ, c • u = y := by
    by_cases h : W = ⊥
    · refine ⟨p, hp0, fun y hy => ⟨0, ?_⟩⟩
      rw [h, Submodule.mem_bot] at hy
      exact (zero_smul ℝ p).trans hy.symm
    obtain ⟨d, hd, hdW⟩ := finrank_eq_one_iff'.mp
      (le_antisymm hdim (Submodule.one_le_finrank_iff.mpr h))
    refine ⟨d, fun h' => hd (Subtype.ext h'), fun y hy => ?_⟩
    obtain ⟨c, hc'⟩ := hdW ⟨y, hy⟩
    exact ⟨c, congrArg Subtype.val hc'⟩
  refine ⟨p, u, hp0, hu, ?_⟩
  intro x hx
  have go {d : R3} (hd : d ≠ 0) {s : ℝ} (h : x + s • d ∈ interior K) :
      Illuminates K d x ∨ Illuminates K (-d) x := by
    rcases lt_trichotomy s 0 with hl | rfl | hl
    · exact Or.inr ⟨neg_ne_zero.mpr hd, -s, neg_pos.mpr hl, by simpa using h⟩
    · exact (hx.1.2 (by simpa using h)).elim
    · exact Or.inl ⟨hd, s, hl, h⟩
  let t := inner ℝ p x / inner ℝ p p
  have hpp := real_inner_self_pos.mpr hp0
  have htp : t * inner ℝ p p = inner ℝ p x := div_mul_cancel₀ _ hpp.ne'
  have hqW : t • p - x ∈ W := by
    refine ⟨H.sub_mem (H.smul_mem _ (hH p hp)) (hH x hx), ?_⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_right,
      real_inner_smul_right, htp, sub_self]
  rw [← or_assoc]
  by_cases hq : t • p - x = 0
  · exact Or.inl (go hp0 (s := -t) (by rw [neg_smul, sub_eq_zero.mp hq, add_neg_cancel]; exact h0))
  obtain ⟨c, hc'⟩ := huW _ hqW
  refine Or.inr (go hu (s := c) ?_)
  rw [hc', add_sub_cancel]
  have hxx : inner ℝ x x ≤ inner ℝ p p := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg x) (hmax hx) 2
  have hpos := real_inner_self_pos.mpr hq
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm p x, ← htp] at hpos
  have ht : t ^ 2 < 1 := by
    apply (mul_lt_mul_iff_of_pos_right hpp).mp
    linarith
  have hrad {z : R3} (hz : z ∈ K) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) : a • z ∈ interior K := by
    simpa [sub_sub_cancel] using convex_interior_segment_of_mem hK.convex h0 hz
      (sub_pos.mpr ha') (by linarith)
  have hpK : p ∈ K := hK.isClosed.closure_eq ▸ hp.1.1
  rcases le_total 0 t with h | h
  · exact hrad hpK h (by nlinarith)
  · simpa using hrad ((hsymm _).mp hpK) (neg_nonneg.mpr h) (by nlinarith)

def ArcIllum (K : Set R3) (γ : ℝ → R3) (a b : ℝ) : Prop :=
  ∃ u : R3, ∀ θ ∈ Set.Icc a b, Illuminates K u (γ θ)

-- The supremum of the right endpoints of arcs starting at a that one common direction
-- illuminates.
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

-- The endpoint is excluded because illumination of a compact arc persists on a slightly
-- larger arc.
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

-- If two applications of reach never cross a half turn but three always do, at least one
-- of the three indicated open intervals contains a closed arc with no common illuminating
-- direction.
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

/- 12. Affine changes of coordinates -/

section
open Set Metric
open scoped Topology
namespace Hadwiger3D
namespace John
noncomputable section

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

end
end John

end Hadwiger3D
end

/- 13. Matrices for the ellipsoid problem -/

section
open Set Metric Finset
open scoped Topology
namespace Hadwiger3D
namespace John
noncomputable section

abbrev Mat3 := EuclideanSpace ℝ (Fin 3 × Fin 3)

def toMat (M : Mat3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => M (i, j)

def ofMat (M : Matrix (Fin 3) (Fin 3) ℝ) : Mat3 :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => M p.1 p.2)

def matOne : Mat3 := ofMat 1

def matDet (M : Mat3) : ℝ := (toMat M).det

def matTrace (M : Mat3) : ℝ := (toMat M).trace

def matApply (M : Mat3) : R3 →L[ℝ] R3 :=
  (Matrix.toEuclideanLin (toMat M)).toContinuousLinearMap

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

end
end John

end Hadwiger3D
end

/- 14. John position and the contact decomposition -/

section
open Set Metric Finset Filter
open scoped Topology
namespace Hadwiger3D
open John
noncomputable section

lemma contact_abs_inner_le_one {S' : Set R3}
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

-- A strict separation from the hull of the rank-one contact matrices would give a
-- perturbation increasing the determinant of the inscribed ellipsoid.
lemma one_third_matOne_mem_convexHull_contact {S' : Set R3}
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
    Lassak.isCompact_convexHull_of_isCompact (hC_comp.image continuous_rankOne)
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

-- Maximize the determinant on the compact set of linear maps sending the unit ball into
-- the body, then use the contact points in the resulting coordinates.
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

/- 15. The mean support bound and its equality case -/

section
open Set Metric Finset MeasureTheory
open scoped Topology
namespace Hadwiger3D
open John
noncomputable section

lemma supportFn_zero {C : Set R3} (hCne : C.Nonempty) :
    supportFn C 0 = 0 := by
  unfold supportFn
  have hImg : (fun x : R3 => inner ℝ x (0 : R3)) '' C = {0} := by
    ext r
    simp only [mem_image, inner_zero_right, mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; rcases hCne with ⟨x, hx⟩; exact ⟨x, hx, rfl⟩
  rw [hImg, csSup_singleton]

-- The contact decomposition bounds the support at u by the sum of the weighted absolute
-- components of u along the contact directions. After averaging, the weights sum to three.
-- Equality forces the pointwise bound to be sharp everywhere. Testing it at the contact
-- points forces distinct directions to be orthogonal, and the support function determines
-- the cube.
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
    (h_half : ∀ w : R3, ‖w‖ = 1 → ∫ u : Duo, |inner ℝ w (sight u)| ∂μD = avgCos) :
    Continuous (fun u : Duo => supportFn S' (sight u)) ∧
    (∫ u : Duo, supportFn S' (sight u) ∂μD ≤ 3 * avgCos) ∧
    (∫ u : Duo, supportFn S' (sight u) ∂μD = 3 * avgCos → IsParallelepiped S') := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  have hS'_ne : S'.Nonempty := ⟨0, hB (Metric.mem_closedBall_self zero_le_one)⟩
  have hcont_h : Continuous (fun u : Duo => supportFn S' (sight u)) :=
    (supportFn_continuous hS'.1 hS'_ne).comp sight_cont
  let F : R3 → ℝ := fun u => ∑ s : Fin r, c s * |inner ℝ (v s) u|
  have hcont_F : Continuous (fun u : Duo => F (sight u)) :=
    continuous_finsetSum _ fun s _ =>
      continuous_const.mul
        (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ) sight_cont))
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
  have hint_h : Integrable (fun u : Duo => supportFn S' (sight u)) μD :=
    hcont_h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_term : ∀ s : Fin r, Integrable (fun u : Duo => c s * |inner ℝ (v s) (sight u)|) μD :=
    fun s =>
      (continuous_const.mul
        (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ) sight_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_F : Integrable (fun u : Duo => F (sight u)) μD :=
    hcont_F.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt_F : ∫ u : Duo, F (sight u) ∂μD = 3 * avgCos := by
    dsimp only [F]
    rw [integral_finsetSum _ fun s _ => hint_term s]
    have hterm : ∀ s : Fin r, ∫ u : Duo, c s * |inner ℝ (v s) (sight u)| ∂μD = c s * (avgCos) := by
      intro s
      rw [integral_const_mul, h_half (v s) (hv_norm s)]
    simp_rw [hterm, ← Finset.sum_mul, hc_sum]
  have hle : ∫ u : Duo, supportFn S' (sight u) ∂μD ≤ 3 * avgCos := by
    calc ∫ u : Duo, supportFn S' (sight u) ∂μD
        ≤ ∫ u : Duo, F (sight u) ∂μD := integral_mono hint_h hint_F fun u => hpt (sight u)
      _ = 3 * avgCos := hInt_F
  refine ⟨hcont_h, hle, fun heq_int => ?_⟩
  let g : Duo → ℝ := fun u => F (sight u) - supportFn S' (sight u)
  have hg_cont : Continuous g := hcont_F.sub hcont_h
  have hg_nonneg : 0 ≤ g := fun u => sub_nonneg.mpr (hpt (sight u))
  have hg_int : Integrable g μD := hint_F.sub hint_h
  have hg_int_zero : ∫ u : Duo, g u ∂μD = 0 := by
    dsimp only [g]
    rw [integral_sub hint_F hint_h, hInt_F, heq_int, sub_self]
  have hg_ae : g =ᵐ[μD] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hg_int_zero
  have hg_zero : g = 0 :=
    (Continuous.ae_eq_iff_eq μD hg_cont continuous_const).mp hg_ae
  have hEq_S2 : ∀ u : S2, supportFn S' u.1 = F u.1 := fun u => by
    obtain ⟨z, hz⟩ := sight_hits u
    have h0 : g z = 0 := congr_fun hg_zero z
    dsimp only [g] at h0
    rw [hz] at h0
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
    exact eq_of_supportFn_eq hS'.1 hS'_ne hS'.2.1 hcompQ hneQ hconvQ hSupp_eq
  refine ⟨Q, 0, ?_⟩
  simpa using hS'_eq

end
end Hadwiger3D
end

/- 16. Outer approximation by irredundant systems of half-spaces -/

section
open Set Metric
open scoped Topology
namespace Hadwiger3D
noncomputable section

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

lemma IrredundantPolytope.zero_mem_interior (P : IrredundantPolytope) :
    (0 : R3) ∈ interior P.carrier := by
  rw [P.mem_interior_iff]
  intro i
  rw [inner_zero_right]
  exact P.hb i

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

lemma exists_unit_strict_sep {K : Set R3} (hKc : IsClosed K) (hKconv : Convex ℝ K)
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

lemma four_le_of_compact_halfspaces {m : ℕ} (n : Fin m → R3) (b : Fin m → ℝ)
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

lemma prune_to_irredundant :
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

-- Separate the compact outer shell from the body by finitely many supporting inequalities,
-- then remove redundant inequalities.
theorem exists_outer_irredundant_polytope {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : IrredundantPolytope, K ⊆ P.carrier ∧ ∀ x ∈ P.carrier, (1 + ε)⁻¹ • x ∈ K := by
  have h1ε : 0 < 1 + ε := by linarith
  let K' : Set R3 := (fun x : R3 => (1 + ε) • x) '' K
  have hK'comp : IsCompact K' := hK.1.image (continuous_const_smul (1 + ε))
  have hK'closed : IsClosed K' := hK'comp.isClosed
  have hK'conv : Convex ℝ K' := hK.2.1.smul (1 + ε)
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
  let e : Fin s.card ≃ s := s.equivFin.symm
  let n0 : Fin s.card → R3 := fun i => nf (e i).1
  let b0 : Fin s.card → ℝ := fun i => bf (e i).1
  have hn0 : ∀ i, ‖n0 i‖ = 1 := fun i => hnf (e i).1
  have hb0 : ∀ i, 0 < b0 i := fun i => hbf (e i).1
  let Q : Set R3 := {z : R3 | ∀ i : Fin s.card, inner ℝ (n0 i) z ≤ b0 i}
  have hK_sub_Q : K ⊆ Q := fun x hx i => le_of_lt (hKbf (e i).1 x hx)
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

/- 17. Active facets, edges, and vertices -/

section
open Set Metric
open scoped Topology
namespace Hadwiger3D
noncomputable section

def IrredundantPolytope.activeSet (P : IrredundantPolytope) (x : R3) : Finset (Fin P.M) :=
  Finset.univ.filter (fun i => inner ℝ (P.n i) x = P.b i)

lemma IrredundantPolytope.mem_activeSet (P : IrredundantPolytope) (x : R3) (i : Fin P.M) :
    i ∈ P.activeSet x ↔ inner ℝ (P.n i) x = P.b i := by
  simp [IrredundantPolytope.activeSet]

def IrredundantPolytope.vertices (P : IrredundantPolytope) : Set R3 :=
  {x ∈ P.carrier | 3 ≤ (P.activeSet x).card}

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

lemma IrredundantPolytope.n_ne_neg_of_nonempty_edgeSegment (P : IrredundantPolytope)
    {i j : Fin P.M} (hne : (P.edgeSegment i j).Nonempty) :
    P.n i ≠ -P.n j := by
  intro hneg
  rcases hne with ⟨x, _, hxi, hxj⟩
  have h0 : inner ℝ (P.n i) x + inner ℝ (P.n j) x = 0 := by
    rw [hneg, inner_neg_left]; ring
  linarith [P.hb i, P.hb j]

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

lemma exists_triple_ordered {α : Type*} {s : Finset α} (hs : 3 ≤ s.card)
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

lemma expand_of_orthonormal_triple {v₀ u₁ u₂ z : R3}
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

noncomputable def IrredundantPolytope.edgeFinset (P : IrredundantPolytope) :
    Finset (Fin P.M × Fin P.M) :=
  letI := Classical.decPred (fun e : Fin P.M × Fin P.M => P.IsEdge e.1 e.2)
  Finset.univ.filter (fun e => P.IsEdge e.1 e.2)

lemma IrredundantPolytope.mem_edgeFinset (P : IrredundantPolytope) (e : Fin P.M × Fin P.M) :
    e ∈ P.edgeFinset ↔ P.IsEdge e.1 e.2 := by
  simp [IrredundantPolytope.edgeFinset]

noncomputable def IrredundantPolytope.edgeP (P : IrredundantPolytope) (e : Fin P.M × Fin P.M) : R3 :=
  letI := Classical.dec (P.IsEdge e.1 e.2)
  if h : P.IsEdge e.1 e.2 then Classical.choose h.2 else 0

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

lemma openSegment_eq_of_segment_eq {p q p' q' : R3} (hpq : p ≠ q)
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

lemma IrredundantPolytope.exists_edge_line_dir (P : IrredundantPolytope)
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

lemma IrredundantPolytope.isEdge_of_activeSet_eq_pair (P : IrredundantPolytope)
    {x : R3} (hx : x ∈ P.carrier) {i j : Fin P.M} (hij : i < j)
    (hact : P.activeSet x = {i, j}) :
    (i, j) ∈ P.edgeFinset ∧ x ∈ openSegment ℝ (P.edgeP (i, j)) (P.edgeQ (i, j)) := by
  have hxi : inner ℝ (P.n i) x = P.b i := (P.mem_activeSet x i).mp (hact ▸ by simp)
  have hxj : inner ℝ (P.n j) x = P.b j := (P.mem_activeSet x j).mp (hact ▸ by simp)
  obtain ⟨d, hd0, hdi, hdj, hline⟩ := P.exists_edge_line_dir hij ⟨hx, hxi, hxj⟩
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

/- 18. Which edges appear on the shadow boundary -/

section
open Set Metric
open scoped Topology
namespace Hadwiger3D
noncomputable section

lemma piW_image_interior_subset (w : R3) (K : Set R3) :
    piW w '' interior K ⊆ interior (piW w '' K) := by
  exact interior_maximal (image_mono interior_subset) (SegmentFreeAux.isOpen_piW_image w isOpen_interior)

lemma inner_perp_piW (w : R3) (u : Perp w) (y : R3) :
    inner ℝ u (piW w y) = inner ℝ (u : R3) y := by
  change inner ℝ (u : R3) (piW w y : R3) = inner ℝ (u : R3) y
  have horth : y - (piW w y : R3) ∈ (Perp w)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal y
  have h0 : inner ℝ (u : R3) (y - (piW w y : R3)) = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth u.1 u.2
  rw [inner_sub_right] at h0
  linarith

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

lemma IrredundantPolytope.goodDirs_compl (P : IrredundantPolytope) :
    P.goodDirsᶜ = ⋃ i : Fin P.M, {w : S2 | inner ℝ (P.n i) w.1 = 0} := by
  ext w
  simp [P.mem_goodDirs_iff]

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

-- Look for the edges whose incident facets have opposite visibility.
noncomputable def IrredundantPolytope.shadowEdges (P : IrredundantPolytope) (w : S2) :
    Finset (Fin P.M × Fin P.M) :=
  P.edgeFinset.filter (fun e => inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0)

lemma IrredundantPolytope.mem_shadowEdges (P : IrredundantPolytope) (w : S2)
    (e : Fin P.M × Fin P.M) :
    e ∈ P.shadowEdges w ↔
      e ∈ P.edgeFinset ∧ inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 := by
  simp [IrredundantPolytope.shadowEdges]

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

lemma IrredundantPolytope.exists_shift_mem_interior (P : IrredundantPolytope)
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
    ·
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
        rw [map_add, map_smul, map_smul, SegmentFreeAux.piW_self, smul_zero, smul_zero, add_zero]
      have hmem_int : piW w.1 x ∈ interior (piW w.1 '' P.carrier) :=
        hpi ▸ piW_image_interior_subset w.1 P.carrier ⟨_, hint, rfl⟩
      exact hx_proj_fr.2 hmem_int
    ·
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
          rw [map_add, map_smul, map_smul, SegmentFreeAux.piW_self, smul_zero, smul_zero, add_zero]
        have hmem_int : piW w.1 x ∈ interior (piW w.1 '' P.carrier) :=
          hpi ▸ piW_image_interior_subset w.1 P.carrier ⟨_, hint, rfl⟩
        exact hx_proj_fr.2 hmem_int
      obtain ⟨hedge, hopen⟩ := P.isEdge_of_activeSet_eq_pair hx_P hij hact
      refine mem_biUnion ?_ hopen
      exact (P.mem_shadowEdges w (i, j)).mpr ⟨hedge, hneg⟩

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

/- 19. Polar coordinates in the projection plane -/

section
open Set Metric
open scoped Topology Pointwise
namespace Hadwiger3D
noncomputable section

lemma convex_smul_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hDconv : Convex ℝ D) (h0 : (0 : E) ∈ interior D)
    {y : E} (hy : y ∈ D) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r • y ∈ interior D := by
  simpa [sub_sub_cancel] using hDconv.combo_self_interior_mem_interior hy h0 hr0
    (sub_pos.mpr hr1) (by linarith)

lemma IrredundantPolytope.piW_injOn_shadowBoundary (P : IrredundantPolytope) {w : S2}
    (hw : w ∈ P.goodDirs) :
    Set.InjOn (piW w.1) (shadowBoundary P.carrier w.1) := by
  intro x hx y hy hxy
  have h := shadowBoundary_fiber_unique P.carrier_isConvexBody
    (P.goodDirs_subset_segmentFreeSet hw) (z := piW w.1 x) hx.2
  have hsub := P.carrier_isConvexBody.isClosed.frontier_subset
  exact h.unique ⟨hsub hx.1, rfl⟩ ⟨hsub hy.1, hxy.symm⟩

lemma uVec_add_two_pi {w : R3} (e1 e2 : Perp w) (θ : ℝ) :
    uVec e1 e2 (θ + 2 * Real.pi) = uVec e1 e2 θ := by
  simp [uVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma uVec_add_int_mul_two_pi {w : R3} (e1 e2 : Perp w) (θ : ℝ) (k : ℤ) :
    uVec e1 e2 (θ + k * (2 * Real.pi)) = uVec e1 e2 θ := by
  simp [uVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma radialShadowProj_periodic (K : Set R3) (w : R3) (e1 e2 : Perp w) (θ : ℝ) :
    radialShadowProj K w e1 e2 (θ + 2 * Real.pi) = radialShadowProj K w e1 e2 θ := by
  simp [radialShadowProj, uVec_add_two_pi]

lemma radialShadowCurve_periodic (K : Set R3) (w : R3) (e1 e2 : Perp w) (θ : ℝ) :
    radialShadowCurve K w e1 e2 (θ + 2 * Real.pi) = radialShadowCurve K w e1 e2 θ := by
  simp [radialShadowCurve, radialShadowProj_periodic]

lemma inner_uVec_e1 {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (θ : ℝ) :
    inner ℝ (uVec e1 e2 θ) e1 = Real.cos θ := by
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h.2.2
  simp [uVec, inner_add_left, inner_smul_left, h.1, h21]

lemma inner_uVec_e2 {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (θ : ℝ) :
    inner ℝ (uVec e1 e2 θ) e2 = Real.sin θ := by
  simp [uVec, inner_add_left, inner_smul_left, h.2.1, h.2.2]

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

lemma IrredundantPolytope.gauge_piW_pos (P : IrredundantPolytope) (w : S2) {u : Perp w.1}
    (hu : u ≠ 0) :
    0 < gauge (piW w.1 '' P.carrier) u := by
  exact SegmentFreeAux.gauge_pos_of_ne_zero (P.compact.image (piW w.1).continuous)
    (piW_image_interior_subset w.1 P.carrier ⟨0, P.zero_mem_interior, map_zero _⟩) hu

lemma IrredundantPolytope.gauge_piW_eq_inv_of_mem_frontier (P : IrredundantPolytope) (w : S2)
    {z u : Perp w.1} (hz : z ∈ frontier (piW w.1 '' P.carrier)) {c : ℝ} (hc : 0 < c)
    (hzu : z = c • u) :
    gauge (piW w.1 '' P.carrier) u = c⁻¹ := by
  let D : Set (Perp w.1) := piW w.1 '' P.carrier
  have hDconv : Convex ℝ D := P.carrier_isConvexBody.2.1.linear_image (piW w.1).toLinearMap
  have h0int : (0 : Perp w.1) ∈ interior D :=
    piW_image_interior_subset w.1 P.carrier ⟨0, P.zero_mem_interior, map_zero _⟩
  have h := (gauge_eq_one_iff_mem_frontier hDconv (mem_interior_iff_mem_nhds.mp h0int)).mpr hz
  rw [hzu, gauge_smul_of_nonneg hc.le, smul_eq_mul] at h
  exact eq_inv_of_mul_eq_one_right h

lemma IrredundantPolytope.radialShadowProj_eq_of_mem_frontier (P : IrredundantPolytope) (w : S2)
    {e1 e2 : Perp w.1} {z : Perp w.1} (hz : z ∈ frontier (piW w.1 '' P.carrier))
    {θ c : ℝ} (hc : 0 < c) (hzu : z = c • uVec e1 e2 θ) :
    radialShadowProj P.carrier w.1 e1 e2 θ = z := by
  simp only [radialShadowProj, P.gauge_piW_eq_inv_of_mem_frontier w hz hc hzu, inv_inv]
  exact hzu.symm

lemma IrredundantPolytope.radialShadowProj_injOn_of_diam_lt (P : IrredundantPolytope) (w : S2)
    {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2) {S : Set ℝ}
    (hS : ∀ α ∈ S, ∀ β ∈ S, |β - α| < 2 * Real.pi) :
    Set.InjOn (radialShadowProj P.carrier w.1 e1 e2) S := by
  intro α hα β hβ heq
  have huα : uVec e1 e2 α ≠ 0 := by
    intro h0; have := SegmentFreeAux.norm_uVec h α; rw [h0, norm_zero] at this; norm_num at this
  have huβ : uVec e1 e2 β ≠ 0 := by
    intro h0; have := SegmentFreeAux.norm_uVec h β; rw [h0, norm_zero] at this; norm_num at this
  have hgα : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 α))⁻¹ :=
    inv_pos.mpr (P.gauge_piW_pos w huα)
  have hgβ : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 β))⁻¹ :=
    inv_pos.mpr (P.gauge_piW_pos w huβ)
  have hnorm := congrArg norm heq
  simp only [radialShadowProj, norm_smul, Real.norm_of_nonneg hgα.le, Real.norm_of_nonneg hgβ.le,
    SegmentFreeAux.norm_uVec h, mul_one] at hnorm
  have hu_eq : uVec e1 e2 α = uVec e1 e2 β := by
    simp only [radialShadowProj] at heq
    rw [hnorm] at heq
    exact smul_right_injective (Perp w.1) hgβ.ne' heq
  exact uVec_eq_of_abs_sub_lt h (hS α hα β hβ) hu_eq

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

/- 20. Computing variation by adding the shadow edges -/

section
open Set Metric
open scoped ENNReal Topology
namespace Hadwiger3D
noncomputable section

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

lemma sum_fin_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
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

-- Add up variation on closed subintervals whose interiors are disjoint and which cover the
-- full interval.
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
    have hl0 : l e₀ = A := by
      have hA : A ∈ ⋃ e ∈ S, Set.Icc (l e) (r e) := hcov ▸ left_mem_Icc.mpr hAB.le
      rcases mem_iUnion₂.mp hA with ⟨e₁, he₁, hAe₁⟩
      exact le_antisymm ((hmin e₁ he₁).trans hAe₁.1) (hbounds e₀ he₀).1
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
    ·
      have herase : S.erase e₀ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have h1 := hright e he
        have h2 := hbounds e (Finset.mem_erase.mp he).2
        linarith
      rw [← Finset.add_sum_erase S _ he₀, herase, Finset.sum_empty, add_zero, hl0, hrB]
    ·
      let S' := S.erase e₀
      have hcard' : S'.card = m := by rw [Finset.card_erase_of_mem he₀, hcard]; omega
      have hcov' : ⋃ e ∈ S', Set.Icc (l e) (r e) = Set.Icc (r e₀) B := by
        apply Subset.antisymm
        · intro t ht
          rcases mem_iUnion₂.mp ht with ⟨e, he, hte⟩
          exact ⟨(hright e he).trans hte.1, hte.2.trans (hbounds e (Finset.mem_erase.mp he).2).2.2⟩
        · intro t ht
          rcases eq_or_lt_of_le ht.1 with rfl | hgt
          ·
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

lemma oriented_segment_ray_param {w : S2} {e1 e2 : Perp w.1}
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

lemma mem_segment_exists_ray_angle {w : S2} {e1 e2 : Perp w.1}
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

-- Parametrize each shadow edge by its interval of angles and lift its endpoints. The
-- intervals tile a full turn, starting at a suitable vertex.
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
  have hEw_ne : (P.shadowEdges w).Nonempty := by
    have h0 := (hγ_mem 0).1
    rw [hSigma] at h0
    rcases mem_iUnion₂.mp h0 with ⟨e, he, _⟩
    exact ⟨e, he⟩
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
  choose af bf αf Δf hΔ0 hΔpi hseg hopen hgauge hna hnb hα hβ using
    fun (e : P.shadowEdges w) => hedge_data e.1 e.2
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
  have hl_e0 : l e₀ = θ₀ := by simp [l, θ₀]
  have hγ_θ₀ : γ θ₀ = af e₀ := by
    rcases hγ_edge e₀ with ⟨s, hs0, _, _, hγ_s, _⟩
    have := hγ_s 0 (left_mem_Icc.mpr (hΔ0 e₀).le)
    rw [hl_e0, add_zero, hs0, zero_smul, add_zero] at this
    exact this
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
  have hcov : ⋃ e ∈ (Finset.univ : Finset (P.shadowEdges w)), Set.Icc (l e) (r e) =
      Set.Icc θ₀ (θ₀ + 2 * Real.pi) := by
    apply Subset.antisymm
    · intro θ hθ
      rcases mem_iUnion₂.mp hθ with ⟨e, _, hθe⟩
      exact ⟨(hl_ge e).trans hθe.1, hθe.2.trans (hr_le e)⟩
    · intro θ hθ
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
        have hdist : |(l e + φ) - θ'| < 2 * Real.pi := by
          rw [abs_lt]
          have h1 : θ₀ ≤ l e + φ := by linarith [hl_ge e, hφ.1]
          have h2 : l e + φ ≤ θ₀ + 2 * Real.pi := by
            have := hr_le e; dsimp only [r] at this; linarith [hφ.2]
          constructor <;> linarith [hθ'.1, hθ'.2]
        have hu1 : uVec e1 e2 (l e + φ) ≠ 0 := fun h0 => by
          have := SegmentFreeAux.norm_uVec horth (l e + φ); rw [h0, norm_zero] at this; norm_num at this
        have hu2 : uVec e1 e2 θ' ≠ 0 := fun h0 => by
          have := SegmentFreeAux.norm_uVec horth θ'; rw [h0, norm_zero] at this; norm_num at this
        have hg1 : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 (l e + φ)))⁻¹ :=
          inv_pos.mpr (P.gauge_piW_pos w hu1)
        have hg2 : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 θ'))⁻¹ :=
          inv_pos.mpr (P.gauge_piW_pos w hu2)
        have hnorm := congrArg norm hproj_same
        simp only [radialShadowProj, norm_smul, Real.norm_of_nonneg hg1.le,
          Real.norm_of_nonneg hg2.le, SegmentFreeAux.norm_uVec horth, mul_one] at hnorm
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

/- 21. The projection formula for a convex polygon -/

section
open Set Metric MeasureTheory
open scoped Topology
namespace Hadwiger3D
noncomputable section

lemma convex_mem_interior_comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hDconv : Convex ℝ D) {a b : E} (ha : a ∈ interior D) (hb : b ∈ D)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t • a + (1 - t) • b ∈ interior D := by
  exact hDconv.combo_interior_closure_mem_interior ha (subset_closure hb) ht0 (sub_nonneg.mpr ht1) (by linarith)

lemma intervalIntegral_indicator_Ioo {a b lo hi : ℝ}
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

-- A line through an interior point of a compact planar convex body meets the frontier in
-- exactly two points.
lemma slice_frontier_card_two {w : S2} {D : Set (Perp w.1)}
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

-- At almost every level between the supporting lines, exactly two projected edges cross
-- that level. Integrating the crossing count gives twice the width.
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
  let tp : Fin P.M × Fin P.M → ℝ := fun e => inner ℝ (piW w.1 (P.edgeP e)) u
  let tq : Fin P.M × Fin P.M → ℝ := fun e => inner ℝ (piW w.1 (P.edgeQ e)) u
  let lo : Fin P.M × Fin P.M → ℝ := fun e => min (tp e) (tq e)
  let hi : Fin P.M × Fin P.M → ℝ := fun e => max (tp e) (tq e)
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
  let B : Finset ℝ := (P.shadowEdges w).biUnion fun e => {tp e, tq e}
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

end
end Hadwiger3D
end

/- 22. Mean shadow length for a polytope -/

section
open Set Metric MeasureTheory
open scoped ENNReal Topology
namespace Hadwiger3D
noncomputable section

lemma IrredundantPolytope.goodDirs_ae (P : IrredundantPolytope) :
    ∀ᵐ w ∂σSphere, w ∈ P.goodDirs := by
  rw [ae_iff]
  change σSphere P.goodDirsᶜ = 0
  rw [P.goodDirs_compl]
  refine measure_iUnion_null fun i => ?_
  have hne : P.n i ≠ 0 := by
    rw [← norm_pos_iff, P.hn i]
    exact zero_lt_one
  exact σSphere_greatCircle_eq_zero hne

lemma polytope_radialShadowCurve_spec (P : IrredundantPolytope) {w : S2}
    (hw : w ∈ P.goodDirs) {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) :
    Continuous (radialShadowCurve P.carrier w.1 e1 e2) ∧
    radialShadowCurve P.carrier w.1 e1 e2 '' Set.Icc 0 (2 * Real.pi) =
      shadowBoundary P.carrier w.1 ∧
    (∀ θ, radialShadowCurve P.carrier w.1 e1 e2 θ ∈ shadowBoundary P.carrier w.1 ∧
      piW w.1 (radialShadowCurve P.carrier w.1 e1 e2 θ) =
        radialShadowProj P.carrier w.1 e1 e2 θ) := by
  have H := radialShadowCurve_spec P.carrier_isConvexBody P.zero_mem_interior
    (P.goodDirs_subset_segmentFreeSet hw) horth
  exact ⟨H.1, H.2.1, H.2.2.1⟩

theorem polytope_shadowBoundary_eq (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.goodDirs) :
    shadowBoundary P.carrier w.1 = ⋃ e ∈ P.shadowEdges w, P.edgeSegment e.1 e.2 := by
  obtain ⟨e1, e2, horth⟩ := exists_orthonormalPair_in_perp (mem_sphere_zero_iff_norm.mp w.2)
  obtain ⟨hcont, himg, hmem⟩ := polytope_radialShadowCurve_spec P hw horth
  exact P.shadowBoundary_eq_biUnion_shadowEdges hw horth hcont himg hmem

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

-- By homogeneity, the projected edge sum is four times the support of the halved
-- difference body at the projected vector. Handle the zero projection separately.
lemma projection_formula (P : IrredundantPolytope) (z : Duo) (hw : z.1 ∈ P.goodDirs) :
    (∑ e ∈ P.edgeFinset,
      if inner ℝ (P.n e.1) z.1.1 * inner ℝ (P.n e.2) z.1.1 < 0
      then |inner ℝ (P.edgeQ e - P.edgeP e) (sight z)| else 0) =
        4 * supportFn (halvedDiff P.carrier) (sight z) := by
  have hS := halvedDiff_isConvexBody P.carrier_isConvexBody
  by_cases hz : sight z = 0
  · simp [hz, supportFn_zero hS.nonempty]
  have hp := norm_pos_iff.mpr hz
  let u : Perp z.1.1 := ⟨‖sight z‖⁻¹ • sight z, (Perp z.1.1).smul_mem _ (sight_perp z)⟩
  have hu : ‖u‖ = 1 := by
    change ‖‖sight z‖⁻¹ • sight z‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne']
  have he : sight z = ‖sight z‖ • u.1 := (smul_inv_smul₀ hp.ne' _).symm
  have hpi (v : R3) : inner ℝ v u.1 = inner ℝ (piW z.1.1 v) u := by
    rw [real_inner_comm, ← inner_perp_piW, real_inner_comm]
  obtain ⟨e1, e2, horth⟩ := exists_orthonormalPair_perp z.1
  have hproj := polytope_proj_sum_along_dir P hw horth (polytope_shadowBoundary_eq P hw) u hu
  rw [← Finset.sum_filter, he, supportFn_smul_nonneg hS.isCompact hS.nonempty hp.le,
    supportFn_halvedDiff P.carrier_isConvexBody.isCompact P.carrier_isConvexBody.nonempty]
  simp_rw [real_inner_smul_right, abs_mul, abs_of_pos hp, hpi, ← Finset.mul_sum]
  unfold IrredundantPolytope.shadowEdges at hproj
  rw [hproj]
  ring

-- Sum the wedge identity over the edges. The gauge bound replaces each gauge length by its
-- Euclidean length. No explicit formula for a dihedral angle is needed.
lemma polytope_mean_bound (P : IrredundantPolytope) (C : Set R3)
    (hg : ∀ v : R3, gauge C v ≤ ‖v‖) (hc : 0 < avgCos) :
    (∫ w, polytopeShadowVar P C w ∂σSphere) * avgCos ≤
      4 * ∫ z, supportFn (halvedDiff P.carrier) (sight z) ∂μD := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  let U (e : Fin P.M × Fin P.M) (w : S2) := inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1
  let D (e : Fin P.M × Fin P.M) := P.edgeQ e - P.edgeP e
  let L (e : Fin P.M × Fin P.M) (w : S2) := if U e w < 0 then gauge C (D e) else 0
  let T (e : Fin P.M × Fin P.M) (z : Duo) := if U e z.1 < 0 then |inner ℝ (D e) (sight z)| else 0
  have hU (e) : Continuous (U e) := by unfold U; fun_prop
  have hL (e) (_ : e ∈ P.edgeFinset) : Integrable (L e) σSphere :=
    masked_integrable (hU e) continuous_const
  have hT (e) (_ : e ∈ P.edgeFinset) : Integrable (T e) μD :=
    masked_integrable ((hU e).comp continuous_fst) (continuous_const.inner sight_cont).abs
  have hf : (fun z => ∑ e ∈ P.edgeFinset, T e z) =ᵐ[μD]
      fun z => 4 * supportFn (halvedDiff P.carrier) (sight z) := by
    have hgood : ∀ᵐ z ∂μD, z.1 ∈ P.goodDirs := Measure.quasiMeasurePreserving_fst.ae P.goodDirs_ae
    filter_upwards [hgood] with z hz
    exact projection_formula P z hz
  change (∫ w, ∑ e ∈ P.edgeFinset, L e w ∂σSphere) * avgCos ≤ _
  rw [← integral_const_mul, ← integral_congr_ae hf, integral_finsetSum _ hL, integral_finsetSum _ hT,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e he
  have hd : P.edgeQ e - P.edgeP e ≠ 0 := sub_ne_zero.mpr (P.edgeP_ne_edgeQ he).symm
  obtain ⟨hn, hm⟩ := P.inner_n_edgeQ_sub_edgeP he
  have h := wedge_mean _ _ _ hd hn hm
  change (∫ z, T e z ∂μD) = (∫ w, if U e w < 0 then (1:ℝ) else 0 ∂σSphere) * (‖D e‖ * avgCos) at h
  rw [h, ← mul_assoc, ← integral_mul_const ‖D e‖]
  refine mul_le_mul_of_nonneg_right (integral_mono (hL e he)
    ((masked_integrable (hU e) (continuous_const (y := (1:ℝ)))).mul_const _) ?_) hc.le
  intro w
  dsimp only [L]
  split_ifs <;> simp [hg]

end
end Hadwiger3D
end

/- 23. Passage to a convex body and existence of a short shadow -/

section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology Pointwise
namespace Hadwiger3D
noncomputable section

lemma gauge_le_mul_of_inv_smul_subset {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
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

lemma outer_polytope_comparisons {K : Set R3} (hK : IsConvexBody K)
    {ε : ℝ} (hε : 0 < ε) {P : IrredundantPolytope}
    (hPsub : ∀ x ∈ P.carrier, (1 + ε)⁻¹ • x ∈ K) :
    (∀ u : R3, supportFn (halvedDiff P.carrier) u ≤ (1 + ε) * supportFn (halvedDiff K) u) := by
  have h1ε : 0 < 1 + ε := by linarith
  have hSP_inv_sub : ∀ z ∈ halvedDiff P.carrier, (1 + ε)⁻¹ • z ∈ halvedDiff K := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    refine ⟨(1 + ε)⁻¹ • x, hPsub x hx, (1 + ε)⁻¹ • y, hPsub y hy, ?_⟩
    rw [← smul_sub, smul_comm]
  have hSP_body : IsConvexBody (halvedDiff P.carrier) :=
    halvedDiff_isConvexBody P.carrier_isConvexBody
  have hS_body : IsConvexBody (halvedDiff K) := halvedDiff_isConvexBody hK
  intro u
  rw [supportFn_le_iff hSP_body.isCompact hSP_body.nonempty]
  intro z hz
  have hzS : (1 + ε)⁻¹ • z ∈ halvedDiff K := hSP_inv_sub z hz
  have hin : inner ℝ ((1 + ε)⁻¹ • z) u ≤ supportFn (halvedDiff K) u :=
    inner_le_supportFn hS_body.isCompact hzS u
  rw [real_inner_smul_left] at hin
  calc inner ℝ z u = (1 + ε) * ((1 + ε)⁻¹ * inner ℝ z u) := by field_simp [h1ε.ne']
    _ ≤ (1 + ε) * supportFn (halvedDiff K) u := mul_le_mul_of_nonneg_left hin h1ε.le

-- The gauges of the projected bodies squeeze the projected radii. Compactness and
-- uniqueness of the boundary lift identify the limit in three dimensions.
lemma radialShadowCurve_tendsto_of_outer_polytopes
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
  let u : Perp w.1 := uVec e1 e2 θ
  have hu_norm : ‖u‖ = 1 := SegmentFreeAux.norm_uVec horth θ
  have hgauge_D_pos : 0 < gauge D u := by
    apply SegmentFreeAux.gauge_pos_of_ne_zero hDcomp h0D
    exact norm_pos_iff.mp (by rw [hu_norm]; exact zero_lt_one)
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
  have hproj_lim : Tendsto (fun k => piW w.1 (radialShadowCurve (P k).carrier w.1 e1 e2 θ)) atTop
      (𝓝 (radialShadowProj K w.1 e1 e2 θ)) := by
    have heq : (fun k => piW w.1 (radialShadowCurve (P k).carrier w.1 e1 e2 θ)) =
        fun k => (gauge (Dk k) u)⁻¹ • u := by
      funext k
      have hwPk : w ∈ segmentFreeSet (P k).carrier :=
        (P k).goodDirs_subset_segmentFreeSet (hwP k)
      have hspec := radialShadowCurve_spec (P k).carrier_isConvexBody (P k).zero_mem_interior
        hwPk horth
      exact (hspec.2.2.1 θ).2
    rw [heq]
    exact (hgauge_lim.inv₀ hgauge_D_pos.ne').smul_const u
  let x : ℕ → R3 := fun k => (1 + ε k)⁻¹ • radialShadowCurve (P k).carrier w.1 e1 e2 θ
  have hxK : ∀ k, x k ∈ K := fun k => by
    have hwPk : w ∈ segmentFreeSet (P k).carrier :=
      (P k).goodDirs_subset_segmentFreeSet (hwP k)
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

-- Take a sequence of outer polytopes converging to K. The same directions are good for all
-- of them outside a null set. After dividing by the common positive factor avgCos, Fatou
-- gives a direction in which the limiting variation is strictly below 12.
theorem exists_short_shadow_boundary
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hB : Metric.closedBall (0 : R3) 1 ⊆ halvedDiff K)
    (hmean : ∫ u : Duo, supportFn (halvedDiff K) (sight u) ∂μD < 3 * avgCos) :
    ∃ (w : S2) (e1 e2 : Perp w.1),
      w ∈ segmentFreeSet K ∧
      IsOrthonormalPair e1 e2 ∧
      curveVar (halvedDiff K) (radialShadowCurve K w.1 e1 e2) 0 (2 * Real.pi) < 12 := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  let S : Set R3 := halvedDiff K
  have hS : IsConvexBody S := halvedDiff_isConvexBody hK
  have hS0 : (0 : R3) ∈ interior S := zero_mem_interior_halvedDiff hK
  have hSsym : ∀ x, x ∈ S ↔ -x ∈ S := halvedDiff_symm K
  let ε : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have hexP : ∀ k : ℕ, ∃ P : IrredundantPolytope,
      K ⊆ P.carrier ∧ ∀ x ∈ P.carrier, (1 + ε k)⁻¹ • x ∈ K :=
    fun k => exists_outer_irredundant_polytope hK h0 (hε_pos k)
  choose P hKsub hPsub using hexP
  let Ω : Set S2 := segmentFreeSet K ∩ ⋂ k : ℕ, (P k).goodDirs
  have hΩ_compl_zero : σSphere Ωᶜ = 0 := by
    have hcompl : Ωᶜ = (segmentFreeSet K)ᶜ ∪ ⋃ k : ℕ, ((P k).goodDirs)ᶜ := by
      simp only [Ω, compl_inter, compl_iInter]
    rw [hcompl]
    have hsf_compl := segmentFree_compl hK
    refine measure_union_null hsf_compl (measure_iUnion_null fun k => ?_)
    exact ae_iff.mp (P k).goodDirs_ae
  let I_S : ℝ := ∫ u : Duo, supportFn S (sight u) ∂μD
  have hIS_nonneg : 0 ≤ I_S := by
    refine integral_nonneg fun u => ?_
    have h0S : (0 : R3) ∈ S := interior_subset hS0
    have := inner_le_supportFn hS.isCompact h0S (sight u)
    rwa [inner_zero_left] at this
  have hS_cont : Continuous (fun u : Duo => supportFn S (sight u)) :=
    (supportFn_continuous hS.isCompact hS.nonempty).comp sight_cont
  have hS_int : Integrable (fun u : Duo => supportFn S (sight u)) μD :=
    hS_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : 0 < avgCos := by change I_S < 3 * avgCos at hmean; linarith
  let limit := 4 * I_S / avgCos
  have hIS_lt : limit < 12 := by
    change I_S < 3 * avgCos at hmean
    exact (div_lt_iff₀ hc).mpr (by linarith)
  have hlimit : 0 ≤ limit := div_nonneg (by positivity) hc.le
  have hg_le (v : R3) : gauge S v ≤ ‖v‖ := by
    simpa using mul_gauge_le_norm (s := S) (r := (1 : ℝ)) (x := v)
      (Metric.ball_subset_closedBall.trans hB)
  let F : ℕ → S2 → ℝ≥0∞ := fun k w => ENNReal.ofReal (polytopeShadowVar (P k) S w)
  have hF_meas : ∀ k, Measurable (F k) := fun k =>
    ENNReal.continuous_ofReal.measurable.comp (polytopeShadowVar_measurable (P k) S)
  have hF_lint : ∀ k, ∫⁻ w : S2, F k w ∂σSphere ≤
      ENNReal.ofReal ((1 + ε k) * limit) := by
    intro k
    dsimp only [F]
    rw [← ofReal_integral_eq_lintegral_ofReal (polytopeShadowVar_integrable (P k) S)
      (Filter.Eventually.of_forall (polytopeShadowVar_nonneg (P k) S))]
    apply ENNReal.ofReal_le_ofReal
    have hsupp_le := outer_polytope_comparisons hK (hε_pos k) (hPsub k)
    have hSP_body : IsConvexBody (halvedDiff (P k).carrier) :=
      halvedDiff_isConvexBody (P k).carrier_isConvexBody
    have hSP_cont : Continuous (fun u : Duo => supportFn (halvedDiff (P k).carrier) (sight u)) :=
      (supportFn_continuous hSP_body.isCompact hSP_body.nonempty).comp sight_cont
    have hSP_int : Integrable (fun u : Duo => supportFn (halvedDiff (P k).carrier) (sight u)) μD :=
      hSP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_le : ∫ u : Duo, supportFn (halvedDiff (P k).carrier) (sight u) ∂μD ≤
        (1 + ε k) * I_S := by
      calc ∫ u : Duo, supportFn (halvedDiff (P k).carrier) (sight u) ∂μD
          ≤ ∫ u : Duo, (1 + ε k) * supportFn S (sight u) ∂μD :=
            integral_mono hSP_int (hS_int.const_mul (1 + ε k)) fun u => hsupp_le (sight u)
        _ = (1 + ε k) * I_S := integral_const_mul (1 + ε k) _
    apply (mul_le_mul_iff_of_pos_right hc).mp
    refine (polytope_mean_bound (P k) S hg_le hc).trans ?_
    refine (mul_le_mul_of_nonneg_left hint_le (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
    dsimp [limit]
    field_simp
  have hfatou : ∫⁻ w : S2, Filter.liminf (fun k => F k w) atTop ∂σSphere ≤
      ENNReal.ofReal limit := by
    have h1 : ∫⁻ w : S2, Filter.liminf (fun k => F k w) atTop ∂σSphere ≤
        Filter.liminf (fun k => ∫⁻ w : S2, F k w ∂σSphere) atTop :=
      lintegral_liminf_le hF_meas
    have hlim_rhs : Tendsto (fun k => ENNReal.ofReal ((1 + ε k) * limit)) atTop
        (𝓝 (ENNReal.ofReal limit)) := by
      have hreal : Tendsto (fun k => (1 + ε k) * limit) atTop (𝓝 limit) := by
        have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
        have h1ε_lim : Tendsto (fun k => 1 + ε k) atTop (𝓝 (1 : ℝ)) := by
          simpa using tendsto_const_nhds.add hε_lim
        simpa using h1ε_lim.mul_const limit
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    have h2 : Filter.liminf (fun k => ∫⁻ w : S2, F k w ∂σSphere) atTop ≤
        ENNReal.ofReal limit := by
      rw [← hlim_rhs.liminf_eq]
      exact Filter.liminf_le_liminf (Eventually.of_forall hF_lint)
    exact h1.trans h2
  let M : ℝ := (limit + 12) / 2
  have hM_gt : limit < M := by dsimp only [M]; linarith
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
    have hlt : ENNReal.ofReal limit < ENNReal.ofReal M :=
      (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr hM_gt
    exact (lt_of_le_of_lt (hle.trans hfatou) hlt).false
  obtain ⟨w, hwΩ, hw_liminf⟩ := hex_w
  have hwK : w ∈ segmentFreeSet K := hwΩ.1
  have hwP : ∀ k, w ∈ (P k).goodDirs := fun k => (mem_iInter.mp hwΩ.2) k
  obtain ⟨e1, e2, horth⟩ := exists_orthonormalPair_perp w
  refine ⟨w, e1, e2, hwK, horth, ?_⟩
  ·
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

/- 24. Two cuts on the shadow and the six-copy theorem -/

section
open Set Metric Filter Finset
open scoped ENNReal Topology Pointwise
namespace Hadwiger3D
namespace Lassak
noncomputable section

def det2 {w : R3} (e1 e2 : Perp w) (a b : Perp w) : ℝ :=
  inner ℝ e1 a * inner ℝ e2 b - inner ℝ e2 a * inner ℝ e1 b

lemma det2_antisymm {w : R3} (e1 e2 a b : Perp w) : det2 e1 e2 b a = -det2 e1 e2 a b := by
  unfold det2; ring

lemma det2_self {w : R3} (e1 e2 a : Perp w) : det2 e1 e2 a a = 0 := by
  unfold det2; ring

lemma det2_add_right {w : R3} (e1 e2 a b₁ b₂ : Perp w) :
    det2 e1 e2 a (b₁ + b₂) = det2 e1 e2 a b₁ + det2 e1 e2 a b₂ := by
  unfold det2; simp only [inner_add_right]; ring

lemma det2_smul_left {w : R3} (e1 e2 : Perp w) (c : ℝ) (a b : Perp w) :
    det2 e1 e2 (c • a) b = c * det2 e1 e2 a b := by
  unfold det2; simp only [real_inner_smul_right]; ring

lemma det2_smul_right {w : R3} (e1 e2 : Perp w) (c : ℝ) (a b : Perp w) :
    det2 e1 e2 a (c • b) = c * det2 e1 e2 a b := by
  unfold det2; simp only [real_inner_smul_right]; ring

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

lemma perp_cramer_decomp {w : S2} {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {p₁ p₂ : Perp w.1} (hΔ : det2 e1 e2 p₁ p₂ ≠ 0) (p : Perp w.1) :
    p = (det2 e1 e2 p p₂ / det2 e1 e2 p₁ p₂) • p₁ +
        (det2 e1 e2 p₁ p / det2 e1 e2 p₁ p₂) • p₂ := by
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

-- Support the hull of the shadow at the upper endpoint of the central fibre. Central
-- symmetry gives three alternating contact values +1, −1, +1 within one half turn.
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
  have hs'_lift : ∀ p ∈ s', ∃ x ∈ Eplus, piW w.1 x = p := fun p hp => hs_sub (hs'_sub_fin hp)
  have hs'_fr : ∀ p ∈ s', p ∈ frontier (piW w.1 '' K) := fun p hp => by
    obtain ⟨x, hxE, hpx⟩ := hs'_lift p hp
    exact hpx ▸ hxE.1.2
  have hs'_ne0 : ∀ p ∈ s', p ≠ 0 := fun p hp h0p => (hs'_fr p hp).2 (h0p ▸ h0D)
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
  have hσ₂_sq : σ₂ * σ₂ = 1 := by rcases hσ₂_pm with rfl | rfl <;> norm_num
  have hσ₃_sq : σ₃ * σ₃ = 1 := by rcases hσ₃_pm with rfl | rfl <;> norm_num
  have hp2_q2 : p₂ = σ₂ • radialShadowProj K w.1 e1 e2 s₂ := by
    rw [hps₂, hproj2, smul_smul, hσ₂_sq, one_smul]
  have hp3_q3 : p₃ = σ₃ • radialShadowProj K w.1 e1 e2 s₃ := by
    rw [hps₃, hproj3, smul_smul, hσ₃_sq, one_smul]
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

-- An arc without a common illuminating direction provides a positive dependence among
-- active normals. In coordinates adapted to the two contacts, a sign constraint forces an
-- active normal to coincide with the candidate normal up to sign. Thus the plane supports
-- the whole body.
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
  let αf : Perp w.1 → ℝ := fun p => det2 e1 e2 p p₂ / det2 e1 e2 p₁ p₂
  let βf : Perp w.1 → ℝ := fun p => det2 e1 e2 p₁ p / det2 e1 e2 p₁ p₂
  let fx : Perp w.1 → ℝ := fun p => βf p - αf p
  let fy : Perp w.1 → ℝ := fun p => -(αf p + βf p)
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
  have hfx_gt1 : ∀ θ ∈ Set.Icc a b, 1 < fx (piW w.1 (γ θ)) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨θ₀, hθ₀, hle1⟩ := hnot
    have heq1 : fx (piW w.1 (γ θ₀)) = 1 := le_antisymm hle1 (hfx_ge1 θ₀ hθ₀)
    have hfx_D_le1 : ∀ z ∈ D, fx z ≤ 1 := by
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
    ·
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
      ·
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
      ·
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
    ·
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
      have habs1 : |uz| = 1 := by
        have h1 : (1 : ℝ) = |z * uz| := by rw [show z * uz = 1 by linarith, abs_one]
        rw [abs_mul] at h1
        have hle1 : |z| * |uz| ≤ |uz| := mul_le_of_le_one_left (abs_nonneg _) hz_le
        linarith
      exact eq_or_eq_neg_of_abs_eq habs1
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

-- Three successive closed arcs ending at their reach each have variation at least two. If
-- they fit in a half turn, symmetry gives total variation at least twelve. Otherwise the
-- circle argument and rigidity force three alternating contacts that bound these three
-- reaches by a half turn, again a contradiction.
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
      obtain ⟨hbnd, hmono, _, hnot_reach, _, _⟩ :=
        reach_spec hK h0 hsymm hspec.1 hγ_fr hγ_pi
      have hvar_ge2_of_unillum : ∀ a b : ℝ, a < b → ¬ ArcIllum K γ a b →
          (2 : ℝ≥0∞) ≤ curveVar K γ a b := by
        intro a b hab hunill
        by_contra hlt
        push Not at hlt
        exact hunill (illuminate_short_curve hK h0 hsymm hab (fun θ _ => hγ_fr θ) hlt)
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
      obtain ⟨n₀, hn₀_pol, hn₀_w, t₁, t₂, t₃, h12, h23, h31, hc1, hc2, hc3⟩ :=
        three_point_supporting_plane_Kgamma hK h0 hsymm hw horth h0Kγ
      have hn₀_K : n₀ ∈ polarBody K := by
        rcases circle_map_dichotomy hK h0 hsymm hspec.1 hγ_fr hγ_pi h2cut hH2 h12 h23 h31 with
          ⟨a, b, ha, hab, hb, hun⟩ | ⟨a, b, ha, hab, hb, hun⟩ | ⟨a, b, ha, hab, hb, hun⟩
        · exact horizontal_rigidity_lemma hK h0 hsymm hw horth hn₀_pol hn₀_w h12 ha hab hb hc1 hc2 hun
        ·
          have hun' : ¬ ArcIllum K γ (a + Real.pi) (b + Real.pi) :=
            fun h => hun ((arcIllum_shift_pi hK h0 hsymm hγ_fr hγ_pi a b).mp h)
          exact horizontal_rigidity_lemma hK h0 hsymm hw horth hn₀_pol hn₀_w
            (by linarith : t₂ + Real.pi < t₃ + Real.pi)
            (by linarith : t₃ + Real.pi < a + Real.pi)
            (by linarith : a + Real.pi ≤ b + Real.pi)
            (by linarith : b + Real.pi < (t₂ + Real.pi) + Real.pi)
            (by change inner ℝ n₀ (γ (t₂ + Real.pi)) = 1; rw [hγ_pi, inner_neg_right, hc2]; norm_num)
            (by change inner ℝ n₀ (γ (t₃ + Real.pi)) = -1; rw [hγ_pi, inner_neg_right, hc3]) hun'
        ·
          have hun' : ¬ ArcIllum K γ (a + Real.pi) (b + Real.pi) :=
            fun h => hun ((arcIllum_shift_pi hK h0 hsymm hγ_fr hγ_pi a b).mp h)
          exact horizontal_rigidity_lemma hK h0 hsymm hw horth hn₀_pol hn₀_w
            h31
            (by linarith : t₁ + Real.pi < a + Real.pi)
            (by linarith : a + Real.pi ≤ b + Real.pi)
            (by linarith : b + Real.pi < t₃ + Real.pi)
            hc3
            (by change inner ℝ n₀ (γ (t₁ + Real.pi)) = -1; rw [hγ_pi, inner_neg_right, hc1]) hun'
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

-- First obtain a single positive step size for the six translations into the interior,
-- using compactness. The maximum over K of the minimum gauge after translation is strictly
-- below one. This gives a common positive contraction factor.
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

-- Combine the two pairs on the shadow with the two viewing directions and transport
-- illumination back from John position.
theorem lassak_1984_three_opposite_pairs
    {K : Set R3} (hK : IsConvexBody K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) (hNotP : ¬ IsParallelepiped K) :
    ∃ d : Fin 3 → R3, (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 3, Illuminates K (d i) x ∨ Illuminates K (-d i) x := by
  have h0 : (0 : R3) ∈ interior K := symm_zero_mem_interior hK hsymm
  have hhd : halvedDiff K = K := halvedDiff_eq_self_of_symm hK hsymm
  obtain ⟨M, hB, hK', hK'_symm, h0', r, v, c, hr, hv_spec, hv_noncol, hc_pos, hc_sum,
      hdecomp, hsupport⟩ := john_decomposition_symm hK hsymm h0
  let K' : Set R3 := M.symm '' K
  change IsConvexBody K' at hK'
  change (0 : R3) ∈ interior K' at h0'
  change Metric.closedBall (0 : R3) 1 ⊆ K' at hB
  obtain ⟨_, hle, hrig⟩ := meanWidth_john_le_and_rigidity hK' hB hr (fun s => (hv_spec s).1)
    hv_noncol hc_pos hc_sum hdecomp hsupport (fun _ hw => sight_unit_integral hw)
  have hmean_lt : ∫ u : Duo, supportFn K' (sight u) ∂μD < 3 * avgCos := by
    apply lt_of_le_of_ne hle
    intro heq
    exact hNotP ((John.isParallelepiped_image_linearEquiv_iff K M.symm).mp (hrig heq))
  have hhd' : halvedDiff K' = K' := halvedDiff_eq_self_of_symm hK' hK'_symm
  obtain ⟨w, e1, e2, hw, horth, hlen_lt12⟩ :=
    exists_short_shadow_boundary hK' h0' (by rwa [hhd']) (by rwa [hhd'])
  rw [hhd'] at hlen_lt12
  obtain ⟨u₁, u₂, hu₁, hu₂, h2pair⟩ :=
    sharp_12_two_cut_shadow hK' h0' hK'_symm hw horth hlen_lt12
  have hw_ne : w.1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp w.2; rw [h, norm_zero] at this; norm_num at this
  let d : Fin 3 → R3 := ![M w.1, M u₁, M u₂]
  have hd_ne : ∀ i : Fin 3, d i ≠ 0 := by
    intro i; fin_cases i
    · exact fun h => hw_ne (M.injective (by simpa [d] using h))
    · exact fun h => hu₁ (M.injective (by simpa [d] using h))
    · exact fun h => hu₂ (M.injective (by simpa [d] using h))
  have hpull_illum : ∀ (u x : R3), Illuminates K' u (M.symm x) → Illuminates K (M u) x := by
    rintro u x ⟨hu_ne, t, ht, hxt⟩
    refine ⟨fun h => hu_ne (M.injective (by simpa using h)), t, ht, ?_⟩
    have hint_eq : interior K' = M.symm.toHomeomorph '' interior K :=
      (M.symm.toHomeomorph.image_interior K).symm
    rw [hint_eq] at hxt
    obtain ⟨z, hz_int, hz_eq⟩ := hxt
    have hzx : z = x + t • M u := by
      apply M.symm.injective
      rw [map_add, map_smul, M.symm_apply_apply]
      exact hz_eq
    exact hzx ▸ hz_int
  refine ⟨d, hd_ne, ?_⟩
  intro x hx_fr
  have hx'_fr : M.symm x ∈ frontier K' := by
    have hfr_eq : frontier K' = M.symm.toHomeomorph '' frontier K :=
      (M.symm.toHomeomorph.image_frontier K).symm
    rw [hfr_eq]
    exact ⟨x, hx_fr, rfl⟩
  by_cases hxsb : M.symm x ∈ shadowBoundary K' w.1
  · rcases h2pair (M.symm x) hxsb with h1 | h2 | h3 | h4
    · exact ⟨1, Or.inl (hpull_illum u₁ x h1)⟩
    · exact ⟨1, Or.inr (by simpa [d, map_neg] using hpull_illum (-u₁) x h2)⟩
    · exact ⟨2, Or.inl (hpull_illum u₂ x h3)⟩
    · exact ⟨2, Or.inr (by simpa [d, map_neg] using hpull_illum (-u₂) x h4)⟩
  · rcases illuminate_outside_shadowBoundary hK' w ⟨hx'_fr, hxsb⟩ with hw1 | hw2
    · exact ⟨0, Or.inl (hpull_illum w.1 x hw1)⟩
    · exact ⟨0, Or.inr (by simpa [d, map_neg] using hpull_illum (-w.1) x hw2)⟩

theorem lassak_1984_centrally_symmetric_3d_main
    {K : Set R3} (hK : IsConvexBody K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) (hNotP : ¬ IsParallelepiped K) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin 3 → R3,
      K ⊆ ⋃ i : Fin 3, ((fun x => r • x + v i) '' K ∪ (fun x => r • x - v i) '' K) := by
  obtain ⟨d, _, hill⟩ := lassak_1984_three_opposite_pairs hK hsymm hNotP
  exact symmetric_covering_of_three_pairs hK hsymm hill

end
end Lassak

end Hadwiger3D
end

/- 25. Translation to an arbitrary centre -/

section
open Set

lemma translate_origin_symm
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (c : EuclideanSpace ℝ (Fin 3))
    (hK_symm : ∀ x, c + x ∈ K ↔ c - x ∈ K)
    (hK_not_para : ¬ Hadwiger3D.IsParallelepiped K) :
    let K₀ : Set (EuclideanSpace ℝ (Fin 3)) := (fun x => x - c) '' K
    Hadwiger3D.IsConvexBody K₀ ∧
    (∀ y, y ∈ K₀ ↔ -y ∈ K₀) ∧
    ¬ Hadwiger3D.IsParallelepiped K₀ := by
  let K₀ : Set (EuclideanSpace ℝ (Fin 3)) := (fun x => x - c) '' K
  have hK₀_eq : K₀ = (fun x => (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) x + (-c)) '' K := by
    ext y; simp [K₀, sub_eq_add_neg]
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) := Homeomorph.addRight (-c)
  have hK₀_e : K₀ = e '' K := by ext y; simp [K₀, e, sub_eq_add_neg]
  have hK₀_body : Hadwiger3D.IsConvexBody K₀ := by
    refine ⟨hK_compact.image (continuous_id.sub continuous_const), ?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      refine ⟨a • x' + b • y', hK_convex hx' hy' ha hb hab, ?_⟩
      dsimp only
      have hc : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
      rw [smul_sub, smul_sub, show a • x' + b • y' - c = a • x' + b • y' - (a • c + b • c) by rw [hc]]
      abel
    · rw [hK₀_e, ← e.image_interior]
      exact hK_interior.image e
  have hK₀_symm : ∀ y, y ∈ K₀ ↔ -y ∈ K₀ := by
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨c - (x - c), (hK_symm (x - c)).mp (by simpa [add_sub_cancel] using hx), ?_⟩
      module
    · rintro ⟨x, hx, hxy⟩
      have hx_eq : x = c - y := by
        have := congrArg (fun z => z + c) hxy
        have h1 : x - c + c = x := sub_add_cancel x c
        rw [h1] at this
        rw [this]; abel
      rw [hx_eq] at hx
      exact ⟨c + y, (hK_symm y).mpr hx, add_sub_cancel_left c y⟩
  have hK₀_not_para : ¬ Hadwiger3D.IsParallelepiped K₀ := by
    rw [hK₀_eq]
    exact fun hP => hK_not_para ((Hadwiger3D.John.isParallelepiped_image_affine_iff K
      (ContinuousLinearEquiv.refl ℝ _) (-c)).mp hP)
  exact ⟨hK₀_body, hK₀_symm, hK₀_not_para⟩

theorem lassak_1984_centrally_symmetric_3d
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (c : EuclideanSpace ℝ (Fin 3))
    (hK_symm : ∀ x, c + x ∈ K ↔ c - x ∈ K)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 6 → EuclideanSpace ℝ (Fin 3)),
        K ⊆ ⋃ i : Fin 6, (fun x => r • x + v i) '' K := by
  let K₀ : Set (EuclideanSpace ℝ (Fin 3)) := (fun x => x - c) '' K
  obtain ⟨hK₀_body, hK₀_symm, hK₀_not_para⟩ :=
    translate_origin_symm K hK_compact hK_convex hK_interior c hK_symm hK_not_para
  obtain ⟨r, hr0, hr1, w, hcov⟩ :=
    Hadwiger3D.Lassak.lassak_1984_centrally_symmetric_3d_main hK₀_body hK₀_symm hK₀_not_para
  let v : Fin 6 → EuclideanSpace ℝ (Fin 3) := fun j =>
    if h : j.val < 3 then (1 - r) • c + w ⟨j.val, h⟩
    else (1 - r) • c - w ⟨j.val - 3, by omega⟩
  refine ⟨r, hr0, hr1, v, ?_⟩
  intro x hxK
  have hx₀ : x - c ∈ K₀ := ⟨x, hxK, rfl⟩
  have hmem := hcov hx₀
  rw [mem_iUnion] at hmem ⊢
  obtain ⟨i, hi | hi⟩ := hmem
  · obtain ⟨y₀, ⟨y, hyK, rfl⟩, hy_eq⟩ := hi
    refine ⟨⟨i.val, by omega⟩, y, hyK, ?_⟩
    have hlt : i.val < 3 := i.isLt
    simp only [v, hlt, ↓reduceDIte]
    have hsub : x = r • (y - c) + w i + c := eq_add_of_sub_eq hy_eq.symm
    rw [hsub, smul_sub, sub_smul, one_smul]; abel
  · obtain ⟨y₀, ⟨y, hyK, rfl⟩, hy_eq⟩ := hi
    refine ⟨⟨i.val + 3, by omega⟩, y, hyK, ?_⟩
    have hnot : ¬ (i.val + 3 < 3) := by omega
    simp only [v, hnot, ↓reduceDIte]
    have hidx : (⟨i.val + 3 - 3, by omega⟩ : Fin 3) = i := Fin.ext (by dsimp only; omega)
    rw [hidx]
    have hsub : x = r • (y - c) - w i + c := eq_add_of_sub_eq hy_eq.symm
    rw [hsub, smul_sub, sub_smul, one_smul]; abel
end

/- 26. Coordinate cubes and the covering predicate of the statement -/

namespace Cover3
open Set OMA.S_wp_hadwiger_conjecture

abbrev V := Fin 3 → ℝ
def box : Set V := {x | ∀ i, x i ∈ Icc (0:ℝ) 1}

-- The translation term changes by f(v) − s • f(0) when passing a homothet through an
-- affine map f.
lemma affine {K : Set V} {m : ℕ} (f : V ≃ᵃ[ℝ] V) (h : CoveredBy K m) :
    CoveredBy (f '' K) m := by
  obtain ⟨s,v,hs,hc⟩ := h
  refine ⟨s,fun i => f (v i) - s i • f 0,hs,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp (hc hy)
  refine mem_iUnion.mpr ⟨i,f x,⟨x,hx,rfl⟩,?_⟩
  have h1 : f x = f.linear x + f 0 := congrFun f.toAffineMap.decomp x
  have h2 : f (s i • x + v i) = f.linear (s i • x) + f (v i) := f.map_vadd _ _
  rw [h2,h1,map_smul]
  module

def corner (b : Fin 3 → Bool) : V := fun i => if b i then 1 else 0

-- Choose the lower or upper half independently in each coordinate.
lemma box_cover : CoveredBy box 8 := by
  let e : (Fin 3 → Bool) ≃ Fin 8 := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun _ => 1/2, fun j => (1/2:ℝ) • corner (e.symm j), fun _ => by norm_num,?_⟩
  intro y hy
  let b : Fin 3 → Bool := fun i => decide (1 ≤ 2*y i)
  refine mem_iUnion.mpr ⟨e b, (2:ℝ) • y - corner b, ?_, ?_⟩
  · intro i
    obtain ⟨h1,h2⟩ := hy i
    simp [corner,b]
    split <;> constructor <;> linarith
  · simp only [e.symm_apply_apply]
    module

-- Two different Boolean vertices disagree by one in some coordinate. A single copy of
-- scale strictly below one cannot contain both.
lemma box_sharp : ¬ CoveredBy box 7 := by
  rintro ⟨s,v,hs,hc⟩
  have hm : ∀ b, corner b ∈ box := by
    intro b i
    simp [corner]
    split <;> norm_num
  have H : ∀ b, ∃ j, ∃ x ∈ box, s j • x + v j = corner b :=
    fun b => mem_iUnion.mp (hc (hm b))
  choose f x hx he using H
  obtain ⟨b,d,hbd,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hbd
  have h := congrFun (he b) i
  have k := congrFun (he d) i
  rw [← hf] at k
  have ⟨hb0,hb1⟩ := hx b i
  have ⟨hd0,hd1⟩ := hx d i
  have ⟨h0,h1⟩ := hs (f b)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,corner] at h k
  cases hb : b i <;> cases hd : d i <;> simp [hb,hd] at hi h k <;> nlinarith

-- The map x ↦ 2x − 1 takes the coordinate cube onto the centred Euclidean cube.
lemma change_box :
    Hadwiger3D.unitCube = (fun x : V =>
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ((2:ℝ) • x - 1)) '' box := by
  ext y
  constructor
  · intro hy
    refine ⟨fun i => (y i + 1)/2, ?_, ?_⟩
    · intro i
      obtain ⟨h1,h2⟩ := abs_le.mp (hy i)
      exact ⟨by linarith, by linarith⟩
    · ext i
      change 2 * ((y i + 1)/2) - 1 = y i
      ring
  · rintro ⟨x,hx,rfl⟩ i
    change |2 * x i - 1| ≤ 1
    obtain ⟨h1,h2⟩ := hx i
    rw [abs_le]
    constructor <;> linarith

-- Apply the six-copy theorem in Euclidean space. Reuse the six translations cyclically
-- when more indices are requested.
lemma six {K : Set V} (hk : IsCompact K) (hv : Convex ℝ K) (ho : (interior K).Nonempty)
    {c : V} (hc : ∀ x, c + x ∈ K ↔ c - x ∈ K) (hp : ¬IsParallelepiped K)
    {m : ℕ} (hm : 6 ≤ m) : CoveredBy K m := by
  let E := EuclideanSpace.equiv (Fin 3) ℝ
  let L := E.symm '' K
  have ho' : (interior L).Nonempty := by
    rw [show L = E.symm.toHomeomorph '' K from rfl,← Homeomorph.image_interior]
    exact ho.image _
  have hs : ∀ y, E.symm c + y ∈ L ↔ E.symm c - y ∈ L := by
    intro y
    simp only [L,ContinuousLinearEquiv.image_eq_preimage_symm,mem_preimage,map_add,map_sub,
      ContinuousLinearEquiv.symm_symm,ContinuousLinearEquiv.apply_symm_apply]
    exact hc _
  have hn : ¬ Hadwiger3D.IsParallelepiped L := by
    rintro ⟨A,b,he⟩
    have hL : K = E '' L := (E.image_symm_image K).symm
    let d := (LinearEquiv.smulOfNeZero ℝ V 2 (by norm_num)).toAffineEquiv
    let g := (d.trans (AffineEquiv.constVAdd ℝ V (-1))).trans E.symm.toLinearEquiv.toAffineEquiv
    let f := ((g.trans A.toLinearEquiv.toAffineEquiv).trans (AffineEquiv.constVAdd ℝ _ b)).trans
      E.toLinearEquiv.toAffineEquiv
    apply hp
    refine ⟨f,?_⟩
    rw [hL,he,change_box,image_image,image_image]
    change _ = f '' box
    congr 1
    funext x
    change E (A (E.symm ((2:ℝ) • x - 1)) + b) = E (b + A (E.symm (-1 + (2:ℝ) • x)))
    rw [sub_eq_add_neg,add_comm (-1 : V),add_comm b]
  obtain ⟨r,hr,hr',v,hcov⟩ := lassak_1984_centrally_symmetric_3d L
    (hk.image E.symm.continuous) (hv.linear_image E.symm.toLinearEquiv.toLinearMap)
    ho' (E.symm c) hs hn
  let p : Fin m → Fin 6 := fun j => ⟨j.val % 6, Nat.mod_lt _ (by decide)⟩
  refine ⟨fun _ => r,fun j => E (v (p j)),fun _ => ⟨hr,hr'⟩,?_⟩
  intro y hy
  obtain ⟨i,_,⟨x,hx,rfl⟩,he⟩ := mem_iUnion.mp (hcov ⟨y,hy,rfl⟩)
  refine mem_iUnion.mpr ⟨i.castLE hm,x,hx,?_⟩
  have hpi : p (i.castLE hm) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [hpi,map_add,map_smul,ContinuousLinearEquiv.apply_symm_apply] using congrArg E he

end Cover3

open Cover3 OMA.S_wp_hadwiger_conjecture

theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1_H2_R1.H1 := by
  intro K hk hv ho hsym
  obtain ⟨c,hc⟩ := hsym
  by_cases hp : IsParallelepiped K
  · obtain ⟨f,rfl⟩ := hp
    refine ⟨affine f box_cover,iff_of_true ?_ ⟨f,rfl⟩⟩
    intro h
    have h' : CoveredBy (f.symm '' (f '' box)) 7 := affine f.symm h
    have he : f.symm '' (f '' box) = box := f.symm.toEquiv.image_symm_image box
    exact box_sharp (he ▸ h')
  · exact ⟨six hk hv ho hc hp (by decide), iff_of_false
      (not_not.mpr (six hk hv ho hc hp (by decide))) hp⟩
