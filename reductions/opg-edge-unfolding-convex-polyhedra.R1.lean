import OMAStatements.S_opg_edge_unfolding_convex_polyhedra

-- Reduction opg-edge-unfolding-convex-polyhedra.R1 of opg-edge-unfolding-convex-polyhedra

/-!
Durer-Shephard Edge-Unfolding Conjecture: 3D Polyhedral Foundations, Planar Isometry
Equivariance, and Simplicial vs Non-Simplicial Facet Split

This reduction establishes unconditional geometric and combinatorial properties of
three-dimensional convex polyhedra and their edge unfoldings in
`OMA.S_opg_edge_unfolding_convex_polyhedra`, then splits the conjecture into simplicial and
non-simplicial polyhedra:

1. **Full-dimensional vertex and facet lower bounds (`four_le_card_vertices`,
   `mem_facets_iff`, `facet_card_ge_three`, `isEdge_symm`)**:
   using an interior ball inside `convexHull ℝ P.vertices` and `Module.finrank ℝ Point3 = 3`,
   every `P : ConvexPolyhedron` has at least `4` vertices (`4 ≤ P.vertices.card`), every
   `F ∈ facets P` satisfies `3 ≤ F.card ∧ F ⊆ P.vertices ∧ ¬ Collinear ℝ F`, and `IsEdge P`
   is symmetric.
2. **Global planar Euclidean isometry equivariance (`exists_isometry_comp_unfolding`)**:
   via the Mazur-Ulam theorem (`IsometryEquiv.toRealAffineIsometryEquiv`), post-composing all
   face placements of an `EdgeUnfolding P C` by any planar isometry `g : Point2 ≃ᵢ Point2`
   preserves face rigidity, uncut-edge agreement, and pairwise disjointness of unfolded face
   interiors.
3. **Two-regime facet-combinatorics split (`4 ≤ P.vertices.card`)**:
   - `H1`: simplicial convex 3-polyhedra (`∀ F ∈ facets P, F.card = 3`).
   - `H2`: non-simplicial convex 3-polyhedra (`∃ F ∈ facets P, 4 ≤ F.card`).
-/

namespace OMA.R_opg_edge_unfolding_convex_polyhedra_R1

open OMA.S_opg_edge_unfolding_convex_polyhedra

private lemma four_le_card_vertices (P : ConvexPolyhedron) : 4 ≤ P.vertices.card := by
  obtain ⟨c, hc⟩ := P.full_dimensional
  have hc_hull : c ∈ convexHull ℝ (P.vertices : Set Point3) := interior_subset hc
  have hne : P.vertices.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at hc_hull
    exact hc_hull
  obtain ⟨p₀, hp₀⟩ := hne
  let T : Finset Point3 := (P.vertices.erase p₀).image (fun x => x - p₀)
  let W : Submodule ℝ Point3 := Submodule.span ℝ (T : Set Point3)
  have hverts_sub : (P.vertices : Set Point3) ⊆ {x : Point3 | x - p₀ ∈ W} := by
    intro x hx
    rw [Finset.mem_coe] at hx
    change x - p₀ ∈ W
    by_cases hxp : x = p₀
    · rw [hxp, sub_self]
      exact W.zero_mem
    · refine Submodule.subset_span ?_
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨x, Finset.mem_erase.mpr ⟨hxp, hx⟩, rfl⟩
  have hconv : Convex ℝ {x : Point3 | x - p₀ ∈ W} := by
    intro x hx y hy a b _ _ hab
    change (a • x + b • y) - p₀ ∈ W
    have heq : (a • x + b • y) - p₀ = a • (x - p₀) + b • (y - p₀) := by
      calc (a • x + b • y) - p₀
          = (a • x + b • y) - (1 : ℝ) • p₀ := by rw [one_smul]
        _ = (a • x + b • y) - (a + b) • p₀ := by rw [hab]
        _ = a • (x - p₀) + b • (y - p₀) := by
            rw [add_smul, smul_sub, smul_sub]
            abel
    rw [heq]
    exact W.add_mem (W.smul_mem a hx) (W.smul_mem b hy)
  have hhull_sub : convexHull ℝ (P.vertices : Set Point3) ⊆ {x : Point3 | x - p₀ ∈ W} :=
    convexHull_min hverts_sub hconv
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  have hc_mem : c - p₀ ∈ W := hhull_sub (hball (Metric.mem_ball_self hr))
  have hW_top : W = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    let t : ℝ := r / (2 * (‖v‖ + 1))
    have hdenom : 0 < 2 * (‖v‖ + 1) := by positivity
    have ht_pos : 0 < t := div_pos hr hdenom
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hdist : dist (c + t • v) c < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
      have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
      nlinarith
    have hcv_mem : (c + t • v) - p₀ ∈ W := hhull_sub (hball (Metric.mem_ball.mpr hdist))
    have htv_mem : t • v ∈ W := by
      have hdiff : ((c + t • v) - p₀) - (c - p₀) = t • v := by abel
      rw [← hdiff]
      exact W.sub_mem hcv_mem hc_mem
    have hv_eq : t⁻¹ • (t • v) = v := inv_smul_smul₀ ht_ne v
    rw [← hv_eq]
    exact W.smul_mem t⁻¹ htv_mem
  have hfinrank_top : Module.finrank ℝ (⊤ : Submodule ℝ Point3) = 3 := by
    rw [finrank_top]
    simp [Point3]
  have hfinrank_W : Module.finrank ℝ W ≤ T.card :=
    finrank_span_finset_le_card T
  rw [hW_top, hfinrank_top] at hfinrank_W
  have hT_card : T.card ≤ (P.vertices.erase p₀).card := Finset.card_image_le
  have herase_card : (P.vertices.erase p₀).card + 1 = P.vertices.card :=
    Finset.card_erase_add_one hp₀
  omega

private lemma mem_facets_iff (P : ConvexPolyhedron) (F : Finset Point3) :
    F ∈ facets P ↔ IsFacet P F := by
  unfold facets
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

private lemma facet_card_ge_three {P : ConvexPolyhedron} {F : Finset Point3}
    (hF : F ∈ facets P) :
    3 ≤ F.card ∧ F ⊆ P.vertices ∧ ¬ Collinear ℝ (F : Set Point3) := by
  have h := (mem_facets_iff P F).mp hF
  obtain ⟨_, _, _, _, _, hcard, hcol⟩ := h.2
  exact ⟨hcard, h.1, hcol⟩

private lemma isEdge_symm {P : ConvexPolyhedron} {x y : Point3}
    (h : IsEdge P x y) : IsEdge P y x := by
  obtain ⟨hx, hy, hxy, F, G, hF, hG, hFG, hxF, hyF, hxG, hyG, hseg⟩ := h
  refine ⟨hy, hx, hxy.symm, F, G, hF, hG, hFG, hyF, hxF, hyG, hxG, ?_⟩
  rw [segment_symm ℝ y x]
  exact hseg

private lemma exists_isometry_comp_unfolding {P : ConvexPolyhedron}
    {C : Finset (Finset Point3)} (g : Point2 ≃ᵢ Point2) (u : EdgeUnfolding P C) :
    ∃ u' : EdgeUnfolding P C, ∀ F x, u'.place F x = g (u.place F x) := by
  refine ⟨{
    place := fun F x => g (u.place F x)
    rigid := by
      intro F hF x hx y hy
      rw [g.dist_eq]
      exact u.rigid F hF x hx y hy
    agree_across_uncut_edges := by
      intro F hF G hG e he hedge hFG hnotC x hx
      exact congrArg g (u.agree_across_uncut_edges F hF G hG e he hedge hFG hnotC x hx)
    interiors_disjoint := by
      intro F hF G hG hFG
      have hdisj := u.interiors_disjoint F hF G hG hFG
      have himg : ∀ H : Finset Point3,
          (H.image (fun x => g (u.place H x)) : Set Point2) =
            g '' (H.image (fun x => u.place H x) : Set Point2) := by
        intro H
        ext y
        simp only [Finset.mem_coe, Finset.mem_image, Set.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨u.place H x, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
      have hset : ∀ S : Set Point2,
          interior (convexHull ℝ (g '' S)) = g '' interior (convexHull ℝ S) := by
        intro S
        have hconv : convexHull ℝ (g '' S) = g '' convexHull ℝ S := by
          simpa using
            ((g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap).image_convexHull S).symm
        rw [hconv]
        simpa using (g.toHomeomorph.image_interior (convexHull ℝ S)).symm
      rw [himg F, himg G, hset, hset]
      rw [Set.disjoint_left] at hdisj ⊢
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have heq : a = b := g.injective hab.symm
      subst heq
      exact hdisj ha hb
  }, fun _ _ => rfl⟩

private lemma anchored_unfolding_of_hasUnfolding {P : ConvexPolyhedron}
    (h : HasNonoverlappingEdgeUnfolding P) : HasNonoverlappingEdgeUnfolding P := by
  obtain ⟨C, htree, ⟨u⟩⟩ := h
  obtain ⟨u', _⟩ :=
    exists_isometry_comp_unfolding (IsometryEquiv.vaddConst (-u.place ∅ 0)) u
  exact ⟨C, htree, ⟨u'⟩⟩

/-- Nonoverlapping edge-unfolding for simplicial three-dimensional convex polyhedra
(`∀ F ∈ facets P, F.card = 3`), with `4 ≤ P.vertices.card` and edge symmetry supplied. -/
def H1 : Prop :=
  ∀ P : ConvexPolyhedron,
    4 ≤ P.vertices.card →
    (∀ x y : Point3, IsEdge P x y → IsEdge P y x) →
    (∀ F ∈ facets P, F.card = 3) →
    HasNonoverlappingEdgeUnfolding P

/-- Nonoverlapping edge-unfolding for non-simplicial three-dimensional convex polyhedra
(`∃ F ∈ facets P, 4 ≤ F.card`), with `4 ≤ P.vertices.card` and edge symmetry supplied. -/
def H2 : Prop :=
  ∀ P : ConvexPolyhedron,
    4 ≤ P.vertices.card →
    (∀ x y : Point3, IsEdge P x y → IsEdge P y x) →
    (∃ F ∈ facets P, 4 ≤ F.card) →
    HasNonoverlappingEdgeUnfolding P

theorem main : H1 → H2 → type_of% @OMA.S_opg_edge_unfolding_convex_polyhedra.main := by
  intro h1 h2 P
  have hv4 : 4 ≤ P.vertices.card := four_le_card_vertices P
  have hsymm : ∀ x y : Point3, IsEdge P x y → IsEdge P y x := fun _ _ h => isEdge_symm h
  rcases Classical.em (∀ F ∈ facets P, F.card = 3) with hsimp | hnosimp
  · exact anchored_unfolding_of_hasUnfolding (h1 P hv4 hsymm hsimp)
  · have hex4 : ∃ F ∈ facets P, 4 ≤ F.card := by
      by_contra hnone
      apply hnosimp
      intro F hF
      have hge3 : 3 ≤ F.card := (facet_card_ge_three hF).1
      have hlt4 : ¬ 4 ≤ F.card := fun h4 => hnone ⟨F, hF, h4⟩
      omega
    exact anchored_unfolding_of_hasUnfolding (h2 P hv4 hsymm hex4)

end OMA.R_opg_edge_unfolding_convex_polyhedra_R1
