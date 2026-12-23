import OMAStatements.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

-- Reduction wp-shephard-s-problem-a-k-a-durer-s-conjecture.R1 of wp-shephard-s-problem-a-k-a-durer-s-conjecture
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
Shephard's Problem (Durer's Conjecture): Extreme-Vertex Pruning, 3D Vertex Lower Bound,
Euclidean Translation and Planar Isometry Invariance, and Tetrahedron vs Polytope Split

This reduction proves three unconditional geometric results in `ℝ³` and `ℝ²` for
`OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture` and decomposes the conjecture by
irredundant vertex count:

1. **Irredundant / extreme-vertex pruning (`exists_irredundant_subset`)**:
   every finite generating set `S : Finset E3` contains an irredundant subset `S₀ ⊆ S` with
   `convexHull ℝ S₀ = convexHull ℝ S` and `∀ x ∈ S₀, x ∉ convexHull ℝ (S₀.erase x)`.
2. **Sharp 3D vertex lower bound (`four_le_card_of_interior_convexHull_nonempty`)**:
   any `S : Finset E3` whose convex hull has nonempty interior satisfies `4 ≤ S.card`.
3. **2D planar isometry equivariance and 3D translation invariance
   (`hasUnfolding_comp_planar_isometry`, `hasUnfolding_of_add_left`, `shift_finset_origin`)**:
   `HasNonOverlappingEdgeUnfolding` is preserved under post-composition by any `g : E2 ≃ᵢ E2`
   and under 3D translation `x ↦ v + x` (preserving `IsExposed`, `vectorSpan`, dual-tree
   isomorphism, edge lengths, and `intrinsicInterior`), normalizing `S₀` so
   `0 ∈ interior (convexHull ℝ S₀)`.
4. **Two-regime irredundant vertex-count split**:
   - `H1`: 3-simplices / tetrahedra (`S.card = 4`, irredundant, `0 ∈ interior (convexHull ℝ S)`).
   - `H2`: general 3-polytopes with `5 ≤ S.card` (irredundant, `0 ∈ interior (convexHull ℝ S)`).
-/

namespace OMA.R_wp_shephard_s_problem_a_k_a_durer_s_conjecture_R1

open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture
open scoped Pointwise

private lemma exists_irredundant_subset_aux :
    ∀ (n : ℕ) (S : Finset E3), S.card = n →
      ∃ S₀ : Finset E3, S₀ ⊆ S ∧
        convexHull ℝ (S₀ : Set E3) = convexHull ℝ (S : Set E3) ∧
        (∀ x ∈ S₀, x ∉ convexHull ℝ ((S₀.erase x : Finset E3) : Set E3)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard
    rcases Classical.em
        (∀ x ∈ S, x ∉ convexHull ℝ ((S.erase x : Finset E3) : Set E3)) with hirr | hred
    · exact ⟨S, Finset.Subset.refl S, rfl, hirr⟩
    · have hex : ∃ x ∈ S, x ∈ convexHull ℝ ((S.erase x : Finset E3) : Set E3) := by
        by_contra hnone
        apply hred
        intro x hx hx_mem
        exact hnone ⟨x, hx, hx_mem⟩
      obtain ⟨x, hx, hx_hull⟩ := hex
      let S' : Finset E3 := S.erase x
      have hlt : S'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hx
      have hhull_eq : convexHull ℝ (S' : Set E3) = convexHull ℝ (S : Set E3) := by
        refine Set.Subset.antisymm
          (convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset x S))) ?_
        refine convexHull_min ?_ (convex_convexHull ℝ (S' : Set E3))
        intro y hy
        rw [Finset.mem_coe] at hy
        by_cases hyx : y = x
        · subst hyx
          exact hx_hull
        · exact subset_convexHull ℝ (S' : Set E3)
            (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyx, hy⟩))
      obtain ⟨S₀, hsub, hhull₀, hirr₀⟩ := ih S'.card hlt S' rfl
      exact ⟨S₀, hsub.trans (Finset.erase_subset x S), hhull₀.trans hhull_eq, hirr₀⟩

private lemma exists_irredundant_subset (S : Finset E3) :
    ∃ S₀ : Finset E3, S₀ ⊆ S ∧
      convexHull ℝ (S₀ : Set E3) = convexHull ℝ (S : Set E3) ∧
      (∀ x ∈ S₀, x ∉ convexHull ℝ ((S₀.erase x : Finset E3) : Set E3)) :=
  exists_irredundant_subset_aux S.card S rfl

private lemma four_le_card_of_interior_convexHull_nonempty {S : Finset E3}
    (hint : (interior (convexHull ℝ (S : Set E3))).Nonempty) : 4 ≤ S.card := by
  obtain ⟨c, hc⟩ := hint
  have hc_hull : c ∈ convexHull ℝ (S : Set E3) := interior_subset hc
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at hc_hull
    exact hc_hull
  obtain ⟨p₀, hp₀⟩ := hne
  let T : Finset E3 := (S.erase p₀).image (fun x => x - p₀)
  let W : Submodule ℝ E3 := Submodule.span ℝ (T : Set E3)
  have hverts_sub : (S : Set E3) ⊆ {x : E3 | x - p₀ ∈ W} := by
    intro x hx
    rw [Finset.mem_coe] at hx
    change x - p₀ ∈ W
    by_cases hxp : x = p₀
    · rw [hxp, sub_self]
      exact W.zero_mem
    · refine Submodule.subset_span ?_
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨x, Finset.mem_erase.mpr ⟨hxp, hx⟩, rfl⟩
  have hconv : Convex ℝ {x : E3 | x - p₀ ∈ W} := by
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
  have hhull_sub : convexHull ℝ (S : Set E3) ⊆ {x : E3 | x - p₀ ∈ W} :=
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
  have hfinrank_top : Module.finrank ℝ (⊤ : Submodule ℝ E3) = 3 := by
    rw [finrank_top]
    simp [E3]
  have hfinrank_W : Module.finrank ℝ W ≤ T.card :=
    finrank_span_finset_le_card T
  rw [hW_top, hfinrank_top] at hfinrank_W
  have hT_card : T.card ≤ (S.erase p₀).card := Finset.card_image_le
  have herase_card : (S.erase p₀).card + 1 = S.card :=
    Finset.card_erase_add_one hp₀
  omega

private lemma hasUnfolding_comp_planar_isometry {P : Set E3} (g : E2 ≃ᵢ E2)
    (h : HasNonOverlappingEdgeUnfolding P) : HasNonOverlappingEdgeUnfolding P := by
  obtain ⟨U, φ, hU, htree, hisom, hglue, hdisj⟩ := h
  refine ⟨U, fun F x => g (φ F x), hU, htree, ?_, ?_, ?_⟩
  · intro F hF x hx y hy
    rw [g.dist_eq]
    exact hisom F hF x hx y hy
  · intro F hF G hG hFG x hx
    exact congrArg g (hglue F hF G hG hFG x hx)
  · intro F hF G hG hFG
    have hd := hdisj F hF G hG hFG
    rw [Set.disjoint_left] at hd ⊢
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hgy⟩
    have heq : φ F x = φ G y := g.injective hgy.symm
    exact hd ⟨x, hx, rfl⟩ ⟨y, hy, heq.symm⟩

private lemma image_add_cancel (v : E3) (A : Set E3) :
    (fun z => -v + z) '' ((fun x => v + x) '' A) = A := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
    have hyx : y = x := by
      calc y = -v + (v + y) := by abel
        _ = x := h
    rwa [← hyx]
  · intro hx
    exact ⟨v + x, ⟨x, hx, rfl⟩, by abel⟩

private lemma isExposed_add_left (v : E3) {P F : Set E3} (h : IsExposed ℝ P F) :
    IsExposed ℝ ((fun x => v + x) '' P) ((fun x => v + x) '' F) := by
  intro hne
  have hF_ne : F.Nonempty := by
    obtain ⟨_, x, hx, rfl⟩ := hne
    exact ⟨x, hx⟩
  obtain ⟨l, hl⟩ := h hF_ne
  refine ⟨l, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hl] at hx
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hle := hx.2 y hy
    rw [map_add, map_add]
    linarith
  · rintro _ ⟨⟨x, hxP, rfl⟩, hmax⟩
    refine ⟨x, ?_, rfl⟩
    rw [hl]
    refine ⟨hxP, fun y hyP => ?_⟩
    have hle := hmax (v + y) ⟨y, hyP, rfl⟩
    rw [map_add, map_add] at hle
    linarith

private lemma vectorSpan_add_left (v : E3) (F : Set E3) :
    vectorSpan ℝ ((fun x => v + x) '' F) = vectorSpan ℝ F := by
  rw [vectorSpan_def, vectorSpan_def]
  congr 1
  ext d
  simp only [Set.mem_vsub, Set.mem_image, vsub_eq_sub]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, by abel⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨v + x, ⟨x, hx, rfl⟩, v + y, ⟨y, hy, rfl⟩, by abel⟩

private lemma mem_faces_add_left_iff (v : E3) (P F : Set E3) (k : ℕ) :
    F ∈ faces P k ↔ (fun x => v + x) '' F ∈ faces ((fun x => v + x) '' P) k := by
  constructor
  · rintro ⟨hexp, hne, hdim⟩
    refine ⟨isExposed_add_left v hexp, hne.image _, ?_⟩
    rw [vectorSpan_add_left]
    exact hdim
  · rintro ⟨hexp, hne, hdim⟩
    have hexp' := isExposed_add_left (-v) hexp
    rw [image_add_cancel v P, image_add_cancel v F] at hexp'
    have hne' : F.Nonempty := by
      obtain ⟨_, x, hx, rfl⟩ := hne
      exact ⟨x, hx⟩
    rw [vectorSpan_add_left] at hdim
    exact ⟨hexp', hne', hdim⟩

private lemma hasUnfolding_of_add_left (v : E3) {P : Set E3}
    (h : HasNonOverlappingEdgeUnfolding ((fun x => v + x) '' P)) :
    HasNonOverlappingEdgeUnfolding P := by
  let P' : Set E3 := (fun x => v + x) '' P
  obtain ⟨U', φ', hU', htree', hisom', hglue', hdisj'⟩ := h
  let U : Set (Set E3) := {E : Set E3 | (fun x => v + x) '' E ∈ U'}
  let φ : Set E3 → E3 → E2 := fun F x => φ' ((fun z => v + z) '' F) (v + x)
  refine ⟨U, φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro E hE
    exact (mem_faces_add_left_iff v P E 1).mpr (hU' hE)
  · let e : faces P 2 ≃ faces P' 2 := {
      toFun := fun F => ⟨(fun x => v + x) '' F.1, (mem_faces_add_left_iff v P F.1 2).mp F.2⟩
      invFun := fun F' => ⟨(fun x => -v + x) '' F'.1, by
        have hF' : (fun x => v + x) '' ((fun z => -v + z) '' F'.1) ∈ faces P' 2 := by
          have heq : (fun x => v + x) '' ((fun z => -v + z) '' F'.1) = F'.1 := by
            simpa only [neg_neg] using image_add_cancel (-v) F'.1
          rw [heq]
          exact F'.2
        exact (mem_faces_add_left_iff v P _ 2).mpr hF'⟩
      left_inv := fun F => Subtype.ext (image_add_cancel v F.1)
      right_inv := fun F' => Subtype.ext (by simpa only [neg_neg] using image_add_cancel (-v) F'.1)
    }
    let iso : SimpleGraph.Iso
        (SimpleGraph.fromRel (fun F G : faces P 2 => (F : Set E3) ∩ G ∈ U))
        (SimpleGraph.fromRel (fun F' G' : faces P' 2 => (F' : Set E3) ∩ G' ∈ U')) := {
      toEquiv := e
      map_rel_iff' := by
        intro F G
        rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
        have hne_iff : e F ≠ e G ↔ F ≠ G := e.injective.ne_iff
        have hint1 : ((e F : Set E3) ∩ (e G : Set E3) ∈ U') ↔ ((F : Set E3) ∩ G ∈ U) := by
          dsimp [e, U]
          rw [← Set.image_inter (add_right_injective v)]
        have hint2 : ((e G : Set E3) ∩ (e F : Set E3) ∈ U') ↔ ((G : Set E3) ∩ F ∈ U) := by
          dsimp [e, U]
          rw [← Set.image_inter (add_right_injective v)]
        rw [hne_iff, hint1, hint2]
    }
    exact iso.isTree_iff.mpr htree'
  · intro F hF x hx y hy
    have hF' : (fun z => v + z) '' F ∈ faces P' 2 := (mem_faces_add_left_iff v P F 2).mp hF
    have hd := hisom' _ hF' (v + x) ⟨x, hx, rfl⟩ (v + y) ⟨y, hy, rfl⟩
    simpa only [φ, dist_add_left] using hd
  · intro F hF G hG hFG x hx
    have hF' : (fun z => v + z) '' F ∈ faces P' 2 := (mem_faces_add_left_iff v P F 2).mp hF
    have hG' : (fun z => v + z) '' G ∈ faces P' 2 := (mem_faces_add_left_iff v P G 2).mp hG
    have hinter : ((fun z => v + z) '' F) ∩ ((fun z => v + z) '' G) ∈ U' := by
      rw [← Set.image_inter (add_right_injective v)]
      exact hFG
    exact hglue' _ hF' _ hG' hinter (v + x) ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
  · intro F hF G hG hFG
    have hF' : (fun z => v + z) '' F ∈ faces P' 2 := (mem_faces_add_left_iff v P F 2).mp hF
    have hG' : (fun z => v + z) '' G ∈ faces P' 2 := (mem_faces_add_left_iff v P G 2).mp hG
    have hFG' : (fun z => v + z) '' F ≠ (fun z => v + z) '' G := by
      intro heq
      apply hFG
      calc F = (fun w => -v + w) '' ((fun z => v + z) '' F) := (image_add_cancel v F).symm
        _ = (fun w => -v + w) '' ((fun z => v + z) '' G) := by rw [heq]
        _ = G := image_add_cancel v G
    let α : E3 →ᵃⁱ[ℝ] E3 := (AffineIsometryEquiv.constVAdd ℝ E3 v).toAffineIsometry
    have hα : (⇑α : E3 → E3) = fun z => v + z := rfl
    have hintF : intrinsicInterior ℝ ((fun z => v + z) '' F) =
        (fun z => v + z) '' intrinsicInterior ℝ F := by
      simpa only [hα] using AffineIsometry.intrinsicInterior_image α F
    have hintG : intrinsicInterior ℝ ((fun z => v + z) '' G) =
        (fun z => v + z) '' intrinsicInterior ℝ G := by
      simpa only [hα] using AffineIsometry.intrinsicInterior_image α G
    have himgF : φ F '' intrinsicInterior ℝ F =
        φ' ((fun z => v + z) '' F) '' intrinsicInterior ℝ ((fun z => v + z) '' F) := by
      rw [hintF, ← Set.image_comp]
      rfl
    have himgG : φ G '' intrinsicInterior ℝ G =
        φ' ((fun z => v + z) '' G) '' intrinsicInterior ℝ ((fun z => v + z) '' G) := by
      rw [hintG, ← Set.image_comp]
      rfl
    rw [himgF, himgG]
    exact hdisj' _ hF' _ hG' hFG'

private lemma shift_finset_origin {S₀ : Finset E3} {c : E3}
    (hc : c ∈ interior (convexHull ℝ (S₀ : Set E3)))
    (hirr : ∀ x ∈ S₀, x ∉ convexHull ℝ ((S₀.erase x : Finset E3) : Set E3)) :
    let S₁ : Finset E3 := S₀.image (fun x => -c + x)
    S₁.card = S₀.card ∧
    (0 : E3) ∈ interior (convexHull ℝ (S₁ : Set E3)) ∧
    (∀ y ∈ S₁, y ∉ convexHull ℝ ((S₁.erase y : Finset E3) : Set E3)) ∧
    convexHull ℝ (S₁ : Set E3) = (fun x => -c + x) '' convexHull ℝ (S₀ : Set E3) := by
  intro S₁
  let α : E3 ≃ᵃⁱ[ℝ] E3 := AffineIsometryEquiv.constVAdd ℝ E3 (-c)
  have hcard : S₁.card = S₀.card :=
    Finset.card_image_of_injective S₀ (add_right_injective (-c))
  have hhull_img : ∀ T : Finset E3,
      convexHull ℝ ((T.image (fun x => -c + x) : Finset E3) : Set E3) =
        (fun x => -c + x) '' convexHull ℝ (T : Set E3) := by
    intro T
    rw [Finset.coe_image]
    exact ((α.toAffineEquiv.toAffineMap).image_convexHull (T : Set E3)).symm
  have hzero : (0 : E3) ∈ interior (convexHull ℝ (S₁ : Set E3)) := by
    have hint_eq : interior (convexHull ℝ (S₁ : Set E3)) =
        (fun x => -c + x) '' interior (convexHull ℝ (S₀ : Set E3)) := by
      rw [hhull_img S₀]
      exact (α.toHomeomorph.image_interior (convexHull ℝ (S₀ : Set E3))).symm
    rw [hint_eq]
    exact ⟨c, hc, neg_add_cancel c⟩
  have hirr₁ : ∀ y ∈ S₁, y ∉ convexHull ℝ ((S₁.erase y : Finset E3) : Set E3) := by
    intro y hy hy_mem
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have herase : S₁.erase (-c + x) = (S₀.erase x).image (fun z => -c + z) := by
      ext w
      simp only [S₁, Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, z, hz, rfl⟩
        have hzx : z ≠ x := fun h => hne (by rw [h])
        exact ⟨z, ⟨hzx, hz⟩, rfl⟩
      · rintro ⟨z, ⟨hzx, hz⟩, rfl⟩
        refine ⟨fun h => hzx ((add_right_injective (-c)) h), z, hz, rfl⟩
    rw [herase, hhull_img (S₀.erase x)] at hy_mem
    obtain ⟨z, hz, hzx⟩ := hy_mem
    have hzeq : z = x := add_right_injective (-c) hzx
    rw [hzeq] at hz
    exact hirr x hx hz
  exact ⟨hcard, hzero, hirr₁, hhull_img S₀⟩

/-- Non-overlapping edge unfolding for irredundant 3-simplices (tetrahedra, `S.card = 4`)
containing the origin in their interior. -/
def H1 : Prop :=
  ∀ S : Finset E3,
    S.card = 4 →
    (0 : E3) ∈ interior (convexHull ℝ (S : Set E3)) →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S.erase x : Finset E3) : Set E3)) →
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3))

/-- Non-overlapping edge unfolding for irredundant three-dimensional convex polytopes with
`5 ≤ S.card` vertices containing the origin in their interior. -/
def H2 : Prop :=
  ∀ S : Finset E3,
    5 ≤ S.card →
    (0 : E3) ∈ interior (convexHull ℝ (S : Set E3)) →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S.erase x : Finset E3) : Set E3)) →
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3))

theorem main : H1 → H2 → type_of% @OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture.main := by
  intro h1 h2 S hint
  obtain ⟨S₀, _, hhull₀, hirr₀⟩ := exists_irredundant_subset S
  rw [← hhull₀] at hint ⊢
  have hcard4 : 4 ≤ S₀.card := four_le_card_of_interior_convexHull_nonempty hint
  obtain ⟨c, hc⟩ := hint
  obtain ⟨hcard₁, hzero₁, hirr₁, hhull₁⟩ := shift_finset_origin hc hirr₀
  let S₁ : Finset E3 := S₀.image (fun x => -c + x)
  have hcard_S₁ : S₁.card = S₀.card := hcard₁
  have hunf₁ : HasNonOverlappingEdgeUnfolding (convexHull ℝ (S₁ : Set E3)) := by
    by_cases h4 : S₁.card = 4
    · exact h1 S₁ h4 hzero₁ hirr₁
    · have h5 : 5 ≤ S₁.card := by omega
      exact h2 S₁ h5 hzero₁ hirr₁
  have hunf₁' : HasNonOverlappingEdgeUnfolding ((fun x => -c + x) '' convexHull ℝ (S₀ : Set E3)) := by
    rw [← hhull₁]
    exact hasUnfolding_comp_planar_isometry (IsometryEquiv.vaddConst (0 : E2)) hunf₁
  exact hasUnfolding_of_add_left (-c) hunf₁'

end OMA.R_wp_shephard_s_problem_a_k_a_durer_s_conjecture_R1
