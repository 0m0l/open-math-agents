-- Credit: @MBimrose
import OMAStatements.S_mo_296585

/-!
# Reduction mo-296585.R2 — the support half is discharged, the convexity and nesting structure is open

Target (mo-296585): for simple closed planar curves `γ`, `δ` with the property that translating `γ`
so that its `s`-th point meets the `s`-th point of `δ` leaves that point as their only intersection,
there are planar convex bodies `G`, `D` with `Set.range γ = frontier G`, `Set.range δ = frontier D`
and a nonzero common supporting functional at every pair of corresponding points.

This file proves `H1 → H2 → target` in full:
* `H1` (the convexity step): the hypothesis of the target forces both curves to be the frontiers of
  planar convex bodies.
* `H2` (the nesting step): for convex bodies whose frontiers are the two curves, the translate of
  `G` carrying `γ s` to `δ s` either contains `D`, or is contained in `D`, or misses the interior
  of `D`. This is the standard dichotomy for two convex bodies whose boundaries meet in the single
  point `δ s` (if the interiors meet and neither body contains the other, the boundaries cross in at
  least two points).
* the remaining step `H1 → H2 → target` is proved here: `convex_case` turns the convex bodies and
  the nesting dichotomy into the common supporting functionals, with no Jordan curve theorem.

Only Mathlib is used: `geometric_hahn_banach_open_point` and
`geometric_hahn_banach_of_nonempty_interior` for the separation steps,
`Convex.closure_interior_eq_closure_of_nonempty_interior` and `Homeomorph.image_interior` for the
interior of a convex body and of its translate.
-/

namespace OMA.R_mo_296585_R2

open OMA.S_mo_296585

open Set

/-- W1: at a boundary point of a convex body there is a nonzero linear functional which is maximized
there. `geometric_hahn_banach_open_point` separates the point from the open convex interior, and
continuity upgrades the strict inequality to the closed body. -/
lemma support_at_frontier (K : Set Plane) (hK : IsConvexBody K) {x : Plane} (hx : x ∈ frontier K) :
    ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ ∀ y ∈ K, ℓ y ≤ ℓ x := by
  obtain ⟨hKcpt, hKconv, hKint⟩ := hK
  have hKcl : IsClosed K := hKcpt.isClosed
  have hxK : x ∈ K := by
    rw [← hKcl.closure_eq]
    exact frontier_subset_closure hx
  have hxnot : x ∉ interior K := by
    have h := hx
    rw [frontier, hKcl.closure_eq] at h
    exact h.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hKconv.interior isOpen_interior hxnot
  refine ⟨f.toLinearMap, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hKint
    intro h0
    have hfa : f a = 0 := by simpa using LinearMap.congr_fun h0 a
    have hfx : f x = 0 := by simpa using LinearMap.congr_fun h0 x
    linarith [hf a ha]
  · intro y hy
    have hsub : interior K ⊆ {z : Plane | f z ≤ f x} := fun z hz => (hf z hz).le
    have hcl : IsClosed {z : Plane | f z ≤ f x} := isClosed_le f.continuous continuous_const
    have hcls : closure (interior K) ⊆ {z : Plane | f z ≤ f x} := hcl.closure_subset_iff.2 hsub
    rw [hKconv.closure_interior_eq_closure_of_nonempty_interior hKint, hKcl.closure_eq] at hcls
    simpa using hcls hy

/-- W3: the frontier of a translate of a set is the translate of its frontier. -/
lemma translate_frontier (K : Set Plane) (v : Plane) :
    frontier ((fun x : Plane => x + v) '' K) = (fun x : Plane => x + v) '' frontier K := by
  simpa using (Homeomorph.image_frontier (Homeomorph.addRight v) K).symm

/-- W2: two convex bodies with a common point `p` and disjoint interiors admit a nonzero functional
which is maximized over the first body at `p` and minimized over the second body at `p`. -/
lemma touching_separated (A B : Set Plane) (hA : IsConvexBody A) (hB : IsConvexBody B) {p : Plane}
    (hpA : p ∈ A) (hpB : p ∈ B) (hint : A ∩ interior B = ∅) :
    ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ (∀ y ∈ A, ℓ y ≤ ℓ p) ∧ (∀ y ∈ B, ℓ p ≤ ℓ y) := by
  obtain ⟨hAc, hAcv, hAi⟩ := hA
  obtain ⟨hBc, hBcv, hBi⟩ := hB
  have hdisj : Disjoint (interior A) B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have hcl : closure (interior B) = B := by
      rw [hBcv.closure_interior_eq_closure_of_nonempty_interior hBi, hBc.isClosed.closure_eq]
    have hxcl : x ∈ closure (interior B) := by rw [hcl]; exact hxB
    obtain ⟨y, hyA, hyB⟩ := mem_closure_iff.1 hxcl (interior A) isOpen_interior hxA
    have hy : y ∈ A ∩ interior B := ⟨interior_subset hyA, hyB⟩
    rw [hint] at hy
    exact hy
  obtain ⟨f, u, hfne, hfA, hfB⟩ :=
    geometric_hahn_banach_of_nonempty_interior hAcv hBcv hdisj hAi ⟨p, hpB⟩
  have hfp : f p = u := le_antisymm (hfA p hpA) (hfB p hpB)
  refine ⟨f.toLinearMap, ?_, ?_, ?_⟩
  · intro h
    apply hfne
    ext y
    simpa using congrArg (fun g : Plane →ₗ[ℝ] ℝ => g y) h
  · intro y hy
    show f y ≤ f p
    rw [hfp]
    exact hfA y hy
  · intro y hy
    show f p ≤ f y
    rw [hfp]
    exact hfB y hy

/-- A translate of a planar convex body is a planar convex body. -/
lemma isConvexBody_translate (K : Set Plane) (v : Plane) (hK : IsConvexBody K) :
    IsConvexBody ((fun x : Plane => x + v) '' K) := by
  obtain ⟨hKc, hKcv, hKi⟩ := hK
  refine ⟨hKc.image (by fun_prop), ?_, ?_⟩
  · simpa [add_comm] using hKcv.translate v
  · have himg := Homeomorph.image_interior (Homeomorph.addRight v) K
    simp only [Homeomorph.coe_addRight] at himg
    obtain ⟨a, ha⟩ := hKi
    refine ⟨a + v, ?_⟩
    rw [← himg]
    exact ⟨a, ha, rfl⟩

/-- W4 (SUPPORT HALF): with convex bodies attached to the two curves and the one-sided nesting of the
translated body, every pair of corresponding points shares a nonzero supporting functional. -/
lemma convex_case (γ δ : Circle → Plane) (G D : Set Plane) (hG : IsConvexBody G) (hD : IsConvexBody D)
    (hγ : Set.range γ = frontier G) (hδ : Set.range δ = frontier D)
    (hnest : ∀ s : Circle,
      D ⊆ (fun x : Plane => x + (δ s - γ s)) '' G ∨
        (fun x : Plane => x + (δ s - γ s)) '' G ⊆ D ∨
          ((fun x : Plane => x + (δ s - γ s)) '' G) ∩ interior D = ∅) :
    ∀ s : Circle, ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ SupportsAt ℓ G (γ s) ∧ SupportsAt ℓ D (δ s) := by
  intro s
  have hγfr : γ s ∈ frontier G := by rw [← hγ]; exact mem_range_self s
  have hδfr : δ s ∈ frontier D := by rw [← hδ]; exact mem_range_self s
  have hγG : γ s ∈ G := by
    have h := hγfr
    rw [frontier, hG.1.isClosed.closure_eq] at h
    exact h.1
  have hδD : δ s ∈ D := by
    have h := hδfr
    rw [frontier, hD.1.isClosed.closure_eq] at h
    exact h.1
  rcases hnest s with hsub | hsub2 | hdisj
  · -- nested case: `D` sits inside the translate of `G`; a supporting functional of `G` at `γ s`
    -- then supports the translate at `δ s`, hence `D`
    obtain ⟨ℓ, hℓne, hℓ⟩ := support_at_frontier G hG hγfr
    refine ⟨ℓ, hℓne, ⟨hγG, Or.inl hℓ⟩, ⟨hδD, Or.inl ?_⟩⟩
    intro z hz
    obtain ⟨y, hyG, hyv⟩ := hsub hz
    rw [← hyv, map_add]
    have h1 : ℓ y + ℓ (δ s - γ s) ≤ ℓ (γ s) + ℓ (δ s - γ s) := by linarith [hℓ y hyG]
    have h2 : ℓ (δ s) = ℓ (γ s) + ℓ (δ s - γ s) := by
      have hs : γ s + (δ s - γ s) = δ s := by abel
      calc ℓ (δ s) = ℓ (γ s + (δ s - γ s)) := by rw [hs]
        _ = ℓ (γ s) + ℓ (δ s - γ s) := by rw [map_add]
    linarith [h1, h2]
  · -- middle case: the translate of `G` sits inside `D`; a supporting functional of `D` at `δ s`
    -- then also supports the translate at `δ s`, hence `G` at `γ s`
    have hmem : δ s ∈ (fun x : Plane => x + (δ s - γ s)) '' G :=
      ⟨γ s, hγG, by show γ s + (δ s - γ s) = δ s; abel⟩
    obtain ⟨ℓ, hℓne, hℓ⟩ := support_at_frontier D hD hδfr
    refine ⟨ℓ, hℓne, ⟨hγG, Or.inl ?_⟩, ⟨hδD, Or.inl hℓ⟩⟩
    intro y hy
    have hy' : y + (δ s - γ s) ∈ (fun x : Plane => x + (δ s - γ s)) '' G := ⟨y, hy, rfl⟩
    have h0 := hℓ _ (hsub2 hy')
    have h1 : ℓ (y + (δ s - γ s)) = ℓ y + ℓ (δ s - γ s) := map_add _ _ _
    have h2 : ℓ (δ s) = ℓ (γ s) + ℓ (δ s - γ s) := by
      have hs : γ s + (δ s - γ s) = δ s := by abel
      calc ℓ (δ s) = ℓ (γ s + (δ s - γ s)) := by rw [hs]
        _ = ℓ (γ s) + ℓ (δ s - γ s) := by rw [map_add]
    linarith [h0, h1, h2]
  · -- disjoint case: separate the translate and `D` at their common point `δ s`
    have hG' : IsConvexBody ((fun x : Plane => x + (δ s - γ s)) '' G) :=
      isConvexBody_translate G (δ s - γ s) hG
    have hmem : δ s ∈ (fun x : Plane => x + (δ s - γ s)) '' G :=
      ⟨γ s, hγG, by show γ s + (δ s - γ s) = δ s; abel⟩
    obtain ⟨ℓ, hℓne, hℓA, hℓB⟩ := touching_separated _ _ hG' hD hmem hδD hdisj
    refine ⟨ℓ, hℓne, ⟨hγG, Or.inl ?_⟩, ⟨hδD, Or.inr hℓB⟩⟩
    intro y hy
    have hy' : y + (δ s - γ s) ∈ (fun x : Plane => x + (δ s - γ s)) '' G := ⟨y, hy, rfl⟩
    have h1 : ℓ (y + (δ s - γ s)) = ℓ y + ℓ (δ s - γ s) := map_add _ _ _
    have h2 : ℓ (δ s) = ℓ (γ s) + ℓ (δ s - γ s) := by
      have hs : γ s + (δ s - γ s) = δ s := by abel
      calc ℓ (δ s) = ℓ (γ s + (δ s - γ s)) := by rw [hs]
        _ = ℓ (γ s) + ℓ (δ s - γ s) := by rw [map_add]
    linarith [hℓA _ hy']

/-- The assembly step `H1 → H2 → target`: identical to `convex_case`. -/
theorem support_half (γ δ : Circle → Plane) (G D : Set Plane) (hG : IsConvexBody G)
    (hD : IsConvexBody D) (hγ : Set.range γ = frontier G) (hδ : Set.range δ = frontier D)
    (hnest : ∀ s : Circle,
      D ⊆ (fun x : Plane => x + (δ s - γ s)) '' G ∨
        (fun x : Plane => x + (δ s - γ s)) '' G ⊆ D ∨
          ((fun x : Plane => x + (δ s - γ s)) '' G) ∩ interior D = ∅) :
    ∀ s : Circle, ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ SupportsAt ℓ G (γ s) ∧ SupportsAt ℓ D (δ s) :=
  convex_case γ δ G D hG hD hγ hδ hnest


/-- `H1` (CONVEXITY CRUX): under the hypothesis of the target the two curves are frontiers of planar
convex bodies. This is the research-level convexity step (W6 of the plan). -/
def H1 : Prop := ∀ (γ δ : Circle → Plane), Topology.IsEmbedding γ → Topology.IsEmbedding δ →
    (∀ s : Circle, Set.range (fun t => γ t - γ s + δ s) ∩ Set.range δ = {δ s}) →
    ∃ G D : Set Plane, IsConvexBody G ∧ IsConvexBody D ∧
      Set.range γ = frontier G ∧ Set.range δ = frontier D

/-- `H2` (NESTING): for convex bodies whose frontiers are the two curves and satisfying the sliding
hypothesis of the target, the translate of `G` carrying `γ s` to `δ s` either contains `D`, or is
contained in `D`, or misses the interior of `D`, at every parameter. -/
def H2 : Prop := ∀ (G D : Set Plane) (γ δ : Circle → Plane),
    IsConvexBody G → IsConvexBody D →
      Set.range γ = frontier G → Set.range δ = frontier D →
        (∀ s : Circle, Set.range (fun t => γ t - γ s + δ s) ∩ Set.range δ = {δ s}) →
        ∀ s : Circle,
          D ⊆ (fun x : Plane => x + (δ s - γ s)) '' G ∨
            (fun x : Plane => x + (δ s - γ s)) '' G ⊆ D ∨
              ((fun x : Plane => x + (δ s - γ s)) '' G) ∩ interior D = ∅

theorem main : H1 → H2 → type_of% @OMA.S_mo_296585.main := by
  intro h1 h2 γ δ hγ hδ h
  obtain ⟨G, D, hG, hD, hγG, hδD⟩ := h1 γ δ hγ hδ h
  exact ⟨G, D, hG, hD, hγG, hδD,
    support_half γ δ G D hG hD hγG hδD (h2 G D γ δ hG hD hγG hδD h)⟩

end OMA.R_mo_296585_R2
