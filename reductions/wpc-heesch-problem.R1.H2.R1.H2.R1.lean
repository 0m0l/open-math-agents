import OMAReductions.R_wpc_heesch_problem_R1_H2_R1

/-!
# Reduction of `wpc-heesch-problem.R1.H2.R1.H2`

Establishes full similarity invariance (`x ↦ r • (x - p₀)`, `r > 0`) of `IsFigure`, convexity,
polygonal frontier line covers, `IsPacking`, `TilesPlane`, and `CanSurround`, normalizes every
convex polygonal figure to satisfy `0 ∈ S` and `Metric.diam S = 1`, rules out empty line covers
via connectedness and compactness of `Plane`, and splits the normalized problem into:
- `H1`: figures whose frontier is covered by `1 ≤ L.card ≤ 6` proper affine subspaces
  (triangles through hexagons), and
- `H2`: figures whose frontier requires at least `7` proper affine subspaces
  (heptagons and higher).
-/

namespace OMA.R_wpc_heesch_problem_R1_H2_R1_H2_R1

open OMA.S_wpc_heesch_problem

private def simMap (r : ℝ) (p₀ : Plane) (x : Plane) : Plane :=
  r • (x - p₀)

private lemma simMap_inv {r : ℝ} (hr : 0 < r) (p₀ : Plane) (x : Plane) :
    simMap r⁻¹ (-(r • p₀)) (simMap r p₀ x) = x := by
  have hr0 : r ≠ 0 := hr.ne'
  simp only [simMap, sub_neg_eq_add, smul_sub, sub_add_cancel, inv_smul_smul₀ hr0]

private lemma simMap_inv' {r : ℝ} (hr : 0 < r) (p₀ : Plane) (y : Plane) :
    simMap r p₀ (simMap r⁻¹ (-(r • p₀)) y) = y := by
  have hr0 : r ≠ 0 := hr.ne'
  simp only [simMap, sub_neg_eq_add, smul_add, inv_smul_smul₀ hr0, add_sub_cancel_right,
    smul_inv_smul₀ hr0]

private noncomputable def simHomeo {r : ℝ} (hr : 0 < r) (p₀ : Plane) : Plane ≃ₜ Plane where
  toFun := simMap r p₀
  invFun := simMap r⁻¹ (-(r • p₀))
  left_inv := simMap_inv hr p₀
  right_inv := simMap_inv' hr p₀
  continuous_toFun := (continuous_id.sub continuous_const).const_smul r
  continuous_invFun := (continuous_id.sub continuous_const).const_smul r⁻¹

private def simAff (r : ℝ) (p₀ : Plane) : Plane →ᵃ[ℝ] Plane where
  toFun := simMap r p₀
  linear := r • LinearMap.id
  map_vadd' p v := by
    simp only [simMap, vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply]
    rw [add_sub_assoc, smul_add]

private lemma dist_simMap {r : ℝ} (hr : 0 < r) (p₀ x y : Plane) :
    dist (simMap r p₀ x) (simMap r p₀ y) = r * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : simMap r p₀ x - simMap r p₀ y = r • (x - y) := by
    simp only [simMap, ← smul_sub, sub_sub_sub_cancel_right]
  rw [hsub, norm_smul, Real.norm_of_nonneg hr.le]

private noncomputable def conjIsometry {r : ℝ} (hr : 0 < r) (p₀ : Plane) (e : Plane ≃ᵢ Plane) :
    Plane ≃ᵢ Plane where
  toEquiv := (simHomeo hr p₀).symm.toEquiv.trans (e.toEquiv.trans (simHomeo hr p₀).toEquiv)
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    have hinv : 0 < r⁻¹ := inv_pos.mpr hr
    change dist (simMap r p₀ (e (simMap r⁻¹ (-(r • p₀)) x)))
      (simMap r p₀ (e (simMap r⁻¹ (-(r • p₀)) y))) = dist x y
    rw [dist_simMap hr, e.dist_eq, dist_simMap hinv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

private lemma conjIsometry_image {r : ℝ} (hr : 0 < r) (p₀ : Plane) (e : Plane ≃ᵢ Plane)
    (S : Set Plane) :
    (conjIsometry hr p₀ e) '' (simMap r p₀ '' S) = simMap r p₀ '' (e '' S) := by
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
    change simMap r p₀ (e x) = simMap r p₀ (e (simMap r⁻¹ (-(r • p₀)) (simMap r p₀ x)))
    rw [simMap_inv hr]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨simMap r p₀ x, ⟨x, hx, rfl⟩, ?_⟩
    change simMap r p₀ (e (simMap r⁻¹ (-(r • p₀)) (simMap r p₀ x))) = simMap r p₀ (e x)
    rw [simMap_inv hr]

private lemma sim_isFigure {r : ℝ} (hr : 0 < r) (p₀ : Plane) {S : Set Plane}
    (hS : IsFigure S) : IsFigure (simMap r p₀ '' S) := by
  rcases hS with ⟨φ⟩
  exact ⟨φ.trans ((simHomeo hr p₀).image S)⟩

private lemma sim_convex {r : ℝ} (p₀ : Plane) {S : Set Plane} (hS : Convex ℝ S) :
    Convex ℝ (simMap r p₀ '' S) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
  refine ⟨a • u + b • v, hS hu hv ha hb hab, ?_⟩
  change r • (a • u + b • v - p₀) = a • (r • (u - p₀)) + b • (r • (v - p₀))
  have hp : p₀ = (a + b) • p₀ := by rw [hab, one_smul]
  conv_lhs => rw [hp]
  simp only [add_smul, smul_sub, smul_add, smul_comm a r, smul_comm b r]
  abel

private lemma sim_isPacking {r : ℝ} (hr : 0 < r) (p₀ : Plane) {S : Set Plane}
    {tiles : Set (Set Plane)} (hp : IsPacking S tiles) :
    IsPacking (simMap r p₀ '' S) ((Set.image (simMap r p₀)) '' tiles) := by
  let h := simHomeo hr p₀
  constructor
  · rintro _ ⟨U, hU, rfl⟩
    rcases hp.1 U hU with ⟨e, rfl⟩
    exact ⟨conjIsometry hr p₀ e, conjIsometry_image hr p₀ e S⟩
  · rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ hne
    have hUV : U ≠ V := fun heq => hne (by rw [heq])
    have hdisj := hp.2 hU hV hUV
    rw [Set.disjoint_left]
    intro x hxU hxV
    have h1 : x ∈ h '' interior U := by rwa [h.image_interior U]
    have h2 : x ∈ h '' interior V := by rwa [h.image_interior V]
    rcases h1 with ⟨u, hu, rfl⟩
    rcases h2 with ⟨v, hv, huv⟩
    have heq : v = u := h.injective huv
    subst heq
    exact Set.disjoint_left.mp hdisj hu hv

private lemma sUnion_image_image {α β : Type*} (f : α → β) (T : Set (Set α)) :
    ⋃₀ ((Set.image f) '' T) = f '' (⋃₀ T) := by
  ext y
  simp only [Set.mem_sUnion, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, ⟨x, hx, rfl⟩⟩
    exact ⟨x, ⟨U, hU, hx⟩, rfl⟩
  · rintro ⟨x, ⟨U, hU, hx⟩, rfl⟩
    exact ⟨f '' U, ⟨U, hU, rfl⟩, ⟨x, hx, rfl⟩⟩

private lemma sim_tilesPlane {r : ℝ} (hr : 0 < r) (p₀ : Plane) {S : Set Plane}
    (ht : TilesPlane S) : TilesPlane (simMap r p₀ '' S) := by
  let h := simHomeo hr p₀
  rcases ht with ⟨tiles, hpack, hcov⟩
  refine ⟨(Set.image (simMap r p₀)) '' tiles, sim_isPacking hr p₀ hpack, ?_⟩
  rw [sUnion_image_image, hcov]
  exact Set.image_univ_of_surjective h.surjective

private lemma tilesThrough_image (f : Plane → Plane) (layers : ℕ → Set (Set Plane)) (k : ℕ) :
    tilesThrough (fun i => (Set.image f) '' (layers i)) k =
      (Set.image f) '' (tilesThrough layers k) := by
  ext U
  simp only [tilesThrough, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨i, hi, V, hV, rfl⟩
    exact ⟨V, ⟨i, hi, hV⟩, rfl⟩
  · rintro ⟨V, ⟨i, hi, hV⟩, rfl⟩
    exact ⟨i, hi, V, hV, rfl⟩

private lemma sim_canSurround {r : ℝ} (hr : 0 < r) (p₀ : Plane) {S : Set Plane} {n : ℕ}
    (hs : CanSurround S n) : CanSurround (simMap r p₀ '' S) n := by
  let h := simHomeo hr p₀
  rcases hs with ⟨layers, h0, hfin, hpack, hstep⟩
  refine ⟨fun i => (Set.image (simMap r p₀)) '' (layers i), ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [h0, Set.image_singleton]
  · intro i hi
    exact (hfin i hi).image _
  · rw [tilesThrough_image]
    exact sim_isPacking hr p₀ hpack
  · intro i hi
    rcases hstep i hi with ⟨hfront, hsub⟩
    constructor
    · rintro _ ⟨U, hU, rfl⟩
      rcases hfront U hU with ⟨V, hV, x, hxU, hxV⟩
      refine ⟨simMap r p₀ '' V, ⟨V, hV, rfl⟩, h x, ?_, ?_⟩
      · have : h x ∈ h '' frontier U := ⟨x, hxU, rfl⟩
        rwa [h.image_frontier U] at this
      · have : h x ∈ h '' frontier V := ⟨x, hxV, rfl⟩
        rwa [h.image_frontier V] at this
    · rw [tilesThrough_image, tilesThrough_image, sUnion_image_image, sUnion_image_image]
      change h '' ⋃₀ tilesThrough layers i ⊆ interior (h '' ⋃₀ tilesThrough layers (i + 1))
      rw [← h.image_interior]
      exact Set.image_mono hsub

private lemma sim_polygonal {r : ℝ} (hr : 0 < r) (p₀ : Plane) {S : Set Plane}
    {L : Finset (AffineSubspace ℝ Plane)}
    (hproper : ∀ l ∈ L, l ≠ ⊤) (hcov : frontier S ⊆ ⋃ l ∈ L, (l : Set Plane)) :
    letI := Classical.decEq (AffineSubspace ℝ Plane)
    let L' := L.image (AffineSubspace.map (simAff r p₀))
    L'.card ≤ L.card ∧ (∀ l' ∈ L', l' ≠ ⊤) ∧
      frontier (simMap r p₀ '' S) ⊆ ⋃ l' ∈ L', (l' : Set Plane) := by
  classical
  let h := simHomeo hr p₀
  refine ⟨Finset.card_image_le, ?_, ?_⟩
  · intro l' hl' htop
    rcases Finset.mem_image.mp hl' with ⟨l, hl, rfl⟩
    apply hproper l hl
    ext x
    simp only [AffineSubspace.mem_top, iff_true]
    have hx : simAff r p₀ x ∈ l.map (simAff r p₀) := by rw [htop]; trivial
    rw [AffineSubspace.mem_map] at hx
    rcases hx with ⟨u, hu, hux⟩
    have heq : u = x := h.injective hux
    rwa [← heq]
  · intro y hy
    have hy' : y ∈ h '' frontier S := by rwa [h.image_frontier S]
    rcases hy' with ⟨x, hx, rfl⟩
    have hxm := hcov hx
    simp only [Set.mem_iUnion, exists_prop] at hxm ⊢
    rcases hxm with ⟨l, hl, hxl⟩
    refine ⟨l.map (simAff r p₀), Finset.mem_image_of_mem _ hl, ?_⟩
    rw [AffineSubspace.coe_map]
    exact ⟨x, hxl, rfl⟩

private lemma isCompact_of_isFigure {S : Set Plane} (hS : IsFigure S) : IsCompact S := by
  rcases hS with ⟨φ⟩
  have hc : IsCompact (Metric.closedBall (0 : Plane) 1) := isCompact_closedBall _ _
  have hImg : IsCompact ((Subtype.val ∘ φ) '' (Set.univ : Set ↥(Metric.closedBall (0 : Plane) 1))) :=
    isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp hc) |>.image
      (continuous_subtype_val.comp φ.continuous)
  have hEq : (Subtype.val ∘ φ) '' (Set.univ : Set ↥(Metric.closedBall (0 : Plane) 1)) = S := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨u, rfl⟩
      exact (φ u).2
    · intro hx
      exact ⟨φ.symm ⟨x, hx⟩, by simp⟩
  rwa [hEq] at hImg

private lemma diam_pos_of_isFigure {S : Set Plane} (hS : IsFigure S) :
    ∃ p₀ ∈ S, 0 < Metric.diam S := by
  rcases hS with ⟨φ⟩
  have hbdd : Bornology.IsBounded S := (isCompact_of_isFigure ⟨φ⟩).isBounded
  let e0 : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he0_mem : e0 ∈ Metric.closedBall (0 : Plane) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simp [e0]
  have h0_mem : (0 : Plane) ∈ Metric.closedBall (0 : Plane) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hne : (⟨0, h0_mem⟩ : ↥(Metric.closedBall (0 : Plane) 1)) ≠ ⟨e0, he0_mem⟩ := by
    intro heq
    have hval : (0 : Plane) = e0 := congrArg Subtype.val heq
    have hcoord := congrArg (fun f : Plane => f (0 : Fin 2)) hval
    simp [e0] at hcoord
  have hne_img : (φ ⟨0, h0_mem⟩ : Plane) ≠ (φ ⟨e0, he0_mem⟩ : Plane) := by
    intro heq
    exact hne (φ.injective (Subtype.ext heq))
  refine ⟨(φ ⟨0, h0_mem⟩ : Plane), (φ ⟨0, h0_mem⟩).2, ?_⟩
  exact lt_of_lt_of_le (dist_pos.mpr hne_img)
    (Metric.dist_le_diam_of_mem hbdd (φ ⟨0, h0_mem⟩).2 (φ ⟨e0, he0_mem⟩).2)

private lemma diam_simMap_le {r : ℝ} (hr : 0 < r) (p₀ : Plane) {S : Set Plane}
    (hbdd : Bornology.IsBounded S) :
    Metric.diam (simMap r p₀ '' S) ≤ r * Metric.diam S := by
  apply Metric.diam_le_of_forall_dist_le (mul_nonneg hr.le Metric.diam_nonneg)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [dist_simMap hr]
  exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hbdd hx hy) hr.le

private lemma diam_simMap {r : ℝ} (hr : 0 < r) (p₀ : Plane) {S : Set Plane}
    (hbdd : Bornology.IsBounded S) :
    Metric.diam (simMap r p₀ '' S) = r * Metric.diam S := by
  apply le_antisymm (diam_simMap_le hr p₀ hbdd)
  have hbdd' : Bornology.IsBounded (simMap r p₀ '' S) := by
    rw [Metric.isBounded_iff] at hbdd ⊢
    rcases hbdd with ⟨C, hC⟩
    refine ⟨r * max C 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_simMap hr]
    exact mul_le_mul_of_nonneg_left ((hC hx hy).trans (le_max_left _ _)) hr.le
  have hinv_eq : simMap r⁻¹ (-(r • p₀)) '' (simMap r p₀ '' S) = S := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rwa [simMap_inv hr]
    · intro hx
      exact ⟨simMap r p₀ x, ⟨x, hx, rfl⟩, simMap_inv hr p₀ x⟩
  have hback := diam_simMap_le (inv_pos.mpr hr) (-(r • p₀)) hbdd'
  rw [hinv_eq] at hback
  have := mul_le_mul_of_nonneg_left hback hr.le
  rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this

private lemma line_cover_nonempty {S : Set Plane} (hS : IsFigure S)
    {L : Finset (AffineSubspace ℝ Plane)}
    (hcov : frontier S ⊆ ⋃ l ∈ L, (l : Set Plane)) : 1 ≤ L.card := by
  by_contra hlt
  have hL0 : L = ∅ := Finset.card_eq_zero.mp (by omega)
  subst hL0
  have hfr : frontier S = ∅ := by
    apply Set.subset_eq_empty hcov
    simp
  have hcomp : IsCompact S := isCompact_of_isFigure hS
  have hclosed : IsClosed S := hcomp.isClosed
  have hopen : IsOpen S := by
    rw [← interior_eq_iff_isOpen]
    apply Set.Subset.antisymm interior_subset
    intro x hx
    by_contra hnot
    have hxfr : x ∈ frontier S := ⟨subset_closure hx, hnot⟩
    rw [hfr] at hxfr
    exact hxfr
  have hclopen : IsClopen S := ⟨hclosed, hopen⟩
  rcases isClopen_iff.mp hclopen with hEmpty | hUniv
  · rcases diam_pos_of_isFigure hS with ⟨p₀, hp₀, _⟩
    rw [hEmpty] at hp₀
    exact hp₀
  · have hbdd := hcomp.isBounded
    rw [hUniv, Metric.isBounded_iff] at hbdd
    rcases hbdd with ⟨C, hC⟩
    let v : Plane := (max C 0 + 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hv := hC (Set.mem_univ (0 : Plane)) (Set.mem_univ v)
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (by positivity)] at hv
    have hns : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane)‖ = 1 := by simp
    rw [hns, mul_one] at hv
    linarith [le_max_left C 0]

/-- Normalized (`0 ∈ S`, `Metric.diam S = 1`) convex polygonal figures whose frontier is covered by
at most `6` proper affine subspaces and which admit a second corona tile the plane. -/
def H1 : Prop :=
  ∀ S : Set Plane,
    IsFigure S → Convex ℝ S → (0 : Plane) ∈ S → Metric.diam S = 1 →
    (∃ L : Finset (AffineSubspace ℝ Plane),
      1 ≤ L.card ∧ L.card ≤ 6 ∧ (∀ l ∈ L, l ≠ ⊤) ∧
      frontier S ⊆ ⋃ l ∈ L, (l : Set Plane)) →
    CanSurround S 2 → TilesPlane S

/-- Normalized (`0 ∈ S`, `Metric.diam S = 1`) convex polygonal figures whose frontier requires at
least `7` proper affine subspaces and which admit a second corona tile the plane. -/
def H2 : Prop :=
  ∀ S : Set Plane,
    IsFigure S → Convex ℝ S → (0 : Plane) ∈ S → Metric.diam S = 1 →
    (∃ L : Finset (AffineSubspace ℝ Plane),
      (∀ l ∈ L, l ≠ ⊤) ∧ frontier S ⊆ ⋃ l ∈ L, (l : Set Plane)) →
    (∀ L : Finset (AffineSubspace ℝ Plane),
      (∀ l ∈ L, l ≠ ⊤) → frontier S ⊆ ⋃ l ∈ L, (l : Set Plane) → 7 ≤ L.card) →
    CanSurround S 2 → TilesPlane S

theorem main : H1 → H2 → OMA.R_wpc_heesch_problem_R1_H2_R1.H2 := by
  intro h1 h2 S hfig hconv hpoly hsurr
  rcases diam_pos_of_isFigure hfig with ⟨p₀, hp₀, hdiam_pos⟩
  let r : ℝ := (Metric.diam S)⁻¹
  have hr : 0 < r := inv_pos.mpr hdiam_pos
  let S' : Set Plane := simMap r p₀ '' S
  have hfig' : IsFigure S' := sim_isFigure hr p₀ hfig
  have hconv' : Convex ℝ S' := sim_convex p₀ hconv
  have h0' : (0 : Plane) ∈ S' := by
    refine ⟨p₀, hp₀, ?_⟩
    simp [simMap]
  have hdiam' : Metric.diam S' = 1 := by
    rw [diam_simMap hr p₀ (isCompact_of_isFigure hfig).isBounded]
    exact inv_mul_cancel₀ hdiam_pos.ne'
  have hsurr' : CanSurround S' 2 := sim_canSurround hr p₀ hsurr
  have hpoly' : ∃ L' : Finset (AffineSubspace ℝ Plane),
      (∀ l' ∈ L', l' ≠ ⊤) ∧ frontier S' ⊆ ⋃ l' ∈ L', (l' : Set Plane) := by
    rcases hpoly with ⟨L, hprop, hcov⟩
    rcases sim_polygonal hr p₀ hprop hcov with ⟨_, hprop', hcov'⟩
    exact ⟨_, hprop', hcov'⟩
  have htile' : TilesPlane S' := by
    by_cases hsmall : ∃ L' : Finset (AffineSubspace ℝ Plane),
        L'.card ≤ 6 ∧ (∀ l' ∈ L', l' ≠ ⊤) ∧ frontier S' ⊆ ⋃ l' ∈ L', (l' : Set Plane)
    · rcases hsmall with ⟨L', hle, hprop', hcov'⟩
      exact h1 S' hfig' hconv' h0' hdiam'
        ⟨L', line_cover_nonempty hfig' hcov', hle, hprop', hcov'⟩ hsurr'
    · refine h2 S' hfig' hconv' h0' hdiam' hpoly' ?_ hsurr'
      intro L' hprop' hcov'
      by_contra hlt
      exact hsmall ⟨L', by omega, hprop', hcov'⟩
  have hinv_eq : simMap r⁻¹ (-(r • p₀)) '' S' = S := by
    ext x
    simp only [S', Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rwa [simMap_inv hr]
    · intro hx
      exact ⟨simMap r p₀ x, ⟨x, hx, rfl⟩, simMap_inv hr p₀ x⟩
  have htile := sim_tilesPlane (inv_pos.mpr hr) (-(r • p₀)) htile'
  rwa [hinv_eq] at htile

end OMA.R_wpc_heesch_problem_R1_H2_R1_H2_R1
