import OMAStatements.S_mo_503252

namespace Mathoverflow503252

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-! ## Public definitions -/

/-- Standard Euclidean inner product on `Fin n -> R`. -/
def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, x k * y k

/-- Random halfspace polyhedron `P(X) = {x in R^n : x . X_i <= 1 for all i < N}`. -/
def halfspacePolytope {n N : ℕ} (X : Fin N → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin N, dot x (X i) ≤ 1}

/-- Intrinsic 0-dimensional face (extreme point / vertex) of a polyhedron `P`. -/
def IsPolytopeVertex {n : ℕ} (P : Set (Fin n → ℝ)) (v : Fin n → ℝ) : Prop :=
  v ∈ P ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ t : ℝ, 0 < t → t < 1 →
    t • x + (1 - t) • y = v → x = v ∧ y = v

/-- Intrinsic 1-dimensional face (edge) of a polyhedron `P`: distinct vertices `u, v` whose
closed segment `[u, v]` is an extreme subset of `P`. -/
def IsPolytopeEdge {n : ℕ} (P : Set (Fin n → ℝ)) (u v : Fin n → ℝ) : Prop :=
  IsPolytopeVertex P u ∧ IsPolytopeVertex P v ∧ u ≠ v ∧
    ∀ x ∈ P, ∀ y ∈ P, ∀ t : ℝ, 0 < t → t < 1 →
      t • x + (1 - t) • y ∈ segment ℝ u v → x ∈ segment ℝ u v ∧ y ∈ segment ℝ u v

/-- The vertex set `V(P)` of a polyhedron `P`. -/
def polytopeVertices {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {v | IsPolytopeVertex P v}

/-- The intrinsic 1-skeleton simple graph `G(P)` on `polytopeVertices P`. -/
def polytopeSkeleton {n : ℕ} (P : Set (Fin n → ℝ)) : SimpleGraph (polytopeVertices P) where
  Adj u v := IsPolytopeEdge P u.1 v.1
  symm := ⟨fun u v h =>
    ⟨h.2.1, h.1, h.2.2.1.symm, fun x hx y hy t ht0 ht1 hm =>
      ⟨segment_symm ℝ u.1 v.1 ▸ (h.2.2.2 x hx y hy t ht0 ht1 (segment_symm ℝ v.1 u.1 ▸ hm)).1,
       segment_symm ℝ u.1 v.1 ▸ (h.2.2.2 x hx y hy t ht0 ht1 (segment_symm ℝ v.1 u.1 ▸ hm)).2⟩⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- Outer vertex boundary `{w in V \ S : exists u in S, G.Adj u w}` of `S` in a finite graph. -/
noncomputable def vertexBoundary {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset V :=
  (Set.toFinite {w : V | w ∉ S ∧ ∃ u ∈ S, G.Adj u w}).toFinset

/-- Open neighborhood `N(S) = {w in V : exists u in S, G.Adj u w}` of `S` in a finite graph. -/
noncomputable def openNeighborhood {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset V :=
  (Set.toFinite {w : V | ∃ u ∈ S, G.Adj u w}).toFinset

/-- Directed crossing edge boundary `{(u, w) in S x (V \ S) : G.Adj u w}` of `S`. -/
noncomputable def edgeBoundary {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset (V × V) :=
  (Set.toFinite {p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2}).toFinset

/-- Outer-boundary `(eps, c)`-vertex expansion: every nonempty `S` with `|S| <= eps |V|` has
`|vertexBoundary G S| >= c |S|`. -/
def IsVertexExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (ε c : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → (S.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
    c * (S.card : ℝ) ≤ ((vertexBoundary G S).card : ℝ)

/-- Open-neighborhood `(eps, d)`-vertex expansion (`|N(S)| >= d |S|` for nonempty
`|S| <= eps |V|`, as formulated by Andrades and Brayden on MathOverflow 503252). -/
def IsOpenNbhdExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (ε d : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → (S.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
    d * (S.card : ℝ) ≤ ((openNeighborhood G S).card : ℝ)

/-- Small-set `(eps, c)`-edge expansion (for `eps = 1/2`, Cheeger constant `h_E(G) >= c`). -/
def IsEdgeExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (ε c : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → (S.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
    c * (S.card : ℝ) ≤ ((edgeBoundary G S).card : ℝ)

/-- A finite graph `G` is `d`-regular: every vertex has exactly `d` neighbors. -/
def IsRegularGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ u : V, (Set.toFinite {w : V | G.Adj u w}).toFinset.card = d

/-- Predicate asserting that `P` has a finite vertex set with `eps |V(P)| >= 1` and its
1-skeleton `G(P)` is an `(eps, c)`-vertex expander. -/
def IsPolytopeVertexExpander {n : ℕ} (P : Set (Fin n → ℝ)) (ε c : ℝ) : Prop :=
  ∃ hfin : (polytopeVertices P).Finite,
    (1 : ℝ) ≤ ε * (@Fintype.card (polytopeVertices P) hfin.fintype : ℝ) ∧
      @IsVertexExpander (polytopeVertices P) hfin.fintype (polytopeSkeleton P) ε c

/-- Predicate asserting that `P` has a finite vertex set with `eps |V(P)| >= 1` and its
1-skeleton `G(P)` is an `(eps, d)`-open-neighborhood expander. -/
def IsPolytopeOpenNbhdExpander {n : ℕ} (P : Set (Fin n → ℝ)) (ε d : ℝ) : Prop :=
  ∃ hfin : (polytopeVertices P).Finite,
    (1 : ℝ) ≤ ε * (@Fintype.card (polytopeVertices P) hfin.fintype : ℝ) ∧
      @IsOpenNbhdExpander (polytopeVertices P) hfin.fintype (polytopeSkeleton P) ε d

/-- Predicate asserting that `P` has a finite vertex set with `eps |V(P)| >= 1` and its
1-skeleton `G(P)` is an `(eps, c)`-edge expander. -/
def IsPolytopeEdgeExpander {n : ℕ} (P : Set (Fin n → ℝ)) (ε c : ℝ) : Prop :=
  ∃ hfin : (polytopeVertices P).Finite,
    (1 : ℝ) ≤ ε * (@Fintype.card (polytopeVertices P) hfin.fintype : ℝ) ∧
      @IsEdgeExpander (polytopeVertices P) hfin.fintype (polytopeSkeleton P) ε c

/-- Product measure of `N` i.i.d. standard Gaussian vectors `N(0, I_n)` on `Fin N -> Fin n -> R`. -/
noncomputable def gaussianHalfspaceMeasure (n N : ℕ) : Measure (Fin N → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin n => gaussianReal 0 1))

/-- Standard normal cumulative distribution function `Phi(h) = P(Z <= h)` for `Z ~ N(0, 1)`. -/
noncomputable def stdNormalCDF (h : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Iic h)

/-- Number of vertices `|V(P(X))|` of `halfspacePolytope X` (as `Nat.card`). -/
noncomputable def vertexCount {n N : ℕ} (X : Fin N → Fin n → ℝ) : ℕ :=
  Nat.card (polytopeVertices (halfspacePolytope X))

/-- Number of vertices of `P(X)` in the negative equatorial halfspace `{v : v 0 < 0}`. -/
noncomputable def equatorialNegCount {n N : ℕ} (h : 0 < n) (X : Fin N → Fin n → ℝ) : ℕ :=
  Nat.card {v : Fin n → ℝ | IsPolytopeVertex (halfspacePolytope X) v ∧ v ⟨0, h⟩ < 0}

/-- Number of edges of `G(P(X))` crossing from `{v : v 0 < 0}` to `{v : v 0 >= 0}`. -/
noncomputable def equatorialEdgeCutCount {n N : ℕ} (h : 0 < n) (X : Fin N → Fin n → ℝ) : ℕ :=
  Nat.card {p : (Fin n → ℝ) × (Fin n → ℝ) |
    IsPolytopeEdge (halfspacePolytope X) p.1 p.2 ∧ p.1 ⟨0, h⟩ < 0 ∧ 0 ≤ p.2 ⟨0, h⟩}

/-- Open angular sector `W_m = {v : 0 < v 1 and cos(2 pi / m) v 1 < sin(2 pi / m) v 0}`
of aperture `2 pi / m` in the `(x_0, x_1)`-plane for `m >= 3`. -/
def InAngularWedge {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (v : Fin n → ℝ) : Prop :=
  0 < v ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩ ∧
    Real.cos (2 * Real.pi / (m : ℝ)) * v ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩ <
      Real.sin (2 * Real.pi / (m : ℝ)) * v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩

/-- Number of vertices of `P(X)` in the `1 / m`-fraction angular wedge `InAngularWedge hn m`. -/
noncomputable def wedgeVertexCount {n N : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (X : Fin N → Fin n → ℝ) : ℕ :=
  Nat.card {v : Fin n → ℝ | IsPolytopeVertex (halfspacePolytope X) v ∧ InAngularWedge hn m v}

/-- Number of directed edges of `G(P(X))` exiting the angular wedge `InAngularWedge hn m`. -/
noncomputable def wedgeEdgeCutCount {n N : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (X : Fin N → Fin n → ℝ) : ℕ :=
  Nat.card {p : (Fin n → ℝ) × (Fin n → ℝ) |
    IsPolytopeEdge (halfspacePolytope X) p.1 p.2 ∧
      InAngularWedge hn m p.1 ∧ ¬ InAngularWedge hn m p.2}

/-- Number of outer-boundary vertices of `InAngularWedge hn m` in `G(P(X))`. -/
noncomputable def wedgeVertexBoundaryCount {n N : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (X : Fin N → Fin n → ℝ) : ℕ :=
  Nat.card {w : Fin n → ℝ |
    IsPolytopeVertex (halfspacePolytope X) w ∧ ¬ InAngularWedge hn m w ∧
      ∃ u : Fin n → ℝ, IsPolytopeEdge (halfspacePolytope X) u w ∧ InAngularWedge hn m u}

/-! ## Section 1: Graph expansion inequalities and geodesic ball packing -/

section Helpers

open Real
open Set (Ioi Ioc Iic Ici Ioo Icc mem_Ioi mem_Ioc mem_Iic mem_Ici mem_Ioo mem_Icc range
  mem_range mem_preimage mem_iUnion mem_iInter mem_singleton_iff toFinite mem_toFinset
  Ioc_disjoint_Ioi_same Ioc_disjoint_Ioc_of_le Iic_disjoint_Ioc Ioc_union_Ioi_eq_Ioi
  Ioc_union_Ioc_eq_Ioc Iic_union_Ioc_eq_Iic Ioc_subset_Ioi_self eq_univ_of_forall)
open Finset (sum_congr sum_le_sum card_le_card card_pos mem_insert mem_erase
  mem_singleton mem_filter mem_powersetCard sum_range_succ sum_range_zero sum_sub_distrib
  sum_add_distrib mul_sum sum_mul smul_sum card_insert_of_notMem card_erase_of_mem card_fin
  card_singleton subset_inter inter_subset_left inter_subset_right single_le_sum prod_const
  sum_const equivFinOfCardEq add_sum_erase mul_prod_erase sum_coe_sort prod_coe_sort
  exists_subset_card_eq eq_of_subset_of_card_le card_lt_card powersetCard)

private noncomputable abbrev gMeas := gaussianHalfspaceMeasure
private abbrev hPoly {n N : ℕ} := @halfspacePolytope n N

private lemma mem_vertexBoundary {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {w : V} : w ∈ vertexBoundary G S ↔ w ∉ S ∧ ∃ u ∈ S, G.Adj u w := by
  simp [vertexBoundary]

private lemma mem_openNeighborhood {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {w : V} : w ∈ openNeighborhood G S ↔ ∃ u ∈ S, G.Adj u w := by
  simp [openNeighborhood]

private lemma mem_edgeBoundary {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {p : V × V} : p ∈ edgeBoundary G S ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 := by
  simp [edgeBoundary]

private lemma openNeighborhood_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    (openNeighborhood G S).card ≤ S.card + (vertexBoundary G S).card := by
  have := Classical.decEq V
  have hsub : openNeighborhood G S ⊆ S ∪ vertexBoundary G S := by
    intro w hw
    rw [mem_openNeighborhood] at hw; rw [Finset.mem_union, mem_vertexBoundary]
    by_cases hws : w ∈ S
    · exact Or.inl hws
    · exact Or.inr ⟨hws, hw⟩
  exact (card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma isVertexExpander_of_isOpenNbhdExpander {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ε c : ℝ} (h : IsOpenNbhdExpander G ε (1 + c)) :
    IsVertexExpander G ε c := by
  intro S hS hcard
  have h1 := h S hS hcard
  have h2 : ((openNeighborhood G S).card : ℝ) ≤ (S.card : ℝ) + ((vertexBoundary G S).card : ℝ) := by
    exact_mod_cast openNeighborhood_card_le G S
  linarith

private lemma card_le_openNeighborhood_of_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d) (hreg : IsRegularGraph G d) (S : Finset V) :
    S.card ≤ (openNeighborhood G S).card := by
  have := Classical.decEq V
  let E1 : Finset (V × V) := S.biUnion (fun u =>
    (toFinite {w : V | G.Adj u w}).toFinset.image (fun w => (u, w)))
  let E2 : Finset (V × V) := (openNeighborhood G S).biUnion (fun w =>
    (toFinite {u : V | G.Adj w u}).toFinset.image (fun u => (u, w)))
  have h1 : E1.card = S.card * d := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ u ∈ S,
          ((toFinite {w : V | G.Adj u w}).toFinset.image (fun w => (u, w))).card = d := by
        intro u _
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        exact hreg u
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
    · intro u _ v _ huv
      exact Finset.disjoint_left.mpr fun p hpu hpv => by
        rcases Finset.mem_image.mp hpu with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hpv with ⟨_, _, heq⟩
        exact huv (Prod.mk.inj heq).1.symm
  have h2 : E2.card = (openNeighborhood G S).card * d := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ w ∈ openNeighborhood G S,
          ((toFinite {u : V | G.Adj w u}).toFinset.image (fun u => (u, w))).card = d := by
        intro w _
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        exact hreg w
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
    · intro u _ v _ huv
      exact Finset.disjoint_left.mpr fun p hpu hpv => by
        rcases Finset.mem_image.mp hpu with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hpv with ⟨_, _, heq⟩
        exact huv (Prod.mk.inj heq).2.symm
  have hsub : E1 ⊆ E2 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨u, hu, hpu⟩
    rcases Finset.mem_image.mp hpu with ⟨w, hw, rfl⟩
    have hadj : G.Adj u w := by simpa using hw
    refine Finset.mem_biUnion.mpr ⟨w, mem_openNeighborhood.mpr ⟨u, hu, hadj⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨u, by simpa using hadj.symm, rfl⟩
  have hle : S.card * d ≤ (openNeighborhood G S).card * d := by
    rw [← h1, ← h2]; exact card_le_card hsub
  exact Nat.le_of_mul_le_mul_right hle (by omega)

private lemma vertexBoundary_card_le_edgeBoundary {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    (vertexBoundary G S).card ≤ (edgeBoundary G S).card := by
  have := Classical.decEq V
  have hsub : vertexBoundary G S ⊆ (edgeBoundary G S).image Prod.snd := by
    intro w hw
    rcases mem_vertexBoundary.mp hw with ⟨hws, u, hu, hadj⟩
    exact Finset.mem_image.mpr ⟨(u, w), mem_edgeBoundary.mpr ⟨hu, hws, hadj⟩, rfl⟩
  exact (card_le_card hsub).trans Finset.card_image_le

private lemma edgeBoundary_card_le_mul_vertexBoundary {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hreg : IsRegularGraph G d) (S : Finset V) :
    (edgeBoundary G S).card ≤ d * (vertexBoundary G S).card := by
  have := Classical.decEq V
  let E : Finset (V × V) := (vertexBoundary G S).biUnion (fun w =>
    (toFinite {u : V | G.Adj w u}).toFinset.image (fun u => (u, w)))
  have hsub : edgeBoundary G S ⊆ E := by
    intro p hp
    rcases p with ⟨u, w⟩
    rcases mem_edgeBoundary.mp hp with ⟨hu, hws, hadj⟩
    refine Finset.mem_biUnion.mpr ⟨w, mem_vertexBoundary.mpr ⟨hws, u, hu, hadj⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨u, by simpa using hadj.symm, rfl⟩
  have hcard : E.card ≤ (vertexBoundary G S).card * d := by
    refine Finset.card_biUnion_le.trans ?_
    have hle : ∀ w ∈ vertexBoundary G S,
        ((toFinite {u : V | G.Adj w u}).toFinset.image (fun u => (u, w))).card ≤ d := by
      intro w _
      exact Finset.card_image_le.trans (hreg w).le
    exact (sum_le_sum hle).trans (by simp)
  linarith [(card_le_card hsub).trans hcard]

private lemma isVertexExpander_of_isEdgeExpander_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hd : 0 < d) (hreg : IsRegularGraph G d)
    {ε c : ℝ} (he : IsEdgeExpander G ε c) :
    IsVertexExpander G ε (c / (d : ℝ)) := by
  intro S hS hcard
  have h1 := he S hS hcard
  have h2 : ((edgeBoundary G S).card : ℝ) ≤ (d : ℝ) * ((vertexBoundary G S).card : ℝ) := by
    exact_mod_cast edgeBoundary_card_le_mul_vertexBoundary hreg S
  have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_mul_eq_mul_div, div_le_iff₀ hdp]; linarith

private lemma isVertexExpander_mono {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ε c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (h : IsVertexExpander G ε c₂) :
    IsVertexExpander G ε c₁ := by
  intro S hS hcard
  have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_right hc hS0).trans (h S hS hcard)

private noncomputable def graphBall {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V :=
  (toFinite {w : V | G.edist v w ≤ (r : ℕ∞)}).toFinset

private lemma mem_graphBall {V : Type*} [Fintype V] {G : SimpleGraph V} {v w : V} {r : ℕ} :
    w ∈ graphBall G v r ↔ G.edist v w ≤ (r : ℕ∞) := by
  simp [graphBall]

private lemma graphBall_step_subset {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) :
    graphBall G v r ⊆ graphBall G v (r + 1) ∧
      vertexBoundary G (graphBall G v r) ⊆ graphBall G v (r + 1) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rw [mem_graphBall] at hw ⊢
    exact hw.trans (by exact_mod_cast Nat.le_succ r)
  · rcases mem_vertexBoundary.mp hw with ⟨_, u, hu, hadj⟩
    rw [mem_graphBall] at hu ⊢
    calc G.edist v w ≤ G.edist v u + G.edist u w := G.edist_triangle
      _ ≤ (r : ℕ∞) + 1 := add_le_add hu (by simpa using G.edist_le hadj.toWalk)
      _ = ((r + 1 : ℕ) : ℕ∞) := by norm_cast

private lemma graphBall_growth {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ε c : ℝ} (hc : 0 < c) (hexp : IsVertexExpander G ε c) (v : V) :
    ∀ r : ℕ, ε * (Fintype.card V : ℝ) < ((graphBall G v r).card : ℝ) ∨
      (1 + c) ^ r ≤ ((graphBall G v r).card : ℝ) := by
  have := Classical.decEq V
  intro r
  induction r with
  | zero =>
    right
    have hv : v ∈ graphBall G v 0 := by simp [mem_graphBall]
    have hpos : 1 ≤ (graphBall G v 0).card := Finset.one_le_card.mpr ⟨v, hv⟩
    simpa using (show (1 : ℝ) ≤ ((graphBall G v 0).card : ℝ) by exact_mod_cast hpos)
  | succ r ih =>
    have hsub := graphBall_step_subset G v r
    by_cases hbig : ε * (Fintype.card V : ℝ) < ((graphBall G v r).card : ℝ)
    · left
      exact hbig.trans_le (by exact_mod_cast card_le_card hsub.1)
    · have hle : ((graphBall G v r).card : ℝ) ≤ ε * (Fintype.card V : ℝ) := le_of_not_gt hbig
      have hgr : (1 + c) ^ r ≤ ((graphBall G v r).card : ℝ) := ih.resolve_left hbig
      have hne : (graphBall G v r).Nonempty := ⟨v, mem_graphBall.mpr (by simp)⟩
      have hbnd := hexp (graphBall G v r) hne hle
      have hdisj : Disjoint (graphBall G v r) (vertexBoundary G (graphBall G v r)) :=
        Finset.disjoint_left.mpr (fun _ h1 h2 => (mem_vertexBoundary.mp h2).1 h1)
      have hunion : (graphBall G v r).card + (vertexBoundary G (graphBall G v r)).card ≤
          (graphBall G v (r + 1)).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact card_le_card (Finset.union_subset hsub.1 hsub.2)
      right
      have hunionR : ((graphBall G v r).card : ℝ) +
          ((vertexBoundary G (graphBall G v r)).card : ℝ) ≤
          ((graphBall G v (r + 1)).card : ℝ) := by exact_mod_cast hunion
      calc (1 + c) ^ (r + 1) = (1 + c) * (1 + c) ^ r := by ring
        _ ≤ (1 + c) * ((graphBall G v r).card : ℝ) := mul_le_mul_of_nonneg_left hgr (by linarith)
        _ = ((graphBall G v r).card : ℝ) + c * ((graphBall G v r).card : ℝ) := by ring
        _ ≤ ((graphBall G v (r + 1)).card : ℝ) := by linarith

private lemma walk_edist_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (m : ℕ), m ≤ p.length → G.edist u (p.getVert m) ≤ (m : ℕ∞) ∧
        G.edist (p.getVert m) v ≤ ((p.length - m : ℕ) : ℕ∞)
  | _, _, .nil, 0, _ => by simp
  | _, _, .cons hadj q, 0, _ => by
    refine ⟨by simp, ?_⟩
    simpa using G.edist_le (.cons hadj q)
  | _, _, .cons hadj q, m + 1, hm => by
    have hmq : m ≤ q.length := Nat.le_of_succ_le_succ hm
    rcases walk_edist_getVert q m hmq with ⟨h1, h2⟩
    refine ⟨?_, by simpa using h2⟩
    calc G.edist _ (q.getVert m)
        ≤ G.edist _ _ + G.edist _ (q.getVert m) := G.edist_triangle
      _ ≤ 1 + (m : ℕ∞) := add_le_add (by simpa using G.edist_le hadj.toWalk) h1
      _ = ((m + 1 : ℕ) : ℕ∞) := by norm_cast; ring

private lemma half_le_log_one_add {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c / 2 ≤ log (1 + c) := by
  have hsq : exp (c / 2) ≤ 1 + c := by
    by_cases h0 : c = 0
    · simp [h0]
    · have hsub : 1 - c / 2 ≤ exp (-(c / 2)) := by
        linarith [add_one_le_exp (-(c / 2))]
      have hinv : exp (c / 2) * exp (-(c / 2)) = 1 := by rw [← exp_add]; simp
      have h1mc : 1 / (1 + c) ≤ 1 - c / 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg c]
      have hmul : exp (c / 2) * (1 / (1 + c)) ≤ 1 := by
        calc exp (c / 2) * (1 / (1 + c))
            ≤ exp (c / 2) * (1 - c / 2) := mul_le_mul_of_nonneg_left h1mc (exp_pos _).le
          _ ≤ exp (c / 2) * exp (-(c / 2)) :=
              mul_le_mul_of_nonneg_left hsub (exp_pos _).le
          _ = 1 := hinv
      rw [mul_one_div, div_le_one (by linarith)] at hmul; exact hmul
  calc c / 2 = log (exp (c / 2)) := (log_exp _).symm
    _ ≤ log (1 + c) := log_le_log (exp_pos _) hsq

private lemma vertexExpander_le_of_dist {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {D : ℕ} (hreach : G.Reachable u v) (hdist : G.dist u v = D)
    {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hD : 6 / ε ≤ (D : ℝ)) (hexp : IsVertexExpander G ε c) :
    c < 8 * log (Fintype.card V : ℝ) / (ε * (D : ℝ)) := by
  have := Classical.decEq V
  have hDpos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hε0) hD
  have hVcard_ge : 2 ≤ Fintype.card V := by
    have hne : u ≠ v := by
      intro heq; subst heq
      rw [SimpleGraph.dist_self] at hdist; subst hdist; norm_num at hDpos
    exact Fintype.one_lt_card_iff.mpr ⟨u, v, hne⟩
  have hVpos : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hVcard_ge
  have hlogc : 0 < log (1 + c) := log_pos (by linarith)
  let r : ℕ := if ε * (Fintype.card V : ℝ) < 1 then 0
    else Nat.floor (log (ε * (Fintype.card V : ℝ)) / log (1 + c)) + 1
  have hball_big : ∀ x : V, ε * (Fintype.card V : ℝ) < ((graphBall G x r).card : ℝ) := by
    intro x
    rcases graphBall_growth hc0 hexp x r with hlt | hge
    · exact hlt
    · by_cases hsmall : ε * (Fintype.card V : ℝ) < 1
      · have hr0 : r = 0 := if_pos hsmall
        rw [hr0] at hge ⊢
        have hge1 : (1 : ℝ) ≤ ((graphBall G x 0).card : ℝ) := by simpa using hge
        linarith
      · have hr1 : r = Nat.floor (log (ε * (Fintype.card V : ℝ)) / log (1 + c)) + 1 :=
          if_neg hsmall
        have h1le : 1 ≤ ε * (Fintype.card V : ℝ) := le_of_not_gt hsmall
        have hgt : log (ε * (Fintype.card V : ℝ)) / log (1 + c) < (r : ℝ) := by
          rw [hr1]; push_cast; exact Nat.lt_floor_add_one _
        rw [div_lt_iff₀ hlogc] at hgt
        have hexplt : ε * (Fintype.card V : ℝ) < (1 + c) ^ r := by
          rw [← exp_log (show (0 : ℝ) < ε * Fintype.card V by linarith),
            ← rpow_natCast, rpow_def_of_pos (by linarith)]
          exact exp_lt_exp.mpr (by linarith)
        linarith
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rw [hdist] at hp
  let step : ℕ := 2 * r + 1
  let K : ℕ := D / step + 1
  let center : Fin K → V := fun j => p.getVert (j.1 * step)
  have hle_D : ∀ j : Fin K, j.1 * step ≤ D := by
    intro j
    have hj : j.1 ≤ D / step := Nat.lt_succ_iff.mp j.2
    exact (Nat.mul_le_mul_right step hj).trans (Nat.div_mul_le_self D step)
  have hcenter_dist : ∀ i j : Fin K, i.1 < j.1 →
      ((2 * r + 1 : ℕ) : ℕ∞) ≤ G.edist (center i) (center j) := by
    intro i j hij
    by_contra hlt
    have hlt' : G.edist (center i) (center j) < ((step : ℕ) : ℕ∞) := lt_of_not_ge hlt
    have h1 : G.edist u (center i) ≤ ((i.1 * step : ℕ) : ℕ∞) :=
      (walk_edist_getVert p (i.1 * step) (hp.symm ▸ hle_D i)).1
    have h2 : G.edist (center j) v ≤ ((D - j.1 * step : ℕ) : ℕ∞) := by
      simpa [hp] using (walk_edist_getVert p (j.1 * step) (hp.symm ▸ hle_D j)).2
    have htri : G.edist u v < ((D : ℕ) : ℕ∞) := by
      have hji : i.1 * step + step ≤ j.1 * step := by
        have : i.1 + 1 ≤ j.1 := hij
        calc i.1 * step + step = (i.1 + 1) * step := by ring
          _ ≤ j.1 * step := Nat.mul_le_mul_right step this
      have hjD := hle_D j
      obtain ⟨m, hm⟩ :=
        WithTop.ne_top_iff_exists.mp (ne_of_lt (hlt'.trans (WithTop.coe_lt_top step)))
      have hmlt : m < step := WithTop.coe_lt_coe.mp (hm.symm ▸ hlt')
      have hsum_le' : G.edist u v ≤ ((i.1 * step + m + (D - j.1 * step) : ℕ) : ℕ∞) := by
        calc G.edist u v
            ≤ G.edist u (center j) + G.edist (center j) v := G.edist_triangle
          _ ≤ (G.edist u (center i) + G.edist (center i) (center j)) + G.edist (center j) v :=
              add_le_add_left G.edist_triangle _
          _ ≤ (((i.1 * step : ℕ) : ℕ∞) + (m : ℕ∞)) + ((D - j.1 * step : ℕ) : ℕ∞) :=
              add_le_add (add_le_add h1 hm.symm.le) h2
          _ = ((i.1 * step + m + (D - j.1 * step) : ℕ) : ℕ∞) := by norm_cast
      exact lt_of_le_of_lt hsum_le'
        (by exact_mod_cast (show i.1 * step + m + (D - j.1 * step) < D by omega))
    have heq : G.edist u v = ((D : ℕ) : ℕ∞) := by
      rw [← hdist, SimpleGraph.Reachable.coe_dist_eq_edist hreach]
    exact (lt_irrefl _) (heq ▸ htri)
  have hdisj : ∀ i j : Fin K, i ≠ j →
      Disjoint (graphBall G (center i) r) (graphBall G (center j) r) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro w hwi hwj
    rw [mem_graphBall] at hwi hwj
    have hsum : G.edist (center i) (center j) ≤ ((2 * r : ℕ) : ℕ∞) := by
      have hwj' : G.edist w (center j) ≤ (r : ℕ∞) := by
        have : G.edist w (center j) = G.edist (center j) w := SimpleGraph.edist_comm
        exact this ▸ hwj
      calc G.edist (center i) (center j)
          ≤ G.edist (center i) w + G.edist w (center j) := G.edist_triangle
        _ ≤ (r : ℕ∞) + (r : ℕ∞) := add_le_add hwi hwj'
        _ = ((2 * r : ℕ) : ℕ∞) := by norm_cast; ring
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hge := hcenter_dist i j hlt
      exact absurd (hge.trans hsum) (by norm_cast; omega)
    · have hge := hcenter_dist j i hgt
      rw [SimpleGraph.edist_comm] at hge; exact absurd (hge.trans hsum) (by norm_cast; omega)
  have hpack : ∑ j : Fin K, (graphBall G (center j) r).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij)]
    exact Finset.card_le_univ _
  have hpackR : (K : ℝ) * (ε * (Fintype.card V : ℝ)) < (Fintype.card V : ℝ) := by
    have hKpos : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
    have h1 : ∑ _j : Fin K, ε * (Fintype.card V : ℝ) <
        ∑ j : Fin K, ((graphBall G (center j) r).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hKpos (fun j _ => hball_big (center j))
    have h2 : ∑ j : Fin K, ((graphBall G (center j) r).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hpack
    simpa using h1.trans_le h2
  have hKlt : (K : ℝ) * ε < 1 := by
    have hvp : (0 : ℝ) < Fintype.card V := by linarith
    nlinarith
  have hDstep : (D : ℝ) < (K : ℝ) * (step : ℝ) := by
    have hnat : D < (D / step + 1) * step := by
      have h1 := Nat.lt_div_mul_add (a := D) (b := step) (Nat.succ_pos _)
      linarith
    exact_mod_cast hnat
  have hDbound : ε * (D : ℝ) < (2 * (r : ℝ) + 1) := by
    have hsp : (0 : ℝ) < (step : ℝ) := by positivity
    have h1 : ε * (D : ℝ) < (K : ℝ) * ε * (step : ℝ) := by nlinarith
    have h2 : (K : ℝ) * ε * (step : ℝ) < 1 * (step : ℝ) := mul_lt_mul_of_pos_right hKlt hsp
    have hst : (step : ℝ) = 2 * (r : ℝ) + 1 := by simp [step]
    linarith
  have hr_le : (r : ℝ) ≤ log (Fintype.card V : ℝ) / log (1 + c) + 1 := by
    have hlogV : 0 < log (Fintype.card V : ℝ) := log_pos hVpos
    by_cases hsmall : ε * (Fintype.card V : ℝ) < 1
    · have hr0 : r = 0 := if_pos hsmall
      rw [hr0, Nat.cast_zero]; positivity
    · have hr1 : r = Nat.floor (log (ε * (Fintype.card V : ℝ)) / log (1 + c)) + 1 :=
        if_neg hsmall
      have h1le : 1 ≤ ε * (Fintype.card V : ℝ) := le_of_not_gt hsmall
      have hnn : 0 ≤ log (ε * (Fintype.card V : ℝ)) / log (1 + c) :=
        div_nonneg (log_nonneg h1le) hlogc.le
      have hfl := Nat.floor_le hnn
      have hleV : log (ε * (Fintype.card V : ℝ)) ≤ log (Fintype.card V : ℝ) :=
        log_le_log (by linarith) (by nlinarith)
      have hdiv : log (ε * (Fintype.card V : ℝ)) / log (1 + c) ≤
          log (Fintype.card V : ℝ) / log (1 + c) :=
        div_le_div_of_nonneg_right hleV hlogc.le
      rw [hr1]; push_cast; linarith
  have hepsD6 : 6 ≤ ε * (D : ℝ) := by
    have := (div_le_iff₀ hε0).mp hD; linarith
  have hepsD_half : ε * (D : ℝ) / 2 < 2 * (log (Fintype.card V : ℝ) / log (1 + c)) := by
    linarith
  have hcl : c / 2 ≤ log (1 + c) := half_le_log_one_add hc0.le hc1
  have hlogV : 0 < log (Fintype.card V : ℝ) := log_pos hVpos
  have hdiv2 : log (Fintype.card V : ℝ) / log (1 + c) ≤
      log (Fintype.card V : ℝ) / (c / 2) :=
    div_le_div_of_nonneg_left hlogV.le (by linarith) hcl
  have hlt2 : ε * (D : ℝ) / 2 < 4 * log (Fintype.card V : ℝ) / c := by
    have heq : 2 * (log (Fintype.card V : ℝ) / (c / 2)) =
        4 * log (Fintype.card V : ℝ) / c := by ring
    linarith
  have hmulc : c * (ε * (D : ℝ)) < 8 * log (Fintype.card V : ℝ) := by
    have := (lt_div_iff₀ hc0).mp hlt2; linarith
  exact (lt_div_iff₀ (mul_pos hε0 hDpos)).mpr hmulc

private lemma completeGraph_expander {V : Type*} [Fintype V]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    IsVertexExpander (⊤ : SimpleGraph V) ε ((1 - ε) / ε) ∧
      IsEdgeExpander (⊤ : SimpleGraph V) ε ((1 - ε) * (Fintype.card V : ℝ)) := by
  have := Classical.decEq V
  refine ⟨fun S hS hcard => ?_, fun S hS hcard => ?_⟩
  · rcases hS with ⟨u, hu⟩
    have hbnd : vertexBoundary (⊤ : SimpleGraph V) S = Finset.univ \ S := by
      ext w; rw [mem_vertexBoundary, Finset.mem_sdiff]
      refine ⟨fun h => ⟨Finset.mem_univ _, h.1⟩, fun h => ⟨h.2, u, hu, ?_⟩⟩
      simpa using fun heq : u = w => h.2 (heq ▸ hu)
    have hcard_b : ((vertexBoundary (⊤ : SimpleGraph V) S).card : ℝ) =
        (Fintype.card V : ℝ) - (S.card : ℝ) := by
      rw [hbnd, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      rw [Nat.cast_sub (Finset.card_le_univ S)]
    rw [hcard_b, div_mul_eq_mul_div, div_le_iff₀ hε0]
    have h1me : 0 < 1 - ε := by linarith
    nlinarith
  · have hedge : edgeBoundary (⊤ : SimpleGraph V) S = S ×ˢ (Finset.univ \ S) := by
      ext ⟨a, b⟩; rw [mem_edgeBoundary, Finset.mem_product, Finset.mem_sdiff]
      refine ⟨fun h => ⟨h.1, Finset.mem_univ _, h.2.1⟩, fun h => ⟨h.1, h.2.2, ?_⟩⟩
      simpa using fun heq : a = b => h.2.2 (heq ▸ h.1)
    have hcard_e : ((edgeBoundary (⊤ : SimpleGraph V) S).card : ℝ) =
        (S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) := by
      rw [hedge, Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Nat.cast_mul, Nat.cast_sub (Finset.card_le_univ S)]
    rw [hcard_e]
    have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hrem : (1 - ε) * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) - (S.card : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left hrem hS0
    linarith

/-! ## Section 2: Simple halfspace polytopes, cuts, shell diameter, and Schlafli theorem -/

private lemma dot_comm {n : ℕ} (x y : Fin n → ℝ) : dot x y = dot y x :=
  sum_congr rfl (fun _ _ => mul_comm _ _)

private lemma dot_add_left {n : ℕ} (x y z : Fin n → ℝ) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

private lemma dot_add_right {n : ℕ} (x y z : Fin n → ℝ) : dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm, dot_add_left, dot_comm y, dot_comm z]

private lemma dot_sub_left {n : ℕ} (x y z : Fin n → ℝ) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

private lemma dot_smul_left {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) : dot (c • x) y = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]

private lemma dot_smul_right {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) : dot x (c • y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

private lemma dot_zero_left {n : ℕ} (y : Fin n → ℝ) : dot 0 y = 0 := by simp [dot]

private lemma dot_neg_left {n : ℕ} (x y : Fin n → ℝ) : dot (-x) y = -dot x y := by
  simpa using dot_smul_left (-1) x y

private lemma dot_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ dot x x :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

private lemma dot_self_eq_zero {n : ℕ} {x : Fin n → ℝ} : dot x x = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun k => ?_, fun h => by subst h; simp [dot]⟩
  have hk : x k * x k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i))).mp h k (Finset.mem_univ k)
  exact mul_self_eq_zero.mp hk

private noncomputable def normSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ k : Fin n, x k ^ 2

private noncomputable def eNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := sqrt (normSq x)

private lemma euclidNormSq_eq_dot {n : ℕ} (x : Fin n → ℝ) : normSq x = dot x x :=
  sum_congr rfl (fun _ _ => sq _)

private lemma euclidNormSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ normSq x := by
  rw [euclidNormSq_eq_dot]; exact dot_self_nonneg x

private lemma euclidNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ eNorm x := sqrt_nonneg _

private lemma euclidNorm_sq {n : ℕ} (x : Fin n → ℝ) : eNorm x ^ 2 = normSq x :=
  sq_sqrt (euclidNormSq_nonneg x)

private lemma dot_le_euclidNorm_mul {n : ℕ} (x y : Fin n → ℝ) :
    dot x y ≤ eNorm x * eNorm y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) x y
  have hnn : 0 ≤ eNorm x * eNorm y :=
    mul_nonneg (euclidNorm_nonneg x) (euclidNorm_nonneg y)
  by_cases hneg : dot x y ≤ 0
  · exact hneg.trans hnn
  · have hpos : 0 < dot x y := lt_of_not_ge hneg
    have hsq : dot x y ^ 2 ≤ (eNorm x * eNorm y) ^ 2 := by
      rw [mul_pow, euclidNorm_sq, euclidNorm_sq]; exact hcs
    nlinarith

private lemma abs_dot_le_euclidNorm_mul {n : ℕ} (x y : Fin n → ℝ) :
    |dot x y| ≤ eNorm x * eNorm y := by
  refine abs_le.mpr ⟨?_, dot_le_euclidNorm_mul x y⟩
  have h := dot_le_euclidNorm_mul (-x) y
  have hn : eNorm (-x) = eNorm x := by simp [eNorm, normSq]
  rw [dot_neg_left, hn] at h; linarith

private lemma euclidNormSq_parallelogram {n : ℕ} (u v : Fin n → ℝ) :
    normSq (u - v) + 4 * normSq ((1 / 2 : ℝ) • (u + v)) =
      2 * normSq u + 2 * normSq v := by
  simp only [normSq, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl (fun k _ => by ring)

private lemma euclidNorm_sub_le {n : ℕ} (x y z : Fin n → ℝ) :
    eNorm (x - z) ≤ eNorm (x - y) + eNorm (y - z) := by
  have ha := euclidNorm_nonneg (x - y)
  have hb := euclidNorm_nonneg (y - z)
  have h1 : normSq (x - z) =
      normSq (x - y) + 2 * dot (x - y) (y - z) + normSq (y - z) := by
    simp only [normSq, dot, Pi.sub_apply, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  have h2 := dot_le_euclidNorm_mul (x - y) (y - z)
  have h3 : normSq (x - z) ≤ (eNorm (x - y) + eNorm (y - z)) ^ 2 := by
    rw [add_sq, euclidNorm_sq, euclidNorm_sq]; linarith
  exact sqrt_le_iff.mpr ⟨by positivity, h3⟩

private noncomputable def activeSet {n N : ℕ} (X : Fin N → Fin n → ℝ)
    (x : Fin n → ℝ) : Finset (Fin N) :=
  (toFinite {i : Fin N | dot x (X i) = 1}).toFinset

private lemma mem_activeSet {n N : ℕ} {X : Fin N → Fin n → ℝ} {x : Fin n → ℝ} {i : Fin N} :
    i ∈ activeSet X x ↔ dot x (X i) = 1 := by
  simp [activeSet]

private def HyperplaneGP {n N : ℕ} (X : Fin N → Fin n → ℝ) : Prop :=
  ∀ I : Finset (Fin N), I.card ≤ n → LinearIndependent ℝ (fun i : I => X i.1)

private def PolytopeGP {n N : ℕ} (X : Fin N → Fin n → ℝ) : Prop := HyperplaneGP X ∧
    (∀ v : Fin n → ℝ, (activeSet X v).card ≤ n) ∧
    (∀ v : Fin n → ℝ, (activeSet X v).card = n → ∀ k : Fin n, v k ≠ 0)

private def tailVec {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin n → ℝ := fun k => x k.succ

private def evalActiveLM {n N : ℕ} (X : Fin N → Fin n → ℝ) (I : Finset (Fin N)) :
    (Fin n → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun x i := dot x (X i.1)
  map_add' x y := funext fun i => dot_add_left x y (X i.1)
  map_smul' c x := funext fun i => dot_smul_left c x (X i.1)

private lemma evalActiveLM_surjective {n N : ℕ} {X : Fin N → Fin n → ℝ} {I : Finset (Fin N)}
    (hli : LinearIndependent ℝ (fun i : I => X i.1)) :
    Function.Surjective (evalActiveLM X I) := by
  let T : (I → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun a => ∑ i : I, a i • X i.1
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply] }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    have h0 : ∑ i : I, a i • X i.1 = 0 := ha
    exact funext (Fintype.linearIndependent_iff.mp hli a h0)
  rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
  intro b
  by_contra hb
  let R : Submodule ℝ (I → ℝ) := LinearMap.range (evalActiveLM X I)
  let iso : (I → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ I := (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm
  let RE : Submodule ℝ (EuclideanSpace ℝ I) := R.map iso.toLinearMap
  have hnot : iso b ∉ RE := by
    intro hmem
    rcases hmem with ⟨y, hy, hyb⟩
    exact hb (iso.injective hyb ▸ hy)
  have hne_top : RE ≠ ⊤ := fun h => hnot (h ▸ Submodule.mem_top)
  have horth_ne : REᗮ ≠ ⊥ := by
    intro hbot
    have := Submodule.orthogonal_orthogonal RE
    rw [hbot, Submodule.bot_orthogonal_eq_top] at this; exact hne_top this.symm
  rcases Submodule.exists_mem_ne_zero_of_ne_bot horth_ne with ⟨w, hw, hw0⟩
  let a : I → ℝ := iso.symm w
  have ha0 : a ≠ 0 := fun h => hw0 (by simpa [a] using congr_arg iso h)
  have hTa : T a = 0 := by
    apply dot_self_eq_zero.mp
    have hmem : iso (evalActiveLM X I (T a)) ∈ RE := ⟨_, ⟨T a, rfl⟩, rfl⟩
    have hinner : @inner ℝ (EuclideanSpace ℝ I) _ (iso (evalActiveLM X I (T a))) w = 0 :=
      (Submodule.mem_orthogonal RE w).mp hw _ hmem
    have hexp : @inner ℝ (EuclideanSpace ℝ I) _ (iso (evalActiveLM X I (T a))) w =
        ∑ i : I, evalActiveLM X I (T a) i * a i := by
      rw [PiLp.inner_apply]
      exact sum_congr rfl fun i _ => mul_comm _ _
    have hsum : ∑ i : I, evalActiveLM X I (T a) i * a i = dot (T a) (T a) := by
      simp only [evalActiveLM, LinearMap.coe_mk, AddHom.coe_mk, T, dot, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      simp_rw [sum_mul, mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun k _ =>
        sum_congr rfl fun i _ =>
          sum_congr rfl fun j _ => by ring
    linarith
  exact ha0 (hinj (hTa.trans T.map_zero.symm))

private lemma finrank_ker_evalActiveLM {n N : ℕ} {X : Fin N → Fin n → ℝ} {I : Finset (Fin N)}
    (hcard : I.card ≤ n) (hli : LinearIndependent ℝ (fun i : I => X i.1)) :
    Module.finrank ℝ (LinearMap.ker (evalActiveLM X I)) = n - I.card := by
  have hrr := LinearMap.finrank_range_add_finrank_ker (evalActiveLM X I)
  have hsurj : LinearMap.range (evalActiveLM X I) = ⊤ :=
    LinearMap.range_eq_top.mpr (evalActiveLM_surjective hli)
  rw [hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_coe,
    Fintype.card_fin] at hrr
  omega

private lemma evalActiveLM_bijective {n N : ℕ} {X : Fin N → Fin n → ℝ} {I : Finset (Fin N)}
    (hcard : I.card = n) (hli : LinearIndependent ℝ (fun i : I => X i.1)) :
    Function.Bijective (evalActiveLM X I) := by
  refine ⟨?_, evalActiveLM_surjective hli⟩
  rw [← LinearMap.ker_eq_bot]
  refine Submodule.finrank_eq_zero.mp ?_
  rw [finrank_ker_evalActiveLM hcard.le hli, hcard, Nat.sub_self]

private lemma exists_pos_step_in_polytope {n N : ℕ} {X : Fin N → Fin n → ℝ}
    {x d : Fin n → ℝ} (hx : x ∈ hPoly X)
    (hact : ∀ i ∈ activeSet X x, dot d (X i) ≤ 0) :
    ∃ δ : ℝ, 0 < δ ∧ x + δ • d ∈ hPoly X := by
  let bad : Finset (Fin N) := Finset.univ.filter (fun j => j ∉ activeSet X x ∧ 0 < dot d (X j))
  by_cases hne : bad.Nonempty
  · let gap : Fin N → ℝ := fun j => (1 - dot x (X j)) / (2 * dot d (X j))
    have hgap_pos : ∀ j ∈ bad, 0 < gap j := by
      intro j hj
      rcases (mem_filter.mp hj).2 with ⟨hnact, hdpos⟩
      have hlt : dot x (X j) < 1 := lt_of_le_of_ne (hx j) (fun heq => hnact (mem_activeSet.mpr heq))
      exact div_pos (by linarith) (by linarith)
    obtain ⟨j₀, hj₀, hmin⟩ := bad.exists_min_image gap hne
    refine ⟨gap j₀, hgap_pos j₀ hj₀, fun i => ?_⟩
    rw [dot_add_left, dot_smul_left]
    by_cases hi : i ∈ activeSet X x
    · have h1 := mem_activeSet.mp hi
      have h2 := hact i hi
      have h3 : gap j₀ * dot d (X i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hgap_pos j₀ hj₀).le h2
      linarith
    · by_cases hdi : 0 < dot d (X i)
      · have hib : i ∈ bad := mem_filter.mpr ⟨Finset.mem_univ i, hi, hdi⟩
        have hle : gap j₀ ≤ gap i := hmin i hib
        have hmul : gap j₀ * dot d (X i) ≤ (1 - dot x (X i)) / 2 := by
          calc gap j₀ * dot d (X i) ≤ gap i * dot d (X i) := mul_le_mul_of_nonneg_right hle hdi.le
            _ = (1 - dot x (X i)) / 2 := by simp only [gap]; field_simp
        have hxi := hx i
        linarith
      · have h3 : gap j₀ * dot d (X i) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hgap_pos j₀ hj₀).le (le_of_not_gt hdi)
        linarith [hx i]
  · refine ⟨1, zero_lt_one, fun i => ?_⟩
    rw [dot_add_left, dot_smul_left, one_mul]
    by_cases hi : i ∈ activeSet X x
    · linarith [mem_activeSet.mp hi, hact i hi]
    · have hdi : dot d (X i) ≤ 0 := by
        by_contra hpos
        exact hne ⟨i, mem_filter.mpr ⟨Finset.mem_univ i, hi, lt_of_not_ge hpos⟩⟩
      linarith [hx i]

private lemma isPolytopeVertex_iff_activeSet_card {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hgp : PolytopeGP X) (v : Fin n → ℝ) :
    IsPolytopeVertex (hPoly X) v ↔
      v ∈ hPoly X ∧ (activeSet X v).card = n := by
  refine ⟨fun ⟨hv, hext⟩ => ⟨hv, ?_⟩, fun ⟨hv, hcard⟩ => ⟨hv, ?_⟩⟩
  · have hle : (activeSet X v).card ≤ n := hgp.2.1 v
    by_contra hne
    have hlt : (activeSet X v).card < n := lt_of_le_of_ne hle hne
    have hfr := finrank_ker_evalActiveLM hle (hgp.1 _ hle)
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker (evalActiveLM X (activeSet X v))) := by omega
    have hne_bot : LinearMap.ker (evalActiveLM X (activeSet X v)) ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨d, hd, hd0⟩
    have hd_zero : ∀ i ∈ activeSet X v, dot d (X i) = 0 := fun i hi =>
      congr_fun hd ⟨i, hi⟩
    obtain ⟨δ₁, hδ₁, hp₁⟩ := exists_pos_step_in_polytope hv (fun i hi => (hd_zero i hi).le)
    obtain ⟨δ₂, hδ₂, hp₂⟩ := exists_pos_step_in_polytope hv
      (fun i hi => by rw [dot_neg_left, hd_zero i hi, neg_zero])
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hxp : v + δ • d ∈ hPoly X := by
      intro i
      have h1 := hp₁ i; have h2 := hv i
      rw [dot_add_left, dot_smul_left] at h1 ⊢
      have ht : δ / δ₁ ≤ 1 := (div_le_one hδ₁).mpr (min_le_left _ _)
      have ht0 : 0 ≤ δ / δ₁ := div_nonneg hδ.le hδ₁.le
      have heq : δ * dot d (X i) = (δ / δ₁) * (δ₁ * dot d (X i)) := by field_simp
      rw [heq]; nlinarith
    have hyp : v + δ • (-d) ∈ hPoly X := by
      intro i
      have h1 := hp₂ i; have h2 := hv i
      rw [dot_add_left, dot_smul_left] at h1 ⊢
      have ht : δ / δ₂ ≤ 1 := (div_le_one hδ₂).mpr (min_le_right _ _)
      have ht0 : 0 ≤ δ / δ₂ := div_nonneg hδ.le hδ₂.le
      have heq : δ * dot (-d) (X i) = (δ / δ₂) * (δ₂ * dot (-d) (X i)) := by field_simp
      rw [heq]; nlinarith
    have hmid : (1 / 2 : ℝ) • (v + δ • d) + (1 - 1 / 2 : ℝ) • (v + δ • (-d)) = v := by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have heq := (hext _ hxp _ hyp (1 / 2) (by norm_num) (by norm_num) hmid).1
    have hsd : δ • d = 0 := by
      ext k; have hk : v k + δ * d k = v k := congr_fun heq k
      change δ * d k = 0; linarith
    exact hd0 ((smul_eq_zero.mp hsd).resolve_left hδ.ne')
  · intro x hx y hy t ht0 ht1 hconv
    have hinj := (evalActiveLM_bijective hcard (hgp.1 _ hcard.le)).1
    have hx_eq : evalActiveLM X (activeSet X v) x = evalActiveLM X (activeSet X v) v := by
      ext ⟨i, hi⟩
      have hvi : dot v (X i) = 1 := mem_activeSet.mp hi
      have hxi : dot x (X i) ≤ 1 := hx i
      have hyi : dot y (X i) ≤ 1 := hy i
      have hci : t * dot x (X i) + (1 - t) * dot y (X i) = 1 := by
        rw [← dot_smul_left, ← dot_smul_left, ← dot_add_left, hconv, hvi]
      change dot x (X i) = dot v (X i); rw [hvi]; nlinarith
    have hy_eq : evalActiveLM X (activeSet X v) y = evalActiveLM X (activeSet X v) v := by
      ext ⟨i, hi⟩
      have hvi : dot v (X i) = 1 := mem_activeSet.mp hi
      have hxi : dot x (X i) ≤ 1 := hx i
      have hyi : dot y (X i) ≤ 1 := hy i
      have hci : t * dot x (X i) + (1 - t) * dot y (X i) = 1 := by
        rw [← dot_smul_left, ← dot_smul_left, ← dot_add_left, hconv, hvi]
      change dot y (X i) = dot v (X i); rw [hvi]; nlinarith
    exact ⟨hinj hx_eq, hinj hy_eq⟩

private lemma activeSet_injective_on_vertices {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hgp : PolytopeGP X) {u v : Fin n → ℝ}
    (hu : IsPolytopeVertex (hPoly X) u)
    (_hv : IsPolytopeVertex (hPoly X) v)
    (heq : activeSet X u = activeSet X v) : u = v := by
  have hcard : (activeSet X u).card = n := ((isPolytopeVertex_iff_activeSet_card hgp u).mp hu).2
  apply (evalActiveLM_bijective hcard (hgp.1 _ hcard.le)).1
  ext ⟨i, hi⟩
  change dot u (X i) = dot v (X i); rw [mem_activeSet.mp hi, mem_activeSet.mp (heq ▸ hi)]

private lemma finite_and_vertexCount_le_choose {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hgp : PolytopeGP X) :
    (polytopeVertices (hPoly X)).Finite ∧ vertexCount X ≤ Nat.choose N n := by
  let S := polytopeVertices (hPoly X)
  let f : S → (Finset.univ : Finset (Fin N)).powersetCard n := fun v =>
    ⟨activeSet X v.1, mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ((isPolytopeVertex_iff_activeSet_card hgp v.1).mp v.2).2⟩⟩
  have hinj : Function.Injective f := fun u v h =>
    Subtype.ext (activeSet_injective_on_vertices hgp u.2 v.2 (congr_arg Subtype.val h))
  have hfin : Finite S := Finite.of_injective f hinj
  refine ⟨toFinite S, ?_⟩
  have hle := Nat.card_le_card_of_injective f hinj
  simpa [vertexCount, S, Fintype.card_coe, Finset.card_powersetCard] using hle

private lemma isPolytopeEdge_iff_activeSet_inter {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 1 ≤ n) (hgp : PolytopeGP X) {u v : Fin n → ℝ}
    (hu : IsPolytopeVertex (hPoly X) u)
    (hv : IsPolytopeVertex (hPoly X) v) :
    IsPolytopeEdge (hPoly X) u v ↔
      u ≠ v ∧ (activeSet X u ∩ activeSet X v).card = n - 1 := by
  rcases (isPolytopeVertex_iff_activeSet_card hgp u).mp hu with ⟨huP, huC⟩
  rcases (isPolytopeVertex_iff_activeSet_card hgp v).mp hv with ⟨hvP, hvC⟩
  let J := activeSet X u ∩ activeSet X v
  refine ⟨fun ⟨_, _, huv, hext⟩ => ⟨huv, ?_⟩, fun ⟨huv, hJC⟩ => ⟨hu, hv, huv, ?_⟩⟩
  · have hJsub : J ⊂ activeSet X u := by
      refine ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq => huv ?_⟩
      have hsub : activeSet X u ⊆ activeSet X v := by
        intro i hi; exact (Finset.mem_inter.mp (heq.symm ▸ hi)).2
      exact activeSet_injective_on_vertices hgp hu hv
        (eq_of_subset_of_card_le hsub (by omega))
    have hJle : J.card ≤ n - 1 := by
      have := card_lt_card hJsub; omega
    by_contra hne
    have hJlt : J.card < n - 1 := lt_of_le_of_ne hJle hne
    let m : Fin n → ℝ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    have hmP : m ∈ hPoly X := fun i => by
      rw [dot_add_left, dot_smul_left, dot_smul_left]; linarith [huP i, hvP i]
    have hm_seg : m ∈ segment ℝ u v := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_act : activeSet X m = J := by
      ext i; simp only [J, Finset.mem_inter, mem_activeSet]
      refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · rw [dot_add_left, dot_smul_left, dot_smul_left] at h
        exact ⟨by linarith [huP i, hvP i], by linarith [huP i, hvP i]⟩
      · rw [dot_add_left, dot_smul_left, dot_smul_left, h1, h2]; ring
    have hfr := finrank_ker_evalActiveLM (show J.card ≤ n by omega) (hgp.1 J (by omega))
    have h2 : 2 ≤ Module.finrank ℝ (LinearMap.ker (evalActiveLM X J)) := by omega
    let K := LinearMap.ker (evalActiveLM X J)
    have hvu_mem : v - u ∈ K := by
      ext ⟨j, hj⟩
      rcases Finset.mem_inter.mp hj with ⟨hju, hjv⟩
      change dot (v - u) (X j) = 0
      rw [dot_sub_left, mem_activeSet.mp hjv, mem_activeSet.mp hju, sub_self]
    let L : Submodule ℝ K := Submodule.span ℝ ({⟨v - u, hvu_mem⟩} : Set K)
    have hLfr : Module.finrank ℝ L ≤ 1 := by
      simpa using finrank_span_le_card ({(⟨v - u, hvu_mem⟩ : K)} : Set K)
    have hLne : L ≠ ⊤ := by
      intro htop
      have htop_fr : Module.finrank ℝ L = Module.finrank ℝ K := by rw [htop, finrank_top]
      have hK2 : 2 ≤ Module.finrank ℝ K := h2
      omega
    have hex : ∃ d : K, d ∉ L := by
      by_contra hall
      apply hLne; rw [Submodule.eq_top_iff']
      exact fun d => Classical.not_not.mp fun h => hall ⟨d, h⟩
    rcases hex with ⟨⟨d, hdK⟩, hdL⟩
    have hd_not_span : ∀ c : ℝ, d ≠ c • (v - u) := by
      intro c hc
      apply hdL
      have : (⟨d, hdK⟩ : K) = c • ⟨v - u, hvu_mem⟩ := Subtype.ext hc
      rw [this]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have hd_zero : ∀ i ∈ activeSet X m, dot d (X i) = 0 := fun i hi =>
      congr_fun hdK ⟨i, hm_act ▸ hi⟩
    obtain ⟨δ₁, hδ₁, hp₁⟩ := exists_pos_step_in_polytope hmP (fun i hi => (hd_zero i hi).le)
    obtain ⟨δ₂, hδ₂, hp₂⟩ := exists_pos_step_in_polytope hmP
      (fun i hi => by rw [dot_neg_left, hd_zero i hi, neg_zero])
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hxp : m + δ • d ∈ hPoly X := by
      intro i
      have h1 := hp₁ i; have h2 := hmP i
      rw [dot_add_left, dot_smul_left] at h1 ⊢
      have ht : δ / δ₁ ≤ 1 := (div_le_one hδ₁).mpr (min_le_left _ _)
      have ht0 : 0 ≤ δ / δ₁ := div_nonneg hδ.le hδ₁.le
      have heq : δ * dot d (X i) = (δ / δ₁) * (δ₁ * dot d (X i)) := by field_simp
      rw [heq]; nlinarith
    have hyp : m + δ • (-d) ∈ hPoly X := by
      intro i
      have h1 := hp₂ i; have h2 := hmP i
      rw [dot_add_left, dot_smul_left] at h1 ⊢
      have ht : δ / δ₂ ≤ 1 := (div_le_one hδ₂).mpr (min_le_right _ _)
      have ht0 : 0 ≤ δ / δ₂ := div_nonneg hδ.le hδ₂.le
      have heq : δ * dot (-d) (X i) = (δ / δ₂) * (δ₂ * dot (-d) (X i)) := by field_simp
      rw [heq]; nlinarith
    have hmid : (1 / 2 : ℝ) • (m + δ • d) + (1 - 1 / 2 : ℝ) • (m + δ • (-d)) = m := by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hm_seg' : (1 / 2 : ℝ) • (m + δ • d) + (1 - 1 / 2 : ℝ) • (m + δ • (-d)) ∈
        segment ℝ u v := by rwa [hmid]
    have hxseg := (hext _ hxp _ hyp (1 / 2) (by norm_num) (by norm_num) hm_seg').1
    rcases hxseg with ⟨a, b, _, _, hab, habeq⟩
    apply hd_not_span ((b - 1 / 2) / δ)
    ext k
    have hk : a * u k + b * v k = (1 / 2 * u k + 1 / 2 * v k) + δ * d k := by
      simpa [m] using congr_fun habeq k
    have ha : a = 1 - b := by linarith
    rw [ha] at hk
    have hδne : δ ≠ 0 := hδ.ne'
    change d k = (b - 1 / 2) / δ * (v k - u k); rw [div_mul_eq_mul_div, eq_div_iff hδne]; linarith
  · intro x hx y hy t ht0 ht1 hmem
    rcases hmem with ⟨a, b, ha0, hb0, hab, habeq⟩
    let K := LinearMap.ker (evalActiveLM X J)
    have hJle_n : J.card ≤ n := hJC.le.trans (Nat.sub_le n 1)
    have hKfr : Module.finrank ℝ K = 1 := by
      rw [finrank_ker_evalActiveLM hJle_n (hgp.1 J hJle_n), hJC]; omega
    have hvu_mem : v - u ∈ K := by
      ext ⟨j, hj⟩
      rcases Finset.mem_inter.mp hj with ⟨hju, hjv⟩
      change dot (v - u) (X j) = 0
      rw [dot_sub_left, mem_activeSet.mp hjv, mem_activeSet.mp hju, sub_self]
    have hvu_ne : (⟨v - u, hvu_mem⟩ : K) ≠ 0 :=
      fun h => huv (sub_eq_zero.mp (congr_arg Subtype.val h)).symm
    have hspan : Submodule.span ℝ ({⟨v - u, hvu_mem⟩} : Set K) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hvu_ne).trans hKfr.symm)
    have hin_seg : ∀ z ∈ hPoly X, (∀ j ∈ J, dot z (X j) = 1) → z ∈ segment ℝ u v := by
      intro z hz hzJ
      have hzu : z - u ∈ K := by
        ext ⟨j, hj⟩
        change dot (z - u) (X j) = 0
        rw [dot_sub_left, hzJ j hj, mem_activeSet.mp (Finset.mem_inter.mp hj).1, sub_self]
      have hmemL : (⟨z - u, hzu⟩ : K) ∈ Submodule.span ℝ ({⟨v - u, hvu_mem⟩} : Set K) :=
        hspan.symm ▸ Submodule.mem_top
      rcases Submodule.mem_span_singleton.mp hmemL with ⟨s, hs⟩
      have hzs : z = u + s • (v - u) := by
        have h1 : z - u = s • (v - u) := (congr_arg Subtype.val hs).symm
        ext k; have := congr_fun h1 k; simp at this ⊢; linarith
      have hex_u : (activeSet X u \ J).Nonempty := by
        apply card_pos.mp
        rw [Finset.card_sdiff_of_subset inter_subset_left]; omega
      rcases hex_u with ⟨iu, hiu⟩
      rcases Finset.mem_sdiff.mp hiu with ⟨hiu_u, hiu_nJ⟩
      have hiu_nv : iu ∉ activeSet X v := fun h => hiu_nJ (Finset.mem_inter.mpr ⟨hiu_u, h⟩)
      have hv_iu : dot v (X iu) < 1 :=
        lt_of_le_of_ne (hvP iu) (fun h => hiu_nv (mem_activeSet.mpr h))
      have hs0 : 0 ≤ s := by
        have hzi := hz iu
        rw [hzs, dot_add_left, dot_smul_left, dot_sub_left, mem_activeSet.mp hiu_u] at hzi
        nlinarith
      have hex_v : (activeSet X v \ J).Nonempty := by
        apply card_pos.mp
        rw [Finset.card_sdiff_of_subset inter_subset_right]; omega
      rcases hex_v with ⟨iv, hiv⟩
      rcases Finset.mem_sdiff.mp hiv with ⟨hiv_v, hiv_nJ⟩
      have hiv_nu : iv ∉ activeSet X u := fun h => hiv_nJ (Finset.mem_inter.mpr ⟨h, hiv_v⟩)
      have hu_iv : dot u (X iv) < 1 :=
        lt_of_le_of_ne (huP iv) (fun h => hiv_nu (mem_activeSet.mpr h))
      have hs1 : s ≤ 1 := by
        have hzi := hz iv
        rw [hzs, dot_add_left, dot_smul_left, dot_sub_left, mem_activeSet.mp hiv_v] at hzi
        nlinarith
      refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
      rw [hzs]; ext k; simp; ring
    have hboth : ∀ j ∈ J, dot x (X j) = 1 ∧ dot y (X j) = 1 := by
      intro j hj
      rcases Finset.mem_inter.mp hj with ⟨hju, hjv⟩
      have hconv : t * dot x (X j) + (1 - t) * dot y (X j) = 1 := by
        have h1 : dot (a • u + b • v) (X j) = dot (t • x + (1 - t) • y) (X j) :=
          congr_arg (fun w => dot w (X j)) habeq
        rw [dot_add_left, dot_smul_left, dot_smul_left, dot_add_left, dot_smul_left,
          dot_smul_left, mem_activeSet.mp hju, mem_activeSet.mp hjv] at h1
        linarith
      have hxj := hx j; have hyj := hy j
      exact ⟨by nlinarith, by nlinarith⟩
    exact ⟨hin_seg x hx (fun j hj => (hboth j hj).1), hin_seg y hy (fun j hj => (hboth j hj).2)⟩

private lemma isBounded_halfspacePolytope_iff {n N : ℕ} (hn : 1 ≤ n) (X : Fin N → Fin n → ℝ) :
    Bornology.IsBounded (hPoly X) ↔
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ ∀ i : Fin N, dot d (X i) ≤ 0 := by
  refine ⟨fun hbdd ⟨d, hd0, hle⟩ => ?_, fun hno => ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0] at hbdd
    rcases hbdd with ⟨R, hR⟩
    have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    let t : ℝ := (max R 0 + 1) / ‖d‖
    have ht : 0 ≤ t := div_nonneg (by positivity) hdn.le
    have hmem : t • d ∈ hPoly X := fun i => by
      rw [dot_smul_left]; exact (mul_nonpos_of_nonneg_of_nonpos ht (hle i)).trans zero_le_one
    have hball : ‖t • d‖ ≤ R := by simpa using hR hmem
    rw [norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hdn.ne'] at hball
    linarith [le_max_left R 0]
  · have hNpos : (Finset.univ : Finset (Fin N)).Nonempty := by
      by_contra hempty
      have h0 : Fin n → ℝ := fun _ => 1
      apply hno
      refine ⟨fun _ => 1, fun h => ?_, fun i => False.elim (hempty ⟨i, Finset.mem_univ i⟩)⟩
      have := congr_fun h ⟨0, hn⟩; norm_num at this
    let S : Set (Fin n → ℝ) := Metric.sphere 0 1
    have hScomp : IsCompact S := isCompact_sphere 0 1
    have hSne : S.Nonempty := by
      let e0 : Fin n → ℝ := fun k => if k = ⟨0, hn⟩ then 1 else 0
      have hne0 : e0 ≠ 0 := fun h => by
        have := congr_fun h ⟨0, hn⟩; simp [e0] at this
      refine ⟨(1 / ‖e0‖) • e0, ?_⟩
      simp [S, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hne0).ne']
    let g : (Fin n → ℝ) → ℝ := fun d => Finset.univ.sup' hNpos (fun i => dot d (X i))
    have hg_cont : Continuous g := by
      apply Continuous.finset_sup'_apply
      intro i _
      exact continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const
    have hg_pos : ∀ d ∈ S, 0 < g d := by
      intro d hd
      have hd0 : d ≠ 0 := by
        intro h; rw [h] at hd; simp [S] at hd
      by_contra hle
      apply hno
      refine ⟨d, hd0, fun i => ?_⟩
      exact (Finset.le_sup' (fun j => dot d (X j)) (Finset.mem_univ i)).trans (le_of_not_gt hle)
    obtain ⟨d₀, hd₀S, hd₀min⟩ := hScomp.exists_isMinOn hSne hg_cont.continuousOn
    have hδ : 0 < g d₀ := hg_pos d₀ hd₀S
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1 / g d₀, fun x hx => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]; positivity
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have huS : (1 / ‖x‖) • x ∈ S := by simp [S, norm_smul, inv_mul_cancel₀ hxn.ne']
      have hgle : g d₀ ≤ g ((1 / ‖x‖) • x) := hd₀min huS
      rcases (Finset.lt_sup'_iff _).mp (lt_of_lt_of_le (half_lt_self hδ) hgle) with ⟨_, _, _⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hNpos (fun j => dot ((1 / ‖x‖) • x) (X j))
      have h1 : g d₀ ≤ (1 / ‖x‖) * dot x (X i) := by
        calc g d₀ ≤ g ((1 / ‖x‖) • x) := hgle
          _ = dot ((1 / ‖x‖) • x) (X i) := hi
          _ = (1 / ‖x‖) * dot x (X i) := dot_smul_left _ _ _
      have h2 : ‖x‖ * g d₀ ≤ dot x (X i) := by
        have := mul_le_mul_of_nonneg_left h1 hxn.le
        field_simp [hxn.ne'] at this; linarith
      rw [le_div_iff₀ hδ]; linarith [hx i]

private lemma exists_unique_neighbor_dropping {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 1 ≤ n) (hgp : PolytopeGP X) (hbdd : Bornology.IsBounded (hPoly X))
    {u : Fin n → ℝ} (hu : IsPolytopeVertex (hPoly X) u)
    {i₀ : Fin N} (hi₀ : i₀ ∈ activeSet X u) :
    ∃ v : Fin n → ℝ, IsPolytopeEdge (hPoly X) u v ∧
      activeSet X u ∩ activeSet X v = activeSet X u \ {i₀} ∧
      (∃ s : ℝ, 0 < s ∧ dot (v - u) (X i₀) = -s) ∧
      ∀ w : Fin n → ℝ, IsPolytopeEdge (hPoly X) u w →
        activeSet X u ∩ activeSet X w = activeSet X u \ {i₀} → w = v := by
  rcases (isPolytopeVertex_iff_activeSet_card hgp u).mp hu with ⟨huP, huC⟩
  have hbij := evalActiveLM_bijective huC (hgp.1 _ huC.le)
  let target : activeSet X u → ℝ := fun i => if i.1 = i₀ then -1 else 0
  obtain ⟨d, hd⟩ := hbij.2 target
  have hd_i0 : dot d (X i₀) = -1 := by
    have := congr_fun hd ⟨i₀, hi₀⟩; simpa [evalActiveLM, target] using this
  have hd_other : ∀ j ∈ activeSet X u \ {i₀}, dot d (X j) = 0 := by
    intro j hj
    rcases Finset.mem_sdiff.mp hj with ⟨hju, hjne⟩
    have hne : j ≠ i₀ := Finset.notMem_singleton.mp hjne
    have := congr_fun hd ⟨j, hju⟩
    simpa [evalActiveLM, target, hne] using this
  have hd0 : d ≠ 0 := fun h => by rw [h, dot_zero_left] at hd_i0; norm_num at hd_i0
  let cand : Finset (Fin N) := Finset.univ.filter (fun k => 0 < dot d (X k))
  have hcand_ne : cand.Nonempty := by
    by_contra hempty
    have hall : ∀ k : Fin N, dot d (X k) ≤ 0 := fun k => le_of_not_gt fun hp =>
      hempty ⟨k, mem_filter.mpr ⟨Finset.mem_univ k, hp⟩⟩
    exact ((isBounded_halfspacePolytope_iff hn X).mp hbdd) ⟨d, hd0, hall⟩
  let stepFn : Fin N → ℝ := fun k => (1 - dot u (X k)) / dot d (X k)
  have hstep_pos : ∀ k ∈ cand, 0 < stepFn k := by
    intro k hk
    have hdk : 0 < dot d (X k) := (mem_filter.mp hk).2
    have hkn : k ∉ activeSet X u := by
      intro hku
      by_cases hki : k = i₀
      · rw [hki, hd_i0] at hdk; norm_num at hdk
      · have := hd_other k (Finset.mem_sdiff.mpr ⟨hku, Finset.notMem_singleton.mpr hki⟩)
        linarith
    have hlt : dot u (X k) < 1 := lt_of_le_of_ne (huP k) (fun h => hkn (mem_activeSet.mpr h))
    exact div_pos (by linarith) hdk
  obtain ⟨k₀, hk₀, hk₀min⟩ := cand.exists_min_image stepFn hcand_ne
  let s : ℝ := stepFn k₀
  have hs : 0 < s := hstep_pos k₀ hk₀
  let v : Fin n → ℝ := u + s • d
  have hvP : v ∈ hPoly X := by
    intro i
    change dot (u + s • d) (X i) ≤ 1; rw [dot_add_left, dot_smul_left]
    by_cases hdi : 0 < dot d (X i)
    · have hic : i ∈ cand := mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩
      have hle : s ≤ stepFn i := hk₀min i hic
      have hmul : s * dot d (X i) ≤ 1 - dot u (X i) := by
        calc s * dot d (X i) ≤ stepFn i * dot d (X i) := mul_le_mul_of_nonneg_right hle hdi.le
          _ = 1 - dot u (X i) := div_mul_cancel₀ _ hdi.ne'
      linarith
    · have : s * dot d (X i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hdi)
      linarith [huP i]
  have hsub_v : insert k₀ (activeSet X u \ {i₀}) ⊆ activeSet X v := by
    intro j hj
    rw [mem_activeSet]
    change dot (u + s • d) (X j) = 1; rw [dot_add_left, dot_smul_left]
    rcases mem_insert.mp hj with hjk | hjo
    · rw [hjk]
      have hdk : 0 < dot d (X k₀) := (mem_filter.mp hk₀).2
      have : s * dot d (X k₀) = 1 - dot u (X k₀) := div_mul_cancel₀ _ hdk.ne'
      linarith
    · rw [hd_other j hjo, mul_zero, add_zero, mem_activeSet.mp (Finset.mem_sdiff.mp hjo).1]
  have hk₀_not : k₀ ∉ activeSet X u \ {i₀} := by
    intro hmem
    have hdk : 0 < dot d (X k₀) := (mem_filter.mp hk₀).2
    linarith [hd_other k₀ hmem]
  have hcard_ins : (insert k₀ (activeSet X u \ {i₀})).card = n := by
    have hss : ({i₀} : Finset (Fin N)) ⊆ activeSet X u := Finset.singleton_subset_iff.mpr hi₀
    rw [card_insert_of_notMem hk₀_not, Finset.card_sdiff_of_subset hss,
      card_singleton, huC]
    omega
  have hv_act : activeSet X v = insert k₀ (activeSet X u \ {i₀}) :=
    (eq_of_subset_of_card_le hsub_v (by rw [hcard_ins]; exact hgp.2.1 v)).symm
  have hv_vert : IsPolytopeVertex (hPoly X) v :=
    (isPolytopeVertex_iff_activeSet_card hgp v).mpr ⟨hvP, by rw [hv_act, hcard_ins]⟩
  have hk₀_nu : k₀ ∉ activeSet X u := by
    intro hku
    by_cases hki : k₀ = i₀
    · have hdk : 0 < dot d (X k₀) := (mem_filter.mp hk₀).2
      rw [hki, hd_i0] at hdk; norm_num at hdk
    · exact hk₀_not (Finset.mem_sdiff.mpr ⟨hku, Finset.notMem_singleton.mpr hki⟩)
  have hinter : activeSet X u ∩ activeSet X v = activeSet X u \ {i₀} := by
    rw [hv_act]
    ext j; simp only [Finset.mem_inter, mem_insert, Finset.mem_sdiff, mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, Or.inr ⟨h1, h2⟩⟩⟩
    rcases h2 with rfl | ⟨_, h2⟩
    · exact False.elim (hk₀_nu h1)
    · exact h2
  have huv : u ≠ v := fun heq => by
    have : dot v (X i₀) = 1 - s := by
      change dot (u + s • d) (X i₀) = 1 - s
      rw [dot_add_left, dot_smul_left, mem_activeSet.mp hi₀, hd_i0]; ring
    rw [← heq, mem_activeSet.mp hi₀] at this; linarith
  have hedge : IsPolytopeEdge (hPoly X) u v :=
    (isPolytopeEdge_iff_activeSet_inter hn hgp hu hv_vert).mpr
      ⟨huv, by rw [hinter, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hi₀),
        card_singleton, huC]⟩
  have hdiff : v - u = s • d := by simp [v]
  refine ⟨v, hedge, hinter, ⟨s, hs, by rw [hdiff, dot_smul_left, hd_i0]; ring⟩, ?_⟩
  intro w hw hwinter
  have hwP : w ∈ hPoly X := hw.2.1.1
  let t : ℝ := -dot (w - u) (X i₀)
  have hwu : w - u = t • d := by
    apply hbij.1
    ext ⟨j, hju⟩
    change dot (w - u) (X j) = dot (t • d) (X j); rw [dot_smul_left]
    by_cases hji : j = i₀
    · subst hji; rw [hd_i0]; simp [t]
    · have hjmem : j ∈ activeSet X u \ {i₀} :=
        Finset.mem_sdiff.mpr ⟨hju, Finset.notMem_singleton.mpr hji⟩
      rw [hd_other j hjmem, mul_zero, dot_sub_left, mem_activeSet.mp hju]
      have hjw : j ∈ activeSet X w := (Finset.mem_inter.mp (hwinter.symm ▸ hjmem)).2
      rw [mem_activeSet.mp hjw, sub_self]
  have ht_pos : 0 < t := by
    have hni0 : i₀ ∉ activeSet X w := fun h => by
      have : i₀ ∈ activeSet X u \ {i₀} := hwinter ▸ Finset.mem_inter.mpr ⟨hi₀, h⟩
      simp at this
    have hlt : dot w (X i₀) < 1 := lt_of_le_of_ne (hwP i₀) (fun h => hni0 (mem_activeSet.mpr h))
    simp only [t, dot_sub_left, mem_activeSet.mp hi₀]; linarith
  have hw_eq : w = u + t • d := by ext k; have := congr_fun hwu k; simp at this ⊢; linarith
  have hts : t ≤ s := by
    have hwk := hwP k₀
    have hdk : 0 < dot d (X k₀) := (mem_filter.mp hk₀).2
    rw [hw_eq, dot_add_left, dot_smul_left] at hwk
    have : t ≤ (1 - dot u (X k₀)) / dot d (X k₀) := (le_div_iff₀ hdk).mpr (by linarith)
    exact this
  by_cases heq_ts : t = s
  · rw [hw_eq, heq_ts]
  · have hlt_ts : t < s := lt_of_le_of_ne hts heq_ts
    have hconv : (t / s) • v + (1 - t / s) • u = w := by
      rw [hw_eq]; simp only [v]; ext k; simp
      have hsne : s ≠ 0 := hs.ne'
      field_simp; ring
    have := (hw.2.1.2 v hvP u huP (t / s) (div_pos ht_pos hs) ((div_lt_one hs).mpr hlt_ts) hconv).2
    exact False.elim (hw.2.2.1 this)

private lemma skeleton_isRegular_of_bounded {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 1 ≤ n) (hgp : PolytopeGP X) (hbdd : Bornology.IsBounded (hPoly X))
    (hfin : (polytopeVertices (hPoly X)).Finite) :
    @IsRegularGraph (polytopeVertices (hPoly X)) hfin.fintype
      (polytopeSkeleton (hPoly X)) n := by
  let _ : Fintype (polytopeVertices (hPoly X)) := hfin.fintype
  have := Classical.decEq (polytopeVertices (hPoly X))
  intro u
  have huC : (activeSet X u.1).card = n := ((isPolytopeVertex_iff_activeSet_card hgp u.1).mp u.2).2
  let Nset : Finset (polytopeVertices (hPoly X)) :=
    (toFinite {w : polytopeVertices (hPoly X) |
      (polytopeSkeleton (hPoly X)).Adj u w}).toFinset
  have hnb := fun i₀ : activeSet X u.1 =>
    exists_unique_neighbor_dropping hn hgp hbdd u.2 i₀.2
  let φ : (i₀ : Fin N) → i₀ ∈ activeSet X u.1 → polytopeVertices (hPoly X) :=
    fun i₀ hi₀ =>
      ⟨Classical.choose (hnb ⟨i₀, hi₀⟩), (Classical.choose_spec (hnb ⟨i₀, hi₀⟩)).1.2.1⟩
  have hbij_card : (activeSet X u.1).card = Nset.card := by
    refine Finset.card_bij φ ?_ ?_ ?_
    · intro i₀ hi₀
      simpa [Nset, φ, polytopeSkeleton] using (Classical.choose_spec (hnb ⟨i₀, hi₀⟩)).1
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Classical.choose_spec (hnb ⟨i₁, hi₁⟩)).2.1
      have h2 := (Classical.choose_spec (hnb ⟨i₂, hi₂⟩)).2.1
      have hval : Classical.choose (hnb ⟨i₁, hi₁⟩) = Classical.choose (hnb ⟨i₂, hi₂⟩) :=
        congr_arg Subtype.val heq
      have hsdiff : activeSet X u.1 \ {i₁} = activeSet X u.1 \ {i₂} := by rw [← h1, ← h2, hval]
      by_contra hne
      have hm : i₁ ∈ activeSet X u.1 \ {i₂} :=
        Finset.mem_sdiff.mpr ⟨hi₁, Finset.notMem_singleton.mpr hne⟩
      rw [← hsdiff] at hm; simp at hm
    · intro w hw
      have hadj : IsPolytopeEdge (hPoly X) u.1 w.1 := by
        simpa [Nset, polytopeSkeleton] using hw
      have hi := ((isPolytopeEdge_iff_activeSet_inter hn hgp u.2 w.2).mp hadj).2
      have hcard : (activeSet X u.1 \ activeSet X w.1).card = 1 := by
        rw [← Finset.sdiff_inter_self_left,
          Finset.card_sdiff_of_subset inter_subset_left, hi, huC]; omega
      rcases Finset.card_eq_one.mp hcard with ⟨i₀, hi₀s⟩
      have hi₀u : i₀ ∈ activeSet X u.1 :=
        (Finset.mem_sdiff.mp (hi₀s ▸ Finset.mem_singleton_self i₀)).1
      have hinter : activeSet X u.1 ∩ activeSet X w.1 = activeSet X u.1 \ {i₀} := by
        ext j
        have hj := Finset.ext_iff.mp hi₀s j
        simp only [Finset.mem_inter, Finset.mem_sdiff, mem_singleton] at hj ⊢
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h3 => (hj.mpr h3).2 h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, Classical.not_not.mp fun h3 => h2 (hj.mp ⟨h1, h3⟩)⟩⟩
      have huniq := (Classical.choose_spec (hnb ⟨i₀, hi₀u⟩)).2.2.2 w.1 hadj hinter
      exact ⟨i₀, hi₀u, Subtype.ext huniq.symm⟩
  exact hbij_card.symm.trans huC

private lemma vertex_local_max_is_global_max {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 1 ≤ n) (hgp : PolytopeGP X) (hbdd : Bornology.IsBounded (hPoly X))
    {u : Fin n → ℝ} (hu : IsPolytopeVertex (hPoly X) u) (c : Fin n → ℝ)
    (hloc : ∀ w : Fin n → ℝ, IsPolytopeEdge (hPoly X) u w → dot c w ≤ dot c u) :
    ∀ x ∈ hPoly X, dot c x ≤ dot c u := by
  intro x hx
  have huC : (activeSet X u).card = n := ((isPolytopeVertex_iff_activeSet_card hgp u).mp hu).2
  have hbij := evalActiveLM_bijective huC (hgp.1 _ huC.le)
  have hnb := fun i : activeSet X u =>
    exists_unique_neighbor_dropping hn hgp hbdd hu i.2
  let w : activeSet X u → Fin n → ℝ := fun i => Classical.choose (hnb i)
  have hw_spec := fun i : activeSet X u => Classical.choose_spec (hnb i)
  let s : activeSet X u → ℝ := fun i => Classical.choose (hw_spec i).2.2.1
  have hs_pos : ∀ i : activeSet X u, 0 < s i := fun i => (Classical.choose_spec (hw_spec i).2.2.1).1
  have hs_eq : ∀ i : activeSet X u, dot (w i - u) (X i.1) = -s i :=
    fun i => (Classical.choose_spec (hw_spec i).2.2.1).2
  have hw_orth : ∀ i j : activeSet X u, j ≠ i → dot (w i - u) (X j.1) = 0 := by
    intro i j hji
    have hjmem : j.1 ∈ activeSet X u \ {i.1} :=
      Finset.mem_sdiff.mpr ⟨j.2, Finset.notMem_singleton.mpr (Subtype.coe_ne_coe.mpr hji)⟩
    have hjw : j.1 ∈ activeSet X (w i) := (Finset.mem_inter.mp ((hw_spec i).2.1.symm ▸ hjmem)).2
    rw [dot_sub_left, mem_activeSet.mp hjw, mem_activeSet.mp j.2, sub_self]
  let α : activeSet X u → ℝ := fun i => (1 - dot x (X i.1)) / s i
  have hα_nn : ∀ i : activeSet X u, 0 ≤ α i := fun i =>
    div_nonneg (sub_nonneg.mpr (hx i.1)) (hs_pos i).le
  have hdecomp : x - u = ∑ i : activeSet X u, α i • (w i - u) := by
    apply hbij.1
    ext j
    change dot (x - u) (X j.1) = dot (∑ i : activeSet X u, α i • (w i - u)) (X j.1)
    have hsum : dot (∑ i : activeSet X u, α i • (w i - u)) (X j.1) =
        ∑ i : activeSet X u, α i * dot (w i - u) (X j.1) := by
      simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [sum_mul, mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    rw [hsum, Finset.sum_eq_single j]
    · rw [hs_eq j, dot_sub_left, mem_activeSet.mp j.2]
      simp only [α]
      have hsne : s j ≠ 0 := (hs_pos j).ne'
      field_simp; ring
    · intro i _ hij; rw [hw_orth i j hij.symm, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  have hcdiff : dot c (x - u) = ∑ i : activeSet X u, α i * dot c (w i - u) := by
    rw [hdecomp]; simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have hle0 : dot c (x - u) ≤ 0 := by
    rw [hcdiff]
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hα_nn i) ?_
    have h1 := hloc (w i) (hw_spec i).1
    have h2 : dot c (w i - u) = dot c (w i) - dot c u := by
      rw [dot_comm c, dot_sub_left, dot_comm _ c, dot_comm _ c]
    linarith
  have : dot c (x - u) = dot c x - dot c u := by rw [dot_comm, dot_sub_left, dot_comm x, dot_comm u]
  linarith

private lemma exists_vertex_of_bounded {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 1 ≤ n) (hgp : PolytopeGP X) (hbdd : Bornology.IsBounded (hPoly X)) :
    (polytopeVertices (hPoly X)).Nonempty := by
  have hstep : ∀ m : ℕ, m ≤ n → ∃ x ∈ hPoly X, m ≤ (activeSet X x).card := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨0, fun i => by rw [dot_zero_left]; exact zero_le_one, Nat.zero_le _⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨x, hxP, hxm⟩
      by_cases hgt : m + 1 ≤ (activeSet X x).card
      · exact ⟨x, hxP, hgt⟩
      · have hxc : (activeSet X x).card = m := by omega
        have hxc_le : (activeSet X x).card ≤ n := by omega
        have hfr := finrank_ker_evalActiveLM hxc_le (hgp.1 _ hxc_le)
        have hpos : 0 < Module.finrank ℝ (LinearMap.ker (evalActiveLM X (activeSet X x))) := by
          omega
        have hne : LinearMap.ker (evalActiveLM X (activeSet X x)) ≠ ⊥ := fun hb => by
          rw [hb, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
        rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨d, hd, hd0⟩
        have hd_zero : ∀ j ∈ activeSet X x, dot d (X j) = 0 := fun j hj => congr_fun hd ⟨j, hj⟩
        let cand : Finset (Fin N) := Finset.univ.filter (fun i => 0 < dot d (X i))
        have hcand : cand.Nonempty := by
          by_contra he
          exact ((isBounded_halfspacePolytope_iff hn X).mp hbdd)
            ⟨d, hd0, fun i => le_of_not_gt fun hp =>
              he ⟨i, mem_filter.mpr ⟨Finset.mem_univ i, hp⟩⟩⟩
        let sf : Fin N → ℝ := fun i => (1 - dot x (X i)) / dot d (X i)
        obtain ⟨k₀, hk₀, hk₀min⟩ := cand.exists_min_image sf hcand
        have hdk₀ : 0 < dot d (X k₀) := (mem_filter.mp hk₀).2
        have hk₀n : k₀ ∉ activeSet X x := fun h => by linarith [hd_zero k₀ h]
        have hs0 : 0 ≤ sf k₀ := div_nonneg (sub_nonneg.mpr (hxP k₀)) hdk₀.le
        let y : Fin n → ℝ := x + sf k₀ • d
        have hyP : y ∈ hPoly X := fun i => by
          change dot (x + sf k₀ • d) (X i) ≤ 1; rw [dot_add_left, dot_smul_left]
          by_cases hdi : 0 < dot d (X i)
          · have hle := hk₀min i (mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩)
            have : sf k₀ * dot d (X i) ≤ 1 - dot x (X i) :=
              (mul_le_mul_of_nonneg_right hle hdi.le).trans (div_mul_cancel₀ _ hdi.ne').le
            linarith
          · have : sf k₀ * dot d (X i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 (le_of_not_gt hdi)
            linarith [hxP i]
        have hsub : insert k₀ (activeSet X x) ⊆ activeSet X y := by
          intro j hj
          rw [mem_activeSet]
          change dot (x + sf k₀ • d) (X j) = 1; rw [dot_add_left, dot_smul_left]
          rcases mem_insert.mp hj with hjk | hjx
          · rw [hjk]; have := div_mul_cancel₀ (1 - dot x (X k₀)) hdk₀.ne'; linarith
          · rw [hd_zero j hjx, mul_zero, add_zero, mem_activeSet.mp hjx]
        refine ⟨y, hyP, ?_⟩
        have hsc := card_le_card hsub
        rw [card_insert_of_notMem hk₀n, hxc] at hsc; exact hsc
  rcases hstep n le_rfl with ⟨v, hvP, hvc⟩
  have hcard : (activeSet X v).card = n := le_antisymm (hgp.2.1 v) hvc
  exact ⟨v, (isPolytopeVertex_iff_activeSet_card hgp v).mpr ⟨hvP, hcard⟩⟩

private lemma exists_reachable_argmax_vertex {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 1 ≤ n) (hgp : PolytopeGP X) (hbdd : Bornology.IsBounded (hPoly X))
    (u : polytopeVertices (hPoly X)) (c : Fin n → ℝ) :
    ∃ ustar : polytopeVertices (hPoly X),
      (polytopeSkeleton (hPoly X)).Reachable u ustar ∧
        ∀ x ∈ hPoly X, dot c x ≤ dot c ustar.1 := by
  let _ : Fintype (polytopeVertices (hPoly X)) :=
    (finite_and_vertexCount_le_choose hgp).1.fintype
  have := Classical.decEq (polytopeVertices (hPoly X))
  let R : Finset (polytopeVertices (hPoly X)) :=
    (toFinite {w : polytopeVertices (hPoly X) |
      (polytopeSkeleton (hPoly X)).Reachable u w}).toFinset
  have hRne : R.Nonempty := ⟨u, by simp [R]⟩
  obtain ⟨ustar, huR, humax⟩ := R.exists_max_image (fun w => dot c w.1) hRne
  have hreach : (polytopeSkeleton (hPoly X)).Reachable u ustar := by simpa [R] using huR
  refine ⟨ustar, hreach, vertex_local_max_is_global_max hn hgp hbdd ustar.2 c ?_⟩
  intro w hw
  let wv : polytopeVertices (hPoly X) := ⟨w, hw.2.1⟩
  have hwR : wv ∈ R := by
    have hr : (polytopeSkeleton (hPoly X)).Reachable u wv :=
      hreach.trans (SimpleGraph.Adj.reachable hw)
    simpa [R] using hr
  exact humax wv hwR

private lemma exists_separating_functional {n : ℕ} {S : Finset (Fin n → ℝ)} :
    ∃ c : Fin n → ℝ, ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dot c u ≠ dot c v := by
  have := Classical.decEq (Fin n → ℝ)
  let pairs : Finset ((Fin n → ℝ) × (Fin n → ℝ)) := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  let curve : ℝ → Fin n → ℝ := fun t k => t ^ (k.1 : ℕ)
  have hfin_bad : ∀ p ∈ pairs, {t : ℝ | dot (curve t) (p.1 - p.2) = 0}.Finite := by
    intro p hp
    have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (mem_filter.mp hp).2
    let Q : Polynomial ℝ := ∑ k : Fin n, Polynomial.C (p.1 k - p.2 k) * Polynomial.X ^ (k.1 : ℕ)
    have hQne : Q ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, p.1 k₀ - p.2 k₀ ≠ 0 := by
        by_contra hall
        apply hne; ext k; exact Classical.not_not.mp fun h => hall ⟨k, h⟩
      intro hQ0
      have hcoeff := congr_arg (fun P : Polynomial ℝ => P.coeff k₀.1) hQ0
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow] at hcoeff
      have hcoeff0 : (∑ k : Fin n, (p.1 k - p.2 k) * if k₀.1 = k.1 then (1 : ℝ) else 0) = 0 := by
        simpa using hcoeff
      rw [Finset.sum_eq_single k₀] at hcoeff0
      · exact hk₀ (by simpa using hcoeff0)
      · intro k _ hk; simp [Fin.val_ne_of_ne hk.symm]
      · intro h; exact False.elim (h (Finset.mem_univ k₀))
    refine Q.roots.toFinset.finite_toSet.subset fun t ht => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot]
    have heval : Q.eval t = dot (curve t) (p.1 - p.2) := by
      simp [Q, Polynomial.eval_finsetSum, dot, curve, mul_comm]
    exact heval.trans ht
  have hunion : (⋃ p ∈ pairs, {t : ℝ | dot (curve t) (p.1 - p.2) = 0}).Finite :=
    pairs.finite_toSet.biUnion hfin_bad
  obtain ⟨t₀, ht₀⟩ := hunion.exists_notMem
  refine ⟨curve t₀, fun u hu v hv huv heq => ht₀ ?_⟩
  refine Set.mem_iUnion₂.mpr ⟨(u, v),
    mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩, ?_⟩
  change dot (curve t₀) (u - v) = 0
  rw [dot_comm, dot_sub_left, dot_comm u, dot_comm v, heq, sub_self]

private lemma skeleton_connected_of_bounded {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 1 ≤ n) (hgp : PolytopeGP X) (hbdd : Bornology.IsBounded (hPoly X)) :
    (polytopeSkeleton (hPoly X)).Connected := by
  have hfin := (finite_and_vertexCount_le_choose hgp).1
  have hne := exists_vertex_of_bounded hn hgp hbdd
  obtain ⟨c, hc⟩ := exists_separating_functional (S := hfin.toFinset)
  refine { preconnected := fun u v => ?_, nonempty := hne.to_subtype }
  obtain ⟨u₁, hru₁, hmax₁⟩ := exists_reachable_argmax_vertex hn hgp hbdd u c
  obtain ⟨v₁, hrv₁, hmax₂⟩ := exists_reachable_argmax_vertex hn hgp hbdd v c
  have heq : u₁ = v₁ := by
    by_contra hne'
    have h1 := hmax₁ v₁.1 v₁.2.1
    have h2 := hmax₂ u₁.1 u₁.2.1
    exact hc u₁.1 (hfin.mem_toFinset.mpr u₁.2) v₁.1 (hfin.mem_toFinset.mpr v₁.2)
      (Subtype.coe_ne_coe.mpr hne') (le_antisymm h2 h1)
  rw [← heq] at hrv₁; exact hru₁.trans hrv₁.symm

private lemma shell_diameter_lower_bound {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 2 ≤ n) (hgp : PolytopeGP X) {ρm ρp : ℝ} (hρm : 0 < ρm) (hρlt : ρm < ρp)
    (hinner : ∀ i : Fin N, eNorm (X i) ≤ 1 / ρm)
    (houter : ∀ x ∈ hPoly X, eNorm x ≤ ρp) :
    Bornology.IsBounded (hPoly X) ∧ ∃ u v : polytopeVertices (hPoly X),
        (polytopeSkeleton (hPoly X)).Reachable u v ∧ 1 / sqrt ((ρp / ρm) ^ 2 - 1) ≤
            (((polytopeSkeleton (hPoly X)).dist u v : ℕ) : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hρp : 0 < ρp := hρm.trans hρlt
  have hbdd : Bornology.IsBounded (hPoly X) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨ρp, fun x hx => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hρp.le).mpr fun k => ?_
    have hk : x k ^ 2 ≤ normSq x :=
      single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ k)
    have h1 : |x k| ≤ eNorm x := by rw [← Real.sqrt_sq_eq_abs]; exact sqrt_le_sqrt hk
    exact h1.trans (houter x hx)
  have hedge_len : ∀ a b : Fin n → ℝ, IsPolytopeEdge (hPoly X) a b →
      eNorm (a - b) ≤ 2 * sqrt (ρp ^ 2 - ρm ^ 2) := by
    intro a b hab
    have haP : a ∈ hPoly X := hab.1.1
    have hbP : b ∈ hPoly X := hab.2.1.1
    let m : Fin n → ℝ := (1 / 2 : ℝ) • (a + b)
    have hcard_inter : (activeSet X a ∩ activeSet X b).card = n - 1 :=
      ((isPolytopeEdge_iff_activeSet_inter hn1 hgp hab.1 hab.2.1).mp hab).2
    have hpos : 0 < (activeSet X a ∩ activeSet X b).card := by omega
    rcases card_pos.mp hpos with ⟨i, hi⟩
    rcases Finset.mem_inter.mp hi with ⟨hia, hib⟩
    have hmi : dot m (X i) = 1 := by
      change dot ((1 / 2 : ℝ) • (a + b)) (X i) = 1
      rw [dot_smul_left, dot_add_left, mem_activeSet.mp hia, mem_activeSet.mp hib]; ring
    have hm_norm : ρm ≤ eNorm m := by
      have hcs := dot_le_euclidNorm_mul m (X i)
      rw [hmi] at hcs
      have hmul : 1 ≤ eNorm m * (1 / ρm) :=
        hcs.trans (mul_le_mul_of_nonneg_left (hinner i) (euclidNorm_nonneg m))
      rwa [mul_one_div, one_le_div hρm] at hmul
    have hpar := euclidNormSq_parallelogram a b
    have ha_sq : normSq a ≤ ρp ^ 2 := by
      rw [← euclidNorm_sq]; nlinarith [houter a haP, euclidNorm_nonneg a]
    have hb_sq : normSq b ≤ ρp ^ 2 := by
      rw [← euclidNorm_sq]; nlinarith [houter b hbP, euclidNorm_nonneg b]
    have hm_sq : ρm ^ 2 ≤ normSq m := by
      rw [← euclidNorm_sq]; nlinarith [hm_norm, euclidNorm_nonneg m]
    have hdiff_sq : normSq (a - b) ≤ (2 * sqrt (ρp ^ 2 - ρm ^ 2)) ^ 2 := by
      rw [mul_pow, sq_sqrt (by nlinarith)]; linarith
    exact sqrt_le_iff.mpr ⟨by positivity, hdiff_sq⟩
  have hconn := skeleton_connected_of_bounded hn1 hgp hbdd
  let e0 : Fin n → ℝ := fun k => if k = ⟨0, hn1⟩ then 1 else 0
  have he0_norm : eNorm e0 = 1 := by simp [eNorm, normSq, e0]
  have hpos_in : ρm • e0 ∈ hPoly X := fun i => by
    have hcs := dot_le_euclidNorm_mul e0 (X i)
    rw [he0_norm, one_mul] at hcs; rw [dot_smul_left]
    have h1 := mul_le_mul_of_nonneg_left (hcs.trans (hinner i)) hρm.le
    have h2 : ρm * (1 / ρm) = 1 := mul_one_div_cancel hρm.ne'
    linarith
  have hneg_in : (-ρm) • e0 ∈ hPoly X := fun i => by
    have hcs := abs_dot_le_euclidNorm_mul e0 (X i)
    rw [he0_norm, one_mul] at hcs; rw [dot_smul_left]
    have h1 : -dot e0 (X i) ≤ 1 / ρm := (neg_le_abs _).trans (hcs.trans (hinner i))
    have h2 := mul_le_mul_of_nonneg_left h1 hρm.le
    have h3 : ρm * (1 / ρm) = 1 := mul_one_div_cancel hρm.ne'
    linarith
  have hneV : Nonempty (polytopeVertices (hPoly X)) := hconn.nonempty
  obtain ⟨u₀⟩ := hneV
  obtain ⟨u, _, humax⟩ := exists_reachable_argmax_vertex hn1 hgp hbdd u₀ e0
  obtain ⟨v, _, hvmax⟩ := exists_reachable_argmax_vertex hn1 hgp hbdd u₀ (-e0)
  have hu_ge : ρm ≤ u.1 ⟨0, hn1⟩ := by
    have h := humax (ρm • e0) hpos_in
    simpa [dot, e0] using h
  have hv_le : v.1 ⟨0, hn1⟩ ≤ -ρm := by
    have h := hvmax ((-ρm) • e0) hneg_in
    simp [dot, e0] at h; linarith
  have huv_norm : 2 * ρm ≤ eNorm (u.1 - v.1) := by
    have h0 : 2 * ρm ≤ u.1 ⟨0, hn1⟩ - v.1 ⟨0, hn1⟩ := by linarith
    let k0 : Fin n := ⟨0, hn1⟩
    have hsq : (2 * ρm) ^ 2 ≤ normSq (u.1 - v.1) := by
      calc (2 * ρm) ^ 2 ≤ (u.1 k0 - v.1 k0) ^ 2 := by nlinarith
        _ ≤ normSq (u.1 - v.1) :=
          single_le_sum (f := fun k : Fin n => (u.1 k - v.1 k) ^ 2)
            (fun k _ => sq_nonneg (u.1 k - v.1 k)) (Finset.mem_univ k0)
    exact le_sqrt_of_sq_le hsq
  have hreach : (polytopeSkeleton (hPoly X)).Reachable u v := hconn.preconnected u v
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hwalk_len : ∀ {x y : polytopeVertices (hPoly X)}
      (q : (polytopeSkeleton (hPoly X)).Walk x y),
      eNorm (x.1 - y.1) ≤ (q.length : ℝ) * (2 * sqrt (ρp ^ 2 - ρm ^ 2)) := by
    intro x y q
    induction q with
    | nil => simp [eNorm, normSq]
    | @cons a b c hadj r ih =>
      calc eNorm (a.1 - c.1)
          ≤ eNorm (a.1 - b.1) + eNorm (b.1 - c.1) := euclidNorm_sub_le a.1 b.1 c.1
        _ ≤ 2 * sqrt (ρp ^ 2 - ρm ^ 2) + (r.length : ℝ) * (2 * sqrt (ρp ^ 2 - ρm ^ 2)) :=
            add_le_add (hedge_len a.1 b.1 hadj) ih
        _ = ((r.length + 1 : ℕ) : ℝ) * (2 * sqrt (ρp ^ 2 - ρm ^ 2)) := by push_cast; ring
  have htot : 2 * ρm ≤ (((polytopeSkeleton (hPoly X)).dist u v : ℕ) : ℝ) *
        (2 * sqrt (ρp ^ 2 - ρm ^ 2)) := by
    simpa [hp] using huv_norm.trans (hwalk_len p)
  refine ⟨hbdd, u, v, hreach, ?_⟩
  have hdiff_pos : 0 < ρp ^ 2 - ρm ^ 2 := by nlinarith
  have hrad_pos : 0 < sqrt ((ρp / ρm) ^ 2 - 1) := by
    apply sqrt_pos.mpr
    have : 1 < ρp / ρm := (one_lt_div hρm).mpr hρlt
    nlinarith
  have hrad_eq : sqrt (ρp ^ 2 - ρm ^ 2) = ρm * sqrt ((ρp / ρm) ^ 2 - 1) := by
    have : ρp ^ 2 - ρm ^ 2 = ρm ^ 2 * ((ρp / ρm) ^ 2 - 1) := by field_simp
    rw [this, sqrt_mul (sq_nonneg ρm), sqrt_sq hρm.le]
  rw [hrad_eq] at htot; rw [div_le_iff₀ hrad_pos]; nlinarith

private lemma equatorialEdgeCut_le_slice {n N : ℕ} {X : Fin N → Fin (n + 1) → ℝ}
    (hn : 1 ≤ n) (hgp : PolytopeGP X)
    (hgp_slice : PolytopeGP (fun i => tailVec (X i))) :
    equatorialEdgeCutCount (Nat.succ_pos n) X ≤ vertexCount (fun i => tailVec (X i)) ∧
      (Bornology.IsBounded (hPoly X) →
        equatorialEdgeCutCount (Nat.succ_pos n) X = vertexCount (fun i => tailVec (X i))) := by
  let Y : Fin N → Fin n → ℝ := fun i => tailVec (X i)
  let Eset := {p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) |
    IsPolytopeEdge (hPoly X) p.1 p.2 ∧
      p.1 ⟨0, Nat.succ_pos n⟩ < 0 ∧ 0 ≤ p.2 ⟨0, Nat.succ_pos n⟩}
  let Vslice := polytopeVertices (hPoly Y)
  have hdot_zero : ∀ (z : Fin (n + 1) → ℝ), z 0 = 0 → ∀ i : Fin N,
      dot z (X i) = dot (tailVec z) (Y i) := by
    intro z hz0 i
    simp only [dot, Fin.sum_univ_succ, hz0, zero_mul, zero_add, tailVec, Y]
  have hcross : ∀ p : Eset, let u := p.1.1; let v := p.1.2; let s := (-u 0) / (v 0 - u 0)
      let z := (1 - s) • u + s • v
      0 < s ∧ s < 1 ∧ z 0 = 0 ∧
        IsPolytopeVertex (hPoly Y) (tailVec z) := by
    intro ⟨⟨u, v⟩, hedge, hu0, hv0⟩
    have hvC := ((isPolytopeVertex_iff_activeSet_card hgp v).mp hedge.2.1).2
    have hu0' : u 0 < 0 := hu0
    have hv0' : 0 ≤ v 0 := hv0
    have hv0_pos : 0 < v 0 := lt_of_le_of_ne hv0' (hgp.2.2 v hvC 0).symm
    let s : ℝ := (-u 0) / (v 0 - u 0)
    have hden : 0 < v 0 - u 0 := by linarith
    have hs0 : 0 < s := div_pos (by linarith) hden
    have hs1 : s < 1 := (div_lt_one hden).mpr (by linarith)
    let z : Fin (n + 1) → ℝ := (1 - s) • u + s • v
    have hz0 : z 0 = 0 := by
      change (1 - s) * u 0 + s * v 0 = 0
      have hne : v 0 - u 0 ≠ 0 := hden.ne'
      simp only [s]; field_simp [hne]; ring
    have hzY : tailVec z ∈ hPoly Y := fun i => by
      rw [← hdot_zero z hz0 i]
      change dot ((1 - s) • u + s • v) (X i) ≤ 1; rw [dot_add_left, dot_smul_left, dot_smul_left]
      have h1 := hedge.1.1 i; have h2 := hedge.2.1.1 i
      nlinarith
    have hact_z : activeSet Y (tailVec z) = activeSet X u ∩ activeSet X v := by
      ext i; simp only [mem_activeSet, Finset.mem_inter, ← hdot_zero z hz0 i]
      change dot ((1 - s) • u + s • v) (X i) = 1 ↔ dot u (X i) = 1 ∧ dot v (X i) = 1
      rw [dot_add_left, dot_smul_left, dot_smul_left]
      have h1 := hedge.1.1 i; have h2 := hedge.2.1.1 i
      exact ⟨fun h => ⟨by nlinarith, by nlinarith⟩, fun ⟨g1, g2⟩ => by rw [g1, g2]; ring⟩
    have hcard : (activeSet Y (tailVec z)).card = n := by
      rw [hact_z]
      simpa using ((isPolytopeEdge_iff_activeSet_inter (by omega) hgp hedge.1 hedge.2.1).mp hedge).2
    exact ⟨hs0, hs1, hz0, (isPolytopeVertex_iff_activeSet_card hgp_slice _).mpr ⟨hzY, hcard⟩⟩
  let slicePt : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → Fin n → ℝ := fun p =>
    let s := (-p.1 0) / (p.2 0 - p.1 0)
    tailVec ((1 - s) • p.1 + s • p.2)
  let φ : Eset → Vslice := fun p => ⟨slicePt p.1, (hcross p).2.2.2⟩
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ heq
    rcases p₁ with ⟨⟨u₁, v₁⟩, he1, hu1_0, hv1_0⟩
    rcases p₂ with ⟨⟨u₂, v₂⟩, he2, hu2_0, hv2_0⟩
    have hc1 := hcross ⟨(u₁, v₁), he1, hu1_0, hv1_0⟩
    have hc2 := hcross ⟨(u₂, v₂), he2, hu2_0, hv2_0⟩
    rcases hc1 with ⟨hs1_0, hs1_1, hz1_0, _⟩
    rcases hc2 with ⟨hs2_0, hs2_1, hz2_0, _⟩
    let s₁ := (-u₁ 0) / (v₁ 0 - u₁ 0)
    let s₂ := (-u₂ 0) / (v₂ 0 - u₂ 0)
    let z₁ : Fin (n + 1) → ℝ := (1 - s₁) • u₁ + s₁ • v₁
    let z₂ : Fin (n + 1) → ℝ := (1 - s₂) • u₂ + s₂ • v₂
    have htail_eq : tailVec z₁ = tailVec z₂ := congr_arg Subtype.val heq
    have hz_eq : z₁ = z₂ := by
      ext k
      refine Fin.cases ?_ ?_ k
      · exact hz1_0.trans hz2_0.symm
      · intro j; exact congr_fun htail_eq j
    have hz_seg1 : z₁ ∈ segment ℝ u₁ v₁ := ⟨1 - s₁, s₁, by linarith, hs1_0.le, by ring, rfl⟩
    have hz_seg2 : z₂ ∈ segment ℝ u₂ v₂ := ⟨1 - s₂, s₂, by linarith, hs2_0.le, by ring, rfl⟩
    have hconv2 : (1 - s₂) • u₂ + (1 - (1 - s₂)) • v₂ ∈ segment ℝ u₁ v₁ := by
      have : 1 - (1 - s₂) = s₂ := by ring
      rw [this]; change z₂ ∈ segment ℝ u₁ v₁; rwa [← hz_eq]
    have hconv1 : (1 - s₁) • u₁ + (1 - (1 - s₁)) • v₁ ∈ segment ℝ u₂ v₂ := by
      have : 1 - (1 - s₁) = s₁ := by ring
      rw [this]; change z₁ ∈ segment ℝ u₂ v₂; rwa [hz_eq]
    have hu1v1 := he2.2.2.2 u₁ he1.1.1 v₁ he1.2.1.1 (1 - s₁) (by linarith) (by linarith) hconv1
    have hvert_end : ∀ {w a b : Fin (n + 1) → ℝ}, IsPolytopeVertex (hPoly X) w →
        a ∈ hPoly X → b ∈ hPoly X →
        w ∈ segment ℝ a b → w = a ∨ w = b := by
      intro w a b hw ha hb ⟨α, β, hα, hβ, hαβ, hcomb⟩
      by_cases hα0 : α = 0
      · right; have hβ1 : β = 1 := by linarith
        rw [hα0, hβ1] at hcomb; simpa using hcomb.symm
      · by_cases hβ0 : β = 0
        · left; have hα1 : α = 1 := by linarith
          rw [hα1, hβ0] at hcomb; simpa using hcomb.symm
        · have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
          have hβp : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
          have hβeq : β = 1 - α := by linarith
          rw [hβeq] at hcomb; exact Or.inl (hw.2 a ha b hb α hαp (by linarith) hcomb).1.symm
    have hu_eq : u₁ = u₂ := by
      rcases hvert_end he1.1 he2.1.1 he2.2.1.1 hu1v1.1 with h | h
      · exact h
      · have h0 : u₁ 0 = v₂ 0 := congr_fun h 0
        have : u₁ 0 < 0 := hu1_0
        have : 0 ≤ v₂ 0 := hv2_0
        linarith
    have hv_eq : v₁ = v₂ := by
      rcases hvert_end he1.2.1 he2.1.1 he2.2.1.1 hu1v1.2 with h | h
      · have h0 : v₁ 0 = u₂ 0 := congr_fun h 0
        have : 0 ≤ v₁ 0 := hv1_0
        have : u₂ 0 < 0 := hu2_0
        linarith
      · exact h
    exact Subtype.ext (Prod.ext hu_eq hv_eq)
  have : Finite Vslice := (finite_and_vertexCount_le_choose hgp_slice).1
  refine ⟨Nat.card_le_card_of_injective φ hφ_inj, fun hbdd => ?_⟩
  have hφ_surj : Function.Surjective φ := by
    intro ⟨w, hw⟩
    rcases (isPolytopeVertex_iff_activeSet_card hgp_slice w).mp hw with ⟨hwY, hwC⟩
    let z : Fin (n + 1) → ℝ := Fin.cons 0 w
    have hz0 : z 0 = 0 := rfl
    have hzt : tailVec z = w := funext fun _ => rfl
    have hzP : z ∈ hPoly X := fun i => by
      rw [hdot_zero z hz0 i, hzt]; exact hwY i
    let J : Finset (Fin N) := activeSet (fun i => tailVec (X i)) w
    have hJcard : J.card = n := hwC
    have hliJ : LinearIndependent ℝ (fun j : J => tailVec (X j.1)) := hgp_slice.1 J hJcard.le
    have hsurjY := evalActiveLM_surjective (X := fun i => tailVec (X i)) hliJ
    obtain ⟨η, hη⟩ := hsurjY (fun j : J => -X j.1 0)
    let d : Fin (n + 1) → ℝ := Fin.cons 1 η
    have hd0 : d 0 = 1 := rfl
    have hd_ne : d ≠ 0 := fun h => by have := congr_fun h 0; simp [d] at this
    have hdJ : ∀ j ∈ J, dot d (X j) = 0 := by
      intro j hj
      have hjη : dot η (Y j) = -X j 0 := congr_fun hη ⟨j, hj⟩
      simp only [dot, Fin.sum_univ_succ, d, Fin.cons_zero, Fin.cons_succ, one_mul]
      change X j 0 + dot η (Y j) = 0; linarith
    have hshoot : ∀ dir : Fin (n + 1) → ℝ, dir ≠ 0 → (∀ j ∈ J, dot dir (X j) = 0) →
        ∃ t : ℝ, 0 < t ∧ IsPolytopeVertex (hPoly X) (z + t • dir) ∧
          J ⊆ activeSet X (z + t • dir) := by
      intro dir hdir hdirJ
      let cand : Finset (Fin N) := Finset.univ.filter (fun i => 0 < dot dir (X i))
      have hcand : cand.Nonempty := by
        by_contra he
        exact ((isBounded_halfspacePolytope_iff (by omega) X).mp hbdd)
          ⟨dir, hdir, fun i => le_of_not_gt fun hp =>
            he ⟨i, mem_filter.mpr ⟨Finset.mem_univ i, hp⟩⟩⟩
      let sf : Fin N → ℝ := fun i => (1 - dot z (X i)) / dot dir (X i)
      obtain ⟨k₀, hk₀, hk₀min⟩ := cand.exists_min_image sf hcand
      have hdk₀ : 0 < dot dir (X k₀) := (mem_filter.mp hk₀).2
      have hk₀nJ : k₀ ∉ J := fun h => by linarith [hdirJ k₀ h]
      have hzk₀ : dot z (X k₀) < 1 := by
        rw [hdot_zero z hz0 k₀, hzt]
        exact lt_of_le_of_ne (hwY k₀) (fun h => hk₀nJ (mem_activeSet.mpr h))
      have ht : 0 < sf k₀ := div_pos (by linarith) hdk₀
      let q := z + sf k₀ • dir
      have hqP : q ∈ hPoly X := fun i => by
        change dot (z + sf k₀ • dir) (X i) ≤ 1; rw [dot_add_left, dot_smul_left]
        by_cases hdi : 0 < dot dir (X i)
        · have hle := hk₀min i (mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩)
          have : sf k₀ * dot dir (X i) ≤ 1 - dot z (X i) :=
            (mul_le_mul_of_nonneg_right hle hdi.le).trans (div_mul_cancel₀ _ hdi.ne').le
          linarith
        · have : sf k₀ * dot dir (X i) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hdi)
          linarith [hzP i]
      have hsub : insert k₀ J ⊆ activeSet X q := by
        intro i hi
        rw [mem_activeSet]
        change dot (z + sf k₀ • dir) (X i) = 1; rw [dot_add_left, dot_smul_left]
        rcases mem_insert.mp hi with hik | hiJ
        · rw [hik]; have := div_mul_cancel₀ (1 - dot z (X k₀)) hdk₀.ne'; linarith
        · rw [hdirJ i hiJ, mul_zero, add_zero, hdot_zero z hz0 i, hzt, mem_activeSet.mp hiJ]
      have hcard : (activeSet X q).card = n + 1 := by
        refine le_antisymm (hgp.2.1 q) ?_
        have := card_le_card hsub
        rw [card_insert_of_notMem hk₀nJ, hJcard] at this; exact this
      exact ⟨sf k₀, ht, (isPolytopeVertex_iff_activeSet_card hgp q).mpr ⟨hqP, hcard⟩,
        (Finset.subset_insert k₀ J).trans hsub⟩
    obtain ⟨tp, htp, hvV, hJv⟩ := hshoot d hd_ne hdJ
    obtain ⟨tm, htm, huV, hJu⟩ := hshoot (-d) (neg_ne_zero.mpr hd_ne)
      (fun j hj => by rw [dot_neg_left, hdJ j hj, neg_zero])
    let v := z + tp • d
    let u := z + tm • (-d)
    have hu0 : u 0 < 0 := by change 0 + tm * (-1) < 0; linarith
    have hv0 : 0 < v 0 := by change 0 + tp * 1 > 0; linarith
    have huv : u ≠ v := fun h => by have := congr_fun h 0; linarith
    have hinter_card : (activeSet X u ∩ activeSet X v).card = n := by
      have hge : n ≤ (activeSet X u ∩ activeSet X v).card :=
        hJcard.symm.le.trans (card_le_card (subset_inter hJu hJv))
      have huC := ((isPolytopeVertex_iff_activeSet_card hgp u).mp huV).2
      have hlt : (activeSet X u ∩ activeSet X v).card < n + 1 := by
        have hss : activeSet X u ∩ activeSet X v ⊂ activeSet X u :=
          ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq => huv <| by
            have hsub : activeSet X u ⊆ activeSet X v :=
              fun i hi => (Finset.mem_inter.mp (heq.symm ▸ hi)).2
            have hvC := ((isPolytopeVertex_iff_activeSet_card hgp v).mp hvV).2
            exact activeSet_injective_on_vertices hgp huV hvV
              (eq_of_subset_of_card_le hsub (by omega))⟩
        have := card_lt_card hss; omega
      omega
    have hedge : IsPolytopeEdge (hPoly X) u v :=
      (isPolytopeEdge_iff_activeSet_inter (by omega) hgp huV hvV).mpr ⟨huv, hinter_card⟩
    refine ⟨⟨(u, v), hedge, hu0, hv0.le⟩, Subtype.ext ?_⟩
    have hs_eq : (-u 0) / (v 0 - u 0) = tm / (tp + tm) := by
      have hu0v : u 0 = -tm := by change 0 + tm * (-1) = -tm; ring
      have hv0v : v 0 = tp := by change 0 + tp * 1 = tp; ring
      rw [hu0v, hv0v]; ring
    have hcomb : (1 - (-u 0) / (v 0 - u 0)) • u + ((-u 0) / (v 0 - u 0)) • v = z := by
      rw [hs_eq]
      have hden : tp + tm ≠ 0 := by linarith
      ext k; simp only [u, v, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      field_simp; ring
    change tailVec ((1 - (-u 0) / (v 0 - u 0)) • u + ((-u 0) / (v 0 - u 0)) • v) = w
    rw [hcomb, hzt]
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private lemma boolSign_ne_zero (b : Bool) : boolSign b ≠ 0 := by
  cases b <;> norm_num [boolSign]

private lemma boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

private lemma schlafli_orthant_card :
    ∀ (n N : ℕ), 1 ≤ n → 1 ≤ N → ∀ (X : Fin N → Fin n → ℝ), HyperplaneGP X →
      (toFinite {ε : Fin N → Bool |
        ∃ d : Fin n → ℝ, ∀ i : Fin N, 0 < boolSign (ε i) * dot d (X i)}).toFinset.card =
      2 * ∑ k ∈ Finset.range n, Nat.choose (N - 1) k := by
  intro n N
  induction N generalizing n with
  | zero => intro _ hN; omega
  | succ M ihN =>
    intro hn _ X hgp
    cases M with
    | zero =>
      have hX0 : X 0 ≠ 0 := by
        have hli := hgp {0} (by simp; omega)
        intro h0
        have := hli.ne_zero ⟨0, Finset.mem_singleton_self 0⟩
        exact this h0
      have hpos : 0 < dot (X 0) (X 0) :=
        lt_of_le_of_ne (dot_self_nonneg _) (fun h => hX0 (dot_self_eq_zero.mp h.symm))
      have hall : (toFinite {ε : Fin 1 → Bool |
          ∃ d : Fin n → ℝ, ∀ i : Fin 1, 0 < boolSign (ε i) * dot d (X i)}).toFinset =
          Finset.univ := by
        ext ε; simp only [Set.Finite.mem_toFinset, Finset.mem_univ, iff_true]
        refine ⟨boolSign (ε 0) • X 0, fun i => ?_⟩
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; rw [dot_smul_left, ← mul_assoc, boolSign_sq, one_mul]; exact hpos
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_one]
      have hsum : ∑ k ∈ Finset.range n, Nat.choose 0 k = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk0; exact Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk0)
        · intro h; exact False.elim (h (Finset.mem_range.mpr hn))
      rw [hsum, mul_one]
    | succ m =>
      cases n with
      | zero => omega
      | succ p =>
        cases p with
        | zero =>
          have hXi : ∀ i : Fin (m + 2), X i 0 ≠ 0 := by
            intro i h0
            have hli := hgp {i} (by simp)
            apply hli.ne_zero ⟨i, Finset.mem_singleton_self i⟩
            ext k; fin_cases k; exact h0
          let εp : Fin (m + 2) → Bool := fun i =>
            @ite _ (0 < X i 0) (Classical.propDecidable _) true false
          let εm : Fin (m + 2) → Bool := fun i =>
            @ite _ (0 < X i 0) (Classical.propDecidable _) false true
          have := Classical.decEq (Fin (m + 2) → Bool)
          have hne_pm : εp ≠ εm := fun h => by
            have := congr_fun h 0
            simp only [εp, εm] at this
            split_ifs at this
          have hset : (toFinite {ε : Fin (m + 2) → Bool |
              ∃ d : Fin 1 → ℝ, ∀ i : Fin (m + 2), 0 < boolSign (ε i) * dot d (X i)}).toFinset =
              {εp, εm} := by
            ext ε; simp only [Set.Finite.mem_toFinset, mem_insert, mem_singleton]
            refine ⟨fun ⟨d, hd⟩ => ?_, fun h => ?_⟩
            · have hd0 : d 0 ≠ 0 := fun h0 => by
                have := hd 0; simp [dot, h0] at this
              rcases lt_or_gt_of_ne hd0 with hneg | hpos
              · right; ext i
                have hi := hd i; simp only [dot, Fin.sum_univ_one] at hi
                simp only [εm]
                split_ifs with hxi
                · cases hε : ε i
                  · rfl
                  · rw [hε] at hi; simp [boolSign] at hi; nlinarith
                · have hxneg : X i 0 < 0 := lt_of_le_of_ne (le_of_not_gt hxi) (hXi i)
                  cases hε : ε i
                  · rw [hε] at hi; simp [boolSign] at hi; nlinarith
                  · rfl
              · left; ext i
                have hi := hd i; simp only [dot, Fin.sum_univ_one] at hi
                simp only [εp]
                split_ifs with hxi
                · cases hε : ε i
                  · rw [hε] at hi; simp [boolSign] at hi; nlinarith
                  · rfl
                · have hxneg : X i 0 < 0 := lt_of_le_of_ne (le_of_not_gt hxi) (hXi i)
                  cases hε : ε i
                  · rfl
                  · rw [hε] at hi; simp [boolSign] at hi; nlinarith
            · rcases h with rfl | rfl
              · refine ⟨fun _ => 1, fun i => ?_⟩
                simp only [dot, Fin.sum_univ_one, one_mul, εp]
                split_ifs with hxi
                · simp [boolSign, hxi]
                · have hxneg : X i 0 < 0 := lt_of_le_of_ne (le_of_not_gt hxi) (hXi i)
                  simp [boolSign]; linarith
              · refine ⟨fun _ => -1, fun i => ?_⟩
                simp only [dot, Fin.sum_univ_one, neg_one_mul, εm]
                split_ifs with hxi
                · simp [boolSign]; linarith
                · have hxneg : X i 0 < 0 := lt_of_le_of_ne (le_of_not_gt hxi) (hXi i)
                  simp [boolSign]; linarith
          rw [hset, Finset.card_pair hne_pm]; simp
        | succ q =>
          let M := m + 1
          let ilast : Fin (M + 1) := Fin.last M
          let Xinit : Fin M → Fin (q + 2) → ℝ := fun i => X i.castSucc
          have hgp_init : HyperplaneGP Xinit := by
            intro I hI
            let I' : Finset (Fin (M + 1)) := I.image Fin.castSucc
            have hcard : I'.card ≤ q + 2 := by
              rw [Finset.card_image_of_injective _ (Fin.castSucc_injective M)]; exact hI
            have hli := hgp I' hcard
            exact hli.comp (fun i : I => ⟨i.1.castSucc, Finset.mem_image_of_mem _ i.2⟩)
              (fun a b h => Subtype.ext (Fin.castSucc_injective M (congr_arg Subtype.val h)))
          let iso : (Fin (q + 2) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (q + 2)) :=
            (WithLp.linearEquiv 2 ℝ (Fin (q + 2) → ℝ)).symm
          have hlast_ne : X ilast ≠ 0 := by
            intro h0
            have hli := hgp {ilast} (by simp)
            exact hli.ne_zero ⟨ilast, Finset.mem_singleton_self _⟩ h0
          let H : Submodule ℝ (EuclideanSpace ℝ (Fin (q + 2))) :=
            (Submodule.span ℝ {iso (X ilast)})ᗮ
          have hHfr : Module.finrank ℝ H = q + 1 := by
            have h1 := Submodule.finrank_add_finrank_orthogonal
              (Submodule.span ℝ ({iso (X ilast)} : Set (EuclideanSpace ℝ (Fin (q + 2)))))
            have h2 : Module.finrank ℝ
                (Submodule.span ℝ ({iso (X ilast)} : Set (EuclideanSpace ℝ (Fin (q + 2))))) = 1 :=
              finrank_span_singleton (fun h => hlast_ne (iso.injective (h.trans iso.map_zero.symm)))
            have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin (q + 2))) = q + 2 := by
              simp [finrank_euclideanSpace]
            change Module.finrank ℝ H = q + 1
            have h1' : 1 + Module.finrank ℝ H = q + 2 := by
              have := h1; rwa [h2, h3] at this
            omega
          let B : Module.Basis (Fin (q + 1)) ℝ H := Module.finBasisOfFinrankEq ℝ H hHfr
          let emb : (Fin (q + 1) → ℝ) → (Fin (q + 2) → ℝ) :=
            fun y => iso.symm ((B.equivFun.symm y : H).1)
          have hemb_orth : ∀ y : Fin (q + 1) → ℝ, dot (emb y) (X ilast) = 0 := by
            intro y
            have hmem : (B.equivFun.symm y : H).1 ∈ H := (B.equivFun.symm y).2
            have hinner : @inner ℝ (EuclideanSpace ℝ (Fin (q + 2))) _
                (iso (X ilast)) (B.equivFun.symm y : H).1 = 0 :=
              (Submodule.mem_orthogonal _ _).mp hmem _ (Submodule.subset_span rfl)
            rw [PiLp.inner_apply] at hinner
            have hsum : ∑ j : Fin (q + 2), emb y j * X ilast j = 0 := by
              simpa [emb, iso] using hinner
            exact hsum
          have hemb_surj : ∀ d : Fin (q + 2) → ℝ, dot d (X ilast) = 0 →
              ∃ y : Fin (q + 1) → ℝ, emb y = d := by
            intro d hd
            have hmem : iso d ∈ H := by
              rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply]
              simpa [dot, iso, mul_comm] using hd
            refine ⟨B.equivFun ⟨iso d, hmem⟩, ?_⟩
            have hba : B.equivFun.symm (B.equivFun ⟨iso d, hmem⟩) = ⟨iso d, hmem⟩ :=
              B.equivFun.symm_apply_apply _
            change iso.symm (B.equivFun.symm (B.equivFun ⟨iso d, hmem⟩) : H).1 = d
            rw [hba]; exact iso.symm_apply_apply d
          let Y : Fin M → Fin (q + 1) → ℝ := fun i k =>
            dot (emb (Pi.single k 1)) (Xinit i)
          have hdot_emb : ∀ (y : Fin (q + 1) → ℝ) (i : Fin M),
              dot y (Y i) = dot (emb y) (Xinit i) := by
            intro y i
            have hy : B.equivFun.symm y =
                ∑ k : Fin (q + 1), y k • B.equivFun.symm (Pi.single k 1) := by
              apply B.equivFun.injective
              ext k; simp [map_sum, map_smul, Pi.single_apply]
            have hemb_sum : emb y = ∑ k : Fin (q + 1), y k • emb (Pi.single k 1) := by
              simp only [emb, hy, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul]
            rw [hemb_sum]; simp only [dot, Y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            simp_rw [sum_mul, mul_sum]
            rw [Finset.sum_comm]
            exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
          have hgp_Y : HyperplaneGP Y := by
            intro I hI
            rw [Fintype.linearIndependent_iff]
            intro a ha
            let w : Fin (q + 2) → ℝ := ∑ i : I, a i • Xinit i.1
            have hw_orth : iso w ∈ Hᗮ := by
              rw [Submodule.mem_orthogonal]
              intro u hu
              let y := B.equivFun ⟨u, hu⟩
              have hu_eq : u = iso (emb y) := by
                change u = iso (iso.symm (B.equivFun.symm (B.equivFun ⟨u, hu⟩) : H).1); simp
              rw [hu_eq]
              have hexp : @inner ℝ (EuclideanSpace ℝ (Fin (q + 2))) _ (iso (emb y)) (iso w) =
                  ∑ i : I, a i * dot (emb y) (Xinit i.1) := by
                rw [PiLp.inner_apply]
                have h1 : ∑ j : Fin (q + 2), @inner ℝ ℝ _ ((iso (emb y)).ofLp j) ((iso w).ofLp j) =
                    ∑ j : Fin (q + 2), (∑ i : I, a i * Xinit i.1 j) * emb y j := by
                  refine sum_congr rfl fun j _ => ?_
                  simp [iso, w]
                rw [h1]
                simp_rw [sum_mul, dot, mul_sum]
                rw [Finset.sum_comm]
                exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
              have hzero : ∑ i : I, a i * dot (emb y) (Xinit i.1) =
                  dot y (∑ i : I, a i • Y i.1) := by
                simp_rw [← hdot_emb]
                simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                simp_rw [mul_sum]
                rw [Finset.sum_comm]
                exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
              rw [hexp, hzero, ha, dot_comm, dot_zero_left]
            have hspan : Hᗮ = Submodule.span ℝ {iso (X ilast)} := Submodule.orthogonal_orthogonal _
            rw [hspan, Submodule.mem_span_singleton] at hw_orth
            rcases hw_orth with ⟨c, hc⟩
            have hrel : ∑ i : I, a i • Xinit i.1 + (-c) • X ilast = 0 := by
              have hcw : w = c • X ilast := iso.injective (by simpa [map_smul] using hc.symm)
              change w + (-c) • X ilast = 0; rw [hcw]; ext k; simp
            let J : Finset (Fin (M + 1)) := insert ilast (I.image Fin.castSucc)
            have hnot : ilast ∉ I.image Fin.castSucc := by
              intro hm
              rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
              exact (Fin.castSucc_lt_last j).ne hj
            have hJcard : J.card ≤ q + 2 := by
              rw [card_insert_of_notMem hnot,
                Finset.card_image_of_injective _ (Fin.castSucc_injective M)]; omega
            have hliJ := Fintype.linearIndependent_iff.mp (hgp J hJcard)
            let coeffFn : Fin (M + 1) → ℝ := fun j =>
              if hj : j = ilast then -c
              else if hm : ⟨j.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
                  (fun he => hj (Fin.ext he))⟩ ∈ I
                then a ⟨⟨j.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
                  (fun he => hj (Fin.ext he))⟩, hm⟩
                else 0
            have hcoeff_cast : ∀ i : I, coeffFn i.1.castSucc = a i := by
              intro i
              have hne : i.1.castSucc ≠ ilast := (Fin.castSucc_lt_last i.1).ne
              simp [coeffFn, hne, i.2]
            have hsumJ : ∑ j : J, coeffFn j.1 • X j.1 = 0 := by
              have hcs : ∑ j : J, coeffFn j.1 • X j.1 = ∑ j ∈ J, coeffFn j • X j :=
                sum_coe_sort J (fun j => coeffFn j • X j)
              rw [hcs, Finset.sum_insert hnot,
                Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective M h)]
              have h1 : coeffFn ilast • X ilast = (-c) • X ilast := by simp [coeffFn]
              have h2 : ∑ i ∈ I, coeffFn i.castSucc • X i.castSucc = ∑ i : I, a i • Xinit i.1 := by
                rw [← sum_coe_sort I (fun i => coeffFn i.castSucc • X i.castSucc)]
                exact sum_congr rfl fun i _ => by rw [hcoeff_cast i]
              rw [h1, h2]; exact (add_comm (-c • X ilast) (∑ i : I, a i • Xinit i.1)).trans hrel
            intro i
            have hiJ : i.1.castSucc ∈ J := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.2)
            have h0 := hliJ (fun j : J => coeffFn j.1) hsumJ ⟨i.1.castSucc, hiJ⟩
            simpa [hcoeff_cast i] using h0
          let Rfull := (toFinite {ε : Fin (M + 1) → Bool |
            ∃ d : Fin (q + 2) → ℝ, ∀ i : Fin (M + 1), 0 < boolSign (ε i) * dot d (X i)}).toFinset
          let Rinit := (toFinite {ε : Fin M → Bool |
            ∃ d : Fin (q + 2) → ℝ, ∀ i : Fin M, 0 < boolSign (ε i) * dot d (Xinit i)}).toFinset
          let Rslice := (toFinite {ε : Fin M → Bool |
            ∃ y : Fin (q + 1) → ℝ, ∀ i : Fin M, 0 < boolSign (ε i) * dot y (Y i)}).toFinset
          let extBool : (Fin M → Bool) → Bool → (Fin (M + 1) → Bool) := fun ε b => Fin.snoc ε b
          have hmem_ext : ∀ (ε : Fin M → Bool) (b : Bool), extBool ε b ∈ Rfull ↔
                ∃ d : Fin (q + 2) → ℝ, (∀ i : Fin M, 0 < boolSign (ε i) * dot d (Xinit i)) ∧
                  0 < boolSign b * dot d (X ilast) := by
            intro ε b
            simp only [Rfull, Set.Finite.mem_toFinset, extBool]
            refine ⟨fun ⟨d, hd⟩ => ⟨d, fun i => by simpa [Xinit] using hd i.castSucc,
              by simpa [ilast] using hd (Fin.last M)⟩,
              fun ⟨d, h1, h2⟩ => ⟨d, fun i => Fin.lastCases (by simpa [ilast] using h2)
                (fun j => by simpa [Xinit] using h1 j) i⟩⟩
          have hboth_iff : ∀ ε : Fin M → Bool,
              (extBool ε true ∈ Rfull ∧ extBool ε false ∈ Rfull) ↔ ε ∈ Rslice := by
            intro ε
            simp only [hmem_ext, Rslice, Set.Finite.mem_toFinset]
            refine ⟨fun ⟨⟨dp, hp1, hp2⟩, ⟨dm, hm1, hm2⟩⟩ => ?_, fun ⟨y, hy⟩ => ?_⟩
            · simp only [boolSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at hp2 hm2
              have hdn : dot dm (X ilast) < 0 := by linarith
              let ap : ℝ := -dot dm (X ilast)
              let am : ℝ := dot dp (X ilast)
              have hap : 0 < ap := by linarith
              have ham : 0 < am := hp2
              let d0 : Fin (q + 2) → ℝ := ap • dp + am • dm
              have hd0_orth : dot d0 (X ilast) = 0 := by
                change dot (ap • dp + am • dm) (X ilast) = 0
                rw [dot_add_left, dot_smul_left, dot_smul_left]; simp only [ap, am]; ring
              obtain ⟨y, hy_eq⟩ := hemb_surj d0 hd0_orth
              refine ⟨y, fun i => ?_⟩
              rw [hdot_emb, hy_eq]
              change 0 < boolSign (ε i) * dot (ap • dp + am • dm) (Xinit i)
              rw [dot_add_left, dot_smul_left, dot_smul_left]; nlinarith [hp1 i, hm1 i]
            · let d0 := emb y
              have hd0_pos : ∀ i : Fin M, 0 < boolSign (ε i) * dot d0 (Xinit i) := fun i => by
                rw [← hdot_emb]; exact hy i
              have hXpos : 0 < dot (X ilast) (X ilast) :=
                lt_of_le_of_ne (dot_self_nonneg _) (fun h => hlast_ne (dot_self_eq_zero.mp h.symm))
              have hpert : ∀ s : ℝ, s ≠ 0 → ∃ δ : ℝ, 0 < δ ∧
                    ∀ i : Fin M, 0 < boolSign (ε i) * dot (d0 + (δ * s) • X ilast) (Xinit i) := by
                intro s _
                have hMne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨0, Finset.mem_univ 0⟩
                let bound : Fin M → ℝ := fun i =>
                  (boolSign (ε i) * dot d0 (Xinit i)) / (2 * (|s * dot (X ilast) (Xinit i)| + 1))
                obtain ⟨i₀, _, hmin⟩ := Finset.univ.exists_min_image bound hMne
                have hδ : 0 < bound i₀ := div_pos (hd0_pos i₀) (by positivity)
                refine ⟨bound i₀, hδ, fun i => ?_⟩
                rw [dot_add_left, dot_smul_left, mul_add]
                have hle : bound i₀ ≤ bound i := hmin i (Finset.mem_univ i)
                have hterm : |boolSign (ε i) * ((bound i₀ * s) * dot (X ilast) (Xinit i))| ≤
                    (boolSign (ε i) * dot d0 (Xinit i)) / 2 := by
                  have hbs : |boolSign (ε i)| = 1 := by cases ε i <;> norm_num [boolSign]
                  rw [abs_mul, hbs, one_mul, mul_assoc, abs_mul, abs_of_pos hδ]
                  have hden : 0 < |s * dot (X ilast) (Xinit i)| + 1 := by positivity
                  calc bound i₀ * |s * dot (X ilast) (Xinit i)|
                      ≤ bound i * (|s * dot (X ilast) (Xinit i)| + 1) :=
                        mul_le_mul hle (by linarith) (abs_nonneg _) (hδ.le.trans hle)
                    _ = (boolSign (ε i) * dot d0 (Xinit i)) / 2 := by simp only [bound]; field_simp
                have hneg := neg_le_of_abs_le hterm
                have hpos_i := hd0_pos i
                linarith
              obtain ⟨δp, hδp, hpp⟩ := hpert 1 one_ne_zero
              obtain ⟨δm, hδm, hpm⟩ := hpert (-1) (by norm_num)
              refine ⟨⟨d0 + (δp * 1) • X ilast, hpp, ?_⟩, ⟨d0 + (δm * (-1)) • X ilast, hpm, ?_⟩⟩
              · rw [dot_add_left, hemb_orth, zero_add, dot_smul_left]
                simp only [boolSign, ↓reduceIte, one_mul, mul_one]; exact mul_pos hδp hXpos
              · rw [dot_add_left, hemb_orth, zero_add, dot_smul_left]
                simp only [boolSign, Bool.false_eq_true, ↓reduceIte]; nlinarith
          have heither_iff : ∀ ε : Fin M → Bool,
              (extBool ε true ∈ Rfull ∨ extBool ε false ∈ Rfull) ↔ ε ∈ Rinit := by
            intro ε
            simp only [hmem_ext, Rinit, Set.Finite.mem_toFinset]
            refine ⟨fun h => ?_, fun ⟨d, hd⟩ => ?_⟩
            · rcases h with ⟨d, h1, _⟩ | ⟨d, h1, _⟩ <;> exact ⟨d, h1⟩
            · by_cases hz : dot d (X ilast) = 0
              · obtain ⟨y, hy⟩ := hemb_surj d hz
                have hmemS : ε ∈ Rslice := by
                  simp only [Rslice, Set.Finite.mem_toFinset]
                  exact ⟨y, fun i => by rw [hdot_emb, hy]; exact hd i⟩
                have := (hboth_iff ε).mpr hmemS
                simp only [hmem_ext] at this; exact Or.inl this.1
              · rcases lt_or_gt_of_ne hz with hneg | hpos
                · right; refine ⟨d, hd, ?_⟩; simp [boolSign]; linarith
                · left; refine ⟨d, hd, ?_⟩; simp [boolSign, hpos]
          let Rt := Rinit.filter (fun ε => extBool ε true ∈ Rfull)
          let Rf := Rinit.filter (fun ε => extBool ε false ∈ Rfull)
          have hcard_full : Rfull.card = Rt.card + Rf.card := by
            let It := Rt.image (fun ε => extBool ε true)
            let If := Rf.image (fun ε => extBool ε false)
            have hunion : Rfull = It ∪ If := by
              ext η
              simp only [It, If, Rt, Rf, Finset.mem_union, Finset.mem_image, mem_filter]
              refine ⟨fun hη => ?_, fun h => ?_⟩
              · have hsplit : η = extBool (Fin.init η) (η (Fin.last M)) :=
                  (Fin.snoc_init_self η).symm
                cases hb : η (Fin.last M)
                · right; refine ⟨Fin.init η, ⟨?_, ?_⟩, ?_⟩
                  · exact (heither_iff _).mp (Or.inr (by rwa [hsplit, hb] at hη))
                  · rwa [hsplit, hb] at hη
                  · rw [← hb, ← hsplit]
                · left; refine ⟨Fin.init η, ⟨?_, ?_⟩, ?_⟩
                  · exact (heither_iff _).mp (Or.inl (by rwa [hsplit, hb] at hη))
                  · rwa [hsplit, hb] at hη
                  · rw [← hb, ← hsplit]
              · rcases h with ⟨ε, ⟨_, h⟩, rfl⟩ | ⟨ε, ⟨_, h⟩, rfl⟩ <;> exact h
            have hdisj : Disjoint It If := Finset.disjoint_left.mpr fun η h1 h2 => by
              rcases Finset.mem_image.mp h1 with ⟨ε₁, _, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨ε₂, _, heq⟩
              have := congr_fun heq (Fin.last M)
              simp [extBool] at this
            have hinj_b : ∀ b : Bool, Function.Injective (fun ε : Fin M → Bool => extBool ε b) :=
              fun b ε₁ ε₂ h => funext fun i => by
                simpa [extBool] using congr_fun h i.castSucc
            rw [hunion, Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ (hinj_b true),
              Finset.card_image_of_injective _ (hinj_b false)]
          have hunion_tf : Rt ∪ Rf = Rinit := by
            ext ε; simp only [Rt, Rf, Finset.mem_union, mem_filter]
            exact ⟨fun h => h.elim And.left And.left,
              fun h => ((heither_iff ε).mpr h).elim (fun ht => Or.inl ⟨h, ht⟩)
                (fun hf => Or.inr ⟨h, hf⟩)⟩
          have hinter_tf : Rt ∩ Rf = Rslice := by
            ext ε; simp only [Rt, Rf, Finset.mem_inter, mem_filter]
            refine ⟨fun ⟨⟨_, ht⟩, ⟨_, hf⟩⟩ => (hboth_iff ε).mp ⟨ht, hf⟩, fun hs => ?_⟩
            rcases (hboth_iff ε).mpr hs with ⟨ht, hf⟩
            have hi : ε ∈ Rinit := (heither_iff ε).mp (Or.inl ht)
            exact ⟨⟨hi, ht⟩, ⟨hi, hf⟩⟩
          have hrec : Rfull.card = Rinit.card + Rslice.card := by
            have := Finset.card_union_add_card_inter Rt Rf
            rw [hunion_tf, hinter_tf] at this; omega
          have h1 := ihN (q + 2) (by omega) (by omega) Xinit hgp_init
          have h2 := ihN (q + 1) (by omega) (by omega) Y hgp_Y
          change Rfull.card = _; rw [hrec, h1, h2, ← mul_add]; congr 1
          change (∑ k ∈ Finset.range (q + 2), Nat.choose m k) +
              (∑ k ∈ Finset.range (q + 1), Nat.choose m k) =
            ∑ k ∈ Finset.range (q + 2), Nat.choose (m + 1) k
          rw [Finset.sum_range_succ' _ (q + 1), Finset.sum_range_succ' _ (q + 1)]
          simp only [Nat.choose_zero_right, Nat.choose_succ_succ]; rw [sum_add_distrib]; ring

private lemma weak_orthant_iff_strict {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hN : 1 ≤ N) (hgp : HyperplaneGP X) (ε : Fin N → Bool) :
    (∃ d : Fin n → ℝ, d ≠ 0 ∧ ∀ i : Fin N, boolSign (ε i) * dot d (X i) ≤ 0) ↔
      (∃ d : Fin n → ℝ, ∀ i : Fin N, 0 < boolSign (!ε i) * dot d (X i)) := by
  have hneg : ∀ b : Bool, boolSign (!b) = -boolSign b := by
    intro b; cases b <;> norm_num [boolSign]
  refine ⟨fun ⟨d, hd0, hle⟩ => ?_, fun ⟨d, hpos⟩ => ?_⟩
  · let Z : Finset (Fin N) := Finset.univ.filter (fun i => dot d (X i) = 0)
    have hZlt : Z.card < n := by
      by_contra hge
      obtain ⟨I, hIZ, hIc⟩ := exists_subset_card_eq (show n ≤ Z.card by omega)
      have hbij := evalActiveLM_bijective hIc (hgp I hIc.le)
      apply hd0
      apply hbij.1
      ext ⟨i, hi⟩
      change dot d (X i) = dot 0 (X i); rw [dot_zero_left, (mem_filter.mp (hIZ hi)).2]
    obtain ⟨w, hw⟩ := evalActiveLM_surjective (hgp Z hZlt.le) (fun i : Z => -boolSign (ε i.1))
    have hwZ : ∀ i ∈ Z, boolSign (ε i) * dot w (X i) = -1 := by
      intro i hi
      have h1 : dot w (X i) = -boolSign (ε i) := congr_fun hw ⟨i, hi⟩
      rw [h1, mul_neg, boolSign_sq]
    let NZ : Finset (Fin N) := Finset.univ.filter (fun i => i ∉ Z)
    by_cases hNZ : NZ.Nonempty
    · let gap : Fin N → ℝ := fun i =>
        (-boolSign (ε i) * dot d (X i)) / (2 * (|dot w (X i)| + 1))
      have hgap : ∀ i ∈ NZ, 0 < gap i := by
        intro i hi
        have hnz : dot d (X i) ≠ 0 := fun h =>
          (mem_filter.mp hi).2 (mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hne0 : boolSign (ε i) * dot d (X i) ≠ 0 := mul_ne_zero (boolSign_ne_zero _) hnz
        have hlt : boolSign (ε i) * dot d (X i) < 0 := lt_of_le_of_ne (hle i) hne0
        exact div_pos (by linarith) (by positivity)
      obtain ⟨i₀, hi₀, hmin⟩ := NZ.exists_min_image gap hNZ
      let δ := gap i₀
      have hδ : 0 < δ := hgap i₀ hi₀
      refine ⟨d + δ • w, fun i => ?_⟩
      rw [hneg, dot_add_left, dot_smul_left]
      by_cases hiZ : i ∈ Z
      · have h0 : dot d (X i) = 0 := (mem_filter.mp hiZ).2
        have h1 := hwZ i hiZ
        rw [h0]; nlinarith
      · have hiN : i ∈ NZ := mem_filter.mpr ⟨Finset.mem_univ i, hiZ⟩
        have hle_g : δ ≤ gap i := hmin i hiN
        have hbd : |boolSign (ε i) * (δ * dot w (X i))| ≤ (-boolSign (ε i) * dot d (X i)) / 2 := by
          have hbs : |boolSign (ε i)| = 1 := by cases ε i <;> norm_num [boolSign]
          rw [abs_mul, hbs, one_mul, abs_mul, abs_of_pos hδ]
          calc δ * |dot w (X i)|
              ≤ gap i * (|dot w (X i)| + 1) :=
                mul_le_mul hle_g (by linarith) (abs_nonneg _) (hδ.le.trans hle_g)
            _ = (-boolSign (ε i) * dot d (X i)) / 2 := by simp only [gap]; field_simp
        have hpos_i : 0 < -boolSign (ε i) * dot d (X i) := by
          have := hgap i hiN
          have hden : 0 < 2 * (|dot w (X i)| + 1) := by positivity
          exact (div_pos_iff_of_pos_right hden).mp this
        have := le_of_abs_le hbd
        nlinarith
    · refine ⟨w, fun i => ?_⟩
      have hiZ : i ∈ Z := Classical.not_not.mp fun h =>
        hNZ ⟨i, mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
      rw [hneg]; linarith [hwZ i hiZ]
  · refine ⟨d, ?_, fun i => ?_⟩
    · by_cases hN : 0 < N
      · intro h0; have := hpos ⟨0, hN⟩; rw [h0, dot_zero_left, mul_zero] at this
        exact lt_irrefl 0 this
      · omega
    · have := hpos i; rw [hneg] at this; linarith

private lemma simplex_complete_skeleton {n : ℕ} (hn : 2 ≤ n)
    {X : Fin (n + 1) → Fin n → ℝ} (hgp : PolytopeGP X)
    (hbdd : Bornology.IsBounded (hPoly X)) :
    ∃ hfin : (polytopeVertices (hPoly X)).Finite,
      @Fintype.card (polytopeVertices (hPoly X)) hfin.fintype = n + 1 ∧
      polytopeSkeleton (hPoly X) = ⊤ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        @IsVertexExpander _ hfin.fintype (polytopeSkeleton (hPoly X)) ε ((1 - ε) / ε) ∧
        @IsEdgeExpander _ hfin.fintype (polytopeSkeleton (hPoly X))
          ε ((1 - ε) * ((n + 1 : ℕ) : ℝ)) := by
  have hfin := (finite_and_vertexCount_le_choose hgp).1
  have hcard_compl : ∀ j : Fin (n + 1), (Finset.univ \ {j} : Finset (Fin (n + 1))).card = n := by
    intro j
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, card_singleton]; omega
  let I0 : Finset (Fin (n + 1)) := Finset.univ \ {0}
  have hI0c : I0.card = n := hcard_compl 0
  have hli0 := hgp.1 I0 hI0c.le
  have hnot_li : ¬ LinearIndependent ℝ X := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at this; omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  have hex_rel : ∃ α : Fin (n + 1) → ℝ, (∑ i : Fin (n + 1), α i • X i = 0) ∧ α ≠ 0 := by
    by_contra hno
    exact hnot_li fun α hsum i => Classical.not_not.mp fun hne =>
      hno ⟨α, hsum, fun h0 => hne (congr_fun h0 i)⟩
  rcases hex_rel with ⟨α, hαsum, hα0⟩
  have hα_nz : ∀ j : Fin (n + 1), α j ≠ 0 := by
    intro j hj0
    let Ij : Finset (Fin (n + 1)) := Finset.univ \ {j}
    have hIjc : Ij.card = n := hcard_compl j
    have hliJ := Fintype.linearIndependent_iff.mp (hgp.1 Ij hIjc.le)
    have hsumJ : ∑ i : Ij, α i.1 • X i.1 = 0 := by
      have hcs : ∑ i : Ij, α i.1 • X i.1 = ∑ i ∈ Finset.univ.erase j, α i • X i := by
        rw [← Finset.sdiff_singleton_eq_erase]
        exact sum_coe_sort Ij (fun i => α i • X i)
      have hadd := (Finset.sum_erase_add Finset.univ (fun i => α i • X i)
        (Finset.mem_univ j)).trans hαsum
      rw [hj0, zero_smul, add_zero] at hadd; exact hcs.trans hadd
    apply hα0; ext k
    by_cases hkj : k = j
    · subst hkj; exact hj0
    · exact hliJ (fun i => α i.1) hsumJ ⟨k, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ k, Finset.notMem_singleton.mpr hkj⟩⟩
  let β : Fin (n + 1) → ℝ := fun i => α i / α 0
  have hβ0 : β 0 = 1 := div_self (hα_nz 0)
  have hβsum : ∑ i : Fin (n + 1), β i • X i = 0 := by
    have : ∑ i : Fin (n + 1), β i • X i = (1 / α 0) • ∑ i : Fin (n + 1), α i • X i := by
      rw [smul_sum]
      exact sum_congr rfl fun i _ => by simp [β, smul_smul, div_eq_mul_inv, mul_comm]
    rw [this, hαsum, smul_zero]
  have hβ_pos : ∀ i : Fin (n + 1), 0 < β i := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0; rw [hβ0]; exact zero_lt_one
    · have hne : β i ≠ 0 := div_ne_zero (hα_nz i) (hα_nz 0)
      by_contra hle
      have hneg : β i < 0 := lt_of_le_of_ne (le_of_not_gt hle) hne
      have hbij0 := evalActiveLM_bijective hI0c hli0
      obtain ⟨d, hd⟩ := hbij0.2 (fun k : I0 => if k.1 = i then -1 else 0)
      have hdi : dot d (X i) = -1 := by
        have hiI0 : i ∈ I0 :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.notMem_singleton.mpr hi0⟩
        simpa [evalActiveLM] using congr_fun hd ⟨i, hiI0⟩
      have hd_rest : ∀ k : Fin (n + 1), k ≠ 0 → k ≠ i → dot d (X k) = 0 := by
        intro k hk0 hki
        have hkI0 : k ∈ I0 :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, Finset.notMem_singleton.mpr hk0⟩
        simpa [evalActiveLM, hki] using congr_fun hd ⟨k, hkI0⟩
      have hd0 : dot d (X 0) = β i := by
        have h0 : ∑ k : Fin (n + 1), β k * dot d (X k) = 0 := by
          have : dot d (∑ k : Fin (n + 1), β k • X k) = 0 := by rw [hβsum, dot_comm, dot_zero_left]
          rw [← this]; simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          simp_rw [mul_sum]
          rw [Finset.sum_comm]
          exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
        rw [Fin.sum_univ_succ, hβ0, one_mul] at h0
        have htail : ∑ k : Fin n, β k.succ * dot d (X k.succ) = β i * (-1) := by
          obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi0
          rw [Finset.sum_eq_single i']
          · rw [hdi]
          · intro k _ hki'
            rw [hd_rest k.succ (Fin.succ_ne_zero k) (fun h => hki' (Fin.succ_injective _ h)),
              mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ i'))
        linarith
      have hd_ne : d ≠ 0 := fun h => by rw [h, dot_zero_left] at hdi; norm_num at hdi
      apply (isBounded_halfspacePolytope_iff (by omega) X).mp hbdd
      refine ⟨d, hd_ne, fun k => ?_⟩
      by_cases hk0 : k = 0
      · subst hk0; linarith
      · by_cases hki : k = i
        · subst hki; linarith
        · rw [hd_rest k hk0 hki]
  let S : ℝ := ∑ k : Fin (n + 1), β k
  have hSpos : ∀ j : Fin (n + 1), β j < S := by
    intro j
    have hsplit : S = β j + ∑ k ∈ Finset.univ.erase j, β k :=
      (add_sum_erase Finset.univ β (Finset.mem_univ j)).symm
    have hrem : 0 < ∑ k ∈ Finset.univ.erase j, β k := by
      have hne : (Finset.univ.erase j).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
      exact Finset.sum_pos (fun k _ => hβ_pos k) hne
    linarith
  have hv_of : ∀ j : Fin (n + 1), ∃ v : Fin n → ℝ,
      IsPolytopeVertex (hPoly X) v ∧ activeSet X v = Finset.univ \ {j} := by
    intro j
    let Ij : Finset (Fin (n + 1)) := Finset.univ \ {j}
    have hIjc : Ij.card = n := hcard_compl j
    obtain ⟨v, hv⟩ := (evalActiveLM_bijective hIjc (hgp.1 Ij hIjc.le)).2 (fun _ => 1)
    have hvi : ∀ i : Fin (n + 1), i ≠ j → dot v (X i) = 1 := fun i hij =>
      congr_fun hv ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.notMem_singleton.mpr hij⟩⟩
    have hvj : dot v (X j) = 1 - S / β j := by
      have h0 : ∑ k : Fin (n + 1), β k * dot v (X k) = 0 := by
        have : dot v (∑ k : Fin (n + 1), β k • X k) = 0 := by rw [hβsum, dot_comm, dot_zero_left]
        rw [← this]; simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
      have hsplit : β j * dot v (X j) + ∑ k ∈ Finset.univ.erase j, β k * dot v (X k) = 0 :=
        (add_sum_erase Finset.univ (fun k => β k * dot v (X k)) (Finset.mem_univ j)).trans h0
      have herase : ∑ k ∈ Finset.univ.erase j, β k * dot v (X k) = S - β j := by
        have h1 : ∑ k ∈ Finset.univ.erase j, β k * dot v (X k) = ∑ k ∈ Finset.univ.erase j, β k :=
          sum_congr rfl fun k hk => by rw [hvi k (Finset.ne_of_mem_erase hk), mul_one]
        have h2 := add_sum_erase Finset.univ β (Finset.mem_univ j)
        linarith
      have hbj : 0 < β j := hβ_pos j
      have hmul : S = (1 - dot v (X j)) * β j := by linarith
      have hdiv : S / β j = 1 - dot v (X j) := (div_eq_iff hbj.ne').mpr hmul
      linarith
    have hvj_lt : dot v (X j) < 1 := by
      rw [hvj]; have : 0 < S / β j := div_pos ((hβ_pos j).trans (hSpos j)) (hβ_pos j); linarith
    have hvP : v ∈ hPoly X := fun i => by
      by_cases hij : i = j
      · subst hij; exact hvj_lt.le
      · rw [hvi i hij]
    have hact : activeSet X v = Ij := by
      ext i; simp only [mem_activeSet, Ij, Finset.mem_sdiff, Finset.mem_univ, true_and,
        mem_singleton]
      exact ⟨fun h hij => by subst hij; linarith, fun hij => hvi i hij⟩
    exact ⟨v, (isPolytopeVertex_iff_activeSet_card hgp v).mpr ⟨hvP, hact ▸ hIjc⟩, hact⟩
  let _ : Fintype (polytopeVertices (hPoly X)) := hfin.fintype
  let ψ : Fin (n + 1) → polytopeVertices (hPoly X) :=
    fun j => ⟨Classical.choose (hv_of j), (Classical.choose_spec (hv_of j)).1⟩
  have hψ_inj : Function.Injective ψ := by
    intro j₁ j₂ heq
    have h1 := (Classical.choose_spec (hv_of j₁)).2
    have h2 := (Classical.choose_spec (hv_of j₂)).2
    have hval : Classical.choose (hv_of j₁) = Classical.choose (hv_of j₂) :=
      congr_arg Subtype.val heq
    have hact : (Finset.univ \ {j₁} : Finset (Fin (n + 1))) = Finset.univ \ {j₂} := by
      rw [← h1, ← h2, hval]
    by_contra hne
    have : j₁ ∈ (Finset.univ \ {j₂} : Finset (Fin (n + 1))) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr hne⟩
    rw [← hact] at this; simp at this
  have hψ_surj : Function.Surjective ψ := by
    intro u
    have huC := ((isPolytopeVertex_iff_activeSet_card hgp u.1).mp u.2).2
    have hdiff : (Finset.univ \ activeSet X u.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, huC]; omega
    rcases Finset.card_eq_one.mp hdiff with ⟨j, hj⟩
    have hact : activeSet X u.1 = Finset.univ \ {j} := by
      ext i
      have hi := Finset.ext_iff.mp hj i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_singleton] at hi ⊢
      exact ⟨fun h hij => (hi.mpr hij) h, fun h => Classical.not_not.mp fun hn' => h (hi.mp hn')⟩
    refine ⟨j, Subtype.ext ?_⟩
    exact activeSet_injective_on_vertices hgp (Classical.choose_spec (hv_of j)).1 u.2
      ((Classical.choose_spec (hv_of j)).2.trans hact.symm)
  have hcard : Fintype.card (polytopeVertices (hPoly X)) = n + 1 := by
    rw [← Fintype.card_of_bijective ⟨hψ_inj, hψ_surj⟩, Fintype.card_fin]
  have htop : polytopeSkeleton (hPoly X) = ⊤ := by
    ext u v; simp only [SimpleGraph.top_adj, ne_eq]
    refine ⟨fun h => Subtype.coe_ne_coe.mp h.2.2.1, fun hne => ?_⟩
    obtain ⟨j₁, rfl⟩ := hψ_surj u
    obtain ⟨j₂, rfl⟩ := hψ_surj v
    have hjne : j₁ ≠ j₂ := fun h => hne (congr_arg ψ h)
    refine (isPolytopeEdge_iff_activeSet_inter (by omega) hgp (ψ j₁).2 (ψ j₂).2).mpr
      ⟨Subtype.coe_ne_coe.mpr hne, ?_⟩
    have h1 := (Classical.choose_spec (hv_of j₁)).2
    have h2 := (Classical.choose_spec (hv_of j₂)).2
    change (activeSet X (Classical.choose (hv_of j₁)) ∩
      activeSet X (Classical.choose (hv_of j₂))).card = n - 1
    rw [h1, h2]
    have hinter : (Finset.univ \ {j₁}) ∩ (Finset.univ \ {j₂}) =
        (Finset.univ : Finset (Fin (n + 1))) \ {j₁, j₂} := by
      ext i; simp
    rw [hinter, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hjne]; omega
  refine ⟨hfin, hcard, htop, fun ε hε0 hε1 => ?_⟩
  have hexp := completeGraph_expander (V := polytopeVertices (hPoly X)) hε0 hε1
  rw [hcard] at hexp; simpa [htop] using hexp

/-! ## Section 3: Gaussian invariance, a.s. general position, Wendel law, and Theorem 2 -/

private noncomputable def gaussVec (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

private lemma isProb_gaussVec (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

private lemma isProb_gMeas (n N : ℕ) :
    IsProbabilityMeasure (gMeas n N) := by
  unfold gMeas gaussianHalfspaceMeasure; infer_instance

private lemma real_univ_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : μ.real Set.univ = 1 := by
  simp [Measure.real]

private lemma gaussianHalfspace_eq_pi (n N : ℕ) :
    gMeas n N = Measure.pi (fun _ : Fin N => gaussVec n) := rfl

private noncomputable def stdGaussianVecDensity (n : ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ k : Fin n, gaussianPDF 0 1 (x k)

private lemma stdGaussianVec_eq_withDensity (n : ℕ) :
    gaussVec n = (volume : Measure (Fin n → ℝ)).withDensity (stdGaussianVecDensity n) := by
  have h1 : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  symm
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hset : (Set.univ.pi s).indicator (stdGaussianVecDensity n) =
      fun x : Fin n → ℝ => ∏ k : Fin n, (s k).indicator (gaussianPDF 0 1) (x k) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, stdGaussianVecDensity]
      exact Finset.prod_congr rfl fun k _ =>
        (Set.indicator_of_mem (hx k (Set.mem_univ k)) _).symm
    · rw [Set.indicator_of_notMem hx]
      have hex : ∃ k : Fin n, x k ∉ s k := by
        by_contra hall
        exact hx fun k _ => Classical.not_not.mp fun h => hall ⟨k, h⟩
      rcases hex with ⟨k₀, hk₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ _)).symm
  have hprod_lint : ∀ (m : ℕ) (f : Fin m → ℝ → ℝ≥0∞), (∀ k, Measurable (f k)) →
      ∫⁻ x : Fin m → ℝ, ∏ k : Fin m, f k (x k) ∂(Measure.pi fun _ => (volume : Measure ℝ)) =
        ∏ k : Fin m, ∫⁻ t : ℝ, f k t ∂volume := by
    intro m
    induction m with
    | zero => intro f _; simp
    | succ m ih =>
      intro f hf
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0).symm
      have hfm : Measurable (fun x : Fin (m + 1) → ℝ => ∏ k : Fin (m + 1), f k (x k)) :=
        Finset.measurable_prod _ fun k _ => (hf k).comp (measurable_pi_apply k)
      rw [← hmp.map_eq, lintegral_map hfm hmp.measurable]
      have hfn : ∀ p : ℝ × (Fin m → ℝ),
          (∏ k : Fin (m + 1), f k ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p k)) =
          f 0 p.1 * ∏ k : Fin m, f k.succ (p.2 k) := fun p => by
        rw [Fin.prod_univ_succ]; simp
      simp_rw [hfn]
      have hgm : Measurable (fun y : Fin m → ℝ => ∏ k : Fin m, f k.succ (y k)) :=
        Finset.measurable_prod _ fun k _ => (hf k.succ).comp (measurable_pi_apply k)
      change ∫⁻ p : ℝ × (Fin m → ℝ), f 0 p.1 * (fun y => ∏ k : Fin m, f k.succ (y k)) p.2 ∂_ = _
      rw [lintegral_prod_mul (hf 0).aemeasurable hgm.aemeasurable,
        ih (fun k => f k.succ) (fun k => hf k.succ), Fin.prod_univ_succ]
  have hvol : (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) :=
    rfl
  rw [hset, hvol, hprod_lint n _ (fun k => (measurable_gaussianPDF 0 1).indicator (hs k))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [lintegral_indicator (hs k), ← withDensity_apply _ (hs k), ← h1]

private lemma stdGaussianVecDensity_eq (n : ℕ) (x : Fin n → ℝ) : stdGaussianVecDensity n x =
      ENNReal.ofReal ((sqrt (2 * Real.pi))⁻¹ ^ n * exp (-normSq x / 2)) := by
  simp only [stdGaussianVecDensity, gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => by positivity)]
  congr 1
  rw [Finset.prod_mul_distrib, prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2; simp only [normSq, neg_div, Finset.sum_div, Finset.sum_neg_distrib]

private def IsOrthMatrix {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : Prop := U.transpose * U = 1

private lemma isOrthMatrix_mul_transpose {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) : U * U.transpose = 1 :=
  mul_eq_one_comm.mpr hU

private lemma isOrthMatrix_transpose {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) : IsOrthMatrix U.transpose := by
  unfold IsOrthMatrix; rw [Matrix.transpose_transpose]; exact isOrthMatrix_mul_transpose hU

private lemma isOrthMatrix_abs_det {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) : |U.det| = 1 := by
  have h : U.det * U.det = 1 := by
    have := congr_arg Matrix.det hU
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  rcases mul_self_eq_one_iff.mp h with h1 | h1 <;> simp [h1]

private lemma isOrthMatrix_dot {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) (x y : Fin n → ℝ) :
    dot (U.mulVec x) (U.mulVec y) = dot x y := by
  change dotProduct (U.mulVec x) (U.mulVec y) = dotProduct x y
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU, Matrix.vecMul_one]

private lemma isOrthMatrix_euclidNormSq {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) (x : Fin n → ℝ) :
    normSq (U.mulVec x) = normSq x := by
  rw [euclidNormSq_eq_dot, euclidNormSq_eq_dot, isOrthMatrix_dot hU]

private def orthLinearEquiv {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun := U.mulVec
  map_add' := Matrix.mulVec_add U
  map_smul' c x := by simp [Matrix.mulVec_smul]
  invFun := U.transpose.mulVec
  left_inv x := by rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  right_inv x := by rw [Matrix.mulVec_mulVec, isOrthMatrix_mul_transpose hU, Matrix.one_mulVec]

private lemma measurePreserving_orth_stdGaussianVec {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) :
    MeasurePreserving U.mulVec (gaussVec n) (gaussVec n) := by
  let L := orthLinearEquiv hU
  have hmeas : Measurable U.mulVec := L.toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas, ?_⟩
  have hdet_symm : |(LinearMap.det L.symm.toLinearMap : ℝ)| = 1 := by
    have heq : L.symm.toLinearMap = Matrix.toLin' U.transpose := rfl
    rw [heq, LinearMap.det_toLin', isOrthMatrix_abs_det (isOrthMatrix_transpose hU)]
  have hvol_map : Measure.map U.mulVec (volume : Measure (Fin n → ℝ)) = volume := by
    ext s hs; rw [Measure.map_apply hmeas hs]
    change volume (L ⁻¹' s) = volume s
    rw [Measure.addHaar_preimage_linearEquiv volume L s, hdet_symm, ENNReal.ofReal_one, one_mul]
  ext s hs
  rw [Measure.map_apply hmeas hs, stdGaussianVec_eq_withDensity,
    withDensity_apply _ hs, withDensity_apply _ (hmeas hs)]
  have hdens : ∀ x : Fin n → ℝ, stdGaussianVecDensity n (U.mulVec x) =
      stdGaussianVecDensity n x := fun x => by
    rw [stdGaussianVecDensity_eq, stdGaussianVecDensity_eq, isOrthMatrix_euclidNormSq hU]
  rw [← lintegral_indicator (hmeas hs), ← lintegral_indicator hs]
  have hcomp : (U.mulVec ⁻¹' s).indicator (stdGaussianVecDensity n) =
      fun x => s.indicator (stdGaussianVecDensity n) (U.mulVec x) := by
    ext x
    by_cases hx : U.mulVec x ∈ s <;> simp [hx, hdens x]
  have hdm : Measurable (s.indicator (stdGaussianVecDensity n)) :=
    (Finset.measurable_prod _ fun k _ =>
      (measurable_gaussianPDF 0 1).comp (measurable_pi_apply k)).indicator hs
  rw [hcomp, ← lintegral_map hdm hmeas, hvol_map]

private lemma measurePreserving_pi_coord {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SigmaFinite μ] [SigmaFinite ν] {f : ι → α → β}
    (hf : ∀ i : ι, MeasurePreserving (f i) μ ν) :
    MeasurePreserving (fun (X : ι → α) i => f i (X i))
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => ν) := by
  have hm : Measurable (fun (X : ι → α) i => f i (X i)) :=
    measurable_pi_lambda _ fun i => (hf i).measurable.comp (measurable_pi_apply i)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (X : ι → α) i => f i (X i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => f i ⁻¹' s i := by ext X; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => (hf i).measure_preimage (hs i).nullMeasurableSet

private lemma measurePreserving_rowOrth {n N : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) :
    MeasurePreserving (fun X : Fin N → Fin n → ℝ => fun i => U.mulVec (X i))
      (gMeas n N) (gMeas n N) := by
  let _ := isProb_gaussVec n
  exact measurePreserving_pi_coord fun _ => measurePreserving_orth_stdGaussianVec hU

private lemma measurePreserving_signFlip {n N : ℕ} (ε : Fin N → Bool) :
    MeasurePreserving (fun X : Fin N → Fin n → ℝ => fun i => boolSign (ε i) • X i)
      (gMeas n N) (gMeas n N) := by
  let _ := isProb_gaussVec n
  refine measurePreserving_pi_coord fun i => ?_
  let U : Matrix (Fin n) (Fin n) ℝ := boolSign (ε i) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hU : IsOrthMatrix U := by
    unfold IsOrthMatrix; ext r s
    simp only [U, Matrix.transpose_smul, Matrix.transpose_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, one_mul, smul_smul, boolSign_sq, one_smul]
  have heq : (fun x : Fin n → ℝ => boolSign (ε i) • x) = U.mulVec := by
    ext x k; simp [U, Matrix.smul_mulVec]
  change MeasurePreserving (fun x : Fin n → ℝ => boolSign (ε i) • x) _ _
  rw [heq]; exact measurePreserving_orth_stdGaussianVec hU

private lemma measurePreserving_leftOrth {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthMatrix Q) :
    MeasurePreserving (fun X : Fin n → Fin n → ℝ => fun i k => ∑ j : Fin n, Q i j * X j k)
      (gMeas n n) (gMeas n n) := by
  let _ := isProb_gaussVec n
  let μflat : Measure (Fin n × Fin n → ℝ) := Measure.pi fun _ : Fin n × Fin n => gaussianReal 0 1
  let eC : (Fin n × Fin n → ℝ) ≃ᵐ (Fin n → Fin n → ℝ) := MeasurableEquiv.curry (Fin n) (Fin n) ℝ
  have hmpC : MeasurePreserving eC μflat (gMeas n n) := by
    refine ⟨eC.measurable, ?_⟩
    have hinv : Measure.map eC.symm (gMeas n n) = μflat := by
      refine (Measure.pi_eq fun t ht => ?_).symm
      rw [Measure.map_apply eC.symm.measurable (MeasurableSet.univ_pi ht)]
      have hpre : eC.symm ⁻¹' Set.univ.pi t =
          Set.univ.pi fun i => Set.univ.pi fun k => t (i, k) := by
        ext X; simp [eC, MeasurableEquiv.curry, Set.mem_pi]
      rw [hpre, gaussianHalfspace_eq_pi, Measure.pi_pi]
      simp_rw [gaussVec, Measure.pi_pi]
      exact (Fintype.prod_prod_type fun p => gaussianReal 0 1 (t p)).symm
    rw [← hinv, Measure.map_map eC.measurable eC.symm.measurable]
    have hid : (eC ∘ eC.symm : (Fin n → Fin n → ℝ) → _) = id := funext eC.apply_symm_apply
    rw [hid, Measure.map_id]
  let swapF : (Fin n × Fin n → ℝ) → (Fin n × Fin n → ℝ) := fun f p => f p.swap
  have hmpSwap : MeasurePreserving swapF μflat μflat := by
    have hm : Measurable swapF := measurable_pi_lambda _ fun p => measurable_pi_apply p.swap
    refine ⟨hm, (Measure.pi_eq fun t ht => ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi ht)]
    have hpre : swapF ⁻¹' Set.univ.pi t = Set.univ.pi fun p => t p.swap := by
      ext f; simp only [mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, swapF]
      exact ⟨fun h p => h p.swap, fun h p => h p.swap⟩
    rw [hpre, Measure.pi_pi]
    exact Fintype.prod_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  let tr : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) := fun X i k => X k i
  have htr_eq : tr = eC ∘ swapF ∘ eC.symm := rfl
  have htr : MeasurePreserving tr (gMeas n n) (gMeas n n) :=
    htr_eq ▸ hmpC.comp (hmpSwap.comp (hmpC.symm eC))
  exact (htr.comp (measurePreserving_rowOrth hQ)).comp htr

private lemma exists_orthMatrix_row_eq {n : ℕ} (k₀ : Fin n) {u : Fin n → ℝ}
    (hu : normSq u = 1) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, IsOrthMatrix U ∧ (∀ k : Fin n, U k₀ k = u k) ∧
      U.mulVec u = Pi.single k₀ 1 := by
  let e : Fin n → ℝ := Pi.single k₀ 1
  have he : dot e e = 1 := by simp [dot, e, Pi.single_apply]
  have hu' : dot u u = 1 := euclidNormSq_eq_dot u ▸ hu
  by_cases heq : u = e
  · subst heq
    refine ⟨1, by simp [IsOrthMatrix], fun k => by
        by_cases hk : k = k₀
        · subst hk; simp [e]
        · simp [e, hk, Ne.symm hk],
      Matrix.one_mulVec e⟩
  · let w : Fin n → ℝ := u - e
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr heq
    have hww_pos : 0 < dot w w :=
      lt_of_le_of_ne (dot_self_nonneg w) (fun h => hw_ne (dot_self_eq_zero.mp h.symm))
    have hww_eq : dot w w = 2 * (1 - dot u e) := by
      have : dot w w = dot u u + dot e e - 2 * dot u e := by
        simp only [w, dot, Pi.sub_apply]
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by ring
      rw [this, hu', he]; ring
    let H : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - 2 / dot w w * (w i * w j)
    have hsymm : H.transpose = H := by ext i j; simp [H, eq_comm, mul_comm (w j) (w i)]
    have hmul : ∀ x : Fin n → ℝ, H.mulVec x = x - (2 * dot w x / dot w w) • w := by
      intro x; ext i
      simp only [Matrix.mulVec, dotProduct, H, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, sub_mul, sum_sub_distrib]
      have h1 : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * x j = x i := by simp
      have h2 : ∑ j : Fin n, 2 / dot w w * (w i * w j) * x j = 2 * dot w x / dot w w * w i := by
        simp only [dot, div_eq_mul_inv, sum_mul, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [h1, h2]
    have hHH : ∀ x : Fin n → ℝ, H.mulVec (H.mulVec x) = x := by
      intro x
      rw [hmul, hmul]
      have hd : dot w (x - (2 * dot w x / dot w w) • w) =
          dot w x - 2 * dot w x / dot w w * dot w w := by
        rw [dot_comm w, dot_sub_left, dot_smul_left, dot_comm x w]
      rw [hd]
      have hc : 2 * (dot w x - 2 * dot w x / dot w w * dot w w) / dot w w =
          -(2 * dot w x / dot w w) := by
        have hne := hww_pos.ne'; field_simp [hne]; ring
      rw [hc]; ext i; simp
    have hHorth : IsOrthMatrix H := by
      unfold IsOrthMatrix; rw [hsymm]
      refine Matrix.ext_of_mulVec_single fun j => ?_
      rw [← Matrix.mulVec_mulVec, hHH, Matrix.one_mulVec]
    have hHu : H.mulVec u = e := by
      rw [hmul]
      have hwu : dot w u = (dot w w) / 2 := by
        change dot (u - e) u = _; rw [dot_sub_left, hu', dot_comm e u]; linarith
      have hc : 2 * dot w u / dot w w = 1 := by rw [hwu]; have hne := hww_pos.ne'; field_simp [hne]
      rw [hc, one_smul]; simp [w]
    have hHe : H.mulVec e = u := by
      have := hHH u; rwa [hHu] at this
    refine ⟨H, hHorth, fun k => ?_, hHu⟩
    have := congr_fun hHe k
    have hcol : (H.mulVec e) k = H k k₀ := by simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
    have hhk : H k k₀ = H k₀ k := by
      have := congr_fun (congr_fun hsymm k₀) k; simpa using this
    linarith

private lemma map_dot_stdGaussianVec {n : ℕ} (hn : 1 ≤ n) {u : Fin n → ℝ}
    (hu : normSq u = 1) :
    Measure.map (fun x : Fin n → ℝ => dot u x) (gaussVec n) = gaussianReal 0 1 := by
  let k₀ : Fin n := ⟨0, hn⟩
  obtain ⟨U, hU, hrow, _⟩ := exists_orthMatrix_row_eq k₀ hu
  have hmp_proj : MeasurePreserving (fun y : Fin n → ℝ => y k₀)
      (gaussVec n) (gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) k₀
  have hmp := hmp_proj.comp (measurePreserving_orth_stdGaussianVec hU)
  have hfn : ((fun y : Fin n → ℝ => y k₀) ∘ U.mulVec) = fun x : Fin n → ℝ => dot u x := by
    ext x; simp [Function.comp, Matrix.mulVec, dotProduct, dot, hrow]
  rw [← hfn]; exact hmp.map_eq

private lemma prob_dot_le_eq_stdNormalCDF {n : ℕ} (hn : 1 ≤ n) {u : Fin n → ℝ}
    (hu : normSq u = 1) (h : ℝ) :
    gaussVec n {x : Fin n → ℝ | dot u x ≤ h} = ENNReal.ofReal (stdNormalCDF h) := by
  have hm : Measurable (fun x : Fin n → ℝ => dot u x) :=
    Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
  have heq : {x : Fin n → ℝ | dot u x ≤ h} = (fun x => dot u x) ⁻¹' Iic h := rfl
  rw [heq, ← Measure.map_apply hm measurableSet_Iic, map_dot_stdGaussianVec hn hu,
    stdNormalCDF, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma stdGaussianVec_hyperplane_null {n : ℕ} {c : Fin n → ℝ} (hc : c ≠ 0) (a : ℝ) :
    gaussVec n {x : Fin n → ℝ | dot c x = a} = 0 := by
  have hn : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this; exact hc (funext fun k => Fin.elim0 k)
  have hnsq : 0 < normSq c := lt_of_le_of_ne (euclidNormSq_nonneg c)
      (fun h => hc (dot_self_eq_zero.mp (euclidNormSq_eq_dot c ▸ h.symm)))
  have hnorm : 0 < eNorm c := sqrt_pos.mpr hnsq
  let u : Fin n → ℝ := (1 / eNorm c) • c
  have hu : normSq u = 1 := by
    simp only [normSq, u, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    change (1 / eNorm c) ^ 2 * normSq c = 1
    rw [one_div, inv_pow, euclidNorm_sq, inv_mul_cancel₀ hnsq.ne']
  have hset : {x : Fin n → ℝ | dot c x = a} =
      (fun x : Fin n → ℝ => dot u x) ⁻¹' {a / eNorm c} := by
    ext x
    change dot c x = a ↔ dot u x = a / eNorm c; simp only [u, dot_smul_left, one_div]
    rw [div_eq_inv_mul]
    exact ⟨fun h => by rw [h], fun h => mul_left_cancel₀ (inv_ne_zero hnorm.ne') h⟩
  have hm : Measurable (fun x : Fin n → ℝ => dot u x) :=
    Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
  rw [hset, ← Measure.map_apply hm (measurableSet_singleton _), map_dot_stdGaussianVec hn hu,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton _),
    setLIntegral_measure_zero _ _ Real.volume_singleton]

private lemma stdGaussianVec_proper_submodule_null {n : ℕ}
    {W : Submodule ℝ (Fin n → ℝ)} (hW : W ≠ ⊤) :
    gaussVec n (W : Set (Fin n → ℝ)) = 0 := by
  let iso : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let WE : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W.map iso.toLinearMap
  have hne : WE ≠ ⊤ := fun h => hW <| by
    rw [Submodule.eq_top_iff']
    intro x
    have : iso x ∈ WE := h ▸ Submodule.mem_top
    rcases this with ⟨y, hy, hyx⟩
    exact iso.injective hyx ▸ hy
  have horth : WEᗮ ≠ ⊥ := fun hb => by
    have := Submodule.orthogonal_orthogonal WE
    rw [hb, Submodule.bot_orthogonal_eq_top] at this; exact hne this.symm
  rcases Submodule.exists_mem_ne_zero_of_ne_bot horth with ⟨v, hv, hv0⟩
  let c : Fin n → ℝ := iso.symm v
  have hc : c ≠ 0 := fun h => hv0 (by simpa [c] using congr_arg iso h)
  refine measure_mono_null (fun x hx => ?_) (stdGaussianVec_hyperplane_null hc 0)
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (iso x) v = 0 :=
    (Submodule.mem_orthogonal WE v).mp hv _ ⟨x, hx, rfl⟩
  rw [PiLp.inner_apply] at hinner
  change dot c x = 0; simpa [dot, c, iso] using hinner

private lemma gaussianHalfspace_fiber_null {n N : ℕ} {A : Set (Fin N → Fin n → ℝ)}
    (hA : MeasurableSet A) (i₀ : Fin N)
    (hfiber : ∀ X : Fin N → Fin n → ℝ,
      gaussVec n {y : Fin n → ℝ | Function.update X i₀ y ∈ A} = 0) :
    gMeas n N A = 0 := by
  let _ := isProb_gaussVec n
  let rest := {j : Fin N // j ≠ i₀}
  let e : ((Fin n → ℝ) × (rest → Fin n → ℝ)) ≃ᵐ (Fin N → Fin n → ℝ) :=
    { toFun := fun p j => if hj : j = i₀ then p.1 else p.2 ⟨j, hj⟩
      invFun := fun X => (X i₀, fun j => X j.1)
      left_inv := fun ⟨y, r⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
      right_inv := fun X => funext fun j => by by_cases hj : j = i₀ <;> simp [hj]
      measurable_toFun := measurable_pi_lambda _ fun j => by
        change Measurable fun p : (Fin n → ℝ) × (rest → Fin n → ℝ) =>
          if h : j = i₀ then p.1 else p.2 ⟨j, h⟩
        by_cases hj : j = i₀
        · simp_rw [dif_pos hj]; exact measurable_fst
        · simp_rw [dif_neg hj]; exact (measurable_pi_apply (⟨j, hj⟩ : rest)).comp measurable_snd
      measurable_invFun := Measurable.prod (measurable_pi_apply i₀)
        (measurable_pi_lambda _ fun j => measurable_pi_apply j.1) }
  have hmp : MeasurePreserving e
      ((gaussVec n).prod (Measure.pi fun _ : rest => gaussVec n))
      (gMeas n N) := by
    refine ⟨e.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s = s i₀ ×ˢ (Set.univ.pi fun j : rest => s j.1) := by
      ext ⟨y, r⟩
      simp only [mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, e,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      refine ⟨fun h => ⟨by simpa using h i₀, fun ⟨j, hj⟩ => by simpa [hj] using h j⟩,
        fun ⟨h0, hr⟩ j => by
          by_cases hj : j = i₀
          · subst hj; simpa using h0
          · simpa [hj] using hr ⟨j, hj⟩⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    change gaussVec n (s i₀) * ∏ j : rest, gaussVec n (s j.1) =
      ∏ j : Fin N, gaussVec n (s j)
    rw [← mul_prod_erase Finset.univ (fun j : Fin N => gaussVec n (s j))
      (Finset.mem_univ i₀)]; congr 1
    rw [← prod_coe_sort (Finset.univ.erase i₀)]
    exact Fintype.prod_equiv
      { toFun := fun j => ⟨j.1, mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
        invFun := fun j => ⟨j.1, (mem_erase.mp j.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ (fun _ => rfl)
  rw [← hmp.measure_preimage hA.nullMeasurableSet, Measure.prod_apply_symm (e.measurable hA)]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right (e.measurable hA))).mpr
    (Eventually.of_forall fun r => ?_)
  let Xr : Fin N → Fin n → ℝ := e (0, r)
  have hset : (fun y : Fin n → ℝ => (y, r)) ⁻¹' (e ⁻¹' A) = {y | Function.update Xr i₀ y ∈ A} := by
    ext y
    have : e (y, r) = Function.update Xr i₀ y := by
      ext j; by_cases hj : j = i₀ <;> simp [e, Xr, Function.update, hj]
    change e (y, r) ∈ A ↔ Function.update Xr i₀ y ∈ A; rw [this]
  change gaussVec n ((fun y : Fin n → ℝ => (y, r)) ⁻¹' (e ⁻¹' A)) = 0
  rw [hset]; exact hfiber Xr

private lemma ae_linearIndependent_subset (n N : ℕ) :
    ∀ (I : Finset (Fin N)), I.card ≤ n → gMeas n N
        {X : Fin N → Fin n → ℝ | ¬ LinearIndependent ℝ (fun i : I => X i.1)} = 0 := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _
    convert measure_empty (μ := gMeas n N)
    ext X
    let E0 : Finset (Fin N) := ∅
    change ¬ LinearIndependent ℝ (fun i : E0 => X i.1) ↔ False
    have _ : IsEmpty E0 := ⟨fun i => Finset.notMem_empty i.1 i.2⟩
    exact iff_false_intro (not_not_intro
      (linearIndependent_empty_type (ι := E0) (R := ℝ) (v := fun i : E0 => X i.1)))
  | @insert i₀ J hi₀ ih =>
    intro hcard
    have hJc : J.card < n := by rw [card_insert_of_notMem hi₀] at hcard; omega
    let badJ : Set (Fin N → Fin n → ℝ) := {X | ¬ LinearIndependent ℝ (fun i : J => X i.1)}
    let badSpan : Set (Fin N → Fin n → ℝ) := {X | LinearIndependent ℝ (fun i : J => X i.1) ∧
        X i₀ ∈ Submodule.span ℝ (range fun i : J => X i.1)}
    have hsub : {X : Fin N → Fin n → ℝ |
        ¬ LinearIndependent ℝ (fun i : (insert i₀ J : Finset (Fin N)) => X i.1)} ⊆
        badJ ∪ badSpan := by
      intro X hX
      by_cases hJ : LinearIndependent ℝ (fun i : J => X i.1)
      · right; refine ⟨hJ, ?_⟩
        by_contra hns
        apply hX
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have hcs : ∑ i : (insert i₀ J : Finset (Fin N)), a i • X i.1 =
            a ⟨i₀, Finset.mem_insert_self i₀ J⟩ • X i₀ +
            ∑ j : J, a ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • X j.1 := by
          let f : Fin N → Fin n → ℝ := fun k =>
            if hk : k ∈ insert i₀ J then a ⟨k, hk⟩ • X k else 0
          have h1 : ∑ i : (insert i₀ J : Finset (Fin N)), a i • X i.1 = ∑ k ∈ insert i₀ J, f k := by
            rw [← sum_coe_sort (insert i₀ J) f]
            exact sum_congr rfl fun i _ => by simp only [f, i.2, ↓reduceDIte]
          rw [h1, Finset.sum_insert hi₀]; congr 1
          · simp [f]
          · rw [← sum_coe_sort J f]
            exact sum_congr rfl fun j _ => by
              simp only [f, Finset.mem_insert_of_mem j.2, ↓reduceDIte]
        rw [hcs] at ha
        have ha0 : a ⟨i₀, Finset.mem_insert_self i₀ J⟩ = 0 := by
          by_contra hc
          apply hns
          have hx0 : X i₀ = ∑ j : J,
              (-(a ⟨j.1, Finset.mem_insert_of_mem j.2⟩ / a ⟨i₀, Finset.mem_insert_self i₀ J⟩)) •
                X j.1 := by
            ext k
            have hk := congr_fun ha k
            simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
              Pi.zero_apply] at hk ⊢
            have hsum : ∑ j : J, -(a ⟨j.1, Finset.mem_insert_of_mem j.2⟩ /
                a ⟨i₀, Finset.mem_insert_self i₀ J⟩) * X j.1 k =
                -(1 / a ⟨i₀, Finset.mem_insert_self i₀ J⟩) *
                  ∑ j : J, a ⟨j.1, Finset.mem_insert_of_mem j.2⟩ * X j.1 k := by
              rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
            rw [hsum]; field_simp [hc]; linarith
          rw [hx0]
          exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        rw [ha0, zero_smul, zero_add] at ha
        have hJz := Fintype.linearIndependent_iff.mp hJ
          (fun j => a ⟨j.1, Finset.mem_insert_of_mem j.2⟩) ha
        intro ⟨k, hk⟩
        rcases mem_insert.mp hk with hki | hkJ
        · subst hki; exact ha0
        · exact hJz ⟨k, hkJ⟩
      · exact Or.inl hJ
    let spanSet : Set (Fin N → Fin n → ℝ) :=
      {X | X i₀ ∈ Submodule.span ℝ (range fun i : J => X i.1)}
    have hclosed_dep : ∀ (K : Finset (Fin N)),
        IsClosed {X : Fin N → Fin n → ℝ | ¬ LinearIndependent ℝ (fun i : K => X i.1)} := by
      intro K
      by_cases hle : K.card ≤ n
      · rw [← isOpen_compl_iff, Metric.isOpen_iff]
        intro X hX
        have hli : LinearIndependent ℝ (fun i : K => X i.1) := Classical.not_not.mp hX
        by_cases hKne : Nonempty K
        · let S : Set (K → ℝ) := Metric.sphere 0 1
          have hSc : IsCompact S := isCompact_sphere 0 1
          have hSn : S.Nonempty := by
            obtain ⟨i₁⟩ := hKne
            let e1 : K → ℝ := Pi.single i₁ 1
            have hne1 : e1 ≠ 0 := fun h => by
              have := congr_fun h i₁; simp [e1] at this
            exact ⟨(1 / ‖e1‖) • e1,
              by simp [S, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hne1).ne']⟩
          let f : (K → ℝ) → ℝ := fun a => ‖∑ i : K, a i • X i.1‖
          have hfc : Continuous f := continuous_norm.comp
            (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)
          obtain ⟨a₀, ha₀S, hmin⟩ := hSc.exists_isMinOn hSn hfc.continuousOn
          have hpos : 0 < f a₀ := norm_pos_iff.mpr fun h0 => by
            have ha0 : a₀ = 0 := funext (Fintype.linearIndependent_iff.mp hli a₀ h0)
            rw [ha0] at ha₀S; simp [S] at ha₀S
          let M : ℝ := (K.card : ℝ) + 1
          refine ⟨f a₀ / (2 * M), div_pos hpos (by positivity), fun Y hY => ?_⟩
          change ¬ ¬ LinearIndependent ℝ (fun i : K => Y i.1)
          rw [Classical.not_not, Fintype.linearIndependent_iff]
          intro a ha
          by_contra hane
          have han : 0 < ‖a‖ := norm_pos_iff.mpr fun h0 => hane fun i => congr_fun h0 i
          let b : K → ℝ := (1 / ‖a‖) • a
          have hbS : b ∈ S := by simp [S, b, norm_smul, inv_mul_cancel₀ han.ne']
          have hbY : ∑ i : K, b i • Y i.1 = 0 := by
            simp only [b, Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, ha, smul_zero]
          have hdiff : ‖∑ i : K, b i • (X i.1 - Y i.1)‖ ≤ (K.card : ℝ) * (f a₀ / (2 * M)) := by
            refine (norm_sum_le _ _).trans ?_
            have hterm : ∀ i : K, ‖b i • (X i.1 - Y i.1)‖ ≤ f a₀ / (2 * M) := by
              intro i
              rw [norm_smul]
              have hbi : ‖b i‖ ≤ 1 := by
                have hb1 : ‖b‖ = 1 := by simpa [S] using hbS
                exact (norm_le_pi_norm b i).trans hb1.le
              have hyi : ‖X i.1 - Y i.1‖ ≤ f a₀ / (2 * M) := by
                have hY' : dist X Y < f a₀ / (2 * M) := by
                  rw [dist_comm]; exact Metric.mem_ball.mp hY
                exact (dist_le_pi_dist X Y i.1).trans hY'.le
              calc ‖b i‖ * ‖X i.1 - Y i.1‖ ≤ 1 * (f a₀ / (2 * M)) :=
                    mul_le_mul hbi hyi (norm_nonneg _) zero_le_one
                _ = f a₀ / (2 * M) := one_mul _
            calc ∑ i : K, ‖b i • (X i.1 - Y i.1)‖
                ≤ ∑ _i : K, (f a₀ / (2 * M)) := sum_le_sum fun i _ => hterm i
              _ = (K.card : ℝ) * (f a₀ / (2 * M)) := by simp
          have hfb : f a₀ ≤ ‖∑ i : K, b i • (X i.1 - Y i.1)‖ := by
            have : ∑ i : K, b i • (X i.1 - Y i.1) = ∑ i : K, b i • X i.1 := by
              simp only [smul_sub, sum_sub_distrib, hbY, sub_zero]
            rw [this]; exact hmin hbS
          have hltM : (K.card : ℝ) * (f a₀ / (2 * M)) < f a₀ := by
            have hMpos : 0 < 2 * M := by positivity
            rw [mul_div_assoc', div_lt_iff₀ hMpos]
            have : (K.card : ℝ) < 2 * M := by simp only [M]; linarith
            nlinarith
          linarith
        · refine ⟨1, zero_lt_one, fun Y _ => ?_⟩
          have : IsEmpty K := not_nonempty_iff.mp hKne
          exact fun h => h linearIndependent_empty_type
      · convert isClosed_univ
        ext X; simp only [Set.mem_univ, iff_true]
        intro hli
        have := hli.fintype_card_le_finrank
        rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] at this; omega
    have hmeas_span : MeasurableSet badSpan := by
      have heq : badSpan =
          {X | ¬ LinearIndependent ℝ (fun i : (insert i₀ J : Finset (Fin N)) => X i.1)} \ badJ := by
        ext X
        refine ⟨fun ⟨hJ, hsp⟩ => ⟨fun hli => ?_, fun hn => hn hJ⟩,
          fun ⟨hdep, hnJ⟩ => ⟨Classical.not_not.mp hnJ, ?_⟩⟩
        · rcases Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hsp with ⟨a, ha⟩
          let IJ : Finset (Fin N) := insert i₀ J
          let b : IJ → ℝ := fun q =>
            if hq : q.1 = i₀ then -1
            else a ⟨q.1, (mem_insert.mp q.2).resolve_left hq⟩
          have hb0 : ∑ q : IJ, b q • X q.1 = 0 := by
            let f : Fin N → Fin n → ℝ := fun r =>
              if hr : r ∈ insert i₀ J then b ⟨r, hr⟩ • X r else 0
            have h1 : ∑ q : (insert i₀ J : Finset (Fin N)), b q • X q.1 =
                ∑ r ∈ insert i₀ J, f r := by
              rw [← sum_coe_sort IJ f]
              exact sum_congr rfl fun q _ => by dsimp only [f]; rw [dif_pos q.2]
            rw [h1, Finset.sum_insert hi₀]
            have hf0 : f i₀ = -X i₀ := by simp [f, b]
            have hfJ : ∑ r ∈ J, f r = ∑ j : J, a j • X j.1 := by
              rw [← sum_coe_sort J f]
              exact sum_congr rfl fun j _ => by
                have hne : j.1 ≠ i₀ := fun h => hi₀ (h ▸ j.2)
                simp only [f, Finset.mem_insert_of_mem j.2, ↓reduceDIte, b, hne]
            rw [hf0, hfJ, ha]; simp
          have := Fintype.linearIndependent_iff.mp hli b hb0 ⟨i₀, Finset.mem_insert_self i₀ J⟩
          simp [b] at this
        · exact (hsub hdep).resolve_left hnJ |>.2
      rw [heq]; exact (hclosed_dep _).measurableSet.diff (hclosed_dep _).measurableSet
    have hnull_span : gMeas n N badSpan = 0 := by
      refine gaussianHalfspace_fiber_null hmeas_span i₀ fun X => ?_
      refine measure_mono_null (fun y hy => ?_) (stdGaussianVec_proper_submodule_null
          (W := Submodule.span ℝ (range fun i : J => X i.1)) ?_)
      · have hupd : (fun i : J => Function.update X i₀ y i.1) = fun i : J => X i.1 := by
          ext i k; rw [Function.update_of_ne (fun h : (i : Fin N) = i₀ => hi₀ (h ▸ i.2))]
        have hy0 : Function.update X i₀ y i₀ = y := Function.update_self i₀ y X
        have hsp : Function.update X i₀ y i₀ ∈
            Submodule.span ℝ (range fun i : J => Function.update X i₀ y i.1) := hy.2
        rwa [hupd, hy0] at hsp
      · intro htop
        have hfr : Module.finrank ℝ (Submodule.span ℝ (range fun i : J => X i.1)) ≤ J.card := by
          have := Classical.decEq (Fin n → ℝ)
          have hr : range (fun i : J => X i.1) = ↑(J.image X) := by ext z; simp
          rw [hr]
          exact (finrank_span_le_card (R := ℝ) (J.image X : Set (Fin n → ℝ))).trans
            ((card_le_card fun z hz => Finset.mem_coe.mp (mem_toFinset.mp hz)).trans
              Finset.card_image_le)
        rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hfr; omega
    refine measure_mono_null hsub (measure_union_null (ih hJc.le) hnull_span)

private lemma ae_hyperplaneGP (n N : ℕ) : ∀ᵐ X ∂gMeas n N, HyperplaneGP X := by
  rw [ae_iff]
  let F := (Finset.univ : Finset (Fin N)).powerset.filter (fun I => I.card ≤ n)
  have hsub : {X : Fin N → Fin n → ℝ | ¬ HyperplaneGP X} ⊆
      ⋃ I : F, {X | ¬ LinearIndependent ℝ (fun i : I.1 => X i.1)} := by
    intro X hX
    have hex : ∃ I : Finset (Fin N), I.card ≤ n ∧ ¬ LinearIndependent ℝ (fun i : I => X i.1) := by
      by_contra ha; exact hX fun I hI => Classical.not_not.mp fun h => ha ⟨I, hI, h⟩
    rcases hex with ⟨I, hI, hdep⟩
    exact mem_iUnion.mpr
      ⟨⟨I, mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ I), hI⟩⟩, hdep⟩
  exact measure_mono_null hsub (measure_iUnion_null fun I =>
    ae_linearIndependent_subset n N I.1 (mem_filter.mp I.2).2)

private noncomputable def vertexOfSubset {n N : ℕ} (I : Finset (Fin N)) (hI : I.card = n)
    (X : Fin N → Fin n → ℝ) : Fin n → ℝ :=
  let e : Fin n ≃ I := (equivFinOfCardEq hI).symm
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r k => X (e r).1 k
  M⁻¹.mulVec (fun _ => 1)

private lemma vertexOfSubset_spec {n N : ℕ} {I : Finset (Fin N)} (hI : I.card = n)
    {X : Fin N → Fin n → ℝ} (hli : LinearIndependent ℝ (fun i : I => X i.1)) :
    (∀ i ∈ I, dot (vertexOfSubset I hI X) (X i) = 1) ∧
      ∀ v : Fin n → ℝ, (∀ i ∈ I, dot v (X i) = 1) → v = vertexOfSubset I hI X := by
  let e : Fin n ≃ I := (equivFinOfCardEq hI).symm
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r k => X (e r).1 k
  have hliM : LinearIndependent ℝ (fun r : Fin n => X (e r).1) := hli.comp e e.injective
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    rcases Matrix.exists_vecMul_eq_zero_iff.mpr h0 with ⟨c, hc0, hcm⟩
    apply hc0; ext r
    refine Fintype.linearIndependent_iff.mp hliM c ?_ r
    ext k; simpa [Matrix.vecMul, dotProduct, M] using congr_fun hcm k
  have hmul : M.mulVec (vertexOfSubset I hI X) = fun _ => 1 := by
    change M.mulVec (M⁻¹.mulVec (fun _ => 1)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  have h1 : ∀ i ∈ I, dot (vertexOfSubset I hI X) (X i) = 1 := by
    intro i hi
    let r : Fin n := e.symm ⟨i, hi⟩
    have hr : (e r).1 = i := congr_arg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
    have := congr_fun hmul r
    rw [← hr, dot_comm]; simpa [Matrix.mulVec, dotProduct, M, dot] using this
  refine ⟨h1, fun v hv => ?_⟩
  apply (evalActiveLM_bijective hI hli).1
  ext ⟨i, hi⟩
  change dot v (X i) = dot (vertexOfSubset I hI X) (X i); rw [hv i hi, h1 i hi]

private lemma measurable_vertexOfSubset {n N : ℕ} (I : Finset (Fin N)) (hI : I.card = n) :
    Measurable (vertexOfSubset I hI : (Fin N → Fin n → ℝ) → (Fin n → ℝ)) := by
  let e : Fin n ≃ I := (equivFinOfCardEq hI).symm
  let entry (r k : Fin n) (X : Fin N → Fin n → ℝ) : ℝ := X (e r).1 k
  have hentry : ∀ r k, Measurable (entry r k) := fun r k =>
    (measurable_pi_apply k).comp (measurable_pi_apply (e r).1)
  let Mfn (X : Fin N → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r k => entry r k X
  have hdet : Measurable (fun X => (Mfn X).det) := by
    simp only [Matrix.det_apply']
    exact Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun r _ => hentry (σ r) r)
  have hadj : ∀ r k : Fin n, Measurable (fun X => (Mfn X).adjugate r k) := by
    intro r k
    simp only [Matrix.adjugate_apply, Matrix.det_apply']
    refine Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun a _ => ?_)
    by_cases hak : σ a = k
    · simp [Matrix.updateRow_apply, hak]
    · simp only [Matrix.updateRow_apply, hak, ↓reduceIte]; exact hentry (σ a) a
  refine measurable_pi_lambda _ fun r => ?_
  have heq : (fun X => vertexOfSubset I hI X r) =
      fun X => ∑ k : Fin n, ((Mfn X).det)⁻¹ * (Mfn X).adjugate r k := by
    ext X
    change (Mfn X)⁻¹.mulVec (fun _ => 1) r = _
    by_cases h0 : (Mfn X).det = 0
    · have hni : ¬ IsUnit (Mfn X).det := fun hu => hu.ne_zero h0
      simp [Matrix.nonsing_inv_apply_not_isUnit _ hni, h0]
    · rw [Matrix.inv_def]
      simp [Matrix.mulVec, dotProduct, Ring.inverse_eq_inv']
  rw [heq]
  exact Finset.measurable_sum _ fun k _ => hdet.inv.mul (hadj r k)

private lemma measurableSet_not_linearIndependent (m N : ℕ) (J : Finset (Fin N)) :
    MeasurableSet {Y : Fin N → Fin m → ℝ | ¬ LinearIndependent ℝ (fun j : J => Y j.1)} := by
  by_cases hne : Nonempty J
  · refine (isClosed_iff_frequently.mpr fun Y hfreq => ?_).measurableSet
    intro hli
    let S1 : Set (J → ℝ) := Metric.sphere 0 1
    obtain ⟨j₁⟩ := hne
    let e1 : J → ℝ := Pi.single j₁ 1
    have he1 : e1 ≠ 0 := fun h => by have := congr_fun h j₁; simp [e1] at this
    have hSn : S1.Nonempty := ⟨(1 / ‖e1‖) • e1,
      by simp [S1, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr he1).ne']⟩
    let f : (J → ℝ) → ℝ := fun a => ‖∑ j : J, a j • Y j.1‖
    have hfc : Continuous f := continuous_norm.comp
      (continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const)
    obtain ⟨a₀, ha₀S, hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hSn hfc.continuousOn
    have hpos : 0 < f a₀ := norm_pos_iff.mpr fun hz => by
      have ha0 : a₀ = 0 := funext (Fintype.linearIndependent_iff.mp hli a₀ hz)
      rw [ha0] at ha₀S; simp at ha₀S
    let M : ℝ := (J.card : ℝ) + 1
    rcases (hfreq.and_eventually
      (Metric.ball_mem_nhds Y (div_pos hpos (show 0 < 2 * M by positivity)))).exists
      with ⟨Z, hZB, hZY⟩
    apply hZB; rw [Fintype.linearIndependent_iff]; intro a ha
    by_contra hane
    have han : 0 < ‖a‖ := norm_pos_iff.mpr fun h0 => hane fun j => congr_fun h0 j
    let b : J → ℝ := (1 / ‖a‖) • a
    have hbS : b ∈ S1 := by simp [S1, b, norm_smul, inv_mul_cancel₀ han.ne']
    have hbZ : ∑ j : J, b j • Z j.1 = 0 := by
      simp only [b, Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, ha, smul_zero]
    have hfb : f a₀ ≤ ‖∑ j : J, b j • (Y j.1 - Z j.1)‖ := by
      rw [show ∑ j : J, b j • (Y j.1 - Z j.1) = ∑ j : J, b j • Y j.1 by
        simp only [smul_sub, sum_sub_distrib, hbZ, sub_zero]]
      exact hmin hbS
    have hup : ‖∑ j : J, b j • (Y j.1 - Z j.1)‖ ≤ (J.card : ℝ) * (f a₀ / (2 * M)) := by
      refine (norm_sum_le _ _).trans
        ((sum_le_sum (g := fun _ => f a₀ / (2 * M)) fun j _ => ?_).trans (by simp))
      rw [norm_smul]
      have h1 : ‖b j‖ ≤ 1 := (norm_le_pi_norm b j).trans (by simpa [S1] using hbS : ‖b‖ = 1).le
      have hZY' : dist Y Z < f a₀ / (2 * M) := by rw [dist_comm]; exact Metric.mem_ball.mp hZY
      exact (mul_le_mul h1 ((dist_le_pi_dist Y Z j.1).trans hZY'.le)
        dist_nonneg zero_le_one).trans (one_mul _).le
    have hlt : (J.card : ℝ) * (f a₀ / (2 * M)) < f a₀ := by
      rw [mul_div_assoc', div_lt_iff₀ (show 0 < 2 * M by positivity)]
      have : (J.card : ℝ) < 2 * M := by simp only [M]; linarith
      nlinarith
    linarith
  · convert MeasurableSet.empty
    ext Y; have _ : IsEmpty J := not_nonempty_iff.mp hne
    exact ⟨fun h => h (linearIndependent_empty_type (ι := J) (R := ℝ) (v := fun j : J => Y j.1)),
      False.elim⟩

private lemma ae_vertexOfSubset_coord_ne_zero {n N : ℕ} (I : Finset (Fin N)) (hI : I.card = n)
    (k : Fin n) (hn : 1 ≤ n) :
    gMeas n N
      {X | LinearIndependent ℝ (fun i : I => X i.1) ∧ vertexOfSubset I hI X k = 0} = 0 := by
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < I.card)
  let J := I.erase i₀
  have hJc : J.card = n - 1 := by rw [card_erase_of_mem hi₀, hI]
  let rest := {l : Fin n // l ≠ k}
  let eRest : Fin (n - 1) ≃ rest := (Fintype.equivFinOfCardEq (show Fintype.card rest = n - 1 by
      have := Classical.decEq (Fin n)
      have hc1 : Fintype.card {l : Fin n // l = k} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, Fintype.card_fin, hc1])).symm
  let eErase : Fin (n - 1) ≃ ↥(Finset.univ.erase k) :=
    { toFun := fun r => ⟨(eRest r).1, mem_erase.mpr ⟨(eRest r).2, Finset.mem_univ _⟩⟩
      invFun := fun l => eRest.symm ⟨l.1, (mem_erase.mp l.2).1⟩
      left_inv := fun r => by simp
      right_inv := fun l => Subtype.ext (congr_arg (Subtype.val : rest → Fin n)
        (eRest.apply_symm_apply ⟨l.1, (mem_erase.mp l.2).1⟩)) }
  let Yfn : (Fin N → Fin n → ℝ) → (Fin N → Fin (n - 1) → ℝ) := fun X i r => X i (eRest r).1
  have hmp_proj : MeasurePreserving Yfn
      (gMeas n N) (gMeas (n - 1) N) := by
    let _ := isProb_gaussVec n
    let _ := isProb_gaussVec (n - 1)
    refine measurePreserving_pi_coord (f := fun _ (x : Fin n → ℝ) r => x (eRest r).1) fun _ => ?_
    have hcm : Measurable (fun x : Fin n → ℝ => fun r : Fin (n - 1) => x (eRest r).1) :=
      measurable_pi_lambda _ fun r => measurable_pi_apply (eRest r).1
    refine ⟨hcm, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hcm (MeasurableSet.univ_pi hs)]
    have hpre : (fun x : Fin n → ℝ => fun r : Fin (n - 1) => x (eRest r).1) ⁻¹'
        Set.univ.pi s = Set.univ.pi (fun l : Fin n =>
          if hl : l ≠ k then s (eRest.symm ⟨l, hl⟩) else Set.univ) := by
      ext x; simp only [mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
      refine ⟨fun h l => ?_, fun h r => by simpa [(eRest r).2] using h (eRest r).1⟩
      by_cases hl : l ≠ k
      · rw [dif_pos hl]; have h1 := h (eRest.symm ⟨l, hl⟩); rwa [eRest.apply_symm_apply] at h1
      · simp [hl]
    rw [hpre]; change (Measure.pi fun _ : Fin n => gaussianReal 0 1) _ = _
    rw [Measure.pi_pi, ← mul_prod_erase Finset.univ (fun l : Fin n => gaussianReal 0 1
        (if hl : l ≠ k then s (eRest.symm ⟨l, hl⟩) else Set.univ)) (Finset.mem_univ k),
      show gaussianReal 0 1 (if hl : k ≠ k then s (eRest.symm ⟨k, hl⟩) else Set.univ) = 1 by simp,
      one_mul, ← prod_coe_sort (Finset.univ.erase k)]
    exact (Fintype.prod_equiv eErase _ _ fun r => by simp [eErase, (eRest r).2]).symm
  let depJ : Set (Fin N → Fin n → ℝ) := {X | ¬ LinearIndependent ℝ (fun j : J => Yfn X j.1)}
  have hnull_depJ : gMeas n N depJ = 0 := (hmp_proj.measure_preimage
      (measurableSet_not_linearIndependent (n - 1) N J).nullMeasurableSet).trans
      (ae_linearIndependent_subset (n - 1) N J hJc.le)
  let wJ : (Fin N → Fin n → ℝ) → (Fin n → ℝ) := fun X l =>
    if hl : l ≠ k then vertexOfSubset J hJc (Yfn X) (eRest.symm ⟨l, hl⟩) else 0
  have hwJ_meas : Measurable wJ := measurable_pi_lambda _ fun l => by
    by_cases hl : l ≠ k
    · rw [show (fun X => wJ X l) = fun X => vertexOfSubset J hJc (Yfn X) (eRest.symm ⟨l, hl⟩) from
        funext fun _ => dif_pos hl]
      exact (measurable_pi_apply _).comp
        ((measurable_vertexOfSubset J hJc).comp hmp_proj.measurable)
    · rw [show (fun X => wJ X l) = fun _ => 0 from funext fun _ => dif_neg hl]
      exact measurable_const
  let hitSet : Set (Fin N → Fin n → ℝ) := {X | wJ X ≠ 0 ∧ dot (wJ X) (X i₀) = 1}
  have hhit_meas : MeasurableSet hitSet :=
    ((measurableSet_singleton (0 : Fin n → ℝ)).preimage hwJ_meas).compl.inter
      (measurableSet_eq_fun (Finset.measurable_sum _ fun l _ =>
        ((measurable_pi_apply l).comp hwJ_meas).mul
          ((measurable_pi_apply l).comp (measurable_pi_apply i₀))) measurable_const)
  have hnull_hit : gMeas n N hitSet = 0 := by
    refine gaussianHalfspace_fiber_null hhit_meas i₀ fun X => ?_
    have hwJ_upd : ∀ y : Fin n → ℝ, wJ (Function.update X i₀ y) = wJ X := fun y =>
      funext fun l => by
      by_cases hl : l ≠ k
      · change (if h : l ≠ k then vertexOfSubset J hJc (Yfn (Function.update X i₀ y))
          (eRest.symm ⟨l, h⟩) else 0) = if h : l ≠ k then _ else 0
        rw [dif_pos hl, dif_pos hl]
        have hM : Matrix.of (fun r s =>
            Yfn (Function.update X i₀ y) ((equivFinOfCardEq hJc).symm r).1 s) =
            Matrix.of (fun r s => Yfn X ((equivFinOfCardEq hJc).symm r).1 s) :=
          Matrix.ext fun a _ => by
            simp [Yfn, Function.update_of_ne
              (mem_erase.mp ((equivFinOfCardEq hJc).symm a).2).1]
        simp only [vertexOfSubset, hM]
      · change (if h : l ≠ k then _ else 0) = if h : l ≠ k then _ else 0
        rw [dif_neg hl, dif_neg hl]
    by_cases hw0 : wJ X = 0
    · convert measure_empty (μ := gaussVec n)
      ext y; change wJ (Function.update X i₀ y) ≠ 0 ∧ _ ↔ False; simp [hwJ_upd y, hw0]
    · exact measure_mono_null
        (fun y hy => by have h2 := hy.2; rwa [hwJ_upd y, Function.update_self] at h2)
        (stdGaussianVec_hyperplane_null hw0 1)
  refine measure_mono_null (fun X ⟨hli, hvk⟩ => ?_) (measure_union_null hnull_depJ hnull_hit)
  by_cases hliY : LinearIndependent ℝ (fun j : J => Yfn X j.1)
  · right
    have hv := (vertexOfSubset_spec hI hli).1
    let v := vertexOfSubset I hI X
    let v' : Fin (n - 1) → ℝ := fun r => v (eRest r).1
    have hv'_eq : v' = vertexOfSubset J hJc (Yfn X) :=
      (vertexOfSubset_spec hJc hliY).2 v' fun j hj => by
        have h1 : ∑ l : Fin n, v l * X j l = 1 := hv j (Finset.mem_of_mem_erase hj)
        rw [← add_sum_erase Finset.univ (fun l : Fin n => v l * X j l) (Finset.mem_univ k),
          show v k = 0 from hvk, zero_mul, zero_add] at h1
        rw [← h1, ← sum_coe_sort (Finset.univ.erase k)]
        exact Fintype.sum_equiv eErase _ _ fun _ => rfl
    have hw_eq : wJ X = v := funext fun l => by
      by_cases hl : l ≠ k
      · change (if h : l ≠ k then _ else 0) = v l
        rw [dif_pos hl, ← hv'_eq]; dsimp only [v']
        rw [congr_arg (Subtype.val : rest → Fin n) (eRest.apply_symm_apply ⟨l, hl⟩)]
      · rcases Classical.not_not.mp hl with rfl
        change (if h : l ≠ l then _ else 0) = v l; rw [dif_neg (not_not_intro rfl)]; exact hvk.symm
    have hvi0 : dot v (X i₀) = 1 := hv i₀ hi₀
    have hv_ne : v ≠ 0 := fun h0 => by rw [h0, dot_zero_left] at hvi0; norm_num at hvi0
    exact ⟨hw_eq ▸ hv_ne, hw_eq ▸ hvi0⟩
  · exact Or.inl hliY

private lemma ae_polytopeGP (n N : ℕ) : ∀ᵐ X ∂gMeas n N, PolytopeGP X := by
  suffices h23 :
      (∀ᵐ X ∂gMeas n N, ∀ (I : Finset (Fin N)) (hI : I.card = n) (j : Fin N),
          j ∉ I → dot (vertexOfSubset I hI X) (X j) ≠ 1) ∧
      (∀ᵐ X ∂gMeas n N, ∀ (I : Finset (Fin N)) (hI : I.card = n) (k : Fin n),
          vertexOfSubset I hI X k ≠ 0) by
    filter_upwards [ae_hyperplaneGP n N, h23.1, h23.2] with X h1 h2 h3
    refine ⟨h1, fun v => ?_, fun v hvc k => ?_⟩
    · by_contra hgt
      obtain ⟨I, hIv, hIc⟩ := exists_subset_card_eq (show n ≤ (activeSet X v).card by omega)
      obtain ⟨j, hjv, hjI⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := I)
        (t := activeSet X v) (by omega)
      have hv_eq := (vertexOfSubset_spec hIc (h1 I hIc.le)).2 v
        (fun i hi => mem_activeSet.mp (hIv hi))
      exact h2 I hIc j hjI (hv_eq ▸ mem_activeSet.mp hjv)
    · have hv_eq := (vertexOfSubset_spec hvc (h1 _ hvc.le)).2 v (fun i hi => mem_activeSet.mp hi)
      exact hv_eq.symm ▸ h3 (activeSet X v) hvc k
  refine ⟨?_, ?_⟩
  · rw [ae_iff]
    let S := (Finset.univ : Finset (Fin N)).powersetCard n
    let bad2 (I : S) (j : (Finset.univ \ I.1 : Finset (Fin N))) : Set (Fin N → Fin n → ℝ) :=
      let hIc := (mem_powersetCard.mp I.2).2
      {X | dot (vertexOfSubset I.1 hIc X) (X j.1) = 1 ∧ vertexOfSubset I.1 hIc X ≠ 0}
    have hbad2_null : ∀ (I : S) (j : (Finset.univ \ I.1 : Finset (Fin N))),
        gMeas n N (bad2 I j) = 0 := by
      intro I j
      let hIc := (mem_powersetCard.mp I.2).2
      have hjI : j.1 ∉ I.1 := (Finset.mem_sdiff.mp j.2).2
      have hmv := measurable_vertexOfSubset I.1 hIc
      have hms : MeasurableSet (bad2 I j) := (measurableSet_eq_fun
          (Finset.measurable_sum _ fun k _ =>
            ((measurable_pi_apply k).comp hmv).mul
              ((measurable_pi_apply k).comp (measurable_pi_apply j.1)))
          measurable_const).inter
        ((measurableSet_singleton (0 : Fin n → ℝ)).preimage hmv).compl
      refine gaussianHalfspace_fiber_null hms j.1 fun X => ?_
      have hv_upd : ∀ y : Fin n → ℝ,
          vertexOfSubset I.1 hIc (Function.update X j.1 y) = vertexOfSubset I.1 hIc X := by
        intro y; simp only [vertexOfSubset]; congr 2; ext r k
        have hne : ((equivFinOfCardEq hIc).symm r).1 ≠ j.1 :=
          fun h => hjI (h ▸ ((equivFinOfCardEq hIc).symm r).2)
        simp [Function.update_of_ne hne]
      by_cases hv0 : vertexOfSubset I.1 hIc X = 0
      · convert measure_empty (μ := gaussVec n)
        ext y; change _ ∧ vertexOfSubset I.1 hIc (Function.update X j.1 y) ≠ 0 ↔ False
        simp [hv_upd y, hv0]
      · refine measure_mono_null (fun y hy => ?_) (stdGaussianVec_hyperplane_null hv0 1)
        have h1 := hy.1
        rwa [hv_upd y, Function.update_self] at h1
    have hsub : {X : Fin N → Fin n → ℝ |
        ¬ ∀ (I : Finset (Fin N)) (hI : I.card = n) (j : Fin N), j ∉ I →
          dot (vertexOfSubset I hI X) (X j) ≠ 1} ⊆
        ⋃ I : S, ⋃ j : (Finset.univ \ I.1 : Finset (Fin N)),
          bad2 I j ∪ {X | ¬ LinearIndependent ℝ (fun i : I.1 => X i.1)} := by
      intro X hX
      have hex : ∃ (I : Finset (Fin N)) (hI : I.card = n) (j : Fin N),
          j ∉ I ∧ dot (vertexOfSubset I hI X) (X j) = 1 := by
        by_contra ha; exact hX fun I hI j hj h1 => ha ⟨I, hI, j, hj, h1⟩
      rcases hex with ⟨I, hI, j, hjI, heq⟩
      refine mem_iUnion.mpr ⟨⟨I, mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩⟩,
        mem_iUnion.mpr ⟨⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjI⟩⟩, ?_⟩⟩
      by_cases hli : LinearIndependent ℝ (fun i : I => X i.1)
      · left
        refine ⟨heq, fun h0 => ?_⟩
        rw [h0, dot_zero_left] at heq; norm_num at heq
      · exact Or.inr hli
    exact measure_mono_null hsub (measure_iUnion_null fun I => measure_iUnion_null fun j =>
      measure_union_null (hbad2_null I j)
        (ae_linearIndependent_subset n N I.1 (mem_powersetCard.mp I.2).2.le))
  · rw [ae_iff]
    by_cases hn : 1 ≤ n
    · let S := (Finset.univ : Finset (Fin N)).powersetCard n
      have hsub : {X : Fin N → Fin n → ℝ |
          ¬ ∀ (I : Finset (Fin N)) (hI : I.card = n) (k : Fin n), vertexOfSubset I hI X k ≠ 0} ⊆
          ⋃ I : S, ⋃ k : Fin n, {X | LinearIndependent ℝ (fun i : I.1 => X i.1) ∧
              vertexOfSubset I.1 (mem_powersetCard.mp I.2).2 X k = 0} ∪
              {X | ¬ LinearIndependent ℝ (fun i : I.1 => X i.1)} := by
        intro X hX
        have hex : ∃ (I : Finset (Fin N)) (hI : I.card = n) (k : Fin n),
            vertexOfSubset I hI X k = 0 := by
          by_contra ha; exact hX fun I hI k h0 => ha ⟨I, hI, k, h0⟩
        rcases hex with ⟨I, hI, k, h0⟩
        refine mem_iUnion.mpr ⟨⟨I, mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩⟩,
          mem_iUnion.mpr ⟨k, ?_⟩⟩
        by_cases hli : LinearIndependent ℝ (fun i : I => X i.1)
        · exact Or.inl ⟨hli, h0⟩
        · exact Or.inr hli
      exact measure_mono_null hsub (measure_iUnion_null fun I => measure_iUnion_null fun k =>
        measure_union_null
          (ae_vertexOfSubset_coord_ne_zero I.1 (mem_powersetCard.mp I.2).2 k hn)
          (ae_linearIndependent_subset n N I.1 (mem_powersetCard.mp I.2).2.le))
    · have : n = 0 := by omega
      subst this
      convert measure_empty (μ := gMeas 0 N)
      ext X; simp

private lemma measurePreserving_tailVec (n N : ℕ) :
    MeasurePreserving (fun X : Fin N → Fin (n + 1) → ℝ => fun i => tailVec (X i))
      (gMeas (n + 1) N) (gMeas n N) := by
  let _ := isProb_gaussVec (n + 1)
  let _ := isProb_gaussVec n
  refine measurePreserving_pi_coord fun _ => ?_
  have hmeas : Measurable (tailVec (n := n)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply k.succ
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : tailVec ⁻¹' Set.univ.pi s = Set.univ.pi (Fin.cons (Set.univ : Set ℝ) s) := by
    ext x; simp only [mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, tailVec]
    exact ⟨fun h k => Fin.cases trivial h k, fun h k => h k.succ⟩
  rw [hpre]
  change (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) _ = _
  rw [Measure.pi_pi, Fin.prod_univ_succ]; simp

private lemma isOpen_isBounded_halfspacePolytope {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    IsOpen {X : Fin N → Fin n → ℝ | Bornology.IsBounded (hPoly X)} := by
  rw [Metric.isOpen_iff]
  intro X hX
  have hno := (isBounded_halfspacePolytope_iff hn X).mp hX
  let S : Set (Fin n → ℝ) := Metric.sphere 0 1
  let e0 : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have he0 : e0 ≠ 0 := fun h => by have := congr_fun h ⟨0, hn⟩; simp [e0] at this
  have hSn : S.Nonempty := ⟨(1 / ‖e0‖) • e0,
    by simp [S, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr he0).ne']⟩
  have hNne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let g : (Fin n → ℝ) → ℝ := fun d => Finset.univ.sup' hNne (fun i => dot d (X i))
  have hgc : Continuous g := Continuous.finset_sup'_apply _ fun i _ =>
    continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const
  obtain ⟨d₀, hd₀S, hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hSn hgc.continuousOn
  have hδ : 0 < g d₀ := by
    by_contra hle
    exact hno ⟨d₀, fun h => by rw [h] at hd₀S; simp at hd₀S, fun i =>
      (Finset.le_sup' (fun j => dot d₀ (X j)) (Finset.mem_univ i)).trans (le_of_not_gt hle)⟩
  let M : ℝ := (n : ℝ) + 1
  refine ⟨g d₀ / (2 * M), div_pos hδ (by positivity), fun Y hY =>
    (isBounded_halfspacePolytope_iff hn Y).mpr fun ⟨d, hd0, hdY⟩ => ?_⟩
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  let u : Fin n → ℝ := (1 / ‖d‖) • d
  have huS : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ hdn.ne']
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hNne (fun j => dot u (X j))
  have h1 : g d₀ ≤ dot u (X i) := (hmin huS).trans hi.le
  have h2 : dot u (Y i) ≤ 0 := by
    rw [dot_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hdY i)
  have h3 : dot u (X i) - dot u (Y i) ≤ (n : ℝ) * (g d₀ / (2 * M)) := by
    have : dot u (X i) - dot u (Y i) = ∑ k : Fin n, u k * (X i k - Y i k) := by
      simp only [dot, ← sum_sub_distrib, ← mul_sub]
    rw [this]
    have ht : ∀ k : Fin n, u k * (X i k - Y i k) ≤ g d₀ / (2 * M) := fun k => by
      refine (le_abs_self _).trans ?_; rw [abs_mul]
      have huk : |u k| ≤ 1 := (norm_le_pi_norm u k).trans (by simpa [S] using huS : ‖u‖ = 1).le
      have hxy : |X i k - Y i k| ≤ g d₀ / (2 * M) := by
        have hY' : dist X Y < g d₀ / (2 * M) := by rw [dist_comm]; exact Metric.mem_ball.mp hY
        exact ((dist_le_pi_dist (X i) (Y i) k).trans (dist_le_pi_dist X Y i)).trans hY'.le
      exact (mul_le_mul huk hxy (abs_nonneg _) zero_le_one).trans (one_mul _).le
    calc ∑ k : Fin n, u k * (X i k - Y i k)
        ≤ ∑ _k : Fin n, (g d₀ / (2 * M)) := sum_le_sum fun k _ => ht k
      _ = (n : ℝ) * (g d₀ / (2 * M)) := by simp
  have h4 : (n : ℝ) * (g d₀ / (2 * M)) < g d₀ := by
    rw [mul_div_assoc', div_lt_iff₀ (show 0 < 2 * M by positivity)]
    have : (n : ℝ) < 2 * M := by simp only [M]; linarith
    nlinarith
  linarith

private lemma prob_bounded_eq_wendel_aux {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    (gMeas n N).real
      {X : Fin N → Fin n → ℝ | Bornology.IsBounded (hPoly X)} =
      1 - (∑ k ∈ Finset.range n, (Nat.choose (N - 1) k : ℝ)) / (2 : ℝ) ^ (N - 1) := by
  let _ := isProb_gMeas n N
  let B : Set (Fin N → Fin n → ℝ) := {X | Bornology.IsBounded (hPoly X)}
  let U : Set (Fin N → Fin n → ℝ) := {X | ∃ d : Fin n → ℝ, d ≠ 0 ∧ ∀ i : Fin N, dot d (X i) ≤ 0}
  have hBU : B = Uᶜ := by ext X; exact isBounded_halfspacePolytope_iff hn X
  have hU_meas : MeasurableSet U := by
    have : U = Bᶜ := by rw [hBU, compl_compl]
    rw [this]; exact (isOpen_isBounded_halfspacePolytope hn hN).measurableSet.compl
  let Uε (ε : Fin N → Bool) : Set (Fin N → Fin n → ℝ) := (fun X i => boolSign (ε i) • X i) ⁻¹' U
  have hprob_eq : ∀ ε : Fin N → Bool,
      (gMeas n N).real (Uε ε) = (gMeas n N).real U :=
    fun ε => by
      simp only [Measure.real, Uε,
        (measurePreserving_signFlip ε).measure_preimage hU_meas.nullMeasurableSet]
  have hsum_prob : (2 : ℝ) ^ N * (gMeas n N).real U =
      ∫ X, ∑ ε : Fin N → Bool, (Uε ε).indicator (fun _ => (1 : ℝ)) X
        ∂gMeas n N := by
    rw [integral_finsetSum _ fun ε _ => (integrable_const (1 : ℝ)).indicator
      (hU_meas.preimage (measurePreserving_signFlip ε).measurable)]
    have hterm : ∀ ε : Fin N → Bool,
        ∫ X, (Uε ε).indicator (fun _ => (1 : ℝ)) X ∂gMeas n N =
          (gMeas n N).real U := fun ε => by
      rw [integral_indicator_const _ (hU_meas.preimage (measurePreserving_signFlip ε).measurable),
        smul_eq_mul, mul_one, hprob_eq ε]
    have h2 : ∀ ε : Fin N → Bool,
        ∫ X, (Uε ε).indicator (fun _ => (1 : ℝ)) X ∂gMeas n N =
          (gMeas n N).real U := hterm
    rw [sum_congr rfl fun ε _ => h2 ε, sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  have hae_sum : ∀ᵐ X ∂gMeas n N,
      (∑ ε : Fin N → Bool, (Uε ε).indicator (fun _ => (1 : ℝ)) X) =
        2 * ∑ k ∈ Finset.range n, (Nat.choose (N - 1) k : ℝ) := by
    filter_upwards [ae_hyperplaneGP n N] with X hgp
    have hmem : ∀ ε : Fin N → Bool, X ∈ Uε ε ↔
        ∃ d : Fin n → ℝ, ∀ i : Fin N, 0 < boolSign (!ε i) * dot d (X i) := by
      intro ε
      have h1 : X ∈ Uε ε ↔
          ∃ d : Fin n → ℝ, d ≠ 0 ∧ ∀ i : Fin N, boolSign (ε i) * dot d (X i) ≤ 0 := by
        simp only [Uε, U, mem_preimage, Set.mem_ofPred, dot_smul_right]
      exact h1.trans (weak_orthant_iff_strict hN hgp ε)
    let Rstrict := (toFinite {η : Fin N → Bool |
      ∃ d : Fin n → ℝ, ∀ i : Fin N, 0 < boolSign (η i) * dot d (X i)}).toFinset
    have hsc : (∑ ε : Fin N → Bool, (Uε ε).indicator (fun _ => (1 : ℝ)) X) =
        (Rstrict.card : ℝ) := by
      let hneg_equiv : (Fin N → Bool) ≃ (Fin N → Bool) :=
        { toFun := fun ε i => !ε i
          invFun := fun ε i => !ε i
          left_inv := fun ε => funext fun i => Bool.not_not (ε i)
          right_inv := fun ε => funext fun i => Bool.not_not (ε i) }
      have h1 : (∑ ε : Fin N → Bool, (Uε ε).indicator (fun _ => (1 : ℝ)) X) =
          ∑ η : Fin N → Bool, if η ∈ Rstrict then (1 : ℝ) else 0 :=
        Fintype.sum_equiv hneg_equiv _ _ fun ε => by
          by_cases hx : X ∈ Uε ε
          · have hη : hneg_equiv ε ∈ Rstrict := by
              simp only [Rstrict, Set.Finite.mem_toFinset]; exact (hmem ε).mp hx
            simp [hx, hη]
          · have hη : hneg_equiv ε ∉ Rstrict := by
              simp only [Rstrict, Set.Finite.mem_toFinset]; exact fun h => hx ((hmem ε).mpr h)
            simp [hx, hη]
      rw [h1]; simp
    rw [hsc, schlafli_orthant_card n N hn hN X hgp]; push_cast; rfl
  rw [integral_congr_ae hae_sum, integral_const, (real_univ_one _), one_smul] at hsum_prob
  have hU_val : (gMeas n N).real U =
      (∑ k ∈ Finset.range n, (Nat.choose (N - 1) k : ℝ)) / (2 : ℝ) ^ (N - 1) := by
    have h2N : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
      cases N with
      | zero => omega
      | succ m => simp [pow_succ, mul_comm]
    rw [h2N] at hsum_prob
    have hp : (0 : ℝ) < (2 : ℝ) ^ (N - 1) := by positivity
    rw [eq_div_iff hp.ne']; linarith
  change (gMeas n N).real B = _
  rw [hBU, measureReal_compl hU_meas, (real_univ_one _), hU_val]

private lemma prob_unbounded_le {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    (gMeas n N).real
      {X : Fin N → Fin n → ℝ | ¬ Bornology.IsBounded (hPoly X)} ≤
      (3 : ℝ) ^ (n - 1) * (2 / 3 : ℝ) ^ (N - 1) := by
  let _ := isProb_gMeas n N
  have hprob := prob_bounded_eq_wendel_aux hn hN
  have hmeas := (isOpen_isBounded_halfspacePolytope hn hN).measurableSet
  have hcompl : (gMeas n N).real
      {X | ¬ Bornology.IsBounded (hPoly X)} =
      (∑ k ∈ Finset.range n, (Nat.choose (N - 1) k : ℝ)) / (2 : ℝ) ^ (N - 1) := by
    have hb : {X : Fin N → Fin n → ℝ | ¬ Bornology.IsBounded (hPoly X)} =
        {X | Bornology.IsBounded (hPoly X)}ᶜ := by ext X; simp
    rw [hb, measureReal_compl hmeas, (real_univ_one _)]; linarith
  rw [hcompl]
  have hsum : ∑ k ∈ Finset.range n, (Nat.choose (N - 1) k : ℝ) ≤
      (3 : ℝ) ^ (n - 1) * (4 / 3 : ℝ) ^ (N - 1) := by
    have hbinom : (4 / 3 : ℝ) ^ (N - 1) =
        ∑ k ∈ Finset.range N, (1 / 3 : ℝ) ^ k * (Nat.choose (N - 1) k : ℝ) := by
      have := add_pow (1 / 3 : ℝ) (1 : ℝ) (N - 1)
      have h43 : (1 / 3 : ℝ) + 1 = 4 / 3 := by norm_num
      have hN1 : N - 1 + 1 = N := by omega
      rw [h43, hN1] at this; rw [this]
      exact sum_congr rfl fun k _ => by simp
    rw [hbinom, mul_sum]
    have hterm : ∀ k ∈ Finset.range n, k < N → (Nat.choose (N - 1) k : ℝ) ≤
          (3 : ℝ) ^ (n - 1) * ((1 / 3 : ℝ) ^ k * (Nat.choose (N - 1) k : ℝ)) := by
      intro k hk _
      have hkle : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (n - 1) * (1 / 3 : ℝ) ^ k := by
        have : (3 : ℝ) ^ (n - 1) = (3 : ℝ) ^ (n - 1 - k) * (3 : ℝ) ^ k := by
          rw [← pow_add]; congr 1; omega
        rw [this, mul_assoc, ← mul_pow]; norm_num; exact one_le_pow₀ (by norm_num)
      have hc : (0 : ℝ) ≤ (Nat.choose (N - 1) k : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc ∑ k ∈ Finset.range n, (Nat.choose (N - 1) k : ℝ)
        = ∑ k ∈ (Finset.range n).filter (· < N), (Nat.choose (N - 1) k : ℝ) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkn => ?_
          have hge : N ≤ k := le_of_not_gt fun h => hkn (mem_filter.mpr ⟨hk, h⟩)
          exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
      _ ≤ ∑ k ∈ (Finset.range n).filter (· < N),
            (3 : ℝ) ^ (n - 1) * ((1 / 3 : ℝ) ^ k * (Nat.choose (N - 1) k : ℝ)) :=
          sum_le_sum fun k hk =>
            hterm k (mem_filter.mp hk).1 (mem_filter.mp hk).2
      _ ≤ ∑ k ∈ Finset.range N,
            (3 : ℝ) ^ (n - 1) * ((1 / 3 : ℝ) ^ k * (Nat.choose (N - 1) k : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_range.mpr (mem_filter.mp hk).2)
            (fun k _ _ => by positivity)
  have hdiv : (3 : ℝ) ^ (n - 1) * (4 / 3 : ℝ) ^ (N - 1) / (2 : ℝ) ^ (N - 1) =
      (3 : ℝ) ^ (n - 1) * (2 / 3 : ℝ) ^ (N - 1) := by
    rw [mul_div_assoc, ← div_pow]; norm_num
  rw [← hdiv]; exact div_le_div_of_nonneg_right hsum (by positivity)

private def tailCofactor {n : ℕ} (W : Fin n → Fin n → ℝ) : Fin n → ℝ := fun k =>
  Matrix.det (Matrix.of fun i j => if i.1 = 0 then (if j = k then (1 : ℝ) else 0) else W i j)

private lemma tailCofactor_dot {n : ℕ} (hn : 1 ≤ n) (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    dot (tailCofactor W) x =
      Matrix.det (Matrix.updateRow (Matrix.of W) ⟨0, hn⟩ x) := by
  let k₀ : Fin n := ⟨0, hn⟩
  simp only [dot, tailCofactor, Matrix.det_apply', sum_mul]; rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (σ.symm k₀)]
  · have hsk : σ (σ.symm k₀) = k₀ := σ.apply_symm_apply k₀
    have hmul : (∏ i : Fin n, Matrix.of
          (fun a b => if a.1 = 0 then if b = σ.symm k₀ then (1 : ℝ) else 0 else W a b) (σ i) i) *
        x (σ.symm k₀) =
        ∏ i : Fin n, Matrix.updateRow (Matrix.of W) k₀ x (σ i) i := by
      rw [← mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm k₀)),
        ← mul_prod_erase Finset.univ
          (fun i => Matrix.updateRow (Matrix.of W) k₀ x (σ i) i) (Finset.mem_univ (σ.symm k₀))]
      have h0 : Matrix.of
          (fun a b => if a.1 = 0 then if b = σ.symm k₀ then (1 : ℝ) else 0 else W a b)
          (σ (σ.symm k₀)) (σ.symm k₀) = 1 := by simp [hsk, k₀]
      have ht : ∏ i ∈ Finset.univ.erase (σ.symm k₀),
          Matrix.of (fun a b => if a.1 = 0 then if b = σ.symm k₀ then (1 : ℝ) else 0 else W a b)
            (σ i) i =
          ∏ i ∈ Finset.univ.erase (σ.symm k₀), Matrix.updateRow (Matrix.of W) k₀ x (σ i) i :=
        Finset.prod_congr rfl fun i hi => by
          have hne : σ i ≠ k₀ := fun h => (mem_erase.mp hi).1
            (σ.injective (h.trans hsk.symm))
          have hi0 : (σ i).1 ≠ 0 := fun h => hne (Fin.ext h)
          simp [Matrix.updateRow_apply, hne, hi0]
      rw [h0, one_mul, ht, hsk, Matrix.updateRow_self, mul_comm]
    rw [mul_assoc, hmul]
  · intro k _ hk
    have hsk : σ (σ.symm k₀) = k₀ := σ.apply_symm_apply k₀
    have h0 : ∏ i : Fin n, Matrix.of
        (fun a b => if a.1 = 0 then if b = k then (1 : ℝ) else 0 else W a b) (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (σ.symm k₀)) (by simp [hsk, k₀, hk.symm])
    rw [h0, mul_zero, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma tailCofactor_orth {n : ℕ} (hn : 1 ≤ n) (W : Fin n → Fin n → ℝ)
    {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    dot (tailCofactor W) (W i) = 0 := by
  rw [tailCofactor_dot hn]
  refine Matrix.det_zero_of_row_eq hi.symm ?_
  ext j; simp [Matrix.updateRow_apply, hi]

private lemma tailCofactor_ne_zero {n : ℕ} (hn : 1 ≤ n) {W : Fin n → Fin n → ℝ}
    (hli : LinearIndependent ℝ (fun i : {i : Fin n // i ≠ ⟨0, hn⟩} => W i.1)) :
    tailCofactor W ≠ 0 := by
  let S := Submodule.span ℝ (range fun i : {i : Fin n // i ≠ ⟨0, hn⟩} => W i.1)
  have hSne : S ≠ ⊤ := by
    intro htop
    have hfr : Module.finrank ℝ S ≤ n - 1 := by
      have hc_sub : Fintype.card {i : Fin n // i ≠ ⟨0, hn⟩} = n - 1 := by
        have := Classical.decEq (Fin n)
        have hc1 : Fintype.card {i : Fin n // i = ⟨0, hn⟩} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, Fintype.card_fin, hc1]
      refine (finrank_span_le_card _).trans ?_
      rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp [hc_sub])
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hfr; omega
  have hex : ∃ x : Fin n → ℝ, x ∉ S := by
    by_contra ha; apply hSne; rw [Submodule.eq_top_iff']
    exact fun x => Classical.not_not.mp fun h => ha ⟨x, h⟩
  rcases hex with ⟨x, hx⟩
  intro hc0
  have hdet0 : Matrix.det (Matrix.updateRow (Matrix.of W) ⟨0, hn⟩ x) = 0 := by
    rw [← tailCofactor_dot hn, hc0, dot_zero_left]
  rcases Matrix.exists_vecMul_eq_zero_iff.mpr hdet0 with ⟨a, ha0, ham⟩
  have ha_zero : a ⟨0, hn⟩ ≠ 0 := by
    intro haz
    apply ha0; ext i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; exact haz
    · refine Fintype.linearIndependent_iff.mp hli (fun j => a j.1) ?_ ⟨i, hi⟩
      ext k
      have hk := congr_fun ham k
      simp only [Matrix.vecMul, dotProduct, Matrix.updateRow_apply, Matrix.of_apply,
        Pi.zero_apply] at hk
      rw [← add_sum_erase Finset.univ
        (fun r : Fin n => a r * if r = ⟨0, hn⟩ then x k else W r k) (Finset.mem_univ ⟨0, hn⟩),
        haz, zero_mul, zero_add] at hk
      rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; rw [← hk]; symm
      rw [← sum_coe_sort (Finset.univ.erase (⟨0, hn⟩ : Fin n))]
      exact Fintype.sum_equiv
        { toFun := fun j => ⟨j.1, (mem_erase.mp j.2).1⟩
          invFun := fun j => ⟨j.1, mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ (fun j => by simp [(mem_erase.mp j.2).1])
  apply hx
  have hx_eq : x = ∑ j : {i : Fin n // i ≠ ⟨0, hn⟩}, (-(a j.1 / a ⟨0, hn⟩)) • W j.1 := by
    ext k
    have hk := congr_fun ham k
    simp only [Matrix.vecMul, dotProduct, Matrix.updateRow_apply, Matrix.of_apply,
      Pi.zero_apply] at hk
    rw [← add_sum_erase Finset.univ
      (fun r : Fin n => a r * if r = ⟨0, hn⟩ then x k else W r k)
      (Finset.mem_univ ⟨0, hn⟩)] at hk
    simp only [↓reduceIte] at hk
    have htail : ∑ r ∈ Finset.univ.erase ⟨0, hn⟩, a r * (if r = ⟨0, hn⟩ then x k else W r k) =
        ∑ j : {i : Fin n // i ≠ ⟨0, hn⟩}, a j.1 * W j.1 k := by
      rw [← sum_coe_sort (Finset.univ.erase (⟨0, hn⟩ : Fin n))]
      exact Fintype.sum_equiv
        { toFun := fun j => ⟨j.1, (mem_erase.mp j.2).1⟩
          invFun := fun j => ⟨j.1, mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ (fun j => by simp [(mem_erase.mp j.2).1])
    rw [htail] at hk
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib,
      div_eq_mul_inv, mul_assoc]
    have hmul : ∑ j : {i : Fin n // i ≠ ⟨0, hn⟩}, a j.1 * ((a ⟨0, hn⟩)⁻¹ * W j.1 k) =
        (a ⟨0, hn⟩)⁻¹ * ∑ j : {i : Fin n // i ≠ ⟨0, hn⟩}, a j.1 * W j.1 k := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [hmul]
    have hsum_eq : ∑ j : {i : Fin n // i ≠ ⟨0, hn⟩}, a j.1 * W j.1 k = -(a ⟨0, hn⟩ * x k) := by
      linarith
    rw [hsum_eq]; field_simp [ha_zero]
  rw [hx_eq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma exp_one_gt : (2.7 : ℝ) < exp 1 := by
  have h := sum_le_exp_of_nonneg zero_le_one 5
  simp only [sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h; linarith

private lemma exp_one_lt : exp 1 < 2.72 := by
  let g : ℝ → ℝ := fun x => exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  have hd : ∀ x : ℝ, HasDerivAt g (-(exp (-x) - (1 - x + x ^ 2 / 2))) x := fun x => by
    have he : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-x)) x :=
      ((hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    have hp : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6) (-1 + x - x ^ 2 / 2) x := by
      have h1 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)
      exact (h1.sub ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by ring)
    exact (he.sub hp).congr_deriv (by ring)
  let h2 : ℝ → ℝ := fun x => exp (-x) - (1 - x + x ^ 2 / 2)
  have hd2 : ∀ x : ℝ, HasDerivAt h2 (-(exp (-x) - (1 - x))) x := fun x => by
    have he : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-x)) x :=
      ((hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    have hp : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2) (-1 + x) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
    exact (he.sub hp).congr_deriv (by ring)
  have hh2_le : ∀ x ∈ Icc (0 : ℝ) 1, h2 x ≤ 0 := fun x hx => by
    have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
      (fun y _ => (hd2 y).continuousAt.continuousWithinAt)
      (fun y _ => (hd2 y).hasDerivWithinAt)
      (fun y hy => by have _ := hy; linarith [add_one_le_exp (-y)])
    have := ha ⟨le_rfl, zero_le_one⟩ hx hx.1
    have h0 : h2 0 = 0 := by simp [h2]
    linarith
  have hg_ge : 0 ≤ g (1 / 8) := by
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).hasDerivWithinAt)
      (fun y hy => neg_nonneg.mpr (hh2_le y (interior_subset hy)))
    have := hm (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨by norm_num, by norm_num⟩ : (1 / 8 : ℝ) ∈ Icc 0 1) (by norm_num)
    have h0 : g 0 = 0 := by simp [g]
    linarith
  have he8 : exp (1 / 8) ≤ 3072 / 2711 := by
    have hlow : (2711 / 3072 : ℝ) ≤ exp (-(1 / 8 : ℝ)) := by
      have : 1 - (1 / 8 : ℝ) + (1 / 8) ^ 2 / 2 - (1 / 8) ^ 3 / 6 = 2711 / 3072 := by norm_num
      change 0 ≤ exp (-(1 / 8)) - _ at hg_ge; linarith
    rw [exp_neg] at hlow
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2711 / 3072) hlow
    rw [inv_inv] at this; linarith
  have hpow : exp 1 ≤ (3072 / 2711 : ℝ) ^ 8 := by
    have : exp 1 = exp (1 / 8) ^ 8 := by rw [← exp_nat_mul]; norm_num
    rw [this]; exact pow_le_pow_left₀ (exp_pos _).le he8 8
  exact hpow.trans_lt (by norm_num)

private lemma pi_bounds_elem : (3.1415 : ℝ) < Real.pi ∧ Real.pi < 3.15 := by
  have hcos2 : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ cos x := fun x hx => by
    let f : ℝ → ℝ := fun t => cos t - (1 - t ^ 2 / 2)
    have hdf : ∀ t : ℝ, HasDerivAt f (t - sin t) t := fun t =>
      ((hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring)
    have hsin_le : ∀ t : ℝ, 0 ≤ t → sin t ≤ t := fun t ht => by
      let s : ℝ → ℝ := fun u => u - sin u
      have hds : ∀ u : ℝ, HasDerivAt s (1 - cos u) u := fun u =>
        (hasDerivAt_id u).sub (hasDerivAt_sin u)
      have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
        (fun u _ => (hds u).continuousAt.continuousWithinAt)
        (fun u _ => (hds u).hasDerivWithinAt)
        (fun u _ => by linarith [Real.cos_le_one u]) (mem_Ici.mpr le_rfl) ht ht
      simp only [s, sin_zero, sub_zero] at this; linarith
    have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (fun t _ => (hdf t).continuousAt.continuousWithinAt)
      (fun t _ => (hdf t).hasDerivWithinAt)
      (fun t ht => by linarith [hsin_le t (interior_subset ht)]) (mem_Ici.mpr le_rfl) hx hx
    simp only [f, cos_zero] at this; linarith
  have hsin3 : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 ≤ sin x := fun x hx => by
    let f : ℝ → ℝ := fun t => sin t - (t - t ^ 3 / 6)
    have hdf : ∀ t : ℝ, HasDerivAt f (cos t - (1 - t ^ 2 / 2)) t := fun t =>
      ((hasDerivAt_sin t).sub ((hasDerivAt_id t).sub
        ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring)
    have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (fun t _ => (hdf t).continuousAt.continuousWithinAt)
      (fun t _ => (hdf t).hasDerivWithinAt)
      (fun t ht => by linarith [hcos2 t (interior_subset ht)]) (mem_Ici.mpr le_rfl) hx hx
    simp only [f, sin_zero] at this; linarith
  have hcos4 : ∀ x : ℝ, 0 ≤ x → cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := fun x hx => by
    let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t
    have hdf : ∀ t : ℝ, HasDerivAt f (sin t - (t - t ^ 3 / 6)) t := fun t =>
      ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_cos t)).congr_deriv (by ring)
    have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (fun t _ => (hdf t).continuousAt.continuousWithinAt)
      (fun t _ => (hdf t).hasDerivWithinAt)
      (fun t ht => by linarith [hsin3 t (interior_subset ht)]) (mem_Ici.mpr le_rfl) hx hx
    simp only [f, cos_zero] at this; linarith
  have hsin5 : ∀ x : ℝ, 0 ≤ x → sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := fun x hx => by
    let f : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t
    have hdf : ∀ t : ℝ, HasDerivAt f ((1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t) t := fun t =>
      ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (hasDerivAt_sin t)).congr_deriv (by ring)
    have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (fun t _ => (hdf t).continuousAt.continuousWithinAt)
      (fun t _ => (hdf t).hasDerivWithinAt)
      (fun t ht => by linarith [hcos4 t (interior_subset ht)]) (mem_Ici.mpr le_rfl) hx hx
    simp only [f, sin_zero] at this; linarith
  have hp6 : sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  refine ⟨?_, ?_⟩
  · by_contra hle
    have hx : Real.pi / 6 ≤ 3.1415 / 6 := by linarith
    have hub := hsin5 (Real.pi / 6) (by positivity)
    rw [hp6] at hub
    let p5 : ℝ → ℝ := fun t => t - t ^ 3 / 6 + t ^ 5 / 120
    have hm : p5 (Real.pi / 6) ≤ p5 (3.1415 / 6) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
        (fun t _ => (by fun_prop : Continuous p5).continuousAt.continuousWithinAt)
        (fun t _ => ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv
          (show _ = 1 - t ^ 2 / 2 + t ^ 4 / 24 by ring)).hasDerivWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          have h1 : t ^ 2 ≤ 1 := by nlinarith [ht'.1, ht'.2]
          have h2 : 0 ≤ t ^ 4 := by positivity
          linarith)
        ⟨by positivity, by linarith⟩ ⟨by norm_num, by norm_num⟩ hx
    have hval : p5 (3.1415 / 6) < 1 / 2 := by simp only [p5]; norm_num
    dsimp only [p5] at hm hval; linarith
  · by_contra hge
    have hx : (3.15 / 6 : ℝ) ≤ Real.pi / 6 := by linarith
    have h1 := hsin3 (3.15 / 6) (by norm_num)
    have h2 : (1 / 2 : ℝ) < 3.15 / 6 - (3.15 / 6) ^ 3 / 6 := by norm_num
    have h3 : sin (3.15 / 6) ≤ sin (Real.pi / 6) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
        (by linarith [pi_pos]) hx
    rw [hp6] at h3; linarith

private lemma log_two_bounds_elem : (1 / 2 : ℝ) < log 2 ∧ log 2 < 3 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have : exp (1 / 2) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← exp_nat_mul]; norm_num; linarith [exp_one_lt]
    nlinarith [exp_pos (1 / 2)]
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have : (2 : ℝ) ^ 4 < exp (3 / 4) ^ 4 := by
      rw [← exp_nat_mul]
      have he3 : exp ((4 : ℕ) * (3 / 4 : ℝ)) = exp 1 ^ 3 := by
        rw [← exp_nat_mul]; congr 1; norm_num
      rw [he3]
      have h3 : (2.7 : ℝ) ^ 3 < exp 1 ^ 3 :=
        pow_lt_pow_left₀ exp_one_gt (by norm_num) (by norm_num)
      linarith [show (2 : ℝ) ^ 4 < (2.7 : ℝ) ^ 3 by norm_num]
    by_contra hle
    have := pow_le_pow_left₀ (exp_pos _).le (le_of_not_gt hle) 4; linarith

private lemma stdNormalCDF_bounds (h : ℝ) : 0 ≤ stdNormalCDF h ∧ stdNormalCDF h ≤ 1 := by
  let _ : IsProbabilityMeasure (gaussianReal 0 1) := inferInstance
  refine ⟨measureReal_nonneg, ?_⟩
  exact (measureReal_mono (Set.subset_univ (Iic h))).trans_eq (real_univ_one _)

private lemma continuous_stdNormalCDF : Continuous stdNormalCDF := by
  have hwd : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hpdf_eq : ∀ h : ℝ, stdNormalCDF h = ∫ x in Iic h, gaussianPDFReal 0 1 x := by
    intro h
    rw [stdNormalCDF, Measure.real, hwd, withDensity_apply _ measurableSet_Iic]
    have hint : IntegrableOn (gaussianPDFReal 0 1) (Iic h) volume :=
      (integrable_gaussianPDFReal 0 1).integrableOn
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => gaussianPDFReal_nonneg 0 1 x)
      hint.aestronglyMeasurable]
    rfl
  refine Metric.continuous_iff.mpr fun a ε hε => ⟨ε, hε, fun b hab => ?_⟩
  have hlip : ∀ u v : ℝ, u ≤ v → stdNormalCDF v - stdNormalCDF u ≤ v - u := by
    intro u v huv
    rw [hpdf_eq v, hpdf_eq u]
    have hi_g := integrable_gaussianPDFReal 0 1
    have hsplit : Iic v = Iic u ∪ Ioc u v := (Iic_union_Ioc_eq_Iic huv).symm
    have hdisj : Disjoint (Iic u) (Ioc u v) := Iic_disjoint_Ioc le_rfl
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hi_g.integrableOn hi_g.integrableOn,
      add_sub_cancel_left]
    have hle1 : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ 1 := by
      intro x
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      have hexp : exp (-x ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      have hpi : 1 ≤ sqrt (2 * Real.pi) :=
        one_le_sqrt.mpr (by linarith [pi_bounds_elem.1])
      have hinv : (sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
      nlinarith [exp_pos (-x ^ 2 / 2)]
    calc ∫ x in Ioc u v, gaussianPDFReal 0 1 x
        ≤ ∫ _x in Ioc u v, (1 : ℝ) := setIntegral_mono_on hi_g.integrableOn
            (integrableOn_const (by simp)) measurableSet_Ioc (fun x _ => hle1 x)
      _ = v - u := by simp [volume_real_Ioc_of_le huv]
  have hmono : ∀ u v : ℝ, u ≤ v → stdNormalCDF u ≤ stdNormalCDF v := fun u v huv =>
    measureReal_mono (Set.Iic_subset_Iic.mpr huv)
  rw [Real.dist_eq] at hab ⊢
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono a b h))]
    exact (hlip a b h).trans_lt (by linarith [(le_abs_self (b - a))])
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono b a h)), neg_sub]
    exact (hlip b a h).trans_lt (by rw [abs_sub_comm] at hab; linarith [le_abs_self (a - b)])

private lemma householder_inv_norm_integral {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∫ M, stdNormalCDF (1 / eNorm (vertexOfSubset Finset.univ (Fintype.card_fin n) M)) ^ m
      ∂gMeas n n =
    sqrt (2 * (n : ℝ) / Real.pi) *
      ∫ h in Ioi (0 : ℝ), exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ m := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn : 0 < sqrt (n : ℝ) := sqrt_pos.mpr hnpos
  let u1 : Fin n → ℝ := fun _ => 1 / sqrt (n : ℝ)
  have hu1 : normSq u1 = 1 := by
    simp only [normSq, u1, one_div, inv_pow, sq_sqrt hnpos.le, sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hnpos.ne'
  let k₀ : Fin n := ⟨0, hn⟩
  obtain ⟨Q, hQ, _, hQu1⟩ := exists_orthMatrix_row_eq k₀ hu1
  have hQ1 : Q.mulVec (fun _ => (1 : ℝ)) = sqrt (n : ℝ) • Pi.single k₀ (1 : ℝ) := by
    have : (fun _ : Fin n => (1 : ℝ)) = sqrt (n : ℝ) • u1 := by ext k; simp [u1, hsn.ne']
    rw [this, Matrix.mulVec_smul, hQu1]
  let Lmap : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) :=
    fun W i k => ∑ j : Fin n, Q.transpose i j * W j k
  have hmpL := measurePreserving_leftOrth (isOrthMatrix_transpose hQ)
  let F : (Fin n → Fin n → ℝ) → ℝ := fun M =>
    stdNormalCDF (1 / eNorm (vertexOfSubset Finset.univ (Fintype.card_fin n) M)) ^ m
  have hF_meas : Measurable F := by
    refine (continuous_stdNormalCDF.measurable.comp ?_).pow_const m
    refine measurable_const.div (Real.continuous_sqrt.measurable.comp ?_)
    exact Finset.measurable_sum _ fun k _ =>
      ((measurable_pi_apply k).comp
        (measurable_vertexOfSubset Finset.univ (Fintype.card_fin n))).pow_const 2
  have hintL : ∫ M, F M ∂gMeas n n =
      ∫ W, F (Lmap W) ∂gMeas n n := by
    conv_lhs => rw [← hmpL.map_eq]
    exact integral_map hmpL.aemeasurable hF_meas.aestronglyMeasurable
  change ∫ M, F M ∂gMeas n n = _; rw [hintL]
  let unitCof : (Fin n → Fin n → ℝ) → (Fin n → ℝ) := fun W =>
    (1 / eNorm (tailCofactor W)) • tailCofactor W
  have hae_eq : ∀ᵐ W ∂gMeas n n,
      F (Lmap W) = stdNormalCDF (|dot (unitCof W) (W k₀)| / sqrt (n : ℝ)) ^ m := by
    filter_upwards [ae_hyperplaneGP n n] with W hgpW
    let Un : Finset (Fin n) := Finset.univ
    have hliW : LinearIndependent ℝ (fun i : Un => W i.1) := hgpW Finset.univ (by simp)
    have hli_tail : LinearIndependent ℝ (fun i : {i : Fin n // i ≠ k₀} => W i.1) :=
      Fintype.linearIndependent_iff.mpr fun a ha i => by
        let b : Un → ℝ := fun j =>
          if hj : j.1 ≠ k₀ then a ⟨j.1, hj⟩ else 0
        let emb : {i : Fin n // i ≠ k₀} → Un := fun r => ⟨r.1, Finset.mem_univ r.1⟩
        have hb : ∑ j : Un, b j • W j.1 = 0 := by
          rw [← ha]; symm
          refine Fintype.sum_of_injective emb
            (fun r₁ r₂ h => Subtype.ext (congr_arg (Subtype.val : Un → Fin n) h)) _ _
            (fun j hj => by
              have hjk : j.1 = k₀ := Classical.not_not.mp fun h => hj ⟨⟨j.1, h⟩, rfl⟩
              have h0 : b j = 0 := dif_neg (not_not.mpr hjk)
              rw [h0, zero_smul])
            (fun r => by
              have hr : b (emb r) = a ⟨r.1, r.2⟩ := dif_pos r.2
              rw [hr])
        have := Fintype.linearIndependent_iff.mp hliW b hb ⟨i.1, Finset.mem_univ _⟩
        simpa [b, i.2] using this
    have hcof_ne : tailCofactor W ≠ 0 := tailCofactor_ne_zero hn hli_tail
    have hcof_norm : 0 < eNorm (tailCofactor W) :=
      sqrt_pos.mpr (lt_of_le_of_ne (euclidNormSq_nonneg _)
        (fun h => hcof_ne (dot_self_eq_zero.mp (euclidNormSq_eq_dot _ ▸ h.symm))))
    have hZ_ne : dot (unitCof W) (W k₀) ≠ 0 := by
      simp only [unitCof, dot_smul_left, tailCofactor_dot hn]
      refine mul_ne_zero (one_div_ne_zero hcof_norm.ne') ?_
      have hupd : Matrix.updateRow (Matrix.of W) k₀ (W k₀) = Matrix.of W := by
        ext i j; by_cases hi : i = k₀ <;> simp [Matrix.updateRow_apply, hi]
      rw [hupd]
      intro h0
      rcases Matrix.exists_vecMul_eq_zero_iff.mpr h0 with ⟨a, ha0, ham⟩
      apply ha0; ext i
      refine Fintype.linearIndependent_iff.mp hliW (fun r => a r.1) ?_ ⟨i, Finset.mem_univ i⟩
      ext k
      have hk : ∑ j : Fin n, a j * W j k = 0 := by
        simpa [Matrix.vecMul, dotProduct] using congr_fun ham k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; rw [← hk]
      exact Fintype.sum_equiv
        { toFun := fun r : Un => r.1
          invFun := fun j => ⟨j, Finset.mem_univ j⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ (fun _ => rfl)
    let Z : ℝ := dot (unitCof W) (W k₀)
    let v : Fin n → ℝ := (sqrt (n : ℝ) / Z) • unitCof W
    have hWv : (Matrix.of W).mulVec v = sqrt (n : ℝ) • Pi.single k₀ (1 : ℝ) := by
      ext i
      change dot (W i) v = _; rw [dot_comm, dot_smul_left]
      by_cases hi : i = k₀
      · subst hi; change sqrt (n : ℝ) / Z * Z = _
        rw [div_mul_cancel₀ _ hZ_ne]; simp
      · simp only [unitCof, dot_smul_left, tailCofactor_orth hn W hi, mul_zero,
          Pi.smul_apply, Pi.single_apply, hi, ↓reduceIte, smul_eq_mul]
    have hLv : ∀ i ∈ (Finset.univ : Finset (Fin n)), dot v (Lmap W i) = 1 := by
      intro i _
      have hmat : (Matrix.of (Lmap W)).mulVec v = fun _ => 1 := by
        have hmul : Matrix.of (Lmap W) = Q.transpose * Matrix.of W := rfl
        rw [hmul, ← Matrix.mulVec_mulVec, hWv, ← hQ1, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
      rw [dot_comm]; exact congr_fun hmat i
    have hliL : LinearIndependent ℝ (fun i : (Finset.univ : Finset (Fin n)) => Lmap W i.1) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      let a' : Fin n → ℝ := fun r => a ⟨r, Finset.mem_univ r⟩
      have h1 : (Matrix.of W).vecMul (Q.mulVec a') = 0 := by
        ext k
        have hk := congr_fun ha k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Lmap, Matrix.transpose_apply,
          Pi.zero_apply] at hk
        simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Matrix.mulVec, Pi.zero_apply]
        have hk' : ∑ r : Fin n, a' r * ∑ j : Fin n, Q j r * W j k = 0 := by
          rw [← hk]
          exact Fintype.sum_equiv
            { toFun := fun r => ⟨r, Finset.mem_univ r⟩
              invFun := fun r => r.1
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl } _ _ (fun _ => rfl)
        rw [← hk']
        simp_rw [sum_mul, mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      have hQa : Q.mulVec a' = 0 := funext fun r =>
        Fintype.linearIndependent_iff.mp hliW (fun j => (Q.mulVec a') j.1)
          (funext fun k => by
            have hk := congr_fun h1 k
            simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at hk
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; rw [← hk]
            exact Fintype.sum_equiv
              { toFun := fun s => s.1
                invFun := fun s => ⟨s, Finset.mem_univ s⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl } _ _ (fun _ => rfl))
          ⟨r, Finset.mem_univ r⟩
      have hback : a' = Q.transpose.mulVec (Q.mulVec a') := by
        rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
      rw [hQa, Matrix.mulVec_zero] at hback; exact congr_fun hback i.1
    have hv_eq : v = vertexOfSubset Finset.univ (Fintype.card_fin n) (Lmap W) :=
      (vertexOfSubset_spec (Fintype.card_fin n) hliL).2 v hLv
    have hunit : eNorm (unitCof W) = 1 := by
      have hsq : normSq (unitCof W) = 1 := by
        simp only [normSq, unitCof, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
        change (1 / eNorm (tailCofactor W)) ^ 2 * normSq (tailCofactor W) = 1
        rw [one_div, inv_pow, euclidNorm_sq, inv_mul_cancel₀
            (by have := sq_pos_of_pos hcof_norm; rw [euclidNorm_sq] at this; exact this.ne')]
      simp [eNorm, hsq]
    have hv_norm : 1 / eNorm v = |Z| / sqrt (n : ℝ) := by
      have hvn : eNorm v = sqrt (n : ℝ) / |Z| := by
        have hsq : normSq v = (sqrt (n : ℝ) / Z) ^ 2 * normSq (unitCof W) := by
          simp only [normSq, v, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
        have hu1' : normSq (unitCof W) = 1 := by rw [← euclidNorm_sq, hunit, one_pow]
        rw [hu1', mul_one] at hsq
        rw [eNorm, hsq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hsn]
      rw [hvn, one_div_div]
    change stdNormalCDF (1 / eNorm (vertexOfSubset _ _ (Lmap W))) ^ m = _
    rw [← hv_eq, hv_norm]
  rw [integral_congr_ae hae_eq]
  let rest := {i : Fin n // i ≠ k₀}
  let eSplit : ((Fin n → ℝ) × (rest → Fin n → ℝ)) ≃ᵐ (Fin n → Fin n → ℝ) :=
    { toFun := fun p i => if hi : i = k₀ then p.1 else p.2 ⟨i, hi⟩
      invFun := fun W => (W k₀, fun i => W i.1)
      left_inv := fun ⟨y, r⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi])
      right_inv := fun W => funext fun i => by by_cases hi : i = k₀ <;> simp [hi]
      measurable_toFun := measurable_pi_lambda _ fun i => by
        change Measurable fun p : (Fin n → ℝ) × (rest → Fin n → ℝ) =>
          if h : i = k₀ then p.1 else p.2 ⟨i, h⟩
        by_cases hi : i = k₀
        · simp_rw [dif_pos hi]; exact measurable_fst
        · simp_rw [dif_neg hi]; exact (measurable_pi_apply (⟨i, hi⟩ : rest)).comp measurable_snd
      measurable_invFun := Measurable.prod (measurable_pi_apply k₀)
        (measurable_pi_lambda _ fun i => measurable_pi_apply i.1) }
  let μrest : Measure (rest → Fin n → ℝ) := Measure.pi fun _ : rest => gaussVec n
  have _ := isProb_gaussVec n
  have hmpS : MeasurePreserving eSplit ((gaussVec n).prod μrest)
      (gMeas n n) := by
    refine ⟨eSplit.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply eSplit.measurable (MeasurableSet.univ_pi hs)]
    have hpre : eSplit ⁻¹' Set.univ.pi s = s k₀ ×ˢ Set.univ.pi (fun i : rest => s i.1) := by
      ext ⟨y, r⟩
      simp only [mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, eSplit,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun h => ⟨by simpa using h k₀, fun ⟨i, hi⟩ => by simpa [hi] using h i⟩,
        fun ⟨h0, hr⟩ i => by
          by_cases hi : i = k₀
          · subst hi; simpa using h0
          · simpa [hi] using hr ⟨i, hi⟩⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    change gaussVec n (s k₀) * ∏ i : rest, gaussVec n (s i.1) =
      ∏ i : Fin n, gaussVec n (s i)
    rw [← mul_prod_erase Finset.univ (fun i => gaussVec n (s i)) (Finset.mem_univ k₀)]
    congr 1; symm; rw [← prod_coe_sort (Finset.univ.erase k₀)]
    exact Fintype.prod_equiv
      { toFun := fun i => ⟨i.1, (mem_erase.mp i.2).1⟩
        invFun := fun i => ⟨i.1, mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ (fun _ => rfl)
  let G : (Fin n → Fin n → ℝ) → ℝ := fun W =>
    stdNormalCDF (|dot (unitCof W) (W k₀)| / sqrt (n : ℝ)) ^ m
  have hG_meas : Measurable G := by
    have hcof_m : Measurable (tailCofactor (n := n)) := measurable_pi_lambda _ fun k => by
      simp only [tailCofactor, Matrix.det_apply']
      refine Finset.measurable_sum _ fun σ _ =>
        measurable_const.mul (Finset.measurable_prod _ fun i _ => ?_)
      by_cases hi0 : (σ i).1 = 0
      · simp only [Matrix.of_apply, hi0, ↓reduceIte]; exact measurable_const
      · simp only [Matrix.of_apply, hi0, ↓reduceIte]
        exact (measurable_pi_apply i).comp (measurable_pi_apply (σ i))
    have huc_m : Measurable unitCof := measurable_pi_lambda _ fun k =>
      (measurable_const.div (Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp hcof_m).pow_const 2))).mul
        ((measurable_pi_apply k).comp hcof_m)
    refine (continuous_stdNormalCDF.measurable.comp ?_).pow_const m
    refine (continuous_abs.measurable.comp ?_).div measurable_const
    exact Finset.measurable_sum _ fun k _ =>
      ((measurable_pi_apply k).comp huc_m).mul
        ((measurable_pi_apply k).comp (measurable_pi_apply k₀))
  have hG_int : Integrable (G ∘ eSplit) ((gaussVec n).prod μrest) := by
    refine Integrable.of_bound (hG_meas.comp eSplit.measurable).aestronglyMeasurable 1
      (Eventually.of_forall fun p => ?_)
    have hb := stdNormalCDF_bounds (|dot (unitCof (eSplit p)) (eSplit p k₀)| / sqrt (n : ℝ))
    change ‖stdNormalCDF _ ^ m‖ ≤ 1; rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hb.1 m)]
    exact pow_le_one₀ hb.1 hb.2
  change ∫ W, G W ∂gMeas n n = _
  let target1D : ℝ := ∫ z : ℝ, stdNormalCDF (|z| / sqrt (n : ℝ)) ^ m ∂gaussianReal 0 1
  have hae_r : ∀ᵐ r ∂μrest, (∫ y, G (eSplit (y, r)) ∂gaussVec n) = target1D := by
    have hae_li : ∀ᵐ r ∂μrest, tailCofactor (eSplit (0, r)) ≠ 0 := by
      have hcof_m0 : Measurable (fun r : rest → Fin n → ℝ => tailCofactor (eSplit (0, r))) :=
        measurable_pi_lambda _ fun k => by
          simp only [tailCofactor, Matrix.det_apply']
          refine Finset.measurable_sum _ fun σ _ =>
            measurable_const.mul (Finset.measurable_prod _ fun i _ => ?_)
          by_cases hi0 : (σ i).1 = 0
          · simp only [Matrix.of_apply, hi0, ↓reduceIte]; exact measurable_const
          · have hik : σ i ≠ k₀ := fun h => hi0 (congr_arg Fin.val h)
            simp only [Matrix.of_apply, hi0, ↓reduceIte, eSplit, MeasurableEquiv.coe_mk,
              Equiv.coe_fn_mk, hik, ↓reduceDIte]
            exact (measurable_pi_apply i).comp (measurable_pi_apply (⟨σ i, hik⟩ : rest))
      have hbad_m : MeasurableSet {r : rest → Fin n → ℝ | tailCofactor (eSplit (0, r)) = 0} :=
        (measurableSet_singleton 0).preimage hcof_m0
      have hmp_snd : MeasurePreserving (fun W : Fin n → Fin n → ℝ => fun i : rest => W i.1)
          (gMeas n n) μrest :=
        (MeasureTheory.measurePreserving_snd (μ := gaussVec n) (ν := μrest)).comp hmpS.symm
      rw [ae_iff]
      have hset : {r : rest → Fin n → ℝ | ¬ tailCofactor (eSplit (0, r)) ≠ 0} =
          {r | tailCofactor (eSplit (0, r)) = 0} := by ext r; simp
      rw [hset, ← hmp_snd.measure_preimage hbad_m.nullMeasurableSet]
      refine measure_mono_null (fun W hW => ?_) (ae_iff.mp (ae_hyperplaneGP n n))
      intro hgpW
      have hli_tail : LinearIndependent ℝ (fun i : rest => W i.1) :=
        Fintype.linearIndependent_iff.mpr fun a ha i => by
          let Un : Finset (Fin n) := Finset.univ
          let b : Un → ℝ := fun j =>
            if hj : j.1 ≠ k₀ then a ⟨j.1, hj⟩ else 0
          let emb : rest → Un := fun r => ⟨r.1, Finset.mem_univ r.1⟩
          have hb : ∑ j : Un, b j • W j.1 = 0 := by
            rw [← ha]; symm
            refine Fintype.sum_of_injective emb
              (fun r₁ r₂ h => Subtype.ext (congr_arg (Subtype.val : Un → Fin n) h)) _ _
              (fun j hj => by
                have hjk : j.1 = k₀ := Classical.not_not.mp fun h => hj ⟨⟨j.1, h⟩, rfl⟩
                have h0 : b j = 0 := dif_neg (not_not.mpr hjk)
                rw [h0, zero_smul])
              (fun r => by
                have hr : b (emb r) = a ⟨r.1, r.2⟩ := dif_pos r.2
                rw [hr])
          simpa [b, i.2] using Fintype.linearIndependent_iff.mp (hgpW Finset.univ (by simp)) b hb
              ⟨i.1, Finset.mem_univ _⟩
      have heq_cof : tailCofactor (eSplit (0, fun i : rest => W i.1)) = tailCofactor W := by
        ext k; simp only [tailCofactor]; congr 1; ext i j
        by_cases hi0 : i.1 = 0
        · simp [hi0]
        · have hik : i ≠ k₀ := fun h => hi0 (congr_arg Fin.val h)
          simp [hi0, eSplit, hik]
      exact tailCofactor_ne_zero hn hli_tail (heq_cof ▸ hW)
    filter_upwards [hae_li] with r hr
    have hcof_indep : ∀ y : Fin n → ℝ,
        tailCofactor (eSplit (y, r)) = tailCofactor (eSplit (0, r)) := by
      intro y; ext k; simp only [tailCofactor]; congr 1; ext i j
      by_cases hi0 : i.1 = 0
      · simp [hi0]
      · have hik : i ≠ k₀ := fun h => hi0 (congr_arg Fin.val h)
        simp [hi0, eSplit, hik]
    let u : Fin n → ℝ := unitCof (eSplit (0, r))
    have hu : normSq u = 1 := by
      have hpos : 0 < normSq (tailCofactor (eSplit (0, r))) :=
        lt_of_le_of_ne (euclidNormSq_nonneg _)
          (fun h => hr (dot_self_eq_zero.mp (euclidNormSq_eq_dot _ ▸ h.symm)))
      simp only [normSq, u, unitCof, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
      change (1 / eNorm (tailCofactor (eSplit (0, r)))) ^ 2 *
        normSq (tailCofactor (eSplit (0, r))) = 1
      rw [one_div, inv_pow, euclidNorm_sq, inv_mul_cancel₀ hpos.ne']
    have hfn : ∀ y : Fin n → ℝ,
        G (eSplit (y, r)) = stdNormalCDF (|dot u y| / sqrt (n : ℝ)) ^ m := by
      intro y
      have huc : unitCof (eSplit (y, r)) = u := by simp [unitCof, u, hcof_indep y]
      have hy0 : eSplit (y, r) k₀ = y := by simp [eSplit]
      simp [G, huc, hy0]
    simp_rw [hfn]
    have h1d : Measurable (fun z : ℝ => stdNormalCDF (|z| / sqrt (n : ℝ)) ^ m) :=
      (continuous_stdNormalCDF.measurable.comp
        ((continuous_abs.measurable).div measurable_const)).pow_const m
    have hdot_m : Measurable (fun y : Fin n → ℝ => dot u y) :=
      Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
    rw [← integral_map hdot_m.aemeasurable h1d.aestronglyMeasurable, map_dot_stdGaussianVec hn hu]
  have hprod_eq : ∫ W, G W ∂gMeas n n = target1D := by
    rw [← hmpS.integral_comp eSplit.measurableEmbedding]
    exact (integral_prod_symm (G ∘ eSplit) hG_int).trans
      ((integral_congr_ae hae_r).trans (by rw [integral_const, real_univ_one _, one_smul]))
  rw [hprod_eq]; simp only [target1D]
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  have hpdf : ∀ z : ℝ, (gaussianPDF 0 1 z).toReal • (stdNormalCDF (|z| / sqrt (n : ℝ)) ^ m) =
      (sqrt (2 * Real.pi))⁻¹ *
        (exp (-z ^ 2 / 2) * stdNormalCDF (|z| / sqrt (n : ℝ)) ^ m) := by
    intro z
    simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity), mul_assoc]
  simp_rw [hpdf, integral_const_mul]
  let g : ℝ → ℝ := fun z => exp (-z ^ 2 / 2) * stdNormalCDF (|z| / sqrt (n : ℝ)) ^ m
  have hg_int : Integrable g volume := by
    refine ((integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).mono' ?_
      (Eventually.of_forall fun z => ?_))
    · exact ((continuous_exp.comp (by fun_prop)).mul
        ((continuous_stdNormalCDF.comp (continuous_abs.div_const _)).pow m)).aestronglyMeasurable
    · have hb := stdNormalCDF_bounds (|z| / sqrt (n : ℝ))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg hb.1 m))]
      have heq : -z ^ 2 / 2 = -(1 / 2) * z ^ 2 := by ring
      rw [heq]; exact mul_le_of_le_one_right (exp_pos _).le (pow_le_one₀ hb.1 hb.2)
  have hsymm : ∫ z : ℝ, g z = 2 * ∫ z in Ioi (0 : ℝ), g z := by
    have hsplit : ∫ z : ℝ, g z = (∫ z in Iic (0 : ℝ), g z) + (∫ z in Ioi (0 : ℝ), g z) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hg_int.integrableOn hg_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    have hneg : ∫ z in Iic (0 : ℝ), g z = ∫ z in Ioi (0 : ℝ), g z := by
      have hn0 := integral_comp_neg_Ioi (0 : ℝ) g
      simp only [neg_zero] at hn0; rw [← hn0]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ => by simp [g]
    linarith
  change (sqrt (2 * Real.pi))⁻¹ * ∫ z : ℝ, g z = _; rw [hsymm]
  have hchg : ∫ z in Ioi (0 : ℝ), g z = sqrt (n : ℝ) *
        ∫ h in Ioi (0 : ℝ), exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ m := by
    have hsmul := MeasureTheory.integral_comp_mul_left_Ioi g (0 : ℝ) hsn
    simp only [mul_zero, smul_eq_mul] at hsmul
    have h1 : ∫ h in Ioi (0 : ℝ), g (sqrt (n : ℝ) * h) =
        ∫ h in Ioi (0 : ℝ), exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ m := by
      refine setIntegral_congr_fun measurableSet_Ioi fun h hh => ?_
      have hpos : 0 < h := hh
      simp only [g, abs_of_pos (mul_pos hsn hpos), mul_div_cancel_left₀ h hsn.ne', mul_pow,
        sq_sqrt hnpos.le]
      congr 2; ring
    rw [← h1, hsmul, ← mul_assoc, mul_inv_cancel₀ hsn.ne', one_mul]
  rw [hchg]
  have hconst : (sqrt (2 * Real.pi))⁻¹ * (2 * sqrt (n : ℝ)) =
      sqrt (2 * (n : ℝ) / Real.pi) := by
    have hpi : 0 < Real.pi := pi_pos
    rw [sqrt_div (by positivity), sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs2 : 0 < sqrt 2 := sqrt_pos.mpr (by norm_num)
    have hsp : 0 < sqrt Real.pi := sqrt_pos.mpr hpi
    field_simp [hs2.ne', hsp.ne']; rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← mul_assoc, ← hconst]; ring

private lemma expected_vertexCount_eq_aux {n N : ℕ} (hn : 1 ≤ n) (_hN : n ≤ N) :
    ∫ X, (vertexCount X : ℝ) ∂gMeas n N =
      (Nat.choose N n : ℝ) * sqrt (2 * (n : ℝ) / Real.pi) * ∫ h in Ioi (0 : ℝ),
          exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (N - n) := by
  let _ := isProb_gaussVec n
  let _ := isProb_gMeas n N
  let S := (Finset.univ : Finset (Fin N)).powersetCard n
  let EV (I : Finset (Fin N)) (hI : I.card = n) : Set (Fin N → Fin n → ℝ) :=
    {X | LinearIndependent ℝ (fun i : I => X i.1) ∧
      ∀ j : Fin N, j ∉ I → dot (vertexOfSubset I hI X) (X j) ≤ 1}
  have hae_decomp : ∀ᵐ X ∂gMeas n N, (vertexCount X : ℝ) =
        ∑ I : S, (EV I.1 (mem_powersetCard.mp I.2).2).indicator (fun _ => (1 : ℝ)) X := by
    filter_upwards [ae_polytopeGP n N] with X hgp
    have hfin := (finite_and_vertexCount_le_choose hgp).1
    let _ : Fintype (polytopeVertices (hPoly X)) := hfin.fintype
    have := Classical.decEq (Fin N)
    let decE : DecidablePred (fun I : S =>
      X ∈ EV I.1 (mem_powersetCard.mp I.2).2) := Classical.decPred _
    let good : Finset S := @Finset.filter S _ decE Finset.univ
    have hmg : ∀ I : S, I ∈ good ↔ X ∈ EV I.1 (mem_powersetCard.mp I.2).2 := fun I => by
      have hf := @mem_filter S (fun J => X ∈ EV J.1 (mem_powersetCard.mp J.2).2)
        decE Finset.univ I
      exact hf.trans (and_iff_right (Finset.mem_univ I))
    have hsum : (∑ I : S, (EV I.1 (mem_powersetCard.mp I.2).2).indicator
        (fun _ => (1 : ℝ)) X) = (good.card : ℝ) := by
      have ht : ∀ I : S, (EV I.1 (mem_powersetCard.mp I.2).2).indicator
          (fun _ => (1 : ℝ)) X = @ite ℝ (X ∈ EV I.1 (mem_powersetCard.mp I.2).2)
          (decE I) 1 0 := fun I => by
        by_cases hx : X ∈ EV I.1 (mem_powersetCard.mp I.2).2
        · rw [Set.indicator_of_mem hx, @if_pos _ (decE I) hx]
        · rw [Set.indicator_of_notMem hx, @if_neg _ (decE I) hx]
      simp_rw [ht]; rw [@Finset.sum_boole S ℝ _ _ decE Finset.univ]
    rw [hsum]
    have hvc : vertexCount X = Fintype.card (polytopeVertices (hPoly X)) :=
      Nat.card_eq_fintype_card
    rw [hvc]; norm_cast; rw [← Finset.card_univ]
    refine Finset.card_bij (fun v _ => ⟨activeSet X v.1, mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ((isPolytopeVertex_iff_activeSet_card hgp v.1).mp v.2).2⟩⟩)
      (fun v _ => (hmg _).mpr (by
        have hvC := ((isPolytopeVertex_iff_activeSet_card hgp v.1).mp v.2).2
        have hli := hgp.1 _ hvC.le
        have hveq := (vertexOfSubset_spec hvC hli).2 v.1 (fun i hi => mem_activeSet.mp hi)
        exact ⟨hli, fun j _ => hveq ▸ v.2.1 j⟩))
      (fun u _ v _ heq => Subtype.ext
        (activeSet_injective_on_vertices hgp u.2 v.2 (congr_arg Subtype.val heq)))
      (fun I hIg => by
        have hIc := (mem_powersetCard.mp I.2).2
        have hx : X ∈ EV I.1 hIc := (hmg I).mp hIg
        let v := vertexOfSubset I.1 hIc X
        have hvI := (vertexOfSubset_spec hIc hx.1).1
        have hact : activeSet X v = I.1 :=
          (eq_of_subset_of_card_le (fun i hi => mem_activeSet.mpr (hvI i hi))
            (hIc.symm ▸ hgp.2.1 v)).symm
        exact ⟨⟨v, (isPolytopeVertex_iff_activeSet_card hgp v).mpr
          ⟨fun i => if hi : i ∈ I.1 then (hvI i hi).le else hx.2 i hi, hact.symm ▸ hIc⟩⟩,
          Finset.mem_univ _, Subtype.ext hact⟩)
  have hprob_I : ∀ (I : Finset (Fin N)) (hI : I.card = n),
      ∫ X, (EV I hI).indicator (fun _ => (1 : ℝ)) X ∂gMeas n N =
        sqrt (2 * (n : ℝ) / Real.pi) * ∫ h in Ioi (0 : ℝ),
            exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (N - n) := by
    intro I hI
    let eI : Fin n ≃ I := (equivFinOfCardEq hI).symm
    have hcompl_c : (Finset.univ \ I).card = N - n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
        Fintype.card_fin, hI]
    let eC : Fin (N - n) ≃ (Finset.univ \ I : Finset (Fin N)) :=
      (equivFinOfCardEq hcompl_c).symm
    let _ := isProb_gMeas n n
    let _ := isProb_gMeas n (N - n)
    let eAll : ((Fin n → Fin n → ℝ) × (Fin (N - n) → Fin n → ℝ)) ≃ᵐ (Fin N → Fin n → ℝ) :=
      { toFun := fun p j =>
          if hj : j ∈ I then p.1 (eI.symm ⟨j, hj⟩)
          else p.2 (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)
        invFun := fun X => (fun r => X (eI r).1, fun s => X (eC s).1)
        left_inv := fun ⟨A, B⟩ => Prod.ext
          (funext fun r => by simp [(eI r).2])
          (funext fun s => by
            have hs : (eC s).1 ∉ I := (Finset.mem_sdiff.mp (eC s).2).2
            simp [hs])
        right_inv := fun X => funext fun j => by by_cases hj : j ∈ I <;> simp [hj]
        measurable_toFun := measurable_pi_lambda _ fun j => by
          change Measurable fun p : (Fin n → Fin n → ℝ) × (Fin (N - n) → Fin n → ℝ) =>
            if h : j ∈ I then p.1 (eI.symm ⟨j, h⟩)
            else p.2 (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, h⟩⟩)
          by_cases hj : j ∈ I
          · simp_rw [dif_pos hj]; exact (measurable_pi_apply (eI.symm ⟨j, hj⟩)).comp measurable_fst
          · simp_rw [dif_neg hj]
            exact (measurable_pi_apply
              (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)).comp measurable_snd
        measurable_invFun := Measurable.prod
          (measurable_pi_lambda _ fun r => measurable_pi_apply (eI r).1)
          (measurable_pi_lambda _ fun s => measurable_pi_apply (eC s).1) }
    have hmpA : MeasurePreserving eAll
        ((gMeas n n).prod (gMeas n (N - n)))
        (gMeas n N) := by
      refine ⟨eAll.measurable, ?_⟩
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply eAll.measurable (MeasurableSet.univ_pi hs)]
      have hpre : eAll ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun r => s (eI r).1) ×ˢ Set.univ.pi (fun t => s (eC t).1) := by
        ext ⟨A, B⟩
        simp only [mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, eAll,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        refine ⟨fun h => ⟨fun r => by simpa [(eI r).2] using h (eI r).1, fun t => by
            have ht : (eC t).1 ∉ I := (Finset.mem_sdiff.mp (eC t).2).2
            simpa [ht] using h (eC t).1⟩,
          fun ⟨h1, h2⟩ j => by
            by_cases hj : j ∈ I
            · simpa [hj] using h1 (eI.symm ⟨j, hj⟩)
            · simpa [hj] using h2 (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)⟩
      rw [hpre, Measure.prod_prod, gaussianHalfspace_eq_pi, gaussianHalfspace_eq_pi,
        Measure.pi_pi, Measure.pi_pi]
      have h1 : (∏ r : Fin n, gaussVec n (s (eI r).1)) = ∏ j ∈ I, gaussVec n (s j) := by
        rw [← prod_coe_sort I]; exact Fintype.prod_equiv eI _ _ (fun _ => rfl)
      have h2 : (∏ t : Fin (N - n), gaussVec n (s (eC t).1)) =
          ∏ j ∈ Finset.univ \ I, gaussVec n (s j) := by
        rw [← prod_coe_sort (Finset.univ \ I)]
        exact Fintype.prod_equiv eC _ _ (fun _ => rfl)
      rw [h1, h2, ← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ I)]
      rfl
    let vA : (Fin n → Fin n → ℝ) → (Fin n → ℝ) := vertexOfSubset Finset.univ (Fintype.card_fin n)
    let goodP : Set ((Fin n → Fin n → ℝ) × (Fin (N - n) → Fin n → ℝ)) :=
      {p | ∀ t : Fin (N - n), dot (vA p.1) (p.2 t) ≤ 1}
    have hgoodP_m : MeasurableSet goodP := by
      have : goodP = ⋂ t : Fin (N - n), {p | dot (vA p.1) (p.2 t) ≤ 1} := by ext p; simp [goodP]
      rw [this]
      refine MeasurableSet.iInter fun t => measurableSet_le ?_ measurable_const
      exact Finset.measurable_sum _ fun k _ =>
        ((measurable_pi_apply k).comp
          ((measurable_vertexOfSubset Finset.univ (Fintype.card_fin n)).comp measurable_fst)).mul
        ((measurable_pi_apply k).comp ((measurable_pi_apply t).comp measurable_snd))
    have hint_eq : ∫ X, (EV I hI).indicator (fun _ => (1 : ℝ)) X ∂gMeas n N =
        ∫ p, goodP.indicator (fun _ => (1 : ℝ)) p
          ∂(gMeas n n).prod (gMeas n (N - n)) := by
      rw [← hmpA.integral_comp eAll.measurableEmbedding]
      refine integral_congr_ae ?_
      have haeA : ∀ᵐ p ∂(gMeas n n).prod (gMeas n (N - n)),
          HyperplaneGP p.1 :=
        (MeasureTheory.measurePreserving_fst (μ := gMeas n n)
          (ν := gMeas n (N - n))).quasiMeasurePreserving.ae
          (ae_hyperplaneGP n n)
      filter_upwards [haeA] with ⟨A, B⟩ hgpA
      let Un : Finset (Fin n) := Finset.univ
      have hli : LinearIndependent ℝ (fun r : Un => A r.1) := hgpA Finset.univ (by simp)
      have hliI : LinearIndependent ℝ (fun i : I => eAll (A, B) i.1) :=
        Fintype.linearIndependent_iff.mpr fun a ha i => by
          let b : Un → ℝ := fun r => a (eI r.1)
          have hb : ∑ r : Un, b r • A r.1 = 0 := by
            rw [← ha]; symm
            exact Fintype.sum_equiv
              { toFun := fun i => ⟨eI.symm i, Finset.mem_univ _⟩
                invFun := fun r => eI r.1
                left_inv := fun i => eI.apply_symm_apply i
                right_inv := fun r => Subtype.ext (eI.symm_apply_apply r.1) }
              _ _ (fun j => by simp [b, eAll, j.2])
          simpa [b] using Fintype.linearIndependent_iff.mp hli b hb ⟨eI.symm i, Finset.mem_univ _⟩
      have hveq : vertexOfSubset I hI (eAll (A, B)) = vA A := by
        have hA_spec := (vertexOfSubset_spec (Fintype.card_fin n) hli).1
        refine ((vertexOfSubset_spec hI hliI).2 (vA A) fun i hi => ?_).symm
        have : eAll (A, B) i = A (eI.symm ⟨i, hi⟩) := by simp [eAll, hi]
        rw [this]; exact hA_spec _ (Finset.mem_univ _)
      have hiff : eAll (A, B) ∈ EV I hI ↔ (A, B) ∈ goodP := by
        refine ⟨fun ⟨_, h⟩ t => ?_, fun h => ⟨hliI, fun j hj => ?_⟩⟩
        · have ht : (eC t).1 ∉ I := (Finset.mem_sdiff.mp (eC t).2).2
          have h1 := h (eC t).1 ht; rw [hveq] at h1
          have h2 : eAll (A, B) (eC t).1 = B t := by simp [eAll, ht]
          rwa [h2] at h1
        · rw [hveq]
          have h1 := h (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)
          have h2 : eAll (A, B) j =
              B (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩) := by simp [eAll, hj]
          rwa [h2]
      by_cases hp : (A, B) ∈ goodP
      · simp [hp, hiff.mpr hp]
      · have hnp : eAll (A, B) ∉ EV I hI := fun h => hp (hiff.mp h)
        simp [hp, hnp]
    rw [hint_eq, integral_prod _ ((integrable_const (1 : ℝ)).indicator hgoodP_m)]
    have hinner : ∀ᵐ A ∂gMeas n n,
        (∫ B, goodP.indicator (fun _ => (1 : ℝ)) (A, B) ∂gMeas n (N - n)) =
          stdNormalCDF (1 / eNorm (vA A)) ^ (N - n) := by
      filter_upwards [ae_hyperplaneGP n n] with A hgpA
      have hli := hgpA Finset.univ (by simp)
      have hv_ne : vA A ≠ 0 := by
        intro h0
        have := (vertexOfSubset_spec (Fintype.card_fin n) hli).1 ⟨0, hn⟩ (Finset.mem_univ _)
        change dot (vA A) (A ⟨0, hn⟩) = 1 at this; rw [h0, dot_zero_left] at this; norm_num at this
      have hvn : 0 < eNorm (vA A) := sqrt_pos.mpr (lt_of_le_of_ne (euclidNormSq_nonneg _)
          (fun h => hv_ne (dot_self_eq_zero.mp (euclidNormSq_eq_dot _ ▸ h.symm))))
      let u : Fin n → ℝ := (1 / eNorm (vA A)) • vA A
      have hu : normSq u = 1 := by
        simp only [normSq, u, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
        change (1 / eNorm (vA A)) ^ 2 * normSq (vA A) = 1
        rw [one_div, inv_pow, euclidNorm_sq, inv_mul_cancel₀
            (by have := sq_pos_of_pos hvn; rw [euclidNorm_sq] at this; exact this.ne')]
      let sA : Set (Fin n → ℝ) := {x | dot u x ≤ 1 / eNorm (vA A)}
      have hset : {B : Fin (N - n) → Fin n → ℝ | (A, B) ∈ goodP} =
          Set.univ.pi (fun _ : Fin (N - n) => sA) := by
        ext B; simp only [goodP, Set.mem_pi, Set.mem_univ, forall_const, sA, u, dot_smul_left]
        refine forall_congr' fun t =>
          ⟨fun h => by simpa [one_div] using mul_le_mul_of_nonneg_left h (by positivity),
           fun h => by
             have := mul_le_mul_of_nonneg_left h hvn.le
             field_simp [hvn.ne'] at this; linarith⟩
      have hmeasB : MeasurableSet {B | (A, B) ∈ goodP} :=
        hgoodP_m.preimage (measurable_const.prodMk measurable_id)
      have hind : (fun B => goodP.indicator (fun _ => (1 : ℝ)) (A, B)) =
          {B | (A, B) ∈ goodP}.indicator (fun _ => (1 : ℝ)) := by
        ext B; by_cases h : (A, B) ∈ goodP <;> simp [h]
      rw [hind, integral_indicator_const _ hmeasB, smul_eq_mul, mul_one, Measure.real, hset,
        gaussianHalfspace_eq_pi, Measure.pi_pi, prob_dot_le_eq_stdNormalCDF hn hu,
        prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (stdNormalCDF_bounds _).1,
        ENNReal.toReal_ofReal (pow_nonneg (stdNormalCDF_bounds _).1 _)]
    rw [integral_congr_ae hinner, householder_inv_norm_integral hn (N - n)]
  have hEV_int : ∀ (I : Finset (Fin N)) (hI : I.card = n),
      Integrable ((EV I hI).indicator (fun _ => (1 : ℝ))) (gMeas n N) := by
    intro I hI
    let EV' : Set (Fin N → Fin n → ℝ) :=
      {X | ∀ j : Fin N, j ∉ I → dot (vertexOfSubset I hI X) (X j) ≤ 1}
    have hm' : MeasurableSet EV' := by
      have : EV' = ⋂ j ∈ Finset.univ \ I, {X | dot (vertexOfSubset I hI X) (X j) ≤ 1} := by
        ext X; simp [EV']
      rw [this]
      exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le
        (Finset.measurable_sum _ fun k _ =>
          ((measurable_pi_apply k).comp (measurable_vertexOfSubset I hI)).mul
            ((measurable_pi_apply k).comp (measurable_pi_apply j))) measurable_const
    refine ((integrable_const (1 : ℝ)).indicator hm').congr ?_
    filter_upwards [ae_hyperplaneGP n N] with X hgp
    have hiff : X ∈ EV' ↔ X ∈ EV I hI := ⟨fun h => ⟨hgp I hI.le, h⟩, And.right⟩
    by_cases hx : X ∈ EV'
    · simp [hx, hiff.mp hx]
    · have hnx : X ∉ EV I hI := fun h => hx (hiff.mpr h)
      simp [hx, hnx]
  rw [integral_congr_ae hae_decomp,
    integral_finsetSum _ fun I _ => hEV_int I.1 (mem_powersetCard.mp I.2).2]
  have hsum_eq : (∑ I : S, ∫ X, (EV I.1 (mem_powersetCard.mp I.2).2).indicator
      (fun _ => (1 : ℝ)) X ∂gMeas n N) =
      (S.card : ℝ) * (sqrt (2 * (n : ℝ) / Real.pi) * ∫ h in Ioi (0 : ℝ),
          exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (N - n)) := by
    simp_rw [hprob_I]; simp
  rw [hsum_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_assoc]

private lemma isPolytopeVertex_orth {n N : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) (X : Fin N → Fin n → ℝ) (v : Fin n → ℝ) :
    IsPolytopeVertex (hPoly (fun i => U.mulVec (X i))) (U.mulVec v) ↔
      IsPolytopeVertex (hPoly X) v := by
  have hmem : ∀ z : Fin n → ℝ, U.mulVec z ∈ hPoly (fun i => U.mulVec (X i)) ↔
      z ∈ hPoly X := fun z =>
    forall_congr' fun i => by rw [isOrthMatrix_dot hU]
  have hinj : Function.Injective U.mulVec := (orthLinearEquiv hU).injective
  have hsurj : Function.Surjective U.mulVec := (orthLinearEquiv hU).surjective
  refine ⟨fun ⟨hv, hext⟩ => ⟨(hmem v).mp hv, fun x hx y hy t ht0 ht1 hc => ?_⟩,
    fun ⟨hv, hext⟩ => ⟨(hmem v).mpr hv, fun x hx y hy t ht0 ht1 hc => ?_⟩⟩
  · have hc' : t • U.mulVec x + (1 - t) • U.mulVec y = U.mulVec v := by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, hc]
    rcases hext _ ((hmem x).mpr hx) _ ((hmem y).mpr hy) t ht0 ht1 hc' with ⟨h1, h2⟩
    exact ⟨hinj h1, hinj h2⟩
  · obtain ⟨x', rfl⟩ := hsurj x; obtain ⟨y', rfl⟩ := hsurj y
    have hc' : t • x' + (1 - t) • y' = v := hinj (by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hc])
    rcases hext x' ((hmem x').mp hx) y' ((hmem y').mp hy) t ht0 ht1 hc' with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

private lemma isPolytopeEdge_orth {n N : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) (X : Fin N → Fin n → ℝ) (u v : Fin n → ℝ) :
    IsPolytopeEdge (hPoly (fun i => U.mulVec (X i))) (U.mulVec u) (U.mulVec v) ↔
      IsPolytopeEdge (hPoly X) u v := by
  have hinj : Function.Injective U.mulVec := (orthLinearEquiv hU).injective
  have hsurj : Function.Surjective U.mulVec := (orthLinearEquiv hU).surjective
  have hseg : ∀ z : Fin n → ℝ, U.mulVec z ∈ segment ℝ (U.mulVec u) (U.mulVec v) ↔
      z ∈ segment ℝ u v := fun z => by
    refine ⟨fun ⟨a, b, ha, hb, hab, hc⟩ => ⟨a, b, ha, hb, hab, hinj (by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hc])⟩,
      fun ⟨a, b, ha, hb, hab, hc⟩ => ⟨a, b, ha, hb, hab, by
        rw [← hc, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]⟩⟩
  have hmem : ∀ z : Fin n → ℝ, U.mulVec z ∈ hPoly (fun i => U.mulVec (X i)) ↔
      z ∈ hPoly X := fun z =>
    forall_congr' fun i => by rw [isOrthMatrix_dot hU]
  refine ⟨fun ⟨hu, hv, huv, hext⟩ =>
      ⟨(isPolytopeVertex_orth hU X u).mp hu, (isPolytopeVertex_orth hU X v).mp hv,
       fun h => huv (congr_arg U.mulVec h), fun x hx y hy t ht0 ht1 hc => ?_⟩,
    fun ⟨hu, hv, huv, hext⟩ =>
      ⟨(isPolytopeVertex_orth hU X u).mpr hu, (isPolytopeVertex_orth hU X v).mpr hv,
       fun h => huv (hinj h), fun x hx y hy t ht0 ht1 hc => ?_⟩⟩
  · have hc' : t • U.mulVec x + (1 - t) • U.mulVec y ∈ segment ℝ (U.mulVec u) (U.mulVec v) := by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]; exact (hseg _).mpr hc
    rcases hext _ ((hmem x).mpr hx) _ ((hmem y).mpr hy) t ht0 ht1 hc' with ⟨h1, h2⟩
    exact ⟨(hseg x).mp h1, (hseg y).mp h2⟩
  · obtain ⟨x', rfl⟩ := hsurj x; obtain ⟨y', rfl⟩ := hsurj y
    have hc' : t • x' + (1 - t) • y' ∈ segment ℝ u v := (hseg _).mp (by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; exact hc)
    rcases hext x' ((hmem x').mp hx) y' ((hmem y').mp hy) t ht0 ht1 hc' with ⟨h1, h2⟩
    exact ⟨(hseg x').mpr h1, (hseg y').mpr h2⟩

private lemma integrable_of_ae_le_const {n N : ℕ} {f : (Fin N → Fin n → ℝ) → ℕ} (C : ℕ)
    (hmeas : AEStronglyMeasurable (fun X => (f X : ℝ)) (gMeas n N))
    (hle : ∀ᵐ X ∂gMeas n N, f X ≤ C) :
    Integrable (fun X => (f X : ℝ)) (gMeas n N) := by
  let _ := isProb_gMeas n N
  refine Integrable.of_bound hmeas (C : ℝ) ?_
  filter_upwards [hle] with X hX
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hX

private lemma mp_integrable_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Integrable g ν) : Integrable (g ∘ f) μ := by
  have hae : AEStronglyMeasurable g (Measure.map f μ) := hf.map_eq.symm ▸ hg.aestronglyMeasurable
  rw [← hf.map_eq] at hg; exact (integrable_map_measure hae hf.aemeasurable).mp hg

private lemma mp_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Integrable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hae : AEStronglyMeasurable g (Measure.map f μ) := hf.map_eq.symm ▸ hg.aestronglyMeasurable
  rw [← hf.map_eq, integral_map hf.aemeasurable hae]

private lemma sum_ind_eq_card {ι α : Type*} [Fintype ι] (s : ι → Set α) (x : α)
    (d : DecidablePred (fun i : ι => x ∈ s i)) :
    (∑ i : ι, (s i).indicator (fun _ => (1 : ℝ)) x) =
      ((@Finset.filter ι (fun i => x ∈ s i) d Finset.univ).card : ℝ) := by
  have ht : ∀ i : ι, (s i).indicator (fun _ => (1 : ℝ)) x =
      @ite ℝ (x ∈ s i) (d i) 1 0 := fun i => by
    by_cases hx : x ∈ s i
    · rw [Set.indicator_of_mem hx, @if_pos _ (d i) hx]
    · rw [Set.indicator_of_notMem hx, @if_neg _ (d i) hx]
  simp_rw [ht]
  rw [@Finset.sum_boole ι ℝ _ (fun i => x ∈ s i) d Finset.univ]

private lemma measurableSet_vertexFeasible {n N : ℕ} (I : Finset (Fin N)) (hI : I.card = n) :
    MeasurableSet {X : Fin N → Fin n → ℝ |
      ∀ j : Fin N, j ∉ I → dot (vertexOfSubset I hI X) (X j) ≤ 1} := by
  have heq : {X : Fin N → Fin n → ℝ | ∀ j : Fin N, j ∉ I → dot (vertexOfSubset I hI X) (X j) ≤ 1} =
      ⋂ j ∈ Finset.univ \ I, {X | dot (vertexOfSubset I hI X) (X j) ≤ 1} := by
    ext X; simp
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le
    (Finset.measurable_sum _ fun l _ =>
      ((measurable_pi_apply l).comp (measurable_vertexOfSubset I hI)).mul
        ((measurable_pi_apply l).comp (measurable_pi_apply j))) measurable_const

private lemma integrable_vertexPred {n N : ℕ} {P : (Fin n → ℝ) → Prop}
    (hP : MeasurableSet {v : Fin n → ℝ | P v}) :
    Integrable (fun X : Fin N → Fin n → ℝ =>
      (Nat.card {v : Fin n → ℝ | IsPolytopeVertex (hPoly X) v ∧ P v} : ℝ))
      (gMeas n N) := by
  let S := (Finset.univ : Finset (Fin N)).powersetCard n
  let ev (I : S) : Set (Fin N → Fin n → ℝ) :=
    let hIc := (mem_powersetCard.mp I.2).2
    {X | (∀ j ∉ I.1, dot (vertexOfSubset I.1 hIc X) (X j) ≤ 1) ∧ P (vertexOfSubset I.1 hIc X)}
  have hfn_m : Measurable (fun X => ∑ I : S, (ev I).indicator (fun _ => (1 : ℝ)) X) :=
    Finset.measurable_sum _ fun I _ => measurable_const.indicator
      ((measurableSet_vertexFeasible I.1 _).inter (hP.preimage (measurable_vertexOfSubset I.1 _)))
  refine integrable_of_ae_le_const (Nat.choose N n) (hfn_m.aestronglyMeasurable.congr ?_)
    ((ae_polytopeGP n N).mono fun X hgp =>
      (Nat.card_mono (finite_and_vertexCount_le_choose hgp).1 fun _ h => h.1).trans
        (finite_and_vertexCount_le_choose hgp).2)
  filter_upwards [ae_polytopeGP n N] with X hgp
  have := Classical.decEq (Fin N)
  let Vset := {v : Fin n → ℝ | IsPolytopeVertex (hPoly X) v ∧ P v}
  let _ : Fintype Vset := ((finite_and_vertexCount_le_choose hgp).1.subset fun _ h => h.1).fintype
  let decI : DecidablePred (fun I : S => X ∈ ev I) := Classical.decPred _
  let good : Finset S := @Finset.filter S (fun I => X ∈ ev I) decI Finset.univ
  have hmem_g : ∀ I : S, I ∈ good ↔ X ∈ ev I := fun I => by
    simp [good, @mem_filter S _ decI]
  have h1 : (∑ I : S, (ev I).indicator (fun _ => (1 : ℝ)) X) = (good.card : ℝ) :=
    sum_ind_eq_card ev X decI
  rw [h1, show Nat.card Vset = Fintype.card Vset from Nat.card_eq_fintype_card]
  norm_cast; symm; rw [← Finset.card_univ]
  refine Finset.card_bij (fun v _ => ⟨activeSet X v.1, mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ((isPolytopeVertex_iff_activeSet_card hgp v.1).mp v.2.1).2⟩⟩)
    (fun v _ => (hmem_g _).mpr (by
      have hc := ((isPolytopeVertex_iff_activeSet_card hgp v.1).mp v.2.1).2
      have he := (vertexOfSubset_spec hc (hgp.1 _ hc.le)).2 v.1 (fun i hi => mem_activeSet.mp hi)
      exact ⟨fun j _ => he ▸ v.2.1.1 j, he ▸ v.2.2⟩))
    (fun u _ v _ h => Subtype.ext
      (activeSet_injective_on_vertices hgp u.2.1 v.2.1 (congr_arg Subtype.val h)))
    (fun I hIg => by
      have hIc := (mem_powersetCard.mp I.2).2
      rcases (hmem_g I).mp hIg with ⟨hfeas, hPv⟩
      let v := vertexOfSubset I.1 hIc X
      have hvI := (vertexOfSubset_spec hIc (hgp.1 I.1 hIc.le)).1
      have hact : activeSet X v = I.1 :=
        (eq_of_subset_of_card_le (fun i hi => mem_activeSet.mpr (hvI i hi))
          (hIc.symm ▸ hgp.2.1 v)).symm
      exact ⟨⟨v, (isPolytopeVertex_iff_activeSet_card hgp v).mpr
        ⟨fun i => if hi : i ∈ I.1 then (hvI i hi).le else hfeas i hi, hact.symm ▸ hIc⟩, hPv⟩,
        Finset.mem_univ _, Subtype.ext hact⟩)

private lemma integrable_vertexCount (n N : ℕ) :
    Integrable (fun X : Fin N → Fin n → ℝ => (vertexCount X : ℝ))
      (gMeas n N) := by
  simpa [vertexCount, polytopeVertices] using
    integrable_vertexPred (n := n) (N := N) (P := fun _ => True) MeasurableSet.univ

private lemma integrable_edgePred {n N : ℕ} (hn : 2 ≤ n) {Q : (Fin n → ℝ) × (Fin n → ℝ) → Prop}
    (hQ : MeasurableSet {q : (Fin n → ℝ) × (Fin n → ℝ) | Q q})
    (hirr : ∀ v : Fin n → ℝ, ¬ Q (v, v)) :
    Integrable (fun X : Fin N → Fin n → ℝ =>
      (Nat.card {q : (Fin n → ℝ) × (Fin n → ℝ) |
        IsPolytopeEdge (hPoly X) q.1 q.2 ∧ Q q} : ℝ))
      (gMeas n N) := by
  let S := (Finset.univ : Finset (Fin N)).powersetCard n
  let Pset := (S ×ˢ S).filter fun p => (p.1 ∩ p.2).card = n - 1
  let ev (p : Pset) : Set (Fin N → Fin n → ℝ) :=
    let hI := (mem_powersetCard.mp (Finset.mem_product.mp (mem_filter.mp p.2).1).1).2
    let hJ := (mem_powersetCard.mp (Finset.mem_product.mp (mem_filter.mp p.2).1).2).2
    {X | (∀ k ∉ p.1.1, dot (vertexOfSubset p.1.1 hI X) (X k) ≤ 1) ∧
         (∀ k ∉ p.1.2, dot (vertexOfSubset p.1.2 hJ X) (X k) ≤ 1) ∧
         Q (vertexOfSubset p.1.1 hI X, vertexOfSubset p.1.2 hJ X)}
  have hfn_m : Measurable (fun X => ∑ p : Pset, (ev p).indicator (fun _ => (1 : ℝ)) X) :=
    Finset.measurable_sum _ fun p _ => measurable_const.indicator
      ((measurableSet_vertexFeasible p.1.1 _).inter ((measurableSet_vertexFeasible p.1.2 _).inter
          (hQ.preimage ((measurable_vertexOfSubset p.1.1 _).prodMk
            (measurable_vertexOfSubset p.1.2 _)))))
  refine integrable_of_ae_le_const (Nat.choose N n * Nat.choose N n)
    (hfn_m.aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [ae_polytopeGP n N] with X hgp
    have := Classical.decEq (Fin N)
    let Eset := {q : (Fin n → ℝ) × (Fin n → ℝ) | IsPolytopeEdge (hPoly X) q.1 q.2 ∧ Q q}
    have hfV := (finite_and_vertexCount_le_choose hgp).1
    let _ : Fintype Eset := ((hfV.prod hfV).subset fun q hq => ⟨hq.1.1, hq.1.2.1⟩).fintype
    let decP : DecidablePred (fun p : Pset => X ∈ ev p) := Classical.decPred _
    let good : Finset Pset := @Finset.filter Pset (fun p => X ∈ ev p) decP Finset.univ
    have hmem_g : ∀ p : Pset, p ∈ good ↔ X ∈ ev p := fun p => by
      simp [good, @mem_filter Pset _ decP]
    have h1 : (∑ p : Pset, (ev p).indicator (fun _ => (1 : ℝ)) X) = (good.card : ℝ) :=
      sum_ind_eq_card ev X decP
    rw [h1, show Nat.card Eset = Fintype.card Eset from Nat.card_eq_fintype_card]
    norm_cast; symm; rw [← Finset.card_univ]
    refine Finset.card_bij (fun q _ => ⟨(activeSet X q.1.1, activeSet X q.1.2),
        mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨Finset.subset_univ _,
            ((isPolytopeVertex_iff_activeSet_card hgp _).mp q.2.1.1).2⟩,
           mem_powersetCard.mpr ⟨Finset.subset_univ _,
            ((isPolytopeVertex_iff_activeSet_card hgp _).mp q.2.1.2.1).2⟩⟩,
          ((isPolytopeEdge_iff_activeSet_inter (by omega) hgp q.2.1.1 q.2.1.2.1).mp q.2.1).2⟩⟩)
      (fun q _ => (hmem_g _).mpr (by
        have hc1 := ((isPolytopeVertex_iff_activeSet_card hgp _).mp q.2.1.1).2
        have hc2 := ((isPolytopeVertex_iff_activeSet_card hgp _).mp q.2.1.2.1).2
        have he1 := (vertexOfSubset_spec hc1 (hgp.1 _ hc1.le)).2 q.1.1
          (fun i hi => mem_activeSet.mp hi)
        have he2 := (vertexOfSubset_spec hc2 (hgp.1 _ hc2.le)).2 q.1.2
          (fun i hi => mem_activeSet.mp hi)
        refine ⟨fun k _ => he1 ▸ q.2.1.1.1 k, fun k _ => he2 ▸ q.2.1.2.1.1 k, ?_⟩
        rw [← he1, ← he2]; exact q.2.2))
      (fun q₁ _ q₂ _ h => by
        have h12 := Prod.mk.inj (congr_arg Subtype.val h)
        exact Subtype.ext (Prod.ext (activeSet_injective_on_vertices hgp q₁.2.1.1 q₂.2.1.1 h12.1)
          (activeSet_injective_on_vertices hgp q₁.2.1.2.1 q₂.2.1.2.1 h12.2)))
      (fun p hpg => by
        have hI :=
          (mem_powersetCard.mp (Finset.mem_product.mp (mem_filter.mp p.2).1).1).2
        have hJ :=
          (mem_powersetCard.mp (Finset.mem_product.mp (mem_filter.mp p.2).1).2).2
        have hIJ := (mem_filter.mp p.2).2
        rcases (hmem_g p).mp hpg with ⟨hfI, hfJ, hQuv⟩
        let u := vertexOfSubset p.1.1 hI X; let v := vertexOfSubset p.1.2 hJ X
        have huI := (vertexOfSubset_spec hI (hgp.1 _ hI.le)).1
        have hvJ := (vertexOfSubset_spec hJ (hgp.1 _ hJ.le)).1
        have huA : activeSet X u = p.1.1 :=
          (eq_of_subset_of_card_le (fun k hk => mem_activeSet.mpr (huI k hk))
            (hI.symm ▸ hgp.2.1 u)).symm
        have hvA : activeSet X v = p.1.2 :=
          (eq_of_subset_of_card_le (fun k hk => mem_activeSet.mpr (hvJ k hk))
            (hJ.symm ▸ hgp.2.1 v)).symm
        have huV := (isPolytopeVertex_iff_activeSet_card hgp u).mpr
          ⟨fun k => if hk : k ∈ p.1.1 then (huI k hk).le else hfI k hk, huA.symm ▸ hI⟩
        have hvV := (isPolytopeVertex_iff_activeSet_card hgp v).mpr
          ⟨fun k => if hk : k ∈ p.1.2 then (hvJ k hk).le else hfJ k hk, hvA.symm ▸ hJ⟩
        have huv : u ≠ v := fun h => by
          have hQ' : Q (u, v) := hQuv
          rw [h] at hQ'; exact hirr v hQ'
        exact ⟨⟨(u, v), (isPolytopeEdge_iff_activeSet_inter (by omega) hgp huV hvV).mpr
          ⟨huv, by simp [huA, hvA, hIJ]⟩, hQuv⟩, Finset.mem_univ _,
          Subtype.ext (Prod.ext huA hvA)⟩)
  · filter_upwards [ae_polytopeGP n N] with X hgp
    rcases finite_and_vertexCount_le_choose hgp with ⟨hfV, hvc⟩
    calc Nat.card {q : (Fin n → ℝ) × (Fin n → ℝ) |
            IsPolytopeEdge (hPoly X) q.1 q.2 ∧ Q q}
        ≤ Nat.card (polytopeVertices (hPoly X) ×ˢ
            polytopeVertices (hPoly X) : Set ((Fin n → ℝ) × (Fin n → ℝ))) :=
          Nat.card_mono (hfV.prod hfV) fun q hq => ⟨hq.1.1, hq.1.2.1⟩
      _ = vertexCount X * vertexCount X :=
          (Nat.card_congr (Equiv.Set.prod _ _)).trans (Nat.card_prod _ _)
      _ ≤ Nat.choose N n * Nat.choose N n := Nat.mul_le_mul hvc hvc

private lemma expected_equatorialNegCount_eq {n N : ℕ} (hn : 0 < n) :
    ∫ X, (equatorialNegCount hn X : ℝ) ∂gMeas n N =
      (1 / 2 : ℝ) * ∫ X, (vertexCount X : ℝ) ∂gMeas n N := by
  let _ := isProb_gMeas n N
  let k₀ : Fin n := ⟨0, hn⟩
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun k => if k = k₀ then (-1 : ℝ) else 1
  have hU : IsOrthMatrix U := by
    unfold IsOrthMatrix; ext i j
    simp only [U, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> norm_num
    · simp [hij]
  let posCount : (Fin N → Fin n → ℝ) → ℕ := fun X =>
    Nat.card {v : Fin n → ℝ | IsPolytopeVertex (hPoly X) v ∧ 0 < v k₀}
  have hflip : ∀ X : Fin N → Fin n → ℝ,
      equatorialNegCount hn (fun i => U.mulVec (X i)) = posCount X := by
    intro X
    refine Nat.card_congr
      { toFun := fun v => ⟨U.transpose.mulVec v.1, ?_⟩
        invFun := fun v => ⟨U.mulVec v.1, ?_⟩
        left_inv := fun v => Subtype.ext (by
          dsimp only; rw [Matrix.mulVec_mulVec, isOrthMatrix_mul_transpose hU, Matrix.one_mulVec])
        right_inv := fun v => Subtype.ext (by
          dsimp only; rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]) }
    · have hu : v.1 = U.mulVec (U.transpose.mulVec v.1) := by
        rw [Matrix.mulVec_mulVec, isOrthMatrix_mul_transpose hU, Matrix.one_mulVec]
      have hv1 : IsPolytopeVertex (hPoly X) (U.transpose.mulVec v.1) :=
        (isPolytopeVertex_orth hU X _).mp (hu ▸ v.2.1)
      have hv0 : 0 < (U.transpose.mulVec v.1) k₀ := by
        have h2 : v.1 k₀ < 0 := v.2.2
        have : (U.transpose.mulVec v.1) k₀ = -v.1 k₀ := by
          simp [U, Matrix.diagonal_transpose, Matrix.mulVec_diagonal]
        linarith
      exact ⟨hv1, hv0⟩
    · refine ⟨(isPolytopeVertex_orth hU X v.1).mpr v.2.1, ?_⟩
      have h2 : 0 < v.1 k₀ := v.2.2
      have : (U.mulVec v.1) k₀ = -v.1 k₀ := by simp [U, Matrix.mulVec_diagonal]
      linarith
  have hint_neg : Integrable (fun X => (equatorialNegCount hn X : ℝ))
      (gMeas n N) :=
    integrable_vertexPred (measurableSet_lt (measurable_pi_apply k₀) measurable_const)
  have hmpU := measurePreserving_rowOrth (N := N) hU
  have hint_pos : Integrable (fun X => (posCount X : ℝ)) (gMeas n N) := by
    have : (fun X => (posCount X : ℝ)) =
        (fun X => (equatorialNegCount hn X : ℝ)) ∘ (fun X i => U.mulVec (X i)) := by
      ext X; simp [Function.comp, hflip X]
    rw [this]; exact mp_integrable_comp hmpU hint_neg
  have heq_int : ∫ X, (posCount X : ℝ) ∂gMeas n N =
      ∫ X, (equatorialNegCount hn X : ℝ) ∂gMeas n N := by
    have : ∀ X, (posCount X : ℝ) = (equatorialNegCount hn (fun i => U.mulVec (X i)) : ℝ) :=
      fun X => by simp [hflip X]
    simp_rw [this]; exact mp_integral_comp hmpU hint_neg
  have hae_add : ∀ᵐ X ∂gMeas n N,
      (vertexCount X : ℝ) = (equatorialNegCount hn X : ℝ) + (posCount X : ℝ) := by
    filter_upwards [ae_polytopeGP n N] with X hgp
    have hf := (finite_and_vertexCount_le_choose hgp).1
    have hdisj : Disjoint {v : Fin n → ℝ | IsPolytopeVertex (hPoly X) v ∧ v k₀ < 0}
        {v : Fin n → ℝ | IsPolytopeVertex (hPoly X) v ∧ 0 < v k₀} :=
      Set.disjoint_left.mpr fun v h1 h2 => lt_irrefl 0 (h2.2.trans h1.2)
    have hunion : polytopeVertices (hPoly X) =
        {v | IsPolytopeVertex (hPoly X) v ∧ v k₀ < 0} ∪
        {v | IsPolytopeVertex (hPoly X) v ∧ 0 < v k₀} := by
      ext v
      refine ⟨fun hv => ?_, fun h => h.elim And.left And.left⟩
      have hne := hgp.2.2 v (((isPolytopeVertex_iff_activeSet_card hgp v).mp hv).2) k₀
      exact (lt_or_gt_of_ne hne).elim (fun h => Or.inl ⟨hv, h⟩) (fun h => Or.inr ⟨hv, h⟩)
    have hnat : vertexCount X = equatorialNegCount hn X + posCount X := by
      change Nat.card (polytopeVertices (hPoly X)) =
        Nat.card {v : Fin n → ℝ | IsPolytopeVertex (hPoly X) v ∧ v k₀ < 0} +
        Nat.card {v : Fin n → ℝ | IsPolytopeVertex (hPoly X) v ∧ 0 < v k₀}
      rw [hunion, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
        Set.ncard_union_eq hdisj (hf.subset fun _ h => h.1) (hf.subset fun _ h => h.1)]
    exact_mod_cast hnat
  rw [integral_congr_ae hae_add, integral_add hint_neg hint_pos, heq_int]; ring

private lemma expected_equatorialEdgeCut_sandwich {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    let Eslice := ∫ Y, (vertexCount Y : ℝ) ∂gMeas n N
    let Ecut := ∫ X, (equatorialEdgeCutCount (Nat.succ_pos n) X : ℝ)
      ∂gMeas (n + 1) N
    Ecut ≤ Eslice ∧
      Eslice - (Nat.choose N n : ℝ) * (3 : ℝ) ^ n * (2 / 3 : ℝ) ^ (N - 1) ≤ Ecut := by
  let _ := isProb_gMeas (n + 1) N
  let _ := isProb_gMeas n N
  have hmpT := measurePreserving_tailVec n N
  have hvc_int : Integrable (fun Y : Fin N → Fin n → ℝ => (vertexCount Y : ℝ))
      (gMeas n N) := integrable_vertexCount n N
  have hcut_int : Integrable
      (fun X : Fin N → Fin (n + 1) → ℝ => (equatorialEdgeCutCount (Nat.succ_pos n) X : ℝ))
      (gMeas (n + 1) N) :=
    integrable_edgePred (by omega)
      ((measurableSet_lt ((measurable_pi_apply 0).comp measurable_fst) measurable_const).inter
        (measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_snd)))
      (fun v ⟨h1, h2⟩ => not_lt_of_ge h2 h1)
  have hslice_pull : ∫ Y, (vertexCount Y : ℝ) ∂gMeas n N =
      ∫ X, (vertexCount (fun i => tailVec (X i)) : ℝ) ∂gMeas (n + 1) N :=
    (mp_integral_comp hmpT hvc_int).symm
  have hslice_int : Integrable (fun X : Fin N → Fin (n + 1) → ℝ =>
      (vertexCount (fun i => tailVec (X i)) : ℝ)) (gMeas (n + 1) N) :=
    mp_integrable_comp hmpT hvc_int
  have hae_cmp : ∀ᵐ X ∂gMeas (n + 1) N,
      (equatorialEdgeCutCount (Nat.succ_pos n) X : ℝ) ≤ (vertexCount (fun i => tailVec (X i)) : ℝ) ∧
      (vertexCount (fun i => tailVec (X i)) : ℝ) - (equatorialEdgeCutCount (Nat.succ_pos n) X : ℝ) ≤
        ({Z : Fin N → Fin (n + 1) → ℝ | ¬ Bornology.IsBounded (hPoly Z)}).indicator
          (fun _ => (Nat.choose N n : ℝ)) X := by
    filter_upwards [ae_polytopeGP (n + 1) N,
      hmpT.quasiMeasurePreserving.ae (ae_polytopeGP n N)] with X hgp hgps
    rcases equatorialEdgeCut_le_slice hn hgp hgps with ⟨hle, heq_bdd⟩
    refine ⟨by exact_mod_cast hle, ?_⟩
    by_cases hbdd : Bornology.IsBounded (hPoly X)
    · have : X ∉ {Z : Fin N → Fin (n + 1) → ℝ | ¬ Bornology.IsBounded (hPoly Z)} :=
        fun h => h hbdd
      simp [this, heq_bdd hbdd]
    · have : X ∈ {Z : Fin N → Fin (n + 1) → ℝ | ¬ Bornology.IsBounded (hPoly Z)} := hbdd
      simp only [Set.indicator_of_mem this]
      have hvc_le : (vertexCount (fun i => tailVec (X i)) : ℝ) ≤ (Nat.choose N n : ℝ) := by
        exact_mod_cast (finite_and_vertexCount_le_choose hgps).2
      have hnn : (0 : ℝ) ≤ (equatorialEdgeCutCount (Nat.succ_pos n) X : ℝ) := Nat.cast_nonneg _
      linarith
  refine ⟨?_, ?_⟩
  · rw [hslice_pull]
    exact integral_mono_ae hcut_int hslice_int (hae_cmp.mono fun _ h => h.1)
  · rw [hslice_pull]
    have hunb_m : MeasurableSet
        {Z : Fin N → Fin (n + 1) → ℝ | ¬ Bornology.IsBounded (hPoly Z)} :=
      (isOpen_isBounded_halfspacePolytope (n := n + 1) (by omega) hN).measurableSet.compl
    have hdiff := integral_mono_ae (hslice_int.sub hcut_int)
      ((integrable_const (Nat.choose N n : ℝ)).indicator hunb_m) (hae_cmp.mono fun _ h => h.2)
    have hsub_eq := integral_sub hslice_int hcut_int
    change ∫ X, (vertexCount (fun i => tailVec (X i)) : ℝ) -
      (equatorialEdgeCutCount (Nat.succ_pos n) X : ℝ) ∂gMeas (n + 1) N ≤ _
      at hdiff
    rw [hsub_eq, integral_indicator_const _ hunb_m, smul_eq_mul] at hdiff
    have hub := prob_unbounded_le (n := n + 1) (N := N) (by omega) hN
    have hmul := mul_le_mul_of_nonneg_right hub (Nat.cast_nonneg (Nat.choose N n))
    simp only [Nat.add_sub_cancel] at hmul; linarith

private noncomputable def planeRotMatrix {n : ℕ} (_hn : 2 ≤ n) (θ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.1 = 0 ∧ j.1 = 0 then cos θ
    else if i.1 = 0 ∧ j.1 = 1 then -sin θ
    else if i.1 = 1 ∧ j.1 = 0 then sin θ
    else if i.1 = 1 ∧ j.1 = 1 then cos θ
    else if i = j then 1 else 0

private lemma planeRot_entry_other {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) {i j : Fin n}
    (hi : i.1 ≠ 0 ∧ i.1 ≠ 1) :
    planeRotMatrix hn θ i j = if i = j then 1 else 0 := by
  simp [planeRotMatrix, hi.1, hi.2]

private lemma isOrthMatrix_planeRot {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    IsOrthMatrix (planeRotMatrix hn θ) := by
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, by omega⟩
  have h01 : k0 ≠ k1 := fun h => by have := congr_arg Fin.val h; norm_num at this
  have hpair : ({k0, k1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hmul : ∀ θ₁ θ₂ : ℝ, planeRotMatrix hn θ₁ * planeRotMatrix hn θ₂ =
      planeRotMatrix hn (θ₁ + θ₂) := by
    intro θ₁ θ₂; ext i j
    rw [Matrix.mul_apply]
    by_cases hi0 : i.1 = 0
    · rw [← Finset.sum_subset hpair (fun l _ hl => by
        have hl0 : l.1 ≠ 0 := fun h => hl (mem_insert.mpr (Or.inl (Fin.ext h)))
        have hl1 : l.1 ≠ 1 := fun h => hl (mem_insert.mpr
          (Or.inr (mem_singleton.mpr (Fin.ext h))))
        have hil : i ≠ l := fun h => hl0 (h ▸ hi0)
        simp [planeRotMatrix, hi0, hl0, hl1, hil]), Finset.sum_pair h01]
      by_cases hj0 : j.1 = 0
      · simp [planeRotMatrix, k0, k1, hi0, hj0, cos_add]; ring
      · by_cases hj1 : j.1 = 1
        · simp [planeRotMatrix, k0, k1, hi0, hj1, sin_add]
        · have h0j : k0 ≠ j := fun h => hj0 (h ▸ rfl)
          have h1j : k1 ≠ j := fun h => hj1 (h ▸ rfl)
          have hij : i ≠ j := fun h => hj0 (h ▸ hi0)
          simp [planeRotMatrix, k0, k1, hi0, hj0, hj1, h0j, h1j, hij]
    · by_cases hi1 : i.1 = 1
      · rw [← Finset.sum_subset hpair (fun l _ hl => by
          have hl0 : l.1 ≠ 0 := fun h => hl (mem_insert.mpr (Or.inl (Fin.ext h)))
          have hl1 : l.1 ≠ 1 := fun h => hl (mem_insert.mpr
            (Or.inr (mem_singleton.mpr (Fin.ext h))))
          have hil : i ≠ l := fun h => hl1 (h ▸ hi1)
          simp [planeRotMatrix, hi1, hl0, hl1, hil]), Finset.sum_pair h01]
        by_cases hj0 : j.1 = 0
        · simp [planeRotMatrix, k0, k1, hi1, hj0, sin_add]
        · by_cases hj1 : j.1 = 1
          · simp [planeRotMatrix, k0, k1, hi1, hj1, cos_add]; ring
          · have h0j : k0 ≠ j := fun h => hj0 (h ▸ rfl)
            have h1j : k1 ≠ j := fun h => hj1 (h ▸ rfl)
            have hij : i ≠ j := fun h => hj1 (h ▸ hi1)
            simp [planeRotMatrix, k0, k1, hi1, hj0, hj1, h0j, h1j, hij]
      · simp_rw [planeRot_entry_other hn θ₁ ⟨hi0, hi1⟩]
        rw [Finset.sum_eq_single i (fun l _ hli => by simp [hli.symm])
          (fun h => False.elim (h (Finset.mem_univ i)))]
        simp [planeRot_entry_other hn θ₂ ⟨hi0, hi1⟩, planeRot_entry_other hn (θ₁ + θ₂) ⟨hi0, hi1⟩]
  have htr : (planeRotMatrix hn θ).transpose = planeRotMatrix hn (-θ) := by
    ext i j
    simp only [Matrix.transpose_apply, planeRotMatrix, Matrix.of_apply, cos_neg, sin_neg]
    by_cases hi0 : i.1 = 0 <;> by_cases hi1 : i.1 = 1 <;>
      by_cases hj0 : j.1 = 0 <;> by_cases hj1 : j.1 = 1
    all_goals simp [hi0, hi1, hj0, hj1, eq_comm]
  unfold IsOrthMatrix; rw [htr, hmul, neg_add_cancel]
  ext i j
  simp only [planeRotMatrix, Matrix.of_apply, cos_zero, sin_zero, neg_zero,
    Matrix.one_apply]
  by_cases hi0 : i.1 = 0
  · by_cases hj0 : j.1 = 0
    · simp [hi0, hj0, Fin.ext_iff]
    · by_cases hj1 : j.1 = 1
      · simp [hi0, hj1, Fin.ext_iff]
      · simp [hi0, hj0, hj1, Fin.ext_iff]
  · by_cases hi1 : i.1 = 1
    · by_cases hj1 : j.1 = 1
      · simp [hi1, hj1, Fin.ext_iff]
      · by_cases hj0 : j.1 = 0
        · simp [hi1, hj0, Fin.ext_iff]
        · simp [hi1, hj0, hj1, Fin.ext_iff]
    · simp [hi0, hi1, Fin.ext_iff]

private lemma planeRot_mulVec_coords {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) (x : Fin n → ℝ) :
    let k0 : Fin n := ⟨0, by omega⟩
    let k1 : Fin n := ⟨1, by omega⟩
    (planeRotMatrix hn θ).mulVec x k0 = cos θ * x k0 - sin θ * x k1 ∧
      (planeRotMatrix hn θ).mulVec x k1 = sin θ * x k0 + cos θ * x k1 := by
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, by omega⟩
  have h01 : k0 ≠ k1 := fun h => by have := congr_arg Fin.val h; norm_num at this
  have hpair : ({k0, k1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  refine ⟨?_, ?_⟩
  · change ∑ l : Fin n, planeRotMatrix hn θ k0 l * x l = _
    rw [← Finset.sum_subset hpair (fun l _ hl => by
      have hl0 : l.1 ≠ 0 := fun h => hl (mem_insert.mpr (Or.inl (Fin.ext h)))
      have hl1 : l.1 ≠ 1 := fun h => hl (mem_insert.mpr
        (Or.inr (mem_singleton.mpr (Fin.ext h))))
      have h0l : k0 ≠ l := fun h => hl0 (h ▸ rfl)
      simp [planeRotMatrix, k0, hl0, hl1, h0l]), Finset.sum_pair h01]
    simp [planeRotMatrix, k0, k1]; ring
  · change ∑ l : Fin n, planeRotMatrix hn θ k1 l * x l = _
    rw [← Finset.sum_subset hpair (fun l _ hl => by
      have hl0 : l.1 ≠ 0 := fun h => hl (mem_insert.mpr (Or.inl (Fin.ext h)))
      have hl1 : l.1 ≠ 1 := fun h => hl (mem_insert.mpr
        (Or.inr (mem_singleton.mpr (Fin.ext h))))
      have h1l : k1 ≠ l := fun h => hl1 (h ▸ rfl)
      simp [planeRotMatrix, k1, hl0, hl1, h1l]), Finset.sum_pair h01]
    simp [planeRotMatrix, k0, k1]

private lemma wedge_sector_unique {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 3 ≤ m) (v : Fin n → ℝ)
    (hv : ∀ r : Fin m, cos ((r.1 : ℝ) * (2 * Real.pi / (m : ℝ))) * v ⟨1, by omega⟩ ≠
        sin ((r.1 : ℝ) * (2 * Real.pi / (m : ℝ))) * v ⟨0, by omega⟩) :
    ∃! r : Fin m, InAngularWedge hn m
        ((planeRotMatrix hn (-((r.1 : ℝ) * (2 * Real.pi / (m : ℝ))))).mulVec v) := by
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, by omega⟩
  let α : ℝ := 2 * Real.pi / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hα_pos : 0 < α := div_pos (by linarith [pi_pos]) hm_pos
  have hα_lt_pi : α < Real.pi := by
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp only [α]; rw [div_lt_iff₀ hm_pos]; nlinarith [pi_pos]
  have hsinα : 0 < sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
  let inSector (r : Fin m) (v : Fin n → ℝ) : Prop :=
    InAngularWedge hn m ((planeRotMatrix hn (-((r.1 : ℝ) * α))).mulVec v)
  let rayFree (v : Fin n → ℝ) : Prop :=
    ∀ r : Fin m, cos ((r.1 : ℝ) * α) * v k1 ≠ sin ((r.1 : ℝ) * α) * v k0
  have hsector_unique : ∀ v : Fin n → ℝ, rayFree v → ∃! r : Fin m, inSector r v := by
    intro v hrf
    have hv2 : v k0 ≠ 0 ∨ v k1 ≠ 0 := by
      by_contra h0; simp only [not_or, Classical.not_not] at h0
      exact hrf ⟨0, by omega⟩ (by simp [h0.1, h0.2])
    let rad : ℝ := sqrt (v k0 ^ 2 + v k1 ^ 2)
    have hrad : 0 < rad := sqrt_pos.mpr (by
      rcases hv2 with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v k0), sq_nonneg (v k1)])
    let φ : ℝ := if 0 ≤ v k1 then Real.arccos (v k0 / rad)
      else 2 * Real.pi - Real.arccos (v k0 / rad)
    have hdiv_le : |v k0 / rad| ≤ 1 := by
      rw [abs_div, abs_of_pos hrad, div_le_one hrad]
      rw [← Real.sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by nlinarith [sq_nonneg (v k1)])
    rcases abs_le.mp hdiv_le with ⟨hge1, hle1⟩
    have hcosφ : cos φ = v k0 / rad := by
      by_cases h1 : 0 ≤ v k1
      · simp [φ, h1, Real.cos_arccos hge1 hle1]
      · simp [φ, h1, Real.cos_two_pi_sub, Real.cos_arccos hge1 hle1]
    have hsinφ : sin φ = v k1 / rad := by
      have hsq : sqrt (1 - (v k0 / rad) ^ 2) = |v k1| / rad := by
        have : 1 - (v k0 / rad) ^ 2 = (v k1 / rad) ^ 2 := by
          rw [div_pow, div_pow, sq_sqrt (by positivity)]
          have hne : v k0 ^ 2 + v k1 ^ 2 ≠ 0 := by
            nlinarith [sq_sqrt (show 0 ≤ v k0 ^ 2 + v k1 ^ 2 by positivity)]
          field_simp [hne]; ring
        rw [this, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hrad]
      by_cases h1 : 0 ≤ v k1
      · simp only [φ, h1, ↓reduceIte, Real.sin_arccos, hsq, abs_of_nonneg h1]
      · have hneg : v k1 < 0 := lt_of_not_ge h1
        simp only [φ, h1, ↓reduceIte]
        rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi, zero_mul, one_mul, zero_sub,
          Real.sin_arccos, hsq, abs_of_neg hneg, neg_div, neg_neg]
    have hv0_eq : v k0 = rad * cos φ := by rw [hcosφ, mul_div_cancel₀ _ hrad.ne']
    have hv1_eq : v k1 = rad * sin φ := by rw [hsinφ, mul_div_cancel₀ _ hrad.ne']
    have hφ_range : 0 ≤ φ ∧ φ < 2 * Real.pi := by
      by_cases h1 : 0 ≤ v k1
      · simp only [φ, h1, ↓reduceIte]
        exact ⟨Real.arccos_nonneg _, (Real.arccos_le_pi _).trans_lt (by linarith [pi_pos])⟩
      · have hneg : v k1 < 0 := lt_of_not_ge h1
        have hac_pos : 0 < Real.arccos (v k0 / rad) := by
          by_contra h0
          have heq0 : Real.arccos (v k0 / rad) = 0 :=
            le_antisymm (le_of_not_gt h0) (Real.arccos_nonneg _)
          have hc1 : v k0 / rad = 1 := by rw [← Real.cos_arccos hge1 hle1, heq0, cos_zero]
          have : v k0 = rad := (div_eq_one_iff_eq hrad.ne').mp hc1
          have : v k0 ^ 2 = v k0 ^ 2 + v k1 ^ 2 := by
            calc v k0 ^ 2 = rad ^ 2 := by rw [this]
              _ = v k0 ^ 2 + v k1 ^ 2 := sq_sqrt (by positivity)
          nlinarith [sq_pos_of_ne_zero hneg.ne]
        simp only [φ, h1, ↓reduceIte]
        exact ⟨by linarith [Real.arccos_le_pi (v k0 / rad), pi_pos], by linarith⟩
    have hsec_iff : ∀ r : Fin m, inSector r v ↔ (r.1 : ℝ) * α < φ ∧ φ < ((r.1 : ℝ) + 1) * α := by
      intro r
      have hrc := planeRot_mulVec_coords hn (-((r.1 : ℝ) * α)) v
      let w := (planeRotMatrix hn (-((r.1 : ℝ) * α))).mulVec v
      have hw0 : w k0 = rad * cos (φ - (r.1 : ℝ) * α) := by
        change (planeRotMatrix hn _).mulVec v k0 = _
        rw [hrc.1, hv0_eq, hv1_eq, cos_neg, sin_neg, Real.cos_sub]; ring
      have hw1 : w k1 = rad * sin (φ - (r.1 : ℝ) * α) := by
        change (planeRotMatrix hn _).mulVec v k1 = _
        rw [hrc.2, hv0_eq, hv1_eq, cos_neg, sin_neg, Real.sin_sub]; ring
      have hcond : inSector r v ↔
          0 < sin (φ - (r.1 : ℝ) * α) ∧ 0 < sin (((r.1 : ℝ) + 1) * α - φ) := by
        change (0 < w k1 ∧ cos α * w k1 < sin α * w k0) ↔ _; rw [hw0, hw1]
        have hdiff : sin α * (rad * cos (φ - (r.1 : ℝ) * α)) -
            cos α * (rad * sin (φ - (r.1 : ℝ) * α)) =
            rad * sin (((r.1 : ℝ) + 1) * α - φ) := by
          have : ((r.1 : ℝ) + 1) * α - φ = α - (φ - (r.1 : ℝ) * α) := by ring
          rw [this, Real.sin_sub (x := α) (y := φ - (r.1 : ℝ) * α)]; ring
        refine ⟨fun ⟨h1, h2⟩ => ⟨(mul_pos_iff_of_pos_left hrad).mp h1,
          (mul_pos_iff_of_pos_left hrad).mp (by linarith)⟩,
          fun ⟨h1, h2⟩ => ⟨mul_pos hrad h1, by linarith [mul_pos hrad h2]⟩⟩
      rw [hcond]
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · have hr_lt : (r.1 : ℝ) * α < 2 * Real.pi := by
          have hrm : (r.1 : ℝ) < (m : ℝ) := by exact_mod_cast r.2
          calc (r.1 : ℝ) * α < (m : ℝ) * α := mul_lt_mul_of_pos_right hrm hα_pos
            _ = 2 * Real.pi := mul_div_cancel₀ _ hm_pos.ne'
        have hr1_le : ((r.1 : ℝ) + 1) * α ≤ 2 * Real.pi := by
          have hrm : (r.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast r.2
          calc ((r.1 : ℝ) + 1) * α ≤ (m : ℝ) * α := mul_le_mul_of_nonneg_right hrm hα_pos.le
            _ = 2 * Real.pi := mul_div_cancel₀ _ hm_pos.ne'
        have hgt : (r.1 : ℝ) * α < φ := by
          by_contra hle
          have hd_le : φ - (r.1 : ℝ) * α ≤ 0 := by linarith
          by_cases hge_mp : -Real.pi ≤ φ - (r.1 : ℝ) * α
          · have : sin (φ - (r.1 : ℝ) * α) ≤ 0 := by
              have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(φ - (r.1 : ℝ) * α))
                (by linarith) (by linarith)
              rw [sin_neg] at hnn; linarith
            linarith
          · have hlt_mp : φ - (r.1 : ℝ) * α < -Real.pi := lt_of_not_ge hge_mp
            have he2 : Real.pi < ((r.1 : ℝ) + 1) * α - φ ∧ ((r.1 : ℝ) + 1) * α - φ ≤ 2 * Real.pi :=
              ⟨by linarith, by linarith [hφ_range.1]⟩
            have : sin (((r.1 : ℝ) + 1) * α - φ) ≤ 0 := by
              have hnn := Real.sin_nonneg_of_nonneg_of_le_pi
                (x := ((r.1 : ℝ) + 1) * α - φ - Real.pi) (by linarith) (by linarith)
              have heq : ((r.1 : ℝ) + 1) * α - φ =
                  (((r.1 : ℝ) + 1) * α - φ - Real.pi) + Real.pi := by ring
              rw [heq, Real.sin_add_pi]; linarith
            linarith
        have hlt : φ < ((r.1 : ℝ) + 1) * α := by
          by_contra hge
          have hd_le : ((r.1 : ℝ) + 1) * α - φ ≤ 0 := by linarith
          by_cases hge_mp : -Real.pi ≤ ((r.1 : ℝ) + 1) * α - φ
          · have : sin (((r.1 : ℝ) + 1) * α - φ) ≤ 0 := by
              have hnn := Real.sin_nonneg_of_nonneg_of_le_pi
                (x := -(((r.1 : ℝ) + 1) * α - φ)) (by linarith) (by linarith)
              rw [sin_neg] at hnn; linarith
            linarith
          · have : Real.pi < φ - (r.1 : ℝ) * α ∧ φ - (r.1 : ℝ) * α < 2 * Real.pi :=
              ⟨by linarith, by linarith [hφ_range.2, show 0 ≤ (r.1 : ℝ) * α by positivity]⟩
            have : sin (φ - (r.1 : ℝ) * α) ≤ 0 := by
              have hnn := Real.sin_nonneg_of_nonneg_of_le_pi
                (x := φ - (r.1 : ℝ) * α - Real.pi) (by linarith) (by linarith)
              have heq : φ - (r.1 : ℝ) * α = (φ - (r.1 : ℝ) * α - Real.pi) + Real.pi := by ring
              rw [heq, Real.sin_add_pi]; linarith
            linarith
        exact ⟨hgt, hlt⟩
      · exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
    let r₀ : ℕ := Nat.floor (φ / α)
    have hr₀_lt : r₀ < m := by
      refine (Nat.floor_lt (div_nonneg hφ_range.1 hα_pos.le)).mpr ?_
      rw [div_lt_iff₀ hα_pos]
      have : (m : ℝ) * α = 2 * Real.pi := mul_div_cancel₀ _ hm_pos.ne'
      linarith [hφ_range.2]
    have hr₀_le : (r₀ : ℝ) * α ≤ φ :=
      (le_div_iff₀ hα_pos).mp (Nat.floor_le (div_nonneg hφ_range.1 hα_pos.le))
    have hr₀_ne : (r₀ : ℝ) * α ≠ φ := by
      intro heq
      apply hrf ⟨r₀, hr₀_lt⟩
      rw [hv0_eq, hv1_eq, ← heq]; ring
    have hr₀_up : φ < ((r₀ : ℝ) + 1) * α := (div_lt_iff₀ hα_pos).mp (Nat.lt_floor_add_one _)
    refine ⟨⟨r₀, hr₀_lt⟩, (hsec_iff ⟨r₀, hr₀_lt⟩).mpr ⟨lt_of_le_of_ne hr₀_le hr₀_ne, hr₀_up⟩,
      fun r hr => ?_⟩
    rcases (hsec_iff r).mp hr with ⟨h1, h2⟩
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (r.1 : ℝ) + 1 ≤ (r₀ : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have : (r₀ : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hgt
      nlinarith
  exact hsector_unique v hv

private lemma expected_wedge_eq_and_cut_le {n N : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 3 ≤ m) :
    ∫ X, (wedgeVertexCount hn m X : ℝ) ∂gMeas n N =
      (1 / (m : ℝ)) * ∫ X, (vertexCount X : ℝ) ∂gMeas n N ∧
    ∫ X, (wedgeVertexBoundaryCount hn m X : ℝ) ∂gMeas n N ≤
      ∫ X, (wedgeEdgeCutCount hn m X : ℝ) ∂gMeas n N ∧
    ∫ X, (wedgeEdgeCutCount hn m X : ℝ) ∂gMeas n N ≤
      2 * ∫ Y, (vertexCount Y : ℝ) ∂gMeas (n - 1) N := by
  let _ := isProb_gMeas n N
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, by omega⟩
  let α : ℝ := 2 * Real.pi / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hα_pos : 0 < α := div_pos (by linarith [pi_pos]) hm_pos
  have hα_lt_pi : α < Real.pi := by
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp only [α]; rw [div_lt_iff₀ hm_pos]; nlinarith [pi_pos]
  have hsinα : 0 < sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
  let inSector (r : Fin m) (v : Fin n → ℝ) : Prop :=
    InAngularWedge hn m ((planeRotMatrix hn (-((r.1 : ℝ) * α))).mulVec v)
  let rayFree (v : Fin n → ℝ) : Prop :=
    ∀ r : Fin m, cos ((r.1 : ℝ) * α) * v k1 ≠ sin ((r.1 : ℝ) * α) * v k0
  have hsector_unique : ∀ v : Fin n → ℝ, rayFree v → ∃! r : Fin m, inSector r v :=
    wedge_sector_unique hn hm
  have hrot_count : ∀ (r : Fin m) (X : Fin N → Fin n → ℝ),
      wedgeVertexCount hn m (fun i => (planeRotMatrix hn (-((r.1 : ℝ) * α))).mulVec (X i)) =
        Nat.card {v : Fin n → ℝ | IsPolytopeVertex (hPoly X) v ∧ inSector r v} := by
    intro r X
    let U := planeRotMatrix hn (-((r.1 : ℝ) * α))
    have hU := isOrthMatrix_planeRot hn (-((r.1 : ℝ) * α))
    symm
    refine Nat.card_congr
      { toFun := fun v => ⟨U.mulVec v.1, (isPolytopeVertex_orth hU X v.1).mpr v.2.1, v.2.2⟩
        invFun := fun w => ⟨U.transpose.mulVec w.1, ?_⟩
        left_inv := fun v => Subtype.ext (by
          dsimp only; rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec])
        right_inv := fun w => Subtype.ext (by
          dsimp only; rw [Matrix.mulVec_mulVec, isOrthMatrix_mul_transpose hU, Matrix.one_mulVec]) }
    have hw : U.mulVec (U.transpose.mulVec w.1) = w.1 := by
      rw [Matrix.mulVec_mulVec, isOrthMatrix_mul_transpose hU, Matrix.one_mulVec]
    exact ⟨(isPolytopeVertex_orth hU X _).mp (hw.symm ▸ w.2.1),
      show InAngularWedge hn m (U.mulVec (U.transpose.mulVec w.1)) from hw.symm ▸ w.2.2⟩
  have hae_rayFree : ∀ᵐ X ∂gMeas n N,
      ∀ v : Fin n → ℝ, IsPolytopeVertex (hPoly X) v → rayFree v := by
    have hall : ∀ r : Fin m, ∀ᵐ X ∂gMeas n N,
        ∀ v : Fin n → ℝ, IsPolytopeVertex (hPoly X) v →
          cos ((r.1 : ℝ) * α) * v k1 ≠ sin ((r.1 : ℝ) * α) * v k0 := by
      intro r
      let U := planeRotMatrix hn (-((r.1 : ℝ) * α))
      have hU := isOrthMatrix_planeRot hn (-((r.1 : ℝ) * α))
      have hmp := measurePreserving_rowOrth (N := N) hU
      filter_upwards [hmp.quasiMeasurePreserving.ae (ae_polytopeGP n N)] with X hgp v hv
      have hvU : IsPolytopeVertex (hPoly (fun i => U.mulVec (X i))) (U.mulVec v) :=
        (isPolytopeVertex_orth hU X v).mpr hv
      have hne := hgp.2.2 _ (((isPolytopeVertex_iff_activeSet_card hgp _).mp hvU).2) k1
      have hc := (planeRot_mulVec_coords hn (-((r.1 : ℝ) * α)) v).2
      rw [sin_neg, cos_neg] at hc
      intro heq; apply hne; change (planeRotMatrix hn _).mulVec v k1 = 0
      rw [hc]; linarith
    have hall_and : ∀ᵐ X ∂gMeas n N,
        ∀ r : Fin m, ∀ v : Fin n → ℝ, IsPolytopeVertex (hPoly X) v →
          cos ((r.1 : ℝ) * α) * v k1 ≠ sin ((r.1 : ℝ) * α) * v k0 :=
      eventually_all.mpr hall
    exact hall_and.mono fun X hX v hv r => hX r v hv
  have hmW : MeasurableSet {v : Fin n → ℝ | InAngularWedge hn m v} :=
    (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
      (measurableSet_lt (measurable_const.mul (measurable_pi_apply _))
        (measurable_const.mul (measurable_pi_apply _)))
  have hwvc_int : Integrable (fun X => (wedgeVertexCount hn m X : ℝ))
      (gMeas n N) := integrable_vertexPred hmW
  have hpart1 : ∫ X, (wedgeVertexCount hn m X : ℝ) ∂gMeas n N =
      (1 / (m : ℝ)) * ∫ X, (vertexCount X : ℝ) ∂gMeas n N := by
    let sc (r : Fin m) (X : Fin N → Fin n → ℝ) : ℝ :=
      (Nat.card {v : Fin n → ℝ | IsPolytopeVertex (hPoly X) v ∧ inSector r v} : ℝ)
    have hsc_eq : ∀ r : Fin m, sc r = (fun X => (wedgeVertexCount hn m X : ℝ)) ∘
          (fun X i => (planeRotMatrix hn (-((r.1 : ℝ) * α))).mulVec (X i)) :=
      fun r => funext fun X => by simp [sc, Function.comp, hrot_count r X]
    have hsc_int : ∀ r : Fin m, Integrable (sc r) (gMeas n N) := fun r => by
      rw [hsc_eq r]
      exact mp_integrable_comp (measurePreserving_rowOrth (isOrthMatrix_planeRot hn _)) hwvc_int
    have hsc_val : ∀ r : Fin m, ∫ X, sc r X ∂gMeas n N =
        ∫ X, (wedgeVertexCount hn m X : ℝ) ∂gMeas n N := fun r => by
      have : ∀ X, sc r X = (wedgeVertexCount hn m
          (fun i => (planeRotMatrix hn (-((r.1 : ℝ) * α))).mulVec (X i)) : ℝ) :=
        fun X => congr_fun (hsc_eq r) X
      simp_rw [this]
      exact mp_integral_comp (measurePreserving_rowOrth (isOrthMatrix_planeRot hn _)) hwvc_int
    have hae_part : ∀ᵐ X ∂gMeas n N,
        (vertexCount X : ℝ) = ∑ r : Fin m, sc r X := by
      filter_upwards [ae_polytopeGP n N, hae_rayFree] with X hgp hrf
      have hf := (finite_and_vertexCount_le_choose hgp).1
      let _ : Fintype (polytopeVertices (hPoly X)) := hf.fintype
      have := Classical.decEq (polytopeVertices (hPoly X))
      let decF (r : Fin m) : DecidablePred
        (fun v : polytopeVertices (hPoly X) => inSector r v.1) := Classical.decPred _
      let fib (r : Fin m) : Finset (polytopeVertices (hPoly X)) :=
        @Finset.filter _ _ (decF r) Finset.univ
      have hmfib : ∀ r v, v ∈ fib r ↔ inSector r v.1 := fun r v => by
        change v ∈ @Finset.filter _ _ (decF r) Finset.univ ↔ _; rw [@mem_filter _ _ (decF r)]
        exact and_iff_right (Finset.mem_univ v)
      have hfib_c : ∀ r : Fin m, sc r X = ((fib r).card : ℝ) := fun r => by
        dsimp only [sc]; norm_cast
        have hce : Nat.card (fib r) = (fib r).card :=
          Nat.card_eq_fintype_card.trans (Fintype.card_coe (fib r))
        rw [← hce]
        exact Nat.card_congr
          { toFun := fun v => ⟨⟨v.1, v.2.1⟩, (hmfib r _).mpr v.2.2⟩
            invFun := fun w => ⟨w.1.1, w.1.2, (hmfib r w.1).mp w.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      simp_rw [hfib_c, ← Nat.cast_sum]
      rw [show vertexCount X = Fintype.card _ from Nat.card_eq_fintype_card]; norm_cast
      rw [← Finset.card_univ, ← Finset.card_biUnion]
      · congr 1; ext v
        simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff, true_and]
        obtain ⟨r, hr, _⟩ := hsector_unique v.1 (hrf v.1 v.2)
        exact ⟨r, (hmfib r v).mpr hr⟩
      · intro r₁ _ r₂ _ hne
        refine Finset.disjoint_left.mpr fun v h1 h2 => hne ?_
        obtain ⟨r, _, huniq⟩ := hsector_unique v.1 (hrf v.1 v.2)
        exact (huniq r₁ ((hmfib r₁ v).mp h1)).trans (huniq r₂ ((hmfib r₂ v).mp h2)).symm
    rw [integral_congr_ae hae_part, integral_finsetSum _ fun r _ => hsc_int r]
    simp_rw [hsc_val]
    rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      one_div, inv_mul_cancel_left₀ hm_pos.ne']
  let U1 : Matrix (Fin n) (Fin n) ℝ := planeRotMatrix hn (Real.pi / 2)
  let U2 : Matrix (Fin n) (Fin n) ℝ := planeRotMatrix hn (-(α + Real.pi / 2))
  have hU1 : IsOrthMatrix U1 := isOrthMatrix_planeRot hn _
  have hU2 : IsOrthMatrix U2 := isOrthMatrix_planeRot hn _
  have hpos_n : 0 < n := by omega
  have hpointwise : ∀ X : Fin N → Fin n → ℝ, PolytopeGP X →
      wedgeVertexBoundaryCount hn m X ≤ wedgeEdgeCutCount hn m X ∧
      wedgeEdgeCutCount hn m X ≤ equatorialEdgeCutCount hpos_n (fun i => U1.mulVec (X i)) +
        equatorialEdgeCutCount hpos_n (fun i => U2.mulVec (X i)) := by
    intro X hgp
    have hfV := (finite_and_vertexCount_le_choose hgp).1
    let WB := {w : Fin n → ℝ | IsPolytopeVertex (hPoly X) w ∧ ¬ InAngularWedge hn m w ∧
      ∃ u, IsPolytopeEdge (hPoly X) u w ∧ InAngularWedge hn m u}
    let WE := {p : (Fin n → ℝ) × (Fin n → ℝ) | IsPolytopeEdge (hPoly X) p.1 p.2 ∧
        InAngularWedge hn m p.1 ∧ ¬ InAngularWedge hn m p.2}
    have hfWE : WE.Finite := (hfV.prod hfV).subset fun p hp => ⟨hp.1.1, hp.1.2.1⟩
    have _ : Finite WE := hfWE
    have hle1 : wedgeVertexBoundaryCount hn m X ≤ wedgeEdgeCutCount hn m X := by
      refine Nat.card_le_card_of_injective (fun w : WB => (⟨(Classical.choose w.2.2.2, w.1),
          (Classical.choose_spec w.2.2.2).1, (Classical.choose_spec w.2.2.2).2, w.2.2.1⟩ : WE))
        fun w₁ w₂ h => Subtype.ext (Prod.mk.inj (congr_arg Subtype.val h)).2
    let EC (U : Matrix (Fin n) (Fin n) ℝ) := {p : (Fin n → ℝ) × (Fin n → ℝ) |
      IsPolytopeEdge (hPoly (fun i => U.mulVec (X i))) p.1 p.2 ∧
        p.1 k0 < 0 ∧ 0 ≤ p.2 k0}
    have hfEC : ∀ {U}, IsOrthMatrix U → (EC U).Finite := fun {U} hU => by
      have hfU : (polytopeVertices (hPoly (fun i => U.mulVec (X i)))).Finite :=
        (hfV.image U.mulVec).subset fun w hw =>
          ⟨U.transpose.mulVec w, (isPolytopeVertex_orth hU X _).mp (by
            rwa [Matrix.mulVec_mulVec, isOrthMatrix_mul_transpose hU, Matrix.one_mulVec]),
           by rw [Matrix.mulVec_mulVec, isOrthMatrix_mul_transpose hU, Matrix.one_mulVec]⟩
      exact (hfU.prod hfU).subset fun p hp => ⟨hp.1.1, hp.1.2.1⟩
    let _ : Finite (EC U1) := hfEC hU1
    let _ : Finite (EC U2) := hfEC hU2
    let _ : Finite (EC U1 ⊕ EC U2) := Finite.instSum
    have hle2 : wedgeEdgeCutCount hn m X ≤
        equatorialEdgeCutCount hpos_n (fun i => U1.mulVec (X i)) +
        equatorialEdgeCutCount hpos_n (fun i => U2.mulVec (X i)) := by
      change wedgeEdgeCutCount hn m X ≤ Nat.card (EC U1) + Nat.card (EC U2)
      rw [← Nat.card_sum (α := EC U1) (β := EC U2)]
      refine Nat.card_le_card_of_injective (fun p : WE =>
        if hv1 : p.1.2 k1 ≤ 0 then
          Sum.inl ⟨(U1.mulVec p.1.1, U1.mulVec p.1.2),
            (isPolytopeEdge_orth hU1 X _ _).mpr p.2.1, ?_, ?_⟩
        else
          Sum.inr ⟨(U2.mulVec p.1.1, U2.mulVec p.1.2),
            (isPolytopeEdge_orth hU2 X _ _).mpr p.2.1, ?_, ?_⟩) ?_
      · have hc := (planeRot_mulVec_coords hn (Real.pi / 2) p.1.1).1
        simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub] at hc
        change (planeRotMatrix hn _).mulVec p.1.1 k0 < 0; rw [hc]; linarith [p.2.2.1.1]
      · have hc := (planeRot_mulVec_coords hn (Real.pi / 2) p.1.2).1
        simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub] at hc
        change 0 ≤ (planeRotMatrix hn _).mulVec p.1.2 k0; rw [hc]; linarith
      · have hc := (planeRot_mulVec_coords hn (-(α + Real.pi / 2)) p.1.1).1
        rw [cos_neg, sin_neg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at hc
        change (planeRotMatrix hn _).mulVec p.1.1 k0 < 0; rw [hc]; linarith [p.2.2.1.2]
      · have hv2 : sin α * p.1.2 k0 ≤ cos α * p.1.2 k1 :=
          le_of_not_gt fun h => p.2.2.2 ⟨lt_of_not_ge hv1, h⟩
        have hc := (planeRot_mulVec_coords hn (-(α + Real.pi / 2)) p.1.2).1
        rw [cos_neg, sin_neg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at hc
        change 0 ≤ (planeRotMatrix hn _).mulVec p.1.2 k0; rw [hc]; linarith
      · intro p₁ p₂ heq
        have hinj1 := (orthLinearEquiv hU1).injective
        have hinj2 := (orthLinearEquiv hU2).injective
        by_cases h1 : p₁.1.2 k1 ≤ 0 <;> by_cases h2 : p₂.1.2 k1 ≤ 0 <;>
          simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq,
            Prod.mk.injEq, reduceCtorEq] at heq
        · exact Subtype.ext (Prod.ext (hinj1 heq.1) (hinj1 heq.2))
        · exact Subtype.ext (Prod.ext (hinj2 heq.1) (hinj2 heq.2))
    exact ⟨hle1, hle2⟩
  have hwe_int : Integrable (fun X => (wedgeEdgeCutCount hn m X : ℝ))
      (gMeas n N) :=
    integrable_edgePred hn ((hmW.preimage measurable_fst).inter (hmW.compl.preimage measurable_snd))
      (fun _ ⟨h1, h2⟩ => h2 h1)
  let hS := (Finset.univ : Finset (Fin N)).powersetCard n
  have hwb_int : Integrable (fun X => (wedgeVertexBoundaryCount hn m X : ℝ))
      (gMeas n N) := by
    let bEv (J : hS) : Set (Fin N → Fin n → ℝ) :=
      let hJ := (mem_powersetCard.mp J.2).2
      {X | (∀ j ∉ J.1, dot (vertexOfSubset J.1 hJ X) (X j) ≤ 1) ∧
           ¬ InAngularWedge hn m (vertexOfSubset J.1 hJ X) ∧
           ∃ I : hS, (I.1 ∩ J.1).card = n - 1 ∧
             (∀ j ∉ I.1, dot (vertexOfSubset I.1 (mem_powersetCard.mp I.2).2 X) (X j) ≤ 1) ∧
             InAngularWedge hn m (vertexOfSubset I.1 (mem_powersetCard.mp I.2).2 X)}
    have hmb : ∀ J : hS, MeasurableSet (bEv J) := fun J => by
      refine (measurableSet_vertexFeasible J.1 _).inter
        ((hmW.compl.preimage (measurable_vertexOfSubset J.1 _)).inter ?_)
      have heq : {X : Fin N → Fin n → ℝ | ∃ I : hS, (I.1 ∩ J.1).card = n - 1 ∧
          (∀ j ∉ I.1, dot (vertexOfSubset I.1 (mem_powersetCard.mp I.2).2 X) (X j) ≤ 1) ∧
          InAngularWedge hn m (vertexOfSubset I.1 (mem_powersetCard.mp I.2).2 X)} =
          ⋃ I : hS, if (I.1 ∩ J.1).card = n - 1 then
            {X | ∀ j ∉ I.1,
              dot (vertexOfSubset I.1 (mem_powersetCard.mp I.2).2 X) (X j) ≤ 1} ∩
            {X | InAngularWedge hn m (vertexOfSubset I.1 (mem_powersetCard.mp I.2).2 X)}
          else ∅ := by
        ext X; simp only [mem_iUnion]
        refine ⟨fun ⟨I, hc, h1, h2⟩ => ⟨I, ?_⟩, fun ⟨I, h⟩ => ?_⟩
        · rw [if_pos hc]; exact ⟨h1, h2⟩
        · by_cases hc : (I.1 ∩ J.1).card = n - 1
          · rw [if_pos hc] at h; exact ⟨I, hc, h.1, h.2⟩
          · rw [if_neg hc] at h; exact False.elim h
      change MeasurableSet {X : Fin N → Fin n → ℝ | ∃ I : hS, _}; rw [heq]
      exact MeasurableSet.iUnion fun I => by
        by_cases hc : (I.1 ∩ J.1).card = n - 1
        · simp only [hc, ↓reduceIte]
          exact (measurableSet_vertexFeasible I.1 _).inter
            (hmW.preimage (measurable_vertexOfSubset I.1 _))
        · simp [hc]
    have hfn_m : Measurable (fun X => ∑ J : hS, (bEv J).indicator (fun _ => (1 : ℝ)) X) :=
      Finset.measurable_sum _ fun J _ => measurable_const.indicator (hmb J)
    refine integrable_of_ae_le_const (Nat.choose N n) (hfn_m.aestronglyMeasurable.congr ?_)
      ((ae_polytopeGP n N).mono fun X hgp =>
        (Nat.card_mono (finite_and_vertexCount_le_choose hgp).1 fun _ h => h.1).trans
          (finite_and_vertexCount_le_choose hgp).2)
    filter_upwards [ae_polytopeGP n N] with X hgp
    have := Classical.decEq (Fin N)
    let WB := {w : Fin n → ℝ | IsPolytopeVertex (hPoly X) w ∧ ¬ InAngularWedge hn m w ∧
      ∃ u, IsPolytopeEdge (hPoly X) u w ∧ InAngularWedge hn m u}
    let _ : Fintype WB := ((finite_and_vertexCount_le_choose hgp).1.subset fun _ h => h.1).fintype
    let decJ : DecidablePred (fun J : hS => X ∈ bEv J) := Classical.decPred _
    let good : Finset hS := @Finset.filter hS (fun J => X ∈ bEv J) decJ Finset.univ
    have hmem_g : ∀ J : hS, J ∈ good ↔ X ∈ bEv J := fun J => by
      simp [good, @mem_filter hS _ decJ]
    have h1 : (∑ J : hS, (bEv J).indicator (fun _ => (1 : ℝ)) X) = (good.card : ℝ) :=
      sum_ind_eq_card bEv X decJ
    rw [h1, show wedgeVertexBoundaryCount hn m X = Fintype.card WB from Nat.card_eq_fintype_card]
    norm_cast; symm; rw [← Finset.card_univ]
    refine Finset.card_bij (fun w _ => ⟨activeSet X w.1, mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ((isPolytopeVertex_iff_activeSet_card hgp _).mp w.2.1).2⟩⟩)
      (fun w _ => (hmem_g _).mpr (by
        have hcJ := ((isPolytopeVertex_iff_activeSet_card hgp _).mp w.2.1).2
        have heJ := (vertexOfSubset_spec hcJ (hgp.1 _ hcJ.le)).2 w.1
          (fun i hi => mem_activeSet.mp hi)
        rcases w.2.2.2 with ⟨u, hedge, huw⟩
        have hcI := ((isPolytopeVertex_iff_activeSet_card hgp _).mp hedge.1).2
        have heI := (vertexOfSubset_spec hcI (hgp.1 _ hcI.le)).2 u (fun i hi => mem_activeSet.mp hi)
        exact ⟨fun j _ => heJ ▸ w.2.1.1 j, heJ ▸ w.2.2.1,
          ⟨activeSet X u, mem_powersetCard.mpr ⟨Finset.subset_univ _, hcI⟩⟩,
          ((isPolytopeEdge_iff_activeSet_inter (by omega) hgp hedge.1 hedge.2.1).mp hedge).2,
          fun j _ => heI ▸ hedge.1.1 j, heI ▸ huw⟩))
      (fun w₁ _ w₂ _ h => Subtype.ext
        (activeSet_injective_on_vertices hgp w₁.2.1 w₂.2.1 (congr_arg Subtype.val h)))
      (fun J hJg => by
        have hJ := (mem_powersetCard.mp J.2).2
        rcases (hmem_g J).mp hJg with ⟨hJP, hJnW, I, hIJ, hIP, hIW⟩
        have hI := (mem_powersetCard.mp I.2).2
        let w := vertexOfSubset J.1 hJ X; let u := vertexOfSubset I.1 hI X
        have hwJ := (vertexOfSubset_spec hJ (hgp.1 _ hJ.le)).1
        have huI := (vertexOfSubset_spec hI (hgp.1 _ hI.le)).1
        have hwA : activeSet X w = J.1 :=
          (eq_of_subset_of_card_le (fun j hj => mem_activeSet.mpr (hwJ j hj))
            (hJ.symm ▸ hgp.2.1 w)).symm
        have huA : activeSet X u = I.1 :=
          (eq_of_subset_of_card_le (fun j hj => mem_activeSet.mpr (huI j hj))
            (hI.symm ▸ hgp.2.1 u)).symm
        have hwV := (isPolytopeVertex_iff_activeSet_card hgp w).mpr
          ⟨fun j => if hj : j ∈ J.1 then (hwJ j hj).le else hJP j hj, hwA.symm ▸ hJ⟩
        have huV := (isPolytopeVertex_iff_activeSet_card hgp u).mpr
          ⟨fun j => if hj : j ∈ I.1 then (huI j hj).le else hIP j hj, huA.symm ▸ hI⟩
        have huw : u ≠ w := fun h => by
          have hIW' : InAngularWedge hn m u := hIW
          rw [h] at hIW'; exact hJnW hIW'
        exact ⟨⟨w, hwV, hJnW, u, (isPolytopeEdge_iff_activeSet_inter (by omega) hgp huV hwV).mpr
          ⟨huw, by simp [huA, hwA, hIJ]⟩, hIW⟩, Finset.mem_univ _, Subtype.ext hwA⟩)
  have hpart2 : ∫ X, (wedgeVertexBoundaryCount hn m X : ℝ) ∂gMeas n N ≤
      ∫ X, (wedgeEdgeCutCount hn m X : ℝ) ∂gMeas n N :=
    integral_mono_ae hwb_int hwe_int
      ((ae_polytopeGP n N).mono fun X hgp => Nat.cast_le.mpr (hpointwise X hgp).1)
  have hpart3 : ∫ X, (wedgeEdgeCutCount hn m X : ℝ) ∂gMeas n N ≤
      2 * ∫ Y, (vertexCount Y : ℝ) ∂gMeas (n - 1) N := by
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = q + 1 := ⟨n - 1, by omega⟩
    have hq1 : 1 ≤ q := by omega
    by_cases hN1 : 1 ≤ N
    · have hslice_U : ∀ {U : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hU : IsOrthMatrix U),
          ∀ᵐ X ∂gMeas (q + 1) N,
            equatorialEdgeCutCount (Nat.succ_pos q) (fun i => U.mulVec (X i)) ≤
              vertexCount (fun i => tailVec (U.mulVec (X i))) := fun hU => by
        have hmp := measurePreserving_rowOrth (N := N) hU
        have hmpS := (measurePreserving_tailVec q N).comp hmp
        filter_upwards [hmp.quasiMeasurePreserving.ae (ae_polytopeGP (q + 1) N),
          hmpS.quasiMeasurePreserving.ae (ae_polytopeGP q N)] with X h1 h2
        exact (equatorialEdgeCut_le_slice hq1 h1 h2).1
      have hvc_q_int : Integrable (fun Y : Fin N → Fin q → ℝ => (vertexCount Y : ℝ))
          (gMeas q N) := integrable_vertexCount q N
      have hmp1 := (measurePreserving_tailVec q N).comp (measurePreserving_rowOrth (N := N) hU1)
      have hmp2 := (measurePreserving_tailVec q N).comp (measurePreserving_rowOrth (N := N) hU2)
      have hi1 : Integrable (fun X => (vertexCount (fun i => tailVec (U1.mulVec (X i))) : ℝ))
          (gMeas (q + 1) N) := mp_integrable_comp hmp1 hvc_q_int
      have hi2 : Integrable (fun X => (vertexCount (fun i => tailVec (U2.mulVec (X i))) : ℝ))
          (gMeas (q + 1) N) := mp_integrable_comp hmp2 hvc_q_int
      have hmono := integral_mono_ae hwe_int (hi1.add hi2) ?_
      · change ∫ X, (wedgeEdgeCutCount hn m X : ℝ) ∂gMeas (q + 1) N ≤
          ∫ X, (vertexCount (fun i => tailVec (U1.mulVec (X i))) : ℝ) +
            (vertexCount (fun i => tailVec (U2.mulVec (X i))) : ℝ)
            ∂gMeas (q + 1) N at hmono
        rw [integral_add hi1 hi2] at hmono
        have hv1 : ∫ X, (vertexCount (fun i => tailVec (U1.mulVec (X i))) : ℝ)
            ∂gMeas (q + 1) N =
            ∫ Y, (vertexCount Y : ℝ) ∂gMeas q N :=
          mp_integral_comp hmp1 hvc_q_int
        have hv2 : ∫ X, (vertexCount (fun i => tailVec (U2.mulVec (X i))) : ℝ)
            ∂gMeas (q + 1) N =
            ∫ Y, (vertexCount Y : ℝ) ∂gMeas q N :=
          mp_integral_comp hmp2 hvc_q_int
        rw [hv1, hv2] at hmono; simpa [two_mul] using hmono
      · filter_upwards [ae_polytopeGP (q + 1) N, hslice_U hU1, hslice_U hU2] with X hgp hs1 hs2
        have hnat : wedgeEdgeCutCount hn m X ≤ vertexCount (fun i => tailVec (U1.mulVec (X i))) +
            vertexCount (fun i => tailVec (U2.mulVec (X i))) :=
          (hpointwise X hgp).2.trans (Nat.add_le_add hs1 hs2)
        simpa using (Nat.cast_le (α := ℝ)).mpr hnat
    · have : N = 0 := by omega
      subst this
      have h0 : ∀ X : Fin 0 → Fin (q + 1) → ℝ, wedgeEdgeCutCount hn m X = 0 := fun X => by
        have _ : IsEmpty {p : (Fin (q + 1) → ℝ) × (Fin (q + 1) → ℝ) |
            IsPolytopeEdge (hPoly X) p.1 p.2 ∧
              InAngularWedge hn m p.1 ∧ ¬ InAngularWedge hn m p.2} := ⟨fun p => by
          have hgp : PolytopeGP X := ⟨fun I _ => by
            have : I = ∅ := Finset.eq_empty_of_isEmpty I
            subst this; exact linearIndependent_empty_type,
            fun v => by have : activeSet X v = ∅ := Finset.eq_empty_of_isEmpty _; simp [this],
            fun v hvc => by
              have : activeSet X v = ∅ := Finset.eq_empty_of_isEmpty _; simp [this] at hvc⟩
          have hvc := ((isPolytopeVertex_iff_activeSet_card hgp p.1.1).mp p.2.1.1).2
          have : activeSet X p.1.1 = ∅ := Finset.eq_empty_of_isEmpty _
          simp [this] at hvc⟩
        exact Nat.card_of_isEmpty
      simp only [h0, Nat.cast_zero, integral_zero]
      exact mul_nonneg (by norm_num) (integral_nonneg fun _ => Nat.cast_nonneg _)
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ## Section 4: Gaussian tail bounds, exact equatorial recurrence, and uniform `1 / sqrt pi` -/

private lemma stdNormalCDF_eq_integral (h : ℝ) :
    stdNormalCDF h = ∫ x in Iic h, gaussianPDFReal 0 1 x := by
  rw [stdNormalCDF, Measure.real, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ measurableSet_Iic,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => gaussianPDFReal_nonneg 0 1 x)
      (integrable_gaussianPDFReal 0 1).integrableOn.aestronglyMeasurable]
  rfl

private lemma one_sub_stdNormalCDF_eq (h : ℝ) :
    1 - stdNormalCDF h = ∫ x in Ioi h, gaussianPDFReal 0 1 x := by
  have hi := integrable_gaussianPDFReal 0 1
  have htot : ∫ x : ℝ, gaussianPDFReal 0 1 x = 1 :=
    integral_gaussianPDFReal_eq_one 0 (one_ne_zero : (1 : NNReal) ≠ 0)
  have hsplit : (∫ x in Iic h, gaussianPDFReal 0 1 x) +
      (∫ x in Ioi h, gaussianPDFReal 0 1 x) = 1 := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hi.integrableOn hi.integrableOn, Set.Iic_union_Ioi, setIntegral_univ, htot]
  rw [stdNormalCDF_eq_integral h]; linarith

private lemma gaussianPDFReal_std (x : ℝ) :
    gaussianPDFReal 0 1 x = (sqrt (2 * Real.pi))⁻¹ * exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]

private lemma stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  have h1 := stdNormalCDF_eq_integral 0
  have h2 := one_sub_stdNormalCDF_eq 0
  have hsymm : ∫ x in Iic (0 : ℝ), gaussianPDFReal 0 1 x =
      ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 1 x := by
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => gaussianPDFReal 0 1 x)
    simp only [neg_zero] at hneg; rw [← hneg]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by simp [gaussianPDFReal_std]
  linarith

private lemma stdNormalCDF_mono {a b : ℝ} (hab : a ≤ b) : stdNormalCDF a ≤ stdNormalCDF b :=
  measureReal_mono (Set.Iic_subset_Iic.mpr hab)

private lemma hasDerivAt_stdNormalCDF (h : ℝ) :
    HasDerivAt stdNormalCDF (gaussianPDFReal 0 1 h) h := by
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    have : gaussianPDFReal 0 1 = fun x => (sqrt (2 * Real.pi))⁻¹ * exp (-x ^ 2 / 2) :=
      funext gaussianPDFReal_std
    rw [this]; fun_prop
  have hi := integrable_gaussianPDFReal 0 1
  have hadd : ∀ x : ℝ,
      stdNormalCDF x = stdNormalCDF 0 + ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t := by
    intro x
    rw [stdNormalCDF_eq_integral x, stdNormalCDF_eq_integral 0]
    rcases le_total 0 x with hx | hx
    · rw [intervalIntegral.integral_of_le hx,
        ← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hi.integrableOn hi.integrableOn, Iic_union_Ioc_eq_Iic hx]
    · rw [intervalIntegral.integral_of_ge hx]
      have hu : (∫ t in Iic x, gaussianPDFReal 0 1 t) +
          (∫ t in Ioc x 0, gaussianPDFReal 0 1 t) =
          ∫ t in Iic (0 : ℝ), gaussianPDFReal 0 1 t := by
        rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hi.integrableOn hi.integrableOn, Iic_union_Ioc_eq_Iic hx]
      linarith
  have hd := (intervalIntegral.integral_hasStrictDerivAt_right
    (hi.intervalIntegrable (a := 0) (b := h))
    (hcont.stronglyMeasurableAtFilter volume (𝓝 h))
    hcont.continuousAt).hasDerivAt
  exact (hd.const_add (stdNormalCDF 0)).congr_of_eventuallyEq (Eventually.of_forall hadd)

private lemma integral_Ioi_mul_exp_neg_sq {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    IntegrableOn (fun x : ℝ => x * exp (-a * x ^ 2 / 2)) (Ioi c) volume ∧
    ∫ x in Ioi c, x * exp (-a * x ^ 2 / 2) = exp (-a * c ^ 2 / 2) / a := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t => -exp (-a * t ^ 2 / 2) / a)
      (x * exp (-a * x ^ 2 / 2)) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => -a * t ^ 2 / 2) (-a * x) x :=
      (((hasDerivAt_pow 2 x).const_mul (-a)).div_const 2).congr_deriv (by push_cast; ring)
    exact (((hasDerivAt_exp _).comp x h1).neg.div_const a).congr_deriv (by field_simp [ha.ne'])
  have hcont : Continuous (fun x : ℝ => x * exp (-a * x ^ 2 / 2)) := by fun_prop
  have hnn : ∀ x ∈ Ioi c, 0 ≤ x * exp (-a * x ^ 2 / 2) := fun x hx =>
    mul_nonneg (hc.trans (le_of_lt hx)) (exp_pos _).le
  refine ⟨?_, ?_⟩
  · refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (exp (-a * c ^ 2 / 2) / a) c (fun _ => hcont.integrableOn_Ioc) tendsto_id
      (Eventually.of_forall fun b => ?_)
    dsimp only [id]
    rcases le_total c b with hcb | hcb
    · have hval : ∫ x in Ioc c b, ‖x * exp (-a * x ^ 2 / 2)‖ =
          -exp (-a * b ^ 2 / 2) / a - (-exp (-a * c ^ 2 / 2) / a) := by
        rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx => Real.norm_of_nonneg (hnn x hx.1)),
          ← intervalIntegral.integral_of_le hcb]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
          (hcont.intervalIntegrable c b)
      rw [intervalIntegral.integral_of_le hcb, hval]
      have hpos : 0 < exp (-a * b ^ 2 / 2) / a := by positivity
      have halg : -exp (-a * b ^ 2 / 2) / a - (-exp (-a * c ^ 2 / 2) / a) =
          exp (-a * c ^ 2 / 2) / a - exp (-a * b ^ 2 / 2) / a := by ring
      rw [halg]; linarith
    · rw [intervalIntegral.integral_of_ge hcb]
      have h1 : 0 ≤ ∫ x in Ioc b c, ‖x * exp (-a * x ^ 2 / 2)‖ :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _
      have h2 : 0 < exp (-a * c ^ 2 / 2) / a := by positivity
      linarith
  · have htend : Tendsto (fun t : ℝ => -exp (-a * t ^ 2 / 2) / a) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = -0 / a by simp]
      refine (Filter.Tendsto.neg (tendsto_exp_atBot.comp ?_)).div_const a
      exact (tendsto_const_nhds.neg_mul_atTop (show -a / 2 < 0 by linarith)
        (tendsto_id.atTop_mul_atTop₀ tendsto_id)).congr fun t => by dsimp only [id]; ring
    have hftc : ∫ x in Ioi c, x * exp (-a * x ^ 2 / 2) =
        0 - (-exp (-a * c ^ 2 / 2) / a) :=
      integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd x) hnn htend
    rw [hftc]; ring

private lemma one_sub_stdNormalCDF_le {r : ℝ} (hr : 0 < r) :
    1 - stdNormalCDF r ≤ exp (-r ^ 2 / 2) / (sqrt (2 * Real.pi) * r) := by
  obtain ⟨hint_x, hftc⟩ := integral_Ioi_mul_exp_neg_sq zero_lt_one hr.le
  simp only [neg_one_mul, div_one] at hint_x hftc; rw [one_sub_stdNormalCDF_eq r]
  calc ∫ x in Ioi r, gaussianPDFReal 0 1 x
      ≤ ∫ x in Ioi r, ((sqrt (2 * Real.pi) * r)⁻¹ * (x * exp (-x ^ 2 / 2))) := by
        refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
          (hint_x.const_mul _) measurableSet_Ioi fun x hx => ?_
        rw [gaussianPDFReal_std, mul_inv]
        have : 1 ≤ r⁻¹ * x := (one_le_inv_mul₀ hr).mpr (le_of_lt hx)
        have hc : 0 ≤ (sqrt (2 * Real.pi))⁻¹ * exp (-x ^ 2 / 2) := by positivity
        nlinarith
    _ = (sqrt (2 * Real.pi) * r)⁻¹ * exp (-r ^ 2 / 2) := by rw [integral_const_mul, hftc]
    _ = exp (-r ^ 2 / 2) / (sqrt (2 * Real.pi) * r) := (div_eq_inv_mul _ _).symm

private lemma one_sub_stdNormalCDF_ge {r : ℝ} (hr : 1 ≤ r) :
    exp (-r ^ 2 / 2) / (12 * r) ≤ 1 - stdNormalCDF r := by
  have hrp : 0 < r := by linarith
  have h12 : (1 / 12 : ℝ) ≤ (sqrt (2 * Real.pi))⁻¹ * exp (-3 / 2) := by
    have he : exp 1 < 2.72 := by linarith [exp_one_lt]
    have hpi : Real.pi < 3.15 := pi_bounds_elem.2
    have he3 : exp 3 < 2.72 ^ 3 := by
      have : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      rw [this]; exact pow_lt_pow_left₀ he (exp_pos 1).le (by norm_num)
    have hprod : 2 * Real.pi * exp 3 ≤ 144 := by nlinarith [pi_pos, exp_pos 3]
    have hsq : sqrt (2 * Real.pi) * exp (3 / 2) ≤ 12 := by
      have h1 : exp (3 / 2) = sqrt (exp 3) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
      rw [h1, ← sqrt_mul (by positivity)]
      exact (sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
    have hpos : 0 < sqrt (2 * Real.pi) * exp (3 / 2) := by positivity
    have hinv : (1 / 12 : ℝ) ≤ (sqrt (2 * Real.pi) * exp (3 / 2))⁻¹ := by
      rw [one_div]; exact inv_anti₀ hpos hsq
    rwa [mul_inv, ← exp_neg, show -(3 / 2 : ℝ) = -3 / 2 by ring] at hinv
  rw [one_sub_stdNormalCDF_eq r]
  have hsub : Ioc r (r + 1 / r) ⊆ Ioi r := fun _ hx => hx.1
  have hle_int : ∫ x in Ioc r (r + 1 / r), gaussianPDFReal 0 1 x ≤
      ∫ x in Ioi r, gaussianPDFReal 0 1 x :=
    setIntegral_mono_set (integrable_gaussianPDFReal 0 1).integrableOn
      (Eventually.of_forall fun x => gaussianPDFReal_nonneg 0 1 x) hsub.eventuallyLE
  have hlow : ∀ x ∈ Ioc r (r + 1 / r), exp (-r ^ 2 / 2) / 12 ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [gaussianPDFReal_std]
    have hxsq : -x ^ 2 / 2 ≥ -r ^ 2 / 2 - 3 / 2 := by
      have h1 : x ^ 2 ≤ (r + 1 / r) ^ 2 :=
        sq_le_sq' (by linarith [hx.1, show 0 < 1 / r by positivity]) hx.2
      have h2 : (r + 1 / r) ^ 2 = r ^ 2 + 2 + 1 / r ^ 2 := by field_simp; ring
      have h3 : 1 / r ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (sq_nonneg r)
      linarith
    have hexp : exp (-3 / 2) * exp (-r ^ 2 / 2) ≤ exp (-x ^ 2 / 2) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    calc exp (-r ^ 2 / 2) / 12
        = (1 / 12) * exp (-r ^ 2 / 2) := by ring
      _ ≤ (sqrt (2 * Real.pi))⁻¹ * exp (-3 / 2) * exp (-r ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h12 (exp_pos _).le
      _ ≤ (sqrt (2 * Real.pi))⁻¹ * exp (-x ^ 2 / 2) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hstep : (1 / r) * (exp (-r ^ 2 / 2) / 12) ≤
      ∫ x in Ioc r (r + 1 / r), gaussianPDFReal 0 1 x := by
    have hhr : r ≤ r + 1 / r := by linarith [show 0 < 1 / r by positivity]
    calc (1 / r) * (exp (-r ^ 2 / 2) / 12)
        = ∫ _x in Ioc r (r + 1 / r), (exp (-r ^ 2 / 2) / 12) := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            Set.univ_inter, volume_real_Ioc_of_le hhr, add_sub_cancel_left, smul_eq_mul]
      _ ≤ ∫ x in Ioc r (r + 1 / r), gaussianPDFReal 0 1 x :=
          setIntegral_mono_on (integrableOn_const (by simp))
            (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc hlow
  refine (le_of_eq (by ring)).trans (hstep.trans hle_int)

private noncomputable def capMom (k m M : ℕ) : ℝ :=
  ∫ h in Ioi (0 : ℝ), h ^ k * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M

private lemma integrableOn_gaussCapMoment (k : ℕ) {m : ℕ} (hm : 1 ≤ m) (M : ℕ) :
    IntegrableOn (fun h : ℝ => h ^ k * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M)
      (Ioi 0) volume := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  let Ck : ℝ := (4 : ℝ) ^ k * (1 + (k.factorial : ℝ))
  have hdom : IntegrableOn (fun h : ℝ => Ck * exp (-h ^ 2 / 4)) (Ioi 0) volume := by
    have hg := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul Ck
    exact (hg.congr (Eventually.of_forall fun h => by
      change Ck * exp (-(1 / 4) * h ^ 2) = Ck * exp (-h ^ 2 / 4)
      congr 2; ring)).integrableOn
  refine hdom.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun h hh => ?_)
  · exact (((continuous_pow k).mul (continuous_exp.comp (by fun_prop))).mul
      (continuous_stdNormalCDF.pow M)).aestronglyMeasurable
  · have hpos : 0 < h := hh
    have hb := stdNormalCDF_bounds h
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hb.1 M))]
    have hphi : stdNormalCDF h ^ M ≤ 1 := pow_le_one₀ hb.1 hb.2
    have hpow : h ^ k * exp (-h ^ 2 / 4) ≤ Ck := by
      have hterm : (h ^ 2 / 4) ^ k * exp (-h ^ 2 / 4) ≤ (k.factorial : ℝ) := by
        have h1 : (h ^ 2 / 4) ^ k / (k.factorial : ℝ) ≤ exp (h ^ 2 / 4) :=
          (single_le_sum (fun _ _ => by positivity)
            (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
            (sum_le_exp_of_nonneg (by positivity) (k + 1))
        have h2 := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h1)
          (exp_pos (-h ^ 2 / 4)).le
        rwa [mul_right_comm, ← exp_add, show h ^ 2 / 4 + -h ^ 2 / 4 = 0 by ring,
          exp_zero, one_mul] at h2
      have hbound : h ^ k ≤ (4 : ℝ) ^ k * (1 + (h ^ 2 / 4) ^ k) := by
        by_cases h1 : h ≤ 1
        · calc h ^ k ≤ 1 := pow_le_one₀ hpos.le h1
            _ ≤ (4 : ℝ) ^ k * 1 := by rw [mul_one]; exact one_le_pow₀ (by norm_num)
            _ ≤ (4 : ℝ) ^ k * (1 + (h ^ 2 / 4) ^ k) :=
                mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ (h ^ 2 / 4) ^ k by positivity])
                  (by positivity)
        · have hgt : 1 ≤ h := (lt_of_not_ge h1).le
          calc h ^ k ≤ (h ^ 2) ^ k := by rw [← pow_mul]; exact pow_le_pow_right₀ hgt (by omega)
            _ = (4 : ℝ) ^ k * (h ^ 2 / 4) ^ k := by rw [← mul_pow]; congr 1; ring
            _ ≤ (4 : ℝ) ^ k * (1 + (h ^ 2 / 4) ^ k) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have he1 : exp (-h ^ 2 / 4) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg h])
      calc h ^ k * exp (-h ^ 2 / 4)
          ≤ (4 : ℝ) ^ k * (exp (-h ^ 2 / 4) + (h ^ 2 / 4) ^ k * exp (-h ^ 2 / 4)) := by
            have := mul_le_mul_of_nonneg_right hbound (exp_pos (-h ^ 2 / 4)).le
            linarith
        _ ≤ (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add he1 hterm) (by positivity)
    have hsplit : exp (-(m : ℝ) * h ^ 2 / 2) ≤
        exp (-h ^ 2 / 4) * exp (-h ^ 2 / 4) := by
      rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [sq_nonneg h]
    calc h ^ k * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M
        ≤ h ^ k * exp (-(m : ℝ) * h ^ 2 / 2) * 1 :=
          mul_le_mul_of_nonneg_left hphi (by positivity)
      _ ≤ h ^ k * (exp (-h ^ 2 / 4) * exp (-h ^ 2 / 4)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = (h ^ k * exp (-h ^ 2 / 4)) * exp (-h ^ 2 / 4) := by ring
      _ ≤ Ck * exp (-h ^ 2 / 4) := mul_le_mul_of_nonneg_right hpow (exp_pos _).le

private lemma gaussCapMoment_pos (k : ℕ) {m : ℕ} (hm : 1 ≤ m) (M : ℕ) :
    0 < capMom k m M := by
  unfold capMom
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi 0 := fun _ hx => zero_lt_one.trans hx.1
  have hle := setIntegral_mono_set (integrableOn_gaussCapMoment k hm M)
    ((ae_restrict_mem measurableSet_Ioi).mono fun h hh => by
      have : 0 < h := hh
      exact mul_nonneg (mul_nonneg (pow_nonneg this.le k) (exp_pos _).le)
        (pow_nonneg (stdNormalCDF_bounds h).1 M)) hsub.eventuallyLE
  have hc : 0 < exp (-(m : ℝ) * 2) * (1 / 2 : ℝ) ^ M := by positivity
  have hlow : exp (-(m : ℝ) * 2) * (1 / 2 : ℝ) ^ M ≤ ∫ h in Ioc (1 : ℝ) 2,
        h ^ k * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M := by
    calc exp (-(m : ℝ) * 2) * (1 / 2 : ℝ) ^ M
        = ∫ _h in Ioc (1 : ℝ) 2, (exp (-(m : ℝ) * 2) * (1 / 2 : ℝ) ^ M) := by
          simp [volume_real_Ioc_of_le (show (1 : ℝ) ≤ 2 by norm_num)]; norm_num
      _ ≤ _ := setIntegral_mono_on (integrableOn_const (by simp))
          ((integrableOn_gaussCapMoment k hm M).mono_set hsub)
          measurableSet_Ioc fun h hh => by
            have hk1 : (1 : ℝ) ≤ h ^ k := one_le_pow₀ hh.1.le
            have hexp : exp (-(m : ℝ) * 2) ≤ exp (-(m : ℝ) * h ^ 2 / 2) := by
              apply exp_le_exp.mpr
              have : h ^ 2 ≤ 4 := by nlinarith [hh.1, hh.2]
              have hmp : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              nlinarith
            have hphi : (1 / 2 : ℝ) ^ M ≤ stdNormalCDF h ^ M := pow_le_pow_left₀ (by norm_num)
                (stdNormalCDF_zero ▸ stdNormalCDF_mono (by linarith [hh.1])) M
            calc exp (-(m : ℝ) * 2) * (1 / 2 : ℝ) ^ M
                ≤ 1 * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M := by
                  rw [one_mul]; exact mul_le_mul hexp hphi (by positivity) (exp_pos _).le
              _ ≤ h ^ k * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk1 (exp_pos _).le)
                    (pow_nonneg (stdNormalCDF_bounds h).1 M)
  linarith

private lemma incomplete_gamma_integral {n : ℕ} (hn : 1 ≤ n) {A h₀ : ℝ} (hA : 0 < A) (hh : 1 ≤ h₀) :
    ∫ x in Ioc (1 : ℝ) h₀,
      x * ((A * exp (-x ^ 2 / 2)) ^ n * exp (-(A * exp (-x ^ 2 / 2)))) /
        ((n - 1).factorial : ℝ) ≤ 1 := by
  let ufn : ℝ → ℝ := fun h => A * exp (-h ^ 2 / 2)
  let gam : ℝ → ℝ := fun u =>
    exp (-u) * ∑ j ∈ Finset.range n, u ^ j / (j.factorial : ℝ)
  have hgam_deriv : ∀ u : ℝ,
      HasDerivAt gam (-(u ^ (n - 1) * exp (-u) / ((n - 1).factorial : ℝ))) u := fun u => by
    have hs : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range n, t ^ j / (j.factorial : ℝ))
        (∑ j ∈ Finset.range n, (j : ℝ) * u ^ (j - 1) / (j.factorial : ℝ)) u := by
      have := HasDerivAt.sum fun j (_ : j ∈ Finset.range n) =>
        (hasDerivAt_pow j u).div_const (j.factorial : ℝ)
      simpa [← Finset.sum_fn] using this
    have he : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-u)) u :=
      ((hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)
    refine (he.mul hs).congr_deriv ?_
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have htele : (∑ j ∈ Finset.range (m + 1), (j : ℝ) * u ^ (j - 1) / (j.factorial : ℝ)) =
        ∑ j ∈ Finset.range m, u ^ j / (j.factorial : ℝ) := by
      rw [Finset.sum_range_succ']; simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hne : ((j : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]
    rw [htele, sum_range_succ, Nat.add_sub_cancel]; ring
  have hcomp : ∀ x ∈ Set.uIcc (1 : ℝ) h₀, HasDerivAt (gam ∘ ufn)
      (x * (ufn x ^ n * exp (-ufn x)) / ((n - 1).factorial : ℝ)) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x :=
      ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv (by push_cast; ring)
    have hu : HasDerivAt ufn (-x * ufn x) x :=
      (((hasDerivAt_exp _).comp x h1).const_mul A).congr_deriv (by simp only [ufn]; ring)
    refine ((hgam_deriv (ufn x)).comp x hu).congr_deriv ?_
    have hpow : ufn x ^ (n - 1) * ufn x = ufn x ^ n := by
      rw [← pow_succ, show n - 1 + 1 = n by omega]
    calc -(ufn x ^ (n - 1) * exp (-ufn x) / ((n - 1).factorial : ℝ)) * (-x * ufn x)
        = x * ((ufn x ^ (n - 1) * ufn x) * exp (-ufn x)) / ((n - 1).factorial : ℝ) := by ring
      _ = _ := by rw [hpow]
  have hcg : Continuous (fun x : ℝ =>
      x * (ufn x ^ n * exp (-ufn x)) / ((n - 1).factorial : ℝ)) := by fun_prop
  have hval : ∫ x in Ioc (1 : ℝ) h₀,
      x * (ufn x ^ n * exp (-ufn x)) / ((n - 1).factorial : ℝ) =
      gam (ufn h₀) - gam (ufn 1) := by
    rw [← intervalIntegral.integral_of_le hh]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp (hcg.intervalIntegrable 1 h₀)
  rw [hval]
  have h0 : 0 ≤ gam (ufn 1) :=
    mul_nonneg (exp_pos _).le (Finset.sum_nonneg fun _ _ => by positivity)
  have h1 : gam (ufn h₀) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg (by positivity) n)
      (exp_pos _).le).trans_eq (by rw [← exp_add, neg_add_cancel, exp_zero])
  linarith

private lemma expected_vertexCount_combine {n : ℕ} (hn : 2 ≤ n) {L C I : ℝ}
    (hL : 1 ≤ L) (hcomb : C * I ≤ (2 / (n : ℝ)) * (24 * sqrt (2 * L)) ^ n + 1 / (n : ℝ)) :
    C * sqrt (2 * (n : ℝ) / Real.pi) * I ≤ (40 * sqrt L) ^ n := by
  have hnge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h24 : 24 * sqrt (2 * L) ≤ 34 * sqrt L := by
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(sqrt_le_iff.mpr (by norm_num) :
      sqrt 2 ≤ 17 / 12)]) (sqrt_nonneg L)
  have hcoef : sqrt (2 * (n : ℝ) / Real.pi) * (2 / (n : ℝ)) ≤ 6 / 5 := by
    have hnp : (0 : ℝ) < (n : ℝ) := by positivity
    have hpi : 0 < Real.pi := pi_pos
    have hsq : (sqrt (2 * (n : ℝ) / Real.pi) * (2 / (n : ℝ))) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by
      rw [mul_pow, sq_sqrt (by positivity), div_pow,
        show 2 * (n : ℝ) / Real.pi * (2 ^ 2 / (n : ℝ) ^ 2) = 8 / ((n : ℝ) * Real.pi) by
          field_simp [hnp.ne', hpi.ne']; ring,
        div_le_iff₀ (mul_pos hnp hpi)]
      linarith [pi_bounds_elem.1, mul_le_mul_of_nonneg_right hnge2 hpi.le]
    exact le_of_sq_le_sq hsq (by norm_num)
  have h34_pow : (6 / 5 : ℝ) * (34 : ℝ) ^ n + 1 ≤ (40 : ℝ) ^ n := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
    have hk : (34 : ℝ) ^ k ≤ (40 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h1 : (1 : ℝ) ≤ (40 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_add, pow_add]; nlinarith
  calc C * sqrt (2 * (n : ℝ) / Real.pi) * I
      = sqrt (2 * (n : ℝ) / Real.pi) * (C * I) := by ring
    _ ≤ sqrt (2 * (n : ℝ) / Real.pi) *
          ((2 / (n : ℝ)) * (24 * sqrt (2 * L)) ^ n + 1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ ≤ (6 / 5) * (34 * sqrt L) ^ n + 1 := by
        rw [mul_add, ← mul_assoc]
        refine add_le_add (mul_le_mul hcoef (pow_le_pow_left₀ (by positivity) h24 n)
          (by positivity) (by norm_num)) ?_
        linarith [show sqrt (2 * (n : ℝ) / Real.pi) * (1 / (n : ℝ)) =
          (1 / 2) * (sqrt (2 * (n : ℝ) / Real.pi) * (2 / (n : ℝ))) by ring]
    _ ≤ ((6 / 5) * (34 : ℝ) ^ n + 1) * sqrt L ^ n := by
        rw [add_mul, mul_pow, ← mul_assoc, one_mul]
        exact add_le_add_right (one_le_pow₀ (one_le_sqrt.mpr hL)) _
    _ ≤ (40 : ℝ) ^ n * sqrt L ^ n := mul_le_mul_of_nonneg_right h34_pow (by positivity)
    _ = (40 * sqrt L) ^ n := (mul_pow _ _ _).symm

private lemma expected_vertexCount_le {n N : ℕ} (hn : 2 ≤ n)
    (hL : 400 * (n : ℝ) ≤ log (N : ℝ)) :
    ∫ X, (vertexCount X : ℝ) ∂gMeas n N ≤
      (40 * sqrt (log (N : ℝ))) ^ n := by
  set L : ℝ := log (N : ℝ)
  have hnge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLge : 800 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => by
    simp [L, h0] at hLge; linarith)
  have hexpL : exp L = (N : ℝ) := exp_log hNpos
  have hN_ge_2n : 2 * n ≤ N := by
    have : 2 * (n : ℝ) ≤ (N : ℝ) := by
      calc 2 * (n : ℝ) ≤ L := by linarith
        _ ≤ exp L := by linarith [add_one_le_exp L]
        _ = (N : ℝ) := hexpL
    exact_mod_cast this
  have hNn_ge : (N : ℝ) / 2 ≤ ((N - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : n ≤ N)]
    have : 2 * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_2n
    linarith
  rw [expected_vertexCount_eq_aux (by omega) (by omega)]
  set h₀ : ℝ := sqrt (2 * L)
  have hh₀_ge : 40 ≤ h₀ := le_sqrt_of_sq_le (by linarith)
  have hh₀_pos : 0 < h₀ := by linarith
  have hh₀_sq : h₀ ^ 2 = 2 * L := sq_sqrt (by positivity)
  set A : ℝ := ((N - n : ℕ) : ℝ) / (12 * h₀)
  have hA_pos : 0 < A := div_pos (by linarith) (by positivity)
  have hphi_le : ∀ h ∈ Ioc (0 : ℝ) h₀,
      stdNormalCDF h ^ (N - n) ≤ exp (-A * exp (-h ^ 2 / 2)) := by
    intro h hh
    have htail : exp (-h ^ 2 / 2) / (12 * h₀) ≤ 1 - stdNormalCDF h := by
      by_cases h1 : 1 ≤ h
      · refine (div_le_div_of_nonneg_left (exp_pos _).le (by positivity) ?_).trans
          (one_sub_stdNormalCDF_ge h1)
        linarith [hh.2]
      · have hlt : h < 1 := lt_of_not_ge h1
        have hstep1 : exp (-(1 : ℝ) ^ 2 / 2) / (12 * 1) ≤ 1 - stdNormalCDF h :=
          (one_sub_stdNormalCDF_ge le_rfl).trans (by linarith [stdNormalCDF_mono hlt.le])
        refine le_trans ?_ hstep1
        rw [mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
        have he1 : exp (1 / 2) ≤ h₀ := by
          have : exp (1 / 2) ≤ exp 1 := exp_le_exp.mpr (by norm_num)
          linarith [exp_one_lt]
        have : exp (-h ^ 2 / 2) ≤ exp (1 / 2) * exp (-(1 : ℝ) ^ 2 / 2) := by
          rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith [sq_nonneg h])
        nlinarith [exp_pos (-(1 : ℝ) ^ 2 / 2)]
    have h1 : stdNormalCDF h ≤ exp (-(exp (-h ^ 2 / 2) / (12 * h₀))) := by
      have := add_one_le_exp (-(exp (-h ^ 2 / 2) / (12 * h₀)))
      linarith
    calc stdNormalCDF h ^ (N - n)
        ≤ exp (-(exp (-h ^ 2 / 2) / (12 * h₀))) ^ (N - n) :=
          pow_le_pow_left₀ (stdNormalCDF_bounds h).1 h1 _
      _ = exp (-A * exp (-h ^ 2 / 2)) := by
          rw [← exp_nat_mul]; congr 1; simp only [A]; ring
  have hchoose_le : (Nat.choose N n : ℝ) ≤ (N : ℝ) ^ n / (n.factorial : ℝ) := by
    have hnat : Nat.choose N n * n.factorial ≤ N ^ n := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow N n
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]; exact_mod_cast hnat
  have hchoose_A : (Nat.choose N n : ℝ) ≤ (24 * h₀) ^ n * (A ^ n / (n.factorial : ℝ)) := by
    refine hchoose_le.trans ?_
    have hN24 : (N : ℝ) ≤ 24 * h₀ * A := by
      have : 12 * h₀ * A = ((N - n : ℕ) : ℝ) := mul_div_cancel₀ _ (by positivity)
      linarith
    rw [← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hNpos.le hN24 n) (by positivity)
  let f : ℝ → ℝ := fun h => exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (N - n)
  have hf_int : IntegrableOn f (Ioi 0) volume := by
    simpa [f] using integrableOn_gaussCapMoment 0 (by omega) (N - n)
  have hsplit : ∫ h in Ioi (0 : ℝ), f h =
      (∫ h in Ioc (0 : ℝ) 1, f h) + (∫ h in Ioc (1 : ℝ) h₀, f h) +
      (∫ h in Ioi h₀, f h) := by
    have hu1 : Ioc (0 : ℝ) 1 ∪ Ioc 1 h₀ = Ioc 0 h₀ :=
      Ioc_union_Ioc_eq_Ioc zero_le_one (by linarith)
    have hd1 : Disjoint (Ioc (0 : ℝ) 1) (Ioc 1 h₀) := Ioc_disjoint_Ioc_of_le le_rfl
    have hu2 : Ioc (0 : ℝ) h₀ ∪ Ioi h₀ = Ioi 0 := Ioc_union_Ioi_eq_Ioi hh₀_pos.le
    have hd2 : Disjoint (Ioc (0 : ℝ) h₀) (Ioi h₀) := Ioc_disjoint_Ioi_same
    rw [← setIntegral_union hd1 measurableSet_Ioc
      (hf_int.mono_set fun _ hx => hx.1) (hf_int.mono_set fun _ hx => zero_lt_one.trans hx.1),
      hu1, ← setIntegral_union hd2 measurableSet_Ioi
      (hf_int.mono_set fun _ hx => hx.1) (hf_int.mono_set fun _ hx => hh₀_pos.trans hx), hu2]
  have hI1 : (A ^ n / (n.factorial : ℝ)) * ∫ h in Ioc (0 : ℝ) 1, f h ≤ 1 / (n : ℝ) := by
    have hpt : ∀ h ∈ Ioc (0 : ℝ) 1, (A ^ n / (n.factorial : ℝ)) * f h ≤ 1 / (n : ℝ) := by
      intro h hh
      set u : ℝ := A * exp (-h ^ 2 / 2)
      have hu_pos : 0 < u := by positivity
      have hfu : A ^ n * f h ≤ u ^ n * exp (-u) := by
        have hp : stdNormalCDF h ^ (N - n) ≤ exp (-u) := by
          simpa only [u, neg_mul] using hphi_le h ⟨hh.1, hh.2.trans (by linarith)⟩
        have hpow : A ^ n * exp (-(n : ℝ) * h ^ 2 / 2) = u ^ n := by
          simp only [u, mul_pow, ← exp_nat_mul]; congr 1; ring
        calc A ^ n * f h = (A ^ n * exp (-(n : ℝ) * h ^ 2 / 2)) * stdNormalCDF h ^ (N - n) :=
              (mul_assoc _ _ _).symm
          _ ≤ u ^ n * exp (-u) := by
              rw [hpow]; exact mul_le_mul_of_nonneg_left hp (by positivity)
      have htay : u ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ exp u :=
        (single_le_sum (f := fun j => u ^ j / (j.factorial : ℝ)) (fun _ _ => by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)))).trans
          (sum_le_exp_of_nonneg hu_pos.le (n + 2))
      have hun : u ^ n * exp (-u) / (n.factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / u := by
        have h1 : u ^ (n + 1) * exp (-u) ≤ ((n + 1).factorial : ℝ) := by
          have := mul_le_mul_of_nonneg_right
            ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))).mp htay)
            (exp_pos (-u)).le
          rwa [mul_right_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul] at this
        have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)) hu_pos]
        calc u ^ n * exp (-u) * u = u ^ (n + 1) * exp (-u) := by ring
          _ ≤ ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := hfac ▸ h1
      have hu_ge : (n : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ u := by
        have hexp5 : L ^ 5 / 120 ≤ exp L := by
          have := sum_le_exp_of_nonneg hLpos.le 6
          refine le_trans ?_ this
          have h5 := single_le_sum (f := fun j => L ^ j / (j.factorial : ℝ))
            (fun _ _ => by positivity) (Finset.mem_range.mpr (show 5 < 6 by norm_num))
          simpa [Nat.factorial] using h5
        have hhe : exp (-h ^ 2 / 2) ≥ 1 / 2 := by
          have h1 : exp (-(1 : ℝ) / 2) ≤ exp (-h ^ 2 / 2) :=
            exp_le_exp.mpr (by nlinarith [hh.1, hh.2])
          have h2 : exp (1 / 2) ≤ 2 := by
            have : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
            nlinarith [exp_one_lt, exp_pos (1 / 2)]
          have h3 : (1 / 2 : ℝ) ≤ exp (-(1 : ℝ) / 2) := by
            rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, exp_neg, ← one_div]
            exact one_div_le_one_div_of_le (exp_pos _) h2
          linarith
        have hu_low : (N : ℝ) / (48 * h₀) ≤ u := by
          calc (N : ℝ) / (48 * h₀) = ((N : ℝ) / 2 / (12 * h₀)) * (1 / 2) := by ring
            _ ≤ A * exp (-h ^ 2 / 2) := mul_le_mul
                (div_le_div_of_nonneg_right hNn_ge (by positivity)) hhe (by norm_num) hA_pos.le
        have hpoly : (n : ℝ) * ((n + 1 : ℕ) : ℝ) * (48 * h₀) ≤ L ^ 5 / 120 := by
          have hnL : (n : ℝ) ≤ L / 400 := by linarith
          have hn1L : ((n + 1 : ℕ) : ℝ) ≤ L / 200 := by push_cast; linarith
          have hhL : h₀ ≤ L := by
            rw [← sqrt_sq hLpos.le]; exact sqrt_le_sqrt (by nlinarith)
          have hprod : (n : ℝ) * ((n + 1 : ℕ) : ℝ) * (48 * h₀) ≤ (L / 400) * (L / 200) * (48 * L) :=
            mul_le_mul (mul_le_mul hnL hn1L (by positivity) (by positivity))
              (by linarith) (by positivity) (by positivity)
          have hL2 : (48 : ℝ) / 80000 ≤ L ^ 2 / 120 := by nlinarith
          calc (n : ℝ) * ((n + 1 : ℕ) : ℝ) * (48 * h₀)
              ≤ (48 / 80000) * L ^ 3 := by linarith
            _ ≤ (L ^ 2 / 120) * L ^ 3 := mul_le_mul_of_nonneg_right hL2 (by positivity)
            _ = L ^ 5 / 120 := by ring
        refine le_trans ?_ hu_low
        rw [le_div_iff₀ (by positivity), ← hexpL]; exact hpoly.trans hexp5
      calc (A ^ n / (n.factorial : ℝ)) * f h
          = A ^ n * f h / (n.factorial : ℝ) := by ring
        _ ≤ u ^ n * exp (-u) / (n.factorial : ℝ) :=
            div_le_div_of_nonneg_right hfu (by positivity)
        _ ≤ ((n + 1 : ℕ) : ℝ) / u := hun
        _ ≤ 1 / (n : ℝ) := by
            rw [div_le_div_iff₀ hu_pos (by positivity), one_mul, mul_comm]; exact hu_ge
    rw [← integral_const_mul]
    calc ∫ h in Ioc (0 : ℝ) 1, (A ^ n / (n.factorial : ℝ)) * f h
        ≤ ∫ _h in Ioc (0 : ℝ) 1, (1 / (n : ℝ)) :=
          setIntegral_mono_on ((hf_int.mono_set fun _ hx => hx.1).const_mul _)
            (integrableOn_const (by simp)) measurableSet_Ioc hpt
      _ = 1 / (n : ℝ) := by simp [volume_real_Ioc_of_le zero_le_one]
  have hI2 : (A ^ n / (n.factorial : ℝ)) * ∫ h in Ioc (1 : ℝ) h₀, f h ≤ 1 / (n : ℝ) := by
    let ufn : ℝ → ℝ := fun h => A * exp (-h ^ 2 / 2)
    have hcg : Continuous (fun x : ℝ =>
        x * (ufn x ^ n * exp (-ufn x)) / ((n - 1).factorial : ℝ)) := by fun_prop
    have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [Nat.factorial_succ]
    rw [← integral_const_mul]
    calc ∫ h in Ioc (1 : ℝ) h₀, (A ^ n / (n.factorial : ℝ)) * f h
        ≤ ∫ h in Ioc (1 : ℝ) h₀, (1 / (n : ℝ)) *
            (h * (ufn h ^ n * exp (-ufn h)) / ((n - 1).factorial : ℝ)) := by
          refine setIntegral_mono_on
            ((hf_int.mono_set fun _ hx => zero_lt_one.trans hx.1).const_mul _)
            ((hcg.const_mul _).integrableOn_Ioc) measurableSet_Ioc fun h hh => ?_
          have hp : stdNormalCDF h ^ (N - n) ≤ exp (-ufn h) := by
            simpa only [ufn, neg_mul] using hphi_le h ⟨zero_lt_one.trans hh.1, hh.2⟩
          have hpow : A ^ n * exp (-(n : ℝ) * h ^ 2 / 2) = ufn h ^ n := by
            simp only [ufn, mul_pow, ← exp_nat_mul]; congr 1; ring
          have h1 : A ^ n * f h ≤ h * (ufn h ^ n * exp (-ufn h)) := by
            calc A ^ n * f h = ufn h ^ n * stdNormalCDF h ^ (N - n) := by rw [← hpow, mul_assoc]
              _ ≤ 1 * (ufn h ^ n * exp (-ufn h)) := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left hp (by positivity)
              _ ≤ h * (ufn h ^ n * exp (-ufn h)) :=
                  mul_le_mul_of_nonneg_right hh.1.le (by positivity)
          rw [hfac, show A ^ n / ((n : ℝ) * ((n - 1).factorial : ℝ)) * f h =
            (1 / (n : ℝ)) * (A ^ n * f h / ((n - 1).factorial : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity))
            (by positivity)
      _ ≤ 1 / (n : ℝ) := by
          rw [integral_const_mul]
          exact mul_le_of_le_one_right (by positivity)
            (incomplete_gamma_integral (by omega) hA_pos (by linarith))
  have hI3 : (Nat.choose N n : ℝ) * ∫ h in Ioi h₀, f h ≤ 1 / (n : ℝ) := by
    obtain ⟨hint_t, hftc⟩ := integral_Ioi_mul_exp_neg_sq (a := (n : ℝ)) (by positivity) hh₀_pos.le
    have hle_t : ∫ h in Ioi h₀, f h ≤ exp (-(n : ℝ) * h₀ ^ 2 / 2) / (n : ℝ) := by
      rw [← hftc]
      refine setIntegral_mono_on (hf_int.mono_set fun _ hx => hh₀_pos.trans hx) hint_t
        measurableSet_Ioi fun h hh => ?_
      have hb := stdNormalCDF_bounds h
      have h1 : (1 : ℝ) ≤ h := by linarith [show h₀ < h from hh]
      calc f h ≤ exp (-(n : ℝ) * h ^ 2 / 2) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hb.1 hb.2) (exp_pos _).le
        _ ≤ h * exp (-(n : ℝ) * h ^ 2 / 2) := by
            rw [mul_one]; exact le_mul_of_one_le_left (exp_pos _).le h1
    have hexp_h₀ : exp (-(n : ℝ) * h₀ ^ 2 / 2) = ((N : ℝ) ^ n)⁻¹ := by
      rw [hh₀_sq, show -(n : ℝ) * (2 * L) / 2 = -((n : ℝ) * L) by ring,
        exp_neg, exp_nat_mul, hexpL]
    calc (Nat.choose N n : ℝ) * ∫ h in Ioi h₀, f h
        ≤ ((N : ℝ) ^ n / (n.factorial : ℝ)) * (((N : ℝ) ^ n)⁻¹ / (n : ℝ)) :=
          mul_le_mul hchoose_le (hexp_h₀ ▸ hle_t)
            (setIntegral_nonneg measurableSet_Ioi fun h _ =>
              mul_nonneg (exp_pos _).le (pow_nonneg (stdNormalCDF_bounds h).1 _))
            (by positivity)
      _ = 1 / ((n.factorial : ℝ) * (n : ℝ)) := by
          have hne : (N : ℝ) ^ n ≠ 0 := by positivity
          field_simp [hne]
      _ ≤ 1 / (n : ℝ) := by
          have hf1 : (1 : ℝ) ≤ (n.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos n)
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (le_mul_of_one_le_left (by positivity) hf1)
  have h12_nn : 0 ≤ (∫ h in Ioc (0 : ℝ) 1, f h) + (∫ h in Ioc (1 : ℝ) h₀, f h) :=
    add_nonneg (setIntegral_nonneg measurableSet_Ioc fun h _ =>
        mul_nonneg (exp_pos _).le (pow_nonneg (stdNormalCDF_bounds h).1 _))
      (setIntegral_nonneg measurableSet_Ioc fun h _ =>
        mul_nonneg (exp_pos _).le (pow_nonneg (stdNormalCDF_bounds h).1 _))
  have hcomb : (Nat.choose N n : ℝ) * ∫ h in Ioi (0 : ℝ), f h ≤
      (2 / (n : ℝ)) * (24 * h₀) ^ n + 1 / (n : ℝ) := by
    rw [hsplit, mul_add]
    have hfirst : (Nat.choose N n : ℝ) *
        ((∫ h in Ioc (0 : ℝ) 1, f h) + (∫ h in Ioc (1 : ℝ) h₀, f h)) ≤
        (2 / (n : ℝ)) * (24 * h₀) ^ n := by
      calc (Nat.choose N n : ℝ) * _
          ≤ (24 * h₀) ^ n * ((A ^ n / (n.factorial : ℝ)) * (∫ h in Ioc (0 : ℝ) 1, f h) +
              (A ^ n / (n.factorial : ℝ)) * (∫ h in Ioc (1 : ℝ) h₀, f h)) := by
            rw [← mul_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hchoose_A h12_nn
        _ ≤ (24 * h₀) ^ n * (1 / (n : ℝ) + 1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hI1 hI2) (by positivity)
        _ = (2 / (n : ℝ)) * (24 * h₀) ^ n := by ring
    linarith
  exact expected_vertexCount_combine hn (by linarith) hcomb

private lemma gaussCapMoment_ibp {m M : ℕ} (hm : 1 ≤ m) (_hM : 1 ≤ M) :
    ((M : ℝ) / sqrt (2 * Real.pi)) * capMom 0 (m + 1) (M - 1) =
      (m : ℝ) * capMom 1 m M - (1 / 2 : ℝ) ^ M := by
  let g : ℝ → ℝ := fun h => exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M
  let d1 : ℝ → ℝ := fun h =>
    ((M : ℝ) / sqrt (2 * Real.pi)) *
      (1 * exp (-((m + 1 : ℕ) : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (M - 1))
  let d2 : ℝ → ℝ := fun h =>
    (m : ℝ) * (h ^ 1 * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M)
  have hd : ∀ h ∈ Ici (0 : ℝ), HasDerivAt g (d1 h - d2 h) h := by
    intro h _
    have he : HasDerivAt (fun t : ℝ => exp (-(m : ℝ) * t ^ 2 / 2))
        (-(m : ℝ) * h * exp (-(m : ℝ) * h ^ 2 / 2)) h := by
      have h1 : HasDerivAt (fun t : ℝ => -(m : ℝ) * t ^ 2 / 2) (-(m : ℝ) * h) h :=
        (((hasDerivAt_pow 2 h).const_mul (-(m : ℝ))).div_const 2).congr_deriv (by push_cast; ring)
      exact ((hasDerivAt_exp _).comp h h1).congr_deriv (by ring)
    have hp : HasDerivAt (fun t : ℝ => stdNormalCDF t ^ M)
        ((M : ℝ) * stdNormalCDF h ^ (M - 1) * gaussianPDFReal 0 1 h) h :=
      ((hasDerivAt_stdNormalCDF h).pow M).congr_deriv (by ring)
    refine (he.mul hp).congr_deriv ?_
    simp only [d1, d2, gaussianPDFReal_std, pow_one, one_mul, Nat.cast_add, Nat.cast_one,
      div_eq_mul_inv]
    have hexp : exp (-(m : ℝ) * h ^ 2 / 2) * exp (-h ^ 2 / 2) =
        exp (-((m : ℝ) + 1) * h ^ 2 / 2) := by rw [← exp_add]; congr 1; ring
    calc -(m : ℝ) * h * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M +
          exp (-(m : ℝ) * h ^ 2 / 2) * ((M : ℝ) * stdNormalCDF h ^ (M - 1) *
              ((sqrt (2 * Real.pi))⁻¹ * exp (-h ^ 2 / 2)))
        = (M : ℝ) * (sqrt (2 * Real.pi))⁻¹ *
            ((exp (-(m : ℝ) * h ^ 2 / 2) * exp (-h ^ 2 / 2)) * stdNormalCDF h ^ (M - 1)) -
          (m : ℝ) * (h * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M) := by ring
      _ = _ := by rw [hexp]; ring
  have hi1 : IntegrableOn d1 (Ioi 0) volume := IntegrableOn.congr_fun
      ((integrableOn_gaussCapMoment 0 (by omega : 1 ≤ m + 1) (M - 1)).const_mul
        ((M : ℝ) / sqrt (2 * Real.pi)))
      (fun _ _ => by simp only [d1, pow_zero]) measurableSet_Ioi
  have hi2 : IntegrableOn d2 (Ioi 0) volume :=
    (integrableOn_gaussCapMoment 1 hm M).const_mul (m : ℝ)
  have htend : Tendsto g atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_exp_atBot.comp <| (tendsto_const_nhds.neg_mul_atTop (show -(m : ℝ) / 2 < 0 by
            have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith)
          (tendsto_id.atTop_mul_atTop₀ tendsto_id)).congr fun t => by dsimp only [id]; ring)
      (Eventually.of_forall fun h =>
        mul_nonneg (exp_pos _).le (pow_nonneg (stdNormalCDF_bounds h).1 M))
      (Eventually.of_forall fun h =>
        mul_le_of_le_one_right (exp_pos _).le
          (pow_le_one₀ (stdNormalCDF_bounds h).1 (stdNormalCDF_bounds h).2))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hi1.sub hi2) htend
  have hg0 : g 0 = (1 / 2 : ℝ) ^ M := by simp [g, stdNormalCDF_zero]
  rw [integral_sub hi1 hi2, hg0, zero_sub] at hftc
  have hd1_eq : ∫ h in Ioi (0 : ℝ), d1 h =
      ((M : ℝ) / sqrt (2 * Real.pi)) * capMom 0 (m + 1) (M - 1) := by
    simp only [d1, capMom, pow_zero, integral_const_mul]
  have hd2_eq : ∫ h in Ioi (0 : ℝ), d2 h = (m : ℝ) * capMom 1 m M := by
    simp only [d2, capMom, integral_const_mul]
  linarith

private lemma gaussCapMoment_zero_ge {m M : ℕ} (hm : 1 ≤ m)
    (hL : 128 ≤ log ((M : ℝ) / (m : ℝ))) :
    (1 / sqrt (2 * log ((M : ℝ) / (m : ℝ)))) *
      exp (-(m : ℝ) * (log ((M : ℝ) / (m : ℝ)) + 3)) ≤
      capMom 0 m M := by
  have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set R : ℝ := (M : ℝ) / (m : ℝ)
  have hR_pos : 0 < R := by
    by_contra hle; have h0 := log_nonpos_iff (div_nonneg (Nat.cast_nonneg M) hmp.le)
    have : log R ≤ 0 := by
      rcases eq_or_lt_of_le (le_of_not_gt hle) with hr0 | hneg
      · simp [hr0]
      · linarith [div_nonneg (Nat.cast_nonneg M) hmp.le]
    linarith
  have hexpL : exp (log R) = R := exp_log hR_pos
  have hRM_eq : (M : ℝ) = (m : ℝ) * R := by rw [mul_comm]; exact (div_eq_iff hmp.ne').mp rfl
  set b : ℝ := sqrt (2 * log R)
  have hb_ge : 16 ≤ b := le_sqrt_of_sq_le (by linarith)
  have hb_pos : 0 < b := by linarith
  have hb_sq : b ^ 2 = 2 * log R := sq_sqrt (by linarith)
  have hsub : Ioc b (b + 1 / b) ⊆ Ioi 0 := fun _ hx => hb_pos.trans hx.1
  have h1 := setIntegral_mono_set (integrableOn_gaussCapMoment 0 hm M)
    ((ae_restrict_mem measurableSet_Ioi).mono fun h _ =>
      mul_nonneg (mul_nonneg (by simp) (exp_pos _).le)
        (pow_nonneg (stdNormalCDF_bounds h).1 M)) hsub.eventuallyLE
  have hphib : exp (-(m : ℝ)) ≤ stdNormalCDF b ^ M := by
    have hub := one_sub_stdNormalCDF_le hb_pos
    have he_b : exp (-b ^ 2 / 2) = 1 / R := by
      rw [hb_sq, show -(2 * log R) / 2 = -log R by ring, exp_neg, hexpL, one_div]
    have hsp : 1 ≤ sqrt (2 * Real.pi) := one_le_sqrt.mpr (by linarith [pi_bounds_elem.1])
    have hden : 2 * R ≤ R * (sqrt (2 * Real.pi) * b) :=
      (mul_comm (2 : ℝ) R) ▸ mul_le_mul_of_nonneg_left (by nlinarith) hR_pos.le
    have htail : 1 - stdNormalCDF b ≤ 1 / (2 * R) := by
      rw [he_b, div_div] at hub
      exact hub.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
    have hexp_1mx : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → exp (-2 * x) ≤ 1 - x := fun x hx0 hx1 => by
      have h1' : 1 / (1 + 2 * x) ≤ 1 - x := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
      have h2' : exp (-2 * x) ≤ 1 / (1 + 2 * x) := by
        rw [show -2 * x = -(2 * x) by ring, exp_neg, one_div]
        exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp (2 * x)])
      exact h2'.trans h1'
    have hR1 : (1 : ℝ) ≤ R := hexpL ▸ one_le_exp (by linarith)
    have hp1 : exp (-(1 / R)) ≤ stdNormalCDF b :=
      ((show exp (-(1 / R)) = exp (-2 * (1 / (2 * R))) by congr 1; ring).le.trans
        (hexp_1mx _ (by positivity)
          ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)))).trans
        (by linarith)
    calc exp (-(m : ℝ)) = exp (-(1 / R)) ^ M := by
          rw [← exp_nat_mul, hRM_eq]; congr 1; field_simp [hR_pos.ne']
      _ ≤ stdNormalCDF b ^ M := pow_le_pow_left₀ (exp_pos _).le hp1 M
  have hbb : b ≤ b + 1 / b := by linarith [show 0 < 1 / b by positivity]
  refine le_trans ?_ h1
  calc (1 / b) * exp (-(m : ℝ) * (log R + 3))
      = ∫ _h in Ioc b (b + 1 / b), exp (-(m : ℝ) * (log R + 3)) := by
        simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
          Set.univ_inter, volume_real_Ioc_of_le hbb, add_sub_cancel_left, smul_eq_mul]
    _ ≤ _ := setIntegral_mono_on (integrableOn_const (by simp))
        ((integrableOn_gaussCapMoment 0 hm M).mono_set hsub) measurableSet_Ioc fun h hh => by
          rw [pow_zero, one_mul,
            show -(m : ℝ) * (log R + 3) = -(m : ℝ) * (log R + 2) + -(m : ℝ) by ring,
            exp_add]
          refine mul_le_mul (exp_le_exp.mpr ?_)
            (hphib.trans (pow_le_pow_left₀ (stdNormalCDF_bounds b).1
              (stdNormalCDF_mono hh.1.le) M)) (exp_pos _).le (exp_pos _).le
          have hle : h ^ 2 ≤ (b + 1 / b) ^ 2 := sq_le_sq' (by linarith [hh.1]) hh.2
          have hexp' : (b + 1 / b) ^ 2 = b ^ 2 + 2 + 1 / b ^ 2 := by field_simp [hb_pos.ne']; ring
          have hinv : 1 / b ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (sq_nonneg b)
          have hsq : h ^ 2 ≤ 2 * log R + 4 := by linarith
          nlinarith

private lemma exp_ge_cube_div_six {u : ℝ} (hu : 0 ≤ u) : u ^ 3 / 6 ≤ exp u := by
  refine le_trans ?_ (sum_le_exp_of_nonneg hu 4)
  have := single_le_sum (f := fun j => u ^ j / (j.factorial : ℝ))
    (fun _ _ => by positivity) (Finset.mem_range.mpr (show 3 < 4 by norm_num))
  simpa [Nat.factorial] using this

private lemma gaussCapMoment_low_tail_le {m M : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 4) (hR_pos : 0 < (M : ℝ) / (m : ℝ))
    (hL_ge1 : 32 / δ ≤ log ((M : ℝ) / (m : ℝ)))
    (hL_ge2 : 400 / δ ^ 2 ≤ log ((M : ℝ) / (m : ℝ))) :
    (∫ h in Ioc (0 : ℝ) (sqrt ((2 - δ) * log ((M : ℝ) / (m : ℝ)))),
      h ^ 0 * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M) /
      capMom 0 m M ≤ δ / 8 := by
  have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  set R : ℝ := (M : ℝ) / (m : ℝ)
  have hδL : 32 ≤ δ * log R := by have := (div_le_iff₀ hδ0).mp hL_ge1; linarith
  have hL_num : 128 ≤ log R := by nlinarith
  have hL_pos : 0 < log R := by linarith
  have hRM_eq : (M : ℝ) = (m : ℝ) * R := by rw [mul_comm]; exact (div_eq_iff hmp.ne').mp rfl
  set a : ℝ := sqrt ((2 - δ) * log R)
  set b : ℝ := sqrt (2 * log R)
  have ha_ge : 1 ≤ a := one_le_sqrt.mpr (by nlinarith)
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := sqrt_pos.mpr (by linarith)
  have ha_sq : a ^ 2 = (2 - δ) * log R := sq_sqrt (by nlinarith)
  have hb_sq : b ^ 2 = 2 * log R := sq_sqrt (by linarith)
  have ha_le_b : a ≤ b := sqrt_le_sqrt (by nlinarith)
  have hJ0_ge := gaussCapMoment_zero_ge hm hL_num
  set K : ℝ := exp (δ * log R / 2) / (12 * a)
  have hphia : stdNormalCDF a ^ M ≤ exp (-(m : ℝ) * K) := by
    have hlb := one_sub_stdNormalCDF_ge ha_ge
    have h1 : stdNormalCDF a ≤ exp (-(exp (-a ^ 2 / 2) / (12 * a))) := by
      linarith [add_one_le_exp (-(exp (-a ^ 2 / 2) / (12 * a)))]
    refine (pow_le_pow_left₀ (stdNormalCDF_bounds a).1 h1 M).trans_eq ?_
    rw [← exp_nat_mul, hRM_eq]; congr 1
    have hr_eq : R * exp (-a ^ 2 / 2) = exp (δ * log R / 2) := by
      conv_lhs => rw [← exp_log hR_pos]
      rw [← exp_add, ha_sq]; congr 1; ring
    simp only [K]; rw [← hr_eq]; ring
  have hI : (∫ h in Ioc (0 : ℝ) a,
      h ^ 0 * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M) ≤
      a * exp (-(m : ℝ) * K) := by
    refine (setIntegral_mono_on ((integrableOn_gaussCapMoment 0 hm M).mono_set fun _ hx => hx.1)
      (integrableOn_const (C := exp (-(m : ℝ) * K)) measure_Ioc_lt_top.ne)
      measurableSet_Ioc fun h hh => ?_).trans_eq ?_
    · rw [pow_zero, one_mul]
      exact (mul_le_mul (exp_le_one_iff.mpr (by nlinarith [mul_nonneg hmp.le (sq_nonneg h)]))
        (pow_le_pow_left₀ (stdNormalCDF_bounds h).1 (stdNormalCDF_mono hh.2) M)
        (pow_nonneg (stdNormalCDF_bounds h).1 M) zero_le_one).trans (by rw [one_mul]; exact hphia)
    · simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
        Set.univ_inter, volume_real_Ioc_of_le ha_pos.le, sub_zero, smul_eq_mul]
  have hbig : 2 * log R + 3 ≤ K := by
    rw [le_div_iff₀ (by positivity)]
    have h3 := exp_ge_cube_div_six (show 0 ≤ δ * log R / 2 by positivity)
    have hd2L : 400 ≤ δ ^ 2 * log R := by
      have := (div_le_iff₀ (sq_pos_of_pos hδ0)).mp hL_ge2; linarith
    have hsq' : 400 * log R ≤ (δ * log R) ^ 2 :=
      (mul_le_mul_of_nonneg_right hd2L hL_pos.le).trans_eq (by ring)
    have hb_dL : 14 * b ≤ δ * log R :=
      le_of_sq_le_sq (by rw [mul_pow, hb_sq]; linarith) (by positivity)
    have hstep : (2 * log R + 3) * (12 * a) ≤ 30 * log R * b :=
      (mul_le_mul (by linarith : 2 * log R + 3 ≤ (5 / 2) * log R)
        (by linarith : 12 * a ≤ 12 * b) (by positivity) (by positivity)).trans_eq (by ring)
    have hprod := mul_le_mul hsq' hb_dL (by positivity) (by positivity)
    linarith [mul_pos hL_pos hb_pos,
      show (δ * log R / 2) ^ 3 / 6 = (δ * log R) ^ 2 * (δ * log R) / 48 by ring]
  calc _ ≤ (a * exp (-(m : ℝ) * K)) / ((1 / b) * exp (-(m : ℝ) * (log R + 3))) :=
        div_le_div₀ (by positivity) hI (by positivity) hJ0_ge
    _ = a * b * exp ((m : ℝ) * (log R + 3 - K)) := by
        rw [div_eq_mul_inv, mul_inv, inv_div, div_one, ← exp_neg,
          show a * exp (-(m : ℝ) * K) * (b * exp (-(-(m : ℝ) * (log R + 3)))) =
            a * b * (exp (-(m : ℝ) * K) * exp ((m : ℝ) * (log R + 3))) by ring,
          ← exp_add]
        congr 2; ring
    _ ≤ b ^ 2 * exp (-log R) :=
        mul_le_mul (by nlinarith) (exp_le_exp.mpr (by nlinarith))
          (exp_pos _).le (by positivity)
    _ ≤ δ / 8 := by
        rw [hb_sq, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
        have h3 := mul_le_mul_of_nonneg_left (exp_ge_cube_div_six hL_pos.le) hδ0.le
        have h1 : (16 : ℝ) ≤ (δ * log R) * (log R / 6) :=
          (show (16 : ℝ) ≤ 32 * (128 / 6) by norm_num).trans
            (mul_le_mul hδL (by linarith) (by norm_num) (by positivity))
        have h2 : 16 * log R ≤ δ * (log R ^ 3 / 6) :=
          (mul_le_mul_of_nonneg_right h1 hL_pos.le).trans_eq (by ring)
        linarith

private lemma gaussCapMoment_up_tail_le {m M : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 4) (hL_ge1 : 32 / δ ≤ log ((M : ℝ) / (m : ℝ)))
    (hL_ge2 : 400 / δ ^ 2 ≤ log ((M : ℝ) / (m : ℝ))) :
    (∫ h in Ioi (sqrt ((2 + δ) * log ((M : ℝ) / (m : ℝ)))),
      h ^ 1 * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M) /
      capMom 0 m M ≤ δ / 8 := by
  have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  set R : ℝ := (M : ℝ) / (m : ℝ)
  have hδL : 32 ≤ δ * log R := by have := (div_le_iff₀ hδ0).mp hL_ge1; linarith
  have hL_num : 128 ≤ log R := by nlinarith
  set b : ℝ := sqrt (2 * log R)
  set c : ℝ := sqrt ((2 + δ) * log R)
  have hb_pos : 0 < b := sqrt_pos.mpr (by linarith)
  have hc_pos : 0 < c := sqrt_pos.mpr (by nlinarith)
  have hb_sq : b ^ 2 = 2 * log R := sq_sqrt (by linarith)
  have hc_sq : c ^ 2 = (2 + δ) * log R := sq_sqrt (by nlinarith)
  have hJ0_ge := gaussCapMoment_zero_ge hm hL_num
  obtain ⟨hint_t, hftc⟩ := integral_Ioi_mul_exp_neg_sq hmp hc_pos.le
  have hI : (∫ h in Ioi c, h ^ 1 * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M) ≤
      exp (-(m : ℝ) * c ^ 2 / 2) :=
    (setIntegral_mono_on
      ((integrableOn_gaussCapMoment 1 hm M).mono_set fun _ hx => hc_pos.trans hx)
      hint_t measurableSet_Ioi fun h hh => by
        have hhp : 0 < h := hc_pos.trans hh
        rw [pow_one]
        exact mul_le_of_le_one_right (mul_nonneg hhp.le (exp_pos _).le)
          (pow_le_one₀ (stdNormalCDF_bounds h).1 (stdNormalCDF_bounds h).2)).trans
      (hftc.trans_le (div_le_self (exp_pos _).le hm1))
  calc _ ≤ exp (-(m : ℝ) * c ^ 2 / 2) / ((1 / b) * exp (-(m : ℝ) * (log R + 3))) :=
        div_le_div₀ (exp_pos _).le hI (by positivity) hJ0_ge
    _ = b * exp ((m : ℝ) * (3 - δ * log R / 2)) := by
        rw [hc_sq, div_eq_mul_inv, mul_inv, inv_div, div_one, ← exp_neg,
          mul_comm b, ← mul_assoc, ← exp_add, mul_comm _ b]
        congr 2; ring
    _ ≤ b * exp (-(δ * log R / 4)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hb_pos.le
    _ ≤ δ / 8 := by
        rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
        have h3 := mul_le_mul_of_nonneg_left
          (exp_ge_cube_div_six (show 0 ≤ δ * log R / 4 by positivity)) hδ0.le
        have hd2L : 400 ≤ δ ^ 2 * log R := by
          have := (div_le_iff₀ (sq_pos_of_pos hδ0)).mp hL_ge2; linarith
        have hL_pos : 0 < log R := by linarith
        have hsq' : 400 * log R ≤ (δ * log R) ^ 2 :=
          (mul_le_mul_of_nonneg_right hd2L hL_pos.le).trans_eq (by ring)
        have hb_dL : 14 * b ≤ δ * log R :=
          le_of_sq_le_sq (by rw [mul_pow, hb_sq]; linarith) (by positivity)
        have h4 : (12800 : ℝ) ≤ δ * (δ * log R) ^ 2 :=
          (show (12800 : ℝ) = 400 * 32 by norm_num).trans_le
            ((mul_le_mul hd2L hδL (by norm_num) (by positivity)).trans_eq (by ring))
        have hbig' : (8 : ℝ) ≤ (δ * (δ * log R) ^ 2 / 384) * 14 := by linarith
        have hstep1 := mul_le_mul_of_nonneg_right hbig' hb_pos.le
        have hstep2 := mul_le_mul_of_nonneg_left hb_dL
          (show 0 ≤ δ * (δ * log R) ^ 2 / 384 by linarith)
        have hid : (δ * (δ * log R) ^ 2 / 384) * (14 * b) =
            ((δ * (δ * log R) ^ 2 / 384) * 14) * b := by ring
        have hid2 : (δ * (δ * log R) ^ 2 / 384) * (δ * log R) =
            δ * ((δ * log R / 4) ^ 3 / 6) := by ring
        linarith

private lemma gaussCapMoment_extra_tails_le {m M : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hR_pos : 0 < (M : ℝ) / (m : ℝ))
    (hL_ge1 : 32 / δ ≤ log ((M : ℝ) / (m : ℝ)))
    (hL_num : 128 ≤ log ((M : ℝ) / (m : ℝ))) :
    (1 / 2 : ℝ) ^ M / ((m : ℝ) * capMom 0 m M) ≤ δ ∧
    (3 : ℝ) ^ m * (2 / 3 : ℝ) ^ (m + M - 1) /
      (sqrt (2 * (m : ℝ) / Real.pi) * capMom 0 m M) ≤ δ := by
  have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  set R : ℝ := (M : ℝ) / (m : ℝ)
  have hδL : 32 ≤ δ * log R := by have := (div_le_iff₀ hδ0).mp hL_ge1; linarith
  have hL_pos : 0 < log R := by linarith
  have hRM_eq : (M : ℝ) = (m : ℝ) * R := by rw [mul_comm]; exact (div_eq_iff hmp.ne').mp rfl
  set b : ℝ := sqrt (2 * log R)
  have hb_pos : 0 < b := sqrt_pos.mpr (by linarith)
  have hJ0_ge := gaussCapMoment_zero_ge hm hL_num
  have h3R : log R ^ 3 / 6 ≤ R :=
    (exp_ge_cube_div_six hL_pos.le).trans_eq (exp_log hR_pos)
  have hL2 : 128 * log R ≤ log R ^ 2 :=
    (mul_le_mul_of_nonneg_right hL_num hL_pos.le).trans_eq (sq _).symm
  have hL3 : 128 * 128 * log R ≤ log R ^ 3 :=
    calc 128 * 128 * log R = 128 * (128 * log R) := by ring
      _ ≤ 128 * log R ^ 2 := mul_le_mul_of_nonneg_left hL2 (by norm_num)
      _ ≤ log R * log R ^ 2 := mul_le_mul_of_nonneg_right hL_num (sq_nonneg _)
      _ = log R ^ 3 := by ring
  have h2bR : 2 * b * exp (-log R) ≤ δ := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), exp_log hR_pos]
    have hbl : b ≤ log R := by
      rw [← sqrt_sq hL_pos.le]
      exact sqrt_le_sqrt
        ((mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 128) hL_pos.le).trans hL2)
    have h1 : 2 * log R ≤ (δ * log R) * (log R ^ 2 / 6) :=
      (show 2 * log R ≤ 32 * (log R ^ 2 / 6) by linarith).trans
        (mul_le_mul_of_nonneg_right hδL (by positivity))
    linarith [mul_le_mul_of_nonneg_left h3R hδ0.le,
      show δ * (log R ^ 3 / 6) = (δ * log R) * (log R ^ 2 / 6) by ring]
  refine ⟨?_, ?_⟩
  · have hpow2 : (1 / 2 : ℝ) ^ M ≤ exp (-(m : ℝ) * (R / 2)) := by
      rw [show (1 / 2 : ℝ) ^ M = exp ((M : ℝ) * (-log 2)) by
        rw [exp_nat_mul, exp_neg, exp_log two_pos, one_div], hRM_eq]
      exact exp_le_exp.mpr (by
        have h2 : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_bounds_elem.1]
        have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hmp.le hR_pos.le); linarith)
    calc (1 / 2 : ℝ) ^ M / ((m : ℝ) * capMom 0 m M)
        ≤ exp (-(m : ℝ) * (R / 2)) /
            (1 * ((1 / b) * exp (-(m : ℝ) * (log R + 3)))) :=
          div_le_div₀ (exp_pos _).le hpow2 (by positivity)
            (mul_le_mul hm1 hJ0_ge (by positivity) hmp.le)
      _ = b * exp ((m : ℝ) * (log R + 3 - R / 2)) := by
          rw [one_mul, div_eq_mul_inv, mul_inv, inv_div, div_one, ← exp_neg,
            mul_comm b, ← mul_assoc, ← exp_add, mul_comm _ b]; congr 2; ring
      _ ≤ b * exp (-log R) := mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (by
            have hneg : log R + 3 - R / 2 ≤ -log R := by linarith
            exact (mul_le_mul_of_nonpos_right hm1 (by linarith)).trans (by linarith)))
          hb_pos.le
      _ ≤ δ := (by linarith [mul_pos hb_pos (exp_pos (-log R))] :
          b * exp (-log R) ≤ 2 * b * exp (-log R)).trans h2bR
  · have h23 : (2 / 3 : ℝ) ≤ exp (-1 / 3) := by
      linarith [add_one_le_exp (-1 / 3 : ℝ)]
    have h3e : (3 : ℝ) ≤ exp 2 := by
      have he : (2 : ℝ) < exp 1 := by linarith [exp_one_gt]
      calc (3 : ℝ) ≤ 2 ^ 2 := by norm_num
        _ ≤ exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he.le 2
        _ = exp 2 := by rw [← exp_nat_mul]; norm_num
    have hmM : (M : ℝ) ≤ ((m + M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ m + M - 1)
    have hnum : (3 : ℝ) ^ m * (2 / 3 : ℝ) ^ (m + M - 1) ≤ exp ((m : ℝ) * (2 - R / 3)) :=
      ((mul_le_mul (pow_le_pow_left₀ (by norm_num) h3e m)
        (pow_le_pow_left₀ (by norm_num) h23 _) (by positivity) (by positivity)).trans_eq
          (by rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add])).trans
        (exp_le_exp.mpr (by linarith))
    have hcoef : (1 / 2 : ℝ) ≤ sqrt (2 * (m : ℝ) / Real.pi) := le_sqrt_of_sq_le (by
        rw [div_pow, one_pow, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 2) pi_pos]
        linarith [pi_bounds_elem.2])
    calc _ ≤ exp ((m : ℝ) * (2 - R / 3)) /
            ((1 / 2) * ((1 / b) * exp (-(m : ℝ) * (log R + 3)))) :=
          div_le_div₀ (exp_pos _).le hnum (by positivity)
            (mul_le_mul hcoef hJ0_ge (by positivity) (sqrt_nonneg _))
      _ = 2 * b * exp ((m : ℝ) * (log R + 5 - R / 3)) := by
          rw [div_eq_mul_inv, mul_inv, mul_inv, inv_div, inv_div, div_one, div_one, ← exp_neg,
            show exp ((m : ℝ) * (2 - R / 3)) *
              (2 * (b * exp (-(-(m : ℝ) * (log R + 3))))) =
              2 * b * (exp ((m : ℝ) * (2 - R / 3)) *
                exp ((m : ℝ) * (log R + 3))) by ring, ← exp_add]
          congr 2; ring
      _ ≤ 2 * b * exp (-log R) := mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (by
            have hneg : log R + 5 - R / 3 ≤ -log R := by linarith
            exact (mul_le_mul_of_nonpos_right hm1 (by linarith)).trans (by linarith)))
          (by positivity)
      _ ≤ δ := h2bR

private lemma gaussCapMoment_ratio_uniform {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∃ R₀ : ℝ, 4 ≤ R₀ ∧ ∀ m M : ℕ, 1 ≤ m → R₀ * (m : ℝ) ≤ (M : ℝ) →
      let R : ℝ := (M : ℝ) / (m : ℝ)
      let J0 : ℝ := capMom 0 m M
      let J1 : ℝ := capMom 1 m M
      sqrt ((2 - 2 * δ) * log R) ≤ J1 / J0 ∧
      J1 / J0 ≤ sqrt ((2 + 2 * δ) * log R) ∧
      (1 / 2 : ℝ) ^ M / ((m : ℝ) * J0) ≤ δ ∧
      (3 : ℝ) ^ m * (2 / 3 : ℝ) ^ (m + M - 1) /
        (sqrt (2 * (m : ℝ) / Real.pi) * J0) ≤ δ := by
  let L₀ : ℝ := max (32 / δ) (400 / δ ^ 2)
  refine ⟨exp L₀, by
      have : (2 : ℝ) ≤ L₀ := le_max_of_le_left (by
        have : (32 : ℝ) / 1 ≤ 32 / δ := div_le_div_of_nonneg_left (by norm_num) hδ0 (by linarith)
        linarith)
      have he : (2 : ℝ) < exp 1 := by linarith [exp_one_gt]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he.le 2
        _ = exp 2 := by rw [← exp_nat_mul]; norm_num
        _ ≤ exp L₀ := exp_le_exp.mpr this, ?_⟩
  intro m M hm hRM
  have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  set R : ℝ := (M : ℝ) / (m : ℝ)
  have hR_ge : exp L₀ ≤ R := (le_div_iff₀ hmp).mpr hRM
  have hR_pos : 0 < R := (exp_pos L₀).trans_le hR_ge
  have hL_ge : L₀ ≤ log R := by
    rw [← log_exp L₀]; exact log_le_log (exp_pos L₀) hR_ge
  have hL_ge1 : 32 / δ ≤ log R := (le_max_left _ _).trans hL_ge
  have hL_ge2 : 400 / δ ^ 2 ≤ log R := (le_max_right _ _).trans hL_ge
  have hδL : 32 ≤ δ * log R := by have := (div_le_iff₀ hδ0).mp hL_ge1; linarith
  have hL_num : 128 ≤ log R := by nlinarith
  have hL_pos : 0 < log R := by linarith
  have hexpL : exp (log R) = R := exp_log hR_pos
  have hRM_eq : (M : ℝ) = (m : ℝ) * R := by rw [mul_comm]; exact (div_eq_iff hmp.ne').mp rfl
  have hexp3 : ∀ u : ℝ, 0 ≤ u → u ^ 3 / 6 ≤ exp u := fun u hu => by
    refine le_trans ?_ (sum_le_exp_of_nonneg hu 4)
    have := single_le_sum (f := fun j => u ^ j / (j.factorial : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (show 3 < 4 by norm_num))
    simpa [Nat.factorial] using this
  set a : ℝ := sqrt ((2 - δ) * log R)
  set b : ℝ := sqrt (2 * log R)
  set c : ℝ := sqrt ((2 + δ) * log R)
  have ha_ge : 1 ≤ a := one_le_sqrt.mpr (by nlinarith)
  have hb_ge : 16 ≤ b := le_sqrt_of_sq_le (by linarith)
  have hc_ge : 1 ≤ c := one_le_sqrt.mpr (by nlinarith)
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hc_pos : 0 < c := by linarith
  have ha_sq : a ^ 2 = (2 - δ) * log R := sq_sqrt (by nlinarith)
  have hb_sq : b ^ 2 = 2 * log R := sq_sqrt (by positivity)
  have hc_sq : c ^ 2 = (2 + δ) * log R := sq_sqrt (by positivity)
  have ha_le_b : a ≤ b := sqrt_le_sqrt (by nlinarith)
  have hb_le_c : b ≤ c := sqrt_le_sqrt (by nlinarith)
  have hJ0_pos : 0 < capMom 0 m M := gaussCapMoment_pos 0 hm M
  have hJ0_ge : (1 / b) * exp (-(m : ℝ) * (log R + 3)) ≤ capMom 0 m M :=
    gaussCapMoment_zero_ge hm hL_num
  let fk (k : ℕ) (h : ℝ) : ℝ := h ^ k * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M
  have hlow_tail : (∫ h in Ioc (0 : ℝ) a, fk 0 h) / capMom 0 m M ≤ δ / 8 :=
    gaussCapMoment_low_tail_le hm hδ0 hδ1 hR_pos hL_ge1 hL_ge2
  have hup_tail1 : (∫ h in Ioi c, fk 1 h) / capMom 0 m M ≤ δ / 8 :=
    gaussCapMoment_up_tail_le hm hδ0 hδ1 hL_ge1 hL_ge2
  have hup_tail0 : (∫ h in Ioi c, fk 0 h) / capMom 0 m M ≤ δ / 8 := by
    refine (div_le_div_of_nonneg_right ?_ hJ0_pos.le).trans hup_tail1
    refine setIntegral_mono_on
      ((integrableOn_gaussCapMoment 0 hm M).mono_set fun _ hx => hc_pos.trans hx)
      ((integrableOn_gaussCapMoment 1 hm M).mono_set fun _ hx => hc_pos.trans hx)
      measurableSet_Ioi fun h hh => ?_
    have : 1 ≤ h := hc_ge.trans (le_of_lt hh)
    simp only [fk, pow_zero, pow_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (exp_pos _).le)
      (pow_nonneg (stdNormalCDF_bounds h).1 M)
  have hsplit_k : ∀ k : ℕ, capMom k m M =
      (∫ h in Ioc (0 : ℝ) a, fk k h) + (∫ h in Ioc a c, fk k h) +
      (∫ h in Ioi c, fk k h) := fun k => by
    have hi := integrableOn_gaussCapMoment k hm M
    have hac : a ≤ c := ha_le_b.trans hb_le_c
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi.mono_set fun _ hx => hx.1) (hi.mono_set fun _ hx => ha_pos.trans hx.1),
      Ioc_union_Ioc_eq_Ioc ha_pos.le hac,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi.mono_set fun _ hx => hx.1) (hi.mono_set fun _ hx => hc_pos.trans hx),
      Ioc_union_Ioi_eq_Ioi hc_pos.le]
    rfl
  have hfk_nn : ∀ (k : ℕ) {h : ℝ}, 0 < h → 0 ≤ fk k h := fun k {h} hh =>
    mul_nonneg (mul_nonneg (pow_nonneg hh.le k) (exp_pos _).le)
      (pow_nonneg (stdNormalCDF_bounds h).1 M)
  have hrat_low : sqrt ((2 - 2 * δ) * log R) ≤
      capMom 1 m M / capMom 0 m M := by
    have hmid : a * ∫ h in Ioc a c, fk 0 h ≤ capMom 1 m M := by
      rw [hsplit_k 1, ← integral_const_mul]
      have h1 : 0 ≤ ∫ h in Ioc (0 : ℝ) a, fk 1 h :=
        setIntegral_nonneg measurableSet_Ioc fun _ hx => hfk_nn 1 hx.1
      have h3 : 0 ≤ ∫ h in Ioi c, fk 1 h :=
        setIntegral_nonneg measurableSet_Ioi fun _ hx => hfk_nn 1 (hc_pos.trans hx)
      have h2 : ∫ h in Ioc a c, a * fk 0 h ≤ ∫ h in Ioc a c, fk 1 h := setIntegral_mono_on
          (((integrableOn_gaussCapMoment 0 hm M).mono_set
            fun _ hx => ha_pos.trans hx.1).const_mul a)
          ((integrableOn_gaussCapMoment 1 hm M).mono_set fun _ hx => ha_pos.trans hx.1)
          measurableSet_Ioc fun h hh => by
            dsimp only [fk]; rw [pow_zero, pow_one, one_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_right hh.1.le
              (mul_nonneg (exp_pos _).le (pow_nonneg (stdNormalCDF_bounds h).1 M))
      linarith
    have hmid_div : 1 - δ / 4 ≤ (∫ h in Ioc a c, fk 0 h) / capMom 0 m M := by
      have hsum : (∫ h in Ioc (0 : ℝ) a, fk 0 h) / capMom 0 m M +
          (∫ h in Ioc a c, fk 0 h) / capMom 0 m M +
          (∫ h in Ioi c, fk 0 h) / capMom 0 m M = 1 := by
        rw [← add_div, ← add_div, ← hsplit_k 0, div_self hJ0_pos.ne']
      linarith
    have hsq : sqrt ((2 - 2 * δ) * log R) ≤ a * (1 - δ / 4) := by
      rw [← sqrt_sq (show 0 ≤ 1 - δ / 4 by linarith), ← sqrt_mul (by nlinarith)]
      have hcf : 2 - 2 * δ ≤ (2 - δ) * (1 - δ / 4) ^ 2 := by nlinarith
      exact sqrt_le_sqrt
        ((mul_le_mul_of_nonneg_right hcf hL_pos.le).trans_eq (mul_right_comm _ _ _))
    calc sqrt ((2 - 2 * δ) * log R)
        ≤ a * (1 - δ / 4) := hsq
      _ ≤ a * ((∫ h in Ioc a c, fk 0 h) / capMom 0 m M) :=
          mul_le_mul_of_nonneg_left hmid_div ha_pos.le
      _ = (a * ∫ h in Ioc a c, fk 0 h) / capMom 0 m M := (mul_div_assoc _ _ _).symm
      _ ≤ capMom 1 m M / capMom 0 m M := div_le_div_of_nonneg_right hmid hJ0_pos.le
  have hrat_up : capMom 1 m M / capMom 0 m M ≤
      sqrt ((2 + 2 * δ) * log R) := by
    have h0c : ∫ h in Ioc (0 : ℝ) c, fk 1 h ≤ c * capMom 0 m M := by
      have hle1 : ∫ h in Ioc (0 : ℝ) c, fk 1 h ≤ c * ∫ h in Ioc (0 : ℝ) c, fk 0 h := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on
          ((integrableOn_gaussCapMoment 1 hm M).mono_set fun _ hx => hx.1)
          (((integrableOn_gaussCapMoment 0 hm M).mono_set fun _ hx => hx.1).const_mul c)
          measurableSet_Ioc fun h hh => by
            dsimp only [fk]; rw [pow_zero, pow_one, one_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_right hh.2
              (mul_nonneg (exp_pos _).le (pow_nonneg (stdNormalCDF_bounds h).1 M))
      have hle2 : ∫ h in Ioc (0 : ℝ) c, fk 0 h ≤ capMom 0 m M :=
        setIntegral_mono_set (integrableOn_gaussCapMoment 0 hm M)
          ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => hfk_nn 0 hx)
          (Ioc_subset_Ioi_self).eventuallyLE
      exact hle1.trans (mul_le_mul_of_nonneg_left hle2 hc_pos.le)
    have hsplit1 : capMom 1 m M =
        (∫ h in Ioc (0 : ℝ) c, fk 1 h) + (∫ h in Ioi c, fk 1 h) := by
      have hi := integrableOn_gaussCapMoment 1 hm M
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi.mono_set fun _ hx => hx.1) (hi.mono_set fun _ hx => hc_pos.trans hx),
        Ioc_union_Ioi_eq_Ioi hc_pos.le]; rfl
    have hcsq : c + δ / 8 ≤ sqrt ((2 + 2 * δ) * log R) := by
      refine le_sqrt_of_sq_le ?_
      have h1 : (c + δ / 8) ^ 2 = (2 + δ) * log R + (δ / 4) * c + δ ^ 2 / 64 := by
        rw [add_sq, hc_sq]; ring
      have hcl : c ≤ log R := by
        rw [← sqrt_sq hL_pos.le]
        exact sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by linarith : 2 + δ ≤ 3)
          hL_pos.le).trans (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hL_pos.le))
      have h2 : (δ / 4) * c ≤ (δ / 4) * log R := mul_le_mul_of_nonneg_left hcl (by positivity)
      have h3 : δ ^ 2 / 64 ≤ (3 * δ / 4) * log R := (show δ ^ 2 / 64 ≤ 24 by
          have : δ ^ 2 ≤ 1 := by
            have := mul_le_mul hδ1.le hδ1.le hδ0.le (by norm_num); linarith
          linarith).trans (by linarith)
      linarith
    calc capMom 1 m M / capMom 0 m M
        = (∫ h in Ioc (0 : ℝ) c, fk 1 h) / capMom 0 m M +
          (∫ h in Ioi c, fk 1 h) / capMom 0 m M := by rw [hsplit1, add_div]
      _ ≤ c + δ / 8 := add_le_add ((div_le_iff₀ hJ0_pos).mpr h0c) hup_tail1
      _ ≤ sqrt ((2 + 2 * δ) * log R) := hcsq
  obtain ⟨h2M, hunb⟩ := gaussCapMoment_extra_tails_le hm hδ0 hR_pos hL_ge1 hL_num
  exact ⟨hrat_low, hrat_up, h2M, hunb⟩

private lemma expected_vertexCount_recurrence_aux {n N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) :
    ∫ X, (vertexCount X : ℝ) ∂gMeas n N =
      (2 / sqrt (n : ℝ)) * (Nat.choose N (n - 1) : ℝ) *
        (((n - 1 : ℕ) : ℝ) * capMom 1 (n - 1) (N - n + 1) -
          (1 / 2 : ℝ) ^ (N - n + 1)) := by
  have h1 := expected_vertexCount_eq_aux (n := n) (N := N) (by omega) hN
  have hJ0 : ∫ h in Ioi (0 : ℝ), exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (N - n) =
      capMom 0 (n - 1 + 1) (N - n + 1 - 1) := by
    rw [show n - 1 + 1 = n by omega, show N - n + 1 - 1 = N - n by omega]
    simp [capMom]
  have hibp := gaussCapMoment_ibp (m := n - 1) (M := N - n + 1) (by omega) (by omega)
  have hbinom : (Nat.choose N n : ℝ) * (n : ℝ) =
      (Nat.choose N (n - 1) : ℝ) * ((N - n + 1 : ℕ) : ℝ) := by
    have hnat : Nat.choose N (n - 1) * (N - (n - 1)) = Nat.choose N n * n := by
      have := Nat.choose_succ_right_eq N (n - 1)
      rw [show n - 1 + 1 = n by omega] at this; linarith
    rw [show N - (n - 1) = N - n + 1 by omega] at hnat
    exact_mod_cast hnat.symm
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hMpos : (0 : ℝ) < ((N - n + 1 : ℕ) : ℝ) := by positivity
  have hsp : 0 < sqrt (2 * Real.pi) := sqrt_pos.mpr (by positivity)
  have hsn : 0 < sqrt (n : ℝ) := sqrt_pos.mpr hnpos
  rw [h1, hJ0]
  have hJ0_val : capMom 0 (n - 1 + 1) (N - n + 1 - 1) =
      (sqrt (2 * Real.pi) / ((N - n + 1 : ℕ) : ℝ)) *
        (((n - 1 : ℕ) : ℝ) * capMom 1 (n - 1) (N - n + 1) -
          (1 / 2 : ℝ) ^ (N - n + 1)) := by
    have hne : ((N - n + 1 : ℕ) : ℝ) / sqrt (2 * Real.pi) ≠ 0 := by positivity
    rw [← hibp]; field_simp [hMpos.ne', hsp.ne']
  rw [hJ0_val]
  have hcoef : (Nat.choose N n : ℝ) * sqrt (2 * (n : ℝ) / Real.pi) *
      (sqrt (2 * Real.pi) / ((N - n + 1 : ℕ) : ℝ)) =
      (2 / sqrt (n : ℝ)) * (Nat.choose N (n - 1) : ℝ) := by
    have hsprod : sqrt (2 * (n : ℝ) / Real.pi) * sqrt (2 * Real.pi) =
        2 * sqrt (n : ℝ) := by
      rw [← sqrt_mul (by positivity),
        show 2 * (n : ℝ) / Real.pi * (2 * Real.pi) = (2 : ℝ) ^ 2 * (n : ℝ) by
          field_simp [pi_pos.ne'],
        sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
    calc (Nat.choose N n : ℝ) * sqrt (2 * (n : ℝ) / Real.pi) *
          (sqrt (2 * Real.pi) / ((N - n + 1 : ℕ) : ℝ))
        = (Nat.choose N n : ℝ) * (2 * sqrt (n : ℝ)) / ((N - n + 1 : ℕ) : ℝ) := by
          rw [← hsprod]; ring
      _ = (2 / sqrt (n : ℝ)) * ((Nat.choose N n : ℝ) * (n : ℝ) / ((N - n + 1 : ℕ) : ℝ)) := by
          field_simp [hsn.ne', hMpos.ne']; rw [sq_sqrt hnpos.le]
      _ = (2 / sqrt (n : ℝ)) * (Nat.choose N (n - 1) : ℝ) := by
          rw [hbinom, mul_div_cancel_right₀ _ hMpos.ne']
  rw [← mul_assoc, hcoef]

private lemma equatorial_log_ratio_bounds {n N : ℕ} {δ : ℝ}
    (hn : 2 ≤ n) (hN : n ≤ N) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hQ_exp : exp (4 / δ) ≤ (N : ℝ) / (n : ℝ)) :
    (1 - δ) * log ((N : ℝ) / (n : ℝ)) ≤ log (((N - n + 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) ∧
    log (((N - n + 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤
      (1 + δ) * log ((N : ℝ) / (n : ℝ)) := by
  have hnp : (0 : ℝ) < (n : ℝ) := by positivity
  set m : ℕ := n - 1
  have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set M : ℕ := N - n + 1
  set Q : ℝ := (N : ℝ) / (n : ℝ)
  have hQ_pos : 0 < Q := (exp_pos _).trans_le hQ_exp
  have hN_eq : (N : ℝ) = Q * (n : ℝ) := (div_eq_iff hnp.ne').mp rfl
  have hlogQ_ge : 4 / δ ≤ log Q :=
    (log_exp (4 / δ)).symm.le.trans (log_le_log (exp_pos _) hQ_exp)
  have hR_low : Q - 1 ≤ (M : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hmp]
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
    have hcs : (N : ℝ) - (n : ℝ) ≤ (M : ℝ) := by
      rw [← Nat.cast_sub hN]; exact_mod_cast (show N - n ≤ M by omega)
    nlinarith
  have hR_up : (M : ℝ) / (m : ℝ) ≤ 2 * Q := by
    rw [div_le_iff₀ hmp]
    have h2m : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show n ≤ 2 * m by omega)
    have hMl : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show M ≤ N by omega)
    nlinarith
  have hdQ : 1 ≤ δ * Q / 2 := by
    have h1 : 4 / δ ≤ Q :=
      (show 4 / δ ≤ exp (4 / δ) by linarith [add_one_le_exp (4 / δ)]).trans hQ_exp
    have := (div_le_iff₀ hδ0).mp h1; linarith
  have hex : exp (-δ) ≤ 1 - δ / 2 := by
    rw [exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (by linarith : 0 < 1 + δ)
      (by linarith [add_one_le_exp δ])).trans
      ((div_le_iff₀ (by linarith : 0 < 1 + δ)).mpr (by nlinarith))
  have hQ1 : exp (-δ) * Q ≤ Q - 1 := by nlinarith
  refine ⟨?_, ?_⟩
  · have h1 := log_le_log (by positivity) (hQ1.trans hR_low)
    rw [log_mul (exp_pos _).ne' hQ_pos.ne', log_exp] at h1
    have hdL : 1 ≤ log Q := by
      have : (4 : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
      linarith
    linarith [mul_le_mul_of_nonneg_left hdL hδ0.le]
  · have h1 := log_le_log (by positivity) hR_up
    rw [log_mul two_ne_zero hQ_pos.ne'] at h1
    have := (div_le_iff₀ hδ0).mp hlogQ_ge
    linarith [log_two_bounds_elem.2]

private lemma equatorial_slice_ratio_id {c_m m_r n_r logQ J0 u : ℝ}
    (hc : 0 < c_m) (hm : 0 < m_r) (hn : 0 < n_r) (hL : 0 < logQ) (hJ : 0 < J0) (hu : 0 < u) :
    sqrt (m_r / n_r * logQ) * (2 * (c_m * sqrt (2 * m_r / Real.pi) * J0) /
        (2 / sqrt n_r * c_m * (m_r * J0 * sqrt (2 * logQ) * u))) =
      (1 / sqrt Real.pi) * (1 / u) := by
  have hs2 : 0 < sqrt 2 := sqrt_pos.mpr (by norm_num)
  have hsp : 0 < sqrt Real.pi := sqrt_pos.mpr pi_pos
  have hsm : 0 < sqrt m_r := sqrt_pos.mpr hm
  have hsn : 0 < sqrt n_r := sqrt_pos.mpr hn
  have hsL : 0 < sqrt logQ := sqrt_pos.mpr hL
  rw [sqrt_mul (by positivity), sqrt_div hm.le,
    sqrt_div (by positivity : 0 ≤ 2 * m_r), sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) logQ]
  have hd : 2 / sqrt n_r * c_m * (m_r * J0 * (sqrt 2 * sqrt logQ) * u) ≠ 0 := by
    positivity
  rw [mul_div_assoc', eq_comm, eq_div_iff hd]
  field_simp [hc.ne', hsp.ne', hu.ne', hsn.ne', hJ.ne', hs2.ne', hsL.ne']; rw [sq_sqrt hm.le]

private lemma equatorial_ratio_uniform {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (n N : ℕ) (hn : 2 ≤ n), K * (n : ℝ) ≤ (N : ℝ) →
      let s := sqrt ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) * log ((N : ℝ) / (n : ℝ)))
      let EV := ∫ X, (vertexCount X : ℝ) ∂gMeas n N
      let Eslice := ∫ Y, (vertexCount Y : ℝ) ∂gMeas (n - 1) N
      let Ecut := ∫ X, (equatorialEdgeCutCount (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) X : ℝ)
        ∂gMeas n N
      |s * (2 * Ecut / EV) - 1 / sqrt Real.pi| < η ∧
      |s * (2 * Eslice / EV) - 1 / sqrt Real.pi| < η := by
  let δ : ℝ := min (1 / 8) (η / 8)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨R₀, hR₀4, hR₀⟩ := gaussCapMoment_ratio_uniform hδ0 hδ1
  let K : ℝ := max (R₀ + 2) (exp (4 / δ))
  refine ⟨K, (le_trans (by linarith) (le_max_left _ _)), fun n N hn hKN => ?_⟩
  have hnp : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_ge : 1 ≤ n - 1 := by omega
  set m : ℕ := n - 1
  have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge
  have hN_ge_n : n ≤ N := by
    have : 2 * (n : ℝ) ≤ (N : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) hnp.le).trans hKN
    exact_mod_cast (show (n : ℝ) ≤ (N : ℝ) by linarith)
  set M : ℕ := N - n + 1
  set Q : ℝ := (N : ℝ) / (n : ℝ)
  have hQ_ge : K ≤ Q := (le_div_iff₀ hnp).mpr hKN
  have hQ_R0 : R₀ + 2 ≤ Q := (le_max_left _ _).trans hQ_ge
  have hQ_exp : exp (4 / δ) ≤ Q := (le_max_right _ _).trans hQ_ge
  have hQ_pos : 0 < Q := by linarith
  have hlogQ_ge : 4 / δ ≤ log Q := by
    rw [← log_exp (4 / δ)]; exact log_le_log (exp_pos _) hQ_exp
  have hlogQ_pos : 0 < log Q := lt_of_lt_of_le (by positivity) hlogQ_ge
  have hRM : R₀ * (m : ℝ) ≤ (M : ℝ) := by
    have hM_ge : (N : ℝ) - (n : ℝ) ≤ (M : ℝ) := by
      have : N - n ≤ M := by omega
      rw [← Nat.cast_sub hN_ge_n]; exact_mod_cast this
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
    have hN_eq : (N : ℝ) = Q * (n : ℝ) := (div_eq_iff hnp.ne').mp rfl
    nlinarith
  rcases hR₀ m M hm_ge hRM with ⟨hJ_low, hJ_up, h2M_le, hunb_le⟩
  set R : ℝ := (M : ℝ) / (m : ℝ)
  have hR_bds : (1 - δ) * log Q ≤ log R ∧ log R ≤ (1 + δ) * log Q :=
    equatorial_log_ratio_bounds hn hN_ge_n hδ0 hδ1 hQ_exp
  set J0 := capMom 0 m M
  set J1 := capMom 1 m M
  have hJ0_pos : 0 < J0 := gaussCapMoment_pos 0 hm_ge M
  have hEslice : ∫ Y, (vertexCount Y : ℝ) ∂gMeas m N =
      (Nat.choose N m : ℝ) * sqrt (2 * (m : ℝ) / Real.pi) * J0 := by
    rw [expected_vertexCount_eq_aux hm_ge (by omega), show N - m = M by omega]
    simp [J0, capMom]
  have hEV : ∫ X, (vertexCount X : ℝ) ∂gMeas n N =
      (2 / sqrt (n : ℝ)) * (Nat.choose N m : ℝ) * ((m : ℝ) * J1 - (1 / 2 : ℝ) ^ M) :=
    expected_vertexCount_recurrence_aux hn hN_ge_n
  set u : ℝ := (J1 / J0 - (1 / 2 : ℝ) ^ M / ((m : ℝ) * J0)) / sqrt (2 * log Q)
  have hu_low : 1 - 2 * δ ≤ u := by
    have h1 : sqrt ((2 - 2 * δ) * (1 - δ) * log Q) ≤ J1 / J0 := (sqrt_le_sqrt (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hR_bds.1 (by linarith))).trans hJ_low
    have h2 : (1 - 3 * δ / 2) * sqrt (2 * log Q) ≤
        sqrt ((2 - 2 * δ) * (1 - δ) * log Q) := by
      rw [← sqrt_sq (show 0 ≤ 1 - 3 * δ / 2 by linarith), ← sqrt_mul (by nlinarith)]
      have hcoef : (1 - 3 * δ / 2) ^ 2 * 2 ≤ (2 - 2 * δ) * (1 - δ) := by nlinarith [sq_nonneg δ]
      exact sqrt_le_sqrt ((by ring : (1 - 3 * δ / 2) ^ 2 * (2 * log Q) =
            (1 - 3 * δ / 2) ^ 2 * 2 * log Q).le.trans
          (mul_le_mul_of_nonneg_right hcoef hlogQ_pos.le))
    have h3 : δ ≤ (δ / 2) * sqrt (2 * log Q) := by
      have hs2 : (2 : ℝ) ≤ sqrt (2 * log Q) := le_sqrt_of_sq_le (by
        have : (32 : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ0).mpr
          (by linarith [min_le_left (1 / 8 : ℝ) (η / 8)])
        linarith)
      linarith [mul_le_mul_of_nonneg_left hs2 (show 0 ≤ δ / 2 by positivity)]
    rw [le_div_iff₀ (sqrt_pos.mpr (by positivity))]; linarith
  have hu_up : u ≤ 1 + 2 * δ := by
    have h1 : J1 / J0 ≤ sqrt ((2 + 2 * δ) * (1 + δ) * log Q) :=
      hJ_up.trans (sqrt_le_sqrt (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hR_bds.2 (by positivity)))
    have h2 : sqrt ((2 + 2 * δ) * (1 + δ) * log Q) ≤
        (1 + 2 * δ) * sqrt (2 * log Q) := by
      rw [← sqrt_sq (by positivity : 0 ≤ 1 + 2 * δ), ← sqrt_mul (by positivity)]
      have hcoef : (2 + 2 * δ) * (1 + δ) ≤ (1 + 2 * δ) ^ 2 * 2 := by nlinarith [sq_nonneg δ]
      exact sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hcoef hlogQ_pos.le).trans_eq (by ring))
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ M / ((m : ℝ) * J0) := by positivity
    rw [div_le_iff₀ (sqrt_pos.mpr (by positivity))]; linarith
  have hu_pos : 0 < u := by linarith [min_le_left (1 / 8 : ℝ) (η / 8)]
  set s : ℝ := sqrt (((m : ℝ) / (n : ℝ)) * log Q)
  have hch_pos : (0 : ℝ) < (Nat.choose N m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hEslice_pos : 0 < ∫ Y, (vertexCount Y : ℝ) ∂gMeas m N := by
    rw [hEslice]; positivity
  have hdiff_eq : (m : ℝ) * J1 - (1 / 2 : ℝ) ^ M =
      (m : ℝ) * J0 * sqrt (2 * log Q) * u := by
    simp only [u]
    have hsq2 : 0 < sqrt (2 * log Q) := sqrt_pos.mpr (by positivity)
    field_simp [hmp.ne', hJ0_pos.ne', hsq2.ne']
  have hEV_pos : 0 < ∫ X, (vertexCount X : ℝ) ∂gMeas n N := by
    rw [hEV, hdiff_eq]; positivity
  have hslice_id : s * (2 * (∫ Y, (vertexCount Y : ℝ) ∂gMeas m N) /
      (∫ X, (vertexCount X : ℝ) ∂gMeas n N)) =
      (1 / sqrt Real.pi) * (1 / u) := by
    rw [hEslice, hEV, hdiff_eq]
    exact equatorial_slice_ratio_id hch_pos hmp hnp hlogQ_pos hJ0_pos hu_pos
  have hd8 : δ ≤ 1 / 8 := min_le_left _ _
  have hdη : δ ≤ η / 8 := min_le_right _ _
  have hsp1 : 1 / sqrt Real.pi ≤ 1 :=
    div_le_one_of_le₀ (one_le_sqrt.mpr (by linarith [pi_bounds_elem.1])) (sqrt_nonneg _)
  have h1u_abs : |1 / u - 1| ≤ 3 * δ := by
    have hd2 : 0 ≤ δ ^ 2 := sq_nonneg δ
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [le_sub_iff_add_le, le_div_iff₀ hu_pos]
      exact (mul_le_mul_of_nonneg_left hu_up (by linarith)).trans
        (by rw [show (-(3 * δ) + 1) * (1 + 2 * δ) = 1 - δ - 6 * δ ^ 2 by ring]; linarith)
    · rw [sub_le_iff_le_add, div_le_iff₀ hu_pos]
      exact (show (1 : ℝ) ≤ (3 * δ + 1) * (1 - 2 * δ) by
        rw [show (3 * δ + 1) * (1 - 2 * δ) = 1 + δ - 6 * δ ^ 2 by ring]
        have : 6 * δ ^ 2 ≤ δ := by
          have := mul_le_mul_of_nonneg_left hd8 hδ0.le; linarith
        linarith).trans (mul_le_mul_of_nonneg_left hu_low (by positivity))
  have hslice_err : |s * (2 * (∫ Y, (vertexCount Y : ℝ) ∂gMeas m N) /
      (∫ X, (vertexCount X : ℝ) ∂gMeas n N)) - 1 / sqrt Real.pi| ≤
      3 * δ := by
    rw [hslice_id, show (1 / sqrt Real.pi) * (1 / u) - 1 / sqrt Real.pi =
      (1 / sqrt Real.pi) * (1 / u - 1) by ring, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul hsp1 h1u_abs (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have hcut_err : |s * (2 *
      (∫ X, (equatorialEdgeCutCount (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) X : ℝ)
        ∂gMeas n N) /
      (∫ X, (vertexCount X : ℝ) ∂gMeas n N)) -
      s * (2 * (∫ Y, (vertexCount Y : ℝ) ∂gMeas m N) /
      (∫ X, (vertexCount X : ℝ) ∂gMeas n N))| ≤ 2 * δ := by
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = q + 1 := ⟨n - 1, by omega⟩
    have hq1 : 1 ≤ q := by omega
    rcases expected_equatorialEdgeCut_sandwich (n := q) (N := N) hq1 (by omega) with ⟨hs1, hs2⟩
    set Ec : ℝ := ∫ X, (equatorialEdgeCutCount (Nat.succ_pos q) X : ℝ)
      ∂gMeas (q + 1) N
    set Es : ℝ := ∫ Y, (vertexCount Y : ℝ) ∂gMeas m N
    set EV : ℝ := ∫ X, (vertexCount X : ℝ) ∂gMeas (q + 1) N
    have hEs_pos : 0 < Es := hEslice_pos
    have hs1' : Ec ≤ Es := hs1
    have hs2' : Es - (Nat.choose N m : ℝ) * (3 : ℝ) ^ m * (2 / 3 : ℝ) ^ (N - 1) ≤ Ec := hs2
    have hrel : |Ec - Es| / Es ≤ δ := by
      have habs : |Ec - Es| ≤ (Nat.choose N m : ℝ) * (3 : ℝ) ^ m * (2 / 3 : ℝ) ^ (N - 1) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hmM_eq : m + M - 1 = N - 1 := by omega
      calc |Ec - Es| / Es
          ≤ ((Nat.choose N m : ℝ) * (3 : ℝ) ^ m * (2 / 3 : ℝ) ^ (N - 1)) /
              ((Nat.choose N m : ℝ) * (sqrt (2 * (m : ℝ) / Real.pi) * J0)) :=
            (div_le_div_of_nonneg_right habs hEs_pos.le).trans_eq
              (by change _ / Es = _; rw [hEslice]; ring)
        _ = (3 : ℝ) ^ m * (2 / 3 : ℝ) ^ (m + M - 1) / (sqrt (2 * (m : ℝ) / Real.pi) * J0) := by
            rw [mul_assoc, mul_div_mul_left _ _ hch_pos.ne', hmM_eq]
        _ ≤ δ := hunb_le
    have hfac : s * (2 * Es / EV) ≤ 2 := by linarith [(abs_sub_le_iff.mp hslice_err).1]
    have hfac_nn : 0 ≤ s * (2 * Es / EV) := by
      have hs_nn : 0 ≤ s := sqrt_nonneg _
      exact mul_nonneg hs_nn (div_nonneg (mul_nonneg zero_le_two hEs_pos.le) hEV_pos.le)
    have hid : s * (2 * Ec / EV) - s * (2 * Es / EV) = (s * (2 * Es / EV)) * ((Ec - Es) / Es) := by
      field_simp [hEs_pos.ne', hEV_pos.ne']
    change |s * (2 * Ec / EV) - s * (2 * Es / EV)| ≤ 2 * δ
    rw [hid, abs_mul, abs_div, abs_of_pos hEs_pos, abs_of_nonneg hfac_nn]
    exact mul_le_mul hfac hrel (div_nonneg (abs_nonneg _) hEs_pos.le) zero_le_two
  refine ⟨?_, by linarith⟩
  have htri := abs_sub_le
    (s * (2 * (∫ X, (equatorialEdgeCutCount (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) X : ℝ)
        ∂gMeas n N) /
      (∫ X, (vertexCount X : ℝ) ∂gMeas n N)))
    (s * (2 * (∫ Y, (vertexCount Y : ℝ) ∂gMeas m N) /
      (∫ X, (vertexCount X : ℝ) ∂gMeas n N)))
    (1 / sqrt Real.pi)
  linarith

private lemma linear_regime_conductance_aux {n N : ℕ} (hn : 2 ≤ n) (hN : 12 * n ≤ N) :
    0 < ∫ X, (equatorialNegCount (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) X : ℝ)
      ∂gMeas n N ∧
    (∫ X, (equatorialEdgeCutCount (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) X : ℝ)
      ∂gMeas n N) /
      ((n : ℝ) * ∫ X, (equatorialNegCount (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) X : ℝ)
        ∂gMeas n N) ≤
      3 / (n : ℝ) := by
  set M : ℕ := N - n
  have hM_ge : 11 * n ≤ M := by omega
  have hM1_ge : (23 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 23 ≤ M + 1)
  have h2pi_low : (2 / 5 : ℝ) ≥ (sqrt (2 * Real.pi))⁻¹ := by
    rw [ge_iff_le, ← one_div, one_div_le (sqrt_pos.mpr (by positivity)) (by norm_num),
      one_div_div, le_sqrt (by norm_num) (by positivity)]
    linarith [pi_bounds_elem.1]
  have hphi_half : stdNormalCDF (1 / 2) ≤ 7 / 10 := by
    have hsplit : stdNormalCDF (1 / 2) =
        stdNormalCDF 0 + ∫ x in Ioc (0 : ℝ) (1 / 2), gaussianPDFReal 0 1 x := by
      have hi := integrable_gaussianPDFReal 0 1
      rw [stdNormalCDF_eq_integral (1 / 2), stdNormalCDF_eq_integral 0,
        ← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hi.integrableOn hi.integrableOn, Iic_union_Ioc_eq_Iic (by norm_num)]
    have hup : ∫ x in Ioc (0 : ℝ) (1 / 2), gaussianPDFReal 0 1 x ≤ 1 / 5 := by
      calc ∫ x in Ioc (0 : ℝ) (1 / 2), gaussianPDFReal 0 1 x
          ≤ ∫ _x in Ioc (0 : ℝ) (1 / 2), (2 / 5 : ℝ) :=
            setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
              (integrableOn_const (by simp)) measurableSet_Ioc fun x _ => by
                rw [gaussianPDFReal_std]
                exact (mul_le_of_le_one_right (by positivity)
                  (exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))).trans h2pi_low
        _ = 1 / 5 := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            Set.univ_inter, volume_real_Ioc_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num),
            sub_zero, smul_eq_mul]; norm_num
    rw [hsplit, stdNormalCDF_zero]; linarith
  have hphi_diff : (1 / 9 : ℝ) ≤ stdNormalCDF 1 - stdNormalCDF (1 / 2) := by
    have hsplit : stdNormalCDF 1 - stdNormalCDF (1 / 2) =
        ∫ x in Ioc (1 / 2 : ℝ) 1, gaussianPDFReal 0 1 x := by
      have hi := integrable_gaussianPDFReal 0 1
      have : stdNormalCDF 1 = stdNormalCDF (1 / 2) +
          ∫ x in Ioc (1 / 2 : ℝ) 1, gaussianPDFReal 0 1 x := by
        rw [stdNormalCDF_eq_integral 1, stdNormalCDF_eq_integral (1 / 2),
          ← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            hi.integrableOn hi.integrableOn, Iic_union_Ioc_eq_Iic (by norm_num)]
      linarith
    have hlow_c : (2 / 9 : ℝ) ≤ (sqrt (2 * Real.pi))⁻¹ * exp (-(1 : ℝ) / 2) := by
      have hprod : sqrt (2 * Real.pi) * exp (1 / 2) ≤ 9 / 2 := by
        rw [show exp (1 / 2) = sqrt (exp 1) by
          rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num, ← sqrt_mul (by positivity)]
        refine sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        nlinarith [pi_bounds_elem.2, exp_one_lt, pi_pos, exp_pos 1]
      rw [mul_comm, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, exp_neg, ← mul_inv,
        mul_comm (exp _)]
      have := inv_anti₀ (by positivity) hprod
      simpa using this
    rw [hsplit]
    calc (1 / 9 : ℝ)
        = ∫ _x in Ioc (1 / 2 : ℝ) 1, (2 / 9 : ℝ) := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            Set.univ_inter, volume_real_Ioc_of_le (show (1 / 2 : ℝ) ≤ 1 by norm_num),
            smul_eq_mul]; norm_num
      _ ≤ ∫ x in Ioc (1 / 2 : ℝ) 1, gaussianPDFReal 0 1 x :=
          setIntegral_mono_on (integrableOn_const (by simp))
            (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc fun x hx => by
              rw [gaussianPDFReal_std]
              exact hlow_c.trans (mul_le_mul_of_nonneg_left
                (exp_le_exp.mpr (by nlinarith [hx.1, hx.2])) (by positivity))
  have hphi_ratio : (8 / 7 : ℝ) * stdNormalCDF (1 / 2) ≤ stdNormalCDF 1 := by linarith
  have hexp98 : exp (9 / 8) ≤ (8 / 7 : ℝ) ^ 11 := by
    by_contra hlt
    have hnum : (2.72 : ℝ) ^ 9 < (8 / 7 : ℝ) ^ (11 * 8) := by norm_num
    have h9 : exp (9 / 8) ^ 8 = exp 1 ^ 9 := by
      rw [← exp_nat_mul, ← exp_nat_mul]; congr 1; norm_num
    have h8 : ((8 / 7 : ℝ) ^ 11) ^ 8 < exp (9 / 8) ^ 8 :=
      pow_lt_pow_left₀ (lt_of_not_ge hlt) (by positivity) (by norm_num)
    rw [← pow_mul, h9] at h8
    linarith [pow_lt_pow_left₀ (show exp 1 < 2.72 by linarith [exp_one_lt])
      (exp_pos 1).le (show 9 ≠ 0 by norm_num)]
  have hhalf_pos : (0 : ℝ) < stdNormalCDF (1 / 2) := lt_of_lt_of_le (by norm_num)
      ((stdNormalCDF_zero.symm.le).trans (stdNormalCDF_mono (by norm_num)))
  have h12_sub : Ioi (1 / 2 : ℝ) ⊆ Ioi 0 := fun _ hx =>
    lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx
  have hJ0_n : (1 / 2 : ℝ) * stdNormalCDF (1 / 2) ^ (M + 1) ≤ capMom 0 n M := by
    have hsub : Ioc (1 : ℝ) (3 / 2) ⊆ Ioi 0 := fun _ hx => zero_lt_one.trans hx.1
    have h1 : ∫ h in Ioc (1 : ℝ) (3 / 2),
        h ^ 0 * exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M ≤
        capMom 0 n M :=
      setIntegral_mono_set (integrableOn_gaussCapMoment 0 (by omega : 1 ≤ n) M)
        ((ae_restrict_mem measurableSet_Ioi).mono fun h _ =>
          mul_nonneg (mul_nonneg (by simp) (exp_pos _).le)
            (pow_nonneg (stdNormalCDF_bounds h).1 M)) hsub.eventuallyLE
    have hpow : stdNormalCDF (1 / 2) ^ M ≤ exp (-(n : ℝ) * (9 / 8)) * stdNormalCDF 1 ^ M := by
      have hrat : ((8 / 7 : ℝ) ^ 11) ^ n ≤ (stdNormalCDF 1 / stdNormalCDF (1 / 2)) ^ M := by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ (by norm_num) hM_ge).trans
          (pow_le_pow_left₀ (by norm_num) ((le_div_iff₀ hhalf_pos).mpr hphi_ratio) M)
      have he : exp ((n : ℝ) * (9 / 8)) ≤ (stdNormalCDF 1 / stdNormalCDF (1 / 2)) ^ M := by
        rw [exp_nat_mul]; exact (pow_le_pow_left₀ (exp_pos _).le hexp98 n).trans hrat
      rw [div_pow, le_div_iff₀ (pow_pos hhalf_pos M)] at he
      have := mul_le_mul_of_nonneg_left he (exp_pos (-(n : ℝ) * (9 / 8))).le
      rwa [← mul_assoc, ← exp_add, show -(n : ℝ) * (9 / 8) + (n : ℝ) * (9 / 8) = 0 by ring,
        exp_zero, one_mul] at this
    have hstep : (1 / 2 : ℝ) * (exp (-(n : ℝ) * (9 / 8)) * stdNormalCDF 1 ^ M) ≤
        ∫ h in Ioc (1 : ℝ) (3 / 2),
          h ^ 0 * exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M := by
      calc (1 / 2 : ℝ) * (exp (-(n : ℝ) * (9 / 8)) * stdNormalCDF 1 ^ M)
          = ∫ _h in Ioc (1 : ℝ) (3 / 2),
              (exp (-(n : ℝ) * (9 / 8)) * stdNormalCDF 1 ^ M) := by
            simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
              Set.univ_inter, volume_real_Ioc_of_le (show (1 : ℝ) ≤ 3 / 2 by norm_num),
              smul_eq_mul]; ring
        _ ≤ _ := setIntegral_mono_on (integrableOn_const (by simp))
            ((integrableOn_gaussCapMoment 0 (by omega : 1 ≤ n) M).mono_set hsub) measurableSet_Ioc
            fun h hh => by
              rw [pow_zero, one_mul]
              refine mul_le_mul (exp_le_exp.mpr ?_)
                (pow_le_pow_left₀ (stdNormalCDF_bounds 1).1 (stdNormalCDF_mono hh.1.le) M)
                (pow_nonneg (stdNormalCDF_bounds 1).1 M) (exp_pos _).le
              have : h ^ 2 ≤ 9 / 4 := by nlinarith [hh.1, hh.2]
              have hnp : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              nlinarith
    have hm1 : stdNormalCDF (1 / 2) ^ (M + 1) ≤ stdNormalCDF (1 / 2) ^ M :=
      pow_le_pow_of_le_one (stdNormalCDF_bounds _).1 (stdNormalCDF_bounds _).2 (Nat.le_succ M)
    linarith
  have hJ0_m : capMom 0 (n - 1) (M + 1) ≤
      (1 + (2 / ((n - 1 : ℕ) : ℝ)) * (((M + 1 : ℕ) : ℝ) / sqrt (2 * Real.pi) + 2)) *
        capMom 0 n M := by
    have hi := integrableOn_gaussCapMoment 0 (by omega : 1 ≤ n - 1) (M + 1)
    have hsp : capMom 0 (n - 1) (M + 1) = (∫ h in Ioc (0 : ℝ) (1 / 2),
          h ^ 0 * exp (-((n - 1 : ℕ) : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (M + 1)) +
        (∫ h in Ioi (1 / 2 : ℝ),
          h ^ 0 * exp (-((n - 1 : ℕ) : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (M + 1)) := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi.mono_set fun _ hx => hx.1) (hi.mono_set h12_sub),
        Ioc_union_Ioi_eq_Ioi (by norm_num)]; rfl
    have hp1 : ∫ h in Ioc (0 : ℝ) (1 / 2),
        h ^ 0 * exp (-((n - 1 : ℕ) : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (M + 1) ≤
        capMom 0 n M := by
      refine le_trans ?_ hJ0_n
      calc _ ≤ ∫ _h in Ioc (0 : ℝ) (1 / 2), stdNormalCDF (1 / 2) ^ (M + 1) :=
            setIntegral_mono_on (hi.mono_set fun _ hx => hx.1) (integrableOn_const (by simp))
              measurableSet_Ioc fun h hh => by
                rw [pow_zero, one_mul]
                calc exp (-((n - 1 : ℕ) : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (M + 1)
                    ≤ 1 * stdNormalCDF (1 / 2) ^ (M + 1) := mul_le_mul (exp_le_one_iff.mpr (by
                        have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
                        nlinarith [sq_nonneg h]))
                      (pow_le_pow_left₀ (stdNormalCDF_bounds h).1 (stdNormalCDF_mono hh.2) _)
                      (pow_nonneg (stdNormalCDF_bounds h).1 _) zero_le_one
                  _ = _ := one_mul _
        _ = (1 / 2 : ℝ) * stdNormalCDF (1 / 2) ^ (M + 1) := by
            simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
              Set.univ_inter, volume_real_Ioc_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num),
              sub_zero, smul_eq_mul]
    have hp2 : ∫ h in Ioi (1 / 2 : ℝ),
        h ^ 0 * exp (-((n - 1 : ℕ) : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (M + 1) ≤
        2 * capMom 1 (n - 1) (M + 1) := by
      have hi1 := integrableOn_gaussCapMoment 1 (by omega : 1 ≤ n - 1) (M + 1)
      have hle1 : ∫ h in Ioi (1 / 2 : ℝ),
          h ^ 0 * exp (-((n - 1 : ℕ) : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (M + 1) ≤
          ∫ h in Ioi (1 / 2 : ℝ),
            2 * (h ^ 1 * exp (-((n - 1 : ℕ) : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (M + 1)) :=
        setIntegral_mono_on (hi.mono_set h12_sub) ((hi1.mono_set h12_sub).const_mul 2)
          measurableSet_Ioi fun h hh => by
            have hgt : (1 / 2 : ℝ) < h := hh
            rw [pow_zero, one_mul, pow_one, ← mul_assoc, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_left (exp_pos _).le (by linarith))
              (pow_nonneg (stdNormalCDF_bounds h).1 _)
      rw [integral_const_mul] at hle1
      refine hle1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact setIntegral_mono_set hi1
        ((ae_restrict_mem measurableSet_Ioi).mono fun h hh => by
          have hp : 0 < h := hh
          exact mul_nonneg (mul_nonneg (pow_nonneg hp.le 1) (exp_pos _).le)
            (pow_nonneg (stdNormalCDF_bounds h).1 _))
        h12_sub.eventuallyLE
    have hibp := gaussCapMoment_ibp (m := n - 1) (M := M + 1) (by omega) (by omega)
    rw [show n - 1 + 1 = n by omega, Nat.add_sub_cancel] at hibp
    have h2pow : (1 / 2 : ℝ) ^ (M + 1) ≤ 2 * capMom 0 n M := by
      have : (1 / 2 : ℝ) ^ (M + 1) ≤ stdNormalCDF (1 / 2) ^ (M + 1) :=
        pow_le_pow_left₀ (by norm_num)
          ((stdNormalCDF_zero.symm.le).trans (stdNormalCDF_mono (by norm_num))) _
      linarith
    have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hJ1_le : capMom 1 (n - 1) (M + 1) ≤ (1 / ((n - 1 : ℕ) : ℝ)) *
          (((M + 1 : ℕ) : ℝ) / sqrt (2 * Real.pi) + 2) * capMom 0 n M := by
      rw [mul_assoc, one_div_mul_eq_div, le_div_iff₀' hm_pos]; linarith
    have hJ1_2 := mul_le_mul_of_nonneg_left hJ1_le (show (0 : ℝ) ≤ 2 by norm_num)
    rw [hsp]; calc _ ≤ capMom 0 n M + 2 * capMom 1 (n - 1) (M + 1) :=
          add_le_add hp1 hp2
      _ ≤ capMom 0 n M + 2 * ((1 / ((n - 1 : ℕ) : ℝ)) *
            (((M + 1 : ℕ) : ℝ) / sqrt (2 * Real.pi) + 2) * capMom 0 n M) :=
          add_le_add_right hJ1_2 _
      _ = _ := by ring
  have hEV_eq : ∫ X, (vertexCount X : ℝ) ∂gMeas n N =
      (Nat.choose N n : ℝ) * sqrt (2 * (n : ℝ) / Real.pi) * capMom 0 n M := by
    rw [expected_vertexCount_eq_aux (by omega) (by omega)]; simp [capMom, M]
  have hEs_eq : ∫ Y, (vertexCount Y : ℝ) ∂gMeas (n - 1) N =
      (Nat.choose N (n - 1) : ℝ) * sqrt (2 * ((n - 1 : ℕ) : ℝ) / Real.pi) *
        capMom 0 (n - 1) (M + 1) := by
    rw [expected_vertexCount_eq_aux (by omega) (by omega),
      show N - (n - 1) = M + 1 by omega]; simp [capMom]
  have hEV_pos : 0 < ∫ X, (vertexCount X : ℝ) ∂gMeas n N := by
    rw [hEV_eq]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity))
      (gaussCapMoment_pos 0 (by omega) M)
  have hneg_eq := expected_equatorialNegCount_eq
    (n := n) (N := N) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
  refine ⟨by rw [hneg_eq]; positivity, ?_⟩
  have hcut_le : ∫ X, (equatorialEdgeCutCount (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) X : ℝ)
      ∂gMeas n N ≤
      ∫ Y, (vertexCount Y : ℝ) ∂gMeas (n - 1) N := by
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    exact (expected_equatorialEdgeCut_sandwich (n := q) (N := N) (by omega) (by omega)).1
  have hEs_le : ∫ Y, (vertexCount Y : ℝ) ∂gMeas (n - 1) N ≤
      (3 / 2) * ∫ X, (vertexCount X : ℝ) ∂gMeas n N := by
    rw [hEs_eq, hEV_eq]
    have hch_rat : (Nat.choose N (n - 1) : ℝ) =
        ((n : ℝ) / ((M + 1 : ℕ) : ℝ)) * (Nat.choose N n : ℝ) := by
      have hnat := Nat.choose_succ_right_eq N (n - 1)
      rw [show n - 1 + 1 = n by omega, show N - (n - 1) = M + 1 by omega] at hnat
      have h1 : (Nat.choose N (n - 1) : ℝ) * ((M + 1 : ℕ) : ℝ) =
          (Nat.choose N n : ℝ) * (n : ℝ) := by
        exact_mod_cast (show Nat.choose N (n - 1) * (M + 1) = Nat.choose N n * n by linarith)
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity : ((M + 1 : ℕ) : ℝ) ≠ 0)]; linarith
    have hfactor : ((n : ℝ) / ((M + 1 : ℕ) : ℝ)) * sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
        (1 + (2 / ((n - 1 : ℕ) : ℝ)) * (((M + 1 : ℕ) : ℝ) / sqrt (2 * Real.pi) + 2)) ≤
        3 / 2 := by
      have h1 : ((n : ℝ) / ((M + 1 : ℕ) : ℝ)) * sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤
          1 / 11 := by
        have hs1 : sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 :=
          Real.sqrt_le_one.mpr (div_le_one_of_le₀
            (by exact_mod_cast (show n - 1 ≤ n by omega)) (by positivity))
        have h11 : (n : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 1 / 11 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : 11 * (n : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 11 * n ≤ M + 1)
          linarith
        exact (mul_le_of_le_one_right (by positivity) hs1).trans h11
      have h2 : ((n : ℝ) / ((M + 1 : ℕ) : ℝ)) * sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
          ((2 / ((n - 1 : ℕ) : ℝ)) * (((M + 1 : ℕ) : ℝ) / sqrt (2 * Real.pi) + 2)) ≤
          2 * sqrt 2 * (2 / 5 + 2 / 23) := by
        have hmp : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnp : (0 : ℝ) < (n : ℝ) := by positivity
        have hMp : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hsimp : ((n : ℝ) / ((M + 1 : ℕ) : ℝ)) * sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
            ((2 / ((n - 1 : ℕ) : ℝ)) * (((M + 1 : ℕ) : ℝ) / sqrt (2 * Real.pi) + 2)) =
            2 * sqrt ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) *
              ((sqrt (2 * Real.pi))⁻¹ + 2 / ((M + 1 : ℕ) : ℝ)) := by
          rw [sqrt_div hmp.le, sqrt_div hnp.le]
          have hsm : 0 < sqrt ((n - 1 : ℕ) : ℝ) := sqrt_pos.mpr hmp
          have hsn : 0 < sqrt (n : ℝ) := sqrt_pos.mpr hnp
          have hsp : 0 < sqrt (2 * Real.pi) := sqrt_pos.mpr (by positivity)
          field_simp [hmp.ne', hnp.ne', hMp.ne', hsm.ne', hsn.ne', hsp.ne']
          rw [sq_sqrt hmp.le, sq_sqrt hnp.le]
        rw [hsimp]
        have hsr : sqrt ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ sqrt 2 :=
          sqrt_le_sqrt ((div_le_iff₀ hmp).mpr
            (by exact_mod_cast (show n ≤ 2 * (n - 1) by omega)))
        have h23 : 2 / ((M + 1 : ℕ) : ℝ) ≤ 2 / 23 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM1_ge
        exact mul_le_mul (by linarith) (add_le_add h2pi_low h23) (by positivity) (by positivity)
      have hnum : 1 / 11 + 2 * sqrt 2 * (2 / 5 + 2 / 23) ≤ 3 / 2 := by
        have hs2 : sqrt 2 ≤ 3565 / 2464 := by rw [sqrt_le_iff]; norm_num
        linarith
      linarith
    have hsq_split : sqrt (2 * ((n - 1 : ℕ) : ℝ) / Real.pi) =
        sqrt (2 * (n : ℝ) / Real.pi) * sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [← sqrt_mul (by positivity)]; congr 1
      have hnp : (n : ℝ) ≠ 0 := by positivity
      field_simp [hnp]
    have hch_pos : 0 ≤ (Nat.choose N n : ℝ) := Nat.cast_nonneg _
    have hJ_pos : 0 ≤ capMom 0 n M := (gaussCapMoment_pos 0 (by omega) M).le
    calc (Nat.choose N (n - 1) : ℝ) * sqrt (2 * ((n - 1 : ℕ) : ℝ) / Real.pi) *
          capMom 0 (n - 1) (M + 1)
        ≤ (Nat.choose N (n - 1) : ℝ) * sqrt (2 * ((n - 1 : ℕ) : ℝ) / Real.pi) *
          ((1 + (2 / ((n - 1 : ℕ) : ℝ)) * (((M + 1 : ℕ) : ℝ) / sqrt (2 * Real.pi) + 2)) *
            capMom 0 n M) :=
          mul_le_mul_of_nonneg_left hJ0_m (by positivity)
      _ = (((n : ℝ) / ((M + 1 : ℕ) : ℝ)) * sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
            (1 + (2 / ((n - 1 : ℕ) : ℝ)) * (((M + 1 : ℕ) : ℝ) / sqrt (2 * Real.pi) + 2))) *
          ((Nat.choose N n : ℝ) * sqrt (2 * (n : ℝ) / Real.pi) * capMom 0 n M) := by
          rw [hch_rat, hsq_split]; ring
      _ ≤ (3 / 2) *
          ((Nat.choose N n : ℝ) * sqrt (2 * (n : ℝ) / Real.pi) * capMom 0 n M) :=
          mul_le_mul_of_nonneg_right hfactor (by positivity)
  rw [hneg_eq, div_le_iff₀ (by positivity)]
  have hnp : (0 : ℝ) < (n : ℝ) := by positivity
  calc ∫ X, (equatorialEdgeCutCount (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) X : ℝ)
        ∂gMeas n N
      ≤ (3 / 2) * ∫ X, (vertexCount X : ℝ) ∂gMeas n N := hcut_le.trans hEs_le
    _ = 3 / (n : ℝ) *
        ((n : ℝ) * (1 / 2 * ∫ X, (vertexCount X : ℝ) ∂gMeas n N)) := by
        field_simp [hnp.ne']

/-! ## Section 5: Laurent-Massart tail, spherical `eta`-net, and Gaussian shell obstruction -/

private lemma integral_exp_mul_sq_gaussianReal {u : ℝ} (hu1 : u < 1) :
    ∫ z : ℝ, exp ((u / 2) * z ^ 2) ∂gaussianReal 0 1 = 1 / sqrt (1 - u) := by
  have hb : 0 < (1 - u) / 2 := by linarith
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  have hfn : (fun z : ℝ => (gaussianPDF 0 1 z).toReal • exp ((u / 2) * z ^ 2)) =
      fun z : ℝ => (sqrt (2 * Real.pi))⁻¹ * exp (-((1 - u) / 2) * z ^ 2) := by
    ext z; simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity), mul_assoc, ← exp_add]; congr 2; ring
  rw [hfn, integral_const_mul, integral_gaussian ((1 - u) / 2)]
  have hdiv : Real.pi / ((1 - u) / 2) = 2 * Real.pi / (1 - u) := by
    field_simp [(show (1 - u) ≠ 0 by linarith)]
  rw [hdiv, sqrt_div (by positivity)]
  have hsp : 0 < sqrt (2 * Real.pi) := sqrt_pos.mpr (by positivity)
  have hsu : 0 < sqrt (1 - u) := sqrt_pos.mpr (by linarith)
  field_simp [hsp.ne', hsu.ne']

private lemma stdGaussianVec_normSq_tail {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (gaussVec n).real {z : Fin n → ℝ | (n : ℝ) + 2 * sqrt ((n : ℝ) * t) + 2 * t <
      normSq z} ≤ exp (-t) := by
  have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set x : ℝ := sqrt (t / (n : ℝ))
  have hxp : 0 < x := sqrt_pos.mpr (div_pos ht hnp)
  have hx_sq : x ^ 2 = t / (n : ℝ) := sq_sqrt (by positivity)
  set u : ℝ := 2 * x / (1 + 2 * x)
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1mu : 1 - u = 1 / (1 + 2 * x) := by
    simp only [u]; field_simp [(show 1 + 2 * x ≠ 0 by linarith)]; ring
  have hmgf : ∀ m : ℕ, ∫ z : Fin m → ℝ, exp ((u / 2) * normSq z) ∂gaussVec m =
        (1 / sqrt (1 - u)) ^ m := by
    intro m
    induction m with
    | zero =>
      let _ := isProb_gaussVec 0
      simp [normSq]
    | succ q ih =>
      have hi1 : Integrable (fun s : ℝ => exp ((u / 2) * s ^ 2)) (gaussianReal 0 1) := by
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
          integrable_withDensity_iff (measurable_gaussianPDF 0 1)
            (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
        have hfn : (fun s : ℝ => exp ((u / 2) * s ^ 2) * (gaussianPDF 0 1 s).toReal) =
            fun s : ℝ => (sqrt (2 * Real.pi))⁻¹ * exp (-((1 - u) / 2) * s ^ 2) := by
          ext s; simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
          rw [ENNReal.toReal_ofReal (by positivity), mul_comm, mul_assoc, ← exp_add]
          congr 2; ring
        have : Integrable (fun s : ℝ =>
            (sqrt (2 * Real.pi))⁻¹ * exp (-((1 - u) / 2) * s ^ 2)) volume :=
          (integrable_exp_neg_mul_sq (by linarith : 0 < (1 - u) / 2)).const_mul _
        refine this.mono' ((continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
            (measurable_gaussianPDF 0 1).ennreal_toReal.aestronglyMeasurable)
          (Eventually.of_forall fun s => ?_)
        rw [Real.norm_of_nonneg (by positivity), congr_fun hfn s]
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (q + 1) => gaussianReal 0 1) 0).symm
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0).symm
      change ∫ z, exp ((u / 2) * normSq z)
        ∂Measure.pi (fun _ : Fin (q + 1) => gaussianReal 0 1) = _
      rw [← hmp.integral_comp e.measurableEmbedding]
      have hsplit : ∀ p : ℝ × (Fin q → ℝ), exp ((u / 2) * normSq (e p)) =
            exp ((u / 2) * p.1 ^ 2) * exp ((u / 2) * normSq p.2) := fun p => by
        simp only [normSq, Fin.sum_univ_succ, e, mul_add, exp_add]; simp
      calc ∫ p, (exp ((u / 2) * normSq (e p)))
            ∂(gaussianReal 0 1).prod (Measure.pi fun _ : Fin q => gaussianReal 0 1)
          = ∫ p, (fun s : ℝ => exp ((u / 2) * s ^ 2)) p.1 *
              (fun y : Fin q → ℝ => exp ((u / 2) * normSq y)) p.2
            ∂(gaussianReal 0 1).prod (Measure.pi fun _ : Fin q => gaussianReal 0 1) :=
            integral_congr_ae (Eventually.of_forall hsplit)
        _ = (1 / sqrt (1 - u)) ^ (q + 1) := by
            rw [integral_prod_mul (μ := gaussianReal 0 1)
              (ν := Measure.pi fun _ : Fin q => gaussianReal 0 1)
              (fun s : ℝ => exp ((u / 2) * s ^ 2))
              (fun y : Fin q → ℝ => exp ((u / 2) * normSq y)),
              integral_exp_mul_sq_gaussianReal hu1]
            change _ * (∫ z, exp (u / 2 * normSq z) ∂gaussVec q) = _
            rw [ih, pow_succ']
  have hint_n : Integrable (fun z : Fin n → ℝ => exp ((u / 2) * normSq z))
      (gaussVec n) := by
    by_contra hni
    have h0 := integral_undef hni
    rw [hmgf n] at h0
    have hpos : 0 < (1 / sqrt (1 - u)) ^ n := by
      have : 0 < sqrt (1 - u) := sqrt_pos.mpr (by linarith)
      positivity
    linarith
  set a : ℝ := (n : ℝ) + 2 * sqrt ((n : ℝ) * t) + 2 * t
  let E : Set (Fin n → ℝ) := {z | a < normSq z}
  have hEm : MeasurableSet E := measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).pow_const 2)
  let _ := isProb_gaussVec n
  have hmark : exp ((u / 2) * a) * (gaussVec n).real E ≤
      (1 / sqrt (1 - u)) ^ n := by
    rw [← hmgf n]
    have h1 : exp ((u / 2) * a) * (gaussVec n).real E =
        ∫ z, E.indicator (fun _ => exp ((u / 2) * a)) z ∂gaussVec n := by
      rw [integral_indicator_const _ hEm, smul_eq_mul, mul_comm]
    rw [h1]
    exact integral_mono ((integrable_const _).indicator hEm) hint_n fun z => by
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hz) (by positivity))
      · rw [Set.indicator_of_notMem hz]; exact (exp_pos _).le
  have hlog_ineq : log (1 + 2 * x) ≤ 2 * x * (1 + x) / (1 + 2 * x) := by
    let φ : ℝ → ℝ := fun y => 2 * y * (1 + y) / (1 + 2 * y) - log (1 + 2 * y)
    have hd : ∀ y ∈ Icc (0 : ℝ) x,
        HasDerivAt φ (4 * y ^ 2 / (1 + 2 * y) ^ 2) y := fun y hy => by
      have hpos : 0 < 1 + 2 * y := by linarith [hy.1]
      have hnum : HasDerivAt (fun s : ℝ => 2 * s * (1 + s)) (2 + 4 * y) y := by
        have := ((hasDerivAt_id y).const_mul 2).mul ((hasDerivAt_id y).const_add 1)
        exact this.congr_deriv (by dsimp only [id]; ring)
      have hden : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 y := by
        simpa using ((hasDerivAt_id y).const_mul 2).const_add 1
      have hlg : HasDerivAt (fun s : ℝ => log (1 + 2 * s)) (2 / (1 + 2 * y)) y :=
        hden.log hpos.ne'
      refine ((hnum.div hden hpos.ne').sub hlg).congr_deriv ?_
      field_simp [hpos.ne']; ring
    have hmono : MonotoneOn φ (Icc 0 x) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
        (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
        (fun y hy => by have := (interior_subset hy).1; positivity)
    have h0x : φ 0 ≤ φ x := hmono ⟨le_rfl, hxp.le⟩ ⟨hxp.le, le_rfl⟩ hxp.le
    simp only [φ, mul_zero, zero_mul, zero_div, add_zero, log_one, sub_zero] at h0x; linarith
  have hexp_cmp : (1 / sqrt (1 - u)) ^ n * exp (-((u / 2) * a)) ≤ exp (-t) := by
    have hpow : (1 / sqrt (1 - u)) ^ n = exp (((n : ℝ) / 2) * log (1 + 2 * x)) := by
      rw [h1mu, sqrt_div zero_le_one, sqrt_one, one_div_one_div,
        Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by linarith),
        rpow_def_of_pos (by linarith)]; congr 1; ring
    rw [hpow, ← exp_add]
    apply exp_le_exp.mpr
    have ha_eq : a = (n : ℝ) * (1 + 2 * x + 2 * x ^ 2) := by
      have hnt : sqrt ((n : ℝ) * t) = (n : ℝ) * x := by
        simp only [x]
        rw [sqrt_div ht.le, mul_div_assoc',
          show (n : ℝ) * sqrt t / sqrt (n : ℝ) = sqrt (n : ℝ) * sqrt t by
            have hsn : 0 < sqrt (n : ℝ) := sqrt_pos.mpr hnp
            field_simp [hsn.ne']; rw [sq_sqrt hnp.le],
          ← sqrt_mul hnp.le]
      have ht_eq : t = (n : ℝ) * x ^ 2 := by rw [hx_sq, mul_div_cancel₀ _ hnp.ne']
      simp only [a]; rw [hnt, ht_eq]; ring
    have halg : (u / 2) * a - t = ((n : ℝ) / 2) * (2 * x * (1 + x) / (1 + 2 * x)) := by
      have ht_eq : t = (n : ℝ) * x ^ 2 := by rw [hx_sq, mul_div_cancel₀ _ hnp.ne']
      rw [ha_eq, ht_eq]; simp only [u]
      field_simp [(show 1 + 2 * x ≠ 0 by linarith)]; ring
    have := mul_le_mul_of_nonneg_left hlog_ineq (show 0 ≤ (n : ℝ) / 2 by positivity)
    linarith
  have := mul_le_mul_of_nonneg_right hmark (exp_pos (-((u / 2) * a))).le
  rw [mul_comm (exp ((u / 2) * a)), mul_assoc, ← exp_add, add_neg_cancel,
    exp_zero, mul_one] at this
  exact this.trans hexp_cmp

private lemma exists_unit_sphere_net {n : ℕ} (_hn : 1 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ F : Finset (Fin n → ℝ), (∀ w ∈ F, normSq w = 1) ∧ (F.card : ℝ) ≤ (3 / η) ^ n ∧
      ∀ u : Fin n → ℝ, normSq u = 1 →
        ∃ w ∈ F, eNorm (u - w) ≤ η := by
  let toE : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm
  have hnorm : ∀ x : Fin n → ℝ, ‖toE x‖ = eNorm x := fun x => by
    simp [EuclideanSpace.norm_eq, toE, eNorm, normSq]
  have hsub_n : ∀ x y : Fin n → ℝ, ‖toE x - toE y‖ = eNorm (x - y) := fun x y =>
    hnorm (x - y)
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hcard_le : ∀ G : Finset (Fin n → ℝ), (∀ w ∈ G, normSq w = 1) →
      (∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ → η < eNorm (w₁ - w₂)) →
      (G.card : ℝ) ≤ (3 / η) ^ n := by
    intro G hGu hGsep
    have := Classical.decEq (Fin n → ℝ)
    let r : ℝ := η / 2
    let R : ℝ := 1 + η / 2
    have hr : 0 < r := by positivity
    have hR : 0 < R := by positivity
    have hR_le : R ≤ 3 / 2 := by dsimp only [R]; linarith
    let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
    have hdisj : Set.PairwiseDisjoint (G : Set (Fin n → ℝ))
        (fun w => Metric.ball (toE w) r) := fun w₁ hw₁ w₂ hw₂ hne =>
      Set.disjoint_left.mpr fun z hz₁ hz₂ => by
        have h1 : dist z (toE w₁) < r := Metric.mem_ball.mp hz₁
        have h2 : dist z (toE w₂) < r := Metric.mem_ball.mp hz₂
        have h3 : dist (toE w₁) (toE w₂) < η := by
          calc dist (toE w₁) (toE w₂) ≤ dist (toE w₁) z + dist z (toE w₂) := dist_triangle _ _ _
            _ = dist z (toE w₁) + dist z (toE w₂) := by rw [dist_comm (toE w₁)]
            _ < r + r := add_lt_add h1 h2
            _ = η := by simp only [r]; ring
        rw [dist_eq_norm, hsub_n] at h3; linarith [hGsep w₁ hw₁ w₂ hw₂ hne]
    have hsub : (⋃ w ∈ (G : Set (Fin n → ℝ)), Metric.ball (toE w) r) ⊆ Metric.ball 0 R := by
      intro z hz
      rcases Set.mem_iUnion₂.mp hz with ⟨w, hw, hzw⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hw1 : ‖toE w‖ = 1 := by rw [hnorm, eNorm, hGu w hw, sqrt_one]
      have hzw' : ‖z - toE w‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hzw
      calc ‖z‖ = ‖(z - toE w) + toE w‖ := by congr 1; abel
        _ ≤ ‖z - toE w‖ + ‖toE w‖ := norm_add_le _ _
        _ < r + 1 := by linarith
        _ = R := by simp [R, r, add_comm]
    have hvol : ∑ w ∈ G, μ (Metric.ball (toE w) r) ≤ μ (Metric.ball 0 R) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)]
      exact measure_mono hsub
    have hball_r : ∀ w : Fin n → ℝ,
        μ (Metric.ball (toE w) r) = ENNReal.ofReal (r ^ n) * μ (Metric.ball 0 1) := fun w => by
      rw [μ.addHaar_ball_of_pos (toE w) hr, hfinrank]
    have hball_R : μ (Metric.ball 0 R) = ENNReal.ofReal (R ^ n) * μ (Metric.ball 0 1) := by
      rw [μ.addHaar_ball_of_pos 0 hR, hfinrank]
    simp_rw [hball_r, hball_R] at hvol
    rw [sum_const, nsmul_eq_mul, ← mul_assoc] at hvol
    have hb0 : μ (Metric.ball 0 1) ≠ 0 := Metric.measure_ball_pos μ 0 zero_lt_one |>.ne'
    have hbt : μ (Metric.ball 0 1) ≠ ⊤ := (isCompact_closedBall 0 1).measure_lt_top.ne |> fun h =>
      ne_top_of_le_ne_top h (measure_mono Metric.ball_subset_closedBall)
    have hle_enn : (G.card : ℝ≥0∞) * ENNReal.ofReal (r ^ n) ≤ ENNReal.ofReal (R ^ n) :=
      (ENNReal.mul_le_mul_iff_left hb0 hbt).mp hvol
    have hle_r : (G.card : ℝ) * r ^ n ≤ R ^ n := by
      rw [show (G.card : ℝ≥0∞) = ENNReal.ofReal (G.card : ℝ) by simp,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle_enn
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
    calc (G.card : ℝ) ≤ R ^ n / r ^ n := (le_div_iff₀ (by positivity)).mpr hle_r
      _ = (R / r) ^ n := (div_pow R r n).symm
      _ ≤ (3 / η) ^ n := pow_le_pow_left₀ (by positivity) (by
          calc R / r ≤ (3 / 2) / (η / 2) := div_le_div_of_nonneg_right hR_le hr.le
            _ = 3 / η := by field_simp [hη0.ne']) n
  let B : ℕ := Nat.floor ((3 / η) ^ n)
  have hbuild : ∀ k : ℕ, (∃ F : Finset (Fin n → ℝ), (∀ w ∈ F, normSq w = 1) ∧
        (∀ w₁ ∈ F, ∀ w₂ ∈ F, w₁ ≠ w₂ → η < eNorm (w₁ - w₂)) ∧
        ∀ u, normSq u = 1 → ∃ w ∈ F, eNorm (u - w) ≤ η) ∨
      (∃ G : Finset (Fin n → ℝ), G.card = k ∧ (∀ w ∈ G, normSq w = 1) ∧
        ∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ → η < eNorm (w₁ - w₂)) := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨∅, rfl, by simp, by simp⟩
    | succ k ih =>
      rcases ih with hdone | ⟨G, hGc, hGu, hGsep⟩
      · exact Or.inl hdone
      · by_cases hcov : ∀ u, normSq u = 1 → ∃ w ∈ G, eNorm (u - w) ≤ η
        · exact Or.inl ⟨G, hGu, hGsep, hcov⟩
        · have hex : ∃ u, normSq u = 1 ∧ ∀ w ∈ G, η < eNorm (u - w) := by
            by_contra hno
            apply hcov; intro u hu
            by_contra hnu
            exact hno ⟨u, hu, fun w hw => lt_of_not_ge fun hle => hnu ⟨w, hw, hle⟩⟩
          rcases hex with ⟨u, hu, hfar⟩
          have := Classical.decEq (Fin n → ℝ)
          have hunG : u ∉ G := fun h => by
            have := hfar u h; simp [eNorm, normSq] at this; linarith
          refine Or.inr ⟨insert u G, by rw [card_insert_of_notMem hunG, hGc],
            fun w hw => (mem_insert.mp hw).elim (fun h => h ▸ hu) (hGu w),
            fun w₁ hw₁ w₂ hw₂ hne => ?_⟩
          rcases mem_insert.mp hw₁ with h1 | h1 <;>
            rcases mem_insert.mp hw₂ with h2 | h2
          · exact False.elim (hne (h1.trans h2.symm))
          · rw [h1]; exact hfar w₂ h2
          · rw [h2]
            have hsymm : eNorm (w₁ - u) = eNorm (u - w₁) :=
              congr_arg sqrt (sum_congr rfl fun j _ =>
                show (w₁ j - u j) ^ 2 = (u j - w₁ j) ^ 2 by ring)
            rw [hsymm]; exact hfar w₁ h1
          · exact hGsep w₁ h1 w₂ h2 hne
  rcases hbuild (B + 1) with ⟨F, hFu, hFsep, hFcov⟩ | ⟨G, hGc, hGu, hGsep⟩
  · exact ⟨F, hFu, hcard_le F hFu hFsep, hFcov⟩
  · exfalso
    have h1 : ((B + 1 : ℕ) : ℝ) ≤ (3 / η) ^ n := hGc ▸ hcard_le G hGu hGsep
    have h2 : (3 / η) ^ n < (B : ℝ) + 1 := Nat.lt_floor_add_one ((3 / η) ^ n)
    push_cast at h1; linarith

private lemma gaussian_badCap_prob_le {n N : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu_pos : 0 < u)
    (hu_le : u ≤ 1 / 20) (hLge : 800 ≤ log (N : ℝ)) (hNpos : (0 : ℝ) < (N : ℝ))
    {r : ℝ} (hr_ge1 : 1 ≤ r) (hr_le : r ≤ sqrt (2 * log (N : ℝ)))
    (hr_sq : r ^ 2 = 2 * log (N : ℝ) - 2 * (n : ℝ) * log (3 / u) -
      4 * log (log (N : ℝ)) - 10)
    (F : Finset (Fin n → ℝ)) (hFu : ∀ w ∈ F, normSq w = 1)
    (hFcard : (F.card : ℝ) ≤ (3 / u) ^ n) :
    (gMeas n N).real {X | ∃ w ∈ F, ∀ i : Fin N, dot w (X i) ≤ r} ≤
      1 / log (N : ℝ) := by
  let _ := isProb_gaussVec n
  let _ := isProb_gMeas n N
  set L : ℝ := log (N : ℝ)
  set s : ℝ := log L
  have hLpos : 0 < L := by linarith
  have hnge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog3u_pos : 0 < log (3 / u) := log_pos (by rw [one_lt_div hu_pos]; linarith)
  rw [show ({X : Fin N → Fin n → ℝ | ∃ w ∈ F, ∀ i : Fin N, dot w (X i) ≤ r}) =
    ⋃ w ∈ F, ⋂ i : Fin N, {X | dot w (X i) ≤ r} by ext X; simp]
  refine (measureReal_biUnion_finset_le F _).trans ?_
  have hterm : ∀ w ∈ F, (gMeas n N).real (⋂ i : Fin N, {X | dot w (X i) ≤ r}) ≤
        exp (-(N : ℝ) * (1 - stdNormalCDF r)) := fun w hw => by
    have hpi : (⋂ i : Fin N, {X : Fin N → Fin n → ℝ | dot w (X i) ≤ r}) =
        Set.univ.pi (fun _ : Fin N => {z : Fin n → ℝ | dot w z ≤ r}) := by ext X; simp
    rw [hpi, Measure.real, gaussianHalfspace_eq_pi, Measure.pi_pi,
      prob_dot_le_eq_stdNormalCDF (by omega) (hFu w hw), prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (stdNormalCDF_bounds r).1,
      ENNReal.toReal_ofReal (pow_nonneg (stdNormalCDF_bounds r).1 N)]
    have h1 : stdNormalCDF r ≤ exp (-(1 - stdNormalCDF r)) := by
      linarith [add_one_le_exp (-(1 - stdNormalCDF r))]
    exact (pow_le_pow_left₀ (stdNormalCDF_bounds r).1 h1 N).trans_eq
      (by rw [← exp_nat_mul]; congr 1; ring)
  have hexp_big : (n : ℝ) * log (3 / u) + s ≤ (N : ℝ) * (1 - stdNormalCDF r) := by
    have h1 : exp (L - r ^ 2 / 2) / (12 * sqrt (2 * L)) ≤
        (N : ℝ) * (1 - stdNormalCDF r) := by
      rw [exp_sub, exp_log hNpos,
        show (N : ℝ) / exp (r ^ 2 / 2) / (12 * sqrt (2 * L)) =
          (N : ℝ) * (exp (-r ^ 2 / 2) / (12 * sqrt (2 * L))) by
          rw [neg_div, exp_neg]; ring]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
          (by linarith)).trans (one_sub_stdNormalCDF_ge hr_ge1)) hNpos.le
    have halg : L - r ^ 2 / 2 = (n : ℝ) * log (3 / u) + 2 * s + 5 := by rw [hr_sq]; ring
    have he2s : exp (2 * s) = L ^ 2 := by
      rw [show (2 : ℝ) * s = ((2 : ℕ) : ℝ) * s by norm_num, exp_nat_mul, exp_log hLpos]
    rw [halg, exp_add, exp_add, he2s] at h1
    have h2 : exp ((n : ℝ) * log (3 / u)) * L ≤
        exp ((n : ℝ) * log (3 / u)) * L ^ 2 * exp 5 /
          (12 * sqrt (2 * L)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsL1 : 12 * sqrt (2 * L) ≤ L :=
        le_of_sq_le_sq (by rw [mul_pow, sq_sqrt (by positivity)]; nlinarith) hLpos.le
      have hLL : L * (12 * sqrt (2 * L)) ≤ L ^ 2 * exp 5 :=
        (mul_le_mul_of_nonneg_left hsL1 hLpos.le).trans
          (by rw [← sq]; exact le_mul_of_one_le_right (sq_nonneg L) (one_le_exp (by norm_num)))
      linarith [mul_le_mul_of_nonneg_left hLL (exp_pos ((n : ℝ) * log (3 / u))).le]
    have hl : 1 ≤ log (3 / u) :=
      (log_exp 1).symm.le.trans (log_le_log (exp_pos 1) (by
        rw [le_div_iff₀ hu_pos]
        linarith [exp_one_lt, mul_le_mul_of_nonneg_left hu_le (exp_pos 1).le]))
    have hA : 2 ≤ exp ((n : ℝ) * log (3 / u)) := by
      linarith [add_one_le_exp ((n : ℝ) * log (3 / u)),
        mul_le_mul hnge2 hl zero_le_one (by linarith)]
    have ha : (n : ℝ) * log (3 / u) ≤ exp ((n : ℝ) * log (3 / u)) := by
      linarith [add_one_le_exp ((n : ℝ) * log (3 / u))]
    have hb : s ≤ L := (log_le_sub_one_of_pos hLpos).trans (by linarith)
    exact (show (n : ℝ) * log (3 / u) + s ≤
      exp ((n : ℝ) * log (3 / u)) * L by nlinarith).trans (h2.trans h1)
  calc ∑ w ∈ F, (gMeas n N).real (⋂ i : Fin N, {X | dot w (X i) ≤ r})
      ≤ ∑ _w ∈ F, exp (-(N : ℝ) * (1 - stdNormalCDF r)) :=
        sum_le_sum fun w hw => hterm w hw
    _ = (F.card : ℝ) * exp (-(N : ℝ) * (1 - stdNormalCDF r)) := by simp
    _ ≤ (3 / u) ^ n * exp (-((n : ℝ) * log (3 / u) + s)) :=
        mul_le_mul hFcard (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
    _ = 1 / L := by
        rw [neg_add, exp_add, exp_neg, exp_nat_mul,
          exp_log (by positivity : 0 < 3 / u), ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul, exp_neg, exp_log hLpos, one_div]

private lemma gaussian_shell_event_prob {n N : ℕ} (hn : 2 ≤ n)
    (hL : 400 * (n : ℝ) ≤ log (N : ℝ)) :
    ∃ E : Set (Fin N → Fin n → ℝ), MeasurableSet E ∧
      1 - 2 / log (N : ℝ) ≤ (gMeas n N).real E ∧
      ∀ X ∈ E, Bornology.IsBounded (hPoly X) ∧ (∃ ρm ρp : ℝ, 0 < ρm ∧ ρm < ρp ∧
          (∀ x : Fin n → ℝ, eNorm x ≤ ρm → x ∈ hPoly X) ∧
          (∀ x ∈ hPoly X, eNorm x ≤ ρp) ∧
          sqrt ((ρp / ρm) ^ 2 - 1) ≤
            5 * ((n : ℝ) / log (N : ℝ)) ^ (1 / 4 : ℝ)) := by
  let _ := isProb_gaussVec n
  let _ := isProb_gMeas n N
  set L : ℝ := log (N : ℝ)
  have hnp : (0 : ℝ) < (n : ℝ) := by positivity
  have hnge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLge : 800 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => by
    simp [L, h0] at hLge; linarith)
  have hexpL : exp L = (N : ℝ) := exp_log hNpos
  set u : ℝ := sqrt ((n : ℝ) / L)
  have hu_pos : 0 < u := sqrt_pos.mpr (div_pos hnp hLpos)
  have hu_sq : u ^ 2 = (n : ℝ) / L := sq_sqrt (by positivity)
  have hu_le : u ≤ 1 / 20 := sqrt_le_iff.mpr ⟨by norm_num, by rw [div_le_iff₀ hLpos]; linarith⟩
  set s : ℝ := log L
  have hs_pos : 0 < s := log_pos (by linarith)
  have hsL : s / L ≤ (3 / 5) * u := by
    have h4 : s ≤ 4 * L ^ (1 / 4 : ℝ) := by
      have h1 : log (L ^ (1 / 4 : ℝ)) ≤ L ^ (1 / 4 : ℝ) :=
        (log_le_sub_one_of_pos (rpow_pos_of_pos hLpos _)).trans (by linarith)
      rw [log_rpow hLpos] at h1; linarith
    have hu_low : sqrt (2 / L) ≤ u :=
      sqrt_le_sqrt (div_le_div_of_nonneg_right hnge2 hLpos.le)
    have hstep : 4 * L ^ (1 / 4 : ℝ) / L ≤ (3 / 5) * sqrt (2 / L) := by
      rw [div_le_iff₀ hLpos]
      have hq : 4 * L ^ (1 / 4 : ℝ) ≤ (3 / 5) * sqrt 2 * L ^ (1 / 2 : ℝ) := by
        have h1 : L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) = L ^ (1 / 2 : ℝ) := by
          rw [← rpow_add hLpos]; norm_num
        have hL14 : (5 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
          have : (5 : ℝ) ^ 4 ≤ (L ^ (1 / 4 : ℝ)) ^ 4 := by
            have heq : (L ^ (1 / 4 : ℝ)) ^ 4 = L := by
              rw [← rpow_natCast, ← rpow_mul hLpos.le]; norm_num
            rw [heq]; linarith
          by_contra hlt
          linarith [pow_lt_pow_left₀ (lt_of_not_ge hlt) (by positivity) (by norm_num : 4 ≠ 0)]
        have hs2 : (7 / 5 : ℝ) ≤ sqrt 2 := by rw [le_sqrt] <;> norm_num
        have : (4 : ℝ) ≤ (3 / 5) * sqrt 2 * L ^ (1 / 4 : ℝ) := by nlinarith
        calc 4 * L ^ (1 / 4 : ℝ)
            ≤ ((3 / 5) * sqrt 2 * L ^ (1 / 4 : ℝ)) * L ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = (3 / 5) * sqrt 2 * L ^ (1 / 2 : ℝ) := by rw [mul_assoc, h1]
      have hrhs : (3 / 5) * sqrt (2 / L) * L = (3 / 5) * sqrt 2 * L ^ (1 / 2 : ℝ) := by
        have hsl : 0 < sqrt L := sqrt_pos.mpr hLpos
        rw [sqrt_div (by norm_num), ← Real.sqrt_eq_rpow]
        field_simp [hsl.ne']; rw [sq_sqrt hLpos.le]
      linarith
    exact (div_le_div_of_nonneg_right h4 hLpos.le).trans (hstep.trans (by linarith))
  set Rm2 : ℝ := (n : ℝ) + 2 * sqrt ((n : ℝ) * (L + s)) + 2 * (L + s)
  have hRm2_pos : 0 < Rm2 := by positivity
  set Rm : ℝ := sqrt Rm2
  have hRm_pos : 0 < Rm := sqrt_pos.mpr hRm2_pos
  have hRm2_le : Rm2 ≤ 2 * L * (1 + 2 * u) := by
    have h1 : (n : ℝ) = L * u ^ 2 := by rw [hu_sq, mul_div_cancel₀ _ hLpos.ne']
    have h2 : s ≤ (3 / 5) * u * L := (div_le_iff₀ hLpos).mp hsL
    have h3 : sqrt ((n : ℝ) * (L + s)) ≤ L * u * (1 + (3 / 10) * u) := by
      rw [← sqrt_sq (by positivity : 0 ≤ L * u * (1 + (3 / 10) * u))]
      refine sqrt_le_sqrt ?_
      rw [h1]
      have : L + s ≤ L * (1 + (3 / 5) * u) := by linarith
      calc L * u ^ 2 * (L + s) ≤ L * u ^ 2 * (L * (1 + (3 / 5) * u)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = (L * u) ^ 2 * (1 + (3 / 5) * u) := by ring
        _ ≤ (L * u) ^ 2 * (1 + (3 / 10) * u) ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u]) (sq_nonneg _)
        _ = (L * u * (1 + (3 / 10) * u)) ^ 2 := by ring
    have h4 : Rm2 ≤ 2 * L + L * u * (u + 2 * (1 + (3 / 10) * u) + 6 / 5) := by
      have : Rm2 = L * u ^ 2 + 2 * sqrt ((n : ℝ) * (L + s)) + 2 * (L + s) := by
        simp only [Rm2]; rw [h1]
      linarith
    have h5 : L * u * (u + 2 * (1 + (3 / 10) * u) + 6 / 5) ≤ L * u * 4 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hlog3u_pos : 0 < log (3 / u) := log_pos (by rw [one_lt_div hu_pos]; linarith)
  have hulog : u * log (3 / u) ≤ 1 := by
    have h1 : log (3 / u) ≤ 2 * sqrt (3 / u) := by
      have hsq : sqrt (3 / u) ^ 2 = 3 / u := sq_sqrt (by positivity)
      have hlg := log_le_sub_one_of_pos (sqrt_pos.mpr (show 0 < 3 / u by positivity))
      have hlp : log (3 / u) = 2 * log (sqrt (3 / u)) := by
        conv_lhs => rw [← hsq]
        rw [log_pow, Nat.cast_ofNat]
      linarith
    calc u * log (3 / u) ≤ u * (2 * sqrt (3 / u)) :=
          mul_le_mul_of_nonneg_left h1 hu_pos.le
      _ = 2 * sqrt (3 * u) := by
          have hsu : 0 < sqrt u := sqrt_pos.mpr hu_pos
          rw [sqrt_div (by norm_num : (0 : ℝ) ≤ 3), sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
          field_simp [hsu.ne']; rw [sq_sqrt hu_pos.le]
      _ ≤ 1 := by
          have : sqrt (3 * u) ≤ 1 / 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
          linarith
  set r2 : ℝ := 2 * L - 2 * (n : ℝ) * log (3 / u) - 4 * s - 10
  have hr2_ge : 2 * L * (1 - 2 * u) ^ 2 ≤ r2 := by
    have hn_eq : (n : ℝ) = L * u ^ 2 := by rw [hu_sq, mul_div_cancel₀ _ hLpos.ne']
    have h1 : 2 * (n : ℝ) * log (3 / u) ≤ 2 * L * u := by
      rw [hn_eq, show 2 * (L * u ^ 2) * log (3 / u) = (2 * L * u) * (u * log (3 / u)) by
        ring]
      exact mul_le_of_le_one_right (by positivity) hulog
    have h2 : 4 * s ≤ (12 / 5) * L * u := by
      have := (div_le_iff₀ hLpos).mp hsL; linarith
    have h3 : (10 : ℝ) ≤ (1 / 2) * L * u := by
      have : (2 : ℝ) ≤ L * u ^ 2 := by linarith
      have : (2 : ℝ) ≤ (L * u) * (1 / 20) :=
        this.trans (by rw [show L * u ^ 2 = (L * u) * u by ring]; exact
          mul_le_mul_of_nonneg_left hu_le (by positivity))
      linarith
    have h5 : 2 * L * (1 - (1 - 2 * u) ^ 2) ≥ 5 * (L * u) := by
      have : 1 - (1 - 2 * u) ^ 2 ≥ (5 / 2) * u := by nlinarith [sq_nonneg u]
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * L by positivity)
      linarith
    linarith
  set r : ℝ := sqrt r2
  have hr2_nn : 0 ≤ r2 := le_trans (mul_nonneg (by positivity) (sq_nonneg _)) hr2_ge
  have hr_ge : sqrt (2 * L) * (1 - 2 * u) ≤ r := by
    rw [← sqrt_sq (show 0 ≤ 1 - 2 * u by linarith), ← sqrt_mul (by positivity)]
    exact sqrt_le_sqrt hr2_ge
  have hr_ge1 : 1 ≤ r := by
    have hs2L : 40 ≤ sqrt (2 * L) := le_sqrt_of_sq_le (by linarith)
    have : (1 : ℝ) ≤ 40 * (1 - 2 * u) := by linarith
    exact this.trans ((mul_le_mul_of_nonneg_right hs2L (by linarith)).trans hr_ge)
  have hr_le : r ≤ sqrt (2 * L) :=
    sqrt_le_sqrt (by simp only [r2]; linarith [mul_pos hnp hlog3u_pos])
  set Rp : ℝ := r - u * Rm
  have hRp_ge : sqrt (2 * L) * (1 - 4 * u) ≤ Rp := by
    have hRm_le : Rm ≤ sqrt (2 * L) * (1 + u) := by
      rw [← sqrt_sq (by positivity : 0 ≤ 1 + u), ← sqrt_mul (by positivity)]
      exact sqrt_le_sqrt (hRm2_le.trans
        (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u]) (by positivity)))
    have hur : u * Rm ≤ sqrt (2 * L) * (2 * u) :=
      (mul_le_mul_of_nonneg_left hRm_le hu_pos.le).trans (by
        rw [← mul_assoc, mul_comm u, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (sqrt_nonneg _))
    linarith
  have h1m4u : 0 < 1 - 4 * u := by linarith
  have hRp_pos : 0 < Rp := lt_of_lt_of_le (mul_pos (sqrt_pos.mpr (by positivity)) h1m4u) hRp_ge
  have hRp_lt_Rm : Rp < Rm := by
    have : r < Rm := sqrt_lt_sqrt hr2_nn
      (by simp only [r2, Rm2]; linarith [mul_pos hnp hlog3u_pos,
        sqrt_nonneg ((n : ℝ) * (L + s))])
    linarith [mul_pos hu_pos hRm_pos]
  have hDelta : sqrt (((1 / Rp) / (1 / Rm)) ^ 2 - 1) ≤ 5 * ((n : ℝ) / L) ^ (1 / 4 : ℝ) := by
    have hrat : (1 / Rp) / (1 / Rm) = Rm / Rp := by field_simp [hRp_pos.ne', hRm_pos.ne']
    have hu14 : sqrt u = ((n : ℝ) / L) ^ (1 / 4 : ℝ) := by
      simp only [u]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← rpow_mul (by positivity)]
      norm_num
    rw [hrat, ← hu14]
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt hu_pos.le]
    have h1 : (Rm / Rp) ^ 2 ≤ (1 + 2 * u) / (1 - 4 * u) ^ 2 := by
      rw [div_pow, sq_sqrt hRm2_pos.le]
      have hRp2 : 2 * L * (1 - 4 * u) ^ 2 ≤ Rp ^ 2 := by
        have := mul_self_le_mul_self (mul_nonneg (sqrt_nonneg _) h1m4u.le) hRp_ge
        rw [← sq, ← sq, mul_pow, sq_sqrt (by positivity)] at this; exact this
      exact (div_le_div_iff₀ (sq_pos_of_pos hRp_pos) (sq_pos_of_pos h1m4u)).mpr (by
          calc Rm2 * (1 - 4 * u) ^ 2 ≤ 2 * L * (1 + 2 * u) * (1 - 4 * u) ^ 2 :=
                mul_le_mul_of_nonneg_right hRm2_le (sq_nonneg _)
            _ = (1 + 2 * u) * (2 * L * (1 - 4 * u) ^ 2) := by ring
            _ ≤ (1 + 2 * u) * Rp ^ 2 := mul_le_mul_of_nonneg_left hRp2 (by positivity))
    have h2 : (1 + 2 * u) / (1 - 4 * u) ^ 2 - 1 ≤ (5 : ℝ) ^ 2 * u := by
      rw [sub_le_iff_le_add, div_le_iff₀ (sq_pos_of_pos h1m4u)]
      have hlow : 1 - 8 * u ≤ (1 - 4 * u) ^ 2 := by linarith [sq_nonneg (4 * u)]
      have hmul := mul_le_mul_of_nonneg_left hlow (show 0 ≤ (5 : ℝ) ^ 2 * u + 1 by positivity)
      have hu2 : u * u ≤ (1 / 20) * u := mul_le_mul_of_nonneg_right hu_le hu_pos.le
      linarith
    linarith
  obtain ⟨F, hFu, hFcard, hFcov⟩ := exists_unit_sphere_net (by omega : 1 ≤ n) hu_pos (by linarith)
  let badNorm : Set (Fin N → Fin n → ℝ) := {X | ∃ i : Fin N, Rm2 < normSq (X i)}
  let badCap : Set (Fin N → Fin n → ℝ) := {X | ∃ w ∈ F, ∀ i : Fin N, dot w (X i) ≤ r}
  have hbn_m : MeasurableSet badNorm := by
    have : badNorm = ⋃ i : Fin N, {X | Rm2 < normSq (X i)} := by ext X; simp [badNorm]
    rw [this]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun k _ =>
        ((measurable_pi_apply k).comp (measurable_pi_apply i)).pow_const 2)
  have hbc_m : MeasurableSet badCap := by
    have : badCap = ⋃ w ∈ F, ⋂ i : Fin N, {X | dot w (X i) ≤ r} := by ext X; simp [badCap]
    rw [this]
    exact MeasurableSet.biUnion F.countable_toSet fun w _ => MeasurableSet.iInter fun i =>
      measurableSet_le (Finset.measurable_sum _ fun k _ =>
        measurable_const.mul ((measurable_pi_apply k).comp (measurable_pi_apply i)))
        measurable_const
  have hbn_prob : (gMeas n N).real badNorm ≤ 1 / L := by
    have hu_eq : badNorm = ⋃ i : Fin N, {X | Rm2 < normSq (X i)} := by ext X; simp [badNorm]
    rw [hu_eq]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have hterm : ∀ i : Fin N, (gMeas n N).real {X | Rm2 < normSq (X i)} ≤
          exp (-(L + s)) := fun i => by
      have hmp : MeasurePreserving (fun X : Fin N → Fin n → ℝ => X i)
          (gMeas n N) (gaussVec n) :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin N => gaussVec n) i
      have hms : MeasurableSet {z : Fin n → ℝ | Rm2 < normSq z} :=
        measurableSet_lt measurable_const
          (Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).pow_const 2)
      have heq : (gMeas n N).real {X | Rm2 < normSq (X i)} =
          (gaussVec n).real {z | Rm2 < normSq z} := by
        simp only [Measure.real, ← hmp.measure_preimage hms.nullMeasurableSet]; rfl
      rw [heq]; exact stdGaussianVec_normSq_tail (by omega) (by positivity : 0 < L + s)
    calc ∑ i : Fin N, (gMeas n N).real {X | Rm2 < normSq (X i)}
        ≤ ∑ _i : Fin N, exp (-(L + s)) := sum_le_sum fun i _ => hterm i
      _ = (N : ℝ) * exp (-(L + s)) := by simp
      _ = 1 / L := by
          rw [neg_add, exp_add, exp_neg, exp_neg, hexpL, exp_log hLpos,
            ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul, one_div]
  have hbc_prob : (gMeas n N).real badCap ≤ 1 / L :=
    gaussian_badCap_prob_le hn hu_pos hu_le hLge hNpos hr_ge1 hr_le
      (sq_sqrt hr2_nn) F hFu hFcard
  refine ⟨(badNorm ∪ badCap)ᶜ, (hbn_m.union hbc_m).compl, ?_, fun X hX => ?_⟩
  · rw [measureReal_compl (hbn_m.union hbc_m), real_univ_one _]
    have hun := (measureReal_union_le (μ := gMeas n N) badNorm badCap).trans
      (add_le_add hbn_prob hbc_prob)
    have h2L : 1 / L + 1 / L = 2 / L := by ring
    linarith
  · have hnorm_ok : ∀ i : Fin N, eNorm (X i) ≤ Rm := fun i => by
      have hle : normSq (X i) ≤ Rm2 := le_of_not_gt fun h => hX (Or.inl ⟨i, h⟩)
      exact sqrt_le_sqrt hle
    have hcap_ok : ∀ w ∈ F, ∃ i : Fin N, r < dot w (X i) := fun w hw => by
      by_contra hall
      exact hX (Or.inr ⟨w, hw, fun i => le_of_not_gt fun h => hall ⟨i, h⟩⟩)
    have hin : ∀ x : Fin n → ℝ, eNorm x ≤ 1 / Rm → x ∈ hPoly X := fun x hx i =>
      (dot_le_euclidNorm_mul x (X i)).trans <|
        (mul_le_mul hx (hnorm_ok i) (euclidNorm_nonneg _) (by positivity)).trans_eq
          (one_div_mul_cancel hRm_pos.ne')
    have hout : ∀ x ∈ hPoly X, eNorm x ≤ 1 / Rp := fun x hx => by
      by_cases hx0 : eNorm x = 0
      · rw [hx0]; positivity
      · have hxp : 0 < eNorm x := lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm hx0)
        let ux : Fin n → ℝ := (1 / eNorm x) • x
        have hux : normSq ux = 1 := by
          simp only [normSq, ux, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
          change (1 / eNorm x) ^ 2 * normSq x = 1
          rw [one_div, inv_pow, euclidNorm_sq, inv_mul_cancel₀
              (by have := sq_pos_of_pos hxp; rw [euclidNorm_sq] at this; exact this.ne')]
        obtain ⟨w, hwF, huw⟩ := hFcov ux hux
        obtain ⟨i, hi⟩ := hcap_ok w hwF
        have hux_gt : Rp < dot ux (X i) := by
          have hdiff : dot w (X i) - dot ux (X i) ≤ u * Rm := by
            have heq : dot w (X i) - dot ux (X i) = dot (w - ux) (X i) := by rw [dot_sub_left]
            have hsym : eNorm (w - ux) = eNorm (ux - w) := by
              unfold eNorm; congr 1; simp only [normSq, Pi.sub_apply]
              exact sum_congr rfl fun k _ => by ring
            rw [heq]
            exact (dot_le_euclidNorm_mul _ _).trans
              (mul_le_mul (hsym.le.trans huw) (hnorm_ok i) (euclidNorm_nonneg _) hu_pos.le)
          linarith
        have hle1 : dot ux (X i) ≤ 1 / eNorm x := by
          simp only [ux, dot_smul_left]; exact mul_le_of_le_one_right (by positivity) (hx i)
        have hlt : Rp < 1 / eNorm x := hux_gt.trans_le hle1
        exact (le_div_iff₀ hRp_pos).mpr ((mul_comm (eNorm x) Rp) ▸
          ((lt_div_iff₀ hxp).mp hlt).le)
    have hbdd : Bornology.IsBounded (hPoly X) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1 / Rp, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      refine le_trans ?_ (hout x hx)
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (single_le_sum (f := fun j => x j ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
    exact ⟨hbdd, 1 / Rm, 1 / Rp, by positivity,
      one_div_lt_one_div_of_lt hRp_pos hRp_lt_Rm, hin, hout, hDelta⟩

/-! ## Section 6: Main exported theorems (Complete Expansion Phase Diagram) -/

private lemma shell_nonexpander_event {n N : ℕ} (hn : 2 ≤ n)
    (hL : 400 * (n : ℝ) ≤ log (N : ℝ)) :
    ∃ E : Set (Fin N → Fin n → ℝ), NullMeasurableSet E (gMeas n N) ∧
      ENNReal.ofReal (1 - 3 / log (N : ℝ) ^ (1 / 8 : ℝ)) ≤ gMeas n N E ∧
      ∀ X ∈ E, IsCompact (hPoly X) ∧
        (∃ hfin : (polytopeVertices (hPoly X)).Finite,
          (polytopeSkeleton (hPoly X)).Connected ∧
          @IsRegularGraph _ hfin.fintype (polytopeSkeleton (hPoly X)) n ∧
          (1 / 5 : ℝ) * (log (N : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) ≤
            (@Fintype.card _ hfin.fintype : ℝ) ∧
          (@Fintype.card _ hfin.fintype : ℝ) ≤ (40 * log (N : ℝ)) ^ n ∧
          ∃ u v : polytopeVertices (hPoly X),
            (1 / 5 : ℝ) * (log (N : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) ≤
              ((polytopeSkeleton (hPoly X)).dist u v : ℝ)) ∧
        (∀ ε c : ℝ, 0 < ε → ε ≤ 1 / 2 →
          40 * (n : ℝ) ^ (5 / 4 : ℝ) * log (40 * log (N : ℝ)) ≤
            ε * log (N : ℝ) ^ (1 / 4 : ℝ) →
          40 * (n : ℝ) ^ (5 / 4 : ℝ) * log (40 * log (N : ℝ)) /
            (ε * log (N : ℝ) ^ (1 / 4 : ℝ)) ≤ c →
          ¬ IsPolytopeVertexExpander (hPoly X) ε c ∧
          ¬ IsPolytopeOpenNbhdExpander (hPoly X) ε (1 + c) ∧
          ¬ IsPolytopeEdgeExpander (hPoly X) ε ((n : ℝ) * c)) := by
  let _ := isProb_gMeas n N
  set L : ℝ := log (N : ℝ)
  have hnp : (0 : ℝ) < (n : ℝ) := by positivity
  have hnge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLge : 800 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  obtain ⟨Eshell, hEs_m, hEs_prob, hEs_spec⟩ := gaussian_shell_event_prob hn hL
  set Bv : ℝ := L ^ (1 / 8 : ℝ) * (40 * sqrt L) ^ n
  have hBv_pos : 0 < Bv := by positivity
  have hBv_le : Bv ≤ (40 * L) ^ n := by
    simp only [Bv]; rw [mul_pow, mul_pow, mul_comm (L ^ (1 / 8 : ℝ)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hLpos.le,
      ← rpow_add hLpos, ← rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hvc_int := integrable_vertexCount n N
  let g0 : (Fin N → Fin n → ℝ) → ℝ := hvc_int.aestronglyMeasurable.mk (fun X => (vertexCount X : ℝ))
  have hgm : Measurable g0 := hvc_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgae : (fun X => (vertexCount X : ℝ)) =ᵐ[gMeas n N] g0 :=
    hvc_int.aestronglyMeasurable.ae_eq_mk
  let badVg : Set (Fin N → Fin n → ℝ) := {X | Bv < g0 X}
  have hbm : MeasurableSet badVg := measurableSet_lt measurable_const hgm
  have hmark : (gMeas n N).real badVg ≤ 1 / L ^ (1 / 8 : ℝ) := by
    have h1 : Bv * (gMeas n N).real badVg ≤
        ∫ X, (vertexCount X : ℝ) ∂gMeas n N := by
      have h2 : Bv * (gMeas n N).real badVg =
          ∫ X, badVg.indicator (fun _ => Bv) X ∂gMeas n N := by
        rw [integral_indicator_const _ hbm, smul_eq_mul, mul_comm]
      rw [h2]
      refine integral_mono_ae ((integrable_const Bv).indicator hbm) hvc_int ?_
      filter_upwards [hgae] with X hX
      by_cases hx : X ∈ badVg
      · rw [Set.indicator_of_mem hx, hX]; exact le_of_lt hx
      · rw [Set.indicator_of_notMem hx]; exact Nat.cast_nonneg _
    have hle := h1.trans (expected_vertexCount_le hn hL)
    rw [le_div_iff₀ (by positivity)]
    have hprod : (gMeas n N).real badVg * L ^ (1 / 8 : ℝ) *
        (40 * sqrt L) ^ n ≤ 1 * (40 * sqrt L) ^ n := by
      calc (gMeas n N).real badVg * L ^ (1 / 8 : ℝ) * (40 * sqrt L) ^ n
          = Bv * (gMeas n N).real badVg := by simp only [Bv]; ring
        _ ≤ 1 * (40 * sqrt L) ^ n := by rw [one_mul]; exact hle
    exact le_of_mul_le_mul_right hprod (by positivity)
  let Egood : Set (Fin N → Fin n → ℝ) :=
    (Eshell ∩ badVgᶜ) ∩ {X | PolytopeGP X ∧ (vertexCount X : ℝ) = g0 X}
  have hae_full : (Eshell ∩ badVgᶜ : Set (Fin N → Fin n → ℝ)) =ᵐ[gMeas n N]
      Egood := by
    filter_upwards [ae_polytopeGP n N, hgae] with X hgp hgx
    exact propext ⟨fun h => ⟨h, hgp, hgx⟩, And.left⟩
  have hprob_good : ENNReal.ofReal (1 - 3 / L ^ (1 / 8 : ℝ)) ≤
      gMeas n N Egood := by
    rw [← measure_congr hae_full]
    have hreal : 1 - 3 / L ^ (1 / 8 : ℝ) ≤
        (gMeas n N).real (Eshell ∩ badVgᶜ) := by
      have hsub : (Eshell ∩ badVgᶜ)ᶜ = Eshellᶜ ∪ badVg := by
        ext X; simp [Classical.or_iff_not_imp_left]
      have hm_inter : MeasurableSet (Eshell ∩ badVgᶜ) := hEs_m.inter hbm.compl
      rw [← compl_compl (Eshell ∩ badVgᶜ), measureReal_compl hm_inter.compl, real_univ_one _, hsub]
      have hun := measureReal_union_le (μ := gMeas n N) Eshellᶜ badVg
      have hec : (gMeas n N).real Eshellᶜ ≤ 2 / L := by
        rw [measureReal_compl hEs_m, real_univ_one _]; linarith
      have hpow18 : L ^ (1 / 8 : ℝ) ≤ L := by
        have h1 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ L by linarith)
          (show (1 / 8 : ℝ) ≤ 1 by norm_num)
        rwa [rpow_one] at h1
      have hL18 : 2 / L ≤ 2 / L ^ (1 / 8 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow18
      have h3 : 2 / L ^ (1 / 8 : ℝ) + 1 / L ^ (1 / 8 : ℝ) = 3 / L ^ (1 / 8 : ℝ) := by ring
      linarith
    exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  refine ⟨Egood, (hEs_m.inter hbm.compl).nullMeasurableSet.congr hae_full, hprob_good,
    fun X ⟨⟨hXs, hXnv⟩, hgp, hgx⟩ => ?_⟩
  rcases hEs_spec X hXs with ⟨hbdd, ρm, ρp, hρm, hρlt, hin, hout, hDelta⟩
  have hclosed : IsClosed (hPoly X) := by
    rw [show hPoly X = ⋂ i : Fin N, {x : Fin n → ℝ | ∑ j : Fin n, x j * X i j ≤ 1} by
      ext x; simp [hPoly, halfspacePolytope, dot]]
    exact isClosed_iInter fun i => isClosed_le
      (continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).mul continuous_const)
      continuous_const
  have hcomp : IsCompact (hPoly X) :=
    Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hfin : (polytopeVertices (hPoly X)).Finite :=
    (finite_and_vertexCount_le_choose hgp).1
  have hcard_le : (@Fintype.card _ hfin.fintype : ℝ) ≤ (40 * L) ^ n := by
    have h1 : (vertexCount X : ℝ) ≤ Bv := le_of_not_gt fun h => hXnv (show Bv < g0 X by linarith)
    have h2 : vertexCount X = @Fintype.card _ hfin.fintype :=
      @Nat.card_eq_fintype_card _ hfin.fintype
    exact (h2 ▸ h1).trans hBv_le
  have hconn : (polytopeSkeleton (hPoly X)).Connected :=
    skeleton_connected_of_bounded (by omega) hgp hbdd
  have hreg : @IsRegularGraph _ hfin.fintype (polytopeSkeleton (hPoly X)) n :=
    skeleton_isRegular_of_bounded (by omega) hgp hbdd hfin
  have hinner_norm : ∀ i : Fin N, eNorm (X i) ≤ 1 / ρm := fun i => by
    by_cases h0 : eNorm (X i) = 0
    · rw [h0]; positivity
    · have hp : 0 < eNorm (X i) := lt_of_le_of_ne (euclidNorm_nonneg _) (Ne.symm h0)
      have hx : (ρm / eNorm (X i)) • X i ∈ hPoly X := hin _ (by
        have hsq : normSq ((ρm / eNorm (X i)) • X i) = ρm ^ 2 := by
          simp only [normSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
          change (ρm / eNorm (X i)) ^ 2 * normSq (X i) = ρm ^ 2
          rw [← euclidNorm_sq, div_pow, div_mul_cancel₀ _ (sq_pos_of_pos hp).ne']
        rw [eNorm, hsq, sqrt_sq hρm.le])
      have hd := hx i
      rw [dot_smul_left, ← euclidNormSq_eq_dot, ← euclidNorm_sq, sq,
        div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at hd
      exact (le_div_iff₀' hρm).mpr hd
  obtain ⟨_, uV, vV, hreach_uv, hsh⟩ := shell_diameter_lower_bound hn hgp hρm hρlt hinner_norm hout
  have hdist_ge : (1 / 5 : ℝ) * (L / (n : ℝ)) ^ (1 / 4 : ℝ) ≤
      ((polytopeSkeleton (hPoly X)).dist uV vV : ℝ) := by
    refine le_trans ?_ hsh
    have hrad_pos : 0 < sqrt ((ρp / ρm) ^ 2 - 1) :=
      sqrt_pos.mpr (by have : 1 < ρp / ρm := (one_lt_div hρm).mpr hρlt; nlinarith)
    have hinv : (L / (n : ℝ)) ^ (1 / 4 : ℝ) * ((n : ℝ) / L) ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show L / (n : ℝ) * ((n : ℝ) / L) = 1 by field_simp [hnp.ne', hLpos.ne'], Real.one_rpow]
    rw [le_div_iff₀ hrad_pos]
    calc (1 / 5 : ℝ) * (L / (n : ℝ)) ^ (1 / 4 : ℝ) * sqrt ((ρp / ρm) ^ 2 - 1)
        ≤ (1 / 5 : ℝ) * (L / (n : ℝ)) ^ (1 / 4 : ℝ) * (5 * ((n : ℝ) / L) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hDelta (by positivity)
      _ = (L / (n : ℝ)) ^ (1 / 4 : ℝ) * ((n : ℝ) / L) ^ (1 / 4 : ℝ) := by ring
      _ = 1 := hinv
  have hdist_le_card : ((polytopeSkeleton (hPoly X)).dist uV vV : ℝ) ≤
      (@Fintype.card _ hfin.fintype : ℝ) := by
    let _ := hfin.fintype
    obtain ⟨p, hp⟩ := hreach_uv.exists_walk_length_eq_dist
    have hsp := p.isPath_of_length_eq_dist hp
    have hnodup := hsp.support_nodup
    have hlen : p.length < Fintype.card (polytopeVertices (hPoly X)) := by
      have := hnodup.length_le_card
      rw [SimpleGraph.Walk.length_support] at this; omega
    rw [← hp]; exact_mod_cast hlen.le
  refine ⟨hcomp, ⟨hfin, hconn, hreg, hdist_ge.trans hdist_le_card, hcard_le, uV, vV, hdist_ge⟩,
    fun ε c hε0 hε1 hthresh hc => ?_⟩
  have hnot_v : ¬ IsPolytopeVertexExpander (hPoly X) ε c := by
    rintro ⟨hf', _, hexp⟩
    let _ : Fintype (polytopeVertices (hPoly X)) := hf'.fintype
    have hf_eq : Fintype.card (polytopeVertices (hPoly X)) =
        @Fintype.card _ hfin.fintype := @Fintype.card_congr _ _ _ hfin.fintype (Equiv.refl _)
    set rate : ℝ := 40 * (n : ℝ) ^ (5 / 4 : ℝ) * log (40 * L) / (ε * L ^ (1 / 4 : ℝ))
    have hlog40 : 1 ≤ log (40 * L) := (log_exp 1).symm.le.trans
        (log_le_log (exp_pos 1) (by linarith [exp_one_lt]))
    have hrate_pos : 0 < rate := by positivity
    have hrate_le1 : rate ≤ 1 := (div_le_one (by positivity)).mpr hthresh
    set c' : ℝ := min c 1
    have hc'_pos : 0 < c' := lt_min (hrate_pos.trans_le hc) zero_lt_one
    have hc'_le1 : c' ≤ 1 := min_le_right _ _
    have hrate_c' : rate ≤ c' := le_min hc hrate_le1
    have hexp' : IsVertexExpander (polytopeSkeleton (hPoly X)) ε c' :=
      fun S hSn hSc => (mul_le_mul_of_nonneg_right (min_le_left c 1) (Nat.cast_nonneg _)).trans
        (hexp S hSn hSc)
    set D : ℕ := (polytopeSkeleton (hPoly X)).dist uV vV
    have hD_low : (1 / 5 : ℝ) * (L / (n : ℝ)) ^ (1 / 4 : ℝ) ≤ (D : ℝ) := hdist_ge
    have hn54 : (n : ℝ) ^ (5 / 4 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have : (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
        rw [← rpow_add hnp]; norm_num
      rwa [rpow_one, eq_comm] at this
    have hLn14 : (L / (n : ℝ)) ^ (1 / 4 : ℝ) = L ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.div_rpow hLpos.le hnp.le _
    have hD_6 : 6 / ε ≤ (D : ℝ) := by
      have h1 : 8 * (n : ℝ) * log (40 * L) / ε ≤
          (1 / 5 : ℝ) * (L / (n : ℝ)) ^ (1 / 4 : ℝ) := by
        rw [hLn14, div_le_iff₀ hε0]
        have hn14p : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
        have := hthresh; rw [hn54] at this
        have h2 : 40 * (n : ℝ) * log (40 * L) ≤
            ε * (L ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hn14p]; linarith
        linarith
      refine (div_le_div_of_nonneg_right ?_ hε0.le).trans (h1.trans hD_low)
      nlinarith
    have hbound := vertexExpander_le_of_dist (G := polytopeSkeleton (hPoly X))
      hreach_uv rfl hε0 hε1 hc'_pos hc'_le1 hD_6 hexp'
    have hVpos : (0 : ℝ) < (Fintype.card (polytopeVertices (hPoly X)) : ℝ) :=
      lt_of_lt_of_le (by positivity) (hD_6.trans (hf_eq ▸ hdist_le_card))
    have hlogV : log (Fintype.card (polytopeVertices (hPoly X)) : ℝ) ≤
        (n : ℝ) * log (40 * L) := by
      have := log_le_log hVpos (hf_eq ▸ hcard_le)
      rwa [log_pow] at this
    have hle_rate : 8 * log (Fintype.card (polytopeVertices (hPoly X)) : ℝ) /
        (ε * (D : ℝ)) ≤ rate := by
      calc 8 * log (Fintype.card (polytopeVertices (hPoly X)) : ℝ) / (ε * (D : ℝ))
          ≤ (8 * ((n : ℝ) * log (40 * L))) /
              (ε * ((1 / 5 : ℝ) * (L / (n : ℝ)) ^ (1 / 4 : ℝ))) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity)
              (mul_le_mul_of_nonneg_left hD_low hε0.le)
        _ = rate := by
            simp only [rate]; rw [hLn14, hn54]
            have hn14 : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
            have hL14 : 0 < L ^ (1 / 4 : ℝ) := by positivity
            field_simp [hε0.ne', hn14.ne', hL14.ne']; ring
    linarith
  have hnot_o : ¬ IsPolytopeOpenNbhdExpander (hPoly X) ε (1 + c) := by
    rintro ⟨hf', h1, ho⟩
    exact hnot_v ⟨hf', h1, @isVertexExpander_of_isOpenNbhdExpander _ hf'.fintype _ _ _ ho⟩
  have hnot_e : ¬ IsPolytopeEdgeExpander (hPoly X) ε ((n : ℝ) * c) := by
    rintro ⟨hf', h1, he⟩
    have hreg' : @IsRegularGraph _ hf'.fintype (polytopeSkeleton (hPoly X)) n := by
      convert hreg
    have hv := @isVertexExpander_of_isEdgeExpander_regular _ hf'.fintype _ n (by omega) hreg' _ _ he
    rw [mul_div_cancel_left₀ c hnp.ne'] at hv; exact hnot_v ⟨hf', h1, hv⟩
  exact ⟨hnot_v, hnot_o, hnot_e⟩

end Helpers
/-- **Theorem 1a (Universal non-asymptotic spherical-shell obstruction)**:
For every `n >= 2` and `N : N` with `400 * n <= log N`, with probability at least
`1 - 3 / (log N)^{1/8}`, `P(X)` is compact with connected `n`-regular 1-skeleton, diameter at least
`(1 / 5) * (log N / n)^{1/4}`, vertex count at most `(40 * log N)^n`, and fails outer-vertex,
open-neighborhood, and edge expansion across all explicit sub-threshold rates. -/
theorem shell_nonexpander_prob_bound {n N : ℕ} (hn : 2 ≤ n)
    (hL : 400 * (n : ℝ) ≤ Real.log (N : ℝ)) :
    ENNReal.ofReal (1 - 3 / Real.log (N : ℝ) ^ (1 / 8 : ℝ)) ≤
      gaussianHalfspaceMeasure n N
        {X : Fin N → Fin n → ℝ |
          IsCompact (halfspacePolytope X) ∧
          (∃ hfin : (polytopeVertices (halfspacePolytope X)).Finite,
            (polytopeSkeleton (halfspacePolytope X)).Connected ∧
            @IsRegularGraph _ hfin.fintype (polytopeSkeleton (halfspacePolytope X)) n ∧
            (1 / 5 : ℝ) * (Real.log (N : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) ≤
              (@Fintype.card _ hfin.fintype : ℝ) ∧
            (@Fintype.card _ hfin.fintype : ℝ) ≤ (40 * Real.log (N : ℝ)) ^ n ∧
            ∃ u v : polytopeVertices (halfspacePolytope X),
              (1 / 5 : ℝ) * (Real.log (N : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) ≤
                ((polytopeSkeleton (halfspacePolytope X)).dist u v : ℝ)) ∧
          (∀ ε c : ℝ, 0 < ε → ε ≤ 1 / 2 →
            40 * (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * Real.log (N : ℝ)) ≤
              ε * Real.log (N : ℝ) ^ (1 / 4 : ℝ) →
            40 * (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * Real.log (N : ℝ)) /
              (ε * Real.log (N : ℝ) ^ (1 / 4 : ℝ)) ≤ c →
            ¬ IsPolytopeVertexExpander (halfspacePolytope X) ε c ∧
            ¬ IsPolytopeOpenNbhdExpander (halfspacePolytope X) ε (1 + c) ∧
            ¬ IsPolytopeEdgeExpander (halfspacePolytope X) ε ((n : ℝ) * c))} := by
  obtain ⟨E, _, hprob, hspec⟩ := shell_nonexpander_event hn hL
  exact hprob.trans (measure_mono hspec)

private lemma log_forty_div_rpow_quarter_le {x : ℝ} (hx : 800 ≤ x) :
    Real.log (40 * x) ≤ 14 * x ^ (1 / 8 : ℝ) := by
  have hxp : 0 < x := by linarith
  have h1 : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw [Real.log_rpow hxp] at h1
  have h40 : Real.log 40 ≤ 6 * x ^ (1 / 8 : ℝ) := by
    have hx1 : (1 : ℝ) ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have he6 : (40 : ℝ) ≤ Real.exp 6 := by
      have : (2 : ℝ) < Real.exp 1 := by linarith [exp_one_gt]
      have h6 : (2 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) this.le 6
      rw [← Real.exp_nat_mul] at h6; norm_num at h6; linarith
    have hl40 : Real.log 40 ≤ 6 :=
      (Real.log_le_log (by norm_num) he6).trans_eq (Real.log_exp 6)
    nlinarith
  rw [Real.log_mul (by norm_num) hxp.ne']; linarith

/-- **Theorem 1b (Fixed-dimension high-probability failure of all three expansion notions)**:
For every fixed dimension `n >= 2`, every `eps in (0, 1 / 2]`, and every `c > 0`, as `N -> infty`,
with probability tending to `1`, `P(X)` is a compact polytope with connected `n`-regular 1-skeleton
satisfying `eps * |V(P(X))| >= 1`, yet fails `(eps, c)`-vertex expansion, `(eps, 1 + c)`-open
neighborhood expansion, and `(eps, c)`-edge expansion simultaneously. -/
theorem fixed_dim_nonexpander_tendsto (n : ℕ) (hn : 2 ≤ n) {ε c : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hc : 0 < c) :
    Tendsto (fun N : ℕ => gaussianHalfspaceMeasure n N
      {X : Fin N → Fin n → ℝ |
        IsCompact (halfspacePolytope X) ∧
        (∃ hfin : (polytopeVertices (halfspacePolytope X)).Finite,
          (1 : ℝ) ≤ ε * (@Fintype.card _ hfin.fintype : ℝ) ∧
          (polytopeSkeleton (halfspacePolytope X)).Connected ∧
          @IsRegularGraph _ hfin.fintype (polytopeSkeleton (halfspacePolytope X)) n) ∧
        ¬ IsPolytopeVertexExpander (halfspacePolytope X) ε c ∧
        ¬ IsPolytopeOpenNbhdExpander (halfspacePolytope X) ε (1 + c) ∧
        ¬ IsPolytopeEdgeExpander (halfspacePolytope X) ε c})
      atTop (𝓝 1) := by
  have hnp : (0 : ℝ) < (n : ℝ) := by positivity
  set c₀ : ℝ := min (min c (c / (n : ℝ))) 1
  have hc₀_pos : 0 < c₀ := lt_min (lt_min hc (div_pos hc hnp)) zero_lt_one
  have hc₀_le1 : c₀ ≤ 1 := min_le_right _ _
  have hc₀_c : c₀ ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have hc₀_cn : (n : ℝ) * c₀ ≤ c := by
    have : c₀ ≤ c / (n : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
    rw [mul_comm]; exact (le_div_iff₀ hnp).mp this
  let Lmin : ℝ := max (400 * (n : ℝ))
    ((560 * (n : ℝ) ^ (5 / 4 : ℝ) / (ε * c₀)) ^ 8 + (5 / ε) ^ 4 * (n : ℝ))
  have hlog_ev : ∀ᶠ N : ℕ in atTop, Lmin ≤ Real.log (N : ℝ) := by
    have ht : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop Lmin
  have hlow_t : Tendsto (fun N : ℕ =>
      ENNReal.ofReal (1 - 3 / Real.log (N : ℝ) ^ (1 / 8 : ℝ))) atTop (𝓝 1) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (1 - 3 * 0) by simp]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub ?_)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
      (((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).inv_tendsto_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds
    (hlog_ev.mono fun N hNL => ?_)
    (Eventually.of_forall fun N => by
      let _ := isProb_gMeas n N; exact prob_le_one)
  set L : ℝ := Real.log (N : ℝ)
  have hL400 : 400 * (n : ℝ) ≤ L := (le_max_left _ _).trans hNL
  have hLbig : (560 * (n : ℝ) ^ (5 / 4 : ℝ) / (ε * c₀)) ^ 8 + (5 / ε) ^ 4 * (n : ℝ) ≤ L :=
    (le_max_right _ _).trans hNL
  have hLge : 800 ≤ L := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrate : 40 * (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * L) /
      (ε * L ^ (1 / 4 : ℝ)) ≤ c₀ := by
    have hlg := log_forty_div_rpow_quarter_le hLge
    have hL18 : 560 * (n : ℝ) ^ (5 / 4 : ℝ) / (ε * c₀) ≤ L ^ (1 / 8 : ℝ) := by
      have h1 : ((560 * (n : ℝ) ^ (5 / 4 : ℝ) / (ε * c₀)) ^ 8) ^ (1 / 8 : ℝ) ≤ L ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity)
          (by linarith [show 0 ≤ (5 / ε) ^ 4 * (n : ℝ) by positivity])
          (by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hq : L ^ (1 / 4 : ℝ) = L ^ (1 / 8 : ℝ) * L ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    rw [div_le_iff₀ (by positivity)]
    have h2 : 560 * (n : ℝ) ^ (5 / 4 : ℝ) ≤ c₀ * ε * L ^ (1 / 8 : ℝ) := by
      have := (div_le_iff₀ (by positivity)).mp hL18; linarith
    calc 40 * (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * L)
        ≤ 40 * (n : ℝ) ^ (5 / 4 : ℝ) * (14 * L ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlg (by positivity)
      _ = 560 * (n : ℝ) ^ (5 / 4 : ℝ) * L ^ (1 / 8 : ℝ) := by ring
      _ ≤ (c₀ * ε * L ^ (1 / 8 : ℝ)) * L ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = c₀ * (ε * L ^ (1 / 4 : ℝ)) := by rw [hq]; ring
  have hth : 40 * (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * L) ≤ ε * L ^ (1 / 4 : ℝ) :=
    (div_le_one (by positivity)).mp (hrate.trans hc₀_le1)
  refine (shell_nonexpander_prob_bound hn hL400).trans (measure_mono fun X hX => ?_)
  rcases hX with ⟨hcomp, ⟨hfin, hconn, hreg, hcard_low, _, _⟩, hno⟩
  rcases hno ε c₀ hε0 hε1 hth hrate with ⟨hnv, hno', hne⟩
  have hcard1 : (1 : ℝ) ≤ ε * (@Fintype.card _ hfin.fintype : ℝ) := by
    have h1 : 5 / ε ≤ (L / (n : ℝ)) ^ (1 / 4 : ℝ) := by
      have h2 : (5 / ε) ^ 4 ≤ L / (n : ℝ) := (le_div_iff₀ hnp).mpr
        (by linarith [show 0 ≤ (560 * (n : ℝ) ^ (5 / 4 : ℝ) / (ε * c₀)) ^ 8 by positivity])
      have h3 := Real.rpow_le_rpow (by positivity) h2 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h3
    have : 1 / ε ≤ (@Fintype.card _ hfin.fintype : ℝ) := by
      calc 1 / ε = (1 / 5) * (5 / ε) := by ring
        _ ≤ (1 / 5) * (L / (n : ℝ)) ^ (1 / 4 : ℝ) := by linarith
        _ ≤ (@Fintype.card _ hfin.fintype : ℝ) := hcard_low
    rwa [div_le_iff₀ hε0, mul_comm] at this
  refine ⟨hcomp, ⟨hfin, hcard1, hconn, hreg⟩,
    fun ⟨hf, h1, hv⟩ => hnv ⟨hf, h1, fun S hS hSc =>
      (mul_le_mul_of_nonneg_right hc₀_c (Nat.cast_nonneg _)).trans (hv S hS hSc)⟩,
    fun ⟨hf, h1, ho⟩ => hno' ⟨hf, h1, fun S hS hSc =>
      (mul_le_mul_of_nonneg_right (by linarith : 1 + c₀ ≤ 1 + c) (Nat.cast_nonneg _)).trans
        (ho S hS hSc)⟩,
    fun ⟨hf, h1, he⟩ => hne ⟨hf, h1, fun S hS hSc =>
      (mul_le_mul_of_nonneg_right hc₀_cn (Nat.cast_nonneg _)).trans (he S hS hSc)⟩⟩

/-- **Theorem 1c (Joint high-dimensional failure of vertex and open-neighborhood expansion)**:
Along any sequences `n_k >= 2` and `N_k` with `n_k -> infty` and
`(n_k : R)^5 * (log (40 * log N_k))^4 / log N_k -> 0` (with `400 * n_k <= log N_k` eventually),
for every `eps in (0, 1 / 2]` and `c > 0`, the probability that `P(X)` is compact with connected
`n_k`-regular 1-skeleton, `eps * |V(P(X))| >= 1`, and fails both `(eps, c)`-vertex and
`(eps, 1 + c)`-open-neighborhood expansion tends to `1`. -/
theorem joint_high_dim_nonexpander_tendsto (nSeq NSeq : ℕ → ℕ)
    (hn2 : ∀ k, 2 ≤ nSeq k) (hntop : Tendsto nSeq atTop atTop)
    (hL_ev : ∀ᶠ k in atTop, 400 * (nSeq k : ℝ) ≤ Real.log (NSeq k : ℝ))
    (hrate : Tendsto (fun k =>
      (nSeq k : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * Real.log (NSeq k : ℝ)) /
        Real.log (NSeq k : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0))
    {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hc : 0 < c) :
    Tendsto (fun k : ℕ => gaussianHalfspaceMeasure (nSeq k) (NSeq k)
      {X : Fin (NSeq k) → Fin (nSeq k) → ℝ |
        IsCompact (halfspacePolytope X) ∧
        (∃ hfin : (polytopeVertices (halfspacePolytope X)).Finite,
          (1 : ℝ) ≤ ε * (@Fintype.card _ hfin.fintype : ℝ) ∧
          (polytopeSkeleton (halfspacePolytope X)).Connected ∧
          @IsRegularGraph _ hfin.fintype (polytopeSkeleton (halfspacePolytope X)) (nSeq k)) ∧
        ¬ IsPolytopeVertexExpander (halfspacePolytope X) ε c ∧
        ¬ IsPolytopeOpenNbhdExpander (halfspacePolytope X) ε (1 + c)})
      atTop (𝓝 1) := by
  set c₀ : ℝ := min c 1
  have hc₀_pos : 0 < c₀ := lt_min hc zero_lt_one
  have hlog_top : Tendsto (fun k => Real.log (NSeq k : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hL_ev
      ((tendsto_natCast_atTop_atTop.comp hntop).const_mul_atTop (by norm_num))
  have hlow_t : Tendsto (fun k =>
      ENNReal.ofReal (1 - 3 / Real.log (NSeq k : ℝ) ^ (1 / 8 : ℝ))) atTop (𝓝 1) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (1 - 3 * 0) by simp]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub ?_)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
      (((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).comp hlog_top).inv_tendsto_atTop)
  have hsmall : ∀ᶠ k in atTop,
      (nSeq k : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * Real.log (NSeq k : ℝ)) /
        Real.log (NSeq k : ℝ) ^ (1 / 4 : ℝ) < ε * c₀ / 40 :=
    (tendsto_order.mp hrate).2 _ (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds
    ((hL_ev.and hsmall).mono fun k ⟨hLk, hsk⟩ => ?_)
    (Eventually.of_forall fun k => by
      let _ := isProb_gMeas (nSeq k) (NSeq k); exact prob_le_one)
  set n := nSeq k; set N := NSeq k; set L := Real.log (N : ℝ)
  have hnge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2 k
  have hLpos : 0 < L := by linarith
  have hrc : 40 * (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * L) / (ε * L ^ (1 / 4 : ℝ)) ≤ c₀ := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ (show 0 < L ^ (1 / 4 : ℝ) by positivity)).mp hsk
    nlinarith
  have hth : 40 * (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * L) ≤ ε * L ^ (1 / 4 : ℝ) :=
    (div_le_one (by positivity)).mp (hrc.trans (min_le_right c 1))
  refine (shell_nonexpander_prob_bound (hn2 k) hLk).trans (measure_mono fun X hX => ?_)
  rcases hX with ⟨hcomp, ⟨hfin, hconn, hreg, hclow, _, _⟩, hno⟩
  rcases hno ε c₀ hε0 hε1 hth hrc with ⟨hnv, hno', _⟩
  have hcard1 : (1 : ℝ) ≤ ε * (@Fintype.card _ hfin.fintype : ℝ) := by
    have hlog1 : 1 ≤ Real.log (40 * L) := (Real.log_exp 1).symm.le.trans
      (Real.log_le_log (Real.exp_pos 1) (by linarith [exp_one_lt]))
    have hnp : (0 : ℝ) < (n : ℝ) := by positivity
    have hn54 : (n : ℝ) ^ (5 / 4 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have : (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_add hnp]; norm_num
      rwa [Real.rpow_one, eq_comm] at this
    rw [hn54] at hth
    have h1 : 8 * (n : ℝ) * Real.log (40 * L) ≤
        ε * ((1 / 5) * (L / (n : ℝ)) ^ (1 / 4 : ℝ)) := by
      rw [Real.div_rpow hLpos.le hnp.le, ← mul_assoc, mul_div_assoc',
        le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ (1 / 4 : ℝ))]
      linarith
    have h16 : (1 : ℝ) ≤ 8 * (n : ℝ) * Real.log (40 * L) := by nlinarith
    exact h16.trans (h1.trans (mul_le_mul_of_nonneg_left hclow hε0.le))
  exact ⟨hcomp, ⟨hfin, hcard1, hconn, hreg⟩,
    fun ⟨hf, h1, hv⟩ => hnv ⟨hf, h1, fun S hS hSc =>
      (mul_le_mul_of_nonneg_right (min_le_left c 1) (Nat.cast_nonneg _)).trans (hv S hS hSc)⟩,
    fun ⟨hf, h1, ho⟩ => hno' ⟨hf, h1, fun S hS hSc =>
      (mul_le_mul_of_nonneg_right (by linarith [min_le_left c 1]) (Nat.cast_nonneg _)).trans
        (ho S hS hSc)⟩⟩

private lemma mo503252_rate_bound {m L : ℝ} (hm : 4 ≤ m) (hL1 : m ^ 6 ≤ L)
    (hL2 : L ≤ 2 * m ^ 6) :
    m ^ (5 / 4 : ℝ) * Real.log (40 * L) / L ^ (1 / 4 : ℝ) ≤ 80 * (m ^ (1 / 8 : ℝ))⁻¹ := by
  have hmp : 0 < m := by linarith
  have hLp : 0 < L := lt_of_lt_of_le (pow_pos hmp 6) hL1
  have hlg : Real.log (40 * L) ≤ 80 * m ^ (1 / 8 : ℝ) := by
    have h1 : Real.log (40 * L) ≤ Real.log 80 + 6 * Real.log m := by
      have h0 := Real.log_le_log (by positivity) (show 40 * L ≤ (80 : ℝ) * m ^ 6 by linarith)
      rw [Real.log_mul (by norm_num : (80 : ℝ) ≠ 0) (by positivity), Real.log_pow,
        Nat.cast_ofNat] at h0
      exact h0
    have hlm : Real.log m ≤ 8 * m ^ (1 / 8 : ℝ) := by
      have h0 : Real.log (m ^ (1 / 8 : ℝ)) ≤ m ^ (1 / 8 : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hmp _)).trans (by linarith)
      rw [Real.log_rpow hmp] at h0; linarith
    have hl80 : Real.log 80 ≤ 32 * m ^ (1 / 8 : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have he8 : (80 : ℝ) ≤ Real.exp 8 := by
        have h8 : (2 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt]) 8
        rw [← Real.exp_nat_mul] at h8; norm_num at h8; linarith
      have h80 : Real.log 80 ≤ 8 := (Real.log_le_log (by norm_num) he8).trans_eq (Real.log_exp 8)
      linarith [mul_le_mul_of_nonneg_left hm1 (show (0 : ℝ) ≤ 32 by norm_num)]
    linarith
  have hden : m ^ (3 / 2 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hL1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((6 : ℕ) : ℝ) * (1 / 4 : ℝ) = 3 / 2 by norm_num] at this
  calc m ^ (5 / 4 : ℝ) * Real.log (40 * L) / L ^ (1 / 4 : ℝ)
      ≤ (m ^ (5 / 4 : ℝ) * (80 * m ^ (1 / 8 : ℝ))) / m ^ (3 / 2 : ℝ) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlg (by positivity))
          (by positivity) hden
    _ = 80 * m ^ (-1 / 8 : ℝ) := by
        rw [mul_left_comm, mul_div_assoc, ← Real.rpow_add (by positivity),
          ← Real.rpow_sub (by positivity)]; norm_num
    _ = 80 * (m ^ (1 / 8 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg (by positivity), show -(1 / 8 : ℝ) = -1 / 8 by ring]

private lemma expander_prob_lt_half {n N : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (hc : 0 < c) (hLk : 400 * (n : ℝ) ≤ Real.log (N : ℝ))
    (hL6 : (6 : ℝ) ^ 8 < Real.log (N : ℝ))
    (hsk : (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * Real.log (N : ℝ)) /
      Real.log (N : ℝ) ^ (1 / 4 : ℝ) < ε * min c 1 / 40) :
    gaussianHalfspaceMeasure n N
      {X | IsPolytopeVertexExpander (halfspacePolytope X) ε c} < 1 / 2 := by
  set L := Real.log (N : ℝ)
  let _ := isProb_gMeas n N
  have hLpos : 0 < L := lt_trans (by positivity) hL6
  have hc0 : 0 < min c 1 := lt_min hc zero_lt_one
  have hrc : 40 * (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * L) /
      (ε * L ^ (1 / 4 : ℝ)) ≤ min c 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (show 0 < L ^ (1 / 4 : ℝ) by positivity)).mp hsk]
  have hth : 40 * (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * L) ≤ ε * L ^ (1 / 4 : ℝ) :=
    (div_le_one (by positivity)).mp (hrc.trans (min_le_right c 1))
  obtain ⟨E, hEm, hEp, hEspec⟩ := shell_nonexpander_event hn hLk
  have hsubA : {X : Fin N → Fin n → ℝ | IsPolytopeVertexExpander (halfspacePolytope X) ε c} ⊆
      Eᶜ := fun X hXA hXE =>
    ((hEspec X hXE).2.2 ε (min c 1) hε0 hε1 hth hrc).1
      (let ⟨hf, h1, hv⟩ := hXA; ⟨hf, h1, fun S hSn hSc =>
        (mul_le_mul_of_nonneg_right (min_le_left c 1) (Nat.cast_nonneg _)).trans (hv S hSn hSc)⟩)
  have hL18 : (6 : ℝ) < L ^ (1 / 8 : ℝ) := by
    have := Real.rpow_lt_rpow (by positivity) hL6 (show (0 : ℝ) < 1 / 8 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at this
  have h3lt : 3 / L ^ (1 / 8 : ℝ) < 1 / 2 :=
    (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hgt : (1 / 2 : ℝ≥0∞) < gaussianHalfspaceMeasure n N E :=
    lt_of_lt_of_le (by
      rw [hhalf]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hEp
  have hadd : (1 : ℝ≥0∞) < 1 / 2 + gaussianHalfspaceMeasure n N E := by
    conv_lhs => rw [← ENNReal.add_halves (1 : ℝ≥0∞)]
    simp only [one_div] at hgt ⊢
    exact (ENNReal.add_lt_add_iff_left (ENNReal.inv_ne_top.mpr two_ne_zero)).mpr hgt
  exact ((measure_mono hsubA).trans_eq (prob_compl_eq_one_sub₀ hEm)).trans_lt
    (ENNReal.sub_lt_of_lt_add prob_le_one hadd)

private noncomputable def mo503252NSeq (k : ℕ) : ℕ :=
  Nat.ceil (Real.exp (((k + 2 : ℕ) : ℝ) ^ 6))

private lemma mo503252_log_bds (k : ℕ) :
    ((k + 2 : ℕ) : ℝ) ^ 6 ≤ Real.log (mo503252NSeq k : ℝ) ∧
    Real.log (mo503252NSeq k : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) ^ 6 := by
  have hm : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
  have hpos : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 6 := pow_nonneg (by linarith) 6
  have hlow : Real.exp (((k + 2 : ℕ) : ℝ) ^ 6) ≤ (mo503252NSeq k : ℝ) := Nat.le_ceil _
  have hup : (mo503252NSeq k : ℝ) ≤ 2 * Real.exp (((k + 2 : ℕ) : ℝ) ^ 6) := by
    have h1 : (mo503252NSeq k : ℝ) ≤ Real.exp (((k + 2 : ℕ) : ℝ) ^ 6) + 1 :=
      (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
    linarith [Real.one_le_exp hpos]
  refine ⟨(Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _) hlow), ?_⟩
  have h1 := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlow) hup
  rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h1
  linarith [log_two_bounds_elem.2, (one_le_pow₀ (by linarith) : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 6)]

private lemma tendsto_add_two_real : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
  tendsto_atTop.mpr fun B => eventually_atTop.mpr
    ⟨Nat.ceil B, fun k hk =>
      (Nat.le_ceil B).trans (by exact_mod_cast (by omega : Nat.ceil B ≤ k + 2))⟩

private lemma mo503252_inv_rpow_tendsto :
    Tendsto (fun k : ℕ => (80 : ℝ) * (((k + 2 : ℕ) : ℝ) ^ (1 / 8 : ℝ))⁻¹) atTop (𝓝 0) := by
  have h2 : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_add_two_real
  simpa only [mul_zero, Function.comp_def] using
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h2)

private lemma mo503252_rate_tendsto :
    Tendsto (fun k : ℕ =>
      ((k + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * Real.log (mo503252NSeq k : ℝ)) /
        Real.log (mo503252NSeq k : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun k => ?_)
    ((eventually_ge_atTop 2).mono fun k hk => ?_) mo503252_inv_rpow_tendsto
  · have hm : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
    have h64 : (64 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 6 :=
      (by norm_num : (64 : ℝ) ≤ 2 ^ 6).trans (pow_le_pow_left₀ zero_le_two hm 6)
    have hLk : (64 : ℝ) ≤ Real.log (mo503252NSeq k : ℝ) := h64.trans (mo503252_log_bds k).1
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.log_nonneg (by linarith))) (Real.rpow_nonneg (by linarith) _)
  · have hm : (4 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ k + 2)
    exact mo503252_rate_bound hm (mo503252_log_bds k).1 (mo503252_log_bds k).2

private lemma mo503252_witness_seq :
    ∃ nSeq NSeq : ℕ → ℕ, (∀ k, 2 ≤ nSeq k) ∧ Tendsto nSeq atTop atTop ∧
      Tendsto (fun k => (NSeq k : ℝ) / (nSeq k : ℝ)) atTop atTop ∧
      (∀ᶠ k in atTop, 400 * (nSeq k : ℝ) ≤ Real.log (NSeq k : ℝ)) ∧
      (∀ᶠ k in atTop, (6 : ℝ) ^ 8 < Real.log (NSeq k : ℝ)) ∧
      Tendsto (fun k =>
        (nSeq k : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * Real.log (NSeq k : ℝ)) /
          Real.log (NSeq k : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  refine ⟨fun k => k + 2, mo503252NSeq, fun k => Nat.le_add_left 2 k,
    tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b, fun k hk => by omega⟩,
    ?_, ?_, ?_, mo503252_rate_tendsto⟩
  · refine tendsto_atTop_mono (fun k => ?_) tendsto_add_two_real
    have h1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
    rw [le_div_iff₀ (by linarith)]
    have hpow : ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 6 := by
      rw [← sq]; exact pow_le_pow_right₀ h1 (by omega)
    have hexp : ((k + 2 : ℕ) : ℝ) ^ 6 ≤ Real.exp (((k + 2 : ℕ) : ℝ) ^ 6) := by
      linarith [Real.add_one_le_exp (((k + 2 : ℕ) : ℝ) ^ 6)]
    exact (hpow.trans hexp).trans (Nat.le_ceil _)
  · refine (eventually_ge_atTop 2).mono fun k hk => ?_
    have hm : (4 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ k + 2)
    have h5 : (400 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 5 :=
      (by norm_num : (400 : ℝ) ≤ 4 ^ 5).trans (pow_le_pow_left₀ (by norm_num) hm 5)
    have h6 : 400 * ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 6 :=
      (mul_le_mul_of_nonneg_right h5 (by linarith)).trans_eq (by ring)
    exact h6.trans (mo503252_log_bds k).1
  · refine (eventually_ge_atTop 18).mono fun k hk => ?_
    have hm : (20 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 20 ≤ k + 2)
    have hlt : (6 : ℝ) ^ 8 < 20 ^ 6 := by norm_num
    exact (hlt.trans_le (pow_le_pow_left₀ (by norm_num) hm 6)).trans_le (mo503252_log_bds k).1

/-- **Theorem 1d (Canonical negative resolution of MathOverflow 503252)**:
There do NOT exist uniform constants `eps in (0, 1 / 2]` and `c > 0` such that along every jointly
growing superlinear regime `n_k >= 2`, `n_k -> infty`, `N_k / n_k -> infty`, the random Gaussian
halfspace polytope `P(X)` is an `(eps, c)`-vertex expander with probability at least `1 / 2`
frequently (in fact, along `n_k = k + 2`, `N_k = ceil(exp((k + 2)^6))`, the probability of
`(eps, c)`-vertex expansion tends to `0` for EVERY `eps in (0, 1 / 2]` and EVERY `c > 0`). -/
theorem mathoverflow_503252 :
    ¬ ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < c ∧
      ∀ nSeq NSeq : ℕ → ℕ,
        (∀ k, 2 ≤ nSeq k) →
        Tendsto nSeq atTop atTop →
        Tendsto (fun k => (NSeq k : ℝ) / (nSeq k : ℝ)) atTop atTop →
        ∃ᶠ k in atTop,
          (1 / 2 : ℝ≥0∞) ≤ gaussianHalfspaceMeasure (nSeq k) (NSeq k)
            {X | IsPolytopeVertexExpander (halfspacePolytope X) ε c} := by
  rintro ⟨ε, c, hε0, hε1, hc, hall⟩
  obtain ⟨nSeq, NSeq, hn2, hntop, hratio, hL_ev, hbigL, hrate⟩ := mo503252_witness_seq
  have hc0 : 0 < min c 1 := lt_min hc zero_lt_one
  have hev : ∀ᶠ k in atTop,
      gaussianHalfspaceMeasure (nSeq k) (NSeq k)
        {X | IsPolytopeVertexExpander (halfspacePolytope X) ε c} < 1 / 2 :=
    ((hL_ev.and ((tendsto_order.mp hrate).2 _ (by positivity))).and hbigL).mono
      fun k ⟨⟨hLk, hsk⟩, hL6⟩ => expander_prob_lt_half (hn2 k) hε0 hε1 hc hLk hL6 hsk
  obtain ⟨k, hgood, hbad⟩ := ((hall nSeq NSeq hn2 hntop hratio).and_eventually hev).exists
  exact not_lt_of_ge hgood hbad

/-- **Theorem 2 (Exact non-asymptotic expected vertex count)**:
For every dimension `n >= 1` and every `N >= n`,
`E[vertexCount X] = C(N, n) * sqrt(2 n / pi) * int_{Ioi 0} exp(-n h^2 / 2) * Phi(h)^{N - n} dh`. -/
theorem expected_vertex_count_eq (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    ∫ X, (vertexCount X : ℝ) ∂gaussianHalfspaceMeasure n N =
      (Nat.choose N n : ℝ) * Real.sqrt (2 * (n : ℝ) / Real.pi) *
        ∫ h in Set.Ioi (0 : ℝ),
          Real.exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (N - n) :=
  expected_vertexCount_eq_aux hn hN

/-- Exact equatorial half-vertex symmetry:
`E[equatorialNegCount X] = (1 / 2) * E[vertexCount X]`. -/
theorem equatorial_neg_count_eq (n N : ℕ) (hn : 0 < n) :
    ∫ X, (equatorialNegCount hn X : ℝ) ∂gaussianHalfspaceMeasure n N =
      (1 / 2 : ℝ) * ∫ X, (vertexCount X : ℝ) ∂gaussianHalfspaceMeasure n N :=
  expected_equatorialNegCount_eq hn

/-- **Theorem 3a (Exact integration-by-parts equatorial recurrence)**:
For every `n >= 2` and `N >= n`, expressing `E[vertexCount X]` in terms of the `(n - 1)`-dimensional
slice integral via integration by parts. -/
theorem equatorial_vertex_recurrence (n N : ℕ) (hn : 2 ≤ n) (hN : n ≤ N) :
    ∫ X, (vertexCount X : ℝ) ∂gaussianHalfspaceMeasure n N =
      (2 / Real.sqrt (n : ℝ)) * (Nat.choose N (n - 1) : ℝ) *
        (((n - 1 : ℕ) : ℝ) *
          (∫ h in Set.Ioi (0 : ℝ),
            h * Real.exp (-((n - 1 : ℕ) : ℝ) * h ^ 2 / 2) *
              stdNormalCDF h ^ (N - n + 1)) -
          (1 / 2 : ℝ) ^ (N - n + 1)) := by
  simpa [capMom] using expected_vertexCount_recurrence_aux hn hN

/-- **Theorem 3b (Sharp universal `1 / sqrt pi` equatorial cut limit across all `N / n -> infty`)**:
Uniformly across every fixed or growing dimension `n >= 2` (including polynomial superlinear regimes
such as `N = n^2` and `N = floor(n log n)`), as `N / n -> infty`,
`sqrt (((n - 1) / n) * log (N / n)) * (E[equatorialEdgeCutCount X] / E[equatorialNegCount X])`
converges to `1 / sqrt pi`. -/
theorem equatorial_cut_ratio_tendsto {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (n N : ℕ) (hn : 2 ≤ n), K * (n : ℝ) ≤ (N : ℝ) →
      let h0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn
      |Real.sqrt ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log ((N : ℝ) / (n : ℝ))) *
        ((∫ X, (equatorialEdgeCutCount h0 X : ℝ) ∂gaussianHalfspaceMeasure n N) /
          (∫ X, (equatorialNegCount h0 X : ℝ) ∂gaussianHalfspaceMeasure n N)) -
        1 / Real.sqrt Real.pi| < η := by
  obtain ⟨K, hK2, hK⟩ := equatorial_ratio_uniform hη
  refine ⟨K, hK2, fun n N hn hKN => ?_⟩
  have h0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn
  have h1 := (hK n N hn hKN).1
  have hneg := expected_equatorialNegCount_eq (n := n) (N := N) h0
  have hdiv : (∫ X, (equatorialEdgeCutCount h0 X : ℝ) ∂gaussianHalfspaceMeasure n N) /
      (∫ X, (equatorialNegCount h0 X : ℝ) ∂gaussianHalfspaceMeasure n N) =
      2 * (∫ X, (equatorialEdgeCutCount h0 X : ℝ) ∂gaussianHalfspaceMeasure n N) /
        (∫ X, (vertexCount X : ℝ) ∂gaussianHalfspaceMeasure n N) := by
    rw [hneg]; ring
  simpa [hdiv] using h1

/-- **Theorem 3c (Small-set `1 / m` angular-wedge expansion collapse as `N / n -> infty`)**:
For every integer `m >= 3`, there exists `K >= 2` such that for all `n >= 2` and `N >= K * n`,
`E[wedgeVertexCount X] = (1 / m) * E[vertexCount X] > 0` and both the outer-vertex boundary ratio
and the edge-cut ratio of the `2 pi / m` angular wedge are at most
`2 * m / sqrt (((n - 1) / n) * log (N / n))` (hence `-> 0` for every fixed `m >= 3` whenever
`N / n -> infty`, covering every small-set threshold `eps in (0, 1 / 2]`). -/
theorem wedge_cut_ratio_bound :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (n N m : ℕ) (hn : 2 ≤ n), 3 ≤ m → K * (n : ℝ) ≤ (N : ℝ) →
      ∫ X, (wedgeVertexCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N =
        (1 / (m : ℝ)) * ∫ X, (vertexCount X : ℝ) ∂gaussianHalfspaceMeasure n N ∧
      0 < ∫ X, (wedgeVertexCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N ∧
      (∫ X, (wedgeVertexBoundaryCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N) /
        (∫ X, (wedgeVertexCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N) ≤
      (∫ X, (wedgeEdgeCutCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N) /
        (∫ X, (wedgeVertexCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N) ∧
      (∫ X, (wedgeEdgeCutCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N) /
        (∫ X, (wedgeVertexCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N) ≤
        2 * (m : ℝ) /
          Real.sqrt ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log ((N : ℝ) / (n : ℝ))) := by
  obtain ⟨K, hK2, hK⟩ := equatorial_ratio_uniform (η := 1 / 4) (by norm_num)
  refine ⟨K, hK2, fun n N m hn hm hKN => ?_⟩
  rcases expected_wedge_eq_and_cut_le (n := n) (N := N) hn hm with ⟨hw1, hw2, hw3⟩
  have hnp : (0 : ℝ) < (n : ℝ) := by positivity
  have hmp : (0 : ℝ) < (m : ℝ) := by positivity
  have hN_ge_n : n ≤ N := by
    have : 2 * (n : ℝ) ≤ (N : ℝ) := (mul_le_mul_of_nonneg_right hK2 hnp.le).trans hKN
    exact_mod_cast (show (n : ℝ) ≤ (N : ℝ) by linarith)
  have hEV_pos : 0 < ∫ X, (vertexCount X : ℝ) ∂gaussianHalfspaceMeasure n N := by
    rw [expected_vertexCount_eq_aux (by omega) hN_ge_n]
    have hJ : 0 < ∫ h in Set.Ioi (0 : ℝ),
        Real.exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (N - n) := by
      simpa [capMom] using gaussCapMoment_pos 0 (by omega : 1 ≤ n) (N - n)
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hN_ge_n)) (by positivity)) hJ
  have hw_pos : 0 < ∫ X, (wedgeVertexCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N := by
    rw [hw1]; positivity
  set s := Real.sqrt ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log ((N : ℝ) / (n : ℝ)))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos (by
      have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
    (Real.log_pos (by
      have : (2 : ℝ) ≤ (N : ℝ) / (n : ℝ) := hK2.trans ((le_div_iff₀ hnp).mpr hKN); linarith)))
  have hslice := (abs_lt.mp (hK n N hn hKN).2).2
  have hsp1 : 1 / Real.sqrt Real.pi ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos) (by norm_num), one_mul]
    have : (4 / 3 : ℝ) ≤ Real.sqrt Real.pi :=
      Real.le_sqrt_of_sq_le (by linarith [pi_bounds_elem.1])
    linarith
  have hsr : s * (2 * (∫ Y, (vertexCount Y : ℝ) ∂gaussianHalfspaceMeasure (n - 1) N) /
      (∫ X, (vertexCount X : ℝ) ∂gaussianHalfspaceMeasure n N)) ≤ 2 := by linarith
  refine ⟨hw1, hw_pos, div_le_div_of_nonneg_right hw2 hw_pos.le, ?_⟩
  calc (∫ X, (wedgeEdgeCutCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N) /
        (∫ X, (wedgeVertexCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N)
      ≤ (2 * ∫ Y, (vertexCount Y : ℝ) ∂gaussianHalfspaceMeasure (n - 1) N) /
          ((1 / (m : ℝ)) * ∫ X, (vertexCount X : ℝ) ∂gaussianHalfspaceMeasure n N) := by
        rw [← hw1]; exact div_le_div_of_nonneg_right hw3 hw_pos.le
    _ = (m : ℝ) * (2 * (∫ Y, (vertexCount Y : ℝ) ∂gaussianHalfspaceMeasure (n - 1) N) /
          (∫ X, (vertexCount X : ℝ) ∂gaussianHalfspaceMeasure n N)) := by
        field_simp [hmp.ne', hEV_pos.ne']
    _ ≤ (m : ℝ) * (2 / s) := mul_le_mul_of_nonneg_left
        ((le_div_iff₀' hs_pos).mpr hsr) hmp.le
    _ = 2 * (m : ℝ) / s := by ring

/-- **Theorem 3d (Linear-regime `O(1 / n)` normalized equatorial conductance)**:
For every `n >= 2` and every `N >= 12 * n` (including every linear aspect ratio `N = alpha * n`
with `alpha >= 12`), the normalized equatorial conductance satisfies
`E[equatorialEdgeCutCount X] / (n * E[equatorialNegCount X]) <= 3 / n` (tending to `0` as
`n -> infty`). -/
theorem linear_regime_conductance_bound (n N : ℕ) (hn : 2 ≤ n) (hN : 12 * n ≤ N) :
    let h0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn
    0 < ∫ X, (equatorialNegCount h0 X : ℝ) ∂gaussianHalfspaceMeasure n N ∧
    (∫ X, (equatorialEdgeCutCount h0 X : ℝ) ∂gaussianHalfspaceMeasure n N) /
      ((n : ℝ) * ∫ X, (equatorialNegCount h0 X : ℝ) ∂gaussianHalfspaceMeasure n N) ≤
      3 / (n : ℝ) :=
  linear_regime_conductance_aux hn hN

/-- **Theorem 4a (Exact Wendel boundedness law)**:
For every `n >= 1` and `N >= 1`,
`P(IsBounded (halfspacePolytope X)) = 1 - (sum_{k < n} C(N - 1, k)) / 2 ^ (N - 1)`. -/
theorem prob_bounded_eq_wendel (n N : ℕ) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    (gaussianHalfspaceMeasure n N).real
      {X : Fin N → Fin n → ℝ | Bornology.IsBounded (halfspacePolytope X)} =
      1 - (∑ k ∈ Finset.range n, (Nat.choose (N - 1) k : ℝ)) / (2 : ℝ) ^ (N - 1) :=
  prob_bounded_eq_wendel_aux hn hN

/-- **Theorem 4b (Sharp minimal-facet `N = n + 1` simplex positive expansion)**:
At `N = n + 1` (`n >= 2`), `P(IsBounded (halfspacePolytope X)) = 1 / 2 ^ n`, and almost surely on
the bounded event, `P(X)` is an `n`-simplex with `|V(P(X))| = n + 1`, complete 1-skeleton
`G(P(X)) = top` (`K_{n+1}`), optimal `(eps, (1 - eps) / eps)`-vertex expansion (`>= 1` for all
`eps in (0, 1 / 2]`), and optimal `(eps, (1 - eps) * (n + 1))`-edge expansion (`>= (n + 1) / 2`). -/
theorem simplex_conditional_expander (n : ℕ) (hn : 2 ≤ n) :
    (gaussianHalfspaceMeasure n (n + 1)).real
      {X : Fin (n + 1) → Fin n → ℝ | Bornology.IsBounded (halfspacePolytope X)} =
      1 / (2 : ℝ) ^ n ∧
    ∀ᵐ X ∂gaussianHalfspaceMeasure n (n + 1),
      Bornology.IsBounded (halfspacePolytope X) →
        ∃ hfin : (polytopeVertices (halfspacePolytope X)).Finite,
          @Fintype.card _ hfin.fintype = n + 1 ∧
          polytopeSkeleton (halfspacePolytope X) = ⊤ ∧
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
            @IsVertexExpander _ hfin.fintype (polytopeSkeleton (halfspacePolytope X))
              ε ((1 - ε) / ε) ∧
            @IsEdgeExpander _ hfin.fintype (polytopeSkeleton (halfspacePolytope X))
              ε ((1 - ε) * ((n + 1 : ℕ) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [prob_bounded_eq_wendel_aux (by omega) (by omega), Nat.add_sub_cancel]
    have hsum : (∑ k ∈ Finset.range n, (Nat.choose n k : ℝ)) = (2 : ℝ) ^ n - 1 := by
      have h1 : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) = (2 : ℝ) ^ n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at h1; linarith
    rw [hsum]; have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    field_simp [hp.ne']; ring
  · filter_upwards [ae_polytopeGP n (n + 1)] with X hgp hbdd
    exact simplex_complete_skeleton (by omega) hgp hbdd

end Mathoverflow503252

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503252.main) :=
  Mathoverflow503252.mathoverflow_503252
