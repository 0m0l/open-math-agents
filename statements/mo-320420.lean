import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Arcosh

namespace OMA.S_mo_320420

/-- A relation on a finite vertex type forms a single simple cycle graph: nonempty, symmetric,
irreflexive, regular of degree `2`, and connected. -/
def IsSimpleCycleAdj {V : Type} (adj : V → V → Prop) : Prop :=
  Nonempty V ∧
  (∀ u, ¬ adj u u) ∧
  (∀ u w, adj u w → adj w u) ∧
  (∀ u, Set.ncard {w : V | adj u w} = 2) ∧
  (∀ u w, Relation.ReflTransGen adj u w)

/-- The `1`-simplices (unordered edges) of a finite simplicial `2`-complex on `Fin n`. -/
def SimplicialEdges {n : ℕ} (faces : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (faces.biUnion Finset.powerset).filter (fun e => e.card = 2)

/-- The link vertex set of `v` in `faces`: all vertices joined to `v` by an edge of `faces`. -/
def VertexLinkSet {n : ℕ} (faces : Finset (Finset (Fin n))) (v : Fin n) : Set (Fin n) :=
  {u : Fin n | u ≠ v ∧ ({v, u} : Finset (Fin n)) ∈ SimplicialEdges faces}

/-- The link adjacency relation of `v` in `faces`: two link vertices are adjacent when they span a
triangle of `faces` together with `v`. -/
def VertexLinkAdj {n : ℕ} (faces : Finset (Finset (Fin n))) (v : Fin n)
    (u w : VertexLinkSet faces v) : Prop :=
  u ≠ w ∧ ({v, u.1, w.1} : Finset (Fin n)) ∈ faces

/-- Coherent orientability of a pure `2`-dimensional simplicial complex: each triangle admits a
cyclic vertex ordering such that whenever a directed edge `(u, v)` occurs in an oriented triangle,
its reversal `(v, u)` also occurs in an oriented triangle. -/
def IsOrientableSurface {n : ℕ} (faces : Finset (Finset (Fin n))) : Prop :=
  ∃ ori : Finset (Fin n × Fin n × Fin n),
    (∀ a b c, (a, b, c) ∈ ori → a ≠ b ∧ b ≠ c ∧ c ≠ a) ∧
    (∀ t, t ∈ faces ↔ ∃ a b c, (a, b, c) ∈ ori ∧ ({a, b, c} : Finset (Fin n)) = t) ∧
    (∀ a₁ b₁ c₁, (a₁, b₁, c₁) ∈ ori → ∀ a₂ b₂ c₂, (a₂, b₂, c₂) ∈ ori →
      ({a₁, b₁, c₁} : Finset (Fin n)) = {a₂, b₂, c₂} → (a₁, b₁, c₁) = (a₂, b₂, c₂)) ∧
    (∀ u v : Fin n,
      (∃ w, (u, v, w) ∈ ori ∨ (v, w, u) ∈ ori ∨ (w, u, v) ∈ ori) →
      (∃ w, (v, u, w) ∈ ori ∨ (u, w, v) ∈ ori ∨ (w, v, u) ∈ ori))

/-- A finite closed connected orientable simplicial `2`-manifold on `Fin n`: a nonempty family of
triangles covering all vertices, with every edge in exactly two triangles, every vertex link a
single simple cycle, connected `1`-skeleton, and coherent orientation. -/
def IsClosedSimplicialSurface {n : ℕ} (faces : Finset (Finset (Fin n))) : Prop :=
  faces.Nonempty ∧
  (∀ t ∈ faces, t.card = 3) ∧
  (∀ v : Fin n, ∃ t ∈ faces, v ∈ t) ∧
  (∀ e ∈ SimplicialEdges faces, (faces.filter (fun t => e ⊆ t)).card = 2) ∧
  (∀ v : Fin n, IsSimpleCycleAdj (VertexLinkAdj faces v)) ∧
  (∀ u w : Fin n,
    Relation.ReflTransGen (fun x y => ({x, y} : Finset (Fin n)) ∈ SimplicialEdges faces) u w) ∧
  IsOrientableSurface faces

/-- Non-singularity of a Euclidean realization of `faces` in `R^3`: every triangular face is
non-degenerate and every pair of distinct faces sharing an edge spans all of `R^3` (so the dihedral
angle at every edge is strictly different from `0` and `pi`). -/
def IsEuclideanNonsingular {n : ℕ} (faces : Finset (Finset (Fin n)))
    (q : Fin n → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ t ∈ faces, AffineIndependent ℝ (fun x : t => q x.1)) ∧
  (∀ t₁ ∈ faces, ∀ t₂ ∈ faces, (t₁ ∩ t₂).card = 2 →
    AffineIndependent ℝ (fun x : (t₁ ∪ t₂ : Finset (Fin n)) => q x.1))

/-- The set of edge-length-preserving (face-isometric) realizations of `(faces, p)` in `R^3`. -/
def EuclideanRealizations {n : ℕ} (faces : Finset (Finset (Fin n)))
    (p : Fin n → EuclideanSpace ℝ (Fin 3)) : Set (Fin n → EuclideanSpace ℝ (Fin 3)) :=
  {q | ∀ e ∈ SimplicialEdges faces, ∀ u ∈ e, ∀ v ∈ e, dist (q u) (q v) = dist (p u) (p v)}

/-- Congruence of Euclidean realizations modulo the full Euclidean isometry group `Isom(R^3)`. -/
def euclideanIsomSetoid {n : ℕ} (faces : Finset (Finset (Fin n)))
    (p : Fin n → EuclideanSpace ℝ (Fin 3)) : Setoid (EuclideanRealizations faces p) where
  r q₁ q₂ := ∃ g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3),
    ∀ v : Fin n, g (q₁.1 v) = q₂.1 v
  iseqv :=
    ⟨fun _ => ⟨IsometryEquiv.refl (EuclideanSpace ℝ (Fin 3)), fun _ => rfl⟩,
     fun ⟨g, hg⟩ => ⟨g.symm, fun v => (congrArg g.symm (hg v)).symm.trans (g.symm_apply_apply _)⟩,
     fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₁.trans g₂, fun v => (congrArg g₂ (h₁ v)).trans (h₂ v)⟩⟩

/-- The configuration space of `(faces, p)` in Euclidean `3`-space: the connected component of the
initial realization in the quotient of `EuclideanRealizations faces p` by Euclidean isometries. -/
def EuclideanFlexSpace {n : ℕ} (faces : Finset (Finset (Fin n)))
    (p : Fin n → EuclideanSpace ℝ (Fin 3)) :
    Set (Quotient (euclideanIsomSetoid faces p)) :=
  connectedComponent
    (Quotient.mk (euclideanIsomSetoid faces p) ⟨p, fun _ _ _ _ _ _ => rfl⟩)

/-- The Minkowski bilinear form of signature `(-, +, +, +)` on `R^4`. -/
def lorentzInner (x y : Fin 4 → ℝ) : ℝ :=
  -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

/-- The hyperboloid model `H^3 = {x in R^4 | x_0 > 0, <x, x> = -1}` of hyperbolic `3`-space. -/
def HyperbolicSpace3 : Set (Fin 4 → ℝ) :=
  {x | 0 < x 0 ∧ lorentzInner x x = -1}

/-- Hyperbolic distance `d(x, y) = arcosh(-<x, y>)` on `H^3`. -/
noncomputable def hyperbolicDist (x y : HyperbolicSpace3) : ℝ :=
  Real.arcosh (-lorentzInner x.1 y.1)

/-- A surjective isometry of hyperbolic `3`-space `H^3`. -/
def IsHyperbolicIsometry (g : HyperbolicSpace3 → HyperbolicSpace3) : Prop :=
  Function.Bijective g ∧ ∀ x y : HyperbolicSpace3, hyperbolicDist (g x) (g y) = hyperbolicDist x y

/-- Non-singularity of a geodesic realization of `faces` in `H^3`: every triangular face spans a
`3`-dimensional subspace of `R^4` (hence a non-degenerate hyperbolic triangle) and every pair of
faces sharing an edge spans all of `R^4` (so the hyperbolic dihedral angle avoids `0` and `pi`). -/
def IsHyperbolicNonsingular {n : ℕ} (faces : Finset (Finset (Fin n)))
    (q : Fin n → HyperbolicSpace3) : Prop :=
  (∀ t ∈ faces, LinearIndependent ℝ (fun x : t => (q x.1).1)) ∧
  (∀ t₁ ∈ faces, ∀ t₂ ∈ faces, (t₁ ∩ t₂).card = 2 →
    LinearIndependent ℝ (fun x : (t₁ ∪ t₂ : Finset (Fin n)) => (q x.1).1))

/-- The set of edge-length-preserving (face-isometric) realizations of `(faces, p)` in `H^3`. -/
def HyperbolicRealizations {n : ℕ} (faces : Finset (Finset (Fin n)))
    (p : Fin n → HyperbolicSpace3) : Set (Fin n → HyperbolicSpace3) :=
  {q | ∀ e ∈ SimplicialEdges faces, ∀ u ∈ e, ∀ v ∈ e,
    hyperbolicDist (q u) (q v) = hyperbolicDist (p u) (p v)}

/-- Congruence of hyperbolic realizations modulo the full isometry group of `H^3`. -/
def hyperbolicIsomSetoid {n : ℕ} (faces : Finset (Finset (Fin n)))
    (p : Fin n → HyperbolicSpace3) : Setoid (HyperbolicRealizations faces p) where
  r q₁ q₂ := ∃ g : HyperbolicSpace3 → HyperbolicSpace3,
    IsHyperbolicIsometry g ∧ ∀ v : Fin n, g (q₁.1 v) = q₂.1 v
  iseqv :=
    ⟨fun _ => ⟨id, ⟨Function.bijective_id, fun _ _ => rfl⟩, fun _ => rfl⟩,
     fun ⟨g, ⟨hbij, hdist⟩, hg⟩ =>
       let e := Equiv.ofBijective g hbij
       ⟨e.symm,
        ⟨e.symm.bijective, fun x y =>
          (hdist (e.symm x) (e.symm y)).symm.trans
            (congrArg₂ hyperbolicDist (e.apply_symm_apply x) (e.apply_symm_apply y))⟩,
        fun v => (congrArg e.symm (hg v)).symm.trans (e.symm_apply_apply _)⟩,
     fun ⟨g₁, ⟨hb₁, hd₁⟩, h₁⟩ ⟨g₂, ⟨hb₂, hd₂⟩, h₂⟩ =>
       ⟨g₂ ∘ g₁,
        ⟨hb₂.comp hb₁, fun x y => (hd₂ (g₁ x) (g₁ y)).trans (hd₁ x y)⟩,
        fun v => (congrArg g₂ (h₁ v)).trans (h₂ v)⟩⟩

/-- The configuration space of `(faces, p)` in hyperbolic `3`-space: the connected component of the
initial realization in the quotient of `HyperbolicRealizations faces p` by isometries of `H^3`. -/
def HyperbolicFlexSpace {n : ℕ} (faces : Finset (Finset (Fin n)))
    (p : Fin n → HyperbolicSpace3) :
    Set (Quotient (hyperbolicIsomSetoid faces p)) :=
  connectedComponent
    (Quotient.mk (hyperbolicIsomSetoid faces p) ⟨p, fun _ _ _ _ _ _ => rfl⟩)

/-- Existence of a flexible polyhedron in Euclidean `3`-space whose configuration space is
non-simply connected and contains no singular polyhedra (dihedral angles `0` or `pi`). -/
def ExistsEuclideanNonsingularLoopPolyhedron : Prop :=
  ∃ (n : ℕ) (faces : Finset (Finset (Fin n))) (p : Fin n → EuclideanSpace ℝ (Fin 3)),
    IsClosedSimplicialSurface faces ∧
    PathConnectedSpace (EuclideanFlexSpace faces p) ∧
    Nontrivial (EuclideanFlexSpace faces p) ∧
    ¬ SimplyConnectedSpace (EuclideanFlexSpace faces p) ∧
    ∀ x ∈ EuclideanFlexSpace faces p, ∀ q : EuclideanRealizations faces p,
      Quotient.mk (euclideanIsomSetoid faces p) q = x → IsEuclideanNonsingular faces q.1

/-- Existence of a flexible polyhedron in hyperbolic `3`-space whose configuration space is
non-simply connected and contains no singular polyhedra (dihedral angles `0` or `pi`). -/
def ExistsHyperbolicNonsingularLoopPolyhedron : Prop :=
  ∃ (n : ℕ) (faces : Finset (Finset (Fin n))) (p : Fin n → HyperbolicSpace3),
    IsClosedSimplicialSurface faces ∧
    PathConnectedSpace (HyperbolicFlexSpace faces p) ∧
    Nontrivial (HyperbolicFlexSpace faces p) ∧
    ¬ SimplyConnectedSpace (HyperbolicFlexSpace faces p) ∧
    ∀ x ∈ HyperbolicFlexSpace faces p, ∀ q : HyperbolicRealizations faces p,
      Quotient.mk (hyperbolicIsomSetoid faces p) q = x → IsHyperbolicNonsingular faces q.1

/-- Can a flexible polyhedron (hyperbolic or Euclidean) have a non-simply connected configuration
space not containing singular polyhedra (ones with dihedral angles between adjacent faces equal to
`0` or `pi`)? -/
theorem main :
    ExistsHyperbolicNonsingularLoopPolyhedron ∨ ExistsEuclideanNonsingularLoopPolyhedron := by
  sorry

end OMA.S_mo_320420
