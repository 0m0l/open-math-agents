/-
Source: https://mathoverflow.net/questions/454430
Credit: @Andyi955

Consider O(n) acting on R^n. Let Gamma <= O(n) be a finite subgroup with no proper
nontrivial invariant subspace, and let x in R^n \ {0} have maximal stabilizer size
among all nonzero points of R^n.
1. For n = 3, is CH(Gamma . x) always a Platonic solid? Can we recover every
   Platonic solid up to duality?
2. For higher dimensions n >= 3, does this construction recover every regular
   convex n-polytope up to duality?
-/
import Mathlib

namespace OMA.S_mo_454430

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev O (n : ℕ) := E n ≃ₗᵢ[ℝ] E n

/-- A subgroup of O(n) acts irreducibly on R^n when it has no proper nontrivial
invariant linear subspace. -/
def IsIrreducible {n : ℕ} (Γ : Subgroup (O n)) : Prop :=
  ∀ W : Submodule ℝ (E n), (∀ g ∈ Γ, ∀ v ∈ W, g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- The stabilizer of a point x under the action of Γ. -/
def pointStab {n : ℕ} (Γ : Subgroup (O n)) (x : E n) : Set (O n) :=
  {g : O n | g ∈ Γ ∧ g x = x}

/-- A nonzero point x maximizes the stabilizer size in Γ among all nonzero points. -/
def HasMaxStab {n : ℕ} (Γ : Subgroup (O n)) (x : E n) : Prop :=
  x ≠ 0 ∧ ∀ y : E n, y ≠ 0 → (pointStab Γ y).ncard ≤ (pointStab Γ x).ncard

/-- The convex hull of the Γ-orbit of x. -/
def orbitHull {n : ℕ} (Γ : Subgroup (O n)) (x : E n) : Set (E n) :=
  convexHull ℝ {y : E n | ∃ g ∈ Γ, g x = y}

/-- Euclidean similarity between subsets of R^n (positive scaling, orthogonal map,
and translation). -/
def IsSimilar {n : ℕ} (P Q : Set (E n)) : Prop :=
  ∃ (c : ℝ), 0 < c ∧ ∃ (U : O n) (t : E n), Q = (fun x => c • U x + t) '' P

/-- The polar dual of a subset of R^n. -/
def polarDual {n : ℕ} (P : Set (E n)) : Set (E n) :=
  {y : E n | ∀ x ∈ P, inner ℝ x y ≤ 1}

/-- The golden ratio (1 + sqrt 5) / 2. -/
noncomputable def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

/-- Standard basis vector e_i in R^n. -/
noncomputable def stdBasis {n : ℕ} (i : Fin n) : E n := EuclideanSpace.single i 1

/-- Helper to form a vector in R^3. -/
noncomputable def vec3 (a b c : ℝ) : E 3 := WithLp.toLp 2 ![a, b, c]

/-- Vertices of a canonical regular n-simplex in R^n (all pairwise distances sqrt 2). -/
noncomputable def simplexVertices (n : ℕ) : Set (E n) :=
  Set.range (stdBasis (n := n)) ∪
    {WithLp.toLp 2 (fun _ : Fin n => (1 - Real.sqrt ((n : ℝ) + 1)) / (n : ℝ))}

/-- Canonical regular n-simplex in R^n. -/
noncomputable def regularSimplex (n : ℕ) : Set (E n) :=
  convexHull ℝ (simplexVertices n)

/-- Vertices of the canonical regular n-cross-polytope (orthoplex) in R^n. -/
noncomputable def crossPolytopeVertices (n : ℕ) : Set (E n) :=
  {v : E n | ∃ i : Fin n, v = stdBasis i ∨ v = -stdBasis i}

/-- Canonical regular n-cross-polytope in R^n (octahedron for n = 3, 16-cell for n = 4). -/
noncomputable def crossPolytope (n : ℕ) : Set (E n) :=
  convexHull ℝ (crossPolytopeVertices n)

/-- Canonical regular n-cube [-1, 1]^n in R^n (cube for n = 3, 8-cell for n = 4). -/
def hypercube (n : ℕ) : Set (E n) :=
  {v : E n | ∀ i : Fin n, |v i| ≤ 1}

/-- Vertices of the canonical regular icosahedron in R^3. -/
noncomputable def icosahedronVertices : Set (E 3) :=
  {v : E 3 | ∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
    (v = vec3 (s₁ * goldenRatio) s₂ 0 ∨
     v = vec3 0 (s₁ * goldenRatio) s₂ ∨
     v = vec3 s₂ 0 (s₁ * goldenRatio))}

/-- Canonical regular icosahedron in R^3. -/
noncomputable def icosahedron : Set (E 3) :=
  convexHull ℝ icosahedronVertices

/-- Canonical regular dodecahedron in R^3 (polar dual of the icosahedron). -/
noncomputable def dodecahedron : Set (E 3) :=
  polarDual icosahedron

/-- Vertices of the canonical regular 24-cell in R^4 (the 24 Hurwitz units). -/
noncomputable def cell24Vertices : Set (E 4) :=
  {v : E 4 | (∃ i : Fin 4, v = stdBasis i ∨ v = -stdBasis i) ∨
    (∀ i : Fin 4, v i = 1 / 2 ∨ v i = -(1 / 2))}

/-- Canonical regular 24-cell in R^4. -/
noncomputable def cell24 : Set (E 4) :=
  convexHull ℝ cell24Vertices

/-- Vertices of the canonical regular 600-cell in R^4 (the 120 icosians). -/
noncomputable def cell600Vertices : Set (E 4) :=
  cell24Vertices ∪
  {v : E 4 | ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ),
    Equiv.Perm.sign σ = 1 ∧ (∀ i, s i = 1 ∨ s i = -1) ∧
    ∀ i : Fin 4, v i = s i * ![0, 1 / 2, goldenRatio / 2, (goldenRatio - 1) / 2] (σ i)}

/-- Canonical regular 600-cell in R^4. -/
noncomputable def cell600 : Set (E 4) :=
  convexHull ℝ cell600Vertices

/-- Canonical regular 120-cell in R^4 (polar dual of the 600-cell). -/
noncomputable def cell120 : Set (E 4) :=
  polarDual cell600

/-- A subset of R^3 is a Platonic solid if it is similar to one of the five
regular convex polyhedra. -/
def IsPlatonicSolid (P : Set (E 3)) : Prop :=
  IsSimilar P (regularSimplex 3) ∨
  IsSimilar P (crossPolytope 3) ∨
  IsSimilar P (hypercube 3) ∨
  IsSimilar P icosahedron ∨
  IsSimilar P dodecahedron

/-- A subset of R^n (for n >= 3) is a regular convex n-polytope if it is similar
to one of the Schlafli-Coxeter regular convex n-polytopes. -/
def IsRegularPolytope : ∀ {n : ℕ}, 3 ≤ n → Set (E n) → Prop
  | 3, _, P => IsPlatonicSolid P
  | 4, _, P =>
      IsSimilar P (regularSimplex 4) ∨
      IsSimilar P (crossPolytope 4) ∨
      IsSimilar P (hypercube 4) ∨
      IsSimilar P cell24 ∨
      IsSimilar P cell600 ∨
      IsSimilar P cell120
  | n, _, P =>
      IsSimilar P (regularSimplex n) ∨
      IsSimilar P (crossPolytope n) ∨
      IsSimilar P (hypercube n)

/-- Both questions of MathOverflow 454430 have positive answers:
1. For every finite irreducible subgroup Γ <= O(3) and every x != 0 with maximal
   stabilizer size, CH(Γ . x) is a Platonic solid.
2. For every dimension n >= 3 and every regular convex n-polytope P, there exist
   a finite irreducible subgroup Γ <= O(n) and a max-stabilizer point x != 0
   such that CH(Γ . x) recovers P up to similarity and polar duality. -/
theorem main :
    (∀ (Γ : Subgroup (O 3)), (Γ : Set (O 3)).Finite → IsIrreducible Γ →
      ∀ x : E 3, HasMaxStab Γ x → IsPlatonicSolid (orbitHull Γ x)) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n) (P : Set (E n)), IsRegularPolytope hn P →
      ∃ (Γ : Subgroup (O n)) (x : E n),
        (Γ : Set (O n)).Finite ∧ IsIrreducible Γ ∧ HasMaxStab Γ x ∧
        (IsSimilar (orbitHull Γ x) P ∨ IsSimilar (polarDual (orbitHull Γ x)) P)) := by
  sorry

end OMA.S_mo_454430
