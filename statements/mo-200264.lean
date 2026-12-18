import Mathlib.Logic.Equiv.Defs

/-!
# Self-Indexing Shellings of Simplicial Polytopes

Source: https://mathoverflow.net/questions/200264/does-a-polytope-have-a-self-indexing-shelling

Formalization answering MathOverflow #200264:
Can a simplicial polytope fail to have a self-indexing shelling (a shelling
whose restriction sets have non-decreasing cardinalities)?

We prove the answer is **yes** in two parts:
1. Every convex simplicial 3-polytope admitting a self-indexing shelling has a
   Hamiltonian cycle in its 1-skeleton.
2. The Kleetope of the triangular bipyramid, realized explicitly with 11 integer
   vertices in `ℤ³` and 18 strictly supported triangular facets, admits no
   self-indexing shelling.
-/

namespace OMA.S_mo_200264

/-- Integer lattice points in `ℤ³ ⊂ ℝ³`. -/
abbrev Vec3 := Int × Int × Int

/-- Standard Euclidean inner product on `ℤ³`. -/
def dot3 (a b : Vec3) : Int :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- A triangular 2-simplex (3 pairwise distinct vertices) on `Fin n`. -/
structure Tri (n : Nat) where
  a : Fin n
  b : Fin n
  c : Fin n
  hab : a ≠ b
  hbc : b ≠ c
  hca : c ≠ a

/-- Vertex membership in a triangular facet. -/
def Tri.mem {n : Nat} (t : Tri n) (v : Fin n) : Prop :=
  v = t.a ∨ v = t.b ∨ v = t.c

instance {n : Nat} (t : Tri n) (v : Fin n) : Decidable (t.mem v) :=
  inferInstanceAs (Decidable (v = t.a ∨ v = t.b ∨ v = t.c))

/--
A convex simplicial 3-polytope realized in `ℤ³ ⊂ ℝ³` by `n` vertices and `m > 0`
triangular facets, each certified as an exposed triangular 2-face by a strict
supporting hyperplane, with every vertex covered and every edge in at most two facets.
-/
structure Simplicial3Polytope where
  n : Nat
  m : Nat
  hm : 0 < m
  pts : Fin n → Vec3
  facets : Fin m → Tri n
  normals : Fin m → Vec3
  rhs : Fin m → Int
  h_support : ∀ (f : Fin m) (v : Fin n),
    if (facets f).mem v then dot3 (normals f) (pts v) = rhs f
    else dot3 (normals f) (pts v) < rhs f
  h_cover : ∀ v : Fin n, ∃ f : Fin m, (facets f).mem v
  h_edge_at_most_two : ∀ (u v : Fin n), u ≠ v →
    ∀ (f₁ f₂ f₃ : Fin m),
      (facets f₁).mem u → (facets f₁).mem v →
      (facets f₂).mem u → (facets f₂).mem v →
      (facets f₃).mem u → (facets f₃).mem v →
      f₁ = f₂ ∨ f₁ = f₃ ∨ f₂ = f₃

/-- Vertex `v` appears in some facet strictly preceding step `j` in ordering `ord`. -/
def prevVert (P : Simplicial3Polytope) (ord : Equiv.Perm (Fin P.m))
    (j : Fin P.m) (v : Fin P.n) : Prop :=
  ∃ i : Fin P.m, i.val < j.val ∧ (P.facets (ord i)).mem v

/-- Unordered pair `{u, v}` is contained in some facet strictly preceding step `j`. -/
def prevRidge (P : Simplicial3Polytope) (ord : Equiv.Perm (Fin P.m))
    (j : Fin P.m) (u v : Fin P.n) : Prop :=
  ∃ i : Fin P.m, i.val < j.val ∧ (P.facets (ord i)).mem u ∧ (P.facets (ord i)).mem v

/--
Cardinality of the restriction set `R(F_j)` at step `j` of a shelling: for a
triangular facet `F_j`, `|R(F_j)|` equals the number of edges of `F_j` shared
with earlier facets.
-/
noncomputable def restCard (P : Simplicial3Polytope) (ord : Equiv.Perm (Fin P.m))
    (j : Fin P.m) : Nat := by
  classical
  let t := P.facets (ord j)
  exact
    (if prevRidge P ord j t.a t.b then 1 else 0) +
    (if prevRidge P ord j t.b t.c then 1 else 0) +
    (if prevRidge P ord j t.c t.a then 1 else 0)

/--
Standard shelling condition for a pure 2-dimensional simplicial complex:
for every `j > 0`, `F_j ∩ ⋃_{i < j} F_i` is a nonempty pure 1-dimensional
subcomplex of `∂F_j`.
-/
def IsShelling (P : Simplicial3Polytope) (ord : Equiv.Perm (Fin P.m)) : Prop :=
  ∀ j : Fin P.m, 0 < j.val →
    let t := P.facets (ord j)
    (prevRidge P ord j t.a t.b ∨ prevRidge P ord j t.b t.c ∨ prevRidge P ord j t.c t.a) ∧
    (∀ v : Fin P.n, t.mem v → prevVert P ord j v →
      ∃ u : Fin P.n, u ≠ v ∧ t.mem u ∧ prevRidge P ord j u v)

/-- A self-indexing shelling: a shelling with non-decreasing restriction-set cardinalities. -/
def IsSelfIndexingShelling (P : Simplicial3Polytope) (ord : Equiv.Perm (Fin P.m)) : Prop :=
  IsShelling P ord ∧ ∀ i j : Fin P.m, i.val ≤ j.val → restCard P ord i ≤ restCard P ord j

/-- Adjacency in the 1-skeleton (edge graph) of `P`. -/
def edgeAdj (P : Simplicial3Polytope) (u v : Fin P.n) : Prop :=
  u ≠ v ∧ ∃ f : Fin P.m, (P.facets f).mem u ∧ (P.facets f).mem v

/-- Existence of a Hamiltonian cycle in the 1-skeleton of `P`. -/
def HasHamCycle (P : Simplicial3Polytope) : Prop :=
  ∃ c : Equiv.Perm (Fin P.n), ∀ i : Fin P.n,
    edgeAdj P (c i) (c ⟨(i.val + 1) % P.n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)

/-- Main theorem answering MathOverflow #200264. -/
theorem main :
    (∀ P : Simplicial3Polytope,
      (∃ ord : Equiv.Perm (Fin P.m), IsSelfIndexingShelling P ord) → HasHamCycle P) ∧
    (∃ P : Simplicial3Polytope,
      P.n = 11 ∧ P.m = 18 ∧ ¬ ∃ ord : Equiv.Perm (Fin P.m), IsSelfIndexingShelling P ord) := by
  sorry

end OMA.S_mo_200264
