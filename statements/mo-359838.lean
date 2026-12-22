import Mathlib

/-!
# Polytopes with large dihedral angles

Source: https://mathoverflow.net/questions/359838 (M. Winter, May 2020)

A convex `d`-polytope in `ℝ^d` is represented by an irredundant finite family of
closed half-spaces `{x | ⟪u i, x⟫ ≤ b i}` with unit outward normals `u i`,
bounded carrier, and nonempty strict interior. Two distinct facets are adjacent
if they share a `(d - 2)`-dimensional ridge (a point active on exactly those two
facets), and their interior dihedral angle is `Real.arccos (-⟪u i, u j⟫)`.

Combinatorially, a `d`-polytope is a simplex iff it has `d + 1` facets, and a
prism iff its facet-intersection lattice is isomorphic to that of `Q × [0, 1]`
for some `(d - 1)`-polytope `Q` (which includes every `d`-cube as a prism over
the `(d - 1)`-cube).

The question asks for which `d ≥ 2` there exists a `d`-polytope (not a simplex,
cube, or prism) whose dihedral angles are all strictly smaller than
`arccos (-1 / d)`, or even strictly smaller than `(π + arccos (-1 / d)) / 3`.
The first bound holds for every `d ≥ 2`, while the stronger second bound holds
if and only if `d ≥ 3`.
-/

namespace OMA.S_mo_359838

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A full-dimensional convex `d`-polytope in `ℝ^d` given by a minimal
(irredundant) finite half-space representation with unit outward normals. -/
structure Polytope (d : ℕ) where
  m : ℕ
  normal : Fin m → Space d
  offset : Fin m → ℝ
  unit_normal : ∀ i, ‖normal i‖ = 1
  bounded : Bornology.IsBounded {x : Space d | ∀ i, inner ℝ (normal i) x ≤ offset i}
  has_interior : ∃ x : Space d, ∀ i, inner ℝ (normal i) x < offset i
  irredundant : ∀ i, ∃ x : Space d,
    inner ℝ (normal i) x = offset i ∧ ∀ j, j ≠ i → inner ℝ (normal j) x < offset j

/-- The underlying compact convex subset of `ℝ^d`. -/
def Polytope.carrier {d : ℕ} (P : Polytope d) : Set (Space d) :=
  {x | ∀ i, inner ℝ (P.normal i) x ≤ P.offset i}

/-- The `i`-th facet of `P`. -/
def Polytope.facet {d : ℕ} (P : Polytope d) (i : Fin P.m) : Set (Space d) :=
  {x ∈ P.carrier | inner ℝ (P.normal i) x = P.offset i}

/-- Two distinct facets are adjacent if they share a relative interior point of
their `(d - 2)`-dimensional intersection (a ridge). -/
def Polytope.Adjacent {d : ℕ} (P : Polytope d) (i j : Fin P.m) : Prop :=
  i ≠ j ∧ ∃ x : Space d,
    inner ℝ (P.normal i) x = P.offset i ∧
    inner ℝ (P.normal j) x = P.offset j ∧
    ∀ k, k ≠ i → k ≠ j → inner ℝ (P.normal k) x < P.offset k

/-- The interior dihedral angle between facets `i` and `j`, computed from their
outward unit normals. -/
noncomputable def Polytope.dihedralAngle {d : ℕ} (P : Polytope d) (i j : Fin P.m) : ℝ :=
  Real.arccos (-(inner ℝ (P.normal i) (P.normal j)))

/-- A `d`-polytope is a simplex iff it has `d + 1` facets. -/
def Polytope.IsSimplex {d : ℕ} (P : Polytope d) : Prop :=
  P.m = d + 1

/-- A `d`-polytope is combinatorially a prism if its nonempty facet-intersection
pattern matches that of `Q × [0, 1]` for some `(d - 1)`-polytope `Q`. Every
`d`-cube is in particular a prism over the `(d - 1)`-cube. -/
def Polytope.IsPrism {d : ℕ} (P : Polytope d) : Prop :=
  ∃ (Q : Polytope (d - 1)) (e : Fin P.m ≃ Fin Q.m ⊕ Bool),
    ∀ S : Finset (Fin P.m),
      (∃ x ∈ P.carrier, ∀ i ∈ S, x ∈ P.facet i) ↔
        (¬ (e.symm (Sum.inr false) ∈ S ∧ e.symm (Sum.inr true) ∈ S)) ∧
        (∃ y ∈ Q.carrier, ∀ j : Fin Q.m, e.symm (Sum.inl j) ∈ S → y ∈ Q.facet j)

/-- Complete characterization for both dihedral angle bounds in MathOverflow 359838:
for `arccos (-1 / d)` a non-simplex, non-prism `d`-polytope exists for all `d ≥ 2`;
for `(π + arccos (-1 / d)) / 3` one exists iff `d ≥ 3`. -/
theorem main :
    (∀ d : ℕ, 2 ≤ d →
      ∃ P : Polytope d, ¬ P.IsSimplex ∧ ¬ P.IsPrism ∧
        ∀ i j, P.Adjacent i j → P.dihedralAngle i j < Real.arccos (-(1 / (d : ℝ)))) ∧
    (∀ d : ℕ, 2 ≤ d →
      ((∃ P : Polytope d, ¬ P.IsSimplex ∧ ¬ P.IsPrism ∧
        ∀ i j, P.Adjacent i j →
          P.dihedralAngle i j < (Real.pi + Real.arccos (-(1 / (d : ℝ)))) / 3) ↔ 3 ≤ d)) := by
  sorry

end OMA.S_mo_359838
