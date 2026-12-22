import Mathlib

/-!
# Minimal covers instead of tilings in Maxwell Allman's problem

Source: https://mathoverflow.net/questions/248225
Credit: @bufoproover

Replace a tiling of the square by a finite minimal cover by closed convex
polygons. Normalize the square to the closed unit square in the real
Euclidean plane, with coordinates indexed by `Fin 2`. A polygon is the
convex hull of a finite set of points and has nonempty planar interior.
The polygons may overlap, and covering means that their union contains
the square. The cover is minimal if each polygon contains a point of the
square that belongs to no other polygon in the family.

A line is a one-dimensional affine subspace of the plane. It meets a
polygon if their intersection is nonempty, even if they meet only at the
boundary. Each polygon is counted once.

For every natural number `k`, if no line meets more than `k` polygons,
is there a finite upper bound, depending only on `k`, on the number of
polygons in such a cover? The statement asserts that such a bound exists.
It need not be sharp, and no higher-dimensional extension is required.
-/

namespace OMA.S_mo_248225

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def unitSquare : Set Plane :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1}

def IsClosedConvexPolygon (P : Set Plane) : Prop :=
  (interior P).Nonempty ∧ ∃ V : Finset Plane, P = convexHull ℝ (V : Set Plane)

noncomputable def lineCount (C : Finset (Set Plane)) (L : AffineSubspace ℝ Plane) : ℕ := by
  classical
  exact (C.filter (fun P => (P ∩ (L : Set Plane)).Nonempty)).card

theorem main :
    ∀ k : ℕ, ∃ N : ℕ, ∀ C : Finset (Set Plane),
      (∀ P ∈ C, IsClosedConvexPolygon P) →
      (∀ x ∈ unitSquare, ∃ P ∈ C, x ∈ P) →
      (∀ P ∈ C, ∃ x ∈ unitSquare, x ∈ P ∧ ∀ Q ∈ C, Q ≠ P → x ∉ Q) →
      (∀ L : AffineSubspace ℝ Plane, Module.finrank ℝ L.direction = 1 →
        lineCount C L ≤ k) →
      C.card ≤ N := by
  sorry

end OMA.S_mo_248225
