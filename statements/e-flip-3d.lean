import Mathlib

/-!
# Connectivity of the three-dimensional flip graph

Source: https://doi.org/10.1007/s00454-022-00436-2
Problem: https://topp.openproblem.net/p28
Specification: TCS500, TCS-0381, https://vaclavrozhon.github.io/TCS500/catalog.csv
Credit: @TheBeems
-/

namespace OMA.S_e_flip_3d

open Classical

abbrev Point := Fin 3 → ℝ
abbrev Vertices := Finset Point
abbrev Mesh := Finset Vertices

def generalPosition (P : Vertices) : Prop :=
  ∀ S : Vertices, S ⊆ P → S.card = 4 →
    AffineIndependent ℝ (fun p : ↥S => (p : Point))

noncomputable def hull (S : Vertices) : Set Point :=
  convexHull ℝ (S : Set Point)

def fills (S : Vertices) (T : Mesh) : Prop :=
  ∀ p : Point, p ∈ hull S ↔ ∃ A ∈ T, p ∈ hull A

/-- Maximal cells determine the triangulation. All input points must occur,
including interior points, and intersections must be common faces. -/
def triangulates (P : Vertices) (T : Mesh) : Prop :=
  (∀ A ∈ T, A ⊆ P ∧ A.card = 4) ∧
  (∀ p ∈ P, ∃ A ∈ T, p ∈ A) ∧
  fills P T ∧
  ∀ A ∈ T, ∀ B ∈ T, hull A ∩ hull B = hull (A ∩ B)

/-- The two cells sharing the triangle abc are exchanged for the three
cells around the edge de. Both local meshes fill the same convex hull. -/
def forwardFlip (P : Vertices) (T U : Mesh) : Prop :=
  ∃ a b c d e : Point,
    let V : Vertices := {a, b, c, d, e}
    let oldCells : Mesh := {{a, b, c, d}, {a, b, c, e}}
    let newCells : Mesh := {{a, b, d, e}, {b, c, d, e}, {c, a, d, e}}
    V.card = 5 ∧ V ⊆ P ∧
    (∀ p ∈ V, p ∉ hull (V.erase p)) ∧
    fills V oldCells ∧ fills V newCells ∧
    T \ U = oldCells ∧ U \ T = newCells

def adjacent (P : Vertices) (T U : Mesh) : Prop :=
  triangulates P T ∧ triangulates P U ∧
    (forwardFlip P T U ∨ forwardFlip P U T)

theorem main :
    ∀ P : Vertices, 4 ≤ P.card → generalPosition P →
      ∀ T U : Mesh, triangulates P T → triangulates P U →
        Relation.ReflTransGen (adjacent P) T U := by
  sorry

end OMA.S_e_flip_3d
