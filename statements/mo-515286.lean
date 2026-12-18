import Mathlib

/-!
# Deciding whether a convex polygon can be cut into two congruent pieces

Source: https://mathoverflow.net/questions/515286 (Nandakumar R).
Credit: @deepqntm

The input is a finite list of rational planar vertices. Each coordinate is encoded by an
integer numerator and a positive denominator, stored as its predecessor. This gives a
finite Turing input and permits exact rational coordinates. The polygon is the convex hull
of the listed vertices, independent of their order. A hull with empty interior is rejected.

The pieces are connected closed regions, each the closure of its nonempty interior. They
cover the polygon and have disjoint interiors, so their boundaries can meet along the cut.
The model allows nonconvex pieces and general cuts. Congruence is an isometry of the ambient
Euclidean plane, permitting reflections as well as rotations and translations. Computability
is ordinary Turing computability with unrestricted running time.
-/

namespace OMA.S_mo_515286

abbrev Plane := EuclideanSpace ℝ (Fin 2)

abbrev VertexCode := (ℤ × ℕ) × (ℤ × ℕ)

noncomputable def vertex (c : VertexCode) : Plane :=
  WithLp.toLp 2 ![(c.1.1 : ℝ) / ((c.1.2 : ℝ) + 1), (c.2.1 : ℝ) / ((c.2.2 : ℝ) + 1)]

def IsPiece (A : Set Plane) : Prop :=
  IsConnected A ∧ (interior A).Nonempty ∧ closure (interior A) = A

theorem main :
    ComputablePred (fun vertices : List VertexCode =>
      let P := convexHull ℝ (vertex '' {c | c ∈ vertices})
      (interior P).Nonempty ∧
        ∃ (A B : Set Plane) (e : Plane ≃ᵢ Plane),
          IsPiece A ∧ IsPiece B ∧ A ∪ B = P ∧
            Disjoint (interior A) (interior B) ∧ e '' A = B) := by
  sorry

end OMA.S_mo_515286
