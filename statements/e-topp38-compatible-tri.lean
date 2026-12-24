import Mathlib

/-!
# Compatible triangulations conjecture

Source: O. Aichholzer, F. Aurenhammer, F. Hurtado and H. Krasser, Towards compatible
triangulations, Theoret. Comput. Sci. 296 (2003); The Open Problems Project, Problem 38
(https://topp.openproblem.net/p38); arXiv:2508.04602.
Problem: https://lefttosolve.com/cs/p/e-topp38-compatible-tri
Credit: @nlhoahiep

Do any two planar point sets in general position with the same number `n` of points and the same
number `h` of hull points admit compatible triangulations (isomorphic triangulations with hull
mapped to hull, no Steiner points)?

Conventions:
* A point set is an injective `P : Fin n → ℝ × ℝ`; general position means no three of its points
  are collinear. A point is a hull point when it is an extreme point of the convex hull.
* A triangulation of `P` (no Steiner points) is a maximal set of edges between the points whose
  straight segments are pairwise non-crossing: a graph `G` drawn straight-line by `P` without
  crossings (distinct edges meet only in common end points, no point on an edge it is not an end
  of), to which no further edge can be added. For points in general position these are exactly
  the triangulations of the convex hull with vertex set `P`.
* The (bounded) faces of a triangulation are the triangles `abc` whose three sides are edges and
  that contain no other point of `P`.
* Triangulations `G` of `P` and `H` of `Q` are compatible when a bijection `φ` of the indices maps
  the faces of `G` exactly onto the faces of `H` and hull points exactly onto hull points.
* `main` states that compatible triangulations always exist. Its negation answers the question
  too.
-/

namespace OMA.S_e_topp38_compatible_tri

/-- A straight-line drawing of `G` by the points `p` without crossings. -/
def IsPlaneDrawing {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → ℝ × ℝ) : Prop :=
  Function.Injective p ∧
    (∀ u v w, G.Adj u v → w ≠ u → w ≠ v → p w ∉ segment ℝ (p u) (p v)) ∧
    (∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
      segment ℝ (p u) (p v) ∩ segment ℝ (p x) (p y) ⊆ ({p u, p v} : Set (ℝ × ℝ)) ∩ {p x, p y})

/-- No three of the points are collinear (and the points are distinct). -/
def GeneralPosition {n : ℕ} (p : Fin n → ℝ × ℝ) : Prop :=
  Function.Injective p ∧
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ ({p i, p j, p k} : Set (ℝ × ℝ))

/-- `p i` is a hull point: an extreme point of the convex hull. -/
def OnHull {n : ℕ} (p : Fin n → ℝ × ℝ) (i : Fin n) : Prop :=
  p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ

/-- `G` is a triangulation of `p`: a maximal non-crossing straight-line graph on the points. -/
def IsTriangulation {n : ℕ} (p : Fin n → ℝ × ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  IsPlaneDrawing G p ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → ¬ IsPlaneDrawing (G ⊔ SimpleGraph.edge u v) p

/-- `abc` is a face of the triangulation: its sides are edges and it contains no other point. -/
def Face {n : ℕ} (p : Fin n → ℝ × ℝ) (G : SimpleGraph (Fin n)) (a b c : Fin n) : Prop :=
  G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧
    ∀ i, i ≠ a → i ≠ b → i ≠ c → p i ∉ convexHull ℝ ({p a, p b, p c} : Set (ℝ × ℝ))

/-- Any two point sets in general position with the same numbers of points and of hull points
have compatible triangulations. (A proof of the negation answers the question too.) -/
theorem main : ∀ (n : ℕ) (P Q : Fin n → ℝ × ℝ), GeneralPosition P → GeneralPosition Q →
    {i | OnHull P i}.ncard = {i | OnHull Q i}.ncard →
    ∃ (G H : SimpleGraph (Fin n)) (φ : Equiv.Perm (Fin n)), IsTriangulation P G ∧
      IsTriangulation Q H ∧ (∀ a b c, Face P G a b c ↔ Face Q H (φ a) (φ b) (φ c)) ∧
      ∀ i, OnHull P i ↔ OnHull Q (φ i) := by
  sorry

end OMA.S_e_topp38_compatible_tri
