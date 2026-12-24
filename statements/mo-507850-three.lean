import Mathlib

/-!
# Equal-diameter dissections of a triangle into convex quadrilaterals

Source: https://mathoverflow.net/questions/507850/cutting-triangles-into-convex-quadrilaterals-with-equal-diameter (the question; precise yes/no form as posed at https://lefttosolve.com/p/mo-507850-three)

The question (Nandakumar R, a variant of the earlier MathOverflow question on cutting triangles
into convex quadrilaterals with equal perimeter): given any positive integer `n > 2`, how does
one decide if a given triangular region `T` can be cut into `n` convex quadrilaterals all of the
same diameter? Areas, perimeters, … of the pieces could be different. Allowing triangular pieces
as degenerate quadrilaterals is mentioned only as a variant.

Precise form on Left to Solve: let `n ≥ 3` be an integer. Can every nondegenerate plane triangle
be partitioned into exactly `n` strictly convex quadrilaterals with pairwise disjoint interiors
and the same diameter? The question asks whether this holds for every `n ≥ 3`; the case `n = 3`
is already open. (No triangle can be cut into two convex quadrilaterals, so `n = 3` is the first
admissible number of pieces.)

Conventions:
- The plane is `EuclideanSpace ℝ (Fin 2)`, so distances and `Metric.diam` are Euclidean
  (not the sup metric of `ℝ × ℝ`).
- `n : ℕ` with `3 ≤ n` (the source's positive integer `n > 2`); the pieces are indexed by
  `Fin n`. Each piece has nonempty interior and the interiors are pairwise disjoint, so distinct
  indices give distinct pieces: exactly `n` pieces.
- A nondegenerate triangle is the closed region `convexHull ℝ (Set.range a)` of a family
  `a : Fin 3 → plane` with `AffineIndependent ℝ a`.
- A strictly convex quadrilateral is the closed region `convexHull ℝ (Set.range p)` of a family
  `p : Fin 4 → plane` with `ConvexIndependent ℝ p` (no vertex lies in the convex hull of the
  others): four distinct vertices in convex position, no three collinear, every interior angle
  below `π`. A triangle counted as a degenerate quadrilateral is excluded, as in the source's
  main question.
- Partitioned (cut) into the pieces: their union is the triangle and their interiors are
  pairwise disjoint; pieces need not meet edge to edge, and areas and perimeters may differ.
- The same diameter: one real `d` with `Metric.diam (Q i) = d` for every `i`.
- Polarity: the yes/no question is stated as its affirmative proposition (every `n ≥ 3`, every
  nondegenerate triangle); neither the source nor the site conjectures an answer, and a
  disproof of `main` answers the question negatively.

Not stated here: the source's request for a method deciding, for a given triangle and `n`,
whether such a cut exists (`main` asks whether it always exists); the variant allowing
triangular pieces as degenerate quadrilaterals; the further question with least width in place
of diameter, with its remark on `n - 1` equally spaced lines parallel to the longest side.

Credit: @cenyejinxi
-/

namespace OMA.S_mo_507850_three

/-- `T` is a nondegenerate closed triangle in the Euclidean plane: the convex hull of three
affinely independent points. -/
def IsNondegenerateTriangle (T : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ a : Fin 3 → EuclideanSpace ℝ (Fin 2), AffineIndependent ℝ a ∧ T = convexHull ℝ (Set.range a)

/-- `Q` is a strictly convex closed quadrilateral in the Euclidean plane: the convex hull of four
points in strictly convex position (none lies in the convex hull of the others), so that every
interior angle is less than `π`. -/
def IsStrictlyConvexQuadrilateral (Q : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 2), ConvexIndependent ℝ p ∧ Q = convexHull ℝ (Set.range p)

theorem main : ∀ n : ℕ, 3 ≤ n → ∀ T : Set (EuclideanSpace ℝ (Fin 2)), IsNondegenerateTriangle T →
    ∃ Q : Fin n → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsStrictlyConvexQuadrilateral (Q i)) ∧
      (⋃ i, Q i) = T ∧
      Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))) ∧
      ∃ d : ℝ, ∀ i, Metric.diam (Q i) = d := by
  sorry

end OMA.S_mo_507850_three
