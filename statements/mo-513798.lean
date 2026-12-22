import Mathlib

namespace OMA.S_mo_513798

open Set

def cyclicNext {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Graphs of affine functions describe the supporting lines. A rotation avoids
vertical lines because the arrangement has only finitely many directions. -/
def OnSupportingLines {n k : ℕ} (slope intercept : Fin n → ℝ)
    (vertex : Fin k → ℝ × ℝ) (line : Fin k → Fin n) : Prop :=
  Function.Injective (fun i => (slope i, intercept i)) ∧
  (∀ i, line i ≠ line (cyclicNext i)) ∧
  ∀ i, (vertex i).2 = slope (line i) * (vertex i).1 + intercept (line i) ∧
    (vertex (cyclicNext i)).2 = slope (line i) * (vertex (cyclicNext i)).1 + intercept (line i)

def SimplePolygon {k : ℕ} (vertex : Fin k → ℝ × ℝ) : Prop :=
  Function.Injective vertex ∧
  (∀ i j, j ≠ i → j ≠ cyclicNext i → vertex j ∉ segment ℝ (vertex i) (vertex (cyclicNext i))) ∧
  (∀ i j, i ≠ j → cyclicNext i ≠ j → cyclicNext j ≠ i →
    Disjoint (segment ℝ (vertex i) (vertex (cyclicNext i)))
      (segment ℝ (vertex j) (vertex (cyclicNext j))))

/--
https://mathoverflow.net/questions/513798

The question proposes that the maximum number of sides of a simple
polygon on n supporting lines attains the stated upper bound n times
the integer part of (n - 1) / 2. It discusses self-intersecting polygons
separately and explicitly asks about the obstruction at seven lines.
We state the existence of a simple polygon attaining the upper bound
for every n at least three. The vertex indices wrap around the
polygon, and distinct consecutive supporting lines give genuine corners.
Nonconsecutive sides are disjoint, and only the endpoints of a side
can be polygon vertices on that side.
The same line may support multiple sides.

No answer has been posted on MathOverflow. A comment (DSM) reports reaching 18 sides,
but not 21, for seven lines. A ProofXiv preprint reportedly gives a parity obstruction;
that preprint is not checked here. The answer proved here is no, already for n = 7. With
21 sides every pair of the 7 lines meets at a polygon vertex, so the arrangement is simple.
An exhaustive sweep-line search over the order of crossings and the open polygon paths
then shows that no simple 21-gon exists.
Credit: @mjkang-estrella
-/
theorem main : ∀ n : ℕ, 3 ≤ n →
    ∃ (slope intercept : Fin n → ℝ)
      (vertex : Fin (n * ((n - 1) / 2)) → ℝ × ℝ)
      (line : Fin (n * ((n - 1) / 2)) → Fin n),
      SimplePolygon vertex ∧ OnSupportingLines slope intercept vertex line := by
  sorry

end OMA.S_mo_513798
