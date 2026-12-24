import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic

/-!
# Isomap and self intersections

Source: https://mathoverflow.net/questions/73432
Credit: @samuelkahessay

Does increasing the target dimension guarantee that SMACOF avoids crossings?
Sample the corners of a flat rectangle in the coordinate plane in ℝ³. Its
intrinsic geodesic distances are the Euclidean distances by convexity. Keep
the boundary edges and interpolate linearly on a triangulation. A crossing
of opposite open boundary edges suffices for failure of injectivity.

Use the complete graph, all stress weights one, and the usual centered
SMACOF update. Distinct samples have positive target distances. We ask for
actual iteration from a different initialization, arbitrarily small relative
error, and a crossing at the fixed point, in every dimension from two up.
This concerns the iterative method, without assuming global optimality.
-/

namespace OMA.S_mo_73432
noncomputable section

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin (m + 2))
abbrev Cloud (m : ℕ) := Fin 4 → E m

def pt (m : ℕ) (x y : ℝ) : E m :=
  (WithLp.toLp 2 fun i : Fin (m + 2) => if i.val = 0 then x else if i.val = 1 then y else 0)

def rectangle (h : ℝ) : Cloud 1 := ![pt 1 1 h, pt 1 (-1) h, pt 1 (-1) (-h), pt 1 1 (-h)]

def update {m : ℕ} (X : Cloud 1) (Y : Cloud m) : Cloud m := fun i =>
  (1 / 4 : ℝ) • ∑ j : Fin 4, (dist (X i) (X j) / dist (Y i) (Y j)) • (Y i - Y j)

def crosses {m : ℕ} (Y : Cloud m) : Prop :=
  ∃ p, p ∈ openSegment ℝ (Y 0) (Y 1) ∧ p ∈ openSegment ℝ (Y 2) (Y 3)

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧
      ¬ crosses (rectangle h) ∧
      ∀ m : ℕ, ∃ Z Y : Cloud m, Function.Injective Z ∧ Function.Injective Y ∧
        Z ≠ Y ∧ update (rectangle h) Z = Y ∧ update (rectangle h) Y = Y ∧ crosses Y ∧
        ∀ i j, |dist (Y i) (Y j) - dist (rectangle h i) (rectangle h j)| ≤
          ε * dist (rectangle h i) (rectangle h j) := by
  sorry

end
end OMA.S_mo_73432
