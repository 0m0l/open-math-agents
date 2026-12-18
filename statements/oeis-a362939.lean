import Mathlib

/-!
# Minimum number of pieces in a regular polygon to rectangle dissection

OEIS A362939 gives conjectured minima for three through sixteen sides.
N. J. A. Sloane and Gavin Theobald allow simple curved cuts and allow each piece to be
turned over. Their Section 13 includes a closed cut and pieces with holes.

Source: https://oeis.org/A362939
Formalization: @caochengQwQ
https://arxiv.org/abs/2309.14866
-/

namespace OMA.S_oeis_a362939

/-- The filled regular polygon, normalized to have circumradius one. -/
def regularPolygon (n : ℕ) : Set ℂ :=
  convexHull ℝ (Set.range fun i : Fin n =>
    Complex.exp ((2 * Real.pi * (i.val : ℝ) / n : ℝ) * Complex.I))

/-- Pieces cover the whole figure and can meet along their boundaries. -/
def tiles {m : ℕ} (pieces : Fin m → Set ℂ) (figure : Set ℂ) : Prop :=
  (⋃ i, pieces i) = figure ∧
    Pairwise fun i j => Disjoint (interior (pieces i)) (interior (pieces j))

/-- Cut along finitely many simple arcs. Each piece is the closure of one
connected component of the remaining interior. A closed cut can be made
with two arcs, and a piece can have several boundary components. -/
def cutAlongArcs {m : ℕ} (figure : Set ℂ) (pieces : Fin m → Set ℂ) : Prop :=
  ∃ (k : ℕ) (arcs : Fin k → C(unitInterval, ℂ)),
    (∀ i, Function.Injective (arcs i) ∧ Set.range (arcs i) ⊆ figure) ∧
    let remaining := interior figure \ ⋃ i, Set.range (arcs i)
    ∀ j, ∃ x ∈ remaining, pieces j = closure (connectedComponentIn remaining x)

/-- The target rectangle may have any positive dimensions. Each piece moves
by its own Euclidean isometry, including orientation-reversing isometries. -/
def attainable (n m : ℕ) : Prop :=
  ∃ (pieces : Fin m → Set ℂ) (move : Fin m → ℂ ≃ᵢ ℂ) (w h : ℝ),
    let rect : Set ℂ := {z | z.re ∈ Set.Icc 0 w ∧ z.im ∈ Set.Icc 0 h}
    0 < w ∧ 0 < h ∧ MeasureTheory.volume rect = MeasureTheory.volume (regularPolygon n) ∧
    cutAlongArcs (regularPolygon n) pieces ∧ tiles pieces (regularPolygon n) ∧
    tiles (fun i => (move i) '' (pieces i)) rect

theorem main :
    ∀ j : Fin 14, IsLeast {m : ℕ | attainable (j.val + 3) m}
      (![2, 1, 4, 3, 5, 4, 7, 4, 9, 5, 10, 7, 10, 9] j) := by
  sorry

end OMA.S_oeis_a362939
