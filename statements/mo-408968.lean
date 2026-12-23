import Mathlib

/-!
# Cutting convex regions: a quantity whose average-minimizing partitions equalize it
Source: https://mathoverflow.net/questions/408968
Question 2 of the post asks for a coordinate independent quantity Q'' of a convex piece such that,
whenever a convex planar region C is divided into n convex pieces so that the average of Q'' over
the pieces is minimal, the values of Q'' are automatically equal on all pieces.
Answer: Q'' = (area)^2.  For every compact convex planar region C of positive area and every n >= 1,
the minimum of the average of squared areas over partitions into n convex pieces (pieces cover C and
overlap in null sets) exists, and every minimizing partition has pieces of equal area.
-/

namespace OMA.S_mo_408968

open MeasureTheory

/-- `P` is a division of the planar set `C` into `n` convex pieces with null mutual overlaps. -/
def IsDivision (C : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ)
    (P : Fin n → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ i, Convex ℝ (P i)) ∧ (⋃ i, P i) = C ∧
    Pairwise (fun i j => volume (P i ∩ P j) = 0)

/-- The quantity `Q''`: the squared area of a piece (it is invariant under isometries). -/
noncomputable def Q (S : Set (EuclideanSpace ℝ (Fin 2))) : ℝ := (volume S).toReal ^ 2

theorem main : ∀ (C : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ), 0 < n → Convex ℝ C → IsCompact C →
    0 < volume C →
    (∃ P : Fin n → Set (EuclideanSpace ℝ (Fin 2)), IsDivision C n P ∧
      ∀ P' : Fin n → Set (EuclideanSpace ℝ (Fin 2)), IsDivision C n P' →
        (1 / (n : ℝ)) * ∑ i, Q (P i) ≤ (1 / (n : ℝ)) * ∑ i, Q (P' i)) ∧
    ∀ P : Fin n → Set (EuclideanSpace ℝ (Fin 2)), IsDivision C n P →
      (∀ P' : Fin n → Set (EuclideanSpace ℝ (Fin 2)), IsDivision C n P' →
        (1 / (n : ℝ)) * ∑ i, Q (P i) ≤ (1 / (n : ℝ)) * ∑ i, Q (P' i)) →
      ∀ i j, Q (P i) = Q (P j) := by
  sorry

end OMA.S_mo_408968
