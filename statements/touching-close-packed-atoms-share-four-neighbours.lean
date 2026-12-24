import Mathlib

/- Flatley and Theil, Conjecture 2.2, https://arxiv.org/abs/1407.0692. -/
namespace OMA.S_touching_close_packed_atoms_share_four_neighbours

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Neighbours of a, excluding the other centre b. -/
def shell (Z : Set E) (a b : E) : Set E := {x ∈ Z | dist x a = 1} \ {b}

/-- Unit directions separated by at least 60 degrees from each other and from the
unit axis e. Equality in the axis bound means the neighbour touches both centres. -/
def cap (n : ℕ) (e : E) (u : Fin n → E) : Prop :=
  (∀ i, inner ℝ (u i) (u i) = 1 ∧ 2 * inner ℝ (u i) e ≤ 1) ∧
  ∀ i j, i ≠ j → 2 * inner ℝ (u i) (u j) ≤ 1

/-- For centres 0 and e, require distance at least one between u i and e − v j.
The right shell uses reversed directions so that both caps have the same axis. -/
def across (n : ℕ) (e : E) (u : Fin 11 → E) (v : Fin n → E) : Prop :=
  ∀ i j, inner ℝ (u i) e + inner ℝ (v j) e - inner ℝ (u i) (v j) ≤ 1

/-- Two touching centres with twelve neighbours each have at least four in common. -/
theorem main : ∀ (Z : Set E), (∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → 1 ≤ dist a b) →
    ∀ z z' : E, z ∈ Z → z' ∈ Z → dist z z' = 1 →
    {w ∈ Z | dist w z = 1}.ncard = 12 → {w ∈ Z | dist w z' = 1}.ncard = 12 →
    4 ≤ {w ∈ Z | dist w z = 1 ∧ dist w z' = 1}.ncard := by
  sorry

end OMA.S_touching_close_packed_atoms_share_four_neighbours
