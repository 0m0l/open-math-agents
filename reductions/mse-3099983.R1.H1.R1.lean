import OMAReductions.R_mse_3099983_R1

-- Reduction mse-3099983.R1.H1.R1 of step mse-3099983.R1.H1.
-- Credit: @bigdegenenergy
--
-- Translate a natural grid so that its smallest row label is zero. Every column label
-- is then a square, so the grid is fixed by five square roots `u` and four positive
-- row labels `d` with every `u ^ 2 + d` a square. H1 asks for such a pattern in the
-- naturals. This form suits a direct search: `d = (v - u) * (v + u)` turns each row into
-- a divisor problem. H2 is the bookkeeping that rebuilds the grid from the pattern.
-- The parent normalization `normalize_grid` then gives the rational four-by-four form.

namespace OMA.R_mse_3099983_R1_H1_R1

open Finset OMA.S_mse_3099983

/-- Five square roots and four positive labels whose every combination `u ^ 2 + d` is a square. -/
def H1 : Prop :=
  ∃ U D : Finset ℕ, U.card = 5 ∧ D.card = 4 ∧ 0 ∉ D ∧
    ∀ u ∈ U, ∀ d ∈ D, IsSquare (u ^ 2 + d)

/-- The squares of the roots and the labels with zero added form a square additive grid. -/
def H2 : Prop :=
  ∀ U D : Finset ℕ, (∀ u ∈ U, ∀ d ∈ D, IsSquare (u ^ 2 + d)) →
    SquareAdditive (U.image (fun u => u ^ 2)) (insert 0 D)

theorem main : H1 → H2 → OMA.R_mse_3099983_R1.H1 := by
  rintro ⟨U, D, hU, hD, h0, hsq⟩ lift
  have inj : Function.Injective (fun u : ℕ => u ^ 2) := Nat.pow_left_injective (by norm_num)
  refine OMA.R_mse_3099983_R1.normalize_grid (U.image (fun u => u ^ 2)) (insert 0 D) ?_ ?_
    (lift U D hsq)
  · rw [card_image_of_injective _ inj, hU]
  · rw [card_insert_of_notMem h0, hD]

end OMA.R_mse_3099983_R1_H1_R1
