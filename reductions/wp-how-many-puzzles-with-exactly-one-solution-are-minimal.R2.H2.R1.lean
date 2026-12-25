import OMAReductions.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2
import Mathlib

/-!
# Counting minimal Sudoku puzzles by the first row of the solution

This continues @zxcipo753's upper bound in #292452 for @jwiedeman's
formalization (#122522). The first row of the unique solution supplies a
permutation even if a digit is absent from the clues. Normalizing by its
inverse leaves exactly one representative for all 9! relabelings.
Only digit labels are removed. No assumption about geometric symmetries
or the empirical estimate enters this reduction.
-/

-- Credit: @pankajarm

namespace OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2_H2_R1

open OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

/-- Relabeling digits commutes with solving and preserves every clue's necessity. -/
def H1 : Prop :=
  ∀ (e : Equiv.Perm Digit) (p : Puzzle),
    (IsMinimal p → IsMinimal (fun c => (p c).map e)) ∧
    ∀ g : Grid, IsSolution p g → IsSolution (fun c => (p c).map e) (e ∘ g)

/-- Every minimal puzzle determines a unique permutation from its completed first row. -/
def H2 : Prop :=
  ∃ row : {p : Puzzle // IsMinimal p} → Equiv.Perm Digit,
    ∀ p (g : Grid), IsSolution p.val g → ∀ j, row p j = g (0, j)

/-- A puzzle is determined by a normalized puzzle and a digit permutation, and conversely. -/
def H3 : Prop :=
  (∀ (e : Equiv.Perm Digit) (p : Puzzle),
    (IsMinimal p → IsMinimal (fun c => (p c).map e)) ∧
    ∀ g : Grid, IsSolution p g → IsSolution (fun c => (p c).map e) (e ∘ g)) →
  (∃ row : {p : Puzzle // IsMinimal p} → Equiv.Perm Digit,
    ∀ p (g : Grid), IsSolution p.val g → ∀ j, row p j = g (0, j)) →
  minimalCount = 362880 * Nat.card {p : Puzzle // IsMinimal p ∧
    ∃ g : Grid, IsSolution p g ∧ ∀ j, g (0, j) = j}

/-- The remaining bound on puzzles whose unique solution starts with the identity row. -/
def H4 : Prop :=
  Nat.card {p : Puzzle // IsMinimal p ∧
    ∃ g : Grid, IsSolution p g ∧ ∀ j, g (0, j) = j} ≤ 88183421516754850088183421516754

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2.H2 := by
  intro h1 h2 h3 h4
  change minimalCount ≤ 32 * 10 ^ 36
  rw [h3 h1 h2]
  exact (Nat.mul_le_mul_left 362880 h4).trans (by norm_num)

end OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2_H2_R1
