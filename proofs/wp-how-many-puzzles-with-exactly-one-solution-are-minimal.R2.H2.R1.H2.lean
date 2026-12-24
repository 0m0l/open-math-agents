import OMAReductions.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2_H2_R1
import Mathlib

-- Credit: @pankajarm

open OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

theorem OMA.solution : OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2_H2_R1.H2 := by
  classical
  choose sol hsol using fun p : {p : Puzzle // IsMinimal p} => p.property.1.exists
  -- The nine entries in a completed row are distinct, so they exhaust all digits.
  have hinj (p : {p : Puzzle // IsMinimal p}) :
      Function.Injective (fun j : Digit => sol p (0, j)) := by
    intro i j he
    by_contra hne
    have hcell : ((0, i) : Cell) ≠ (0, j) := fun h => hne (congrArg Prod.snd h)
    exact (hsol p).1 _ _ hcell (Or.inl rfl) he
  refine ⟨fun p => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hinj p)), ?_⟩
  intro p g hg j
  exact congrFun (p.property.1.unique (hsol p) hg) (0, j)
