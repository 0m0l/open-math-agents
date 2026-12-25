import OMAReductions.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2_H2_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.

open OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

theorem OMA.solution : OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2_H2_R1.H2 := by
  classical
  let U := {p : Puzzle // IsMinimal p}
  have sol (p : U) : ∃ g, IsSolution p.val g ∧ ∀ h, IsSolution p.val h → h = g := p.property.1
  choose g hg hu using sol
  have inj (p : U) : Function.Injective (fun j => g p (0,j)) := by
    intro i j e
    by_contra h
    exact (hg p).1 (0,i) (0,j) (by simp [h]) (.inl rfl) e
  refine ⟨fun p => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (inj p)),?_⟩
  intro p a ha j
  rw [hu p a ha]
  rfl
