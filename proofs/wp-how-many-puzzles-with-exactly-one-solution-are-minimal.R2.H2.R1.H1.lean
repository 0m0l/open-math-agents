import OMAReductions.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2_H2_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.

open OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

private def relabel (e : Equiv.Perm Digit) (p : Puzzle) : Puzzle := fun c => (p c).map e

private theorem undo (e : Equiv.Perm Digit) (p : Puzzle) :
    relabel e.symm (relabel e p) = p := by
  funext c
  unfold relabel
  cases p c <;> simp

private theorem carry (e : Equiv.Perm Digit) {p : Puzzle} {g : Grid} (h : IsSolution p g) :
    IsSolution (relabel e p) (e ∘ g) := by
  constructor
  · intro x y hne hxy eq
    exact h.1 x y hne hxy (e.injective eq)
  · intro x d hd
    unfold relabel at hd
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hd
    exact congrArg e (h.2 x a ha)

private theorem proper (e : Equiv.Perm Digit) {p : Puzzle} (h : IsProper p) :
    IsProper (relabel e p) := by
  obtain ⟨g,hg,hu⟩ := h
  refine ⟨e ∘ g,carry e hg,?_⟩
  intro a ha
  have hb := carry e.symm ha
  rw [undo] at hb
  rw [← hu _ hb]
  funext x
  simp

theorem OMA.solution : OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2_H2_R1.H1 := by
  intro e p
  refine ⟨?_,fun g hg => carry e hg⟩
  intro hp
  refine ⟨proper e hp.1,?_⟩
  intro x hx h
  have hn : p x ≠ none := by
    intro h0
    exact hx (by simp [h0])
  have he : eraseClue (relabel e p) x = relabel e (eraseClue p x) := by
    funext c
    by_cases hcx : c = x <;> simp [eraseClue,relabel,hcx]
  change IsProper (eraseClue (relabel e p) x) at h
  rw [he] at h
  have ht := proper e.symm h
  rw [undo] at ht
  exact hp.2 x hn ht
