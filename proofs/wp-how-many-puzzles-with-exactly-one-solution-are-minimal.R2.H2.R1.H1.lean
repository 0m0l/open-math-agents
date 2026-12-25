import OMAReductions.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2_H2_R1
import Mathlib

-- Credit: @pankajarm

open OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

theorem OMA.solution : OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2_H2_R1.H1 := by
  let rename (e : Equiv.Perm Digit) (p : Puzzle) : Puzzle := fun c => (p c).map e
  have undo (e : Equiv.Perm Digit) (p : Puzzle) : rename e.symm (rename e p) = p := by
    funext c
    cases h : p c <;> simp [rename, h]
  have solve (e : Equiv.Perm Digit) (p : Puzzle) (g : Grid) (hg : IsSolution p g) :
      IsSolution (rename e p) (e ∘ g) := by
    refine ⟨fun x y hxy hs heq => hg.1 x y hxy hs (e.injective heq), ?_⟩
    intro x d hd
    cases hx : p x with
    | none => simp [rename, hx] at hd
    | some a =>
      simp only [rename, hx, Option.map_some, Option.some.injEq] at hd
      exact (congrArg e (hg.2 x a hx)).trans hd
  -- Transport any competing solution back to the original digit labels.
  have proper (e : Equiv.Perm Digit) (p : Puzzle) (hp : IsProper p) :
      IsProper (rename e p) := by
    obtain ⟨g, hg, hu⟩ := hp
    refine ⟨e ∘ g, solve e p g hg, ?_⟩
    intro f hf
    have h := solve e.symm (rename e p) f hf
    rw [undo] at h
    funext c
    exact (e.symm_apply_eq.mp (congrFun (hu _ h) c))
  intro e p
  refine ⟨?_, solve e p⟩
  intro hp
  refine ⟨proper e p hp.1, ?_⟩
  intro x hx hproper
  have hne : p x ≠ none := by
    intro h
    exact hx (by simp [h])
  have erase : eraseClue (rename e p) x = rename e (eraseClue p x) := by
    funext y
    by_cases hy : y = x <;> simp [eraseClue, rename, hy]
  apply hp.2 x hne
  change IsProper (eraseClue (rename e p) x) at hproper
  rw [erase] at hproper
  have h := proper e.symm _ hproper
  rwa [undo] at h
