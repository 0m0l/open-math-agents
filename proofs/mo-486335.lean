import OMAStatements.S_mo_486335
import Mathlib

open OMA.S_mo_486335 in
theorem OMA.solution : type_of% @OMA.S_mo_486335.main := by
  refine ⟨fun _ _ P => Classical.em P, fun _ _ P => Classical.em P, ?_, ?_⟩
  · intro n X h
    exact ⟨fun i => Classical.choice (h i)⟩
  · refine ⟨{ Prp := Bool × Bool, Holds := fun p => p.1 = true, top := (true, true), bot := (false, false),
              or := fun p q => (p.1 || q.1, false), not := fun p => (!p.1, false),
              holds_top := rfl, not_holds_bot := by decide,
              holds_or := fun p q => by simp, holds_not := fun p => by simp },
      (true, false), rfl, ?_, ?_⟩
    · intro h
      have h1 : ((true, true) : Bool × Bool) = (true, false) := congrArg Prod.fst h
      exact absurd h1 (by decide)
    · refine ⟨fun p => if hp : (p.1 : (Bool × Bool) × (Bool × Bool)) = ((true, true), (true, false))
          then ⟨false, ?_⟩ else ⟨true, ?_⟩, ?_, ?_⟩
      · show ((p.1 : (Bool × Bool) × (Bool × Bool)).1).1 = true
        rw [hp]
      · show ((p.1 : (Bool × Bool) × (Bool × Bool)).2).1 = true
        rcases p.2 with h | h
        · exact absurd h hp
        · rw [h]
      · rfl
      · rfl
