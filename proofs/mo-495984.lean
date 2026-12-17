import OMAStatements.S_mo_495984
import Mathlib

/-!
Continuous reductions compose and commute with complements.
Lift the preorder in each argument, using transitivity for well-definedness.
-/

open OMA.S_mo_495984 in
theorem OMA.solution : type_of% @OMA.S_mo_495984.main := by
  have tr {A B C} : wadgeLE A B → wadgeLE B C → wadgeLE A C := by
    rintro ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨g ∘ f, hg.comp hf, rfl⟩
  have cp {A B} : wadgeLE A B → wadgeLE Aᶜ Bᶜ := by
    rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩
  constructor
  · intro A B
    exact ⟨cp, fun h => by simpa using cp h⟩
  let row (A : Set (ℕ → ℕ)) : Quot wadgeEquiv → Prop :=
    Quot.lift (wadgeLE A) (fun _ _ h => propext
      ⟨fun e => tr e h.1, fun e => tr e h.2⟩)
  have hr : ∀ A B, wadgeEquiv A B → row A = row B := by
    intro A B h
    funext q
    induction q using Quot.inductionOn with
    | _ C => exact propext ⟨fun e => tr h.2 e, fun e => tr h.1 e⟩
  refine ⟨Quot.lift row hr, fun _ _ => Iff.rfl, ?_, ?_, ?_⟩
  · exact fun q => Quot.inductionOn q fun _ => ⟨id, continuous_id, rfl⟩
  · rintro ⟨A⟩ ⟨B⟩ ⟨C⟩ h k
    exact tr h k
  · rintro ⟨A⟩ ⟨B⟩ h k
    exact Quot.sound (show wadgeEquiv A B from ⟨h, k⟩)
