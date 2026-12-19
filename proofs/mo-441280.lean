import OMAStatements.S_mo_441280
import Mathlib.LinearAlgebra.Isomorphisms

/-!
Proof of `OMA.S_mo_441280.main` (MathOverflow 441280).
Credit: @yhay81
-/

open OMA.S_mo_441280

theorem OMA.solution : type_of% @OMA.S_mo_441280.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R M N _ _ _ _ _ f
    exact ⟨Submodule.ker_mkQ (LinearMap.range f),
      fun hf => ⟨f.quotKerEquivOfSurjective hf⟩⟩
  · rintro ⟨_ | _⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro n
    cases n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k =>
      constructor
      · intro h
        exact Bool.noConfusion (congrArg BooleanSemifield.val h)
      · intro h
        exact absurd h (Nat.succ_ne_zero k)
  · intro hinj
    have h12 : natToBool 1 = natToBool 2 := rfl
    exact absurd (hinj h12) (by decide)
