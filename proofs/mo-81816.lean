import OMAStatements.S_mo_81816
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81816.main :=
  fun _ _ => ⟨fun _ => 3, fun _ => 0, monotone_const, fun _ => ⟨Nat.prime_three, 1, rfl⟩, by simp⟩
