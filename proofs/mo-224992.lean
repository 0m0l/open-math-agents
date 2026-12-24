import OMAStatements.S_mo_224992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_224992.main :=
  ⟨ℕ, fun x y => x + y + 1, 0, 0, _, fun _ _ _ => by beta_reduce; omega, fun x y z w h => by
    beta_reduce at *
    rcases lt_trichotomy x z with c | rfl | c
    · exact .inr ⟨z - x - 1, .inl (by omega)⟩
    · exact .inl (by omega)
    · exact .inr ⟨x - z - 1, .inr (by omega)⟩, fun _ _ => (Nat.succ_ne_zero _).symm,
    fun _ _ => (Nat.succ_ne_zero _).symm, fun _ _ => Iff.rfl⟩
