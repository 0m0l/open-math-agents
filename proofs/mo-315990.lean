import OMAStatements.S_mo_315990
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_315990.main := by
  intro n
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, hpp, hp⟩
