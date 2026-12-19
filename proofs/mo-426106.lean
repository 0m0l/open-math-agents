import OMAStatements.S_mo_426106
import Mathlib

/-!
Let `f x` be the first component of the centre of the contractible type `{y // R x y}`. Its
second component proves `R x (f x)`, and a proposition with a proof is contractible because any
two of its proofs are equal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_426106.main := by
  intro A B R h
  exact ⟨⟨fun x => (h x).center.1, fun x => ⟨(h x).center.2, fun _ => rfl⟩⟩⟩
