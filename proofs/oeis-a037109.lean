import OMAStatements.S_oeis_a037109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a037109.main := by
  refine ⟨fun n => Nat.rec 3 (fun _ x => OMA.S_oeis_a037109.a037109Step x) n, ⟨rfl, fun n => rfl⟩, ?_⟩
  rintro b ⟨h0, hs⟩
  funext n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hs, ih]
