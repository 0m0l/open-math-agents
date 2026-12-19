import OMAStatements.S_mo_181135
import Mathlib
open OMA.S_mo_181135
theorem OMA.solution : type_of% @OMA.S_mo_181135.main := by
  intro n k a b F h
  have key X : op a b X = F ↔ ∀ i l, X i l = F i l / ∑ j, a j i * b j l := Matrix.ext_iff.symm.trans (forall₂_congr fun i l => by
    rw [show op a b X i l = (∑ j, a j i * b j l) * X i l by simp [op, Matrix.sum_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring, eq_div_iff (h i l), mul_comm])
  exact ⟨⟨_, (key _).2 fun _ _ => rfl, fun X hX => Matrix.ext ((key X).1 hX)⟩, fun X => (key X).1⟩
