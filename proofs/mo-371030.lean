import OMAStatements.S_mo_371030
import Mathlib

open OMA.S_mo_371030 in
theorem OMA.solution : type_of% @OMA.S_mo_371030.main := by
  refine ⟨⟨by simp [S], fun x y => (WithTop.add_right_inj ENat.one_ne_top).1, fun x => ?_, by simp,
    by simp [S, add_assoc], by simp, by simp [S, mul_add]⟩, fun a => ⟨⊤, by simp [S]⟩⟩
  induction x using ENat.nat_induction <;> simp [S]
  exact ⟨⊤, by simp⟩
