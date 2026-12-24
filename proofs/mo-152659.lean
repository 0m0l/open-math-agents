import OMAStatements.S_mo_152659
import Mathlib

namespace OMA_H_S
lemma two : ∀ a b : Equiv.Perm Bool, a ≠ 1 → b ≠ 1 → a = b := by decide
end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_152659.main := by
  intro G _ S hS f g hf hg
  exact MonoidHom.eq_of_eqOn_dense hS (fun x hx => OMA_H_S.two _ _ (hf x hx) (hg x hx))
