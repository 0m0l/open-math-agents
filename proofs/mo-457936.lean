import OMAStatements.S_mo_457936
import Mathlib

/-!
Mathlib already counts Dyck words of semilength n: through the bijection with binary trees with
n internal nodes, there are catalan n of them.
-/

theorem OMA.solution : type_of% @OMA.S_mo_457936.main := by
  intro n
  exact DyckWord.card_dyckWord_semilength_eq_catalan n
