import OMAStatements.S_mo_194567
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194567.main := by
  intro V _ _ G _ h v
  refine ⟨?_, ?_⟩
  · rw [G.card_neighborSet_eq_degree v]
    exact h.regular.degree_eq v
  · intro w
    have hw : G.Adj v w.1 := w.2
    have h8 := h.of_adj v w.1 hw
    rw [← h8, ← SimpleGraph.card_neighborSet_eq_degree]
    apply Fintype.card_congr
    exact
      { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
