import OMAStatements.S_mo_64565
import Mathlib
-- Credit: @pankajarm

def OMA.x212w7S (i : ℕ) (x : ℕ) : AddSubgroup ℤ := if x ≤ i then ⊤ else ⊥

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64565.main) := by
  intro h
  obtain ⟨i, hi⟩ := h ℕ (fun _ => ℤ) OMA.x212w7S
    (by
      intro i j hij x
      unfold OMA.x212w7S
      by_cases hx : x ≤ i
      · rw [if_pos hx, if_pos (hx.trans hij)]
      · rw [if_neg hx]; exact bot_le)
    (by
      intro x a
      refine ⟨x, ?_⟩
      unfold OMA.x212w7S
      rw [if_pos le_rfl]; exact AddSubgroup.mem_top a)
    (fun _ => (1 : ℤ))
  have := hi (i + 1)
  unfold OMA.x212w7S at this
  rw [if_neg (by omega), AddSubgroup.mem_bot] at this
  exact one_ne_zero this
