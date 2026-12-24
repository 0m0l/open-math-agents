import OMAStatements.S_mo_327741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_327741.main := by
  intro G A _ _ g hg ω ω' h h' h1 hgg
  have key : ∀ k : ℕ, ∀ a d, ω a (g^k) d = ω' a (g^k) d := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      intro a d
      have e := h a (g^k) g d
      have e' := h' a (g^k) g d
      rw [hgg, ih, hgg, ih, ← e'] at e
      rw [pow_succ]
      exact mul_left_cancel (mul_right_cancel e)
  funext a b d
  obtain ⟨k, rfl⟩ := hg b
  exact key k a d
