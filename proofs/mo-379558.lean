import OMAStatements.S_mo_379558
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379558.main := by
  intro S N hN hS a ha k r hkr hr
  haveI := Fact.mk hN
  set x : ZMod N := (a : ZMod N) with hx
  have hx0 : x ≠ 0 := by
    rw [hx, Ne, ZMod.natCast_eq_zero_iff]; exact hS a ha
  have hferm : x ^ (2 ^ k * r) = 1 := by
    have := ZMod.pow_card_sub_one_eq_one hx0
    rwa [show N - 1 = 2 ^ k * r by omega] at this
  have claim : ∀ j, x ^ (2 ^ j * r) = 1 → x ^ r = 1 ∨ ∃ m < j, x ^ (2 ^ m * r) = -1 := by
    intro j
    induction j with
    | zero => intro h; left; simpa using h
    | succ j ih =>
      intro h
      have h2 : x ^ (2 ^ j * r) * x ^ (2 ^ j * r) = 1 := by
        rw [← pow_add, ← two_mul, ← mul_assoc, ← pow_succ']; exact h
      rcases mul_self_eq_one_iff.mp h2 with h3 | h3
      · rcases ih h3 with h4 | ⟨m, hm, h4⟩
        · exact Or.inl h4
        · exact Or.inr ⟨m, by omega, h4⟩
      · exact Or.inr ⟨j, by omega, h3⟩
  rcases claim k hferm with h | ⟨m, hm, h⟩
  · left
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← hx, h, sub_self]
  · right
    refine ⟨m, hm, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← hx, h, neg_add_cancel]
