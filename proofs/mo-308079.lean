import OMAStatements.S_mo_308079
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_308079.main := by
  intro n ζ hn h
  haveI : NeZero n := ⟨by omega⟩
  have key : ∀ a : ZMod n, ζ ^ a.val = 1 → a = 0 := by
    intro a ha
    have h1 := (h.pow_eq_one_iff_dvd _).1 ha
    have h2 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt a)
    exact (ZMod.val_eq_zero a).1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) n]
    rw [pow_add ζ _ (n * _), pow_mul, h.pow_eq_one, one_pow, mul_one]
  · intro a ha
    have := ha 1
    rw [mul_one] at this
    exact key a this
  · intro b hb
    have := hb 1
    rw [one_mul] at this
    exact key b this
