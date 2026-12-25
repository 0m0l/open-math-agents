import OMAStatements.S_mo_308079

/-
Source: https://mathoverflow.net/questions/308079
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)
-/

open OMA.S_mo_308079

theorem OMA.solution : type_of% @OMA.S_mo_308079.main := by
  intro n ζ hn hζ
  haveI : NeZero n := ⟨by omega⟩
  have key : ∀ a : ZMod n, ζ ^ a.val = 1 → a = 0 := by
    intro a h
    have hd : n ∣ a.val := (hζ.pow_eq_one_iff_dvd _).mp h
    exact (ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt a))
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hζ.pow_eq_one]
  · intro a h
    have := h 1
    rw [mul_one] at this
    exact key a this
  · intro b h
    have := h 1
    rw [one_mul] at this
    exact key b this
