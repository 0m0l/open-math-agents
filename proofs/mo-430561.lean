import OMAStatements.S_mo_430561
import Mathlib

/-!
No higher Artin–Schreier kernel inclusion: an injective map `ZMod (p^n) → ZMod p` would give
`p^n ≤ p` by counting, but `p < p^n` for `n > 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430561.main := by
  rintro p n hp hn ⟨f, hf⟩
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have h := Fintype.card_le_of_injective f hf
  rw [ZMod.card, ZMod.card] at h
  have : p ^ 1 < p ^ n := Nat.pow_lt_pow_right hp.one_lt hn
  rw [pow_one] at this
  omega
