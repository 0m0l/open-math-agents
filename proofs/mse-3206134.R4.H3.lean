import OMAReductions.R_mse_3206134_R4
import Mathlib

open OMA.S_mse_3206134 Finset

theorem OMA.solution : OMA.R_mse_3206134_R4.H3 := by
  intro P k pal _
  unfold IsPalindrome at pal
  rw [Nat.self_mod_pow_eq_ofDigits_take k P (by decide : 2 ≤ 10)]
  have e : (Nat.digits 10 P).reverse.take k =
      ((Nat.digits 10 P).drop ((Nat.digits 10 P).length-k)).reverse := by rw [List.take_reverse]
  rw [pal] at e
  rw [e]
