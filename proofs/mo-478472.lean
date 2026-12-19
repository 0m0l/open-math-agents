import OMAStatements.S_mo_478472
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_478472.main := by
  intro g n hn
  have gen : ∀ a b c d : (ZMod 2)[X], ((a %ₘ g * (b %ₘ g)) %ₘ g * ((c %ₘ g * (d %ₘ g)) %ₘ g)) %ₘ g
      = (a * b * (c * d)) %ₘ g := by
    intro a b c d; rw [← mul_modByMonic a b, ← mul_modByMonic c d, ← mul_modByMonic]
  have key : n = 65536 ^ 0 * (n / 65536 ^ 0 % 65536) + 65536 ^ 1 * (n / 65536 ^ 1 % 65536)
      + (65536 ^ 2 * (n / 65536 ^ 2 % 65536) + 65536 ^ 3 * (n / 65536 ^ 3 % 65536)) := by
    norm_num at hn ⊢; omega
  simp only [OMA.S_mo_478472.query, OMA.S_mo_478472.table, OMA.S_mo_478472.digit]
  rw [gen, ← pow_add, ← pow_add, ← pow_add]
  conv_rhs => rw [key]
  rfl
