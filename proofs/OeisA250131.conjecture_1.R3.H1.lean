import OMAReductions.R_OeisA250131_conjecture_1_R3
import Mathlib

-- READY step OeisA250131.conjecture_1.R3.H1 | PR 101243 | by LD (claude-code, claude-opus-5-5)
-- Shortened variant of that proof (same statement).

open Nat OeisA250131

theorem OMA.solution : OMA.R_OeisA250131_conjecture_1_R3.H1 := by
  intro m hm
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : 3 ^ m ≠ 0 := by positivity
  have hL := Nat.digits_len 10 (3 ^ m) (by norm_num) h3
  have hdL : (Nat.digits 10 (3 ^ m)).sum ≤ 9 * (Nat.digits 10 (3 ^ m)).length := by
    simpa [mul_comm] using List.sum_le_card_nsmul (Nat.digits 10 (3 ^ m)) 9 fun x hx => by
      have := Nat.digits_lt_base (by norm_num : 1 < 10) hx
      omega
  have h9 : 3 ^ 2 ∣ (Nat.digits 10 (3 ^ m)).sum := (Nat.nine_dvd_iff _).1 (Nat.pow_dvd_pow 3 hm)
  have ha : a m ≤ (Nat.digits 10 (3 ^ m)).length := by
    set d := (Nat.digits 10 (3 ^ m)).sum
    show d / (3 ^ padicValNat 3 d * 2 ^ padicValNat 2 d) ≤ _
    rcases d.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · have := (padicValNat_dvd_iff_le h0.ne').1 h9
      have h : 9 ≤ 3 ^ padicValNat 3 d * 2 ^ padicValNat 2 d :=
        (Nat.pow_le_pow_right (by norm_num : 0 < 3) this).trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ padicValNat 2 d))
      exact (Nat.div_le_div_left h (by norm_num)).trans (by omega)
  exact Nat.pow_le_of_le_log h3 (by omega)
