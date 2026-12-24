import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H2

open Finset OMA.S_mse_3206134

theorem pal_prefix {P j k u : ℕ} (hpal : IsPalindrome P) (h1 : 10 ^ j ≤ u) (h2 : u < 10 ^ (j + 1))
    (hq : P / 10 ^ k = u) : P % 10 ^ (j + 1) = Nat.ofDigits 10 (Nat.digits 10 u).reverse := by
  have hu : 0 < u := lt_of_lt_of_le (by positivity) h1
  have hdrop : Nat.digits 10 u = (Nat.digits 10 P).drop k := by
    rw [← hq, Nat.self_div_pow_eq_ofDigits_drop k P (by decide)]
    refine Nat.digits_ofDigits 10 (by decide) _
      (fun x hx => Nat.digits_lt_base (by decide) (List.mem_of_mem_drop hx)) ?_
    intro hne
    rw [List.getLast_drop]
    refine Nat.getLast_digit_ne_zero 10 ?_
    rintro rfl
    simp at hne
  have hlen : (Nat.digits 10 u).length = j + 1 := by
    have u1 := (Nat.digits_length_le_iff (by decide : 1 < 10) u (k := j + 1)).2 h2
    have u2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) u (k := j)).2 h1
    omega
  have hk : (Nat.digits 10 P).length - (j + 1) = k := by
    rw [hdrop, List.length_drop] at hlen
    omega
  rw [Nat.self_mod_pow_eq_ofDigits_take (j + 1) P (by decide)]
  unfold IsPalindrome at hpal
  conv_lhs => rw [← hpal]
  rw [List.take_reverse, hk, hdrop]

theorem result : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro n a d hn ha hd _ _ hnar P hpin hpal
  obtain ⟨j, k, u, hu1, hu2, hlow, hupp, hne⟩ := hpin
  obtain ⟨hlo, hhi⟩ :=
    OMA.R_mse_3206134_R1_H2_R1_H3_R1.center_bracket n a d (by omega) (by omega) (by omega) hnar
  change (2 * a + (n - 1) * d - 1) ^ n < 2 ^ n * P at hlo
  change 2 ^ n * P < (2 * a + (n - 1) * d) ^ n at hhi
  have hl : u * 10 ^ k < P := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ n) ?_
    rw [← Nat.mul_assoc]
    exact lt_of_le_of_lt hlow hlo
  have hr : P < (u + 1) * 10 ^ k := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ n) ?_
    rw [← Nat.mul_assoc]
    exact lt_of_lt_of_le hhi hupp
  exact hne (pal_prefix hpal hu1 hu2 (Nat.div_eq_of_lt_le hl.le hr))

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1.H2 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H2.result
