import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R2_H2_R1
import Mathlib

open Finset

namespace OMAR2SqrtAux

theorem sqrt_small (A M T : ℕ) (hA1 : 1 ≤ A) (hT : 4 * A * A * (M + 1) + 1 ≤ T) :
    A * (Nat.sqrt (M * T) + 1) ≤ T := by
  by_contra hc
  push_neg at hc
  have hs : Nat.sqrt (M * T) * Nat.sqrt (M * T) ≤ M * T := Nat.sqrt_le (M * T)
  generalize Nat.sqrt (M * T) = s at hc hs
  have hAA : A ≤ A * A := Nat.le_mul_of_pos_left A (by omega)
  have hT2 : 2 * A ≤ T := by nlinarith
  have h3 : T ≤ 2 * A * s := by nlinarith
  have h4 : T * T ≤ (2 * A * s) * (2 * A * s) := Nat.mul_le_mul h3 h3
  have h5 : (2 * A * s) * (2 * A * s) = 4 * A * A * (s * s) := by ring
  have h6 : 4 * A * A * (s * s) ≤ 4 * A * A * (M * T) := Nat.mul_le_mul_left _ hs
  have h7 : T * T ≤ (4 * A * A * M) * T := by nlinarith
  have h8 : T ≤ 4 * A * A * M := Nat.le_of_mul_le_mul_right h7 (by omega)
  nlinarith

end OMAR2SqrtAux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R2_H2_R1.H3 := by
  intro k M B hB
  refine ⟨16 * B, fun s hs => ?_⟩
  have hpow : 4 * B * (2 * 2 ^ (4 * s + 1) * 2 ^ s) ≤ 3 ^ (4 * s + 1) := by
    have e1 : 2 * 2 ^ (4 * s + 1) * 2 ^ s = 4 * 2 ^ (5 * s) := by
      rw [show 5 * s = 4 * s + s by ring, pow_add, pow_succ]; ring
    have e2 : 2 ^ (6 * s) ≤ 3 ^ (4 * s) := by
      rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) s
    have e3 : 16 * B ≤ 2 ^ s := le_trans hs (Nat.lt_two_pow_self).le
    have e4 : 2 ^ (6 * s) = 2 ^ s * 2 ^ (5 * s) := by rw [← pow_add]; congr 1; ring
    have e5 : 3 ^ (4 * s) ≤ 3 ^ (4 * s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [e1]
    calc 4 * B * (4 * 2 ^ (5 * s)) = (16 * B) * 2 ^ (5 * s) := by ring
      _ ≤ 2 ^ s * 2 ^ (5 * s) := Nat.mul_le_mul_right _ e3
      _ = 2 ^ (6 * s) := e4.symm
      _ ≤ 3 ^ (4 * s) := e2
      _ ≤ 3 ^ (4 * s + 1) := e5
  refine ⟨4 * (B * (k + 1)) * (B * (k + 1)) * (M + 1) + 1, fun T hT => ?_⟩
  have hA1 : 1 ≤ B * (k + 1) := Nat.mul_pos hB (by omega)
  have hY := OMAR2SqrtAux.sqrt_small (B * (k + 1)) M T hA1 hT
  have h3pos : 0 < 3 ^ (4 * s + 1) := by positivity
  have hX : 4 * B * (2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1)) ≤ T := by
    have h1 := Nat.div_mul_le_self (2 * 2 ^ (4 * s + 1) * 2 ^ s * T) (3 ^ (4 * s + 1))
    have h2 : 4 * B * (2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1)) * 3 ^ (4 * s + 1) ≤
        T * 3 ^ (4 * s + 1) := by
      calc 4 * B * (2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1)) * 3 ^ (4 * s + 1)
          = 4 * B * ((2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1)) * 3 ^ (4 * s + 1)) := by ring
        _ ≤ 4 * B * (2 * 2 ^ (4 * s + 1) * 2 ^ s * T) := Nat.mul_le_mul_left _ h1
        _ = (4 * B * (2 * 2 ^ (4 * s + 1) * 2 ^ s)) * T := by ring
        _ ≤ 3 ^ (4 * s + 1) * T := Nat.mul_le_mul_right _ hpow
        _ = T * 3 ^ (4 * s + 1) := by ring
    exact Nat.le_of_mul_le_mul_right h2 h3pos
  have hXQ : 4 * (2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1)) ≤ T / B := by
    rw [Nat.le_div_iff_mul_le hB]
    calc 4 * (2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1)) * B
        = 4 * B * (2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1)) := by ring
      _ ≤ T := hX
  have hYQ : (k + 1) * (Nat.sqrt (M * T) + 1) ≤ T / B := by
    rw [Nat.le_div_iff_mul_le hB]
    calc (k + 1) * (Nat.sqrt (M * T) + 1) * B = B * (k + 1) * (Nat.sqrt (M * T) + 1) := by ring
      _ ≤ T := hY
  omega
