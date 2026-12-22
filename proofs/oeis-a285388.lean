import OMAStatements.S_oeis_a285388
import Mathlib

namespace OMA.P_oeis_a285388

open Finset
open OMA.S_oeis_a285388

theorem sum_central (m : ℕ) :
    (∑ k ∈ Finset.range m, (Nat.centralBinom k : ℚ) / (4 : ℚ) ^ k) =
      2 * m * (Nat.centralBinom m : ℚ) / (4 : ℚ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.succ_mul_centralBinom_succ m
    have hq : ((m : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ) =
        2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by
      exact_mod_cast h
    have hpow : (4 : ℚ) ^ (m + 1) = 4 * (4 : ℚ) ^ m := by rw [pow_succ]; ring
    have hscale :
        2 * ((m : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ) / (4 : ℚ) ^ (m + 1) =
          (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) / (4 : ℚ) ^ m := by
      rw [hpow]
      have hq2 : 2 * ((m : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ) =
          4 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by
        calc
          2 * ((m : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ)
              = 2 * (((m : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ)) := by ring
          _ = 2 * (2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ)) := by rw [hq]
          _ = 4 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by ring
      rw [hq2]
      field_simp
    rw [Nat.cast_add, Nat.cast_one, hscale]
    ring_nf

theorem main_proof : type_of% @OMA.S_oeis_a285388.main := by
  intro n hn
  unfold sumA
  have sc := sum_central (n ^ 2)
  simp only [Nat.centralBinom] at sc
  rw [sc]
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hexp1 : 1 ≤ 2 * n ^ 2 := by nlinarith [hn]
  have hexp : 2 * n ^ 2 = (2 * n ^ 2 - 1) + 1 := by omega
  have hp4 : (4 : ℚ) ^ (n ^ 2) = (2 : ℚ) ^ (2 * n ^ 2) := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have hp2 : (2 : ℚ) ^ (2 * n ^ 2) = 2 * (2 : ℚ) ^ (2 * n ^ 2 - 1) := by
    nth_rewrite 1 [hexp]
    rw [pow_succ, mul_comm]
  rw [hp4, hp2]
  field_simp [hn0]
  norm_num [Nat.cast_pow]

end OMA.P_oeis_a285388

theorem OMA.solution : type_of% @OMA.S_oeis_a285388.main := OMA.P_oeis_a285388.main_proof
