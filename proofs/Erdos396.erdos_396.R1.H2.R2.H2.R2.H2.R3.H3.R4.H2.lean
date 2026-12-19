import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4
import Mathlib

open Finset

private theorem key_mod (p n i q j : ℕ) (hn : n = p * q + i) (hi : i < p) :
    n % p ^ (j + 1) = p * (q % p ^ j) + i := by
  have hp : 0 < p := by omega
  have h0 := Nat.div_add_mod q (p ^ j)
  have h1 : n = p ^ (j + 1) * (q / p ^ j) + (p * (q % p ^ j) + i) := by
    rw [hn, pow_succ]
    calc p * q + i = p * (p ^ j * (q / p ^ j) + q % p ^ j) + i := by rw [h0]
      _ = _ := by ring
  rw [h1, Nat.mul_add_mod]
  apply Nat.mod_eq_of_lt
  have h2 : q % p ^ j < p ^ j := Nat.mod_lt _ (by positivity)
  rw [pow_succ]
  nlinarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4.H2 := by
  intro p n i hp hip hin hdvd
  have hp1 : 1 < p := hp.one_lt
  obtain ⟨q, hq⟩ := hdvd
  have hnq : n = p * q + i := by omega
  have hqq : (n - i) / p = q := by
    rw [hq]; exact Nat.mul_div_cancel_left _ (by omega)
  show ((Icc 1 (Nat.log p (2 * ((n - i) / p)))).filter (fun j => p ^ j ≤ 2 * (((n - i) / p) % p ^ j))).card ≤ _
  rw [hqq]
  apply Finset.card_le_card_of_injOn (fun j => j + 1)
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hj ⊢
    obtain ⟨⟨hj1, hj2⟩, hj3⟩ := hj
    have hq0 : 2 * q ≠ 0 := by
      intro h
      rw [h] at hj2
      simp at hj2
      omega
    have hpow : p ^ j ≤ 2 * q := Nat.pow_le_of_le_log hq0 hj2
    have hn0 : 2 * n ≠ 0 := by
      have : q ≠ 0 := by omega
      have : 0 < p * q := Nat.mul_pos (by omega) (by omega)
      omega
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · apply Nat.le_log_of_pow_le hp1
      rw [pow_succ]
      nlinarith
    · rw [key_mod p n i q j hnq hip, pow_succ]
      nlinarith
  · intro a _ b _ h
    simpa using h
