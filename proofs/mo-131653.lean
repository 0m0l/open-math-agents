import OMAStatements.S_mo_131653
import Mathlib

open OMA.S_mo_131653

lemma odd_sq_mod8 (j : ℕ) : (2 * j + 1) ^ 2 % 8 = 1 := by
  have h : (2 * j + 1) ^ 2 = 4 * (j * (j + 1)) + 1 := by ring
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self j
  rw [h, ht]
  omega

lemma coeff_f_ne {b : ℕ} (h : PowerSeries.coeff b f ≠ 0) : b % 8 = 1 := by
  classical
  simp only [f, PowerSeries.coeff_mk] at h
  split_ifs at h with hb
  · obtain ⟨j, rfl⟩ := hb
    exact odd_sq_mod8 j
  · exact absurd rfl h

theorem OMA.solution : type_of% @OMA.S_mo_131653.main := by
  intro k
  induction k with
  | zero =>
    intro m hm
    rw [pow_zero, PowerSeries.coeff_one] at hm
    split_ifs at hm with h
    · simp [h]
    · exact absurd rfl hm
  | succ k ih =>
    intro m hm
    rw [pow_succ, PowerSeries.coeff_mul] at hm
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h1 : PowerSeries.coeff p.1 (f ^ k) ≠ 0 := left_ne_zero_of_mul hne
    have h2 : PowerSeries.coeff p.2 f ≠ 0 := right_ne_zero_of_mul hne
    have e1 := ih p.1 h1
    have e2 := coeff_f_ne h2
    omega
