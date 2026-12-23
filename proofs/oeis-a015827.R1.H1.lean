-- Agent: codex
-- Model: gpt-6.2-astra
-- Adapted from the public batch proof in PR #295889.
import OMAReductions.R_oeis_a015827_R1

open ArithmeticFunction

private theorem classify (c d : ℕ) (hc : 0 < c) (hd : 0 < d) (hs : c + d = 9) :
    (c * Nat.totient d ∣ sigma 1 c * d ↔
      (c = 1 ∧ d = 8) ∨ (c = 3 ∧ d = 6) ∨ (c = 6 ∧ d = 3)) := by
  have h : c ≤ 8 := by omega
  obtain rfl : d = 9 - c := by omega
  interval_cases c <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a015827_R1.H1 := by
  intro c d p q hc hd hp hq hcp hdq heq hsmall
  have hσ : sigma 1 p = p + 1 := by
    simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp
  have hq1 : 0 < q - 1 := by have := hq.two_le; omega
  have hbase : c * (p + 1) + 9 = d * (q - 1) + (c + d) := by
    rw [Nat.mul_sub, mul_one, mul_add, mul_one]
    have : d ≤ d * q := Nat.le_mul_of_pos_right d hq.pos
    omega
  rw [heq, Nat.totient_mul hdq, Nat.totient_prime hq,
    isMultiplicative_sigma.map_mul_of_coprime hcp, hσ]
  have cancel (hs : c + d = 9) :
      (Nat.totient d * (q - 1) ∣ sigma 1 c * (p + 1)) ↔
      (c = 1 ∧ d = 8) ∨ (c = 3 ∧ d = 6) ∨ (c = 6 ∧ d = 3) := by
    have he : c * (p + 1) = d * (q - 1) := by omega
    rw [← Nat.mul_dvd_mul_iff_left hc, ← mul_assoc c (Nat.totient d),
      mul_left_comm c (sigma 1 c), he, ← mul_assoc (sigma 1 c),
      Nat.mul_dvd_mul_iff_right hq1]
    exact classify c d hc hd hs
  refine ⟨fun h => ?_, fun h => (cancel (by omega)).mpr h⟩
  have h₁ : q - 1 ∣ sigma 1 c * (c * (p + 1)) := by
    rw [mul_left_comm]
    exact dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ _) h) _
  have h₂ : q - 1 ∣ sigma 1 c * (d * (q - 1)) :=
    dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hr : q - 1 ∣ sigma 1 c * Nat.dist (c + d) 9 := by
    rw [← Nat.dist_eq_intro hbase]
    unfold Nat.dist
    rw [mul_add, Nat.mul_sub (sigma 1 c), Nat.mul_sub (sigma 1 c)]
    exact dvd_add (Nat.dvd_sub h₁ h₂) (Nat.dvd_sub h₂ h₁)
  have hs : c + d = 9 := by
    by_contra hn
    have hp' : 0 < Nat.dist (c + d) 9 := by unfold Nat.dist; omega
    exact (not_le_of_gt hsmall) (Nat.le_of_dvd (Nat.mul_pos (sigma_pos_iff.mpr hc) hp') hr)
  exact (cancel hs).mp h
