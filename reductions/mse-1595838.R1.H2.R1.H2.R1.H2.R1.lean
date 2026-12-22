import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mse-1595838.R1.H2.R1.H2.R1.H2.R1 of step mse-1595838.R1.H2.R1.H2.R1.H2
-- Credit: @Tister

namespace OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1

/-- The Carmichael primitive-divisor theorem for Fibonacci numbers. -/
def H1 : Prop :=
  ∀ m : ℕ, 12 < m →
    ∃ p, p.Prime ∧ p ∣ Nat.fib m ∧
      ∀ d : ℕ, 0 < d → d < m → ¬ p ∣ Nat.fib d

/-- A primitive divisor of a larger Fibonacci term forces divisibility of indices when the two totients agree. -/
def H2 : Prop :=
  ∀ n m p : ℕ, 8 < n → n < m → m ≤ 2 * n →
    (p.Prime ∧ p ∣ Nat.fib m ∧
      ∀ d : ℕ, 0 < d → d < m → ¬ p ∣ Nat.fib d) →
    (Nat.fib n).totient = (Nat.fib m).totient → n ∣ m

theorem main : H1 → H2 → OMA.R_mse_1595838_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n k hn hk hkn
  set m := n + k with hm
  have hmn : n < m := by omega
  have hm2 : m ≤ 2 * n := by
    rw [hm]
    omega
  by_cases hsmall : m ≤ 12
  · have hn9 : 9 ≤ n := by omega
    have hn12 : n ≤ 11 := by omega
    have hm10 : 10 ≤ m := by omega
    have hm12 : m ≤ 12 := hsmall
    interval_cases n <;> interval_cases m <;> decide
  · have hbig : 12 < m := by omega
    obtain ⟨p, hp⟩ := h1 m hbig
    intro h
    have hd : n ∣ m := h2 n m p hn hmn hm2 hp h
    rw [hm, add_comm] at hd
    have hdk : n ∣ k := (Nat.dvd_add_left (Nat.dvd_refl n)).mp hd
    have hkpos : 0 < k := hk
    have : n ≤ k := Nat.le_of_dvd hkpos hdk
    omega
end OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1
