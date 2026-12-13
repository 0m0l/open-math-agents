import OMAReductions.R_OeisA117545_conjecture_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

-- Reduction OeisA117545.conjecture.R1.H2.R1 of step OeisA117545.conjecture.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA117545_conjecture_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ IsSquare n → ¬ (n - 1).Prime → ¬ (n + 1).Prime →
    ∃ k : ℕ, 2 < k ∧ ((cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime

def H2 : Prop :=
  ∀ b a : ℕ, 1 < b → ¬ IsSquare b → 0 < a → 300 < b ^ (2 ^ a) →
    ∃ m : ℕ, 0 < m ∧ 2 ^ (a + 1) ∣ m ∧ ((cyclotomic m ℤ).eval (b : ℤ)).natAbs.Prime

private theorem nonsquare_base (n : ℕ) (hn : 1 < n) :
    ∃ b a : ℕ, 1 < b ∧ ¬ IsSquare b ∧ n = b ^ (2 ^ a) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsq : IsSquare n
    · obtain ⟨r, hr⟩ := hsq
      have hr1 : 1 < r := by
        by_contra! h
        have hcases : r = 0 ∨ r = 1 := by omega
        rcases hcases with hzero | hone <;> simp_all
      have hrlt : r < n := by
        rw [hr]
        simpa using Nat.mul_lt_mul_of_pos_left hr1 (by omega : 0 < r)
      obtain ⟨b, a, hb, hns, hpow⟩ := ih r hrlt hr1
      refine ⟨b, a + 1, hb, hns, ?_⟩
      rw [hr, ← pow_two r, hpow, ← pow_mul, pow_succ]
    · exact ⟨n, 0, hn, hsq, by simp⟩

private theorem eval_pow_two_pow (x : ℤ) (k a : ℕ) (hk : 2 ∣ k) :
    (cyclotomic k ℤ).eval (x ^ (2 ^ a)) =
      (cyclotomic (k * 2 ^ a) ℤ).eval x := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    have hke : 2 ∣ k * 2 ^ a := dvd_mul_of_dvd_left hk _
    rw [pow_succ' (2 : ℕ) a, pow_mul, ih (x ^ 2), ← expand_eval,
      cyclotomic_expand_eq_cyclotomic Nat.prime_two hke, mul_assoc, mul_comm (2 ^ a) 2]

theorem main : H1 → H2 → OMA.R_OeisA117545_conjecture_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨b, a, hb, hns, hpow⟩ := nonsquare_base n (by omega)
  cases a with
  | zero =>
    have hnb : n = b := by simpa using hpow
    rw [← hnb] at hns
    by_cases hminus : (n - 1).Prime
    · refine ⟨1, by decide, ?_⟩
      have hcast : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        norm_num
      simpa only [cyclotomic_one, eval_sub, eval_X, eval_one, hcast, Int.natAbs_natCast]
        using hminus
    by_cases hplus : (n + 1).Prime
    · refine ⟨2, by decide, ?_⟩
      have hcast : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by simp
      simpa only [cyclotomic_two, eval_add, eval_X, eval_one, hcast, Int.natAbs_natCast]
        using hplus
    obtain ⟨k, hk, hp⟩ := h1 n hn hns hminus hplus
    exact ⟨k, by omega, hp⟩
  | succ a =>
    obtain ⟨m, hm, hdvd, hp⟩ := h2 b (a + 1) hb hns (by omega) (hpow ▸ hn)
    obtain ⟨t, rfl⟩ := hdvd
    let k := 2 * t
    have hindex : 2 ^ (a + 1 + 1) * t = k * 2 ^ (a + 1) := by
      rw [pow_succ, show k = 2 * t from rfl]
      ac_rfl
    have hk : 0 < k := by
      rw [hindex] at hm
      exact Nat.pos_of_mul_pos_right hm
    refine ⟨k, hk, ?_⟩
    rw [hpow, Nat.cast_pow, eval_pow_two_pow (b : ℤ) k (a + 1) (dvd_mul_right 2 t), ← hindex]
    exact hp

end OMA.R_OeisA117545_conjecture_R1_H2_R1
