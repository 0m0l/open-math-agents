import OMAReductions.R_oeis_a113917_R1_H2_R1_H3_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A113917
Use divisibility for a trailing zero, and a relative error below
1/b in one-sided power approximation for a leading 10.
-/
namespace OMA.R_oeis_a113917_R1_H2_R1_H3_R1_H1_R1
open OMA.S_oeis_a113917
open Relation

def H1 : Prop :=
  ∀ b : ℕ, 9 ≤ b → (∀ k : ℕ, b ≠ 2^k) →
    ∀ s : ℕ, 2 ≤ s → ReflTransGen (ZeroSplit b) 2 s →
      (∀ m : ℕ, ¬ b ∣ s^m) → ∃ k j : ℕ,
        b^(j+1) ≤ s^(2^(k+1)) ∧ s^(2^(k+1)) < b^(j+1)+b^j

def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ j n : ℕ,
    b^(j+1) ≤ n → n < b^(j+1)+b^j → 0 ∈ Nat.digits b n

lemma leading : H2 := by
  intro b hb j
  induction j with
  | zero =>
    intro n l h
    simp only [Nat.zero_add,pow_one,pow_zero] at l h
    have : n = b := by omega
    subst n
    rw [Nat.digits_eq_cons_digits_div (b := b) (n := b) (by omega) (by omega), Nat.mod_self]
    exact List.mem_cons_self
  | succ j ih =>
    intro n l h
    have bp : 0 < b := by omega
    rw [Nat.digits_eq_cons_digits_div (b := b) (n := n) (by omega)
      (ne_of_gt (lt_of_lt_of_le (by positivity) l))]
    apply List.mem_cons_of_mem
    apply ih
    · rw [Nat.le_div_iff_mul_le bp, ← pow_succ]
      exact l
    rw [Nat.div_lt_iff_lt_mul bp, add_mul, ← pow_succ, ← pow_succ]
    exact h

theorem main : H1 → H2 → OMA.R_oeis_a113917_R1_H2_R1_H3_R1.H1 := by
  intro approx digit b hb h s hs r
  by_cases u : ∀ m : ℕ, ¬ b ∣ s^m
  · obtain ⟨k,j,l,g⟩ := approx b hb h s hs r u
    exact ⟨k,digit b (by omega) j _ l g⟩
  push Not at u
  obtain ⟨m,hm⟩ := u
  have e : m ≤ 2^(m+1) := by have := Nat.lt_two_pow_self (n := m+1); omega
  have dv := dvd_trans hm (pow_dvd_pow s e)
  have sp : 0 < s := by omega
  refine ⟨m,?_⟩
  rw [Nat.digits_eq_cons_digits_div (b := b) (n := s^(2^(m+1))) (by omega) (by positivity),Nat.mod_eq_zero_of_dvd dv]
  exact List.mem_cons_self

end OMA.R_oeis_a113917_R1_H2_R1_H3_R1_H1_R1
