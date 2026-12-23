-- Credit: @MBimrose
import OMAReductions.R_oeis_a402036_R1_H2_R1

/-!
# Parity reduction of the residual A402036 core

For odd `n`, pairing a divisor `d` with `n / d` shows that the sum of divisors
is odd exactly when `n` is a square.  Since `chowla n = σ 1 n - n - 1`, an odd
non-square `n` therefore has `Even (chowla n)`.  The open core consequently
splits into the even case and the residual odd-square case.

This file proves the parity law and the odd-non-square case outright; the two
hypotheses below are the even case and the non-descending odd-square case.
-/

namespace OMA.R_oeis_a402036_R1_H2_R1_H2_R1

open OMA.S_oeis_a402036
open scoped BigOperators ArithmeticFunction.sigma

/-- H1: the even case of A402036. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n →
    ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n

/-- H2: the residual non-descending odd-square case. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → IsSquare n → n ≤ chowla n →
    ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n

/-- Pairing divisors `d` and `n / d` in `ZMod 2` proves that an odd non-square
has even Chowla value.  The involution has a fixed point exactly when `n` is a
square. -/
theorem chowla_even_of_odd_not_square {n : ℕ} (hn : Odd n) (hs : ¬ IsSquare n) :
    Even (chowla n) := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  unfold chowla
  simp only [Nat.cast_sum]
  apply Finset.sum_involution (g := fun d _ => n / d)
  · intro d hd
    have hd' := Finset.mem_filter.mp hd
    have hdvd : d ∣ n := (Nat.mem_properDivisors.mp hd'.1).1
    have hodd_d : Odd d := hn.of_dvd_nat hdvd
    have hodd_q : Odd (n / d) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
    rw [hodd_d.natCast_zmod_two, hodd_q.natCast_zmod_two]
    decide
  · intro d hd _hdzero hfix
    apply hs
    have hd' := Finset.mem_filter.mp hd
    have hdvd : d ∣ n := (Nat.mem_properDivisors.mp hd'.1).1
    have hn' : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    rw [hfix] at hn'
    exact ⟨d, by simpa [pow_two] using hn'.symm⟩
  · intro d hd
    have hd' := Finset.mem_filter.mp hd
    have hmem := Nat.mem_properDivisors.mp hd'.1
    have hdvd : d ∣ n := hmem.1
    have hdlt : d < n := hmem.2
    have hd1 : 1 < d := hd'.2
    have hnpos : 0 < n := by omega
    have hdpos : 0 < d := by omega
    have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hnpos hdvd) hdpos
    have hq1 : 1 < n / d := by
      by_contra h
      have hqeq : n / d = 1 := by omega
      have hn' : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      rw [hqeq, mul_one] at hn'
      omega
    exact Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd hdvd, Nat.div_lt_self hnpos hd1⟩, hq1⟩
  · intro d hd
    have hd' := Finset.mem_filter.mp hd
    have hdvd : d ∣ n := (Nat.mem_properDivisors.mp hd'.1).1
    have hn0 : n ≠ 0 := by
      intro h
      subst h
      simp at hn
    exact Nat.div_div_self hdvd hn0

/-- The parity/square split of the open core. -/
theorem main : H1 → H2 → OMA.R_oeis_a402036_R1_H2_R1.H2 := by
  intro hEven hOddSq
  let Per : ℕ → Prop := fun n =>
    ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n
  let Exc : ℕ → Prop := fun n =>
    ∃ p k, p.Prime ∧ 3 ≤ p ∧ k.Prime ∧ 3 ≤ k ∧ p + 2 ≤ 2 * k ∧
      2 * σ 1 (p + 2) ≤ 3 * (p + 1) ∧ n = p * 2 ^ k
  change ∀ n : ℕ, 0 < n → n ≤ chowla n → ¬ Exc n → Per n
  intro n hn hle _he
  by_cases hpar : Even n
  · exact hEven n hn hpar
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hpar
    by_cases hs : IsSquare n
    · exact hOddSq n hn hodd hs hle
    · have heven : Even (chowla n) := chowla_even_of_odd_not_square hodd hs
      have hpos : 0 < chowla n := lt_of_lt_of_le hn hle
      obtain ⟨i, p, hp, heq⟩ := hEven (chowla n) hpos heven
      refine ⟨i + 1, p, hp, ?_⟩
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply] at heq
      simpa only [Nat.succ_eq_add_one, show i + 1 + p = i + p + 1 by omega] using heq

end OMA.R_oeis_a402036_R1_H2_R1_H2_R1
