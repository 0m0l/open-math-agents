import OMAReductions.R_oeis_a282349_R1
import Mathlib

/-!
# Seven octahedral numbers up to 250

First proof: @faddat. Statement: @Evyrrun. Reduction: @gblacher2.
Source: https://oeis.org/A282349

Bit n represents a sum n. Shifting by an octahedral number adds one summand,
and taking the union of these shifts keeps all choices, including zero.
-/

namespace OMA.P_oeis_a282349_R1_H1

open OMA.S_oeis_a282349

def extend (b : ℕ) : ℕ → ℕ
  | 0 => b
  | k + 1 => extend b k ||| (b <<< octahedral (k + 1))

def sums : ℕ → ℕ
  | 0 => 1
  | r + 1 => extend (sums r) 7

lemma split_sum {b n : ℕ} (k : ℕ) (h : (extend b k).testBit n = true) :
    ∃ i m, b.testBit m = true ∧ n = octahedral i + m := by
  induction k with
  | zero => exact ⟨0, n, h, (Nat.zero_add n).symm⟩
  | succ k ih =>
    rw [extend, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨k + 1, _, h.2, (Nat.add_sub_of_le h.1).symm⟩

lemma sound {r n : ℕ} (h : (sums r).testBit n = true) :
    ∃ k : Fin r → ℕ, n = ∑ i, octahedral (k i) := by
  induction r generalizing n with
  | zero =>
    rw [sums, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨Fin.elim0, by simp [h]⟩
  | succ r ih =>
    obtain ⟨a, m, hm, e⟩ := split_sum (b := sums r) 7 h
    obtain ⟨k, hk⟩ := ih hm
    refine ⟨Fin.cons a k, ?_⟩
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← hk] using e

end OMA.P_oeis_a282349_R1_H1

open OMA.P_oeis_a282349_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a282349_R1.H1 := by
  intro n hn
  have cover : sums 7 &&& (2 ^ 251 - 1) = 2 ^ 251 - 1 := by decide +kernel
  have hit := congrArg (fun b : ℕ => b.testBit n) cover
  have lt : n < 251 := Nat.lt_succ_of_le hn
  apply sound
  simpa only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true lt,
    Bool.and_true] using hit
