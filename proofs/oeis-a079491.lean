import OMAStatements.S_oeis_a079491
import Mathlib

open Nat Finset Int
namespace OMA.Helpers

def S79491 (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), choose n k * 2 ^ (k * (n - k) + choose k 2)

theorem choose_two_add (j m : ℕ) :
    choose (j + m) 2 = choose j 2 + choose m 2 + j * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, choose_succ_succ', ih, choose_succ_succ' m 1]
    simp
    ring

theorem key79491 (n : ℕ) :
    OMA.S_oeis_a079491.ratSum n * 2 ^ (choose n 2) = (S79491 n : ℚ) := by
  unfold OMA.S_oeis_a079491.ratSum S79491
  rw [sum_mul]
  push_cast
  rw [← sum_range_reflect (fun k => (choose n k : ℚ) * 2 ^ (k * (n - k) + choose k 2))]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simp at hk; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
  have h1 : k + m + 1 - 1 - k = m := by omega
  have h2 : k + m - m = k := by omega
  rw [h1, h2, ← choose_two_right, choose_two_add, choose_symm_add]
  rw [pow_add, pow_add]
  field_simp
  ring

theorem odd79491 (n : ℕ) (hn : 2 ≤ n) : Odd (S79491 n) := by
  unfold S79491
  rw [sum_range_succ']
  simp only [choose_zero_right, zero_mul, choose_zero_succ, add_zero, pow_zero,
    mul_one]
  apply Even.add_one
  apply even_sum
  intro k hk
  have hk' : k < n := by simpa using hk
  have hne : (k + 1) * (n - (k + 1)) + choose (k + 1) 2 ≠ 0 := by
    intro h
    have ha : (k + 1) * (n - (k + 1)) = 0 := by omega
    have hb : choose (k + 1) 2 = 0 := by omega
    rw [choose_eq_zero_iff] at hb
    rcases Nat.mul_eq_zero.mp ha with h3 | h3 <;> omega
  apply Even.mul_left
  obtain ⟨e, he⟩ := exists_eq_succ_of_ne_zero hne
  rw [he, pow_succ]
  exact Even.mul_left even_two _

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a079491.main := by
  intro n
  have hpos : (0 : ℚ) < 2 ^ (choose n 2) := by positivity
  have hr : OMA.S_oeis_a079491.ratSum n = ((S79491 n : ℤ) : ℚ) / ((2 ^ (choose n 2) : ℤ) : ℚ) := by
    push_cast
    rw [eq_div_iff hpos.ne', ← key79491]
  rw [hr, Rat.num_div_eq_of_coprime]
  · rfl
  · positivity
  · simp only [natAbs_natCast, natAbs_pow]
    rcases lt_or_ge n 2 with h | h
    · have : choose n 2 = 0 := choose_eq_zero_iff.mpr h
      rw [this]; simp
    · exact Coprime.pow_right _ ((coprime_two_right).mpr (odd79491 n h))
