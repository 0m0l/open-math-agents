import OMAStatements.S_oeis_a267529
import Mathlib

open OMA.S_oeis_a267529 PowerSeries

theorem OMA.a267529_rule : ∀ l c r : Bool,
    ruleOut 141 l c r = ((l && c && r) || (!l && (c || !r))) := by decide

theorem OMA.a267529_pat (t : ℕ) (i : ℤ) : cell 141 (t + 1) i ↔
    ¬((-(t + 1 : ℤ) ≤ i ∧ i ≤ 1 ∧ i % 2 = 1) ∨ ((i = -(t + 1 : ℤ) ∨ i = -t) ∧ i ≤ -2)) := by
  induction t generalizing i with
  | zero => simp [cell, OMA.a267529_rule]; omega
  | succ t ih => rw [cell]; simp [OMA.a267529_rule, ih, Bool.eq_false_iff]; omega

theorem OMA.a267529_step (s : ℕ) : onCount 141 (s + 2) =
    onCount 141 (s + 1) + (if s % 2 = 0 ∧ 2 ≤ s then 1 else 0) + 1 := by
  rw [onCount, show 2 * (s + 2) + 1 = 2 * (s + 1) + 1 + 1 + 1 by ring, Finset.sum_range_succ,
    Finset.sum_range_succ', onCount]
  have (j) (_ : j ∈ Finset.range (2 * (s + 1) + 1)) :
      (if cell 141 (s + 2) (((j + 1 : ℕ) : ℤ) - (s + 2 : ℕ)) then 1 else 0) =
      (if cell 141 (s + 1) ((j : ℤ) - (s + 1 : ℕ)) then 1 else 0) +
        if j = 1 then (if s % 2 = 0 ∧ 2 ≤ s then 1 else 0) else 0 := by
    simp only [OMA.a267529_pat]; split_ifs <;> omega
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [OMA.a267529_pat, Finset.mem_range]
  split_ifs <;> omega

theorem OMA.a267529_rec (m : ℕ) : a (m + 5) = 2 * a (m + 4) - 2 * a (m + 2) + a (m + 1) := by
  simp only [a, Finset.sum_range_succ, OMA.a267529_step]
  push_cast [and_true]
  split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a267529.main := by
  have h : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 4 ∧ a 3 = 7 ∧ a 4 = 12 := by decide +kernel
  have r (n) (hn : 5 ≤ n) : (a n : ℚ) = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [OMA.a267529_rec]
  refine ⟨r, ?_⟩
  rw [show ∀ p : ℚ⟦X⟧, p * ((1 - X) ^ 3 * (1 + X)) =
    p - 2 * (p * X ^ 1) + 2 * (p * X ^ 3) - p * X ^ 4 by intro; ring]
  ext n
  simp only [map_add, map_sub, two_mul, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow]
  match n with
  | 0 | 1 | 2 | 3 | 4 => norm_num [h]
  | n + 5 => simp [OMA.a267529_rec]; ring
