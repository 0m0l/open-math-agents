import OMAStatements.S_oeis_a054117

namespace OMA.S_oeis_a054117

open Finset

lemma double_sum (f : ℕ → ℕ) (h : ℕ) :
    ∑ k ∈ range (h + 1), ∑ j ∈ range (k + 1), f j = ∑ j ∈ range (h + 1), (h + 1 - j) * f j := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun j => (h + 1 + 1 - j) * f j), sum_range_succ f, ← add_assoc, ← sum_add_distrib]
    simp only [Nat.add_sub_cancel_left, one_mul]
    congr 1
    exact sum_congr rfl fun j hj => by rw [show h + 1 + 1 - j = h + 1 - j + 1 by simp at hj; omega]; ring

lemma L (h : ℕ) : ∑ j ∈ range (h + 1), (h + 1 - j) * (h - j + 1).factorial + 1 = (h + 1 + 1).factorial := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ', Nat.factorial_succ (h + 1 + 1)]
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    nlinarith [ih]

lemma r_eq (h : ℕ) : r h = (h + 1).factorial := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    rcases h with _ | h
    · simp [r]
    rw [r, add_comm, ← L, ← double_sum (fun j => (h - j + 1).factorial)]
    simp (disch := omega) only [ih]

lemma a_diff (n : ℕ) (hn : 4 ≤ n) : a n = a (n - 1) + (n.factorial : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [a, T, Nat.reduceSubDiff, show m + 2 ≠ 0 by omega, show m + 1 ≠ 0 by omega, if_false,
    ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel, r_eq]
  rw [sum_range_succ']
  norm_cast
  congr 1
  exact sum_congr rfl fun i _ => by congr 2; omega

end OMA.S_oeis_a054117

theorem OMA.solution : type_of% @OMA.S_oeis_a054117.main := fun n hn => by
  rw [OMA.S_oeis_a054117.a_diff n (by omega), OMA.S_oeis_a054117.a_diff (n - 1) (by omega),
    show n - 1 - 1 = n - 2 by omega, ← Nat.mul_factorial_pred (by omega : n ≠ 0)]
  push_cast
  ring
