import OMAStatements.S_mo_401389
import Mathlib

namespace OMA.P_mo_401389
open OMA.S_mo_401389

theorem rec' (n : ℕ) (x : ℝ) :
    hermite (n + 1) x = 2 * x * hermite n x - 2 * (n : ℝ) * hermite (n - 1) x := by
  cases n with
  | zero => simp [hermite]
  | succ m =>
    simp only [hermite, Nat.add_sub_cancel]

theorem step (n : ℕ) (x y : ℝ) :
    boundary (n + 1) x y = boundary n x y +
      hermite (n + 1) x * hermite (n + 1) y / (2 ^ (n + 1) * (n + 1).factorial) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold boundary
  split_ifs with h
  · subst h
    rw [Nat.add_sub_cancel, rec' (n + 1) x, Nat.factorial_succ]
    rw [Nat.add_sub_cancel] at *
    rw [rec' n x]
    push_cast
    field_simp
    ring
  · have hxy : x - y ≠ 0 := sub_ne_zero.mpr h
    rw [rec' (n + 1) x, rec' (n + 1) y, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem base (x y : ℝ) : boundary 0 x y = 1 := by
  unfold boundary
  split_ifs with h
  · simp [hermite]
  · have hxy : x - y ≠ 0 := sub_ne_zero.mpr h
    simp [hermite]
    field_simp

end OMA.P_mo_401389

open OMA.S_mo_401389 OMA.P_mo_401389 in
theorem OMA.solution : type_of% @OMA.S_mo_401389.main := by
  intro N x y t
  induction N with
  | zero => simp [base, hermite]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, step]
    ring
