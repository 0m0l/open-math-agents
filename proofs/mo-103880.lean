import OMAStatements.S_mo_103880
import Mathlib.Tactic.Linarith

open scoped BigOperators
open OMA.S_mo_103880

theorem OMA.solution : type_of% @OMA.S_mo_103880.main := by
  intro n A hA cert i
  obtain ⟨w, hwi, hw, hi, hrest⟩ := cert i
  let B := A⁻¹
  let x (j : Fin n) := |B i j|
  let g (k : Fin n) := ∑ j, offDiagAbs A k j * w j
  have inv : B * A = 1 := Matrix.nonsing_inv_mul A hA
  have balance (j : Fin n) (hj : j ≠ i) : x j * |A j j| ≤ ∑ k, x k * offDiagAbs A k j := by
    have hz : (∑ k, B i k * A k j) = 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, Ne.symm hj] using
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) inv
    have hsplit := Finset.sum_erase_add Finset.univ (fun k => B i k * A k j) (Finset.mem_univ j)
    have hoff : (∑ k ∈ Finset.univ.erase j, B i k * A k j) = -(B i j * A j j) := by
      linarith
    have heq : (∑ k ∈ Finset.univ.erase j, x k * offDiagAbs A k j) =
        ∑ k, x k * offDiagAbs A k j := by
      rw [← Finset.sum_erase_add Finset.univ (fun k => x k * offDiagAbs A k j) (Finset.mem_univ j)]
      simp [offDiagAbs]
    calc
      x j * |A j j| = |∑ k ∈ Finset.univ.erase j, B i k * A k j| := by
        rw [hoff, abs_neg, abs_mul]
      _ ≤ ∑ k ∈ Finset.univ.erase j, |B i k * A k j| := Finset.abs_sum_le_sum_abs ..
      _ = ∑ k ∈ Finset.univ.erase j, x k * offDiagAbs A k j := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [abs_mul, offDiagAbs, if_neg (Finset.mem_erase.mp hk).1]
      _ = ∑ k, x k * offDiagAbs A k j := heq
  have upper : (∑ j, x j * (|A j j| * w j)) ≤ ∑ k, x k * g k := by
    calc
      (∑ j, x j * (|A j j| * w j)) ≤ ∑ j, (∑ k, x k * offDiagAbs A k j) * w j := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j = i
        · simp [hj, hwi]
        · rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (balance j hj) (hw j)
      _ = ∑ k, x k * g k := by
        simp only [g, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
  have lower (k : Fin n) :
      x k * g k + (if k = i then 0 else x k) ≤
        x k * (|A k k| * w k) + (if k = i then x k else 0) := by
    by_cases hk : k = i
    · subst k
      simpa [hwi] using mul_le_mul_of_nonneg_left hi (abs_nonneg (B i i))
    · have hp := mul_le_mul_of_nonneg_left (hrest k hk) (abs_nonneg (B i k))
      simpa [hk, x, mul_add, add_comm] using hp
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => lower k)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  have hoff : (∑ k, if k = i then 0 else x k) = ∑ j ∈ Finset.univ.erase i, x j := by
    calc
      (∑ k, if k = i then 0 else x k) = ∑ k ∈ Finset.univ.erase i, (if k = i then 0 else x k) := by
        rw [← Finset.sum_erase_add Finset.univ (fun k => if k = i then 0 else x k)
          (Finset.mem_univ i)]
        simp
      _ = ∑ j ∈ Finset.univ.erase i, x j := by
        apply Finset.sum_congr rfl
        intro k hk
        exact if_neg (Finset.mem_erase.mp hk).1
  rw [hoff] at hsum
  change (∑ j ∈ Finset.univ.erase i, x j) ≤ x i
  linarith
