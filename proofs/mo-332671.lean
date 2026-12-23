import OMAStatements.S_mo_332671
import Mathlib

namespace OMA.P_mo_332671

open scoped BigOperators
open OMA.S_mo_332671

private def differences (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℤ :=
  Matrix.of fun k i => (if k = i.castSucc then 1 else 0) - (if k = i.succ then 1 else 0)

private theorem form_eq_gram {n : ℕ} (x : Fin n → ℕ) :
    (differences n).transpose * differences n + Matrix.diagonal (fun i => (x i : ℤ) - 2) =
      form x := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, differences, Matrix.of_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [Matrix.diagonal_apply, form, Matrix.of_apply, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

private theorem prefix_differences {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    ∑ k ∈ Finset.Iic i.castSucc, (differences n * A) k j = A i j := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [differences, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Iic, Fin.le_def, Fin.val_castSucc,
    Fin.val_succ]
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ k : Fin n, if k = i then A k j else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k = i
      · subst k
        simp
      · have hval : k.val ≠ i.val := fun heq => h (Fin.ext heq)
        split_ifs <;> omega
    _ = _ := by simp

private theorem abs_le_sq (a : ℤ) : |a| ≤ a ^ 2 := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha]
    by_cases hz : a = 0
    · simp [hz]
    · nlinarith [mul_nonneg ha (show 0 ≤ a - 1 by omega)]
  · rw [abs_of_neg (lt_of_not_ge ha)]
    nlinarith [mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -a - 1 by omega)]

private theorem difference_energy_le {n : ℕ} (x : Fin n → ℕ) (hx : ∀ i, 2 ≤ x i)
    (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    ∑ k, ((differences n * A) k j) ^ 2 ≤ (A.transpose * form x * A) j j := by
  rw [← form_eq_gram x, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  have hgram : A.transpose * ((differences n).transpose * differences n) * A =
      (differences n * A).transpose * (differences n * A) := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hgram]
  have hsum : ((differences n * A).transpose * (differences n * A)) j j =
      ∑ k, ((differences n * A) k j) ^ 2 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, pow_two]
  rw [hsum]
  refine le_add_of_nonneg_right ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, mul_right_comm]
  exact mul_nonneg (mul_self_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hx i))

private theorem entry_bound {n : ℕ} (x : Fin n → ℕ) (hx : ∀ i, 2 ≤ x i)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.transpose * form x * A = form x)
    (i j : Fin n) : |A i j| ≤ (x j : ℤ) := by
  calc
    |A i j| = |∑ k ∈ Finset.Iic i.castSucc, (differences n * A) k j| := by
      rw [prefix_differences]
    _ ≤ ∑ k ∈ Finset.Iic i.castSucc, |(differences n * A) k j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Iic i.castSucc, ((differences n * A) k j) ^ 2 :=
      Finset.sum_le_sum fun k _ => abs_le_sq _
    _ ≤ ∑ k, ((differences n * A) k j) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => sq_nonneg _)
    _ ≤ (A.transpose * form x * A) j j := difference_energy_le x hx A j
    _ = (x j : ℤ) := by rw [hA]; simp [form]

theorem solutions_spec {n : ℕ} (x : Fin n → ℕ) (hx : ∀ i, 2 ≤ x i)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    A ∈ solutions x ↔ A.transpose * form x * A = form x := by
  rw [solutions, Finset.mem_filter]
  refine ⟨And.right, fun hA => ⟨?_, hA⟩⟩
  have hb (i j : Fin n) := abs_le.mp (entry_bound x hx A hA i j)
  let B (i j : Fin n) : Fin (2 * x j + 1) := ⟨(A i j + (x j : ℤ)).toNat, by
    have h := hb i j
    omega⟩
  apply Finset.mem_image.mpr
  refine ⟨B, Finset.mem_univ _, ?_⟩
  ext i j
  change ((A i j + (x j : ℤ)).toNat : ℤ) - (x j : ℤ) = A i j
  have h := hb i j
  omega

end OMA.P_mo_332671

theorem OMA.solution : type_of% @OMA.S_mo_332671.main := by
  intro n x hx _ A
  exact OMA.P_mo_332671.solutions_spec x hx A
