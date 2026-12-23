import OMAStatements.S_mo_412889
import Mathlib

open OMA.S_mo_412889

private lemma orth {G : Type*} [AddCommGroup G] [Fintype G] (a b : AddChar G ℂ) [Decidable (a = b)] : (∑ g, a (-g) * b g) = if a = b then (Fintype.card G : ℂ) else 0 := by
  classical
  change (∑ g, (a⁻¹ * b) g) = _
  rw [AddChar.sum_eq_ite]
  have e : a⁻¹ * b = 0 ↔ a = b := inv_mul_eq_one
  split_ifs <;> simp_all

private lemma transSum {G : Type*} [AddCommGroup G] [Fintype G] (X : G → ℂ) (b : AddChar G ℂ) : (∑ g, tau g X * b g) = Complex.exp (∑ s, b s * X s) := by
  classical
  unfold tau
  simp_rw [mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  conv_lhs => enter [2, 2, a, 2, g]; rw [mul_right_comm]
  simp_rw [← Finset.sum_mul, orth]
  simp [ite_mul, Fintype.card_ne_zero]

theorem OMA.solution : type_of% @OMA.S_mo_412889.main := by
  intro G _ _ X h
  classical
  conv_lhs => enter [2, g, 2]; unfold tau
  simp_rw [neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  conv_lhs => enter [2, g]; rw [mul_left_comm, Finset.mul_sum]
  rw [← Finset.mul_sum, Finset.sum_comm]
  conv_rhs => unfold tau
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  conv_lhs => enter [2, g]; rw [← mul_assoc, ← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.sum_mul, transSum, mul_comm _ (b (-h)), mul_assoc, ← Complex.exp_add, ← Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intros
  ring
