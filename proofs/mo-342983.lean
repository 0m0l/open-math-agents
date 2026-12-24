import OMAStatements.S_mo_342983
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic

open OMA.S_mo_342983

namespace OMA.P_mo_342983

open Finset

def factor (q : ℚ) (i : ℕ) : ℚ := 1 - q ^ (-(i : ℤ))

lemma normalized_product (q : ℚ) (hq : q ≠ 0) (m : ℕ) :
    (∏ i : Fin m, (q ^ m - q ^ (i : ℕ)) / q ^ m) =
      ∏ i ∈ Icc 1 m, factor q i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have htail :
        (∏ i : Fin m, (q ^ (m + 1) - q ^ (i.succ : ℕ)) / q ^ (m + 1)) =
          ∏ i : Fin m, (q ^ m - q ^ (i : ℕ)) / q ^ m := by
      apply prod_congr rfl
      intro i _
      simp only [Fin.val_succ, pow_succ]
      field_simp [hq, pow_ne_zero m hq] <;> ring
    have hhead : (q ^ (m + 1) - 1) / q ^ (m + 1) = factor q (m + 1) := by
      rw [factor, zpow_neg, zpow_natCast, sub_div, div_self (pow_ne_zero _ hq), one_div]
    simp only [Fin.val_zero, pow_zero]
    rw [htail, hhead, ih, mul_comm]

lemma shifted_product (q : ℚ) (m : ℕ) :
    (∏ i ∈ Icc 2 (m + 1), (1 - q ^ (1 - (i : ℤ)))) =
      ∏ i ∈ Icc 1 m, factor q i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega : 2 ≤ (m + 1) + 1),
      prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    have he : 1 - (((m + 1) + 1 : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) := by omega
    rw [he, factor]

end OMA.P_mo_342983

open OMA.P_mo_342983 Finset

theorem OMA.solution : type_of% @OMA.S_mo_342983.main := by
  intro F _ _
  let q : ℚ := Fintype.card F
  let g (m : ℕ) : ℚ := Nat.card (Matrix.GeneralLinearGroup (Fin m) F)
  let p (m : ℕ) : ℚ := ∏ i ∈ Icc 1 m, factor q i
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have hqpos : 1 < q := by
    change (1 : ℚ) < (Fintype.card F : ℚ)
    exact_mod_cast hcard
  have hq : q ≠ 0 := by linarith
  have hprob (m : ℕ) : g m / q ^ (m ^ 2) = p m := by
    change (↑(Nat.card (Matrix.GeneralLinearGroup (Fin m) F)) : ℚ) / q ^ (m ^ 2) = p m
    rw [Matrix.card_GL_field m, Nat.cast_prod]
    have hcast : ∀ i : Fin m,
        (↑(Fintype.card F ^ m - Fintype.card F ^ (i : ℕ)) : ℚ) = q ^ m - q ^ (i : ℕ) := by
      intro i
      rw [Nat.cast_sub (pow_right_mono₀ (by omega : 1 ≤ Fintype.card F) i.isLt.le)]
      simp only [Nat.cast_pow]
      rfl
    simp_rw [hcast]
    have hden : (∏ _ : Fin m, q ^ m) = q ^ (m ^ 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_two m, pow_mul]
    rw [← hden, ← Finset.prod_div_distrib]
    exact normalized_product q hq m
  refine ⟨fun m => Matrix.card_GL_field m, hprob, ?_⟩
  · intro n hn
    have hg (m : ℕ) : g m = q ^ (m ^ 2) * p m := by
      rw [mul_comm, ← hprob m, div_mul_cancel₀ _ (pow_ne_zero _ hq)]
    change q ^ (1 - (n : ℤ) ^ 2) / (q - 1) *
        (∏ i ∈ Icc 2 n, (factor q i * (1 - q ^ (1 - (i : ℤ))))⁻¹) =
      q ^ ((n - 1) ^ 2) / (g (n - 1) * g n)
    have hshift : (∏ i ∈ Icc 2 n, (1 - q ^ (1 - (i : ℤ)))) = p (n - 1) := by
      have he : n - 1 + 1 = n := by omega
      simpa only [he] using shifted_product q (n - 1)
    have hsplit : p n = factor q 1 * ∏ i ∈ Icc 2 n, factor q i := by
      change (∏ i ∈ Icc 1 n, factor q i) = _
      have he : insert 1 (Icc 2 n) = Icc 1 n := insert_Icc_succ_left_eq_Icc hn
      rw [← he, prod_insert (by simp)]
    have hone : factor q 1 = (q - 1) / q := by
      simp only [factor, Nat.cast_one, zpow_neg, zpow_one]
      field_simp [hq]
    have hz : q ^ (1 - (n : ℤ) ^ 2) = q / q ^ (n ^ 2) := by
      rw [zpow_sub₀ hq, zpow_one, ← Nat.cast_pow, zpow_natCast]
    have hpref : q ^ (1 - (n : ℤ) ^ 2) / (q - 1) =
        (q ^ (n ^ 2) * factor q 1)⁻¹ := by
      rw [hz, hone, mul_inv_rev, inv_div, div_div, div_eq_mul_inv]
      rw [mul_inv_rev, div_eq_mul_inv]
      ring
    rw [hpref, prod_inv_distrib, prod_mul_distrib, hshift, hg (n - 1), hg n]
    conv_rhs =>
      rw [show q ^ ((n - 1) ^ 2) * p (n - 1) * (q ^ (n ^ 2) * p n) =
        q ^ ((n - 1) ^ 2) * (q ^ (n ^ 2) * p n * p (n - 1)) by ring,
        div_mul_cancel_left₀ (pow_ne_zero _ hq), hsplit]
    rw [← mul_inv_rev]
    congr 1
    ring
