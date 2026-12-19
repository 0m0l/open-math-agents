import OMAStatements.S_mo_434018
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434018.main := by
  intro N hN
  have h1 : ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
    rw [show Finset.Icc 1 N = Finset.Ioc 0 N by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_Ioc]
        omega,
      ← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum, ArithmeticFunction.moebius_mul_coe_zeta]
    have h1N : 1 ∈ Finset.Ioc 0 N := Finset.mem_Ioc.2 ⟨by norm_num, hN⟩
    simp [ArithmeticFunction.one_apply, h1N]
  refine ⟨h1, ?_⟩
  set fr : ℕ → ℝ := fun n => (N : ℝ) / n - ((N / n : ℕ) : ℝ) with hfr_def
  have hfl : ∀ n : ℕ, 0 ≤ fr n ∧ fr n < 1 := by
    intro n
    have hx : (0:ℝ) ≤ (N : ℝ) / n := by positivity
    have e : ((N / n : ℕ) : ℝ) = (⌊(N : ℝ) / n⌋₊ : ℝ) := by rw [Nat.floor_div_eq_div]
    simp only [hfr_def, e]
    exact ⟨sub_nonneg.2 (Nat.floor_le hx), by linarith [Nat.lt_floor_add_one ((N : ℝ) / n)]⟩
  have hN0 : fr N = 0 := by
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [hfr_def, Nat.div_self (by omega : 0 < N), div_self this, Nat.cast_one, sub_self]
  have hkey : (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) =
      1 + ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * fr n := by
    have h1R : ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
      rw [← Int.cast_one (R := ℝ), ← h1, Int.cast_sum]
      simp only [Int.cast_mul, Int.cast_natCast]
    rw [← h1R, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hfr_def]
    ring
  have hbound : |∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * fr n| ≤ N - 1 := by
    have hmem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨hN, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem, hN0, mul_zero, zero_add]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hc : (((Finset.Icc 1 N).erase N).card : ℝ) = N - 1 := by
      rw [Finset.card_erase_of_mem hmem, Nat.card_Icc, show N + 1 - 1 - 1 = N - 1 by omega,
        Nat.cast_sub hN, Nat.cast_one]
    rw [← hc]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun n _ => ?_).trans (by simp)
    rw [abs_mul]
    have hμ : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    rw [abs_of_nonneg (hfl n).1]
    nlinarith [abs_nonneg ((ArithmeticFunction.moebius n : ℤ) : ℝ), (hfl n).1, (hfl n).2]
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hT := abs_le.1 hbound
  rw [abs_le]
  constructor
  · by_contra hc
    have := mul_lt_mul_of_pos_left (lt_of_not_ge hc) hNpos
    linarith
  · by_contra hc
    have := mul_lt_mul_of_pos_left (lt_of_not_ge hc) hNpos
    linarith
