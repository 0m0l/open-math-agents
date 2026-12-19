import OMAStatements.S_arxiv_2112_11672
import Mathlib

namespace OMA.P_arxiv_2112_11672

open PowerSeries OMA.S_arxiv_2112_11672

theorem exp_deriv (L : PowerSeries ℂ) (hL : constantCoeff L = 0) :
    derivative ℂ (exponential L) = derivative ℂ L * exponential L := by
  unfold exponential
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hL), derivative_exp, mul_comm]

theorem exp_const (L : PowerSeries ℂ) (hL : constantCoeff L = 0) :
    constantCoeff (exponential L) = 1 := by
  unfold exponential
  have h1 : PowerSeries.exp ℂ = (PowerSeries.exp ℂ - C 1) + C 1 := by ring
  have hs := HasSubst.of_constantCoeff_zero' hL
  rw [h1, subst_add hs, map_add]
  have h2 : constantCoeff ((PowerSeries.exp ℂ - C 1).subst L) = 0 :=
    constantCoeff_subst_eq_zero hL _ (by simp [constantCoeff_exp])
  rw [h2, subst_C]
  simp

theorem exp_mul_neg (L : PowerSeries ℂ) (hL : constantCoeff L = 0) :
    exponential L * exponential (-L) = 1 := by
  have hL' : constantCoeff (-L) = 0 := by simp [hL]
  apply derivative.ext
  · rw [Derivation.leibniz, Derivation.map_one_eq_zero, exp_deriv L hL, exp_deriv (-L) hL']
    simp only [map_neg, smul_eq_mul]
    ring
  · rw [map_mul, exp_const L hL, exp_const (-L) hL']
    simp

theorem coeff_G (a b : ℂ) (F : PowerSeries ℂ) (n : ℕ) :
    coeff (n + 1) (F + C a * X * F + C b * X ^ 2 * derivative ℂ F) =
      coeff (n + 1) F + (a + b * n) * coeff n F := by
  rw [map_add, map_add, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul,
    coeff_X_pow_mul']
  rcases n with _ | k
  · rw [if_neg (by omega)]
    simp
  · rw [if_pos (by omega), show k + 1 + 1 - 2 = k by omega, coeff_derivative]
    push_cast
    ring

theorem coeff0_G (a b : ℂ) (F : PowerSeries ℂ) :
    coeff 0 (F + C a * X * F + C b * X ^ 2 * derivative ℂ F) = coeff 0 F := by
  simp [mul_assoc]

theorem G_iff (a b : ℂ) (F : PowerSeries ℂ) :
    F + C a * X * F + C b * X ^ 2 * derivative ℂ F = 1 ↔
      ∀ n : ℕ, coeff n F = (-1 : ℂ) ^ n * ∏ m ∈ Finset.range n, (a + b * (m : ℂ)) := by
  constructor
  · intro h n
    induction n with
    | zero =>
      have := coeff0_G a b F
      rw [h] at this
      simp at this ⊢
      rw [← this]
    | succ k ih =>
      have := coeff_G a b F k
      rw [h, coeff_one, if_neg (by omega)] at this
      rw [Finset.prod_range_succ, pow_succ]
      have e : coeff (k + 1) F = -((a + b * k) * coeff k F) := by linear_combination -this
      rw [e, ih]
      ring
  · intro h
    ext n
    rcases n with _ | k
    · rw [coeff0_G, h]
      simp
    · rw [coeff_G, h, h, coeff_one, if_neg (by omega), Finset.prod_range_succ, pow_succ]
      ring

theorem solution_main : type_of% @OMA.S_arxiv_2112_11672.main := by
  intro a b L hL
  have hL' : constantCoeff (-L) = 0 := by simp [hL]
  have hEF := exp_mul_neg L hL
  have hF' := exp_deriv (-L) hL'
  rw [← G_iff]
  set E := exponential L
  set F := exponential (-L)
  have key : F * (1 + C a * X - C b * X ^ 2 * derivative ℂ L) =
      F + C a * X * F + C b * X ^ 2 * derivative ℂ F := by
    rw [hF', map_neg]
    ring
  rw [← key]
  constructor
  · intro h
    rw [← h, mul_comm, hEF]
  · intro h
    calc E = E * (F * (1 + C a * X - C b * X ^ 2 * derivative ℂ L)) := by rw [h, mul_one]
      _ = (E * F) * (1 + C a * X - C b * X ^ 2 * derivative ℂ L) := by ring
      _ = _ := by rw [hEF, one_mul]

end OMA.P_arxiv_2112_11672

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11672.main :=
  OMA.P_arxiv_2112_11672.solution_main
