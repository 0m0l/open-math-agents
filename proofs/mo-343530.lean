import OMAStatements.S_mo_343530
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped ContDiff
open Polynomial OMA.S_mo_343530

namespace OMA.MO343530

private theorem one_le_weight (x : ℝ) : 1 ≤ weight x := le_max_left _ _

private theorem weight_pos (x : ℝ) : 0 < weight x :=
  (show (0 : ℝ) < 1 by norm_num).trans_le (one_le_weight x)

private theorem gaussian_le_one (x : ℝ) : gaussian x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private theorem gaussian_pos (x : ℝ) : 0 < gaussian x := Real.exp_pos _

private theorem gaussian_smooth : ContDiff ℝ ∞ gaussian := by
  unfold gaussian
  fun_prop

private theorem weight_gaussian_bound (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, weight x ^ a * gaussian x ≤ C := by
  obtain ⟨n, hn⟩ := exists_nat_ge (a / 2)
  let D : ℝ := (2 : ℝ) ^ n * (n.factorial : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨max 1 D, (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _), ?_⟩
  intro x
  by_cases hx : |x| ≤ 1
  · simp only [weight, max_eq_left hx, Real.one_rpow, one_mul]
    exact (gaussian_le_one x).trans (le_max_left _ _)
  · have ha : a ≤ ((2 * n : ℕ) : ℝ) := by push_cast; linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (one_le_weight x) ha
    rw [Real.rpow_natCast] at hpow
    have hsplit : weight x ^ (2 * n) = (2 : ℝ) ^ n * (x ^ 2 / 2) ^ n := by
      rw [weight, max_eq_right (le_of_not_ge hx), pow_mul, sq_abs, ← mul_pow]
      congr 1
      ring
    have hs0 : (x ^ 2 / 2) ^ n / (n.factorial : ℝ) ≤ Real.exp (x ^ 2 / 2) := by
      apply Real.pow_div_factorial_le_exp
      positivity
    have hs : (x ^ 2 / 2) ^ n ≤ Real.exp (x ^ 2 / 2) * (n.factorial : ℝ) :=
      (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp hs0
    have hw : weight x ^ (2 * n) ≤ D * Real.exp (x ^ 2 / 2) := by
      rw [hsplit]
      calc
        _ ≤ (2 : ℝ) ^ n * (Real.exp (x ^ 2 / 2) * (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
        _ = _ := by dsimp [D]; ring
    calc
      _ ≤ weight x ^ (2 * n) * gaussian x := mul_le_mul_of_nonneg_right hpow (gaussian_pos x).le
      _ ≤ (D * Real.exp (x ^ 2 / 2)) * gaussian x :=
        mul_le_mul_of_nonneg_right hw (gaussian_pos x).le
      _ = D := by
        rw [mul_assoc, gaussian, ← Real.exp_add]
        simp
      _ ≤ _ := le_max_right _ _

private theorem polynomial_weight (p : ℝ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |p.eval x| ≤ C * weight x ^ p.natDegree := by
  classical
  refine ⟨∑ i ∈ p.support, |p.coeff i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro x
  rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 |x|) i).trans
    (pow_le_pow_right₀ (one_le_weight x) (Polynomial.le_natDegree_of_mem_supp i hi))

theorem derivative_weighted_bound (j : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, weight x ^ s * |iteratedDeriv j gaussian x| ≤ C := by
  let p : ℝ[X] := (Polynomial.hermite j).map (Int.castRingHom ℝ)
  obtain ⟨C, hC, hpoly⟩ := polynomial_weight p
  obtain ⟨D, hD, hgauss⟩ := weight_gaussian_bound (s + p.natDegree)
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  intro x
  rw [iteratedDeriv_eq_iterate]
  change weight x ^ s * |deriv^[j] (fun y => Real.exp (-(y ^ 2 / 2))) x| ≤ C * D
  rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
  have hpe : Polynomial.aeval x (Polynomial.hermite j) = p.eval x := by
    simp [p, Polynomial.aeval_def, Polynomial.eval_map]
  rw [hpe, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (Real.exp_pos (-(x ^ 2 / 2)))]
  calc
    _ ≤ weight x ^ s * ((C * weight x ^ p.natDegree) * gaussian x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpoly x) (gaussian_pos x).le)
        (Real.rpow_nonneg (weight_pos x).le _)
    _ = C * (weight x ^ (s + p.natDegree) * gaussian x) := by
      rw [Real.rpow_add (weight_pos x), Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hgauss x) hC

theorem scaled_gaussian_order (c m : ℝ) :
    MultiplierOrder m (fun ξ => c * gaussian ξ) := by
  refine ⟨contDiff_const.mul gaussian_smooth, ?_⟩
  intro j
  obtain ⟨C, hC, hbound⟩ := derivative_weighted_bound j (-(m - j))
  refine ⟨|c| * C, mul_nonneg (abs_nonneg _) hC, ?_⟩
  intro x
  rw [iteratedDeriv_const_mul_field, abs_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := hbound x
  rw [Real.rpow_neg (weight_pos x).le, inv_mul_eq_div] at h
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (weight_pos x) _)).mp h

theorem gaussian_zero_principal_symbol (c m : ℝ) :
    PrincipalRepresentative m (fun ξ => c * gaussian ξ) (fun _ => 0) := by
  refine ⟨scaled_gaussian_order c m, ?_, ?_⟩
  · simpa using scaled_gaussian_order 0 m
  · simpa using scaled_gaussian_order c (m - 1)

end OMA.MO343530

theorem OMA.solution : type_of% @OMA.S_mo_343530.main := by
  intro m
  exact ⟨by simpa using OMA.MO343530.gaussian_zero_principal_symbol 1 m,
    OMA.MO343530.gaussian_zero_principal_symbol _ m⟩
