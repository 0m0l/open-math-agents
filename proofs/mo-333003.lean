import OMAStatements.S_mo_333003
import Mathlib
open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333003.main) := by
  intro h
  have e (t : ℝ) : ∑ k, (![-1, 1] k : ℂ[X]).eval (t : ℂ) * Complex.exp (![0, Complex.I] k * t) = Complex.exp (t * Complex.I) - 1 := by
    simp [Fin.sum_univ_two, mul_comm]; ring
  obtain ⟨I, h, -⟩ := h 2 ![0, Complex.I] ![-1, 1] (fun i j => by fin_cases i <;> fin_cases j <;> simp [Complex.I_ne_zero, Ne.symm Complex.I_ne_zero])
    (fun k => by fin_cases k; exacts [isAlgebraic_zero, Complex.isIntegral_rat_I.isAlgebraic])
    (fun k j => by fin_cases k <;> by_cases j = 0 <;> simp_all [coeff_one, isAlgebraic_one, isAlgebraic_zero, isAlgebraic_one.neg])
    ⟨Real.pi, by simp only [e, Complex.exp_pi_mul_I]; norm_num⟩
  obtain ⟨p, hp, -, hl⟩ := h (⌈∑ p ∈ I, |(p.2 : ℝ)|⌉₊ * (2 * Real.pi)) (by
    simp only [e]; push_cast; rw [mul_assoc, Complex.exp_nat_mul_two_pi_mul_I, sub_self])
  have := Finset.single_le_sum (f := fun p : ℚ × ℚ => |(p.2 : ℝ)|) (fun _ _ => abs_nonneg _) hp
  nlinarith [Nat.le_ceil (∑ p ∈ I, |(p.2 : ℝ)|), le_abs_self (p.2 : ℝ), Real.pi_gt_three]
