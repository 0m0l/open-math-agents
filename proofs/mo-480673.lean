import OMAStatements.S_mo_480673
import Mathlib

open Real Complex
open scoped ComplexConjugate

private noncomputable def f (n : ℕ) (x : ℝ) := Complex.exp (2 * π * I * (((2 : ℝ)^n * x : ℝ) : ℂ))

private lemma freq (k : ℤ) : (∫ x in (0 : ℝ)..1, Complex.exp ((2 * π * I * k) * x)) = if k = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have ha : (2 * π * I * k : ℂ) ≠ 0 := by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) (by exact_mod_cast h)
    rw [integral_exp_mul_complex ha] 
    simp [ha, show (2 * π * I * k : ℂ) = k * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I]

private lemma pairInt (n m : ℕ) : (∫ x in (0 : ℝ)..1, f n x * conj (f m x)) = if n = m then 1 else 0 := by
  have hh := freq ((2:ℤ)^n - 2^m)
  have he : (2:ℤ)^n - 2^m = 0 ↔ n = m := by rw [sub_eq_zero]; exact (pow_right_injective₀ (by norm_num : 0 < (2:ℤ)) (by norm_num)).eq_iff
  simp only [he] at hh
  rw [← hh]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only [f]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp [map_mul, map_pow, Complex.conj_I, map_ofNat]
  <;> ring_nf

 theorem OMA.solution : type_of% @OMA.S_mo_480673.main := by
  intro N
  change (∫ x in (0:ℝ)..1, ‖∑ n ∈ Finset.range (N+1), f n x‖ ^ 2) = _
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum]
  have hc (i j : ℕ) : Continuous (fun x => f i x * conj (f j x)) := by unfold f; fun_prop
  rw [intervalIntegral.integral_finsetSum (by intro i hi; exact (continuous_finsetSum _ fun j hj => hc i j).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j hj => (hc _ j).intervalIntegrable ..)]
  simp_rw [pairInt]
  simp
  rw [Finset.filter_eq_self.mpr (by intro x hx; simpa using hx)]
  simp
