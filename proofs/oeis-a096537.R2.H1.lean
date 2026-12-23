import OMAReductions.R_oeis_a096537_R2
import Mathlib
open Finset Filter Polynomial OMA.S_oeis_a096537

private lemma deriv_expTrunc_tower (N : ℕ) (g : Polynomial ℚ) :
    derivative (expTrunc (N+1) g) = derivative g * expTrunc N g := by
  unfold expTrunc
  rw [sum_range_succ',map_add]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,derivative_one,add_zero]
  rw [map_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [derivative_smul,derivative_pow_succ,← C_mul',← C_mul']
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_inv, map_mul]
  have h : C ((i : ℚ)+1)⁻¹ * C ((i : ℚ)+1) = (1 : Polynomial ℚ) := by
    rw [← map_mul,inv_mul_cancel₀ (by positivity),map_one]
  linear_combination (norm := ring) (C (i.factorial : ℚ)⁻¹ * g ^ i * derivative g) * h

theorem OMA.solution : OMA.R_oeis_a096537_R2.H1 := by
  intro N y r hr p q
  let g : Polynomial ℚ := ((y+1 : ℚ) • X) * p
  have der : (derivative q).coeff r = (derivative g * q).coeff r := by
    change (derivative (expTrunc N g)).coeff r = (derivative g * expTrunc N g).coeff r
    obtain _ | N := N
    · omega
    rw [deriv_expTrunc_tower]
    have split : expTrunc (N+1) g =
        expTrunc N g + ((↑(N+1).factorial : ℚ)⁻¹ • (g ^ (N+1))) := by
      unfold expTrunc
      rw [sum_range_succ]
    rw [split,mul_add,coeff_add]
    have hg : g = X * (C (y+1 : ℚ) * p) := by
      unfold g
      rw [← C_mul']
      ring
    have zero : (derivative g * ((↑(N+1).factorial : ℚ)⁻¹ • (g ^ (N+1)))).coeff r = 0 := by
      rw [← C_mul']
      set u := derivative g
      rw [hg,mul_pow,show ∀ (c a b : Polynomial ℚ), a * (c * (X ^ (N+1) * b)) =
        X ^ (N+1) * (a * c * b) from by intros; ring,coeff_X_pow_mul']
      simp [not_le.mpr hr]
    rw [zero,add_zero]
  rw [coeff_derivative,mul_comm] at der
  rw [der,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [coeff_derivative,g,smul_mul_assoc,coeff_smul,coeff_X_mul,smul_eq_mul]
  ring
