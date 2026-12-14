import OMAStatements.S_mo_71813
import Mathlib

-- Credit: @Blueteeth0711

open Polynomial
open scoped BigOperators

namespace OMA.S_mo_71813

noncomputable section

lemma cubic_deriv_eval (c : Fin 4 → ℚ) (s : ℝ) :
    (cubic c).derivative.eval s = (c 1 : ℝ) + 2 * (c 2 : ℝ) * s + 3 * (c 3 : ℝ) * s ^ 2 := by
  simp [cubic, derivative_mul]
  ring

lemma key (a1 a2 a3 b1 b2 b3 : ℝ) :
    ∫ s in (-1 : ℝ)..1, 4 * (localDiffusion s * (a1 + 2 * a2 * s + 3 * a3 * s ^ 2) *
      (b1 + 2 * b2 * s + 3 * b3 * s ^ 2)) =
    4 * (2 * a1 * b1 + 2 / 3 * (3 * a1 * b3 + 4 * a2 * b2 + 3 * a3 * b1) + 18 / 5 * a3 * b3 +
      100 * (2 / 7 * a1 * b1 + 2 / 9 * (3 * a1 * b3 + 4 * a2 * b2 + 3 * a3 * b1) + 18 / 11 * a3 * b3)) := by
  have hf : (fun s : ℝ => 4 * (localDiffusion s * (a1 + 2 * a2 * s + 3 * a3 * s ^ 2) *
      (b1 + 2 * b2 * s + 3 * b3 * s ^ 2))) = fun s => ∑ k : Fin 11,
      (![4*a1*b1, 4*(2*a1*b2+2*a2*b1), 4*(3*a1*b3+4*a2*b2+3*a3*b1), 4*(6*a2*b3+6*a3*b2), 4*(9*a3*b3),
        0, 400*a1*b1, 400*(2*a1*b2+2*a2*b1), 400*(3*a1*b3+4*a2*b2+3*a3*b1), 400*(6*a2*b3+6*a3*b2),
        400*(9*a3*b3)] : Fin 11 → ℝ) k * s ^ (k : ℕ) := by
    funext s
    simp [Fin.sum_univ_succ, localDiffusion]
    ring
  rw [hf, intervalIntegral.integral_finsetSum]
  · simp [Fin.sum_univ_succ, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  · intro k _
    exact (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _

lemma stiffness_eq (basis : CubicBasis) (i j : Fin 4) :
    stiffness basis i j = ∑ e : Fin 2,
      4 * (2 * (basis e i 1 : ℝ) * (basis e j 1 : ℝ) +
        2 / 3 * (3 * (basis e i 1 : ℝ) * (basis e j 3 : ℝ) + 4 * (basis e i 2 : ℝ) * (basis e j 2 : ℝ) +
          3 * (basis e i 3 : ℝ) * (basis e j 1 : ℝ)) + 18 / 5 * (basis e i 3 : ℝ) * (basis e j 3 : ℝ) +
      100 * (2 / 7 * (basis e i 1 : ℝ) * (basis e j 1 : ℝ) +
        2 / 9 * (3 * (basis e i 1 : ℝ) * (basis e j 3 : ℝ) + 4 * (basis e i 2 : ℝ) * (basis e j 2 : ℝ) +
          3 * (basis e i 3 : ℝ) * (basis e j 1 : ℝ)) + 18 / 11 * (basis e i 3 : ℝ) * (basis e j 3 : ℝ))) := by
  unfold stiffness
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [cubic_deriv_eval]
  exact key _ _ _ _ _ _

def SH : Matrix (Fin 4) (Fin 4) ℝ := !![(5848/385:ℝ), (2269/2310:ℝ), (0:ℝ), (-2269/2310:ℝ); (2269/2310:ℝ), (8231/3465:ℝ), (-6731/13860:ℝ), (0:ℝ); (0:ℝ), (-6731/13860:ℝ), (16462/3465:ℝ), (-6731/13860:ℝ); (-2269/2310:ℝ), (0:ℝ), (-6731/13860:ℝ), (8231/3465:ℝ)]
def SB : Matrix (Fin 4) (Fin 4) ℝ := !![(32924/385:ℝ), (900/77:ℝ), (-2231/385:ℝ), (0:ℝ); (900/77:ℝ), (17924/385:ℝ), (-3000/77:ℝ), (-2231/385:ℝ); (-2231/385:ℝ), (-3000/77:ℝ), (17924/385:ℝ), (900/77:ℝ); (0:ℝ), (-2231/385:ℝ), (900/77:ℝ), (32924/385:ℝ)]

lemma stiffness_hermite : stiffness hermite = SH := by
  ext i j
  rw [stiffness_eq]
  fin_cases i <;> fin_cases j <;> simp [hermite, SH, Fin.sum_univ_two] <;> norm_num

lemma stiffness_bspline : stiffness bspline = SB := by
  ext i j
  rw [stiffness_eq]
  fin_cases i <;> fin_cases j <;> simp [bspline, SB, Fin.sum_univ_two] <;> norm_num

def SHi : Matrix (Fin 4) (Fin 4) ℝ := !![(16462/236679:ℝ), (-2269/78893:ℝ), (0:ℝ), (2269/78893:ℝ); (-2269/78893:ℝ), (31362035184/70947922649:ℝ), (40386/899293:ℝ), (-192357600/70947922649:ℝ); (0:ℝ), (40386/899293:ℝ), (197544/899293:ℝ), (40386/899293:ℝ); (2269/78893:ℝ), (-192357600/70947922649:ℝ), (40386/899293:ℝ), (31362035184/70947922649:ℝ)]
def SBi : Matrix (Fin 4) (Fin 4) ℝ := !![(871167644/70947922649:ℝ), (-1285762300/212843767947:ℝ), (-251577839/70947922649:ℝ), (16029800/212843767947:ℝ); (-1285762300/212843767947:ℝ), (5367632644/70947922649:ℝ), (13505424800/212843767947:ℝ), (-251577839/70947922649:ℝ); (-251577839/70947922649:ℝ), (13505424800/212843767947:ℝ), (5367632644/70947922649:ℝ), (-1285762300/212843767947:ℝ); (16029800/212843767947:ℝ), (-251577839/70947922649:ℝ), (-1285762300/212843767947:ℝ), (871167644/70947922649:ℝ)]

lemma SHi_mul : SHi * SH = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SHi, SH, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma SBi_mul : SBi * SB = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SBi, SB, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma normInf_SH : normInf SH = 19813/1155 := by
  simp [normInf, rowSum, Fin.sum_univ_four, SH, abs_div]; norm_num
lemma normInf_SHi : normInf SHi = 36781061299/70947922649 := by
  simp [normInf, rowSum, Fin.sum_univ_four, SHi, abs_div]; norm_num
lemma normInf_SB : normInf SB = 103 := by
  simp [normInf, rowSum, Fin.sum_univ_four, SB, abs_div]; norm_num
lemma normInf_SBi : normInf SBi = 11731/78893 := by
  simp [normInf, rowSum, Fin.sum_univ_four, SBi, abs_div]; norm_num

theorem sol :
    (∀ x : ℝ, 1 ≤ diffusion x) ∧
    (stiffness hermite).det ≠ 0 ∧ (stiffness bspline).det ≠ 0 ∧
    conditionInf (stiffness hermite) < conditionInf (stiffness bspline) := by
  have hH : SH⁻¹ = SHi := Matrix.inv_eq_left_inv SHi_mul
  have hB : SB⁻¹ = SBi := Matrix.inv_eq_left_inv SBi_mul
  have dH : SH.det ≠ 0 := by
    intro h; have := congrArg Matrix.det SHi_mul; rw [Matrix.det_mul, h] at this; simp at this
  have dB : SB.det ≠ 0 := by
    intro h; have := congrArg Matrix.det SBi_mul; rw [Matrix.det_mul, h] at this; simp at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    unfold diffusion localDiffusion
    split_ifs
    · nlinarith [pow_two_nonneg ((4 * x - 1) ^ 3)]
    · nlinarith [pow_two_nonneg ((4 * x - 3) ^ 3)]
  · rw [stiffness_hermite]; exact dH
  · rw [stiffness_bspline]; exact dB
  · rw [stiffness_hermite, stiffness_bspline]
    unfold conditionInf
    rw [hH, hB, normInf_SH, normInf_SHi, normInf_SB, normInf_SBi]
    norm_num

end

end OMA.S_mo_71813

theorem OMA.solution : type_of% @OMA.S_mo_71813.main := OMA.S_mo_71813.sol
