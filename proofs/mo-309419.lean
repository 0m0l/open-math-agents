import OMAStatements.S_mo_309419
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.Order

open Matrix OMA.S_mo_309419
open scoped MatrixOrder Matrix.Norms.L2Operator

private lemma cn {n : ℕ} {X R A T S : Matrix (Fin n) (Fin n) ℝ} (hRt : Rᵀ = R) (hRd : IsUnit R.det)
    (hSq : R * R = S) (hC : Commute R T) (hF : Xᵀ * A * X = S * T) : (X * R⁻¹)ᵀ * A * (X * R⁻¹) = T := by
  calc (X * R⁻¹)ᵀ * A * (X * R⁻¹)
      = R⁻¹ * (Xᵀ * A * X) * R⁻¹ := by rw [transpose_mul, transpose_nonsing_inv, hRt]; simp only [mul_assoc]
    _ = (R⁻¹ * R) * (R * T) * R⁻¹ := by rw [hF, ← hSq]; simp only [mul_assoc]
    _ = T := by rw [R.nonsing_inv_mul hRd, one_mul, hC.eq, mul_assoc, R.mul_nonsing_inv hRd, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_309419.main := fun n A B hA hB p q m _ _ _ => by
  let D₀ := D n p q; let J₀ := J n m
  refine ⟨fun ⟨P, hP, hPA, hPB⟩ => ?_, fun ⟨X, Y, hAX, hBX, hPos⟩ => ?_⟩
  · have hPd := P.isUnit_det_transpose ((isUnit_iff_isUnit_det P).mp hP)
    have hL : (Pᵀ)⁻¹ * Pᵀ = 1 := Pᵀ.nonsing_inv_mul hPd
    refine ⟨P, (Pᵀ)⁻¹, ?_, ?_, Pᵀ.mul_nonsing_inv hPd ▸ PosDef.one⟩
    · rw [← hPA, ← mul_assoc, ← mul_assoc, hL, one_mul]
    · rw [← hPB, ← mul_assoc, ← mul_assoc, hL, one_mul]
  · set S := Xᵀ * Y with hS
    have hSt : Sᵀ = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using hPos.isHermitian.eq
    have hAt : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.eq
    have hDt : D₀ᵀ = D₀ := (isSymm_diagonal _).eq
    have hJt : J₀ᵀ = -J₀ := by unfold J₀ J; rw [transpose_sub, transpose_transpose, neg_sub]
    have hXD : Xᵀ * A * X = S * D₀ := by rw [mul_assoc, hAX, ← mul_assoc]
    have hXJ : Xᵀ * B * X = S * J₀ := by rw [mul_assoc, hBX, ← mul_assoc]
    have hCD : Commute S D₀ := hXD.symm.trans (by
      simpa only [transpose_mul, transpose_transpose, hAt, hDt, hSt, mul_assoc] using congrArg Matrix.transpose hXD)
    have hCJ : Commute S J₀ := hXJ.symm.trans (neg_injective (by
      simpa only [transpose_mul, transpose_transpose, hB, hJt, hSt, neg_mul, mul_neg, mul_assoc] using
        congrArg Matrix.transpose hXJ))
    let R := CFC.sqrt S
    have hSq : R * R = S := CFC.sqrt_mul_sqrt_self S hPos.posSemidef.nonneg
    have hRt : Rᵀ = R := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (CFC.sqrt_nonneg S).posSemidef.isHermitian.eq
    have hSd : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hPos.isUnit
    have hXd : IsUnit X.det := by rw [hS, det_mul, det_transpose] at hSd; exact isUnit_of_mul_isUnit_left hSd
    have hRd : IsUnit R.det := by rw [← hSq, det_mul] at hSd; exact isUnit_of_mul_isUnit_left hSd
    exact ⟨X * R⁻¹, ((isUnit_iff_isUnit_det X).mpr hXd).mul ((isUnit_iff_isUnit_det R⁻¹).mpr (R.isUnit_nonsing_inv_det hRd)),
      cn hRt hRd hSq (hCD.cfcₙ_nnreal NNReal.sqrt) hXD, cn hRt hRd hSq (hCJ.cfcₙ_nnreal NNReal.sqrt) hXJ⟩
