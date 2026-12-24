import OMAStatements.S_mo_334171
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210W1.P334171

open OMA.S_mo_334171

theorem pow_inv_one {R : Type} [CommRing R] (k : ℕ) (t tInv : R) (h : t * tInv = 1) :
    t ^ k * tInv ^ k = 1 := by
  rw [← mul_pow, h, one_pow]

theorem part1 {R : Type} [CommRing R] (z zInv s : R) (h : z * zInv = 1) :
    matDet (bundleTrans z s) = z * z ∧
      matMul (bundleTrans z s) (bundleTransInv zInv s) = matOne ∧
      matMul (bundleTransInv zInv s) (bundleTrans z s) = matOne ∧
      bundleTrans z 0 = matDiag (z * z) 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [matDet, bundleTrans]
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [matMul, bundleTrans, bundleTransInv, matOne] <;> grind
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [matMul, bundleTrans, bundleTransInv, matOne] <;> grind
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [bundleTrans, matDiag]

theorem part2 {R : Type} [CommRing R] (k : ℕ) (z zInv t tInv : R)
    (hz : z * zInv = 1) (ht : t * tInv = 1) :
    matDet (gaugeInf zInv (t ^ k)) = -(t ^ k) ∧
      matMul (gaugeInf zInv (t ^ k)) (gaugeInfInv zInv (tInv ^ k)) = matOne ∧
      matDet (gaugeZero z (tInv ^ k)) = -(tInv ^ k) ∧
      matMul (gaugeZero z (tInv ^ k)) (gaugeZeroInv z (t ^ k)) = matOne ∧
      matMul (matMul (gaugeInf zInv (t ^ k)) (bundleTrans z (t ^ k)))
        (gaugeZero z (tInv ^ k)) = matDiag z z := by
  have hs := pow_inv_one k t tInv ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [matDet, gaugeInf]
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [matMul, gaugeInf, gaugeInfInv, matOne]
    · linear_combination (-zInv) * hs
    · linear_combination hs
  · simp [matDet, gaugeZero]
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [matMul, gaugeZero, gaugeZeroInv, matOne]
    all_goals grind
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [matMul, gaugeInf, gaugeZero, bundleTrans, matDiag]
    all_goals grind

theorem part3 {R : Type} [CommRing R] (h01 : (0 : R) ≠ 1) :
    ¬ ∃ (p00 p01 p10 p11 b00 b01 b10 b11 q00 q01 q10 q11 : ℕ → R),
        shiftLaurent 2 (asNegLaurent p00) = shiftLaurent 1 (asPosLaurent b00) ∧
        asNegLaurent p01 = shiftLaurent 1 (asPosLaurent b01) ∧
        shiftLaurent 2 (asNegLaurent p10) = shiftLaurent 1 (asPosLaurent b10) ∧
        asNegLaurent p11 = shiftLaurent 1 (asPosLaurent b11) ∧
        matMul (fun i j => if i = 0 ∧ j = 0 then b00 0 else if i = 0 ∧ j = 1 then b01 0
          else if i = 1 ∧ j = 0 then b10 0 else b11 0)
          (fun i j => if i = 0 ∧ j = 0 then q00 0 else if i = 0 ∧ j = 1 then q01 0
          else if i = 1 ∧ j = 0 then q10 0 else q11 0) = matOne := by
  rintro ⟨p00, p01, p10, p11, b00, b01, b10, b11, q00, q01, q10, q11, -, h2, -, h4, h5⟩
  have e1 : b01 0 = 0 := by
    have := congrFun h2 1
    simp [shiftLaurent, asNegLaurent, asPosLaurent] at this
    exact this.symm
  have e2 : b11 0 = 0 := by
    have := congrFun h4 1
    simp [shiftLaurent, asNegLaurent, asPosLaurent] at this
    exact this.symm
  have m00 := congrFun (congrFun h5 0) 0
  have m01 := congrFun (congrFun h5 0) 1
  have m11 := congrFun (congrFun h5 1) 1
  simp [matMul, matOne, e1, e2] at m00 m01 m11
  apply h01
  linear_combination -(b10 0 * q00 0) * m01 + (b10 0 * q01 0) * m00 + m11

end OMA.X210W1.P334171

open OMA.X210W1.P334171 in
theorem OMA.solution : type_of% @OMA.S_mo_334171.main :=
  ⟨fun z zInv s h => part1 z zInv s h, fun k z zInv t tInv hz ht => part2 k z zInv t tInv hz ht,
    fun h => part3 h⟩
