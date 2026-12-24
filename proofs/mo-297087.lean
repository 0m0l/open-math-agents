import OMAStatements.S_mo_297087
import Mathlib
-- Credit: @pankajarm

namespace OMA.X135w5D
open OMA.S_mo_297087

lemma pd_total (i j : Fin 3) :
    partialDerivative (totalLengths i) j 0 = if i = 2 ∧ j = 0 then 1 else 0 := by
  unfold partialDerivative totalLengths
  fin_cases i <;> fin_cases j <;> simp [Real.deriv_exp]

lemma len_total (i : Fin 3) : totalLengths i 0 = 1 := by
  unfold totalLengths; split_ifs <;> simp

lemma pd_base (i : Fin 2) (j : Fin 2) (q : Coordinates 2) :
    partialDerivative (baseLengths i) j q = 0 := by
  simp [partialDerivative, baseLengths]

end OMA.X135w5D

open OMA.S_mo_297087 OMA.X135w5D in
theorem OMA.solution : type_of% @OMA.S_mo_297087.main := by
  refine ⟨fun q => ?_, fun p => ?_, fun _ => ![1, 0], contDiff_const, fun q => ?_, 0, ?_⟩
  · funext i; fin_cases i <;> simp [projection, zeroSection]
  · refine ⟨?_, ?_, ?_⟩ <;> simp [totalLengths, baseLengths, Real.exp_pos]
  · simp [dirac, connectionCoefficient, frameBracket, pd_base]
  · intro h
    have h0 := congrFun h 0
    simp [dirac, connectionCoefficient, frameBracket, pd_total, len_total, Fin.sum_univ_three,
      gamma, Matrix.vecHead, Matrix.vecTail] at h0
    norm_num at h0
