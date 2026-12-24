import OMAStatements.S_mo_257896
import Mathlib

namespace OMA_H_S
open OMA.S_mo_257896

lemma unit (p : ℕ) (hp : 2 ≤ p) :
    minimalC p (p + 1) = 1 - 6 / ((p : ℚ) * ((p : ℚ) + 1)) := by
  unfold minimalC
  push_cast
  ring

end OMA_H_S

open OMA.S_mo_257896 in
theorem OMA.solution : type_of% @OMA.S_mo_257896.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    have h := OMA_H_S.unit p hp
    have h1 := OMA_H_S.unit (p+1) (by omega)
    have e : ((p:ℤ)+1)+1 = (p:ℤ)+2 := by ring
    have e2 : (((p+1 : ℕ)) : ℤ) = (p:ℤ)+1 := by push_cast; ring
    rw [e2, e] at h1
    have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
    have h6 : (6:ℚ) ≤ (p:ℚ) * (p+1) := by nlinarith
    refine ⟨h, ?_, ?_, ?_⟩
    · rw [h, sub_nonneg, div_le_one (by positivity)]
      exact h6
    · rw [h, h1]
      push_cast
      apply sub_lt_sub_left
      apply div_lt_div_of_pos_left (by norm_num) (by positivity)
      nlinarith
    · rw [h]
      have : (0:ℚ) < 6 / ((p:ℚ) * (p+1)) := by positivity
      linarith
  · have key : Filter.Tendsto (fun p : ℕ => 1 - 6 / ((p:ℝ) * ((p:ℝ)+1))) Filter.atTop (nhds (1 - 0)) := by
      apply tendsto_const_nhds.sub
      apply Filter.Tendsto.div_atTop tendsto_const_nhds
      exact Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    rw [sub_zero] at key
    refine key.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with p hp
    rw [OMA_H_S.unit p hp]
    push_cast
    ring
  · norm_num [minimalC]
  · norm_num [minimalC]
  · norm_num [minimalC]
  · norm_num [minimalC]
  · norm_num [minimalC]
  · intro p q r s _ _
    constructor
    · unfold kacH
      have : q * (p - r) - p * (q - s) = -(q * r - p * s) := by ring
      rw [this]
      push_cast
      ring
    · unfold kacH
      push_cast
      ring
  · norm_num [kacH]
  · norm_num [kacH]
  · norm_num [kacH]
  · intro p r s hp hr hr' hs hs'
    unfold kacH
    have hp' : (0:ℚ) < p := by exact_mod_cast (by omega : (0:ℤ) < p)
    apply div_nonneg
    · have e : (p+1) - p = 1 := by ring
      rw [e]
      have : (p+1) * r - p * s ≠ 0 := by
        intro h
        have hd : p ∣ r := ⟨s - r, by linear_combination h⟩
        have := Int.le_of_dvd (by omega) hd
        omega
      have h1 : 1 ≤ ((p+1) * r - p * s)^2 := by
        have := sq_pos_of_ne_zero this
        omega
      have h2 : (1:ℚ) ≤ (((p+1) * r - p * s : ℤ) : ℚ)^2 := by exact_mod_cast h1
      rw [Int.cast_one, one_pow]
      linarith
    · push_cast
      positivity
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [jwC1, jwC2, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct]
