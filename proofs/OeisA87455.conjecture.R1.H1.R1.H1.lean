import OMAReductions.R_OeisA87455_conjecture_R1_H1_R1
import Mathlib

-- Step OeisA87455.conjecture.R1.H1.R1.H1: hypothesis H1 of reduction OeisA87455.conjecture.R1.H1.R1

/-!
# OeisA87455.conjecture.R1.H1.R1.H1

Bridge: `logb 10 √3 = log 3 / (2 log 10)`. Multiplying a rational relation by `2 π log 10` and by
the product `D` of the three denominators gives an integer relation `A X + B Y + C Z = 0` with
`B ≠ 0`, `C ≠ 0`; flipping all signs if needed makes `C > 0`, contradicting the hypothesis.
-/

theorem OMA.solution : OMA.R_OeisA87455_conjecture_R1_H1_R1.H1 := by
  intro h q0 q1 q2 h1 h2 hS
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hpi := Real.pi_pos
  have hlb : Real.logb 10 (Real.sqrt 3) = Real.log 3 / (2 * Real.log 10) := by
    rw [Real.logb, Real.log_sqrt (by norm_num)]
    ring
  rw [hlb] at hS
  set X := 2 * Real.log 10 * Real.pi with hX
  set Y := Real.log 3 * Real.pi with hY
  set Z := 2 * Real.log 10 * Real.arctan (Real.sqrt 2) with hZ
  have key : (q0 : ℝ) * X + (q1 : ℝ) * Y + (q2 : ℝ) * Z = 0 := by
    have e : (q0 : ℝ) * X + (q1 : ℝ) * Y + (q2 : ℝ) * Z =
        ((q0 : ℝ) + (q1 : ℝ) * (Real.log 3 / (2 * Real.log 10)) +
          (q2 : ℝ) * (Real.arctan (Real.sqrt 2) / Real.pi)) * (2 * Real.log 10 * Real.pi) := by
      rw [hX, hY, hZ]
      field_simp
    rw [e, hS, zero_mul]
  have c0 : (q0 : ℝ) * (q0.den : ℝ) = (q0.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q0
  have c1 : (q1 : ℝ) * (q1.den : ℝ) = (q1.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q1
  have c2 : (q2 : ℝ) * (q2.den : ℝ) = (q2.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q2
  set A : ℤ := q0.num * q1.den * q2.den with hA
  set B : ℤ := q1.num * q0.den * q2.den with hB
  set C : ℤ := q2.num * q0.den * q1.den with hC
  have hint : (A : ℝ) * X + (B : ℝ) * Y + (C : ℝ) * Z = 0 := by
    have e2 : (A : ℝ) * X + (B : ℝ) * Y + (C : ℝ) * Z =
        ((q0 : ℝ) * X + (q1 : ℝ) * Y + (q2 : ℝ) * Z) *
          ((q0.den : ℝ) * (q1.den : ℝ) * (q2.den : ℝ)) := by
      rw [hA, hB, hC]
      push_cast
      rw [← c0, ← c1, ← c2]
      ring
    rw [e2, key, zero_mul]
  have hBne : B ≠ 0 := by
    rw [hB]
    exact mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr h1) (by exact_mod_cast q0.den_nz))
      (by exact_mod_cast q2.den_nz)
  have hCne : C ≠ 0 := by
    rw [hC]
    exact mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr h2) (by exact_mod_cast q0.den_nz))
      (by exact_mod_cast q1.den_nz)
  rcases lt_or_gt_of_ne hCne with hneg | hpos
  · apply h (-A) (-B) (-C) (neg_ne_zero.mpr hBne) (by omega)
    push_cast
    linarith
  · exact h A B C hBne hpos hint
