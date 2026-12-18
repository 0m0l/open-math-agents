import OMAStatements.S_mo_366487
import Mathlib

namespace LabA

open Polynomial

/-- The witness polynomial 7 X^2 + 5 X + 1 has degree 2. -/
theorem P_natDegree : (C 7 * X ^ 2 + C 5 * X + C 1 : ℤ[X]).natDegree = 2 :=
  natDegree_quadratic (by norm_num)

theorem P_coeff_zero : (C 7 * X ^ 2 + C 5 * X + C 1 : ℤ[X]).coeff 0 = 1 := by
  simp

/-- Primitive: a constant dividing it divides the constant coefficient 1. -/
theorem P_prim : (C 7 * X ^ 2 + C 5 * X + C 1 : ℤ[X]).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h0 := hr 0
  rw [P_coeff_zero] at h0
  exact isUnit_of_dvd_one h0

theorem P_natDegree_Q :
    ((C 7 * X ^ 2 + C 5 * X + C 1 : ℤ[X]).map (Int.castRingHom ℚ)).natDegree = 2 := by
  rw [natDegree_map_eq_of_injective (RingHom.injective_int _), P_natDegree]

theorem P_natDegree_C :
    ((C 7 * X ^ 2 + C 5 * X + C 1 : ℤ[X]).map (Int.castRingHom ℂ)).natDegree = 2 := by
  rw [natDegree_map_eq_of_injective (RingHom.injective_int _), P_natDegree]

/-- Irreducible over the rationals: degree 2 and no rational root,
since 28 (7 q^2 + 5 q + 1) = (14 q + 5)^2 + 3 > 0. -/
theorem P_irr :
    Irreducible ((C 7 * X ^ 2 + C 5 * X + C 1 : ℤ[X]).map (Int.castRingHom ℚ)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [P_natDegree_Q]
    simp
  · intro x hx
    rw [IsRoot.def, eval_map] at hx
    simp at hx
    nlinarith [sq_nonneg (14 * x + 5)]

theorem sqrt3_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem root_a :
    ((C 7 * X ^ 2 + C 5 * X + C 1 : ℤ[X]).map (Int.castRingHom ℂ)).IsRoot
      ((-5 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 14) := by
  rw [IsRoot.def, eval_map]
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow]
  simp only [eq_intCast]
  push_cast
  linear_combination (7 / 196 * Complex.I ^ 2) * sqrt3_sq + (21 / 196) * Complex.I_sq

theorem root_b :
    ((C 7 * X ^ 2 + C 5 * X + C 1 : ℤ[X]).map (Int.castRingHom ℂ)).IsRoot
      ((-5 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 14) := by
  rw [IsRoot.def, eval_map]
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow]
  simp only [eq_intCast]
  push_cast
  linear_combination (7 / 196 * Complex.I ^ 2) * sqrt3_sq + (21 / 196) * Complex.I_sq

theorem ab_sub :
    ((-5 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 14 : ℂ)
        - ((-5 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 14)
      = ((Real.sqrt 3 / 7 : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

theorem norm_ab :
    ‖((-5 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 14 : ℂ)
        - ((-5 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 14)‖
      = Real.sqrt 3 / 7 := by
  rw [ab_sub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem a_ne_b :
    ((-5 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 14 : ℂ)
      ≠ (-5 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 14 := by
  intro h
  have h2 := norm_ab
  rw [h, sub_self, norm_zero] at h2
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Route A: the Mahler measure is at most the sum of the coefficient norms, 7 + 5 + 1. -/
theorem mahler_le :
    ((C 7 * X ^ 2 + C 5 * X + C 1 : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure ≤ 13 := by
  refine (mahlerMeasure_le_sum_norm_coeff _).trans (le_of_eq ?_)
  rw [sum_over_range' _ (fun n => norm_zero) 3 (by rw [P_natDegree_C]; norm_num)]
  norm_num [Finset.sum_range_succ, coeff_map, coeff_X, coeff_C, coeff_one]

theorem mahler_pos :
    0 < ((C 7 * X ^ 2 + C 5 * X + C 1 : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure := by
  apply mahlerMeasure_pos_of_ne_zero
  exact ne_zero_of_natDegree_gt (n := 1) (by rw [P_natDegree_C]; norm_num)

/-- If 0 < M <= 13 and d = 2 then sqrt 3 / 7 < 1 / (M^(1/d))^(d-1), because 3 * 13 < 49. -/
theorem key (M : ℝ) (d : ℕ) (hd : d = 2) (hM0 : 0 < M) (hM : M ≤ 13) :
    Real.sqrt 3 / 7 < 1 / ((M ^ (1 / (d : ℝ))) ^ (d - 1)) := by
  subst hd
  have h1 : M ^ (1 / (((2 : ℕ) : ℝ))) = Real.sqrt M := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [h1]
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
  have h2 : Real.sqrt M ^ (2 - 1) = Real.sqrt M := by norm_num
  rw [h2, lt_div_iff₀ hsM]
  have h3 : Real.sqrt 3 * Real.sqrt M < 7 := by
    rw [← Real.sqrt_mul (by norm_num)]
    calc Real.sqrt (3 * M) < Real.sqrt (7 ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by linarith)
      _ = 7 := Real.sqrt_sq (by norm_num)
  linarith

/-- The formal statement is false: 7 X^2 + 5 X + 1 with its two complex roots is a counterexample. -/
theorem not_main : ¬ (∀ (p : ℤ[X]) (a b : ℂ),
      p.IsPrimitive → Irreducible (p.map (Int.castRingHom ℚ)) →
      2 ≤ p.natDegree →
      (p.map (Int.castRingHom ℂ)).IsRoot a →
      (p.map (Int.castRingHom ℂ)).IsRoot b → a ≠ b →
      ‖a - b‖ ≥ 1 / (((p.map (Int.castRingHom ℂ)).mahlerMeasure ^
        (1 / (p.natDegree : ℝ))) ^ (p.natDegree - 1))) := by
  intro h
  have h1 := h (C 7 * X ^ 2 + C 5 * X + C 1) _ _ P_prim P_irr
    (le_of_eq P_natDegree.symm) root_a root_b a_ne_b
  rw [norm_ab] at h1
  have h2 := key _ _ P_natDegree mahler_pos mahler_le
  exact absurd h1 (not_le.mpr h2)

end LabA

/-- Refutation of the formal statement, by the counterexample of LabA.not_main. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366487.main) := LabA.not_main
