import OMAStatements.S_mo_199752
import Mathlib

-- Problem: mo-199752
-- Upstream: https://mathoverflow.net/questions/199752
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Polynomial


theorem OMA.solution : type_of% @OMA.S_mo_199752.main := by
  intro F
  refine ⟨?_, ?_, ?_⟩
  · have hm : F.map (Int.castRingHom ℚ) = X ^ 2 + 1 := by simp [F]
    rw [hm]
    have hd : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
    rw [mem_roots (by intro h; rw [h] at hd; simp at hd)] at hx
    simp at hx
    nlinarith [sq_nonneg x]
  · simp only [F, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one]
    have : (C Complex.I) * (C Complex.I) = (-1 : ℂ[X]) := by
      rw [← C_mul, Complex.I_mul_I, C_neg, C_1]
    linear_combination this
  · intro H
    refine ⟨1, (H:ℤ)+1, -1, -((H:ℤ)+2), (H:ℂ)+2-Complex.I, (H:ℂ)+1-Complex.I, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Int.natAbs_one]; omega
    · omega
    · intro r s h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp at h1 h2
      have a2 : r + s = 0 := by exact_mod_cast (by linarith : (r:ℝ) + s = 0)
      have a1 : r * (H + 2) + s * (H + 1) = 0 := by exact_mod_cast h1
      constructor <;> nlinarith
    · have e1 : C ((H:ℂ)+2-Complex.I) - C ((H:ℂ)+1-Complex.I) = (1:ℂ[X]) := by
        rw [← C_sub, ← C_1]; congr 1; ring
      have e2 : C ((H:ℂ)+2-Complex.I) * C (((H:ℤ)+1 : ℤ):ℂ) + C ((H:ℂ)+1-Complex.I) * C ((-((H:ℤ)+2) : ℤ):ℂ) = C Complex.I := by
        rw [← C_mul, ← C_mul, ← C_add]; congr 1; push_cast; ring
      simp only [Int.cast_one, Int.cast_neg, C_1, C_neg] at e2 ⊢
      linear_combination (-X) * e1 - e2
    · have e1 : C (star ((H:ℂ)+2-Complex.I)) - C (star ((H:ℂ)+1-Complex.I)) = (1:ℂ[X]) := by
        rw [← C_sub, ← C_1]; congr 1; simp; ring
      have e2 : C (star ((H:ℂ)+2-Complex.I)) * C (((H:ℤ)+1 : ℤ):ℂ) + C (star ((H:ℂ)+1-Complex.I)) * C ((-((H:ℤ)+2) : ℤ):ℂ) = -C Complex.I := by
        rw [← C_mul, ← C_mul, ← C_add, ← C_neg]; congr 1; simp; ring
      simp only [Int.cast_one, Int.cast_neg, C_1, C_neg] at e2 ⊢
      linear_combination (-X) * e1 - e2
