import OMAStatements.S_mo_453867
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

open OMA.S_mo_453867

namespace OMA.P_mo_453867

lemma linear_deriv (a y : ℝ) : HasDerivAt (fun t : ℝ => a * t) a y := by
  simpa only [mul_one, id_eq] using! (hasDerivAt_id y).const_mul a

end OMA.P_mo_453867

open OMA.P_mo_453867

theorem OMA.solution : type_of% @OMA.S_mo_453867.main := by
  constructor
  · intro L lam x hL hlam hbound hx hxL
    dsimp only
    set k := Real.sqrt lam
    have hk : 0 < k := Real.sqrt_pos.2 hlam
    have hk2 : k ^ 2 = lam := Real.sq_sqrt hlam.le
    have hkL : k * L < Real.pi := by
      apply (lt_div_iff₀ hL).mp
      apply (sq_lt_sq₀ hk.le (div_nonneg Real.pi_pos.le hL.le)).mp
      rwa [hk2]
    have hsin : Real.sin (k * L) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hL) hkL).ne'
    refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [green1D, min_eq_right hx.le, max_eq_left hx.le]
    · simp [green1D, min_eq_left hxL.le, max_eq_right hxL.le]
    · intro y hy
      simp [green1D, k, min_eq_right hy, max_eq_left hy]
    · intro y hy
      simp [green1D, k, min_eq_left hy, max_eq_right hy]
    · intro y
      convert (((linear_deriv k y).sin.mul_const _).neg.div_const _) using 1 <;> first | rfl | (field_simp [hk.ne', hsin] <;> ring)
    · intro y
      convert (((linear_deriv k y).cos.mul_const _).neg.div_const _) using 1 <;> first | rfl | (rw [← hk2]; field_simp [hk.ne', hsin] <;> ring)
    · intro y
      have h : HasDerivAt (fun t : ℝ => k * (L - t)) (-k) y := by
        simpa only [id_eq, neg_mul, mul_neg, mul_one] using!
          ((hasDerivAt_id y).const_sub L).const_mul k
      convert ((h.sin.const_mul _).neg.div_const _) using 1 <;> first | rfl | (field_simp [hk.ne', hsin] <;> ring)
    · intro y
      have h : HasDerivAt (fun t : ℝ => k * (L - t)) (-k) y := by
        simpa only [id_eq, neg_mul, mul_neg, mul_one] using!
          ((hasDerivAt_id y).const_sub L).const_mul k
      convert ((h.cos.const_mul _).div_const _) using 1 <;> first | rfl | (rw [← hk2]; field_simp [hk.ne', hsin] <;> ring)
    · rw [neg_div, sub_neg_eq_add, ← add_div, ← Real.sin_add]
      rw [show k * x + k * (L - x) = k * L by ring, div_self hsin]
  · intro L x hL hx hxL
    rintro ⟨g, hg⟩
    let a := Real.pi / L
    have ha : 0 < a := div_pos Real.pi_pos hL
    have haL : a * L = Real.pi := div_mul_cancel₀ _ hL.ne'
    have hder (y : ℝ) :
        HasDerivAt (fun t : ℝ => Real.cos (a * t) * a)
          (-(a ^ 2) * Real.sin (a * y)) y := by
      convert (linear_deriv a y).cos.mul_const a using 1 <;> first | rfl | ring
    have heq := hg (fun y => Real.sin (a * y)) (fun y => Real.cos (a * y) * a)
      (fun y => -(a ^ 2) * Real.sin (a * y)) (fun y => (linear_deriv a y).sin)
      hder (by simp) (by rw [haL, Real.sin_pi])
    change (∫ y in (0 : ℝ)..L,
      g y * (-(a ^ 2) * Real.sin (a * y) + a ^ 2 * Real.sin (a * y))) =
        Real.sin (a * x) at heq
    have hzero (y : ℝ) : -(a ^ 2) * Real.sin (a * y) + a ^ 2 * Real.sin (a * y) = 0 := by
      ring
    simp only [hzero, mul_zero, intervalIntegral.integral_zero] at heq
    have hax : a * x < Real.pi := haL ▸ mul_lt_mul_of_pos_left hxL ha
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hx) hax).ne' heq.symm
