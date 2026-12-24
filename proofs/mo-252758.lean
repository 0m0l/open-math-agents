import OMAStatements.S_mo_252758
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory OMA.S_mo_252758

theorem OMA.solution : type_of% @OMA.S_mo_252758.main := by
  intro X Y S _ _ _ ρ μ ν _ k a f F A B C ha hb hc ka kb intF intf tot pl ig mt
  let g (y : Y) := ∫ s, F y s ∂ν
  have avg (y) : ‖g y‖^2 ≤ B^2 * ∫ s, ‖f y s‖^2 ∂ν := by
    let m := ∫ s, ‖F y s‖ ∂ν
    have low : ‖g y‖ ≤ m := norm_integral_le_integral_norm _
    have pt (s) : 2*m*‖F y s‖-m^2 ≤ B^2*‖f y s‖^2 := by
      have z := pow_le_pow_left₀ (norm_nonneg _) (kb y s) 2
      rw [mul_pow] at z
      nlinarith [sq_nonneg (m-‖F y s‖)]
    have l := (intF y).norm.const_mul (2*m)
    have h : (∫ s, 2*m*‖F y s‖-m^2 ∂ν) ≤ ∫ s, B^2*‖f y s‖^2 ∂ν :=
      integral_mono (l.sub (integrable_const _)) ((intf y).const_mul _) pt
    rw [integral_sub l (integrable_const _),integral_const_mul,integral_const_mul,
      integral_const,probReal_univ,one_smul] at h
    change 2*m*m - m^2 ≤ _ at h
    nlinarith [norm_nonneg (g y)]
  have g2 : Integrable (fun y => ‖g y‖^2) μ := by
    refine Integrable.mono' (tot.const_mul (B^2)) (ig.norm.aestronglyMeasurable.mul ig.norm.aestronglyMeasurable |>.congr (Filter.Eventually.of_forall fun y => (sq ‖g y‖).symm)) ?_
    exact Filter.Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact avg y)
  obtain ⟨int,h⟩ := pl g ig g2
  have est (x) : ‖T μ ν k a F x‖^2 ≤ A^2*‖∫ y, k x y*g y ∂μ‖^2 := by
    simp only [T,g,integral_const_mul,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ka x) 2) (sq_nonneg _)
  have it : Integrable (fun x => ‖T μ ν k a F x‖^2) ρ := by
    refine Integrable.mono' (int.const_mul (A^2)) (mt.norm.pow_const 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact est x)
  have q := integral_mono g2 (tot.const_mul (B^2)) avg
  have t := integral_mono it (int.const_mul (A^2)) est
  rw [integral_const_mul] at q t
  exact t.trans ((mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left q hc)) (sq_nonneg A)).trans_eq (by ring))
