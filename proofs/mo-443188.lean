import OMAStatements.S_mo_443188
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_443188 Real MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_443188.main := by
  constructor
  · intro t ht
    unfold heatKernel
    have e (x : ℝ) : -x ^ 2 / (4 * t) = -(4 * t)⁻¹ * x ^ 2 := by ring
    simp_rw [e]
    rw [integral_const_mul, integral_gaussian, div_inv_eq_mul,
      show π * (4 * t) = 4 * π * t by ring, inv_mul_cancel₀ (by positivity)]
  · intro t ht x
    have h : 0 < 4 * π * t := by positivity
    have hs := Real.sqrt_pos.2 h
    have hd (y : ℝ) : HasDerivAt (heatKernel t)
        (heatKernel t y * (-(2 * y) / (4 * t))) y := by
      convert (((((hasDerivAt_id' y).pow 2).neg).div_const (4 * t)).exp.const_mul
        (Real.sqrt (4 * π * t))⁻¹) using 1 <;> try rfl
      unfold heatKernel
      simp only [Pi.neg_apply, Pi.pow_apply]
      ring
    have hx := (hd x).mul ((((hasDerivAt_id' x).const_mul 2).neg).div_const (4 * t))
    have ha := (((hasDerivAt_id' t).const_mul (4 * π)).sqrt h.ne').inv hs.ne'
    have hb := ((hasDerivAt_const t (-x ^ 2)).div
      ((hasDerivAt_id' t).const_mul 4) (by dsimp; positivity)).exp
    simp_rw [(hd _).deriv]
    exact (ha.mul hb).deriv.trans (by
      refine Eq.trans ?_ hx.deriv.symm
      unfold heatKernel
      simp only [Pi.inv_apply, Pi.neg_apply, Pi.div_apply]
      field_simp
      simp only [Real.sq_sqrt h.le]
      ring)
