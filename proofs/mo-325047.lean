import OMAStatements.S_mo_325047
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Set MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_325047.main := by
  intro ν
  have hsl (f' f'' : ℝ → ℝ) (r : ℝ) (hr : 0 < r) (h : HasDerivAt f' (f'' r) r) :
      HasDerivAt (fun t : ℝ => t ^ (1 + 2 * ν) * f' t)
        (2 * r ^ (1 + 2 * ν) * ((1 / 2 : ℝ) * f'' r + (1 + 2 * ν) / (2 * r) * f' r)) r :=
    ((Real.hasDerivAt_rpow_const (.inl hr.ne')).mul h).congr_deriv (by
      rw [Real.rpow_sub hr, Real.rpow_one]; field_simp; ring)
  refine ⟨hsl, fun r hr => ⟨Real.hasDerivAt_rpow_const (.inl hr.ne'),
    ((Real.hasDerivAt_rpow_const (.inl hr.ne')).const_mul _).congr_deriv (by ring_nf), ?_⟩, ?_⟩
  · rw [show -2 * ν - 1 = -2 * ν - 2 + 1 by ring, Real.rpow_add_one hr.ne']
    field_simp
    ring
  · intro ε R f' f'' g g' hε hεR h1 h2 h3 h4 h5 h6
    have hp : ContinuousOn (fun r : ℝ => r ^ (1 + 2 * ν)) (Icc ε R) := fun r hr =>
      (Real.continuousAt_rpow_const r _ (.inl (hε.trans_le hr.1).ne')).continuousWithinAt
    rw [← uIcc_of_le hεR] at *
    convert integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (v := fun r => r ^ (1 + 2 * ν) * f' r)
      (v' := fun r => 2 * r ^ (1 + 2 * ν) * ((1 / 2 : ℝ) * f'' r + (1 + 2 * ν) / (2 * r) * f' r))
      h3 (hp.mul h1)
      (by rwa [min_eq_left hεR, max_eq_right hεR])
      (by rw [min_eq_left hεR, max_eq_right hεR]; exact fun r hr => hsl _ _ r (hε.trans hr.1) (h5 r hr))
      h4.intervalIntegrable (ContinuousOn.intervalIntegrable ((continuousOn_const.mul hp).mul
        ((continuousOn_const.mul h2).add ((continuousOn_const.div (continuousOn_const.mul
          continuousOn_id) fun r hr =>
            mul_ne_zero two_ne_zero (hε.trans_le ((le_min le_rfl hεR).trans hr.1)).ne').mul h1)))) using 1
    · exact integral_congr fun r _ => by ring
    · congr 1
      · ring
      · exact integral_congr fun r _ => by ring
