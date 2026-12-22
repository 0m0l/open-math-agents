import OMAStatements.S_mo_478650
import Mathlib

open MeasureTheory Set

private lemma normEq (x y : ℝ) : Real.exp (-(x+y)^2/2) * Real.exp (-y^2/2) = Real.exp (-x^2/2) * Real.exp (-x*y-y^2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by
  rintro ⟨μ,h⟩
  simp_rw [normEq, integral_const_mul] at h
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  simp at h0 h1
  have he : (∫ y in Ioi (0:ℝ), Real.exp (-y-y^2)) = μ := by
    nlinarith [Real.exp_pos (-(1:ℝ)/2)]
  have hi : IntegrableOn (fun y : ℝ => Real.exp (-y^2)) (Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)).integrableOn (s := Ioi 0)
  have ha : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0 < y := (ae_restrict_mem measurableSet_Ioi)
  have hj : IntegrableOn (fun y : ℝ => Real.exp (-y-y^2)) (Ioi 0) := by
    apply hi.mono' (by fun_prop)
    filter_upwards [ha] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlt : (∫ y in Ioi (0:ℝ), Real.exp (-y-y^2)) < ∫ y in Ioi (0:ℝ), Real.exp (-y^2) := by
    let f := fun y : ℝ => Real.exp (-y^2) - Real.exp (-y-y^2)
    have hp {y : ℝ} (hy : 0 < y) : 0 < f y := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := ha.mono fun y hy => (hp hy).le
    have hs : Ioi 0 ⊆ Function.support f := fun y hy => (hp hy).ne'
    have hv : 0 < (volume.restrict (Ioi 0)) (Function.support f) := by
      apply lt_of_lt_of_le _ (measure_mono hs)
      simp [Measure.restrict_apply, measurableSet_Ioi, Real.volume_Ioi]
    have hh := (integral_pos_iff_support_of_nonneg_ae hn (hi.sub hj)).2 hv
    dsimp [f] at hh
    rw [integral_sub hi hj] at hh
    linarith
  linarith [h0, he, hlt]
