import OMAStatements.S_mo_386874

-- Problem: mo-386874 (statement written in this run, statements/mo-386874.lean)
-- Credit: @julianibarz

open MeasureTheory
open scoped ENNReal

namespace OMA.Mo386874

noncomputable def twoPoint (a b : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b)

theorem twoPoint_probability (a b : ℝ × ℝ) : IsProbabilityMeasure (twoPoint a b) := by
  constructor
  simp [twoPoint]
  simpa using ENNReal.add_halves (1 : ℝ≥0∞)

theorem twoPoint_integrable (h : ℝ × ℝ → ℝ) (a b : ℝ × ℝ) :
    Integrable h (twoPoint a b) :=
  ((integrable_dirac (by simp : ‖h a‖ₑ < ∞)).add_measure
    (integrable_dirac (by simp : ‖h b‖ₑ < ∞))).smul_measure (by finiteness)

theorem twoPoint_integral (h : ℝ × ℝ → ℝ) (a b : ℝ × ℝ) :
    (∫ z, h z ∂twoPoint a b) = (h a + h b) / 2 := by
  rw [twoPoint, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp : ‖h a‖ₑ < ∞))
      (integrable_dirac (by simp : ‖h b‖ₑ < ∞))]
  simp [div_eq_mul_inv, mul_comm]

end OMA.Mo386874

open OMA.Mo386874

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386874.main) := by
  intro h
  let a : ℝ × ℝ := (0, 2)
  let b : ℝ × ℝ := (1, 0)
  let c : ℝ × ℝ := (0, 0)
  let d : ℝ × ℝ := (1, 2)
  let μ := twoPoint a b
  let ν := twoPoint c d
  have : IsProbabilityMeasure μ := twoPoint_probability a b
  have : IsProbabilityMeasure ν := twoPoint_probability c d
  have hm : μ.map Prod.fst = ν.map Prod.fst := by
    simp only [μ, ν, twoPoint, Measure.map_smul, Measure.map_add _ _ measurable_fst,
      Measure.map_dirac' measurable_fst]
    rfl
  let f : ℝ × ℝ → ℝ := fun z => dist z.2 (2 * z.1)
  have hfx (y : ℝ) : Continuous fun x : ℝ => f (x, y) :=
    continuous_const.dist (continuous_const.mul continuous_id)
  have hfy (x : ℝ) : LipschitzWith 1 fun y : ℝ => f (x, y) := by
    apply LipschitzWith.of_dist_le_mul
    intro y y'
    simpa [f, Real.dist_eq] using abs_dist_sub_le y y' (2 * x)
  obtain ⟨g, hg, hle⟩ :=
    h ℝ ℝ μ ν c (twoPoint_integrable _ a b) (twoPoint_integrable _ c d)
      hm f hfx hfy (twoPoint_integrable f a b) (twoPoint_integrable f c d)
      (1 / 2) (by norm_num)
  have h₁ : g a - g d ≤ 1 := by
    calc
      g a - g d ≤ dist (g a) (g d) := le_abs_self _
      _ ≤ 1 := by simpa [a, d, Prod.dist_eq, Real.dist_eq] using hg.dist_le_mul a d
  have h₂ : g b - g c ≤ 1 := by
    calc
      g b - g c ≤ dist (g b) (g c) := le_abs_self _
      _ ≤ 1 := by simpa [b, c, Prod.dist_eq, Real.dist_eq] using hg.dist_le_mul b c
  simp only [μ, ν, twoPoint_integral] at hle
  have hfa : f a = 2 := by norm_num [f, a, Real.dist_eq]
  have hfb : f b = 2 := by norm_num [f, b, Real.dist_eq]
  have hfc : f c = 0 := by norm_num [f, c, Real.dist_eq]
  have hfd : f d = 0 := by norm_num [f, d, Real.dist_eq]
  rw [hfa, hfb, hfc, hfd] at hle
  linarith

