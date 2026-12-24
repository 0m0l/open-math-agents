import OMAReductions.R_mo_220144_R1
import Mathlib.Analysis.Convolution

-- Credit: @bigdegenenergy

open MeasureTheory Set

noncomputable section

theorem OMA.solution : OMA.R_mo_220144_R1.H2 := by
  intro s f g hf hg
  let w : ℝ → ℂ := fun t => Complex.exp (-s * t)
  let F : ℝ → ℂ := fun t => w t * (f t : ℂ)
  let G : ℝ → ℂ := fun t => w t * (g t : ℂ)
  let B := ContinuousLinearMap.mul ℝ ℂ
  change IntegrableOn F (Ioi 0) at hf
  change IntegrableOn G (Ioi 0) at hg
  have hw (t u : ℝ) : w u * w (t - u) = w t := by
    dsimp only [w]
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  -- The interval integral in the positive convolution differs only by a null endpoint.
  have hconv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      posConvolution G F B volume t =
        w t * ((∫ u in Ioo 0 t, f (t - u) * g u : ℝ) : ℂ) := by
    rw [posConvolution, indicator_of_mem ht, intervalIntegral.integral_of_le (le_of_lt ht),
      integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u _
    change (w u * (g u : ℂ)) * (w (t - u) * (f (t - u) : ℂ)) =
      w t * ((f (t - u) * g u : ℝ) : ℂ)
    rw [Complex.ofReal_mul, ← hw t u]
    ring
  constructor
  · exact (integrable_posConvolution hg hf B).integrableOn.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi hconv)
  · change (∫ t in Ioi (0 : ℝ), w t *
        ((∫ u in Ioo 0 t, f (t - u) * g u : ℝ) : ℂ)) =
        (∫ t in Ioi (0 : ℝ), F t) * (∫ t in Ioi (0 : ℝ), G t)
    rw [← setIntegral_congr_fun measurableSet_Ioi hconv]
    rw [mul_comm]
    change (∫ t in Ioi (0 : ℝ), posConvolution G F B volume t) =
      B (∫ t in Ioi (0 : ℝ), G t) (∫ t in Ioi (0 : ℝ), F t)
    rw [← integral_posConvolution hg hf B]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact indicator_of_mem ht _

end
