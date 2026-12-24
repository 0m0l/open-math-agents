import OMAStatements.S_mo_426454
import Mathlib
open MeasureTheory OMA.S_mo_426454
private lemma du (z : ℂ) (hz : z ≠ 0) (v : ℂ) : HasDerivAt (fun t : ℝ => u (z + t * v)) ((v.re * z.re + v.im * z.im) * 2 / Complex.normSq z) 0 := by
  simp only [u, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  convert (((((hasDerivAt_id (0:ℝ)).mul_const v.re).const_add z.re).mul ((((hasDerivAt_id (0:ℝ)).mul_const v.re).const_add z.re))).add (((((hasDerivAt_id (0:ℝ)).mul_const v.im).const_add z.im).mul ((((hasDerivAt_id (0:ℝ)).mul_const v.im).const_add z.im))))).log (by simpa [Complex.normSq_apply] using (Complex.normSq_pos.mpr hz).ne') using 1 <;> simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_426454.main := by
  constructor
  · intro z hz
    refine ⟨_, _, by simpa using du z hz 1, du z hz Complex.I, ?_⟩
    apply Complex.ext <;> simp [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.inv_re, Complex.inv_im] <;> ring
  · intro r hr h
    have hi := h.integrable_norm_pow (p := 2) (by decide)
    let f := fun x : ℝ => if x < r then x⁻¹ ^ 2 else 0
    have H : Integrable (fun z : ℂ => f ‖z‖) := by
      have eqf : (fun z : ℂ => f ‖z‖) = (Metric.ball 0 r).indicator (fun z : ℂ => ‖z⁻¹‖ ^ 2) := by
        funext z
        by_cases hz : ‖z‖ < r <;> simp [Set.indicator_apply, Metric.mem_ball, dist_zero_right, f, norm_inv, hz]
      rw [eqf]
      exact (integrable_indicator_iff measurableSet_ball).2 hi
    have H' := (integrable_fun_norm_addHaar volume).1 H
    have hp := half_pos hr
    have H'' := H'.mono_set (show Set.Ioc 0 (r/2) ⊆ Set.Ioi 0 from fun x hx => hx.1)
    have Hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc 0 (r/2)) := by
      apply H''.congr_fun _ measurableSet_Ioc
      intro x hx
      simp [Complex.finrank_real_complex, f, if_pos (lt_of_le_of_lt hx.2 (half_lt_self hr)), smul_eq_mul]
      field_simp [ne_of_gt hx.1]
    have hc := intervalIntegrable_inv_iff.mp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).2 Hinv)
    simp [hp.le] at hc
    linarith
