import OMAStatements.S_mo_250894
import Mathlib
open MeasureTheory
open scoped ContDiff ENat
private lemma rescale (f : ℝ → ℝ) (a : ℝ) : (∫ x, f (a*x)) = |a⁻¹| * ∫ x, f x := by
  simpa using Measure.integral_comp_mul_left f a
 theorem OMA.solution : type_of% @OMA.S_mo_250894.main := by
  rintro ⟨C,hC,h⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hk : HasCompactSupport (b : ℝ → ℝ) := b.hasCompactSupport
  have hp : 0 < ∫ x, b x ^ 2 := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    · fun_prop
    · simpa only [pow_two, Pi.mul_def] using (hk.mul_right (f' := (b : ℝ → ℝ)))
    · exact fun x => sq_nonneg _
    · exact (show b 0 ^ 2 ≠ 0 by rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]; norm_num)
  let D := ∫ x, deriv b x ^ 2
  let A := ∫ x, b x ^ 2
  obtain ⟨a, ha, hs⟩ : ∃ a : ℝ, 0 < a ∧ C * D * a^2 < A := by
    have ht : Continuous (fun t : ℝ => C * D * t^2) := by fun_prop
    have he := ht.continuousAt (x := 0) (Iio_mem_nhds (show C*D*(0:ℝ)^2 < A by simpa [A] using hp))
    exact (frequently_gt_nhds (0:ℝ)).and_eventually he |>.exists
  have H := h (fun x => b (a*x)) (hb.comp (contDiff_const.mul contDiff_id)) (hk.comp_homeomorph (Homeomorph.mulLeft₀ a ha.ne'))
  have hd (x : ℝ) : deriv (fun y => b (a*y)) x = a * deriv b (a*x) := by
    convert ((hb.differentiable (by simp)).differentiableAt.hasDerivAt.comp x ((hasDerivAt_id x).const_mul a)).deriv using 1 <;> simp [mul_comm, Function.comp_def]
  simp_rw [hd, mul_pow] at H
  rw [integral_const_mul, rescale (fun x => b x ^ 2), rescale (fun x => deriv b x ^ 2), abs_of_pos (inv_pos.mpr ha)] at H
  change a⁻¹*A + a^2*(a⁻¹*D) ≤ C*(a^2*(a⁻¹*D)) at H
  field_simp [ha.ne'] at H
  have hD : 0 ≤ D := integral_nonneg (fun x => sq_nonneg _)
  nlinarith [mul_nonneg (sq_nonneg a) hD]
