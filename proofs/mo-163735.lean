import OMAStatements.S_mo_163735
import Mathlib
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_163735.main := by
  intro Ω _ P _ I Adm iso h M A hh hz bound inner outer L2 meas timeA timeF
  have h0 : -h ≤ 0 := by linarith
  have sq (s : ℝ) (ω : Ω) : A s ω ^ 2 ≤ M^2 := by
    nlinarith [bound s ω, abs_nonneg (A s ω), sq_abs (A s ω)]
  have e (s : ℝ) : (∫ ω, A s ω ^ 2 ∂P) ≤ M^2 :=
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _) (Filter.Eventually.of_forall (sq s))).trans (by simp)
  have en (t : ℝ) (ht : t ∈ Set.Icc (-h) 0) : (∫ ω, I (-h) t A ω ^ 2 ∂P) ≤ h*M^2 := by
    rw [iso _ _ _ ht.1 (inner t ht)]
    refine (intervalIntegral.integral_mono_on ht.1 (timeA t ht) intervalIntegrable_const (fun s _ => e s)).trans ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ht.2 (sq_nonneg M)]
  rw [iso _ _ _ h0 outer]
  have step (t : ℝ) (ht : t ∈ Set.Icc (-h) 0) : (∫ ω, (I (-h) t A ω * A t ω)^2 ∂P) ≤ h*M^2*M^2 := by
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((L2 t ht).mul_const (M^2)) (Filter.Eventually.of_forall fun ω => ?_)).trans ?_
    · dsimp only
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sq t ω) (sq_nonneg _)
    · rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (en t ht) (sq_nonneg _)
  refine (intervalIntegral.integral_mono_on h0 timeF intervalIntegrable_const step).trans ?_
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring_nf
  nlinarith
