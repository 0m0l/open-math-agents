import OMAStatements.S_mo_163735
import Mathlib
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_163735.main := by
  intro Ω _ P _ I Adm iso h M A hh hz bound inner outer L2 meas timeA timeF
  have sq s ω : A s ω ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 (bound s ω)).1 (abs_le.1 (bound s ω)).2
  have en t (ht : t ∈ Set.Icc (-h) 0) : ∫ ω, I (-h) t A ω ^ 2 ∂P ≤ h * M ^ 2 := by
    rw [iso _ _ _ ht.1 (inner t ht)]
    refine (intervalIntegral.integral_mono_on ht.1 (timeA t ht) (intervalIntegrable_const (c := M ^ 2)) fun s _ => (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const (M ^ 2)) (.of_forall (sq s))).trans (by simp)).trans ?_
    simp; nlinarith [ht.2, sq_nonneg M]
  rw [iso _ _ _ (by linarith) outer]
  refine (intervalIntegral.integral_mono_on (by linarith) timeF (intervalIntegrable_const (c := h * M ^ 2 * M ^ 2)) fun t ht => (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((L2 t ht).mul_const (M ^ 2)) (.of_forall fun ω => by simp only [mul_pow]; exact mul_le_mul_of_nonneg_left (sq t ω) (sq_nonneg _))).trans (by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (en t ht) (sq_nonneg _))).trans ?_
  simp; nlinarith
