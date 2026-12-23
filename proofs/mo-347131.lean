import OMAStatements.S_mo_347131
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347131.main) := by
  intro h
  obtain ⟨C, hC, hu⟩ := h 1 one_ne_zero ENNReal.one_ne_top
  have hvol : volume (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (0 : ℝ) 1)) ≠ 0 := by
    rw [Real.volume_pi_Ioo]
    simp
  have key := hu (fun _ => 1) (by intro x _; simp)
  have hl : (fun x : Fin 3 → ℝ => -∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ (fun _ : Fin 3 → ℝ => (1:ℝ)) y (Pi.single i 1)) x (Pi.single i 1)) = 0 := by
    funext x; simp
  simp only [hl, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero] at key
  rw [eLpNorm_eq_zero_iff (by fun_prop) one_ne_zero] at key
  have hf : ∀ᵐ x ∂(volume.restrict (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (0 : ℝ) 1))), False := by
    filter_upwards [key] with x hx
    simp at hx
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hf
  exact hvol hf
