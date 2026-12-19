import OMAStatements.S_mo_242862
import Mathlib

/-!
Almost everywhere x 0 = 0, so the integrand equals exp 0 = 1 almost everywhere, and the
integral of 1 against a probability measure is 1.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_242862.main := by
  intro μ _ h t
  have e : (fun x : Fin 3 → ℝ => Complex.exp (Complex.I * ((t * x 0 : ℝ) : ℂ))) =ᵐ[μ]
      fun _ => (1 : ℂ) := by
    filter_upwards [h] with x hx
    simp [hx]
  rw [integral_congr_ae e]
  simp
