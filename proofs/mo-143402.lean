import OMAStatements.S_mo_143402
import Mathlib

namespace OMA.MO143402

open OMA.S_mo_143402

open OMA.S_mo_143402

theorem main' : 
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V →L[ℝ] ℝ),
    (∀ v : V, |f v| ≤ ‖f‖ * ‖v‖) ∧
      (∀ C : ℝ, 0 ≤ C → (∀ v : V, |f v| ≤ C * ‖v‖) → ‖f‖ ≤ C)
    := by
  intro V _ _ f
  refine ⟨fun v => ?_, fun C hC h => ?_⟩
  · have e := f.le_opNorm v
    rwa [Real.norm_eq_abs] at e
  · refine f.opNorm_le_bound hC (fun v => ?_)
    rw [Real.norm_eq_abs]
    exact h v

end OMA.MO143402

theorem OMA.solution : type_of% @OMA.S_mo_143402.main := by
  exact OMA.MO143402.main'
