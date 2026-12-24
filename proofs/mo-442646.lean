import OMAStatements.S_mo_442646
import Mathlib

namespace OMA.MO442646

open OMA.S_mo_442646

open OMA.S_mo_442646

theorem main' : 
    ∀ (A : Type) [CStarAlgebra A],
    (∀ a : A, ‖star a‖ = ‖a‖) ∧
      (∀ (r : ℂ) (a : A), star (r • a) = star r • star a) ∧
        (∀ a : A, star (star a) = a) ∧
          (∀ a : A, ‖star a * a‖ = ‖a‖ * ‖a‖)
    := by
  intro A _
  exact ⟨fun a => norm_star a, fun r a => star_smul r a, fun a => star_star a,
    fun _ => CStarRing.norm_star_mul_self⟩

end OMA.MO442646

theorem OMA.solution : type_of% @OMA.S_mo_442646.main := by
  exact OMA.MO442646.main'
