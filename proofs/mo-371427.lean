import OMAStatements.S_mo_371427
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371427.main := by
  refine ⟨fun D₁ D₂ h => MvPolynomial.derivation_ext (fun i => congrFun h i), fun f => ⟨MvPolynomial.mkDerivation ℚ f, funext fun i => MvPolynomial.mkDerivation_X ℚ f i⟩⟩
