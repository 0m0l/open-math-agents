import OMAStatements.S_mo_425763
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_425763.main := by
  intro n
  have h : OMA.S_mo_425763.invariants n = symmetricSubalgebra (Fin n) ℂ := by
    ext φ; rfl
  exact ⟨(esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)).trans (Subalgebra.equivOfEq _ _ h.symm)⟩
