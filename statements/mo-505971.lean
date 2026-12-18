import Mathlib

/-!
# Triply good subsets of SL_2(Z)
Source: https://mathoverflow.net/questions/505971
The asker calls a subset S of SL_2(Z) triply good if it is closed under inverse, transpose and
conjugation by SL_2(Z), and asks for a classification.  The claim below reduces the classification:
a subset is triply good exactly when it is closed under inverse and conjugation, i.e. it is an
inverse-closed union of conjugacy classes; the transpose condition is automatic
(for A in SL_2(Z), A^T = J A^{-1} J^{-1} with J = [[0,1],[-1,0]] in SL_2(Z)).
-/

namespace OMA.S_mo_505971

theorem main : ∀ S : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ),
    ((∀ A ∈ S, A⁻¹ ∈ S) ∧ (∀ A ∈ S, ∃ B ∈ S, (B : Matrix (Fin 2) (Fin 2) ℤ) = (A : Matrix (Fin 2) (Fin 2) ℤ).transpose) ∧
      (∀ A ∈ S, ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, g * A * g⁻¹ ∈ S)) ↔
    ((∀ A ∈ S, A⁻¹ ∈ S) ∧ (∀ A ∈ S, ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, g * A * g⁻¹ ∈ S)) := by
  sorry

end OMA.S_mo_505971
