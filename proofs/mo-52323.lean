import OMAStatements.S_mo_52323
import Mathlib

namespace OMA.MO52323

open OMA.S_mo_52323

open OMA.S_mo_52323

open CartanMatrix
theorem main' : 
    B 1 = A 1 ∧ C 1 = A 1 ∧
      (∃ σ : Equiv.Perm (Fin 2), (C 2).submatrix σ σ = B 2) ∧
      (∃ σ : Equiv.Perm (Fin 3), (D 3).submatrix σ σ = A 3) ∧
      ∀ ℓ, (B ℓ).transpose = C ℓ
    := by
  exact ⟨CartanMatrix.B_one, CartanMatrix.C_one, ⟨Equiv.swap 0 1, by decide⟩,
    ⟨Equiv.swap 0 1, by decide⟩, fun ℓ => CartanMatrix.B_transpose ℓ⟩

end OMA.MO52323

theorem OMA.solution : type_of% @OMA.S_mo_52323.main := by
  exact OMA.MO52323.main'
