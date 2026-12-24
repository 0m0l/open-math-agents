import OMAStatements.S_mo_135493
import Mathlib.LinearAlgebra.TensorProduct.Associator

open OMA.S_mo_135493

theorem OMA.solution : type_of% @OMA.S_mo_135493.main := by
  rintro R M N _ _ _ _ _ ⟨f⟩ ⟨g⟩
  exact ⟨(TensorProduct.congr f g).trans (TensorProduct.lid R R)⟩
