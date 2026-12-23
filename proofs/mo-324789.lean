import OMAStatements.S_mo_324789
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_324789.main := by
  intro k V _ _ _ _
  let b : Module.Basis (Fin (Module.finrank k V)) k V := Module.finBasis k V
  let e₁ : (Module.Dual k V ⊗[k] V) ≃ₗ[k] Module.End k V := dualTensorHomEquivOfBasis b
  refine ⟨⟨e₁, fun φ v w => rfl⟩, ?_⟩
  let bEnd : Module.Basis (Fin (Module.finrank k V) × Fin (Module.finrank k V)) k (Module.End k V) :=
    (b.dualBasis.tensorProduct b).map e₁
  let e₂ : (Module.Dual k (Module.End k V) ⊗[k] Module.End k V) ≃ₗ[k]
      Module.End k (Module.End k V) := dualTensorHomEquivOfBasis bEnd
  let eV : V ≃ₗ[k] Module.Dual k V := b.equiv b.dualBasis (Equiv.refl _)
  let eEnd : Module.End k V ≃ₗ[k] Module.Dual k (Module.End k V) :=
    bEnd.equiv bEnd.dualBasis (Equiv.refl _)
  let s1 : (V ⊗[k] V) ≃ₗ[k] (Module.Dual k V ⊗[k] V) :=
    TensorProduct.congr eV (LinearEquiv.refl k V)
  let s2 : (Module.Dual k V ⊗[k] Module.Dual k V) ≃ₗ[k] (Module.Dual k V ⊗[k] V) :=
    TensorProduct.congr (LinearEquiv.refl k (Module.Dual k V)) eV.symm
  let s3 : ((V ⊗[k] V) ⊗[k] (Module.Dual k V ⊗[k] Module.Dual k V)) ≃ₗ[k]
      (Module.End k V ⊗[k] Module.End k V) :=
    TensorProduct.congr (s1.trans e₁) (s2.trans e₁)
  let s4 : (Module.End k V ⊗[k] Module.End k V) ≃ₗ[k]
      (Module.Dual k (Module.End k V) ⊗[k] Module.End k V) :=
    TensorProduct.congr eEnd (LinearEquiv.refl k (Module.End k V))
  exact ⟨(s3.trans s4).trans e₂⟩
