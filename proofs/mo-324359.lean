import OMAStatements.S_mo_324359
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms

open OMA.S_mo_324359

theorem OMA.solution : type_of% @OMA.S_mo_324359.main := by
  intro V _ _ A B hKA hKB hCA hCB
  let kernelProd : (Submodule.prod A.ker B.ker : Submodule ℂ (V × V)) ≃ₗ[ℂ]
      A.ker × B.ker :=
    { toFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let kernelEquiv := (LinearEquiv.ofEq _ _ (LinearMap.ker_prodMap A B)).trans kernelProd
  let Q := A.range.mkQ.prodMap B.range.mkQ
  have hQ : Function.Surjective Q :=
    A.range.mkQ_surjective.prodMap B.range.mkQ_surjective
  have hKerQ : (A.prodMap B).range = Q.ker := by
    simp only [Q, LinearMap.ker_prodMap, Submodule.ker_mkQ, LinearMap.range_prodMap]
  let cokernelEquiv :=
    (Submodule.quotEquivOfEq _ _ hKerQ).trans (Q.quotKerEquivOfSurjective hQ)
  refine ⟨⟨kernelEquiv⟩, ⟨cokernelEquiv⟩, ?_⟩
  unfold fredholmIndex
  rw [kernelEquiv.finrank_eq, cokernelEquiv.finrank_eq, Module.finrank_prod,
    Module.finrank_prod]
  push_cast
  omega
