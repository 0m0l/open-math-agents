import OMAStatements.S_mo_374419
import Mathlib

open scoped TensorProduct

namespace OMA.P_mo_374419

private noncomputable def tensorCoordinates
    {B F N ι : Type*} [CommRing B] [AddCommGroup F] [Module B F]
    [AddCommGroup N] [Module B N] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι B F) :
    F ⊗[B] N ≃ₗ[B] (ι → N) :=
  (TensorProduct.congr b.equivFun (LinearEquiv.refl B N)).trans
    ((TensorProduct.comm B (ι → B) N).trans (TensorProduct.piScalarRight B B N ι))

private theorem tensorCoordinates_tmul
    {B F N ι : Type*} [CommRing B] [AddCommGroup F] [Module B F]
    [AddCommGroup N] [Module B N] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι B F) (f : F) (n : N) (i : ι) :
    tensorCoordinates b (f ⊗ₜ[B] n) i = b.equivFun f i • n := by
  simp [tensorCoordinates]

private def mapsIntoProduct (A M N ι : Type*) [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] :
    (ι → M →ₗ[A] N) ≃ₗ[A] (M →ₗ[A] (ι → N)) where
  toFun := LinearMap.pi
  invFun g i := (LinearMap.proj i).comp g
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end OMA.P_mo_374419

open OMA.P_mo_374419

theorem OMA.solution : type_of% @OMA.S_mo_374419.main := by
  intro A B F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  classical
  let b := Module.Free.chooseBasis B F
  let left := (tensorCoordinates (N := M →ₗ[A] N) b).restrictScalars A
  let right := (tensorCoordinates (N := N) b).restrictScalars A
  refine ⟨left.trans ((mapsIntoProduct A M N _).trans
    (LinearEquiv.congrRight right.symm)), ?_⟩
  intro f g m
  apply right.injective
  change right (right.symm (fun i => left (f ⊗ₜ[B] g) i m)) = right (f ⊗ₜ[B] g m)
  rw [LinearEquiv.apply_symm_apply]
  funext i
  change (tensorCoordinates b (f ⊗ₜ[B] g) i) m = tensorCoordinates b (f ⊗ₜ[B] g m) i
  simp only [tensorCoordinates_tmul, LinearMap.smul_apply]
