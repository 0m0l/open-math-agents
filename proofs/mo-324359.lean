import OMAStatements.S_mo_324359
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms

namespace OMA.S_mo_324359.Helpers

def kerProdEquiv {V : Type} [AddCommGroup V] [Module ℂ V] (A B : V →ₗ[ℂ] V) :
    LinearMap.ker (A.prodMap B) ≃ₗ[ℂ] LinearMap.ker A × LinearMap.ker B :=
  (LinearEquiv.ofEq _ _ (LinearMap.ker_prodMap A B)).trans
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

noncomputable def cokerProdEquiv {V : Type} [AddCommGroup V] [Module ℂ V] (A B : V →ₗ[ℂ] V) :
    ((V × V) ⧸ LinearMap.range (A.prodMap B)) ≃ₗ[ℂ]
      (V ⧸ LinearMap.range A) × (V ⧸ LinearMap.range B) :=
  let f : V × V →ₗ[ℂ] (V ⧸ LinearMap.range A) × (V ⧸ LinearMap.range B) :=
    (LinearMap.range A).mkQ.prodMap (LinearMap.range B).mkQ
  have hker : LinearMap.range (A.prodMap B) = LinearMap.ker f := by
    rw [LinearMap.range_prodMap]
    change (LinearMap.range A).prod (LinearMap.range B) =
      LinearMap.ker ((LinearMap.range A).mkQ.prodMap (LinearMap.range B).mkQ)
    rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ]
  have hsurj : Function.Surjective f := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨(a, b), rfl⟩
  (Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hsurj)

end OMA.S_mo_324359.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_324359.main := by
  intro V _ _ A B hkerA hkerB hcokerA hcokerB
  have eKer := OMA.S_mo_324359.Helpers.kerProdEquiv A B
  have eCoker := OMA.S_mo_324359.Helpers.cokerProdEquiv A B
  refine ⟨⟨eKer⟩, ⟨eCoker⟩, ?_⟩
  simp only [OMA.S_mo_324359.fredholmIndex]
  rw [eKer.finrank_eq, eCoker.finrank_eq, Module.finrank_prod, Module.finrank_prod]
  push_cast
  ring
