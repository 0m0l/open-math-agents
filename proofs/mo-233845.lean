import OMAStatements.S_mo_233845
import Mathlib.LinearAlgebra.StdBasis

open OMA.S_mo_233845

theorem OMA.solution : type_of% @OMA.S_mo_233845.main := by
  intro A T _ _ _
  constructor
  · let _ : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] T) := homModule A T T
    let e : (T →ₗ[A] T) ≃ₗ[(Module.End A T)ᵐᵒᵖ] (Module.End A T)ᵐᵒᵖ :=
      { toFun := MulOpposite.op
        invFun := MulOpposite.unop
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨⟨e⟩, Module.Projective.of_equiv e.symm⟩
  · intro m X _ _ i p hpi
    let _ : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] X) := homModule A T X
    let I : (T →ₗ[A] X) →ₗ[(Module.End A T)ᵐᵒᵖ] (Fin m → (Module.End A T)ᵐᵒᵖ) :=
      { toFun := fun φ k => MulOpposite.op ((LinearMap.proj k).comp (i.comp φ))
        map_add' := fun φ ψ => by
          funext k
          apply MulOpposite.unop_injective
          ext x
          simp
        map_smul' := fun f φ => by
          funext k
          rfl }
    let P : (Fin m → (Module.End A T)ᵐᵒᵖ) →ₗ[(Module.End A T)ᵐᵒᵖ] (T →ₗ[A] X) :=
      { toFun := fun ψ => p.comp (LinearMap.pi (fun k => MulOpposite.unop (ψ k)))
        map_add' := fun ψ₁ ψ₂ => by
          ext x
          have h1 : LinearMap.pi (fun k => MulOpposite.unop ((ψ₁ + ψ₂) k)) x =
              LinearMap.pi (fun k => MulOpposite.unop (ψ₁ k)) x +
              LinearMap.pi (fun k => MulOpposite.unop (ψ₂ k)) x := by
            ext k
            rfl
          change p (LinearMap.pi (fun k => MulOpposite.unop ((ψ₁ + ψ₂) k)) x) =
            p (LinearMap.pi (fun k => MulOpposite.unop (ψ₁ k)) x) +
            p (LinearMap.pi (fun k => MulOpposite.unop (ψ₂ k)) x)
          rw [h1, map_add]
        map_smul' := fun f ψ => by
          ext x
          rfl }
    have hPI : P.comp I = LinearMap.id := by
      ext φ x
      change p (fun k => i (φ x) k) = φ x
      have hfun : (fun k => i (φ x) k) = i (φ x) := rfl
      rw [hfun]
      exact LinearMap.congr_fun hpi (φ x)
    have hPsurj : Function.Surjective P := by
      intro φ
      exact ⟨I φ, LinearMap.congr_fun hPI φ⟩
    have _ : Module.Projective (Module.End A T)ᵐᵒᵖ (Fin m → (Module.End A T)ᵐᵒᵖ) :=
      Module.Projective.of_basis (Pi.basisFun (Module.End A T)ᵐᵒᵖ (Fin m))
    exact ⟨Module.Finite.of_surjective P hPsurj, Module.Projective.of_split I P hPI⟩
