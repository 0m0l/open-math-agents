import Mathlib

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace OMA.S_mo_230280

noncomputable def dualBaseChange (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] :
    S ⊗[R] (M →ₗ[R] R) →ₗ[S] (S ⊗[R] M →ₗ[S] S) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s =>
        ((LinearMap.lsmul S (S ⊗[R] M →ₗ[S] S) s).restrictScalars R).comp
          (((LinearMap.llcomp S (S ⊗[R] M) (S ⊗[R] R) S
            (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap).restrictScalars R).comp
            (LinearMap.baseChangeHom R S M R))
      map_add' := fun s₁ s₂ => LinearMap.ext fun _ => add_smul s₁ s₂ _
      map_smul' := fun c s => LinearMap.ext fun _ => mul_smul c s _ }

noncomputable def dualBaseChangeAt (A R K M : Type*) [CommRing A] [CommRing R] [CommRing K]
    [Algebra A R] [Algebra A K] [AddCommGroup M] [Module R M] :
    (R ⊗[A] K) ⊗[R] (M →ₗ[R] R) →ₗ[R ⊗[A] K]
      ((R ⊗[A] K) ⊗[R] M →ₗ[R ⊗[A] K] (R ⊗[A] K)) :=
  dualBaseChange R (R ⊗[A] K) M

def DualBaseChangeSurjective {k : Type} [Field k] {X T : Scheme.{0}}
    (fX : X ⟶ Spec (.of k)) (fT : T ⟶ Spec (.of k))
    (F : (pullback fX fT).Modules) (u : T) : Prop :=
  ∀ (W : T.affineOpens) (hu : u ∈ W.1) (V : (pullback fX fT).affineOpens)
    (hVW : V.1 ≤ (pullback.snd fX fT) ⁻¹ᵁ W.1),
    Function.Surjective
      (@dualBaseChangeAt Γ(T, W.1) Γ(pullback fX fT, V.1) (T.residueField u) Γ(F, V.1)
        _ _ _ (((pullback.snd fX fT).appLE W.1 V.1 hVW).hom.toAlgebra)
        ((T.evaluation W.1 u hu).hom.toAlgebra) _ _)

def DualBaseChangeBijective {k : Type} [Field k] {X T : Scheme.{0}}
    (fX : X ⟶ Spec (.of k)) (fT : T ⟶ Spec (.of k))
    (F : (pullback fX fT).Modules) (u : T) : Prop :=
  ∀ (W : T.affineOpens) (hu : u ∈ W.1) (V : (pullback fX fT).affineOpens)
    (hVW : V.1 ≤ (pullback.snd fX fT) ⁻¹ᵁ W.1),
    Function.Bijective
      (@dualBaseChangeAt Γ(T, W.1) Γ(pullback fX fT, V.1) (T.residueField u) Γ(F, V.1)
        _ _ _ (((pullback.snd fX fT).appLE W.1 V.1 hVW).hom.toAlgebra)
        ((T.evaluation W.1 u hu).hom.toAlgebra) _ _)

theorem main :
    ∀ (k : Type) [Field k] (X T : Scheme.{0}) [IsLocallyNoetherian T]
      (fX : X ⟶ Spec (.of k)) (fT : T ⟶ Spec (.of k)) [IsProper fX]
      (F : (pullback fX fT).Modules) [F.IsFinitePresentation] (t : T),
      DualBaseChangeSurjective fX fT F t →
      ∃ U : Set T, IsOpen U ∧ t ∈ U ∧ ∀ u ∈ U, DualBaseChangeBijective fX fT F u := by
  sorry

end OMA.S_mo_230280
