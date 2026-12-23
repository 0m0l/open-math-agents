import Mathlib

/-!
# Extending a p-adic character of local units to the idèle class group

Source: https://mathoverflow.net/questions/233885
Credit: @kent234535

Setup of the source. Let `F` be a number field, `v` a finite place of `F`, and `E` a finite
extension of the completion `F_v`. Given a continuous group homomorphism `χ : O_{F_v}ˣ →* Eˣ`,
the question asks whether `χ` can always be extended to a continuous homomorphism
`ε : 𝔸_Fˣ / closure(Fˣ · (F ⊗ ℝ)ˣ⁰) →* Eˣ`.

Formalization notes.
* Finite places of `F` are represented by `v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)`.
* The local ring of integers `O_{F_v}` is `v.adicCompletionIntegers F`, and `F_v` is
  `v.adicCompletion F`.
* `F ⊗ ℝ` is `NumberField.InfiniteAdeleRing F`, and `(F ⊗ ℝ)ˣ⁰` is
  `Subgroup.connectedComponentOfOne (NumberField.InfiniteAdeleRing F)ˣ`.
* `localUnitToIdele` embeds `O_{F_v}ˣ` into the `v`-component of `(NumberField.AdeleRing (𝓞 F) F)ˣ`.
-/

namespace OMA.S_mo_233885

open NumberField IsDedekindDomain

/-- Embedding of the infinite idèles `(F ⊗ ℝ)ˣ` into `𝔸_Fˣ`. -/
noncomputable def infToIdele (F : Type) [Field F] [NumberField F] :
    (InfiniteAdeleRing F)ˣ →* (AdeleRing (𝓞 F) F)ˣ :=
  MulEquiv.prodUnits.symm.toMonoidHom.comp
    (MonoidHom.inl (InfiniteAdeleRing F)ˣ (FiniteAdeleRing (𝓞 F) F)ˣ)

/-- Embedding of `F_v` into the finite adèles `𝔸_F^{fin}` at the place `v`. -/
noncomputable def localToFiniteAdele (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    v.adicCompletion F →* FiniteAdeleRing (𝓞 F) F where
  toFun x :=
    letI := Classical.decEq (HeightOneSpectrum (𝓞 F))
    RestrictedProduct.mulSingle (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v x
  map_one' := by
    classical
    exact RestrictedProduct.mulSingle_one
      (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v
  map_mul' x y := by
    classical
    exact RestrictedProduct.mulSingle_mul
      (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v x y

/-- Embedding of the local unit group `O_{F_v}ˣ` into `𝔸_Fˣ` at the finite place `v`. -/
noncomputable def localUnitToIdele (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    (v.adicCompletionIntegers F)ˣ →* (AdeleRing (𝓞 F) F)ˣ :=
  MulEquiv.prodUnits.symm.toMonoidHom.comp
    ((MonoidHom.inr (InfiniteAdeleRing F)ˣ (FiniteAdeleRing (𝓞 F) F)ˣ).comp
      ((localToFiniteAdele F v).comp
        ((v.adicCompletionIntegers F).subtype.toMonoidHom.comp
          (Units.coeHom (v.adicCompletionIntegers F)))).toHomUnits)

/-- The closed subgroup `closure(Fˣ · (F ⊗ ℝ)ˣ⁰)` of `𝔸_Fˣ`. -/
noncomputable def closedGlobalSubgroup (F : Type) [Field F] [NumberField F] :
    Subgroup (AdeleRing (𝓞 F) F)ˣ :=
  ((Units.map (algebraMap F (AdeleRing (𝓞 F) F)).toMonoidHom).range ⊔
    (Subgroup.connectedComponentOfOne (InfiniteAdeleRing F)ˣ).map (infToIdele F)).topologicalClosure

/-- Every continuous character `χ : O_{F_v}ˣ →* Eˣ` extends to a continuous homomorphism
`ε : 𝔸_Fˣ / closure(Fˣ · (F ⊗ ℝ)ˣ⁰) →* Eˣ`. -/
theorem main :
    ∀ (F : Type) [Field F] [NumberField F]
      (v : HeightOneSpectrum (𝓞 F))
      (E : Type) [Field E] [Algebra (v.adicCompletion F) E]
      [FiniteDimensional (v.adicCompletion F) E]
      [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
      (χ : (v.adicCompletionIntegers F)ˣ →* Eˣ),
      Continuous χ →
      ∃ ε : ((AdeleRing (𝓞 F) F)ˣ ⧸ closedGlobalSubgroup F) →* Eˣ,
        Continuous ε ∧
          ∀ u : (v.adicCompletionIntegers F)ˣ,
            ε (QuotientGroup.mk (localUnitToIdele F v u)) = χ u := by
  sorry

end OMA.S_mo_233885
