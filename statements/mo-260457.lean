import Mathlib

/-!
# Categorification of definitions in the context of the derived category of quasi-coherent sheaves (the forward finite-injective-dimension implication)

Source: https://mathoverflow.net/questions/260457 (Saal Hardali, 24 January 2017)
Credit: @sobrien032

> Question 1: Is there a similarly slick (stable $\infty$-)categorical characterization for 2, 3, 4, 5 above? Suggestions:
>
> - Perhaps $\mathcal{M}$ is of finite tor dimension iff $\mathcal{M} \otimes_{\mathcal{O}_X} (-)$ commutes with arbitrary products
>
> - Perhaps $\mathcal{M}$ is of finite injective dimension iff $\mathcal{Hom}_{\mathcal{O}_X}(-, \mathcal{M})$ sends products to coproducts

Scope: narrower than the question. main states only the forward implication of the finite-injective-dimension suggestion, for affine Noetherian schemes. It omits the converse and the characterization requests for coherent, finite-Tor-dimension and pseudo-coherent objects.

`main` states that derived Hom into a complex of finite injective dimension sends products to coproducts.

Conventions:
* For an affine scheme `Spec R`, derived quasi-coherent sheaves are modeled by the unbounded
  derived category of `R`-modules. The Lean statement uses small rings, modules and indexing
  types in `Type`, with Mathlib's standard derived localization.
* Finite injective dimension means being isomorphic in the derived category to a bounded
  cochain complex whose terms are injective. The bounds are inclusive and impose no
  finite-generation requirement on the terms.
* Derived Hom is contravariant in its first argument. The canonical comparison runs from
  the coproduct of the derived Homs to derived Hom out of the product. In cohomological
  degree `n` it sends a finitely supported family of maps into `M⟦n⟧` to the sum of
  their precompositions with the product projections. Coproducts of modules are exact,
  and the degree-`n` cohomology of derived Hom is the derived morphism group into `M⟦n⟧`.
  Bijectivity in every integer degree expresses that the comparison is an equivalence.
  A limiting fan expresses the product in the derived category.
* The open-ended request for a characterization supplies context. This statement uses
  the explicit finite-injective-dimension suggestion as its precise claim.
-/

namespace OMA.S_mo_260457

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- A representative that is a bounded complex of injective objects. -/
def FiniteInjectiveDimension (M : DerivedCategory C) : Prop :=
  ∃ (K : CochainComplex C ℤ) (a b : ℤ),
    K.IsStrictlyGE a ∧ K.IsStrictlyLE b ∧
      (∀ n : ℤ, Injective (K.X n)) ∧ Nonempty (DerivedCategory.Q.obj K ≅ M)

open Classical in
/-- The comparison on morphism groups, given by precomposition with the projections. -/
noncomputable def homComparison {ι : Type*} {A : ι → DerivedCategory C}
    (c : Fan A) (M : DerivedCategory C) : (⨁ i, A i ⟶ M) →+ (c.pt ⟶ M) :=
  DirectSum.toAddMonoid (fun i => Preadditive.leftComp M (c.proj i))

/-- The derived Hom comparison is an equivalence for every product. -/
def SendsProductsToCoproducts (M : DerivedCategory C) : Prop :=
  ∀ (ι : Type) (A : ι → DerivedCategory C) (c : Fan A), Nonempty (IsLimit c) →
    ∀ n : ℤ, Function.Bijective (homComparison c (M⟦n⟧))

theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
    letI := HasDerivedCategory.standard (ModuleCat.{0} R)
    ∀ M : DerivedCategory (ModuleCat.{0} R),
      FiniteInjectiveDimension M → SendsProductsToCoproducts M := by
  sorry

end OMA.S_mo_260457
