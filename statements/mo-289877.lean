import Mathlib

/-!
# MathOverflow 289877 — When is the stable category abelian

Source: https://mathoverflow.net/questions/289877

This formalizes the post's first concrete question: whether there exists an Artin algebra of
dominant dimension zero whose stable category of finitely generated left modules modulo projectives
is abelian.
-/

namespace OMA.S_mo_289877

open CategoryTheory

/-- The full subcategory of finitely generated left `A`-modules. -/
abbrev FGMod (A : Type) [Ring A] :=
  ObjectProperty.FullSubcategory (fun M : ModuleCat.{0} A => Module.Finite A M)

/-- Two morphisms of finitely generated `A`-modules are stably equivalent when their difference
factors through a finitely generated projective left `A`-module. -/
def stableRel (A : Type) [Ring A] : HomRel (FGMod A) :=
  fun _ _ f g =>
    ∃ (Q : FGMod A), Module.Projective A Q.obj ∧
      ∃ (u : _ ⟶ Q) (v : Q ⟶ _), f.hom.hom - g.hom.hom = (u ≫ v).hom.hom

/-- The stable module category of finitely generated left `A`-modules modulo projectives. -/
abbrev StableMod (A : Type) [Ring A] := Quotient (stableRel A)

/-- An Artin algebra `A` has dominant dimension zero iff its left regular module does not embed
into any finitely generated projective-injective left `A`-module (equivalently, the injective hull
of `A` is not projective). -/
def HasDomDimZero (A : Type) [Ring A] : Prop :=
  ¬ ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module A Q),
      Module.Finite A Q ∧ Module.Projective A Q ∧ Module.Injective A Q ∧
        ∃ j : A →ₗ[A] Q, Function.Injective j

/-- Does there exist an Artin algebra of dominant dimension zero whose stable category of finitely
generated modules modulo projectives is abelian? -/
theorem main :
    ∃ (R A : Type) (_ : CommRing R) (_ : IsArtinianRing R) (_ : Ring A) (_ : Algebra R A),
      Module.Finite R A ∧ HasDomDimZero A ∧ Nonempty (Abelian (StableMod A)) := by
  sorry

end OMA.S_mo_289877
