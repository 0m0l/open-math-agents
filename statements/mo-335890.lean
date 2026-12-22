import Mathlib

/-!
# Stable m-Calabi Yau property for Frobenius categories

Mare asked whether stable Hom-finiteness and equality of the dimensions
of stable Hom(X, Y) and stable Hom(Y, Ω⁻ᵐ X) for every pair X, Y in a
Frobenius category imply that its stable category is m-Calabi Yau.
https://mathoverflow.net/questions/335890

The question uses dimension and duality over a common coefficient field.
Here the field is arbitrary, Hom-finite means finite-dimensional over that
field, and D is the linear dual. The phrase Frobenius category means a
Quillen exact category with enough relative projectives and injectives,
which coincide. The expression stable category is implemented by a full,
essentially surjective additive quotient functor whose kernel consists exactly
of the maps factoring through relative projectives. This allows a category
equivalent to the quotient as its presentation.

The expression Ω⁻ᵐ uses the m-th power of the stable suspension for any
integer m, since the question specifies no range. Suspension is the linear
autoequivalence presented by conflations into relative injectives with the
induced action on maps.
Functorial duality is a family of linear equivalences natural in both
variables. Naturality is stated on the stable category, whose objects are
all represented by objects of the original category.

Not stated here: a separate specialization to modules over a Frobenius
algebra, which the question singles out as a case of the general claim.

Numerical controls used the untwisted and Frobenius-twisted dual numbers
over 𝔽₄, viewed as algebras over 𝔽₂, at m = 1. For the simple L, its double
L ⊕ L, and the regular module P, enumeration of Hom modulo maps through P
gave the same symmetric dimension matrix in both cases, with rows
(2, 4, 0), (4, 8, 0), (0, 0, 0). The chosen suspension sends L to L.
Lifting endomorphisms of L along L → P → L gave the identity action in the
untwisted case and the squaring action in the twisted case. Of the six
invertible 𝔽₂-linear maps from the dual of the stable endomorphism space
of L to that space, three passed both naturality tests in the untwisted
case and zero passed in the twisted case.
-/

namespace OMA.S_mo_335890

open CategoryTheory CategoryTheory.Limits

section Exact

variable {C : Type*} [Category C] [Preadditive C]

/-- The Quillen exact structure, given by its class of kernel-cokernel pairs. -/
structure ExactStructure (C : Type*) [Category C] [Preadditive C] where
  conflation : ∀ {X Y Z : C}, (X ⟶ Y) → (Y ⟶ Z) → Prop
  kernel_cokernel : ∀ {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}, conflation i p →
    ∃ w : i ≫ p = 0, Nonempty (IsLimit (KernelFork.ofι i w)) ∧
      Nonempty (IsColimit (CokernelCofork.ofπ p w))
  iso_closed : ∀ {X Y Z X' Y' Z' : C}
    {i : X ⟶ Y} {p : Y ⟶ Z} {i' : X' ⟶ Y'} {p' : Y' ⟶ Z'},
    conflation i p → ∀ (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z'),
      i ≫ b.hom = a.hom ≫ i' → p ≫ c.hom = b.hom ≫ p' → conflation i' p'
  id_inflation : ∀ X : C, ∃ (Z : C) (p : X ⟶ Z), conflation (𝟙 X) p
  id_deflation : ∀ Z : C, ∃ (X : C) (i : X ⟶ Z), conflation i (𝟙 Z)
  comp_inflation : ∀ {W X Y Z Z' : C} {i : W ⟶ X} {j : X ⟶ Y}
    {p : X ⟶ Z} {q : Y ⟶ Z'}, conflation i p → conflation j q →
      ∃ (V : C) (r : Y ⟶ V), conflation (i ≫ j) r
  comp_deflation : ∀ {W W' X Y Z : C} {i : W ⟶ X} {j : W' ⟶ Y}
    {p : X ⟶ Y} {q : Y ⟶ Z}, conflation i p → conflation j q →
      ∃ (V : C) (r : V ⟶ X), conflation r (p ≫ q)
  pushout_inflation : ∀ {X Y Z X' : C} {i : X ⟶ Y} {p : Y ⟶ Z},
    conflation i p → ∀ f : X ⟶ X',
      ∃ (Y' Z' : C) (g : Y ⟶ Y') (i' : X' ⟶ Y') (p' : Y' ⟶ Z'),
        IsPushout i f g i' ∧ conflation i' p'
  pullback_deflation : ∀ {X Y Z Z' : C} {i : X ⟶ Y} {p : Y ⟶ Z},
    conflation i p → ∀ f : Z' ⟶ Z,
      ∃ (X' Y' : C) (g : Y' ⟶ Y) (i' : X' ⟶ Y') (p' : Y' ⟶ Z'),
        IsPullback g p' p f ∧ conflation i' p'

def ExactStructure.IsProjective (E : ExactStructure C) (P : C) : Prop :=
  ∀ {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}, E.conflation i p →
    ∀ f : P ⟶ Z, ∃ g : P ⟶ Y, g ≫ p = f

def ExactStructure.IsInjective (E : ExactStructure C) (I : C) : Prop :=
  ∀ {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}, E.conflation i p →
    ∀ f : X ⟶ I, ∃ g : Y ⟶ I, i ≫ g = f

structure ExactStructure.IsFrobenius (E : ExactStructure C) : Prop where
  enough_projectives : ∀ Z : C, ∃ (X P : C) (i : X ⟶ P) (p : P ⟶ Z),
    E.IsProjective P ∧ E.conflation i p
  enough_injectives : ∀ X : C, ∃ (I Z : C) (i : X ⟶ I) (p : I ⟶ Z),
    E.IsInjective I ∧ E.conflation i p
  projective_iff_injective : ∀ X : C, E.IsProjective X ↔ E.IsInjective X

end Exact

section Stable

variable {k C S : Type*} [Field k]
  [Category C] [Preadditive C]
  [Category S] [Preadditive S] [Linear k S]

structure IsStableQuotient (E : ExactStructure C) (Q : C ⥤ S) : Prop where
  additive : Q.Additive
  full : Q.Full
  essSurj : Q.EssSurj
  kernel : ∀ {X Y : C} (f : X ⟶ Y), Q.map f = 0 ↔
    ∃ (P : C) (g : X ⟶ P) (h : P ⟶ Y), E.IsProjective P ∧ f = g ≫ h

structure IsStableSuspension (E : ExactStructure C) (Q : C ⥤ S) (susp : S ≌ S) where
  linear : susp.functor.Linear k
  injectiveObject : C → C
  cokernelObject : C → C
  ι : ∀ X, X ⟶ injectiveObject X
  π : ∀ X, injectiveObject X ⟶ cokernelObject X
  injective : ∀ X, E.IsInjective (injectiveObject X)
  conflation : ∀ X, E.conflation (ι X) (π X)
  iso : ∀ X, Q.obj (cokernelObject X) ≅ susp.functor.obj (Q.obj X)
  map_eq : ∀ {X Y : C} (f : X ⟶ Y) (g : injectiveObject X ⟶ injectiveObject Y)
    (h : cokernelObject X ⟶ cokernelObject Y),
    f ≫ ι Y = ι X ≫ g → g ≫ π Y = π X ≫ h →
      Q.map h ≫ (iso Y).hom = (iso X).hom ≫ susp.functor.map (Q.map f)

def HasCalabiYauDuality (k : Type*) [Field k] {S : Type*}
    [Category S] [Preadditive S] [Linear k S] (T : S ⥤ S) : Prop :=
  ∃ α : ∀ X Y : S, Module.Dual k (X ⟶ Y) ≃ₗ[k] (Y ⟶ T.obj X),
    (∀ {X X' Y : S} (a : X ⟶ X') (ℓ : Module.Dual k (X ⟶ Y)),
      α X' Y (ℓ.comp (Linear.leftComp k Y a)) = α X Y ℓ ≫ T.map a) ∧
    (∀ {X Y Y' : S} (b : Y' ⟶ Y) (ℓ : Module.Dual k (X ⟶ Y)),
      α X Y' (ℓ.comp (Linear.rightComp k X b)) = b ≫ α X Y ℓ)

theorem main :
    ∀ [HasFiniteBiproducts C] (E : ExactStructure C) (frobenius : E.IsFrobenius)
    (Q : C ⥤ S) (stable : IsStableQuotient E Q)
    (susp : S ≌ S) (suspension : IsStableSuspension (k := k) E Q susp) (m : ℤ)
    (homFinite : ∀ X Y : C, FiniteDimensional k (Q.obj X ⟶ Q.obj Y))
    (dim_eq : ∀ X Y : C, Module.finrank k (Q.obj X ⟶ Q.obj Y) =
      Module.finrank k (Q.obj Y ⟶ (susp ^ m).functor.obj (Q.obj X))),
    HasCalabiYauDuality k (susp ^ m).functor := by
  sorry

end Stable

end OMA.S_mo_335890
