import Mathlib

open AlgebraicGeometry CategoryTheory Limits Opposite

/-!
# Descent of formal affine morphisms

Source: https://mathoverflow.net/questions/500587

Suppose `F` is a formal scheme over an affine scheme `S` such that on a Zariski (alternatively
etale, fppf, or fpqc) cover `{U_i -> S}` of `S` the base-changed formal schemes `F|_{U_i}` are
formal affine schemes (completions of affine schemes at closed subsets with quasi-compact
complement). Does it follow that `F` itself is a formal affine scheme?

We formalize the formal completion `formalCompletion X Z` of a scheme `X` along a subset `Z` via
its functor of points on `Scheme.{u}` (sending `T` to scheme morphisms `g : T ⟶ X` with
set-theoretic image in `Z`), formal affine schemes `IsFormalAffine` (presheaves isomorphic to the
formal completion of an affine scheme at a closed subset with quasi-compact complement), formal
schemes `IsFormalScheme` (fpqc sheaves admitting a Zariski-locally surjective family of relatively
representable open immersions from formal affine schemes), base change `restrictAlong` along each
leg `U_i ⟶ S` of a cover, and the descent assertion across all four topologies (Zariski, etale,
fppf, and fpqc).
-/

namespace OMA.S_mo_500587

universe u v

/-- The formal completion of a scheme `X` along a subset `Z` of its underlying topological space,
defined as the subfunctor of `yoneda.obj X` consisting of morphisms `g : T ⟶ X` whose
set-theoretic image is contained in `Z`. -/
def formalCompletion (X : Scheme.{u}) (Z : Set X) : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := { g : T.unop ⟶ X // Set.range g.base ⊆ Z }
  map f := TypeCat.ofHom fun x =>
    ⟨f.unop ≫ x.1, fun _ ⟨t, ht⟩ =>
      x.2 ⟨f.unop.base t, Eq.trans (Scheme.Hom.comp_apply f.unop x.1 t).symm ht⟩⟩
  map_id T := ConcreteCategory.hom_ext _ _ fun (x : { g : T.unop ⟶ X // Set.range g.base ⊆ Z }) =>
    Subtype.ext (Category.id_comp x.1)
  map_comp {T₁ _ _} f g := ConcreteCategory.hom_ext _ _
    fun (x : { h : T₁.unop ⟶ X // Set.range h.base ⊆ Z }) =>
      Subtype.ext (Category.assoc g.unop f.unop x.1)

/-- A presheaf on `Scheme.{u}` is a formal affine scheme if it is isomorphic to the formal
completion of an affine scheme `X` at a closed subset `Z` whose complement `Zᶜ` is
quasi-compact. -/
def IsFormalAffine (F : Scheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (X : Scheme.{u}) (_ : IsAffine X) (Z : Set X),
    IsClosed Z ∧ IsCompact Zᶜ ∧ Nonempty (F ≅ formalCompletion X Z)

/-- A presheaf `F` on `Scheme.{u}` is a formal scheme if it is an fpqc sheaf admitting a
Zariski-locally surjective covering by relatively representable open immersions from formal
affine schemes. -/
def IsFormalScheme (F : Scheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  Presheaf.IsSheaf Scheme.fpqcTopology F ∧
    ∃ (α : Type u) (G : α → Scheme.{u}ᵒᵖ ⥤ Type u) (j : (a : α) → G a ⟶ F),
      (∀ a, IsFormalAffine (G a)) ∧
      (∀ a, IsOpenImmersion.presheaf (j a)) ∧
      (∀ (K : Scheme.{u}) (x : F.obj (op K)),
        ∃ (𝒰 : K.Cover.{u} Scheme.zariskiPrecoverage),
          ∀ k : 𝒰.I₀, ∃ (a : α) (y : (G a).obj (op (𝒰.X k))),
            (j a).app (op (𝒰.X k)) y = F.map (𝒰.f k).op x)

/-- Base change (restriction) of a presheaf `F` over `S` along a scheme morphism `f : U ⟶ S`. -/
noncomputable def restrictAlong {F : Scheme.{u}ᵒᵖ ⥤ Type u} {S U : Scheme.{u}}
    (p : F ⟶ yoneda.obj S) (f : U ⟶ S) : Scheme.{u}ᵒᵖ ⥤ Type u :=
  pullback p (yoneda.map f)

/-- If `F` is a formal scheme over an affine scheme `S` whose base changes `F|_{U_i}` along a
Zariski (and likewise etale, fppf, or fpqc) cover `{U_i ⟶ S}` of `S` are formal affine schemes,
then `F` itself is a formal affine scheme. -/
theorem main :
    (∀ (S : Scheme.{u}) [IsAffine S] (F : Scheme.{u}ᵒᵖ ⥤ Type u) (_ : IsFormalScheme F)
      (p : F ⟶ yoneda.obj S) (𝒰 : S.Cover.{v} Scheme.zariskiPrecoverage),
      (∀ i : 𝒰.I₀, IsFormalAffine (restrictAlong p (𝒰.f i))) → IsFormalAffine F) ∧
    (∀ (S : Scheme.{u}) [IsAffine S] (F : Scheme.{u}ᵒᵖ ⥤ Type u) (_ : IsFormalScheme F)
      (p : F ⟶ yoneda.obj S) (𝒰 : S.Cover.{v} Scheme.etalePrecoverage),
      (∀ i : 𝒰.I₀, IsFormalAffine (restrictAlong p (𝒰.f i))) → IsFormalAffine F) ∧
    (∀ (S : Scheme.{u}) [IsAffine S] (F : Scheme.{u}ᵒᵖ ⥤ Type u) (_ : IsFormalScheme F)
      (p : F ⟶ yoneda.obj S) (𝒰 : S.Cover.{v} Scheme.fppfPrecoverage),
      (∀ i : 𝒰.I₀, IsFormalAffine (restrictAlong p (𝒰.f i))) → IsFormalAffine F) ∧
    (∀ (S : Scheme.{u}) [IsAffine S] (F : Scheme.{u}ᵒᵖ ⥤ Type u) (_ : IsFormalScheme F)
      (p : F ⟶ yoneda.obj S) (𝒰 : S.Cover.{v} Scheme.fpqcPrecoverage),
      (∀ i : 𝒰.I₀, IsFormalAffine (restrictAlong p (𝒰.f i))) → IsFormalAffine F) := by
  sorry

end OMA.S_mo_500587
