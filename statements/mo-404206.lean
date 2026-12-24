import Mathlib

/-!
# Modules on a stack in the big étale site

Source: https://mathoverflow.net/questions/404206

For a stack `X` on the big étale site of schemes over a scheme `S`, is the
category of sheaves of `O_X`-modules on `(Sch/X)_ét` equivalent to the category
of morphisms of fibred categories from `X` to `MOD_O`?
Here `O_X(T,t) = Γ(T,O_T)` and the covering families are the étale covering
families on the underlying schemes. We use the big site indicated in the
question. Its objects admit arbitrary maps to `X`; étaleness is a condition
on the covering arrows. All linear maps are allowed as module morphisms.

We model a map to `MOD_O` as a compatible family of modules on the big slice
sites over the objects of `X`. For a category fibred in groupoids, the
projection `Over x ⥤ Over (p.obj x)` is an equivalence of sites: take a
cartesian lift to obtain an object above a given arrow, and use the
cartesian lift's universal property for arrows of the slices. Thus we use
`Over x` as the presentation of the slice over `p.obj x`.

A family on these slices is encoded by a presheaf of modules on `Arrow C`,
where `C` is the total category of `X`. The square with right side an
identity gives the module restriction inside one slice. The square with
left side an identity gives the transition isomorphism between slices.
Every square factors into these two kinds of squares. Functoriality gives
naturality and the cocycle condition. Linear natural transformations of
these presheaves give the 2-morphisms over the base. The equivalence only
uses the induced site and the slice presentation, so the descent property
of the input stack is not required separately.
-/

namespace OMA.S_mo_404206

open AlgebraicGeometry CategoryTheory Opposite

universe u v w m

variable {C : Type v} [Category.{w} C]

/-- Include the slice over `x` as the arrows ending at `x`. -/
def slice (x : C) : Over x ⥤ Arrow C where
  obj a := Arrow.mk a.hom
  map f := Arrow.homMk' f.left (𝟙 x) (by simpa using Over.w f)
  map_id a := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- Sheaves of modules on the total site. The ring is the pullback of the
base structure ring and the sheaf condition is on the underlying groups. -/
abbrev Modules (J : GrothendieckTopology C) (R : Cᵒᵖ ⥤ RingCat.{u}) :=
  ObjectProperty.FullSubcategory (fun M : PresheafOfModules.{m} R =>
    Presheaf.IsSheaf J M.presheaf)

/-- The category of cartesian families of modules on the localized sites. -/
abbrev CartesianFamilies (J : GrothendieckTopology C) (R : Cᵒᵖ ⥤ RingCat.{u}) :=
  ObjectProperty.FullSubcategory (fun M : PresheafOfModules.{m} (Arrow.leftFunc.op ⋙ R) =>
    (∀ x : C, Presheaf.IsSheaf (J.over x) ((slice x).op ⋙ M.presheaf)) ∧
    (∀ ⦃a b : Arrow C⦄ (f : a ⟶ b), IsIso f.left → IsIso (M.presheaf.map f.op)))

/-- The big étale topology on the total category of a stack over `S`. -/
def totalTopology {S : Scheme.{u}} (p : C ⥤ Over S) : GrothendieckTopology C :=
  p.restrictedTopology (S.overGrothendieckTopology @Etale)

/-- Pull back the presheaf of global sections of the structure sheaf. -/
def structureRing {S : Scheme.{u}} (p : C ⥤ Over S) : Cᵒᵖ ⥤ RingCat.{u} :=
  (p ⋙ Over.forget S).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat

/-- The categories in the question are equivalent. -/
theorem main :
    ∀ (S : Scheme.{u}) (p : C ⥤ Over S) [p.IsFibered],
    (∀ ⦃x y : C⦄ (f : x ⟶ y), p.IsStronglyCartesian (p.map f) f) →
    Nonempty
      (Modules.{u, v, w, m} (totalTopology p) (structureRing p) ≌
        CartesianFamilies.{u, v, w, m} (totalTopology p) (structureRing p)) := by
  sorry

end OMA.S_mo_404206
