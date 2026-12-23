import Mathlib

/-!
# Does the category of G-equivariant sheaves have enough injectives?

Zhaoting Wei, https://mathoverflow.net/questions/320659

Every equivariant sheaf of vector spaces admits a monomorphism into an injective
equivariant sheaf. The opening sentences take the coefficients to be a field
and the base to be an arbitrary topological space, with the group acting on
the left with a jointly continuous action. In Lean, the field, group, space,
and vector spaces are taken in a common arbitrary universe.

The displayed structural maps give the source of an arrow (g, x) as g⁻¹ • x
and its target as x. The two displayed descent identities use the three faces
of G × G × X and the identity section x ↦ (1, x). The comparisons of
iterated pullbacks with pullbacks along composites are the canonical ones
obtained from composition of direct images by adjunction. Composition in
Lean is written in traversal order. Equivariant maps are the commuting
squares in the question, and both monomorphisms and injectivity are taken
in that category, as in the question's explicit extension property.

As a finite check, for the permutation action of S₃ on three points, the
face composites agree at the corresponding vertices on all 108 triples.
The permutation matrices over the field with two elements compose in the
displayed order on every basis vector, and each of the three identity arrows
acts as the identity.

Not stated here: the final comparison with sheaves on stacks, which asks how
to relate the injectivity question to another setting.
-/

namespace OMA.S_mo_320659

open CategoryTheory

universe u

section

variable (k : Type u) [Field k]

private noncomputable abbrev pullback {A B : TopCat.{u}} (f : A ⟶ B) :=
  TopCat.Sheaf.pullback (ModuleCat.{u} k) f

private noncomputable def pullbackComp {A B C : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    pullback k g ⋙ pullback k f ≅ pullback k (f ≫ g) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) g).comp
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f)).leftAdjointUniq
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) (f ≫ g))

private noncomputable def pullbackMap {A B C : TopCat.{u}}
    (f : A ⟶ B) {g h : B ⟶ C} {g' h' : A ⟶ C}
    (hg : f ≫ g = g') (hh : f ≫ h = h')
    {F : C.Sheaf (ModuleCat.{u} k)}
    (t : (pullback k g).obj F ⟶ (pullback k h).obj F) :
    (pullback k g').obj F ⟶ (pullback k h').obj F :=
  let source := pullbackComp k f g ≪≫ eqToIso (congrArg (pullback k) hg)
  let target := pullbackComp k f h ≪≫ eqToIso (congrArg (pullback k) hh)
  source.inv.app F ≫ (pullback k f).map t ≫ target.hom.app F

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

private def source : TopCat.of (G × X) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨fun p : G × X => p.1⁻¹ • p.2, continuous_fst.inv.smul continuous_snd⟩

private def target : TopCat.of (G × X) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

private def firstFace : TopCat.of (G × G × X) ⟶ TopCat.of (G × X) :=
  TopCat.ofHom ⟨fun p : G × G × X => (p.2.1, p.1⁻¹ • p.2.2),
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.inv.smul (continuous_snd.comp continuous_snd))⟩

private def middleFace : TopCat.of (G × G × X) ⟶ TopCat.of (G × X) :=
  TopCat.ofHom ⟨fun p : G × G × X => (p.1 * p.2.1, p.2.2),
    (continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)⟩

private def lastFace : TopCat.of (G × G × X) ⟶ TopCat.of (G × X) :=
  TopCat.ofHom ⟨fun p : G × G × X => (p.1, p.2.2),
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)⟩

private def identitySection : TopCat.of X ⟶ TopCat.of (G × X) :=
  TopCat.ofHom ⟨fun x : X => (1, x), continuous_const.prodMk continuous_id⟩

structure EquivariantSheaf (G X : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] where
  sheaf : (TopCat.of X).Sheaf (ModuleCat.{u} k)
  theta : (pullback k (source (G := G) (X := X))).obj sheaf ≅
    (pullback k (target (G := G) (X := X))).obj sheaf
  cocycle :
    pullbackMap k firstFace rfl rfl theta.hom ≫
      pullbackMap k lastFace
        (show lastFace ≫ source = firstFace ≫ target from rfl) rfl theta.hom =
    pullbackMap k middleFace
      (show middleFace ≫ source = firstFace ≫ source from by
        apply TopCat.hom_ext
        ext p
        change (p.1 * p.2.1)⁻¹ • p.2.2 = p.2.1⁻¹ • (p.1⁻¹ • p.2.2)
        rw [mul_inv_rev, mul_smul])
      (show middleFace ≫ target = lastFace ≫ target from rfl) theta.hom
  unit :
    pullbackMap k identitySection
        (show identitySection ≫ source = 𝟙 (TopCat.of X) from by
          apply TopCat.hom_ext
          ext x
          change (1 : G)⁻¹ • x = x
          simp)
        (show identitySection ≫ target = 𝟙 (TopCat.of X) from rfl) theta.hom =
      𝟙 ((pullback k (𝟙 (TopCat.of X))).obj sheaf)

variable {k}

private def equivariantHom (F H : EquivariantSheaf k G X) :=
  {f : F.sheaf ⟶ H.sheaf //
    (pullback k source).map f ≫ H.theta.hom = F.theta.hom ≫ (pullback k target).map f}

noncomputable instance : Category (EquivariantSheaf k G X) where
  Hom := equivariantHom
  id F := ⟨𝟙 F.sheaf, by simp⟩
  comp f g := ⟨f.val ≫ g.val, by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, g.property,
      ← Category.assoc, f.property, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

end

theorem main :
    ∀ (k G X : Type u) [Field k] [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X],
      EnoughInjectives (EquivariantSheaf k G X) := by
  sorry

end OMA.S_mo_320659
