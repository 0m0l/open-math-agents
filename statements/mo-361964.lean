import Mathlib

/-!
# Colimits in the category of formal schemes

Source: https://mathoverflow.net/questions/361964
Asker: Aoi Koshigaya
Credit: @evnsnclr

The first question asks whether the maps from the spectra of the discrete
rings in an inverse system exhibit the formal spectrum of its admissible
limit as their colimit in formal schemes.

The opening sentence uses an inverse system of discrete rings, so the
indexing category is cofiltered. The first paragraph asks whether Spf
commutes with colimits from the opposite category of admissible rings.
Accordingly the limit is taken in admissible rings with continuous
homomorphisms. Its projections are continuous to the discrete stages,
and its universal property tests cones from admissible rings.

The phrase formal schemes is used in the EGA sense of spaces locally
isomorphic to formal spectra of admissible rings. We use their functors
on affine schemes: the formal spectrum of a topological ring takes a
discrete test ring to the continuous homomorphisms into it. The Zariski
sheaves with open covers by these functors model formal schemes, with
natural transformations as morphisms. Ordinary affine schemes give
the corresponding covariant representables on rings. The Zariski
topology on affine tests is pulled back along Spec from the Zariski
site of schemes. The conventions for admissible rings and formal
schemes are those of https://stacks.math.columbia.edu/tag/0AHY.

Controls: For the one-stage diagrams with ring ℤ/nℤ for n = 2, 4, 8,
enumerated the possible images of 1 and checked that the unital map
compatible with the identity leg is unique. For the test tower of rings
with relation x*u + y*v = 1 and transition u ↦ u + y*u², v ↦ v - x*u²,
enumerated the points over 𝔽₂. The three nonzero base points of the plane
each have two lifts, the origin has none, and the transition preserves
each fiber.

Not stated here: the second question asks for conditions on arbitrary
diagrams of schemes and does not propose a specific criterion.
-/

namespace OMA.S_mo_361964

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

structure IsAdmissible (A : CommRingCat.{u}) (t : TopologicalSpace A) : Prop where
  topologicalRing : @IsTopologicalRing A t inferInstance
  separated : @T2Space A t
  complete :
    letI : TopologicalSpace A := t
    letI : IsTopologicalRing A := topologicalRing
    @CompleteSpace A (IsTopologicalAddGroup.rightUniformSpace A)
  idealBasis : ∀ U : Set A, @IsOpen A t U → (0 : A) ∈ U →
    ∃ I : Ideal A, @IsOpen A t (I : Set A) ∧ (I : Set A) ⊆ U
  idealOfDefinition : ∃ I : Ideal A, @IsOpen A t (I : Set A) ∧
    ∀ J : Ideal A, @IsOpen A t (J : Set A) → ∃ n : ℕ, I ^ n ≤ J

abbrev AffinePresheaf := CommRingCat.{u} ⥤ Type u

def ContinuousToDiscrete {A B : Type u} (t : TopologicalSpace A) (f : A → B) : Prop :=
  ∀ V : Set B, @IsOpen A t (f ⁻¹' V)

def Spf (A : CommRingCat.{u}) (t : TopologicalSpace A) : AffinePresheaf.{u} where
  obj R := {f : A ⟶ R // ContinuousToDiscrete t f.hom}
  map g := ↾fun f => ⟨f.val ≫ g, fun V => f.property (g.hom ⁻¹' V)⟩
  map_id R := by
    apply ConcreteCategory.hom_ext
    intro f
    exact Subtype.ext (Category.comp_id f.val)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro h
    exact Subtype.ext (Category.assoc h.val f g)

noncomputable abbrev affineZariski :=
  AlgebraicGeometry.Scheme.Spec.restrictedTopology AlgebraicGeometry.Scheme.zariskiTopology

def OpenPullback {G F : AffinePresheaf.{u}} (ι : G ⟶ F)
    {R : CommRingCat.{u}} (x : F.obj R) (U : Set (PrimeSpectrum R)) : Prop :=
  IsOpen U ∧ ∀ (S : CommRingCat.{u}) (f : R ⟶ S),
    F.map f x ∈ Set.range (ι.app S) ↔ Set.range (PrimeSpectrum.comap f.hom) ⊆ U

def IsOpenChart {G F : AffinePresheaf.{u}} (ι : G ⟶ F) : Prop :=
  (∀ R, Function.Injective (ι.app R)) ∧
  ∀ (R : CommRingCat.{u}) (x : F.obj R), ∃ U, OpenPullback ι x U

def IsFormalScheme (F : AffinePresheaf.{u}) : Prop :=
  Presheaf.IsSheaf affineZariski (unopUnop CommRingCat ⋙ F) ∧
  ∀ (R : CommRingCat.{u}) (x : F.obj R) (p : PrimeSpectrum R),
    ∃ (A : CommRingCat.{u}) (t : TopologicalSpace A) (ι : Spf A t ⟶ F)
      (U : Set (PrimeSpectrum R)),
      IsAdmissible A t ∧ IsOpenChart ι ∧ OpenPullback ι x U ∧ p ∈ U

structure IsAdmissibleLimit {J : Type v} [Category.{w} J] {D : J ⥤ CommRingCat.{u}}
    (c : Cone D) (t : TopologicalSpace c.pt) : Prop where
  admissible : IsAdmissible c.pt t
  continuousProjections : ∀ j, ContinuousToDiscrete t (c.π.app j).hom
  lifts : ∀ (b : Cone D) (tb : TopologicalSpace b.pt), IsAdmissible b.pt tb →
    (∀ j, ContinuousToDiscrete tb (b.π.app j).hom) →
    ∃! f : b.pt ⟶ c.pt, @Continuous b.pt c.pt tb t f.hom ∧
      ∀ j, f ≫ c.π.app j = b.π.app j

def spectrumLeg {J : Type v} [Category.{w} J] {D : J ⥤ CommRingCat.{u}}
    (c : Cone D) {t : TopologicalSpace c.pt} (h : IsAdmissibleLimit c t) (j : J) :
    coyoneda.obj (op (D.obj j)) ⟶ Spf c.pt t :=
  coyonedaEquiv.symm ⟨c.π.app j, h.continuousProjections j⟩

theorem main :
    ∀ (J : Type v) [Category.{w} J] [IsCofiltered J]
      (D : J ⥤ CommRingCat.{u}) (c : Cone D)
      (t : TopologicalSpace c.pt) (h : IsAdmissibleLimit c t),
      ∀ s : Cocone (D.op ⋙ coyoneda), IsFormalScheme s.pt →
      ∃! f : Spf c.pt t ⟶ s.pt,
        ∀ j, spectrumLeg c h j.unop ≫ f = s.ι.app j := by
  sorry

end OMA.S_mo_361964
