import Mathlib

/-!
Source: https://mathoverflow.net/questions/489562

Let X be a scheme over ℤ[1/n], Z a closed subscheme, and U its open
complement. The supported class c₁(L,s) in H²_Z(X,Λ(1)) gives a morphism
Λ_Z = Λ_X/Λ_U ⟶ Λ_X(1)[2] in the bounded below derived category of
étale Λ-modules on X, where Λ = ℤ/n. Here Λ_U denotes extension by zero
to X, and the quotient is the sheaf on X supported on Z.

We formalize the identification carrying the class to this morphism. We characterize the Tate twist F = Λ(1) by its underlying presheaf of
abelian groups, the n-th roots of unity on each étale X-scheme. The input is the supported class, after the
Kummer construction. An open U specifies the closed support by its
complement, since the support depends only on the underlying closed set.

The free Λ-module sheaves on the representable presheaves of X and U
represent sections over X and U. For X this is the constant free rank-one
sheaf, and for U it is its extension by zero. Restriction on sections is
precomposition with the map between these free sheaves. We compute H²_Z
by taking the kernel of that restriction in each term of an injective
resolution and then taking cohomology in degree two.
-/

namespace OMA.S_mo_489562

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

noncomputable section

abbrev Coeff (n : ℕ) := ModuleCat.{u} (ULift.{u} (ZMod n))

abbrev EtaleModules (n : ℕ) (X : Scheme.{u}) :=
  Sheaf X.smallEtaleTopology (Coeff.{u} n)

def rootsMap (n : ℕ) {R S : CommRingCat.{u}} (f : R ⟶ S) :
    rootsOfUnity n R →* rootsOfUnity n S :=
  ((Units.map f.hom.toMonoidHom).comp (rootsOfUnity n R).subtype).codRestrict
    (rootsOfUnity n S) (fun x ↦ map_rootsOfUnity (Units.map f.hom.toMonoidHom) n
      ⟨x.val, x.property, rfl⟩)

def rootsFunctor (n : ℕ) : CommRingCat.{u} ⥤ AddCommGrpCat.{u} where
  obj R := AddCommGrpCat.of (Additive ↥(rootsOfUnity n R))
  map f := AddCommGrpCat.ofHom (rootsMap n f).toAdditive
  map_id R := by
    ext x
    apply rootsOfUnity.coe_injective
    rfl
  map_comp f g := by
    ext x
    apply rootsOfUnity.coe_injective
    rfl

def tatePresheaf (n : ℕ) (X : Scheme.{u}) :
    X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙ rootsFunctor n

def freeSheaf (n : ℕ) (X : Scheme.{u}) : X.Etale ⥤ EtaleModules n X :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free (ULift.{u} (ZMod n))) ⋙
    presheafToSheaf X.smallEtaleTopology _

def whole (n : ℕ) (X : Scheme.{u}) : EtaleModules n X :=
  (freeSheaf n X).obj (Scheme.Etale.mk (𝟙 X))

def openToWhole (n : ℕ) {X : Scheme.{u}} (U : X.Opens) :
    (freeSheaf n X).obj (Scheme.Etale.mk U.ι) ⟶ whole n X :=
  (freeSheaf n X).map
    (MorphismProperty.Over.homMk U.ι (Category.comp_id U.ι) :
      Scheme.Etale.mk U.ι ⟶ Scheme.Etale.mk (𝟙 X))

def closedCoeff (n : ℕ) {X : Scheme.{u}} (U : X.Opens) : EtaleModules n X :=
  cokernel (openToWhole n U)

def supportedSections {n : ℕ} {X : Scheme.{u}} (U : X.Opens)
    (F : EtaleModules n X) : AddSubgroup (whole n X ⟶ F) :=
  (Preadditive.leftComp F (openToWhole n U)).ker

def supportedComplex {n : ℕ} {X : Scheme.{u}} (U : X.Opens)
    (I : CochainComplex (EtaleModules n X) ℤ) : CochainComplex AddCommGrpCat.{u + 1} ℤ where
  X k := AddCommGrpCat.of ↥(supportedSections U (I.X k))
  d k l := AddCommGrpCat.ofHom
    (((Preadditive.rightComp (whole n X) (I.d k l)).domRestrict
      (supportedSections U (I.X k))).codRestrict (supportedSections U (I.X l))
      (fun f ↦ by
        have hf : openToWhole n U ≫ f.val = 0 := f.property
        change openToWhole n U ≫ (f.val ≫ I.d k l) = 0
        rw [← Category.assoc, hf, zero_comp]))
  shape k l h := by
    apply ConcreteCategory.hom_ext
    intro f
    apply Subtype.ext
    change f.val ≫ I.d k l = 0
    rw [I.shape k l h, comp_zero]
  d_comp_d' k l m _ _ := by
    apply ConcreteCategory.hom_ext
    intro f
    apply Subtype.ext
    change (f.val ≫ I.d k l) ≫ I.d l m = 0
    rw [Category.assoc, I.d_comp_d, comp_zero]

structure Resolution {n : ℕ} {X : Scheme.{u}} (F : EtaleModules n X) where
  complex : CochainComplex (EtaleModules n X) ℤ
  ι : (CochainComplex.singleFunctor _ 0).obj F ⟶ complex
  quasiIso : QuasiIso ι
  injective : ∀ k, Injective (complex.X k)
  nonnegative : complex.IsStrictlyGE 0

def resolution {n : ℕ} {X : Scheme.{u}} (F : EtaleModules n X) : Resolution F := by
  let K := (CochainComplex.singleFunctor _ 0).obj F
  have : K.IsStrictlyGE 0 := inferInstance
  have h : ∃ _ : Resolution F, True := by
    obtain ⟨I, i, hq, hi, hn⟩ :=
      CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K 0
    exact ⟨⟨I, i, hq, hi, hn⟩, trivial⟩
  exact h.choose

abbrev supportedH2 {n : ℕ} {X : Scheme.{u}} (U : X.Opens)
    {F : EtaleModules n X} (I : Resolution F) :=
  (supportedComplex U I.complex).homology 2

local instance {n : ℕ} {X : Scheme.{u}} : HasDerivedCategory (EtaleModules n X) :=
  HasDerivedCategory.standard _

def inDegreeZero {n : ℕ} {X : Scheme.{u}} (F : EtaleModules n X) :
    DerivedCategory.Plus (EtaleModules n X) :=
  ⟨(DerivedCategory.singleFunctor _ 0).obj F, ⟨0, inferInstance⟩⟩

theorem main :
    ∀ (n : ℕ) (_hn : 0 < n) (X : Scheme.{u})
      (_base : X ⟶ Spec (CommRingCat.of (ULift.{u} (Localization.Away (n : ℤ)))))
      (U : X.Opens) (F : EtaleModules n X)
      (_tate : Nonempty (F.obj ⋙ forget₂ (Coeff n) AddCommGrpCat.{u} ≅ tatePresheaf n X))
      (I : Resolution F),
    Nonempty (supportedH2 U I ≃+
      (inDegreeZero (closedCoeff n U) ⟶ (inDegreeZero F)⟦(2 : ℤ)⟧)) := by
  sorry

end

end OMA.S_mo_489562
