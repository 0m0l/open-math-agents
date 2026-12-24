import OMAStatements.S_mo_284354
import Mathlib

open CategoryTheory AlgebraicGeometry Limits Opposite
open scoped TensorProduct

namespace OMA.Disproof_mo_284354

open OMA.S_mo_284354 Polynomial

noncomputable section

/-! ### Part 1: `X = Spec ℤ[X]` is an arithmetic scheme -/

abbrev A1Ring : Type := Polynomial ℤ
abbrev A1Scheme : Scheme.{0} := Spec (.of A1Ring)

def a1StructMap : A1Scheme ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : ℤ →+* A1Ring))

private lemma isArithmeticScheme_a1 : IsArithmeticScheme A1Scheme := by
  refine ⟨a1StructMap, ?_, inferInstance, ?_, ?_, ?_⟩
  · rw [a1StructMap, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    change (algebraMap ℤ A1Ring).FiniteType
    rw [RingHom.finiteType_algebraMap]
    refine ⟨⟨{Polynomial.X}, ?_⟩⟩
    rw [Finset.coe_singleton, Algebra.adjoin_singleton_eq_range_aeval]
    ext p
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    exact ⟨p, Polynomial.aeval_X_left_apply p⟩
  · rw [a1StructMap, Flat.SpecMap_iff]
    change (algebraMap ℤ A1Ring).Flat
    rw [RingHom.flat_algebraMap_iff]
    exact Module.Flat.of_free (R := ℤ) (M := A1Ring)
  · intro x
    have hreg : IsRegularRing A1Ring := Polynomial.isRegularRing_of_isRegularRing ℤ
    have hp : x.asIdeal.IsPrime := x.isPrime
    have hloc : IsRegularLocalRing (Localization.AtPrime x.asIdeal) :=
      IsRegularRing.isRegularLocalRing_localization x.asIdeal
    have e : Localization.AtPrime x.asIdeal ≃+* A1Scheme.presheaf.stalk x :=
      (Spec.stalkIso (.of A1Ring) x).symm.commRingCatIsoToRingEquiv
    exact IsRegularLocalRing.of_ringEquiv e
  · have hdom : IsDomain Γ(A1Scheme, ⊤) :=
      Function.Injective.isDomain (Scheme.ΓSpecIso (.of A1Ring)).hom.hom
        (Scheme.ΓSpecIso (.of A1Ring)).commRingCatIsoToRingEquiv.injective
    exact isIntegral_of_isAffine_of_isDomain A1Scheme

/-! ### Part 2: `F ≅ C(-, ZMod 2)` and `H²(X, F) ≃+ F.H' 2 X_top` -/

abbrev J1 : GrothendieckTopology A1Scheme.Etale := A1Scheme.smallEtaleTopology

abbrev F2 : Sheaf J1 AddCommGrpCat.{0} :=
  (constantSheaf J1 AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ZMod 2))

/-- The terminal object `id : X → X` in `A1Scheme.Etale`. -/
abbrev topEtale : A1Scheme.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 A1Scheme) (by infer_instance)

private lemma etale_hom_ext {U V : A1Scheme.Etale} {f g : U ⟶ V} (h : f.left = g.left) :
    f = g :=
  (Scheme.Etale.forget A1Scheme ⋙ Over.forget A1Scheme).map_injective h

private lemma etale_hom_w {U V : A1Scheme.Etale} (f : U ⟶ V) :
    f.left ≫ V.hom = U.hom :=
  MorphismProperty.Over.w f

def isTerminalTopEtale : IsTerminal topEtale :=
  IsTerminal.ofUniqueHom
    (fun U ↦ MorphismProperty.Over.homMk U.hom (by change U.hom ≫ 𝟙 A1Scheme = U.hom; simp))
    (fun U m ↦ by
      apply etale_hom_ext
      have hw : m.left ≫ topEtale.hom = U.hom := etale_hom_w m
      exact (Category.comp_id m.left).symm.trans hw)

/-- `AddCommGrpCat.free.obj PUnit ≅ AddCommGrpCat.of (ULift ℤ)`. -/
def freePUnitIsoULiftZ :
    AddCommGrpCat.free.obj PUnit.{1} ≅ AddCommGrpCat.of (ULift.{0} ℤ) :=
  AddEquiv.toAddCommGrpIso
    { toFun := fun (f : FreeAbelianGroup PUnit.{1}) ↦
        FreeAbelianGroup.lift (fun _ ↦ ULift.up (1 : ℤ)) f
      invFun := fun z ↦ (z.down • FreeAbelianGroup.of PUnit.unit : FreeAbelianGroup PUnit.{1})
      left_inv := fun (f : FreeAbelianGroup PUnit.{1}) ↦ by
        refine FreeAbelianGroup.induction_on f (by simp) (fun ⟨⟩ ↦ by simp)
          (fun ⟨⟩ ↦ by simp) (fun a b ha hb ↦ ?_)
        change ((FreeAbelianGroup.lift (fun _ ↦ ULift.up (1 : ℤ)) (a + b)).down •
          FreeAbelianGroup.of PUnit.unit : FreeAbelianGroup PUnit.{1}) = a + b
        rw [map_add, ULift.add_down, add_zsmul]
        exact congrArg₂ (· + ·) ha hb
      right_inv := fun ⟨z⟩ ↦ by
        change FreeAbelianGroup.lift (fun _ ↦ ULift.up (1 : ℤ))
          (z • FreeAbelianGroup.of PUnit.unit) = ULift.up z
        rw [map_zsmul]
        exact ULift.ext _ _ (by simp)
      map_add' := fun a b ↦ map_add (FreeAbelianGroup.lift (fun _ ↦ ULift.up (1 : ℤ))) a b }

/-- Finiteness of `F2.H 2` implies finiteness of `F2.H' 2 topEtale`. -/
private lemma finite_H'_top_of_finite_H (h : Finite (F2.H 2)) : Finite (F2.H' 2 topEtale) := by
  let eYon : yoneda.obj topEtale ≅ (Functor.const _).obj PUnit :=
    NatIso.ofComponents
      (fun U ↦ Equiv.toIso
        { toFun := fun _ ↦ PUnit.unit
          invFun := fun _ ↦ isTerminalTopEtale.from U.unop
          left_inv := fun f ↦ isTerminalTopEtale.hom_ext _ f
          right_inv := fun _ ↦ rfl })
      (fun _ ↦ by ext ⟨⟩; rfl)
  let eFree : (yoneda.obj topEtale ⋙ AddCommGrpCat.free) ≅
      (Functor.const _).obj (AddCommGrpCat.of (ULift ℤ)) :=
    (Functor.isoWhiskerRight eYon AddCommGrpCat.free) ≪≫
      NatIso.ofComponents
        (fun _ ↦ freePUnitIsoULiftZ)
        (fun _ ↦ by
          change AddCommGrpCat.free.map (𝟙 PUnit.{1}) ≫ freePUnitIsoULiftZ.hom =
            freePUnitIsoULiftZ.hom ≫ 𝟙 _
          rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
  let eSh : (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
      presheafToSheaf J1 AddCommGrpCat.{0}).obj topEtale ≅
      (constantSheaf J1 AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift ℤ)) :=
    (presheafToSheaf J1 AddCommGrpCat.{0}).mapIso eFree
  let toH : F2.H' 2 topEtale → F2.H 2 :=
    fun y ↦ (Abelian.Ext.mk₀ eSh.inv).comp y (zero_add 2)
  have hinj : Function.Injective toH := fun y₁ y₂ hy ↦ by
    have hL : ∀ y : F2.H' 2 topEtale,
        (Abelian.Ext.mk₀ eSh.hom).comp (toH y) (zero_add 2) = y := fun y ↦ by
      let y' : Abelian.Ext ((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
        presheafToSheaf J1 AddCommGrpCat.{0}).obj topEtale) F2 2 := y
      change (Abelian.Ext.mk₀ eSh.hom).comp ((Abelian.Ext.mk₀ eSh.inv).comp y' (zero_add 2))
        (zero_add 2) = y'
      rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 2) (zero_add 2),
        Abelian.Ext.mk₀_comp_mk₀, eSh.hom_inv_id, Abelian.Ext.mk₀_id_comp]
    exact (hL y₁).symm.trans <|
      (congrArg (fun z ↦ (Abelian.Ext.mk₀ eSh.hom).comp z (zero_add 2)) hy).trans (hL y₂)
  exact Finite.of_injective toH hinj

/-- Continuous maps into discrete `ZMod 2` as an abelian presheaf on `A1Scheme.Etale`. -/
def C2Presheaf : A1Scheme.Etaleᵒᵖ ⥤ AddCommGrpCat.{0} :=
  (Scheme.Etale.forget A1Scheme ⋙ Over.forget _).op ⋙ continuousMapPresheafAb (ZMod 2)

abbrev EtaleProp : MorphismProperty Scheme.{0} := @Etale

private lemma isSheaf_C2Presheaf : Presheaf.IsSheaf J1 C2Presheaf := by
  have h1 : Presheaf.IsSheaf Scheme.etaleTopology (continuousMapPresheafAb (ZMod 2)) :=
    Presheaf.IsSheaf.of_le (Scheme.etaleTopology_le_proetaleTopology.trans
      Scheme.proetaleTopology_le_fpqcTopology)
      (isSheaf_fpqcTopology_continuousMapPresheafAb (ZMod 2))
  have h2 : Presheaf.IsSheaf (Scheme.etaleTopology.over A1Scheme)
      ((Over.forget A1Scheme).op ⋙ continuousMapPresheafAb (ZMod 2)) :=
    (Over.forget A1Scheme).op_comp_isSheaf_of_isSheaf _ Scheme.etaleTopology _ h1
  let _ : PreservesFiniteLimits (Scheme.Etale.forget A1Scheme) :=
    inferInstanceAs <| PreservesFiniteLimits (MorphismProperty.Over.forget EtaleProp ⊤ A1Scheme)
  let _ : RepresentablyFlat (Scheme.Etale.forget A1Scheme) :=
    flat_of_preservesFiniteLimits _
  let _ : (Scheme.Etale.forget A1Scheme).LocallyCoverDense
      (Scheme.etaleTopology.over A1Scheme) :=
    inferInstanceAs <|
      (MorphismProperty.Over.forget EtaleProp ⊤ A1Scheme).LocallyCoverDense
        (A1Scheme.overGrothendieckTopology EtaleProp)
  let _ : (Scheme.Etale.forget A1Scheme).IsContinuous J1
      (Scheme.etaleTopology.over A1Scheme) := by
    rw [Functor.isContinuous_iff_coverPreserving]
    exact ⟨fun hR ↦ Functor.mem_restrictedTopology_iff.mp hR⟩
  exact (Scheme.Etale.forget A1Scheme).op_comp_isSheaf_of_isSheaf J1
    (Scheme.etaleTopology.over A1Scheme) _ h2

/-- Continuous maps into discrete `ZMod 2` as an abelian sheaf on `A1Scheme.Etale`. -/
def C2Sheaf : Sheaf J1 AddCommGrpCat.{0} := ⟨C2Presheaf, isSheaf_C2Presheaf⟩

/-- Canonical isomorphism `F2 ≅ C2Sheaf`. -/
def isoF2C2 : F2 ≅ C2Sheaf := by
  let φpre : (Functor.const _).obj (AddCommGrpCat.of (ZMod 2)) ⟶ C2Sheaf.obj :=
    { app := fun U ↦ AddCommGrpCat.ofHom
        { toFun := fun a ↦ ContinuousMap.const _ a
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ by
        ext a
        apply ContinuousMap.ext
        intro x
        rfl }
  have hInj : Presheaf.IsLocallyInjective J1 φpre := by
    refine ⟨fun {Uop} (a b : ZMod 2) hab ↦ ?_⟩
    cases Uop with
    | op U =>
      by_cases hne : Nonempty U.left
      · obtain ⟨u⟩ := hne
        have heq : a = b := congrFun (congrArg DFunLike.coe
          (show (ContinuousMap.const U.left a : C(U.left, ZMod 2)) =
            ContinuousMap.const U.left b from hab)) u
        subst heq
        simp [J1.top_mem U]
      · have hemp : IsEmpty U.left := not_nonempty_iff.mp hne
        have hbot : (⊥ : Sieve U) ∈ J1 U := by
          have hcov : Sieve.ofArrows (fun i : Empty ↦ Empty.elim i)
              (fun i : Empty ↦ Empty.elim i) ∈ J1 U := by
            rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
            ext u
            exact hemp.elim u
          refine J1.superset_covering ?_ hcov
          rintro _ _ ⟨_, _, _, ⟨i⟩, _⟩
          exact i.elim
        refine J1.superset_covering ?_ hbot
        intro V f hf
        cases hf
  have hSurj : Presheaf.IsLocallySurjective J1 φpre := by
    refine ⟨fun {U} (g : C(U.left, ZMod 2)) ↦ ?_⟩
    let V : ZMod 2 → A1Scheme.Etale := fun c ↦
      let W : U.left.Opens := ⟨g ⁻¹' {c}, (isOpen_discrete {c}).preimage g.continuous⟩
      MorphismProperty.Over.mk ⊤ (W.ι ≫ U.hom) (by
        have : Etale W.ι := inferInstance
        have : Etale U.hom := U.prop
        infer_instance)
    let fV : ∀ c : ZMod 2, V c ⟶ U := fun c ↦
      let W : U.left.Opens := ⟨g ⁻¹' {c}, (isOpen_discrete {c}).preimage g.continuous⟩
      MorphismProperty.Over.homMk W.ι rfl
    have hmem : Sieve.ofArrows V fV ∈ J1 U := by
      rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      ext u
      simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
      refine ⟨g u, ⟨u, rfl⟩, rfl⟩
    refine J1.superset_covering ?_ hmem
    rintro Z h ⟨_, k, _, ⟨c⟩, rfl⟩
    refine ⟨c, ?_⟩
    apply ContinuousMap.ext
    intro z
    have hz : g ((fV c).left (k.left z)) = c := (k.left z).2
    exact hz.symm
  have hW : J1.W φpre := J1.W_of_isLocallyBijective φpre
  have hiso : IsIso ((presheafToSheaf J1 AddCommGrpCat.{0}).map φpre) :=
    Localization.inverts (presheafToSheaf J1 AddCommGrpCat.{0}) J1.W φpre hW
  exact (@asIso _ _ _ _ ((presheafToSheaf J1 AddCommGrpCat.{0}).map φpre) hiso) ≪≫
    asIso ((sheafificationAdjunction J1 AddCommGrpCat.{0}).counit.app C2Sheaf)

/-! ### Part 3: Mayer-Vietoris squares via `Localization.Away f` -/

abbrev AwayRing (f : A1Ring) : Type := Localization.Away f

def awayToA1 (f : A1Ring) : Spec (.of (AwayRing f)) ⟶ A1Scheme :=
  Spec.map (CommRingCat.ofHom (algebraMap A1Ring (AwayRing f)))

instance isOpenImmersion_awayToA1 (f : A1Ring) : IsOpenImmersion (awayToA1 f) :=
  AlgebraicGeometry.IsOpenImmersion.of_isLocalization f

private lemma mem_range_awayToA1_iff (f : A1Ring) (x : A1Scheme) :
    x ∈ Set.range (awayToA1 f) ↔ f ∉ x.asIdeal := by
  change x ∈ Set.range (PrimeSpectrum.comap (algebraMap A1Ring (AwayRing f))) ↔ _
  rw [PrimeSpectrum.localization_away_comap_range (AwayRing f) f]
  rfl

/-- `Spec (Localization.Away f)` as an object of `A1Scheme.Etale`. -/
abbrev awayEtale (f : A1Ring) : A1Scheme.Etale :=
  MorphismProperty.Over.mk ⊤ (awayToA1 f) (by infer_instance)

private lemma isUnit_algebraMap_away_of_dvd {f₁ f₂ : A1Ring} (hd : f₁ ∣ f₂) :
    IsUnit (algebraMap A1Ring (AwayRing f₂) f₁) :=
  isUnit_of_dvd_unit (map_dvd (algebraMap A1Ring (AwayRing f₂)) hd)
    (IsLocalization.Away.algebraMap_isUnit f₂)

/-- Ring homomorphism `Localization.Away f₁ →+* Localization.Away f₂` when `f₁ ∣ f₂`. -/
def awayRingIncl {f₁ f₂ : A1Ring} (hd : f₁ ∣ f₂) : AwayRing f₁ →+* AwayRing f₂ :=
  IsLocalization.lift (M := Submonoid.powers f₁) (g := algebraMap A1Ring (AwayRing f₂))
    (fun ⟨_, n, hn⟩ ↦ by
      dsimp only
      rw [← hn, map_pow]
      exact (isUnit_algebraMap_away_of_dvd hd).pow n)

private lemma awayRingIncl_comp_algebraMap {f₁ f₂ : A1Ring} (hd : f₁ ∣ f₂) :
    (awayRingIncl hd).comp (algebraMap A1Ring (AwayRing f₁)) = algebraMap A1Ring (AwayRing f₂) :=
  IsLocalization.lift_comp (M := Submonoid.powers f₁)
    (fun ⟨_, n, hn⟩ ↦ by
      dsimp only
      rw [← hn, map_pow]
      exact (isUnit_algebraMap_away_of_dvd hd).pow n)

/-- Inclusion `Spec(ℤ[X]_f₂) ⟶ Spec(ℤ[X]_f₁)` in `A1Scheme.Etale` when `f₁ ∣ f₂`. -/
def awayIncl {f₁ f₂ : A1Ring} (hd : f₁ ∣ f₂) : awayEtale f₂ ⟶ awayEtale f₁ :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (awayRingIncl hd))) (by
    change Spec.map (CommRingCat.ofHom (awayRingIncl hd)) ≫ awayToA1 f₁ = awayToA1 f₂
    rw [awayToA1, awayToA1, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (awayRingIncl_comp_algebraMap hd))

/-- Inclusion `Spec(ℤ[X]_f) ⟶ topEtale`. -/
def awayToTop (f : A1Ring) : awayEtale f ⟶ topEtale :=
  MorphismProperty.Over.homMk (awayToA1 f) (by
    change awayToA1 f ≫ 𝟙 A1Scheme = awayToA1 f
    simp)

private instance mono_awayToTop (f : A1Ring) : Mono (awayToTop f) := by
  constructor
  intro Z a b hab
  apply etale_hom_ext
  have h1 : a.left ≫ awayToA1 f = b.left ≫ awayToA1 f :=
    congrArg (fun m ↦ m.left) hab
  exact (cancel_mono (awayToA1 f)).mp h1

/-- The commutative square of basic opens for `U₀ = D(2)` and `U₁ = D(g)`. -/
def mvRawSquare (g : A1Ring) : Square A1Scheme.Etale where
  X₁ := awayEtale (2 * g)
  X₂ := awayEtale 2
  X₃ := awayEtale g
  X₄ := topEtale
  f₁₂ := awayIncl (dvd_mul_right 2 g)
  f₁₃ := awayIncl (dvd_mul_left g 2)
  f₂₄ := awayToTop 2
  f₃₄ := awayToTop g
  fac := by
    apply etale_hom_ext
    have h1 : (awayIncl (dvd_mul_right 2 g)).left ≫ awayToA1 2 = awayToA1 (2 * g) :=
      etale_hom_w (awayIncl (dvd_mul_right 2 g))
    have h2 : (awayIncl (dvd_mul_left g 2)).left ≫ awayToA1 g = awayToA1 (2 * g) :=
      etale_hom_w (awayIncl (dvd_mul_left g 2))
    exact h1.trans h2.symm

private lemma mvRawSquare_isPullback (g : A1Ring) : (mvRawSquare g).IsPullback := by
  refine Square.IsPullback.mk _ (PullbackCone.IsLimit.mk _
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ _ ↦ ?_))
  · have hfac2 : s.fst.left ≫ awayToA1 2 = s.pt.hom := etale_hom_w s.fst
    have hfacg : s.snd.left ≫ awayToA1 g = s.pt.hom := etale_hom_w s.snd
    have hrange : Set.range s.pt.hom ⊆ Set.range (awayToA1 (2 * g)) := by
      rintro _ ⟨z, rfl⟩
      rw [mem_range_awayToA1_iff]
      have h2 : (2 : A1Ring) ∉ (s.pt.hom z).asIdeal := by
        rw [← mem_range_awayToA1_iff]
        exact ⟨s.fst.left z, by rw [← hfac2]; rfl⟩
      have hg : g ∉ (s.pt.hom z).asIdeal := by
        rw [← mem_range_awayToA1_iff]
        exact ⟨s.snd.left z, by rw [← hfacg]; rfl⟩
      exact fun hmul ↦ (s.pt.hom z).isPrime.mul_mem_iff_mem_or_mem.mp hmul |>.elim h2 hg
    let l : s.pt.left ⟶ Spec (.of (AwayRing (2 * g))) :=
      IsOpenImmersion.lift (awayToA1 (2 * g)) s.pt.hom hrange
    exact MorphismProperty.Over.homMk l
      (IsOpenImmersion.lift_fac (awayToA1 (2 * g)) s.pt.hom hrange)
  · apply etale_hom_ext
    apply (cancel_mono (awayToA1 2)).mp
    have hw : (awayIncl (dvd_mul_right 2 g)).left ≫ awayToA1 2 = awayToA1 (2 * g) :=
      etale_hom_w (awayIncl (dvd_mul_right 2 g))
    exact (Category.assoc _ _ _).trans <|
      (congrArg (fun φ ↦ IsOpenImmersion.lift (awayToA1 (2 * g)) s.pt.hom _ ≫ φ) hw).trans <|
      (IsOpenImmersion.lift_fac (awayToA1 (2 * g)) s.pt.hom _).trans (etale_hom_w s.fst).symm
  · apply etale_hom_ext
    apply (cancel_mono (awayToA1 g)).mp
    have hw : (awayIncl (dvd_mul_left g 2)).left ≫ awayToA1 g = awayToA1 (2 * g) :=
      etale_hom_w (awayIncl (dvd_mul_left g 2))
    exact (Category.assoc _ _ _).trans <|
      (congrArg (fun φ ↦ IsOpenImmersion.lift (awayToA1 (2 * g)) s.pt.hom _ ≫ φ) hw).trans <|
      (IsOpenImmersion.lift_fac (awayToA1 (2 * g)) s.pt.hom _).trans (etale_hom_w s.snd).symm
  · apply etale_hom_ext
    apply (cancel_mono (awayToA1 (2 * g))).mp
    have h1 : m.left ≫ (awayIncl (dvd_mul_right 2 g)).left = s.fst.left :=
      congrArg (fun k ↦ k.left) hm₁
    have hw : (awayIncl (dvd_mul_right 2 g)).left ≫ awayToA1 2 = awayToA1 (2 * g) :=
      etale_hom_w (awayIncl (dvd_mul_right 2 g))
    exact (congrArg (fun φ ↦ m.left ≫ φ) hw.symm).trans <|
      (Category.assoc m.left _ (awayToA1 2)).symm.trans <|
      (congrArg (fun φ ↦ φ ≫ awayToA1 2) h1).trans <|
      (etale_hom_w s.fst).trans (IsOpenImmersion.lift_fac (awayToA1 (2 * g)) s.pt.hom _).symm

/-- Mayer-Vietoris square for `U₀ = D(2)` and `U₁ = D(g)` whenever `2 * q + g = 1`. -/
def mvSq (g : A1Ring) (hcov : ∃ q : A1Ring, 2 * q + g = 1) :
    J1.MayerVietorisSquare :=
  @GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback
    _ _ J1 _ (mvRawSquare g) (mono_awayToTop 2) (mono_awayToTop g)
    (mvRawSquare_isPullback g)
    (by
      rw [Sieve.ofTwoArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
      ext x
      simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨q, hq⟩ := hcov
      by_cases h2 : (2 : A1Ring) ∈ x.asIdeal
      · have hg : g ∉ x.asIdeal := by
          intro hg
          have h1 : (1 : A1Ring) ∈ x.asIdeal := by
            rw [← hq]
            exact Ideal.add_mem _ (Ideal.mul_mem_right q _ h2) hg
          exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        obtain ⟨y, hy⟩ := (mem_range_awayToA1_iff g x).mpr hg
        exact ⟨WalkingPair.right, y, hy⟩
      · obtain ⟨y, hy⟩ := (mem_range_awayToA1_iff 2 x).mpr h2
        exact ⟨WalkingPair.left, y, hy⟩)

private lemma awayIncl_comp {f₁ f₂ f₃ : A1Ring} (h12 : f₁ ∣ f₂) (h23 : f₂ ∣ f₃) :
    awayIncl h23 ≫ awayIncl h12 = awayIncl (h12.trans h23) := by
  apply etale_hom_ext
  apply (cancel_mono (awayToA1 f₁)).mp
  have hw1 : (awayIncl h12).left ≫ awayToA1 f₁ = awayToA1 f₂ := etale_hom_w (awayIncl h12)
  have hw2 : (awayIncl h23).left ≫ awayToA1 f₂ = awayToA1 f₃ := etale_hom_w (awayIncl h23)
  have hw3 : (awayIncl (h12.trans h23)).left ≫ awayToA1 f₁ = awayToA1 f₃ :=
    etale_hom_w (awayIncl (h12.trans h23))
  exact (Category.assoc _ _ _).trans <|
    (congrArg (fun φ ↦ (awayIncl h23).left ≫ φ) hw1).trans <|
    hw2.trans hw3.symm

/-- Naturality of the Mayer-Vietoris connecting map `δ` under `g₁ ∣ g₂`. -/
private lemma mvSq_delta_naturality {g₁ g₂ : A1Ring}
    (h₁ : ∃ q, 2 * q + g₁ = 1) (h₂ : ∃ q, 2 * q + g₂ = 1) (hd : g₁ ∣ g₂)
    (α : F2.H' 1 (awayEtale (2 * g₁))) :
    (mvSq g₂ h₂).δ F2 1 2 rfl
        ((F2.cohomologyPresheaf 1).map (awayIncl (mul_dvd_mul_left 2 hd)).op α) =
      (mvSq g₁ h₁).δ F2 1 2 rfl α := by
  let L : A1Scheme.Etale ⥤ Sheaf J1 AddCommGrpCat.{0} :=
    yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
      presheafToSheaf J1 AddCommGrpCat.{0}
  let ι1 : awayEtale (2 * g₂) ⟶ awayEtale (2 * g₁) :=
    awayIncl (mul_dvd_mul_left 2 hd)
  let ι3 : awayEtale g₂ ⟶ awayEtale g₁ := awayIncl hd
  let τ : (mvSq g₂ h₂).shortComplex ⟶ (mvSq g₁ h₁).shortComplex :=
    { τ₁ := L.map ι1
      τ₂ := biprod.map (𝟙 (L.obj (awayEtale 2))) (L.map ι3)
      τ₃ := 𝟙 (L.obj topEtale)
      comm₁₂ := by
        apply biprod.hom_ext
        · change (L.map ι1 ≫ biprod.lift (L.map (awayIncl (dvd_mul_right 2 g₁)))
              (-L.map (awayIncl (dvd_mul_left g₁ 2)))) ≫ biprod.fst =
            (biprod.lift (L.map (awayIncl (dvd_mul_right 2 g₂)))
              (-L.map (awayIncl (dvd_mul_left g₂ 2))) ≫
              biprod.map (𝟙 _) (L.map ι3)) ≫ biprod.fst
          simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, Category.comp_id]
          rw [← L.map_comp, awayIncl_comp]
        · change (L.map ι1 ≫ biprod.lift (L.map (awayIncl (dvd_mul_right 2 g₁)))
              (-L.map (awayIncl (dvd_mul_left g₁ 2)))) ≫ biprod.snd =
            (biprod.lift (L.map (awayIncl (dvd_mul_right 2 g₂)))
              (-L.map (awayIncl (dvd_mul_left g₂ 2))) ≫
              biprod.map (𝟙 _) (L.map ι3)) ≫ biprod.snd
          simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, Preadditive.comp_neg]
          rw [biprod.lift_snd_assoc, Preadditive.neg_comp]
          congr 1
          rw [← L.map_comp, ← L.map_comp, awayIncl_comp, awayIncl_comp]
      comm₂₃ := by
        apply biprod.hom_ext'
        · change biprod.inl ≫ (biprod.map (𝟙 _) (L.map ι3) ≫
              biprod.desc (L.map (awayToTop 2)) (L.map (awayToTop g₁))) =
            biprod.inl ≫ (biprod.desc (L.map (awayToTop 2)) (L.map (awayToTop g₂)) ≫ 𝟙 _)
          simp
        · change biprod.inr ≫ (biprod.map (𝟙 _) (L.map ι3) ≫
              biprod.desc (L.map (awayToTop 2)) (L.map (awayToTop g₁))) =
            biprod.inr ≫ (biprod.desc (L.map (awayToTop 2)) (L.map (awayToTop g₂)) ≫ 𝟙 _)
          simp only [biprod.inr_map_assoc, biprod.inr_desc, Category.comp_id]
          rw [← L.map_comp]
          congr 1
          apply etale_hom_ext
          exact etale_hom_w (awayIncl hd) }
  have hnat := ShortComplex.ShortExact.extClass_naturality
    (mvSq g₂ h₂).shortComplex_shortExact (mvSq g₁ h₁).shortComplex_shortExact τ
  let α' : Abelian.Ext (mvSq g₁ h₁).shortComplex.X₁ F2 1 := α
  change ((mvSq g₂ h₂).shortComplex_shortExact.extClass.comp
    ((Abelian.Ext.mk₀ τ.τ₁).comp α' (zero_add 1)) (by omega)) =
    (mvSq g₁ h₁).shortComplex_shortExact.extClass.comp α' (by omega)
  rw [← Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) (by omega)]
  rw [hnat]
  change ((Abelian.Ext.mk₀ (𝟙 _)).comp (mvSq g₁ h₁).shortComplex_shortExact.extClass
    (zero_add 1)).comp α' (by omega) = _
  rw [Abelian.Ext.mk₀_id_comp]

/-! ### Part 4: Explicit standard etale double cover `T² = u` and its `Ext¹` class -/

private lemma doublePair_cond_aux {R : Type*} [CommRing R] {u : R}
    (h2 : IsUnit (2 : R)) (hu : IsUnit u) :
    ∃ p₁ p₂ n,
      derivative (Polynomial.X ^ 2 - Polynomial.C u) * p₁ +
        (Polynomial.X ^ 2 - Polynomial.C u) * p₂ = (1 : Polynomial R) ^ n := by
  let inv2 : R := ↑(h2.unit⁻¹)
  let invu : R := ↑(hu.unit⁻¹)
  refine ⟨Polynomial.C (inv2 * invu) * Polynomial.X, -Polynomial.C invu, 0, ?_⟩
  have hder :
      derivative (Polynomial.X ^ 2 - Polynomial.C u) = (2 : Polynomial R) * Polynomial.X := by
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero]
    simp [map_ofNat]
  rw [hder, pow_zero]
  have hC2 : (2 : Polynomial R) * Polynomial.C inv2 = 1 := by
    rw [show (2 : Polynomial R) = Polynomial.C (2 : R) from (map_ofNat Polynomial.C 2).symm,
      ← map_mul, h2.mul_val_inv, map_one]
  have hCu : Polynomial.C u * Polynomial.C invu = 1 := by
    rw [← map_mul, hu.mul_val_inv, map_one]
  calc (2 * Polynomial.X) * (Polynomial.C (inv2 * invu) * Polynomial.X) +
        (Polynomial.X ^ 2 - Polynomial.C u) * (-Polynomial.C invu)
      = (2 * Polynomial.C inv2) * Polynomial.C invu * Polynomial.X ^ 2 -
        Polynomial.C invu * Polynomial.X ^ 2 + Polynomial.C u * Polynomial.C invu := by
          rw [map_mul]; ring
    _ = 1 * Polynomial.C invu * Polynomial.X ^ 2 - Polynomial.C invu * Polynomial.X ^ 2 + 1 := by
          rw [hC2, hCu]
    _ = 1 := by ring

/-- Standard etale pair `T² - u` over `AwayRing (2 * g)` for `u ∣ g`. -/
def doublePair (g u : A1Ring) (hu : u ∣ g) : StandardEtalePair (AwayRing (2 * g)) :=
  let R := AwayRing (2 * g)
  let h2 : IsUnit (2 : R) := by
    have := isUnit_algebraMap_away_of_dvd (dvd_mul_right (2 : A1Ring) g)
    simpa only [map_ofNat] using this
  let huR : IsUnit (algebraMap A1Ring R u) :=
    isUnit_algebraMap_away_of_dvd (dvd_mul_of_dvd_right hu 2)
  { f := Polynomial.X ^ 2 - Polynomial.C (algebraMap A1Ring R u)
    monic_f := Polynomial.monic_X_pow_sub_C _ (by norm_num)
    g := 1
    cond := doublePair_cond_aux h2 huR }

abbrev DoubleRing (g u : A1Ring) (hu : u ∣ g) : Type := (doublePair g u hu).Ring

def doubleProj (g u : A1Ring) (hu : u ∣ g) :
    Spec (.of (DoubleRing g u hu)) ⟶ Spec (.of (AwayRing (2 * g))) :=
  Spec.map (CommRingCat.ofHom (algebraMap (AwayRing (2 * g)) (DoubleRing g u hu)))

instance etale_doubleProj (g u : A1Ring) (hu : u ∣ g) : Etale (doubleProj g u hu) := by
  rw [doubleProj, HasRingHomProperty.Spec_iff (P := @Etale)]
  change (algebraMap (AwayRing (2 * g)) (DoubleRing g u hu)).Etale
  rw [RingHom.etale_algebraMap]
  infer_instance

private lemma doublePair_X_sq (g u : A1Ring) (hu : u ∣ g) :
    (doublePair g u hu).X ^ 2 =
      algebraMap (AwayRing (2 * g)) (DoubleRing g u hu) (algebraMap A1Ring _ u) := by
  have h0 : Polynomial.aeval (doublePair g u hu).X (doublePair g u hu).f = 0 :=
    (doublePair g u hu).hasMap_X.1
  have hf : (doublePair g u hu).f =
      Polynomial.X ^ 2 - Polynomial.C (algebraMap A1Ring (AwayRing (2 * g)) u) := rfl
  rw [hf, map_sub, map_pow, aeval_X, aeval_C] at h0
  exact sub_eq_zero.mp h0

private lemma surjective_doubleProj (g u : A1Ring) (hu : u ∣ g) :
    Function.Surjective (doubleProj g u hu) := by
  intro x
  let R := AwayRing (2 * g)
  have _ : x.asIdeal.IsPrime := x.isPrime
  let κ := x.asIdeal.ResidueField
  let Ω := AlgebraicClosure κ
  let φ0 : R →+* Ω := (algebraMap κ Ω).comp (algebraMap R κ)
  let _ : Algebra R Ω := φ0.toAlgebra
  have hpoly : (Polynomial.X ^ 2 - Polynomial.C (φ0 (algebraMap A1Ring R u)) : Polynomial Ω).degree
      ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num)]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hpoly
  have hhas : (doublePair g u hu).HasMap r := by
    refine ⟨?_, ?_⟩
    · have hf : (doublePair g u hu).f =
          Polynomial.X ^ 2 - Polynomial.C (algebraMap A1Ring R u) := rfl
      rw [hf, map_sub, map_pow, aeval_X, aeval_C]
      have h1 : r ^ 2 - φ0 (algebraMap A1Ring R u) = 0 := by
        simpa [Polynomial.IsRoot] using hr
      exact h1
    · have hg : (doublePair g u hu).g = 1 := rfl
      rw [hg, map_one]
      exact isUnit_one
  let ψ : DoubleRing g u hu →ₐ[R] Ω := (doublePair g u hu).lift r hhas
  let y : Spec (.of (DoubleRing g u hu)) := ⟨Ideal.comap ψ.toRingHom ⊥, inferInstance⟩
  refine ⟨y, ?_⟩
  apply PrimeSpectrum.ext
  ext a
  change ψ (algebraMap R (DoubleRing g u hu) a) = 0 ↔ a ∈ x.asIdeal
  have hcomp : ψ (algebraMap R (DoubleRing g u hu) a) = φ0 a :=
    RingHom.congr_fun ψ.comp_algebraMap a
  have hstep1 : ψ (algebraMap R (DoubleRing g u hu) a) = 0 ↔
      (algebraMap κ Ω) ((algebraMap R κ) a) = 0 :=
    Iff.of_eq (congrArg (· = 0) hcomp)
  exact hstep1.trans <| (map_eq_zero_iff (algebraMap κ Ω) (RingHom.injective _)).trans
    Ideal.algebraMap_residueField_eq_zero

abbrev doubleEtale (g u : A1Ring) (hu : u ∣ g) : A1Scheme.Etale :=
  MorphismProperty.Over.mk ⊤ (doubleProj g u hu ≫ awayToA1 (2 * g)) (by infer_instance)

def doubleProjEtale (g u : A1Ring) (hu : u ∣ g) :
    doubleEtale g u hu ⟶ awayEtale (2 * g) :=
  MorphismProperty.Over.homMk (doubleProj g u hu) rfl

/-- The sheet-swap involution `T ↦ -T` on `DoubleRing g u hu`. -/
def doubleInvRing (g u : A1Ring) (hu : u ∣ g) :
    DoubleRing g u hu →ₐ[AwayRing (2 * g)] DoubleRing g u hu :=
  (doublePair g u hu).lift (-(doublePair g u hu).X) (by
    refine ⟨?_, ?_⟩
    · have hf : (doublePair g u hu).f =
          Polynomial.X ^ 2 - Polynomial.C (algebraMap A1Ring (AwayRing (2 * g)) u) := rfl
      rw [hf, map_sub, map_pow, aeval_X, aeval_C, even_two.neg_pow]
      exact sub_eq_zero.mpr (doublePair_X_sq g u hu)
    · have hg : (doublePair g u hu).g = 1 := rfl
      rw [hg, map_one]
      exact isUnit_one)

private lemma doubleInvRing_X (g u : A1Ring) (hu : u ∣ g) :
    doubleInvRing g u hu (doublePair g u hu).X = -(doublePair g u hu).X :=
  (doublePair g u hu).lift_X _ _

def doubleInvEtale (g u : A1Ring) (hu : u ∣ g) :
    doubleEtale g u hu ⟶ doubleEtale g u hu :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (doubleInvRing g u hu).toRingHom)) (by
    change Spec.map (CommRingCat.ofHom (doubleInvRing g u hu).toRingHom) ≫
      (doubleProj g u hu ≫ awayToA1 (2 * g)) = doubleProj g u hu ≫ awayToA1 (2 * g)
    rw [← Category.assoc, doubleProj, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (doubleInvRing g u hu).comp_algebraMap)

/-- Global section `h^*(T) ∈ Γ(Z, ⊤)` pulled back along `h : Z ⟶ doubleEtale g u hu`. -/
def pullbackT {g u : A1Ring} {hu : u ∣ g} {Z : A1Scheme.Etale}
    (h : Z ⟶ doubleEtale g u hu) : Γ(Z.left, ⊤) :=
  h.left.appTop ((Scheme.ΓSpecIso (.of (DoubleRing g u hu))).inv (doublePair g u hu).X)

private lemma pullbackT_sq {g u : A1Ring} {hu : u ∣ g} {Z : A1Scheme.Etale}
    (h : Z ⟶ doubleEtale g u hu) :
    pullbackT h ^ 2 =
      (h ≫ doubleProjEtale g u hu).left.appTop
        ((Scheme.ΓSpecIso (.of (AwayRing (2 * g)))).inv (algebraMap A1Ring _ u)) := by
  have h1 : (h.left.appTop ((Scheme.ΓSpecIso (.of (DoubleRing g u hu))).inv
      (doublePair g u hu).X)) ^ 2 =
      h.left.appTop ((Scheme.ΓSpecIso (.of (DoubleRing g u hu))).inv
        ((doublePair g u hu).X ^ 2)) :=
    (map_pow h.left.appTop.hom _ 2).symm.trans
      (congrArg h.left.appTop.hom
        (map_pow (Scheme.ΓSpecIso (.of (DoubleRing g u hu))).inv.hom _ 2).symm)
  have h2 : (Scheme.ΓSpecIso (.of (DoubleRing g u hu))).inv ((doublePair g u hu).X ^ 2) =
      (doubleProj g u hu).appTop
        ((Scheme.ΓSpecIso (.of (AwayRing (2 * g)))).inv (algebraMap A1Ring _ u)) := by
    rw [doublePair_X_sq]
    have hnat := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap (AwayRing (2 * g)) (DoubleRing g u hu)))
    have h3 := congrArg (fun φ ↦ φ (algebraMap A1Ring (AwayRing (2 * g)) u)) hnat
    exact h3
  exact h1.trans ((congrArg (fun s ↦ h.left.appTop s) h2).trans rfl)

private lemma isUnit_two_gamma {g : A1Ring} {Z : A1Scheme.Etale} (f : Z ⟶ awayEtale (2 * g)) :
    IsUnit (2 : Γ(Z.left, ⊤)) := by
  have h2R : IsUnit (2 : AwayRing (2 * g)) := by
    have := isUnit_algebraMap_away_of_dvd (dvd_mul_right (2 : A1Ring) g)
    simpa only [map_ofNat] using this
  have h2G : IsUnit ((Scheme.ΓSpecIso (.of (AwayRing (2 * g)))).inv (2 : AwayRing (2 * g))) :=
    h2R.map (Scheme.ΓSpecIso (.of (AwayRing (2 * g)))).inv.hom
  have h2Z := h2G.map f.left.appTop.hom
  have h2e : f.left.appTop ((Scheme.ΓSpecIso (.of (AwayRing (2 * g)))).inv 2) =
      (2 : Γ(Z.left, ⊤)) :=
    (congrArg f.left.appTop.hom
      (map_ofNat (Scheme.ΓSpecIso (.of (AwayRing (2 * g)))).inv.hom 2)).trans
      (map_ofNat f.left.appTop.hom 2)
  exact h2e ▸ h2Z

private lemma isUnit_pullbackT {g u : A1Ring} {hu : u ∣ g} {Z : A1Scheme.Etale}
    (h : Z ⟶ doubleEtale g u hu) :
    IsUnit (pullbackT h) := by
  have hsq : IsUnit (pullbackT h ^ 2) := by
    rw [pullbackT_sq]
    have huR : IsUnit (algebraMap A1Ring (AwayRing (2 * g)) u) :=
      isUnit_algebraMap_away_of_dvd (dvd_mul_of_dvd_right hu 2)
    exact (huR.map (Scheme.ΓSpecIso (.of (AwayRing (2 * g)))).inv.hom).map
      (h ≫ doubleProjEtale g u hu).left.appTop.hom
  exact (isUnit_pow_iff (by norm_num : 2 ≠ 0)).mp hsq

/-- The separating idempotent `e = (a₁ + a₂) / (2 a₁) ∈ Γ(Z, ⊤)` for two lifts `h₁, h₂`. -/
def sheetIdemp {g u : A1Ring} {hu : u ∣ g} {Z : A1Scheme.Etale}
    (h₁ h₂ : Z ⟶ doubleEtale g u hu) : Γ(Z.left, ⊤) :=
  (pullbackT h₁ + pullbackT h₂) *
    ↑(((isUnit_two_gamma (h₁ ≫ doubleProjEtale g u hu)).mul (isUnit_pullbackT h₁)).unit⁻¹)

private lemma sheetIdemp_mul_self {g u : A1Ring} {hu : u ∣ g} {Z : A1Scheme.Etale}
    {h₁ h₂ : Z ⟶ doubleEtale g u hu}
    (heq : h₁ ≫ doubleProjEtale g u hu = h₂ ≫ doubleProjEtale g u hu) :
    sheetIdemp h₁ h₂ * sheetIdemp h₁ h₂ = sheetIdemp h₁ h₂ := by
  let a₁ := pullbackT h₁
  let a₂ := pullbackT h₂
  have hsq : a₂ ^ 2 = a₁ ^ 2 := by
    dsimp [a₁, a₂]
    rw [pullbackT_sq h₁, pullbackT_sq h₂, heq]
  let hu2a : IsUnit (2 * a₁) :=
    (isUnit_two_gamma (h₁ ≫ doubleProjEtale g u hu)).mul (isUnit_pullbackT h₁)
  let inv2a : Γ(Z.left, ⊤) := ↑(hu2a.unit⁻¹)
  have hinv : (2 * a₁) * inv2a = 1 := hu2a.mul_val_inv
  change ((a₁ + a₂) * inv2a) * ((a₁ + a₂) * inv2a) = (a₁ + a₂) * inv2a
  have hnum : (a₁ + a₂) * (a₁ + a₂) = (2 * a₁) * (a₁ + a₂) := by
    calc (a₁ + a₂) * (a₁ + a₂) = a₁ ^ 2 + 2 * a₁ * a₂ + a₂ ^ 2 := by ring
      _ = a₁ ^ 2 + 2 * a₁ * a₂ + a₁ ^ 2 := by rw [hsq]
      _ = (2 * a₁) * (a₁ + a₂) := by ring
  calc ((a₁ + a₂) * inv2a) * ((a₁ + a₂) * inv2a)
      = ((a₁ + a₂) * (a₁ + a₂)) * (inv2a * inv2a) := by ring
    _ = ((2 * a₁) * (a₁ + a₂)) * (inv2a * inv2a) := by rw [hnum]
    _ = ((2 * a₁) * inv2a) * ((a₁ + a₂) * inv2a) := by ring
    _ = 1 * ((a₁ + a₂) * inv2a) := by rw [hinv]
    _ = (a₁ + a₂) * inv2a := one_mul _

/-- The continuous `ZMod 2`-valued sheet-difference map for two lifts `h₁, h₂` over `W`. -/
def sheetDiff {g u : A1Ring} {hu : u ∣ g} {Z : A1Scheme.Etale}
    (h₁ h₂ : Z ⟶ doubleEtale g u hu)
    (heq : h₁ ≫ doubleProjEtale g u hu = h₂ ≫ doubleProjEtale g u hu) :
    C(Z.left, ZMod 2) where
  toFun := fun z ↦ open Classical in if z ∈ Z.left.basicOpen (sheetIdemp h₁ h₂) then 0 else 1
  continuous_toFun := by
    classical
    rw [continuous_discrete_rng]
    intro c
    have hid : sheetIdemp h₁ h₂ * sheetIdemp h₁ h₂ = sheetIdemp h₁ h₂ := sheetIdemp_mul_self heq
    have hcomp : (Z.left.basicOpen (sheetIdemp h₁ h₂) : Set Z.left)ᶜ =
        (Z.left.basicOpen (1 - sheetIdemp h₁ h₂) : Set Z.left) := by
      ext z
      let e := sheetIdemp h₁ h₂
      have hzTop : z ∈ (⊤ : Z.left.Opens) := trivial
      have hm1 : z ∈ Z.left.basicOpen e ↔ Z.left.evaluation ⊤ z hzTop e ≠ 0 :=
        (Z.left.evaluation_ne_zero_iff_mem_basicOpen (U := ⊤) z hzTop e).symm
      have hm2 : z ∈ Z.left.basicOpen (1 - e) ↔
          Z.left.evaluation ⊤ z hzTop (1 - e) ≠ 0 :=
        (Z.left.evaluation_ne_zero_iff_mem_basicOpen (U := ⊤) z hzTop (1 - e)).symm
      change z ∉ Z.left.basicOpen e ↔ z ∈ Z.left.basicOpen (1 - e)
      rw [hm1, hm2, not_not]
      let r : Z.left.residueField z := Z.left.evaluation ⊤ z hzTop e
      have hr : r * r = r := by
        dsimp [r, e]
        rw [← map_mul, hid]
      have h1r : Z.left.evaluation ⊤ z hzTop (1 - e) = 1 - r := by
        rw [map_sub, map_one]
      rw [h1r]
      constructor
      · intro h0
        have h1 : 1 - r = 1 := (congrArg (fun x ↦ 1 - x) h0).trans (sub_zero 1)
        exact h1.symm ▸ one_ne_zero
      · intro h1
        have hfac : r * (r - 1) = 0 := by rw [mul_sub, mul_one, hr, sub_self]
        rcases mul_eq_zero.mp hfac with h0 | hr1
        · exact h0
        · exfalso; exact h1 (by rw [sub_eq_zero.mp hr1, sub_self])
    rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) c with rfl | rfl
    · have : (fun z ↦ if z ∈ Z.left.basicOpen (sheetIdemp h₁ h₂) then (0 : ZMod 2) else 1) ⁻¹' {0} =
          (Z.left.basicOpen (sheetIdemp h₁ h₂) : Set Z.left) := by
        ext z; simp
      rw [this]
      exact (Z.left.basicOpen (sheetIdemp h₁ h₂)).isOpen
    · have : (fun z ↦ if z ∈ Z.left.basicOpen (sheetIdemp h₁ h₂) then (0 : ZMod 2) else 1) ⁻¹' {1} =
          (Z.left.basicOpen (sheetIdemp h₁ h₂) : Set Z.left)ᶜ := by
        ext z; simp
      rw [this, hcomp]
      exact (Z.left.basicOpen (1 - sheetIdemp h₁ h₂)).isOpen

private lemma sheetDiff_eq_zero_iff_eval_eq {g u : A1Ring} {hu : u ∣ g} {Z : A1Scheme.Etale}
    {h₁ h₂ : Z ⟶ doubleEtale g u hu}
    (heq : h₁ ≫ doubleProjEtale g u hu = h₂ ≫ doubleProjEtale g u hu) (z : Z.left) :
    sheetDiff h₁ h₂ heq z = 0 ↔
      Z.left.evaluation ⊤ z trivial (pullbackT h₁) =
        Z.left.evaluation ⊤ z trivial (pullbackT h₂) := by
  classical
  have hzTop : z ∈ (⊤ : Z.left.Opens) := trivial
  let e := sheetIdemp h₁ h₂
  let r₁ : Z.left.residueField z := Z.left.evaluation ⊤ z hzTop (pullbackT h₁)
  let r₂ : Z.left.residueField z := Z.left.evaluation ⊤ z hzTop (pullbackT h₂)
  have hmem : z ∈ Z.left.basicOpen e ↔ Z.left.evaluation ⊤ z hzTop e ≠ 0 :=
    (Z.left.evaluation_ne_zero_iff_mem_basicOpen (U := ⊤) z hzTop e).symm
  have h2ne : (2 : Z.left.residueField z) ≠ 0 := by
    have := (isUnit_two_gamma (h₁ ≫ doubleProjEtale g u hu)).map
      (Z.left.evaluation ⊤ z trivial).hom
    rw [map_ofNat] at this
    exact this.ne_zero
  have ha1ne : r₁ ≠ 0 :=
    ((isUnit_pullbackT h₁).map (Z.left.evaluation ⊤ z trivial).hom).ne_zero
  have hsq : r₂ ^ 2 = r₁ ^ 2 := by
    dsimp [r₁, r₂]
    rw [← map_pow, ← map_pow, pullbackT_sq h₁, pullbackT_sq h₂, heq]
  have hinvne : Z.left.evaluation ⊤ z trivial
      (↑(((isUnit_two_gamma (h₁ ≫ doubleProjEtale g u hu)).mul
        (isUnit_pullbackT h₁)).unit⁻¹) : Γ(Z.left, ⊤)) ≠ 0 :=
    ((((isUnit_two_gamma (h₁ ≫ doubleProjEtale g u hu)).mul
      (isUnit_pullbackT h₁)).unit⁻¹.isUnit).map (Z.left.evaluation ⊤ z trivial).hom).ne_zero
  have heval : Z.left.evaluation ⊤ z trivial e ≠ 0 ↔ r₁ + r₂ ≠ 0 := by
    have hmul_eq : Z.left.evaluation ⊤ z trivial e =
        (r₁ + r₂) * Z.left.evaluation ⊤ z trivial
          (↑(((isUnit_two_gamma (h₁ ≫ doubleProjEtale g u hu)).mul
            (isUnit_pullbackT h₁)).unit⁻¹) : Γ(Z.left, ⊤)) := by
      dsimp [e, sheetIdemp, r₁, r₂]
      rw [map_mul, map_add]
    rw [hmul_eq, mul_ne_zero_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hinvne⟩⟩
  change (if z ∈ Z.left.basicOpen e then (0 : ZMod 2) else 1) = 0 ↔ r₁ = r₂
  split_ifs with hz
  · simp only [true_iff]
    have hsum : r₁ + r₂ ≠ 0 := heval.mp (hmem.mp hz)
    have hdiff : (r₁ - r₂) * (r₁ + r₂) = 0 := by
      have : r₁ ^ 2 - r₂ ^ 2 = 0 := sub_eq_zero.mpr hsq.symm
      linear_combination this
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsum)
  · simp only [one_ne_zero, false_iff]
    intro hsame
    apply hz
    rw [hmem, heval, ← hsame, ← two_mul]
    exact mul_ne_zero h2ne ha1ne

private lemma sheetDiff_cocycle {g u : A1Ring} {hu : u ∣ g} {Z : A1Scheme.Etale}
    {h₁ h₂ h₃ : Z ⟶ doubleEtale g u hu}
    (h12 : h₁ ≫ doubleProjEtale g u hu = h₂ ≫ doubleProjEtale g u hu)
    (h23 : h₂ ≫ doubleProjEtale g u hu = h₃ ≫ doubleProjEtale g u hu) :
    sheetDiff h₁ h₂ h12 + sheetDiff h₂ h₃ h23 = sheetDiff h₁ h₃ (h12.trans h23) := by
  apply ContinuousMap.ext
  intro z
  have hsq12 : (Z.left.evaluation ⊤ z trivial (pullbackT h₂)) ^ 2 =
      (Z.left.evaluation ⊤ z trivial (pullbackT h₁)) ^ 2 := by
    rw [← map_pow, ← map_pow, pullbackT_sq h₁, pullbackT_sq h₂, h12]
  have hsq23 : (Z.left.evaluation ⊤ z trivial (pullbackT h₃)) ^ 2 =
      (Z.left.evaluation ⊤ z trivial (pullbackT h₂)) ^ 2 := by
    rw [← map_pow, ← map_pow, pullbackT_sq h₂, pullbackT_sq h₃, h23]
  have ha1ne : Z.left.evaluation ⊤ z trivial (pullbackT h₁) ≠ 0 :=
    ((isUnit_pullbackT h₁).map (Z.left.evaluation ⊤ z trivial).hom).ne_zero
  have h2ne : (2 : Z.left.residueField z) ≠ 0 := by
    have := (isUnit_two_gamma (h₁ ≫ doubleProjEtale g u hu)).map
      (Z.left.evaluation ⊤ z trivial).hom
    rw [map_ofNat] at this
    exact this.ne_zero
  have hneg_ne : -Z.left.evaluation ⊤ z trivial (pullbackT h₁) ≠
      Z.left.evaluation ⊤ z trivial (pullbackT h₁) := by
    intro h
    have : 2 * Z.left.evaluation ⊤ z trivial (pullbackT h₁) = 0 := by
      linear_combination -h
    exact mul_ne_zero h2ne ha1ne this
  have h2cases : Z.left.evaluation ⊤ z trivial (pullbackT h₂) =
      Z.left.evaluation ⊤ z trivial (pullbackT h₁) ∨
      Z.left.evaluation ⊤ z trivial (pullbackT h₂) =
        -Z.left.evaluation ⊤ z trivial (pullbackT h₁) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq12
  have h3cases : Z.left.evaluation ⊤ z trivial (pullbackT h₃) =
      Z.left.evaluation ⊤ z trivial (pullbackT h₁) ∨
      Z.left.evaluation ⊤ z trivial (pullbackT h₃) =
        -Z.left.evaluation ⊤ z trivial (pullbackT h₁) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (hsq23.trans hsq12)
  have hval : ∀ {a b : Z ⟶ doubleEtale g u hu}
      (hab : a ≫ doubleProjEtale g u hu = b ≫ doubleProjEtale g u hu),
      (Z.left.evaluation ⊤ z trivial (pullbackT a) =
          Z.left.evaluation ⊤ z trivial (pullbackT b) → sheetDiff a b hab z = 0) ∧
      (Z.left.evaluation ⊤ z trivial (pullbackT a) ≠
          Z.left.evaluation ⊤ z trivial (pullbackT b) → sheetDiff a b hab z = 1) := by
    intro a b hab
    refine ⟨(sheetDiff_eq_zero_iff_eval_eq hab z).mpr, fun hne ↦ ?_⟩
    have h0 := (sheetDiff_eq_zero_iff_eval_eq hab z).not.mpr hne
    have h01 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
    exact (h01 (sheetDiff a b hab z)).resolve_left h0
  change sheetDiff h₁ h₂ h12 z + sheetDiff h₂ h₃ h23 z = sheetDiff h₁ h₃ (h12.trans h23) z
  rcases h2cases with h2e | h2n <;> rcases h3cases with h3e | h3n
  · rw [(hval h12).1 h2e.symm, (hval h23).1 (h2e.trans h3e.symm), (hval _).1 h3e.symm]; decide
  · rw [(hval h12).1 h2e.symm, (hval h23).2 (by rw [h2e, h3n]; exact hneg_ne.symm),
      (hval _).2 (by rw [h3n]; exact hneg_ne.symm)]; decide
  · rw [(hval h12).2 (by rw [h2n]; exact hneg_ne.symm),
      (hval h23).2 (by rw [h2n, h3e]; exact hneg_ne),
      (hval _).1 h3e.symm]; decide
  · rw [(hval h12).2 (by rw [h2n]; exact hneg_ne.symm),
      (hval h23).1 (h2n.trans h3n.symm),
      (hval _).2 (by rw [h3n]; exact hneg_ne.symm)]; decide

private lemma sheetDiff_comp {g u : A1Ring} {hu : u ∣ g} {Z Z' : A1Scheme.Etale}
    (k : Z' ⟶ Z) {h₁ h₂ : Z ⟶ doubleEtale g u hu}
    (heq : h₁ ≫ doubleProjEtale g u hu = h₂ ≫ doubleProjEtale g u hu) :
    sheetDiff (k ≫ h₁) (k ≫ h₂) (by rw [Category.assoc, Category.assoc, heq]) =
      ContinuousMap.comp (sheetDiff h₁ h₂ heq) k.left.base.hom := by
  apply ContinuousMap.ext
  intro z'
  have h1 : k.left.appTop (sheetIdemp h₁ h₂) = sheetIdemp (k ≫ h₁) (k ≫ h₂) := by
    let uZ : IsUnit (2 * pullbackT h₁) :=
      (isUnit_two_gamma (h₁ ≫ doubleProjEtale g u hu)).mul (isUnit_pullbackT h₁)
    let uZ' : IsUnit (2 * pullbackT (k ≫ h₁)) :=
      (isUnit_two_gamma ((k ≫ h₁) ≫ doubleProjEtale g u hu)).mul (isUnit_pullbackT (k ≫ h₁))
    change k.left.appTop ((pullbackT h₁ + pullbackT h₂) * ↑(uZ.unit⁻¹)) =
      (pullbackT (k ≫ h₁) + pullbackT (k ≫ h₂)) * ↑(uZ'.unit⁻¹)
    rw [map_mul, map_add]
    have hpb : ∀ h : Z ⟶ doubleEtale g u hu, k.left.appTop (pullbackT h) = pullbackT (k ≫ h) :=
      fun _ ↦ rfl
    rw [hpb h₁, hpb h₂]
    congr 1
    have hmul : k.left.appTop (↑(uZ.unit⁻¹)) * (2 * pullbackT (k ≫ h₁)) = 1 := by
      have h2a : k.left.appTop (2 * pullbackT h₁) = 2 * pullbackT (k ≫ h₁) := by
        rw [map_mul, map_ofNat, hpb h₁]
      rw [← h2a, ← map_mul, uZ.val_inv_mul, map_one]
    calc k.left.appTop (↑(uZ.unit⁻¹))
        = k.left.appTop (↑(uZ.unit⁻¹)) * 1 := (mul_one _).symm
      _ = k.left.appTop (↑(uZ.unit⁻¹)) * ((2 * pullbackT (k ≫ h₁)) * ↑(uZ'.unit⁻¹)) := by
            rw [← uZ'.mul_val_inv]
      _ = (k.left.appTop (↑(uZ.unit⁻¹)) * (2 * pullbackT (k ≫ h₁))) * ↑(uZ'.unit⁻¹) :=
            (mul_assoc _ _ _).symm
      _ = 1 * ↑(uZ'.unit⁻¹) := by rw [hmul]
      _ = ↑(uZ'.unit⁻¹) := one_mul _
  have hpre : z' ∈ Z'.left.basicOpen (sheetIdemp (k ≫ h₁) (k ≫ h₂)) ↔
      k.left z' ∈ Z.left.basicOpen (sheetIdemp h₁ h₂) := by
    rw [← h1]
    have := Scheme.preimage_basicOpen_top k.left (sheetIdemp h₁ h₂)
    exact Set.ext_iff.mp (congrArg (fun U : Z'.left.Opens ↦ (U : Set Z'.left)) this.symm) z'
  classical
  change (if z' ∈ Z'.left.basicOpen (sheetIdemp (k ≫ h₁) (k ≫ h₂)) then (0 : ZMod 2) else 1) =
    if k.left z' ∈ Z.left.basicOpen (sheetIdemp h₁ h₂) then (0 : ZMod 2) else 1
  simp only [hpre]

/-- Subgroup of relations for the explicit torsor extension presheaf `E_u`. -/
def doubleExtRel (g u : A1Ring) (hu : u ∣ g) (Z : A1Scheme.Etale) :
    AddSubgroup (FreeAbelianGroup (Z ⟶ doubleEtale g u hu) × C(Z.left, ZMod 2)) :=
  AddSubgroup.closure
    { p | ∃ (h₁ h₂ : Z ⟶ doubleEtale g u hu)
        (heq : h₁ ≫ doubleProjEtale g u hu = h₂ ≫ doubleProjEtale g u hu),
        p = (FreeAbelianGroup.of h₁ - FreeAbelianGroup.of h₂, -sheetDiff h₁ h₂ heq) }

/-- Explicit presheaf of abelian groups fitting into `0 → C2 → E_u → ℤ[h_W] → 0`. -/
def doubleExtPre (g u : A1Ring) (hu : u ∣ g) : A1Scheme.Etaleᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj Z := AddCommGrpCat.of
    ((FreeAbelianGroup (Z.unop ⟶ doubleEtale g u hu) × C(Z.unop.left, ZMod 2)) ⧸
      doubleExtRel g u hu Z.unop)
  map {Z Z'} k :=
    AddCommGrpCat.ofHom <| QuotientAddGroup.map (doubleExtRel g u hu Z.unop)
      (doubleExtRel g u hu Z'.unop)
      (AddMonoidHom.prodMap
        (FreeAbelianGroup.map (fun h ↦ k.unop ≫ h))
        (ContinuousMap.compAddMonoidHom' k.unop.left.base.hom))
      (by
        rw [doubleExtRel, AddSubgroup.closure_le]
        rintro _ ⟨h₁, h₂, heq, rfl⟩
        change AddMonoidHom.prodMap _ _ _ ∈ doubleExtRel g u hu Z'.unop
        refine AddSubgroup.subset_closure ⟨k.unop ≫ h₁, k.unop ≫ h₂,
          by rw [Category.assoc, Category.assoc, heq], ?_⟩
        apply Prod.ext
        · simp [map_sub]
        · apply ContinuousMap.ext
          intro z'
          change -(sheetDiff h₁ h₂ heq (k.unop.left z')) =
            -(sheetDiff (k.unop ≫ h₁) (k.unop ≫ h₂) _ z')
          rw [sheetDiff_comp k.unop heq]
          rfl)
  map_id Z := by
    apply AddCommGrpCat.hom_ext
    apply QuotientAddGroup.addMonoidHom_ext
    apply AddMonoidHom.ext
    rintro ⟨a, c⟩
    change QuotientAddGroup.mk (FreeAbelianGroup.map (fun h ↦ 𝟙 Z.unop ≫ h) a,
      ContinuousMap.comp c (𝟙 Z.unop : Z.unop ⟶ Z.unop).left.base.hom) =
        QuotientAddGroup.mk (a, c)
    congr 1
    apply Prod.ext
    · have hid : (fun h : Z.unop ⟶ doubleEtale g u hu ↦ 𝟙 Z.unop ≫ h) = id :=
        funext fun h ↦ Category.id_comp h
      rw [hid, FreeAbelianGroup.map_id]
      rfl
    · apply ContinuousMap.ext; intro z; rfl
  map_comp {Z₁ Z₂ Z₃} f g' := by
    apply AddCommGrpCat.hom_ext
    apply QuotientAddGroup.addMonoidHom_ext
    apply AddMonoidHom.ext
    rintro ⟨a, c⟩
    change QuotientAddGroup.mk (FreeAbelianGroup.map (fun h ↦ (g'.unop ≫ f.unop) ≫ h) a, _) =
      QuotientAddGroup.mk (FreeAbelianGroup.map (fun h ↦ g'.unop ≫ h)
        (FreeAbelianGroup.map (fun h ↦ f.unop ≫ h) a), _)
    congr 1
    apply Prod.ext
    · rw [← AddMonoidHom.comp_apply, ← FreeAbelianGroup.map_comp]
      exact congrFun (congrArg DFunLike.coe
        (congrArg FreeAbelianGroup.map (funext fun h ↦ Category.assoc g'.unop f.unop h))) a
    · rfl

/-- Presheaf map `C2Presheaf ⟶ doubleExtPre g u hu`. -/
def doubleExtPreIota (g u : A1Ring) (hu : u ∣ g) :
    C2Presheaf ⟶ doubleExtPre g u hu where
  app Z := AddCommGrpCat.ofHom
    ((QuotientAddGroup.mk' (doubleExtRel g u hu Z.unop)).comp
      (AddMonoidHom.inr (FreeAbelianGroup (Z.unop ⟶ doubleEtale g u hu))
        C(Z.unop.left, ZMod 2)))
  naturality _ _ _ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro c
    rfl

/-- Presheaf map `doubleExtPre g u hu ⟶ yoneda.obj W ⋙ AddCommGrpCat.free`. -/
def doubleExtPrePi (g u : A1Ring) (hu : u ∣ g) :
    doubleExtPre g u hu ⟶ yoneda.obj (awayEtale (2 * g)) ⋙ AddCommGrpCat.free where
  app Z := AddCommGrpCat.ofHom
    (QuotientAddGroup.lift (doubleExtRel g u hu Z.unop)
      ((FreeAbelianGroup.map (fun h ↦ h ≫ doubleProjEtale g u hu)).comp
        (AddMonoidHom.fst _ _))
      (by
        intro p hp
        refine AddSubgroup.closure_induction ?_ (by simp)
          (fun _ _ _ _ ha hb ↦ AddSubgroup.add_mem _ ha hb)
          (fun _ _ ha ↦ AddSubgroup.neg_mem _ ha) hp
        rintro _ ⟨h₁, h₂, heq, rfl⟩
        change FreeAbelianGroup.map (fun h ↦ h ≫ doubleProjEtale g u hu)
          (FreeAbelianGroup.of h₁ - FreeAbelianGroup.of h₂) = 0
        simp [heq]))
  naturality Z₁ Z₂ k := by
    apply AddCommGrpCat.hom_ext
    apply QuotientAddGroup.addMonoidHom_ext
    apply AddMonoidHom.ext
    rintro ⟨a, c⟩
    refine FreeAbelianGroup.induction_on a
      (by
        change FreeAbelianGroup.map (fun h' ↦ h' ≫ doubleProjEtale g u hu)
            (FreeAbelianGroup.map (fun h' ↦ k.unop ≫ h') (0 : FreeAbelianGroup _)) =
          FreeAbelianGroup.map (fun h' ↦ k.unop ≫ h')
            (FreeAbelianGroup.map (fun h' ↦ h' ≫ doubleProjEtale g u hu) (0 : FreeAbelianGroup _))
        simp only [map_zero])
      (fun h ↦ by
        exact congrArg FreeAbelianGroup.of (Category.assoc k.unop h (doubleProjEtale g u hu)).symm)
      (fun h ih ↦ by
        change FreeAbelianGroup.map (fun h' ↦ h' ≫ doubleProjEtale g u hu)
            (FreeAbelianGroup.map (fun h' ↦ k.unop ≫ h') (-FreeAbelianGroup.of h)) =
          FreeAbelianGroup.map (fun h' ↦ k.unop ≫ h')
            (FreeAbelianGroup.map (fun h' ↦ h' ≫ doubleProjEtale g u hu) (-FreeAbelianGroup.of h))
        rw [map_neg, map_neg, map_neg, map_neg]
        exact congrArg Neg.neg ih)
      (fun a₁ a₂ ih₁ ih₂ ↦ by
        change FreeAbelianGroup.map (fun h' ↦ h' ≫ doubleProjEtale g u hu)
            (FreeAbelianGroup.map (fun h' ↦ k.unop ≫ h') (a₁ + a₂)) =
          FreeAbelianGroup.map (fun h' ↦ k.unop ≫ h')
            (FreeAbelianGroup.map (fun h' ↦ h' ≫ doubleProjEtale g u hu) (a₁ + a₂))
        rw [map_add, map_add, map_add, map_add]
        exact congrArg₂ HAdd.hAdd ih₁ ih₂)

private lemma doubleExtPreIota_injective (g u : A1Ring) (hu : u ∣ g) (Z : A1Scheme.Etale) :
    Function.Injective ((doubleExtPreIota g u hu).app (op Z)) := by
  intro c₁ c₂ h
  let c₁' : C(Z.left, ZMod 2) := c₁
  let c₂' : C(Z.left, ZMod 2) := c₂
  have hsub : (0, c₂' - c₁') ∈ doubleExtRel g u hu Z := by
    have hq : (QuotientAddGroup.mk (0, c₁') : _ ⧸ doubleExtRel g u hu Z) =
        QuotientAddGroup.mk (0, c₂') := h
    have hmem := QuotientAddGroup.eq.mp hq
    simpa [sub_eq_add_neg, add_comm] using hmem
  apply ContinuousMap.ext
  intro z
  suffices hdiff : (c₂' - c₁') z = 0 by exact (sub_eq_zero.mp hdiff).symm
  let chooseLift : ∀ f : Z ⟶ awayEtale (2 * g),
      (∃ h' : Z ⟶ doubleEtale g u hu, h' ≫ doubleProjEtale g u hu = f) →
        (Z ⟶ doubleEtale g u hu) :=
    fun _ hex ↦ hex.choose
  let sheetVal : (Z ⟶ doubleEtale g u hu) → ZMod 2 := fun h ↦
    sheetDiff h (chooseLift (h ≫ doubleProjEtale g u hu) ⟨h, rfl⟩)
      (Exists.choose_spec (p := fun h' ↦ h' ≫ doubleProjEtale g u hu = h ≫ doubleProjEtale g u hu)
        ⟨h, rfl⟩).symm z
  let evalZ : C(Z.left, ZMod 2) →+ ZMod 2 :=
    { toFun := fun c ↦ c z
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let ψ : FreeAbelianGroup (Z ⟶ doubleEtale g u hu) × C(Z.left, ZMod 2) →+ ZMod 2 :=
    (FreeAbelianGroup.lift sheetVal).coprod evalZ
  have hker : ∀ p ∈ doubleExtRel g u hu Z, ψ p = 0 := by
    intro p hp
    refine AddSubgroup.closure_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun _ _ ha ↦ by rw [map_neg, ha, neg_zero]) hp
    rintro _ ⟨h₁, h₂, heq, rfl⟩
    have hψ : ψ (FreeAbelianGroup.of h₁ - FreeAbelianGroup.of h₂, -sheetDiff h₁ h₂ heq) =
        sheetVal h₁ - sheetVal h₂ + -(sheetDiff h₁ h₂ heq z) := by
      dsimp only [ψ, AddMonoidHom.coprod_apply]
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, map_neg]
      rfl
    rw [hψ]
    let f₀ := h₁ ≫ doubleProjEtale g u hu
    have hf2 : h₂ ≫ doubleProjEtale g u hu = f₀ := heq.symm
    let h₃ := chooseLift f₀ ⟨h₁, rfl⟩
    have hh₃ : h₃ ≫ doubleProjEtale g u hu = f₀ :=
      Exists.choose_spec (p := fun h' ↦ h' ≫ doubleProjEtale g u hu = f₀) ⟨h₁, rfl⟩
    have hch : chooseLift (h₂ ≫ doubleProjEtale g u hu) ⟨h₂, rfl⟩ = h₃ := by
      dsimp [chooseLift, h₃]
      congr 1
      funext h'
      exact propext (by rw [hf2])
    have hval1 : sheetVal h₁ = sheetDiff h₁ h₃ hh₃.symm z := rfl
    have hval2 : sheetVal h₂ = sheetDiff h₂ h₃ (hf2.trans hh₃.symm) z := by
      dsimp [sheetVal]
      have : ∀ (h' : Z ⟶ doubleEtale g u hu)
          (hh' : h₂ ≫ doubleProjEtale g u hu = h' ≫ doubleProjEtale g u hu),
          h' = h₃ → sheetDiff h₂ h' hh' z = sheetDiff h₂ h₃ (hf2.trans hh₃.symm) z := by
        rintro _ _ rfl; rfl
      exact this _ _ hch
    have hcoc := congrFun (congrArg DFunLike.coe
      (sheetDiff_cocycle (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) heq (hf2.trans hh₃.symm))) z
    change sheetDiff h₁ h₂ heq z + sheetDiff h₂ h₃ (hf2.trans hh₃.symm) z =
      sheetDiff h₁ h₃ hh₃.symm z at hcoc
    rw [hval1, hval2, ← hcoc]
    ring
  have h0 := hker (0, c₂' - c₁') hsub
  have h0' : ψ (0, c₂' - c₁') = (c₂' - c₁') z := by
    dsimp only [ψ, AddMonoidHom.coprod_apply]
    rw [map_zero, zero_add]
    rfl
  exact h0'.symm.trans h0

private lemma doubleExtPre_exact_app (g u : A1Ring) (hu : u ∣ g) (Z : A1Scheme.Etale) :
    (ShortComplex.mk ((doubleExtPreIota g u hu).app (op Z))
      ((doubleExtPrePi g u hu).app (op Z)) (by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro c
        rfl)).Exact := by
  rw [ShortComplex.ab_exact_iff]
  intro q hq
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    rcases x with ⟨a, c⟩
    have ha : FreeAbelianGroup.map (fun h ↦ h ≫ doubleProjEtale g u hu) a = 0 := hq
    let back : (Z ⟶ awayEtale (2 * g)) → FreeAbelianGroup (Z ⟶ doubleEtale g u hu) := fun f ↦
      open Classical in
      if hex : ∃ h' : Z ⟶ doubleEtale g u hu, h' ≫ doubleProjEtale g u hu = f then
        FreeAbelianGroup.of hex.choose
      else 0
    let chooseH : (Z ⟶ doubleEtale g u hu) → (Z ⟶ doubleEtale g u hu) := fun h ↦
      (show ∃ h' : Z ⟶ doubleEtale g u hu,
        h' ≫ doubleProjEtale g u hu = h ≫ doubleProjEtale g u hu from ⟨h, rfl⟩).choose
    have hchoose_spec : ∀ h : Z ⟶ doubleEtale g u hu,
        chooseH h ≫ doubleProjEtale g u hu = h ≫ doubleProjEtale g u hu := fun h ↦
      (show ∃ h' : Z ⟶ doubleEtale g u hu,
        h' ≫ doubleProjEtale g u hu = h ≫ doubleProjEtale g u hu from ⟨h, rfl⟩).choose_spec
    let corr : FreeAbelianGroup (Z ⟶ doubleEtale g u hu) →+ C(Z.left, ZMod 2) :=
      FreeAbelianGroup.lift (fun h ↦ sheetDiff h (chooseH h) (hchoose_spec h).symm)
    have hmod : ∀ b : FreeAbelianGroup (Z ⟶ doubleEtale g u hu),
        (b - FreeAbelianGroup.map chooseH b, -corr b) ∈ doubleExtRel g u hu Z := by
      intro b
      refine FreeAbelianGroup.induction_on b
        (by
          rw [map_zero, sub_self, map_zero, neg_zero]
          exact AddSubgroup.zero_mem _)
        (fun h ↦ by
          refine AddSubgroup.subset_closure ⟨h, chooseH h, (hchoose_spec h).symm, ?_⟩
          apply Prod.ext
          · rfl
          · exact congrArg Neg.neg (FreeAbelianGroup.lift_apply_of _ h))
        (fun h hb ↦ by
          have hneg := AddSubgroup.neg_mem (doubleExtRel g u hu Z) hb
          have heq : -(FreeAbelianGroup.of h - FreeAbelianGroup.map chooseH (FreeAbelianGroup.of h),
              -corr (FreeAbelianGroup.of h)) =
              (-FreeAbelianGroup.of h - FreeAbelianGroup.map chooseH (-FreeAbelianGroup.of h),
                -corr (-FreeAbelianGroup.of h)) := by
            apply Prod.ext
            · change -(FreeAbelianGroup.of h -
                  FreeAbelianGroup.map chooseH (FreeAbelianGroup.of h)) = _
              rw [map_neg, neg_sub, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
            · change -(-corr (FreeAbelianGroup.of h)) = -corr (-FreeAbelianGroup.of h)
              rw [map_neg]
          exact heq ▸ hneg)
        (fun b₁ b₂ hb₁ hb₂ ↦ by
          have hadd := AddSubgroup.add_mem (doubleExtRel g u hu Z) hb₁ hb₂
          have heq : (b₁ - FreeAbelianGroup.map chooseH b₁, -corr b₁) +
              (b₂ - FreeAbelianGroup.map chooseH b₂, -corr b₂) =
              ((b₁ + b₂) - FreeAbelianGroup.map chooseH (b₁ + b₂), -corr (b₁ + b₂)) := by
            apply Prod.ext
            · change (b₁ - FreeAbelianGroup.map chooseH b₁) +
                (b₂ - FreeAbelianGroup.map chooseH b₂) = _
              rw [map_add, sub_add_sub_comm]
            · change -corr b₁ + -corr b₂ = -corr (b₁ + b₂)
              rw [map_add, neg_add]
          exact heq ▸ hadd)
    have hmap_eq : FreeAbelianGroup.map chooseH a = 0 := by
      have hcomp : FreeAbelianGroup.map chooseH =
          (FreeAbelianGroup.lift back).comp
            (FreeAbelianGroup.map (fun h ↦ h ≫ doubleProjEtale g u hu)) := by
        apply FreeAbelianGroup.lift_ext
        intro h
        rw [FreeAbelianGroup.map_of_apply, AddMonoidHom.comp_apply,
          FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of]
        dsimp only [back, chooseH]
        rw [dif_pos ⟨h, rfl⟩]
      rw [hcomp, AddMonoidHom.comp_apply, ha, map_zero]
    have hrel := hmod a
    rw [hmap_eq, sub_zero] at hrel
    refine ⟨c + corr a, ?_⟩
    change QuotientAddGroup.mk (0, c + corr a) = QuotientAddGroup.mk (a, c)
    rw [QuotientAddGroup.eq]
    have hpair : -(0, c + corr a) + (a, c) = (a, -corr a) := by
      apply Prod.ext
      · change -0 + a = a; rw [neg_zero, zero_add]
      · change -(c + corr a) + c = -corr a
        rw [neg_add, add_comm (-c), add_assoc, neg_add_cancel, add_zero]
    exact hpair.symm ▸ hrel

private lemma doubleExtPrePi_locallySurjective (g u : A1Ring) (hu : u ∣ g) :
    Presheaf.IsLocallySurjective J1 (doubleExtPrePi g u hu) := by
  refine ⟨fun {Z} s ↦ ?_⟩
  let W := awayEtale (2 * g)
  let V := doubleEtale g u hu
  let p := doubleProjEtale g u hu
  suffices hgen : ∀ (f : Z ⟶ W),
      Presheaf.imageSieve (doubleExtPrePi g u hu) (FreeAbelianGroup.of f) ∈ J1 Z by
    refine FreeAbelianGroup.induction_on s ?_ hgen ?_ ?_
    · refine J1.superset_covering (fun Y k _ ↦ ⟨0, by
        rw [map_zero]
        exact (map_zero _).symm⟩) (J1.top_mem Z)
    · intro f _
      refine J1.superset_covering ?_ (hgen f)
      rintro Y k ⟨q, hq⟩
      exact ⟨-q, by
        rw [map_neg, hq]
        exact (map_neg ((yoneda.obj W ⋙ AddCommGrpCat.free).map k.op).hom _).symm⟩
    · intro a b ha hb
      refine J1.superset_covering ?_ (J1.intersection_covering ha hb)
      rintro Y k ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
      exact ⟨q₁ + q₂, by
        rw [map_add, hq₁, hq₂]
        exact (map_add ((yoneda.obj W ⋙ AddCommGrpCat.free).map k.op).hom _ _).symm⟩
  intro f
  have hEtFst : Etale (pullback.fst f.left p.left) := by
    have : Etale p.left := etale_doubleProj g u hu
    infer_instance
  have hEtZ : Etale Z.hom := Z.prop
  have hEtP : Etale (pullback.fst f.left p.left ≫ Z.hom) := inferInstance
  let PEt : A1Scheme.Etale := MorphismProperty.Over.mk ⊤ (pullback.fst f.left p.left ≫ Z.hom) hEtP
  let fstEt : PEt ⟶ Z := MorphismProperty.Over.homMk (pullback.fst f.left p.left) rfl
  let sndEt : PEt ⟶ V := MorphismProperty.Over.homMk (pullback.snd f.left p.left) (by
    change pullback.snd f.left p.left ≫ V.hom = pullback.fst f.left p.left ≫ Z.hom
    have hcond : pullback.fst f.left p.left ≫ f.left = pullback.snd f.left p.left ≫ p.left :=
      pullback.condition
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (fun φ ↦ φ ≫ W.hom) hcond.symm).trans <|
      (Category.assoc _ _ _).trans
        (congrArg (fun φ ↦ pullback.fst f.left p.left ≫ φ) (etale_hom_w f)))
  have hcov : Sieve.ofArrows (fun _ : Unit ↦ PEt) (fun _ : Unit ↦ fstEt) ∈ J1 Z := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext z
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨v, hv⟩ := surjective_doubleProj g u hu (f.left z)
    obtain ⟨pt, hpt1, _⟩ := Scheme.Pullback.exists_preimage_pullback z v hv.symm
    exact ⟨(), pt, hpt1⟩
  refine J1.superset_covering ?_ hcov
  rintro Y k ⟨_, m, _, ⟨_⟩, rfl⟩
  refine ⟨QuotientAddGroup.mk (FreeAbelianGroup.of (m ≫ sndEt), 0), ?_⟩
  have hfac : (m ≫ sndEt) ≫ p = (m ≫ fstEt) ≫ f := by
    apply etale_hom_ext
    exact (Category.assoc m.left (pullback.snd f.left p.left) p.left).trans <|
      (congrArg (fun φ ↦ m.left ≫ φ) pullback.condition.symm).trans
        (Category.assoc m.left (pullback.fst f.left p.left) f.left).symm
  change FreeAbelianGroup.of ((m ≫ sndEt) ≫ p) = FreeAbelianGroup.of ((m ≫ fstEt) ≫ f)
  rw [hfac]

/-- The short exact sequence of abelian sheaves `0 → F2 → Ẽ_u → ℤ[h_W] → 0`. -/
def doubleExtShortComplex (g u : A1Ring) (hu : u ∣ g) :
    ShortComplex (Sheaf J1 AddCommGrpCat.{0}) :=
  let sh := presheafToSheaf J1 AddCommGrpCat.{0}
  let cIso : F2 ≅ sh.obj C2Presheaf :=
    isoF2C2 ≪≫ (asIso ((sheafificationAdjunction J1 AddCommGrpCat.{0}).counit.app C2Sheaf)).symm
  ShortComplex.mk
    (cIso.hom ≫ sh.map (doubleExtPreIota g u hu))
    (sh.map (doubleExtPrePi g u hu))
    (by
      rw [Category.assoc, ← sh.map_comp]
      have hz : doubleExtPreIota g u hu ≫ doubleExtPrePi g u hu = 0 := by
        apply NatTrans.ext
        funext Z
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro c
        rfl
      rw [hz, sh.map_zero, Limits.comp_zero])

private lemma doubleExtShortComplex_shortExact (g u : A1Ring) (hu : u ∣ g) :
    (doubleExtShortComplex g u hu).ShortExact := by
  let sh := presheafToSheaf J1 AddCommGrpCat.{0}
  let preSC : ShortComplex (A1Scheme.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}) :=
    ShortComplex.mk (doubleExtPreIota g u hu) (doubleExtPrePi g u hu) (by
      apply NatTrans.ext
      funext Z
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro c
      rfl)
  have hpreExact : preSC.Exact := by
    rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
    intro Z
    have hZ : IsZero (preSC.map ((evaluation _ _).obj Z)).homology :=
      (ShortComplex.exact_iff_isZero_homology _).mp (doubleExtPre_exact_app g u hu Z.unop)
    exact hZ.of_iso (preSC.mapHomologyIso ((evaluation _ _).obj Z)).symm
  have hmonoPre : Mono preSC.f := by
    have : ∀ Z, Mono (preSC.f.app Z) := fun Z ↦
      (AddCommGrpCat.mono_iff_injective _).mpr (doubleExtPreIota_injective g u hu Z.unop)
    exact NatTrans.mono_of_mono_app preSC.f
  have hshExact : (preSC.map sh).Exact := hpreExact.map sh
  have hshMono : Mono (preSC.map sh).f := by
    change Mono (sh.map preSC.f)
    infer_instance
  have hshEpi : Epi (preSC.map sh).g := by
    change Epi (sh.map (doubleExtPrePi g u hu))
    have hlsPre : Presheaf.IsLocallySurjective J1 (doubleExtPrePi g u hu) :=
      doubleExtPrePi_locallySurjective g u hu
    let _ : Sheaf.IsLocallySurjective (sh.map (doubleExtPrePi g u hu)) :=
      (Presheaf.isLocallySurjective_presheafToSheaf_map_iff J1 (doubleExtPrePi g u hu)).mpr hlsPre
    infer_instance
  let cIso : F2 ≅ sh.obj C2Presheaf :=
    isoF2C2 ≪≫ (asIso ((sheafificationAdjunction J1 AddCommGrpCat.{0}).counit.app C2Sheaf)).symm
  let scIso : doubleExtShortComplex g u hu ≅ preSC.map sh :=
    ShortComplex.isoMk cIso (Iso.refl _) (Iso.refl _)
      (by
        change cIso.hom ≫ sh.map (doubleExtPreIota g u hu) =
          (cIso.hom ≫ sh.map (doubleExtPreIota g u hu)) ≫ 𝟙 _
        exact (Category.comp_id _).symm)
      (by
        change 𝟙 _ ≫ sh.map (doubleExtPrePi g u hu) = sh.map (doubleExtPrePi g u hu) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id])
  exact ShortComplex.shortExact_of_iso scIso.symm ⟨hshExact⟩

/-- The `Ext¹` cohomology class `α_u ∈ F2.H' 1 (awayEtale (2 * g))` of `T² = u`. -/
def doubleExtClass (g u : A1Ring) (hu : u ∣ g) : F2.H' 1 (awayEtale (2 * g)) :=
  (doubleExtShortComplex_shortExact g u hu).extClass

/-! ### Part 5: Exact Galois stalk functor, `Ext¹` character map, Kummer & unramifiedness -/

abbrev K1 : Type := FractionRing A1Ring
abbrev Omega1 : Type := AlgebraicClosure K1
abbrev Gal1 : Type := Omega1 ≃ₐ[K1] Omega1
abbrev ZGal1 : Type := MonoidAlgebra ℤ Gal1
abbrev GalChar : Type := Additive Gal1 →+ ZMod 2

def genRingHom : A1Ring →+* Omega1 :=
  (algebraMap K1 Omega1).comp (algebraMap A1Ring K1)

def genPt : Spec (.of Omega1) ⟶ A1Scheme :=
  Spec.map (CommRingCat.ofHom genRingHom)

/-- The geometric generic point of the small etale site of `A1Scheme`. -/
def Φ1 : J1.Point := Scheme.pointSmallEtale genPt

abbrev pfFiber := Φ1.presheafFiber (A := AddCommGrpCat.{0})
abbrev sfFiber := Φ1.sheafFiber (A := AddCommGrpCat.{0})
abbrev toPf (Z : A1Scheme.Etale) (t : Φ1.fiber.obj Z)
    (P : A1Scheme.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}) : P.obj (op Z) ⟶ pfFiber.obj P :=
  Φ1.toPresheafFiber (A := AddCommGrpCat.{0}) Z t P

private lemma fiberObj_ext {Z : A1Scheme.Etale} {t₁ t₂ : Φ1.fiber.obj Z}
    (h : t₁.left = t₂.left) : t₁ = t₂ :=
  Over.OverMorphism.ext h

/-- Contravariant scheme automorphism `Spec(σ)` giving a LEFT action of `Gal1` on fibers:
since `(σ * τ)(x) = σ(τ(x)) = (τ ≫ σ)(x)` in `CommRingCat`, contravariance of `Spec.map` yields
`Spec(σ * τ) = Spec(σ) ≫ Spec(τ)`. -/
def galSpecMap (σ : Gal1) : Spec (.of Omega1) ⟶ Spec (.of Omega1) :=
  Spec.map (CommRingCat.ofHom σ.toRingHom)

private lemma galSpecMap_comp_genPt (σ : Gal1) : galSpecMap σ ≫ genPt = genPt := by
  dsimp only [galSpecMap, genPt]
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change σ (algebraMap K1 Omega1 (algebraMap A1Ring K1 a)) =
    algebraMap K1 Omega1 (algebraMap A1Ring K1 a)
  exact σ.commutes (algebraMap A1Ring K1 a)

private lemma galSpecMap_one : galSpecMap (1 : Gal1) = 𝟙 _ := by
  dsimp only [galSpecMap]
  have h1 : CommRingCat.ofHom (1 : Gal1).toRingHom = 𝟙 (CommRingCat.of Omega1) := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x; rfl
  rw [h1, Spec.map_id]

private lemma toPf_desc_apply {P : A1Scheme.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}} {T : AddCommGrpCat.{0}}
    (φ : ∀ (Z : A1Scheme.Etale), Φ1.fiber.obj Z → (P.obj (op Z) ⟶ T))
    (hφ : ∀ ⦃X Y : A1Scheme.Etale⦄ (f : X ⟶ Y) (x : Φ1.fiber.obj X),
      P.map f.op ≫ φ X x = φ Y (Φ1.fiber.map f x))
    (Z : A1Scheme.Etale) (t : Φ1.fiber.obj Z) (x : P.obj (op Z)) :
    Φ1.presheafFiberDesc φ hφ (toPf Z t P x) = φ Z t x :=
  congrFun (congrArg (fun ψ : P.obj (op Z) ⟶ T ↦ (ψ : _ → _))
    (Φ1.toPresheafFiber_presheafFiberDesc φ hφ Z t)) x

private lemma galSpecMap_mul (σ τ : Gal1) :
    galSpecMap (σ * τ) = galSpecMap σ ≫ galSpecMap τ := by
  dsimp only [galSpecMap]
  rw [← Spec.map_comp]
  rfl

/-- Left action of `Gal1` on `Φ1.fiber.obj Z`. -/
def galActFiber (σ : Gal1) {Z : A1Scheme.Etale} (t : Φ1.fiber.obj Z) : Φ1.fiber.obj Z :=
  Over.homMk (galSpecMap σ ≫ t.left)
    ((Category.assoc (galSpecMap σ) t.left Z.hom).trans
      ((congrArg (galSpecMap σ ≫ ·) (Over.w t)).trans (galSpecMap_comp_genPt σ)))

private lemma galActFiber_one {Z : A1Scheme.Etale} (t : Φ1.fiber.obj Z) :
    galActFiber 1 t = t :=
  fiberObj_ext <| (congrArg (· ≫ t.left) galSpecMap_one).trans (Category.id_comp t.left)

private lemma galActFiber_mul (σ τ : Gal1) {Z : A1Scheme.Etale} (t : Φ1.fiber.obj Z) :
    galActFiber (σ * τ) t = galActFiber σ (galActFiber τ t) :=
  fiberObj_ext <| (congrArg (· ≫ t.left) (galSpecMap_mul σ τ)).trans
    (Category.assoc (galSpecMap σ) (galSpecMap τ) t.left)

private lemma galActFiber_map (σ : Gal1) {Z₁ Z₂ : A1Scheme.Etale} (f : Z₁ ⟶ Z₂)
    (t : Φ1.fiber.obj Z₁) :
    galActFiber σ (Φ1.fiber.map f t) = Φ1.fiber.map f (galActFiber σ t) :=
  fiberObj_ext (Category.assoc (galSpecMap σ) t.left f.left).symm

/-- Left action of `σ : Gal1` on `pfFiber.obj P`. -/
def galActPre (σ : Gal1) (P : A1Scheme.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}) :
    pfFiber.obj P ⟶ pfFiber.obj P :=
  Φ1.presheafFiberDesc
    (fun Z t ↦ toPf Z (galActFiber σ t) P)
    (fun Z₁ Z₂ f t ↦ by
      rw [galActFiber_map σ f t]
      exact Φ1.toPresheafFiber_w f (galActFiber σ t) P)

private lemma toPresheafFiber_galActPre (σ : Gal1) (P : A1Scheme.Etaleᵒᵖ ⥤ AddCommGrpCat.{0})
    (Z : A1Scheme.Etale) (t : Φ1.fiber.obj Z) :
    toPf Z t P ≫ galActPre σ P = toPf Z (galActFiber σ t) P :=
  Φ1.toPresheafFiber_presheafFiberDesc _ _ Z t

private lemma galActPre_one (P : A1Scheme.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}) :
    galActPre 1 P = 𝟙 _ := by
  apply colimit.hom_ext
  rintro ⟨⟨Z, t⟩⟩
  change toPf Z t P ≫ galActPre 1 P = toPf Z t P ≫ 𝟙 _
  rw [toPresheafFiber_galActPre, galActFiber_one, Category.comp_id]

private lemma galActPre_mul (σ τ : Gal1) (P : A1Scheme.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}) :
    galActPre (σ * τ) P = galActPre τ P ≫ galActPre σ P := by
  apply colimit.hom_ext
  rintro ⟨⟨Z, t⟩⟩
  change toPf Z t P ≫ galActPre (σ * τ) P =
    toPf Z t P ≫ (galActPre τ P ≫ galActPre σ P)
  rw [toPresheafFiber_galActPre, ← Category.assoc, toPresheafFiber_galActPre,
    toPresheafFiber_galActPre, galActFiber_mul]

private lemma galActPre_naturality (σ : Gal1) {P Q : A1Scheme.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}}
    (f : P ⟶ Q) :
    galActPre σ P ≫ pfFiber.map f = pfFiber.map f ≫ galActPre σ Q := by
  apply colimit.hom_ext
  rintro ⟨⟨Z, t⟩⟩
  change toPf Z t P ≫ (galActPre σ P ≫ pfFiber.map f) =
    toPf Z t P ≫ (pfFiber.map f ≫ galActPre σ Q)
  rw [← Category.assoc, toPresheafFiber_galActPre, Φ1.toPresheafFiber_naturality,
    ← Category.assoc, Φ1.toPresheafFiber_naturality, Category.assoc, toPresheafFiber_galActPre]

/-- `ℤ`-linear representation of `Gal1` on `pfFiber.obj P`. -/
def galRepPre (P : A1Scheme.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}) :
    Representation ℤ Gal1 (pfFiber.obj P) where
  toFun σ := (galActPre σ P).hom.toIntLinearMap
  map_one' := by
    apply LinearMap.ext; intro x
    change (galActPre 1 P) x = x
    rw [galActPre_one]; rfl
  map_mul' σ τ := by
    apply LinearMap.ext; intro x
    change (galActPre (σ * τ) P) x = (galActPre σ P) ((galActPre τ P) x)
    rw [galActPre_mul]; rfl

/-- `ℤ`-linear representation of `Gal1` on `sfFiber.obj A`. -/
def galRep (A : Sheaf J1 AddCommGrpCat.{0}) :
    Representation ℤ Gal1 (sfFiber.obj A) :=
  galRepPre A.obj

def galLinear_of_comm {P Q : A1Scheme.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}}
    (φ : pfFiber.obj P ⟶ pfFiber.obj Q)
    (hcomm : ∀ σ : Gal1, galActPre σ P ≫ φ = φ ≫ galActPre σ Q) :
    (galRepPre P).asModule →ₗ[ZGal1] (galRepPre Q).asModule :=
  { toFun := fun x ↦ (galRepPre Q).asModuleEquiv.symm (φ ((galRepPre P).asModuleEquiv x))
    map_add' := fun x y ↦
      map_add φ.hom ((galRepPre P).asModuleEquiv x) ((galRepPre P).asModuleEquiv y)
    map_smul' := fun r x ↦ by
      let x' : pfFiber.obj P := (galRepPre P).asModuleEquiv x
      change φ ((MonoidAlgebra.lift ℤ _ Gal1 (galRepPre P) r) x') =
        (MonoidAlgebra.lift ℤ _ Gal1 (galRepPre Q) r) (φ x')
      rw [MonoidAlgebra.lift_apply, MonoidAlgebra.lift_apply, Finsupp.sum, Finsupp.sum,
        LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      change φ (r.coeff σ • (galActPre σ P x')) = r.coeff σ • (galActPre σ Q (φ x'))
      rw [map_zsmul]
      congr 1
      exact congrFun (congrArg (fun ψ : _ ⟶ _ ↦ (ψ : _ → _)) (hcomm σ)) x' }

/-- Exact Galois stalk functor `S_G : Sheaf J1 AddCommGrpCat.{0} ⥤ ModuleCat.{0} ZGal1`. -/
def S_G : Sheaf J1 AddCommGrpCat.{0} ⥤ ModuleCat.{0} ZGal1 where
  obj A := ModuleCat.of ZGal1 (galRep A).asModule
  map {A B} f := ModuleCat.ofHom
    (galLinear_of_comm (pfFiber.map f.hom) (fun σ ↦ galActPre_naturality σ f.hom))
  map_id A := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    let x' : pfFiber.obj A.obj := (galRep A).asModuleEquiv x
    change (galRep A).asModuleEquiv.symm (pfFiber.map (𝟙 A.obj) x') =
      (galRep A).asModuleEquiv.symm x'
    congr 1
    exact congrFun (congrArg (fun ψ : _ ⟶ _ ↦ (ψ : _ → _)) (pfFiber.map_id A.obj)) x'
  map_comp {A B C} f g := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    let x' : pfFiber.obj A.obj := (galRep A).asModuleEquiv x
    change (galRep C).asModuleEquiv.symm (pfFiber.map (f.hom ≫ g.hom) x') =
      (galRep C).asModuleEquiv.symm (pfFiber.map g.hom (pfFiber.map f.hom x'))
    congr 1
    exact congrFun (congrArg (fun ψ : _ ⟶ _ ↦ (ψ : _ → _)) (pfFiber.map_comp f.hom g.hom)) x'

/-- `S_G` composed with the forgetful functor to `AddCommGrpCat.{0}` is `sfFiber`. -/
def isoSGForget :
    S_G ⋙ forget₂ (ModuleCat.{0} ZGal1) AddCommGrpCat.{0} ≅ sfFiber :=
  NatIso.ofComponents
    (fun A ↦ (galRep A).asModuleEquiv.toAddEquiv.toAddCommGrpIso)
    (fun _ ↦ by apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; rfl)

instance preservesFiniteLimits_S_G : PreservesFiniteLimits S_G := by
  let _ : PreservesFiniteLimits (S_G ⋙ forget₂ (ModuleCat.{0} ZGal1) AddCommGrpCat.{0}) :=
    preservesFiniteLimits_of_natIso isoSGForget.symm
  exact preservesFiniteLimits_of_reflects_of_preserves S_G
    (forget₂ (ModuleCat.{0} ZGal1) AddCommGrpCat.{0})

instance preservesFiniteColimits_S_G : PreservesFiniteColimits S_G := by
  let _ : PreservesFiniteColimits (S_G ⋙ forget₂ (ModuleCat.{0} ZGal1) AddCommGrpCat.{0}) :=
    preservesFiniteColimits_of_natIso isoSGForget.symm
  exact preservesFiniteColimits_of_reflects_of_preserves S_G
    (forget₂ (ModuleCat.{0} ZGal1) AddCommGrpCat.{0})

instance additive_S_G : S_G.Additive :=
  Functor.additive_of_preserves_binary_products S_G

/-- Trivial `ZGal1`-module on an abelian group `M`. -/
def trivialGMod (M : Type) [AddCommGroup M] : ModuleCat.{0} ZGal1 :=
  ModuleCat.of ZGal1 (Representation.trivial ℤ Gal1 M).asModule

def trivEquiv (M : Type) [AddCommGroup M] : (trivialGMod M : Type) ≃ₗ[ℤ] M :=
  (Representation.trivial ℤ Gal1 M).asModuleEquiv

def trivOne : trivialGMod ℤ := (trivEquiv ℤ).symm (1 : ℤ)

def trivZMod (c : ZMod 2) : trivialGMod (ZMod 2) := (trivEquiv (ZMod 2)).symm c

private lemma single_coeff (σ : Gal1) (n : ℤ) :
    (MonoidAlgebra.single σ n : ZGal1).coeff = Finsupp.single σ n := rfl

private lemma trivialGMod_smul {M : Type} [AddCommGroup M] (r : ZGal1)
    (m : (Representation.trivial ℤ Gal1 M).asModule) :
    r • m = (r.coeff.sum fun _ n ↦ n) • m := by
  apply (Representation.trivial ℤ Gal1 M).asModuleEquiv.injective
  let m' : M := (Representation.trivial ℤ Gal1 M).asModuleEquiv m
  change (MonoidAlgebra.lift ℤ (Module.End ℤ M) Gal1 (Representation.trivial ℤ Gal1 M) r) m' =
    (r.coeff.sum fun _ n ↦ n) • m'
  rw [MonoidAlgebra.lift_apply, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change r.coeff σ • ((Representation.trivial ℤ Gal1 M) σ m') = r.coeff σ • m'
  rw [Representation.trivial_apply]

private lemma trivialGMod_single_smul {M : Type} [AddCommGroup M] (σ : Gal1) (n : ℤ)
    (m : (Representation.trivial ℤ Gal1 M).asModule) :
    (MonoidAlgebra.single σ n : ZGal1) • m = n • m := by
  rw [trivialGMod_smul, single_coeff, Finsupp.sum_single_index (rfl : (0 : ℤ) = 0)]

private lemma trivialGMod_smul' {M : Type} [AddCommGroup M] (r : ZGal1) (m : trivialGMod M) :
    r • m = (r.coeff.sum fun _ n ↦ n) • m :=
  trivialGMod_smul r m

private lemma trivialGMod_single_smul' {M : Type} [AddCommGroup M] (σ : Gal1) (n : ℤ)
    (m : trivialGMod M) : (MonoidAlgebra.single σ n : ZGal1) • m = n • m :=
  trivialGMod_single_smul σ n m

/-- Augmentation morphism `ℤ[Gal1] ⟶ ℤ`. -/
def augMap : ModuleCat.of ZGal1 ZGal1 ⟶ trivialGMod ℤ :=
  ModuleCat.ofHom
    { toFun := fun r ↦ (trivEquiv ℤ).symm (r.coeff.sum fun _ n ↦ n)
      map_add' := fun r s ↦ by
        classical
        apply (trivEquiv ℤ).injective
        change (r.coeff + s.coeff).sum (fun _ n ↦ n) =
          (r.coeff.sum fun _ n ↦ n) + (s.coeff.sum fun _ n ↦ n)
        exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      map_smul' := fun a r ↦ by
        change (Representation.trivial ℤ Gal1 ℤ).asModuleEquiv.symm
            ((a * r).coeff.sum fun _ n ↦ n) =
          a • (Representation.trivial ℤ Gal1 ℤ).asModuleEquiv.symm (r.coeff.sum fun _ n ↦ n)
        rw [trivialGMod_smul]
        apply (Representation.trivial ℤ Gal1 ℤ).asModuleEquiv.injective
        change ((a * r).coeff.sum fun _ n ↦ n : ℤ) =
          (a.coeff.sum fun _ n ↦ n) • (r.coeff.sum fun _ n ↦ n)
        rw [zsmul_eq_mul, Int.cast_id]
        let ε : ZGal1 →ₐ[ℤ] ℤ := MonoidAlgebra.lift ℤ ℤ Gal1
          { toFun := fun _ ↦ (1 : ℤ), map_one' := rfl, map_mul' := fun _ _ ↦ (mul_one 1).symm }
        have hε : ∀ x : ZGal1, ε x = x.coeff.sum fun _ n ↦ n := fun x ↦ by
          dsimp only [ε]
          rw [MonoidAlgebra.lift_apply]
          simp [Finsupp.sum]
        rw [← hε (a * r), ← hε a, ← hε r, map_mul] }

/-- Augmentation ideal `I_G = ker(ε)`. -/
def augIdeal : Submodule ZGal1 ZGal1 := LinearMap.ker augMap.hom

def augIota : ModuleCat.of ZGal1 augIdeal ⟶ ModuleCat.of ZGal1 ZGal1 :=
  ModuleCat.ofHom augIdeal.subtype

/-- Augmentation short exact sequence `0 → I_G → ℤ[Gal1] → ℤ → 0`. -/
def augSC : ShortComplex (ModuleCat.{0} ZGal1) :=
  ShortComplex.mk augIota augMap (by
    apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨r, hr⟩
    exact hr)

private lemma augSC_shortExact : augSC.ShortExact := by
  have hmono : Mono augSC.f := (ModuleCat.mono_iff_injective augIota).mpr Subtype.val_injective
  have hepi : Epi augSC.g := (ModuleCat.epi_iff_surjective augMap).mpr fun n ↦
    ⟨MonoidAlgebra.single 1 ((Representation.trivial ℤ Gal1 ℤ).asModuleEquiv n), by
      apply (Representation.trivial ℤ Gal1 ℤ).asModuleEquiv.injective
      change (MonoidAlgebra.single 1 _ : ZGal1).coeff.sum (fun _ k ↦ k) = _
      rw [single_coeff, Finsupp.sum_single_index rfl]⟩
  have hex : augSC.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro r hr
    exact ⟨⟨r, hr⟩, rfl⟩
  exact ⟨hex⟩

/-- Standard generator `[σ] - [1]` of `augIdeal`. -/
def augGen (σ : Gal1) : augIdeal :=
  ⟨MonoidAlgebra.single σ (1 : ℤ) - MonoidAlgebra.single 1 (1 : ℤ), by
    change augMap (MonoidAlgebra.single σ 1 - MonoidAlgebra.single 1 1) = 0
    rw [map_sub]
    change (MonoidAlgebra.single σ (1 : ℤ) : ZGal1).coeff.sum (fun _ n ↦ n) -
      (MonoidAlgebra.single (1 : Gal1) (1 : ℤ) : ZGal1).coeff.sum (fun _ n ↦ n) = 0
    rw [single_coeff, single_coeff, Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl, sub_self]⟩

private lemma augGen_mul (σ τ : Gal1) :
    augGen (σ * τ) = (MonoidAlgebra.single σ (1 : ℤ) : ZGal1) • augGen τ + augGen σ := by
  apply Subtype.ext
  change MonoidAlgebra.single (σ * τ) (1 : ℤ) - MonoidAlgebra.single 1 1 =
    MonoidAlgebra.single σ 1 * (MonoidAlgebra.single τ 1 - MonoidAlgebra.single 1 1) +
      (MonoidAlgebra.single σ 1 - MonoidAlgebra.single 1 1)
  rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, mul_one,
    sub_add_sub_cancel]

private lemma augIdeal_eq_sum_augGen (x : augIdeal) :
    x = x.1.coeff.sum fun σ n ↦ (n : ℤ) • augGen σ := by
  apply Subtype.ext
  have hsum0 : x.1.coeff.sum (fun _ n ↦ n) = 0 := x.2
  rw [Finsupp.sum, Submodule.coe_sum]
  change x.1 = ∑ σ ∈ x.1.coeff.support,
    x.1.coeff σ • (MonoidAlgebra.single σ (1 : ℤ) - MonoidAlgebra.single (1 : Gal1) 1)
  have hsplit : ∑ σ ∈ x.1.coeff.support,
      x.1.coeff σ • (MonoidAlgebra.single σ (1 : ℤ) - MonoidAlgebra.single (1 : Gal1) 1) =
      (∑ σ ∈ x.1.coeff.support, MonoidAlgebra.single σ (x.1.coeff σ)) -
      (∑ σ ∈ x.1.coeff.support, x.1.coeff σ) • MonoidAlgebra.single (1 : Gal1) (1 : ℤ) := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsplit]
  have hz : (∑ σ ∈ x.1.coeff.support, x.1.coeff σ) = 0 := hsum0
  rw [hz, zero_smul, sub_zero]
  exact (MonoidAlgebra.sum_coeff_single x.1).symm

/-- Additive isomorphism `Hom_{ℤ[G]}(I_G, ZMod 2) ≃+ GalChar`. -/
def homAugIdealEquiv :
    (augSC.X₁ ⟶ trivialGMod (ZMod 2)) ≃+ GalChar where
  toFun φ :=
    let φ' : augIdeal →ₗ[ZGal1] trivialGMod (ZMod 2) := φ.hom
    { toFun := fun σ ↦ trivEquiv (ZMod 2) (φ' (augGen (Additive.toMul σ)))
      map_zero' := by
        have h1 : augGen (1 : Gal1) = 0 := Subtype.ext (sub_self _)
        change trivEquiv (ZMod 2) (φ' (augGen 1)) = 0
        rw [h1, map_zero, map_zero]
      map_add' := fun σ τ ↦ by
        change trivEquiv (ZMod 2) (φ' (augGen (Additive.toMul σ * Additive.toMul τ))) = _
        rw [augGen_mul, map_add, map_smul, trivialGMod_single_smul', one_zsmul, add_comm,
          map_add] }
  invFun c := ModuleCat.ofHom
    { toFun := fun x ↦ trivZMod (x.1.coeff.sum fun σ n ↦ (n : ZMod 2) * c (Additive.ofMul σ))
      map_add' := fun x y ↦ by
        classical
        apply (Representation.trivial ℤ Gal1 (ZMod 2)).asModuleEquiv.injective
        change (x.1.coeff + y.1.coeff).sum (fun σ n ↦ (n : ZMod 2) * c (Additive.ofMul σ)) =
          (x.1.coeff.sum fun σ n ↦ (n : ZMod 2) * c (Additive.ofMul σ)) +
          (y.1.coeff.sum fun σ n ↦ (n : ZMod 2) * c (Additive.ofMul σ))
        exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)
      map_smul' := fun a x ↦ by
        let F : ZGal1 →+ ZMod 2 :=
          { toFun := fun r ↦ r.coeff.sum fun σ n ↦ (n : ZMod 2) * c (Additive.ofMul σ)
            map_zero' := by simp
            map_add' := fun r s ↦ by
              classical
              change (r.coeff + s.coeff).sum _ = _
              exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring) }
        have hsingle : ∀ (σ : Gal1) (k : ℤ),
            F (MonoidAlgebra.single σ k * x.1) = k • F x.1 := by
          intro σ k
          have hx : x.1 = x.1.coeff.sum fun τ n ↦ MonoidAlgebra.single τ n :=
            (MonoidAlgebra.sum_coeff_single x.1).symm
          have hmul : MonoidAlgebra.single σ k * x.1 =
              x.1.coeff.sum fun τ n ↦ MonoidAlgebra.single (σ * τ) (k * n) := by
            conv_lhs => rw [hx]
            rw [Finsupp.sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            rw [MonoidAlgebra.single_mul_single]
          rw [hmul, Finsupp.sum, map_sum]
          have hterm : ∀ τ ∈ x.1.coeff.support,
              F (MonoidAlgebra.single (σ * τ) (k * x.1.coeff τ)) =
                ((k * x.1.coeff τ : ℤ) : ZMod 2) * c (Additive.ofMul σ) +
                ((k * x.1.coeff τ : ℤ) : ZMod 2) * c (Additive.ofMul τ) := by
            intro τ _
            change (MonoidAlgebra.single (σ * τ) (k * x.1.coeff τ) : ZGal1).coeff.sum
              (fun g m ↦ (m : ZMod 2) * c (Additive.ofMul g)) = _
            rw [single_coeff, Finsupp.sum_single_index (by simp)]
            have hmulc : c (Additive.ofMul (σ * τ)) =
                c (Additive.ofMul σ) + c (Additive.ofMul τ) :=
              c.map_add (Additive.ofMul σ) (Additive.ofMul τ)
            rw [hmulc, mul_add]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          have hz0 : (∑ τ ∈ x.1.coeff.support,
              ((k * x.1.coeff τ : ℤ) : ZMod 2) * c (Additive.ofMul σ)) = 0 := by
            have hfac : (∑ τ ∈ x.1.coeff.support,
                ((k * x.1.coeff τ : ℤ) : ZMod 2) * c (Additive.ofMul σ)) =
                ((k : ZMod 2) * ((∑ τ ∈ x.1.coeff.support, x.1.coeff τ : ℤ) : ZMod 2)) *
                  c (Additive.ofMul σ) := by
              rw [← Finset.sum_mul, Int.cast_sum, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun τ _ ↦ ?_
              push_cast; rfl
            rw [hfac]
            have hsum0 : (∑ τ ∈ x.1.coeff.support, x.1.coeff τ) = 0 := x.2
            rw [hsum0, Int.cast_zero, mul_zero, zero_mul]
          rw [hz0, zero_add, zsmul_eq_mul]
          change (∑ τ ∈ x.1.coeff.support,
              ((k * x.1.coeff τ : ℤ) : ZMod 2) * c (Additive.ofMul τ)) =
            (k : ZMod 2) * (∑ τ ∈ x.1.coeff.support, (x.1.coeff τ : ZMod 2) * c (Additive.ofMul τ))
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          push_cast; ring
        change trivZMod (F (a * x.1)) = a • trivZMod (F x.1)
        rw [trivialGMod_smul']
        apply (trivEquiv (ZMod 2)).injective
        change F (a * x.1) = (a.coeff.sum fun _ k ↦ k) • F x.1
        have ha : a = a.coeff.sum fun σ k ↦ MonoidAlgebra.single σ k :=
          (MonoidAlgebra.sum_coeff_single a).symm
        conv_lhs => rw [ha]
        rw [Finsupp.sum, Finset.sum_mul, map_sum, Finsupp.sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun σ _ ↦ hsingle σ (a.coeff σ) }
  left_inv φ := by
    let φ' : augIdeal →ₗ[ZGal1] trivialGMod (ZMod 2) := φ.hom
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    let x' : augIdeal := x
    apply (trivEquiv (ZMod 2)).injective
    change (x'.1.coeff.sum fun σ n ↦ (n : ZMod 2) * trivEquiv (ZMod 2) (φ' (augGen σ))) =
      trivEquiv (ZMod 2) (φ' x')
    conv_rhs => rw [augIdeal_eq_sum_augGen x']
    rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_zsmul, map_zsmul, zsmul_eq_mul]
  right_inv c := by
    classical
    apply AddMonoidHom.ext; intro σ
    let σ' := Additive.toMul σ
    change (MonoidAlgebra.single σ' (1 : ℤ) - MonoidAlgebra.single (1 : Gal1) 1 : ZGal1).coeff.sum
      (fun g n ↦ (n : ZMod 2) * c (Additive.ofMul g)) = c σ
    have hcoeff : (MonoidAlgebra.single σ' (1 : ℤ) -
        MonoidAlgebra.single (1 : Gal1) 1 : ZGal1).coeff =
        Finsupp.single σ' (1 : ℤ) + Finsupp.single (1 : Gal1) (-1 : ℤ) := by
      ext g
      change (MonoidAlgebra.single σ' (1 : ℤ) : ZGal1).coeff g -
        (MonoidAlgebra.single (1 : Gal1) (1 : ℤ) : ZGal1).coeff g =
        Finsupp.single σ' (1 : ℤ) g + Finsupp.single (1 : Gal1) (-1 : ℤ) g
      rw [single_coeff, single_coeff, sub_eq_add_neg, Finsupp.single_neg, Finsupp.neg_apply]
    rw [hcoeff, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    have hc1 : c (Additive.ofMul (1 : Gal1)) = 0 := c.map_zero
    rw [hc1, mul_zero, add_zero, Int.cast_one, one_mul]
    rfl
  map_add' φ₁ φ₂ := by
    apply AddMonoidHom.ext; intro σ; rfl

/-- Postcomposition with `augSC_shortExact.extClass` gives an iso onto `Ext¹(ℤ, ZMod 2)`. -/
def postAugAddHom :
    (augSC.X₁ ⟶ trivialGMod (ZMod 2)) →+
      Abelian.Ext (trivialGMod ℤ) (trivialGMod (ZMod 2)) 1 where
  toFun φ := augSC_shortExact.extClass.comp (Abelian.Ext.mk₀ φ) (add_zero 1)
  map_zero' := by rw [Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]; rfl
  map_add' φ₁ φ₂ := by rw [Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]; rfl

private lemma postAugAddHom_bijective : Function.Bijective postAugAddHom := by
  constructor
  · rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
    intro φ hφ
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ augSC_shortExact
      (trivialGMod (ZMod 2)) (Abelian.Ext.mk₀ φ) (add_zero 1) hφ
    obtain ⟨ψ, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x₂
    rw [Abelian.Ext.mk₀_comp_mk₀] at hx₂
    have hcomp : augIota ≫ ψ = φ := (Abelian.Ext.mk₀_bijective _ _).1 hx₂
    let ψ' : ZGal1 →ₗ[ZGal1] trivialGMod (ZMod 2) := ψ.hom
    apply homAugIdealEquiv.injective
    rw [map_zero]
    apply AddMonoidHom.ext; intro σ
    change trivEquiv (ZMod 2) (φ (augGen (Additive.toMul σ))) = 0
    rw [← hcomp]
    change trivEquiv (ZMod 2)
      (ψ' (MonoidAlgebra.single (Additive.toMul σ) 1 - MonoidAlgebra.single 1 1)) = 0
    have h1 : (MonoidAlgebra.single (Additive.toMul σ) (1 : ℤ) -
        MonoidAlgebra.single (1 : Gal1) 1 : ZGal1) =
        (MonoidAlgebra.single (Additive.toMul σ) (1 : ℤ) -
          MonoidAlgebra.single (1 : Gal1) 1 : ZGal1) • (1 : ZGal1) := (mul_one _).symm
    rw [h1, map_smul, sub_smul, trivialGMod_single_smul', trivialGMod_single_smul', sub_self,
      map_zero]
  · intro e
    have _ : Projective (ModuleCat.of ZGal1 ZGal1) := inferInstance
    have hz : (Abelian.Ext.mk₀ augMap).comp e (zero_add 1) = 0 :=
      Abelian.Ext.eq_zero_of_projective _
    obtain ⟨x₁, hx₁⟩ := Abelian.Ext.contravariant_sequence_exact₃ augSC_shortExact
      (trivialGMod (ZMod 2)) e hz (add_zero 1)
    obtain ⟨φ, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x₁
    exact ⟨φ, hx₁⟩

/-- Canonical isomorphism `Ext¹_{ℤ[Gal1]}(ℤ, ZMod 2) ≃+ GalChar`. -/
def ext1TrivialEquiv :
    Abelian.Ext (trivialGMod ℤ) (trivialGMod (ZMod 2)) 1 ≃+ GalChar :=
  (AddEquiv.ofBijective postAugAddHom postAugAddHom_bijective).symm.trans homAugIdealEquiv

/-- Master evaluation formula: for any SES `0 → X₁ → X₂ → X₃ → 0` of `ZGal1`-modules with
`e₁ : X₁ ≅ ZMod 2`, `f : ℤ ⟶ X₃`, and lift `m : X₂` of `f 1`, the induced character sends
`σ` to the unique `c : ZMod 2` with `S.f (e₁.inv c) = [σ] • m - m`. -/
private lemma ext1TrivialEquiv_eval {S : ShortComplex (ModuleCat.{0} ZGal1)}
    (hS : S.ShortExact) (e₁ : S.X₁ ≅ trivialGMod (ZMod 2))
    (f : trivialGMod ℤ ⟶ S.X₃) (m : S.X₂) (hm : S.g m = f trivOne) (σ : Gal1) :
    S.f (e₁.inv (trivZMod (ext1TrivialEquiv
      (((Abelian.Ext.mk₀ f).comp hS.extClass (zero_add 1)).comp
        (Abelian.Ext.mk₀ e₁.hom) (add_zero 1)) (Additive.ofMul σ)))) =
      (MonoidAlgebra.single σ (1 : ℤ) : ZGal1) • m - m := by
  let ψ : ModuleCat.of ZGal1 ZGal1 ⟶ S.X₂ :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ZGal1 S.X₂ m)
  have hcomm2 : ψ ≫ S.g = augMap ≫ f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro r
    change S.g (r • m) = f (augMap r)
    rw [map_smul, hm]
    have h1 : augMap r = r • trivOne := by
      rw [trivialGMod_smul']
      apply (trivEquiv ℤ).injective
      change (r.coeff.sum fun _ n ↦ n : ℤ) = (r.coeff.sum fun _ n ↦ n) • (1 : ℤ)
      rw [zsmul_eq_mul, mul_one, Int.cast_id]
    rw [h1, map_smul]
  have hker : ∀ x : augIdeal, S.g (ψ (augIota x)) = 0 := fun x ↦ by
    have := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) hcomm2) (augIota x)
    change S.g (ψ (augIota x)) = f (augMap x.1) at this
    rw [this]
    have hx0 : augMap x.1 = 0 := x.2
    rw [hx0, map_zero]
  have hex : ∀ x : augIdeal, ∃ a : S.X₁, S.f a = ψ (augIota x) := fun x ↦
    (ShortComplex.moduleCat_exact_iff S).mp hS.exact (ψ (augIota x)) (hker x)
  have hfinj : Function.Injective S.f := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  let φ₀Fun : augIdeal → S.X₁ := fun x ↦ (hex x).choose
  have hφ₀_spec : ∀ x : augIdeal, S.f (φ₀Fun x) = ψ (augIota x) := fun x ↦ (hex x).choose_spec
  let φ₀ : augSC.X₁ ⟶ S.X₁ := ModuleCat.ofHom
    { toFun := φ₀Fun
      map_add' := fun x y ↦ hfinj (by rw [map_add, hφ₀_spec, hφ₀_spec, hφ₀_spec, map_add, map_add])
      map_smul' := fun r x ↦ hfinj (by
        rw [map_smul, hφ₀_spec, hφ₀_spec, map_smul, map_smul]; rfl) }
  have hcomm1 : φ₀ ≫ S.f = augIota ≫ ψ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact hφ₀_spec x
  let mor : augSC ⟶ S := { τ₁ := φ₀, τ₂ := ψ, τ₃ := f, comm₁₂ := hcomm1, comm₂₃ := hcomm2 }
  have hnat := ShortComplex.ShortExact.extClass_naturality augSC_shortExact hS mor
  have hpost : postAugAddHom (φ₀ ≫ e₁.hom) =
      ((Abelian.Ext.mk₀ f).comp hS.extClass (zero_add 1)).comp
        (Abelian.Ext.mk₀ e₁.hom) (add_zero 1) := by
    change augSC_shortExact.extClass.comp (Abelian.Ext.mk₀ (φ₀ ≫ e₁.hom)) (add_zero 1) = _
    rw [← Abelian.Ext.mk₀_comp_mk₀,
      ← Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (add_zero 1), hnat]
    rfl
  have heq : ext1TrivialEquiv
      (((Abelian.Ext.mk₀ f).comp hS.extClass (zero_add 1)).comp
        (Abelian.Ext.mk₀ e₁.hom) (add_zero 1)) = homAugIdealEquiv (φ₀ ≫ e₁.hom) := by
    rw [← hpost]
    dsimp only [ext1TrivialEquiv, AddEquiv.trans_apply]
    congr 1
    exact (AddEquiv.ofBijective postAugAddHom postAugAddHom_bijective).symm_apply_apply _
  rw [heq]
  change S.f (e₁.inv (e₁.hom (φ₀ (augGen σ)))) = _
  have hinv : e₁.inv (e₁.hom (φ₀ (augGen σ))) = φ₀ (augGen σ) :=
    congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) e₁.hom_inv_id) _
  rw [hinv]
  change S.f (φ₀Fun (augGen σ)) = _
  rw [hφ₀_spec]
  change (MonoidAlgebra.single σ (1 : ℤ) - MonoidAlgebra.single (1 : Gal1) 1 : ZGal1) • m = _
  rw [sub_smul]
  have h1 : (MonoidAlgebra.single (1 : Gal1) (1 : ℤ) : ZGal1) = 1 := rfl
  rw [h1, one_smul]

/-- Evaluation at `t.left default` gives `S_G.obj C2Sheaf ≅ trivialGMod (ZMod 2)`. -/
def isoSGC2 : S_G.obj C2Sheaf ≅ trivialGMod (ZMod 2) := by
  let pt0 : Spec (.of Omega1) := default
  let evalFam : ∀ (Z : A1Scheme.Etale), Φ1.fiber.obj Z →
      (C2Presheaf.obj (op Z) ⟶ AddCommGrpCat.of (ZMod 2)) :=
    fun _ t ↦ AddCommGrpCat.ofHom
      { toFun := fun (c : C(_, ZMod 2)) ↦ c (t.left pt0)
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
  have hevalFam : ∀ ⦃Z₁ Z₂ : A1Scheme.Etale⦄ (f : Z₁ ⟶ Z₂) (t : Φ1.fiber.obj Z₁),
      C2Presheaf.map f.op ≫ evalFam Z₁ t = evalFam Z₂ (Φ1.fiber.map f t) := fun _ _ _ _ ↦ by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro c; rfl
  let evalAb : pfFiber.obj C2Presheaf ⟶ AddCommGrpCat.of (ZMod 2) :=
    Φ1.presheafFiberDesc evalFam hevalFam
  have heval_gal : ∀ σ : Gal1, galActPre σ C2Presheaf ≫ evalAb = evalAb := fun σ ↦ by
    apply colimit.hom_ext
    rintro ⟨⟨Z, t⟩⟩
    change toPf Z t C2Presheaf ≫ (galActPre σ C2Presheaf ≫ evalAb) =
      toPf Z t C2Presheaf ≫ evalAb
    have hL : toPf Z t C2Presheaf ≫ (galActPre σ C2Presheaf ≫ evalAb) =
        evalFam Z (galActFiber σ t) :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ evalAb) (toPresheafFiber_galActPre σ C2Presheaf Z t)).trans
          (Φ1.toPresheafFiber_presheafFiberDesc evalFam hevalFam Z (galActFiber σ t))
    have hR : toPf Z t C2Presheaf ≫ evalAb = evalFam Z t :=
      Φ1.toPresheafFiber_presheafFiberDesc evalFam hevalFam Z t
    refine hL.trans (Eq.trans ?_ hR.symm)
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro c
    let c' : C(Z.left, ZMod 2) := c
    change c' (t.left (galSpecMap σ pt0)) = c' (t.left pt0)
    rw [Subsingleton.elim (galSpecMap σ pt0) pt0]
  let evalLin : (galRep C2Sheaf).asModule →ₗ[ZGal1]
      (Representation.trivial ℤ Gal1 (ZMod 2)).asModule :=
    { toFun := fun x ↦ trivZMod (evalAb ((galRep C2Sheaf).asModuleEquiv x))
      map_add' := fun x y ↦ map_add evalAb.hom
        ((galRep C2Sheaf).asModuleEquiv x) ((galRep C2Sheaf).asModuleEquiv y)
      map_smul' := fun r x ↦ by
        let x' : pfFiber.obj C2Presheaf := (galRep C2Sheaf).asModuleEquiv x
        apply (trivEquiv (ZMod 2)).injective
        change evalAb ((MonoidAlgebra.lift ℤ _ Gal1 (galRepPre C2Presheaf) r) x') =
          trivEquiv (ZMod 2) (r • trivZMod (evalAb x'))
        rw [trivialGMod_smul', MonoidAlgebra.lift_apply, Finsupp.sum, Finsupp.sum,
          LinearMap.sum_apply, map_sum]
        change ∑ σ ∈ r.coeff.support, evalAb (r.coeff σ • galActPre σ C2Presheaf x') =
          (∑ σ ∈ r.coeff.support, r.coeff σ) • evalAb x'
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [map_zsmul]
        congr 1
        exact congrFun (congrArg (fun ψ : _ ⟶ _ ↦ (ψ : _ → _)) (heval_gal σ)) x' }
  have hbij : Function.Bijective evalLin := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      let x' : pfFiber.obj C2Presheaf := (galRep C2Sheaf).asModuleEquiv x
      obtain ⟨Z, t, c, hcx⟩ := Φ1.toPresheafFiber_jointly_surjective (A := AddCommGrpCat.{0}) x'
      let c' : C(Z.left, ZMod 2) := c
      have hx' : evalAb (toPf Z t C2Presheaf c') = 0 := by
        have h1 : evalAb x' = 0 :=
          congrArg (Representation.trivial ℤ Gal1 (ZMod 2)).asModuleEquiv hx
        exact (congrArg evalAb hcx).trans h1
      have hc0 : c' (t.left pt0) = 0 :=
        (toPf_desc_apply evalFam hevalFam Z t c').symm.trans hx'
      let U : Z.left.Opens := ⟨c' ⁻¹' {0}, (isOpen_discrete {0}).preimage c'.continuous⟩
      have hUmem : t.left pt0 ∈ U := hc0
      have hEtU : Etale (U.ι ≫ Z.hom) := by
        have : Etale Z.hom := Z.prop
        infer_instance
      let UEt : A1Scheme.Etale := MorphismProperty.Over.mk ⊤ (U.ι ≫ Z.hom) hEtU
      let uHom : UEt ⟶ Z := MorphismProperty.Over.homMk U.ι rfl
      have hrange : Set.range t.left ⊆ Set.range U.ι := by
        rintro _ ⟨a, rfl⟩
        let a' : Spec (.of Omega1) := a
        have ha : a' = pt0 := Subsingleton.elim a' pt0
        have hmem : t.left a ∈ U :=
          congrArg (fun p : Spec (.of Omega1) ↦ t.left p) ha ▸ hUmem
        exact (Set.ext_iff.mp (Scheme.Opens.range_ι U) (t.left a)).mpr hmem
      let tUleft : Spec (.of Omega1) ⟶ U.toScheme := IsOpenImmersion.lift U.ι t.left hrange
      have htUfac : tUleft ≫ U.ι = t.left := IsOpenImmersion.lift_fac U.ι t.left hrange
      let tU : Φ1.fiber.obj UEt := Over.homMk tUleft
        ((Category.assoc tUleft U.ι Z.hom).symm.trans
          ((congrArg (· ≫ Z.hom) htUfac).trans (Over.w t)))
      have hfib : Φ1.fiber.map uHom tU = t := fiberObj_ext htUfac
      have hzero : C2Presheaf.map uHom.op c' = 0 := by
        apply ContinuousMap.ext; intro y
        have hy : U.ι y ∈ U := (Set.ext_iff.mp (Scheme.Opens.range_ι U) (U.ι y)).mp ⟨y, rfl⟩
        exact hy
      apply (galRep C2Sheaf).asModuleEquiv.injective
      change x' = 0
      rw [← hcx, ← hfib, ← Φ1.toPresheafFiber_w_apply uHom tU C2Presheaf c', hzero, map_zero]
    · intro a
      let a' : ZMod 2 := (Representation.trivial ℤ Gal1 (ZMod 2)).asModuleEquiv a
      let t0 : Φ1.fiber.obj topEtale := Over.homMk genPt (Category.comp_id _)
      let c0 : C2Presheaf.obj (op topEtale) := ContinuousMap.const _ a'
      refine ⟨(galRep C2Sheaf).asModuleEquiv.symm (toPf topEtale t0 C2Presheaf c0), ?_⟩
      apply (Representation.trivial ℤ Gal1 (ZMod 2)).asModuleEquiv.injective
      exact toPf_desc_apply evalFam hevalFam topEtale t0 c0
  exact (LinearEquiv.ofBijective evalLin hbij).toModuleIso

/-- Canonical isomorphism `S_G.obj F2 ≅ trivialGMod (ZMod 2)`. -/
def isoSGF2 : S_G.obj F2 ≅ trivialGMod (ZMod 2) :=
  S_G.mapIso isoF2C2 ≪≫ isoSGC2

private lemma isUnit_genRingHom (f : A1Ring) (hf : f ≠ 0) : IsUnit (genRingHom f) := by
  refine IsUnit.mk0 _ ?_
  dsimp only [genRingHom, RingHom.comp_apply]
  intro h0
  have h1 : algebraMap A1Ring K1 f = 0 :=
    (map_eq_zero_iff (algebraMap K1 Omega1) (RingHom.injective _)).mp h0
  exact hf ((map_eq_zero_iff (algebraMap A1Ring K1)
    (IsFractionRing.injective A1Ring K1)).mp h1)

/-- Unique ring hom `AwayRing f →+* Omega1` over `A1Ring` for `f ≠ 0`. -/
def genAwayRingHom (f : A1Ring) (hf : f ≠ 0) : AwayRing f →+* Omega1 :=
  IsLocalization.Away.lift f (isUnit_genRingHom f hf)

private lemma genAwayRingHom_comp (f : A1Ring) (hf : f ≠ 0) :
    (genAwayRingHom f hf).comp (algebraMap A1Ring (AwayRing f)) = genRingHom := by
  apply RingHom.ext; intro a
  dsimp only [genAwayRingHom, RingHom.comp_apply]
  exact IsLocalization.Away.lift_eq f (isUnit_genRingHom f hf) a

/-- Unique geometric generic point in `Φ1.fiber.obj (awayEtale f)` for `f ≠ 0`. -/
def genAwayPt (f : A1Ring) (hf : f ≠ 0) : Φ1.fiber.obj (awayEtale f) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (genAwayRingHom f hf))) (by
    change Spec.map (CommRingCat.ofHom (genAwayRingHom f hf)) ≫ awayToA1 f = genPt
    dsimp only [awayToA1, genPt]
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (genAwayRingHom_comp f hf))

private lemma genAwayPt_unique (f : A1Ring) (hf : f ≠ 0) (t : Φ1.fiber.obj (awayEtale f)) :
    t = genAwayPt f hf := by
  apply fiberObj_ext
  change t.left = Spec.map (CommRingCat.ofHom (genAwayRingHom f hf))
  have hw : t.left ≫ awayToA1 f = genPt := Over.w t
  let φ : AwayRing f →+* Omega1 := (Scheme.Spec.preimage t.left).unop.hom
  have ht : Spec.map (CommRingCat.ofHom φ) = t.left := Scheme.Spec.map_preimage t.left
  have hcomp : φ.comp (algebraMap A1Ring (AwayRing f)) = genRingHom := by
    have h1 : Spec.map (CommRingCat.ofHom (φ.comp (algebraMap A1Ring (AwayRing f)))) =
        Spec.map (CommRingCat.ofHom genRingHom) := by
      have h2 : CommRingCat.ofHom (φ.comp (algebraMap A1Ring (AwayRing f))) =
          CommRingCat.ofHom (algebraMap A1Ring (AwayRing f)) ≫ CommRingCat.ofHom φ := rfl
      rw [h2, Spec.map_comp, ht]
      exact hw
    exact congrArg (fun u ↦ u.unop.hom) (Scheme.Spec.map_injective h1)
  have hφ : φ = genAwayRingHom f hf :=
    IsLocalization.ringHom_ext (Submonoid.powers f) (hcomp.trans (genAwayRingHom_comp f hf).symm)
  rw [← ht, hφ]

private lemma galActFiber_genAwayPt (f : A1Ring) (hf : f ≠ 0) (σ : Gal1) :
    galActFiber σ (genAwayPt f hf) = genAwayPt f hf :=
  genAwayPt_unique f hf _

/-- `ZGal1`-module isomorphism `S_G.obj (sh.obj P) ≅ ModuleCat.of ZGal1 (galRepPre P).asModule`. -/
def isoSGSheafify (P : A1Scheme.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}) :
    S_G.obj ((presheafToSheaf J1 AddCommGrpCat.{0}).obj P) ≅
      ModuleCat.of ZGal1 (galRepPre P).asModule := by
  let eAb : sfFiber.obj ((presheafToSheaf J1 AddCommGrpCat.{0}).obj P) ≅ pfFiber.obj P :=
    (Φ1.presheafToSheafCompSheafFiberIso AddCommGrpCat.{0}).app P
  have hinv_comm : ∀ σ : Gal1,
      galActPre σ P ≫ eAb.inv = eAb.inv ≫ galActPre σ _ := fun σ ↦
    galActPre_naturality σ (toSheafify J1 P)
  let invLin : (galRepPre P).asModule →ₗ[ZGal1]
      (galRep ((presheafToSheaf J1 AddCommGrpCat.{0}).obj P)).asModule :=
    galLinear_of_comm eAb.inv hinv_comm
  have hbij : Function.Bijective invLin := by
    refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨eAb.hom y, ?_⟩⟩
    · have h1 := congrArg eAb.hom h
      have hx := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) eAb.inv_hom_id) x
      have hy := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) eAb.inv_hom_id) y
      exact hx.symm.trans (h1.trans hy)
    · exact congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) eAb.hom_inv_id) y
  exact (LinearEquiv.ofBijective invLin hbij).toModuleIso.symm

/-- Auxiliary fiber-augmentation family for `isoSGFreeAway`. -/
def awayEpsFam (f : A1Ring) (Z : A1Scheme.Etale) (_ : Φ1.fiber.obj Z) :
    (yoneda.obj (awayEtale f) ⋙ AddCommGrpCat.free).obj (op Z) ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom (FreeAbelianGroup.lift (fun _ ↦ (1 : ℤ)))

private lemma awayEpsFam_comm (f : A1Ring) ⦃Z₁ Z₂ : A1Scheme.Etale⦄ (k : Z₁ ⟶ Z₂)
    (t : Φ1.fiber.obj Z₁) :
    (yoneda.obj (awayEtale f) ⋙ AddCommGrpCat.free).map k.op ≫ awayEpsFam f Z₁ t =
      awayEpsFam f Z₂ (Φ1.fiber.map k t) := by
  apply AddCommGrpCat.hom_ext; apply FreeAbelianGroup.lift_ext; intro h
  change FreeAbelianGroup.lift (fun _ ↦ (1 : ℤ))
    (FreeAbelianGroup.map (fun h' ↦ k ≫ h') (FreeAbelianGroup.of h)) =
    FreeAbelianGroup.lift (fun _ ↦ (1 : ℤ)) (FreeAbelianGroup.of h)
  rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of,
    FreeAbelianGroup.lift_apply_of]

/-- Presheaf-level isomorphism `ModuleCat.of ZGal1 (galRepPre P).asModule ≅ trivialGMod ℤ`. -/
def isoSGFreeAwayPre (f : A1Ring) (hf : f ≠ 0) :
    ModuleCat.of ZGal1 (galRepPre (yoneda.obj (awayEtale f) ⋙ AddCommGrpCat.free)).asModule ≅
      trivialGMod ℤ := by
  let P := yoneda.obj (awayEtale f) ⋙ AddCommGrpCat.free
  let εAb : pfFiber.obj P ⟶ AddCommGrpCat.of ℤ :=
    Φ1.presheafFiberDesc (awayEpsFam f) (awayEpsFam_comm f)
  have hε_gal : ∀ σ : Gal1, galActPre σ P ≫ εAb = εAb := fun σ ↦ by
    apply colimit.hom_ext; rintro ⟨⟨Z, t⟩⟩
    change toPf Z t P ≫ (galActPre σ P ≫ εAb) = toPf Z t P ≫ εAb
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ εAb) (toPresheafFiber_galActPre σ P Z t)).trans <|
        (Φ1.toPresheafFiber_presheafFiberDesc (awayEpsFam f) (awayEpsFam_comm f) Z
          (galActFiber σ t)).trans
          (Φ1.toPresheafFiber_presheafFiberDesc (awayEpsFam f) (awayEpsFam_comm f) Z t).symm
  let εLin : (galRepPre P).asModule →ₗ[ZGal1] (Representation.trivial ℤ Gal1 ℤ).asModule :=
    { toFun := fun x ↦ (Representation.trivial ℤ Gal1 ℤ).asModuleEquiv.symm
        (εAb ((galRepPre P).asModuleEquiv x))
      map_add' := fun x y ↦ map_add εAb.hom
        ((galRepPre P).asModuleEquiv x) ((galRepPre P).asModuleEquiv y)
      map_smul' := fun r x ↦ by
        let x' : pfFiber.obj P := (galRepPre P).asModuleEquiv x
        apply (Representation.trivial ℤ Gal1 ℤ).asModuleEquiv.injective
        change εAb ((MonoidAlgebra.lift ℤ _ Gal1 (galRepPre P) r) x') =
          (Representation.trivial ℤ Gal1 ℤ).asModuleEquiv
            (r • (Representation.trivial ℤ Gal1 ℤ).asModuleEquiv.symm (εAb x'))
        rw [trivialGMod_smul, MonoidAlgebra.lift_apply, Finsupp.sum, Finsupp.sum,
          LinearMap.sum_apply, map_sum]
        change ∑ σ ∈ r.coeff.support, εAb (r.coeff σ • galActPre σ P x') =
          (∑ σ ∈ r.coeff.support, r.coeff σ) • εAb x'
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [map_zsmul]
        congr 1
        exact congrFun (congrArg (fun ψ : _ ⟶ _ ↦ (ψ : _ → _)) (hε_gal σ)) x' }
  let of1 : P.obj (op (awayEtale f)) := FreeAbelianGroup.of (𝟙 (awayEtale f))
  let eW : pfFiber.obj P := toPf (awayEtale f) (genAwayPt f hf) P of1
  have hgen : ∀ x : pfFiber.obj P, x = (εAb x) • eW := by
    intro x
    obtain ⟨Z, t, a, rfl⟩ := Φ1.toPresheafFiber_jointly_surjective (A := AddCommGrpCat.{0}) x
    let a' : FreeAbelianGroup (Z ⟶ awayEtale f) := a
    let tHom : FreeAbelianGroup (Z ⟶ awayEtale f) →+ pfFiber.obj P := (toPf Z t P).hom
    change tHom a' = (εAb (tHom a')) • eW
    refine FreeAbelianGroup.induction_on a'
      (by rw [map_zero, map_zero, zero_smul])
      (fun h ↦ by
        have hε1 : εAb (tHom (FreeAbelianGroup.of h)) = 1 :=
          (toPf_desc_apply (awayEpsFam f) (awayEpsFam_comm f) Z t (FreeAbelianGroup.of h)).trans
            (FreeAbelianGroup.lift_apply_of _ h)
        rw [hε1, one_zsmul]
        have hmap : P.map h.op of1 = (FreeAbelianGroup.of h : P.obj (op Z)) := by
          change FreeAbelianGroup.map (fun g ↦ h ≫ g) (FreeAbelianGroup.of (𝟙 (awayEtale f))) = _
          rw [FreeAbelianGroup.map_of_apply, Category.comp_id]
        have hw : toPf Z t P (P.map h.op of1) =
            toPf (awayEtale f) (Φ1.fiber.map h t) P of1 :=
          Φ1.toPresheafFiber_w_apply h t P of1
        exact (congrArg (toPf Z t P) hmap.symm).trans <|
          hw.trans (congrArg (fun u ↦ toPf (awayEtale f) u P of1)
            (genAwayPt_unique f hf (Φ1.fiber.map h t))))
      (fun h ih ↦ by
        rw [map_neg, map_neg, neg_smul, ← ih])
      (fun a₁ a₂ ih₁ ih₂ ↦ by
        rw [map_add, map_add, add_smul, ← ih₁, ← ih₂])
  have hbij : Function.Bijective εLin := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      let x' : pfFiber.obj P := (galRepPre P).asModuleEquiv x
      have hx' : εAb x' = 0 :=
        congrArg (Representation.trivial ℤ Gal1 ℤ).asModuleEquiv hx
      have := hgen x'
      rw [hx', zero_smul] at this
      exact (galRepPre P).asModuleEquiv.injective this
    · intro n
      let n' : ℤ := (Representation.trivial ℤ Gal1 ℤ).asModuleEquiv n
      refine ⟨(galRepPre P).asModuleEquiv.symm (n' • eW), ?_⟩
      apply (Representation.trivial ℤ Gal1 ℤ).asModuleEquiv.injective
      change εAb (n' • eW) = n'
      rw [map_zsmul]
      have h1 : εAb eW = 1 :=
        (toPf_desc_apply (awayEpsFam f) (awayEpsFam_comm f) (awayEtale f) (genAwayPt f hf)
          of1).trans (FreeAbelianGroup.lift_apply_of _ (𝟙 (awayEtale f)))
      rw [h1, zsmul_eq_mul, mul_one, Int.cast_id]
  exact (LinearEquiv.ofBijective εLin hbij).toModuleIso

/-- Canonical isomorphism `S_G(ℤ[h_W]) ≅ trivialGMod ℤ` for `W = awayEtale f` (`f ≠ 0`). -/
def isoSGFreeAway (f : A1Ring) (hf : f ≠ 0) :
    S_G.obj ((presheafToSheaf J1 AddCommGrpCat.{0}).obj
      (yoneda.obj (awayEtale f) ⋙ AddCommGrpCat.free)) ≅ trivialGMod ℤ :=
  isoSGSheafify (yoneda.obj (awayEtale f) ⋙ AddCommGrpCat.free) ≪≫ isoSGFreeAwayPre f hf

private lemma isoSGFreeAway_inv_one (f : A1Ring) (hf : f ≠ 0) :
    (galRep _).asModuleEquiv ((isoSGFreeAway f hf).inv trivOne) =
      toPf (awayEtale f) (genAwayPt f hf)
        ((presheafToSheaf J1 AddCommGrpCat.{0}).obj
          (yoneda.obj (awayEtale f) ⋙ AddCommGrpCat.free)).obj
        ((toSheafify J1 (yoneda.obj (awayEtale f) ⋙ AddCommGrpCat.free)).app
          (op (awayEtale f)) (FreeAbelianGroup.of (𝟙 (awayEtale f)))) := by
  let P := yoneda.obj (awayEtale f) ⋙ AddCommGrpCat.free
  let shP := (presheafToSheaf J1 AddCommGrpCat.{0}).obj P
  let of1 : P.obj (op (awayEtale f)) := FreeAbelianGroup.of (𝟙 (awayEtale f))
  let rhs : S_G.obj shP := (galRep shP).asModuleEquiv.symm
    (toPf (awayEtale f) (genAwayPt f hf) shP.obj ((toSheafify J1 P).app (op (awayEtale f)) of1))
  have hhom : (isoSGFreeAway f hf).hom rhs = trivOne := by
    have hnat : pfFiber.map (toSheafify J1 P) (toPf (awayEtale f) (genAwayPt f hf) P of1) =
        toPf (awayEtale f) (genAwayPt f hf) shP.obj
          ((toSheafify J1 P).app (op (awayEtale f)) of1) :=
      Φ1.toPresheafFiber_naturality_apply (A := AddCommGrpCat.{0}) (toSheafify J1 P)
        (awayEtale f) (genAwayPt f hf) of1
    have hsh : (isoSGSheafify P).hom rhs =
        (galRepPre P).asModuleEquiv.symm (toPf (awayEtale f) (genAwayPt f hf) P of1) := by
      have hback : (isoSGSheafify P).inv
          ((galRepPre P).asModuleEquiv.symm (toPf (awayEtale f) (genAwayPt f hf) P of1)) = rhs :=
        congrArg (galRep shP).asModuleEquiv.symm hnat
      rw [← hback]
      exact congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) (isoSGSheafify P).inv_hom_id) _
    have hstep : (isoSGFreeAway f hf).hom rhs =
        (isoSGFreeAwayPre f hf).hom ((isoSGSheafify P).hom rhs) := rfl
    rw [hstep, hsh]
    apply (trivEquiv ℤ).injective
    exact (toPf_desc_apply (awayEpsFam f) (awayEpsFam_comm f)
      (awayEtale f) (genAwayPt f hf) of1).trans (FreeAbelianGroup.lift_apply_of _ (𝟙 (awayEtale f)))
  have heq : (isoSGFreeAway f hf).inv trivOne = rhs := by
    rw [← hhom]
    exact congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) (isoSGFreeAway f hf).hom_inv_id) rhs
  exact congrArg (galRep shP).asModuleEquiv heq

private lemma isoSGFreeAway_natural {f₁ f₂ : A1Ring} (hd : f₁ ∣ f₂)
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    (isoSGFreeAway f₂ hf₂).inv ≫
      S_G.map ((presheafToSheaf J1 AddCommGrpCat.{0}).map
        (Functor.whiskerRight (yoneda.map (awayIncl hd)) AddCommGrpCat.free)) =
      (isoSGFreeAway f₁ hf₁).inv := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext; intro n
  let n' : ℤ := (Representation.trivial ℤ Gal1 ℤ).asModuleEquiv n
  have hn : n = n' • trivOne := by
    apply (Representation.trivial ℤ Gal1 ℤ).asModuleEquiv.injective
    change n' = n' • (1 : ℤ); rw [zsmul_eq_mul, mul_one, Int.cast_id]
  rw [hn, map_zsmul, map_zsmul]
  congr 1
  let P₁ := yoneda.obj (awayEtale f₁) ⋙ AddCommGrpCat.free
  let P₂ := yoneda.obj (awayEtale f₂) ⋙ AddCommGrpCat.free
  let shP₁ := (presheafToSheaf J1 AddCommGrpCat.{0}).obj P₁
  let shP₂ := (presheafToSheaf J1 AddCommGrpCat.{0}).obj P₂
  let φ : P₂ ⟶ P₁ := Functor.whiskerRight (yoneda.map (awayIncl hd)) AddCommGrpCat.free
  apply (galRep shP₁).asModuleEquiv.injective
  change pfFiber.map (((presheafToSheaf J1 AddCommGrpCat.{0}).map φ).hom)
    ((galRep shP₂).asModuleEquiv ((isoSGFreeAway f₂ hf₂).inv trivOne)) =
    (galRep shP₁).asModuleEquiv ((isoSGFreeAway f₁ hf₁).inv trivOne)
  rw [isoSGFreeAway_inv_one f₂ hf₂, isoSGFreeAway_inv_one f₁ hf₁]
  let of1₂ : P₂.obj (op (awayEtale f₂)) := FreeAbelianGroup.of (𝟙 (awayEtale f₂))
  let of1₁ : P₁.obj (op (awayEtale f₁)) := FreeAbelianGroup.of (𝟙 (awayEtale f₁))
  let ofIncl : P₁.obj (op (awayEtale f₂)) := FreeAbelianGroup.of (awayIncl hd)
  have hstep0 : pfFiber.map (((presheafToSheaf J1 AddCommGrpCat.{0}).map φ).hom)
      (toPf (awayEtale f₂) (genAwayPt f₂ hf₂) shP₂.obj
        ((toSheafify J1 P₂).app (op (awayEtale f₂)) of1₂)) =
      toPf (awayEtale f₂) (genAwayPt f₂ hf₂) shP₁.obj
        ((((presheafToSheaf J1 AddCommGrpCat.{0}).map φ).hom.app (op (awayEtale f₂)))
          ((toSheafify J1 P₂).app (op (awayEtale f₂)) of1₂)) :=
    Φ1.toPresheafFiber_naturality_apply (A := AddCommGrpCat.{0})
      ((presheafToSheaf J1 AddCommGrpCat.{0}).map φ).hom (awayEtale f₂) (genAwayPt f₂ hf₂) _
  have h1 : (((presheafToSheaf J1 AddCommGrpCat.{0}).map φ).hom.app (op (awayEtale f₂)))
      ((toSheafify J1 P₂).app (op (awayEtale f₂)) of1₂) =
      (toSheafify J1 P₁).app (op (awayEtale f₂)) ofIncl := by
    have hcomp := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _))
      (congrArg (fun η : P₂ ⟶ _ ↦ η.app (op (awayEtale f₂)))
        ((sheafificationAdjunction J1 AddCommGrpCat.{0}).unit.naturality φ))) of1₂
    have hφ : φ.app (op (awayEtale f₂)) of1₂ = ofIncl := by
      change FreeAbelianGroup.map (fun h ↦ h ≫ awayIncl hd) (FreeAbelianGroup.of (𝟙 _)) = _
      rw [FreeAbelianGroup.map_of_apply, Category.id_comp]
    exact hcomp.symm.trans (congrArg ((toSheafify J1 P₁).app (op (awayEtale f₂))) hφ)
  have hmap : shP₁.obj.map (awayIncl hd).op ((toSheafify J1 P₁).app (op (awayEtale f₁)) of1₁) =
      (toSheafify J1 P₁).app (op (awayEtale f₂)) ofIncl := by
    have hnat2 := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _))
      ((toSheafify J1 P₁).naturality (awayIncl hd).op)) of1₁
    have hp1 : P₁.map (awayIncl hd).op of1₁ = ofIncl := by
      change FreeAbelianGroup.map (fun h ↦ awayIncl hd ≫ h) (FreeAbelianGroup.of (𝟙 _)) = _
      rw [FreeAbelianGroup.map_of_apply, Category.comp_id]
    exact hnat2.symm.trans (congrArg ((toSheafify J1 P₁).app (op (awayEtale f₂))) hp1)
  have hw : toPf (awayEtale f₂) (genAwayPt f₂ hf₂) shP₁.obj
      (shP₁.obj.map (awayIncl hd).op ((toSheafify J1 P₁).app (op (awayEtale f₁)) of1₁)) =
      toPf (awayEtale f₁) (Φ1.fiber.map (awayIncl hd) (genAwayPt f₂ hf₂)) shP₁.obj
        ((toSheafify J1 P₁).app (op (awayEtale f₁)) of1₁) :=
    Φ1.toPresheafFiber_w_apply (awayIncl hd) (genAwayPt f₂ hf₂) shP₁.obj _
  exact hstep0.trans <| (congrArg (toPf (awayEtale f₂) (genAwayPt f₂ hf₂) shP₁.obj)
    (h1.trans hmap.symm)).trans <| hw.trans
      (congrArg (fun u ↦ toPf (awayEtale f₁) u shP₁.obj _)
        (genAwayPt_unique f₁ hf₁ (Φ1.fiber.map (awayIncl hd) (genAwayPt f₂ hf₂))))

/-- Natural Galois character map `χ_f : F2.H' 1 (awayEtale f) → GalChar` for `f ≠ 0`. -/
def chiAway (f : A1Ring) (hf : f ≠ 0) (ξ : F2.H' 1 (awayEtale f)) : GalChar :=
  let ξ' : Abelian.Ext ((presheafToSheaf J1 AddCommGrpCat.{0}).obj
    (yoneda.obj (awayEtale f) ⋙ AddCommGrpCat.free)) F2 1 := ξ
  ext1TrivialEquiv
    (((Abelian.Ext.mk₀ (isoSGFreeAway f hf).inv).comp
      (ξ'.mapExactFunctor S_G) (zero_add 1)).comp
      (Abelian.Ext.mk₀ isoSGF2.hom) (add_zero 1))

private lemma chiAway_add (f : A1Ring) (hf : f ≠ 0) (ξ₁ ξ₂ : F2.H' 1 (awayEtale f)) :
    chiAway f hf (ξ₁ + ξ₂) = chiAway f hf ξ₁ + chiAway f hf ξ₂ := by
  let a : Abelian.Ext ((presheafToSheaf J1 AddCommGrpCat.{0}).obj
    (yoneda.obj (awayEtale f) ⋙ AddCommGrpCat.free)) F2 1 := ξ₁
  let b : Abelian.Ext ((presheafToSheaf J1 AddCommGrpCat.{0}).obj
    (yoneda.obj (awayEtale f) ⋙ AddCommGrpCat.free)) F2 1 := ξ₂
  have h1 : (((Abelian.Ext.mk₀ (isoSGFreeAway f hf).inv).comp
      ((a + b).mapExactFunctor S_G) (zero_add 1)).comp
      (Abelian.Ext.mk₀ isoSGF2.hom) (add_zero 1)) =
      (((Abelian.Ext.mk₀ (isoSGFreeAway f hf).inv).comp
        (a.mapExactFunctor S_G) (zero_add 1)).comp
        (Abelian.Ext.mk₀ isoSGF2.hom) (add_zero 1)) +
      (((Abelian.Ext.mk₀ (isoSGFreeAway f hf).inv).comp
        (b.mapExactFunctor S_G) (zero_add 1)).comp
        (Abelian.Ext.mk₀ isoSGF2.hom) (add_zero 1)) := by
    rw [Abelian.Ext.mapExactFunctor_add, Abelian.Ext.comp_add, Abelian.Ext.add_comp]
  exact (congrArg ext1TrivialEquiv h1).trans (map_add ext1TrivialEquiv _ _)

private lemma chiAway_sub (f : A1Ring) (hf : f ≠ 0) (ξ₁ ξ₂ : F2.H' 1 (awayEtale f)) :
    chiAway f hf (ξ₁ - ξ₂) = chiAway f hf ξ₁ - chiAway f hf ξ₂ := by
  have h := chiAway_add f hf (ξ₁ - ξ₂) ξ₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Naturality of `chiAway` under restriction along `awayIncl hd : awayEtale f₂ ⟶ awayEtale f₁`. -/
private lemma chiAway_res {f₁ f₂ : A1Ring} (hd : f₁ ∣ f₂) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (ξ : F2.H' 1 (awayEtale f₁)) :
    chiAway f₂ hf₂ ((F2.cohomologyPresheaf 1).map (awayIncl hd).op ξ) = chiAway f₁ hf₁ ξ := by
  let ξ' : Abelian.Ext ((presheafToSheaf J1 AddCommGrpCat.{0}).obj
    (yoneda.obj (awayEtale f₁) ⋙ AddCommGrpCat.free)) F2 1 := ξ
  change ext1TrivialEquiv (((Abelian.Ext.mk₀ (isoSGFreeAway f₂ hf₂).inv).comp
    (((Abelian.Ext.mk₀ ((presheafToSheaf J1 AddCommGrpCat.{0}).map
      (Functor.whiskerRight (yoneda.map (awayIncl hd)) AddCommGrpCat.free))).comp
      ξ' (zero_add 1)).mapExactFunctor S_G) (zero_add 1)).comp
    (Abelian.Ext.mk₀ isoSGF2.hom) (add_zero 1)) =
    ext1TrivialEquiv (((Abelian.Ext.mk₀ (isoSGFreeAway f₁ hf₁).inv).comp
      (ξ'.mapExactFunctor S_G) (zero_add 1)).comp (Abelian.Ext.mk₀ isoSGF2.hom) (add_zero 1))
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
    Abelian.Ext.mk₀_comp_mk₀, isoSGFreeAway_natural hd hf₁ hf₂]

/-- The quadratic Kummer character `σ ↦ (σ r = r ? 0 : 1)` for any nonzero `u : K1`. -/
private lemma exists_sqrt_omega1 (u : K1) :
    ∃ r : Omega1, r ^ 2 = algebraMap K1 Omega1 u := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C (algebraMap K1 Omega1 u) :
      Polynomial Omega1).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨r, ?_⟩
  have h0 : r ^ 2 - algebraMap K1 Omega1 u = 0 := by simpa [Polynomial.IsRoot] using hr
  exact sub_eq_zero.mp h0

private lemma charZero_K1 : CharZero K1 :=
  IsFractionRing.charZero A1Ring

private lemma charZero_Omega1 : CharZero Omega1 := by
  let _ : CharZero K1 := charZero_K1
  exact charZero_of_injective_algebraMap (algebraMap K1 Omega1).injective

private lemma two_ne_zero_Omega1 : (2 : Omega1) ≠ 0 := by
  let _ : CharZero Omega1 := charZero_Omega1
  norm_num

def kummerCharK (u : K1) (hu : u ≠ 0) : GalChar :=
  let r := (exists_sqrt_omega1 u).choose
  have hr : r ^ 2 = algebraMap K1 Omega1 u := (exists_sqrt_omega1 u).choose_spec
  have hrne : r ≠ 0 := fun h0 ↦ hu <| by
    have : algebraMap K1 Omega1 u = 0 := by rw [← hr, h0, zero_pow (by norm_num)]
    exact (map_eq_zero_iff (algebraMap K1 Omega1) (RingHom.injective _)).mp this
  have hne_neg : -r ≠ r := fun h ↦ by
    have h2r : (2 : Omega1) * r = 0 := by linear_combination -h
    exact mul_ne_zero two_ne_zero_Omega1 hrne h2r
  have hsq : ∀ σ : Gal1, σ r = r ∨ σ r = -r := fun σ ↦ by
    have : (σ r) ^ 2 = r ^ 2 := by rw [← map_pow, hr, σ.commutes]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  { toFun := fun σ ↦ open Classical in if Additive.toMul σ r = r then 0 else 1
    map_zero' := by simp
    map_add' := fun σ τ ↦ by
      classical
      let σ' := Additive.toMul σ
      let τ' := Additive.toMul τ
      change (if σ' (τ' r) = r then (0 : ZMod 2) else 1) =
        (if σ' r = r then (0 : ZMod 2) else 1) + (if τ' r = r then (0 : ZMod 2) else 1)
      rcases hsq σ' with hσ | hσ <;> rcases hsq τ' with hτ | hτ
      · simp [hτ, hσ]
      · simp [hτ, map_neg, hσ, hne_neg]
      · simp [hτ, hσ, hne_neg]
      · simp [hτ, map_neg, hσ, hne_neg]
        decide }

private lemma kummerCharK_eq_of_sq {u : K1} (hu : u ≠ 0) {r : Omega1}
    (hr : r ^ 2 = algebraMap K1 Omega1 u) (σ : Gal1) :
    kummerCharK u hu (Additive.ofMul σ) = open Classical in if σ r = r then 0 else 1 := by
  classical
  let r₀ := (exists_sqrt_omega1 u).choose
  have hr₀ : r₀ ^ 2 = algebraMap K1 Omega1 u := (exists_sqrt_omega1 u).choose_spec
  have hrel : r = r₀ ∨ r = -r₀ := sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans hr₀.symm)
  change (if σ r₀ = r₀ then (0 : ZMod 2) else 1) = if σ r = r then 0 else 1
  rcases hrel with rfl | rfl
  · rfl
  · simp [map_neg]

private lemma kummerCharK_mul {u v : K1} (hu : u ≠ 0) (hv : v ≠ 0) :
    kummerCharK (u * v) (mul_ne_zero hu hv) = kummerCharK u hu + kummerCharK v hv := by
  apply AddMonoidHom.ext; intro σ
  let σ' := Additive.toMul σ
  obtain ⟨r, hr⟩ := exists_sqrt_omega1 u
  obtain ⟨s, hs⟩ := exists_sqrt_omega1 v
  have hrs : (r * s) ^ 2 = algebraMap K1 Omega1 (u * v) := by
    rw [mul_pow, hr, hs, map_mul]
  have hrne : r ≠ 0 := fun h0 ↦ hu <| (map_eq_zero_iff (algebraMap K1 Omega1)
    (RingHom.injective _)).mp (by rw [← hr, h0, zero_pow (by norm_num)])
  have hsne : s ≠ 0 := fun h0 ↦ hv <| (map_eq_zero_iff (algebraMap K1 Omega1)
    (RingHom.injective _)).mp (by rw [← hs, h0, zero_pow (by norm_num)])
  have hnr : -r ≠ r := fun h ↦ mul_ne_zero two_ne_zero_Omega1 hrne (by linear_combination -h)
  have hns : -s ≠ s := fun h ↦ mul_ne_zero two_ne_zero_Omega1 hsne (by linear_combination -h)
  have hnrs : -(r * s) ≠ r * s := fun h ↦
    mul_ne_zero two_ne_zero_Omega1 (mul_ne_zero hrne hsne) (by linear_combination -h)
  have hσr : σ' r = r ∨ σ' r = -r :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hr, σ'.commutes])
  have hσs : σ' s = s ∨ σ' s = -s :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hs, σ'.commutes])
  change kummerCharK (u * v) (mul_ne_zero hu hv) (Additive.ofMul σ') =
    kummerCharK u hu (Additive.ofMul σ') + kummerCharK v hv (Additive.ofMul σ')
  rw [kummerCharK_eq_of_sq _ hrs, kummerCharK_eq_of_sq _ hr, kummerCharK_eq_of_sq _ hs]
  classical
  rcases hσr with h1 | h1 <;> rcases hσs with h2 | h2
  · simp [map_mul, h1, h2]
  · simp [map_mul, h1, h2, hns, hnrs]
  · simp [map_mul, h1, h2, hnr, hnrs]
  · simp [map_mul, h1, h2, hnr, hns]; decide

private lemma kummerCharK_sq {a : K1} (ha : a ≠ 0) :
    kummerCharK (a ^ 2) (pow_ne_zero 2 ha) = 0 := by
  apply AddMonoidHom.ext; intro σ
  let σ' := Additive.toMul σ
  have hr : (algebraMap K1 Omega1 a) ^ 2 = algebraMap K1 Omega1 (a ^ 2) := (map_pow _ a 2).symm
  change kummerCharK (a ^ 2) _ (Additive.ofMul σ') = 0
  rw [kummerCharK_eq_of_sq _ hr, if_pos (σ'.commutes a)]

/-- Evaluation of `chiAway` on `doubleExtClass g u hu`: it is the exact Kummer character of `u`! -/
private lemma chiAway_doubleExtClass (g u : A1Ring) (hu : u ∣ g) (h2g : 2 * g ≠ 0) :
    chiAway (2 * g) h2g (doubleExtClass g u hu) =
      kummerCharK (algebraMap A1Ring K1 u) (by
        intro h0
        have hu0 : u = 0 := (map_eq_zero_iff (algebraMap A1Ring K1)
          (IsFractionRing.injective A1Ring K1)).mp h0
        rw [hu0, zero_dvd_iff] at hu
        exact h2g (by rw [hu, mul_zero])) := by
  have huK : algebraMap A1Ring K1 u ≠ 0 := by
    intro h0
    have hu0 : u = 0 := (map_eq_zero_iff (algebraMap A1Ring K1)
      (IsFractionRing.injective A1Ring K1)).mp h0
    rw [hu0, zero_dvd_iff] at hu
    exact h2g (by rw [hu, mul_zero])
  obtain ⟨r, hr⟩ := exists_sqrt_omega1 (algebraMap A1Ring K1 u)
  have hrne : r ≠ 0 := fun h0 ↦ huK <| (map_eq_zero_iff (algebraMap K1 Omega1)
    (RingHom.injective _)).mp (by rw [← hr, h0, zero_pow (by norm_num)])
  let R := AwayRing (2 * g)
  let _ : Algebra R Omega1 := (genAwayRingHom (2 * g) h2g).toAlgebra
  have hhas : (doublePair g u hu).HasMap r := by
    refine ⟨?_, ?_⟩
    · have hf : (doublePair g u hu).f =
          Polynomial.X ^ 2 - Polynomial.C (algebraMap A1Ring R u) := rfl
      rw [hf, map_sub, map_pow, aeval_X, aeval_C]
      change r ^ 2 - genAwayRingHom (2 * g) h2g (algebraMap A1Ring R u) = 0
      rw [← RingHom.comp_apply, genAwayRingHom_comp]
      dsimp only [genRingHom, RingHom.comp_apply]
      rw [hr, sub_self]
    · have hg : (doublePair g u hu).g = 1 := rfl
      rw [hg, map_one]; exact isUnit_one
  let ψr : DoubleRing g u hu →ₐ[R] Omega1 := (doublePair g u hu).lift r hhas
  have hψr_X : ψr (doublePair g u hu).X = r := (doublePair g u hu).lift_X r hhas
  have hψr_proj : Spec.map (CommRingCat.ofHom ψr.toRingHom) ≫ doubleProj g u hu =
      (genAwayPt (2 * g) h2g).left := by
    dsimp only [doubleProj, genAwayPt]
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext ψr.comp_algebraMap
  let tr : Φ1.fiber.obj (doubleEtale g u hu) :=
    Over.homMk (Spec.map (CommRingCat.ofHom ψr.toRingHom))
      ((Category.assoc _ (doubleProj g u hu) (awayToA1 (2 * g))).symm.trans
        ((congrArg (· ≫ awayToA1 (2 * g)) hψr_proj).trans (Over.w (genAwayPt (2 * g) h2g))))
  let V := doubleEtale g u hu
  let W := awayEtale (2 * g)
  let sh := presheafToSheaf J1 AddCommGrpCat.{0}
  let Epre := doubleExtPre g u hu
  let shE := sh.obj Epre
  let P := yoneda.obj W ⋙ AddCommGrpCat.free
  let shP := sh.obj P
  let mPre : pfFiber.obj Epre :=
    toPf V tr Epre (QuotientAddGroup.mk (FreeAbelianGroup.of (𝟙 V), 0))
  let m : S_G.obj shE :=
    (isoSGSheafify Epre).inv ((galRepPre Epre).asModuleEquiv.symm mPre)
  have hm : ((doubleExtShortComplex g u hu).map S_G).g m =
      (isoSGFreeAway (2 * g) h2g).inv trivOne := by
    apply (galRep shP).asModuleEquiv.injective
    rw [isoSGFreeAway_inv_one (2 * g) h2g]
    have hnat1 := Φ1.toPresheafFiber_naturality_apply (A := AddCommGrpCat.{0})
      (toSheafify J1 Epre) V tr (QuotientAddGroup.mk (FreeAbelianGroup.of (𝟙 V), 0))
    have hm_eq : (galRep shE).asModuleEquiv m =
        toPf V tr shE.obj ((toSheafify J1 Epre).app (op V)
          (QuotientAddGroup.mk (FreeAbelianGroup.of (𝟙 V), 0))) := hnat1
    change pfFiber.map ((sh.map (doubleExtPrePi g u hu)).hom) ((galRep shE).asModuleEquiv m) = _
    rw [hm_eq]
    have hstep0 : pfFiber.map ((sh.map (doubleExtPrePi g u hu)).hom)
        (toPf V tr shE.obj ((toSheafify J1 Epre).app (op V)
          (QuotientAddGroup.mk (FreeAbelianGroup.of (𝟙 V), 0)))) =
        toPf V tr shP.obj (((sh.map (doubleExtPrePi g u hu)).hom.app (op V))
          ((toSheafify J1 Epre).app (op V)
            (QuotientAddGroup.mk (FreeAbelianGroup.of (𝟙 V), 0)))) :=
      Φ1.toPresheafFiber_naturality_apply (A := AddCommGrpCat.{0})
        (sh.map (doubleExtPrePi g u hu)).hom V tr _
    have hcomp := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _))
      (congrArg (fun η : Epre ⟶ _ ↦ η.app (op V))
        ((sheafificationAdjunction J1 AddCommGrpCat.{0}).unit.naturality
          (doubleExtPrePi g u hu))))
      (QuotientAddGroup.mk (FreeAbelianGroup.of (𝟙 V), 0))
    let ofProj : P.obj (op V) := FreeAbelianGroup.of (doubleProjEtale g u hu)
    let of1W : P.obj (op W) := FreeAbelianGroup.of (𝟙 W)
    have hpi : (doubleExtPrePi g u hu).app (op V)
        (QuotientAddGroup.mk (FreeAbelianGroup.of (𝟙 V), 0)) = ofProj := by
      change FreeAbelianGroup.map (fun h ↦ h ≫ doubleProjEtale g u hu)
        (FreeAbelianGroup.of (𝟙 V)) = _
      rw [FreeAbelianGroup.map_of_apply, Category.id_comp]
    have hstep1 : ((sh.map (doubleExtPrePi g u hu)).hom.app (op V))
        ((toSheafify J1 Epre).app (op V)
          (QuotientAddGroup.mk (FreeAbelianGroup.of (𝟙 V), 0))) =
        (toSheafify J1 P).app (op V) ofProj :=
      hcomp.symm.trans (congrArg ((toSheafify J1 P).app (op V)) hpi)
    have hstep2 : shP.obj.map (doubleProjEtale g u hu).op ((toSheafify J1 P).app (op W) of1W) =
        (toSheafify J1 P).app (op V) ofProj := by
      have hnat2 := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _))
        ((toSheafify J1 P).naturality (doubleProjEtale g u hu).op)) of1W
      have hp : P.map (doubleProjEtale g u hu).op of1W = ofProj := by
        change FreeAbelianGroup.map (fun h ↦ doubleProjEtale g u hu ≫ h)
          (FreeAbelianGroup.of (𝟙 W)) = _
        rw [FreeAbelianGroup.map_of_apply, Category.comp_id]
      exact hnat2.symm.trans (congrArg ((toSheafify J1 P).app (op V)) hp)
    have hw : toPf V tr shP.obj (shP.obj.map (doubleProjEtale g u hu).op
        ((toSheafify J1 P).app (op W) of1W)) =
        toPf W (Φ1.fiber.map (doubleProjEtale g u hu) tr) shP.obj
          ((toSheafify J1 P).app (op W) of1W) :=
      Φ1.toPresheafFiber_w_apply (doubleProjEtale g u hu) tr shP.obj _
    exact hstep0.trans <| (congrArg (toPf V tr shP.obj) (hstep1.trans hstep2.symm)).trans <|
      hw.trans (congrArg (fun u ↦ toPf W u shP.obj _)
        (genAwayPt_unique (2 * g) h2g (Φ1.fiber.map (doubleProjEtale g u hu) tr)))
  apply AddMonoidHom.ext; intro σ
  let σ' := Additive.toMul σ
  change chiAway (2 * g) h2g (doubleExtClass g u hu) (Additive.ofMul σ') =
    kummerCharK (algebraMap A1Ring K1 u) huK (Additive.ofMul σ')
  rw [kummerCharK_eq_of_sq huK hr σ']
  have hSE := (doubleExtShortComplex_shortExact g u hu).map_of_exact S_G
  have heval := ext1TrivialEquiv_eval hSE isoSGF2 (isoSGFreeAway (2 * g) h2g).inv m hm σ'
  have hmap_ext : (doubleExtClass g u hu).mapExactFunctor S_G = hSE.extClass :=
    Abelian.Ext.mapExactFunctor_extClass S_G (doubleExtShortComplex_shortExact g u hu)
  have hchi_eq : ((doubleExtShortComplex g u hu).map S_G).f
      (isoSGF2.inv (trivZMod (chiAway (2 * g) h2g (doubleExtClass g u hu) (Additive.ofMul σ')))) =
      (MonoidAlgebra.single σ' (1 : ℤ) : ZGal1) • m - m := by
    change ((doubleExtShortComplex g u hu).map S_G).f
      (isoSGF2.inv (trivZMod (ext1TrivialEquiv
        (((Abelian.Ext.mk₀ (isoSGFreeAway (2 * g) h2g).inv).comp
          ((doubleExtClass g u hu).mapExactFunctor S_G) (zero_add 1)).comp
          (Abelian.Ext.mk₀ isoSGF2.hom) (add_zero 1)) (Additive.ofMul σ')))) = _
    rw [hmap_ext]
    exact heval
  have hfinj : Function.Injective ((doubleExtShortComplex g u hu).map S_G).f :=
    (ModuleCat.mono_iff_injective _).mp hSE.mono_f
  suffices hgoal :
      (MonoidAlgebra.single σ' (1 : ℤ) : ZGal1) • m - m =
        ((doubleExtShortComplex g u hu).map S_G).f
          (isoSGF2.inv (trivZMod (open Classical in if σ' r = r then 0 else 1))) by
    have hinv_eq : isoSGF2.inv (trivZMod
        (chiAway (2 * g) h2g (doubleExtClass g u hu) (Additive.ofMul σ'))) =
        isoSGF2.inv (trivZMod (open Classical in if σ' r = r then 0 else 1)) :=
      hfinj (hchi_eq.trans hgoal)
    have hhom_eq := congrArg isoSGF2.hom hinv_eq
    have hl := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) isoSGF2.inv_hom_id)
      (trivZMod (chiAway (2 * g) h2g (doubleExtClass g u hu) (Additive.ofMul σ')))
    have hr' := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) isoSGF2.inv_hom_id)
      (trivZMod (open Classical in if σ' r = r then 0 else 1))
    exact congrArg (Representation.trivial ℤ Gal1 (ZMod 2)).asModuleEquiv
      (hl.symm.trans (hhom_eq.trans hr'))
  have hsmul : (MonoidAlgebra.single σ' (1 : ℤ) : ZGal1) • m =
      (isoSGSheafify Epre).inv
        ((galRepPre Epre).asModuleEquiv.symm (galActPre σ' Epre mPre)) := by
    have h1 : (MonoidAlgebra.single σ' (1 : ℤ) : ZGal1) • m =
        (isoSGSheafify Epre).inv
          ((MonoidAlgebra.single σ' (1 : ℤ) : ZGal1) •
            (galRepPre Epre).asModuleEquiv.symm mPre) := (map_smul _ _ _).symm
    rw [h1]
    congr 1
    change (MonoidAlgebra.lift ℤ _ Gal1 (galRepPre Epre)
      (MonoidAlgebra.single σ' (1 : ℤ))) mPre = galActPre σ' Epre mPre
    rw [MonoidAlgebra.lift_single, one_smul]; rfl
  have hact : galActPre σ' Epre mPre =
      toPf V (galActFiber σ' tr) Epre (QuotientAddGroup.mk (FreeAbelianGroup.of (𝟙 V), 0)) :=
    congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _))
      (toPresheafFiber_galActPre σ' Epre V tr)) _
  let σAlg : Omega1 →ₐ[R] Omega1 :=
    { toRingHom := σ'.toRingHom
      commutes' := fun a ↦ RingHom.congr_fun
        (IsLocalization.ringHom_ext (M := Submonoid.powers (2 * g))
          (j := σ'.toRingHom.comp (genAwayRingHom (2 * g) h2g))
          (k := genAwayRingHom (2 * g) h2g) (by
            apply RingHom.ext; intro b
            change σ' (genAwayRingHom (2 * g) h2g (algebraMap A1Ring R b)) =
              genAwayRingHom (2 * g) h2g (algebraMap A1Ring R b)
            rw [← RingHom.comp_apply, genAwayRingHom_comp]
            exact σ'.commutes (algebraMap A1Ring K1 b))) a }
  classical
  split_ifs with hfix
  · have htr_fix : galActFiber σ' tr = tr := by
      apply fiberObj_ext
      change Spec.map (CommRingCat.ofHom σ'.toRingHom) ≫
        Spec.map (CommRingCat.ofHom ψr.toRingHom) = Spec.map (CommRingCat.ofHom ψr.toRingHom)
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      have hψeq : σAlg.comp ψr = ψr := (doublePair g u hu).hom_ext (by
        change σ' (ψr (doublePair g u hu).X) = ψr (doublePair g u hu).X
        rw [hψr_X, hfix])
      exact congrArg AlgHom.toRingHom hψeq
    rw [hsmul, hact, htr_fix]
    change (isoSGSheafify Epre).inv ((galRepPre Epre).asModuleEquiv.symm mPre) -
      (isoSGSheafify Epre).inv ((galRepPre Epre).asModuleEquiv.symm mPre) =
      ((doubleExtShortComplex g u hu).map S_G).f (isoSGF2.inv 0)
    rw [sub_self, map_zero]
    exact (map_zero ((doubleExtShortComplex g u hu).map S_G).f.hom).symm
  · have hneg' : σ' r = -r := by
      have hsq : (σ' r) ^ 2 = r ^ 2 := by rw [← map_pow, hr, σ'.commutes]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left hfix
    have htr_inv : galActFiber σ' tr = Φ1.fiber.map (doubleInvEtale g u hu) tr := by
      apply fiberObj_ext
      change Spec.map (CommRingCat.ofHom σ'.toRingHom) ≫
        Spec.map (CommRingCat.ofHom ψr.toRingHom) =
        Spec.map (CommRingCat.ofHom ψr.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (doubleInvRing g u hu).toRingHom)
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      have hψeq : σAlg.comp ψr = ψr.comp (doubleInvRing g u hu) :=
        (doublePair g u hu).hom_ext (by
          change σ' (ψr (doublePair g u hu).X) =
            ψr (doubleInvRing g u hu (doublePair g u hu).X)
          rw [hψr_X, hneg', doubleInvRing_X, map_neg, hψr_X])
      exact congrArg AlgHom.toRingHom hψeq
    have hproj_inv : doubleInvEtale g u hu ≫ doubleProjEtale g u hu =
        𝟙 V ≫ doubleProjEtale g u hu := by
      apply etale_hom_ext
      change Spec.map (CommRingCat.ofHom (doubleInvRing g u hu).toRingHom) ≫
        doubleProj g u hu = 𝟙 _ ≫ doubleProj g u hu
      rw [Category.id_comp, doubleProj, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (doubleInvRing g u hu).comp_algebraMap
    have hact2 : galActPre σ' Epre mPre =
        toPf V tr Epre (QuotientAddGroup.mk (FreeAbelianGroup.of (doubleInvEtale g u hu), 0)) := by
      have hw : toPf V tr Epre (Epre.map (doubleInvEtale g u hu).op
          (QuotientAddGroup.mk (FreeAbelianGroup.of (𝟙 V), 0))) =
          toPf V (Φ1.fiber.map (doubleInvEtale g u hu) tr) Epre
            (QuotientAddGroup.mk (FreeAbelianGroup.of (𝟙 V), 0)) :=
        Φ1.toPresheafFiber_w_apply (doubleInvEtale g u hu) tr Epre _
      have hmap : Epre.map (doubleInvEtale g u hu).op
          (QuotientAddGroup.mk (FreeAbelianGroup.of (𝟙 V), 0)) =
          QuotientAddGroup.mk (FreeAbelianGroup.of (doubleInvEtale g u hu), 0) := by
        change QuotientAddGroup.mk (FreeAbelianGroup.map (fun h ↦ doubleInvEtale g u hu ≫ h)
          (FreeAbelianGroup.of (𝟙 V)), _) = _
        rw [FreeAbelianGroup.map_of_apply, Category.comp_id]
        rfl
      exact hact.trans <| (congrArg (fun u ↦ toPf V u Epre _) htr_inv).trans <|
        hw.symm.trans (congrArg (toPf V tr Epre) hmap)
    have hdiff_pre : galActPre σ' Epre mPre - mPre =
        pfFiber.map (doubleExtPreIota g u hu)
          (toPf V tr C2Presheaf (sheetDiff (doubleInvEtale g u hu) (𝟙 V) hproj_inv)) := by
      have hnat_i : pfFiber.map (doubleExtPreIota g u hu)
          (toPf V tr C2Presheaf (sheetDiff (doubleInvEtale g u hu) (𝟙 V) hproj_inv)) =
          toPf V tr Epre ((doubleExtPreIota g u hu).app (op V)
            (sheetDiff (doubleInvEtale g u hu) (𝟙 V) hproj_inv)) :=
        Φ1.toPresheafFiber_naturality_apply (A := AddCommGrpCat.{0})
          (doubleExtPreIota g u hu) V tr _
      have hq :
          (QuotientAddGroup.mk (FreeAbelianGroup.of (doubleInvEtale g u hu), 0) :
            Epre.obj (op V)) -
          QuotientAddGroup.mk (FreeAbelianGroup.of (𝟙 V), 0) =
          (doubleExtPreIota g u hu).app (op V)
            (sheetDiff (doubleInvEtale g u hu) (𝟙 V) hproj_inv) := by
        change (QuotientAddGroup.mk (FreeAbelianGroup.of (doubleInvEtale g u hu),
            (0 : C(V.left, ZMod 2))) :
            (FreeAbelianGroup (V ⟶ V) × C(V.left, ZMod 2)) ⧸ doubleExtRel g u hu V) -
          QuotientAddGroup.mk (FreeAbelianGroup.of (𝟙 V), (0 : C(V.left, ZMod 2))) =
          QuotientAddGroup.mk (0, sheetDiff (doubleInvEtale g u hu) (𝟙 V) hproj_inv)
        rw [← QuotientAddGroup.mk_sub]
        have hsub : (FreeAbelianGroup.of (doubleInvEtale g u hu), (0 : C(V.left, ZMod 2))) -
            (FreeAbelianGroup.of (𝟙 V), (0 : C(V.left, ZMod 2))) =
            (FreeAbelianGroup.of (doubleInvEtale g u hu) - FreeAbelianGroup.of (𝟙 V),
              (0 : C(V.left, ZMod 2))) := by
          apply Prod.ext
          · rfl
          · exact sub_self (0 : C(V.left, ZMod 2))
        rw [hsub, QuotientAddGroup.eq]
        have hrel : (FreeAbelianGroup.of (doubleInvEtale g u hu) - FreeAbelianGroup.of (𝟙 V),
            -sheetDiff (doubleInvEtale g u hu) (𝟙 V) hproj_inv) ∈ doubleExtRel g u hu V :=
          AddSubgroup.subset_closure ⟨doubleInvEtale g u hu, 𝟙 V, hproj_inv, rfl⟩
        have hneg := AddSubgroup.neg_mem (doubleExtRel g u hu V) hrel
        have hpair : -(FreeAbelianGroup.of (doubleInvEtale g u hu) - FreeAbelianGroup.of (𝟙 V),
            -sheetDiff (doubleInvEtale g u hu) (𝟙 V) hproj_inv) =
            -(FreeAbelianGroup.of (doubleInvEtale g u hu) - FreeAbelianGroup.of (𝟙 V), 0) +
            (0, sheetDiff (doubleInvEtale g u hu) (𝟙 V) hproj_inv) := by
          apply Prod.ext
          · change -(FreeAbelianGroup.of _ - FreeAbelianGroup.of _) =
              -(FreeAbelianGroup.of _ - FreeAbelianGroup.of _) + 0
            exact (add_zero _).symm
          · change -(-sheetDiff (doubleInvEtale g u hu) (𝟙 V) hproj_inv) =
              -0 + sheetDiff (doubleInvEtale g u hu) (𝟙 V) hproj_inv
            rw [neg_neg, neg_zero, zero_add]
        exact hpair ▸ hneg
      exact (congrArg (· - mPre) hact2).trans <|
        (map_sub (toPf V tr Epre).hom _ _).symm.trans <|
          (congrArg (toPf V tr Epre) hq).trans hnat_i.symm
    let pt0 : Spec (.of Omega1) := default
    have hsd1 : (sheetDiff (doubleInvEtale g u hu) (𝟙 V) hproj_inv) (tr.left pt0) = 1 := by
      have h01 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
      refine (h01 _).resolve_left ?_
      rw [sheetDiff_eq_zero_iff_eval_eq hproj_inv (tr.left pt0)]
      intro heq_eval
      let z : V.left := tr.left pt0
      have hpb1 : pullbackT (𝟙 V) = (Scheme.ΓSpecIso (.of (DoubleRing g u hu))).inv
          (doublePair g u hu).X := by
        change (𝟙 V.left : V.left ⟶ V.left).appTop _ = _
        rw [Scheme.Hom.id_appTop]; rfl
      have hpb2 : pullbackT (doubleInvEtale g u hu) = -pullbackT (𝟙 V) := by
        rw [hpb1]
        change (Spec.map (CommRingCat.ofHom (doubleInvRing g u hu).toRingHom)).appTop
          ((Scheme.ΓSpecIso (.of (DoubleRing g u hu))).inv (doublePair g u hu).X) = _
        have hnat := Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (doubleInvRing g u hu).toRingHom)
        have h3 := congrArg (fun φ ↦ φ (doublePair g u hu).X) hnat
        change (Scheme.ΓSpecIso (.of (DoubleRing g u hu))).inv
          (doubleInvRing g u hu (doublePair g u hu).X) = _ at h3
        exact h3.symm.trans <|
          (congrArg (Scheme.ΓSpecIso (.of (DoubleRing g u hu))).inv (doubleInvRing_X g u hu)).trans
            (map_neg _ _)
      rw [hpb2, map_neg] at heq_eval
      have h2z : (2 : V.left.residueField z) ≠ 0 := by
        have := (isUnit_two_gamma (doubleProjEtale g u hu)).map
          (V.left.evaluation ⊤ z trivial).hom
        rw [map_ofNat] at this
        exact this.ne_zero
      have htz : V.left.evaluation ⊤ z trivial (pullbackT (𝟙 V)) ≠ 0 :=
        ((isUnit_pullbackT (𝟙 V)).map (V.left.evaluation ⊤ z trivial).hom).ne_zero
      exact mul_ne_zero h2z htz (by linear_combination -heq_eval)
    have hc2_eq : toPf V tr C2Presheaf (sheetDiff (doubleInvEtale g u hu) (𝟙 V) hproj_inv) =
        (galRep C2Sheaf).asModuleEquiv (isoSGC2.inv (trivZMod 1)) := by
      let sd : C2Presheaf.obj (op V) := sheetDiff (doubleInvEtale g u hu) (𝟙 V) hproj_inv
      let lhsMod : S_G.obj C2Sheaf := (galRep C2Sheaf).asModuleEquiv.symm (toPf V tr C2Presheaf sd)
      have hhom : isoSGC2.hom lhsMod = trivZMod 1 := by
        apply (Representation.trivial ℤ Gal1 (ZMod 2)).asModuleEquiv.injective
        exact (toPf_desc_apply (P := C2Presheaf) (T := AddCommGrpCat.of (ZMod 2))
          (fun _ t ↦ AddCommGrpCat.ofHom
            { toFun := fun (c : C(_, ZMod 2)) ↦ c (t.left pt0)
              map_zero' := rfl, map_add' := fun _ _ ↦ rfl }) _ V tr sd).trans hsd1
      have heq : lhsMod = isoSGC2.inv (trivZMod 1) := by
        rw [← hhom]
        exact (congrFun (congrArg (fun ψ : _ ⟶ _ ↦ (ψ : _ → _)) isoSGC2.hom_inv_id) lhsMod).symm
      exact congrArg (galRep C2Sheaf).asModuleEquiv heq
    rw [hsmul, ← map_sub]
    change (isoSGSheafify Epre).inv
        ((galRepPre Epre).asModuleEquiv.symm (galActPre σ' Epre mPre - mPre)) = _
    rw [hdiff_pre, hc2_eq]
    have hcomp_f : ((doubleExtShortComplex g u hu).map S_G).f (isoSGF2.inv (trivZMod 1)) =
        (isoSGSheafify Epre).inv ((galRepPre Epre).asModuleEquiv.symm
          (pfFiber.map (doubleExtPreIota g u hu)
            ((galRep C2Sheaf).asModuleEquiv (isoSGC2.inv (trivZMod 1))))) := by
      let cou : sh.obj C2Presheaf ⟶ C2Sheaf :=
        (sheafificationAdjunction J1 AddCommGrpCat.{0}).counit.app C2Sheaf
      have _ : IsIso cou :=
        inferInstanceAs (IsIso ((sheafificationAdjunction J1 AddCommGrpCat.{0}).counit.app C2Sheaf))
      let cIso : F2 ≅ sh.obj C2Presheaf := isoF2C2 ≪≫ (asIso cou).symm
      change S_G.map (cIso.hom ≫ sh.map (doubleExtPreIota g u hu))
        ((S_G.mapIso isoF2C2).inv (isoSGC2.inv (trivZMod 1))) = _
      rw [S_G.map_comp]
      change S_G.map (sh.map (doubleExtPreIota g u hu))
        (S_G.map cIso.hom (S_G.map isoF2C2.inv (isoSGC2.inv (trivZMod 1)))) = _
      have hc1 : S_G.map cIso.hom (S_G.map isoF2C2.inv (isoSGC2.inv (trivZMod 1))) =
          (isoSGSheafify C2Presheaf).inv ((galRepPre C2Presheaf).asModuleEquiv.symm
            ((galRep C2Sheaf).asModuleEquiv (isoSGC2.inv (trivZMod 1)))) := by
        have hcomp_c : isoF2C2.inv ≫ cIso.hom = (asIso cou).inv := by
          dsimp only [cIso]
          exact (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ (asIso cou).inv) isoF2C2.inv_hom_id).trans (Category.id_comp _)
        have h1 : S_G.map cIso.hom (S_G.map isoF2C2.inv (isoSGC2.inv (trivZMod 1))) =
            S_G.map (isoF2C2.inv ≫ cIso.hom) (isoSGC2.inv (trivZMod 1)) := by
          rw [S_G.map_comp]; rfl
        rw [h1, hcomp_c]
        have htri : toSheafify J1 C2Presheaf ≫ cou.hom = 𝟙 C2Presheaf :=
          (sheafificationAdjunction J1 AddCommGrpCat.{0}).right_triangle_components C2Sheaf
        have hcou : (asIso cou).inv.hom ≫ cou.hom = 𝟙 C2Presheaf :=
          congrArg (fun g : C2Sheaf ⟶ C2Sheaf ↦ g.hom) (asIso cou).inv_hom_id
        have h4 : pfFiber.map (asIso cou).inv.hom ≫ pfFiber.map cou.hom =
            𝟙 (pfFiber.obj C2Presheaf) :=
          (pfFiber.map_comp _ _).symm.trans <|
            (congrArg pfFiber.map hcou).trans (pfFiber.map_id C2Presheaf)
        have h5 : pfFiber.map (toSheafify J1 C2Presheaf) ≫ pfFiber.map cou.hom =
            𝟙 (pfFiber.obj C2Presheaf) :=
          (pfFiber.map_comp _ _).symm.trans <|
            (congrArg pfFiber.map htri).trans (pfFiber.map_id C2Presheaf)
        have _ : IsIso (pfFiber.map cou.hom) :=
          Functor.map_isIso pfFiber (asIso cou).hom.hom
        have h3 : pfFiber.map (asIso cou).inv.hom = pfFiber.map (toSheafify J1 C2Presheaf) :=
          (cancel_mono (pfFiber.map cou.hom)).mp (h4.trans h5.symm)
        exact congrArg (galRep (sh.obj C2Presheaf)).asModuleEquiv.symm
          (congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) h3) _)
      rw [hc1]
      apply (galRep shE).asModuleEquiv.injective
      change pfFiber.map ((sh.map (doubleExtPreIota g u hu)).hom)
        (pfFiber.map (toSheafify J1 C2Presheaf)
          ((galRep C2Sheaf).asModuleEquiv (isoSGC2.inv (trivZMod 1)))) =
        pfFiber.map (toSheafify J1 Epre)
          (pfFiber.map (doubleExtPreIota g u hu)
            ((galRep C2Sheaf).asModuleEquiv (isoSGC2.inv (trivZMod 1))))
      have hnat := (sheafificationAdjunction J1 AddCommGrpCat.{0}).unit.naturality
        (doubleExtPreIota g u hu)
      have hmap := congrArg (fun η ↦ pfFiber.map η) hnat
      rw [Functor.map_comp, Functor.map_comp] at hmap
      exact congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) hmap.symm) _
    exact hcomp_f.symm

/-- Unramifiedness: for any `ξ ∈ F2.H' 1 (awayEtale f)` and any point `x ∈ Spec (AwayRing f)`,
there is an affine etale `Spec B ⟶ Spec (AwayRing f)` covering `x` such that `chiAway f hf ξ`
vanishes on every `σ : Gal1` fixing any geometric generic lift `j : B →+* Omega1`. -/
private lemma chiAway_unramified (f : A1Ring) (hf : f ≠ 0)
    (ξ : F2.H' 1 (awayEtale f)) (x : Spec (.of (AwayRing f))) :
    ∃ (B : CommRingCat.{0}) (u : Spec B ⟶ Spec (.of (AwayRing f))) (_ : Etale u) (y : Spec B),
      u y = x ∧
      ∀ (j : B →+* Omega1),
        Spec.map (CommRingCat.ofHom j) ≫ u = (genAwayPt f hf).left →
        ∀ σ : Gal1, (∀ b : B, σ (j b) = j b) →
          chiAway f hf ξ (Additive.ofMul σ) = 0 := by
  let I : Sheaf J1 AddCommGrpCat.{0} := Injective.under F2
  let ι : F2 ⟶ I := Injective.ι F2
  let Q : Sheaf J1 AddCommGrpCat.{0} := cokernel ι
  let π : I ⟶ Q := cokernel.π ι
  let SI : ShortComplex (Sheaf J1 AddCommGrpCat.{0}) :=
    ShortComplex.mk ι π (cokernel.condition ι)
  have hSI : SI.ShortExact := ⟨ShortComplex.exact_cokernel ι⟩
  let W := awayEtale f
  let P := yoneda.obj W ⋙ AddCommGrpCat.free
  let shP := (presheafToSheaf J1 AddCommGrpCat.{0}).obj P
  let ξ' : Abelian.Ext shP F2 1 := ξ
  have hExtI : ξ'.comp (Abelian.Ext.mk₀ ι) (add_zero 1) = 0 :=
    Abelian.Ext.eq_zero_of_injective _
  obtain ⟨x3, hx3⟩ := Abelian.Ext.covariant_sequence_exact₁ shP hSI ξ' hExtI (zero_add 1)
  obtain ⟨fmap, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x3
  let _ : Sheaf.IsLocallySurjective π :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{0} π).mpr (inferInstance : Epi π)
  let s0 : Q.obj.obj (op W) :=
    fmap.hom.app (op W) ((toSheafify J1 P).app (op W) (FreeAbelianGroup.of (𝟙 W)))
  have hmem : Presheaf.imageSieve π.hom s0 ∈ J1 W :=
    Presheaf.imageSieve_mem J1 π.hom s0
  let _ : (Scheme.Etale.forget A1Scheme).LocallyCoverDense
      (Scheme.etaleTopology.over A1Scheme) :=
    inferInstanceAs <|
      (MorphismProperty.Over.forget EtaleProp ⊤ A1Scheme).LocallyCoverDense
        (A1Scheme.overGrothendieckTopology EtaleProp)
  have hmemOver : (Presheaf.imageSieve π.hom s0).functorPushforward
      (Scheme.Etale.forget A1Scheme) ∈ (Scheme.etaleTopology.over A1Scheme)
        ((Scheme.Etale.forget A1Scheme).obj W) :=
    Functor.mem_restrictedTopology_iff.mp hmem
  obtain ⟨𝒰, h𝒰, hle⟩ :=
    (Scheme.mem_overGrothendieckTopology EtaleProp
      ((Scheme.Etale.forget A1Scheme).obj W) _).mp hmemOver
  obtain ⟨i, zi, hzi⟩ := 𝒰.exists_eq x
  have hpush : (Presheaf.imageSieve π.hom s0).functorPushforward
      (Scheme.Etale.forget A1Scheme) ((𝒰.f i).asOver A1Scheme) := hle _ _ ⟨i⟩
  rcases hpush with ⟨Z, gZ, k, hZmem, hk⟩
  obtain ⟨sZ, hsZ⟩ := hZmem
  have hk_left : k.left ≫ gZ.left = 𝒰.f i := (congrArg CommaMorphism.left hk).symm
  have hz : gZ.left (k.left zi) = x :=
    (congrFun (congrArg (fun m : 𝒰.X i ⟶ W.left ↦ (m : 𝒰.X i → W.left)) hk_left) zi).trans hzi
  obtain ⟨B, v, hv, y, hy⟩ := Scheme.exists_Spec_apply_eq (k.left zi)
  have hEtV : Etale v := inferInstance
  have hEtgZ : Etale gZ.left := by
    have hEtZ : Etale Z.hom := Z.prop
    have hEtW : Etale W.hom := W.prop
    exact MorphismProperty.of_postcomp EtaleProp gZ.left W.hom hEtW
      ((etale_hom_w gZ).symm ▸ hEtZ)
  have hEtU : Etale (v ≫ gZ.left) := MorphismProperty.comp_mem EtaleProp v gZ.left hEtV hEtgZ
  let u : Spec B ⟶ Spec (.of (AwayRing f)) := v ≫ gZ.left
  have huy : u y = x := by
    change gZ.left (v y) = x
    rw [hy, hz]
  refine ⟨B, u, hEtU, y, huy, fun j hj σ hσ ↦ ?_⟩
  have hEtB : Etale (u ≫ W.hom) := MorphismProperty.comp_mem EtaleProp u W.hom hEtU W.prop
  let BEt : A1Scheme.Etale := MorphismProperty.Over.mk ⊤ (u ≫ W.hom) hEtB
  let vEt : BEt ⟶ Z := MorphismProperty.Over.homMk v
    ((congrArg (v ≫ ·) (etale_hom_w gZ).symm).trans (Category.assoc v gZ.left W.hom).symm)
  let uEt : BEt ⟶ W := MorphismProperty.Over.homMk u rfl
  have huv : vEt ≫ gZ = uEt := by apply etale_hom_ext; rfl
  let tj : Φ1.fiber.obj BEt := Over.homMk (Spec.map (CommRingCat.ofHom j))
    ((Category.assoc _ u W.hom).symm.trans
      ((congrArg (· ≫ W.hom) hj).trans (Over.w (genAwayPt f hf))))
  let sB : I.obj.obj (op BEt) := I.obj.map vEt.op sZ
  let m : S_G.obj I := (galRep I).asModuleEquiv.symm (toPf BEt tj I.obj sB)
  have hm : (SI.map S_G).g m = ((isoSGFreeAway f hf).inv ≫ S_G.map fmap) trivOne := by
    apply (galRep Q).asModuleEquiv.injective
    change pfFiber.map π.hom (toPf BEt tj I.obj sB) =
      pfFiber.map fmap.hom ((galRep shP).asModuleEquiv ((isoSGFreeAway f hf).inv trivOne))
    rw [isoSGFreeAway_inv_one f hf]
    have hL : pfFiber.map π.hom (toPf BEt tj I.obj sB) =
        toPf BEt tj Q.obj (π.hom.app (op BEt) sB) :=
      Φ1.toPresheafFiber_naturality_apply (A := AddCommGrpCat.{0}) π.hom BEt tj sB
    have hR : pfFiber.map fmap.hom (toPf W (genAwayPt f hf) shP.obj
        ((toSheafify J1 P).app (op W) (FreeAbelianGroup.of (𝟙 W)))) =
        toPf W (genAwayPt f hf) Q.obj s0 :=
      Φ1.toPresheafFiber_naturality_apply (A := AddCommGrpCat.{0}) fmap.hom W (genAwayPt f hf) _
    have hpsB : π.hom.app (op BEt) sB = Q.obj.map uEt.op s0 := by
      dsimp only [sB]
      have hnat := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) (π.hom.naturality vEt.op)) sZ
      change π.hom.app (op BEt) (I.obj.map vEt.op sZ) =
        Q.obj.map vEt.op (π.hom.app (op Z) sZ) at hnat
      rw [hnat, hsZ]
      have hcomp : Q.obj.map vEt.op (Q.obj.map gZ.op s0) = Q.obj.map (vEt ≫ gZ).op s0 :=
        (congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) (Q.obj.map_comp gZ.op vEt.op)) s0).symm
      exact hcomp.trans (congrArg (fun h ↦ Q.obj.map h.op s0) huv)
    have hw : toPf BEt tj Q.obj (Q.obj.map uEt.op s0) =
        toPf W (Φ1.fiber.map uEt tj) Q.obj s0 :=
      Φ1.toPresheafFiber_w_apply uEt tj Q.obj s0
    exact hL.trans <| (congrArg (toPf BEt tj Q.obj) hpsB).trans <|
      hw.trans <| (congrArg (fun u ↦ toPf W u Q.obj s0)
        (genAwayPt_unique f hf (Φ1.fiber.map uEt tj))).trans hR.symm
  have hSE := hSI.map_of_exact S_G
  let eSI : Abelian.Ext (S_G.obj SI.X₃) (S_G.obj F2) 1 := hSE.extClass
  have heval := ext1TrivialEquiv_eval hSE isoSGF2 ((isoSGFreeAway f hf).inv ≫ S_G.map fmap) m hm σ
  have hσ_fix : galActFiber σ tj = tj := by
    apply fiberObj_ext
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom j) =
      Spec.map (CommRingCat.ofHom j)
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext; intro b
    exact hσ b
  have hsmul : (MonoidAlgebra.single σ (1 : ℤ) : ZGal1) • m = m := by
    apply (galRep I).asModuleEquiv.injective
    change (MonoidAlgebra.lift ℤ _ Gal1 (galRep I) (MonoidAlgebra.single σ (1 : ℤ)))
      (toPf BEt tj I.obj sB) = toPf BEt tj I.obj sB
    rw [MonoidAlgebra.lift_single, one_smul]
    change galActPre σ I.obj (toPf BEt tj I.obj sB) = toPf BEt tj I.obj sB
    have := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _))
      (toPresheafFiber_galActPre σ I.obj BEt tj)) sB
    exact this.trans (by rw [hσ_fix])
  have hchi_eq : chiAway f hf ξ (Additive.ofMul σ) =
      ext1TrivialEquiv
        (((Abelian.Ext.mk₀ ((isoSGFreeAway f hf).inv ≫ S_G.map fmap)).comp
          eSI (zero_add 1)).comp (Abelian.Ext.mk₀ isoSGF2.hom) (add_zero 1))
        (Additive.ofMul σ) := by
    change ext1TrivialEquiv (((Abelian.Ext.mk₀ (isoSGFreeAway f hf).inv).comp
      (ξ'.mapExactFunctor S_G) (zero_add 1)).comp (Abelian.Ext.mk₀ isoSGF2.hom) (add_zero 1))
      (Additive.ofMul σ) = _
    congr 2
    have hξ : ξ'.mapExactFunctor S_G = (Abelian.Ext.mk₀ (S_G.map fmap)).comp eSI (zero_add 1) := by
      rw [← hx3, Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
        Abelian.Ext.mapExactFunctor_extClass S_G hSI]
    rw [hξ, ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
      Abelian.Ext.mk₀_comp_mk₀]
  rw [hchi_eq]
  have hf_zero : (SI.map S_G).f (isoSGF2.inv (trivZMod (ext1TrivialEquiv
      (((Abelian.Ext.mk₀ ((isoSGFreeAway f hf).inv ≫ S_G.map fmap)).comp
        eSI (zero_add 1)).comp (Abelian.Ext.mk₀ isoSGF2.hom) (add_zero 1))
      (Additive.ofMul σ)))) = 0 :=
    heval.trans ((congrArg (· - m) hsmul).trans (sub_self m))
  have hfinj : Function.Injective (SI.map S_G).f :=
    (ModuleCat.mono_iff_injective _).mp hSE.mono_f
  have hinv0 : isoSGF2.inv (trivZMod (ext1TrivialEquiv _ (Additive.ofMul σ))) = 0 :=
    hfinj (hf_zero.trans (map_zero _).symm)
  have hhom0 := congrArg isoSGF2.hom hinv0
  rw [map_zero] at hhom0
  have htriv0 := (congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _))
    isoSGF2.inv_hom_id) _).symm.trans hhom0
  exact congrArg (Representation.trivial ℤ Gal1 (ZMod 2)).asModuleEquiv htriv0

/-! ### Part 6: Etale local DVR, Kummer extraction, UFD bound, Mod-4 contradiction, Disproof -/

/-- Packaged local DVR + finite generic embedding data over a prime `(π)` of `A1Ring`. -/
structure LocalDVRData (π : A1Ring) (B : Type) [CommRing B] (fB : A1Ring →+* B) where
  S : Type
  commRingS : CommRing S
  isDomainS : @IsDomain S commRingS.toSemiring
  isLocalS : @IsLocalRing S commRingS.toSemiring
  φS : A1Ring →+* S
  max_eq : @IsLocalRing.maximalIdeal S commRingS.toCommSemiring isLocalS = Ideal.span {φS π}
  comap_max : Ideal.comap φS (@IsLocalRing.maximalIdeal S commRingS.toCommSemiring isLocalS) =
    Ideal.span {π}
  π_reg : IsSMulRegular S (φS π)
  dvr_fac : ∀ x : S, x ≠ 0 → ∃ (n : ℕ) (u : Sˣ), x = φS π ^ n * (u : S)
  L : IntermediateField K1 Omega1
  finL : FiniteDimensional K1 L
  jB : B →+* Omega1
  jB_comp : jB.comp fB = genRingHom
  jB_mem : ∀ b : B, jB b ∈ L
  sq_transfer : ∀ (a b : A1Ring), a ≠ 0 → b ≠ 0 →
    (∃ r ∈ L, r ^ 2 = algebraMap K1 Omega1 (algebraMap A1Ring K1 a / algebraMap A1Ring K1 b)) →
    ∃ x y : S, x ≠ 0 ∧ y ≠ 0 ∧ φS a * y ^ 2 = φS b * x ^ 2

instance LocalDVRData.instCommRing {π : A1Ring} {B : Type} [CommRing B] {fB : A1Ring →+* B}
    (D : LocalDVRData π B fB) : CommRing D.S := D.commRingS

instance LocalDVRData.instIsDomain {π : A1Ring} {B : Type} [CommRing B] {fB : A1Ring →+* B}
    (D : LocalDVRData π B fB) : IsDomain D.S := D.isDomainS

instance LocalDVRData.instIsLocalRing {π : A1Ring} {B : Type} [CommRing B] {fB : A1Ring →+* B}
    (D : LocalDVRData π B fB) : IsLocalRing D.S := D.isLocalS

/-- Every prime ideal in a finite product of fields is the kernel of a coordinate projection. -/
private lemma prime_ideal_pi_field {I : Type*} [Finite I] {Ai : I → Type*}
    [∀ i, Field (Ai i)] (P : Ideal (∀ i, Ai i)) [P.IsPrime] :
    ∃ i₀ : I, P = RingHom.ker (Pi.evalRingHom Ai i₀) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let e : I → (∀ i, Ai i) := fun i j ↦ if j = i then 1 else 0
  have hsum : (∑ i : I, e i) = 1 := by
    funext j
    simp [e]
  have hex : ∃ i₀ : I, e i₀ ∉ P := by
    by_contra hall
    push Not at hall
    have h1 : (1 : ∀ i, Ai i) ∈ P := hsum ▸ P.sum_mem (fun i _ ↦ hall i)
    exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, ?_⟩
  have hle : RingHom.ker (Pi.evalRingHom Ai i₀) ≤ P := by
    intro x hx
    have hx0 : x i₀ = 0 := hx
    have hmul : x * e i₀ = 0 := by
      funext j
      by_cases hj : j = i₀
      · subst hj; simp [e, hx0]
      · simp [e, hj]
    exact (Ideal.IsPrime.mem_or_mem inferInstance
      (show x * e i₀ ∈ P by rw [hmul]; exact P.zero_mem)).resolve_right hi₀
  have hmax : (RingHom.ker (Pi.evalRingHom Ai i₀)).IsMaximal := by
    have hsurj : Function.Surjective (Pi.evalRingHom Ai i₀) :=
      Function.surjective_eval i₀
    let eqv := RingHom.quotientKerEquivOfSurjective hsurj
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact eqv.toMulEquiv.isField (Field.toIsField (Ai i₀))
  exact (hmax.eq_of_le Ideal.IsPrime.ne_top' hle).symm

/-- Ring-theoretic DVR half of `etale_local_dvr`: `S = B_q` is a local domain with uniformizer
`π` and injective `A1Ring → S`. -/
private lemma etale_local_dvr_ring (π : A1Ring) (hπ : Prime π) (B : Type) [CommRing B]
    (fB : A1Ring →+* B) (hfB : fB.Etale) (q : Ideal B) [q.IsPrime]
    (hq : Ideal.comap fB q = Ideal.span {π}) :
    let _ : Algebra A1Ring B := fB.toAlgebra
    let S := Localization.AtPrime q
    IsLocalRing.maximalIdeal S = Ideal.span {algebraMap A1Ring S π} ∧
    Ideal.comap (algebraMap A1Ring S) (IsLocalRing.maximalIdeal S) = Ideal.span {π} ∧
    IsSMulRegular S (algebraMap A1Ring S π) ∧
    (∀ x : S, x ≠ 0 → ∃ (n : ℕ) (u : Sˣ), x = algebraMap A1Ring S π ^ n * (u : S)) ∧
    IsDomain S ∧ Function.Injective (algebraMap A1Ring S) := by
  let _ : Algebra A1Ring B := fB.toAlgebra
  have hEtB : Algebra.Etale A1Ring B := RingHom.etale_algebraMap.mp hfB
  let 𝔭 : Ideal A1Ring := Ideal.span {π}
  have _ : 𝔭.IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  let R := Localization.AtPrime 𝔭
  let S := Localization.AtPrime q
  let φRS : R →+* S := Localization.localRingHom 𝔭 q fB hq.symm
  let _ : Algebra R S := φRS.toAlgebra
  have _ : IsLocalHom (algebraMap R S) := Localization.isLocalHom_localRingHom 𝔭 q fB hq.symm
  have _ : IsScalarTower A1Ring R S :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (Localization.localRingHom_to_map 𝔭 q fB hq.symm a).symm
  have _ : IsNoetherianRing A1Ring := Polynomial.isNoetherianRing
  have _ : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A1Ring B
  have _ : IsNoetherianRing S := IsLocalization.isNoetherianRing q.primeCompl S inferInstance
  have _ : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_isLocalization S q.primeCompl
  have _ : Algebra.EssFiniteType A1Ring S := .comp _ B _
  have _ : Algebra.EssFiniteType R S := .of_comp A1Ring _ _
  have _ : Algebra.FormallyEtale A1Ring R := Algebra.FormallyEtale.of_isLocalization 𝔭.primeCompl
  have _ : Algebra.FormallyUnramified A1Ring S := inferInstance
  have _ : Algebra.FormallyUnramified R S :=
    Algebra.FormallyUnramified.of_restrictScalars A1Ring R S
  have hmaxR : IsLocalRing.maximalIdeal R = Ideal.span {algebraMap A1Ring R π} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 R, Ideal.map_span, Set.image_singleton]
  have hmaxS : IsLocalRing.maximalIdeal S = Ideal.span {algebraMap A1Ring S π} := by
    rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S), hmaxR, Ideal.map_span,
      Set.image_singleton, ← IsScalarTower.algebraMap_apply A1Ring R S π]
  have hcomap : Ideal.comap (algebraMap A1Ring S) (IsLocalRing.maximalIdeal S) = 𝔭 := by
    rw [IsScalarTower.algebraMap_eq A1Ring B S, ← Ideal.comap_comap]
    change Ideal.comap fB ((IsLocalRing.maximalIdeal S).under B) = 𝔭
    rw [IsLocalization.AtPrime.under_maximalIdeal S q]
    exact hq
  have _ : Module.Flat A1Ring S := Module.Flat.trans A1Ring B S
  have hreg_all : ∀ a : A1Ring, a ≠ 0 → IsSMulRegular S (algebraMap A1Ring S a) := fun a ha ↦ by
    have hsm : IsSMulRegular S a :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)
    intro x y hxy
    exact hsm (by
      change a • x = a • y
      rw [Algebra.smul_def, Algebra.smul_def]
      exact hxy)
  have hπ_reg : IsSMulRegular S (algebraMap A1Ring S π) := hreg_all π hπ.ne_zero
  let πS : S := algebraMap A1Ring S π
  have hdvr : ∀ x : S, x ≠ 0 → ∃ (n : ℕ) (u : Sˣ), x = πS ^ n * (u : S) := by
    intro x hx
    have hkrull : (⨅ n : ℕ, (IsLocalRing.maximalIdeal S) ^ n) = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal S)
        (IsLocalRing.maximalIdeal.isMaximal S).ne_top
    have hex : ∃ m : ℕ, x ∉ (IsLocalRing.maximalIdeal S) ^ m := by
      by_contra hall
      push Not at hall
      have hmem : x ∈ ⨅ n : ℕ, (IsLocalRing.maximalIdeal S) ^ n := Ideal.mem_iInf.mpr hall
      rw [hkrull] at hmem
      exact hx hmem
    classical
    let m := Nat.find hex
    have hm_not : x ∉ (IsLocalRing.maximalIdeal S) ^ m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | hp
      · exfalso; apply hm_not; rw [h0, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      · exact hp
    let n := m - 1
    have hmn : m = n + 1 := (Nat.sub_add_cancel hm_pos).symm
    have hmem_n : x ∈ (IsLocalRing.maximalIdeal S) ^ n :=
      Classical.byContradiction fun hnot ↦ Nat.find_min hex (by omega) hnot
    rw [hmaxS, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem_n
    obtain ⟨u, hu_eq⟩ := hmem_n
    have hu_not : u ∉ IsLocalRing.maximalIdeal S := by
      intro hum
      rw [hmaxS, Ideal.mem_span_singleton] at hum
      obtain ⟨v, rfl⟩ := hum
      apply hm_not
      rw [hu_eq, hmn, hmaxS, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨v, by ring⟩
    have hu_unit : IsUnit u := IsLocalRing.notMem_maximalIdeal.mp hu_not
    exact ⟨n, hu_unit.unit, hu_eq⟩
  have hnz : NoZeroDivisors S := ⟨fun {x y} hxy ↦ by
    by_contra hne
    push Not at hne
    obtain ⟨nx, ux, rfl⟩ := hdvr x hne.1
    obtain ⟨ny, uy, rfl⟩ := hdvr y hne.2
    have hmul0 : πS ^ (nx + ny) * ((ux : S) * (uy : S)) = 0 := by
      have : (πS ^ nx * (ux : S)) * (πS ^ ny * (uy : S)) =
          πS ^ (nx + ny) * ((ux : S) * (uy : S)) := by
        rw [pow_add]; ring
      exact this.symm.trans hxy
    have hu0 : (ux : S) * (uy : S) = 0 :=
      (hπ_reg.pow (nx + ny)) (hmul0.trans (mul_zero _).symm)
    have hunit0 : IsUnit (0 : S) := hu0 ▸ (ux.isUnit.mul uy.isUnit)
    exact not_isUnit_zero hunit0⟩
  have hdomS : IsDomain S := NoZeroDivisors.to_isDomain S
  have hinjAS : Function.Injective (algebraMap A1Ring S) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have h10 : (1 : S) = 0 :=
      hreg_all a ha0 (show algebraMap A1Ring S a * 1 = algebraMap A1Ring S a * 0 by
        rw [ha, zero_mul, mul_zero])
    exact one_ne_zero h10
  exact ⟨hmaxS, hcomap, hπ_reg, hdvr, hdomS, hinjAS⟩

/-- Transfer of square equations from `jF.fieldRange ⊆ Omega1` back to an integral domain `S`. -/
private lemma sq_transfer_of_algHom (S : Type) [CommRing S] [IsDomain S]
    [Algebra A1Ring S] (hinjAS : Function.Injective (algebraMap A1Ring S))
    [Algebra K1 (FractionRing S)] [IsScalarTower A1Ring K1 (FractionRing S)]
    (jF : FractionRing S →ₐ[K1] Omega1) (a b : A1Ring) (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : ∃ r ∈ jF.fieldRange,
      r ^ 2 = algebraMap K1 Omega1 (algebraMap A1Ring K1 a / algebraMap A1Ring K1 b)) :
    ∃ x y : S, x ≠ 0 ∧ y ≠ 0 ∧ algebraMap A1Ring S a * y ^ 2 = algebraMap A1Ring S b * x ^ 2 := by
  let FS := FractionRing S
  rcases hr with ⟨r, ⟨w, hw⟩, hr⟩
  have hw_sq : w ^ 2 = algebraMap K1 FS (algebraMap A1Ring K1 a / algebraMap A1Ring K1 b) := by
    apply RingHom.injective jF.toRingHom
    change jF (w ^ 2) = jF (algebraMap K1 FS _)
    rw [map_pow, show jF w = r from hw, hr, jF.commutes]
  obtain ⟨⟨x, ⟨y, hy⟩⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors S) w
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have haS : algebraMap A1Ring S a ≠ 0 := fun h0 ↦ ha (hinjAS (h0.trans (map_zero _).symm))
  have hbS : algebraMap A1Ring S b ≠ 0 := fun h0 ↦ hb (hinjAS (h0.trans (map_zero _).symm))
  have hFS_eq : algebraMap S FS (algebraMap A1Ring S a * y ^ 2) =
      algebraMap S FS (algebraMap A1Ring S b * x ^ 2) := by
    have ha_eq : algebraMap S FS (algebraMap A1Ring S a) =
        algebraMap K1 FS (algebraMap A1Ring K1 a) := by
      rw [← IsScalarTower.algebraMap_apply A1Ring S FS,
        IsScalarTower.algebraMap_apply A1Ring K1 FS]
    have hb_eq : algebraMap S FS (algebraMap A1Ring S b) =
        algebraMap K1 FS (algebraMap A1Ring K1 b) := by
      rw [← IsScalarTower.algebraMap_apply A1Ring S FS,
        IsScalarTower.algebraMap_apply A1Ring K1 FS]
    have hbK_ne : algebraMap K1 FS (algebraMap A1Ring K1 b) ≠ 0 := by
      rw [← hb_eq]
      exact fun h0 ↦ hbS ((map_eq_zero_iff (algebraMap S FS)
        (IsFractionRing.injective S FS)).mp h0)
    rw [map_mul, map_mul, map_pow, map_pow, ha_eq, hb_eq, ← hxy, mul_pow, hw_sq, map_div₀,
      ← mul_assoc, mul_div_cancel₀ _ hbK_ne]
  have hS_eq : algebraMap A1Ring S a * y ^ 2 = algebraMap A1Ring S b * x ^ 2 :=
    IsFractionRing.injective S FS hFS_eq
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx, zero_pow (by norm_num), mul_zero] at hS_eq
    exact mul_ne_zero haS (pow_ne_zero 2 hy0) hS_eq
  exact ⟨x, y, hx0, hy0, hS_eq⟩

/-- Field-theoretic embedding half of `etale_local_dvr`: `Frac(S)` embeds into `Omega1` as a
finite extension `L / K1` transferring squares in `L` back to `S`. -/
private lemma etale_local_dvr_field (B : Type) [CommRing B] (fB : A1Ring →+* B) (hfB : fB.Etale)
    (q : Ideal B) [q.IsPrime]
    (hdomS : IsDomain (Localization.AtPrime q))
    (hinjAS : Function.Injective ((algebraMap B (Localization.AtPrime q)).comp fB)) :
    ∃ (L : IntermediateField K1 Omega1) (_ : FiniteDimensional K1 L) (jB : B →+* Omega1),
      jB.comp fB = genRingHom ∧
      (∀ b : B, jB b ∈ L) ∧
      (∀ (a b : A1Ring), a ≠ 0 → b ≠ 0 →
        (∃ r ∈ L, r ^ 2 = algebraMap K1 Omega1 (algebraMap A1Ring K1 a / algebraMap A1Ring K1 b)) →
        ∃ x y : Localization.AtPrime q, x ≠ 0 ∧ y ≠ 0 ∧
          (algebraMap B (Localization.AtPrime q) (fB a)) * y ^ 2 =
            (algebraMap B (Localization.AtPrime q) (fB b)) * x ^ 2) := by
  let _ : Algebra A1Ring B := fB.toAlgebra
  have hEtB : Algebra.Etale A1Ring B := RingHom.etale_algebraMap.mp hfB
  let S := Localization.AtPrime q
  have _ : IsDomain S := hdomS
  let FS := FractionRing S
  have hinjAFS : Function.Injective ((algebraMap S FS).comp (algebraMap A1Ring S)) :=
    (IsFractionRing.injective S FS).comp hinjAS
  let φKFS : K1 →+* FS := IsFractionRing.lift hinjAFS
  let _ : Algebra K1 FS := φKFS.toAlgebra
  have _ : IsScalarTower A1Ring K1 FS := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsFractionRing.lift_algebraMap hinjAFS a).symm
  have _ : Algebra.Etale K1 (K1 ⊗[A1Ring] B) := inferInstance
  obtain ⟨I, hfinI, Ai, hFieldAi, hAlgAi, eProd, hFinSep⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod K1 (K1 ⊗[A1Ring] B)).mp inferInstance
  let Φ : (K1 ⊗[A1Ring] B) →ₐ[K1] FS :=
    Algebra.TensorProduct.lift (Algebra.ofId K1 FS) (IsScalarTower.toAlgHom A1Ring B FS)
      (fun _ _ ↦ Commute.all _ _)
  let Φ' : (∀ i, Ai i) →ₐ[K1] FS := Φ.comp eProd.symm.toAlgHom
  let Pker : Ideal (∀ i, Ai i) := RingHom.ker Φ'.toRingHom
  have _ : Pker.IsPrime := RingHom.ker_isPrime Φ'.toRingHom
  obtain ⟨i₀, hi₀⟩ := prime_ideal_pi_field Pker
  let inc_i₀ : Ai i₀ → (∀ i, Ai i) := fun x i ↦ open Classical in if h : i = i₀ then h ▸ x else 0
  let ι_i₀ : Ai i₀ →ₐ[K1] FS :=
    { toFun := fun x ↦ Φ' (inc_i₀ x)
      map_one' := by
        have h1 : inc_i₀ 1 - 1 ∈ Pker := by
          rw [hi₀]; change (inc_i₀ 1 - 1) i₀ = 0; simp [inc_i₀]
        have : Φ' (inc_i₀ 1 - 1) = 0 := h1
        rw [map_sub, map_one, sub_eq_zero] at this
        exact this
      map_mul' := fun x y ↦ by
        rw [← map_mul]; congr 1; funext i
        dsimp only [inc_i₀, Pi.mul_apply]
        split_ifs with h
        · subst h; rfl
        · simp
      map_zero' := by
        have : inc_i₀ 0 = 0 := by
          funext i; dsimp only [inc_i₀]
          split_ifs with h
          · subst h; rfl
          · rfl
        rw [this, map_zero]
      map_add' := fun x y ↦ by
        rw [← map_add]; congr 1; funext i
        dsimp only [inc_i₀, Pi.add_apply]
        split_ifs with h
        · subst h; rfl
        · simp
      commutes' := fun k ↦ by
        have hk : inc_i₀ (algebraMap K1 (Ai i₀) k) - algebraMap K1 (∀ i, Ai i) k ∈ Pker := by
          rw [hi₀]
          change (inc_i₀ (algebraMap K1 (Ai i₀) k) - algebraMap K1 (∀ i, Ai i) k) i₀ = 0
          simp [inc_i₀]
        have h0 : Φ' (inc_i₀ (algebraMap K1 (Ai i₀) k) - algebraMap K1 (∀ i, Ai i) k) = 0 := hk
        rw [map_sub, Φ'.commutes, sub_eq_zero] at h0
        exact h0 }
  have hΦ'_eq : ∀ z : ∀ i, Ai i, Φ' z = ι_i₀ (z i₀) := fun z ↦ by
    have hz : z - inc_i₀ (z i₀) ∈ Pker := by
      rw [hi₀]; change (z - inc_i₀ (z i₀)) i₀ = 0; simp [inc_i₀]
    have h0 : Φ' (z - inc_i₀ (z i₀)) = 0 := hz
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hsurj_ι : Function.Surjective ι_i₀ := by
    have hB_mem : ∀ b : B, algebraMap B FS b ∈ ι_i₀.fieldRange := fun b ↦ by
      let z := eProd ((1 : K1) ⊗ₜ[A1Ring] b)
      refine ⟨z i₀, ?_⟩
      change ι_i₀ (z i₀) = algebraMap B FS b
      rw [← hΦ'_eq z]
      change Φ (eProd.symm (eProd ((1 : K1) ⊗ₜ[A1Ring] b))) = algebraMap B FS b
      rw [eProd.symm_apply_apply]
      dsimp only [Φ]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    have hS_mem : ∀ s : S, algebraMap S FS s ∈ ι_i₀.fieldRange := fun s ↦ by
      obtain ⟨⟨b, ⟨d, hd⟩⟩, hs⟩ := IsLocalization.surj q.primeCompl s
      have hbd : algebraMap S FS s * algebraMap B FS d = algebraMap B FS b := by
        have h1 : algebraMap S FS (s * algebraMap B S d) = algebraMap S FS (algebraMap B S b) :=
          congrArg (algebraMap S FS) hs
        simpa only [map_mul, ← IsScalarTower.algebraMap_apply B S FS] using h1
      have hd_ne : algebraMap B FS d ≠ 0 := by
        have hdu : IsUnit (algebraMap B S d) := IsLocalization.map_units S ⟨d, hd⟩
        exact (hdu.map (algebraMap S FS)).ne_zero
      have hs_eq : algebraMap S FS s = algebraMap B FS b / algebraMap B FS d :=
        eq_div_of_mul_eq hd_ne hbd
      rw [hs_eq]
      exact div_mem (hB_mem b) (hB_mem d)
    intro w
    obtain ⟨⟨s₁, ⟨s₂, hs₂⟩⟩, hw⟩ := IsLocalization.surj (nonZeroDivisors S) w
    have hs₂_ne : algebraMap S FS s₂ ≠ 0 := by
      have : s₂ ≠ 0 := nonZeroDivisors.ne_zero hs₂
      exact fun h0 ↦ this
        ((map_eq_zero_iff (algebraMap S FS) (IsFractionRing.injective S FS)).mp h0)
    have hw_eq : w = algebraMap S FS s₁ / algebraMap S FS s₂ :=
      eq_div_of_mul_eq hs₂_ne hw
    exact hw_eq ▸ div_mem (hS_mem s₁) (hS_mem s₂)
  have hFinFS : Module.Finite K1 FS := by
    have _ : Module.Finite K1 (Ai i₀) := (hFinSep i₀).1
    exact Module.Finite.of_surjective ι_i₀.toLinearMap hsurj_ι
  have _ : Algebra.IsAlgebraic K1 FS := Algebra.IsAlgebraic.of_finite K1 FS
  let jF : FS →ₐ[K1] Omega1 := IsAlgClosed.lift
  let L : IntermediateField K1 Omega1 := jF.fieldRange
  have hFinL : FiniteDimensional K1 L :=
    Module.Finite.of_surjective jF.rangeRestrict.toLinearMap
      (fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, rfl⟩ := hy
        exact ⟨x, rfl⟩)
  let jB : B →+* Omega1 := jF.toRingHom.comp ((algebraMap S FS).comp (algebraMap B S))
  have hjB_comp : jB.comp fB = genRingHom := by
    apply RingHom.ext; intro a
    change jF (algebraMap S FS (algebraMap B S (algebraMap A1Ring B a))) =
      algebraMap K1 Omega1 (algebraMap A1Ring K1 a)
    rw [← IsScalarTower.algebraMap_apply A1Ring B S,
      ← IsScalarTower.algebraMap_apply A1Ring S FS,
      IsScalarTower.algebraMap_apply A1Ring K1 FS, jF.commutes]
  have hjB_mem : ∀ b : B, jB b ∈ L := fun b ↦ ⟨algebraMap S FS (algebraMap B S b), rfl⟩
  exact ⟨L, hFinL, jB, hjB_comp, hjB_mem,
    fun a b ha hb hr ↦ sq_transfer_of_algHom S hinjAS jF a b ha hb hr⟩

/-- Etale local DVR lemma: combines `etale_local_dvr_ring` and `etale_local_dvr_field`. -/
private lemma etale_local_dvr (π : A1Ring) (hπ : Prime π) (B : Type) [CommRing B]
    (fB : A1Ring →+* B) (hfB : fB.Etale) (q : Ideal B) [q.IsPrime]
    (hq : Ideal.comap fB q = Ideal.span {π}) :
    Nonempty (LocalDVRData π B fB) := by
  let _ : Algebra A1Ring B := fB.toAlgebra
  obtain ⟨hmaxS, hcomap, hπ_reg, hdvr, hdomS, hinjAS⟩ :=
    etale_local_dvr_ring π hπ B fB hfB q hq
  obtain ⟨L, hFinL, jB, hjB_comp, hjB_mem, hsq_transfer⟩ :=
    etale_local_dvr_field B fB hfB q hdomS hinjAS
  exact ⟨{
    S := Localization.AtPrime q
    commRingS := inferInstance
    isDomainS := hdomS
    isLocalS := inferInstance
    φS := (algebraMap B (Localization.AtPrime q)).comp fB
    max_eq := hmaxS
    comap_max := hcomap
    π_reg := hπ_reg
    dvr_fac := hdvr
    L := L
    finL := hFinL
    jB := jB
    jB_comp := hjB_comp
    jB_mem := hjB_mem
    sq_transfer := hsq_transfer
  }⟩

/-- Uniqueness of DVR valuation exponent in `LocalDVRData`. -/
private lemma LocalDVRData.exp_unique {π : A1Ring} {B : Type} [CommRing B] {fB : A1Ring →+* B}
    (D : LocalDVRData π B fB) {n₁ n₂ : ℕ} {u₁ u₂ : D.Sˣ}
    (heq : D.φS π ^ n₁ * (u₁ : D.S) = D.φS π ^ n₂ * (u₂ : D.S)) : n₁ = n₂ := by
  have hle : ∀ {a b : ℕ} {v₁ v₂ : D.Sˣ}, a ≤ b →
      D.φS π ^ a * (v₁ : D.S) = D.φS π ^ b * (v₂ : D.S) → a = b := by
    intro a b v₁ v₂ hab h
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · exfalso
      have hdiff : D.φS π ^ a * (v₁ : D.S) = D.φS π ^ a * (D.φS π ^ (b - a) * (v₂ : D.S)) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hab]; exact h
      have hcancel : (v₁ : D.S) = D.φS π ^ (b - a) * (v₂ : D.S) := (D.π_reg.pow a) hdiff
      have hmem : (v₁ : D.S) ∈ IsLocalRing.maximalIdeal D.S := by
        rw [hcancel, D.max_eq, Ideal.mem_span_singleton]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b - a ≠ 0)
        rw [hk, pow_succ']
        exact ⟨D.φS π ^ k * (v₂ : D.S), by ring⟩
      exact IsLocalRing.notMem_maximalIdeal.mpr v₁.isUnit hmem
  rcases le_total n₁ n₂ with h | h
  · exact hle h heq
  · exact (hle h heq.symm).symm

/-- Even valuation criterion in `LocalDVRData`. -/
private lemma LocalDVRData.even_val_of_sq {π : A1Ring} {B : Type} [CommRing B] {fB : A1Ring →+* B}
    (D : LocalDVRData π B fB) {a b d₁ d₂ : A1Ring} {k₁ k₂ : ℕ}
    (ha : a = π ^ k₁ * d₁) (hb : b = π ^ k₂ * d₂) (hd₁ : ¬ π ∣ d₁) (hd₂ : ¬ π ∣ d₂)
    {x y : D.S} (hx : x ≠ 0) (hy : y ≠ 0)
    (hsq : D.φS a * y ^ 2 = D.φS b * x ^ 2) : Even (k₁ + k₂) := by
  have hu₁ : IsUnit (D.φS d₁) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro hmem
    have : d₁ ∈ Ideal.span {π} := D.comap_max ▸ hmem
    exact hd₁ (Ideal.mem_span_singleton.mp this)
  have hu₂ : IsUnit (D.φS d₂) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro hmem
    have : d₂ ∈ Ideal.span {π} := D.comap_max ▸ hmem
    exact hd₂ (Ideal.mem_span_singleton.mp this)
  obtain ⟨nx, ux, rfl⟩ := D.dvr_fac x hx
  obtain ⟨ny, uy, rfl⟩ := D.dvr_fac y hy
  rw [ha, hb, map_mul, map_mul, map_pow, map_pow] at hsq
  have h1 : D.φS π ^ (k₁ + 2 * ny) * ((hu₁.unit * uy ^ 2 : D.Sˣ) : D.S) =
      D.φS π ^ (k₂ + 2 * nx) * ((hu₂.unit * ux ^ 2 : D.Sˣ) : D.S) := by
    have hL : D.φS π ^ k₁ * D.φS d₁ * (D.φS π ^ ny * (uy : D.S)) ^ 2 =
        D.φS π ^ (k₁ + 2 * ny) * ((hu₁.unit * uy ^ 2 : D.Sˣ) : D.S) := by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      rw [mul_pow, ← pow_mul, pow_add]; ring
    have hR : D.φS π ^ k₂ * D.φS d₂ * (D.φS π ^ nx * (ux : D.S)) ^ 2 =
        D.φS π ^ (k₂ + 2 * nx) * ((hu₂.unit * ux ^ 2 : D.Sˣ) : D.S) := by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      rw [mul_pow, ← pow_mul, pow_add]; ring
    exact hL.symm.trans (hsq.trans hR)
  have hexp : k₁ + 2 * ny = k₂ + 2 * nx := D.exp_unique h1
  refine ⟨k₂ + nx - ny, ?_⟩
  omega

/-- Mod-4 square criterion at `π = 2`: if `a = 1 + 2 * c` is a square in `Frac(S)`, then `2 ∣ c`. -/
private lemma LocalDVRData.dvd_two_of_sq_one_add_two {B : Type} [CommRing B] {fB : A1Ring →+* B}
    (D : LocalDVRData (2 : A1Ring) B fB) {a c : A1Ring} (hac : a = 1 + 2 * c)
    {x y : D.S} (hx : x ≠ 0) (hy : y ≠ 0) (hsq : D.φS a * y ^ 2 = D.φS 1 * x ^ 2) :
    (2 : A1Ring) ∣ c := by
  have h2a : ¬ (2 : A1Ring) ∣ a := by
    intro h
    have h1 : (2 : A1Ring) ∣ 1 := by
      have : (1 : A1Ring) = a - 2 * c := by rw [hac]; ring
      rw [this]; exact dvd_sub h (dvd_mul_right 2 c)
    have h0 : (2 : ℤ) ∣ (1 : ℤ) := by
      obtain ⟨q, hq⟩ := h1
      have hcoeff := congrArg (fun p : A1Ring ↦ p.coeff 0) hq
      simp only [Polynomial.coeff_one_zero, Polynomial.coeff_ofNat_mul] at hcoeff
      exact ⟨q.coeff 0, hcoeff⟩
    omega
  have hua : IsUnit (D.φS a) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro hmem
    exact h2a (Ideal.mem_span_singleton.mp (D.comap_max ▸ hmem))
  obtain ⟨nx, ux, rfl⟩ := D.dvr_fac x hx
  obtain ⟨ny, uy, rfl⟩ := D.dvr_fac y hy
  rw [map_one, one_mul] at hsq
  have h1 : D.φS 2 ^ (2 * ny) * ((hua.unit * uy ^ 2 : D.Sˣ) : D.S) =
      D.φS 2 ^ (2 * nx) * ((ux ^ 2 : D.Sˣ) : D.S) := by
    have hL : D.φS a * (D.φS 2 ^ ny * (uy : D.S)) ^ 2 =
        D.φS 2 ^ (2 * ny) * ((hua.unit * uy ^ 2 : D.Sˣ) : D.S) := by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      rw [mul_pow, ← pow_mul]; ring
    have hR : (D.φS 2 ^ nx * (ux : D.S)) ^ 2 =
        D.φS 2 ^ (2 * nx) * ((ux ^ 2 : D.Sˣ) : D.S) := by
      simp only [Units.val_pow_eq_pow_val]
      rw [mul_pow, ← pow_mul]; ring
    exact hL.symm.trans (hsq.trans hR)
  have hne : 2 * ny = 2 * nx := D.exp_unique h1
  have hnyx : ny = nx := by omega
  subst hnyx
  have hcancel : D.φS a * ((uy : D.S) ^ 2) = (ux : D.S) ^ 2 := by
    have h2 : D.φS 2 ^ (2 * ny) * (D.φS a * (uy : D.S) ^ 2) =
        D.φS 2 ^ (2 * ny) * ((ux : D.S) ^ 2) := by
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec] using h1
    exact (D.π_reg.pow (2 * ny)) h2
  let s : D.S := (ux : D.S) * (uy⁻¹ : D.Sˣ)
  have hs_sq : s ^ 2 = D.φS a := by
    have hmul : s ^ 2 * (uy : D.S) ^ 2 = (ux : D.S) ^ 2 := by
      dsimp only [s]
      calc ((ux : D.S) * (uy⁻¹ : D.Sˣ)) ^ 2 * (uy : D.S) ^ 2
          = (ux : D.S) ^ 2 * ((uy⁻¹ : D.Sˣ) * (uy : D.S)) ^ 2 := by ring
        _ = (ux : D.S) ^ 2 * 1 ^ 2 := by rw [Units.inv_mul]
        _ = (ux : D.S) ^ 2 := by ring
    have hsub : (s ^ 2 - D.φS a) * (uy : D.S) ^ 2 = 0 := by
      rw [sub_mul, hmul, hcancel, sub_self]
    have hmul_inv := congrArg (· * ((uy⁻¹ : D.Sˣ) : D.S) ^ 2) hsub
    simp only [zero_mul] at hmul_inv
    have hsim : (s ^ 2 - D.φS a) * (uy : D.S) ^ 2 * ((uy⁻¹ : D.Sˣ) : D.S) ^ 2 = s ^ 2 - D.φS a := by
      calc (s ^ 2 - D.φS a) * (uy : D.S) ^ 2 * ((uy⁻¹ : D.Sˣ) : D.S) ^ 2
          = (s ^ 2 - D.φS a) * ((uy : D.S) * (uy⁻¹ : D.Sˣ)) ^ 2 := by ring
        _ = (s ^ 2 - D.φS a) * 1 ^ 2 := by rw [Units.mul_inv]
        _ = s ^ 2 - D.φS a := by ring
    exact sub_eq_zero.mp (hsim.symm.trans hmul_inv)
  have h2S : D.φS 2 = (2 : D.S) := map_ofNat D.φS 2
  have ha_eq : D.φS a = 1 + 2 * D.φS c := by rw [hac, map_add, map_one, map_mul, h2S]
  have hs1_sq : (s - 1) ^ 2 ∈ IsLocalRing.maximalIdeal D.S := by
    rw [D.max_eq, Ideal.mem_span_singleton, h2S]
    refine ⟨D.φS c - (s - 1), ?_⟩
    linear_combination hs_sq + ha_eq
  have hs1_mem : s - 1 ∈ IsLocalRing.maximalIdeal D.S :=
    (IsLocalRing.maximalIdeal.isMaximal D.S).isPrime.mem_of_pow_mem 2 hs1_sq
  rw [D.max_eq, Ideal.mem_span_singleton, h2S] at hs1_mem
  obtain ⟨b, hb⟩ := hs1_mem
  have hs_eq : s = 1 + 2 * b := by linear_combination hb
  have h2c : (2 : D.S) * D.φS c = (2 : D.S) * (2 * (b + b ^ 2)) := by
    have : 1 + 2 * D.φS c = (1 + 2 * b) ^ 2 := ha_eq.symm.trans (hs_sq.symm.trans (by rw [hs_eq]))
    linear_combination this
  have hc_eq : D.φS c = 2 * (b + b ^ 2) := D.π_reg (by rw [h2S]; exact h2c)
  have hc_mem : D.φS c ∈ IsLocalRing.maximalIdeal D.S := by
    rw [D.max_eq, Ideal.mem_span_singleton, h2S]
    exact ⟨b + b ^ 2, hc_eq⟩
  exact Ideal.mem_span_singleton.mp (D.comap_max ▸ hc_mem)

/-- Finite Galois Kummer extraction: any `GalChar` vanishing on `Gal(Omega1 / L)` for a finite
intermediate field `L / K1` is `kummerCharK u hu` for some nonzero `u : K1`. -/
private lemma dedekind_kummer_extract (c : GalChar) (L : IntermediateField K1 Omega1)
    [FiniteDimensional K1 L]
    (hvan : ∀ σ : Gal1, (∀ x ∈ L, σ x = x) → c (Additive.ofMul σ) = 0) :
    ∃ (u : K1) (hu : u ≠ 0), c = kummerCharK u hu := by
  let _ : CharZero K1 := charZero_K1
  let _ : CharZero Omega1 := charZero_Omega1
  let M : IntermediateField K1 Omega1 := IntermediateField.normalClosure K1 L Omega1
  have _ : FiniteDimensional K1 M := inferInstance
  have _ : IsGalois K1 M := inferInstance
  have hLM : L ≤ M := IntermediateField.le_normalClosure L
  have hc_eq_of_res : ∀ σ₁ σ₂ : Gal1,
      AlgEquiv.restrictNormalHom M σ₁ = AlgEquiv.restrictNormalHom M σ₂ →
      c (Additive.ofMul σ₁) = c (Additive.ofMul σ₂) := by
    intro σ₁ σ₂ hres
    have hfix : ∀ x ∈ L, (σ₁⁻¹ * σ₂) x = x := fun x hx ↦ by
      have hxM : x ∈ M := hLM hx
      have h1 : σ₁ x = σ₂ x := by
        have := congrArg (fun τ : M ≃ₐ[K1] M ↦ (τ ⟨x, hxM⟩ : Omega1)) hres
        simpa [AlgEquiv.restrictNormalHom_apply] using this
      change σ₁.symm (σ₂ x) = x
      rw [← h1]
      exact σ₁.symm_apply_apply x
    have h0 : c (Additive.ofMul (σ₁⁻¹ * σ₂)) = 0 := hvan (σ₁⁻¹ * σ₂) hfix
    have hadd : c (Additive.ofMul (σ₁⁻¹ * σ₂)) =
        c (Additive.ofMul σ₂) - c (Additive.ofMul σ₁) := by
      have hm := c.map_add (Additive.ofMul σ₁⁻¹) (Additive.ofMul σ₂)
      have hinv : c (Additive.ofMul σ₁⁻¹) = -c (Additive.ofMul σ₁) := by
        have h1 := c.map_add (Additive.ofMul σ₁⁻¹) (Additive.ofMul σ₁)
        have h2 : Additive.ofMul σ₁⁻¹ + Additive.ofMul σ₁ = (0 : Additive Gal1) :=
          congrArg Additive.ofMul (inv_mul_cancel σ₁)
        rw [h2, c.map_zero] at h1
        exact eq_neg_of_add_eq_zero_left h1.symm
      change c (Additive.ofMul σ₁⁻¹ + Additive.ofMul σ₂) = _
      rw [hm, hinv, sub_eq_add_neg, add_comm]
    exact (sub_eq_zero.mp (hadd.symm.trans h0)).symm
  let cM : (M ≃ₐ[K1] M) → ZMod 2 := fun τ ↦ c (Additive.ofMul (τ.liftNormal Omega1))
  have hcM_res : ∀ σ : Gal1, c (Additive.ofMul σ) = cM (AlgEquiv.restrictNormalHom M σ) := fun σ ↦
    hc_eq_of_res σ ((AlgEquiv.restrictNormalHom M σ).liftNormal Omega1)
      ((AlgEquiv.restrictNormalHom M σ).restrict_liftNormal Omega1).symm
  have hcM_mul : ∀ τ₁ τ₂ : M ≃ₐ[K1] M, cM (τ₁ * τ₂) = cM τ₁ + cM τ₂ := fun τ₁ τ₂ ↦ by
    let σ₁ := τ₁.liftNormal Omega1
    let σ₂ := τ₂.liftNormal Omega1
    have hres : AlgEquiv.restrictNormalHom M (σ₁ * σ₂) = τ₁ * τ₂ := by
      rw [map_mul]
      have h1 : AlgEquiv.restrictNormalHom M σ₁ = τ₁ := τ₁.restrict_liftNormal Omega1
      have h2 : AlgEquiv.restrictNormalHom M σ₂ = τ₂ := τ₂.restrict_liftNormal Omega1
      rw [h1, h2]
    rw [← hres, ← hcM_res (σ₁ * σ₂)]
    exact c.map_add (Additive.ofMul σ₁) (Additive.ofMul σ₂)
  let sgn : ZMod 2 → M := fun z ↦ open Classical in if z = 0 then 1 else -1
  have hsgn_add : ∀ a b : ZMod 2, sgn (a + b) = sgn a * sgn b := fun a b ↦ by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) a with rfl | rfl <;>
      rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) b with rfl | rfl <;>
      simp [sgn, h11]
  have hsgn_sq : ∀ a : ZMod 2, sgn a ^ 2 = 1 := fun a ↦ by
    rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) a with rfl | rfl <;> simp [sgn]
  have hsgn_ne : (-1 : M) ≠ 1 := by
    intro h
    have : (2 : M) = 0 := by linear_combination -h
    have h2 : (2 : Omega1) = 0 := congrArg Subtype.val this
    exact two_ne_zero_Omega1 h2
  have _ : Fintype (M ≃ₐ[K1] M) := Fintype.ofFinite (M ≃ₐ[K1] M)
  have hli : LinearIndependent M (fun τ : M ≃ₐ[K1] M ↦ τ.toAlgHom.toLinearMap) :=
    (linearIndependent_algHom_toLinearMap K1 M M).comp _ AlgEquiv.coe_toAlgHom_injective
  have hsum_ne : (∑ τ : M ≃ₐ[K1] M, sgn (cM τ) • τ.toAlgHom.toLinearMap) ≠ 0 := by
    intro h0
    have h1 := (Fintype.linearIndependent_iff.mp hli) (fun τ ↦ sgn (cM τ)) h0 1
    have hc1 : cM 1 = 0 := by
      have hr1 : AlgEquiv.restrictNormalHom (K₁ := Omega1) M (1 : Gal1) = 1 := map_one _
      rw [← hr1, ← hcM_res 1]
      exact c.map_zero
    rw [hc1] at h1
    simp [sgn] at h1
  have hex_x : ∃ x : M, (∑ τ : M ≃ₐ[K1] M, sgn (cM τ) * τ x) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hsum_ne
    apply LinearMap.ext; intro x
    simpa [LinearMap.sum_apply, LinearMap.smul_apply] using hall x
  obtain ⟨x, hx⟩ := hex_x
  let α : M := ∑ τ : M ≃ₐ[K1] M, sgn (cM τ) * τ x
  have hα_act : ∀ ρ : M ≃ₐ[K1] M, ρ α = sgn (cM ρ) * α := fun ρ ↦ by
    have h1 : ρ α = ∑ τ : M ≃ₐ[K1] M, sgn (cM τ) * (ρ * τ) x := by
      dsimp only [α]
      rw [map_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [map_mul]
      congr 1
      rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) (cM τ) with h0 | h1
      · simp [sgn, h0]
      · simp [sgn, h1]
    have h3 : (∑ τ : M ≃ₐ[K1] M, sgn (cM τ) * (ρ * τ) x) =
        sgn (cM ρ) * (∑ τ : M ≃ₐ[K1] M, sgn (cM (ρ * τ)) * (ρ * τ) x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [hcM_mul, hsgn_add, ← mul_assoc, ← mul_assoc, ← sq, hsgn_sq, one_mul]
    have h5 : (∑ τ : M ≃ₐ[K1] M, sgn (cM (ρ * τ)) * (ρ * τ) x) = α :=
      Equiv.sum_comp (Equiv.mulLeft ρ) (fun τ ↦ sgn (cM τ) * τ x)
    rw [h1, h3, h5]
  have hαsq_fix : α ^ 2 ∈ IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[K1] M)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro ρ _
    rw [map_pow, hα_act ρ, mul_pow, hsgn_sq, one_mul]
  rw [IsGalois.fixedField_top] at hαsq_fix
  obtain ⟨u, hu_eq⟩ := IntermediateField.mem_bot.mp hαsq_fix
  have hu : u ≠ 0 := fun h0 ↦ hx <| by
    have : α ^ 2 = 0 := by rw [← hu_eq, h0, map_zero]
    exact eq_zero_of_pow_eq_zero this
  have hα_omega : (α : Omega1) ^ 2 = algebraMap K1 Omega1 u := by
    have := congrArg Subtype.val hu_eq
    exact this.symm
  refine ⟨u, hu, ?_⟩
  apply AddMonoidHom.ext; intro σ
  let σ' := Additive.toMul σ
  change c (Additive.ofMul σ') = kummerCharK u hu (Additive.ofMul σ')
  rw [kummerCharK_eq_of_sq hu hα_omega σ', hcM_res σ']
  let ρ := AlgEquiv.restrictNormalHom M σ'
  have hσ_α : σ' (α : Omega1) = (sgn (cM ρ) * α : M) := by
    have h1 : σ' (α : Omega1) = (ρ α : M) := (AlgEquiv.restrictNormalHom_apply M σ' α).symm
    rw [h1, hα_act ρ]
  classical
  rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) (cM ρ) with h0 | h1
  · rw [h0, if_pos (by rw [hσ_α]; simp [sgn, h0])]
  · rw [h1, if_neg]
    intro heq
    rw [hσ_α] at heq
    have hneg : (-α : M) = α := Subtype.ext (by simpa [sgn, h1] using heq)
    have h2α : (2 : M) * α = 0 := by linear_combination -hneg
    have h2ne : (2 : M) ≠ 0 := fun hz ↦ two_ne_zero_Omega1 (congrArg Subtype.val hz)
    exact mul_ne_zero h2ne hx h2α

/-- If `kummerCharK u hu` vanishes on `Gal(Omega1 / L)` for a finite `L / K1`, then `u` is a
square in `L`. -/
private lemma kummerCharK_vanish_imp_sq {u : K1} (hu : u ≠ 0)
    (L : IntermediateField K1 Omega1) [FiniteDimensional K1 L]
    (hvan : ∀ σ : Gal1, (∀ x ∈ L, σ x = x) → kummerCharK u hu (Additive.ofMul σ) = 0) :
    ∃ r ∈ L, r ^ 2 = algebraMap K1 Omega1 u := by
  let _ : CharZero K1 := charZero_K1
  let _ : CharZero Omega1 := charZero_Omega1
  obtain ⟨r, hr⟩ := exists_sqrt_omega1 u
  refine ⟨r, ?_, hr⟩
  have hradj_fin : FiniteDimensional K1 (IntermediateField.adjoin K1 ({r} : Set Omega1)) := by
    apply IntermediateField.adjoin.finiteDimensional
    refine ⟨Polynomial.X ^ 2 - Polynomial.C u, Polynomial.monic_X_pow_sub_C u (by norm_num), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hr, sub_self]
  let Lr : IntermediateField K1 Omega1 := L ⊔ IntermediateField.adjoin K1 {r}
  have _ : FiniteDimensional K1 Lr := inferInstance
  let M : IntermediateField K1 Omega1 := IntermediateField.normalClosure K1 Lr Omega1
  have _ : FiniteDimensional K1 M := inferInstance
  have _ : IsGalois K1 M := inferInstance
  have hLM : L ≤ M := le_sup_left.trans (IntermediateField.le_normalClosure Lr)
  have hrM : r ∈ M :=
    (le_sup_right.trans (IntermediateField.le_normalClosure Lr))
      (IntermediateField.mem_adjoin_simple_self K1 r)
  let LM : IntermediateField K1 M :=
    { carrier := { x : M | (x : Omega1) ∈ L }
      mul_mem' := fun hx hy ↦ L.mul_mem hx hy
      one_mem' := L.one_mem
      add_mem' := fun hx hy ↦ L.add_mem hx hy
      zero_mem' := L.zero_mem
      inv_mem' := fun _ hx ↦ L.inv_mem hx
      algebraMap_mem' := fun k ↦ L.algebraMap_mem k }
  have hr_fix : (⟨r, hrM⟩ : M) ∈ IntermediateField.fixedField LM.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    let σ : Gal1 := τ.liftNormal Omega1
    have hσL : ∀ x ∈ L, σ x = x := fun x hx ↦ by
      have hxLM : (⟨x, hLM hx⟩ : M) ∈ LM := hx
      have hτx : τ ⟨x, hLM hx⟩ = ⟨x, hLM hx⟩ := hτ ⟨⟨x, hLM hx⟩, hxLM⟩
      have hcomm := τ.liftNormal_commutes Omega1 ⟨x, hLM hx⟩
      exact hcomm.trans (congrArg Subtype.val hτx)
    have hk0 : kummerCharK u hu (Additive.ofMul σ) = 0 := hvan σ hσL
    rw [kummerCharK_eq_of_sq hu hr σ] at hk0
    have hσr : σ r = r := by
      classical
      by_contra hne
      rw [if_neg hne] at hk0
      exact one_ne_zero hk0
    apply Subtype.ext
    exact (τ.liftNormal_commutes Omega1 ⟨r, hrM⟩).symm.trans hσr
  rw [IsGalois.fixedField_fixingSubgroup LM] at hr_fix
  exact hr_fix

private lemma prime_two_A1 : Prime (2 : A1Ring) := by
  have h2 : (2 : A1Ring) = Polynomial.C (2 : ℤ) := (map_ofNat Polynomial.C 2).symm
  rw [h2]
  exact Polynomial.prime_C_iff.mpr Int.prime_two

/-- UFD parity bound in `ℤ[t]`: if a nonzero `m : ℤ[t]` has even valuation at every prime not
associated to `2`, then `m = c * d ^ 2` with `c ∈ {1, -1, 2, -2}`. -/
private lemma ufd_even_parity_poly :
    ∀ (n : ℕ) (m : A1Ring), m ≠ 0 →
      (UniqueFactorizationMonoid.factors m).card ≤ n →
      (∀ π : A1Ring, Prime π → ¬ (2 : A1Ring) ∣ π →
        ∀ (k : ℕ) (d : A1Ring), m = π ^ k * d → ¬ π ∣ d → Even k) →
      ∃ (c d : A1Ring), d ≠ 0 ∧ (c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2) ∧ m = c * d ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro m hm hcard _
    have h0 : UniqueFactorizationMonoid.factors m = 0 :=
      Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hunit : IsUnit m := by
      have hass : Associated (UniqueFactorizationMonoid.factors m).prod m :=
        UniqueFactorizationMonoid.factors_prod hm
      rw [h0, Multiset.prod_zero] at hass
      rcases hass with ⟨u, hu⟩
      rw [← hu, one_mul]
      exact u.isUnit
    obtain ⟨a, ha, rfl⟩ := Polynomial.isUnit_iff.mp hunit
    rcases Int.isUnit_iff.mp ha with rfl | rfl
    · exact ⟨1, 1, one_ne_zero, Or.inl rfl, by simp⟩
    · exact ⟨-1, 1, one_ne_zero, Or.inr (Or.inl rfl), by simp⟩
  | succ n ih =>
    intro m hm hcard heven
    by_cases hunit : IsUnit m
    · obtain ⟨a, ha, rfl⟩ := Polynomial.isUnit_iff.mp hunit
      rcases Int.isUnit_iff.mp ha with rfl | rfl
      · exact ⟨1, 1, one_ne_zero, Or.inl rfl, by simp⟩
      · exact ⟨-1, 1, one_ne_zero, Or.inr (Or.inl rfl), by simp⟩
    · have hne0 : UniqueFactorizationMonoid.factors m ≠ 0 := by
        intro h0
        have hass : Associated (UniqueFactorizationMonoid.factors m).prod m :=
          UniqueFactorizationMonoid.factors_prod hm
        rw [h0, Multiset.prod_zero] at hass
        rcases hass with ⟨u, hu⟩
        rw [← hu, one_mul] at hunit
        exact hunit u.isUnit
      obtain ⟨π, hπmem⟩ := Multiset.exists_mem_of_ne_zero hne0
      have hπirr : Irreducible π := UniqueFactorizationMonoid.irreducible_of_factor π hπmem
      have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπirr
      have hπdvd : π ∣ m := UniqueFactorizationMonoid.dvd_of_mem_factors hπmem
      have hcard_drop : ∀ {a b : A1Ring}, a ≠ 0 → b ≠ 0 → ¬ IsUnit a → m = a * b →
          (UniqueFactorizationMonoid.factors b).card ≤ n := by
        intro a b ha hb hau hab
        have hrel := UniqueFactorizationMonoid.factors_mul ha hb
        have hlen := Multiset.card_eq_card_of_rel hrel
        rw [← hab, Multiset.card_add] at hlen
        have ha_pos : 0 < (UniqueFactorizationMonoid.factors a).card := by
          rw [Nat.pos_iff_ne_zero, ne_eq, Multiset.card_eq_zero]
          intro h0
          have hass := UniqueFactorizationMonoid.factors_prod ha
          rw [h0, Multiset.prod_zero] at hass
          rcases hass with ⟨u, hu⟩
          rw [← hu, one_mul] at hau
          exact hau u.isUnit
        omega
      by_cases h2π : (2 : A1Ring) ∣ π
      · have h2m : (2 : A1Ring) ∣ m := h2π.trans hπdvd
        obtain ⟨m₁, hm₁⟩ := h2m
        have hm₁_ne : m₁ ≠ 0 := fun h0 ↦ hm (by rw [hm₁, h0, mul_zero])
        have h2nu : ¬ IsUnit (2 : A1Ring) := by
          intro hu
          obtain ⟨a, ha, heq⟩ := Polynomial.isUnit_iff.mp hu
          have hcoeff := congrArg (fun p : A1Ring ↦ p.coeff 0) heq
          simp only [Polynomial.coeff_C_zero, Polynomial.coeff_ofNat_zero] at hcoeff
          rw [hcoeff] at ha
          rcases Int.isUnit_iff.mp ha with h | h <;> omega
        have heven1 : ∀ q : A1Ring, Prime q → ¬ (2 : A1Ring) ∣ q →
            ∀ (k : ℕ) (d : A1Ring), m₁ = q ^ k * d → ¬ q ∣ d → Even k := by
          intro q hq h2q k d hkd hqd
          refine heven q hq h2q k (2 * d) (by rw [hm₁, hkd]; ring) ?_
          intro hq2d
          rcases hq.dvd_or_dvd hq2d with hq2 | hqd'
          · have h2p : Prime (2 : A1Ring) := prime_two_A1
            have hq_ass : Associated q 2 := hq.irreducible.associated_of_dvd h2p.irreducible hq2
            exact h2q hq_ass.symm.dvd
          · exact hqd hqd'
        by_cases h2m₁ : (2 : A1Ring) ∣ m₁
        · obtain ⟨m₂, hm₂⟩ := h2m₁
          have hm₂_ne : m₂ ≠ 0 := fun h0 ↦ hm₁_ne (by rw [hm₂, h0, mul_zero])
          have h4nu : ¬ IsUnit ((2 : A1Ring) * 2) := fun hu ↦ h2nu (isUnit_of_mul_isUnit_left hu)
          have hcard2 : (UniqueFactorizationMonoid.factors m₂).card ≤ n :=
            hcard_drop (by norm_num) hm₂_ne h4nu (by rw [hm₁, hm₂]; ring)
          have heven2 : ∀ q : A1Ring, Prime q → ¬ (2 : A1Ring) ∣ q →
              ∀ (k : ℕ) (d : A1Ring), m₂ = q ^ k * d → ¬ q ∣ d → Even k := by
            intro q hq h2q k d hkd hqd
            refine heven1 q hq h2q k (2 * d) (by rw [hm₂, hkd]; ring) ?_
            intro hq2d
            rcases hq.dvd_or_dvd hq2d with hq2 | hqd'
            · have h2p : Prime (2 : A1Ring) := prime_two_A1
              exact h2q (hq.irreducible.associated_of_dvd h2p.irreducible hq2).symm.dvd
            · exact hqd hqd'
          obtain ⟨c, d, hd0, hc, hm₂_eq⟩ := ih m₂ hm₂_ne hcard2 heven2
          exact ⟨c, 2 * d, mul_ne_zero (by norm_num) hd0, hc, by rw [hm₁, hm₂, hm₂_eq]; ring⟩
        · have hcard1 : (UniqueFactorizationMonoid.factors m₁).card ≤ n :=
            hcard_drop (by norm_num) hm₁_ne h2nu hm₁
          obtain ⟨c, d, hd0, hc, hm₁_eq⟩ := ih m₁ hm₁_ne hcard1 heven1
          rcases hc with rfl | rfl | rfl | rfl
          · exact ⟨2, d, hd0, Or.inr (Or.inr (Or.inl rfl)), by rw [hm₁, hm₁_eq]; ring⟩
          · exact ⟨-2, d, hd0, Or.inr (Or.inr (Or.inr rfl)), by rw [hm₁, hm₁_eq]; ring⟩
          · exfalso; exact h2m₁ ⟨d ^ 2, hm₁_eq⟩
          · exfalso; exact h2m₁ ⟨-(d ^ 2), by rw [hm₁_eq]; ring⟩
      · obtain ⟨m₁, hm₁⟩ := hπdvd
        have hm₁_ne : m₁ ≠ 0 := fun h0 ↦ hm (by rw [hm₁, h0, mul_zero])
        have hπdvd1 : π ∣ m₁ := by
          by_contra hnd
          have hodd := heven π hπ h2π 1 m₁ (by rw [pow_one]; exact hm₁) hnd
          exact Nat.not_even_one hodd
        obtain ⟨m₂, hm₂⟩ := hπdvd1
        have hm₂_ne : m₂ ≠ 0 := fun h0 ↦ hm₁_ne (by rw [hm₂, h0, mul_zero])
        have hπ2_nu : ¬ IsUnit (π ^ 2) := fun hu ↦
          hπ.not_isUnit ((isUnit_pow_iff (by norm_num : 2 ≠ 0)).mp hu)
        have hcard2 : (UniqueFactorizationMonoid.factors m₂).card ≤ n :=
          hcard_drop (pow_ne_zero 2 hπ.ne_zero) hm₂_ne hπ2_nu (by rw [hm₁, hm₂]; ring)
        have heven2 : ∀ q : A1Ring, Prime q → ¬ (2 : A1Ring) ∣ q →
            ∀ (k : ℕ) (d : A1Ring), m₂ = q ^ k * d → ¬ q ∣ d → Even k := by
          intro q hq h2q k d hkd hqd
          by_cases hqπ : q ∣ π
          · have hass : Associated q π := hq.irreducible.associated_of_dvd hπ.irreducible hqπ
            obtain ⟨u, rfl⟩ := hass
            have hq2 : Even (k + 2) :=
              heven q hq h2q (k + 2) ((u : A1Ring) ^ 2 * d)
                (by rw [hm₁, hm₂, hkd, pow_add]; ring)
                (fun hdvd ↦ hqd ((hq.dvd_or_dvd hdvd).resolve_left
                  (fun hqu ↦ hq.not_isUnit (isUnit_of_dvd_unit hqu (u ^ 2).isUnit))))
            rcases hq2 with ⟨t, ht⟩
            exact ⟨t - 1, by omega⟩
          · refine heven q hq h2q k (π ^ 2 * d) (by rw [hm₁, hm₂, hkd]; ring) ?_
            intro hqπd
            rcases hq.dvd_or_dvd hqπd with hqπ2 | hqd'
            · exact hqπ (hq.dvd_of_dvd_pow hqπ2)
            · exact hqd hqd'
        obtain ⟨c, d, hd0, hc, hm₂_eq⟩ := ih m₂ hm₂_ne hcard2 heven2
        exact ⟨c, π * d, mul_ne_zero hπ.ne_zero hd0, hc, by rw [hm₁, hm₂, hm₂_eq]; ring⟩

/-- Construct a prime point in `Spec (AwayRing f)` from a prime `π : A1Ring` not dividing `f`. -/
private lemma exists_away_prime (f π : A1Ring) (hπ : Prime π) (hnd : ¬ π ∣ f) :
    ∃ x : Spec (.of (AwayRing f)),
      Ideal.comap (algebraMap A1Ring (AwayRing f)) x.asIdeal = Ideal.span {π} := by
  let 𝔭 : Ideal A1Ring := Ideal.span {π}
  have _ : 𝔭.IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  have hdisj : Disjoint (Submonoid.powers f : Set A1Ring) (𝔭 : Set A1Ring) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hmem
    exact hnd (hπ.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hmem))
  let q : Ideal (AwayRing f) := Ideal.map (algebraMap A1Ring (AwayRing f)) 𝔭
  have hqPrime : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.powers f) (AwayRing f) 𝔭 inferInstance hdisj
  refine ⟨⟨q, hqPrime⟩, ?_⟩
  exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) (AwayRing f)
    inferInstance hdisj

/-- Combined unramifiedness + local DVR extraction at any prime `π ∤ f`. -/
private lemma chiAway_unramified_dvr (f : A1Ring) (hf : f ≠ 0)
    (ξ : F2.H' 1 (awayEtale f)) (π : A1Ring) (hπ : Prime π) (hnd : ¬ π ∣ f) :
    ∃ (B : Type) (_ : CommRing B) (fB : A1Ring →+* B) (D : LocalDVRData π B fB),
      ∀ σ : Gal1, (∀ x ∈ D.L, σ x = x) → chiAway f hf ξ (Additive.ofMul σ) = 0 := by
  obtain ⟨x, hx⟩ := exists_away_prime f π hπ hnd
  obtain ⟨Bcat, u, hEtU, y, huy, hunram⟩ := chiAway_unramified f hf ξ x
  let fU : AwayRing f →+* Bcat := (Scheme.Spec.preimage u).unop.hom
  have hu_eq : Spec.map (CommRingCat.ofHom fU) = u := Scheme.Spec.map_preimage u
  let fB : A1Ring →+* Bcat := fU.comp (algebraMap A1Ring (AwayRing f))
  have hfB_Et : fB.Etale := by
    have hcomp : Spec.map (CommRingCat.ofHom fB) = u ≫ awayToA1 f := by
      have h1 : CommRingCat.ofHom fB =
          CommRingCat.ofHom (algebraMap A1Ring (AwayRing f)) ≫ CommRingCat.ofHom fU := rfl
      rw [h1, Spec.map_comp, hu_eq]; rfl
    have hEtComp : Etale (Spec.map (CommRingCat.ofHom fB)) := by
      rw [hcomp]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp hEtComp
  have hcomap_y : Ideal.comap fB y.asIdeal = Ideal.span {π} := by
    rw [← Ideal.comap_comap]
    have hyx : Ideal.comap fU y.asIdeal = x.asIdeal := by
      have h1 : (Spec.map (CommRingCat.ofHom fU) y).asIdeal = x.asIdeal := by
        rw [hu_eq, huy]
      exact h1
    rw [hyx, hx]
  have _ : y.asIdeal.IsPrime := y.isPrime
  obtain ⟨D⟩ := etale_local_dvr π hπ Bcat fB hfB_Et y.asIdeal hcomap_y
  have hjU : Spec.map (CommRingCat.ofHom D.jB) ≫ u = (genAwayPt f hf).left := by
    rw [← hu_eq, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (D.jB.comp fU)) =
      Spec.map (CommRingCat.ofHom (genAwayRingHom f hf))
    congr 1
    apply CommRingCat.hom_ext
    exact IsLocalization.ringHom_ext (M := Submonoid.powers f)
      (j := D.jB.comp fU) (k := genAwayRingHom f hf)
      (D.jB_comp.trans (genAwayRingHom_comp f hf).symm)
  refine ⟨Bcat, inferInstance, fB, D, fun σ hσ ↦ ?_⟩
  exact hunram D.jB hjU σ (fun b ↦ hσ (D.jB b) (D.jB_mem b))

/-- Sequence of polynomials `g_k = 1 + 2 * t^(k+1)` in `ℤ[t]`. -/
def gSeq (k : ℕ) : A1Ring := 1 + 2 * Polynomial.X ^ (k + 1)

private lemma two_add_gSeq_eq_one (k : ℕ) : ∃ q : A1Ring, 2 * q + gSeq k = 1 :=
  ⟨-Polynomial.X ^ (k + 1), by dsimp only [gSeq]; ring⟩

private lemma gSeq_ne_zero (k : ℕ) : gSeq k ≠ 0 := by
  intro h
  have hc := congrArg (fun p : A1Ring ↦ p.coeff 0) h
  simp [gSeq] at hc

private lemma not_two_dvd_gSeq (k : ℕ) : ¬ (2 : A1Ring) ∣ gSeq k := by
  intro ⟨q, hq⟩
  have hc := congrArg (fun p : A1Ring ↦ p.coeff 0) hq
  simp [gSeq, Polynomial.coeff_ofNat_mul] at hc
  omega

/-- Family of Mayer-Vietoris classes `δ_k(α_k) ∈ F2.H' 2 topEtale`. -/
def mvDoubleClass (k : ℕ) : F2.H' 2 topEtale :=
  (mvSq (gSeq k) (two_add_gSeq_eq_one k)).δ F2 1 2 rfl (doubleExtClass (gSeq k) (gSeq k) dvd_rfl)

/-- Every `y0 ∈ H¹_et(Spec ℤ[t, 1/2], ℤ/2ℤ)` has Kummer character `kummerCharK c` for some
`c ∈ {1, -1, 2, -2}`. -/
private lemma chiAway_two_eq_kummer_const (y0 : F2.H' 1 (awayEtale 2)) :
    ∃ (c : A1Ring) (hcK : algebraMap A1Ring K1 c ≠ 0),
      (c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2) ∧
      chiAway 2 (by norm_num) y0 = kummerCharK (algebraMap A1Ring K1 c) hcK := by
  have h20 : (2 : A1Ring) ≠ 0 := by norm_num
  have hXprime : Prime (Polynomial.X : A1Ring) := Polynomial.prime_X
  have hXnd2 : ¬ (Polynomial.X : A1Ring) ∣ (2 : A1Ring) := by
    intro ⟨q, hq⟩
    have hc := congrArg (fun p : A1Ring ↦ p.coeff 0) hq
    simp at hc
  obtain ⟨_, _, _, DX, hvanX⟩ := chiAway_unramified_dvr 2 h20 y0 Polynomial.X hXprime hXnd2
  have _ : FiniteDimensional K1 DX.L := DX.finL
  obtain ⟨u0, hu0, hchi_y0⟩ := dedekind_kummer_extract (chiAway 2 h20 y0) DX.L hvanX
  obtain ⟨⟨a0, ⟨b0, hb0⟩⟩, hu0_eq⟩ := IsLocalization.surj (nonZeroDivisors A1Ring) u0
  have hb0_ne : b0 ≠ 0 := nonZeroDivisors.ne_zero hb0
  have hbK : algebraMap A1Ring K1 b0 ≠ 0 := fun h ↦
    hb0_ne ((map_eq_zero_iff (algebraMap A1Ring K1) (IsFractionRing.injective A1Ring K1)).mp h)
  have ha0_ne : a0 ≠ 0 := fun h0 ↦ hu0 <| by
    have h1 : u0 * algebraMap A1Ring K1 b0 = 0 := by rw [hu0_eq, h0, map_zero]
    exact (mul_eq_zero.mp h1).resolve_right hbK
  have hu0_div : u0 = algebraMap A1Ring K1 a0 / algebraMap A1Ring K1 b0 :=
    eq_div_of_mul_eq hbK hu0_eq
  let m0 : A1Ring := a0 * b0
  have hm0_ne : m0 ≠ 0 := mul_ne_zero ha0_ne hb0_ne
  have hm0_div : algebraMap A1Ring K1 m0 / algebraMap A1Ring K1 (1 : A1Ring) =
      u0 * (algebraMap A1Ring K1 b0) ^ 2 := by
    rw [map_one, div_one, hu0_div, map_mul, div_mul_eq_mul_div, sq, ← mul_assoc,
      mul_div_cancel_right₀ _ hbK]
  have hm0_even : ∀ π : A1Ring, Prime π → ¬ (2 : A1Ring) ∣ π →
      ∀ (r : ℕ) (d : A1Ring), m0 = π ^ r * d → ¬ π ∣ d → Even r := by
    intro π hπ h2π r d hm0_fac hπd
    have hπnd2 : ¬ π ∣ (2 : A1Ring) := by
      intro h
      exact h2π (hπ.irreducible.associated_of_dvd prime_two_A1.irreducible h).symm.dvd
    obtain ⟨_, _, _, Dπ, hvanπ⟩ := chiAway_unramified_dvr 2 h20 y0 π hπ hπnd2
    have _ : FiniteDimensional K1 Dπ.L := Dπ.finL
    rw [hchi_y0] at hvanπ
    obtain ⟨rt, hrtL, hrtSq⟩ := kummerCharK_vanish_imp_sq hu0 Dπ.L hvanπ
    have hrtm0 : (rt * algebraMap K1 Omega1 (algebraMap A1Ring K1 b0)) ^ 2 =
        algebraMap K1 Omega1 (algebraMap A1Ring K1 m0 / algebraMap A1Ring K1 (1 : A1Ring)) := by
      rw [mul_pow, hrtSq, ← map_pow, ← map_mul, hm0_div]
    have hmem_m0 : rt * algebraMap K1 Omega1 (algebraMap A1Ring K1 b0) ∈ Dπ.L :=
      mul_mem hrtL (IntermediateField.algebraMap_mem Dπ.L _)
    obtain ⟨x, y, hx, hy, hsq⟩ := Dπ.sq_transfer m0 1 hm0_ne one_ne_zero ⟨_, hmem_m0, hrtm0⟩
    have hev := Dπ.even_val_of_sq hm0_fac (show (1 : A1Ring) = π ^ 0 * 1 by simp) hπd
      (fun h ↦ hπ.not_isUnit (isUnit_of_dvd_one h)) hx hy hsq
    simpa only [add_zero] using hev
  obtain ⟨c, d0, hd0_ne, hc, hm0_eq⟩ :=
    ufd_even_parity_poly (UniqueFactorizationMonoid.factors m0).card m0 hm0_ne le_rfl hm0_even
  have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  have hcK_ne : algebraMap A1Ring K1 c ≠ 0 := fun h ↦
    hc_ne ((map_eq_zero_iff (algebraMap A1Ring K1) (IsFractionRing.injective A1Ring K1)).mp h)
  have hd0K : algebraMap A1Ring K1 d0 ≠ 0 := fun h ↦
    hd0_ne ((map_eq_zero_iff (algebraMap A1Ring K1) (IsFractionRing.injective A1Ring K1)).mp h)
  refine ⟨c, hcK_ne, hc, ?_⟩
  rw [hchi_y0]
  have hu0_c : u0 = algebraMap A1Ring K1 c *
      (algebraMap A1Ring K1 d0 / algebraMap A1Ring K1 b0) ^ 2 := by
    have h1 : u0 * (algebraMap A1Ring K1 b0) ^ 2 =
        algebraMap A1Ring K1 c * (algebraMap A1Ring K1 d0) ^ 2 := by
      rw [← hm0_div, map_one, div_one, hm0_eq, map_mul, map_pow]
    rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hbK)]
    exact h1
  have hw_ne : algebraMap A1Ring K1 d0 / algebraMap A1Ring K1 b0 ≠ 0 := div_ne_zero hd0K hbK
  have hmul := kummerCharK_mul hcK_ne (pow_ne_zero 2 hw_ne)
  rw [kummerCharK_sq hw_ne, add_zero] at hmul
  convert hmul using 2

/-- Mayer-Vietoris relation: if `mvDoubleClass k = mvDoubleClass m`, then there exist
`c ∈ {1, -1, 2, -2}` and `y1 ∈ H¹_et(Spec ℤ[t, 1/(g_k g_m)], ℤ/2ℤ)` with
`χ(y1) = kummerCharK (c * g_k * g_m)`. -/
private lemma mv_relation_imp_kummer_prod {k m : ℕ} (heq : mvDoubleClass k = mvDoubleClass m) :
    ∃ (c : A1Ring) (y1 : F2.H' 1 (awayEtale (gSeq k * gSeq m)))
      (hcgK : algebraMap A1Ring K1 (c * (gSeq k * gSeq m)) ≠ 0),
      (c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2) ∧
      chiAway (gSeq k * gSeq m) (mul_ne_zero (gSeq_ne_zero k) (gSeq_ne_zero m)) y1 =
        kummerCharK (algebraMap A1Ring K1 (c * (gSeq k * gSeq m))) hcgK := by
  let gk := gSeq k
  let gm := gSeq m
  let g := gk * gm
  have hcopk : ∃ q : A1Ring, 2 * q + gk = 1 := two_add_gSeq_eq_one k
  have hcopm : ∃ q : A1Ring, 2 * q + gm = 1 := two_add_gSeq_eq_one m
  have hcop : ∃ q : A1Ring, 2 * q + g = 1 :=
    ⟨-Polynomial.X ^ (k + 1) - Polynomial.X ^ (m + 1) -
      2 * Polynomial.X ^ (k + 1) * Polynomial.X ^ (m + 1), by
      dsimp only [g, gk, gm, gSeq]; ring⟩
  have hgk0 : gk ≠ 0 := gSeq_ne_zero k
  have hgm0 : gm ≠ 0 := gSeq_ne_zero m
  have hg0 : g ≠ 0 := mul_ne_zero hgk0 hgm0
  have h20 : (2 : A1Ring) ≠ 0 := by norm_num
  have h2g0 : 2 * g ≠ 0 := mul_ne_zero h20 hg0
  have h2gk0 : 2 * gk ≠ 0 := mul_ne_zero h20 hgk0
  have h2gm0 : 2 * gm ≠ 0 := mul_ne_zero h20 hgm0
  let αk : F2.H' 1 (awayEtale (2 * gk)) := doubleExtClass gk gk dvd_rfl
  let αm : F2.H' 1 (awayEtale (2 * gm)) := doubleExtClass gm gm dvd_rfl
  let αk' : F2.H' 1 (awayEtale (2 * g)) :=
    (F2.cohomologyPresheaf 1).map (awayIncl (mul_dvd_mul_left 2 (dvd_mul_right gk gm))).op αk
  let αm' : F2.H' 1 (awayEtale (2 * g)) :=
    (F2.cohomologyPresheaf 1).map (awayIncl (mul_dvd_mul_left 2 (dvd_mul_left gm gk))).op αm
  have hδk : (mvSq g hcop).δ F2 1 2 rfl αk' = mvDoubleClass k :=
    mvSq_delta_naturality hcopk hcop (dvd_mul_right gk gm) αk
  have hδm : (mvSq g hcop).δ F2 1 2 rfl αm' = mvDoubleClass m :=
    mvSq_delta_naturality hcopm hcop (dvd_mul_left gm gk) αm
  have hδ0 : (mvSq g hcop).δ F2 1 2 rfl (αk' - αm') = 0 :=
    (map_sub ((mvSq g hcop).δ F2 1 2 rfl).hom
      (αk' : F2.H' 1 (mvSq g hcop).X₁) (αm' : F2.H' 1 (mvSq g hcop).X₁)).trans
      ((congrArg₂ (· - ·) hδk hδm).trans (sub_eq_zero.mpr heq))
  have hex1 := ((mvSq g hcop).sequence_exact F2 1 2 rfl).exact 1 (by omega)
  obtain ⟨z, hz⟩ := (ShortComplex.ab_exact_iff _).mp hex1 (αk' - αm') hδ0
  obtain ⟨⟨y0, y1⟩, rfl⟩ :=
    (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.symm.surjective z
  have hy : (F2.cohomologyPresheaf 1).map (awayIncl (dvd_mul_right 2 g)).op y0 -
      (F2.cohomologyPresheaf 1).map (awayIncl (dvd_mul_left g 2)).op y1 = αk' - αm' := by
    have hfb := (mvSq g hcop).fromBiprod_biprodIsoProd_inv_apply (F := F2) (n := 1) y0 y1
    exact hfb.symm.trans hz
  have hchi_eq := congrArg (chiAway (2 * g) h2g0) hy
  rw [chiAway_sub, chiAway_sub,
    chiAway_res (dvd_mul_right 2 g) h20 h2g0 y0,
    chiAway_res (dvd_mul_left g 2) hg0 h2g0 y1,
    chiAway_res (mul_dvd_mul_left 2 (dvd_mul_right gk gm)) h2gk0 h2g0 αk,
    chiAway_res (mul_dvd_mul_left 2 (dvd_mul_left gm gk)) h2gm0 h2g0 αm,
    chiAway_doubleExtClass gk gk dvd_rfl h2gk0,
    chiAway_doubleExtClass gm gm dvd_rfl h2gm0] at hchi_eq
  obtain ⟨c, hcK_ne, hc, hchi_y0_c⟩ := chiAway_two_eq_kummer_const y0
  have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  have hgkK_ne : algebraMap A1Ring K1 gk ≠ 0 := fun h ↦
    hgk0 ((map_eq_zero_iff (algebraMap A1Ring K1) (IsFractionRing.injective A1Ring K1)).mp h)
  have hgmK_ne : algebraMap A1Ring K1 gm ≠ 0 := fun h ↦
    hgm0 ((map_eq_zero_iff (algebraMap A1Ring K1) (IsFractionRing.injective A1Ring K1)).mp h)
  have hcg0 : c * g ≠ 0 := mul_ne_zero hc_ne hg0
  have hcgK_ne : algebraMap A1Ring K1 (c * g) ≠ 0 := fun h ↦
    hcg0 ((map_eq_zero_iff (algebraMap A1Ring K1) (IsFractionRing.injective A1Ring K1)).mp h)
  refine ⟨c, y1, hcgK_ne, hc, ?_⟩
  have hsub_eq : chiAway g hg0 y1 =
      chiAway 2 h20 y0 + kummerCharK (algebraMap A1Ring K1 gk) hgkK_ne +
        kummerCharK (algebraMap A1Ring K1 gm) hgmK_ne := by
    apply AddMonoidHom.ext; intro σ
    have hσ := congrFun (congrArg DFunLike.coe hchi_eq) σ
    change chiAway 2 h20 y0 σ - chiAway g hg0 y1 σ =
      kummerCharK (algebraMap A1Ring K1 gk) hgkK_ne σ -
        kummerCharK (algebraMap A1Ring K1 gm) hgmK_ne σ at hσ
    have h2z : ∀ z : ZMod 2, -z = z := by decide
    change chiAway g hg0 y1 σ =
      chiAway 2 h20 y0 σ + kummerCharK (algebraMap A1Ring K1 gk) hgkK_ne σ +
        kummerCharK (algebraMap A1Ring K1 gm) hgmK_ne σ
    have h1 : chiAway g hg0 y1 σ =
        chiAway 2 h20 y0 σ - (kummerCharK (algebraMap A1Ring K1 gk) hgkK_ne σ -
          kummerCharK (algebraMap A1Ring K1 gm) hgmK_ne σ) := by linear_combination -hσ
    rw [h1, sub_eq_add_neg, sub_eq_add_neg, h2z, h2z, add_assoc]
  rw [hsub_eq, hchi_y0_c, add_assoc, ← kummerCharK_mul hgkK_ne hgmK_ne,
    ← kummerCharK_mul hcK_ne (mul_ne_zero hgkK_ne hgmK_ne)]
  congr 1
  simp only [map_mul]
  rfl

/-- Mod-4 contradiction at prime `π = 2`: for `k < m` and `c ∈ {1, -1, 2, -2}`, the Kummer
character `kummerCharK (c * g_k * g_m)` cannot come from `H¹_et(Spec ℤ[t, 1/(g_k g_m)], ℤ/2ℤ)`. -/
private lemma not_unramified_two_kummer_prod {k m : ℕ} (hkm : k < m) (c : A1Ring)
    (hc : c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2)
    (y1 : F2.H' 1 (awayEtale (gSeq k * gSeq m)))
    (hcgK_ne : algebraMap A1Ring K1 (c * (gSeq k * gSeq m)) ≠ 0)
    (hchi_y1 : chiAway (gSeq k * gSeq m) (mul_ne_zero (gSeq_ne_zero k) (gSeq_ne_zero m)) y1 =
      kummerCharK (algebraMap A1Ring K1 (c * (gSeq k * gSeq m))) hcgK_ne) : False := by
  let gk := gSeq k
  let gm := gSeq m
  let g := gk * gm
  have hg0 : g ≠ 0 := mul_ne_zero (gSeq_ne_zero k) (gSeq_ne_zero m)
  have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  have hcg0 : c * g ≠ 0 := mul_ne_zero hc_ne hg0
  have h2p : Prime (2 : A1Ring) := prime_two_A1
  have h2ndg : ¬ (2 : A1Ring) ∣ g := fun h ↦
    (h2p.dvd_or_dvd h).elim (not_two_dvd_gSeq k) (not_two_dvd_gSeq m)
  obtain ⟨_, _, _, D2, hvan2⟩ := chiAway_unramified_dvr g hg0 y1 2 h2p h2ndg
  have _ : FiniteDimensional K1 D2.L := D2.finL
  rw [hchi_y1] at hvan2
  obtain ⟨r2, hr2L, hr2Sq⟩ := kummerCharK_vanish_imp_sq hcgK_ne D2.L hvan2
  have hr2_div : r2 ^ 2 =
      algebraMap K1 Omega1 (algebraMap A1Ring K1 (c * g) / algebraMap A1Ring K1 (1 : A1Ring)) := by
    rw [map_one, div_one]; exact hr2Sq
  obtain ⟨x2, y2, hx2, hy2, hsq2⟩ := D2.sq_transfer (c * g) 1 hcg0 one_ne_zero ⟨r2, hr2L, hr2_div⟩
  rcases hc with rfl | rfl | rfl | rfl
  · have hfac : (1 : A1Ring) * g =
        1 + 2 * (Polynomial.X ^ (k + 1) + Polynomial.X ^ (m + 1) +
          2 * Polynomial.X ^ (k + 1 + (m + 1))) := by
      dsimp only [g, gk, gm, gSeq]
      rw [pow_add]; ring
    have hdvd := D2.dvd_two_of_sq_one_add_two hfac hx2 hy2 hsq2
    obtain ⟨q, hq⟩ := hdvd
    have hc_k := congrArg (fun p : A1Ring ↦ p.coeff (k + 1)) hq
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] at hc_k
    have hne1 : k + 1 ≠ m + 1 := by omega
    have hne2 : k + 1 ≠ k + 1 + (m + 1) := by omega
    rw [if_true, if_neg hne1, if_neg hne2] at hc_k
    omega
  · have hfac : (-1 : A1Ring) * g =
        1 + 2 * (-1 - Polynomial.X ^ (k + 1) - Polynomial.X ^ (m + 1) -
          2 * Polynomial.X ^ (k + 1 + (m + 1))) := by
      dsimp only [g, gk, gm, gSeq]
      rw [pow_add]; ring
    have hdvd := D2.dvd_two_of_sq_one_add_two hfac hx2 hy2 hsq2
    obtain ⟨q, hq⟩ := hdvd
    have hc0 := congrArg (fun p : A1Ring ↦ p.coeff 0) hq
    simp only [Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_one_zero,
      Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] at hc0
    have hne1 : 0 ≠ k + 1 := by omega
    have hne2 : 0 ≠ m + 1 := by omega
    have hne3 : 0 ≠ k + 1 + (m + 1) := by omega
    rw [if_neg hne1, if_neg hne2, if_neg hne3] at hc0
    omega
  · have hev := D2.even_val_of_sq (show (2 : A1Ring) * g = 2 ^ 1 * g by rw [pow_one])
      (show (1 : A1Ring) = 2 ^ 0 * 1 by simp) h2ndg
      (fun h ↦ h2p.not_isUnit (isUnit_of_dvd_one h)) hx2 hy2 hsq2
    exact Nat.not_even_one (by simpa only [add_zero] using hev)
  · have h2ndng : ¬ (2 : A1Ring) ∣ (-g) := fun h ↦ h2ndg (dvd_neg.mp h)
    have hev := D2.even_val_of_sq (show (-2 : A1Ring) * g = 2 ^ 1 * (-g) by rw [pow_one]; ring)
      (show (1 : A1Ring) = 2 ^ 0 * 1 by simp) h2ndng
      (fun h ↦ h2p.not_isUnit (isUnit_of_dvd_one h)) hx2 hy2 hsq2
    exact Nat.not_even_one (by simpa only [add_zero] using hev)

private lemma mvDoubleClass_injective : Function.Injective mvDoubleClass := by
  intro k m hkm
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · obtain ⟨c, y1, hcgK, hc, hy1⟩ := mv_relation_imp_kummer_prod hkm
    exact absurd (not_unramified_two_kummer_prod hlt c hc y1 hcgK hy1) id
  · rfl
  · obtain ⟨c, y1, hcgK, hc, hy1⟩ := mv_relation_imp_kummer_prod hkm.symm
    exact absurd (not_unramified_two_kummer_prod hgt c hc y1 hcgK hy1) id

/-- `H²_et(𝔸¹_ℤ, ℤ/2ℤ)` is infinite. -/
private lemma not_finite_etaleCohomology_a1_zmod2 :
    ¬ Finite (EtaleCohomology A1Scheme (AddCommGrpCat.of (ZMod 2)) 2) := by
  intro hfin
  have hfinH' : Finite (F2.H' 2 topEtale) := finite_H'_top_of_finite_H hfin
  have hfinNat : Finite ℕ := Finite.of_injective mvDoubleClass mvDoubleClass_injective
  exact not_finite ℕ

/-- Disproof of MO 284354: `𝔸¹_ℤ` is an arithmetic scheme with infinite `H²_et(𝔸¹_ℤ, ℤ/2ℤ)`. -/
theorem disproof_mo_284354 :
    ¬ (∀ (X : Scheme.{0}), IsArithmeticScheme X →
        ∀ (n : ℕ), 0 < n → Finite (EtaleCohomology X (AddCommGrpCat.of (ZMod n)) 2)) := by
  intro h
  exact not_finite_etaleCohomology_a1_zmod2 (h A1Scheme isArithmeticScheme_a1 2 (by norm_num))

end

end OMA.Disproof_mo_284354

/-- Disproof of MO 284354: `Spec ℤ[X]` is an arithmetic scheme with infinite
`H^2_et(Spec ℤ[X], ℤ/2ℤ)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284354.main) :=
  OMA.Disproof_mo_284354.disproof_mo_284354
