import Mathlib

open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical

namespace OMA.S_mo_319546

noncomputable abbrev basePt : Scheme.{0} :=
  Spec (.of ℂ)

noncomputable abbrev dualBase : Scheme.{0} :=
  Spec (.of (DualNumber ℂ))

noncomputable def dualToBase : dualBase ⟶ basePt :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)))

noncomputable def closedPoint : basePt ⟶ dualBase :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ))

noncomputable abbrev projGrading (n : ℕ) :
    ℕ → Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

noncomputable abbrev projSpace (n : ℕ) : Scheme.{0} :=
  letI : GradedAlgebra (projGrading n) := MvPolynomial.gradedAlgebra
  Proj (projGrading n)

noncomputable def projZeroToC (n : ℕ) : ℂ →+* ↥(projGrading n 0) :=
  letI : GradedAlgebra (projGrading n) := MvPolynomial.gradedAlgebra
  algebraMap ℂ ↥(projGrading n 0)

noncomputable def projToBase (n : ℕ) : projSpace n ⟶ basePt :=
  letI : GradedAlgebra (projGrading n) := MvPolynomial.gradedAlgebra
  Proj.toSpecZero (projGrading n) ≫ Spec.map (CommRingCat.ofHom (projZeroToC n))

noncomputable def projCoordOpen (n : ℕ) (k : Fin (n + 1)) : (projSpace n).Opens :=
  letI : GradedAlgebra (projGrading n) := MvPolynomial.gradedAlgebra
  ProjectiveSpectrum.basicOpen (projGrading n) (MvPolynomial.X k)

noncomputable def hyperplaneRatioSection (n : ℕ) (k : Fin (n + 1)) :
    Γ(projSpace n, projCoordOpen n k) :=
  letI : GradedAlgebra (projGrading n) := MvPolynomial.gradedAlgebra
  Proj.awayToSection (projGrading n) (MvPolynomial.X k)
    (HomogeneousLocalization.mk
      ⟨1,
        ⟨MvPolynomial.X 0, MvPolynomial.isHomogeneous_X ℂ (0 : Fin (n + 1))⟩,
        ⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X ℂ k⟩,
        ⟨1, pow_one (MvPolynomial.X k)⟩⟩)

def IsProjectiveOverC {X : Scheme.{0}} (pX : X ⟶ basePt) : Prop :=
  ∃ (n : ℕ) (ι : X ⟶ projSpace n), IsClosedImmersion ι ∧ ι ≫ projToBase n = pX

def IsNormalScheme (X : Scheme.{0}) : Prop :=
  ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

def IsNormalComplexVariety {X : Scheme.{0}} (pX : X ⟶ basePt) : Prop :=
  IsIntegral X ∧ IsNormalScheme X ∧ IsLocallyNoetherian X ∧
    IsSeparated pX ∧ QuasiCompact pX ∧ LocallyOfFiniteType pX

def IsSmoothComplexVarietyOfDim (d : ℕ) {X : Scheme.{0}} (pX : X ⟶ basePt) : Prop :=
  IsNormalComplexVariety pX ∧ SmoothOfRelativeDimension d pX

def IsBirationalMorphism {X Y : Scheme.{0}} (μ : Y ⟶ X) : Prop :=
  ∃ (U : X.Opens) (V : Y.Opens) (e : V.toScheme ≅ U.toScheme),
    Nonempty ↥U ∧ Nonempty ↥V ∧ e.hom ≫ U.ι = V.ι ≫ μ

def IsPrimeWeilSubscheme {X D : Scheme.{0}} (iD : D ⟶ X) : Prop :=
  ∃ hD : IsIntegral D,
    letI : IsIntegral D := hD
    IsClosedImmersion iD ∧ Order.coheight (iD.base (genericPoint D)) = 1

noncomputable def primeDivisorWeil {X D : Scheme.{0}} (iD : D ⟶ X) (z : X) : ℤ :=
  if hD : IsIntegral D then
    letI : IsIntegral D := hD
    if z = iD.base (genericPoint D) ∧ Order.coheight z = 1 then 1 else 0
  else 0

structure CartierDivisorData (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] where
  Idx : Type
  openSet : Idx → X.Opens
  covers : ∀ x : X, ∃ i : Idx, x ∈ openSet i
  localEq : Idx → X.functionField
  localEq_ne_zero : ∀ i : Idx, localEq i ≠ 0
  transition_unit :
    ∀ (i j : Idx) (x : X), x ∈ openSet i → x ∈ openSet j →
      ∃ (W : X.Opens) (hx : x ∈ W),
        W ≤ openSet i ∧ W ≤ openSet j ∧
        ∃ u : Γ(X, W), IsUnit u ∧
          @Scheme.germToFunctionField X _ W ⟨⟨x, hx⟩⟩ u * localEq j = localEq i

noncomputable def CartierDivisorData.toWeil {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] (C : CartierDivisorData X) (z : X) : ℤ :=
  if Order.coheight z = 1 then X.ord (C.localEq (Classical.choose (C.covers z))) z else 0

def IsQCartierWeil (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
    (Δ : X → ℚ) : Prop :=
  ∃ (m : ℕ) (C : CartierDivisorData X),
    0 < m ∧ ∀ z : X, (m : ℚ) * Δ z = (C.toWeil z : ℚ)

def IsQCartierDivisor {X D : Scheme.{0}} (iD : D ⟶ X) : Prop :=
  IsPrimeWeilSubscheme iD ∧
    ∃ (hX : IsIntegral X) (hN : IsLocallyNoetherian X),
      @IsQCartierWeil X hX hN (fun z => (primeDivisorWeil iD z : ℚ))

def IsPullbackOfHyperplane {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (pX : X ⟶ basePt) (n : ℕ) (ι : X ⟶ projSpace n) (H : CartierDivisorData X) : Prop :=
  IsClosedImmersion ι ∧ ι ≫ projToBase n = pX ∧
    Nonempty ↥(ι ⁻¹ᵁ projCoordOpen n 0) ∧
    ∀ (k : Fin (n + 1)) (x : X) (hx : x ∈ ι ⁻¹ᵁ projCoordOpen n k),
      ∃ (i : H.Idx) (W : X.Opens) (hxW : x ∈ W),
        W ≤ H.openSet i ∧ W ≤ ι ⁻¹ᵁ projCoordOpen n k ∧
        ∃ u : Γ(X, W), IsUnit u ∧
          @Scheme.germToFunctionField X _ W ⟨⟨x, hxW⟩⟩ u *
            @Scheme.germToFunctionField X _ (ι ⁻¹ᵁ projCoordOpen n k) ⟨⟨x, hx⟩⟩
              (ι.app (projCoordOpen n k) (hyperplaneRatioSection n k)) =
            H.localEq i

def IsVeryAmpleCartier {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (pX : X ⟶ basePt) (C : CartierDivisorData X) : Prop :=
  ∃ (n : ℕ) (ι : X ⟶ projSpace n) (H : CartierDivisorData X) (h : X.functionField),
    IsPullbackOfHyperplane pX n ι H ∧ h ≠ 0 ∧
      ∀ z : X, Order.coheight z = 1 → C.toWeil z = H.toWeil z + X.ord h z

def IsAmpleQWeil {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (pX : X ⟶ basePt) (Δ : X → ℚ) : Prop :=
  ∃ (m : ℕ) (C : CartierDivisorData X),
    0 < m ∧ (∀ z : X, (m : ℚ) * Δ z = (C.toWeil z : ℚ)) ∧ IsVeryAmpleCartier pX C

noncomputable def cToFunctionField {X : Scheme.{0}} [IsIntegral X]
    (pX : X ⟶ basePt) : ℂ →+* X.functionField :=
  (@Scheme.germToFunctionField X _ ⊤ ⟨⟨Classical.arbitrary X, trivial⟩⟩).hom.comp
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ pX.appTop).hom

def HasRationalFormOrd {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (pX : X ⟶ basePt) (d : ℕ) (c : X.functionField) (x : Fin d → X.functionField)
    (z : X) (k : ℤ) : Prop :=
  letI : Algebra ℂ X.functionField := (cToFunctionField pX).toAlgebra
  let extD : X.functionField → ExteriorAlgebra X.functionField Ω[X.functionField⁄ℂ] :=
    fun f => ExteriorAlgebra.ι X.functionField (KaehlerDifferential.D ℂ X.functionField f)
  let ω : ExteriorAlgebra X.functionField Ω[X.functionField⁄ℂ] :=
    c • (List.ofFn (fun i : Fin d => extD (x i))).prod
  let intForms : Submodule (X.presheaf.stalk z)
      (ExteriorAlgebra X.functionField Ω[X.functionField⁄ℂ]) :=
    Submodule.span (X.presheaf.stalk z)
      {η | ∃ r : Fin d → X.presheaf.stalk z,
        η = (List.ofFn (fun i : Fin d =>
          extD (algebraMap (X.presheaf.stalk z) X.functionField (r i)))).prod}
  ∃ a : X.functionField, a ≠ 0 ∧ X.ord a z = k ∧
    Submodule.span (X.presheaf.stalk z) {a⁻¹ • ω} = intForms

def IsNonzeroWedgeForm {X : Scheme.{0}} [IsIntegral X] (pX : X ⟶ basePt)
    (d : ℕ) (c : X.functionField) (x : Fin d → X.functionField) : Prop :=
  letI : Algebra ℂ X.functionField := (cToFunctionField pX).toAlgebra
  let extD : X.functionField → ExteriorAlgebra X.functionField Ω[X.functionField⁄ℂ] :=
    fun f => ExteriorAlgebra.ι X.functionField (KaehlerDifferential.D ℂ X.functionField f)
  c • (List.ofFn (fun i : Fin d => extD (x i))).prod ≠ 0

def IsCanonicalWeilDivisor {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (pX : X ⟶ basePt) (d : ℕ) (c : X.functionField) (x : Fin d → X.functionField)
    (K : X → ℤ) : Prop :=
  IsNonzeroWedgeForm pX d c x ∧
    (∀ z : X, Order.coheight z ≠ 1 → K z = 0) ∧
    (∀ z : X, Order.coheight z = 1 → HasRationalFormOrd pX d c x z (K z))

def IsFunctionFieldPullback {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) (φ : X.functionField →+* Y.functionField) : Prop :=
  ∀ (U : X.Opens) (V : Y.Opens) (hU : Nonempty ↥U) (hV : Nonempty ↥V)
    (e : V ≤ f ⁻¹ᵁ U) (s : Γ(X, U)),
    φ (@Scheme.germToFunctionField X _ U hU s) =
      @Scheme.germToFunctionField Y _ V hV (f.appLE U V e s)

def IsProperBirationalModel (d : ℕ) {X Y : Scheme.{0}} (pX : X ⟶ basePt)
    (pY : Y ⟶ basePt) (μ : Y ⟶ X) : Prop :=
  IsSmoothComplexVarietyOfDim d pY ∧ μ ≫ pX = pY ∧ IsProper μ ∧ IsBirationalMorphism μ

def HasExceptionalDiscrepanciesGtNegOne {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] (pX : X ⟶ basePt) (d : ℕ)
    (c : X.functionField) (x : Fin d → X.functionField)
    (m : ℕ) (C : CartierDivisorData X) : Prop :=
  ∀ (Y : Scheme.{0}) (pY : Y ⟶ basePt) (μ : Y ⟶ X),
    IsProperBirationalModel d pX pY μ →
    ∀ (hY : IsIntegral Y) (hNY : IsLocallyNoetherian Y),
      letI : IsIntegral Y := hY
      letI : IsLocallyNoetherian Y := hNY
      ∀ φ : X.functionField →+* Y.functionField,
        IsFunctionFieldPullback μ φ →
        ∀ (z : Y) (i : C.Idx),
          Order.coheight z = 1 → Order.coheight (μ.base z) ≠ 1 →
          μ.base z ∈ C.openSet i →
          ∀ kY : ℤ,
            HasRationalFormOrd pY d (φ c) (fun j => φ (x j)) z kY →
            (-1 : ℚ) < (kY : ℚ) - (Y.ord (φ (C.localEq i)) z : ℚ) / (m : ℚ)

def IsEffectiveQWeil (X : Scheme.{0}) (Δ : X → ℚ) : Prop :=
  (∀ z : X, 0 ≤ Δ z) ∧ (∀ z : X, Order.coheight z ≠ 1 → Δ z = 0) ∧
    Set.Finite {z : X | Δ z ≠ 0}

def IsPurelyLogTerminalPair {X D : Scheme.{0}} (pX : X ⟶ basePt) (iD : D ⟶ X) : Prop :=
  ∃ (hVar : IsNormalComplexVariety pX) (d : ℕ),
    letI : IsIntegral X := hVar.1
    letI : IsLocallyNoetherian X := hVar.2.2.1
    0 < d ∧ IsPrimeWeilSubscheme iD ∧
      ∃ (c : X.functionField) (x : Fin d → X.functionField) (K : X → ℤ)
        (m : ℕ) (C : CartierDivisorData X),
        IsCanonicalWeilDivisor pX d c x K ∧ 0 < m ∧
        (∀ z : X, (m : ℚ) * ((K z : ℚ) + (primeDivisorWeil iD z : ℚ)) = (C.toWeil z : ℚ)) ∧
        HasExceptionalDiscrepanciesGtNegOne pX d c x m C

def IsOfFanoType {D : Scheme.{0}} (pD : D ⟶ basePt) : Prop :=
  ∃ (hVar : IsNormalComplexVariety pD) (d : ℕ) (Δ : D → ℚ),
    letI : IsIntegral D := hVar.1
    letI : IsLocallyNoetherian D := hVar.2.2.1
    IsProjectiveOverC pD ∧ IsEffectiveQWeil D Δ ∧ (∀ z : D, Δ z < 1) ∧
      ∃ (c : D.functionField) (x : Fin d → D.functionField) (K : D → ℤ)
        (m : ℕ) (C : CartierDivisorData D),
        IsCanonicalWeilDivisor pD d c x K ∧ 0 < m ∧
        (∀ z : D, (m : ℚ) * ((K z : ℚ) + Δ z) = (C.toWeil z : ℚ)) ∧
        HasExceptionalDiscrepanciesGtNegOne pD d c x m C ∧
        IsAmpleQWeil pD (fun z => -((K z : ℚ) + Δ z))

structure FirstOrderPairDeformation {X D : Scheme.{0}}
    (pX : X ⟶ basePt) (iD : D ⟶ X) where
  totalX : Scheme.{0}
  totalD : Scheme.{0}
  projX : totalX ⟶ dualBase
  incD : totalD ⟶ totalX
  flatX : Flat projX
  sepX : IsSeparated projX
  closedD : IsClosedImmersion incD
  flatD : Flat (incD ≫ projX)
  embedX : X ⟶ totalX
  embedD : D ⟶ totalD
  cartX : IsPullback embedX pX projX closedPoint
  cartD : IsPullback embedD iD incD embedX

def IsIsotrivialAlongDivisor {X D : Scheme.{0}} (pX : X ⟶ basePt) (iD : D ⟶ X)
    (defm : FirstOrderPairDeformation pX iD) : Prop :=
  ∃ (trivD : Scheme.{0}) (prD : trivD ⟶ D) (prBase : trivD ⟶ dualBase)
    (e : defm.totalD ≅ trivD),
    IsPullback prD prBase (iD ≫ pX) dualToBase ∧
    e.hom ≫ prBase = defm.incD ≫ defm.projX

structure FirstOrderPairFamily {X D S : Scheme.{0}}
    (pX : X ⟶ basePt) (iD : D ⟶ X) (pS : S ⟶ basePt) where
  base : Scheme.{0}
  baseToS : base ⟶ S
  baseToDual : base ⟶ dualBase
  baseCart : IsPullback baseToS baseToDual pS dualToBase
  closedS : S ⟶ base
  closedS_toS : closedS ≫ baseToS = 𝟙 S
  closedS_toDual : closedS ≫ baseToDual = pS ≫ closedPoint
  trivX : Scheme.{0}
  trivXToX : trivX ⟶ X
  trivXToS : trivX ⟶ S
  trivXCart : IsPullback trivXToX trivXToS pX pS
  trivD : Scheme.{0}
  trivDToD : trivD ⟶ D
  trivDToS : trivD ⟶ S
  trivDCart : IsPullback trivDToD trivDToS (iD ≫ pX) pS
  trivInc : trivD ⟶ trivX
  trivInc_toX : trivInc ≫ trivXToX = trivDToD ≫ iD
  trivInc_toS : trivInc ≫ trivXToS = trivDToS
  totalX : Scheme.{0}
  totalD : Scheme.{0}
  projX : totalX ⟶ base
  incD : totalD ⟶ totalX
  flatX : Flat projX
  sepX : IsSeparated projX
  closedD : IsClosedImmersion incD
  flatD : Flat (incD ≫ projX)
  embedX : trivX ⟶ totalX
  embedD : trivD ⟶ totalD
  cartX : IsPullback embedX trivXToS projX closedS
  cartD : IsPullback embedD trivInc incD embedX

def IsFamilyFiberAtPoint {X D S : Scheme.{0}} {pX : X ⟶ basePt} {iD : D ⟶ X}
    {pS : S ⟶ basePt} (F : FirstOrderPairFamily pX iD pS) (s : basePt ⟶ S)
    (defm : FirstOrderPairDeformation pX iD) : Prop :=
  s ≫ pS = 𝟙 basePt ∧
    ∃ (sDual : dualBase ⟶ F.base) (sX : X ⟶ F.trivX) (sD : D ⟶ F.trivD)
      (fX : defm.totalX ⟶ F.totalX) (fD : defm.totalD ⟶ F.totalD),
      sDual ≫ F.baseToS = dualToBase ≫ s ∧
      sDual ≫ F.baseToDual = 𝟙 dualBase ∧
      sX ≫ F.trivXToX = 𝟙 X ∧
      sX ≫ F.trivXToS = pX ≫ s ∧
      sD ≫ F.trivDToD = 𝟙 D ∧
      sD ≫ F.trivDToS = (iD ≫ pX) ≫ s ∧
      IsPullback fX defm.projX F.projX sDual ∧
      IsPullback fD defm.incD F.incD fX ∧
      defm.embedX ≫ fX = sX ≫ F.embedX ∧
      defm.embedD ≫ fD = sD ≫ F.embedD

def HasFiniteTypeFirstOrderParamSpace {X D : Scheme.{0}}
    (pX : X ⟶ basePt) (iD : D ⟶ X) : Prop :=
  ∃ (S : Scheme.{0}) (pS : S ⟶ basePt) (F : FirstOrderPairFamily pX iD pS),
    QuasiCompact pS ∧ LocallyOfFiniteType pS ∧
    (∀ (s : basePt ⟶ S) (defm : FirstOrderPairDeformation pX iD),
      IsFamilyFiberAtPoint F s defm → IsIsotrivialAlongDivisor pX iD defm) ∧
    (∀ defm : FirstOrderPairDeformation pX iD,
      IsIsotrivialAlongDivisor pX iD defm →
      ∃ s : basePt ⟶ S, IsFamilyFiberAtPoint F s defm)

theorem main :
    ∀ (X D : Scheme.{0}) (pX : X ⟶ basePt) (iD : D ⟶ X),
      IsPurelyLogTerminalPair pX iD →
      IsProjectiveOverC (iD ≫ pX) →
      IsQCartierDivisor iD →
      IsOfFanoType (iD ≫ pX) →
      HasFiniteTypeFirstOrderParamSpace pX iD := by
  sorry

end OMA.S_mo_319546
