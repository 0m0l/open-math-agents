import Mathlib

/-!
# Derivative of the dual isogeny and pullback on H¹

MathOverflow question by Hank Scorpio.
https://mathoverflow.net/questions/410700

For an isogeny f from X to Y, the derivative at zero of the dual isogeny
from J_Y to J_X agrees with pullback on H¹ of the structure sheaves under
the canonical tangent identifications.

The first sentence specifying X and Y as elliptic curves over an algebraically
closed field is encoded by smooth, proper, geometrically integral group
schemes of relative dimension one over that field. An isogeny is a surjective
homomorphism of these group schemes. This allows inseparable isogenies and
imposes no restriction on the characteristic.

The question specifies Jacobians and invokes their universal property.
Here J_X is the open identity component of the scheme representing the
relative Picard functor of X. The zero section of X identifies relative
line-bundle classes with the kernel of restriction to that section, using
Zariski H¹ of the sheaf of units for line-bundle classes. The dual isogeny
is specified by pullback of these classes after base change.

The sentence beginning I already know supplies the canonical tangent
identification. Tangent vectors are maps from the spectrum of the dual
numbers reducing to the identity. In the Jacobian data the identification
is characterized on each curve separately by the class of the deformation.
This class is induced by the sheaf map a ↦ 1 + εa, as in Piotr Achinger’s
comment https://mathoverflow.net/questions/410700#comment1053869_410700 .
The differential itself is postcomposition on dual-number points.
The theorem equates the two actual composites on the tangent space of J_Y.

Numerical controls checked the split-units formula for every coefficient
over the prime fields of orders 2, 3 and 5. For identity, inversion and
squaring, the coefficients of ε agreed with multiplication by 1, −1 and 2,
respectively. Squaring gives zero ε coefficient in characteristic two.
For the relative Frobenius on y² + xy = x³ + 1 and y² + y = x³ over the
algebraic closure of the field of order 2, the coefficient of xyz in the
homogeneous cubic computes pullback on H¹. For the dual derivative, the
parameter t = x/y gives the coefficient of t² in t([2]P), since
[2] factors through Frobenius with parameter pullback t ↦ t².
The two computations gave 1 on the first curve and 0 on the second.

Not stated here: The relation between the two characterizations of the
Hasse invariant is motivation in the background paragraph.
-/

namespace OMA.S_mo_410700

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Opposite TopologicalSpace AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

universe u

noncomputable section

abbrev AbelianSheaf (X : TopCat.{u}) := X.Sheaf AddCommGrpCat.{u}

abbrev ConstantIntegers (X : TopCat.{u}) : AbelianSheaf X :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))

instance (X : TopCat.{u}) : HasExt.{u} (AbelianSheaf X) :=
  hasExt_of_enoughInjectives _

abbrev H1 {X : TopCat.{u}} (F : AbelianSheaf X) : Type u :=
  Ext.{u} (ConstantIntegers X) F 1

def constantPullback {X Y : TopCat.{u}} (f : X ⟶ Y) :
    ConstantIntegers X ≅ (TopCat.Sheaf.pullback AddCommGrpCat f).obj (ConstantIntegers Y) :=
  (((constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat
      (isTerminalTop : IsTerminal (⊤ : Opens Y))).comp
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat f)).leftAdjointUniq
      (constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat
        (isTerminalTop : IsTerminal (⊤ : Opens X)))).symm.app _

def pullH1 {X Y : TopCat.{u}} (f : X ⟶ Y) {F : AbelianSheaf Y} {G : AbelianSheaf X}
    (g : F ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat f).obj G) : H1 F →+ H1 G := by
  let L := TopCat.Sheaf.pullback AddCommGrpCat.{u} f
  letI : PreservesFiniteLimits L := by
    dsimp [L, TopCat.Sheaf.pullback]
    apply Functor.sheafPullbackConstruction.preservesFiniteLimits
  letI : L.Additive := L.additive_of_preserves_binary_products
  let φ := ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat f).homEquiv F G).symm g
  exact ((Ext.mk₀ (constantPullback f).hom).precomp G (zero_add 1)).comp
    (((Ext.mk₀ φ).postcomp (L.obj (ConstantIntegers Y)) (add_zero 1)).comp
      (L.mapExtAddHom (ConstantIntegers Y) F 1))

abbrev forgetToAdd : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

instance : PreservesLimits CommGrpCat.toAddCommGrp.{u} :=
  inferInstanceAs (PreservesLimits commGroupAddCommGroupEquivalence.functor)

abbrev unitsToAdd : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp

abbrev additiveStructureSheaf (X : Scheme.{u}) : AbelianSheaf X.carrier :=
  (sheafCompose (Opens.grothendieckTopology X.carrier) forgetToAdd.{u}).obj X.sheaf

abbrev unitsSheaf (X : Scheme.{u}) : AbelianSheaf X.carrier :=
  (sheafCompose (Opens.grothendieckTopology X.carrier) unitsToAdd.{u}).obj X.sheaf

abbrev Pic (X : Scheme.{u}) : Type u := H1 (unitsSheaf X)

def pullbackOnStructureH1 {X Y : Scheme.{u}} (f : X ⟶ Y) :
    H1 (additiveStructureSheaf Y) →+ H1 (additiveStructureSheaf X) :=
  pullH1 f.base (F := additiveStructureSheaf Y) (G := additiveStructureSheaf X)
    ⟨Functor.whiskerRight f.c forgetToAdd.{u}⟩

def pullbackOnPic {X Y : Scheme.{u}} (f : X ⟶ Y) : Pic Y →+ Pic X :=
  pullH1 f.base (F := unitsSheaf Y) (G := unitsSheaf X)
    ⟨Functor.whiskerRight f.c unitsToAdd.{u}⟩


abbrev FieldBase (k : Type u) [Field k] := Spec (CommRingCat.of k)

abbrev DualBase (k : Type u) [Field k] : Over (FieldBase k) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))

def reduction (k : Type u) [Field k] :
    (Over.mk (𝟙 (FieldBase k))) ⟶ DualBase k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) (by
    change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) = 𝟙 (FieldBase k)
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1)

abbrev BaseChange {S : Scheme.{u}} (X T : Over S) := pullback X.hom T.hom

def baseChangeMap {S : Scheme.{u}} {X Y T U : Over S} (f : X ⟶ Y) (g : T ⟶ U) :
    BaseChange X T ⟶ BaseChange Y U :=
  pullback.lift (pullback.fst X.hom T.hom ≫ f.left)
    (pullback.snd X.hom T.hom ≫ g.left) (by simp [Over.w, pullback.condition])

def baseChangedZero {S : Scheme.{u}} (X : Over S) [GrpObj X] (T : Over S) :
    T.left ⟶ BaseChange X T :=
  pullback.lift (T.hom ≫ η[X].left) (𝟙 T.left) (by simp)

abbrev RelativePic {S : Scheme.{u}} (X : Over S) [GrpObj X] (T : Over S) :=
  (pullbackOnPic (baseChangedZero X T)).ker

def infinitesimalUnit {R : Type u} [CommRing R] (e : R) (he : e * e = 0) :
    R →+ Additive Rˣ where
  toFun a := Additive.ofMul (Units.mkOfMulEqOne (1 + e * a) (1 - e * a) (by
    calc
      (1 + e * a) * (1 - e * a) = 1 - (e * e) * (a * a) := by ring
      _ = 1 := by rw [he, zero_mul, sub_zero]))
  map_zero' := by
    change Units.mkOfMulEqOne _ _ _ = (1 : Rˣ)
    ext
    simp
  map_add' a b := by
    change Units.mkOfMulEqOne _ _ _ = Units.mkOfMulEqOne _ _ _ * Units.mkOfMulEqOne _ _ _
    ext
    change 1 + e * (a + b) = (1 + e * a) * (1 + e * b)
    calc
      1 + e * (a + b) = (1 + e * a) * (1 + e * b) - (e * e) * (a * b) := by ring
      _ = _ := by rw [he, zero_mul, sub_zero]

def epsilonOn {k : Type u} [Field k] {W : Scheme.{u}} (q : W ⟶ (DualBase k).left)
    (V : W.Opens) : Γ(W, V) :=
  q.appLE ⊤ V (by simp) ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).inv DualNumber.eps)

def epsilonUnits {k : Type u} [Field k] {X W : Scheme.{u}} (p : W ⟶ X)
    (q : W ⟶ (DualBase k).left) :
    additiveStructureSheaf X ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat p.base).obj (unitsSheaf W) where
  hom :=
    { app := fun U =>
        AddCommGrpCat.ofHom
          ((infinitesimalUnit (epsilonOn q (p ⁻¹ᵁ U.unop)) (by
              unfold epsilonOn
              rw [← map_mul, ← map_mul, DualNumber.eps_mul_eps, map_zero, map_zero])).comp
            (p.app U.unop).hom.toAddMonoidHom)
      naturality := by
        intro U V i
        ext a
        apply Units.ext
        change 1 + epsilonOn q (p ⁻¹ᵁ V.unop) * (p.app V.unop) (X.presheaf.map i a) =
          W.presheaf.map ((Opens.map p.base).map i.unop).op
            (1 + epsilonOn q (p ⁻¹ᵁ U.unop) * (p.app U.unop) a)
        rw [map_add, map_one, map_mul]
        congr 2
        · unfold epsilonOn
          exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
            (q.appLE_map (by simp) ((Opens.map p.base).map i.unop).op)).symm _
        · exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (p.naturality i)) _ }

def infinitesimalClass {k : Type u} [Field k] (X : Over (FieldBase k)) :
    H1 (additiveStructureSheaf X.left) →+ Pic (BaseChange X (DualBase k)) :=
  pullH1 (pullback.fst X.hom (DualBase k).hom).base
    (epsilonUnits (pullback.fst X.hom (DualBase k).hom) (pullback.snd X.hom (DualBase k).hom))

abbrev TangentAtZero {k : Type u} [Field k] (J : Over (FieldBase k)) [GrpObj J] :=
  { t : DualBase k ⟶ J // reduction k ≫ t = η[J] }

def differential {k : Type u} [Field k] {J K : Over (FieldBase k)}
    [GrpObj J] [GrpObj K] (g : J ⟶ K) [IsMonHom g] : TangentAtZero J → TangentAtZero K :=
  fun t => ⟨t.val ≫ g, by rw [← Category.assoc, t.property, IsMonHom.one_hom]⟩

/-- A Jacobian with its relative Picard representation and its canonical tangent coordinates. -/
structure Jacobian {k : Type u} [Field k] (X : Over (FieldBase k)) [GrpObj X] where
  picard : Over (FieldBase k)
  represent (T : Over (FieldBase k)) : (T ⟶ picard) ≃ RelativePic X T
  represent_natural {T U : Over (FieldBase k)} (a : T ⟶ U) (b : U ⟶ picard) :
    (represent T (a ≫ b)).val = pullbackOnPic (baseChangeMap (𝟙 X) a) (represent U b).val
  obj : Over (FieldBase k)
  [group : GrpObj obj]
  inclusion : obj ⟶ picard
  open_immersion : IsOpenImmersion inclusion.left
  identity_class : (represent (Over.mk (𝟙 (FieldBase k))) (η[obj] ≫ inclusion)).val = 0
  identity_component : Set.range inclusion.left =
    connectedComponent ((η[obj] ≫ inclusion).left (IsLocalRing.closedPoint k))
  tangentCoordinates : TangentAtZero obj ≃ H1 (additiveStructureSheaf X.left)
  tangent_class (t : TangentAtZero obj) :
    (represent (DualBase k) (t.val ≫ inclusion)).val = infinitesimalClass X (tangentCoordinates t)

instance {k : Type u} [Field k] {X : Over (FieldBase k)} [GrpObj X]
    (J : Jacobian X) : GrpObj J.obj := J.group

def IsDualIsogeny {k : Type u} [Field k] {X Y : Over (FieldBase k)} [GrpObj X] [GrpObj Y]
    (f : X ⟶ Y) (JX : Jacobian X) (JY : Jacobian Y) (dual : JY.obj ⟶ JX.obj) : Prop :=
  ∀ (T : Over (FieldBase k)) (t : T ⟶ JY.obj),
    (JX.represent T (t ≫ dual ≫ JX.inclusion)).val =
      pullbackOnPic (baseChangeMap f (𝟙 T)) (JY.represent T (t ≫ JY.inclusion)).val

theorem main :
    ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Over (FieldBase k)} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [IsProper Y.hom] [GeometricallyIntegral X.hom] [GeometricallyIntegral Y.hom]
    [SmoothOfRelativeDimension 1 X.hom] [SmoothOfRelativeDimension 1 Y.hom]
    (f : X ⟶ Y) [IsMonHom f] [Surjective f.left]
    (JX : Jacobian X) (JY : Jacobian Y) (dual : JY.obj ⟶ JX.obj) [IsMonHom dual]
    (_hdual : IsDualIsogeny f JX JY dual),
    JX.tangentCoordinates ∘ differential dual =
      (pullbackOnStructureH1 f.left) ∘ JY.tangentCoordinates := by
  sorry

end

end OMA.S_mo_410700
