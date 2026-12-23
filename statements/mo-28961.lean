import Mathlib

namespace OMA.S_mo_28961

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj

universe u

def IsAbelianVariety {S : Scheme.{u}} (X : Over S) : Prop :=
  IsProper X.hom ∧ Smooth X.hom ∧ GeometricallyIntegral X.hom

def Trivial {Z : Scheme.{u}} (L : Z.Modules) : Prop :=
  Nonempty (L ≅ SheafOfModules.unit Z.ringCatSheaf)

def IsLineBundle {Z : Scheme.{u}} (L : Z.Modules) : Prop :=
  ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Trivial ((Scheme.Modules.pullback U.ι).obj L)

/-- The section of the second projection at the identity of the first factor. -/
noncomputable def firstZero {S : Scheme.{u}} (X T : Over S) [MonObj X] :
    T ⟶ X ⊗ T :=
  lift (toUnit T ≫ η[X]) (𝟙 T)

/-- The section of the first projection at the identity of the second factor. -/
noncomputable def secondZero {S : Scheme.{u}} (X Y : Over S) [MonObj Y] :
    X ⟶ X ⊗ Y :=
  lift (𝟙 X) (toUnit X ≫ η[Y])

def IsRigidifiedFamily {S : Scheme.{u}} (X T : Over S) [MonObj X]
    (L : (X ⊗ T).left.Modules) : Prop :=
  IsLineBundle L ∧ Trivial ((Scheme.Modules.pullback (firstZero X T).left).obj L)

/-- A presentation of the relative Picard functor using isomorphism classes of
line bundles trivializable on the zero section of the first factor. -/
structure PicardPresentation {S : Scheme.{u}} (X : Over S) [MonObj X] where
  space : Over S
  universal : (X ⊗ space).left.Modules
  rigidified : IsRigidifiedFamily X space universal
  represents : ∀ (T : Over S) (L : (X ⊗ T).left.Modules),
    IsRigidifiedFamily X T L →
      ∃! f : T ⟶ space,
        Nonempty (L ≅ (Scheme.Modules.pullback ((𝟙 X) ⊗ₘ f).left).obj universal)

def IsNormalizedPoincare {k : Type u} [Field k]
    (X Y : Over (Spec (CommRingCat.of k))) [MonObj X] [MonObj Y]
    (P : (X ⊗ Y).left.Modules) : Prop :=
  IsRigidifiedFamily X Y P ∧
  Trivial ((Scheme.Modules.pullback (secondZero X Y).left).obj P) ∧
  ∃ (R : PicardPresentation X) (j : Y ⟶ R.space),
    IsOpenImmersion j.left ∧
    Set.range j.left = connectedComponent ((η[Y] ≫ j).left (IsLocalRing.closedPoint k)) ∧
    Nonempty (P ≅ (Scheme.Modules.pullback ((𝟙 X) ⊗ₘ j).left).obj R.universal)

/-- The action on a fixed fiber, with its target identified by pullback functoriality. -/
noncomputable def fiberAction {S Z : Scheme.{u}} {P : Z.Modules}
    {i : Z ⟶ Z} (rho : P ≅ (Scheme.Modules.pullback i).obj P)
    (p : S ⟶ Z) (hp : p ≫ i = p) :
    (Scheme.Modules.pullback p).obj P ⟶ (Scheme.Modules.pullback p).obj P :=
  (Scheme.Modules.pullback p).map rho.hom ≫
    (Scheme.Modules.pullbackComp p i).hom.app P ≫
    (Scheme.Modules.pullbackCongr hp).hom.app P

def ActsAsIdentityOnFiber {S Z : Scheme.{u}} {P : Z.Modules}
    {i : Z ⟶ Z} (rho : P ≅ (Scheme.Modules.pullback i).obj P)
    (p : S ⟶ Z) : Prop :=
  ∃ hp : p ≫ i = p, fiberAction rho p hp = 𝟙 _

/--
MathOverflow 28961, asked by Rurik.
https://mathoverflow.net/questions/28961

For every point x of order two on an abelian variety X over an algebraically
closed field k of characteristic zero, the normalized symmetry of the
Poincaré line bundle acts by the scalar 1 on the fiber at (x, 0) in the
product of X and its dual.

The opening sentence supplies the field assumptions and the abelian varieties.
An abelian variety is expressed as a proper smooth geometrically integral
commutative group scheme over Spec k. The words its dual identify Y with the
identity component of the relative Picard scheme of X. On isomorphism classes,
rigidification along the zero section amounts to trivializability there.
The relative Picard presentation classifies these classes on every base by
pullback of the universal line bundle. The words normalized Poincaré bundle
specify its restriction to the dual, with trivial restrictions to both zero
sections. The trivial class specifies the identity of Y, and the abelian
variety group law on Y is determined by that identity.

The phrase product of the two inversions gives the morphism used to pull back P.
The sentence specifying rho at the origin is the identity condition on the
pullback to the k-point (0, 0). Points are k-points, as in the question over
the algebraically closed base, and point of order two is taken literally as
exact order two. The zero in (x, 0) is the identity of the dual, as confirmed
in the comments. On a one-dimensional fiber, scalar 1 is expressed as
equality of the endomorphism with the identity.

Control. On y² = x³ − x, exact rational arithmetic gives the three affine
points (−1, 0), (0, 0) and (1, 0) with y = 0. Their inverses (x, −y) agree
with the original points. This checks the point convention.

Not stated here: describing a symmetric divisor and computing its multiplicities
were suggested as a route to the sign. The statement gives the sign asked for.
-/
theorem main :
    ∀ {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y],
    IsAbelianVariety X → IsAbelianVariety Y →
    ∀ (P : (X ⊗ Y).left.Modules), IsNormalizedPoincare X Y P →
    ∀ (rho : P ≅ (Scheme.Modules.pullback (ι[X] ⊗ₘ ι[Y]).left).obj P),
    ActsAsIdentityOnFiber rho (lift η[X] η[Y]).left →
    ∀ (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X), orderOf x = 2 →
      ActsAsIdentityOnFiber rho (lift x η[Y]).left := by
  sorry

end OMA.S_mo_28961
