import Mathlib

/-!
# Pullback of a polarization over a change of base

Source: https://mathoverflow.net/questions/404481

Let Aᵢ be abelian schemes over Sᵢ, with duals Dᵢ and principal polarizations
λᵢ : Aᵢ ≃ Dᵢ. A homomorphism over f : S₁ → S₂ is specified by its lift
m : A₁ → f* A₂ over S₁. The original map μ is the composite with the
projection to A₂. It lies over f and uniquely determines f through the
commuting square. The pullback of λ₂ is the S₁-morphism
A₁ → f* A₂ → f* D₂ → D₁, using m, f* λ₂ and mᵛ in that order. Here f* D₂
represents the dual of f* A₂ and mᵛ is determined by pullback of the universal
line bundle. The formula characterizes equality with any map p, in particular
p = λ₁ as required for a morphism of polarized abelian schemes.

The duals come with their defining Picard representability data. We use line
bundles trivializable along the zero section, up to isomorphism, to model
relative Picard classes. For a sectioned abelian scheme these are the classes
modulo line bundles from the base. Pic⁰ consists of the classes algebraically
equivalent to zero on each geometric fiber. The given polarization λ₂ is
used as a group scheme isomorphism with the dual, as in the question.

The bases and base map are arbitrary. The pullback formula has no dimension
or characteristic restriction.
-/

namespace OMA.S_mo_404481

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj

universe u

noncomputable section

structure AbelianScheme (S : Scheme.{u}) where
  group : CommGrp (Over S)
  smooth : Smooth group.X.hom
  proper : IsProper group.X.hom
  connected : GeometricallyConnected group.X.hom

abbrev AbelianScheme.obj {S : Scheme.{u}} (A : AbelianScheme S) : Over S := A.group.X

def AbelianScheme.zero {S : Scheme.{u}} (A : AbelianScheme S) : S ⟶ A.obj.left :=
  (η[A.obj] : 𝟙_ (Over S) ⟶ A.obj).left

def AbelianScheme.zero_comp {S : Scheme.{u}} (A : AbelianScheme S) :
    A.zero ≫ A.obj.hom = 𝟙 S :=
  Over.w (η[A.obj] : 𝟙_ (Over S) ⟶ A.obj)

abbrev AbelianScheme.baseChange {S R : Scheme.{u}} (f : S ⟶ R) (A : AbelianScheme R) :
    AbelianScheme S where
  group := ((Over.pullback f).mapCommGrp).obj A.group
  smooth := by
    haveI := A.smooth
    exact inferInstanceAs (Smooth (pullback.snd A.obj.hom f))
  proper := by
    haveI := A.proper
    exact inferInstanceAs (IsProper (pullback.snd A.obj.hom f))
  connected := by
    haveI := A.connected
    exact inferInstanceAs (GeometricallyConnected (pullback.snd A.obj.hom f))

def pb {X Y : Scheme.{u}} (g : X ⟶ Y) (L : Y.Modules) : X.Modules :=
  (Scheme.Modules.pullback g).obj L

def Trivial {X : Scheme.{u}} (L : X.Modules) : Prop :=
  Nonempty (L ≅ SheafOfModules.unit X.ringCatSheaf)

def IsLineBundle {X : Scheme.{u}} (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Trivial (pb U.ι L)

structure PointedFamily (T : Scheme.{u}) where
  total : Scheme.{u}
  proj : total ⟶ T
  zero : T ⟶ total
  zero_proj : zero ≫ proj = 𝟙 T

abbrev AbelianScheme.family {S T : Scheme.{u}} (A : AbelianScheme S) (t : T ⟶ S) :
    PointedFamily T where
  total := pullback A.obj.hom t
  proj := pullback.snd _ _
  zero := pullback.lift (t ≫ A.zero) (𝟙 T) (by simp [A.zero_comp])
  zero_proj := pullback.lift_snd _ _ _

/-- Pullback along a morphism of test schemes, on the total spaces. -/
def along {X T U : Scheme.{u}} (p : X ⟶ T) (v : U ⟶ T)
    {V : Scheme.{u}} (w : V ⟶ T) (g : U ⟶ V) (h : g ≫ w = v) :
    pullback p v ⟶ pullback p w :=
  pullback.map p v p w (𝟙 _) g (𝟙 _) (by simp) (by simpa using h.symm)

/-- Two fibers over points of an integral parameter variety exhibit algebraic
equivalence to the trivial line bundle on a geometric fiber. -/
def FiberwiseAlgTrivial {T : Scheme.{u}} (F : PointedFamily T) (L : F.total.Modules) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ T),
    ∃ (C : Scheme.{u}) (c : C ⟶ Spec (.of k)),
      LocallyOfFiniteType c ∧ QuasiCompact c ∧ GeometricallyIntegral c ∧
      ∃ (x y : Spec (.of k) ⟶ C) (hx : x ≫ c = 𝟙 _) (hy : y ≫ c = 𝟙 _)
        (M : (pullback F.proj (c ≫ t)).Modules),
        IsLineBundle M ∧
        Nonempty (pb (along F.proj t (c ≫ t) x (by simp [← Category.assoc, hx])) M
          ≅ pb (pullback.fst F.proj t) L) ∧
        Trivial (pb (along F.proj t (c ≫ t) y (by simp [← Category.assoc, hy])) M)

def IsPicZero {T : Scheme.{u}} (F : PointedFamily T) (L : F.total.Modules) : Prop :=
  IsLineBundle L ∧ Trivial (pb F.zero L) ∧ FiberwiseAlgTrivial F L

def familyMap {S R T U : Scheme.{u}} {A : AbelianScheme S} {B : AbelianScheme R}
    {t : T ⟶ S} {v : U ⟶ R} (f : S ⟶ R) (m : A.obj.left ⟶ B.obj.left)
    (g : T ⟶ U) (hm : m ≫ B.obj.hom = A.obj.hom ≫ f) (hg : g ≫ v = t ≫ f) :
    (A.family t).total ⟶ (B.family v).total :=
  pullback.map A.obj.hom t B.obj.hom v m g f hm.symm hg.symm

def pointMap {S T : Scheme.{u}} (A : AbelianScheme S) {D : Over S}
    {t : T ⟶ S} (d : Over.mk t ⟶ D) :
    (A.family t).total ⟶ (A.family D.hom).total :=
  familyMap (𝟙 S) (𝟙 A.obj.left) d.left (by simp) (by simp)

/-- A dual abelian scheme represents the rigidified relative Picard classes
that are algebraically trivial on geometric fibers. -/
structure PicZeroPresentation {S : Scheme.{u}} (A D : AbelianScheme S) where
  universal : (A.family D.obj.hom).total.Modules
  good : IsPicZero (A.family D.obj.hom) universal
  classifies : ∀ {T : Scheme.{u}} (t : T ⟶ S) (L : (A.family t).total.Modules),
    IsPicZero (A.family t) L →
    ∃! d : Over.mk t ⟶ D.obj, Nonempty (L ≅ pb (pointMap A d) universal)

abbrev underlying {S : Scheme.{u}} {A B : AbelianScheme S} (m : A.group ⟶ B.group) :
    A.obj ⟶ B.obj :=
  (CommGrp.forget (Over S)).map m

/-- The map of total spaces induced by morphisms on the two factors. -/
def pairMap {S : Scheme.{u}} {A B : AbelianScheme S} {T U : Over S}
    (m : A.obj ⟶ B.obj) (g : T ⟶ U) :
    (A.family T.hom).total ⟶ (B.family U.hom).total :=
  familyMap (𝟙 S) m.left g.left (by simp) (by simp)

def bothProjections {S R : Scheme.{u}} (f : S ⟶ R) (A D : AbelianScheme R) :
    ((A.baseChange f).family (D.baseChange f).obj.hom).total ⟶
      (A.family D.obj.hom).total :=
  familyMap f
    (pullback.fst A.obj.hom f) (pullback.fst D.obj.hom f)
    pullback.condition pullback.condition

def IsTranspose {S : Scheme.{u}} {A B D E : AbelianScheme S}
    (P : PicZeroPresentation A D) (Q : PicZeroPresentation B E)
    (m : A.obj ⟶ B.obj) (d : E.obj ⟶ D.obj) : Prop :=
  Nonempty (pb (pairMap (A := A) (B := B) m (𝟙 E.obj)) Q.universal ≅
    pb (pointMap A (Over.homMk d.left (Over.w d))) P.universal)

def RepresentsPolarizationPullback {S : Scheme.{u}} {A B D E : AbelianScheme S}
    (P : PicZeroPresentation A D) (Q : PicZeroPresentation B E)
    (m : A.obj ⟶ B.obj) (polarization : B.obj ⟶ E.obj) (p : A.obj ⟶ D.obj) : Prop :=
  Nonempty (pb (pairMap (A := A) (B := B) m (m ≫ polarization)) Q.universal ≅
    pb (pointMap A (Over.homMk p.left (Over.w p))) P.universal)

theorem main :
    ∀ {S₁ S₂ : Scheme.{u}} (f : S₁ ⟶ S₂)
    (A₁ D₁ : AbelianScheme S₁) (A₂ D₂ : AbelianScheme S₂)
    (P₁ : PicZeroPresentation A₁ D₁) (P₂ : PicZeroPresentation A₂ D₂)
    (pol₂ : A₂.group ≅ D₂.group)
    (m : A₁.group ⟶ (A₂.baseChange f).group),
    let totalMap := (underlying m).left ≫ pullback.fst A₂.obj.hom f
    (∀ g : S₁ ⟶ S₂, totalMap ≫ A₂.obj.hom = A₁.obj.hom ≫ g ↔ g = f) ∧
    (∃! m' : A₁.obj ⟶ (A₂.baseChange f).obj, m'.left ≫ pullback.fst A₂.obj.hom f = totalMap) ∧
    ∃ Q : PicZeroPresentation (A₂.baseChange f) (D₂.baseChange f),
      Nonempty (Q.universal ≅ pb (bothProjections f A₂ D₂) P₂.universal) ∧
      ∃! d : (D₂.baseChange f).obj ⟶ D₁.obj,
        IsTranspose P₁ Q (underlying m) d ∧
        ∀ p : A₁.obj ⟶ D₁.obj,
          RepresentsPolarizationPullback P₁ Q (underlying m)
            ((Over.pullback f).map (underlying pol₂.hom)) p ↔
          p = underlying m ≫ (Over.pullback f).map (underlying pol₂.hom) ≫ d := by
  sorry

end

end OMA.S_mo_404481
