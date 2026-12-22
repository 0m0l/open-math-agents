import Mathlib

/-!
# No right adjoint for finite-rank Lie algebroid lenses with comorphisms

Source: https://mathoverflow.net/questions/463260

We interpret the backward maps in the proposed Lie algebroid lenses as Lie
algebroid comorphisms. Over a smooth map from X to Y, a comorphism sends a
section near the image of a point of X to a section near the point itself.
The resulting pullback on germs preserves the Lie bracket, and evaluation
commutes with the backward fiber map. Every vector of a finite-rank bundle is
the value of a germ, by taking a constant vector in a local frame. For a
trivial zero-anchor Lie algebra bundle, the bracket of sections is pointwise,
so evaluation on its germs is itself a Lie homomorphism.

Taking real points and fiber maps gives a functor from vector-bundle lenses
to the explicitly defined category of families of real fibers. Trivial
bundles on the smooth real line give two further functors: one sends a finite
real Lie algebra to its trivial zero-anchor algebroid, and one sends a finite
real vector space to its trivial vector bundle. Both send a backward map to
the corresponding constant fiber map over the identity of the line.

The assumptions on the smooth category are given through these operations.
In particular, no dimension bound on the base spaces is required. The fiber
rank condition is local to each point and applies to finite-rank locally
trivial bundles on microlinear spaces as well as on ordinary manifolds.
-/

open CategoryTheory

universe u v h k p

noncomputable section

namespace OMA.S_mo_463260

abbrev Mat (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ

instance (n : ℕ) : LieRing (Mat n) := LieRing.ofAssociativeRing

def shift (n : ℕ) : Mat n :=
  Matrix.of (fun i j => if i.val = j.val + 1 then 1 else 0)

def columnUnit (n row : ℕ) : Mat n :=
  Matrix.of (fun i j => if i.val = row ∧ j.val = 0 then 1 else 0)

structure FiniteRealLie where
  carrier : Type
  [ring : LieRing carrier]
  [algebra : LieAlgebra ℝ carrier]
  [finite : Module.Finite ℝ carrier]

instance (L : FiniteRealLie) : LieRing L.carrier := L.ring
instance (L : FiniteRealLie) : LieAlgebra ℝ L.carrier := L.algebra
instance (L : FiniteRealLie) : Module.Finite ℝ L.carrier := L.finite

def matrixLie (n : ℕ) : FiniteRealLie := ⟨Mat n⟩

structure FiniteRealModule where
  carrier : Type
  [add : AddCommGroup carrier]
  [module : Module ℝ carrier]
  [finite : Module.Finite ℝ carrier]

instance (V : FiniteRealModule) : AddCommGroup V.carrier := V.add
instance (V : FiniteRealModule) : Module ℝ V.carrier := V.module
instance (V : FiniteRealModule) : Module.Finite ℝ V.carrier := V.finite

def plane : FiniteRealModule := ⟨ℝ × ℝ⟩

/-- Constant bundles over one fixed base carry backward linear maps. -/
instance : Category FiniteRealModule where
  Hom V W := W.carrier →ₗ[ℝ] V.carrier
  id _ := LinearMap.id
  comp f g := f.comp g

/-- Constant zero-anchor Lie algebra bundles carry backward Lie homomorphisms. -/
instance : Category FiniteRealLie where
  Hom L K := K.carrier →ₗ⁅ℝ⁆ L.carrier
  id _ := LieHom.id
  comp f g := f.comp g

def forgetConstant : FiniteRealLie ⥤ FiniteRealModule where
  obj L := ⟨L.carrier⟩
  map f := f.toLinearMap

def matrixLinear (n : ℕ) : (ℝ × ℝ) →ₗ[ℝ] Mat n :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight (shift n) +
    (LinearMap.snd ℝ ℝ ℝ).smulRight (columnUnit n 1)

def matrixTest (n : ℕ) : forgetConstant.obj (matrixLie n) ⟶ plane :=
  matrixLinear n

/-- The family of real fibers of a bundle, indexed by its real points. -/
structure RealFibers where
  Base : Type
  fiber : Base → FiniteRealModule

structure FiberLens (E F : RealFibers) where
  base : E.Base → F.Base
  back : ∀ x, (F.fiber (base x)).carrier →ₗ[ℝ] (E.fiber x).carrier

instance : Category RealFibers where
  Hom := FiberLens
  id _ := ⟨id, fun _ => LinearMap.id⟩
  comp f g := ⟨g.base ∘ f.base, fun x => (f.back x).comp (g.back (f.base x))⟩

def trivialFibers : FiniteRealModule ⥤ RealFibers where
  obj V := ⟨ℝ, fun _ => V⟩
  map f := ⟨id, fun _ => f⟩

/-- The real Lie algebra of germs at a point, with evaluation in the fiber. -/
structure SectionGerms (V : FiniteRealModule) where
  carrier : Type p
  [ring : LieRing carrier]
  [algebra : LieAlgebra ℝ carrier]
  eval : carrier →ₗ[ℝ] V.carrier
  eval_surjective : Function.Surjective eval

instance {V} (G : SectionGerms V) : LieRing G.carrier := G.ring
instance {V} (G : SectionGerms V) : LieAlgebra ℝ G.carrier := G.algebra

/-- The trivial-bundle functors use identity-base lenses on the smooth real line.
The natural isomorphisms express forgetting the bracket and taking real fibers. -/
structure ConstantBundles {C : Type u} {D : Type v} [Category.{h} C] [Category.{k} D]
    (forget : C ⥤ D) (fibers : D ⥤ RealFibers) where
  lie : FiniteRealLie ⥤ C
  vec : FiniteRealModule ⥤ D
  forgetIso : lie ⋙ forget ≅ forgetConstant ⋙ vec
  fibersIso : vec ⋙ fibers ≅ trivialFibers

def ConstantBundles.coords {C : Type u} {D : Type v} [Category.{h} C] [Category.{k} D]
    {forget : C ⥤ D} {fibers : D ⥤ RealFibers}
    (T : ConstantBundles forget fibers) (L : FiniteRealLie) :
    fibers.obj (forget.obj (T.lie.obj L)) ≅ trivialFibers.obj (forgetConstant.obj L) :=
  fibers.mapIso (T.forgetIso.app L) ≪≫ T.fibersIso.app (forgetConstant.obj L)

/-- These are the germ and evaluation operations of Lie algebroid comorphisms.
On a trivial zero-anchor bundle the pointwise bracket makes evaluation at the
origin a Lie homomorphism. -/
structure ComorphismGerms {C : Type u} {D : Type v} [Category.{h} C] [Category.{k} D]
    {forget : C ⥤ D} {fibers : D ⥤ RealFibers} (T : ConstantBundles forget fibers) where
  germs : ∀ A : C, ∀ x : (fibers.obj (forget.obj A)).Base,
    SectionGerms.{p} ((fibers.obj (forget.obj A)).fiber x)
  pull : ∀ {A B : C} (f : A ⟶ B) (x : (fibers.obj (forget.obj A)).Base),
    (germs B ((fibers.map (forget.map f)).base x)).carrier →ₗ⁅ℝ⁆ (germs A x).carrier
  pull_eval : ∀ {A B : C} (f : A ⟶ B) (x : (fibers.obj (forget.obj A)).Base)
    (s : (germs B ((fibers.map (forget.map f)).base x)).carrier),
    (germs A x).eval (pull f x s) =
      (fibers.map (forget.map f)).back x ((germs B ((fibers.map (forget.map f)).base x)).eval s)
  evalConstant : ∀ L : FiniteRealLie,
    (germs (T.lie.obj L) ((T.coords L).inv.base (0 : ℝ))).carrier →ₗ⁅ℝ⁆ L.carrier
  evalConstant_apply : ∀ (L : FiniteRealLie)
    (s : (germs (T.lie.obj L) ((T.coords L).inv.base (0 : ℝ))).carrier),
    evalConstant L s = (T.coords L).inv.back (0 : ℝ)
      ((germs (T.lie.obj L) ((T.coords L).inv.base (0 : ℝ))).eval s)

theorem main : ∀ {C : Type u} {D : Type v} [Category.{h} C] [Category.{k} D]
    (forget : C ⥤ D) (fibers : D ⥤ RealFibers) (T : ConstantBundles forget fibers)
    (_ : ComorphismGerms.{u,v,h,k,p} T) (right : D ⥤ C),
    ¬ Nonempty (forget ⊣ right) := by
  sorry

end OMA.S_mo_463260
