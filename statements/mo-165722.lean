import Mathlib

/-!
Source: https://mathoverflow.net/questions/165722

Let X be a quasi-compact semi-separated scheme and E an injective cogenerator
of its category of quasi-coherent sheaves. For each quasi-coherent sheaf F,
is F categorically flat if and only if the internal Hom from F to E is
FP-injective?

We present X by a finite affine open cover closed under intersections.
Restriction maps give open immersions on spectra, and joins give the
intersections of these open immersions in each common containing chart.
This is affine gluing data: the overlaps of charts i and j are the charts
i ⊔ j, and triple overlaps are the charts i ⊔ j ⊔ k. Conversely one can
take the nonempty finite intersections of any finite affine cover of X.

Quasi-coherent sheaves are the compatible modules on these charts, with
restriction given by extension of scalars. Exactness and finite
presentation can be tested on the charts. In a short exact sequence the
Hom sequence is already left exact, so categorical purity asks for the
last Hom map to be surjective. The internal Hom is specified by its
representing evaluation pairing for compatible bilinear maps.
-/

namespace OMA.S_mo_165722

open AlgebraicGeometry CategoryTheory

structure Cover (I : Type) [SemilatticeSup I] where
  ring : I → CommRingCat.{0}
  res : ∀ {i j : I}, i ≤ j → ring i →+* ring j
  res_id : ∀ (i : I) (x : ring i), res (le_refl i) x = x
  res_comp : ∀ {i j k : I} (h : i ≤ j) (g : j ≤ k) (x : ring i),
    res (h.trans g) x = res g (res h x)
  open_res : ∀ {i j : I} (h : i ≤ j),
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (res h)))
  inter : ∀ {k i j : I} (hi : k ≤ i) (hj : k ≤ j),
    Set.range (Spec.map (CommRingCat.ofHom (res (hi.trans (le_sup_left (b := j)))))).base =
      Set.range (Spec.map (CommRingCat.ofHom (res hi))).base ∩
        Set.range (Spec.map (CommRingCat.ofHom (res hj))).base

variable {I : Type} [SemilatticeSup I]

structure QCoh (X : Cover I) where
  obj : ∀ i, ModuleCat.{0} (X.ring i)
  res : ∀ {i j : I} (h : i ≤ j), obj i →ₛₗ[X.res h] obj j
  res_id : ∀ i (x : obj i), res (le_refl i) x = x
  res_comp : ∀ {i j k : I} (h : i ≤ j) (g : j ≤ k) (x : obj i),
    res (h.trans g) x = res g (res h x)
  extend : ∀ {i j : I} (h : i ≤ j) (N : ModuleCat.{0} (X.ring j))
    (f : obj i →ₛₗ[X.res h] N),
      ∃! g : obj j →ₗ[X.ring j] N, ∀ x, g (res h x) = f x

variable {X : Cover I}

structure Hom (F G : QCoh X) where
  app : ∀ i, F.obj i →ₗ[X.ring i] G.obj i
  comm : ∀ {i j : I} (h : i ≤ j) (x : F.obj i),
    app j (F.res h x) = G.res h (app i x)

def ShortExact {A B C : QCoh X} (f : Hom A B) (g : Hom B C) : Prop :=
  ∀ i, Function.Injective (f.app i) ∧ Function.Exact (f.app i) (g.app i) ∧
    Function.Surjective (g.app i)

def FinitelyPresented (P : QCoh X) : Prop :=
  ∀ i, Module.FinitePresentation (X.ring i) (P.obj i)

def Pure {B C : QCoh X} (g : Hom B C) : Prop :=
  ∀ (P : QCoh X), FinitelyPresented P → ∀ p : Hom P C,
    ∃ q : Hom P B, ∀ i x, g.app i (q.app i x) = p.app i x

def CategoricalFlat (C : QCoh X) : Prop :=
  ∀ (A B : QCoh X) (f : Hom A B) (g : Hom B C), ShortExact f g → Pure g

def FPInjective (A : QCoh X) : Prop :=
  ∀ (B C : QCoh X) (f : Hom A B) (g : Hom B C), ShortExact f g → Pure g

def InjectiveSheaf (E : QCoh X) : Prop :=
  ∀ (A B : QCoh X) (f : Hom A B), (∀ i, Function.Injective (f.app i)) →
    ∀ a : Hom A E, ∃ b : Hom B E, ∀ i x, b.app i (f.app i x) = a.app i x

def Cogenerator (E : QCoh X) : Prop :=
  ∀ (A B : QCoh X) (p q : Hom A B),
    (∀ (b : Hom B E) i x, b.app i (p.app i x) = b.app i (q.app i x)) → p = q

structure Pairing (F G E : QCoh X) where
  app : ∀ i, F.obj i →ₗ[X.ring i] (G.obj i →ₗ[X.ring i] E.obj i)
  comm : ∀ {i j : I} (h : i ≤ j) (x : F.obj i) (y : G.obj i),
    app j (F.res h x) (G.res h y) = E.res h (app i x y)

def IsInternalHom (F E D : QCoh X) : Prop :=
  ∃ ev : Pairing F D E, ∀ (G : QCoh X) (p : Pairing F G E),
    ∃! g : Hom G D, ∀ i x y, ev.app i x (g.app i y) = p.app i x y

theorem main :
    ∀ (I : Type) [Finite I] [SemilatticeSup I] (X : Cover I) (E F D : QCoh X),
      InjectiveSheaf E → Cogenerator E → IsInternalHom F E D →
        (CategoricalFlat F ↔ FPInjective D) := by
  sorry

end OMA.S_mo_165722
