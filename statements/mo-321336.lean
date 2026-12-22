import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Recovering a ring by natural transformations with finite hom-sets

Source: https://mathoverflow.net/questions/321336

The clarification asks for a category whose hom-sets are finite. For the
first question take A = ℤ. The tensor functor ℤ ⊗ R is the forgetful
functor on finite commutative rings. Its natural endomorphisms are
uncountable. The same operations extend coordinatewise to limits of
finite rings, with continuous morphisms in the usual profinite category.

For the second question use three objects. The arrows from the first
object to the target are the identity function and right multiplication
by each of the finitely many algebra generators. The arrows from the
pair object to the target are the projections and addition. No two
nonidentity arrows are composable. We recover A by evaluation at one:
the components of a natural endomorphism are forced to be left
multiplication by a single element, applied coordinatewise on the pair.
-/

namespace OMA.S_mo_321336

open CategoryTheory Filter Topology

/-- A natural unary operation on finite rings. -/
structure FiniteRingOperation where
  run : ∀ (R : CommRingCat) [Finite R], R → R
  natural : ∀ (R S : CommRingCat) [Finite R] [Finite S] (f : R →+* S) (x : R),
    f (run R x) = run S (f x)

/-- A diagram of finite rings, with its compatible cone of coordinates. -/
structure FiniteRingDiagram (ι : Type) where
  ring : ι → CommRingCat
  finiteRing : ∀ i, Finite (ring i)
  edges : ι → ι → Type
  transition : ∀ {i j}, edges i j → (ring i →+* ring j)

def Compatible {ι : Type} (D : FiniteRingDiagram ι) (x : ∀ i, D.ring i) : Prop :=
  ∀ {i j} (e : D.edges i j), D.transition e (x i) = x j

abbrev LimitPoint {ι : Type} (D : FiniteRingDiagram ι) := {x // Compatible D x}

instance stageTopology {ι : Type} (D : FiniteRingDiagram ι) (i : ι) :
    TopologicalSpace (D.ring i) := ⊥

instance discreteStage {ι : Type} (D : FiniteRingDiagram ι) (i : ι) :
    DiscreteTopology (D.ring i) := ⟨rfl⟩

def liftOperation {ι : Type} (D : FiniteRingDiagram ι) (τ : FiniteRingOperation)
    (x : LimitPoint D) : LimitPoint D :=
  ⟨fun i => @FiniteRingOperation.run τ (D.ring i) (D.finiteRing i) (x.val i),
    fun {i j} e => by
      let : Finite (D.ring i) := D.finiteRing i
      let : Finite (D.ring j) := D.finiteRing j
      exact (τ.natural (D.ring i) (D.ring j) (D.transition e) (x.val i)).trans
        (congrArg (τ.run (D.ring j)) (x.property e))⟩

def integerOperation (n : ℕ) : FiniteRingOperation where
  run := fun R _ x => (n : R) * x
  natural := fun _ _ _ _ f x => by simp

/-- These arrows include every continuous unital ring map of the inverse limits,
since each such map preserves multiplication by the image of a natural number. -/
def continuousLimitNatural (τ : FiniteRingOperation) : Prop :=
  ∀ {ι κ : Type} (D : FiniteRingDiagram ι) (E : FiniteRingDiagram κ)
    (f : LimitPoint D → LimitPoint E), Continuous f →
    (∀ n x, f (liftOperation D (integerOperation n) x) =
       liftOperation E (integerOperation n) (f x)) →
    ∀ x, f (liftOperation D τ x) = liftOperation E τ (f x)

inductive Obj (m : ℕ)
  | single
  | pair
  | target

inductive Arrow (m : ℕ) : Obj m → Obj m → Type
  | id (X) : Arrow m X X
  | copy : Arrow m .single .target
  | scale (i : Fin m) : Arrow m .single .target
  | first : Arrow m .pair .target
  | second : Arrow m .pair .target
  | add : Arrow m .pair .target

def Arrow.comp {m : ℕ} {X Y Z : Obj m} (f : Arrow m X Y) (g : Arrow m Y Z) :
    Arrow m X Z := by
  cases f with
  | id => exact g
  | copy => cases g; exact .copy
  | scale i => cases g; exact .scale i
  | first => cases g; exact .first
  | second => cases g; exact .second
  | add => cases g; exact .add

instance probeCategory (m : ℕ) : Category (Obj m) where
  Hom := Arrow m
  id := Arrow.id
  comp := Arrow.comp
  id_comp := by intros; rfl
  comp_id := by intro X Y f; cases f <;> rfl
  assoc := by intro W X Y Z f g h; cases f <;> cases g <;> cases h <;> rfl

abbrev values {m : ℕ} (A : Type) : Obj m → Type
  | .pair => A × A
  | _ => A

def evaluate {A : Type} [CommRing A] {m : ℕ} (s : Fin m → A) {X Y : Obj m} :
    Arrow m X Y → values A X → values A Y
  | .id _ => id
  | .copy => id
  | .scale i => fun x => x * s i
  | .first => Prod.fst
  | .second => Prod.snd
  | .add => fun x => x.1 + x.2

abbrev probeFunctor {A : Type} [CommRing A] {m : ℕ} (s : Fin m → A) :
    Obj m ⥤ Type where
  obj := values A
  map f := TypeCat.ofHom (evaluate s f)
  map_id := by intros; rfl
  map_comp := by intro X Y Z f g; cases f <;> cases g <;> rfl

abbrev ProbeEnd {A : Type} [CommRing A] {m : ℕ} (s : Fin m → A) :=
  (probeFunctor s ⟶ probeFunctor s)

def endAtOne {A : Type} [CommRing A] {m : ℕ} {s : Fin m → A} (η : ProbeEnd s) : A :=
  η.app .single (1 : A)

theorem main :
    Uncountable {τ : FiniteRingOperation // continuousLimitNatural τ} ∧
    (∀ {ι : Type} (D : FiniteRingDiagram ι) (τ : FiniteRingOperation)
      (x : ∀ i, D.ring i), Compatible D x →
      Compatible D (fun i => @FiniteRingOperation.run τ (D.ring i) (D.finiteRing i) (x i))) ∧
    (∀ (m : ℕ) (X Y : Obj m), Finite (Arrow m X Y)) ∧
    (∀ {A : Type} [CommRing A] {m : ℕ} (s : Fin m → A),
      Algebra.adjoin ℤ (Set.range s) = ⊤ →
      Function.Bijective (@endAtOne A _ m s)) := by
  sorry

end OMA.S_mo_321336
