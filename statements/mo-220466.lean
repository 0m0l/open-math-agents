import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Prod
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs

/-!
# A permutation submodel for Boffa anti-foundation
Source: https://mathoverflow.net/questions/220466/a-question-regarding-forcing-in-ngbc-fbafa
Credit: @Cameron-Lyons

Both answers are yes, with the one-condition forcing. In fact the
permutation model can be built in the original universe.

We state the construction internally, with V the ambient sets, el x
the elements of x and predicates the classes of the construction.
A family is small if it can be indexed injectively in an ambient set.
World lists the ambient set and class principles used, including a
set-like global well-order (the global choice convention of the
paper in the question). The last clause is Boffa's axiom, with the
old transitive part identified by an injection instead of literal
inclusion. All diagrams to be collapsed have set size.

The submodel is transitive. It has commuting involutions, and each
point is fixed by all but finitely many of them. Use classes with
finite support, i.e. those preserved by all sufficiently late flips.
They include membership, are closed under elementary comprehension
and use the same codes for finite tuples as the ambient universe.
The conclusion spells out set existence, power set and collection,
even for supported class relations. The exact criterion for being a
set of the model includes separation and replacement. A supported
map on a set of the model has its graph in the model. In particular
the Boffa witnesses are internal, and failure of choice is witnessed
by a set of pairs. InternalLaws checks this with Kuratowski codes and
verifies elementary comprehension by induction on formulas. The proof gives the dictionary in detail.
-/

namespace OMA.S_mo_220466

open Set Function Filter
open scoped Classical

noncomputable section

variable {V α β : Type}

def small (el : V → Set V) (s : Set α) : Prop :=
  ∃ (x : V) (f : α → V), InjOn f s ∧ MapsTo f s (el x)

def transitivePart (el : V → Set V) (s : Set V) : Prop :=
  ∀ x ∈ s, el x ⊆ s

structure World (V : Type) where
  el : V → Set V
  ext : Injective el
  sets : ∀ s : Set V, small el s → ∃ x, el x = s
  countable : small el (univ : Set ℕ)
  image : ∀ {α β : Type} {s : Set α} (f : α → β),
    small el s → small el (f '' s)
  union : ∀ {α : Type} {s t : Set α}, small el s → small el t → small el (s ∪ t)
  product : ∀ {α β : Type} {s : Set α} {t : Set β},
    small el s → small el t → small el (s ×ˢ t)
  subsets : ∀ {s : Set V}, small el s → small el {t : Set V | t ⊆ s}
  relations : ∀ {s : Set V}, small el s → small el {r : Set (V × V) | r ⊆ s ×ˢ s}
  collect : ∀ {s : Set V} {f : V → Set V}, small el s →
    (∀ i ∈ s, small el (f i)) → small el (⋃ i ∈ s, f i)
  num : ℕ → V
  ord : ∀ n, el (num n) = num '' Iio n
  lt : V → V → Prop
  wf : WellFounded lt
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  total : ∀ x y, lt x y ∨ x = y ∨ lt y x
  initial : ∀ y, small el {x | lt x y}
  bounded : ∀ s : Set V, small el s → ∃ y, ∀ x ∈ s, lt x y
  boffa : ∀ {α : Type} (s : Set α) (p : α → Set α) (t : Set V) (j : V → α),
    small el s → (∀ x ∈ s, p x ⊆ s) → InjOn p s →
    transitivePart el t → MapsTo j t s → InjOn j t →
    (∀ x ∈ t, p (j x) = j '' el x) →
    ∃ f : α → V, InjOn f s ∧ (∀ x ∈ s, el (f x) = f '' p x) ∧
      ∀ x ∈ t, f (j x) = x

structure Stage (W : World V) where
  dom : Set V
  flip : ℕ → V → V
  down : transitivePart W.el dom
  maps : ∀ i, MapsTo (flip i) dom dom
  inv : ∀ i, Involutive (flip i)
  commute : ∀ i j x, flip i (flip j x) = flip j (flip i x)
  auto : ∀ i, ∀ x ∈ dom, W.el (flip i x) = flip i '' W.el x
  point : ∀ x ∈ dom, ∀ᶠ i in atTop, flip i x = x

variable {W : World V}

def supported (T : Stage W) (s : Set V) : Prop :=
  ∀ᶠ i in atTop, T.flip i '' s = s

def carried (T : Stage W) (s : Set V) : Prop :=
  ∃ x ∈ T.dom, W.el x = s

def supportedOn (T : Stage W) (s : Set V) (f : V → V) : Prop :=
  ∀ᶠ i in atTop, ∀ x ∈ s, f (T.flip i x) = T.flip i (f x)

/-- An end-extension of membership on base, with field a. -/
structure Diagram (V : Type) where
  a : Set V
  base : Set V
  edges : Set (V × V)

def Diagram.pred (d : Diagram V) (x : V) : Set V := {y | (y,x) ∈ d.edges}

def Diagram.map (d : Diagram V) (f : V → V) : Diagram V :=
  ⟨f '' d.a, f '' d.base, Prod.map f f '' d.edges⟩

structure Valid (T : Stage W) (d : Diagram V) : Prop where
  inside : d.a ⊆ T.dom
  part : d.base ⊆ d.a
  rel : d.edges ⊆ d.a ×ˢ d.a
  inj : InjOn d.pred d.a
  trans : transitivePart W.el d.base
  old : ∀ x ∈ d.base, d.pred x = W.el x
  fixed : ∀ᶠ i in atTop, d.map (T.flip i) = d

def internalBoffa (T : Stage W) : Prop :=
  ∀ d : Diagram V, Valid T d → small W.el d.a →
    ∃ f : V → V, MapsTo f d.a T.dom ∧ InjOn f d.a ∧ supportedOn T d.a f ∧
      (∀ x ∈ d.a, W.el (f x) = f '' d.pred x) ∧ ∀ x ∈ d.base, f x = x

def pairsWithoutChoice (T : Stage W) : Prop :=
  ∃ a ∈ T.dom, (∀ x ∈ W.el a, ∃ y z, y ≠ z ∧ W.el x = {y,z}) ∧
    ¬ ∃ f : V → V, supportedOn T (W.el a) f ∧ ∀ x ∈ W.el a, f x ∈ W.el x

structure PermutationModel (T : Stage W) : Prop where
  members : ∀ s : Set V, carried T s ↔ small W.el s ∧ s ⊆ T.dom ∧ supported T s
  pairs : ∀ x ∈ T.dom, ∀ y ∈ T.dom, carried T {x,y}
  unions : ∀ x ∈ T.dom, carried T (⋃ y ∈ W.el x, W.el y)
  powers : ∀ x ∈ T.dom, carried T {y ∈ T.dom | W.el y ⊆ W.el x}
  infinity : carried T (range W.num)
  collection : ∀ x ∈ T.dom, ∀ R : V → V → Prop,
    (∀ a ∈ W.el x, ∃ b ∈ T.dom, R a b) →
    ∃ y ∈ T.dom, ∀ a ∈ W.el x, ∃ b ∈ W.el y, R a b
  bafa : internalBoffa T
  failure : pairsWithoutChoice T

/-- Kuratowski coding, used to test that witnesses belong to the submodel. -/
def two (W : World V) (x y : V) : V :=
  if h : ∃ z, W.el z = {x,y} then h.choose else x

def ordered (W : World V) (x y : V) : V :=
  two W (two W x x) (two W x y)

def graph (W : World V) (s : Set V) (f : V → V) : Set V :=
  (fun x => ordered W x (f x)) '' s

/-- Elementary class comprehension. Only set variables may be bound.
Set parameters can also be given as singleton class parameters. -/
inductive Formula (V : Type)
  | equal (i j : ℕ)
  | mem (i j : ℕ)
  | param (s : Set V) (i : ℕ)
  | neg (p : Formula V)
  | conj (p q : Formula V)
  | existsAt (i : ℕ) (p : Formula V)

def parameters (T : Stage W) : Formula V → Prop
  | .equal _ _ => True
  | .mem _ _ => True
  | .param s _ => s ⊆ T.dom ∧ supported T s
  | .neg p => parameters T p
  | .conj p q => parameters T p ∧ parameters T q
  | .existsAt _ p => parameters T p

def holds (T : Stage W) (v : ℕ → V) : Formula V → Prop
  | .equal i j => v i = v j
  | .mem i j => v i ∈ W.el (v j)
  | .param s i => v i ∈ s
  | .neg p => ¬ holds T v p
  | .conj p q => holds T v p ∧ holds T v q
  | .existsAt i p => ∃ x ∈ T.dom, holds T (update v i x) p

structure InternalLaws (T : Stage W) : Prop where
  comprehension : ∀ p, parameters T p →
    ∀ᶠ i in atTop, ∀ v : ℕ → V, (∀ j, v j ∈ T.dom) →
      (holds T v p ↔ holds T (T.flip i ∘ v) p)
  orderedPairs : ∀ x ∈ T.dom, ∀ y ∈ T.dom, ordered W x y ∈ T.dom ∧
    W.el (ordered W x y) = {two W x x,two W x y} ∧
    W.el (two W x x) = {x} ∧ W.el (two W x y) = {x,y}
  uniqueCodes : ∀ x ∈ T.dom, ∀ y ∈ T.dom, ∀ z ∈ T.dom, ∀ w ∈ T.dom,
    ordered W x y = ordered W z w → x = z ∧ y = w
  functions : ∀ s, carried T s → ∀ f : V → V, MapsTo f s T.dom →
    (carried T (graph W s f) ↔ supportedOn T s f)
  witnesses : ∀ d : Diagram V, Valid T d → small W.el d.a →
    ∃ f : V → V, InjOn f d.a ∧ carried T (graph W d.a f) ∧ carried T (f '' d.a) ∧
      (∀ x ∈ d.a, W.el (f x) = f '' d.pred x) ∧ ∀ x ∈ d.base, f x = x
  noChoice : ∃ a ∈ T.dom, (∀ x ∈ W.el a, ∃ y z, y ≠ z ∧ W.el x = {y,z}) ∧
    ¬ ∃ f : V → V, carried T (graph W (W.el a) f) ∧ ∀ x ∈ W.el a, f x ∈ W.el x

theorem main : ∀ (V : Type) (W : World V), ∃ T : Stage W, PermutationModel T ∧ InternalLaws T := by
  sorry

end

end OMA.S_mo_220466
