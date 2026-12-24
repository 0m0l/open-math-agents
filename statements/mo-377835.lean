import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Countable
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.WellFounded
import Mathlib.Order.Extension.Well
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.SplitIfs
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.DeriveCountable
import Mathlib.Data.List.Forall2
import Mathlib.Data.Set.Finite.Lattice

/-!
# Countable ordinal codes, Prikry sequences and Namba sequences
Source: https://mathoverflow.net/questions/377835/what-kind-of-objects-can-code-a-universe
Credit: @Cameron-Lyons

There is no general coding theorem for a single genuine Prikry or
Namba generic over the starting universe. For the stronger Prikry
question in the comments we give a counterexample even if arbitrary
class forcing is allowed, and even with any countable set of ordinals
as code. On the other hand if the quotation marks specify only the
cofinal sequence and cardinal behavior in the question, and reals
may be added, both kinds of sequences suffice. The header of the
proof gives the forcing constructions, outside inputs and distinctions.

Here is an intrinsic formulation of the constructibility bound.
K is a well-order of infinite cardinality θ. A Book is a presentation
of a level of L[A], where the ordinal height has order type I and
A is the range of c. Its domain D enumerates the sets, with ord i
the ith ordinal and pos x the first stage whose definable subsets
include x. The formula language uses de Bruijn indices, with the
newest variable first. One unary predicate marks the members of A.
Realizes imposes extensionality, the ordinal equations and precisely
definable power set at each stage, in both directions. This avoids
assuming anything about elementary submodels or condensation.

If a subset of θ is obtained anywhere with a countable ordinal
parameter, it is obtained with a countable parameter below θ⁺ at a
height below θ⁺. Moreover the coding is independent of presentation.
OldLevels says that at each small height and parameter there is some
presentation yielding only old subsets of θ. The conclusion is that
even the unbounded countable codes yield only old subsets. Applied
to θ = ω₁ this separates all no-new-bounded-subsets extensions of
the example from every L[C] for C countable.

For a normal measure U and a genuine Prikry generic C we obtain the
exact intersection V ∩ L[C] = L[U], with U used as a predicate.
The finite iterates of U recover each old set from an inner name
and the finite stem alone. This yields a criterion for the whole
extension to be L[C].

The remaining assertions concern the independent forcing obstruction
for genuine generics, and reversible coding for the cofinal-sequence
reading. They are stated for an arbitrary second poset and an arbitrary
height closed under the indicated doubling, respectively.
-/

namespace OMA.S_mo_377835

open Set Function Cardinal
open scoped Classical Cardinal

noncomputable section

inductive Formula where
  | mem (a b : ℕ)
  | eq (a b : ℕ)
  | marked (a : ℕ)
  | neg (φ : Formula)
  | conj (φ ψ : Formula)
  | ex (φ : Formula)
  deriving Countable

structure Book (I D : Type) where
  mem : D → D → Prop
  pos : D → I
  ord : I → D

variable {I K D : Type} [LinearOrder I] [LinearOrder K]

def mark (M : Book I D) (c : ℕ → I) (x : D) := ∃ n, x = M.ord (c n)

def atVar (v : List D) (i : ℕ) (P : D → Prop) := ∃ x, v[i]? = some x ∧ P x

def eval (M : Book I D) (c : ℕ → I) (i : I) : Formula → List D → Prop
  | .mem a b, v => atVar v a (fun x => atVar v b (M.mem x))
  | .eq a b, v => atVar v a (fun x => atVar v b (fun y => x = y))
  | .marked a, v => atVar v a (mark M c)
  | .neg φ, v => ¬ eval M c i φ v
  | .conj φ ψ, v => eval M c i φ v ∧ eval M c i ψ v
  | .ex φ, v => ∃ x, M.pos x < i ∧ eval M c i φ (x :: v)

def earlier (M : Book I D) (i : I) (v : List D) := ∀ x ∈ v, M.pos x < i

def defines (M : Book I D) (c : ℕ → I) (i : I) (φ : Formula) (v : List D) (y : D) :=
  ∀ x, M.mem x y ↔ M.pos x < i ∧ eval M c i φ (x :: v)

def Realizes (M : Book I D) (c : ℕ → I) :=
  (∀ x y, (∀ z, M.mem z x ↔ M.mem z y) → x = y) ∧
  (∀ i, M.pos (M.ord i) = i) ∧
  (∀ x i, M.mem x (M.ord i) ↔ ∃ j < i, x = M.ord j) ∧
  (∀ y, ∃ φ v, earlier M (M.pos y) v ∧ defines M c (M.pos y) φ v y) ∧
  (∀ i φ v, earlier M i v → ∃ y, M.pos y ≤ i ∧ defines M c i φ v y)

def Init (e : K → I) :=
  StrictMono e ∧ ∀ k, ∀ j < e k, ∃ l, e l = j

def readSet (M : Book I D) (e : K → I) (y : D) := {k | M.mem (M.ord (e k)) y}

def Coded (X : Set K) :=
  ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (c : ℕ → I) (e : K → I)
    (D : Type) (M : Book I D) (y : D), Init e ∧ Realizes M c ∧ readSet M e y = X

def OldLevels (A : Set (Set K)) :=
  ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] (c : ℕ → I) (e : K → I),
    #I ≤ #K → Init e → ∃ (D : Type) (M : Book I D), Realizes M c ∧ ∀ y, readSet M e y ∈ A

def SmallCode (X : Set K) :=
  ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (c : ℕ → I) (e : K → I),
    #I = #K ∧ Init e ∧ (∃ (D : Type) (M : Book I D), Realizes M c) ∧
    ∀ (D : Type) (M : Book I D), Realizes M c → ∃ y, readSet M e y = X

/-- The normal measure laws used in the finite-iterate computation. -/
def DiagonalMeasure (U : Set (Set K)) :=
  ∅ ∉ U ∧ Set.univ ∈ U ∧
  (∀ A B, A ∈ U → B ∈ U → A ∩ B ∈ U) ∧
  (∀ A, A ∈ U ∨ Aᶜ ∈ U) ∧
  (∀ F : ℕ → Set K, (∀ n, F n ∈ U) → (⋂ n, F n) ∈ U) ∧
  ∀ F : K → Set K, (∀ i, F i ∈ U) → {j | ∀ i < j, j ∈ F i} ∈ U

def sectionAt (T : Set (List K)) (x : K) := {v | x :: v ∈ T}

def large (U : Set (Set K)) : ℕ → Set (List K) → Prop
  | 0, T => [] ∈ T
  | n+1, T => {x | large U n (sectionAt T x)} ∈ U

def fromSet (l : List K) (A : Set K) := ∀ x ∈ l, x ∈ A

/-- At a fixed stem, T i records the finite continuations admitting
an inner condition forcing membership. An outer condition with
measure-one set A fixes the entire reading to the old set X. -/
def fixedBy {J : Type} (U : Set (Set K)) (A : Set K)
    (T : J → Set (List K)) (X : Set J) :=
  ∀ i, (i ∈ X → ∀ B ∈ U, B ⊆ A → ∃ l ∈ T i, l.Pairwise (· < ·) ∧ fromSet l B) ∧
    (∀ l ∈ T i, fromSet l A → i ∈ X)

def eventual (a : ℕ → K) (X : Set K) := ∃ n, ∀ m ≥ n, a m ∈ X

def forcesBit {P : Type} [Preorder P] (v : K → Set P) (p : P) (i : K) (b : Bool) :=
  if b then ∀ q ≤ p, ∃ t ≤ q, t ∈ v i else ∀ q ≤ p, q ∉ v i

def extendsBits (q p : K → Option Bool) := ∀ i b, p i = some b → q i = some b

def smallBits (p : K → Option Bool) := #{i | p i ≠ none} < #K

abbrev O := Ordinal.{0}

def through (κ : O) (b : ℕ → O) :=
  StrictMono b ∧ (∀ i, b i < κ) ∧ ∀ α < κ, ∃ i, α < b i

def pairCode (b : ℕ → O) (r : ℕ → Bool) : ℕ → O :=
  fun n => 2 * b n + if r n then 1 else 0

theorem main :
    (∀ (K : Type) [LinearOrder K] [WellFoundedLT K], ℵ₀ ≤ #K →
       (∀ X : Set K, Coded X ↔ SmallCode X) ∧
       ∀ A : Set (Set K), OldLevels A → ∀ X : Set K, Coded X → X ∈ A) ∧
    (∀ (K : Type) [LinearOrder K] (J : Type) (U : Set (Set K))
       (A : Set K) (T : J → Set (List K)) (X : Set J),
       DiagonalMeasure U → A ∈ U → fixedBy U A T X →
       X = {i | ∃ n, large U n (T i)}) ∧
    (∀ (K : Type) (a : ℕ → K) (old U : Set (Set K)),
       (∀ X ∈ old, X ∈ U ∨ Xᶜ ∈ U) → (∀ X ∈ U, eventual a X) →
       ∀ X ∈ old, X ∈ U ↔ eventual a X) ∧
    (∀ (K P : Type) [Preorder P], ℵ₀ ≤ #K → ∀ (p : K → Option Bool)
       (t : P) (v : K → Set P), smallBits p →
       ∃ q : K → Option Bool, smallBits q ∧ extendsBits q p ∧
         ∃ s ≤ t, ∃ i b, q i = some b ∧ forcesBit v s i (!b)) ∧
    (∀ κ : O, (∀ α < κ, 2 * α + 1 < κ) →
       ∀ b r, through κ b → through κ (pairCode b r)) ∧
    Injective (fun z : (ℕ → O) × (ℕ → Bool) => pairCode z.1 z.2) := by
  sorry

end

end OMA.S_mo_377835

