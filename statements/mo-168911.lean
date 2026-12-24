import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Countable
import Mathlib.Data.Countable.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find
import Mathlib.Order.WellFounded
import Mathlib.Order.Extension.Well
import Mathlib.Combinatorics.Compactness
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Contrapose

/-!
# A well-order and finite constraints for the poset of inner models
Source: https://mathoverflow.net/questions/168911/question-about-the-poset-of-inner-models
Credit: @Cameron-Lyons

Represent an arbitrary countably infinite partial order by a relation
on the naturals. Likewise a countable model of ZFC has a presentation
on the naturals. Use the external reading of inner model, namely a
transitive substructure containing all the ordinals of the given model
and itself satisfying ZFC. No well-foundedness or definability of these
substructures is stipulated. The formulas in the axiom schemes are
standard finite formulas, also for ill-founded models.

The criterion on the right of main uses a well-order of finite words,
bounds on natural number labels and finite compatibility checks. Each
check involves only finitely many positions, words and labels. It is
a combinatorial characterization, with no effectiveness claim about
finding the two infinite parameters. The auxiliary enumerations can
be chosen arbitrarily. The proof explains the construction.

Test is countable infinitary propositional syntax. Formula is ordinary
first-order syntax in the language of membership with de Bruijn indices.
The first part of the file writes out the axioms and the exact meaning
of the question. The second part builds the pair constraints.
-/

namespace OMA.S_mo_168911

open Set Function
open scoped Classical

noncomputable section

inductive Test (A : Type) where
  | atom (a : A)
  | lit (p : Prop)
  | neg (e : Test A)
  | all (e : ℕ → Test A)

def eval {A : Type} (v : A → Prop) : Test A → Prop
  | .atom a => v a
  | .lit p => p
  | .neg e => ¬ eval v e
  | .all e => ∀ n, eval v (e n)

def substTest {A B : Type} (f : A → Test B) : Test A → Test B
  | .atom a => f a
  | .lit p => .lit p
  | .neg e => .neg (substTest f e)
  | .all e => .all fun n => substTest f (e n)

def both {A : Type} (a b : Test A) : Test A := .all fun i => if i = 0 then a else b
def either {A : Type} (a b : Test A) : Test A := .neg (both (.neg a) (.neg b))
def impliesT {A : Type} (a b : Test A) : Test A := .neg (both a (.neg b))
def equivT {A : Type} (a b : Test A) := both (impliesT a b) (impliesT b a)
def someT {A : Type} (e : ℕ → Test A) : Test A := .neg (.all fun i => .neg (e i))

inductive Formula where
  | equal (i j : ℕ)
  | elem (i j : ℕ)
  | neg (p : Formula)
  | conj (p q : Formula)
  | existsQ (p : Formula)
  deriving Countable, Inhabited

abbrev Symbol := (ℕ × ℕ) ⊕ ℕ
abbrev Sentence := Test Symbol
def memT (i j : ℕ) : Sentence := .atom (.inl (i, j))
def domT (i : ℕ) : Sentence := .atom (.inr i)
def allD (p : ℕ → Sentence) : Sentence := .all fun i => impliesT (domT i) (p i)
def someD (p : ℕ → Sentence) : Sentence := someT fun i => both (domT i) (p i)

def formulaAt : Formula → List ℕ → Sentence
  | .equal i j, s => .lit (i < s.length ∧ j < s.length ∧ s[i]? = s[j]?)
  | .elem i j, s =>
    match s[i]?, s[j]? with
    | some x, some y => memT x y
    | _, _ => .lit False
  | .neg p, s => .neg (formulaAt p s)
  | .conj p q, s => both (formulaAt p s) (formulaAt q s)
  | .existsQ p, s => someD fun x => formulaAt p (x :: s)

def schemes : ℕ → Formula × List ℕ :=
  Classical.choose (exists_surjective_nat (Formula × List ℕ))

def allParams (s : List ℕ) : Sentence :=
  .all fun i => match s[i]? with | some a => domT a | none => .lit True

def oneD (p : ℕ → Sentence) : Sentence :=
  someD fun y => both (p y) (allD fun z => impliesT (p z) (.lit (z = y)))

def among (x : ℕ) (p : ℕ → Sentence) : Sentence :=
  allD fun y => impliesT (memT y x) (p y)

def subsetT (a b : ℕ) : Sentence := among a fun x => memT x b
def emptyT (a : ℕ) : Sentence := allD fun x => .neg (memT x a)
def disjointT (a b : ℕ) : Sentence := among a fun x => .neg (memT x b)
def transT (a : ℕ) : Sentence := among a fun x => subsetT x a

def ordinalT (a : ℕ) : Sentence := both (transT a) (among a transT)

def separationT (p : Formula) (s : List ℕ) : Sentence :=
  allD fun a => someD fun b => allD fun x =>
    equivT (memT x b) (both (memT x a) (formulaAt p (x :: s)))

def replacementT (p : Formula) (s : List ℕ) : Sentence :=
  allD fun a => impliesT (among a fun x => oneD fun y => formulaAt p (x :: y :: s))
    (someD fun b => allD fun y => equivT (memT y b)
      (someD fun x => both (memT x a) (formulaAt p (x :: y :: s))))

def comprehension : Sentence := .all fun n =>
  let (p, s) := schemes n
  impliesT (allParams s) (both (separationT p s) (replacementT p s))

def extT : Sentence := allD fun x => allD fun y =>
  impliesT (allD fun z => equivT (memT z x) (memT z y)) (.lit (x = y))

def pairT : Sentence := allD fun x => allD fun y => someD fun a =>
  allD fun z => equivT (memT z a) (.lit (z = x ∨ z = y))

def unionT : Sentence := allD fun x => someD fun a => allD fun z =>
  equivT (memT z a) (someD fun y => both (memT y x) (memT z y))

def powerT : Sentence :=
  allD fun x => someD fun a => allD fun z => equivT (memT z a) (subsetT z x)

def infinityT : Sentence := someD fun a => both (someD fun e => both (memT e a) (emptyT e))
  (among a fun x => someD fun y => both (memT y a)
    (allD fun z => equivT (memT z y) (either (memT z x) (.lit (z = x)))))

def foundationT : Sentence := allD fun a => impliesT (.neg (emptyT a))
  (someD fun x => both (memT x a) (disjointT x a))

def choiceT : Sentence := allD fun a =>
  impliesT (both (among a fun x => .neg (emptyT x))
    (among a fun x => among a fun y => impliesT (.lit (x ≠ y)) (disjointT x y)))
    (someD fun s => among a fun x => oneD fun z => both (memT z x) (memT z s))

def zfcT : Sentence :=
  both (both (both extT pairT) (both unionT powerT))
       (both (both infinityT foundationT) (both choiceT comprehension))

abbrev Relation := ℕ → ℕ → Prop
def valuation (E : Relation) (D : Set ℕ) : Symbol → Prop :=
  Sum.elim (fun x => E x.1 x.2) (fun i => i ∈ D)
def model (E : Relation) (D : Set ℕ) := eval (valuation E D) zfcT
def internalOrdinal (E : Relation) (i : ℕ) := eval (valuation E univ) (ordinalT i)

def inner (E : Relation) (D : Set ℕ) :=
  model E D ∧ (∀ i j, E i j → j ∈ D → i ∈ D) ∧ (∀ i, internalOrdinal E i → i ∈ D)

def occurs (P : Relation) :=
  ∃ E : Relation, model E univ ∧ ∃ S : ℕ → Set ℕ,
    (∀ i, inner E (S i)) ∧ (∀ i j, P i j ↔ S i ⊆ S j) ∧
      ∀ D, inner E D → ∃ i, D = S i

/-! ## Two countable lists of Boolean tests -/

abbrev Bits := (ℕ × ℕ) ⊕ (ℕ × ℕ)
abbrev More := Bits ⊕ ℕ

def instanceT {A : Type} (E : ℕ → ℕ → Test A) (D : ℕ → Test A) (t : Sentence) :=
  substTest (Sum.elim (fun x => E x.1 x.2) D) t

def innerT {A : Type} (E : ℕ → ℕ → Test A) (D : ℕ → Test A) : Test A :=
  both (instanceT E D zfcT)
    (both (.all fun i => .all fun j => impliesT (E i j) (impliesT (D j) (D i)))
      (.all fun i => impliesT (instanceT E (fun _ => .lit True) (ordinalT i)) (D i)))

def edgeT (i j : ℕ) : Test Bits := .atom (.inl (i,j))
def rowT (n i : ℕ) : Test Bits := .atom (.inr (n,i))

def required (P : Relation) : Test Bits :=
  both (instanceT edgeT (fun _ => .lit True) zfcT)
    (both (.all fun i => innerT edgeT (rowT i))
      (.all fun i => .all fun j => equivT (.lit (P i j))
        (.all fun k => impliesT (rowT i k) (rowT j k))))

def extra : Test More :=
  both (innerT (fun i j => .atom (.inl (.inl (i,j)))) (fun i => .atom (.inr i)))
    (.all fun i => .neg (.all fun j =>
      equivT (.atom (.inr j)) (.atom (.inl (.inr (i,j))))))

/-! ## Pair tests. Zero encodes truth. At a false conjunction the
positive label is one plus the index of a false child. Positions
are reversed paths. Extending a position adds an index on the left. -/

abbrev Site (A : Type) := A ⊕ List ℕ

def child {A : Type} (e : Test A) (i : ℕ) : Test A :=
  match e with
  | .all f => f i
  | .neg q => q
  | _ => e

def node {A : Type} (e : Test A) : List ℕ → Test A
  | [] => e
  | i :: s => child (node e s) i

def ruleAt {A : Type} (s : List ℕ) (k : ℕ) (b : Site A) (l : ℕ) : Test A → Prop
  | .lit p => (k = 0 ↔ p)
  | .atom a => b = .inl a → (k = 0 ↔ l = 0)
  | .neg _ => b = .inr (0 :: s) → (k = 0 ↔ l ≠ 0)
  | .all _ => match k with
    | 0 => match b with
      | .inr (_ :: t) => t = s → l = 0
      | _ => True
    | n+1 => b = .inr (n :: s) → l ≠ 0

def pairOK {A : Type} (e : Test A) (a : Site A) (k : ℕ) (b : Site A) (l : ℕ) :=
  match a with
  | .inl _ => True
  | .inr s => (s = [] → k = 0) ∧ ruleAt s k b l (node e s)

def shared (a : Site More) (b : Site Bits) :=
  match a, b with
  | .inl (.inl x), .inl y => x = y
  | _, _ => False

abbrev Primary := ℕ ≃ Site Bits
abbrev Secondary := ℕ ≃ Site More

def clear (p : Primary) (q : Secondary) (x : ℕ → ℕ) (s : List ℕ) :=
  ∀ i j (hi : i < s.length) (hj : j < s.length),
    pairOK extra (q i) s[i] (q j) s[j] ∧ (shared (q i) (p j) → s[i] = x j)

def pad {n : ℕ} (f : Fin n → ℕ) (i : ℕ) := if h : i < n then f ⟨i,h⟩ else 0

def checkBox (P : Relation) (p : Primary) (q : Secondary)
    (W : List ℕ → List ℕ → Prop) (b : ℕ → ℕ) (n : ℕ) :=
  ∃ f : Fin n → ℕ, (∀ i, f i ≤ b i) ∧
    (∀ i j : Fin n, pairOK (required P) (p i) (f i) (p j) (f j)) ∧
      (∀ s : List ℕ, ∀ m, (s ++ [m]).length ≤ n → (∀ i ∈ s ++ [m], i ≤ n) →
        clear p q (pad f) (s ++ [m]) → W (s ++ [m]) s)

def criterion (P : Relation) (p : Primary) (q : Secondary) :=
  ∃ W : List ℕ → List ℕ → Prop, IsWellOrder (List ℕ) W ∧
    ∃ b : ℕ → ℕ, ∀ n, checkBox P p q W b n

theorem main : ∀ P : Relation, IsPartialOrder ℕ P →
    (Nonempty Primary ∧ Nonempty Secondary) ∧
      ∀ p q, (occurs P ↔ criterion P p q) := by
  sorry

end

end OMA.S_mo_168911
