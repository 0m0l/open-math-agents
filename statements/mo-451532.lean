import Mathlib

/-!
# Realizing all standard traces in a model of WS1S

Source: https://mathoverflow.net/questions/451532 by TomKern, CC BY-SA 4.0.

We give an independence criterion. The two outside set theoretic
ingredients are due to Will Brian, Does P(ω)/Fin know its right hand
from its left?, arXiv:2402.04358, pp. 4–5 and the Main Theorem.
Under CH there is a shift reversing automorphism. Under OCA + MA
there is no shift reversing embedding. We prove both connecting
implications, without using either additional set theoretic principle.

Positions L n are the ordinary naturals. R n represents the integer
-n-1 and T n the integer n in the final copy of the integers.
A second sort element is its membership predicate on positions.
We spell out the elementary finite set properties used below, and
in addition require agreement on the entire weak monadic theory.

The syntax uses a finite alphabet of current membership bits. A
quantifier adds a fresh bit. A local test checks a truth table at
every position and its successor. This is the usual set variable
presentation of WS1S. Inclusion and equality are pointwise tests.
Individuals are singleton sets, definable as minimal nonempty sets
since all singletons are available. Membership is inclusion of a
singleton. On singleton sets X,Y, saying X implies Y one step later
expresses successor. Conversely each local test is first order in
the two sorted membership and successor structure.

Reversal is specified on representatives of the quotient Boolean
algebra modulo finite differences. For the left shift s, the equation
s J s = J is equivalent to J s = s⁻¹ J on the quotient.
-/

namespace OMA.S_mo_451532

open Filter

abbrev W := ℕ → Prop
def shift {A : Type} (x : ℕ → A) : ℕ → A := fun n => x (n+1)
def BoundedBits (x : W) : Prop := ∀ᶠ n in atTop, ¬ x n

structure Reverses (J : W → W) : Prop where
  faithful : ∀ x y, J x =ᶠ[atTop] J y ↔ x =ᶠ[atTop] y
  top : J (fun _ => True) =ᶠ[atTop] fun _ => True
  meet : ∀ x y, J (fun n => x n ∧ y n) =ᶠ[atTop] fun n => J x n ∧ J y n
  neg : ∀ x, J (fun n => ¬ x n) =ᶠ[atTop] fun n => ¬ J x n
  rev : ∀ x, shift (J (shift x)) =ᶠ[atTop] J x

def Onto (J : W → W) : Prop := ∀ y, ∃ x, J x =ᶠ[atTop] y

inductive Pos where
  | L (n : ℕ)
  | R (n : ℕ)
  | T (n : ℕ)
  deriving DecidableEq

open Pos

def step : Pos → Pos
  | L n => L (n+1)
  | R 0 => T 0
  | R (n+1) => R n
  | T n => T (n+1)

def before : Pos → Pos → Prop
  | L i, L j => i ≤ j
  | L _, _ => True
  | R i, R j => j ≤ i
  | R _, T _ => True
  | T i, T j => i ≤ j
  | _, _ => False

inductive Sentence : Type → Type 1 where
  | localTest {A : Type} (p : A → A → Prop) : Sentence A
  | neg {A : Type} (f : Sentence A) : Sentence A
  | conj {A : Type} (f g : Sentence A) : Sentence A
  | ex {A : Type} (f : Sentence (A × Prop)) : Sentence A

def Holds {I : Type} (B : Set (I → Prop)) (s : I → I) :
    {A : Type} → Sentence A → (I → A) → Prop
  | _, .localTest p, x => ∀ i, p (x i) (x (s i))
  | _, .neg f, x => ¬ Holds B s f x
  | _, .conj f g, x => Holds B s f x ∧ Holds B s g x
  | _, .ex f, x => ∃ y ∈ B, Holds B s f (fun i => (x i,y i))

structure Model (B : Set (Pos → Prop)) : Prop where
  single : ∀ i, (fun j => j = i) ∈ B
  initial : ∀ i, (fun j => before j i) ∈ B
  inter : ∀ x ∈ B, ∀ y ∈ B, (fun i => x i ∧ y i) ∈ B
  diff : ∀ x ∈ B, ∀ y ∈ B, (fun i => x i ∧ ¬ y i) ∈ B
  prev : ∀ x ∈ B, (fun i => x (step i)) ∈ B
  ends : ∀ x ∈ B, (∃ i, x i) →
    (∃ i, x i ∧ ∀ j, x j → before i j) ∧ (∃ i, x i ∧ ∀ j, x j → before j i)
  theory : ∀ φ : Sentence Unit, Holds B step φ (fun _ => ()) ↔
    Holds {x | BoundedBits x} Nat.succ φ (fun _ => ())

def Realizable : Prop :=
  ∃ B, Model B ∧ ∀ a : W, ∃ x ∈ B, ∀ n, x (L n) = a n

theorem main :
    ((∃ J, Reverses J ∧ Onto J) → Realizable) ∧
    (Realizable → ∃ J, Reverses J) := by
  sorry

end OMA.S_mo_451532
