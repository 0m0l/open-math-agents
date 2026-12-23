import Mathlib

/-!
# Analytic equivalence relations whose classes are sometimes Borel

Source: https://mathoverflow.net/questions/207538
Credit: @Cameron-Lyons

Here is a single parameter-free definition whose classes are all Borel
exactly when every real is constructible. This is a uniform answer to
Drucker's question. In L all the classes are Borel. In any universe with
a nonconstructible real x, for instance a Cohen real extension of L, even
the class of (x, empty relation) is non-Borel.

We use the countable-level characterization of constructible reals.
A real is a subset of ℕ. A book codes a countable sequence of stages,
the birth stage of each object, its membership table, the natural numbers
and a distinguished object coding the real. At stage i the earlier objects
constitute the domain of definition. The objects present through stage i
must be exactly the definable subsets of that domain with finite parameters.
Quantified variables are added to the front of the assignment. Unused
indices default to its first entry, always in the domain when tested.

When the stages are well-ordered, extensionality and induction identify
the successive domains with the constructible hierarchy, using unions
at limits. Conversely, every constructible real occurs in some countable
L-level by condensation in L. A countable limit level containing the real
and ω gives such a book. These are ordinary codes, interpreted anew in
the ambient universe, so the assertion does not quantify over universes.

Only the Borel checks on books enter the existential clause of the
example. Embedding the stages into a well-order forces well-foundedness.
-/

namespace OMA.S_mo_207538

open Set MeasureTheory

abbrev Digit := ℕ → Bool
abbrev Table := ℕ → ℕ → Bool
abbrev Book := Table × (ℕ → ℕ) × Table × (ℕ → ℕ) × ℕ
abbrev Point := Digit × Table

def edge (r : Table) (m n : ℕ) := r m n = true

def linear (r : Table) : Prop :=
  (∀ i, ¬ edge r i i) ∧
  (∀ i j k, edge r i j → edge r j k → edge r i k) ∧
  ∀ i j, i = j ∨ edge r i j ∨ edge r j i

inductive Formula
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | bot
  | imp (f g : Formula)
  | ex (f : Formula)
  deriving Countable

def before (b : Book) (i v : ℕ) := edge b.1 (b.2.1 v) i
def elem (b : Book) := edge b.2.2.1
def varAt (a : List ℕ) (i : ℕ) := a.getD i (a.headD 0)

def sat (b : Book) (i : ℕ) (a : List ℕ) : Formula → Prop
  | .eq j k => varAt a j = varAt a k
  | .mem j k => elem b (varAt a j) (varAt a k)
  | .bot => False
  | .imp f g => sat b i a f → sat b i a g
  | .ex f => ∃ v, before b i v ∧ sat b i (v :: a) f

def present (b : Book) (i v : ℕ) := before b i v ∨ b.2.1 v = i

def defines (b : Book) (i v : ℕ) (a : List ℕ) (f : Formula) :=
  ∀ w, elem b w v ↔ before b i w ∧ sat b i (w :: a) f

def checks (x : Digit) (b : Book) : Prop :=
  linear b.1 ∧
  (∀ v w, (∀ u, elem b u v ↔ elem b u w) → v = w) ∧
  (∀ i v, present b i v → ∃ a : List ℕ, (∀ j ∈ a, before b i j) ∧
    ∃ f, defines b i v a f) ∧
  (∀ i (a : List ℕ), (∀ j ∈ a, before b i j) →
    ∀ f, ∃ v, present b i v ∧ defines b i v a f) ∧
  (∀ n v, elem b v (b.2.2.2.1 n) ↔ ∃ m < n, b.2.2.2.1 m = v) ∧
  ∀ v, elem b v b.2.2.2.2 ↔ ∃ n, x n = true ∧ b.2.2.2.1 n = v

def constructible (x : Digit) : Prop := ∃ b, checks x b ∧ WellFounded (edge b.1)

def fits (r s : Table) := ∃ f : ℕ → ℕ, ∀ i j, edge r i j → edge s (f i) (f j)

def big (x : Digit) (s : Table) : Prop :=
  ¬ linear s ∨ ¬ WellFounded (edge s) ∨ ∃ b, checks x b ∧ fits b.1 s

def E (p q : Point) : Prop :=
  p.1 = q.1 ∧ (p.2 = q.2 ∨ big p.1 p.2 ∧ big q.1 q.2)

def cls (p : Point) := {q | E p q}

theorem main :
    Equivalence E ∧ AnalyticSet {z : Point × Point | E z.1 z.2} ∧
    (∀ x, (constructible x → ∀ s, MeasurableSet (cls (x,s))) ∧
          (¬ constructible x → ¬ MeasurableSet (cls (x,fun _ _ => false)))) ∧
    ((∀ p, MeasurableSet (cls p)) ↔ ∀ x, constructible x) := by
  sorry

end OMA.S_mo_207538
