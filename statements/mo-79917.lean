import Mathlib

/-!
# The full limit of ω₁ Cohen iterations can collapse ω₁

Source: https://mathoverflow.net/questions/79917/full-support-iteration-of-semiproper-forcings
Credit: @Cameron-Lyons

Negative even for proper iterands. Use the ordinary full iteration
with all names, in a ground universe satisfying GCH. Each factor is
the countable forcing of finite binary strings. The final complete
Boolean algebra is B. C a is the copy of the complete algebra of the
iteration up to a, and x a i gives the value of bit i at stage a.

A full thread consists of an earlier name for a finite length at
EVERY coordinate, and earlier Boolean values for the bits. Only the
bits strictly below that length are used. Thus arbitrary dependence
on the previous generic is allowed. The two full-limit clauses say
every such thread is nonzero, and thread values are dense. Indeed
the value of a thread is the meet of its coordinate constraints. If
a purported extension could violate prefix extension at some stage,
one could strengthen up to that stage, choose the offending bit
there and keep the entire tail, contradicting the constraints.

K has order type ω₁. Use a well-ordered list J of dense conditions
with repetitions for every target in K. Each initial segment can be
listed by K. This is just the density bound ℵ₂. It applies under GCH:
all proper initial iterations are countable-support iterations, hence
ℵ₂-cc by the CH chain-condition theorem for countable-support
iterations of small proper forcings. Inductively their completions
have size at most 2^ℵ₁ using antichains of size at most ℵ₁. Hence even
the full threads number at most (2^ℵ₁)^ℵ₁ = ℵ₂.

A collapse certificate is a Boolean name for a partial function on
the natural numbers covering K. We get one below a refinement of
every nonzero condition. Thus even stationary preservation fails.
-/

namespace OMA.S_mo_79917

open Set Function
open scoped Classical

noncomputable section

variable {K J B : Type} [LinearOrder K] [LinearOrder J] [CompleteBooleanAlgebra B]

def firstUncountable (K : Type) [LinearOrder K] : Prop :=
  WellFounded ((· < ·) : K → K → Prop) ∧
  (∀ k : K, (Iic k).Countable) ∧ ¬(univ : Set K).Countable

def earlier (C : K → Set B) : Prop :=
  Monotone C ∧ ∀ a, ⊤ ∈ C a ∧ ⊥ ∈ C a ∧
    (∀ b ∈ C a, bᶜ ∈ C a) ∧
    (∀ b ∈ C a, ∀ c ∈ C a, b ⊓ c ∈ C a ∧ b ⊔ c ∈ C a) ∧
    ∀ (I : Type) (f : I → B), (∀ i, f i ∈ C a) → (⨆ i, f i) ∈ C a

def partitionB {I : Type} (f : I → B) :=
  (⨆ i, f i) = ⊤ ∧ Pairwise (fun i j => Disjoint (f i) (f j))

def legal (C : K → Set B) (l t : K → ℕ → B) :=
  (∀ a, partitionB (l a)) ∧ (∀ a n, l a n ∈ C a) ∧ ∀ a n, t a n ∈ C a

/-- Equality of two Boolean bits on the region p. -/
def same (p b c : B) := p ⊓ b = p ⊓ c

def fits (x l t : K → ℕ → B) (p : B) :=
  ∀ a n i, i < n → same (p ⊓ l a n) (x a i) (t a i)

def fullLimit (C : K → Set B) (x : K → ℕ → B) :=
  (∀ l t, legal C l t → ∃ p, p ≠ ⊥ ∧ fits x l t p) ∧
  ∀ u : B, u ≠ ⊥ → ∃ l t, legal C l t ∧ ∀ p, fits x l t p → p ≤ u

/-- A well-ordered dense list with at most ℵ₁ predecessors per entry.
The repetitions encode simultaneous requests for every ordinal. -/
def requests (d : J → B) (k : J → K) :=
  WellFounded ((· < ·) : J → J → Prop) ∧
  (∀ j, ∃ f : K → J, Iio j ⊆ range f) ∧
  (∀ j, d j ≠ ⊥) ∧
  ∀ u, u ≠ ⊥ → ∀ a : K, ∃ j, d j ≤ u ∧ k j = a

def collapse (K : Type) (p : B) :=
  ∃ w : ℕ → K → B,
    (∀ n, Pairwise (fun a b => Disjoint (w n a) (w n b))) ∧
    ∀ a, p ≤ ⨆ n, w n a

theorem main :
    ∀ (K J B : Type) [LinearOrder K] [LinearOrder J] [CompleteBooleanAlgebra B]
      [Nontrivial B] (C : K → Set B) (x : K → ℕ → B) (d : J → B) (k : J → K),
    firstUncountable K → earlier C → fullLimit C x → requests d k →
    ∀ u : B, u ≠ ⊥ → ∃ p, p ≠ ⊥ ∧ p ≤ u ∧ collapse K p := by
  sorry

end

end OMA.S_mo_79917
