import Mathlib

/-!
A constructive derivation without choice would hold internally in sheaves
on every topological space. We formulate this semantic consequence, whose
failure in a single model suffices for a negative answer.

In Kripke–Joyal semantics Dedekind reals over U are continuous real-valued
functions on U and binary sequences are families of continuous bits.
Use total representatives with arbitrary values outside U. Equality and
order hold pointwise, disjunction holds on an open cover, and negation
excludes every nonempty open refinement. Rational sections are locally
constant, so testing constant rationals suffices. All opens are quantified
over for the restrictions in implications and universal quantifiers.
-/

namespace OMA.S_mo_488800
variable {X : Type} [TopologicalSpace X]

def NowhereOn (U : Set X) (P : X → Prop) : Prop :=
  ∀ V : Set X, IsOpen V → V ⊆ U → V.Nonempty → ¬ ∀ x ∈ V, P x

def LocalOr (U : Set X) (P Q : X → Prop) : Prop :=
  ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
    ((∀ y ∈ V, P y) ∨ (∀ y ∈ V, Q y))

def WLLPO (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → ∀ a : ℕ → X → Bool, (∀ n, ContinuousOn (a n) U) →
    (∀ x ∈ U, ∀ i j, a i x = true → a j x = true → i = j) →
    NowhereOn U (fun x => ∀ n, a n x = false) →
    LocalOr U (fun x => ∀ n, a (2*n) x = false) (fun x => ∀ n, a (2*n+1) x = false)

def A (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → ∀ f : X → ℝ, ContinuousOn f U →
    (∀ q : ℚ, NowhereOn U (fun x => f x = (q : ℝ))) →
    LocalOr U (fun x => f x ≤ 0) (fun x => 0 ≤ f x)

def B (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → ∀ f : X → ℝ, ContinuousOn f U →
    NowhereOn U (fun x => f x = 0) →
    LocalOr U (fun x => f x ≤ 0) (fun x => 0 ≤ f x)

theorem main : ∀ (X : Type) [TopologicalSpace X], WLLPO X → A X → B X := by sorry

end OMA.S_mo_488800
