import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Occupation measures and Bellman certificates for average reward

Source: https://mathoverflow.net/questions/132443

The density LP in the source is the stationary occupation-measure LP.
These are the finite-model identities and estimates used to approximate it:
reference-mass normalization, Bellman residual certificates, stability under
a common kernel minorant, and a total-variation error bound for an aggregated
row. The last clause transfers a computable interval from the aggregated
model to any feasible occupation in the finer model. The signed reward and
the bias can be arbitrary real functions.
-/

namespace OMA.S_mo_132443

open Finset
open scoped BigOperators

def mass {S A : Type} [Fintype S] [Fintype A] (m : S → A → ℝ) : ℝ :=
  ∑ x, ∑ a, m x a

def incoming {S A : Type} [Fintype S] [Fintype A] (P : S → A → S → ℝ)
    (m : S → A → ℝ) (y : S) : ℝ :=
  ∑ x, ∑ a, m x a * P x a y

def occupation {S A : Type} [Fintype S] [Fintype A] (P : S → A → S → ℝ)
    (m : S → A → ℝ) : Prop :=
  (∀ x a, 0 ≤ m x a) ∧ mass m = 1 ∧ ∀ y, (∑ a, m y a) = incoming P m y

def returnWithBias {S A : Type} [Fintype S] (P : S → A → S → ℝ)
    (r : S → A → ℝ) (h : S → ℝ) (x : S) (a : A) : ℝ :=
  r x a + ∑ y, P x a y * h y

def residual {S A : Type} [Fintype S] (P : S → A → S → ℝ)
    (r : S → A → ℝ) (h : S → ℝ) (x : S) (a : A) : ℝ :=
  returnWithBias P r h x a - h x

def reward {S A : Type} [Fintype S] [Fintype A] (m r : S → A → ℝ) : ℝ :=
  ∑ x, ∑ a, m x a*r x a

noncomputable def bellman {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (r : S → A → ℝ) (h : S → ℝ) (x : S) : ℝ :=
  univ.sup' univ_nonempty (returnWithBias P r h x)

noncomputable def tv {S : Type} [Fintype S] (p q : S → ℝ) : ℝ :=
  (∑ y, |p y-q y|)/2

def aggregate {S C : Type} [Fintype S] [DecidableEq C] (tag : S → C) (p : S → ℝ)
    (j : C) : ℝ := ∑ y ∈ univ.filter (fun y => tag y = j), p y

theorem main :
    (∀ (S A : Type) [Fintype S] [Fintype A]
      (P : S → A → S → ℝ) (m : S → A → ℝ) (v : ℝ),
      (∀ x a, (∑ y, P x a y) = 1) → mass m = 1 →
      (∀ y, v*(∑ a, m y a) = incoming P m y) → v = 1) ∧
    (∀ (S A : Type) [Fintype S] [Fintype A] (P : S → A → S → ℝ)
      (m r : S → A → ℝ) (h : S → ℝ), occupation P m →
      reward m r = reward m (residual P r h) ∧
      (∀ lo hi : ℝ,
        (∀ x a, 0 < m x a → lo ≤ residual P r h x a) →
        (∀ x a, 0 < m x a → residual P r h x a ≤ hi) →
        lo ≤ reward m r ∧ reward m r ≤ hi)) ∧
    (∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty A]
      (P : S → A → S → ℝ) (r : S → A → ℝ) (ν : S → ℝ) (ε l u : ℝ)
      (h g : S → ℝ), (∀ x a, (∑ y, P x a y) = 1) → (∑ y, ν y) = 1 →
      (∀ x a y, ε*ν y ≤ P x a y) → (∀ y, l ≤ h y-g y ∧ h y-g y ≤ u) →
      ∀ x x', (bellman P r h x-bellman P r g x) -
        (bellman P r h x'-bellman P r g x') ≤ (1-ε)*(u-l)) ∧
    (∀ (S : Type) [Fintype S] (p q h : S → ℝ) (l u : ℝ),
      (∑ y, p y) = (∑ y, q y) → (∀ y, l ≤ h y ∧ h y ≤ u) →
      |(∑ y, p y*h y)-(∑ y, q y*h y)| ≤ tv p q*(u-l)) ∧
    (∀ (S A C : Type) [Fintype S] [Fintype A] [Fintype C] [DecidableEq C]
      (tag : S → C) (P : S → A → S → ℝ) (Q : C → A → C → ℝ)
      (m r : S → A → ℝ) (s : C → A → ℝ) (h : C → ℝ) (l u lo hi δr δp : ℝ),
      occupation P m → (∀ x a, (∑ y, P x a y) = 1) → (∀ i a, (∑ j, Q i a j) = 1) →
      l ≤ u → (∀ j, l ≤ h j ∧ h j ≤ u) →
      (∀ x a, |r x a-s (tag x) a| ≤ δr) →
      (∀ x a, tv (aggregate tag (P x a)) (Q (tag x) a) ≤ δp) →
      (∀ x a, 0 < m x a → lo ≤ residual Q s h (tag x) a) →
      (∀ x a, 0 < m x a → residual Q s h (tag x) a ≤ hi) →
      lo-(δr+δp*(u-l)) ≤ reward m r ∧ reward m r ≤ hi+(δr+δp*(u-l))) := by
  sorry

end OMA.S_mo_132443
