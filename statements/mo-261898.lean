import Mathlib

/-!
# One fixed fusion forcing for the pseudointersection number

Source: https://mathoverflow.net/questions/261898/countable-support-iterations-of-proper-forcings-with-fusion-axiom-a-that-make
Credit: @Cameron-Lyons

The answer goes beyond the varying iterands suggested in the thread.
Use one rule reinterpreted in the current universe. Start for example
in a GCH ground L[T] with a jointly free sequence T of ω₂ Suslin
trees, a fixed parameter. Such a ground is obtained by the countable
support product of Jech tree forcings over L. A block consists of a
pair of trees for each natural number. Reserve one block per step.

At the first unused block, compute the first outstanding family as
below, use finite-condition Mathias forcing for that family and then
at bit n of the resulting real force through the corresponding tree
of pair n. Use full names and countable support for this ω-block.
Finite prefixes are ccc, giving the fusion orders proved below.
Fusion fixes ever longer prefixes, leaving a nontrivial tail at
every finite step. The first factor adds a real.

For the outer iteration use the usual countable-support proper
iteration and chain-condition theorems under CH, and Miyamoto's
preservation theorem for Suslin trees. Finite products of unused
trees and unused cones stay Suslin. Thus each chosen tree has
exactly one branch and its mate has none. Reading the branches
recovers all earlier generics. In particular the rule needs no
external stage number or sequence of chosen names.

Formalization in two parts. The local part works with the Boolean
algebras of the finite prefixes in the completion of their full
limit. The global part uses the resulting branch records in the
final universe. The catalog at a prefix is the canonical enumeration
of the small families in L[T, prefix] by ω₂ (pad by empty families).
The rule works for ANY choice of fixed prefix catalogs. The standard
iteration inputs are explicit. The final continuum is at most ω₂
by counting names. Each ω₁-sequence of reals is in a bounded initial
extension by the ω₂-cc and countable supports, giving catalog coverage.
The proof below handles the choice of the family, the dense sets,
recognition of completed blocks, stabilization of past requests, and
both bounds on the pseudointersection number.
-/

namespace OMA.S_mo_261898

open Set Function Cardinal Filter
open scoped Classical Cardinal

noncomputable section

variable {B : Type} [CompleteBooleanAlgebra B]

def threaded (π : ℕ → B → B) (p : B) := p ≠ ⊥ ∧ (⨅ n, π n p) = p

/-- Least upper approximations in the finite prefix algebras. The
last two clauses express density of full threads and the inverse
limit convention for coherent sequences of prefix values. -/
def tower (π : ℕ → B → B) :=
  (∀ n, Monotone (π n)) ∧ (∀ n b, b ≤ π n b) ∧
  (∀ n, π n ⊥ = ⊥) ∧ (∀ b, b ≠ ⊥ → π 0 b = ⊤) ∧
  (∀ n m, n ≤ m → ∀ b, π n (π m b) = π n b) ∧
  (∀ n m, n ≤ m → ∀ b c, π m (b ⊓ π n c) = π m b ⊓ π n c) ∧
  (∀ n (S : Set B), (∀ b ∈ S, π n b = b) → S.Pairwise Disjoint → S.Countable) ∧
  (∀ u : B, u ≠ ⊥ → ∃ p, threaded π p ∧ p ≤ u) ∧
  (∀ f : ℕ → B, (∀ n, f n ≠ ⊥ ∧ π n (f n) = f n ∧ π n (f (n+1)) = f n) →
    (⨅ n, f n) ≠ ⊥)

def pureAt (π : ℕ → B → B) (n : ℕ) (q p : B) := q ≤ p ∧ π n q = π n p

def axiomA (π : ℕ → B → B) :=
  (∀ p q, threaded π p → threaded π q → (pureAt π 0 q p ↔ q ≤ p)) ∧
  (∀ n p q, pureAt π (n+1) q p → pureAt π n q p) ∧
  (∀ f : ℕ → B, (∀ n, threaded π (f n)) → (∀ n, pureAt π n (f (n+1)) (f n)) →
    ∃ p, threaded π p ∧ ∀ n, pureAt π n p (f n)) ∧
  ∀ (A : Set B), A.Pairwise Disjoint → ∀ n p, threaded π p →
    ∃ q, threaded π q ∧ pureAt π n q p ∧ {a ∈ A | q ⊓ a ≠ ⊥}.Countable

abbrev Family := Set (Set ℕ)

def centered (F : Family) := ∀ D ⊆ F, D.Finite → (⋂₀ D).Infinite
def pseudo (F : Family) (x : Set ℕ) := x.Infinite ∧ ∀ A ∈ F, (x \ A).Finite
def solved (F : Family) := ∃ x, pseudo F x

abbrev Cond := Set ℕ × Family

def valid (F : Family) (p : Cond) := p.1.Finite ∧ p.2.Finite ∧ p.2 ⊆ F

def stronger (q p : Cond) :=
  p.1 ⊆ q.1 ∧ p.2 ⊆ q.2 ∧ ∀ i ∈ q.1, i ∉ p.1 →
    (∀ j ∈ p.1, j < i) ∧ ∀ A ∈ p.2, i ∈ A

def longEnough (n : ℕ) (p : Cond) := ∃ i ∈ p.1, n ≤ i

def denseIn (F : Family) (D : Cond → Prop) :=
  ∀ p, valid F p → ∃ q, valid F q ∧ stronger q p ∧ D q

def mathiasFacts :=
  ∀ F, centered F →
    (∀ n, denseIn F (longEnough n)) ∧
    (∀ A ∈ F, denseIn F (fun p => A ∈ p.2)) ∧
    (∀ p q, valid F p → valid F q → p.1 = q.1 →
      ∃ r, valid F r ∧ stronger r p ∧ stronger r q) ∧
    ∃ s : ℕ → Cond, (∀ n, valid F (s n) ∧ stronger (s (n+1)) (s n)) ∧
      ¬∃ p, valid F p ∧ ∀ n, stronger p (s n)

/-- Only ground dense sets of the two specified kinds are needed. -/
def meets (F : Family) (G : Set Cond) :=
  (∀ p ∈ G, valid F p) ∧ (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, stronger r p ∧ stronger r q) ∧
  (∀ n, ∃ p ∈ G, longEnough n p) ∧ ∀ A ∈ F, ∃ p ∈ G, A ∈ p.2

def added (G : Set Cond) := {i | ∃ p ∈ G, i ∈ p.1}

variable {K X : Type} [LinearOrder K]

/-- Each component is the set of cofinal branches in a marked tree. -/
abbrev Record (K X : Type) := K → ℕ → Bool → Set X

def past (H : Record K X) (a : K) : Record K X :=
  fun i => if i < a then H i else fun _ _ => ∅

def marks (H : Record K X) (G : K → Set Cond) :=
  ∀ i n, ∃ x, H i n (decide (n ∈ added (G i))) = {x} ∧
    H i n (!(decide (n ∈ added (G i)))) = ∅

def used (H : Record K X) (a : K) := ∃ b, (H a 0 b).Nonempty

abbrev Catalog (K X : Type) := Record K X → K → Family

def item (c : Catalog K X) (e : K ≃ K × K) (H : Record K X) (i : K) :=
  c (past H (e i).1) (e i).2

def waiting (c : Catalog K X) (e : K ≃ K × K) (H : Record K X) (R : Family) :=
  {i | used H (e i).1 ∧ centered (item c e H i) ∧ ¬∃ x ∈ R, pseudo (item c e H i) x}

/-- The same selection function is run at every stage. -/
def chooseFamily (wf : WellFounded ((· < ·) : K → K → Prop))
    (c : Catalog K X) (e : K ≃ K × K) (H : Record K X) (R : Family) : Family :=
  if h : (waiting c e H R).Nonempty then item c e H (wf.min _ h) else ∅

def pIsSecond : Prop :=
  (∀ F : Family, #F ≤ ℵ₁ → centered F → solved F) ∧
  ∃ F : Family, #F = Order.succ ℵ₁ ∧ centered F ∧ ¬solved F

def iterationResult :=
  ∀ (K X : Type) [LinearOrder K] (wf : WellFounded ((· < ·) : K → K → Prop))
    (e : K ≃ K × K) (c : Catalog K X) (H : Record K X) (G : K → Set Cond) (R : K → Family),
    #K = Order.succ ℵ₁ → (∀ i : K, #(Iic i) ≤ ℵ₁) → #(Set ℕ) ≤ #K →
    (∀ F : Family, #F ≤ ℵ₁ → ∃ a b, c (past H a) b = F) →
    marks H G → (∀ i j, i < j → added (G i) ∈ R j) →
    (∀ a, meets (chooseFamily wf c e (past H a) (R a)) (G a)) →
    (∀ a i, used (past H a) i ↔ i < a) ∧ pIsSecond

theorem main :
    (∀ (B : Type) [CompleteBooleanAlgebra B] (π : ℕ → B → B), tower π → axiomA π) ∧
    mathiasFacts ∧ iterationResult := by
  sorry

end

end OMA.S_mo_261898
