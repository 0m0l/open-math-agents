import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An assignment-based approximation for union-cost consensus clustering

Source: https://mathoverflow.net/questions/13364

The question's crosspost gives the exact problem's NP-hardness reduction
from tripartite triangle partition
(https://cstheory.stackexchange.com/a/12142). Tripartite triangle partition
is NP-complete even for 6-regular inputs, by Ćustić, Klinz and Woeginger,
*Geometric versions of the three-dimensional assignment problem under
general norms*, Prop. 5.1 (https://doi.org/10.1016/j.disopt.2015.07.002).

The algorithm here tries every partition as an anchor. It aligns each
other partition to the anchor by a separate bipartite assignment that
maximizes label agreements. It evaluates the actual union cost of each
result and returns a cheapest one. This takes at most k(k−1) bipartite
assignments. Every choice of pairwise optimal assignments gives a 7/6 approximation for three partitions and a
(k+2)/4 approximation for k ≥ 2 partitions.

Adding any number of copies of one of the original partitions preserves
the exact decision threshold. Thus the known three-partition hardness
also applies to each fixed number of partitions greater than three.
-/

namespace OMA.S_mo_13364

open Finset
open scoped BigOperators

abbrev Partitions (ρ X L : Type*) := ρ → X → L

abbrev Alignment (ρ L : Type*) := ρ → Equiv.Perm L

def labels {ρ L : Type*} [Fintype ρ] [DecidableEq L] (u : ρ → L) : Finset L :=
  univ.image u

def aligned {ρ X L : Type*} (P : Partitions ρ X L) (σ : Alignment ρ L)
    (x : X) (r : ρ) : L :=
  σ r (P r x)

def unionCost {ρ X L : Type*} [Fintype ρ] [Fintype X] [DecidableEq L]
    (P : Partitions ρ X L) (σ : Alignment ρ L) : ℕ :=
  ∑ x, (labels (aligned P σ x)).card

def disagreement {L : Type*} [DecidableEq L] (u v : L) : ℕ := if u = v then 0 else 1

def pairCost {ρ X L : Type*} [Fintype X] [DecidableEq L]
    (P : Partitions ρ X L) (r j : ρ) (σ : Equiv.Perm L) : ℕ :=
  ∑ x, disagreement (P r x) (σ (P j x))

def AnchorOptimal {ρ X L : Type*} [Fintype X] [DecidableEq L]
    (P : Partitions ρ X L) (r : ρ) (σ : Alignment ρ L) : Prop :=
  σ r = Equiv.refl L ∧ ∀ j π, pairCost P r j (σ j) ≤ pairCost P r j π

def group {ρ X L : Type*} [Fintype ρ] [Fintype X] [DecidableEq L]
    (P : Partitions ρ X L) (σ : Alignment ρ L) (a : L) : Finset X :=
  univ.filter fun x => a ∈ labels (aligned P σ x)

def overlap {ρ X L : Type*} [Fintype X] [DecidableEq L]
    (P : Partitions ρ X L) (r j : ρ) (a b : L) : ℕ :=
  (univ.filter fun x => P r x = a ∧ P j x = b).card

def withCopies {X L τ : Type*} (P : Partitions (Fin 3) X L) (r : Fin 3) :
    Partitions (Fin 3 ⊕ τ) X L :=
  Sum.elim P (fun _ => P r)

theorem main :
    (∀ {ρ X L : Type*} [Fintype ρ] [Fintype X] [Fintype L] [DecidableEq L]
      (P : Partitions ρ X L) (σ : Alignment ρ L),
      unionCost P σ = ∑ a, (group P σ a).card) ∧
    (∀ {ρ X L : Type*} [Fintype ρ] [Fintype X] [DecidableEq L]
      (P : Partitions ρ X L) (σ : Alignment ρ L) (r : ρ),
      ∃ τ : Alignment ρ L, τ r = Equiv.refl L ∧ unionCost P τ = unionCost P σ) ∧
    (∀ {ρ X L : Type*} [Fintype X] [Fintype L] [DecidableEq L]
      (P : Partitions ρ X L) (r j : ρ) (σ : Equiv.Perm L),
      pairCost P r j σ + (∑ b : L, overlap P r j (σ b) b) = Fintype.card X) ∧
    (∀ {ρ X L : Type*} [Fintype X] [Fintype L] [DecidableEq L]
      (P : Partitions ρ X L) (r : ρ), ∃ σ : Alignment ρ L, AnchorOptimal P r σ) ∧
    (∀ {ρ X L : Type*} [Fintype ρ] [Fintype X] [DecidableEq L]
      (P : Partitions ρ X L) (chosen : ρ → Alignment ρ L)
      (reference : Alignment ρ L), 2 ≤ Fintype.card ρ →
      (∀ r, AnchorOptimal P r (chosen r)) →
      ∃ r, 4 * unionCost P (chosen r) ≤ (Fintype.card ρ + 2) * unionCost P reference) ∧
    (∀ {X L : Type*} [Fintype X] [DecidableEq L]
      (P : Partitions (Fin 3) X L) (chosen : Fin 3 → Alignment (Fin 3) L)
      (reference : Alignment (Fin 3) L),
      (∀ r, AnchorOptimal P r (chosen r)) →
      ∃ r, 6 * unionCost P (chosen r) ≤ 7 * unionCost P reference) ∧
    (∀ {X L τ : Type*} [Fintype X] [Fintype τ] [DecidableEq L]
      (P : Partitions (Fin 3) X L) (r : Fin 3) (budget : ℕ),
      (∃ σ : Alignment (Fin 3) L, unionCost P σ ≤ budget) ↔
      (∃ σ : Alignment (Fin 3 ⊕ τ) L, unionCost (withCopies P r) σ ≤ budget)) := by
  sorry

end OMA.S_mo_13364
