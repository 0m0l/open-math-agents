import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A compact binary formulation for minimum-weight undirected cycle covers

Source: Manfred Weis, https://mathoverflow.net/questions/338121 .
For simple undirected graphs, a spanning 2-factor is a collection of disjoint
cycles through all vertices. The model stores one binary variable per edge and
one degree equation at each vertex. A valid blossom cut is written as the
disagreement of the chosen crossing edges with an odd set of crossing edges.
On a six-vertex triangular prism the degree-only LP has optimum 3 and the
integer problem optimum 4. Thus an LP method needs odd-set cuts or branching.
The result does not assert a backend or a universal ordering of running times.
-/

namespace OMA.S_mo_338121

structure Graph (n m : ℕ) where
  left : Fin m → Fin n
  right : Fin m → Fin n
  ordered : ∀ e, left e < right e
  distinct : Function.Injective (fun e => (left e,right e))

def endpoints {n m} (G : Graph n m) (v : Fin n) (e : Fin m) : ℕ :=
  (if G.left e = v then 1 else 0) + (if G.right e = v then 1 else 0)

def Cover {n m} (G : Graph n m) (s : Finset (Fin m)) : Prop :=
  ∀ v, ∑ e ∈ s, endpoints G v e = 2

def BinaryModel {n m} (G : Graph n m) (x : Fin m → ℕ) : Prop :=
  (∀ e, x e ≤ 1) ∧ ∀ v, ∑ e, x e * endpoints G v e = 2

def cut {n m} (G : Graph n m) (w : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun e => (G.left e ∈ w ∧ G.right e ∉ w) ∨
    (G.left e ∉ w ∧ G.right e ∈ w)

def prismRows (x : Fin 9 → ℚ) : Prop :=
  x 0 + x 2 + x 6 = 2 ∧ x 0 + x 1 + x 7 = 2 ∧ x 1 + x 2 + x 8 = 2 ∧
  x 3 + x 5 + x 6 = 2 ∧ x 3 + x 4 + x 7 = 2 ∧ x 4 + x 5 + x 8 = 2

def prismCost (x : Fin 9 → ℚ) : ℚ := x 0 + x 1 + x 2 + x 3 + x 4 + x 5

theorem main :
    (∀ n m (G : Graph n m) (weight : Fin m → ℚ) (x : Fin m → ℕ),
      BinaryModel G x ↔ ∃ s : Finset (Fin m), Cover G s ∧
        (∀ e, x e = if e ∈ s then 1 else 0) ∧
        ∑ e, (x e : ℚ) * weight e = ∑ e ∈ s, weight e) ∧
    (∀ n m (G : Graph n m) (s : Finset (Fin m)), Cover G s →
      ∀ w : Finset (Fin n), Even (s ∩ cut G w).card ∧
        ∀ f : Finset (Fin m), f ⊆ cut G w → Odd f.card →
          ((s ∩ cut G w) \ f ∪ (f \ s)).Nonempty) ∧
    IsLeast {c : ℚ | ∃ x : Fin 9 → ℚ, prismRows x ∧
      (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ prismCost x = c} 3 ∧
    IsLeast {c : ℚ | ∃ x : Fin 9 → ℚ, prismRows x ∧
      (∀ e, x e = 0 ∨ x e = 1) ∧ prismCost x = c} 4 := by
  sorry

end OMA.S_mo_338121
