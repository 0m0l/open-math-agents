import Mathlib

/-!
# Minimum branching in backtracking proofs, MathOverflow 23504

https://mathoverflow.net/questions/23504. Submitted by @sturdy4days.

Consider the SAT case with a decision on one Boolean variable at each
internal node, exhaustive clause propagation at no branching cost, and
no learning. If there are S such decisions, there are 2S+1 nodes
including conflict leaves. We verify the propagation interpretation by
bounding the number of simultaneous pruning passes.

The reduction below preserves the precise optimum from minimum weight
monotone circuit satisfiability, even on unsatisfiable CNFs with at most
three literals per clause and at most three clauses per variable.
The arity-two Horn-rule presentation allows sharing and even cycles.
Acyclic AND/OR circuits are the standard special case. In particular a
tree with at most k decisions exists iff some input of weight at
most k activates the output. The parameterized hardness interpretation
uses the classical W[P]-completeness of weighted monotone circuit SAT.
-/

namespace OMA.S_mo_23504

noncomputable section

open Finset
open scoped Classical

abbrev Clause (V : Type) := Finset (V × Bool)
abbrev CNF (V : Type) := Finset (Clause V)
abbrev Dom (V : Type) := V → Bool → Prop

/-- A nonempty subdomain in which every value has support in every clause.
When testing a value b for v, a supporting literal on v itself must have sign b. -/
def Stable {V : Type} (F : CNF V) (A : Dom V) : Prop :=
  (∀ v, ∃ b, A v b) ∧
  ∀ C ∈ F, ∀ v b, A v b → ∃ p ∈ C, A p.1 p.2 ∧ (p.1 = v → p.2 = b)

def restrict {V : Type} (D : Dom V) (v : V) (b : Bool) : Dom V :=
  fun w t => D w t ∧ (w = v → t = b)

def Live {V : Type} (F : CNF V) (D : Dom V) : Prop :=
  ∃ A, Stable F A ∧ A ≤ D

/-- The union of stable subdomains is the result of exhaustive propagation.
A split needs both values to survive. Cost counts binary decisions. -/
inductive Tree {V : Type} (F : CNF V) : Dom V → ℕ → Prop
  | conflict {D : Dom V} (h : ¬ Live F D) : Tree F D 0
  | split {D : Dom V} (v : V) {l r : ℕ}
      (h : ∀ b, ∃ A, Stable F A ∧ A ≤ D ∧ A v b)
      (left : Tree F (restrict D v false) l)
      (right : Tree F (restrict D v true) r) :
      Tree F D (l + r + 1)

def Thin {V : Type} (F : CNF V) : Prop :=
  (∀ C ∈ F, C.card ≤ 3) ∧
  (∀ v : V, (F.filter fun C => ∃ b, (v, b) ∈ C).card ≤ 3)

/-- A monotone circuit in Horn form. A triple (a,b,c) lets a and b activate c.
OR uses two rules with repeated antecedent. Sharing and even cycles are allowed. -/
structure Circuit (n : ℕ) where
  inputs : Finset (Fin n)
  rules : Finset (Fin n × Fin n × Fin n)
  out : Fin n

def Closed {n : ℕ} (C : Circuit n) (s : Fin n → Prop) : Prop :=
  ∀ p ∈ C.rules, s p.1 → s p.2.1 → s p.2.2

/-- Membership in the least rule-closed superset of the active inputs S. -/
def Accepts {n : ℕ} (C : Circuit n) (S : Finset (Fin n)) : Prop :=
  ∀ s : Fin n → Prop, Closed C s → (∀ i ∈ S, s i) → s C.out

abbrev Var (n : ℕ) := Fin n × Fin 5

/-- For each input, slots 0 and 1 implement a forced bit and helper,
slots 2 and 3 protect it against backwards propagation, and slot 4
is the actual circuit signal. -/
def gadget {n : ℕ} (i : Fin n) : CNF (Var n) :=
  { {((i,0),true), ((i,1),true)},
    {((i,0),true), ((i,1),false)},
    {((i,0),false), ((i,2),true)},
    {((i,0),false), ((i,3),true)},
    {((i,2),false), ((i,3),false), ((i,4),true)} }

def gate {n : ℕ} (p : Fin n × Fin n × Fin n) : Clause (Var n) :=
  {((p.1,4),false), ((p.2.1,4),false), ((p.2.2,4),true)}

def formula {n : ℕ} (C : Circuit n) : CNF (Var n) :=
  insert {((C.out,4),false)} ((C.rules.image gate) ∪ C.inputs.biUnion gadget)

/-- One copy of every variable per clause, linked in cyclic order.
The particular enumeration of the clauses does not matter. -/
def clauseNext {V : Type} (F : CNF V) : Equiv.Perm (↥F) :=
  (univ : Finset (↥F)).toList.formPerm

def localClause {V : Type} (F : CNF V) (i : ↥F) : Clause (V × ↥F) :=
  i.val.image fun p => ((p.1, i), p.2)

def wireClause {V : Type} (F : CNF V) (q : V × ↥F) : Clause (V × ↥F) :=
  {(q,false), ((q.1,clauseNext F q.2),true)}

def cycle {V : Type} [Fintype V] (F : CNF V) : CNF (V × ↥F) :=
  univ.image (localClause F) ∪ univ.image (wireClause F)

/-- Simultaneously remove values unsupported by at least one clause. -/
def prune {V : Type} (F : CNF V) (D : Dom V) : Dom V :=
  fun v b => D v b ∧ ∀ C ∈ F, ∃ p ∈ C, D p.1 p.2 ∧ (p.1 = v → p.2 = b)

def unsat {V : Type} (F : CNF V) : Prop :=
  ¬ ∃ x : V → Bool, ∀ C ∈ F, ∃ p ∈ C, x p.1 = p.2

def compiled {n : ℕ} (C : Circuit n) := cycle (formula C)

theorem main :
    (∀ (V : Type) [Fintype V] (F : CNF V) (D : Dom V),
      let P := (prune F)^[2 * Fintype.card V] D
      prune F P = P ∧ P ≤ D ∧
        (Live F D ↔ ∀ v, ∃ b, P v b) ∧
        (Live F D → Stable F P ∧ ∀ A, Stable F A → A ≤ D → A ≤ P)) ∧
    (∀ (V : Type) (F : CNF V) (k : ℕ), Tree F ⊤ k → unsat F) ∧
    ∀ {n : ℕ} (C : Circuit n),
      Thin (compiled C) ∧
      (compiled C).card ≤ (1 + 5 * n) * (1 + C.rules.card + 5 * C.inputs.card) ∧
      (Accepts C C.inputs → unsat (compiled C)) ∧
      (∀ k : ℕ, (∃ m ≤ k, Tree (compiled C) ⊤ m) ↔
           ∃ S ⊆ C.inputs, S.card ≤ k ∧ Accepts C S) := by
  sorry

end

end OMA.S_mo_23504
