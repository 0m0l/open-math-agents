import Mathlib

/-!
# Breaking frustrated cycles under a vertex budget

Source: https://mathoverflow.net/questions/51595

A frustrated simple cycle has no proper list coloring on the subgraph induced
by its vertices, including all chords. The author asks how many such cycles can
be broken by deleting a fixed number of vertices. The posted answer discusses
the related packing and transversal question. For the budgeted objective here,
apply the classical greedy maximum-coverage algorithm of Nemhauser, Wolsey and
Fisher (1978), https://doi.org/10.1007/BF01588971.

Enumerate all cyclic orderings on all vertex subsets of size at least three.
Store the unordered edges of each cycle as well as its vertices. Thus changing
the start or orientation gives the same cycle, while different cycles through
the same vertices still count separately. Enumerating frustrated cycles and
testing their induced subgraphs for list colorability can take exponential time.
Given this table, one algorithm inspects every deletion set within the budget
and returns a true optimum. The other makes one maximum-coverage greedy
choice per budget unit and certifies its approximation against that optimum.
-/

namespace OMA.S_mo_51595

abbrev CycleKey (n : ℕ) := Finset (Fin n) × Finset (Fin n × Fin n)

def edgeList {n : ℕ} (vs : List (Fin n)) : List (Fin n × Fin n) :=
  vs.zip (vs.rotate 1)

def cycleKey {n : ℕ} (vs : List (Fin n)) : CycleKey n :=
  (vs.toFinset, ((edgeList vs).map fun e => (min e.1 e.2, max e.1 e.2)).toFinset)

def orderings (n : ℕ) : Finset (List (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).biUnion fun s =>
    ((s.sort).permutations).toFinset

/-- The functions use an optional color so that vertices outside the cycle
impose no extension condition, even for an empty palette. -/
def listColorable {n c : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → Finset (Fin c)) (vs : List (Fin n)) : Bool :=
  decide (((Finset.univ : Finset (Fin n → Option (Fin c))).filter fun f =>
    (vs.all fun i => (f i).any fun color => decide (color ∈ L i)) &&
    (vs.all fun i => vs.all fun j => !(decide (G.Adj i j)) || decide (f i ≠ f j))).Nonempty)


def cycles {n c : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → Finset (Fin c)) : Finset (CycleKey n) :=
  ((orderings n).filter fun vs =>
    3 ≤ vs.length ∧ (edgeList vs).all (fun e => decide (G.Adj e.1 e.2)) ∧
      listColorable G L vs = false).image cycleKey

def hit {n : ℕ} (C : Finset (CycleKey n)) (S : Finset (Fin n)) :=
  C.filter fun z => ∃ v ∈ S, v ∈ z.1

def gain {n : ℕ} (C : Finset (CycleKey n)) (S : Finset (Fin n)) (v : Fin n) :=
  (C \ hit C S).filter fun z => v ∈ z.1

def best {n : ℕ} (default : Fin n) (score : Fin n → ℕ) : Fin n :=
  (List.finRange n).foldl (fun a v => if score a ≤ score v then v else a) default

def greedy {n : ℕ} (C : Finset (CycleKey n)) (default : Fin n) : ℕ → Finset (Fin n)
  | 0 => ∅
  | t + 1 =>
    let S := greedy C default t
    insert (best default fun v => (gain C S v).card) S

/-- Each candidate is a subsequence of the vertex list of an allowed length. -/
def candidates (n k : ℕ) : List (Finset (Fin n)) :=
  (List.range (min k n + 1)).flatMap fun j =>
    ((List.finRange n).sublistsLen j).map List.toFinset

def optimum {n : ℕ} (C : Finset (CycleKey n)) (k : ℕ) : Finset (Fin n) :=
  (candidates n k).foldl
    (fun a b => if (hit C a).card ≤ (hit C b).card then b else a) ∅

theorem main : ∀ (n c : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → Finset (Fin c)) (v₀ : Fin n) (k : ℕ), 0 < k →
    let C := cycles G L
    let S := greedy C v₀ k
    let O := optimum C k
    O.card ≤ k ∧ (∀ T : Finset (Fin n), T.card ≤ k → (hit C T).card ≤ (hit C O).card) ∧
    S.card ≤ k ∧ (1 - (1 - 1 / (k : ℚ)) ^ k) * (hit C O).card ≤ ((hit C S).card : ℚ) := by
  sorry

end OMA.S_mo_51595
