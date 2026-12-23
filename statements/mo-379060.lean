import Mathlib

/-!
# Computational complexity of Louvain with sequential full sweeps

Source: https://mathoverflow.net/questions/379060 (AHQ, CC BY-SA 4.0).
Algorithm: Blondel et al., Fast unfolding of communities in large networks,
§2, https://arxiv.org/abs/0803.0476
Credit: @sturdy4days

Use symmetric nonnegative integer weights with total adjacency mass W = 2m.
Modularity is potential divided by W² for W positive. A visit removes a vertex
for the purpose of scoring communities, then uses a highest-scoring adjacent
community only if the move improves modularity strictly. The old label is always
an option. We allow any tie breaking among optimal improvements. A full sweep
visits each vertex once, in increasing order of its rank. Thus at each visit,
earlier labels are already the output labels and the rest are still the inputs.
Sweep specifically denotes a productive full sweep.

The first part proves the exact gain formula, invariance under aggregation,
and at most W² successful moves over all levels, even allowing arbitrary
strict improvements. In the standard implementation one unsuccessful sweep
ends each level and only a productive level leads to a new level. Thus there
are at most 2W²+1 sweeps. Adjacency lists and running community volumes give
O(N+W) operations per sweep or aggregation with unit-cost word arithmetic
and indexed accumulation. This is an upper bound, with no sharpness claim.

The second part exhibits sparse graphs with weights one and two where a fixed
visiting order requires quadratically many vertex visits already in the first
local-moving phase. The graph has three stars and a path, with links to the
first two hubs on all path vertices except for one missing link at the end.
The third star dilutes the modularity correction. We specify every output of
the initial 1+⌊n/8⌋ productive sweeps, from singleton labels. For the family
N² ≤ 1100 times the visits in this prefix. This concerns the original exact
full-sweep rule, excluding early cutoffs and active-queue variants.
-/

noncomputable section

namespace OMA.S_mo_379060

section General

variable {V : Type} [Fintype V] [DecidableEq V]

def degree (w : V → V → ℤ) (i : V) : ℤ := ∑ j, w i j

def mass (w : V → V → ℤ) : ℤ := ∑ i, degree w i

def links (w : V → V → ℤ) (p : V → V) (i c : V) : ℤ :=
  ∑ j, if j ≠ i ∧ p j = c then w i j else 0

def vol (w : V → V → ℤ) (p : V → V) (i c : V) : ℤ :=
  ∑ j, if j ≠ i ∧ p j = c then degree w j else 0

def score (w : V → V → ℤ) (p : V → V) (i c : V) : ℤ :=
  mass w * links w p i c - degree w i * vol w p i c

def Best (w : V → V → ℤ) (p : V → V) (i c : V) : Prop :=
  (c ≠ p i → 0 < links w p i c ∧ score w p i (p i) < score w p i c) ∧
  ∀ d, d = p i ∨ 0 < links w p i d → score w p i d ≤ score w p i c

def Sweep (w : V → V → ℤ) (rank : V → ℕ) (p q : V → V) : Prop :=
  p ≠ q ∧ ∀ i, Best w (fun j => if rank j < rank i then q j else p j) i (q i)

end General

abbrev Leaf (n : ℕ) := Fin (4*n) ⊕ Fin (4*n) ⊕ Fin (128*n)
abbrev Node (n : ℕ) := Leaf n ⊕ Fin 3 ⊕ Fin n

variable {n : ℕ}

def leaf (l : Leaf n) : Node n := Sum.inl l
def hub (h : Fin 3) : Node n := Sum.inr (Sum.inl h)
def site (i : Fin n) : Node n := Sum.inr (Sum.inr i)

def owner : Leaf n → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def attach (h : Fin 3) (i : Fin n) : ℤ :=
  if h = 1 ∨ (h = 0 ∧ i.val + 1 < n) then 2 else 0

def net (n : ℕ) : Node n → Node n → ℤ
  | .inl l, .inr (.inl h) => if owner l = h then 1 else 0
  | .inr (.inl h), .inl l => if owner l = h then 1 else 0
  | .inr (.inl h), .inr (.inr i) => attach h i
  | .inr (.inr i), .inr (.inl h) => attach h i
  | .inr (.inr i), .inr (.inr j) =>
    if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
  | _, _ => 0

def Anchored (p : Node n → Node n) : Prop :=
  (∀ l, p (leaf l) = hub (owner l)) ∧ (∀ h, p (hub h) = hub h)

/-- One fixed sequence, with all leaves first, then the three hubs, then
the path in increasing order. -/
def visit (n : ℕ) : Node n → ℕ
  | .inl (.inl i) => i
  | .inl (.inr (.inl i)) => 4*n + i
  | .inl (.inr (.inr i)) => 8*n + i
  | .inr (.inl h) => 136*n + h
  | .inr (.inr i) => 136*n + 3 + i

/-- At sweep number k, counting from one, the last k path vertices carry
the label of the second hub. We make the assertion only for the specified
initial sweeps. -/
def labels (n : ℕ) : ℕ → Node n → Node n
  | 0, i => i
  | _ + 1, .inl l => hub (owner l)
  | _ + 1, .inr (.inl h) => hub h
  | k + 1, .inr (.inr i) => if i.val + k + 1 < n then hub 0 else hub 1

section Upper

/-- Modularity times the square of total mass. Undirected edges contribute
twice. A diagonal entry records the weight in its entire diagonal block. -/
def potential {N : ℕ} (w : Fin N → Fin N → ℤ) (p : Fin N → Fin N) : ℤ :=
  ∑ i, ∑ j, if p i = p j then mass w * w i j - degree w i * degree w j else 0

/-- Sum the weights in each ordered pair of communities, including the diagonal. -/
def aggregate {N M : ℕ} (w : Fin N → Fin N → ℤ) (q : Fin N → Fin M)
    (a b : Fin M) : ℤ :=
  ∑ i, ∑ j, if q i = a ∧ q j = b then w i j else 0

/-- Finite run prefixes, counting successful single-vertex moves. Allowing
any strict gain covers all choices among best moves and any visiting order.
The aggregation labels enumerate precisely the current communities. -/
inductive Run : {N : ℕ} → (Fin N → Fin N → ℤ) → (Fin N → Fin N) → ℕ → Prop
  | stop {N : ℕ} (w : Fin N → Fin N → ℤ) (p : Fin N → Fin N) : Run w p 0
  | move {N t : ℕ} {w : Fin N → Fin N → ℤ} {p : Fin N → Fin N} (i c : Fin N)
      (gain : score w p i (p i) < score w p i c)
      (tail : Run w (Function.update p i c) t) : Run w p (t + 1)
  | group {N M t : ℕ} {w : Fin N → Fin N → ℤ} {p : Fin N → Fin N} (q : Fin N → Fin M)
      (onto : Function.Surjective q) (labels : ∀ i j, p i = p j ↔ q i = q j)
      (tail : Run (aggregate w q) id t) : Run w p t

end Upper

theorem main :
    (∀ (N : ℕ) (w : Fin N → Fin N → ℤ), (∀ i j, w i j = w j i) →
      (∀ i j, 0 ≤ w i j) →
      (∀ (p : Fin N → Fin N) (i c : Fin N),
        potential w (Function.update p i c) - potential w p =
          2 * (score w p i c - score w p i (p i))) ∧
      (∀ (M : ℕ) (p : Fin N → Fin N) (q : Fin N → Fin M),
        (∀ i j, p i = p j ↔ q i = q j) → potential (aggregate w q) id = potential w p) ∧
      (∀ (p : Fin N → Fin N) (t : ℕ), Run w p t → (t : ℤ) ≤ mass w ^ 2)) ∧
    (∀ n : ℕ, 8 ≤ n →
      Fintype.card (Node n) = 137 * n + 3 ∧
      (∀ i j, net n i j = net n j i) ∧ (∀ i, net n i i = 0) ∧
      (∀ i j, 0 ≤ net n i j ∧ net n i j ≤ 2) ∧
      (256 * (n:ℤ) ≤ mass (net n) ∧ mass (net n) ≤ 282 * (n:ℤ)) ∧
      Function.Injective (visit n) ∧ labels n 0 = id ∧
      (∀ k : ℕ, k ≤ n / 8 →
        Sweep (net n) (visit n) (labels n k) (labels n (k + 1))) ∧
      Fintype.card (Node n) ^ 2 ≤ 1100 * ((n / 8 + 1) * Fintype.card (Node n))) := by
  sorry

end OMA.S_mo_379060

end
