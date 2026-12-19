import Mathlib

/-!
# Finding the decorated permutation of a non-reduced plabic graph

Source: https://mathoverflow.net/questions/375807
Credit: @seionwon

All boundary vertices are black and carry their cyclic labels. White and interior
black vertices have cardinalities m+k and m. A positive matching monomial cannot
cancel, so the support of the Plücker coordinates is exactly the support of the
boundary matchings. The standard necklace takes the lexicographically first
support in each rotated boundary order. Equivalently it maximizes the occupancy
of every prefix. Postnikov's Section 16 reads an exchanged label j as π(i)=j,
and colors a fixed point black when absent and white when present.
https://arxiv.org/abs/math/0609764

The proposed rule traces alternating edges from a single matching and chooses
the earliest reachable vacant boundary vertex. The graph may have digons and
internal cycles. Its bipartite incidence and cyclic boundary order suffice.
Parallel incidences have the same matching support and reachability. The proof
applies to every disk embedding of the given data.
-/

open Finset

namespace OMA.S_mo_375807

variable {W B : Type*} [Fintype W] [Fintype B] [DecidableEq B]
    {E : W → B → Prop} {core : Finset B}

/-- All white vertices are matched. Every designated interior black vertex must be covered. -/
structure Matching (E : W → B → Prop) (core : Finset B) where
  pos : W ↪ B
  edge : ∀ w, E w (pos w)
  covers : core ⊆ univ.map pos

namespace Matching
def occupied (M : Matching E core) : Finset B := univ.map M.pos

/-- A black-to-black step traverses a matched edge backwards to its white vertex,
then follows any incident edge from that white vertex. -/
def step (M : Matching E core) (a b : B) : Prop := ∃ w, M.pos w = a ∧ E w b

def path (M : Matching E core) : B → B → Prop := Relation.ReflTransGen M.step

/-- A path from a removable occupied black vertex to a vacant one. -/
def pivot (M : Matching E core) (u v : B) : Prop :=
  u ∈ M.occupied ∧ u ∉ core ∧ v ∉ M.occupied ∧ M.path u v

/-- Prefix-optimality is the standard greedy characterization of the boundary
basis in the Grassmann necklace. Including all interior vertices adds a constant. -/
def maximizes (M : Matching E core) (T : Finset B) : Prop :=
  ∀ N : Matching E core, (N.occupied ∩ T).card ≤ (M.occupied ∩ T).card

/-- A graph search detects whether any admissible path improves this prefix. -/
def locallyMaximal (M : Matching E core) (T : Finset B) : Prop :=
  ∀ u ∉ T, ∀ v ∈ T, ¬ M.pivot u v

/-- The disk order after the departing boundary vertex is encoded by increasing
ranks. Its proper prefixes omit that vertex, including when their length is maximal. -/
def sweepPrefix (core : Finset B) (u : B) (rank : B → ℕ) (t : ℕ) : Finset B :=
  core ∪ univ.filter (fun b => b ≠ u ∧ rank b < t)

/-- A fixed loop/coloop keeps the old occupied set. A nonfixed arrow exchanges
its tail for the earliest reachable unoccupied boundary vertex in the disk order. -/
def sweepStep (M : Matching E core) (u : B) (rank : B → ℕ) (D : Finset B) : Prop :=
  ((∀ v, ¬ M.pivot u v) ∧ D = M.occupied) ∨
    ∃ v, M.pivot u v ∧ (∀ v', M.pivot u v' → rank v ≤ rank v') ∧
      D = insert v (M.occupied.erase u)
end Matching

/-- A fixed point has its color in Postnikov's convention of Section 16.
A nonfixed arrow carries the label of its destination. -/
inductive BoundaryArrow (B : Type*) where
  | black
  | white
  | toVertex (v : B)
  deriving DecidableEq

namespace Matching
def pathArrow (M : Matching E core) (u : B) (rank : B → ℕ) : BoundaryArrow B → Prop
  | .black => u ∉ M.occupied
  | .white => u ∈ M.occupied ∧ ∀ v, ¬ M.pivot u v
  | .toVertex v => M.pivot u v ∧ ∀ b, M.pivot u b → rank v ≤ rank b

def necklaceArrow (M N : Matching E core) (u : B) : BoundaryArrow B → Prop
  | .black => u ∉ M.occupied ∧ N.occupied = M.occupied
  | .white => u ∈ M.occupied ∧ N.occupied = M.occupied
  | .toVertex v => u ∈ M.occupied ∧ v ∉ M.occupied ∧
      N.occupied = insert v (M.occupied.erase u)
end Matching

/-- On boundary vertices the ranks are ordered i+1,...,n-1,0,...,i.
Distinct ranks assigned to interior vertices do not enter boundary comparisons. -/
def diskRank {n m : ℕ} (i : Fin n) : Fin n ⊕ Fin m → ℕ
  | .inl j => if i.val < j.val then j.val else n+j.val
  | .inr j => 2*n+j.val

def interior (n m : ℕ) : Finset (Fin n ⊕ Fin m) := univ.map Function.Embedding.inr

/-- The alternating boundary rule and its agreement with every canonical next necklace basis. -/
theorem main :
    ∀ (m n k : ℕ) (i : Fin n)
    (E : Fin (m+k) → (Fin n ⊕ Fin m) → Prop) (_seed : Matching E (interior n m)),
  let u : Fin n ⊕ Fin m := Sum.inl i
  let rank := diskRank (m:=m) i
  let P := Matching.sweepPrefix (interior n m) u rank
  (∃ M : Matching E (interior n m), ∀ t, M.locallyMaximal (insert u (P t))) ∧
  (∀ (M : Matching E (interior n m)) (t : ℕ),
    M.locallyMaximal (insert u (P t)) ↔ M.maximizes (insert u (P t))) ∧
  ∀ M : Matching E (interior n m), (∀ t, M.locallyMaximal (insert u (P t))) →
    (∃ N : Matching E (interior n m), M.sweepStep u rank N.occupied ∧
      ∀ t, N.maximizes (P t)) ∧
    (∀ N : Matching E (interior n m), (∀ t, N.maximizes (P t)) →
      (∃! a, M.pathArrow u rank a) ∧
        ∀ a, M.pathArrow u rank a ↔ M.necklaceArrow N u a) := by
  sorry

end OMA.S_mo_375807
