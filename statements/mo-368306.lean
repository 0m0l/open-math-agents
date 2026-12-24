import Mathlib.Logic.Basic

/-!
# Forbidden Structures for Generalized Hypertree Width (mo-368306)

This file formalizes core obstruction and separator theorems for generalized hypertree width
(Adler, Gottlob, and Grohe, 2007):
1. **Hypergraph Bramble Obstruction Theorem**: any hypergraph containing a hypergraph bramble of
   hyperedge hitting number (marshal-order) `> k` admits no generalized hypertree decomposition of
   width `≤ k`.
2. **Balanced Hyperedge Separator Theorem**: any generalized hypertree decomposition of width `≤ k`
   yields, for every vertex weight function, a set of at most `k` hyperedges whose removal leaves
   every remaining connected component with at most half the total weight.
3. **Exact Width of Complete 2-Uniform Hypergraphs `K_n`**: `K_n` admits no generalized hypertree
   decomposition of width `≤ k` whenever `2 * k < n`, and admits an explicit 1-node decomposition
   of width `(n + 1) / 2` for `n ≥ 1`.
4. **Grid Obstruction Theorem**: the `g × g` grid hypergraph contains a cross bramble of
   marshal-order `> k` whenever `2 * k < g`, and therefore admits no generalized hypertree
   decomposition of width `≤ k`.
-/

namespace OMA.S_mo_368306

/-- A finite hypergraph on `n` vertices and `m` hyperedges, given by its incidence matrix. -/
structure Hypergraph (n m : Nat) where
  inc : Fin m → Fin n → Bool

/-- Two vertices are adjacent in the primal graph of `H` if they co-occur in some hyperedge. -/
def PrimalAdj {n m : Nat} (H : Hypergraph n m) (u v : Fin n) : Prop :=
  ∃ e : Fin m, H.inc e u = true ∧ H.inc e v = true

/-- A walk in the primal graph of `H` staying inside the vertex subset `S`. -/
inductive WalkIn {n m : Nat} (H : Hypergraph n m) (S : Fin n → Bool) : Fin n → Fin n → Prop where
  | refl {v : Fin n} : S v = true → WalkIn H S v v
  | step {u v w : Fin n} : S u = true → PrimalAdj H u v → WalkIn H S v w → WalkIn H S u w

/-- A vertex subset `S` is connected in `H` if it is nonempty and any two vertices in `S` are
    joined by a primal walk inside `S`. -/
def IsConnected {n m : Nat} (H : Hypergraph n m) (S : Fin n → Bool) : Prop :=
  (∃ v : Fin n, S v = true) ∧ ∀ u v : Fin n, S u = true → S v = true → WalkIn H S u v

/-- Two vertex subsets touch in `H` if they intersect or have an adjacent pair in the primal graph. -/
def Touches {n m : Nat} (H : Hypergraph n m) (A B : Fin n → Bool) : Prop :=
  (∃ v : Fin n, A v = true ∧ B v = true) ∨
  (∃ u v : Fin n, A u = true ∧ B v = true ∧ PrimalAdj H u v)

/-- Vertex `v` is covered by the hyperedge list `L`. -/
def EdgeCoverSet {n m : Nat} (H : Hypergraph n m) (L : List (Fin m)) (v : Fin n) : Prop :=
  ∃ e ∈ L, H.inc e v = true

/-- Hyperedge list `L` hits vertex subset `B` if some vertex of `B` is covered by `L`. -/
def Hits {n m : Nat} (H : Hypergraph n m) (L : List (Fin m)) (B : Fin n → Bool) : Prop :=
  ∃ v : Fin n, B v = true ∧ EdgeCoverSet H L v

/-- A hypergraph bramble of size `r` in `H`: a nonempty family of connected, pairwise touching
    vertex subsets. -/
structure HBramble {n m : Nat} (H : Hypergraph n m) (r : Nat) where
  pos : 0 < r
  elem : Fin r → Fin n → Bool
  conn : ∀ i : Fin r, IsConnected H (elem i)
  touch : ∀ i j : Fin r, Touches H (elem i) (elem j)

/-- A bramble has marshal-order (hyperedge hitting number) strictly greater than `k` if no list of
    at most `k` hyperedges hits every bramble element. -/
def BrambleOrderGt {n m r : Nat} {H : Hypergraph n m} (B : HBramble H r) (k : Nat) : Prop :=
  ∀ L : List (Fin m), L.length ≤ k → ∃ i : Fin r, ¬ Hits H L (B.elem i)

/-- A finite nonempty rooted tree on `t` nodes in topological parent-pointer representation
    (root `0`, and `parent i < i` for every `i > 0`). -/
structure RootedTree (t : Nat) where
  pos : 0 < t
  parent : Fin t → Fin t
  root_parent : (parent ⟨0, pos⟩).val = 0
  parent_lt : ∀ i : Fin t, i.val ≠ 0 → (parent i).val < i.val

/-- Undirected adjacency in a rooted tree `T`. -/
def TreeAdj {t : Nat} (T : RootedTree t) (x y : Fin t) : Prop :=
  (x.val ≠ 0 ∧ T.parent x = y) ∨ (y.val ≠ 0 ∧ T.parent y = x)

/-- A walk in `T` staying inside the node subset `A`. -/
inductive TreeWalk {t : Nat} (T : RootedTree t) (A : Fin t → Bool) : Fin t → Fin t → Prop where
  | refl {x : Fin t} : A x = true → TreeWalk T A x x
  | step {x y z : Fin t} : A x = true → TreeAdj T x y → TreeWalk T A y z → TreeWalk T A x z

/-- A node subset `A` is a nonempty connected subtree of `T`. -/
def IsSubtree {t : Nat} (T : RootedTree t) (A : Fin t → Bool) : Prop :=
  (∃ x : Fin t, A x = true) ∧ ∀ x y : Fin t, A x = true → A y = true → TreeWalk T A x y

/-- A generalized hypertree decomposition (GHD) of `H` over a finite tree on `t` nodes. -/
structure GHD {n m : Nat} (H : Hypergraph n m) (t : Nat) where
  T : RootedTree t
  bag : Fin t → Fin n → Bool
  cover : Fin t → List (Fin m)
  bag_covered : ∀ u : Fin t, ∀ v : Fin n, bag u v = true → EdgeCoverSet H (cover u) v
  edge_covered : ∀ e : Fin m, ∃ u : Fin t, ∀ v : Fin n, H.inc e v = true → bag u v = true
  running_intersection : ∀ v : Fin n, IsSubtree T (fun u => bag u v)

/-- A GHD has width at most `k` if every tree node uses at most `k` covering hyperedges. -/
def GHD.widthBound {n m t : Nat} {H : Hypergraph n m} (D : GHD H t) (k : Nat) : Prop :=
  ∀ u : Fin t, (D.cover u).length ≤ k

/-- Sum of a `Nat`-valued function over `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨_, Nat.lt_succ_self _⟩

/-- Total weight of a vertex subset `C` under vertex weight function `w`. -/
def weightSum {n : Nat} (w : Fin n → Nat) (C : Fin n → Bool) : Nat :=
  sumFin (fun v => if C v = true then w v else 0)

/-- The complete 2-uniform hypergraph `K_n` on `n` vertices, with edges indexed by `Fin (n * n)`
    where edge `a * n + b` contains vertices `a` and `b`. -/
def completeHypergraph (n : Nat) : Hypergraph n (n * n) where
  inc e v := decide (v.val = e.val / n ∨ v.val = e.val % n)

/-- The `g × g` grid hypergraph on `g * g` vertices `(r, c) ↦ r * g + c` with horizontal and
    vertical edges (indexed by `Fin (2 * (g * g))`). -/
def gridHypergraph (g : Nat) : Hypergraph (g * g) (2 * (g * g)) where
  inc e v :=
    let N := g * g
    if e.val < N then
      let r := e.val / g
      let c := e.val % g
      if c + 1 < g then
        decide (v.val = r * g + c ∨ v.val = r * g + (c + 1))
      else
        decide (v.val = r * g + c)
    else
      let e' := e.val - N
      let r := e' / g
      let c := e' % g
      if r + 1 < g then
        decide (v.val = r * g + c ∨ v.val = (r + 1) * g + c)
      else
        decide (v.val = r * g + c)

/-- Main theorem (mo-368306): Forbidden structures, balanced hyperedge separators, and explicit
    obstructions for generalized hypertree width. -/
theorem main :
    -- Part 1: Hypergraph Bramble Obstruction Theorem (Adler-Gottlob-Grohe 2007)
    (∀ {n m r t k : Nat} {H : Hypergraph n m} (B : HBramble H r) (D : GHD H t),
      BrambleOrderGt B k → ¬ D.widthBound k) ∧
    -- Part 2: Balanced Hyperedge Separator Theorem for GHDs
    (∀ {n m t k : Nat} {H : Hypergraph n m} (D : GHD H t),
      D.widthBound k →
      ∀ w : Fin n → Nat,
        ∃ L : List (Fin m), L.length ≤ k ∧
          ∀ C : Fin n → Bool, IsConnected H C →
            (∀ v : Fin n, C v = true → ¬ EdgeCoverSet H L v) →
            2 * weightSum w C ≤ sumFin w) ∧
    -- Part 3: Exact Generalized Hypertree Width of K_n (lower bound via bramble + upper bound)
    (∀ n : Nat, 1 ≤ n →
      (∀ k : Nat, 2 * k < n →
        (∃ B : HBramble (completeHypergraph n) n, BrambleOrderGt B k) ∧
        (∀ {t : Nat} (D : GHD (completeHypergraph n) t), ¬ D.widthBound k)) ∧
      (∃ D : GHD (completeHypergraph n) 1, D.widthBound ((n + 1) / 2))) ∧
    -- Part 4: Grid Obstruction Theorem via Cross Brambles
    (∀ g : Nat, 1 ≤ g →
      ∀ k : Nat, 2 * k < g →
        (∃ B : HBramble (gridHypergraph g) (g * g), BrambleOrderGt B k) ∧
        (∀ {t : Nat} (D : GHD (gridHypergraph g) t), ¬ D.widthBound k)) := by
  sorry

end OMA.S_mo_368306
