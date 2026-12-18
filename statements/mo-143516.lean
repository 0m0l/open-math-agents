import Mathlib

/-!
Source: https://mathoverflow.net/questions/143516

The question asks for a hardness proof for minimizing the number of edges crossing
a bipartition divided by the product of the sizes of its parts, for a finite simple
undirected unweighted graph. The decision form asks if the minimum is at most a
given rational threshold. Both parts of a cut must be nonempty.

We give the polynomial-time many-one reduction from Max Cut, the standard
NP-complete problem, in Lemma 14 of Bonsma, Broersma, Patel and Pyatkin,
The complexity of finding uniform sparsest cuts in various graph classes,
J. Discrete Algorithms 14 (2012), DOI 10.1016/j.jda.2011.12.008.
The block size below is slightly enlarged to simplify the edge-count bounds.

The input is an explicit symmetric Boolean adjacency matrix with zero diagonal.
The reduction is a uniform projection of this matrix. Its output has exactly
(2n(2n²+2)) vertices. For each ordered pair of output vertices the projection
writes a constant or the negation of one input bit, using only comparisons of
the vertex coordinates. Thus enumerating the output matrix takes polynomial
time in the explicit input size. The threshold uses a fixed number of integer
arithmetic operations on the encoded vertex count and Max Cut threshold.
A positive source vertex count suffices, since empty Max Cut inputs can be handled
by an isolated vertex. We allow every natural Max Cut threshold. Signed numerators
allow thresholds outside the range of feasible cuts and avoid truncated subtraction.
The directed crossing count counts each undirected crossing edge twice, so the
factor of two is included in both decision predicates.
-/

namespace OMA.S_mo_143516

def Valid {V : Type} (A : V → V → Bool) : Prop :=
  (∀ u v, A u v = A v u) ∧ ∀ u, A u u = false

def sideSize {V : Type} [Fintype V] (s : V → Bool) (b : Bool) : ℕ :=
  ∑ u, if s u = b then 1 else 0

def doubleCut {V : Type} [Fintype V] (A : V → V → Bool) (s : V → Bool) : ℕ :=
  ∑ u, ∑ v, if A u v = true ∧ s u ≠ s v then 1 else 0

def MaxCut {n : ℕ} (A : Fin n → Fin n → Bool) (k : ℕ) : Prop :=
  ∃ s : Fin n → Bool, 2 * k ≤ doubleCut A s

/-- The rational threshold is q / d. The two side sizes must be positive. -/
def SparsestCut {V : Type} [Fintype V] (A : V → V → Bool) (q : ℤ) (d : ℕ) : Prop :=
  ∃ s : V → Bool, 0 < sideSize s false ∧ 0 < sideSize s true ∧
    (d : ℤ) * (doubleCut A s : ℤ) ≤ 2 * q * sideSize s false * sideSize s true

def blockSize (n : ℕ) : ℕ := 2 * n ^ 2 + 2

abbrev Vertex (n : ℕ) := Fin n × Bool × Fin (blockSize n)

def marker (n : ℕ) : Fin (blockSize n) := ⟨0, by simp [blockSize]⟩

/-- A constant output bit or a pair of input coordinates whose bit is negated. -/
def projection {n : ℕ} (u v : Vertex n) : Bool ⊕ (Fin n × Fin n) :=
  if u = v then .inl false
  else if u.2.1 ≠ v.2.1 then .inl (decide (u.1 ≠ v.1))
  else if u.2.2 = marker n ∧ v.2.2 = marker n then .inr (u.1, v.1)
  else .inl true

def reduceGraph {n : ℕ} (A : Fin n → Fin n → Bool) (u v : Vertex n) : Bool :=
  match projection u v with
  | .inl b => b
  | .inr (i, j) => !(A i j)

def denominator (n : ℕ) : ℕ := (n * blockSize n) ^ 2

def numerator (n k : ℕ) : ℤ :=
  (denominator n : ℤ) - (n : ℤ) * (blockSize n : ℤ) ^ 2 - 2 * k

theorem main :
    ∀ n : ℕ, 0 < n →
      Fintype.card (Vertex n) = 2 * n * (2 * n ^ 2 + 2) ∧
      0 < denominator n ∧
      ∀ (A : Fin n → Fin n → Bool), Valid A → ∀ k : ℕ,
        Valid (reduceGraph A) ∧
        (MaxCut A k ↔ SparsestCut (reduceGraph A) (numerator n k) (denominator n)) := by
  sorry

end OMA.S_mo_143516
