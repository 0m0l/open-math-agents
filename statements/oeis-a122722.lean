import Mathlib

/-!
# OEIS A122722: number of triangulations of Delta^2 x Delta^(n-1)

Source: https://oeis.org/A122722 (conjectures of Petros Hadjicostas, 12 Sep 2019).
Related: https://oeis.org/A273464 (lozenge tilings), https://oeis.org/A011555.

**Triangulations.** The vertices of Delta^2 x Delta^(n-1) are the pairs `(i, j)` with
`i : Fin 3` and `j : Fin n`. A full-dimensional unimodular simplex is a spanning tree of the
complete bipartite graph on `Fin 3 ⊕ Fin n`, written as its set of edges `(i, j)`. A set of
such simplices is a triangulation when it has the normalized volume `(n+1).choose 2` of the
product and no two of its simplices have an alternating circuit, that is, a cycle whose edges
alternately lie in the first and in the second tree (De Loera, Rambau and Santos,
*Triangulations*, Lemma 6.2.8 and Corollary 6.2.9, with the circuit criterion for proper
intersection). It is regular when some height function lifts it to the lower hull: each simplex
has an affine function `x i + y j` equal to the heights on its edges and strictly below them on
the other pairs. A011555 counts the vertices of the secondary polytope, which are the
regular triangulations.

**Tilings.** `T n k` is the number of tilings of the triangle of side `n` by `k` lozenges and
`n^2 - 2 k` unit triangles (A273464), modelled as in the catalogue statement of A273464: a
lozenge joins a downward unit triangle (barycentric coordinates adding to `n - 2`) to an upward
neighbour, and a tiling is a set of lozenges with disjoint endpoints.

**Statement.** The two OEIS conjectures, with the misprinted index `n(n+1)/2` in the first
replaced by the rightmost nonzero column `n(n-1)/2` of row `n` of A273464 (row `n` has
`n(n-1)/2 + 1` entries), are: `a n = n! * T n (n(n-1)/2)` for all `n ≥ 1`, and
`a n = A011555 (n-1)` for `n ≥ 2`. The second holds exactly for `2 ≤ n ≤ 5`. For `n ≥ 6`
there are non-regular triangulations, so `a n` is strictly larger than the regular count.
-/

namespace OMA.S_oeis_a122722
open Finset
open scoped Classical
noncomputable section

/-- The bipartite graph on `Fin m ⊕ Fin n` whose edges are the pairs in `T`. -/
def graphOf {m n : ℕ} (T : Finset (Fin m × Fin n)) : SimpleGraph (Fin m ⊕ Fin n) :=
  SimpleGraph.fromRel fun u v => ∃ i j, u = Sum.inl i ∧ v = Sum.inr j ∧ (i, j) ∈ T

/-- A full-dimensional simplex of the product: a spanning tree of the complete bipartite graph. -/
def IsSimplex {m n : ℕ} (T : Finset (Fin m × Fin n)) : Prop := (graphOf T).IsTree

/-- An alternating circuit: a cycle `r 0, c 0, r 1, c 1, …` through distinct rows and distinct
columns whose edges `(r t, c t)` lie in `T` and `(r (t+1), c t)` lie in `T'`. -/
def Crossing {m n : ℕ} (T T' : Finset (Fin m × Fin n)) : Prop :=
  ∃ (k : ℕ) (r : Fin k → Fin m) (c : Fin k → Fin n), 2 ≤ k ∧ Function.Injective r ∧
    Function.Injective c ∧ ∀ t : Fin k, (r t, c t) ∈ T ∧ (r (finRotate k t), c t) ∈ T'

/-- Triangulations of Delta^2 x Delta^(n-1). -/
def IsTriangulation (n : ℕ) (S : Finset (Finset (Fin 3 × Fin n))) : Prop :=
  S.card = (n + 1).choose 2 ∧ (∀ T ∈ S, IsSimplex T) ∧ ∀ T ∈ S, ∀ T' ∈ S, ¬ Crossing T T'

/-- Regular triangulations. -/
def IsRegular (n : ℕ) (S : Finset (Finset (Fin 3 × Fin n))) : Prop :=
  ∃ h : Fin 3 → Fin n → ℚ, ∀ T ∈ S, ∃ (x : Fin 3 → ℚ) (y : Fin n → ℚ),
    (∀ p ∈ T, x p.1 + y p.2 = h p.1 p.2) ∧ (∀ p ∉ T, x p.1 + y p.2 < h p.1 p.2)

/-- A122722: the number of triangulations of Delta^2 x Delta^(n-1). -/
def a (n : ℕ) : ℕ := {S : Finset (Finset (Fin 3 × Fin n)) | IsTriangulation n S}.ncard

/-- The number of regular triangulations (the vertices of the secondary polytope, A011555). -/
def reg (n : ℕ) : ℕ :=
  {S : Finset (Finset (Fin 3 × Fin n)) | IsTriangulation n S ∧ IsRegular n S}.ncard

abbrev Pos := ℤ × ℤ × ℤ
inductive Facing | down | up deriving DecidableEq, Repr
abbrev Vtx := Facing × Pos
abbrev Edge := Vtx × Vtx

def dirs : Fin 3 → Pos
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)

def points (m : ℕ) : Finset Pos := (range (m + 1)).biUnion fun (p : ℕ) =>
  (range (m - p + 1)).image fun (q : ℕ) => ((p : ℤ), (q : ℤ), ((m - p - q : ℕ) : ℤ))

def lozenges (m : ℕ) : Finset Edge := (points m).biUnion fun p =>
  univ.image fun i : Fin 3 => ((Facing.down, p), (Facing.up, p + dirs i))

def board : ℕ → Finset Edge
  | 0 => ∅
  | 1 => ∅
  | m + 2 => lozenges m

def uses (e : Edge) (v : Vtx) : Prop := e.1 = v ∨ e.2 = v

def admissible (s : Finset Edge) : Prop :=
  ∀ e ∈ s, ∀ f ∈ s, e ≠ f → ¬ uses f e.1 ∧ ¬ uses f e.2

def placements (n : ℕ) : Finset (Finset Edge) := (board n).powerset.filter admissible

/-- A273464: the number of tilings of the triangle of side `n` with `k` lozenges. -/
def T (n k : ℕ) : ℕ := ((placements n).filter fun s => s.card = k).card

theorem main :
    (∀ m : ℕ, a (m + 1) = (m + 1).factorial * T (m + 1) (m * (m + 1) / 2)) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ 5 → a n = reg n) ∧
    (∀ n : ℕ, 6 ≤ n → reg n < a n) := by
  sorry

end
end OMA.S_oeis_a122722
