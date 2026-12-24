import Mathlib

/-!
# Lions and contamination: can `n − 1` lions clear the `n × n` grid?

Source: P. Brass, K. D. Kim, H.-S. Na and C.-S. Shin, Escaping off-line searchers and a
discrete isoperimetric theorem, Comput. Geom. 42 (2009); F. Berger, A. Gilbers, A. Grüne and
R. Klein, How many lions are needed to clear a grid?, Algorithms 2 (2009); A. Dumitrescu,
I. Suzuki and P. Żyliński, Offline variants of the "lion and man" problem, Theoret. Comput.
Sci. 399 (2008).
Problem: https://lefttosolve.com/cs/p/e-lions-grid
Credit: @nlhoahiep

Lions move on the vertices of the `n × n` grid graph; initially every vertex is contaminated
except those with lions; each round every lion moves to an adjacent vertex (or stays); a vertex
without a lion becomes contaminated if adjacent to a contaminated vertex. `n` lions suffice;
`⌊n/2⌋` do not. Do `n − 1` lions suffice for large `n`?

Conventions:
* The vertices are the pairs `(i, j)` with `i, j < n`; two vertices are adjacent when they differ
  by `1` in one coordinate and agree in the other.
* `k` lions are given by their positions `pos t : Fin k → vertex` at every round `t`; between
  rounds each lion stays or moves to an adjacent vertex (several lions may share a vertex).
* Contamination: at round `0` every vertex without a lion is contaminated. At round `t + 1`,
  after the lions have moved, the vertices now holding a lion are clean, and a vertex without a
  lion is contaminated if it was contaminated at round `t` or is adjacent to a vertex that was
  contaminated at round `t` and holds no lion now. The lions clear the grid when at some round no
  vertex is contaminated.
* The answer sought is a proof that `n` lions are necessary for all large `n`, or a strategy for
  `n − 1` lions. `main` states the former: for all large `n`, `n − 1` lions cannot clear the grid.
  A proof of its negation (`n − 1` lions clear the `n × n` grid for infinitely many `n`) answers
  the question too.
-/

namespace OMA.S_e_lions_grid

/-- The vertices of the `n × n` grid. -/
abbrev Vtx (n : ℕ) := Fin n × Fin n

/-- Grid adjacency: the vertices differ by `1` in one coordinate and agree in the other. -/
def adj {n : ℕ} (u v : Vtx n) : Bool :=
  (u.1 = v.1 && (u.2.val + 1 = v.2.val || v.2.val + 1 = u.2.val)) ||
    (u.2 = v.2 && (u.1.val + 1 = v.1.val || v.1.val + 1 = u.1.val))

/-- One round of contamination: `L` is the set of vertices holding a lion after the move, `C`
the contaminated set before it. -/
def spread {n : ℕ} (L C : Finset (Vtx n)) : Finset (Vtx n) :=
  Finset.univ.filter fun v => v ∉ L ∧ (v ∈ C ∨ ∃ u ∈ C \ L, adj u v = true)

/-- The vertices holding a lion. -/
def lions {n k : ℕ} (p : Fin k → Vtx n) : Finset (Vtx n) :=
  Finset.univ.image p

/-- The contaminated set at round `t` when the lions follow `pos`. -/
def contaminated {n k : ℕ} (pos : ℕ → Fin k → Vtx n) : ℕ → Finset (Vtx n)
  | 0 => Finset.univ \ lions (pos 0)
  | t + 1 => spread (lions (pos (t + 1))) (contaminated pos t)

/-- `k` lions can clear the `n × n` grid. -/
def Clears (n k : ℕ) : Prop :=
  ∃ pos : ℕ → Fin k → Vtx n,
    (∀ t i, pos (t + 1) i = pos t i ∨ adj (pos t i) (pos (t + 1) i) = true) ∧
      ∃ T, contaminated pos T = ∅

/-- For all large `n`, `n − 1` lions cannot clear the `n × n` grid: `n` lions are necessary.
(A proof of the negation answers the question too.) -/
theorem main : ∃ N₀ : ℕ, ∀ n ≥ N₀, ¬ Clears n (n - 1) := by
  sorry

end OMA.S_e_lions_grid
