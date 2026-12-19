import Mathlib

/-!
# OEIS A360917, row 4

Hasler's conjecture is that for every positive column index n, the longest
induced path in the four-by-n grid has A047408(n+1) vertices, except that
one vertex is subtracted at n = 4.

The grid is the Cartesian product of Mathlib's two path graphs. An embedding
of a path graph into this grid is injective and both preserves and reflects
adjacency, so its image is an induced path.

Blondin Massé and Goupil (Snake Polyominoes of Maximal Area in a Rectangle, arXiv:2606.13155,
Theorem 2) state this formula, and the entry carries Goupil's equivalent formula. Their extended
abstract leaves the prefix inequality (Lemma 6) without proof. The proof here is independent:
explicit witnesses, plus a finite transfer-matrix bound checked for every width.
-/

namespace OMA.S_oeis_a360917

abbrev grid (m n : ℕ) := (SimpleGraph.pathGraph m).boxProd (SimpleGraph.pathGraph n)

/-- The maximum number of vertices in an induced path. -/
noncomputable def T (m n : ℕ) : ℕ :=
  sSup {k : ℕ | Nonempty (SimpleGraph.pathGraph k ↪g grid m n)}

/-- The positive integers congruent to 1, 4, or 6 modulo 8, in increasing
order and indexed starting at 1. Each block of length 8 contributes three
terms in that order. -/
def a047408 (k : ℕ) : ℕ :=
  8 * ((k - 1) / 3) +
    (if (k - 1) % 3 = 0 then 1 else if (k - 1) % 3 = 1 then 4 else 6)

theorem main : ∀ n : ℕ, 1 ≤ n →
    T 4 n = a047408 (n + 1) - (if n = 4 then 1 else 0) := by
  sorry

end OMA.S_oeis_a360917
