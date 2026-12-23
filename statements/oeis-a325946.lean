import Mathlib

/-!
# OEIS A325946: Maximum number of intercardinal adjacencies among all n-celled polyplets

Source: https://oeis.org/A325946 (lefttosolve: https://lefttosolve.com/p/oeis-a325946)

An `n`-celled polyplet (also called a polyking) is a finite set of `n` cells of the square grid
`ℤ × ℤ` that is connected under intercardinal (king's-move) adjacency, where two distinct cells
`(x₁, y₁)` and `(x₂, y₂)` are adjacent if `|x₁ - x₂| ≤ 1` and `|y₁ - y₂| ≤ 1` (sharing either an
edge or a vertex).

OEIS A325946 gives the maximum number of intercardinal adjacencies (edges in the induced subgraph
of the king's graph on `ℤ × ℤ`) among all `n`-celled polyplets. For `n = 7p² - 10p + 4` (`p ≥ 1`),
arranging the `n` cells into a discrete regular octagon of side length `p` achieves
`28p² - 54p + 26` intercardinal adjacencies.

`main` formalizes the conjectured optimality of these regular octagons: for every `p ≥ 1`,
`maxIntercardinalAdj (7 * p ^ 2 + 4 - 10 * p) = 28 * p ^ 2 + 26 - 54 * p`.
-/

namespace OMA.S_oeis_a325946

/-- The king's graph on `ℤ × ℤ`: two distinct cells are intercardinally adjacent if their
`x`-coordinates and `y`-coordinates each differ by at most `1`. -/
def kingGraph : SimpleGraph (ℤ × ℤ) where
  Adj u v := u ≠ v ∧ |u.1 - v.1| ≤ 1 ∧ |u.2 - v.2| ≤ 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2.1, by rw [abs_sub_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A finite set of grid cells is a polyplet if it is connected (and hence nonempty) in the
king's graph. -/
def IsPolyplet (S : Finset (ℤ × ℤ)) : Prop :=
  (kingGraph.induce (S : Set (ℤ × ℤ))).Connected

/-- The number of unordered intercardinal adjacencies among the cells of `S`. -/
noncomputable def intercardinalAdjCount (S : Finset (ℤ × ℤ)) : ℕ :=
  letI := Classical.decRel kingGraph.Adj
  ((S ×ˢ S).filter fun p => kingGraph.Adj p.1 p.2).card / 2

/-- OEIS A325946: the maximum number of intercardinal adjacencies among all `n`-celled polyplets. -/
noncomputable def maxIntercardinalAdj (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (ℤ × ℤ), IsPolyplet S ∧ S.card = n ∧ intercardinalAdjCount S = k}

/-- Optimality of regular octagons of side length `p ≥ 1` for OEIS A325946: among all polyplets
of `n = 7p² - 10p + 4` cells, the maximum number of intercardinal adjacencies is
`28p² - 54p + 26`. -/
theorem main :
    ∀ p : ℕ, 1 ≤ p →
      maxIntercardinalAdj (7 * p ^ 2 + 4 - 10 * p) = 28 * p ^ 2 + 26 - 54 * p := by
  sorry

end OMA.S_oeis_a325946
