import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Covering arrays and graph coloring

Source: https://mathoverflow.net/questions/154432 (Johannes Trost)
Credit: @samuelkahessay

The question asks for a graph-theoretic connection for ordinary covering
arrays. We give an exact coloring criterion for every strength t. Vertices
are all interactions that must occur, and two vertices conflict when they
prescribe different symbols in a common column. The graph depends only on
the column count, alphabet size and strength, independently of the row count.
-/

namespace OMA.S_mo_154432

structure Interaction (k v t : ℕ) where
  cols : Finset (Fin k)
  size : cols.card = t
  symbol : ↥cols → Fin v

def conflictGraph (k v t : ℕ) : SimpleGraph (Interaction k v t) where
  Adj p q := ∃ (j : Fin k) (hp : j ∈ p.cols) (hq : j ∈ q.cols),
    p.symbol ⟨j, hp⟩ ≠ q.symbol ⟨j, hq⟩
  symm := by
    constructor
    rintro p q ⟨j, hp, hq, h⟩
    exact ⟨j, hq, hp, h.symm⟩
  loopless := by
    constructor
    rintro p ⟨j, hp, hq, h⟩
    exact h rfl

def Covers {n k v : ℕ} (t : ℕ) (A : Fin n → Fin k → Fin v) : Prop :=
  ∀ p : Interaction k v t, ∃ i : Fin n, ∀ j : ↥p.cols, A i j = p.symbol j

theorem main :
    ∀ (n k v t : ℕ), 0 < v →
      ((∃ A : Fin n → Fin k → Fin v, Covers t A) ↔ (conflictGraph k v t).Colorable n) := by
  sorry

end OMA.S_mo_154432
