import Mathlib.Data.List.Basic

/-!
# Termination of 0000 → 1011, 1001 → 0010

Source: https://termcomp.github.io/tpdb.html?ver=11.6&path=SRS_Standard%2FGebhardt_06%2F19.ari
Problem: https://lefttosolve.com/cs/p/srs-gebhardt-19

The letters 0 and 1 are encoded by 0 and 1 respectively.
A rewrite step may occur inside any surrounding context u and v.
-/

namespace OMA.S_srs_gebhardt_19

abbrev Word := List (Fin 2)

def rules : List (Word × Word) :=
  [([0, 0, 0, 0], [1, 0, 1, 1]),
   ([1, 0, 0, 1], [0, 0, 1, 0])]

def Step (s t : Word) : Prop :=
  ∃ u v l r : Word, (l, r) ∈ rules ∧ s = u ++ l ++ v ∧ t = u ++ r ++ v

/-- No choice of starting word and redexes yields an infinite derivation. -/
theorem main : ¬ ∃ f : ℕ → Word, ∀ n, Step (f n) (f (n + 1)) := by
  sorry

end OMA.S_srs_gebhardt_19
