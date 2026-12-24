import Mathlib.Data.List.Basic

/-!
# Termination of 0000 → 0111, 1011 → 0110

Source: https://termcomp.github.io/tpdb.html?ver=11.6&path=SRS_Standard%2FGebhardt_06%2F13.ari
Problem: https://lefttosolve.com/cs/p/srs-gebhardt-13
Credit: @thatoneguy006

The letters 0 and 1 are encoded by 0 and 1 respectively.
The TPDB variable represents the suffix. A surrounding unary context
supplies the prefix, so a step can take place at any position.
-/

namespace OMA.S_srs_gebhardt_13

abbrev Word := List (Fin 2)

def rules : List (Word × Word) :=
  [([0, 0, 0, 0], [0, 1, 1, 1]),
   ([1, 0, 1, 1], [0, 1, 1, 0])]

def Step (s t : Word) : Prop :=
  ∃ u v l r : Word, (l, r) ∈ rules ∧ s = u ++ l ++ v ∧ t = u ++ r ++ v

/-- No choice of starting word and redexes yields an infinite derivation. -/
theorem main : ¬ ∃ f : ℕ → Word, ∀ n, Step (f n) (f (n + 1)) := by
  sorry

end OMA.S_srs_gebhardt_13
