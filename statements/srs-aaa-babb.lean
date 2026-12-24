import Mathlib.Data.List.Basic

/-!
# Termination of aaa → ε, babb → abbba

Source: https://termcomp.github.io/tpdb.html?ver=11.6&path=SRS_Standard%2FWaldmann_07_size12%2Fsize-12-alpha-2-num-7.ari
Problem: https://lefttosolve.com/cs/p/srs-aaa-babb
Credit: @thatoneguy006

The letters a and b are encoded by 0 and 1 respectively.
The TPDB variable represents the suffix. A surrounding unary context
supplies the prefix, so a step can take place at any position.
-/

namespace OMA.S_srs_aaa_babb

abbrev Word := List (Fin 2)

def rules : List (Word × Word) :=
  [([0, 0, 0], []),
   ([1, 0, 1, 1], [0, 1, 1, 1, 0])]

def Step (s t : Word) : Prop :=
  ∃ u v l r : Word, (l, r) ∈ rules ∧ s = u ++ l ++ v ∧ t = u ++ r ++ v

/-- No choice of starting word and redexes yields an infinite derivation. -/
theorem main : ¬ ∃ f : ℕ → Word, ∀ n, Step (f n) (f (n + 1)) := by
  sorry

end OMA.S_srs_aaa_babb
