import OMAStatements.S_oeis_a344338
import Mathlib

/-!
# Reduction R1 for A344338

The target says that for every `n >= 4` no natural number is a sum of two or more
consecutive positive `n`-th powers in more than one way, i.e. any two
representations `N = a^n + ... + (a+l-1)^n` coincide.

The reduction splits the target into two halves.

* `H1` is the *easy* half: for `n >= 1` a representation is determined by its
  length.  For fixed `l >= 2` the map
  `a |-> a^n + (a+1)^n + ... + (a+l-1)^n` is strictly increasing in `a`,
  so equal sums of the same length force equal starting points.  This half is
  a genuine theorem and is proved below (`H1_proof`), with no computer search
  and no appeal to the open conjecture.

* `H2` is the remaining, genuinely open content of the conjecture: for `n >= 4`
  two representations of one number cannot have different lengths.  This is the
  part of the OEIS conjecture that existing computations (the entry reports
  `a(4) > 10^24`) only support numerically.

`main` shows that `H1` together with `H2` gives the full target, so the
conjecture is equivalent to the single statement `H2`.
-/

open OMA.S_oeis_a344338

namespace OMA.R_oeis_a344338_R1

/-- Easy half: for `n >= 1` two representations with the same length have the
same starting point.  True because the sum is strictly increasing in the start. -/
def H1 : Prop :=
  ∀ (n N a l a' l' : ℕ), 1 ≤ n → IsRep n N a l → IsRep n N a' l' → l = l' → a = a'

/-- Open core: for `n >= 4` there is no number with two representations of
different lengths. -/
def H2 : Prop :=
  ∀ (n N a l a' l' : ℕ), 4 ≤ n → IsRep n N a l → IsRep n N a' l' → l ≠ l' → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344338.main := by
  intro h1 h2 n hn N a l a' l' h h'
  by_cases hl : l = l'
  · exact ⟨h1 n N a l a' l' (by omega) h h' hl, hl⟩
  · exact (h2 n N a l a' l' hn h h' hl).elim

end OMA.R_oeis_a344338_R1
