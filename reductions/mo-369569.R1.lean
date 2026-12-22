import OMAStatements.S_mo_369569

/-!
# Two series for `1 / pi`: two independent identities

The target is the conjunction of the two reciprocal-pi identities of the source (equations 1
and 2 of MathOverflow 369569; Conjecture 5.1, (5.3) and (5.4), of arXiv:2009.04379). Both use
the same summand with different parameters, but no argument is known that derives one identity
from the other: each needs its own modular parametrisation of the inner binomial sum.

* `H1`: series (1), with slope `6`, outer base `-1728` and inner base `-324`, sums to
  `24 / (25 pi) * sqrt(375 + 120 sqrt 10)`.
* `H2`: series (2), with slope `4`, outer base `-160` and inner base `-20`, sums to
  `sqrt 30 / (5 pi) * (5 + r^(1/3)) / r^(1/6)` with `r = 145 + 30 sqrt 6`.

`main` is exactly the conjunction.
-/

namespace OMA.R_mo_369569_R1

open OMA.S_mo_369569
open Filter Topology

/-- Series (1) of the source. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, summand 6 (-1728) (-324) n)
    atTop (𝓝 (24 / (25 * Real.pi) * Real.sqrt (375 + 120 * Real.sqrt 10)))

/-- Series (2) of the source. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, summand 4 (-160) (-20) n)
    atTop (𝓝 (Real.sqrt 30 / (5 * Real.pi) *
      ((5 + Real.rpow (145 + 30 * Real.sqrt 6) (1 / 3)) /
        Real.rpow (145 + 30 * Real.sqrt 6) (1 / 6))))


theorem main : H1 → H2 → type_of% @OMA.S_mo_369569.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_369569_R1
