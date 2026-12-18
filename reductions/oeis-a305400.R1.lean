import OMAStatements.S_oeis_a305400

-- Reduction oeis-a305400.R1 of A305400: a(n) = round(1/(A073918(n)/prime(n)# - 1)), where A073918(n) = min { prime p | omega(p-1) = n } and p# = product of primes <= p.
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a305400_R1

open OMA.S_oeis_a305400

/-- The lower-bound half: the ratios `A073918(n) / primorial(n)` stay above `1 - eps` for all
large `n`. A prime `p` with `omega(p - 1) = n` satisfies `p >= primorial(n) + 1`, so the ratio is
above `1` whenever such a prime exists; as the definition gives `0` when no such prime exists,
this half also says that `A073918(n)` is defined for all large `n`. -/
def H1 : Prop :=
  1 ≤ Filter.liminf (fun n : ℕ => (A073918 n : ℝ) / (primorialSeq n : ℝ)) Filter.atTop

/-- The upper-bound half: for every `eps > 0` infinitely many `n` have a prime `p` with
`omega(p - 1) = n` and `p <= (1 + eps) primorial(n)`. For `n = 6, ..., 9` the known ratios are
about `1.46, 1.71, 1.35, 1.35`. -/
def H2 : Prop :=
  Filter.liminf (fun n : ℕ => (A073918 n : ℝ) / (primorialSeq n : ℝ)) Filter.atTop ≤ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305400.main := by
  intro lower upper
  exact le_antisymm upper lower

end OMA.R_oeis_a305400_R1
