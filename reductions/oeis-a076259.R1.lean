import OMAStatements.S_oeis_a076259

-- Reduction oeis-a076259.R1 of A076259: Gaps between squarefree numbers: a(n) = A005117(n+1) - A005117(n).
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a076259_R1

open Filter Real
open OMA.S_oeis_a076259

/-- The upper-bound half of Ordowski's conjecture: for every `eps > 0` all sufficiently large gaps
between consecutive squarefree numbers satisfy `g / log s <= 1 / 2 + eps`. The best proved upper
bounds for the gaps are of power shape. -/
def H1 : Prop :=
  limsup (fun n : ℕ => ((s (n + 1) : ℝ) - s n) / log (s n)) atTop ≤ 1 / 2

/-- The lower-bound half: for every `eps > 0` infinitely many gaps satisfy `g / log s >= 1 / 2 - eps`.
The known constructions give much smaller gaps. -/
def H2 : Prop :=
  1 / 2 ≤ limsup (fun n : ℕ => ((s (n + 1) : ℝ) - s n) / log (s n)) atTop

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076259.main := by
  intro upper lower
  exact le_antisymm upper lower

end OMA.R_oeis_a076259_R1
