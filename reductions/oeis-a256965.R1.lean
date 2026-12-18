import OMAStatements.S_oeis_a256965

-- Reduction oeis-a256965.R1 of A256965: Decimal expansion of sqrt(2) + sqrt(3/2).
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a256965_R1

open MeasureTheory
open OMA.S_oeis_a256965

/-- The open half of the opaque square problem: every fence for the unit square has length at
least `sqrt 2 + sqrt (3 / 2)`. The best proved lower bounds are Jones's 2 and a tiny improvement
of it; the value here is the conjectured optimum. -/
def H1 : Prop :=
  ∀ E : Set P, IsFence E → ENNReal.ofReal (Real.sqrt 2 + Real.sqrt (3 / 2)) ≤ μH[1] E

/-- The construction half: some fence has exactly the conjectured length. The classical two-piece
barrier (a Steiner tree joining three corners together with half of the diagonal from the fourth
corner) is such a fence, so this is a finite geometric verification. -/
def H2 : Prop :=
  ∃ E : Set P, IsFence E ∧ μH[1] E = ENNReal.ofReal (Real.sqrt 2 + Real.sqrt (3 / 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256965.main := by
  intro lower attain
  obtain ⟨E, hfence, hlen⟩ := attain
  refine ⟨⟨E, hfence, hlen⟩, ?_⟩
  rw [mem_lowerBounds]
  intro m hm
  obtain ⟨E', hfence', rfl⟩ := hm
  exact lower E' hfence'

end OMA.R_oeis_a256965_R1
