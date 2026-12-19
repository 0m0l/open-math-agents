import OMAStatements.S_oeis_a159671

-- Reduction oeis-a159671.R1 of A159671: Continued fraction expansion of Landau's constant L.
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a159671_R1

open OMA.S_oeis_a159671

/-- Rademacher's upper bound of 1943 for Landau's constant: an extremal function whose image
contains no disc of radius `Gamma(1/3) Gamma(5/6) / Gamma(1/6)` shows that no larger radius
belongs to `landauRadii`. -/
def H1 : Prop :=
  ∀ r : ℝ, r ∈ landauRadii →
    r ≤ Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6)

/-- The open half: every radius below `Gamma(1/3) Gamma(5/6) / Gamma(1/6)` is attained, i.e.
every holomorphic `f` on the unit disc with `f'(0) = 1` has an image containing an open disc of
that radius. The best proved lower bounds are close to `1 / 2`. -/
def H2 : Prop :=
  ∀ r : ℝ, r < Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) → r ∈ landauRadii

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159671.main := by
  intro upper lower
  refine ⟨upper, ?_⟩
  rw [mem_lowerBounds]
  intro b hb
  rw [mem_upperBounds] at hb
  by_contra hba
  obtain ⟨r, hbr, hrl⟩ := exists_between (lt_of_not_ge hba)
  have hr : r ∈ landauRadii := lower r hrl
  have hrb : r ≤ b := hb r hr
  linarith

end OMA.R_oeis_a159671_R1
