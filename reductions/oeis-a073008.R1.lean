import OMAStatements.S_oeis_a073008

-- Reduction oeis-a073008.R1 of A073008: Decimal expansion of the Traveling Salesman constant.
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a073008_R1

/-!
The Beardwood--Halton--Hammersley theorem supplies convergence of the normalized
expected tour length, while identifying its limit with the value conjectured in the
OEIS entry is a separate, still open problem.  The two hypotheses below isolate these
two steps without assigning a value to the limit in the convergence hypothesis.
-/

open OMA.S_oeis_a073008

/-- The planar Beardwood--Halton--Hammersley limit exists. -/
def H1 : Prop :=
  ∃ β : ℝ, Filter.Tendsto
    (fun n : ℕ => expectedLength n / Real.sqrt (n + 1 : ℝ))
    Filter.atTop (nhds β)

/-- Every possible value of the BHH limit agrees with the proposed closed form. -/
def H2 : Prop :=
  ∀ β : ℝ, Filter.Tendsto
      (fun n : ℕ => expectedLength n / Real.sqrt (n + 1 : ℝ))
      Filter.atTop (nhds β) →
    β = proposedValue

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073008.main := by
  rintro ⟨β, hβ⟩ h2
  rw [← h2 β hβ]
  exact hβ

end OMA.R_oeis_a073008_R1
