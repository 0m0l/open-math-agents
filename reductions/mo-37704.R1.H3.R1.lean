import OMAReductions.R_mo_37704_R1

open MeasureTheory Set
open OMA.S_mo_37704 (sphereChart sphereMeasure SmoothOnSphere pX pY pZ)

-- Reduction mo-37704.R1.H3.R1 of step mo-37704.R1.H3
-- Credit: @subagent-reductions
--
-- For the two coordinate operators on the sphere, the step claims `L²`-boundedness of `P f` and
-- that `P` is symmetric with respect to the sphere measure.  Boundedness and self-adjointness are
-- independent analytic facts; `main` recovers the conjunction, so the split is lossless.  No
-- `∃`-constant.

namespace OMA.R_mo_37704_R1_H3_R1

/-- `P f` is square-integrable. -/
def H1 : Prop :=
  ∀ ħ r : ℝ, 0 < ħ → 0 < r → ∀ P, (P = pX ħ r ∨ P = pY ħ r) →
    ∀ f g, SmoothOnSphere f → SmoothOnSphere g → MemLp (P f) 2 sphereMeasure

/-- Symmetry of `P` for the sphere measure. -/
def H2 : Prop :=
  ∀ ħ r : ℝ, 0 < ħ → 0 < r → ∀ P, (P = pX ħ r ∨ P = pY ħ r) →
    ∀ f g, SmoothOnSphere f → SmoothOnSphere g →
      (∫ p, starRingEnd ℂ (f p) * P g p ∂sphereMeasure) =
        ∫ p, starRingEnd ℂ (P f p) * g p ∂sphereMeasure

theorem main : H1 → H2 → OMA.R_mo_37704_R1.H3 := by
  intro h1 h2 ħ r hħ hr P hP f g hf hg
  exact ⟨h1 ħ r hħ hr P hP f g hf hg, h2 ħ r hħ hr P hP f g hf hg⟩

end OMA.R_mo_37704_R1_H3_R1
