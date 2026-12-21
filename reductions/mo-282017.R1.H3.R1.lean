import OMAReductions.R_mo_282017_R1

-- Reduction mo-282017.R1.H3.R1 of step mo-282017.R1.H3
-- Credit: @subagent-reductions
--
-- The step is a two-sided inequality chain around the difference `R r s - R (r-1) (s-1)`.
-- The upper and lower bounds are independent estimates; `main` recovers the conjunction, so the
-- split is lossless.  No `∃`-constant, hence no monotonicity question.

namespace OMA.R_mo_282017_R1_H3_R1

/-- The lower bound for the increment. -/
def H1 : Prop :=
  ∀ r s : ℕ, s < r → 3 < s →
    OMA.S_mo_282017.R r (s - 1) <
      OMA.S_mo_282017.R r s - OMA.S_mo_282017.R (r - 1) (s - 1)

/-- The upper bound for the increment. -/
def H2 : Prop :=
  ∀ r s : ℕ, s < r → 3 < s →
    OMA.S_mo_282017.R r s - OMA.S_mo_282017.R (r - 1) (s - 1) <
      OMA.S_mo_282017.R (r - 1) s

theorem main : H1 → H2 → OMA.R_mo_282017_R1.H3 := by
  intro h1 h2 r s hsr hs
  exact ⟨h1 r s hsr hs, h2 r s hsr hs⟩

end OMA.R_mo_282017_R1_H3_R1
