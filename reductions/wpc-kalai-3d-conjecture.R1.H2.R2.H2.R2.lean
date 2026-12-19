import OMAReductions.R_wpc_kalai_3d_conjecture_R1_H2_R2

-- Reduction wpc-kalai-3d-conjecture.R1.H2.R2.H2.R2 of step wpc-kalai-3d-conjecture.R1.H2.R2.H2
-- Credit: @AuraFamerCode

/-!
# Rank splitting for the ternary word bound

Splits the counting hypothesis H2 of reduction
`wpc-kalai-3d-conjecture.R1.H2.R2` into the planar rank-two case and the
case of rank at least three.  Both statements keep the full hypotheses of
the step, so together they are exhaustive for the rank parameter.
-/

namespace OMA.R_wpc_kalai_3d_conjecture_R1_H2_R2_H2_R2

open Module

/-- The counting inequality in rank two. -/
def H1 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (M : Submodule ℝ (Module.Dual ℝ (I → ℝ)))
    (C : Finset (Module.Dual ℝ (I → ℝ))),
    (∀ g ∈ C, g ∈ M) → C.card ≤ (Fintype.card I).choose (finrank ℝ M - 1) →
    finrank ℝ M = 2 → 5 ≤ Fintype.card I - finrank ℝ M →
    (finrank ℝ M) ^ 2 ≤ Fintype.card I - finrank ℝ M →
    3 ^ (Fintype.card I - finrank ℝ M) ≤ (Fintype.card I + 1) *
      {w : I → Fin 3 | ∀ g ∈ C,
        let a : I → ℝ := fun i => if w i = 1 then 1 else if w i = 2 then -1 else 0
        g a = 0 ∨ |g a| < ∑ i, if w i = 0 then |g (Pi.single i 1)| else 0}.ncard

/-- The counting inequality in rank at least three. -/
def H2 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (M : Submodule ℝ (Module.Dual ℝ (I → ℝ)))
    (C : Finset (Module.Dual ℝ (I → ℝ))),
    (∀ g ∈ C, g ∈ M) → C.card ≤ (Fintype.card I).choose (finrank ℝ M - 1) →
    3 ≤ finrank ℝ M → 5 ≤ Fintype.card I - finrank ℝ M →
    (finrank ℝ M) ^ 2 ≤ Fintype.card I - finrank ℝ M →
    3 ^ (Fintype.card I - finrank ℝ M) ≤ (Fintype.card I + 1) *
      {w : I → Fin 3 | ∀ g ∈ C,
        let a : I → ℝ := fun i => if w i = 1 then 1 else if w i = 2 then -1 else 0
        g a = 0 ∨ |g a| < ∑ i, if w i = 0 then |g (Pi.single i 1)| else 0}.ncard

theorem main : H1 → H2 → OMA.R_wpc_kalai_3d_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 I _instF _instD M C hCM hcard hr h5 hsq
  by_cases hr2 : finrank ℝ M = 2
  · exact h1 I M C hCM hcard hr2 h5 hsq
  · exact h2 I M C hCM hcard (by omega) h5 hsq

end OMA.R_wpc_kalai_3d_conjecture_R1_H2_R2_H2_R2
