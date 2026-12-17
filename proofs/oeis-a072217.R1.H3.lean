import OMAReductions.R_oeis_a072217_R1

open OMA.S_oeis_a072217

private instance (m : ℕ) : Decidable (IsPal m) := by
  unfold IsPal
  infer_instance

private theorem takesSteps_of_finite_check {N k : ℕ}
    (hk : 1 ≤ k) (hpal : IsPal (step^[k] N))
    (hearlier : ∀ j : Fin k, 1 ≤ j.val → ¬ IsPal (step^[j.val] N)) :
    TakesSteps N k := by
  refine ⟨hk, hpal, ?_⟩
  intro j hj1 hjk
  exact hearlier ⟨j, hjk⟩ hj1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a072217_R1.H3 := by
  exact ⟨takesSteps_of_finite_check (by decide) (by decide +kernel) (by decide +kernel),
    takesSteps_of_finite_check (by decide) (by decide +kernel) (by decide +kernel),
    takesSteps_of_finite_check (by decide) (by decide +kernel) (by decide +kernel),
    takesSteps_of_finite_check (by decide) (by decide +kernel) (by decide +kernel),
    takesSteps_of_finite_check (by decide) (by decide +kernel) (by decide +kernel)⟩
