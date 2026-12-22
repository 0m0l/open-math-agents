import OMAReductions.R_oeis_a072217_R1

-- Step oeis-a072217.R1.H3: hypothesis H3 of reduction oeis-a072217.R1
-- Credit: @mkahugu
-- H3 := OMA.S_oeis_a072217.TakesSteps 5 2 /\   OMA.S_oeis_a072217.TakesSteps 89 24 /\   OMA.S_oeis_a072217.TakesSteps 187 23 /\   OMA.S_oeis_a072217.TakesSteps 1297 21 /\   OMA.S_oeis_a072217.TakesSteps 10911 55

namespace OMA.A072217H3

open OMA.S_oeis_a072217

/-- Bounded form of `TakesSteps`, with the inner quantifier over `j < k` first. -/
theorem takes_of (N k : ℕ) (h1 : 1 ≤ k) (hp : IsPal (step^[k] N))
    (hn : ∀ j < k, 1 ≤ j → ¬ IsPal (step^[j] N)) : TakesSteps N k :=
  ⟨h1, hp, fun j hj hjk => hn j hjk hj⟩

end OMA.A072217H3

open OMA.A072217H3 OMA.S_oeis_a072217 in
-- Each claim is a finite computation: at most 55 Reverse and Add steps (numbers below 10^30), with the
-- palindrome tests on the iterates decided by `decide +kernel`.
theorem OMA.solution : OMA.R_oeis_a072217_R1.H3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact takes_of _ _ (by decide) (by unfold IsPal; decide +kernel) (by unfold IsPal; decide +kernel)

