import OMAReductions.R_oeis_a220848_R1_H1_R1
-- Step oeis-a220848.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a220848.R1.H1.R1
-- Credit: @lennyRug
-- The kernel check below restates the private lemma corner_decide of the reduction file
-- (reductions/oeis-a220848.R1.H1.R1.lean), which cannot be referenced from here.

open Finset OMA.S_oeis_a220848

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 4000000 in
theorem OMA.cornerDecide :
    ∀ m ∈ ({12, 18, 20, 24} : Finset ℕ), ∀ n ∈ Finset.Icc 1 624,
    (0 < m ∧ m < n ∧ ¬ n.Prime ∧ n.divisors.card < m.divisors.card ∧
      6 ≤ m.divisors.card ∧ m ^ m.divisors.card < n ^ n.divisors.card ∧
      n ^ n.divisors.card < (m + 1) ^ m.divisors.card ∧ Even n.divisors.card) →
    ((Even m ∧ Even n) ∨ (Odd m ∧ Even n ∧ Odd m.divisors.card) ∨
      (Odd m ∧ Odd n ∧ Even m.divisors.card)) → a m ≠ a n := by
  decide

theorem OMA.solution : OMA.R_oeis_a220848_R1_H1_R1.H1 := by
  intro m n hm hH hR hn
  have hH' : (0 < m ∧ m < n ∧ ¬ n.Prime ∧ n.divisors.card < m.divisors.card ∧
      6 ≤ m.divisors.card ∧ m ^ m.divisors.card < n ^ n.divisors.card ∧
      n ^ n.divisors.card < (m + 1) ^ m.divisors.card ∧ Even n.divisors.card) := hH
  have hR' : ((Even m ∧ Even n) ∨ (Odd m ∧ Even n ∧ Odd m.divisors.card) ∨
      (Odd m ∧ Odd n ∧ Even m.divisors.card)) := hR
  have hmem : n ∈ Finset.Icc 1 624 := Finset.mem_Icc.mpr ⟨by omega, hn⟩
  rcases hm with rfl | rfl | rfl | rfl
  · exact OMA.cornerDecide 12 (by decide) n hmem hH' hR'
  · exact OMA.cornerDecide 18 (by decide) n hmem hH' hR'
  · exact OMA.cornerDecide 20 (by decide) n hmem hH' hR'
  · exact OMA.cornerDecide 24 (by decide) n hmem hH' hR'
