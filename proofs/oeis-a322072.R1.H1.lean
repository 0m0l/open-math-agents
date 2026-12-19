import OMAReductions.R_oeis_a322072_R1

-- Step oeis-a322072.R1.H1: finite range n ≤ 200 for A322072 square-difference classification.
-- Credit: @AaronChapman
-- check-proof
-- ci-retrigger
-- Method: kernel table on n ∈ {2,…,200} (IsSquare decidable on ℕ).

namespace OMA.P_oeis_a322072_R1_H1

open OMA.S_oeis_a322072

set_option maxRecDepth 100000 in
lemma table : (List.range 200).all (fun i =>
    decide (IsSquare (a (i + 2) - a (i + 1)) ↔ (i + 1 = 1 ∨ i + 1 = 5 ∨ i + 1 = 6))) = true := by
  decide +kernel

end OMA.P_oeis_a322072_R1_H1

open OMA.P_oeis_a322072_R1_H1

theorem OMA.solution : OMA.R_oeis_a322072_R1.H1 := by
  intro n h1 h2
  have h := List.all_eq_true.mp table (n - 1) (List.mem_range.mpr (by omega))
  rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at h
  exact of_decide_eq_true h