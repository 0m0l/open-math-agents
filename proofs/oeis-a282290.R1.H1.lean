import OMAReductions.R_oeis_a282290_R1

-- Step oeis-a282290.R1.H1: finite range 9 <= n <= 200.  Kernel evaluation
-- checks the count a n directly from its definition.
-- Credit: @chenran818

open Finset OMA.S_oeis_a282290

set_option maxHeartbeats 0 in
theorem check : ∀ n ∈ Finset.Icc 9 200, 0 < a n := by
  unfold OMA.S_oeis_a282290.a
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a282290_R1.H1 := by
  intro n hn200 hn8
  exact check n (Finset.mem_Icc.mpr ⟨by omega, hn200⟩)
