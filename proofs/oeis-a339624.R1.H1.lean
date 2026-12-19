import OMAReductions.R_oeis_a339624_R1

-- Step oeis-a339624.R1.H1: hypothesis H1 of reduction oeis-a339624.R1
-- Credit: @koolkao
-- H1 := ∀ n ∈ Finset.Icc 2 25, ∀ k ∈ Finset.Icc 5 12, ¬ Pal (n ^ k)
-- Proof: the 24 * 8 = 192 powers are evaluated by the kernel; none equals its digit reversal.

theorem OMA.solution : OMA.R_oeis_a339624_R1.H1 := by
  unfold OMA.R_oeis_a339624_R1.H1 OMA.S_oeis_a339624.Pal
  decide +kernel
