import OMAStatements.S_mo_300152

-- Original counterexample: @cclyles. Step sequence from @yuiseki's proof (#86308).
-- Only the second term changes on squaring, and it has a negative coefficient.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300152.main) := by
  intro h
  specialize h 2 (fun i => if i ≤ 1 then 1 else 1 / 2)
  norm_num [Finset.sum_Icc_succ_top, Antitone, -not_forall] at h
  apply h <;> intros <;> split_ifs <;> norm_num
  omega
