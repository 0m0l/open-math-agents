import OMAReductions.R_oeis_a088070_R1

open OMA.S_oeis_a088070

theorem OMA.solution : OMA.R_oeis_a088070_R1.H1 := by
  intro k hk
  refine ⟨2314, fun i hi => ?_⟩
  have hi8 : i < 8 := by omega
  unfold InSeq
  interval_cases i <;> refine ⟨by norm_num, ?_⟩ <;>
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.primeFactors, Nat.primeFactorsList_ofNat] <;>
    first
      | decide
      | rfl
      | simp
