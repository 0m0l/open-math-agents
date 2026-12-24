import OMAReductions.R_oeis_a154404_R1_H2_R1

open OMA.S_oeis_a154404

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a154404_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst hn
  rw [a]
  apply Finset.card_pos.mpr
  refine ⟨(197, 4, 1), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    omega
  · refine ⟨by norm_num, by decide, ?_⟩
    norm_num [Nat.fib, catalan]
