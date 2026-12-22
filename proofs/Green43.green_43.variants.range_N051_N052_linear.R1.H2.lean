import OMAReductions.R_Green43_green_43_variants_range_N051_N052_linear_R1

open Green43 in
theorem OMA.solution : OMA.R_Green43_green_43_variants_range_N051_N052_linear_R1.H2 := by
  classical
  intro N a lo hi
  refine ⟨fun x hx => ?_, ?_⟩
  · unfold sievedSet at hx
    rw [Finset.mem_filter] at hx
    exact hx.1
  · intro p hp hlo hhi n hn hd
    unfold sievedSet
    rw [Finset.mem_filter]
    exact ⟨hn, p, hp, hlo, hhi, hd⟩
