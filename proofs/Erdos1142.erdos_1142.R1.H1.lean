import OMAReductions.R_Erdos1142_erdos_1142_R1

theorem OMA.solution : OMA.R_Erdos1142_erdos_1142_R1.H1 := by
  intro h
  rw [Set.infinite_coe_iff, Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨m, hmN, hm⟩ := h N
  refine ⟨4290 * m + 2145, ⟨by omega, fun k hk hlt => ?_⟩, by omega⟩
  apply hm k
  rw [Finset.mem_Icc]
  refine ⟨hk, Nat.le_log_of_pow_le (by norm_num) (by omega)⟩
