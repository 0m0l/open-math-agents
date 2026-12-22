import OMAReductions.R_Erdos340_erdos_340_variants_cofinite_sub_R1

open scoped Pointwise

theorem OMA.solution :
    OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1.H1 := by
  rintro ⟨N₀, hN₀⟩
  rw [Filter.eventually_cofinite]
  refine (Set.finite_lt_nat N₀).subset fun n hn => ?_
  by_contra hlt
  have hge : N₀ ≤ n := not_lt.mp hlt
  obtain ⟨i, d, _, hd⟩ := hN₀ n hge
  apply hn
  refine ⟨Finset.greedySidon (i + d), ⟨i + d, rfl⟩, Finset.greedySidon i, ⟨i, rfl⟩, ?_⟩
  dsimp only
  omega
