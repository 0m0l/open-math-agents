import OMAReductions.R_Erdos388_erdos_388_R1_H1_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H1_R2_H1_R1.H1 := by
  intro k hk
  apply Set.finite_empty.subset
  rintro ⟨a, b⟩ ⟨hsep, heq⟩
  change a + k ≤ b at hsep
  have hab : a < b := by omega
  have hprod : (∏ i ∈ Finset.Icc 1 k, (a + i)) < ∏ i ∈ Finset.Icc 1 k, (b + i) := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro i hi
      have hi₁ := (Finset.mem_Icc.mp hi).1
      omega
    · intro i _
      exact Nat.add_lt_add_right hab i
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  exact (hprod.ne heq).elim
