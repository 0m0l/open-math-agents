import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro S _ _ r
  dsimp only
  let reach (s : S) := Finset.univ.filter (Relation.ReflTransGen r s)
  have existsCard : ∃ n, ∃ s, (reach s).card = n :=
    ⟨_, Classical.choice ‹Nonempty S›, rfl⟩
  obtain ⟨a, ha⟩ := Nat.find_spec existsCard
  refine ⟨a, fun b hab => ?_⟩
  have subset : reach b ⊆ reach a := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.trans (Finset.mem_filter.mp ht).2⟩
  have cardLe : (reach a).card ≤ (reach b).card :=
    ha.symm ▸ Nat.find_min' existsCard ⟨b, rfl⟩
  have equal := Finset.eq_of_subset_of_card_le subset cardLe
  have self : a ∈ reach a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  exact (Finset.mem_filter.mp (equal.symm ▸ self)).2
