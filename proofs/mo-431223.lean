import OMAStatements.S_mo_431223

open OMA.S_mo_431223 Equiv Perm Finset

-- classSize is the fibre count of cycleType (card_of_cycleType); one simp then matches both quotients.
theorem OMA.solution : type_of% @OMA.S_mo_431223.main := by
  have m n (σ : Perm (Fin n)) : σ.cycleType ∈ shapes n := by
    simp [shapes]
    exact ⟨⟨_, σ.partition.2, by simp [σ.partition.3]⟩, filter_parts_partition_eq_cycleType⟩
  simp [show ∀ n s, classSize n s = #{σ : Perm (Fin n) | σ.cycleType = s} by simp [classSize, card_of_cycleType],
    sum_card_fiberwise_eq_card_filter, m, observed, partition, sum_cycleType, filter_filter]
