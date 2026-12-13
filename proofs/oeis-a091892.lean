import OMAStatements.S_oeis_a091892

open OMA.S_oeis_a091892

def badPartition : Nat.Partition 331775 where
  parts := {55295, 48127, 32759, 32751, 32735, 32703, 32639, 32511, 32255}
  parts_pos := by
    intro i hi
    simp at hi
    omega
  parts_sum := by norm_num

theorem badPartition_good : ∀ j ∈ badPartition.parts, weight j = weight 331775 := by decide
theorem bad_threshold : threshold 331775 := by tauto
theorem bad_nonmember : ¬ member 331775 := by
  rintro ⟨p, -, hu⟩
  have h := congrArg (fun q : Nat.Partition 331775 => q.parts.card)
    ((hu (Nat.Partition.indiscrete 331775) (by simp)).trans (hu _ badPartition_good).symm)
  norm_num [badPartition, Nat.Partition.indiscrete_parts] at h

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a091892.main) := fun h =>
  bad_nonmember ((h.2 331775 (by omega)).mpr bad_threshold)

