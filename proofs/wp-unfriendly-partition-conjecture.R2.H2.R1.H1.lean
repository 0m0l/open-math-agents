import OMAReductions.R_wp_unfriendly_partition_conjecture_R2_H2_R1

theorem OMA.solution : OMA.R_wp_unfriendly_partition_conjecture_R2_H2_R1.H1 := by
  intro V inst G cover
  exact OMA.R_wp_unfriendly_partition_conjecture_R2_H2_R1.unfriendly_of_infinite_witness_neighbors G cover
