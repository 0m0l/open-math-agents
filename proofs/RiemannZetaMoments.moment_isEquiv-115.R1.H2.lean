import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_115_R1

open scoped Nat

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1.H2 := by
  dsimp only [OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1.H2]
  norm_num [Finset.prod_range_succ, Nat.factorial]
