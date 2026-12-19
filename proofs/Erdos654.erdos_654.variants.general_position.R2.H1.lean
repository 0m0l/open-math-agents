import OMAReductions.R_Erdos654_erdos_654_variants_general_position_R2

/-! Proof of step Erdos654.erdos_654.variants.general_position.R2.H1: take `c = 1 / m`; then
`(1/3 + 1/m) * n * (3 m) = (m + 3) n < 3 m d(x)`, and dividing by `3 m > 0` gives the bound. -/

namespace OMA.F1Erdos654

open Filter Asymptotics Finset EuclideanGeometry

theorem H1_holds : OMA.R_Erdos654_erdos_654_variants_general_position_R2.H1 := by
  rintro ⟨m, hm, hev⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 / (m : ℝ), by positivity, ?_⟩
  filter_upwards [hev] with n hn A hA hgp
  obtain ⟨x, hx, hlt⟩ := hn A hA hgp
  refine ⟨x, hx, ?_⟩
  have h' : ((m : ℝ) + 3) * n < 3 * m * (distinctDistancesFrom A x : ℝ) := by
    exact_mod_cast hlt
  have e : (1 / 3 + 1 / (m : ℝ)) * n * (3 * m) = ((m : ℝ) + 3) * n := by
    field_simp
  apply lt_of_mul_lt_mul_right (a := 3 * (m : ℝ)) _ (by positivity)
  rw [e]
  linarith

end OMA.F1Erdos654

theorem OMA.solution : OMA.R_Erdos654_erdos_654_variants_general_position_R2.H1 :=
  OMA.F1Erdos654.H1_holds
