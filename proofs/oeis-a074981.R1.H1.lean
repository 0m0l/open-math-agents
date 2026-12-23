import OMAReductions.R_oeis_a074981_R1

theorem OMA.solution : OMA.R_oeis_a074981_R1.H1 := by
  intro n hn
  rcases eq_or_ne n 0 with rfl | h0
  · exact ⟨1, 1, 2, 2, by omega, by omega, by omega, by omega, by norm_num⟩
  rcases eq_or_ne n 1 with rfl | h1
  · exact ⟨3, 2, 2, 3, by omega, by omega, by omega, by omega, by norm_num⟩
  rcases eq_or_ne n 4 with rfl | h4
  · exact ⟨2, 2, 3, 2, by omega, by omega, by omega, by omega, by norm_num⟩
  by_cases hodd : n % 2 = 1
  · let k := n / 2
    have hk : 1 ≤ k := by omega
    refine ⟨k + 1, k, 2, 2, by omega, by omega, by omega, by omega, ?_⟩
    have hn_eq : n = 2 * k + 1 := by omega
    rw [hn_eq]
    ring
  · have hmod4 : n % 4 = 0 := by omega
    let m := n / 4 - 1
    have hm : 1 ≤ m := by omega
    refine ⟨m + 2, m, 2, 2, by omega, by omega, by omega, by omega, ?_⟩
    have hn_eq : n = 4 * (m + 1) := by omega
    rw [hn_eq]
    ring
