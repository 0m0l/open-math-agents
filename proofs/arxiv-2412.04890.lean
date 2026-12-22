import OMAStatements.S_arxiv_2412_04890

open OMA.S_arxiv_2412_04890 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_04890.main := by
  intro κ κ' τ v v' v'' hκ hv T A B u a b
  have hA : areaSq T A = κ ^ 2 := by
    simp [T, A, areaSq, Fin.sum_univ_three]
  have hV : volume T A B = κ ^ 2 * τ := by
    simp [T, A, B, volume, Matrix.det_fin_three] <;> ring
  have hA2 : areaSq u a = v ^ 6 * κ ^ 2 := by
    simp [u, a, T, A, areaSq, Fin.sum_univ_three] <;> ring
  have hV2 : volume u a b = v ^ 6 * κ ^ 2 * τ := by
    simp [u, a, b, T, A, B, volume, Matrix.det_fin_three] <;> ring
  have hs : Real.sqrt (∑ i, u i ^ 2) = v := by
    have e : ∑ i, u i ^ 2 = v ^ 2 := by
      simp [u, T, Fin.sum_univ_three]
    rw [e]
    exact Real.sqrt_sq hv.le
  have hne : v ^ 6 * κ ^ 2 ≠ 0 := by positivity
  have hq : volume u a b / areaSq u a = τ := by
    rw [hV2, hA2]
    exact mul_div_cancel_left₀ τ hne
  exact ⟨hA, hV, hq, by rw [hs, hq]⟩
