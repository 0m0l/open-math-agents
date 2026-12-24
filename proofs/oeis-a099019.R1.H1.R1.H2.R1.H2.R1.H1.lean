import OMAReductions.R_oeis_a099019_R1_H1_R1_H2_R1_H2_R1

-- Entry i supplies the smaller prime in a decomposition of 304 + 4i.
private def chosen (i : Fin 75) : ℕ :=
  ([11, 31, 5, 3, 3, 7, 11, 19, 5, 3, 7, 11, 3, 3, 7,
    5, 19, 5, 3, 7, 5, 5, 3, 7, 3, 3, 7, 3, 7, 11,
    3, 7, 11, 3, 7, 5, 5, 3, 7, 3, 3, 5, 5, 13, 13,
    5, 31, 5, 5, 13, 5, 5, 3, 7, 11, 3, 5, 11, 13, 17,
    3, 7, 5, 47, 3, 7, 5, 3, 5, 3, 7, 11, 5, 3, 7] : List ℕ).getD i.val 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checks : ∀ i : Fin 75,
    (chosen i).Prime ∧ (304 + 4 * i.val - chosen i).Prime ∧
    chosen i + (304 + 4 * i.val - chosen i) = 304 + 4 * i.val := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a099019_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi hmod
  let i : Fin 75 := ⟨(k - 304) / 4, by omega⟩
  have he : k = 304 + 4 * i.val := by dsimp [i]; omega
  obtain ⟨hp, hq, hsum⟩ := checks i
  exact ⟨chosen i, 304 + 4 * i.val - chosen i, hp, hq, Or.inl (hsum.trans he.symm)⟩

