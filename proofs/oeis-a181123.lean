import OMAStatements.S_oeis_a181123

open OMA.S_oeis_a181123

theorem OMA.solution : type_of% @OMA.S_oeis_a181123.main := by
  refine ⟨⟨13, by decide, 8, 7, by decide, by decide, by decide⟩, ?_⟩
  rintro z hz ⟨x, y, hy, hxy, he⟩
  have hpow : y ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hxy _
  exact fermatLastTheoremThree y z x hy.ne' hz.ne' (by omega) (by omega)
