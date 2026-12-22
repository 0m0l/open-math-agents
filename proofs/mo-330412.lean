import OMAStatements.S_mo_330412
theorem OMA.solution : type_of% @OMA.S_mo_330412.main := by
  rintro n hn hn2 ⟨A, hA⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let c : ℝ → Fin n → ℝ := fun t i =>
    (if i = i0 then 1 - 2 * t else 0) + if i = i1 then 4 * t * (1 - t) else 0
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hc1 : c 1 = -c 0 := by ext i; by_cases h : i = i0 <;> simp [c, h] <;> norm_num
  have hf1 : (A (c 1)).det = -(A (c 0)).det := by
    rw [hc1, map_neg, Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow, neg_one_mul]
  have hcont : Continuous fun t => (A (c t)).det :=
    (A.continuous_of_finiteDimensional.comp <| continuous_pi fun i => by
      dsimp [c]; split_ifs <;> fun_prop).matrix_det
  have hmem : (0 : ℝ) ∈ Set.uIcc ((A (c 0)).det) ((A (c 1)).det) := by
    rw [hf1, Set.mem_uIcc]
    rcases le_total 0 (A (c 0)).det with h | h <;> [right; left] <;> exact ⟨by linarith, by linarith⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hcont.continuousOn hmem
  have hs : (∑ i, c t i ^ 2) ^ n = 0 := by rw [← hA]; simpa using ht
  have hzero : ∀ i, c t i = 0 := fun i => sq_eq_zero_iff.1 <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 (eq_zero_of_pow_eq_zero hs) i (Finset.mem_univ i)
  have h1 := hzero i0; have h2 := hzero i1
  simp [c, h01, h01.symm] at h1 h2; rcases h2 with h2 | h2 <;> linarith
