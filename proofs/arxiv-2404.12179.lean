import OMAStatements.S_arxiv_2404_12179

open OMA.S_arxiv_2404_12179
open Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_12179.main := by
  unfold MainClaim
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ m A P
    refine ⟨?_, Matrix.charpoly_transpose A, ?_⟩
    · rw [Matrix.charpoly_mul_comm, ← mul_assoc, P.inv_mul, one_mul]
    · intro s
      have h : P.val * (A - s • (1 : Matrix (Fin m) (Fin m) R)) * (P⁻¹).val =
          P.val * A * (P⁻¹).val - s • (1 : Matrix (Fin m) (Fin m) R) := by
        rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, P.mul_inv]
      rw [← h, Matrix.det_units_conj]
  · dsimp only
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 1]
    have hB : B = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hApoly : A.charpoly = (X - 1) ^ 2 := by
      have ht : A.trace = 2 := by
        norm_num [A, Matrix.trace, Fin.sum_univ_two]
      have hd : A.det = 1 := by
        norm_num [A, Matrix.det_fin_two]
      rw [Matrix.charpoly_fin_two, ht, hd, map_ofNat, map_one]
      ring
    have hBpoly : B.charpoly = (X - 1) ^ 2 := by
      rw [hB, Matrix.charpoly_one, Fintype.card_fin]
    refine ⟨hApoly, hBpoly, hApoly.trans hBpoly.symm, ?_⟩
    change ∀ P : GL (Fin 2) ℚ, P.val * B * (P⁻¹).val ≠ A
    intro P h
    rw [hB, mul_one, P.mul_inv] at h
    have hEntry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) h
    change (0 : ℚ) = 1 at hEntry
    exact zero_ne_one hEntry
  · intro G _ n Gamma charFr charA hGamma hA
    apply Finset.prod_congr rfl
    intro i hi
    have hi' : i ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← hGamma i hi', hA i hi', _root_.inv_zpow', pow_succ, mul_neg_one]
  · intro R _ m A f
    exact ⟨f.exact_subtype_ker_map, f.exact_map_mkQ_range,
      Submodule.subtype_injective _, Submodule.mkQ_surjective _⟩
  · intro F _ m A f
    have hker := f.finrank_range_add_finrank_ker
    have hquot := (LinearMap.range f).finrank_quotient_add_finrank
    rw [add_comm] at hker
    exact Nat.add_right_cancel (hker.trans hquot.symm)
