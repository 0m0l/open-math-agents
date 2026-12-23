import OMAStatements.S_mo_412654

open OMA.S_mo_412654 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_412654.main := fun m n k hk => by
  have rk (M : Matrix (Fin m) (Fin n) ℝ) :
      Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin M)) = M.rank := by
    change Module.finrank ℝ (LinearMap.range (Matrix.toLpLin 2 2 M)) = _
    rw [Matrix.toLpLin_eq_toLin]
    exact (Matrix.rank_eq_finrank_range_toLin M _ _).symm
  have tz (M : Matrix (Fin m) (Fin n) ℝ) (h : M.rank ≤ k) : tailNorm k M = 0 := by
    rw [tailNorm, Finset.sum_eq_zero fun i hi => by
      rw [show (Matrix.toEuclideanLin M).singularValues i = 0 by
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range, rk]
        exact h.trans (Finset.mem_Ico.mp hi).1, zero_pow two_ne_zero], Real.sqrt_zero]
  refine ⟨fun hc => by_contra fun hlt => ?_, fun hmin => ?_⟩
  · rw [not_le, lt_min_iff] at hlt
    let A : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of (fun (i : Fin m) (t : Fin k) => if i.1 = t.1 then (1 : ℝ) else 0) *
      Matrix.of (fun (t : Fin k) (j : Fin n) => if j.1 = t.1 then (1 : ℝ) else 0)
    let B : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of (fun (i : Fin m) (_ : Fin 1) => if i.1 = k then (1 : ℝ) else 0) *
      Matrix.of (fun (_ : Fin 1) (j : Fin n) => if j.1 = k then (1 : ℝ) else 0)
    have hA : A.rank ≤ k := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
    have hB : B.rank ≤ k := ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)).trans hk
    let M : Matrix (Fin m) (Fin n) ℝ := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B
    have hle := hc.2 (Set.mem_univ A) (Set.mem_univ B)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    rw [tz A hA, tz B hB, smul_zero, add_zero] at hle
    have hsub : M.submatrix (Fin.castLE hlt.1) (Fin.castLE hlt.2) =
        Matrix.diagonal fun _ : Fin (k + 1) => (1 / 2 : ℝ) := by
      ext a b
      rw [Matrix.submatrix_apply]
      change ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) (Fin.castLE hlt.1 a) (Fin.castLE hlt.2 b) = _
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
      simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Fin.val_castLE, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.diagonal_apply, smul_eq_mul]
      by_cases ha : a.1 < k
      · rw [Finset.sum_eq_single (⟨a.1, ha⟩ : Fin k)
          (fun t _ ht => by simp [show a.1 ≠ t.1 from fun e => ht (Fin.ext e.symm)])
          (fun h => absurd (Finset.mem_univ _) h)]
        rcases eq_or_ne a b with rfl | hab
        · simp [ha.ne]
        · have hne := Fin.val_ne_of_ne hab
          simp [hab, ha.ne, hne.symm]
      · have hak : a.1 = k := by omega
        rw [Finset.sum_eq_zero fun t _ => by simp [show a.1 ≠ t.1 by omega]]
        rcases eq_or_ne a b with rfl | hab
        · simp [hak]
        · have hne := Fin.val_ne_of_ne hab
          rw [hak] at hne
          simp [hab, hak, hne.symm]
    have hrk : k + 1 ≤ M.rank := by
      have h := Matrix.rank_submatrix_le M (Fin.castLE hlt.1) (Fin.castLE hlt.2)
      rwa [hsub, Matrix.rank_diagonal, Fintype.card_subtype,
        Finset.filter_true_of_mem (fun _ _ => by norm_num), Finset.card_univ, Fintype.card_fin] at h
    have hpos : 0 < (Matrix.toEuclideanLin M).singularValues k := by
      rw [LinearMap.singularValues_pos_iff_lt_finrank_range, rk]; omega
    have hgt : 0 < tailNorm k M := Real.sqrt_pos.mpr <|
      (pow_pos hpos 2).trans_le <| Finset.single_le_sum (fun _ _ => sq_nonneg _)
        (Finset.mem_Ico.mpr ⟨le_rfl, hlt.1⟩)
    linarith
  · have : tailNorm (m := m) (n := n) k = fun _ => 0 :=
      funext fun M => tz M ((le_min M.rank_le_height M.rank_le_width).trans hmin)
    rw [this]; exact convexOn_const 0 convex_univ
