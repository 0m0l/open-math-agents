import OMAStatements.S_mo_235812
open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235812.main) := by
  intro h
  obtain ⟨K, hK⟩ := h 2 1 (by decide) (fun _ _ => 1) (by intros; norm_num)
  let t := max K 1 + 1
  have ht : 1 < t := by dsimp [t]; linarith [le_max_right K 1]
  have htK : K < t := by dsimp [t]; linarith [le_max_left K 1]
  have hn : t ≠ 0 := by linarith
  let w : Fin 2 → ℝ := ![t, t⁻¹]
  let A := vecMulVec w w
  have hsym : A.IsSymm := transpose_vecMulVec w w
  have off (i j : Fin 2) (hij : i ≠ j) : A i j = 1 := by
    fin_cases i <;> fin_cases j <;> first | contradiction | simp [A, w, vecMulVec, hn]
  have hr := rank_submatrix_le A (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
  have hone : A.submatrix (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) = 1 := by
    ext i j; fin_cases i; fin_cases j; exact off 0 1 (by decide)
  rw [hone, rank_one] at hr
  have he : A.mulVec w = (t^2 + t⁻¹^2) • w := by
    ext i; simp [A, mulVec, dotProduct, vecMulVec, Fin.sum_univ_two, w]; ring
  have hu := hK A hsym (le_antisymm (rank_vecMulVec_le w w) (by simpa using hr))
    (fun i => by fin_cases i <;> simp [A, w, vecMulVec] <;> positivity) off (t^2 + t⁻¹^2) (by positivity)
    ⟨w, fun he => hn (congrFun he 0), by
      rw [hsym, ← mulVec_mulVec, he, mulVec_smul, he, smul_smul, ← sq]⟩
  nlinarith [sq_nonneg (t⁻¹), mul_pos (sub_pos.mpr ht) (lt_trans zero_lt_one ht)]

