import OMAStatements.S_mo_66958

open scoped MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_66958.main := by
  intro N hN W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [Submodule.eq_top_iff']
    have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let TN : SL(2, ℤ) := ⟨!![1, (N : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
    let SN : SL(2, ℤ) := ⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two]⟩
    have hTN : TN ∈ CongruenceSubgroup.Gamma N := by
      rw [CongruenceSubgroup.Gamma_mem]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [TN] <;> simp
    have hSN : SN ∈ CongruenceSubgroup.Gamma N := by
      rw [CongruenceSubgroup.Gamma_mem]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [SN] <;> simp
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have he0 : ![1, 0] ∈ W := by
      by_cases hv1 : v 1 = 0
      · have hv00 : v 0 ≠ 0 := by
          intro h0
          apply hv0
          ext i
          fin_cases i <;> assumption
        have hsmul : (v 0)⁻¹ • v ∈ W := W.smul_mem _ hvW
        convert hsmul using 1
        ext i
        fin_cases i <;> simp [hv1, hv00]
      · have hTv : (TN.val.map (Int.castRingHom ℚ)).mulVec v ∈ W := hW TN hTN v hvW
        have hdiff : (TN.val.map (Int.castRingHom ℚ)).mulVec v - v ∈ W := W.sub_mem hTv hvW
        have hsmul : ((N : ℚ) * v 1)⁻¹ • ((TN.val.map (Int.castRingHom ℚ)).mulVec v - v) ∈ W :=
          W.smul_mem _ hdiff
        convert hsmul using 1
        ext i
        fin_cases i
        · simp [TN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          dsimp [Matrix.vecHead, Matrix.vecTail]
          field_simp [hN0, hv1]
          ring
        · simp [TN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          dsimp [Matrix.vecHead, Matrix.vecTail]
          simp
    have he1 : ![0, 1] ∈ W := by
      have hSe0 : (SN.val.map (Int.castRingHom ℚ)).mulVec ![1, 0] ∈ W := hW SN hSN ![1, 0] he0
      have hdiff : (SN.val.map (Int.castRingHom ℚ)).mulVec ![1, 0] - ![1, 0] ∈ W :=
        W.sub_mem hSe0 he0
      have hsmul : (N : ℚ)⁻¹ • ((SN.val.map (Int.castRingHom ℚ)).mulVec ![1, 0] - ![1, 0]) ∈ W :=
        W.smul_mem _ hdiff
      convert hsmul using 1
      ext i
      fin_cases i
      · simp [SN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [SN, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hN0]
    intro x
    have hx : x = x 0 • ![1, 0] + x 1 • ![0, 1] := by
      ext i
      fin_cases i <;> simp
    rw [hx]
    exact W.add_mem (W.smul_mem (x 0) he0) (W.smul_mem (x 1) he1)
