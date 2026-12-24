import OMAReductions.R_OpenQuantumProblem35_ame_10_10_open_R4

-- Step OpenQuantumProblem35.ame_10_10_open.R4.H2: hypothesis H2 of reduction OpenQuantumProblem35.ame_10_10_open.R4
-- Credit: @VashaTS
-- H2 := for a state on 2m parties, a maximally mixed reduction on the first m parties
--       gives a maximally mixed reduction on the last m parties.

-- Write the amplitudes as a square matrix M (rows: first m parties, columns: last m parties).
-- The hypothesis says M * Mᴴ = c • 1 with c = 1 / d^m, so (c⁻¹ • M) * Mᴴ = 1. A one-sided
-- inverse of a square matrix is two-sided, hence Mᴴ * M = c • 1, and that is the reduced
-- density matrix of the state with the two halves swapped.
theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_10_10_open_R4.H2 := by
  intro m d hm hd ψ h
  have hk : 2 * m - m = m := by omega
  have : NeZero d := ⟨by omega⟩
  let e : Fin (2 * m - m) ≃ Fin m := finCongr hk
  let E : OpenQuantumProblem35.Config m d ≃ OpenQuantumProblem35.Config (2 * m - m) d :=
    Equiv.arrowCongr e.symm (Equiv.refl (Fin d))
  let M : Matrix (OpenQuantumProblem35.Config m d) (OpenQuantumProblem35.Config m d) ℂ :=
    fun x z => ψ (OpenQuantumProblem35.combineFirst (n := 2 * m) (d := d) m (by omega) x (E z))
  have hc : (Fintype.card (OpenQuantumProblem35.Config m d) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  -- the hypothesis, as a matrix identity
  have hM : M * M.conjTranspose =
      ((Fintype.card (OpenQuantumProblem35.Config m d) : ℂ)⁻¹) •
        (1 : Matrix (OpenQuantumProblem35.Config m d) (OpenQuantumProblem35.Config m d) ℂ) := by
    ext x y
    have hxy := congrFun (congrFun h x) y
    unfold OpenQuantumProblem35.reducedDensityFirst OpenQuantumProblem35.maximallyMixed at hxy
    rw [← hxy, Matrix.mul_apply]
    exact Fintype.sum_equiv E _ _ (fun z => rfl)
  -- the one-sided inverse is two-sided
  have hN : ((Fintype.card (OpenQuantumProblem35.Config m d) : ℂ) • M) * M.conjTranspose = 1 := by
    rw [Matrix.smul_mul, hM, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hN' : M.conjTranspose * ((Fintype.card (OpenQuantumProblem35.Config m d) : ℂ) • M) = 1 :=
    mul_eq_one_comm.mp hN
  have hM' : M.conjTranspose * M =
      ((Fintype.card (OpenQuantumProblem35.Config m d) : ℂ)⁻¹) •
        (1 : Matrix (OpenQuantumProblem35.Config m d) (OpenQuantumProblem35.Config m d) ℂ) := by
    rw [Matrix.mul_smul] at hN'
    rw [← hN', smul_smul, inv_mul_cancel₀ hc, one_smul]
  -- the swapped state reads the amplitudes with the two halves exchanged
  have hswap : ∀ (x : OpenQuantumProblem35.Config m d)
      (z : OpenQuantumProblem35.Config (2 * m - m) d),
      (OpenQuantumProblem35.permuteState
        { toFun := fun i => if h : i.1 < m then ⟨i.1 + m, by omega⟩ else ⟨i.1 - m, by omega⟩
          invFun := fun i => if h : i.1 < m then ⟨i.1 + m, by omega⟩ else ⟨i.1 - m, by omega⟩
          left_inv := fun i => by
            by_cases h : i.1 < m
            · have h2 : ¬ i.1 + m < m := by omega
              apply Fin.ext; simp [h, h2]
            · have h2 : i.1 - m < m := by omega
              apply Fin.ext; simp [h, h2]; omega
          right_inv := fun i => by
            by_cases h : i.1 < m
            · have h2 : ¬ i.1 + m < m := by omega
              apply Fin.ext; simp [h, h2]
            · have h2 : i.1 - m < m := by omega
              apply Fin.ext; simp [h, h2]; omega } ψ)
        (OpenQuantumProblem35.combineFirst (n := 2 * m) (d := d) m (by omega) x z) =
      M (E.symm z) x := by
    intro x z
    rw [OpenQuantumProblem35.permuteState_apply]
    refine congrArg (fun w => ψ.ofLp w) (funext fun i => ?_)
    by_cases hi : i.1 < m
    · have h2 : ¬ i.1 + m < m := by omega
      simp only [OpenQuantumProblem35.permuteConfig, OpenQuantumProblem35.combineFirst,
        Equiv.coe_fn_mk, hi, h2, dite_true, dite_false]
      show z _ = z _
      congr 1
      apply Fin.ext
      simp [e]
    · have h2 : i.1 - m < m := by omega
      simp only [OpenQuantumProblem35.permuteConfig, OpenQuantumProblem35.combineFirst,
        Equiv.coe_fn_mk, hi, h2, dite_true, dite_false]
      show x _ = x _
      congr 1
  unfold OpenQuantumProblem35.HasMaximallyMixedFirstReduction
  ext x y
  unfold OpenQuantumProblem35.reducedDensityFirst OpenQuantumProblem35.maximallyMixed
  have hyx := congrFun (congrFun hM' y) x
  rw [Matrix.mul_apply] at hyx
  have hsum : (∑ z : OpenQuantumProblem35.Config (2 * m - m) d,
        M (E.symm z) x * star (M (E.symm z) y)) =
      ∑ w : OpenQuantumProblem35.Config m d, M.conjTranspose y w * M w x := by
    refine Fintype.sum_equiv E.symm _ _ (fun z => ?_)
    rw [Matrix.conjTranspose_apply, mul_comm]
  simp only [hswap]
  rw [hsum, hyx]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hyx' : ¬ y = x := fun h' => hxy h'.symm
    simp [Matrix.smul_apply, hxy, hyx']
