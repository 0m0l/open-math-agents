import OMAStatements.S_mo_201004

/-!
Spline overshoot on compact domains. Pick a tuple of maximum absolute
collocation determinant (a Fekete tuple). Each cardinal function is a ratio
of two such determinants, so its absolute value cannot exceed one.

Proposed statement: https://github.com/lefttosolve2/open-math-agents/pull/167873
Source: https://mathoverflow.net/questions/201004
Proof credit: @thomasharvey94
-/

open OMA.S_mo_201004 Finset Matrix

theorem OMA.solution : type_of% @OMA.S_mo_201004.main := by
  classical
  intro n _ X _ _ φ hex
  obtain ⟨u, hu⟩ := hex
  have hc : Continuous (coll φ) := by
    apply continuous_pi
    intro j
    apply continuous_pi
    intro i
    exact (φ j).continuous.comp (continuous_apply i)
  obtain ⟨t, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set (Fin n → X)).Nonempty from ⟨u, Set.mem_univ _⟩)
    hc.matrix_det.abs.continuousOn
  have hdet : 0 < |(coll φ t).det| :=
    lt_of_lt_of_le (abs_pos.mpr hu) (hmax (Set.mem_univ u))
  refine ⟨t, abs_pos.mp hdet, ?_⟩
  intro c x
  let M := coll φ t
  let b : Fin n → ℝ := fun j => φ j x
  let w := M.cramer b
  have bound (i : Fin n) : |w i| ≤ |M.det| := by
    have upd : M.updateCol i b = coll φ (Function.update t i x) := by
      ext j k
      by_cases h : k = i
      · subst k; simp [coll, M, b]
      · simp [coll, M, b, Matrix.updateCol, Function.update, h]
    change |M.cramer b i| ≤ |M.det|
    rw [Matrix.cramer_apply, upd]
    exact hmax (Set.mem_univ _)
  have ident : M.det * spline φ c x = ∑ i, spline φ c (t i) * w i := by
    have h := congrArg (fun v : Fin n → ℝ => dotProduct c v) (M.mulVec_cramer b)
    rw [Matrix.dotProduct_mulVec] at h
    change (∑ i, spline φ c (t i) * w i) = _ at h
    rw [h]
    dsimp [dotProduct, spline, b]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  let B := ‖fun i => spline φ c (t i)‖
  have result : |M.det| * |spline φ c x| ≤ (n : ℝ) * B * |M.det| := by
    calc
      _ = |∑ i, spline φ c (t i) * w i| := by rw [← abs_mul, ident]
      _ ≤ ∑ i, |spline φ c (t i) * w i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, (B * |M.det|) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (show |spline φ c (t i)| ≤ B from
          norm_le_pi_norm (fun j => spline φ c (t j)) i) (bound i) (abs_nonneg _) (norm_nonneg _)
      _ = _ := by simp [mul_assoc]
  nlinarith only [result, hdet]
