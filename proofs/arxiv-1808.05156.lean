import OMAStatements.S_arxiv_1808_05156

open OMA.S_arxiv_1808_05156 Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05156.main := by
  intro n ψ ϕ φ k d s hψ hϕ
  have hdet : ∀ t, IsUnit (basis ψ ϕ t).det := by
    intro t
    induction t with
    | zero => simp [basis]
    | succ t ih =>
      simp only [basis, Matrix.det_mul]
      refine IsUnit.mul ?_ ih
      rw [transition, Matrix.det_fin_two_of, isUnit_iff_ne_zero]
      have h1 := hψ (t + 1)
      have h2 := hϕ t
      have : (1 - ϕ t * (1 - ψ (t + 1))) * ϕ t - ϕ t * (1 - ψ (t + 1)) * (1 - ϕ t) =
          ψ (t + 1) * ϕ t := by ring
      rw [this]
      exact mul_ne_zero h1 h2
  intro t j
  have claim : ∀ t, (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) 0 =
      mix (ψ t) (basic n ψ ϕ φ k d s j t).1 (basic n ψ ϕ φ k d s j t).2 ∧
      (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) 1 = (basic n ψ ϕ φ k d s j t).2 := by
    intro t
    induction t with
    | zero =>
      simp [basis, stored, basic, mix]
      ring
    | succ t ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hv : basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t =
          ![mix (ψ t) (basic n ψ ϕ φ k d s j t).1 (basic n ψ ϕ φ k d s j t).2,
            (basic n ψ ϕ φ k d s j t).2] := by
        ext i
        fin_cases i
        · exact ih0
        · exact ih1
      have hstep : basis ψ ϕ (t + 1) *ᵥ stored n ψ ϕ φ k d s j (t + 1) =
          transition (ψ (t + 1)) (ϕ t) *ᵥ (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) +
          ![(1 - ψ (t + 1) * (1 - n * φ t)) * (if j = k t then d t else 0),
            if j = k t then d t else 0] := by
        rw [stored, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (hdet _), Matrix.one_mulVec]
        congr 1
        simp only [basis]
        rw [← Matrix.mulVec_mulVec]
      rw [hstep, hv]
      simp only [basic, mix, transition, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.add_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
      constructor <;> ring
  obtain ⟨h0, h1⟩ := claim t
  dsimp only
  rw [h0, h1]
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold mix
  rw [div_eq_iff (hψ t)]
  ring
