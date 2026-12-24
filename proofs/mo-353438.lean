import OMAStatements.S_mo_353438

open OMA.S_mo_353438

theorem OMA.solution : type_of% @OMA.S_mo_353438.main := by
  intro a dt
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ + dt • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let c : ℝ × ℝ := (a * dt ^ 2 / 2, a * dt)
  have hL : ∀ z, L z = (z.1 + dt * z.2, z.2) := by
    intro z; simp [L]
  have hcol : ∀ z : ℝ × ℝ, (!![1, dt; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec (column z) =
      ![z.1 + dt * z.2, z.2] := by
    intro z; ext i; fin_cases i <;> simp [column, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨fun z => L z + c, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z0 t
    simp only [hL, trajectory, c]
    ext <;> simp <;> ring
  · intro z
    rw [hcol]; ext i; fin_cases i <;> simp [column, hL, c] <;> ring
  · intro z
    have h : HasFDerivAt (fun z => L z + c) L z := L.hasFDerivAt.add_const c
    refine ⟨h.differentiableAt, fun δ => ?_⟩
    rw [h.fderiv, hcol, hL]; rfl
  · rintro G ⟨_, hG, _⟩
    funext z
    have h0 := congrFun (hG z) 0
    have h1 := congrFun (hG z) 1
    rw [hcol] at h0 h1
    simp [column] at h0 h1
    rw [hL]
    ext
    · simp [c, h0]
    · simp [c, h1]
