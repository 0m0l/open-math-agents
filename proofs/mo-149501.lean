import OMAStatements.S_mo_149501

open OMA.S_mo_149501

namespace OMA.P_mo_149501

lemma focal_all (t : ℝ) : focal (0, 1/2, t) := by
  left
  refine ⟨((0:ℝ), t, (1/2:ℝ)), ?_, ?_⟩
  · simp [cyl]
  · intro hs
    set p : E := ((0:ℝ), t, (1/2:ℝ)) with hp
    have hd : DifferentiableAt ℝ cyl p := by
      unfold cyl
      fun_prop
    obtain ⟨v, hv⟩ := hs ((1:ℝ), (0:ℝ), (0:ℝ))
    have hγ : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
      have := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
      simpa using this
    have hc : HasDerivAt (fun s : ℝ => cyl (p + s • v)) (fderiv ℝ cyl p v) 0 := by
      have hd' : HasFDerivAt cyl (fderiv ℝ cyl p) (p + (0:ℝ) • v) := by
        simpa using hd.hasFDerivAt
      exact hd'.comp_hasDerivAt (0:ℝ) hγ
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)
      (p := cyl (p + (0:ℝ) • v))).comp_hasDerivAt (0:ℝ) hc
    have hf : (Prod.fst ∘ fun s : ℝ => cyl (p + s • v)) = fun s : ℝ => (-2 * v.1 * v.2.2) * s ^ 2 := by
      funext s
      simp [cyl, hp]
      ring
    rw [hf] at h1
    have h2 : HasDerivAt (fun s : ℝ => (-2 * v.1 * v.2.2) * s ^ 2) 0 0 := by
      have := ((hasDerivAt_pow 2 (0:ℝ)).const_mul (-2 * v.1 * v.2.2))
      simpa using this
    have := h1.unique h2
    rw [hv] at this
    simp at this

end OMA.P_mo_149501

theorem OMA.solution : type_of% @OMA.S_mo_149501.main := by
  intro h
  obtain ⟨ε, hε, hs⟩ := h 0 (OMA.P_mo_149501.focal_all 0)
  have := hs (ε / 2) (OMA.P_mo_149501.focal_all _) (by
    rw [sub_zero, abs_of_pos (by linarith)]
    linarith)
  linarith
