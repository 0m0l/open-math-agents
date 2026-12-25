import OMAReductions.R_Buchi_buchi_problem_R2

-- Credit: @bigdegenenergy

private lemma buchi_nonneg_root {s : ℤ} (h : IsSquare s) :
    ∃ y : ℤ, 0 ≤ y ∧ y ^ 2 = s := by
  obtain ⟨r, hr⟩ := h
  by_cases h₀ : 0 ≤ r
  · exact ⟨r, h₀, by simpa [pow_two] using hr.symm⟩
  · exact ⟨-r, by omega, by simpa [pow_two] using hr.symm⟩

private lemma buchi_sq_le {u v : ℤ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u ^ 2 ≤ v ^ 2 := by
  have h := mul_nonneg (show 0 ≤ v - u by omega) (show 0 ≤ v + u by omega)
  nlinarith only [h]

private lemma buchi_sq_lt {u v : ℤ} (hu : 0 ≤ u) (huv : u < v) :
    u ^ 2 < v ^ 2 := by
  have h := mul_pos (show 0 < v - u by omega) (show 0 < v + u by omega)
  nlinarith only [h]

theorem OMA.solution : OMA.R_Buchi_buchi_problem_R2.H1 := by
  intro t a ht hgap hs₀ hs₁
  obtain ⟨y, hy, hy_sq⟩ := buchi_nonneg_root hs₀
  obtain ⟨z, hz, hz_sq⟩ := buchi_nonneg_root hs₁
  have hhalf : t ≤ 2 * y := by
    by_contra! h
    have hlt := buchi_sq_lt (show 0 ≤ 2 * y by omega) h
    nlinarith only [hlt, hy_sq, hgap]
  have hdiff : z ^ 2 - y ^ 2 = 2 * t + 1 := by
    rw [hy_sq, hz_sq]
    ring
  have hyz : y < z := by
    by_contra! h
    have hle := buchi_sq_le hz h
    omega
  have hstep : z = y + 1 := by
    by_contra h
    have hle := buchi_sq_le (show 0 ≤ y + 2 by omega) (show y + 2 ≤ z by omega)
    nlinarith only [hle, hdiff, hhalf]
  rw [hstep] at hdiff
  have heq : y = t := by nlinarith only [hdiff]
  rw [heq] at hy_sq
  omega
