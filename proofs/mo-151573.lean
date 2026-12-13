import OMAStatements.S_mo_151573

open OMA.S_mo_151573

theorem OMA.solution : type_of% @OMA.S_mo_151573.main := by
  constructor
  · intro m h hm
    obtain ⟨hd, hs⟩ := h
    have h₀ := congrArg (fun n : M => n 0 0) hm
    have h₁ := congrArg (fun n : M => n 0 1) hm
    change (m * m) 0 0 = m 0 0 at h₀
    change (m * m) 0 1 = m 0 1 at h₁
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ← hd, ← hs] at h₀ h₁
    have hz : m 0 1 * (2 * m 0 0 - 1) = 0 := by nlinarith [h₁]
    have hb : m 0 1 = 0 := by
      rcases mul_eq_zero.mp hz with h | h
      · exact h
      · omega
    have ha : m 0 0 * (m 0 0 - 1) = 0 := by
      rw [hb] at h₀
      nlinarith [h₀]
    rcases mul_eq_zero.mp ha with h | h
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← hd, ← hs, h, hb]
    · right
      have ha' : m 0 0 = 1 := by omega
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, ← hd, ← hs, ha', hb]
  constructor
  · rintro ⟨f, g, _, hg, he, _⟩
    have h₀ := congrArg (fun n : M => n 0 0) he
    have h₁ := congrArg (fun n : M => n 0 1) he
    change (f * g) 0 0 = (1 : M) 0 0 at h₀
    change (f * g) 0 1 = (1 : M) 0 1 at h₁
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      hg 1 0, hg 0 1, hg 1 1] at h₀ h₁
    linarith
  · refine ⟨!![1, 0; 0, 0], !![0, 0; 0, 1], ?_⟩
    unfold SelfCycle
    decide
