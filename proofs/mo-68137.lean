import OMAStatements.S_mo_68137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_68137.main := by
  have hs : ∀ e : ℝ, OMA.S_mo_68137.second e = ![0, -e, e] := by
    intro e; funext i; fin_cases i <;>
      simp [OMA.S_mo_68137.second, OMA.S_mo_68137.a, OMA.S_mo_68137.b, OMA.S_mo_68137.dot]
  have hf : ∀ e : ℝ, OMA.S_mo_68137.firstSub e = ![0, -e, 0] := by
    intro e; funext i; fin_cases i <;>
      simp [OMA.S_mo_68137.firstSub, OMA.S_mo_68137.a, OMA.S_mo_68137.c, OMA.S_mo_68137.dot]
  have p1 : ∀ e : ℝ, 0 < e →
      OMA.S_mo_68137.second e = ![0,-e,e] ∧ OMA.S_mo_68137.classical e = ![0,-e,0] ∧
      OMA.S_mo_68137.modified e = ![0,-e/2,-e/2] ∧
      OMA.S_mo_68137.second e ≠ 0 ∧ OMA.S_mo_68137.classical e ≠ 0 ∧
      OMA.S_mo_68137.modified e ≠ 0 ∧
      OMA.S_mo_68137.angleError (OMA.S_mo_68137.second e) (OMA.S_mo_68137.classical e) = 1/2 ∧
      OMA.S_mo_68137.dot (OMA.S_mo_68137.second e) (OMA.S_mo_68137.modified e) = 0 ∧
      OMA.S_mo_68137.angleError (OMA.S_mo_68137.a e) (OMA.S_mo_68137.second e) ≤ e^2 ∧
      OMA.S_mo_68137.angleError (OMA.S_mo_68137.a e) (OMA.S_mo_68137.modified e) ≤ e^2 := by
    intro e he
    have hne : e ≠ 0 := he.ne'
    have hc : OMA.S_mo_68137.classical e = ![0, -e, 0] := by
      funext i; fin_cases i <;>
        simp [OMA.S_mo_68137.classical, hs, hf, OMA.S_mo_68137.c, OMA.S_mo_68137.dot]
    have hm : OMA.S_mo_68137.modified e = ![0, -e/2, -e/2] := by
      funext i; fin_cases i <;>
        simp [OMA.S_mo_68137.modified, hs, hf, OMA.S_mo_68137.dot] <;> field_simp <;> ring
    have hpos : 0 < 1 + e ^ 2 := by positivity
    refine ⟨hs e, hc, hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs]; intro h; have := congrFun h 1; simp at this; exact hne this
    · rw [hc]; intro h; have := congrFun h 1; simp at this; exact hne this
    · rw [hm]; intro h; have := congrFun h 1; simp at this; exact hne this
    · rw [hs, hc]; simp [OMA.S_mo_68137.angleError, OMA.S_mo_68137.dot]; field_simp; ring
    · rw [hs, hm]; simp [OMA.S_mo_68137.dot]; try ring
    · have hv : OMA.S_mo_68137.angleError (OMA.S_mo_68137.a e) (OMA.S_mo_68137.second e) = e^2 / (2 * (1 + e^2)) := by
        rw [hs]
        simp [OMA.S_mo_68137.angleError, OMA.S_mo_68137.dot, OMA.S_mo_68137.a]
        field_simp
        ring
      rw [hv, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg e, pow_pos he 4]
    · have hv : OMA.S_mo_68137.angleError (OMA.S_mo_68137.a e) (OMA.S_mo_68137.modified e) = e^2 / (2 * (1 + e^2)) := by
        rw [hm]
        simp [OMA.S_mo_68137.angleError, OMA.S_mo_68137.dot, OMA.S_mo_68137.a]
        field_simp
        ring
      rw [hv, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg e, pow_pos he 4]
  refine ⟨p1, fun δ hδ => ?_⟩
  set e := min δ 1 / 2 with he_def
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 / 2 := by have := min_le_right δ 1; linarith
  have heδ : e ≤ δ / 2 := by have := min_le_left δ 1; linarith
  have he2 : e ^ 2 < δ := by nlinarith
  obtain ⟨-, -, -, -, -, -, h7, h8, h9, h10⟩ := p1 e he
  refine ⟨e, he, ?_, h7, ?_, lt_of_le_of_lt h9 he2, lt_of_le_of_lt h10 he2⟩
  · simp [OMA.S_mo_68137.dot, OMA.S_mo_68137.a]
    try rw [abs_of_nonneg (by positivity)]
    nlinarith
  · simp [OMA.S_mo_68137.angleError, h8]
