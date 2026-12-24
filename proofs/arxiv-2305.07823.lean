import OMAStatements.S_arxiv_2305_07823
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_07823.main := by
  intro r b ε hr hb hε hεb
  have hD : 0 < b * r - ε := by nlinarith
  have hDne : b * r - ε ≠ 0 := hD.ne'
  have hDne2 : r * b - ε ≠ 0 := by rw [mul_comm]; exact hDne
  refine ⟨?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases mul_eq_zero.1 h1 with hx | hx
      · subst hx
        rcases mul_eq_zero.1 h2 with hy | hy
        · left; constructor <;> [rfl; nlinarith]
        · right; right; left; constructor <;> [rfl; linarith]
      · rcases mul_eq_zero.1 h2 with hy | hy
        · right; right; right
          have hy' : y * (b * r - ε) = b * (r - 1) := by nlinarith
          have hyv : y = b * (r - 1) / (b * r - ε) := by
            field_simp; linarith
          refine ⟨?_, hyv⟩
          have : x = ε * y / b := by field_simp; linarith
          rw [this, hyv]; field_simp
        · right; left
          have hy1 : y = 1 := by linarith
          subst hy1
          constructor <;> [linarith; rfl]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp
      · constructor <;> ring
      · simp
      · constructor
        · apply mul_eq_zero_of_right
          field_simp
          ring
        · field_simp; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · apply div_pos <;> nlinarith
    · rw [div_lt_one hD]; nlinarith
    · apply div_pos <;> nlinarith
    · rw [div_lt_one hD]; nlinarith
