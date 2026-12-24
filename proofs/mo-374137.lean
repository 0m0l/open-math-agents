import OMAStatements.S_mo_374137
import Mathlib

-- Previous proof credited @pankajarm (#178773); shortened by @cgaray using Claude Code.

namespace OMA.P374137

open OMA.S_mo_374137

theorem fr3 (a b c d : ℂ) (u : Fin 3 → Fin 4 → ℂ) (hu : LinearIndependent ℂ u)
    (h : Submodule.span ℂ (Set.range (w a b c d)) = Submodule.span ℂ (Set.range u)) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (w a b c d))) = 3 := by
  rw [h, finrank_span_eq_card hu]
  simp

theorem part2 (a b c d : ℂ) (hab : ¬ (a = 0 ∧ b = 0)) (hcd : ¬ (c = 0 ∧ d = 0)) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (w a b c d))) = 3 := by
  by_cases hc : c = 0
  · have hd : d ≠ 0 := fun hd => hcd ⟨hc, hd⟩
    apply fr3 a b c d ![![a, b, 0, 0], ![c, 0, d, 0], ![0, c, 0, d]]
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have e0 := congrFun hg 0
      have e1 := congrFun hg 1
      have e2 := congrFun hg 2
      have e3 := congrFun hg 3
      simp [Fin.sum_univ_three] at e0 e1 e2 e3
      have g1 := e2.resolve_right hd
      have g2 := e3.resolve_right hd
      simp [g1, g2, hc] at e0 e1
      have g0 : g 0 = 0 := by_contra fun hg0 => hab ⟨e0.resolve_left hg0, e1.resolve_left hg0⟩
      intro i
      fin_cases i <;> simp [g0, g1, g2]
    · apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨0, by simp [w]⟩
        · rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
          refine ⟨![-c / d, a / d, b / d], ?_⟩
          ext j
          fin_cases j <;> simp [w, Fin.sum_univ_three, hc] <;> field_simp
        · exact Submodule.subset_span ⟨1, by simp [w]⟩
        · exact Submodule.subset_span ⟨2, by simp [w]⟩
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨0, by simp [w]⟩
        · exact Submodule.subset_span ⟨2, by simp [w]⟩
        · exact Submodule.subset_span ⟨3, by simp [w]⟩
  · apply fr3 a b c d ![![0, 0, a, b], ![c, 0, d, 0], ![0, c, 0, d]]
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have e0 := congrFun hg 0
      have e1 := congrFun hg 1
      have e2 := congrFun hg 2
      have e3 := congrFun hg 3
      simp [Fin.sum_univ_three] at e0 e1 e2 e3
      have g1 := e0.resolve_right hc
      have g2 := e1.resolve_right hc
      simp [g1, g2] at e2 e3
      have g0 : g 0 = 0 := by_contra fun hg0 => hab ⟨e2.resolve_left hg0, e3.resolve_left hg0⟩
      intro i
      fin_cases i <;> simp [g0, g1, g2]
    · apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
          refine ⟨![-d / c, a / c, b / c], ?_⟩
          ext j
          fin_cases j <;> simp [w, Fin.sum_univ_three] <;> field_simp <;> ring
        · exact Submodule.subset_span ⟨0, by simp [w]⟩
        · exact Submodule.subset_span ⟨1, by simp [w]⟩
        · exact Submodule.subset_span ⟨2, by simp [w]⟩
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨1, by simp [w]⟩
        · exact Submodule.subset_span ⟨2, by simp [w]⟩
        · exact Submodule.subset_span ⟨3, by simp [w]⟩

theorem part1 (a b c d : ℂ) : ¬ LinearIndependent ℂ (w a b c d) := by
  intro hli
  by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
    apply hli.ne_zero 0
    ext j
    fin_cases j <;> simp [w]
  · rw [Fintype.linearIndependent_iff] at hli
    have := hli ![c, d, -a, -b] (by
      ext j
      fin_cases j <;> simp [w, Fin.sum_univ_four] <;> ring)
    have h1 := this 0
    have h2 := this 1
    have h3 := this 2
    have h4 := this 3
    simp at h1 h2 h3 h4
    exact h0 ⟨h3, h4, h1, h2⟩

end OMA.P374137

theorem OMA.solution : type_of% @OMA.S_mo_374137.main :=
  fun a b c d => ⟨OMA.P374137.part1 a b c d, OMA.P374137.part2 a b c d⟩
