import OMAStatements.S_arxiv_2005_08162
import Mathlib

open OMA.S_arxiv_2005_08162

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08162.main := by
  intro K _ δ t₁ t₂ l₁ l₂ hδ hdet det x
  obtain ⟨p, q⟩ := t₁
  obtain ⟨r, u⟩ := t₂
  obtain ⟨x1, x2⟩ := x
  have hδ' : δ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hδ
  have hD : det ≠ 0 := mul_ne_zero hδ' hdet
  simp only [closureBracket, Prod.mk.injEq] at hdet hD ⊢
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · field_simp
      rw [← h1, ← h2]
      ring
    · field_simp
      rw [← h1, ← h2]
      ring
  · rintro ⟨h1, h2⟩
    subst h1 h2
    constructor
    · field_simp
      ring
    · field_simp
      ring
