/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @ceejcake (upstream commit 935ec769e34fe0ab5f4f5bcbcf7cc487057a432d).
Proof from @ceejcake (PR #115599, commit 6db28686e9d9af308cf8baa545cafdb181d0c4ec).
Source: https://github.com/lefttosolve2/open-math-agents/blob/6db28686e9d9af308cf8baa545cafdb181d0c4ec/proofs/arxiv-2505.21159.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2505_21159

open OMA.S_arxiv_2505_21159 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21159.main := by
  intro N l s hs
  refine ⟨?_, ?_⟩
  · unfold IsLadder supp spar
    constructor
    · rintro ⟨h1, h2⟩ k₁ k₂ hk
      have a := h1 hk
      have b := h2 hk
      simp only at a b
      rw [abs_lt]
      constructor <;> linarith
    · intro H
      constructor
      · intro k₁ k₂ hk
        have := H k₁ k₂ hk
        rw [abs_lt] at this
        simp only
        linarith [this.1, this.2]
      · intro k₁ k₂ hk
        have := H k₁ k₂ hk
        rw [abs_lt] at this
        simp only
        linarith [this.1, this.2]
  · rintro ⟨h1, h2⟩ hl ⟨⟨⟨x, hx1, hx2⟩, -, -⟩, ⟨t, ht, htu⟩, -⟩ k hk
    simp only [pts, Set.mem_Icc] at hx1 hx2
    have m1 := h1.monotone
    have m2 := h2.monotone
    -- endpoints of the union bound
    have e1 : (s ⟨0, hl⟩).1 ∈ pts t := by
      rw [htu]; left
      exact ⟨le_refl _, (hs _).2.2.1⟩
    have e2 : (s ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).2 ∈ pts t := by
      rw [htu]; right
      exact ⟨(hs _).2.2.1, le_refl _⟩
    simp only [pts, Set.mem_Icc] at e1 e2
    have hth := ht.2.2.2
    have a1 : (s ⟨k, Nat.lt_of_succ_lt hk⟩).1 < (s ⟨k + 1, hk⟩).1 :=
      h1 (by simp [Fin.lt_def])
    have b1 : (s ⟨k, Nat.lt_of_succ_lt hk⟩).2 < (s ⟨k + 1, hk⟩).2 :=
      h2 (by simp [Fin.lt_def])
    have a0 : (s ⟨0, hl⟩).1 ≤ (s ⟨k, Nat.lt_of_succ_lt hk⟩).1 :=
      m1 (by simp [Fin.le_def])
    have b0 : (s ⟨0, hl⟩).2 ≤ (s ⟨k, Nat.lt_of_succ_lt hk⟩).2 :=
      m2 (by simp [Fin.le_def])
    have al : (s ⟨k + 1, hk⟩).1 ≤ (s ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).1 :=
      m1 (by simp only [Fin.le_def]; omega)
    have bl : (s ⟨k + 1, hk⟩).2 ≤ (s ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).2 :=
      m2 (by simp only [Fin.le_def]; omega)
    have hp := hs ⟨k, Nat.lt_of_succ_lt hk⟩
    have hq := hs ⟨k + 1, hk⟩
    generalize s ⟨k, Nat.lt_of_succ_lt hk⟩ = p at *
    generalize s ⟨k + 1, hk⟩ = q at *
    refine ⟨⟨⟨q.1, ?_, ?_⟩, ?_, ?_⟩, ⟨(p.1, q.2), ⟨hp.1, hq.2.1, ?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [pts, Set.mem_Icc]
      constructor <;> linarith
    · simp only [pts, Set.mem_Icc]
      exact ⟨le_refl _, hq.2.2.1⟩
    · intro h
      have : q.2 ∈ pts p := by
        rw [h]; right
        exact ⟨hq.2.2.1, le_refl _⟩
      simp only [pts, Set.mem_Icc] at this
      linarith [this.2]
    · intro h
      have : p.1 ∈ pts q := by
        rw [h]; left
        exact ⟨le_refl _, hp.2.2.1⟩
      simp only [pts, Set.mem_Icc] at this
      linarith [this.1]
    · simp only; linarith [hq.2.2.1]
    · simp only; linarith
    · ext y
      simp only [pts, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨y1, y2⟩
        by_cases hy : y ≤ p.2
        · exact Or.inl ⟨y1, hy⟩
        · exact Or.inr ⟨by linarith, y2⟩
      · rintro (⟨y1, y2⟩ | ⟨y1, y2⟩)
        · exact ⟨y1, by linarith⟩
        · exact ⟨by linarith, y2⟩
    · unfold spar; linarith
