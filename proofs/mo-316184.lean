import OMAStatements.S_mo_316184
import Mathlib

open OMA.S_mo_316184 in
theorem OMA.solution : type_of% @OMA.S_mo_316184.main := by
  intro old height hpos hlen hord
  have hz0 : ∀ j : Ordinal, ¬ j < 0 := fun j hj => (zero_le (a := j)).not_gt hj
  have hbd : ∀ (s : SignExpansion) (i : Ordinal), -1 ≤ digit s i ∧ digit s i ≤ 1 := by
    intro s i; simp only [digit]; split_ifs <;> norm_num
  have hzero : ∀ (s : SignExpansion) (i : Ordinal), s.length ≤ i → digit s i = 0 := by
    intro s i h; simp [digit, not_lt.mpr h]
  have hle : height ≤ 1 + height := le_add_self
  have h01 : (0 : Ordinal) < 1 + height := lt_of_lt_of_le hpos hle
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    refine ⟨a, fun j hj => ?_, ?_⟩
    · simp [digit, ordinalExpansion, hj, hj.trans ha]
    · simp [digit, ordinalExpansion, ha]
  · intro h; have := hlen _ h; simp [ordinalExpansion] at this
  · let lo : SignExpansion := ⟨1 + height, fun i => decide (i.1 ≠ 0)⟩
    let hi : SignExpansion := ⟨1 + height, fun i => decide (i.1 = 0)⟩
    have hlo : ∀ i, digit lo i = if i < 1 + height then (if i = 0 then -1 else 1) else 0 := by
      intro i; simp only [digit, lo]; split_ifs <;> simp_all
    have hhi : ∀ i, digit hi i = if i < 1 + height then (if i = 0 then 1 else -1) else 0 := by
      intro i; simp only [digit, hi]; split_ifs <;> simp_all
    have hzd : ∀ i, digit zeroExpansion i = 0 := fun i => hzero _ _ (zero_le (a := i))
    have hlt1 : SignLT lo zeroExpansion :=
      ⟨0, fun j hj => absurd hj (hz0 j), by rw [hlo, hzd]; simp [h01]⟩
    have hlt2 : SignLT zeroExpansion hi :=
      ⟨0, fun j hj => absurd hj (hz0 j), by rw [hhi, hzd]; simp [h01]⟩
    refine ⟨lo, hi, fun h => ?_, fun h => ?_, hlt1, hlt2, ?_⟩
    · have := hlen _ h; exact absurd (lt_of_lt_of_le this hle) (lt_irrefl _)
    · have := hlen _ h; exact absurd (lt_of_lt_of_le this hle) (lt_irrefl _)
    intro s hs
    constructor
    · rintro ⟨⟨i, -, hi2⟩, ⟨k, -, hk2⟩⟩
      have hsl := hlen s hs
      by_contra hne
      have hl : 0 < s.length := by
        rcases eq_or_ne s.length 0 with h0 | h0
        · exfalso; apply hne
          obtain ⟨l, f⟩ := s
          simp only at h0
          subst h0
          simp only [zeroExpansion]
          congr
          funext x
          exact absurd x.2 (hz0 x.1)
        · exact pos_iff_ne_zero.mpr h0
      have hs0 : digit s 0 = 1 ∨ digit s 0 = -1 := by
        simp only [digit, dif_pos hl]; split_ifs <;> simp
      rcases hs0 with h1 | h1
      · rw [hhi] at hk2
        by_cases hk0 : k = 0
        · subst hk0; rw [h1] at hk2; simp [h01] at hk2
        · split_ifs at hk2 with hk
          · linarith [(hbd s k).1]
          · rw [hzero s k (le_of_lt (lt_of_lt_of_le hsl (le_trans hle (not_lt.mp hk))))] at hk2
            simp at hk2
      · rw [hlo] at hi2
        by_cases hi0 : i = 0
        · subst hi0; rw [h1] at hi2; simp [h01] at hi2
        · split_ifs at hi2 with hk
          · linarith [(hbd s i).2]
          · rw [hzero s i (le_of_lt (lt_of_lt_of_le hsl (le_trans hle (not_lt.mp hk))))] at hi2
            simp at hi2
    · rintro rfl; exact ⟨hlt1, hlt2⟩
