import OMAReductions.R_Green14_W_3_16_R3_H2_R1
import Mathlib

/- Split of the remaining palindromic colourings (not both 114 and 119 red) into 4 cases using the central 16-AP 112..127. -/
-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H4_R1

open Set

private abbrev Point := Icc (1 : ℕ) 238

private def reflect (x : Point) : Point :=
  ⟨239 - x.val, by have := x.property; simp only [mem_Icc] at *; omega⟩

private def Mono (c : Point → Fin 2) (k : ℕ) (b : Fin 2) : Prop :=
  ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + (k - 1) * d ≤ 238 ∧
    ∀ x : Point, (∃ i < k, x.val = a + i * d) → c x = b

private def Avoids (c : Point → Fin 2) : Prop := ¬ Mono c 3 0 ∧ ¬ Mono c 16 1

/-- Palindromic avoiding colourings with 114 blue and 119 red. -/
def H1 : Prop :=
  ∀ c : Point → Fin 2, (∀ x, c (reflect x) = c x) →
    c ⟨114, by decide⟩ = 1 → c ⟨119, by decide⟩ = 0 → ¬ Avoids c

/-- Palindromic avoiding colourings with 114 red and 119 blue. -/
def H2 : Prop :=
  ∀ c : Point → Fin 2, (∀ x, c (reflect x) = c x) →
    c ⟨114, by decide⟩ = 0 → c ⟨119, by decide⟩ = 1 → ¬ Avoids c

/-- Palindromic avoiding colourings with 114 and 119 blue and a red point in {112, 113, 115}. -/
def H3 : Prop :=
  ∀ c : Point → Fin 2, (∀ x, c (reflect x) = c x) →
    c ⟨114, by decide⟩ = 1 → c ⟨119, by decide⟩ = 1 →
    (c ⟨112, by decide⟩ = 0 ∨ c ⟨113, by decide⟩ = 0 ∨ c ⟨115, by decide⟩ = 0) → ¬ Avoids c

/-- Palindromic avoiding colourings with 114 and 119 blue and a red point in {116, 117, 118}. -/
def H4 : Prop :=
  ∀ c : Point → Fin 2, (∀ x, c (reflect x) = c x) →
    c ⟨114, by decide⟩ = 1 → c ⟨119, by decide⟩ = 1 →
    (c ⟨116, by decide⟩ = 0 ∨ c ⟨117, by decide⟩ = 0 ∨ c ⟨118, by decide⟩ = 0) → ¬ Avoids c

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1.H4 := by
  intro k1 k2 k3 k4 c hsym hna ha
  change (∀ x : Point, c (reflect x) = c x) at hsym
  change Avoids c at ha
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases two (c ⟨114, by decide⟩) with h114 | h114 <;> rcases two (c ⟨119, by decide⟩) with h119 | h119
  · exact hna ⟨h114, h119⟩
  · exact k2 c hsym h114 h119 ha
  · exact k1 c hsym h114 h119 ha
  · have hex : ∃ x : Point, (∃ i < 16, x.val = 112 + i * 1) ∧ c x ≠ 1 := by
      by_contra! hall
      exact ha.2 ⟨112, 1, by decide, by decide, by decide, hall⟩
    obtain ⟨x, ⟨i, hi, hx⟩, hne⟩ := hex
    have hred : c x = 0 := (two _).resolve_right hne
    have hfold : c ⟨min x.val (239 - x.val), by simp only [mem_Icc]; omega⟩ = 0 := by
      by_cases hle : x.val ≤ 239 - x.val
      · have heq : (⟨min x.val (239 - x.val), by simp only [mem_Icc]; omega⟩ : Point) = x := by
          apply Subtype.ext; change min x.val (239 - x.val) = x.val; exact min_eq_left hle
        rw [heq]; exact hred
      · have heq : (⟨min x.val (239 - x.val), by simp only [mem_Icc]; omega⟩ : Point) = reflect x := by
          apply Subtype.ext; change min x.val (239 - x.val) = 239 - x.val; exact min_eq_right (by omega)
        rw [heq, hsym]; exact hred
    set y := min x.val (239 - x.val)
    have hy : y = 112 ∨ y = 113 ∨ y = 114 ∨ y = 115 ∨ y = 116 ∨ y = 117 ∨ y = 118 ∨ y = 119 := by omega
    rcases hy with h | h | h | h | h | h | h | h
    · exact k3 c hsym h114 h119 (Or.inl (by convert hfold using 2; exact Subtype.ext h.symm)) ha
    · exact k3 c hsym h114 h119 (Or.inr (Or.inl (by convert hfold using 2; exact Subtype.ext h.symm))) ha
    · have h0 : c ⟨114, by decide⟩ = 0 := by convert hfold using 2; exact Subtype.ext h.symm
      rw [h114] at h0; exact absurd h0 (by decide)
    · exact k3 c hsym h114 h119 (Or.inr (Or.inr (by convert hfold using 2; exact Subtype.ext h.symm))) ha
    · exact k4 c hsym h114 h119 (Or.inl (by convert hfold using 2; exact Subtype.ext h.symm)) ha
    · exact k4 c hsym h114 h119 (Or.inr (Or.inl (by convert hfold using 2; exact Subtype.ext h.symm))) ha
    · exact k4 c hsym h114 h119 (Or.inr (Or.inr (by convert hfold using 2; exact Subtype.ext h.symm))) ha
    · have h0 : c ⟨119, by decide⟩ = 0 := by convert hfold using 2; exact Subtype.ext h.symm
      rw [h119] at h0; exact absurd h0 (by decide)

end OMA.R_Green14_W_3_16_R3_H2_R1_H4_R1
