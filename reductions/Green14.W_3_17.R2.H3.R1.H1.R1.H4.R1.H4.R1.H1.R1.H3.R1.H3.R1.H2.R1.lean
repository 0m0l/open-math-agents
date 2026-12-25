import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-! Balanced 3-way cube split of `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2` into slim sub-250 KiB `reject4Fast` leaves. -/
-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-- Group 1 (1 prescribed cube(s), 67094 leaves). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, false), (92, false), (196, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 2 (4 prescribed cube(s), 49299 leaves). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, false), (92, false), (196, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 3 (3 prescribed cube(s), 43203 leaves). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, false), (92, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, false), (92, false), (196, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, true)], [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, true)], [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, true)], [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, false), (92, false), (196, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, true)], [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, true)], [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, false), (92, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF1 | hF2) | hF3)
    · exact h1 c hl hr h0 ⟨F, hF1, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF2, hq⟩ hne hav
    · exact h3 c hl hr h0 ⟨F, hF3, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  ·
    have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    have e126 : c 126 = true := hq (126, true) (by decide)
    have e180 : c 180 = false := hq (180, false) (by decide)
    have e200 : c 200 = false := hq (200, false) (by decide)
    have e190 : c 190 = false := hq (190, false) (by decide)
    cases e198 : c 198 with
    | true =>
      exact go [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e180, e200, e190, e198])
    | false =>
      cases e178 : c 178 with
      | true =>
        exact go [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e180, e200, e190, e198, e178])
      | false =>
        cases e96 : c 96 with
        | true =>
          exact go [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e180, e200, e190, e198, e178, e96])
        | false =>
          cases e176 : c 176 with
          | true =>
            exact go [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e180, e200, e190, e198, e178, e96, e176])
          | false =>
            cases e92 : c 92 with
            | true =>
              exact go [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, false), (92, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e180, e200, e190, e198, e178, e96, e176, e92])
            | false =>
              cases e196 : c 196 with
              | true =>
                exact go [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, false), (92, false), (196, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e180, e200, e190, e198, e178, e96, e176, e92, e196])
              | false =>
                exact go [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, false), (92, false), (196, false)] (by decide) (by simp [e129, e130, e131, e135, e126, e180, e200, e190, e198, e178, e96, e176, e92, e196])
  ·
    have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = true := hq (130, true) (by decide)
    have e131 : c 131 = false := hq (131, false) (by decide)
    have e156 : c 156 = false := hq (156, false) (by decide)
    have e154 : c 154 = false := hq (154, false) (by decide)
    have e152 : c 152 = false := hq (152, false) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e158 : c 158 = false := hq (158, false) (by decide)
    have e160 : c 160 = true := hq (160, true) (by decide)
    have e120 : c 120 = true := hq (120, true) (by decide)
    exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160, e120])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
