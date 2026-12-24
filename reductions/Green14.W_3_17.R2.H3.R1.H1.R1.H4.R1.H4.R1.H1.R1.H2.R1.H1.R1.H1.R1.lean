import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Balanced 3-way cube split of `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1` into slim sub-250 KiB `reject4Fast` leaves. -/
-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-- Group 1 (1 prescribed cube(s), 57742 leaves). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, false), (87, false), (136, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 2 (3 prescribed cube(s), 43132 leaves). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 3 (3 prescribed cube(s), 42386 leaves). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, false), (87, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, false), (87, false), (136, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, false), (87, false), (136, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, true)], [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, true)], [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, false), (87, true)], [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, true)], [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, false), (87, false), (136, true)]] : List (List (ℕ × Bool))) →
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
    have e126 : c 126 = false := hq (126, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e153 : c 153 = false := hq (153, false) (by decide)
    have e117 : c 117 = false := hq (117, false) (by decide)
    have e105 : c 105 = false := hq (105, false) (by decide)
    have e99 : c 99 = false := hq (99, false) (by decide)
    cases e96 : c 96 with
    | true =>
      exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e105, e99, e96])
    | false =>
      cases e121 : c 121 with
      | true =>
        exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e105, e99, e96, e121])
      | false =>
        cases e90 : c 90 with
        | true =>
          exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e105, e99, e96, e121, e90])
        | false =>
          cases e87 : c 87 with
          | true =>
            exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, false), (87, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e105, e99, e96, e121, e90, e87])
          | false =>
            cases e136 : c 136 with
            | true =>
              exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, false), (87, false), (136, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e105, e99, e96, e121, e90, e87, e136])
            | false =>
              exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, false), (87, false), (136, false)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e105, e99, e96, e121, e90, e87, e136])
  ·
    have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    have e126 : c 126 = false := hq (126, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e153 : c 153 = false := hq (153, false) (by decide)
    have e117 : c 117 = false := hq (117, false) (by decide)
    have e105 : c 105 = false := hq (105, false) (by decide)
    have e99 : c 99 = true := hq (99, true) (by decide)
    exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e105, e99])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
