import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Balanced 4-way cube split of `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2` into slim sub-250 KiB `reject4Fast` leaves. -/
-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-- Group 1 (1 prescribed cube(s), 73477 leaves). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, true), (75, false), (77, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 2 (1 prescribed cube(s), 73129 leaves). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, false), (77, false), (79, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 3 (3 prescribed cube(s), 36823 leaves). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, true), (75, false), (77, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, false), (77, false), (79, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 4 (3 prescribed cube(s), 34047 leaves). -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, true), (75, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, false), (77, true)],
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, true), (75, false), (77, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, false), (77, false), (79, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, true), (75, false), (77, true)], [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, true)], [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, false), (77, false), (79, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, true), (75, true)], [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, false), (77, true)], [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, false)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with (((hF1 | hF2) | hF3) | hF4)
    · exact h1 c hl hr h0 ⟨F, hF1, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF2, hq⟩ hne hav
    · exact h3 c hl hr h0 ⟨F, hF3, hq⟩ hne hav
    · exact h4 c hl hr h0 ⟨F, hF4, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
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
    have e105 : c 105 = true := hq (105, true) (by decide)
    cases e75 : c 75 with
    | true =>
      exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, true), (75, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e105, e75])
    | false =>
      cases e77 : c 77 with
      | true =>
        exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, true), (75, false), (77, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e105, e75, e77])
      | false =>
        exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, true), (75, false), (77, false)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e105, e75, e77])
  ·
    have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    have e126 : c 126 = false := hq (126, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e153 : c 153 = false := hq (153, false) (by decide)
    have e117 : c 117 = true := hq (117, true) (by decide)
    cases e187 : c 187 with
    | true =>
      exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e187])
    | false =>
      cases e77 : c 77 with
      | true =>
        exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, false), (77, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e187, e77])
      | false =>
        cases e79 : c 79 with
        | true =>
          exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, false), (77, false), (79, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e187, e77, e79])
        | false =>
          exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, false), (77, false), (79, false)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e187, e77, e79])
  ·
    have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e142 : c 142 = true := hq (142, true) (by decide)
    have e180 : c 180 = false := hq (180, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e174 : c 174 = true := hq (174, true) (by decide)
    have e160 : c 160 = false := hq (160, false) (by decide)
    have e159 : c 159 = false := hq (159, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, false)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e144, e174, e160, e159, e157])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
