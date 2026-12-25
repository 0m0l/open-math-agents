import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-! Balanced 3-way cube split of `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H3.R1.H1` into slim sub-250 KiB `reject4Fast` leaves. -/
-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1

/-- Group 1 (1 prescribed cube(s), 65557 leaves). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, false), (196, false), (188, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 2 (4 prescribed cube(s), 27511 leaves). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, true)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, true)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, true)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, false), (196, false), (188, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 3 (3 prescribed cube(s), 24484 leaves). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, false), (196, true)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, true)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, false), (196, false), (188, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, true)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, true)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, true)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, false), (196, false), (188, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, false), (196, true)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, true)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF1 | hF2) | hF3)
    · exact h1 c hl hr h0 ⟨F, hF1, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF2, hq⟩ hne hav
    · exact h3 c hl hr h0 ⟨F, hF3, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have e129 : c 129 = false := hq (129, false) (by decide)
  have e130 : c 130 = true := hq (130, true) (by decide)
  have e131 : c 131 = false := hq (131, false) (by decide)
  have e156 : c 156 = false := hq (156, false) (by decide)
  have e154 : c 154 = false := hq (154, false) (by decide)
  have e152 : c 152 = false := hq (152, false) (by decide)
  have e162 : c 162 = false := hq (162, false) (by decide)
  have e158 : c 158 = false := hq (158, false) (by decide)
  have e160 : c 160 = true := hq (160, true) (by decide)
  have e120 : c 120 = false := hq (120, false) (by decide)
  have e84 : c 84 = false := hq (84, false) (by decide)
  have e78 : c 78 = false := hq (78, false) (by decide)
  cases e80 : c 80 with
  | true =>
    exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160, e120, e84, e78, e80])
  | false =>
    cases e82 : c 82 with
    | true =>
      exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160, e120, e84, e78, e80, e82])
    | false =>
      cases e184 : c 184 with
      | true =>
        exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160, e120, e84, e78, e80, e82, e184])
      | false =>
        cases e86 : c 86 with
        | true =>
          exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160, e120, e84, e78, e80, e82, e184, e86])
        | false =>
          cases e88 : c 88 with
          | true =>
            exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160, e120, e84, e78, e80, e82, e184, e86, e88])
          | false =>
            cases e196 : c 196 with
            | true =>
              exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, false), (196, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160, e120, e84, e78, e80, e82, e184, e86, e88, e196])
            | false =>
              cases e188 : c 188 with
              | true =>
                exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, false), (196, false), (188, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160, e120, e84, e78, e80, e82, e184, e86, e88, e196, e188])
              | false =>
                exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, false), (196, false), (188, false)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160, e120, e84, e78, e80, e82, e184, e86, e88, e196, e188])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
