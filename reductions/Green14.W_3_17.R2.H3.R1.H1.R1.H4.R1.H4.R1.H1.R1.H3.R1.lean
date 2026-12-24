import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3` into 4 groups of cubes of one complete refutation tree
(2,635,481 leaves for the whole blue `k = 4` slice). A cube is a list of prescribed cells.
-/

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1

/-- Blue first agreement at `k = 4` on the cubes listed below (3 prescribed partial colourings). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, false), (156, true), (154, true), (173, false)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, true), (174, false), (118, false)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on the cubes listed below (3 prescribed partial colourings). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, true)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, true)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on the cubes listed below (2 prescribed partial colourings). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on the cubes listed below (6 prescribed partial colourings). -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, false), (156, false), (154, true)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, true)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, true), (174, true)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, true), (174, false), (118, true)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, false)],
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, false), (130, true), (131, false), (156, true), (154, true), (173, false)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, true), (174, false), (118, false)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, true)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, true)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true)], [(129, false), (130, false), (131, true), (135, false), (126, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, false), (156, false), (154, true)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, true)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, true), (174, true)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, true), (174, false), (118, true)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, false)], [(129, false), (130, false), (131, true), (135, false), (126, false), (144, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF | hF) | hF) | hF
    · exact h1 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h3 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h4 c hl hr h0 ⟨F, hF, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = true := hq (130, true) (by decide)
    have e131 : c 131 = false := hq (131, false) (by decide)
    have e156 : c 156 = true := hq (156, true) (by decide)
    have e154 : c 154 = true := hq (154, true) (by decide)
    have e173 : c 173 = false := hq (173, false) (by decide)
    exact go [(129, false), (130, true), (131, false), (156, true), (154, true), (173, false)] (by decide) (by simp [e129, e130, e131, e156, e154, e173])
  · have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = true := hq (130, true) (by decide)
    have e131 : c 131 = false := hq (131, false) (by decide)
    have e156 : c 156 = false := hq (156, false) (by decide)
    cases e154 : c 154 with
    | true =>
      exact go [(129, false), (130, true), (131, false), (156, false), (154, true)] (by decide) (by simp [e129, e130, e131, e156, e154])
    | false =>
      cases e152 : c 152 with
      | true =>
        exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152])
      | false =>
        cases e162 : c 162 with
        | true =>
          cases e116 : c 116 with
          | true =>
            cases e160 : c 160 with
            | true =>
              exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e116, e160])
            | false =>
              cases e172 : c 172 with
              | true =>
                cases e174 : c 174 with
                | true =>
                  exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, true), (174, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e116, e160, e172, e174])
                | false =>
                  cases e118 : c 118 with
                  | true =>
                    exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, true), (174, false), (118, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e116, e160, e172, e174, e118])
                  | false =>
                    exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, true), (174, false), (118, false)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e116, e160, e172, e174, e118])
              | false =>
                exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, false)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e116, e160, e172])
          | false =>
            exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, false)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e116])
        | false =>
          cases e158 : c 158 with
          | true =>
            exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158])
          | false =>
            cases e160 : c 160 with
            | true =>
              exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160])
            | false =>
              exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, false)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160])
  · have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    have e126 : c 126 = true := hq (126, true) (by decide)
    exact go [(129, false), (130, false), (131, true), (135, false), (126, true)] (by decide) (by simp [e129, e130, e131, e135, e126])
  · have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    have e126 : c 126 = false := hq (126, false) (by decide)
    have e144 : c 144 = true := hq (144, true) (by decide)
    exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
