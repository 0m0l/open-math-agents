import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1` into 4 groups of cubes of one complete refutation tree
(2,635,481 leaves for the whole blue `k = 4` slice). A cube is a list of prescribed cells.
-/

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1

/-- Blue first agreement at `k = 4` on the cubes listed below (4 prescribed partial colourings). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, true), (162, true)],
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true)],
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, true)],
      [(129, true), (130, false), (131, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on the cubes listed below (4 prescribed partial colourings). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false)],
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, false)],
      [(129, false), (130, true), (131, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on the cubes listed below (4 prescribed partial colourings). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, false), (156, true), (154, true), (173, false)],
      [(129, false), (130, true), (131, false), (156, false)],
      [(129, false), (130, false), (131, true), (135, false), (126, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on the cubes listed below (8 prescribed partial colourings). -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, true)],
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, true)],
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, true)],
      [(129, true), (130, false), (131, true), (162, false), (142, false)],
      [(129, false), (130, true), (131, false), (156, true), (154, true), (173, true)],
      [(129, false), (130, true), (131, false), (156, true), (154, false)],
      [(129, false), (130, false), (131, true), (135, true)],
      [(129, false), (130, false), (131, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 c hl hr h0 hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, true), (130, false), (131, true), (162, true)], [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true)], [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, true)], [(129, true), (130, false), (131, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false)], [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, false)], [(129, false), (130, true), (131, true)], [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, false), (156, true), (154, true), (173, false)], [(129, false), (130, true), (131, false), (156, false)], [(129, false), (130, false), (131, true), (135, false), (126, true)], [(129, false), (130, false), (131, true), (135, false), (126, false), (144, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, true)], [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, true)], [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, true)], [(129, true), (130, false), (131, true), (162, false), (142, false)], [(129, false), (130, true), (131, false), (156, true), (154, true), (173, true)], [(129, false), (130, true), (131, false), (156, true), (154, false)], [(129, false), (130, false), (131, true), (135, true)], [(129, false), (130, false), (131, false)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF | hF) | hF) | hF
    · exact h1 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h3 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h4 c hl hr h0 ⟨F, hF, hq⟩ hne hav
  cases e129 : c 129 with
  | true =>
    cases e130 : c 130 with
    | true =>
      exact go [(129, true), (130, true)] (by decide) (by simp [e129, e130])
    | false =>
      cases e131 : c 131 with
      | true =>
        cases e162 : c 162 with
        | true =>
          exact go [(129, true), (130, false), (131, true), (162, true)] (by decide) (by simp [e129, e130, e131, e162])
        | false =>
          cases e142 : c 142 with
          | true =>
            cases e180 : c 180 with
            | true =>
              exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true)] (by decide) (by simp [e129, e130, e131, e162, e142, e180])
            | false =>
              cases e144 : c 144 with
              | true =>
                exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, true)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e144])
              | false =>
                cases e174 : c 174 with
                | true =>
                  cases e160 : c 160 with
                  | true =>
                    exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, true)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e144, e174, e160])
                  | false =>
                    cases e159 : c 159 with
                    | true =>
                      exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, true)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e144, e174, e160, e159])
                    | false =>
                      exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e144, e174, e160, e159])
                | false =>
                  exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, false)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e144, e174])
          | false =>
            exact go [(129, true), (130, false), (131, true), (162, false), (142, false)] (by decide) (by simp [e129, e130, e131, e162, e142])
      | false =>
        exact go [(129, true), (130, false), (131, false)] (by decide) (by simp [e129, e130, e131])
  | false =>
    cases e130 : c 130 with
    | true =>
      cases e131 : c 131 with
      | true =>
        exact go [(129, false), (130, true), (131, true)] (by decide) (by simp [e129, e130, e131])
      | false =>
        cases e156 : c 156 with
        | true =>
          cases e154 : c 154 with
          | true =>
            cases e173 : c 173 with
            | true =>
              exact go [(129, false), (130, true), (131, false), (156, true), (154, true), (173, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e173])
            | false =>
              exact go [(129, false), (130, true), (131, false), (156, true), (154, true), (173, false)] (by decide) (by simp [e129, e130, e131, e156, e154, e173])
          | false =>
            exact go [(129, false), (130, true), (131, false), (156, true), (154, false)] (by decide) (by simp [e129, e130, e131, e156, e154])
        | false =>
          exact go [(129, false), (130, true), (131, false), (156, false)] (by decide) (by simp [e129, e130, e131, e156])
    | false =>
      cases e131 : c 131 with
      | true =>
        cases e135 : c 135 with
        | true =>
          exact go [(129, false), (130, false), (131, true), (135, true)] (by decide) (by simp [e129, e130, e131, e135])
        | false =>
          cases e126 : c 126 with
          | true =>
            exact go [(129, false), (130, false), (131, true), (135, false), (126, true)] (by decide) (by simp [e129, e130, e131, e135, e126])
          | false =>
            cases e144 : c 144 with
            | true =>
              exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144])
            | false =>
              exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false)] (by decide) (by simp [e129, e130, e131, e135, e126, e144])
      | false =>
        exact go [(129, false), (130, false), (131, false)] (by decide) (by simp [e129, e130, e131])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
