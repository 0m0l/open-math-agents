import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2` into 4 groups of cubes of one complete refutation tree
(2,635,481 leaves for the whole blue `k = 4` slice). A cube is a list of prescribed cells.
-/

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1

/-- Blue first agreement at `k = 4` on the cubes listed below (3 prescribed partial colourings). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, false)],
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, false)],
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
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
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, true), (162, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, false)],
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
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
      [(129, false), (130, true), (131, true), (141, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on the cubes listed below (5 prescribed partial colourings). -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, true), (162, false)],
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, false)], [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, false)], [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, true), (162, true)], [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, false)], [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, true), (141, true)], [(129, false), (130, true), (131, true), (141, false), (144, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, true)], [(129, false), (130, true), (131, true), (141, false), (144, false), (156, true)], [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, true)], [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, true), (162, false)], [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, true)]] : List (List (ℕ × Bool))) →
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
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e142 : c 142 = true := hq (142, true) (by decide)
    have e180 : c 180 = false := hq (180, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e174 : c 174 = true := hq (174, true) (by decide)
    have e160 : c 160 = false := hq (160, false) (by decide)
    have e159 : c 159 = false := hq (159, false) (by decide)
    cases e157 : c 157 with
    | true =>
      exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, true)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e144, e174, e160, e159, e157])
    | false =>
      exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, false)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e144, e174, e160, e159, e157])
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e142 : c 142 = true := hq (142, true) (by decide)
    have e180 : c 180 = false := hq (180, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e174 : c 174 = false := hq (174, false) (by decide)
    exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, false)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e144, e174])
  · have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = true := hq (130, true) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    cases e141 : c 141 with
    | true =>
      exact go [(129, false), (130, true), (131, true), (141, true)] (by decide) (by simp [e129, e130, e131, e141])
    | false =>
      cases e144 : c 144 with
      | true =>
        exact go [(129, false), (130, true), (131, true), (141, false), (144, true)] (by decide) (by simp [e129, e130, e131, e141, e144])
      | false =>
        cases e156 : c 156 with
        | true =>
          exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e156])
        | false =>
          cases e138 : c 138 with
          | true =>
            exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138])
          | false =>
            cases e135 : c 135 with
            | true =>
              cases e152 : c 152 with
              | true =>
                cases e162 : c 162 with
                | true =>
                  exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, true), (162, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138, e135, e152, e162])
                | false =>
                  exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, true), (162, false)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138, e135, e152, e162])
              | false =>
                cases e154 : c 154 with
                | true =>
                  exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138, e135, e152, e154])
                | false =>
                  exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, false)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138, e135, e152, e154])
            | false =>
              exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138, e135])
  · have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    have e126 : c 126 = false := hq (126, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false)] (by decide) (by simp [e129, e130, e131, e135, e126, e144])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
