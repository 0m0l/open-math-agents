import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the oriented centre with first agreement at index two into 4 groups of cubes of one
refutation tree. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,false),(103,true),(133,false)],
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,false),(103,false),(133,true),(94,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,false),(82,true),(160,true),(128,false),(56,false),(80,false)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,false),(82,true),(160,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,true),(121,false),(124,false),(106,true),(133,false),(131,false)],
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,false),(103,false),(133,false),(97,false)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,true),(97,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,true),(121,false),(124,false),(106,true),(133,true)],
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,true)],
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,false),(103,false),(133,false),(97,true),(136,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,true),(121,false),(124,false),(106,true),(133,false),(131,true)],
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,false),(103,true),(133,true)],
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,false),(103,false),(133,true),(94,false)],
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,false),(103,false),(133,false),(97,true),(136,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,true),(97,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,false),(82,true),(160,true),(128,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,false),(82,true),(160,true),(128,false),(56,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,false),(82,true),(160,true),(128,false),(56,false),(80,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 c hr hb b0 b1 b2 b3 b4 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, true), (133, false)], [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, false), (133, true), (94, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true), (160, true), (128, false), (56, false), (80, false)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true), (160, false)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, true), (121, false), (124, false), (106, true), (133, false), (131, false)], [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, false), (133, false), (97, false)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, true), (97, false)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, true), (121, false), (124, false), (106, true), (133, true)], [(111, true), (120, true), (121, false), (124, false), (106, false), (118, true)], [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, false), (133, false), (97, true), (136, false)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, true), (121, false), (124, false), (106, true), (133, false), (131, true)], [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, true), (133, true)], [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, false), (133, true), (94, false)], [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, false), (133, false), (97, true), (136, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, true), (97, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true), (160, true), (128, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true), (160, true), (128, false), (56, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true), (160, true), (128, false), (56, false), (80, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF | hF) | hF) | hF
    · exact h1 c hr hb b0 b1 b2 b3 b4 ⟨F, hF, hq⟩
    · exact h2 c hr hb b0 b1 b2 b3 b4 ⟨F, hF, hq⟩
    · exact h3 c hr hb b0 b1 b2 b3 b4 ⟨F, hF, hq⟩
    · exact h4 c hr hb b0 b1 b2 b3 b4 ⟨F, hF, hq⟩
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have e111 : c 111 = true := hq (111, true) (by decide)
    have e120 : c 120 = true := hq (120, true) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    cases e106 : c 106 with
    | true =>
      cases e133 : c 133 with
      | true =>
        exact go [(111, true), (120, true), (121, false), (124, false), (106, true), (133, true)] (by decide) (by simp [e111, e120, e121, e124, e106, e133])
      | false =>
        cases e131 : c 131 with
        | true =>
          exact go [(111, true), (120, true), (121, false), (124, false), (106, true), (133, false), (131, true)] (by decide) (by simp [e111, e120, e121, e124, e106, e133, e131])
        | false =>
          exact go [(111, true), (120, true), (121, false), (124, false), (106, true), (133, false), (131, false)] (by decide) (by simp [e111, e120, e121, e124, e106, e133, e131])
    | false =>
      cases e118 : c 118 with
      | true =>
        exact go [(111, true), (120, true), (121, false), (124, false), (106, false), (118, true)] (by decide) (by simp [e111, e120, e121, e124, e106, e118])
      | false =>
        cases e103 : c 103 with
        | true =>
          cases e133 : c 133 with
          | true =>
            exact go [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, true), (133, true)] (by decide) (by simp [e111, e120, e121, e124, e106, e118, e103, e133])
          | false =>
            exact go [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, true), (133, false)] (by decide) (by simp [e111, e120, e121, e124, e106, e118, e103, e133])
        | false =>
          cases e133 : c 133 with
          | true =>
            cases e94 : c 94 with
            | true =>
              exact go [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, false), (133, true), (94, true)] (by decide) (by simp [e111, e120, e121, e124, e106, e118, e103, e133, e94])
            | false =>
              exact go [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, false), (133, true), (94, false)] (by decide) (by simp [e111, e120, e121, e124, e106, e118, e103, e133, e94])
          | false =>
            cases e97 : c 97 with
            | true =>
              cases e136 : c 136 with
              | true =>
                exact go [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, false), (133, false), (97, true), (136, true)] (by decide) (by simp [e111, e120, e121, e124, e106, e118, e103, e133, e97, e136])
              | false =>
                exact go [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, false), (133, false), (97, true), (136, false)] (by decide) (by simp [e111, e120, e121, e124, e106, e118, e103, e133, e97, e136])
            | false =>
              exact go [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, false), (133, false), (97, false)] (by decide) (by simp [e111, e120, e121, e124, e106, e118, e103, e133, e97])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e100 : c 100 = false := hq (100, false) (by decide)
    have e148 : c 148 = false := hq (148, false) (by decide)
    have e88 : c 88 = true := hq (88, true) (by decide)
    cases e97 : c 97 with
    | true =>
      exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, true), (97, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148, e88, e97])
    | false =>
      exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, true), (97, false)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148, e88, e97])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e100 : c 100 = false := hq (100, false) (by decide)
    have e148 : c 148 = false := hq (148, false) (by decide)
    have e88 : c 88 = false := hq (88, false) (by decide)
    have e82 : c 82 = true := hq (82, true) (by decide)
    cases e160 : c 160 with
    | true =>
      cases e128 : c 128 with
      | true =>
        exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true), (160, true), (128, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148, e88, e82, e160, e128])
      | false =>
        cases e56 : c 56 with
        | true =>
          exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true), (160, true), (128, false), (56, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148, e88, e82, e160, e128, e56])
        | false =>
          cases e80 : c 80 with
          | true =>
            exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true), (160, true), (128, false), (56, false), (80, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148, e88, e82, e160, e128, e56, e80])
          | false =>
            exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true), (160, true), (128, false), (56, false), (80, false)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148, e88, e82, e160, e128, e56, e80])
    | false =>
      exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true), (160, false)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148, e88, e82, e160])

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
