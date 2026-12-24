import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the oriented centre with first agreement at index two into 4 groups of cubes of one
refutation tree. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,false),(88,false),(80,false),(160,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,true),(121,true),(88,false),(76,false),(82,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,true),(121,true),(88,false),(76,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,true),(121,false),(115,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,true),(121,true),(88,true),(109,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,true),(121,true),(88,true),(109,false),(139,false)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,true),(121,false),(115,false),(109,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,true),(148,true),(97,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,true),(148,true),(97,false),(117,false),(107,false),(122,false)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,true),(121,true),(88,true),(109,false),(139,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,true),(121,true),(88,false),(76,false),(82,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,true),(121,false),(115,false),(109,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 c hr hb b0 b1 b2 b3 b4 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, false), (160, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, false), (76, false), (82, false)]] : List (List (ℕ × Bool))) ++
        ([[(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, false), (76, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, false), (115, true)]] : List (List (ℕ × Bool))) ++
        ([[(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, true), (109, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, true), (109, false), (139, false)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, false), (115, false), (109, true)]] : List (List (ℕ × Bool))) ++
        ([[(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, true), (148, true), (97, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, true), (148, true), (97, false), (117, false), (107, false), (122, false)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, true), (109, false), (139, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, false), (76, false), (82, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, false), (115, false), (109, false)]] : List (List (ℕ × Bool))) →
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
  rcases hF with rfl | rfl | rfl | rfl
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e104 : c 104 = false := hq (104, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e152 : c 152 = false := hq (152, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e88 : c 88 = false := hq (88, false) (by decide)
    have e80 : c 80 = false := hq (80, false) (by decide)
    have e160 : c 160 = true := hq (160, true) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, false), (160, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e88, e80, e160])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e106 : c 106 = false := hq (106, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e100 : c 100 = true := hq (100, true) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e148 : c 148 = true := hq (148, true) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, true), (148, true), (97, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e133, e148, e97])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e106 : c 106 = false := hq (106, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e100 : c 100 = true := hq (100, true) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e148 : c 148 = true := hq (148, true) (by decide)
    have e97 : c 97 = false := hq (97, false) (by decide)
    have e117 : c 117 = false := hq (117, false) (by decide)
    have e107 : c 107 = false := hq (107, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, true), (148, true), (97, false), (117, false), (107, false), (122, false)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e133, e148, e97, e117, e107, e122])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e106 : c 106 = false := hq (106, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e100 : c 100 = false := hq (100, false) (by decide)
    have e148 : c 148 = true := hq (148, true) (by decide)
    cases e121 : c 121 with
    | true =>
      cases e88 : c 88 with
      | true =>
        cases e109 : c 109 with
        | true =>
          exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, true), (109, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e148, e121, e88, e109])
        | false =>
          cases e139 : c 139 with
          | true =>
            exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, true), (109, false), (139, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e148, e121, e88, e109, e139])
          | false =>
            exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, true), (109, false), (139, false)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e148, e121, e88, e109, e139])
      | false =>
        cases e76 : c 76 with
        | true =>
          exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, false), (76, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e148, e121, e88, e76])
        | false =>
          cases e82 : c 82 with
          | true =>
            exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, false), (76, false), (82, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e148, e121, e88, e76, e82])
          | false =>
            exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, false), (76, false), (82, false)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e148, e121, e88, e76, e82])
    | false =>
      cases e115 : c 115 with
      | true =>
        exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, false), (115, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e148, e121, e115])
      | false =>
        cases e109 : c 109 with
        | true =>
          exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, false), (115, false), (109, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e148, e121, e115, e109])
        | false =>
          exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, false), (115, false), (109, false)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e148, e121, e115, e109])

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
