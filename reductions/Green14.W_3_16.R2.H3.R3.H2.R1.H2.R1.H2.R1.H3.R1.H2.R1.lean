import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the oriented centre with first agreement at index two into 4 groups of cubes of one
refutation tree. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,false),(80,false),(76,false),(72,true),(90,false),(82,false)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,false),(137,false),(117,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,false),(124,false),(123,true)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,false),(124,false),(123,false),(119,true),(130,true),(93,false)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,false),(124,false),(123,false),(119,true),(130,false),(133,false)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,false),(80,false),(76,true),(98,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,false),(124,false),(123,false),(119,true),(130,false),(133,true)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,false),(124,false),(123,false),(119,false),(118,false)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,true),(119,true),(137,false)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,true),(119,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,false),(124,false),(123,false),(119,true),(130,true),(93,true)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,false),(124,false),(123,false),(119,false),(118,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,true),(119,true),(137,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,false),(137,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,false),(137,false),(117,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 c hr hb b0 b1 b2 b3 b4 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, true), (90, false), (82, false)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, false), (137, false), (117, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, false)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, true)], [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, true), (130, true), (93, false)], [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, true), (130, false), (133, false)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, true), (98, true)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, true), (130, false), (133, true)], [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, false), (118, false)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, true), (119, true), (137, false)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, true), (119, false)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, true), (130, true), (93, true)], [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, false), (118, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, true), (119, true), (137, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, false), (137, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, false), (137, false), (117, false)]] : List (List (ℕ × Bool))) →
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
  · have e111 : c 111 = true := hq (111, true) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e117 : c 117 = false := hq (117, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e128 : c 128 = false := hq (128, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    cases e123 : c 123 with
    | true =>
      exact go [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, true)] (by decide) (by simp [e111, e120, e117, e121, e122, e128, e124, e123])
    | false =>
      cases e119 : c 119 with
      | true =>
        cases e130 : c 130 with
        | true =>
          cases e93 : c 93 with
          | true =>
            exact go [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, true), (130, true), (93, true)] (by decide) (by simp [e111, e120, e117, e121, e122, e128, e124, e123, e119, e130, e93])
          | false =>
            exact go [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, true), (130, true), (93, false)] (by decide) (by simp [e111, e120, e117, e121, e122, e128, e124, e123, e119, e130, e93])
        | false =>
          cases e133 : c 133 with
          | true =>
            exact go [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, true), (130, false), (133, true)] (by decide) (by simp [e111, e120, e117, e121, e122, e128, e124, e123, e119, e130, e133])
          | false =>
            exact go [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, true), (130, false), (133, false)] (by decide) (by simp [e111, e120, e117, e121, e122, e128, e124, e123, e119, e130, e133])
      | false =>
        cases e118 : c 118 with
        | true =>
          exact go [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, false), (118, true)] (by decide) (by simp [e111, e120, e117, e121, e122, e128, e124, e123, e119, e118])
        | false =>
          exact go [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, false), (118, false)] (by decide) (by simp [e111, e120, e117, e121, e122, e128, e124, e123, e119, e118])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e104 : c 104 = false := hq (104, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e152 : c 152 = true := hq (152, true) (by decide)
    have e108 : c 108 = false := hq (108, false) (by decide)
    have e92 : c 92 = false := hq (92, false) (by decide)
    have e88 : c 88 = false := hq (88, false) (by decide)
    have e84 : c 84 = false := hq (84, false) (by decide)
    have e80 : c 80 = false := hq (80, false) (by decide)
    have e76 : c 76 = true := hq (76, true) (by decide)
    have e98 : c 98 = true := hq (98, true) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, true), (98, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88, e84, e80, e76, e98])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e104 : c 104 = false := hq (104, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e152 : c 152 = true := hq (152, true) (by decide)
    have e108 : c 108 = false := hq (108, false) (by decide)
    have e92 : c 92 = false := hq (92, false) (by decide)
    have e88 : c 88 = false := hq (88, false) (by decide)
    have e84 : c 84 = false := hq (84, false) (by decide)
    have e80 : c 80 = false := hq (80, false) (by decide)
    have e76 : c 76 = false := hq (76, false) (by decide)
    have e72 : c 72 = true := hq (72, true) (by decide)
    have e90 : c 90 = false := hq (90, false) (by decide)
    have e82 : c 82 = false := hq (82, false) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, true), (90, false), (82, false)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88, e84, e80, e76, e72, e90, e82])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e106 : c 106 = false := hq (106, false) (by decide)
    have e136 : c 136 = true := hq (136, true) (by decide)
    cases e100 : c 100 with
    | true =>
      cases e132 : c 132 with
      | true =>
        cases e119 : c 119 with
        | true =>
          cases e137 : c 137 with
          | true =>
            exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, true), (119, true), (137, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e132, e119, e137])
          | false =>
            exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, true), (119, true), (137, false)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e132, e119, e137])
        | false =>
          exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, true), (119, false)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e132, e119])
      | false =>
        cases e137 : c 137 with
        | true =>
          exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, false), (137, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e132, e137])
        | false =>
          cases e117 : c 117 with
          | true =>
            exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, false), (137, false), (117, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e132, e137, e117])
          | false =>
            exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, false), (137, false), (117, false)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e132, e137, e117])
    | false =>
      exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, false)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100])

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
