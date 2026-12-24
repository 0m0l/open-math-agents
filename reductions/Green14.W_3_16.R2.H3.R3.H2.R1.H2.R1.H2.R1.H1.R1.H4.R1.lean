import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the oriented centre with first agreement at index two into 4 groups of cubes of one
refutation tree. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,true),(121,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,true),(88,false),(52,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,true),(88,false),(52,false),(58,false)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,false),(82,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,true),(133,true),(132,false),(104,false),(139,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,true),(121,false),(124,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,true),(152,true),(129,false),(133,false)],
      [(111,false),(120,false),(116,true),(130,false),(124,true),(152,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,true),(133,true),(132,true)],
      [(111,true),(120,false),(117,true),(133,true),(132,false),(104,true)],
      [(111,true),(120,false),(117,true),(133,true),(132,false),(104,false),(139,true)],
      [(111,false),(120,false),(116,true),(130,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,true),(152,true),(129,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,true),(152,true),(129,false),(133,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,true),(102,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,true),(102,false),(107,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,true),(102,false),(107,false),(147,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,true),(88,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,true),(88,false),(52,false),(58,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 c hr hb b0 b1 b2 b3 b4 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(111, true), (120, true), (121, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, true), (88, false), (52, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, true), (88, false), (52, false), (58, false)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, false)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, false), (117, true), (133, true), (132, false), (104, false), (139, false)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, true), (121, false), (124, true)], [(111, false), (120, false), (116, true), (130, false), (124, true), (152, true), (129, false), (133, false)], [(111, false), (120, false), (116, true), (130, false), (124, true), (152, false)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, false), (117, true), (133, true), (132, true)], [(111, true), (120, false), (117, true), (133, true), (132, false), (104, true)], [(111, true), (120, false), (117, true), (133, true), (132, false), (104, false), (139, true)], [(111, false), (120, false), (116, true), (130, true)], [(111, false), (120, false), (116, true), (130, false), (124, true), (152, true), (129, true)], [(111, false), (120, false), (116, true), (130, false), (124, true), (152, true), (129, false), (133, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, false), (107, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, false), (107, false), (147, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, true), (88, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, true), (88, false), (52, false), (58, true)]] : List (List (ℕ × Bool))) →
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
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e111 : c 111 = true := hq (111, true) (by decide)
    have e120 : c 120 = true := hq (120, true) (by decide)
    have e121 : c 121 = true := hq (121, true) (by decide)
    exact go [(111, true), (120, true), (121, true)] (by decide) (by simp [e111, e120, e121])
  · have e111 : c 111 = true := hq (111, true) (by decide)
    have e120 : c 120 = true := hq (120, true) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    exact go [(111, true), (120, true), (121, false), (124, true)] (by decide) (by simp [e111, e120, e121, e124])
  · have e111 : c 111 = true := hq (111, true) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e117 : c 117 = true := hq (117, true) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    cases e132 : c 132 with
    | true =>
      exact go [(111, true), (120, false), (117, true), (133, true), (132, true)] (by decide) (by simp [e111, e120, e117, e133, e132])
    | false =>
      cases e104 : c 104 with
      | true =>
        exact go [(111, true), (120, false), (117, true), (133, true), (132, false), (104, true)] (by decide) (by simp [e111, e120, e117, e133, e132, e104])
      | false =>
        cases e139 : c 139 with
        | true =>
          exact go [(111, true), (120, false), (117, true), (133, true), (132, false), (104, false), (139, true)] (by decide) (by simp [e111, e120, e117, e133, e132, e104, e139])
        | false =>
          exact go [(111, true), (120, false), (117, true), (133, true), (132, false), (104, false), (139, false)] (by decide) (by simp [e111, e120, e117, e133, e132, e104, e139])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    have e130 : c 130 = true := hq (130, true) (by decide)
    exact go [(111, false), (120, false), (116, true), (130, true)] (by decide) (by simp [e111, e120, e116, e130])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    cases e152 : c 152 with
    | true =>
      cases e129 : c 129 with
      | true =>
        exact go [(111, false), (120, false), (116, true), (130, false), (124, true), (152, true), (129, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e152, e129])
      | false =>
        cases e133 : c 133 with
        | true =>
          exact go [(111, false), (120, false), (116, true), (130, false), (124, true), (152, true), (129, false), (133, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e152, e129, e133])
        | false =>
          exact go [(111, false), (120, false), (116, true), (130, false), (124, true), (152, true), (129, false), (133, false)] (by decide) (by simp [e111, e120, e116, e130, e124, e152, e129, e133])
    | false =>
      exact go [(111, false), (120, false), (116, true), (130, false), (124, true), (152, false)] (by decide) (by simp [e111, e120, e116, e130, e124, e152])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e100 : c 100 = true := hq (100, true) (by decide)
    have e102 : c 102 = true := hq (102, true) (by decide)
    exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e102])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e100 : c 100 = true := hq (100, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e107 : c 107 = true := hq (107, true) (by decide)
    exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, false), (107, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e102, e107])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e100 : c 100 = true := hq (100, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e107 : c 107 = false := hq (107, false) (by decide)
    have e147 : c 147 = true := hq (147, true) (by decide)
    exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, false), (107, false), (147, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e102, e107, e147])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e100 : c 100 = false := hq (100, false) (by decide)
    have e148 : c 148 = true := hq (148, true) (by decide)
    cases e88 : c 88 with
    | true =>
      exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, true), (88, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148, e88])
    | false =>
      cases e52 : c 52 with
      | true =>
        exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, true), (88, false), (52, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148, e88, e52])
      | false =>
        cases e58 : c 58 with
        | true =>
          exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, true), (88, false), (52, false), (58, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148, e88, e52, e58])
        | false =>
          exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, true), (88, false), (52, false), (58, false)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148, e88, e52, e58])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e100 : c 100 = false := hq (100, false) (by decide)
    have e148 : c 148 = false := hq (148, false) (by decide)
    have e88 : c 88 = false := hq (88, false) (by decide)
    have e82 : c 82 = false := hq (82, false) (by decide)
    exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, false)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148, e88, e82])

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
