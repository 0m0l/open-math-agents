import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the oriented centre with first agreement at index two into 4 groups of cubes of one
refutation tree. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1

/-- Part 1: the board extends one of the listed groups of fixed cells. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,false)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,false),(88,false),(80,true),(160,false),(184,true),(137,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed groups of fixed cells. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,true),(133,false)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,true),(102,false),(107,false),(147,false)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed groups of fixed cells. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,true),(121,false),(124,false)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,false),(82,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board extends one of the listed groups of fixed cells. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,true),(121,true)],
      [(111,true),(120,true),(121,false),(124,true)],
      [(111,true),(120,false),(117,true),(133,true)],
      [(111,false),(120,false),(116,true),(130,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,true),(102,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,true),(102,false),(107,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,true),(102,false),(107,false),(147,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,false),(82,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 c hr hb b0 b1 b2 b3 b4 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(111, false), (120, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, false)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, false)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, false), (117, true), (133, false)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, false), (107, false), (147, false)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, true)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, true), (121, false), (124, false)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, true), (121, true)], [(111, true), (120, true), (121, false), (124, true)], [(111, true), (120, false), (117, true), (133, true)], [(111, false), (120, false), (116, true), (130, true)], [(111, false), (120, false), (116, true), (130, false), (124, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, false), (107, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, false), (107, false), (147, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, true)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, false)]] : List (List (ℕ × Bool))) →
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
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · have e111 : c 111 = true := hq (111, true) (by decide)
    have e120 : c 120 = true := hq (120, true) (by decide)
    cases e121 : c 121 with
    | true =>
      exact go [(111, true), (120, true), (121, true)] (by decide) (by simp [e111, e120, e121])
    | false =>
      cases e124 : c 124 with
      | true =>
        exact go [(111, true), (120, true), (121, false), (124, true)] (by decide) (by simp [e111, e120, e121, e124])
      | false =>
        exact go [(111, true), (120, true), (121, false), (124, false)] (by decide) (by simp [e111, e120, e121, e124])
  · have e111 : c 111 = true := hq (111, true) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e117 : c 117 = true := hq (117, true) (by decide)
    cases e133 : c 133 with
    | true =>
      exact go [(111, true), (120, false), (117, true), (133, true)] (by decide) (by simp [e111, e120, e117, e133])
    | false =>
      exact go [(111, true), (120, false), (117, true), (133, false)] (by decide) (by simp [e111, e120, e117, e133])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = true := hq (120, true) (by decide)
    exact go [(111, false), (120, true)] (by decide) (by simp [e111, e120])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    cases e130 : c 130 with
    | true =>
      exact go [(111, false), (120, false), (116, true), (130, true)] (by decide) (by simp [e111, e120, e116, e130])
    | false =>
      cases e124 : c 124 with
      | true =>
        exact go [(111, false), (120, false), (116, true), (130, false), (124, true)] (by decide) (by simp [e111, e120, e116, e130, e124])
      | false =>
        cases e115 : c 115 with
        | true =>
          cases e100 : c 100 with
          | true =>
            cases e102 : c 102 with
            | true =>
              exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e102])
            | false =>
              cases e107 : c 107 with
              | true =>
                exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, false), (107, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e102, e107])
              | false =>
                cases e147 : c 147 with
                | true =>
                  exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, false), (107, false), (147, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e102, e107, e147])
                | false =>
                  exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, false), (107, false), (147, false)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e102, e107, e147])
          | false =>
            cases e148 : c 148 with
            | true =>
              exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148])
            | false =>
              cases e88 : c 88 with
              | true =>
                exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148, e88])
              | false =>
                cases e82 : c 82 with
                | true =>
                  exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148, e88, e82])
                | false =>
                  exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, false)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e148, e88, e82])
        | false =>
          exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, false)] (by decide) (by simp [e111, e120, e116, e130, e124, e115])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e104 : c 104 = false := hq (104, false) (by decide)
    have e136 : c 136 = true := hq (136, true) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136])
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
    have e80 : c 80 = true := hq (80, true) (by decide)
    have e160 : c 160 = false := hq (160, false) (by decide)
    have e184 : c 184 = true := hq (184, true) (by decide)
    have e137 : c 137 = false := hq (137, false) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, false)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e88, e80, e160, e184, e137])

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1
