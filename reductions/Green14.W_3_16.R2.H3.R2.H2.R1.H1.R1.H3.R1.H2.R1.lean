import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the oriented centre with first agreement at index two into 4 groups of cubes of one
refutation tree. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1

/-- Part 1: the board extends one of the listed groups of fixed cells. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,true),(97,true),(115,false)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,true),(97,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed groups of fixed cells. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,true),(102,true),(104,false),(136,false)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,false),(88,false),(80,true),(160,false),(184,true),(137,true),(146,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed groups of fixed cells. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,true),(102,true),(104,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,true),(107,false),(132,true),(115,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,true),(107,false),(132,false)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,false),(88,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board extends one of the listed groups of fixed cells. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,true),(102,true),(104,false),(136,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,true),(97,true),(115,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,false),(80,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,true),(107,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,true),(107,false),(132,true),(115,false)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,false),(88,false),(80,true),(160,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,false),(88,false),(80,true),(160,false),(184,true),(137,true),(146,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 c hr hb b0 b1 b2 b3 b4 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(111, false), (120, false), (116, false), (124, true), (102, false), (104, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, true), (97, true), (115, false)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, true), (97, false)]] : List (List (ℕ × Bool))) ++
        ([[(111, false), (120, false), (116, false), (124, true), (102, true), (104, false), (136, false)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, true), (146, false)]] : List (List (ℕ × Bool))) ++
        ([[(111, false), (120, false), (116, false), (124, true), (102, true), (104, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, false), (132, true), (115, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, false), (132, false)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, true)]] : List (List (ℕ × Bool))) ++
        ([[(111, false), (120, false), (116, false), (124, true), (102, true), (104, false), (136, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, true), (97, true), (115, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, false), (132, true), (115, false)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, true), (146, true)]] : List (List (ℕ × Bool))) →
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
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e102 : c 102 = true := hq (102, true) (by decide)
    cases e104 : c 104 with
    | true =>
      exact go [(111, false), (120, false), (116, false), (124, true), (102, true), (104, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104])
    | false =>
      cases e136 : c 136 with
      | true =>
        exact go [(111, false), (120, false), (116, false), (124, true), (102, true), (104, false), (136, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136])
      | false =>
        exact go [(111, false), (120, false), (116, false), (124, true), (102, true), (104, false), (136, false)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e104 : c 104 = true := hq (104, true) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e104 : c 104 = false := hq (104, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e152 : c 152 = true := hq (152, true) (by decide)
    have e108 : c 108 = true := hq (108, true) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e104 : c 104 = false := hq (104, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e152 : c 152 = true := hq (152, true) (by decide)
    have e108 : c 108 = false := hq (108, false) (by decide)
    have e92 : c 92 = true := hq (92, true) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92])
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
    have e88 : c 88 = true := hq (88, true) (by decide)
    cases e97 : c 97 with
    | true =>
      cases e115 : c 115 with
      | true =>
        exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, true), (97, true), (115, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88, e97, e115])
      | false =>
        exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, true), (97, true), (115, false)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88, e97, e115])
    | false =>
      exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, true), (97, false)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88, e97])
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
    have e84 : c 84 = true := hq (84, true) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88, e84])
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
    have e80 : c 80 = true := hq (80, true) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88, e84, e80])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e104 : c 104 = false := hq (104, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e152 : c 152 = false := hq (152, false) (by decide)
    have e144 : c 144 = true := hq (144, true) (by decide)
    cases e107 : c 107 with
    | true =>
      exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e107])
    | false =>
      cases e132 : c 132 with
      | true =>
        cases e115 : c 115 with
        | true =>
          exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, false), (132, true), (115, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e107, e132, e115])
        | false =>
          exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, false), (132, true), (115, false)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e107, e132, e115])
      | false =>
        exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, false), (132, false)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e107, e132])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e104 : c 104 = false := hq (104, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e152 : c 152 = false := hq (152, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e88 : c 88 = true := hq (88, true) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e88])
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
    have e160 : c 160 = true := hq (160, true) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e88, e80, e160])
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
    have e137 : c 137 = true := hq (137, true) (by decide)
    cases e146 : c 146 with
    | true =>
      exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, true), (146, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e88, e80, e160, e184, e137, e146])
    | false =>
      exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, true), (146, false)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e88, e80, e160, e184, e137, e146])

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1
