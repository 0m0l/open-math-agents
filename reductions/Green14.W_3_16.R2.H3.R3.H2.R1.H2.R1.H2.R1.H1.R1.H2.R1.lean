import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the oriented centre with first agreement at index two into 4 groups of cubes of one
refutation tree. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,true),(133,false),(121,true),(134,true),(128,true),(137,false)],
      [(111,true),(120,false),(117,true),(133,false),(121,true),(134,false),(128,false)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,true),(102,false),(107,false),(147,false)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,true),(133,false),(121,true),(134,false),(128,true)],
      [(111,true),(120,false),(117,true),(133,false),(121,false),(130,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,true),(133,false),(121,true),(134,true),(128,false)],
      [(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,true),(133,false),(121,true),(134,true),(128,true),(137,true)],
      [(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,true)],
      [(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,true)],
      [(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 c hr hb b0 b1 b2 b3 b4 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(111, true), (120, false), (117, true), (133, false), (121, true), (134, true), (128, true), (137, false)], [(111, true), (120, false), (117, true), (133, false), (121, true), (134, false), (128, false)], [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, false), (107, false), (147, false)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, true)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, false), (117, true), (133, false), (121, true), (134, false), (128, true)], [(111, true), (120, false), (117, true), (133, false), (121, false), (130, true)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, false), (117, true), (133, false), (121, true), (134, true), (128, false)], [(111, true), (120, false), (117, true), (133, false), (121, false), (130, false), (128, false), (122, false), (129, false)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, false), (117, true), (133, false), (121, true), (134, true), (128, true), (137, true)], [(111, true), (120, false), (117, true), (133, false), (121, false), (130, false), (128, true)], [(111, true), (120, false), (117, true), (133, false), (121, false), (130, false), (128, false), (122, true)], [(111, true), (120, false), (117, true), (133, false), (121, false), (130, false), (128, false), (122, false), (129, true)]] : List (List (ℕ × Bool))) →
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
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e117 : c 117 = true := hq (117, true) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    cases e121 : c 121 with
    | true =>
      cases e134 : c 134 with
      | true =>
        cases e128 : c 128 with
        | true =>
          cases e137 : c 137 with
          | true =>
            exact go [(111, true), (120, false), (117, true), (133, false), (121, true), (134, true), (128, true), (137, true)] (by decide) (by simp [e111, e120, e117, e133, e121, e134, e128, e137])
          | false =>
            exact go [(111, true), (120, false), (117, true), (133, false), (121, true), (134, true), (128, true), (137, false)] (by decide) (by simp [e111, e120, e117, e133, e121, e134, e128, e137])
        | false =>
          exact go [(111, true), (120, false), (117, true), (133, false), (121, true), (134, true), (128, false)] (by decide) (by simp [e111, e120, e117, e133, e121, e134, e128])
      | false =>
        cases e128 : c 128 with
        | true =>
          exact go [(111, true), (120, false), (117, true), (133, false), (121, true), (134, false), (128, true)] (by decide) (by simp [e111, e120, e117, e133, e121, e134, e128])
        | false =>
          exact go [(111, true), (120, false), (117, true), (133, false), (121, true), (134, false), (128, false)] (by decide) (by simp [e111, e120, e117, e133, e121, e134, e128])
    | false =>
      cases e130 : c 130 with
      | true =>
        exact go [(111, true), (120, false), (117, true), (133, false), (121, false), (130, true)] (by decide) (by simp [e111, e120, e117, e133, e121, e130])
      | false =>
        cases e128 : c 128 with
        | true =>
          exact go [(111, true), (120, false), (117, true), (133, false), (121, false), (130, false), (128, true)] (by decide) (by simp [e111, e120, e117, e133, e121, e130, e128])
        | false =>
          cases e122 : c 122 with
          | true =>
            exact go [(111, true), (120, false), (117, true), (133, false), (121, false), (130, false), (128, false), (122, true)] (by decide) (by simp [e111, e120, e117, e133, e121, e130, e128, e122])
          | false =>
            cases e129 : c 129 with
            | true =>
              exact go [(111, true), (120, false), (117, true), (133, false), (121, false), (130, false), (128, false), (122, false), (129, true)] (by decide) (by simp [e111, e120, e117, e133, e121, e130, e128, e122, e129])
            | false =>
              exact go [(111, true), (120, false), (117, true), (133, false), (121, false), (130, false), (128, false), (122, false), (129, false)] (by decide) (by simp [e111, e120, e117, e133, e121, e130, e128, e122, e129])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e100 : c 100 = true := hq (100, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e107 : c 107 = false := hq (107, false) (by decide)
    have e147 : c 147 = false := hq (147, false) (by decide)
    exact go [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, false), (107, false), (147, false)] (by decide) (by simp [e111, e120, e116, e130, e124, e115, e100, e102, e107, e147])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e104 : c 104 = false := hq (104, false) (by decide)
    have e136 : c 136 = true := hq (136, true) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136])

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
