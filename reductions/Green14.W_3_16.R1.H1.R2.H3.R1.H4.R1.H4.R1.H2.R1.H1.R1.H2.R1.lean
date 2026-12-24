import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the boards with red cells 0, 110, 237 and blue cells 111, 126, 127 into 3 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,true),(122,true),(112,false),(106,true),(136,false),(133,true)],
      [(120,true),(122,false),(124,false),(112,true),(134,false),(138,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,true),(122,false),(124,true),(106,false),(136,false),(146,false)],
      [(120,true),(122,false),(124,false),(112,true),(134,false),(138,true),(132,true)],
      [(120,true),(122,false),(124,false),(112,true),(134,false),(138,true),(132,false),(123,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,true),(122,false),(124,true),(106,true)],
      [(120,true),(122,false),(124,true),(106,false),(136,true)],
      [(120,true),(122,false),(124,true),(106,false),(136,false),(146,true)],
      [(120,true),(122,false),(124,false),(112,true),(134,true)],
      [(120,true),(122,false),(124,false),(112,true),(134,false),(138,true),(132,false),(123,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 c hr hb b0 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, true), (122, true), (112, false), (106, true), (136, false), (133, true)], [(120, true), (122, false), (124, false), (112, true), (134, false), (138, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, true), (122, false), (124, true), (106, false), (136, false), (146, false)], [(120, true), (122, false), (124, false), (112, true), (134, false), (138, true), (132, true)], [(120, true), (122, false), (124, false), (112, true), (134, false), (138, true), (132, false), (123, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, true), (122, false), (124, true), (106, true)], [(120, true), (122, false), (124, true), (106, false), (136, true)], [(120, true), (122, false), (124, true), (106, false), (136, false), (146, true)], [(120, true), (122, false), (124, false), (112, true), (134, true)], [(120, true), (122, false), (124, false), (112, true), (134, false), (138, true), (132, false), (123, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with (hF | hF) | hF
    · exact h1 c hr hb b0 ⟨F, hF, hq⟩
    · exact h2 c hr hb b0 ⟨F, hF, hq⟩
    · exact h3 c hr hb b0 ⟨F, hF, hq⟩
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have e120 : c 120 = true := hq (120, true) (by decide)
    have e122 : c 122 = true := hq (122, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e106 : c 106 = true := hq (106, true) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    exact go [(120, true), (122, true), (112, false), (106, true), (136, false), (133, true)] (by decide) (by simp [e120, e122, e112, e106, e136, e133])
  · have e120 : c 120 = true := hq (120, true) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    cases e106 : c 106 with
    | true =>
      exact go [(120, true), (122, false), (124, true), (106, true)] (by decide) (by simp [e120, e122, e124, e106])
    | false =>
      cases e136 : c 136 with
      | true =>
        exact go [(120, true), (122, false), (124, true), (106, false), (136, true)] (by decide) (by simp [e120, e122, e124, e106, e136])
      | false =>
        cases e146 : c 146 with
        | true =>
          exact go [(120, true), (122, false), (124, true), (106, false), (136, false), (146, true)] (by decide) (by simp [e120, e122, e124, e106, e136, e146])
        | false =>
          exact go [(120, true), (122, false), (124, true), (106, false), (136, false), (146, false)] (by decide) (by simp [e120, e122, e124, e106, e136, e146])
  · have e120 : c 120 = true := hq (120, true) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    cases e134 : c 134 with
    | true =>
      exact go [(120, true), (122, false), (124, false), (112, true), (134, true)] (by decide) (by simp [e120, e122, e124, e112, e134])
    | false =>
      cases e138 : c 138 with
      | true =>
        cases e132 : c 132 with
        | true =>
          exact go [(120, true), (122, false), (124, false), (112, true), (134, false), (138, true), (132, true)] (by decide) (by simp [e120, e122, e124, e112, e134, e138, e132])
        | false =>
          cases e123 : c 123 with
          | true =>
            exact go [(120, true), (122, false), (124, false), (112, true), (134, false), (138, true), (132, false), (123, true)] (by decide) (by simp [e120, e122, e124, e112, e134, e138, e132, e123])
          | false =>
            exact go [(120, true), (122, false), (124, false), (112, true), (134, false), (138, true), (132, false), (123, false)] (by decide) (by simp [e120, e122, e124, e112, e134, e138, e132, e123])
      | false =>
        exact go [(120, true), (122, false), (124, false), (112, true), (134, false), (138, false)] (by decide) (by simp [e120, e122, e124, e112, e134, e138])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
