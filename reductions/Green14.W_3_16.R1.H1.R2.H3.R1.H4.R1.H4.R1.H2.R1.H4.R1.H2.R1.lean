import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the boards with red cells 0, 110, 237 and blue cells 111, 126, 127 into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,true),(132,false),(108,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,true),(132,false),(108,false),(138,false),(123,false),(117,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,true),(132,false),(108,false),(138,true),(116,true),(139,true),(99,false)],
      [(120,false),(122,false),(114,false),(124,false),(128,true),(132,false),(108,false),(138,true),(116,true),(139,false)],
      [(120,false),(122,false),(114,false),(124,false),(128,true),(132,false),(108,false),(138,false),(123,false),(117,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,true),(132,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,true),(132,false),(108,false),(138,true),(116,false),(117,false),(115,false),(121,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,true),(132,false),(108,false),(138,true),(116,true),(139,true),(99,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,true),(132,false),(108,false),(138,true),(116,false),(117,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,true),(132,false),(108,false),(138,true),(116,false),(117,false),(115,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,true),(132,false),(108,false),(138,true),(116,false),(117,false),(115,false),(121,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,true),(132,false),(108,false),(138,false),(123,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 c hr hb b0 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, true)], [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, false), (123, false), (117, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, true), (139, true), (99, false)], [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, true), (139, false)], [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, false), (123, false), (117, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, false), (114, false), (124, false), (128, true), (132, true)], [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, false), (117, false), (115, false), (121, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, true), (139, true), (99, true)], [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, false), (117, true)], [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, false), (117, false), (115, true)], [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, false), (117, false), (115, false), (121, true)], [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, false), (123, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF | hF) | hF) | hF
    · exact h1 c hr hb b0 ⟨F, hF, hq⟩
    · exact h2 c hr hb b0 ⟨F, hF, hq⟩
    · exact h3 c hr hb b0 ⟨F, hF, hq⟩
    · exact h4 c hr hb b0 ⟨F, hF, hq⟩
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e128 : c 128 = true := hq (128, true) (by decide)
    cases e132 : c 132 with
    | true =>
      exact go [(120, false), (122, false), (114, false), (124, false), (128, true), (132, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132])
    | false =>
      cases e108 : c 108 with
      | true =>
        exact go [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e108])
      | false =>
        cases e138 : c 138 with
        | true =>
          cases e116 : c 116 with
          | true =>
            cases e139 : c 139 with
            | true =>
              cases e99 : c 99 with
              | true =>
                exact go [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, true), (139, true), (99, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e108, e138, e116, e139, e99])
              | false =>
                exact go [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, true), (139, true), (99, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e108, e138, e116, e139, e99])
            | false =>
              exact go [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, true), (139, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e108, e138, e116, e139])
          | false =>
            cases e117 : c 117 with
            | true =>
              exact go [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, false), (117, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e108, e138, e116, e117])
            | false =>
              cases e115 : c 115 with
              | true =>
                exact go [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, false), (117, false), (115, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e108, e138, e116, e117, e115])
              | false =>
                cases e121 : c 121 with
                | true =>
                  exact go [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, false), (117, false), (115, false), (121, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e108, e138, e116, e117, e115, e121])
                | false =>
                  exact go [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, false), (117, false), (115, false), (121, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e108, e138, e116, e117, e115, e121])
        | false =>
          cases e123 : c 123 with
          | true =>
            exact go [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, false), (123, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e108, e138, e123])
          | false =>
            cases e117 : c 117 with
            | true =>
              exact go [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, false), (123, false), (117, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e108, e138, e123, e117])
            | false =>
              exact go [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, false), (123, false), (117, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e108, e138, e123, e117])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
