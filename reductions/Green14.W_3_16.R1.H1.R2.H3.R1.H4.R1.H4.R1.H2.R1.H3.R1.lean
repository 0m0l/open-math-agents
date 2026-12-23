import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the boards with red cells 0, 110, 237 and blue cells 111, 126, 127 into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,true),(124,true)],
      [(120,false),(122,false),(114,true),(124,false),(128,true)],
      [(120,false),(122,false),(114,true),(124,false),(128,false),(132,true),(116,true),(109,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,true),(124,false),(128,false),(132,true),(116,true),(109,false),(103,false),(97,false)],
      [(120,false),(122,false),(114,true),(124,false),(128,false),(132,true),(116,false),(119,true)],
      [(120,false),(122,false),(114,true),(124,false),(128,false),(132,false),(130,false),(123,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,true),(124,false),(128,false),(132,true),(116,true),(109,false),(103,false),(97,true)],
      [(120,false),(122,false),(114,true),(124,false),(128,false),(132,false),(130,true),(104,true),(136,false),(140,false),(148,true)],
      [(120,false),(122,false),(114,true),(124,false),(128,false),(132,false),(130,true),(104,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,true),(124,false),(128,false),(132,true),(116,true),(109,false),(103,true)],
      [(120,false),(122,false),(114,true),(124,false),(128,false),(132,true),(116,false),(119,false)],
      [(120,false),(122,false),(114,true),(124,false),(128,false),(132,false),(130,true),(104,true),(136,true)],
      [(120,false),(122,false),(114,true),(124,false),(128,false),(132,false),(130,true),(104,true),(136,false),(140,true)],
      [(120,false),(122,false),(114,true),(124,false),(128,false),(132,false),(130,true),(104,true),(136,false),(140,false),(148,false)],
      [(120,false),(122,false),(114,true),(124,false),(128,false),(132,false),(130,false),(123,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 c hr hb b0 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (122, false), (114, true), (124, true)], [(120, false), (122, false), (114, true), (124, false), (128, true)], [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, true), (109, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, true), (109, false), (103, false), (97, false)], [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, false), (119, true)], [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, false), (123, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, true), (109, false), (103, false), (97, true)], [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, true), (104, true), (136, false), (140, false), (148, true)], [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, true), (104, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, true), (109, false), (103, true)], [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, false), (119, false)], [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, true), (104, true), (136, true)], [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, true), (104, true), (136, false), (140, true)], [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, true), (104, true), (136, false), (140, false), (148, false)], [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, false), (123, true)]] : List (List (ℕ × Bool))) →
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
    have e114 : c 114 = true := hq (114, true) (by decide)
    cases e124 : c 124 with
    | true =>
      exact go [(120, false), (122, false), (114, true), (124, true)] (by decide) (by simp [e120, e122, e114, e124])
    | false =>
      cases e128 : c 128 with
      | true =>
        exact go [(120, false), (122, false), (114, true), (124, false), (128, true)] (by decide) (by simp [e120, e122, e114, e124, e128])
      | false =>
        cases e132 : c 132 with
        | true =>
          cases e116 : c 116 with
          | true =>
            cases e109 : c 109 with
            | true =>
              exact go [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, true), (109, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e116, e109])
            | false =>
              cases e103 : c 103 with
              | true =>
                exact go [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, true), (109, false), (103, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e116, e109, e103])
              | false =>
                cases e97 : c 97 with
                | true =>
                  exact go [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, true), (109, false), (103, false), (97, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e116, e109, e103, e97])
                | false =>
                  exact go [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, true), (109, false), (103, false), (97, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e116, e109, e103, e97])
          | false =>
            cases e119 : c 119 with
            | true =>
              exact go [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, false), (119, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e116, e119])
            | false =>
              exact go [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, false), (119, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e116, e119])
        | false =>
          cases e130 : c 130 with
          | true =>
            cases e104 : c 104 with
            | true =>
              cases e136 : c 136 with
              | true =>
                exact go [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, true), (104, true), (136, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e130, e104, e136])
              | false =>
                cases e140 : c 140 with
                | true =>
                  exact go [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, true), (104, true), (136, false), (140, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e130, e104, e136, e140])
                | false =>
                  cases e148 : c 148 with
                  | true =>
                    exact go [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, true), (104, true), (136, false), (140, false), (148, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e130, e104, e136, e140, e148])
                  | false =>
                    exact go [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, true), (104, true), (136, false), (140, false), (148, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e130, e104, e136, e140, e148])
            | false =>
              exact go [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, true), (104, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e130, e104])
          | false =>
            cases e123 : c 123 with
            | true =>
              exact go [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, false), (123, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e130, e123])
            | false =>
              exact go [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, false), (123, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e130, e123])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
