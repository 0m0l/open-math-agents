import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the boards with red cells 0, 110, 237 and blue cells 111, 126, 127 into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,true),(122,true),(112,true),(136,false),(131,false),(129,false)],
      [(120,true),(122,false),(124,false),(112,false),(106,false),(118,true)],
      [(120,true),(122,false),(124,false),(112,false),(106,false),(118,false),(121,false),(109,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,true),(122,true),(112,false),(106,true),(136,false),(133,true)],
      [(120,true),(122,false),(124,true)],
      [(120,true),(122,false),(124,false),(112,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,true),(122,true),(112,false),(106,true),(136,false),(133,false)],
      [(120,true),(122,true),(112,false),(106,false)],
      [(120,true),(122,false),(124,false),(112,false),(106,true),(132,true),(139,true)],
      [(120,true),(122,false),(124,false),(112,false),(106,false),(118,false),(121,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,true),(122,true),(112,true),(136,true)],
      [(120,true),(122,true),(112,true),(136,false),(131,true)],
      [(120,true),(122,true),(112,true),(136,false),(131,false),(129,true)],
      [(120,true),(122,true),(112,false),(106,true),(136,true)],
      [(120,true),(122,false),(124,false),(112,false),(106,true),(132,true),(139,false)],
      [(120,true),(122,false),(124,false),(112,false),(106,true),(132,false)],
      [(120,true),(122,false),(124,false),(112,false),(106,false),(118,false),(121,false),(109,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 c hr hb b0 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, true), (122, true), (112, true), (136, false), (131, false), (129, false)], [(120, true), (122, false), (124, false), (112, false), (106, false), (118, true)], [(120, true), (122, false), (124, false), (112, false), (106, false), (118, false), (121, false), (109, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, true), (122, true), (112, false), (106, true), (136, false), (133, true)], [(120, true), (122, false), (124, true)], [(120, true), (122, false), (124, false), (112, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, true), (122, true), (112, false), (106, true), (136, false), (133, false)], [(120, true), (122, true), (112, false), (106, false)], [(120, true), (122, false), (124, false), (112, false), (106, true), (132, true), (139, true)], [(120, true), (122, false), (124, false), (112, false), (106, false), (118, false), (121, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, true), (122, true), (112, true), (136, true)], [(120, true), (122, true), (112, true), (136, false), (131, true)], [(120, true), (122, true), (112, true), (136, false), (131, false), (129, true)], [(120, true), (122, true), (112, false), (106, true), (136, true)], [(120, true), (122, false), (124, false), (112, false), (106, true), (132, true), (139, false)], [(120, true), (122, false), (124, false), (112, false), (106, true), (132, false)], [(120, true), (122, false), (124, false), (112, false), (106, false), (118, false), (121, false), (109, true)]] : List (List (ℕ × Bool))) →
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
  · have e120 : c 120 = true := hq (120, true) (by decide)
    cases e122 : c 122 with
    | true =>
      cases e112 : c 112 with
      | true =>
        cases e136 : c 136 with
        | true =>
          exact go [(120, true), (122, true), (112, true), (136, true)] (by decide) (by simp [e120, e122, e112, e136])
        | false =>
          cases e131 : c 131 with
          | true =>
            exact go [(120, true), (122, true), (112, true), (136, false), (131, true)] (by decide) (by simp [e120, e122, e112, e136, e131])
          | false =>
            cases e129 : c 129 with
            | true =>
              exact go [(120, true), (122, true), (112, true), (136, false), (131, false), (129, true)] (by decide) (by simp [e120, e122, e112, e136, e131, e129])
            | false =>
              exact go [(120, true), (122, true), (112, true), (136, false), (131, false), (129, false)] (by decide) (by simp [e120, e122, e112, e136, e131, e129])
      | false =>
        cases e106 : c 106 with
        | true =>
          cases e136 : c 136 with
          | true =>
            exact go [(120, true), (122, true), (112, false), (106, true), (136, true)] (by decide) (by simp [e120, e122, e112, e106, e136])
          | false =>
            cases e133 : c 133 with
            | true =>
              exact go [(120, true), (122, true), (112, false), (106, true), (136, false), (133, true)] (by decide) (by simp [e120, e122, e112, e106, e136, e133])
            | false =>
              exact go [(120, true), (122, true), (112, false), (106, true), (136, false), (133, false)] (by decide) (by simp [e120, e122, e112, e106, e136, e133])
        | false =>
          exact go [(120, true), (122, true), (112, false), (106, false)] (by decide) (by simp [e120, e122, e112, e106])
    | false =>
      cases e124 : c 124 with
      | true =>
        exact go [(120, true), (122, false), (124, true)] (by decide) (by simp [e120, e122, e124])
      | false =>
        cases e112 : c 112 with
        | true =>
          exact go [(120, true), (122, false), (124, false), (112, true)] (by decide) (by simp [e120, e122, e124, e112])
        | false =>
          cases e106 : c 106 with
          | true =>
            cases e132 : c 132 with
            | true =>
              cases e139 : c 139 with
              | true =>
                exact go [(120, true), (122, false), (124, false), (112, false), (106, true), (132, true), (139, true)] (by decide) (by simp [e120, e122, e124, e112, e106, e132, e139])
              | false =>
                exact go [(120, true), (122, false), (124, false), (112, false), (106, true), (132, true), (139, false)] (by decide) (by simp [e120, e122, e124, e112, e106, e132, e139])
            | false =>
              exact go [(120, true), (122, false), (124, false), (112, false), (106, true), (132, false)] (by decide) (by simp [e120, e122, e124, e112, e106, e132])
          | false =>
            cases e118 : c 118 with
            | true =>
              exact go [(120, true), (122, false), (124, false), (112, false), (106, false), (118, true)] (by decide) (by simp [e120, e122, e124, e112, e106, e118])
            | false =>
              cases e121 : c 121 with
              | true =>
                exact go [(120, true), (122, false), (124, false), (112, false), (106, false), (118, false), (121, true)] (by decide) (by simp [e120, e122, e124, e112, e106, e118, e121])
              | false =>
                cases e109 : c 109 with
                | true =>
                  exact go [(120, true), (122, false), (124, false), (112, false), (106, false), (118, false), (121, false), (109, true)] (by decide) (by simp [e120, e122, e124, e112, e106, e118, e121, e109])
                | false =>
                  exact go [(120, true), (122, false), (124, false), (112, false), (106, false), (118, false), (121, false), (109, false)] (by decide) (by simp [e120, e122, e124, e112, e106, e118, e121, e109])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
