import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the boards with red cells 0, 110, 237 and blue cells 111, 126, 127 into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,true),(114,false),(108,true),(124,false),(103,true),(131,false)],
      [(120,false),(122,true),(114,false),(108,true),(124,false),(103,false)],
      [(120,false),(122,true),(114,false),(108,false),(132,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,false),(123,false),(117,false),(129,false),(105,true),(135,false)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,false),(123,false),(117,false),(129,false),(105,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,true),(114,true)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,true),(124,false),(100,false),(130,true),(144,true),(88,false)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,true),(124,false),(100,false),(130,true),(144,false)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,true),(124,false),(100,false),(130,false)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,false),(123,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,true),(114,false),(108,true),(124,true)],
      [(120,false),(122,true),(114,false),(108,true),(124,false),(103,true),(131,true)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,true),(124,true)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,true),(124,false),(100,true)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,true),(124,false),(100,false),(130,true),(144,true),(88,true)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,false),(123,false),(117,true)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,false),(123,false),(117,false),(129,true)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,false),(123,false),(117,false),(129,false),(105,true),(135,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 c hr hb b0 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (122, true), (114, false), (108, true), (124, false), (103, true), (131, false)], [(120, false), (122, true), (114, false), (108, true), (124, false), (103, false)], [(120, false), (122, true), (114, false), (108, false), (132, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, true), (135, false)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, true), (114, true)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, false), (130, true), (144, true), (88, false)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, false), (130, true), (144, false)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, false), (130, false)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, true), (114, false), (108, true), (124, true)], [(120, false), (122, true), (114, false), (108, true), (124, false), (103, true), (131, true)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, true)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, true)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, false), (130, true), (144, true), (88, true)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, true)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, true)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, true), (135, true)]] : List (List (ℕ × Bool))) →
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
    have e122 : c 122 = true := hq (122, true) (by decide)
    cases e114 : c 114 with
    | true =>
      exact go [(120, false), (122, true), (114, true)] (by decide) (by simp [e120, e122, e114])
    | false =>
      cases e108 : c 108 with
      | true =>
        cases e124 : c 124 with
        | true =>
          exact go [(120, false), (122, true), (114, false), (108, true), (124, true)] (by decide) (by simp [e120, e122, e114, e108, e124])
        | false =>
          cases e103 : c 103 with
          | true =>
            cases e131 : c 131 with
            | true =>
              exact go [(120, false), (122, true), (114, false), (108, true), (124, false), (103, true), (131, true)] (by decide) (by simp [e120, e122, e114, e108, e124, e103, e131])
            | false =>
              exact go [(120, false), (122, true), (114, false), (108, true), (124, false), (103, true), (131, false)] (by decide) (by simp [e120, e122, e114, e108, e124, e103, e131])
          | false =>
            exact go [(120, false), (122, true), (114, false), (108, true), (124, false), (103, false)] (by decide) (by simp [e120, e122, e114, e108, e124, e103])
      | false =>
        cases e132 : c 132 with
        | true =>
          exact go [(120, false), (122, true), (114, false), (108, false), (132, true)] (by decide) (by simp [e120, e122, e114, e108, e132])
        | false =>
          cases e102 : c 102 with
          | true =>
            cases e124 : c 124 with
            | true =>
              exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, true)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e124])
            | false =>
              cases e100 : c 100 with
              | true =>
                exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, true)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e124, e100])
              | false =>
                cases e130 : c 130 with
                | true =>
                  cases e144 : c 144 with
                  | true =>
                    cases e88 : c 88 with
                    | true =>
                      exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, false), (130, true), (144, true), (88, true)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e124, e100, e130, e144, e88])
                    | false =>
                      exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, false), (130, true), (144, true), (88, false)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e124, e100, e130, e144, e88])
                  | false =>
                    exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, false), (130, true), (144, false)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e124, e100, e130, e144])
                | false =>
                  exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, false), (130, false)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e124, e100, e130])
          | false =>
            cases e123 : c 123 with
            | true =>
              exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, true)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e123])
            | false =>
              cases e117 : c 117 with
              | true =>
                exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, true)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e123, e117])
              | false =>
                cases e129 : c 129 with
                | true =>
                  exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, true)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e123, e117, e129])
                | false =>
                  cases e105 : c 105 with
                  | true =>
                    cases e135 : c 135 with
                    | true =>
                      exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, true), (135, true)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e123, e117, e129, e105, e135])
                    | false =>
                      exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, true), (135, false)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e123, e117, e129, e105, e135])
                  | false =>
                    exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e123, e117, e129, e105])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
