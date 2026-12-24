import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the boards with red cells 0, 110, 237 and blue cells 111, 126, 127 into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,false)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,false),(96,false),(108,true),(141,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,true),(136,false),(116,false),(108,false),(104,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,false),(96,false),(108,true),(141,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,false),(96,false),(108,false),(117,false),(99,false),(102,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,true),(136,false),(116,false),(108,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,true),(136,false),(116,false),(108,false),(104,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,false),(96,false),(108,false),(117,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,false),(96,false),(108,false),(117,false),(99,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,false),(96,false),(108,false),(117,false),(99,false),(102,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 c hr hb b0 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, true), (141, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, true), (136, false), (116, false), (108, false), (104, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, true), (141, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, false), (117, false), (99, false), (102, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, true), (136, false), (116, false), (108, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, true), (136, false), (116, false), (108, false), (104, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, false), (117, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, false), (117, false), (99, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, false), (117, false), (99, false), (102, true)]] : List (List (ℕ × Bool))) →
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
  rcases hF with rfl | rfl | rfl
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e128 : c 128 = false := hq (128, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e123 : c 123 = true := hq (123, true) (by decide)
    cases e130 : c 130 with
    | true =>
      exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e123, e130])
    | false =>
      cases e134 : c 134 with
      | true =>
        exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134])
      | false =>
        cases e118 : c 118 with
        | true =>
          exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134, e118])
        | false =>
          cases e116 : c 116 with
          | true =>
            exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134, e118, e116])
          | false =>
            cases e138 : c 138 with
            | true =>
              exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134, e118, e116, e138])
            | false =>
              exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134, e118, e116, e138])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e128 : c 128 = false := hq (128, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e125 : c 125 = true := hq (125, true) (by decide)
    have e138 : c 138 = true := hq (138, true) (by decide)
    have e105 : c 105 = true := hq (105, true) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    cases e108 : c 108 with
    | true =>
      exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, true), (136, false), (116, false), (108, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e123, e125, e138, e105, e136, e116, e108])
    | false =>
      cases e104 : c 104 with
      | true =>
        exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, true), (136, false), (116, false), (108, false), (104, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e123, e125, e138, e105, e136, e116, e108, e104])
      | false =>
        exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, true), (136, false), (116, false), (108, false), (104, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e123, e125, e138, e105, e136, e116, e108, e104])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e128 : c 128 = false := hq (128, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e125 : c 125 = true := hq (125, true) (by decide)
    have e138 : c 138 = true := hq (138, true) (by decide)
    have e105 : c 105 = false := hq (105, false) (by decide)
    have e96 : c 96 = false := hq (96, false) (by decide)
    cases e108 : c 108 with
    | true =>
      cases e141 : c 141 with
      | true =>
        exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, true), (141, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e123, e125, e138, e105, e96, e108, e141])
      | false =>
        exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, true), (141, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e123, e125, e138, e105, e96, e108, e141])
    | false =>
      cases e117 : c 117 with
      | true =>
        exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, false), (117, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e123, e125, e138, e105, e96, e108, e117])
      | false =>
        cases e99 : c 99 with
        | true =>
          exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, false), (117, false), (99, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e123, e125, e138, e105, e96, e108, e117, e99])
        | false =>
          cases e102 : c 102 with
          | true =>
            exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, false), (117, false), (99, false), (102, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e123, e125, e138, e105, e96, e108, e117, e99, e102])
          | false =>
            exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, false), (117, false), (99, false), (102, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e123, e125, e138, e105, e96, e108, e117, e99, e102])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1
