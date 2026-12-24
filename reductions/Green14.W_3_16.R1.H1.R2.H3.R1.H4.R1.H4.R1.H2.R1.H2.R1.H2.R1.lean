import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the boards with red cells 0, 110, 237 and blue cells 111, 126, 127 into 2 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,false),(123,false),(117,false),(129,false),(105,false),(135,false),(99,true),(141,true),(119,true)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,false),(123,false),(117,false),(129,false),(105,false),(135,false),(99,true),(141,true),(119,false),(115,false),(113,false),(109,false)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,false),(123,false),(117,false),(129,false),(105,false),(135,false),(99,true),(141,false)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,false),(123,false),(117,false),(129,false),(105,false),(135,false),(99,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,false),(123,false),(117,false),(129,false),(105,true),(135,false)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,false),(123,false),(117,false),(129,false),(105,false),(135,true)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,false),(123,false),(117,false),(129,false),(105,false),(135,false),(99,true),(141,true),(119,false),(115,true)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,false),(123,false),(117,false),(129,false),(105,false),(135,false),(99,true),(141,true),(119,false),(115,false),(113,true)],
      [(120,false),(122,true),(114,false),(108,false),(132,false),(102,false),(123,false),(117,false),(129,false),(105,false),(135,false),(99,true),(141,true),(119,false),(115,false),(113,false),(109,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 c hr hb b0 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, true), (119, true)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, true), (119, false), (115, false), (113, false), (109, false)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, false)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, true), (135, false)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, true)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, true), (119, false), (115, true)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, true), (119, false), (115, false), (113, true)], [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, true), (119, false), (115, false), (113, false), (109, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with hF | hF
    · exact h1 c hr hb b0 ⟨F, hF, hq⟩
    · exact h2 c hr hb b0 ⟨F, hF, hq⟩
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e122 : c 122 = true := hq (122, true) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e108 : c 108 = false := hq (108, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e117 : c 117 = false := hq (117, false) (by decide)
    have e129 : c 129 = false := hq (129, false) (by decide)
    have e105 : c 105 = true := hq (105, true) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, true), (135, false)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e123, e117, e129, e105, e135])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e122 : c 122 = true := hq (122, true) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e108 : c 108 = false := hq (108, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e117 : c 117 = false := hq (117, false) (by decide)
    have e129 : c 129 = false := hq (129, false) (by decide)
    have e105 : c 105 = false := hq (105, false) (by decide)
    cases e135 : c 135 with
    | true =>
      exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, true)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e123, e117, e129, e105, e135])
    | false =>
      cases e99 : c 99 with
      | true =>
        cases e141 : c 141 with
        | true =>
          cases e119 : c 119 with
          | true =>
            exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, true), (119, true)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e123, e117, e129, e105, e135, e99, e141, e119])
          | false =>
            cases e115 : c 115 with
            | true =>
              exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, true), (119, false), (115, true)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e123, e117, e129, e105, e135, e99, e141, e119, e115])
            | false =>
              cases e113 : c 113 with
              | true =>
                exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, true), (119, false), (115, false), (113, true)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e123, e117, e129, e105, e135, e99, e141, e119, e115, e113])
              | false =>
                cases e109 : c 109 with
                | true =>
                  exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, true), (119, false), (115, false), (113, false), (109, true)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e123, e117, e129, e105, e135, e99, e141, e119, e115, e113, e109])
                | false =>
                  exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, true), (119, false), (115, false), (113, false), (109, false)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e123, e117, e129, e105, e135, e99, e141, e119, e115, e113, e109])
        | false =>
          exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, false)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e123, e117, e129, e105, e135, e99, e141])
      | false =>
        exact go [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, false)] (by decide) (by simp [e120, e122, e114, e108, e132, e102, e123, e117, e129, e105, e135, e99])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
