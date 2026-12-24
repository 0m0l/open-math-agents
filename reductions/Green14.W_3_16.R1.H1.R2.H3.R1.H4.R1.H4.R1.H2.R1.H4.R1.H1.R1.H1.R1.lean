import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the boards with red cells 0, 110, 237 and blue cells 111, 126, 127 into 3 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,true),(108,true),(130,false),(134,true),(132,false)],
      [(120,false),(122,false),(114,false),(124,true),(108,true),(130,false),(134,false),(98,false),(132,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,true),(108,true),(130,false),(134,true),(132,true)],
      [(120,false),(122,false),(114,false),(124,true),(108,false),(129,true),(102,true),(141,true)],
      [(120,false),(122,false),(114,false),(124,true),(108,false),(129,true),(102,false),(90,false),(84,false),(132,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,true),(108,false),(129,true),(102,true),(141,false)],
      [(120,false),(122,false),(114,false),(124,true),(108,false),(129,true),(102,false),(90,true)],
      [(120,false),(122,false),(114,false),(124,true),(108,false),(129,true),(102,false),(90,false),(84,true)],
      [(120,false),(122,false),(114,false),(124,true),(108,false),(129,true),(102,false),(90,false),(84,false),(132,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 h3 c hr hb b0 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, true), (130, false), (134, true), (132, false)], [(120, false), (122, false), (114, false), (124, true), (108, true), (130, false), (134, false), (98, false), (132, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, false), (114, false), (124, true), (108, true), (130, false), (134, true), (132, true)], [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, true)], [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false)], [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true)], [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true)], [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true)]] : List (List (ℕ × Bool))) →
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
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e108 : c 108 = true := hq (108, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e134 : c 134 = true := hq (134, true) (by decide)
    cases e132 : c 132 with
    | true =>
      exact go [(120, false), (122, false), (114, false), (124, true), (108, true), (130, false), (134, true), (132, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e130, e134, e132])
    | false =>
      exact go [(120, false), (122, false), (114, false), (124, true), (108, true), (130, false), (134, true), (132, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e130, e134, e132])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e108 : c 108 = true := hq (108, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e134 : c 134 = false := hq (134, false) (by decide)
    have e98 : c 98 = false := hq (98, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    exact go [(120, false), (122, false), (114, false), (124, true), (108, true), (130, false), (134, false), (98, false), (132, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e130, e134, e98, e132])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e108 : c 108 = false := hq (108, false) (by decide)
    have e129 : c 129 = true := hq (129, true) (by decide)
    cases e102 : c 102 with
    | true =>
      cases e141 : c 141 with
      | true =>
        exact go [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e141])
      | false =>
        exact go [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e141])
    | false =>
      cases e90 : c 90 with
      | true =>
        exact go [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90])
      | false =>
        cases e84 : c 84 with
        | true =>
          exact go [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84])
        | false =>
          cases e132 : c 132 with
          | true =>
            exact go [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132])
          | false =>
            exact go [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
