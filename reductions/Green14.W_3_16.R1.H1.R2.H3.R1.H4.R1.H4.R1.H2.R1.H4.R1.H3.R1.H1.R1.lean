import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the boards with red cells 0, 110, 237 and blue cells 111, 126, 127 into 2 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,true),(118,true),(108,true),(138,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,true),(118,true),(108,true),(138,false),(130,false),(90,false)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,true),(118,true),(108,false),(96,false),(90,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,true),(118,true),(108,true),(138,false),(130,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,true),(118,true),(108,true),(138,false),(130,false),(90,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,true),(118,true),(108,false),(96,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,true),(118,true),(108,false),(96,false),(90,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,true),(118,false),(119,true),(130,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,true),(118,false),(119,true),(130,false),(136,true),(138,true),(112,false),(115,false),(109,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 c hr hb b0 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, true), (138, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, true), (138, false), (130, false), (90, false)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, false), (96, false), (90, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, true), (138, false), (130, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, true), (138, false), (130, false), (90, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, false), (96, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, false), (96, false), (90, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, true)], [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, false), (136, true), (138, true), (112, false), (115, false), (109, false)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with hF | hF
    · exact h1 c hr hb b0 ⟨F, hF, hq⟩
    · exact h2 c hr hb b0 ⟨F, hF, hq⟩
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e128 : c 128 = false := hq (128, false) (by decide)
    have e132 : c 132 = true := hq (132, true) (by decide)
    have e118 : c 118 = true := hq (118, true) (by decide)
    cases e108 : c 108 with
    | true =>
      cases e138 : c 138 with
      | true =>
        exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, true), (138, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e118, e108, e138])
      | false =>
        cases e130 : c 130 with
        | true =>
          exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, true), (138, false), (130, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e118, e108, e138, e130])
        | false =>
          cases e90 : c 90 with
          | true =>
            exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, true), (138, false), (130, false), (90, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e118, e108, e138, e130, e90])
          | false =>
            exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, true), (138, false), (130, false), (90, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e118, e108, e138, e130, e90])
    | false =>
      cases e96 : c 96 with
      | true =>
        exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, false), (96, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e118, e108, e96])
      | false =>
        cases e90 : c 90 with
        | true =>
          exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, false), (96, false), (90, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e118, e108, e96, e90])
        | false =>
          exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, false), (96, false), (90, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e118, e108, e96, e90])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e128 : c 128 = false := hq (128, false) (by decide)
    have e132 : c 132 = true := hq (132, true) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    have e119 : c 119 = true := hq (119, true) (by decide)
    have e130 : c 130 = true := hq (130, true) (by decide)
    exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e118, e119, e130])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e128 : c 128 = false := hq (128, false) (by decide)
    have e132 : c 132 = true := hq (132, true) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    have e119 : c 119 = true := hq (119, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e136 : c 136 = true := hq (136, true) (by decide)
    have e138 : c 138 = true := hq (138, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e109 : c 109 = false := hq (109, false) (by decide)
    exact go [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, false), (136, true), (138, true), (112, false), (115, false), (109, false)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e118, e119, e130, e136, e138, e112, e115, e109])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
