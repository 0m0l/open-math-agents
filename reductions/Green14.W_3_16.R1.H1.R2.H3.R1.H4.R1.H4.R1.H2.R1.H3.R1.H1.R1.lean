import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the boards with red cells 0, 110, 237 and blue cells 111, 126, 127 into 2 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,true),(124,true),(132,true)],
      [(120,false),(122,false),(114,true),(124,true),(132,false),(92,true),(144,false),(152,false),(160,false),(176,false)],
      [(120,false),(122,false),(114,true),(124,false),(128,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,true),(124,true),(132,false),(92,true),(144,true)],
      [(120,false),(122,false),(114,true),(124,true),(132,false),(92,true),(144,false),(152,true)],
      [(120,false),(122,false),(114,true),(124,true),(132,false),(92,true),(144,false),(152,false),(160,true)],
      [(120,false),(122,false),(114,true),(124,true),(132,false),(92,true),(144,false),(152,false),(160,false),(176,true)],
      [(120,false),(122,false),(114,true),(124,true),(132,false),(92,false)],
      [(120,false),(122,false),(114,true),(124,false),(128,false),(132,true),(116,true),(109,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 c hr hb b0 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (122, false), (114, true), (124, true), (132, true)], [(120, false), (122, false), (114, true), (124, true), (132, false), (92, true), (144, false), (152, false), (160, false), (176, false)], [(120, false), (122, false), (114, true), (124, false), (128, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (122, false), (114, true), (124, true), (132, false), (92, true), (144, true)], [(120, false), (122, false), (114, true), (124, true), (132, false), (92, true), (144, false), (152, true)], [(120, false), (122, false), (114, true), (124, true), (132, false), (92, true), (144, false), (152, false), (160, true)], [(120, false), (122, false), (114, true), (124, true), (132, false), (92, true), (144, false), (152, false), (160, false), (176, true)], [(120, false), (122, false), (114, true), (124, true), (132, false), (92, false)], [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, true), (109, true)]] : List (List (ℕ × Bool))) →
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
    have e114 : c 114 = true := hq (114, true) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    cases e132 : c 132 with
    | true =>
      exact go [(120, false), (122, false), (114, true), (124, true), (132, true)] (by decide) (by simp [e120, e122, e114, e124, e132])
    | false =>
      cases e92 : c 92 with
      | true =>
        cases e144 : c 144 with
        | true =>
          exact go [(120, false), (122, false), (114, true), (124, true), (132, false), (92, true), (144, true)] (by decide) (by simp [e120, e122, e114, e124, e132, e92, e144])
        | false =>
          cases e152 : c 152 with
          | true =>
            exact go [(120, false), (122, false), (114, true), (124, true), (132, false), (92, true), (144, false), (152, true)] (by decide) (by simp [e120, e122, e114, e124, e132, e92, e144, e152])
          | false =>
            cases e160 : c 160 with
            | true =>
              exact go [(120, false), (122, false), (114, true), (124, true), (132, false), (92, true), (144, false), (152, false), (160, true)] (by decide) (by simp [e120, e122, e114, e124, e132, e92, e144, e152, e160])
            | false =>
              cases e176 : c 176 with
              | true =>
                exact go [(120, false), (122, false), (114, true), (124, true), (132, false), (92, true), (144, false), (152, false), (160, false), (176, true)] (by decide) (by simp [e120, e122, e114, e124, e132, e92, e144, e152, e160, e176])
              | false =>
                exact go [(120, false), (122, false), (114, true), (124, true), (132, false), (92, true), (144, false), (152, false), (160, false), (176, false)] (by decide) (by simp [e120, e122, e114, e124, e132, e92, e144, e152, e160, e176])
      | false =>
        exact go [(120, false), (122, false), (114, true), (124, true), (132, false), (92, false)] (by decide) (by simp [e120, e122, e114, e124, e132, e92])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e114 : c 114 = true := hq (114, true) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e128 : c 128 = true := hq (128, true) (by decide)
    exact go [(120, false), (122, false), (114, true), (124, false), (128, true)] (by decide) (by simp [e120, e122, e114, e124, e128])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e114 : c 114 = true := hq (114, true) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e128 : c 128 = false := hq (128, false) (by decide)
    have e132 : c 132 = true := hq (132, true) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    have e109 : c 109 = true := hq (109, true) (by decide)
    exact go [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, true), (109, true)] (by decide) (by simp [e120, e122, e114, e124, e128, e132, e116, e109])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
