import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 2 groups of cubes of a complete refutation tree (970294 leaves). -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1

/-- Part 1: the board also extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(2, 3, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(115,false),(121,false),(124,false),(130,true),(116,true),(132,false)],
        [(115,false),(121,false),(124,false),(130,false),(118,false),(133,true)],
        [(115,false),(121,false),(124,false),(130,false),(118,false),(133,false),(106,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(2, 3, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(115,false),(121,false),(124,false),(130,true),(116,true),(132,true)],
        [(115,false),(121,false),(124,false),(130,false),(118,false),(133,false),(106,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 c c0 c1 hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(115, false), (121, false), (124, false), (130, true), (116, true), (132, false)], [(115, false), (121, false), (124, false), (130, false), (118, false), (133, true)], [(115, false), (121, false), (124, false), (130, false), (118, false), (133, false), (106, true)]] : List (List (ℕ × Bool))) ++
        ([[(115, false), (121, false), (124, false), (130, true), (116, true), (132, true)], [(115, false), (121, false), (124, false), (130, false), (118, false), (133, false), (106, false)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with hF | hF
    · exact h1 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h2 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have e115 : c 115 = false := hq (115, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e130 : c 130 = true := hq (130, true) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    cases e132 : c 132 with
    | true =>
      exact go [(115, false), (121, false), (124, false), (130, true), (116, true), (132, true)] (by decide) (by simp [e115, e121, e124, e130, e116, e132])
    | false =>
      exact go [(115, false), (121, false), (124, false), (130, true), (116, true), (132, false)] (by decide) (by simp [e115, e121, e124, e130, e116, e132])
  · have e115 : c 115 = false := hq (115, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    cases e133 : c 133 with
    | true =>
      exact go [(115, false), (121, false), (124, false), (130, false), (118, false), (133, true)] (by decide) (by simp [e115, e121, e124, e130, e118, e133])
    | false =>
      cases e106 : c 106 with
      | true =>
        exact go [(115, false), (121, false), (124, false), (130, false), (118, false), (133, false), (106, true)] (by decide) (by simp [e115, e121, e124, e130, e118, e133, e106])
      | false =>
        exact go [(115, false), (121, false), (124, false), (130, false), (118, false), (133, false), (106, false)] (by decide) (by simp [e115, e121, e124, e130, e118, e133, e106])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
