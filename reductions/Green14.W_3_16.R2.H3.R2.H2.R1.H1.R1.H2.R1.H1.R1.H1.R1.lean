import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 2 groups of cubes of a complete refutation tree (744628 leaves). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-- Part 1: the board also extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(115,false),(121,false),(109,false),(130,false),(133,true),(103,true),(99,false),(105,false),(123,false),(135,false),(93,false)],
        [(115,false),(121,false),(109,false),(130,false),(133,false),(106,true)],
        [(115,false),(121,false),(109,false),(130,false),(133,false),(106,false),(103,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(115,false),(121,false),(109,false),(130,false),(133,false),(106,false),(103,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, false), (123, false), (135, false), (93, false)], [(115, false), (121, false), (109, false), (130, false), (133, false), (106, true)], [(115, false), (121, false), (109, false), (130, false), (133, false), (106, false), (103, true)]] : List (List (ℕ × Bool))) ++
        ([[(115, false), (121, false), (109, false), (130, false), (133, false), (106, false), (103, false)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with hF | hF
    · exact h1 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h2 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have e115 : c 115 = false := hq (115, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e109 : c 109 = false := hq (109, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e103 : c 103 = true := hq (103, true) (by decide)
    have e99 : c 99 = false := hq (99, false) (by decide)
    have e105 : c 105 = false := hq (105, false) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    have e93 : c 93 = false := hq (93, false) (by decide)
    exact go [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, false), (123, false), (135, false), (93, false)] (by decide) (by simp [e115, e121, e109, e130, e133, e103, e99, e105, e123, e135, e93])
  · have e115 : c 115 = false := hq (115, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e109 : c 109 = false := hq (109, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    cases e106 : c 106 with
    | true =>
      exact go [(115, false), (121, false), (109, false), (130, false), (133, false), (106, true)] (by decide) (by simp [e115, e121, e109, e130, e133, e106])
    | false =>
      cases e103 : c 103 with
      | true =>
        exact go [(115, false), (121, false), (109, false), (130, false), (133, false), (106, false), (103, true)] (by decide) (by simp [e115, e121, e109, e130, e133, e106, e103])
      | false =>
        exact go [(115, false), (121, false), (109, false), (130, false), (133, false), (106, false), (103, false)] (by decide) (by simp [e115, e121, e109, e130, e133, e106, e103])

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
