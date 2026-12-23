import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 2 groups of cubes of a complete refutation tree (836247 leaves). -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1

/-- Part 1: the board also extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(2, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(130,false),(106,false),(124,false),(136,true),(100,true),(138,false),(122,false),(114,false),(98,false)],
        [(130,false),(106,false),(124,false),(136,false),(100,false),(148,false),(88,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(2, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(130,false),(106,false),(124,false),(136,false),(100,false),(148,true)],
        [(130,false),(106,false),(124,false),(136,false),(100,false),(148,false),(88,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 c c0 c1 hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(130, false), (106, false), (124, false), (136, true), (100, true), (138, false), (122, false), (114, false), (98, false)], [(130, false), (106, false), (124, false), (136, false), (100, false), (148, false), (88, false)]] : List (List (ℕ × Bool))) ++
        ([[(130, false), (106, false), (124, false), (136, false), (100, false), (148, true)], [(130, false), (106, false), (124, false), (136, false), (100, false), (148, false), (88, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with hF | hF
    · exact h1 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h2 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have e130 : c 130 = false := hq (130, false) (by decide)
    have e106 : c 106 = false := hq (106, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e136 : c 136 = true := hq (136, true) (by decide)
    have e100 : c 100 = true := hq (100, true) (by decide)
    have e138 : c 138 = false := hq (138, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e98 : c 98 = false := hq (98, false) (by decide)
    exact go [(130, false), (106, false), (124, false), (136, true), (100, true), (138, false), (122, false), (114, false), (98, false)] (by decide) (by simp [e130, e106, e124, e136, e100, e138, e122, e114, e98])
  · have e130 : c 130 = false := hq (130, false) (by decide)
    have e106 : c 106 = false := hq (106, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e100 : c 100 = false := hq (100, false) (by decide)
    cases e148 : c 148 with
    | true =>
      exact go [(130, false), (106, false), (124, false), (136, false), (100, false), (148, true)] (by decide) (by simp [e130, e106, e124, e136, e100, e148])
    | false =>
      cases e88 : c 88 with
      | true =>
        exact go [(130, false), (106, false), (124, false), (136, false), (100, false), (148, false), (88, true)] (by decide) (by simp [e130, e106, e124, e136, e100, e148, e88])
      | false =>
        exact go [(130, false), (106, false), (124, false), (136, false), (100, false), (148, false), (88, false)] (by decide) (by simp [e130, e106, e124, e136, e100, e148, e88])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
