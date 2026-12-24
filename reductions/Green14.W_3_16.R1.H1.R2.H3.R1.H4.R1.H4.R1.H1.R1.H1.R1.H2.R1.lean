import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 2 groups of cubes of a complete refutation tree (836247 leaves). -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-- Part 1: the board also extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(2, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(130,false),(106,false),(124,true)],
        [(130,false),(106,false),(124,false),(136,true),(100,false),(103,false),(115,true),(108,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(2, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(130,true)],
        [(130,false),(106,false),(124,false),(136,true),(100,false),(103,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 c c0 c1 hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(130, false), (106, false), (124, true)], [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, true), (108, true)]] : List (List (ℕ × Bool))) ++
        ([[(130, true)], [(130, false), (106, false), (124, false), (136, true), (100, false), (103, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with hF | hF
    · exact h1 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h2 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have e130 : c 130 = true := hq (130, true) (by decide)
    exact go [(130, true)] (by decide) (by simp [e130])
  · have e130 : c 130 = false := hq (130, false) (by decide)
    have e106 : c 106 = false := hq (106, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    exact go [(130, false), (106, false), (124, true)] (by decide) (by simp [e130, e106, e124])
  · have e130 : c 130 = false := hq (130, false) (by decide)
    have e106 : c 106 = false := hq (106, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e136 : c 136 = true := hq (136, true) (by decide)
    have e100 : c 100 = false := hq (100, false) (by decide)
    have e103 : c 103 = true := hq (103, true) (by decide)
    exact go [(130, false), (106, false), (124, false), (136, true), (100, false), (103, true)] (by decide) (by simp [e130, e106, e124, e136, e100, e103])
  · have e130 : c 130 = false := hq (130, false) (by decide)
    have e106 : c 106 = false := hq (106, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e136 : c 136 = true := hq (136, true) (by decide)
    have e100 : c 100 = false := hq (100, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e108 : c 108 = true := hq (108, true) (by decide)
    exact go [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, true), (108, true)] (by decide) (by simp [e130, e106, e124, e136, e100, e103, e115, e108])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
