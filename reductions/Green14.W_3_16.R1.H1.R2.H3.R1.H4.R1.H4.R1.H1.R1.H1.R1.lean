import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 4 groups of cubes of a complete refutation tree (836247 leaves). -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1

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
        [(130,false),(106,false),(124,false),(136,false),(100,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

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
        [(130,false),(106,false),(124,true)],
        [(130,false),(106,false),(124,false),(136,true),(100,false),(103,true)],
        [(130,false),(106,false),(124,false),(136,true),(100,false),(103,false),(115,true),(108,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board also extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(2, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(130,false),(106,false),(124,false),(136,true),(100,false),(103,false),(115,false),(121,false),(109,true),(119,false),(135,false)],
        [(130,false),(106,false),(124,false),(136,true),(100,false),(103,false),(115,false),(121,false),(109,false)],
        [(130,false),(106,false),(124,false),(136,false),(100,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board also extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(2, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(130,false),(106,true)],
        [(130,false),(106,false),(124,false),(136,true),(100,true),(138,true)],
        [(130,false),(106,false),(124,false),(136,true),(100,true),(138,false),(122,true)],
        [(130,false),(106,false),(124,false),(136,true),(100,true),(138,false),(122,false),(114,true)],
        [(130,false),(106,false),(124,false),(136,true),(100,true),(138,false),(122,false),(114,false),(98,true)],
        [(130,false),(106,false),(124,false),(136,true),(100,false),(103,false),(115,true),(108,false)],
        [(130,false),(106,false),(124,false),(136,true),(100,false),(103,false),(115,false),(121,true)],
        [(130,false),(106,false),(124,false),(136,true),(100,false),(103,false),(115,false),(121,false),(109,true),(119,true)],
        [(130,false),(106,false),(124,false),(136,true),(100,false),(103,false),(115,false),(121,false),(109,true),(119,false),(135,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 c c0 c1 hr hb p hm hl hrt hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(130, false), (106, false), (124, false), (136, true), (100, true), (138, false), (122, false), (114, false), (98, false)], [(130, false), (106, false), (124, false), (136, false), (100, false)]] : List (List (ℕ × Bool))) ++
        ([[(130, true)], [(130, false), (106, false), (124, true)], [(130, false), (106, false), (124, false), (136, true), (100, false), (103, true)], [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, true), (108, true)]] : List (List (ℕ × Bool))) ++
        ([[(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, false), (121, false), (109, true), (119, false), (135, false)], [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, false), (121, false), (109, false)], [(130, false), (106, false), (124, false), (136, false), (100, true)]] : List (List (ℕ × Bool))) ++
        ([[(130, false), (106, true)], [(130, false), (106, false), (124, false), (136, true), (100, true), (138, true)], [(130, false), (106, false), (124, false), (136, true), (100, true), (138, false), (122, true)], [(130, false), (106, false), (124, false), (136, true), (100, true), (138, false), (122, false), (114, true)], [(130, false), (106, false), (124, false), (136, true), (100, true), (138, false), (122, false), (114, false), (98, true)], [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, true), (108, false)], [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, false), (121, true)], [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, false), (121, false), (109, true), (119, true)], [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, false), (121, false), (109, true), (119, false), (135, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF | hF) | hF) | hF
    · exact h1 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h2 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h3 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h4 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
  cases e130 : c 130 with
  | true =>
    exact go [(130, true)] (by decide) (by simp [e130])
  | false =>
    cases e106 : c 106 with
    | true =>
      exact go [(130, false), (106, true)] (by decide) (by simp [e130, e106])
    | false =>
      cases e124 : c 124 with
      | true =>
        exact go [(130, false), (106, false), (124, true)] (by decide) (by simp [e130, e106, e124])
      | false =>
        cases e136 : c 136 with
        | true =>
          cases e100 : c 100 with
          | true =>
            cases e138 : c 138 with
            | true =>
              exact go [(130, false), (106, false), (124, false), (136, true), (100, true), (138, true)] (by decide) (by simp [e130, e106, e124, e136, e100, e138])
            | false =>
              cases e122 : c 122 with
              | true =>
                exact go [(130, false), (106, false), (124, false), (136, true), (100, true), (138, false), (122, true)] (by decide) (by simp [e130, e106, e124, e136, e100, e138, e122])
              | false =>
                cases e114 : c 114 with
                | true =>
                  exact go [(130, false), (106, false), (124, false), (136, true), (100, true), (138, false), (122, false), (114, true)] (by decide) (by simp [e130, e106, e124, e136, e100, e138, e122, e114])
                | false =>
                  cases e98 : c 98 with
                  | true =>
                    exact go [(130, false), (106, false), (124, false), (136, true), (100, true), (138, false), (122, false), (114, false), (98, true)] (by decide) (by simp [e130, e106, e124, e136, e100, e138, e122, e114, e98])
                  | false =>
                    exact go [(130, false), (106, false), (124, false), (136, true), (100, true), (138, false), (122, false), (114, false), (98, false)] (by decide) (by simp [e130, e106, e124, e136, e100, e138, e122, e114, e98])
          | false =>
            cases e103 : c 103 with
            | true =>
              exact go [(130, false), (106, false), (124, false), (136, true), (100, false), (103, true)] (by decide) (by simp [e130, e106, e124, e136, e100, e103])
            | false =>
              cases e115 : c 115 with
              | true =>
                cases e108 : c 108 with
                | true =>
                  exact go [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, true), (108, true)] (by decide) (by simp [e130, e106, e124, e136, e100, e103, e115, e108])
                | false =>
                  exact go [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, true), (108, false)] (by decide) (by simp [e130, e106, e124, e136, e100, e103, e115, e108])
              | false =>
                cases e121 : c 121 with
                | true =>
                  exact go [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, false), (121, true)] (by decide) (by simp [e130, e106, e124, e136, e100, e103, e115, e121])
                | false =>
                  cases e109 : c 109 with
                  | true =>
                    cases e119 : c 119 with
                    | true =>
                      exact go [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, false), (121, false), (109, true), (119, true)] (by decide) (by simp [e130, e106, e124, e136, e100, e103, e115, e121, e109, e119])
                    | false =>
                      cases e135 : c 135 with
                      | true =>
                        exact go [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, false), (121, false), (109, true), (119, false), (135, true)] (by decide) (by simp [e130, e106, e124, e136, e100, e103, e115, e121, e109, e119, e135])
                      | false =>
                        exact go [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, false), (121, false), (109, true), (119, false), (135, false)] (by decide) (by simp [e130, e106, e124, e136, e100, e103, e115, e121, e109, e119, e135])
                  | false =>
                    exact go [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, false), (121, false), (109, false)] (by decide) (by simp [e130, e106, e124, e136, e100, e103, e115, e121, e109])
        | false =>
          cases e100 : c 100 with
          | true =>
            exact go [(130, false), (106, false), (124, false), (136, false), (100, true)] (by decide) (by simp [e130, e106, e124, e136, e100])
          | false =>
            exact go [(130, false), (106, false), (124, false), (136, false), (100, false)] (by decide) (by simp [e130, e106, e124, e136, e100])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
