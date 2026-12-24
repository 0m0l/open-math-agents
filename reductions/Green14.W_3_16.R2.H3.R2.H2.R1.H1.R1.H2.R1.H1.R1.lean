import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 4 groups of cubes of a complete refutation tree (744628 leaves). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1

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
        [(115,false),(121,false),(109,false),(130,false),(133,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(115,true)],
        [(115,false),(121,false),(109,false),(130,false),(133,true),(103,true),(99,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board also extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(115,false),(121,true),(107,true),(139,false),(134,false),(119,false)],
        [(115,false),(121,false),(109,true)],
        [(115,false),(121,false),(109,false),(130,false),(133,true),(103,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board also extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(115,false),(121,true),(107,true),(139,true)],
        [(115,false),(121,true),(107,true),(139,false),(134,true)],
        [(115,false),(121,true),(107,true),(139,false),(134,false),(119,true)],
        [(115,false),(121,true),(107,false)],
        [(115,false),(121,false),(109,false),(130,true)],
        [(115,false),(121,false),(109,false),(130,false),(133,true),(103,true),(99,false),(105,true)],
        [(115,false),(121,false),(109,false),(130,false),(133,true),(103,true),(99,false),(105,false),(123,true)],
        [(115,false),(121,false),(109,false),(130,false),(133,true),(103,true),(99,false),(105,false),(123,false),(135,true)],
        [(115,false),(121,false),(109,false),(130,false),(133,true),(103,true),(99,false),(105,false),(123,false),(135,false),(93,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 c hr hb p hm hl hrt hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, false), (123, false), (135, false), (93, false)], [(115, false), (121, false), (109, false), (130, false), (133, false)]] : List (List (ℕ × Bool))) ++
        ([[(115, true)], [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, true)]] : List (List (ℕ × Bool))) ++
        ([[(115, false), (121, true), (107, true), (139, false), (134, false), (119, false)], [(115, false), (121, false), (109, true)], [(115, false), (121, false), (109, false), (130, false), (133, true), (103, false)]] : List (List (ℕ × Bool))) ++
        ([[(115, false), (121, true), (107, true), (139, true)], [(115, false), (121, true), (107, true), (139, false), (134, true)], [(115, false), (121, true), (107, true), (139, false), (134, false), (119, true)], [(115, false), (121, true), (107, false)], [(115, false), (121, false), (109, false), (130, true)], [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, true)], [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, false), (123, true)], [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, false), (123, false), (135, true)], [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, false), (123, false), (135, false), (93, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF | hF) | hF) | hF
    · exact h1 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h2 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h3 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h4 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
  cases e115 : c 115 with
  | true =>
    exact go [(115, true)] (by decide) (by simp [e115])
  | false =>
    cases e121 : c 121 with
    | true =>
      cases e107 : c 107 with
      | true =>
        cases e139 : c 139 with
        | true =>
          exact go [(115, false), (121, true), (107, true), (139, true)] (by decide) (by simp [e115, e121, e107, e139])
        | false =>
          cases e134 : c 134 with
          | true =>
            exact go [(115, false), (121, true), (107, true), (139, false), (134, true)] (by decide) (by simp [e115, e121, e107, e139, e134])
          | false =>
            cases e119 : c 119 with
            | true =>
              exact go [(115, false), (121, true), (107, true), (139, false), (134, false), (119, true)] (by decide) (by simp [e115, e121, e107, e139, e134, e119])
            | false =>
              exact go [(115, false), (121, true), (107, true), (139, false), (134, false), (119, false)] (by decide) (by simp [e115, e121, e107, e139, e134, e119])
      | false =>
        exact go [(115, false), (121, true), (107, false)] (by decide) (by simp [e115, e121, e107])
    | false =>
      cases e109 : c 109 with
      | true =>
        exact go [(115, false), (121, false), (109, true)] (by decide) (by simp [e115, e121, e109])
      | false =>
        cases e130 : c 130 with
        | true =>
          exact go [(115, false), (121, false), (109, false), (130, true)] (by decide) (by simp [e115, e121, e109, e130])
        | false =>
          cases e133 : c 133 with
          | true =>
            cases e103 : c 103 with
            | true =>
              cases e99 : c 99 with
              | true =>
                exact go [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, true)] (by decide) (by simp [e115, e121, e109, e130, e133, e103, e99])
              | false =>
                cases e105 : c 105 with
                | true =>
                  exact go [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, true)] (by decide) (by simp [e115, e121, e109, e130, e133, e103, e99, e105])
                | false =>
                  cases e123 : c 123 with
                  | true =>
                    exact go [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, false), (123, true)] (by decide) (by simp [e115, e121, e109, e130, e133, e103, e99, e105, e123])
                  | false =>
                    cases e135 : c 135 with
                    | true =>
                      exact go [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, false), (123, false), (135, true)] (by decide) (by simp [e115, e121, e109, e130, e133, e103, e99, e105, e123, e135])
                    | false =>
                      cases e93 : c 93 with
                      | true =>
                        exact go [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, false), (123, false), (135, false), (93, true)] (by decide) (by simp [e115, e121, e109, e130, e133, e103, e99, e105, e123, e135, e93])
                      | false =>
                        exact go [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, false), (123, false), (135, false), (93, false)] (by decide) (by simp [e115, e121, e109, e130, e133, e103, e99, e105, e123, e135, e93])
            | false =>
              exact go [(115, false), (121, false), (109, false), (130, false), (133, true), (103, false)] (by decide) (by simp [e115, e121, e109, e130, e133, e103])
          | false =>
            exact go [(115, false), (121, false), (109, false), (130, false), (133, false)] (by decide) (by simp [e115, e121, e109, e130, e133])

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1
