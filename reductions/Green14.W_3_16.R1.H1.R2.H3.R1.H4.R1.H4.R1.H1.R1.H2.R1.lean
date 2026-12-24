import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 4 groups of cubes of a complete refutation tree (970294 leaves). -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1

/-- Part 1: the board also extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(2, 3, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(115,true),(131,false),(132,true),(133,true)],
        [(115,true),(131,false),(132,false)],
        [(115,false),(121,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(2, 3, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(115,true),(131,false),(132,true),(133,false),(129,false)],
        [(115,false),(121,false),(124,true)],
        [(115,false),(121,false),(124,false),(130,true),(116,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board also extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(2, 3, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(115,false),(121,false),(124,false),(130,true),(116,true)],
        [(115,false),(121,false),(124,false),(130,false),(118,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board also extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(2, 3, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(115,true),(131,true)],
        [(115,true),(131,false),(132,true),(133,false),(129,true)],
        [(115,false),(121,false),(124,false),(130,false),(118,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 c c0 c1 hr hb p hm hl hrt hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(115, true), (131, false), (132, true), (133, true)], [(115, true), (131, false), (132, false)], [(115, false), (121, true)]] : List (List (ℕ × Bool))) ++
        ([[(115, true), (131, false), (132, true), (133, false), (129, false)], [(115, false), (121, false), (124, true)], [(115, false), (121, false), (124, false), (130, true), (116, false)]] : List (List (ℕ × Bool))) ++
        ([[(115, false), (121, false), (124, false), (130, true), (116, true)], [(115, false), (121, false), (124, false), (130, false), (118, false)]] : List (List (ℕ × Bool))) ++
        ([[(115, true), (131, true)], [(115, true), (131, false), (132, true), (133, false), (129, true)], [(115, false), (121, false), (124, false), (130, false), (118, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF | hF) | hF) | hF
    · exact h1 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h2 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h3 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h4 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
  cases e115 : c 115 with
  | true =>
    cases e131 : c 131 with
    | true =>
      exact go [(115, true), (131, true)] (by decide) (by simp [e115, e131])
    | false =>
      cases e132 : c 132 with
      | true =>
        cases e133 : c 133 with
        | true =>
          exact go [(115, true), (131, false), (132, true), (133, true)] (by decide) (by simp [e115, e131, e132, e133])
        | false =>
          cases e129 : c 129 with
          | true =>
            exact go [(115, true), (131, false), (132, true), (133, false), (129, true)] (by decide) (by simp [e115, e131, e132, e133, e129])
          | false =>
            exact go [(115, true), (131, false), (132, true), (133, false), (129, false)] (by decide) (by simp [e115, e131, e132, e133, e129])
      | false =>
        exact go [(115, true), (131, false), (132, false)] (by decide) (by simp [e115, e131, e132])
  | false =>
    cases e121 : c 121 with
    | true =>
      exact go [(115, false), (121, true)] (by decide) (by simp [e115, e121])
    | false =>
      cases e124 : c 124 with
      | true =>
        exact go [(115, false), (121, false), (124, true)] (by decide) (by simp [e115, e121, e124])
      | false =>
        cases e130 : c 130 with
        | true =>
          cases e116 : c 116 with
          | true =>
            exact go [(115, false), (121, false), (124, false), (130, true), (116, true)] (by decide) (by simp [e115, e121, e124, e130, e116])
          | false =>
            exact go [(115, false), (121, false), (124, false), (130, true), (116, false)] (by decide) (by simp [e115, e121, e124, e130, e116])
        | false =>
          cases e118 : c 118 with
          | true =>
            exact go [(115, false), (121, false), (124, false), (130, false), (118, true)] (by decide) (by simp [e115, e121, e124, e130, e118])
          | false =>
            exact go [(115, false), (121, false), (124, false), (130, false), (118, false)] (by decide) (by simp [e115, e121, e124, e130, e118])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
