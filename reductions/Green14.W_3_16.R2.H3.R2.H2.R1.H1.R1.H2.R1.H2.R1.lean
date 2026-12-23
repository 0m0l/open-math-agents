import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 4 groups of cubes of a complete refutation tree (723735 leaves). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-- Part 1: the board also extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 3, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(115,false),(121,true),(135,true),(134,false),(122,false),(120,false)],
        [(115,false),(121,true),(135,false),(134,false),(128,false)],
        [(115,false),(121,false),(130,false),(106,false),(103,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 3, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(115,false),(121,true),(135,false),(134,false),(128,true)],
        [(115,false),(121,false),(130,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board also extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 3, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(115,true)],
        [(115,false),(121,true),(135,false),(134,true),(102,true)],
        [(115,false),(121,false),(130,false),(106,true),(136,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board also extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 3, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(115,false),(121,true),(135,true),(134,true)],
        [(115,false),(121,true),(135,true),(134,false),(122,true)],
        [(115,false),(121,true),(135,true),(134,false),(122,false),(120,true)],
        [(115,false),(121,true),(135,false),(134,true),(102,false)],
        [(115,false),(121,false),(130,false),(106,true),(136,false)],
        [(115,false),(121,false),(130,false),(106,false),(103,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 c hr hb p hm hl hrt hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(115, false), (121, true), (135, true), (134, false), (122, false), (120, false)], [(115, false), (121, true), (135, false), (134, false), (128, false)], [(115, false), (121, false), (130, false), (106, false), (103, false)]] : List (List (ℕ × Bool))) ++
        ([[(115, false), (121, true), (135, false), (134, false), (128, true)], [(115, false), (121, false), (130, true)]] : List (List (ℕ × Bool))) ++
        ([[(115, true)], [(115, false), (121, true), (135, false), (134, true), (102, true)], [(115, false), (121, false), (130, false), (106, true), (136, true)]] : List (List (ℕ × Bool))) ++
        ([[(115, false), (121, true), (135, true), (134, true)], [(115, false), (121, true), (135, true), (134, false), (122, true)], [(115, false), (121, true), (135, true), (134, false), (122, false), (120, true)], [(115, false), (121, true), (135, false), (134, true), (102, false)], [(115, false), (121, false), (130, false), (106, true), (136, false)], [(115, false), (121, false), (130, false), (106, false), (103, true)]] : List (List (ℕ × Bool))) →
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
      cases e135 : c 135 with
      | true =>
        cases e134 : c 134 with
        | true =>
          exact go [(115, false), (121, true), (135, true), (134, true)] (by decide) (by simp [e115, e121, e135, e134])
        | false =>
          cases e122 : c 122 with
          | true =>
            exact go [(115, false), (121, true), (135, true), (134, false), (122, true)] (by decide) (by simp [e115, e121, e135, e134, e122])
          | false =>
            cases e120 : c 120 with
            | true =>
              exact go [(115, false), (121, true), (135, true), (134, false), (122, false), (120, true)] (by decide) (by simp [e115, e121, e135, e134, e122, e120])
            | false =>
              exact go [(115, false), (121, true), (135, true), (134, false), (122, false), (120, false)] (by decide) (by simp [e115, e121, e135, e134, e122, e120])
      | false =>
        cases e134 : c 134 with
        | true =>
          cases e102 : c 102 with
          | true =>
            exact go [(115, false), (121, true), (135, false), (134, true), (102, true)] (by decide) (by simp [e115, e121, e135, e134, e102])
          | false =>
            exact go [(115, false), (121, true), (135, false), (134, true), (102, false)] (by decide) (by simp [e115, e121, e135, e134, e102])
        | false =>
          cases e128 : c 128 with
          | true =>
            exact go [(115, false), (121, true), (135, false), (134, false), (128, true)] (by decide) (by simp [e115, e121, e135, e134, e128])
          | false =>
            exact go [(115, false), (121, true), (135, false), (134, false), (128, false)] (by decide) (by simp [e115, e121, e135, e134, e128])
    | false =>
      cases e130 : c 130 with
      | true =>
        exact go [(115, false), (121, false), (130, true)] (by decide) (by simp [e115, e121, e130])
      | false =>
        cases e106 : c 106 with
        | true =>
          cases e136 : c 136 with
          | true =>
            exact go [(115, false), (121, false), (130, false), (106, true), (136, true)] (by decide) (by simp [e115, e121, e130, e106, e136])
          | false =>
            exact go [(115, false), (121, false), (130, false), (106, true), (136, false)] (by decide) (by simp [e115, e121, e130, e106, e136])
        | false =>
          cases e103 : c 103 with
          | true =>
            exact go [(115, false), (121, false), (130, false), (106, false), (103, true)] (by decide) (by simp [e115, e121, e130, e106, e103])
          | false =>
            exact go [(115, false), (121, false), (130, false), (106, false), (103, false)] (by decide) (by simp [e115, e121, e130, e106, e103])

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1
