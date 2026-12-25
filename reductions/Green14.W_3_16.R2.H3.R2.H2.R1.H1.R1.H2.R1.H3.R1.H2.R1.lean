import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 4 groups of cubes of a complete refutation tree (967549 leaves). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-- Part 1: the board also extends one of the listed colourings of some cells. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(132,true),(134,true),(115,false)],
        [(120,false),(132,true),(134,false),(104,false),(144,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed colourings of some cells. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(132,true),(134,true),(115,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,true),(148,true),(131,false)],
        [(120,false),(132,false),(134,false),(136,false),(144,true),(148,false),(141,false),(155,false),(106,false),(169,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board also extends one of the listed colourings of some cells. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(132,true),(134,false),(104,true),(123,true),(133,false),(130,false),(139,false)],
        [(120,false),(132,false),(134,false),(136,true),(155,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,true),(148,false),(141,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,true),(148,false),(141,false),(155,false),(106,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board also extends one of the listed colourings of some cells. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(132,true),(134,false),(104,true),(123,true),(133,true)],
        [(120,false),(132,true),(134,false),(104,true),(123,true),(133,false),(130,true)],
        [(120,false),(132,true),(134,false),(104,true),(123,true),(133,false),(130,false),(139,true)],
        [(120,false),(132,true),(134,false),(104,true),(123,false)],
        [(120,false),(132,true),(134,false),(104,false),(144,true)],
        [(120,false),(132,false),(134,false),(136,true),(155,false),(137,false),(122,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,true),(148,true),(131,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,true),(148,false),(141,false),(155,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,true),(148,false),(141,false),(155,false),(106,false),(169,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (132, true), (134, true), (115, false)], [(120, false), (132, true), (134, false), (104, false), (144, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (132, true), (134, true), (115, true)], [(120, false), (132, false), (134, false), (136, false), (144, true), (148, true), (131, false)], [(120, false), (132, false), (134, false), (136, false), (144, true), (148, false), (141, false), (155, false), (106, false), (169, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (132, true), (134, false), (104, true), (123, true), (133, false), (130, false), (139, false)], [(120, false), (132, false), (134, false), (136, true), (155, true)], [(120, false), (132, false), (134, false), (136, false), (144, true), (148, false), (141, true)], [(120, false), (132, false), (134, false), (136, false), (144, true), (148, false), (141, false), (155, false), (106, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (132, true), (134, false), (104, true), (123, true), (133, true)], [(120, false), (132, true), (134, false), (104, true), (123, true), (133, false), (130, true)], [(120, false), (132, true), (134, false), (104, true), (123, true), (133, false), (130, false), (139, true)], [(120, false), (132, true), (134, false), (104, true), (123, false)], [(120, false), (132, true), (134, false), (104, false), (144, true)], [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, true)], [(120, false), (132, false), (134, false), (136, false), (144, true), (148, true), (131, true)], [(120, false), (132, false), (134, false), (136, false), (144, true), (148, false), (141, false), (155, true)], [(120, false), (132, false), (134, false), (136, false), (144, true), (148, false), (141, false), (155, false), (106, false), (169, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF | hF) | hF) | hF
    · exact h1 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h2 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h3 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h4 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e132 : c 132 = true := hq (132, true) (by decide)
    cases e134 : c 134 with
    | true =>
      cases e115 : c 115 with
      | true =>
        exact go [(120, false), (132, true), (134, true), (115, true)] (by decide) (by simp [e120, e132, e134, e115])
      | false =>
        exact go [(120, false), (132, true), (134, true), (115, false)] (by decide) (by simp [e120, e132, e134, e115])
    | false =>
      cases e104 : c 104 with
      | true =>
        cases e123 : c 123 with
        | true =>
          cases e133 : c 133 with
          | true =>
            exact go [(120, false), (132, true), (134, false), (104, true), (123, true), (133, true)] (by decide) (by simp [e120, e132, e134, e104, e123, e133])
          | false =>
            cases e130 : c 130 with
            | true =>
              exact go [(120, false), (132, true), (134, false), (104, true), (123, true), (133, false), (130, true)] (by decide) (by simp [e120, e132, e134, e104, e123, e133, e130])
            | false =>
              cases e139 : c 139 with
              | true =>
                exact go [(120, false), (132, true), (134, false), (104, true), (123, true), (133, false), (130, false), (139, true)] (by decide) (by simp [e120, e132, e134, e104, e123, e133, e130, e139])
              | false =>
                exact go [(120, false), (132, true), (134, false), (104, true), (123, true), (133, false), (130, false), (139, false)] (by decide) (by simp [e120, e132, e134, e104, e123, e133, e130, e139])
        | false =>
          exact go [(120, false), (132, true), (134, false), (104, true), (123, false)] (by decide) (by simp [e120, e132, e134, e104, e123])
      | false =>
        cases e144 : c 144 with
        | true =>
          exact go [(120, false), (132, true), (134, false), (104, false), (144, true)] (by decide) (by simp [e120, e132, e134, e104, e144])
        | false =>
          exact go [(120, false), (132, true), (134, false), (104, false), (144, false)] (by decide) (by simp [e120, e132, e134, e104, e144])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e134 : c 134 = false := hq (134, false) (by decide)
    have e136 : c 136 = true := hq (136, true) (by decide)
    have e155 : c 155 = true := hq (155, true) (by decide)
    exact go [(120, false), (132, false), (134, false), (136, true), (155, true)] (by decide) (by simp [e120, e132, e134, e136, e155])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e134 : c 134 = false := hq (134, false) (by decide)
    have e136 : c 136 = true := hq (136, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e137 : c 137 = false := hq (137, false) (by decide)
    have e122 : c 122 = true := hq (122, true) (by decide)
    exact go [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, true)] (by decide) (by simp [e120, e132, e134, e136, e155, e137, e122])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e134 : c 134 = false := hq (134, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e144 : c 144 = true := hq (144, true) (by decide)
    cases e148 : c 148 with
    | true =>
      cases e131 : c 131 with
      | true =>
        exact go [(120, false), (132, false), (134, false), (136, false), (144, true), (148, true), (131, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e148, e131])
      | false =>
        exact go [(120, false), (132, false), (134, false), (136, false), (144, true), (148, true), (131, false)] (by decide) (by simp [e120, e132, e134, e136, e144, e148, e131])
    | false =>
      cases e141 : c 141 with
      | true =>
        exact go [(120, false), (132, false), (134, false), (136, false), (144, true), (148, false), (141, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e148, e141])
      | false =>
        cases e155 : c 155 with
        | true =>
          exact go [(120, false), (132, false), (134, false), (136, false), (144, true), (148, false), (141, false), (155, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e148, e141, e155])
        | false =>
          cases e106 : c 106 with
          | true =>
            exact go [(120, false), (132, false), (134, false), (136, false), (144, true), (148, false), (141, false), (155, false), (106, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e148, e141, e155, e106])
          | false =>
            cases e169 : c 169 with
            | true =>
              exact go [(120, false), (132, false), (134, false), (136, false), (144, true), (148, false), (141, false), (155, false), (106, false), (169, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e148, e141, e155, e106, e169])
            | false =>
              exact go [(120, false), (132, false), (134, false), (136, false), (144, true), (148, false), (141, false), (155, false), (106, false), (169, false)] (by decide) (by simp [e120, e132, e134, e136, e144, e148, e141, e155, e106, e169])

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
