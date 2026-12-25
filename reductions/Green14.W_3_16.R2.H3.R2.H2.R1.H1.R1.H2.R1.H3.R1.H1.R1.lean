import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 4 groups of cubes of a complete refutation tree (967549 leaves). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

/-- Part 1: the board also extends one of the listed colourings of some cells. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(132,false),(134,false),(136,true),(155,false),(137,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,false),(139,false),(137,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,false),(139,false),(137,false),(135,true),(152,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed colourings of some cells. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(132,false),(134,false),(136,true),(155,false),(137,false),(122,false),(128,false),(143,false),(149,true),(133,false),(138,false),(93,false)],
        [(120,false),(132,false),(134,false),(136,true),(155,false),(137,false),(122,false),(128,false),(143,false),(149,false)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,false),(139,false),(137,false),(135,false),(141,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board also extends one of the listed colourings of some cells. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(132,false),(134,false),(136,true),(155,false),(137,false),(122,false),(128,false),(143,false),(149,true),(133,false),(138,false),(93,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,false),(139,false),(137,false),(135,true),(152,false),(138,false),(150,false)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,false),(139,false),(137,false),(135,false),(141,false),(138,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board also extends one of the listed colourings of some cells. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(132,false),(134,false),(136,true),(155,false),(137,false),(122,false),(128,false),(143,true)],
        [(120,false),(132,false),(134,false),(136,true),(155,false),(137,false),(122,false),(128,false),(143,false),(149,true),(133,true)],
        [(120,false),(132,false),(134,false),(136,true),(155,false),(137,false),(122,false),(128,false),(143,false),(149,true),(133,false),(138,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,false),(139,false),(137,false),(135,true),(152,false),(138,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,false),(139,false),(137,false),(135,true),(152,false),(138,false),(150,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,false),(139,false),(137,false),(135,false),(141,false),(138,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (132, false), (134, false), (136, true), (155, false), (137, true)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, true)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, true), (152, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, false), (149, true), (133, false), (138, false), (93, false)], [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, false), (149, false)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, false), (141, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, false), (149, true), (133, false), (138, false), (93, true)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, true), (152, false), (138, false), (150, false)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, false), (141, false), (138, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, true)], [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, false), (149, true), (133, true)], [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, false), (149, true), (133, false), (138, true)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, true), (152, false), (138, true)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, true), (152, false), (138, false), (150, true)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, false), (141, false), (138, true)]] : List (List (ℕ × Bool))) →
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
  rcases hF with rfl | rfl | rfl
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e134 : c 134 = false := hq (134, false) (by decide)
    have e136 : c 136 = true := hq (136, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e137 : c 137 = true := hq (137, true) (by decide)
    exact go [(120, false), (132, false), (134, false), (136, true), (155, false), (137, true)] (by decide) (by simp [e120, e132, e134, e136, e155, e137])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e134 : c 134 = false := hq (134, false) (by decide)
    have e136 : c 136 = true := hq (136, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e137 : c 137 = false := hq (137, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e128 : c 128 = false := hq (128, false) (by decide)
    cases e143 : c 143 with
    | true =>
      exact go [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, true)] (by decide) (by simp [e120, e132, e134, e136, e155, e137, e122, e128, e143])
    | false =>
      cases e149 : c 149 with
      | true =>
        cases e133 : c 133 with
        | true =>
          exact go [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, false), (149, true), (133, true)] (by decide) (by simp [e120, e132, e134, e136, e155, e137, e122, e128, e143, e149, e133])
        | false =>
          cases e138 : c 138 with
          | true =>
            exact go [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, false), (149, true), (133, false), (138, true)] (by decide) (by simp [e120, e132, e134, e136, e155, e137, e122, e128, e143, e149, e133, e138])
          | false =>
            cases e93 : c 93 with
            | true =>
              exact go [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, false), (149, true), (133, false), (138, false), (93, true)] (by decide) (by simp [e120, e132, e134, e136, e155, e137, e122, e128, e143, e149, e133, e138, e93])
            | false =>
              exact go [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, false), (149, true), (133, false), (138, false), (93, false)] (by decide) (by simp [e120, e132, e134, e136, e155, e137, e122, e128, e143, e149, e133, e138, e93])
      | false =>
        exact go [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, false), (149, false)] (by decide) (by simp [e120, e132, e134, e136, e155, e137, e122, e128, e143, e149])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e134 : c 134 = false := hq (134, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e146 : c 146 = false := hq (146, false) (by decide)
    have e143 : c 143 = false := hq (143, false) (by decide)
    have e139 : c 139 = false := hq (139, false) (by decide)
    cases e137 : c 137 with
    | true =>
      exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e137])
    | false =>
      cases e135 : c 135 with
      | true =>
        cases e152 : c 152 with
        | true =>
          exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, true), (152, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e137, e135, e152])
        | false =>
          cases e138 : c 138 with
          | true =>
            exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, true), (152, false), (138, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e137, e135, e152, e138])
          | false =>
            cases e150 : c 150 with
            | true =>
              exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, true), (152, false), (138, false), (150, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e137, e135, e152, e138, e150])
            | false =>
              exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, true), (152, false), (138, false), (150, false)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e137, e135, e152, e138, e150])
      | false =>
        cases e141 : c 141 with
        | true =>
          exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, false), (141, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e137, e135, e141])
        | false =>
          cases e138 : c 138 with
          | true =>
            exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, false), (141, false), (138, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e137, e135, e141, e138])
          | false =>
            exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, false), (141, false), (138, false)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e137, e135, e141, e138])

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
