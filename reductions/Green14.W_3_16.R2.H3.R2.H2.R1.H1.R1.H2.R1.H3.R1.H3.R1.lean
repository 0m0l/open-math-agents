import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 4 groups of cubes of a complete refutation tree (967549 leaves). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1

/-- Part 1: the board also extends one of the listed colourings of some cells. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,true),(139,true),(128,true),(138,false)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,true),(139,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed colourings of some cells. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,true),(139,true),(128,false),(148,true),(150,false)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,false),(139,true),(148,false),(156,false),(160,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board also extends one of the listed colourings of some cells. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,true),(148,false),(92,false),(84,false),(156,false),(76,false),(164,false)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,true),(139,true),(128,false),(148,false),(156,false),(164,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,false),(139,true),(148,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board also extends one of the listed colourings of some cells. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,true),(139,true),(128,true),(138,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,true),(139,true),(128,false),(148,true),(150,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,true),(139,true),(128,false),(148,false),(156,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,true),(139,true),(128,false),(148,false),(156,false),(164,false)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,false),(139,true),(148,false),(156,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,false),(139,true),(148,false),(156,false),(160,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, true), (138, false)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, false), (148, true), (150, false)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, true), (148, false), (156, false), (160, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, true), (148, false), (92, false), (84, false), (156, false), (76, false), (164, false)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, false), (148, false), (156, false), (164, true)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, true), (148, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, true), (138, true)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, false), (148, true), (150, true)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, false), (148, false), (156, true)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, false), (148, false), (156, false), (164, false)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, true), (148, false), (156, true)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, true), (148, false), (156, false), (160, true)]] : List (List (ℕ × Bool))) →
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
  · have e120 : c 120 = true := hq (120, true) (by decide)
    have e148 : c 148 = false := hq (148, false) (by decide)
    have e92 : c 92 = false := hq (92, false) (by decide)
    have e84 : c 84 = false := hq (84, false) (by decide)
    have e156 : c 156 = false := hq (156, false) (by decide)
    have e76 : c 76 = false := hq (76, false) (by decide)
    have e164 : c 164 = false := hq (164, false) (by decide)
    exact go [(120, true), (148, false), (92, false), (84, false), (156, false), (76, false), (164, false)] (by decide) (by simp [e120, e148, e92, e84, e156, e76, e164])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e134 : c 134 = false := hq (134, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e146 : c 146 = false := hq (146, false) (by decide)
    have e143 : c 143 = true := hq (143, true) (by decide)
    cases e139 : c 139 with
    | true =>
      cases e128 : c 128 with
      | true =>
        cases e138 : c 138 with
        | true =>
          exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, true), (138, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e128, e138])
        | false =>
          exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, true), (138, false)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e128, e138])
      | false =>
        cases e148 : c 148 with
        | true =>
          cases e150 : c 150 with
          | true =>
            exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, false), (148, true), (150, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e128, e148, e150])
          | false =>
            exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, false), (148, true), (150, false)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e128, e148, e150])
        | false =>
          cases e156 : c 156 with
          | true =>
            exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, false), (148, false), (156, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e128, e148, e156])
          | false =>
            cases e164 : c 164 with
            | true =>
              exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, false), (148, false), (156, false), (164, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e128, e148, e156, e164])
            | false =>
              exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, false), (148, false), (156, false), (164, false)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e128, e148, e156, e164])
    | false =>
      exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, false)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e134 : c 134 = false := hq (134, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e146 : c 146 = false := hq (146, false) (by decide)
    have e143 : c 143 = false := hq (143, false) (by decide)
    have e139 : c 139 = true := hq (139, true) (by decide)
    cases e148 : c 148 with
    | true =>
      exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, true), (148, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e148])
    | false =>
      cases e156 : c 156 with
      | true =>
        exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, true), (148, false), (156, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e148, e156])
      | false =>
        cases e160 : c 160 with
        | true =>
          exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, true), (148, false), (156, false), (160, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e148, e156, e160])
        | false =>
          exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, true), (148, false), (156, false), (160, false)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139, e148, e156, e160])

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
