import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 4 groups of cubes of a complete refutation tree (967549 leaves). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1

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
        [(120,false),(132,false),(134,false),(136,true),(155,false),(137,false),(122,false),(128,false)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,false),(139,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed colourings of some cells. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(132,true)],
        [(120,false),(132,false),(134,false),(136,true),(155,true)],
        [(120,false),(132,false),(134,false),(136,true),(155,false),(137,false),(122,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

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
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,false),(143,false),(139,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board also extends one of the listed colourings of some cells. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,true),(148,true)],
        [(120,true),(148,false),(92,true)],
        [(120,true),(148,false),(92,false),(84,true)],
        [(120,true),(148,false),(92,false),(84,false),(156,true)],
        [(120,true),(148,false),(92,false),(84,false),(156,false),(76,true)],
        [(120,true),(148,false),(92,false),(84,false),(156,false),(76,false),(164,true)],
        [(120,false),(132,false),(134,true)],
        [(120,false),(132,false),(134,false),(136,true),(155,false),(137,false),(122,false),(128,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 c hr hb p hm hl hrt hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (132, false), (134, false), (136, true), (155, false), (137, true)], [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (132, true)], [(120, false), (132, false), (134, false), (136, true), (155, true)], [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, true)], [(120, false), (132, false), (134, false), (136, false), (144, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, true), (148, false), (92, false), (84, false), (156, false), (76, false), (164, false)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, true), (148, true)], [(120, true), (148, false), (92, true)], [(120, true), (148, false), (92, false), (84, true)], [(120, true), (148, false), (92, false), (84, false), (156, true)], [(120, true), (148, false), (92, false), (84, false), (156, false), (76, true)], [(120, true), (148, false), (92, false), (84, false), (156, false), (76, false), (164, true)], [(120, false), (132, false), (134, true)], [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, true)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF | hF) | hF) | hF
    · exact h1 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h2 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h3 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h4 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
  cases e120 : c 120 with
  | true =>
    cases e148 : c 148 with
    | true =>
      exact go [(120, true), (148, true)] (by decide) (by simp [e120, e148])
    | false =>
      cases e92 : c 92 with
      | true =>
        exact go [(120, true), (148, false), (92, true)] (by decide) (by simp [e120, e148, e92])
      | false =>
        cases e84 : c 84 with
        | true =>
          exact go [(120, true), (148, false), (92, false), (84, true)] (by decide) (by simp [e120, e148, e92, e84])
        | false =>
          cases e156 : c 156 with
          | true =>
            exact go [(120, true), (148, false), (92, false), (84, false), (156, true)] (by decide) (by simp [e120, e148, e92, e84, e156])
          | false =>
            cases e76 : c 76 with
            | true =>
              exact go [(120, true), (148, false), (92, false), (84, false), (156, false), (76, true)] (by decide) (by simp [e120, e148, e92, e84, e156, e76])
            | false =>
              cases e164 : c 164 with
              | true =>
                exact go [(120, true), (148, false), (92, false), (84, false), (156, false), (76, false), (164, true)] (by decide) (by simp [e120, e148, e92, e84, e156, e76, e164])
              | false =>
                exact go [(120, true), (148, false), (92, false), (84, false), (156, false), (76, false), (164, false)] (by decide) (by simp [e120, e148, e92, e84, e156, e76, e164])
  | false =>
    cases e132 : c 132 with
    | true =>
      exact go [(120, false), (132, true)] (by decide) (by simp [e120, e132])
    | false =>
      cases e134 : c 134 with
      | true =>
        exact go [(120, false), (132, false), (134, true)] (by decide) (by simp [e120, e132, e134])
      | false =>
        cases e136 : c 136 with
        | true =>
          cases e155 : c 155 with
          | true =>
            exact go [(120, false), (132, false), (134, false), (136, true), (155, true)] (by decide) (by simp [e120, e132, e134, e136, e155])
          | false =>
            cases e137 : c 137 with
            | true =>
              exact go [(120, false), (132, false), (134, false), (136, true), (155, false), (137, true)] (by decide) (by simp [e120, e132, e134, e136, e155, e137])
            | false =>
              cases e122 : c 122 with
              | true =>
                exact go [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, true)] (by decide) (by simp [e120, e132, e134, e136, e155, e137, e122])
              | false =>
                cases e128 : c 128 with
                | true =>
                  exact go [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, true)] (by decide) (by simp [e120, e132, e134, e136, e155, e137, e122, e128])
                | false =>
                  exact go [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false)] (by decide) (by simp [e120, e132, e134, e136, e155, e137, e122, e128])
        | false =>
          cases e144 : c 144 with
          | true =>
            exact go [(120, false), (132, false), (134, false), (136, false), (144, true)] (by decide) (by simp [e120, e132, e134, e136, e144])
          | false =>
            cases e146 : c 146 with
            | true =>
              exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146])
            | false =>
              cases e143 : c 143 with
              | true =>
                exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143])
              | false =>
                cases e139 : c 139 with
                | true =>
                  exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139])
                | false =>
                  exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e143, e139])

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1
