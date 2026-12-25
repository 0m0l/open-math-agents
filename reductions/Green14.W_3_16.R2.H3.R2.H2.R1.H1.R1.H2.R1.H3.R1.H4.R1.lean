import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 4 groups of cubes of a complete refutation tree (967549 leaves). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1

/-- Part 1: the board also extends one of the listed colourings of some cells. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,true),(148,false),(92,false),(84,false),(156,false),(76,false),(164,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,true),(99,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed colourings of some cells. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,true),(148,false),(92,false),(84,false),(156,true)],
        [(120,false),(132,false),(134,true),(136,false),(148,false),(153,false),(103,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board also extends one of the listed colourings of some cells. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,true),(148,false),(92,true),(107,false),(105,false),(103,false)],
        [(120,false),(132,false),(134,true),(136,false),(148,true)],
        [(120,false),(132,false),(134,true),(136,false),(148,false),(153,true)],
        [(120,false),(132,false),(134,false),(136,false),(144,false),(146,true),(99,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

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
        [(120,true),(148,false),(92,true),(107,true)],
        [(120,true),(148,false),(92,true),(107,false),(105,true)],
        [(120,true),(148,false),(92,true),(107,false),(105,false),(103,true)],
        [(120,true),(148,false),(92,false),(84,true)],
        [(120,true),(148,false),(92,false),(84,false),(156,false),(76,true)],
        [(120,false),(132,false),(134,true),(136,true)],
        [(120,false),(132,false),(134,true),(136,false),(148,false),(153,false),(103,true)],
        [(120,false),(132,false),(134,false),(136,true),(155,false),(137,false),(122,false),(128,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, true), (148, false), (92, false), (84, false), (156, false), (76, false), (164, true)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, true), (99, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, true), (148, false), (92, false), (84, false), (156, true)], [(120, false), (132, false), (134, true), (136, false), (148, false), (153, false), (103, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, true), (148, false), (92, true), (107, false), (105, false), (103, false)], [(120, false), (132, false), (134, true), (136, false), (148, true)], [(120, false), (132, false), (134, true), (136, false), (148, false), (153, true)], [(120, false), (132, false), (134, false), (136, false), (144, false), (146, true), (99, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, true), (148, true)], [(120, true), (148, false), (92, true), (107, true)], [(120, true), (148, false), (92, true), (107, false), (105, true)], [(120, true), (148, false), (92, true), (107, false), (105, false), (103, true)], [(120, true), (148, false), (92, false), (84, true)], [(120, true), (148, false), (92, false), (84, false), (156, false), (76, true)], [(120, false), (132, false), (134, true), (136, true)], [(120, false), (132, false), (134, true), (136, false), (148, false), (153, false), (103, true)], [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, true)]] : List (List (ℕ × Bool))) →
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
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e120 : c 120 = true := hq (120, true) (by decide)
    have e148 : c 148 = true := hq (148, true) (by decide)
    exact go [(120, true), (148, true)] (by decide) (by simp [e120, e148])
  · have e120 : c 120 = true := hq (120, true) (by decide)
    have e148 : c 148 = false := hq (148, false) (by decide)
    have e92 : c 92 = true := hq (92, true) (by decide)
    cases e107 : c 107 with
    | true =>
      exact go [(120, true), (148, false), (92, true), (107, true)] (by decide) (by simp [e120, e148, e92, e107])
    | false =>
      cases e105 : c 105 with
      | true =>
        exact go [(120, true), (148, false), (92, true), (107, false), (105, true)] (by decide) (by simp [e120, e148, e92, e107, e105])
      | false =>
        cases e103 : c 103 with
        | true =>
          exact go [(120, true), (148, false), (92, true), (107, false), (105, false), (103, true)] (by decide) (by simp [e120, e148, e92, e107, e105, e103])
        | false =>
          exact go [(120, true), (148, false), (92, true), (107, false), (105, false), (103, false)] (by decide) (by simp [e120, e148, e92, e107, e105, e103])
  · have e120 : c 120 = true := hq (120, true) (by decide)
    have e148 : c 148 = false := hq (148, false) (by decide)
    have e92 : c 92 = false := hq (92, false) (by decide)
    have e84 : c 84 = true := hq (84, true) (by decide)
    exact go [(120, true), (148, false), (92, false), (84, true)] (by decide) (by simp [e120, e148, e92, e84])
  · have e120 : c 120 = true := hq (120, true) (by decide)
    have e148 : c 148 = false := hq (148, false) (by decide)
    have e92 : c 92 = false := hq (92, false) (by decide)
    have e84 : c 84 = false := hq (84, false) (by decide)
    have e156 : c 156 = true := hq (156, true) (by decide)
    exact go [(120, true), (148, false), (92, false), (84, false), (156, true)] (by decide) (by simp [e120, e148, e92, e84, e156])
  · have e120 : c 120 = true := hq (120, true) (by decide)
    have e148 : c 148 = false := hq (148, false) (by decide)
    have e92 : c 92 = false := hq (92, false) (by decide)
    have e84 : c 84 = false := hq (84, false) (by decide)
    have e156 : c 156 = false := hq (156, false) (by decide)
    have e76 : c 76 = true := hq (76, true) (by decide)
    exact go [(120, true), (148, false), (92, false), (84, false), (156, false), (76, true)] (by decide) (by simp [e120, e148, e92, e84, e156, e76])
  · have e120 : c 120 = true := hq (120, true) (by decide)
    have e148 : c 148 = false := hq (148, false) (by decide)
    have e92 : c 92 = false := hq (92, false) (by decide)
    have e84 : c 84 = false := hq (84, false) (by decide)
    have e156 : c 156 = false := hq (156, false) (by decide)
    have e76 : c 76 = false := hq (76, false) (by decide)
    have e164 : c 164 = true := hq (164, true) (by decide)
    exact go [(120, true), (148, false), (92, false), (84, false), (156, false), (76, false), (164, true)] (by decide) (by simp [e120, e148, e92, e84, e156, e76, e164])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e134 : c 134 = true := hq (134, true) (by decide)
    cases e136 : c 136 with
    | true =>
      exact go [(120, false), (132, false), (134, true), (136, true)] (by decide) (by simp [e120, e132, e134, e136])
    | false =>
      cases e148 : c 148 with
      | true =>
        exact go [(120, false), (132, false), (134, true), (136, false), (148, true)] (by decide) (by simp [e120, e132, e134, e136, e148])
      | false =>
        cases e153 : c 153 with
        | true =>
          exact go [(120, false), (132, false), (134, true), (136, false), (148, false), (153, true)] (by decide) (by simp [e120, e132, e134, e136, e148, e153])
        | false =>
          cases e103 : c 103 with
          | true =>
            exact go [(120, false), (132, false), (134, true), (136, false), (148, false), (153, false), (103, true)] (by decide) (by simp [e120, e132, e134, e136, e148, e153, e103])
          | false =>
            exact go [(120, false), (132, false), (134, true), (136, false), (148, false), (153, false), (103, false)] (by decide) (by simp [e120, e132, e134, e136, e148, e153, e103])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e134 : c 134 = false := hq (134, false) (by decide)
    have e136 : c 136 = true := hq (136, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e137 : c 137 = false := hq (137, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e128 : c 128 = true := hq (128, true) (by decide)
    exact go [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, true)] (by decide) (by simp [e120, e132, e134, e136, e155, e137, e122, e128])
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e134 : c 134 = false := hq (134, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e146 : c 146 = true := hq (146, true) (by decide)
    cases e99 : c 99 with
    | true =>
      exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, true), (99, true)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e99])
    | false =>
      exact go [(120, false), (132, false), (134, false), (136, false), (144, false), (146, true), (99, false)] (by decide) (by simp [e120, e132, e134, e136, e144, e146, e99])

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
