import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! First blue central agreement at index two or one. Parts 1 to 3 cover index two (cells 111 and 126
have opposite colours) by groups of cubes of one refutation tree. Part 4 is the only word of index one. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1

/-- Index two, part 1: the board extends one of the listed colourings of some cells. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,true)],
      [(111,true),(120,false),(117,true)],
      [(111,false),(120,true)],
      [(111,false),(120,false),(116,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,false),(88,false),(80,true),(160,false),(184,true),(137,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Index two, part 2: the board extends one of the listed colourings of some cells. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,true),(102,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,false),(80,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,false),(88,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,false),(88,false),(80,true),(160,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,false),(88,false),(80,true),(160,false),(184,true),(137,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Index two, part 3: the board extends one of the listed colourings of some cells. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,false)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,false),(80,false)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,false),(88,false),(80,true),(160,false),(184,false)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,false),(144,false),(88,false),(80,false)],
      [(111,false),(120,false),(116,false),(124,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Index one: cell 110 red, cells 127, 111 and 126 blue. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(1, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 c hr hb p hm hl hrt hp
  have two (b0 : c 110 = true) (b1 : c 127 = false) (b2 : c 112 = false) (b3 : c 125 = false)
      (b4 : c 126 = !(c 111)) : False := by
    have go : ∀ F : List (ℕ × Bool), F ∈ ([[(111, true), (120, true)], [(111, true), (120, false), (117, true)], [(111, false), (120, true)], [(111, false), (120, false), (116, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, false)]] : List (List (ℕ × Bool))) ++
          ([[(111, false), (120, false), (116, false), (124, true), (102, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, true)]] : List (List (ℕ × Bool))) ++
          ([[(111, true), (120, false), (117, false)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, false)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, false)], [(111, false), (120, false), (116, false), (124, false)]] : List (List (ℕ × Bool))) →
        (∀ q ∈ F, c q.1 = q.2) → False := by
      intro F hF hq
      simp only [List.mem_append] at hF
      rcases hF with (hF | hF) | hF
      · exact h1 c hr hb b0 b1 b2 b3 b4 ⟨F, hF, hq⟩
      · exact h2 c hr hb b0 b1 b2 b3 b4 ⟨F, hF, hq⟩
      · exact h3 c hr hb b0 b1 b2 b3 b4 ⟨F, hF, hq⟩
    cases e111 : c 111 with
    | true =>
      cases e120 : c 120 with
      | true =>
        exact go [(111, true), (120, true)] (by decide) (by simp [e111, e120])
      | false =>
        cases e117 : c 117 with
        | true =>
          exact go [(111, true), (120, false), (117, true)] (by decide) (by simp [e111, e120, e117])
        | false =>
          exact go [(111, true), (120, false), (117, false)] (by decide) (by simp [e111, e120, e117])
    | false =>
      cases e120 : c 120 with
      | true =>
        exact go [(111, false), (120, true)] (by decide) (by simp [e111, e120])
      | false =>
        cases e116 : c 116 with
        | true =>
          exact go [(111, false), (120, false), (116, true)] (by decide) (by simp [e111, e120, e116])
        | false =>
          cases e124 : c 124 with
          | true =>
            cases e102 : c 102 with
            | true =>
              exact go [(111, false), (120, false), (116, false), (124, true), (102, true)] (by decide) (by simp [e111, e120, e116, e124, e102])
            | false =>
              cases e104 : c 104 with
              | true =>
                exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104])
              | false =>
                cases e136 : c 136 with
                | true =>
                  exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136])
                | false =>
                  cases e152 : c 152 with
                  | true =>
                    cases e108 : c 108 with
                    | true =>
                      exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108])
                    | false =>
                      cases e92 : c 92 with
                      | true =>
                        exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92])
                      | false =>
                        cases e88 : c 88 with
                        | true =>
                          exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88])
                        | false =>
                          cases e84 : c 84 with
                          | true =>
                            exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88, e84])
                          | false =>
                            cases e80 : c 80 with
                            | true =>
                              exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88, e84, e80])
                            | false =>
                              exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88, e84, e80])
                  | false =>
                    cases e144 : c 144 with
                    | true =>
                      exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144])
                    | false =>
                      cases e88 : c 88 with
                      | true =>
                        exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e88])
                      | false =>
                        cases e80 : c 80 with
                        | true =>
                          cases e160 : c 160 with
                          | true =>
                            exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e88, e80, e160])
                          | false =>
                            cases e184 : c 184 with
                            | true =>
                              cases e137 : c 137 with
                              | true =>
                                exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e88, e80, e160, e184, e137])
                              | false =>
                                exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, false)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e88, e80, e160, e184, e137])
                            | false =>
                              exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, false)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e88, e80, e160, e184])
                        | false =>
                          exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, false)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e144, e88, e80])
          | false =>
            exact go [(111, false), (120, false), (116, false), (124, false)] (by decide) (by simp [e111, e120, e116, e124])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · have e1 : c 111 = false := (hp 1 (by decide)).1
    have e2 : c 126 = true := (hp 1 (by decide)).2
    exact two (hp 0 (by decide)).1 (hp 0 (by decide)).2 hl hrt (by simp [e1, e2])
  · have e1 : c 111 = true := (hp 1 (by decide)).1
    have e2 : c 126 = false := (hp 1 (by decide)).2
    exact two (hp 0 (by decide)).1 (hp 0 (by decide)).2 hl hrt (by simp [e1, e2])
  · exact h4 c hr hb _ (by decide) hl hrt hp

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1
