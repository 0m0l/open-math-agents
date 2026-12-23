import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the oriented centre with first agreement at index two into 4 groups of cubes of one
refutation tree. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,false),(80,false),(76,false),(72,false),(64,false),(98,false)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,false),(145,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,false),(80,false),(76,false),(72,false),(64,false),(98,true),(82,false)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,false),(145,false),(121,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,false),(145,false),(121,false),(115,true),(148,false),(139,false),(157,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,false),(145,false),(121,false),(115,true),(148,false),(139,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,false),(145,false),(121,false),(115,true),(148,false),(139,false),(157,true),(129,false),(117,false),(109,false),(97,false)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,false),(145,false),(121,false),(115,false),(139,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,false),(80,false),(76,false),(72,false),(64,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,false),(80,false),(76,false),(72,false),(64,false),(98,true),(82,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,false),(145,false),(121,false),(115,true),(148,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,false),(145,false),(121,false),(115,true),(148,false),(139,false),(157,true),(129,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,false),(145,false),(121,false),(115,true),(148,false),(139,false),(157,true),(129,false),(117,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,false),(145,false),(121,false),(115,true),(148,false),(139,false),(157,true),(129,false),(117,false),(109,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,false),(145,false),(121,false),(115,true),(148,false),(139,false),(157,true),(129,false),(117,false),(109,false),(97,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,false),(145,false),(121,false),(115,false),(139,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 c hr hb b0 b1 b2 b3 b4 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, false), (64, false), (98, false)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, true)]] : List (List (ℕ × Bool))) ++
        ([[(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, false), (64, false), (98, true), (82, false)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, false), (157, false)]] : List (List (ℕ × Bool))) ++
        ([[(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, false), (157, true), (129, false), (117, false), (109, false), (97, false)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, false), (139, true)]] : List (List (ℕ × Bool))) ++
        ([[(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, false), (64, true)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, false), (64, false), (98, true), (82, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, false), (157, true), (129, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, false), (157, true), (129, false), (117, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, false), (157, true), (129, false), (117, false), (109, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, false), (157, true), (129, false), (117, false), (109, false), (97, true)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, false), (139, false)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF | hF) | hF) | hF
    · exact h1 c hr hb b0 b1 b2 b3 b4 ⟨F, hF, hq⟩
    · exact h2 c hr hb b0 b1 b2 b3 b4 ⟨F, hF, hq⟩
    · exact h3 c hr hb b0 b1 b2 b3 b4 ⟨F, hF, hq⟩
    · exact h4 c hr hb b0 b1 b2 b3 b4 ⟨F, hF, hq⟩
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e104 : c 104 = false := hq (104, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e152 : c 152 = true := hq (152, true) (by decide)
    have e108 : c 108 = false := hq (108, false) (by decide)
    have e92 : c 92 = false := hq (92, false) (by decide)
    have e88 : c 88 = false := hq (88, false) (by decide)
    have e84 : c 84 = false := hq (84, false) (by decide)
    have e80 : c 80 = false := hq (80, false) (by decide)
    have e76 : c 76 = false := hq (76, false) (by decide)
    have e72 : c 72 = false := hq (72, false) (by decide)
    cases e64 : c 64 with
    | true =>
      exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, false), (64, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88, e84, e80, e76, e72, e64])
    | false =>
      cases e98 : c 98 with
      | true =>
        cases e82 : c 82 with
        | true =>
          exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, false), (64, false), (98, true), (82, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88, e84, e80, e76, e72, e64, e98, e82])
        | false =>
          exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, false), (64, false), (98, true), (82, false)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88, e84, e80, e76, e72, e64, e98, e82])
      | false =>
        exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, false), (64, false), (98, false)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88, e84, e80, e76, e72, e64, e98])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e106 : c 106 = false := hq (106, false) (by decide)
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e100 : c 100 = true := hq (100, true) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    cases e145 : c 145 with
    | true =>
      exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e133, e145])
    | false =>
      cases e121 : c 121 with
      | true =>
        exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e133, e145, e121])
      | false =>
        cases e115 : c 115 with
        | true =>
          cases e148 : c 148 with
          | true =>
            exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e133, e145, e121, e115, e148])
          | false =>
            cases e139 : c 139 with
            | true =>
              exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e133, e145, e121, e115, e148, e139])
            | false =>
              cases e157 : c 157 with
              | true =>
                cases e129 : c 129 with
                | true =>
                  exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, false), (157, true), (129, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e133, e145, e121, e115, e148, e139, e157, e129])
                | false =>
                  cases e117 : c 117 with
                  | true =>
                    exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, false), (157, true), (129, false), (117, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e133, e145, e121, e115, e148, e139, e157, e129, e117])
                  | false =>
                    cases e109 : c 109 with
                    | true =>
                      exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, false), (157, true), (129, false), (117, false), (109, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e133, e145, e121, e115, e148, e139, e157, e129, e117, e109])
                    | false =>
                      cases e97 : c 97 with
                      | true =>
                        exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, false), (157, true), (129, false), (117, false), (109, false), (97, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e133, e145, e121, e115, e148, e139, e157, e129, e117, e109, e97])
                      | false =>
                        exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, false), (157, true), (129, false), (117, false), (109, false), (97, false)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e133, e145, e121, e115, e148, e139, e157, e129, e117, e109, e97])
              | false =>
                exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, false), (157, false)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e133, e145, e121, e115, e148, e139, e157])
        | false =>
          cases e139 : c 139 with
          | true =>
            exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, false), (139, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e133, e145, e121, e115, e139])
          | false =>
            exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, false), (139, false)] (by decide) (by simp [e111, e120, e116, e124, e130, e106, e136, e100, e133, e145, e121, e115, e139])

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
