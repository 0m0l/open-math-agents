import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the oriented centre with first agreement at index two into 4 groups of cubes of one
refutation tree. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1

/-- Part 1: the board extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,true),(118,true),(96,true),(97,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,true),(118,true),(96,true),(97,false),(132,false),(137,false)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,false),(121,false),(122,true)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,true),(118,true),(96,true),(97,false),(132,true)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,true),(118,true),(96,false),(144,false),(132,true)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,true),(118,true),(96,false),(144,false),(132,false),(90,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,true),(118,true),(96,true),(97,false),(132,false),(137,true)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,true),(118,true),(96,false),(144,false),(132,false),(90,true)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,true),(118,false)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,false),(80,false),(76,false),(72,true),(90,false),(82,true),(97,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 c hr hb b0 b1 b2 b3 b4 hc
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, true)], [(111, false), (120, false), (116, false), (124, false), (130, true)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, false), (132, false), (137, false)], [(111, false), (120, false), (116, false), (124, false), (130, false), (106, true)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, false), (117, false), (121, false), (122, true)], [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, false), (132, true)], [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, false), (144, false), (132, true)], [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, false), (144, false), (132, false), (90, false)]] : List (List (ℕ × Bool))) ++
        ([[(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, false), (132, false), (137, true)], [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, false), (144, false), (132, false), (90, true)], [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, false)], [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, true), (90, false), (82, true), (97, true)]] : List (List (ℕ × Bool))) →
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
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e111 : c 111 = true := hq (111, true) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e117 : c 117 = false := hq (117, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e122 : c 122 = true := hq (122, true) (by decide)
    exact go [(111, true), (120, false), (117, false), (121, false), (122, true)] (by decide) (by simp [e111, e120, e117, e121, e122])
  · have e111 : c 111 = true := hq (111, true) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e117 : c 117 = false := hq (117, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e128 : c 128 = true := hq (128, true) (by decide)
    have e118 : c 118 = true := hq (118, true) (by decide)
    have e96 : c 96 = true := hq (96, true) (by decide)
    cases e97 : c 97 with
    | true =>
      exact go [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, true)] (by decide) (by simp [e111, e120, e117, e121, e122, e128, e118, e96, e97])
    | false =>
      cases e132 : c 132 with
      | true =>
        exact go [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, false), (132, true)] (by decide) (by simp [e111, e120, e117, e121, e122, e128, e118, e96, e97, e132])
      | false =>
        cases e137 : c 137 with
        | true =>
          exact go [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, false), (132, false), (137, true)] (by decide) (by simp [e111, e120, e117, e121, e122, e128, e118, e96, e97, e132, e137])
        | false =>
          exact go [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, false), (132, false), (137, false)] (by decide) (by simp [e111, e120, e117, e121, e122, e128, e118, e96, e97, e132, e137])
  · have e111 : c 111 = true := hq (111, true) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e117 : c 117 = false := hq (117, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e128 : c 128 = true := hq (128, true) (by decide)
    have e118 : c 118 = true := hq (118, true) (by decide)
    have e96 : c 96 = false := hq (96, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    cases e132 : c 132 with
    | true =>
      exact go [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, false), (144, false), (132, true)] (by decide) (by simp [e111, e120, e117, e121, e122, e128, e118, e96, e144, e132])
    | false =>
      cases e90 : c 90 with
      | true =>
        exact go [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, false), (144, false), (132, false), (90, true)] (by decide) (by simp [e111, e120, e117, e121, e122, e128, e118, e96, e144, e132, e90])
      | false =>
        exact go [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, false), (144, false), (132, false), (90, false)] (by decide) (by simp [e111, e120, e117, e121, e122, e128, e118, e96, e144, e132, e90])
  · have e111 : c 111 = true := hq (111, true) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e117 : c 117 = false := hq (117, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e128 : c 128 = true := hq (128, true) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    exact go [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, false)] (by decide) (by simp [e111, e120, e117, e121, e122, e128, e118])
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
    have e72 : c 72 = true := hq (72, true) (by decide)
    have e90 : c 90 = false := hq (90, false) (by decide)
    have e82 : c 82 = true := hq (82, true) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, true), (90, false), (82, true), (97, true)] (by decide) (by simp [e111, e120, e116, e124, e102, e104, e136, e152, e108, e92, e88, e84, e80, e76, e72, e90, e82, e97])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e130 : c 130 = true := hq (130, true) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, false), (130, true)] (by decide) (by simp [e111, e120, e116, e124, e130])
  · have e111 : c 111 = false := hq (111, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e106 : c 106 = true := hq (106, true) (by decide)
    exact go [(111, false), (120, false), (116, false), (124, false), (130, false), (106, true)] (by decide) (by simp [e111, e120, e116, e124, e130, e106])

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
