import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @GusEllerm

/-! Split H4 into 4 balanced groups of cubes (splitting cube 0 along 172, 170, 168, 166, 160, 156). -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,true),(136,false),(116,false),(108,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,true),(136,false),(116,false),(108,false),(104,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,false),(96,false),(108,false),(117,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,false),(96,false),(108,false),(117,false),(99,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,false),(96,false),(108,false),(117,false),(99,false),(102,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,true),(172,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,true),(172,false),(170,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,true),(172,false),(170,false),(168,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,true),(172,false),(170,false),(168,false),(166,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,true),(172,false),(170,false),(168,false),(166,false),(160,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,true),(172,false),(170,false),(168,false),(166,false),(160,false),(156,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,true),(172,false),(170,false),(168,false),(166,false),(160,false),(156,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e128 : c 128 = false := hq (128, false) (by decide)
    have e132 : c 132 = false := hq (132, false) (by decide)
    have e123 : c 123 = true := hq (123, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e134 : c 134 = false := hq (134, false) (by decide)
    have e118 : c 118 = true := hq (118, true) (by decide)
    cases e172 : c 172 with
    | true =>
      exact h2 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,true),(172,true)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134, e118, e172]⟩
    | false =>
      cases e170 : c 170 with
      | true =>
        exact h2 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,true),(172,false),(170,true)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134, e118, e172, e170]⟩
      | false =>
        cases e168 : c 168 with
        | true =>
          exact h2 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,true),(172,false),(170,false),(168,true)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134, e118, e172, e170, e168]⟩
        | false =>
          cases e166 : c 166 with
          | true =>
            exact h3 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,true),(172,false),(170,false),(168,false),(166,true)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134, e118, e172, e170, e168, e166]⟩
          | false =>
            cases e160 : c 160 with
            | true =>
              exact h3 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,true),(172,false),(170,false),(168,false),(166,false),(160,true)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134, e118, e172, e170, e168, e166, e160]⟩
            | false =>
              cases e156 : c 156 with
              | true =>
                exact h3 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,true),(172,false),(170,false),(168,false),(166,false),(160,false),(156,true)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134, e118, e172, e170, e168, e166, e160, e156]⟩
              | false =>
                exact h4 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,true),(172,false),(170,false),(168,false),(166,false),(160,false),(156,false)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134, e118, e172, e170, e168, e166, e160, e156]⟩
  · exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,true),(136,false),(116,false),(108,true)], by decide, hq⟩
  · exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,true),(136,false),(116,false),(108,false),(104,true)], by decide, hq⟩
  · exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,false),(96,false),(108,false),(117,true)], by decide, hq⟩
  · exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,false),(96,false),(108,false),(117,false),(99,true)], by decide, hq⟩
  · exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,false),(96,false),(108,false),(117,false),(99,false),(102,true)], by decide, hq⟩

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
