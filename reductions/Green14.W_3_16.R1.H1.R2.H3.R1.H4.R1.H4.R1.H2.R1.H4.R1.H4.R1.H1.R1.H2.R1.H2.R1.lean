import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,true),(172,false),(76,false),(160,false),(148,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,true),(172,false),(76,false),(160,false),(148,false),(162,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,true),(172,false),(76,false),(160,false),(148,false),(162,false),(158,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,true),(172,false),(76,false),(160,false),(148,false),(162,false),(158,false),(156,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,true),(172,false),(76,false),(160,false),(148,false),(162,false),(158,false),(156,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have e120 : c 120 = false := hq (120, false) (by decide)
  have e122 : c 122 = false := hq (122, false) (by decide)
  have e114 : c 114 = false := hq (114, false) (by decide)
  have e124 : c 124 = false := hq (124, false) (by decide)
  have e128 : c 128 = false := hq (128, false) (by decide)
  have e132 : c 132 = false := hq (132, false) (by decide)
  have e123 : c 123 = true := hq (123, true) (by decide)
  have e130 : c 130 = true := hq (130, true) (by decide)
  have e172 : c 172 = false := hq (172, false) (by decide)
  have e76 : c 76 = false := hq (76, false) (by decide)
  have e160 : c 160 = false := hq (160, false) (by decide)
  cases e148 : c 148 with
  | true => exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,true),(172,false),(76,false),(160,false),(148,true)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e172, e76, e160, e148]⟩
  | false =>
    cases e162 : c 162 with
    | true => exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,true),(172,false),(76,false),(160,false),(148,false),(162,true)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e172, e76, e160, e148, e162]⟩
    | false =>
      cases e158 : c 158 with
      | true => exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,true),(172,false),(76,false),(160,false),(148,false),(162,false),(158,true)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e172, e76, e160, e148, e162, e158]⟩
      | false =>
        cases e156 : c 156 with
        | true => exact h2 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,true),(172,false),(76,false),(160,false),(148,false),(162,false),(158,false),(156,true)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e172, e76, e160, e148, e162, e158, e156]⟩
        | false => exact h3 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,true),(172,false),(76,false),(160,false),(148,false),(162,false),(158,false),(156,false)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e172, e76, e160, e148, e162, e158, e156]⟩

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
