import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-!
Splits `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H3` into 4 groups of cubes of the complete `k = 4` blue refutation tree
so each group's kernel-checked `reject4` certificate stays strictly under the 512 KiB proof limit.
-/

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1

/-- Blue first agreement at `k = 4` on group 1 (1 prescribed partial colourings). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on group 2 (2 prescribed partial colourings). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on group 3 (3 prescribed partial colourings). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, false), (131, true), (135, false), (126, true), (180, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, true)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on group 4 (2 prescribed partial colourings). -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, true)],
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, false), (131, true), (135, false), (126, true), (180, true)], [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, true)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, true)], [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with (((hF1 | hF2) | hF3) | hF4)
    · exact h1 c hl hr h0 ⟨F, hF1, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF2, hq⟩ hne hav
    · exact h3 c hl hr h0 ⟨F, hF3, hq⟩ hne hav
    · exact h4 c hl hr h0 ⟨F, hF4, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = true := hq (130, true) (by decide)
    have e131 : c 131 = false := hq (131, false) (by decide)
    have e156 : c 156 = false := hq (156, false) (by decide)
    have e154 : c 154 = false := hq (154, false) (by decide)
    have e152 : c 152 = false := hq (152, false) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e158 : c 158 = false := hq (158, false) (by decide)
    have e160 : c 160 = true := hq (160, true) (by decide)
    cases e120 : c 120 with
    | true =>
      exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160, e120])
    | false =>
      cases e84 : c 84 with
      | true =>
        exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160, e120, e84])
      | false =>
        cases e78 : c 78 with
        | true =>
          exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, true)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160, e120, e84, e78])
        | false =>
          exact go [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false)] (by decide) (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160, e120, e84, e78])
  · have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    have e126 : c 126 = true := hq (126, true) (by decide)
    cases e180 : c 180 with
    | true =>
      exact go [(129, false), (130, false), (131, true), (135, false), (126, true), (180, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e180])
    | false =>
      cases e200 : c 200 with
      | true =>
        exact go [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e180, e200])
      | false =>
        cases e190 : c 190 with
        | true =>
          exact go [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e180, e200, e190])
        | false =>
          exact go [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false)] (by decide) (by simp [e129, e130, e131, e135, e126, e180, e200, e190])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
