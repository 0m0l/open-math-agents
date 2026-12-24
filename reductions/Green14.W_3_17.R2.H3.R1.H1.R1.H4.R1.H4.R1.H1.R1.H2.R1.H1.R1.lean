import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-!
Splits `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1` into 4 groups of cubes of the complete `k = 4` blue refutation tree
so each group's kernel-checked `reject4` certificate stays strictly under the 512 KiB proof limit.
-/

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1

/-- Blue first agreement at `k = 4` on group 1 (2 prescribed partial colourings). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false)],
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on group 2 (3 prescribed partial colourings). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true)],
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on group 3 (2 prescribed partial colourings). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, true)],
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on group 4 (1 prescribed partial colourings). -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false)], [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, true)], [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true)], [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, true)], [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, false)]] : List (List (ℕ × Bool))) →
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
  rcases hF with rfl | rfl | rfl
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e142 : c 142 = true := hq (142, true) (by decide)
    have e180 : c 180 = false := hq (180, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e174 : c 174 = true := hq (174, true) (by decide)
    have e160 : c 160 = false := hq (160, false) (by decide)
    have e159 : c 159 = false := hq (159, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, false)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e144, e174, e160, e159, e157])
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e142 : c 142 = true := hq (142, true) (by decide)
    have e180 : c 180 = false := hq (180, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e174 : c 174 = false := hq (174, false) (by decide)
    exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, false)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e144, e174])
  · have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    have e126 : c 126 = false := hq (126, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    cases e123 : c 123 with
    | true =>
      exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123])
    | false =>
      cases e153 : c 153 with
      | true =>
        exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153])
      | false =>
        cases e117 : c 117 with
        | true =>
          exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117])
        | false =>
          cases e105 : c 105 with
          | true =>
            exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e105])
          | false =>
            cases e99 : c 99 with
            | true =>
              exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, true)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e105, e99])
            | false =>
              exact go [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false)] (by decide) (by simp [e129, e130, e131, e135, e126, e144, e123, e153, e117, e105, e99])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
