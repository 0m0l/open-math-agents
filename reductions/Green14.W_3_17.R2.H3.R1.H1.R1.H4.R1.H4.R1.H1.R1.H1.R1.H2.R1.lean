import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-!
Splits `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H1.R1.H2` into 3 groups of cubes of the complete `k = 4` blue refutation tree
so each group's kernel-checked `reject4` certificate stays strictly under the 512 KiB proof limit.
-/

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-- Blue first agreement at `k = 4` on group 1 (2 prescribed partial colourings). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, true), (162, true), (180, false), (160, false), (170, false), (105, false), (185, false), (200, false)],
      [(129, true), (130, false), (131, true), (162, true), (180, false), (160, false), (170, false), (105, false), (185, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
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
      [(129, true), (130, false), (131, true), (162, true), (180, true)],
      [(129, true), (130, false), (131, true), (162, true), (180, false), (160, false), (170, true)],
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on group 3 (4 prescribed partial colourings). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, true), (162, true), (180, false), (160, false), (170, false), (105, false), (185, false), (200, true)],
      [(129, true), (130, false), (131, true), (162, true), (180, false), (160, false), (170, false), (105, true)],
      [(129, true), (130, false), (131, true), (162, true), (180, false), (160, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, true), (130, false), (131, true), (162, true), (180, false), (160, false), (170, false), (105, false), (185, false), (200, false)], [(129, true), (130, false), (131, true), (162, true), (180, false), (160, false), (170, false), (105, false), (185, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, false), (131, true), (162, true), (180, true)], [(129, true), (130, false), (131, true), (162, true), (180, false), (160, false), (170, true)], [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, false), (131, true), (162, true), (180, false), (160, false), (170, false), (105, false), (185, false), (200, true)], [(129, true), (130, false), (131, true), (162, true), (180, false), (160, false), (170, false), (105, true)], [(129, true), (130, false), (131, true), (162, true), (180, false), (160, true)], [(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF1 | hF2) | hF3)
    · exact h1 c hl hr h0 ⟨F, hF1, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF2, hq⟩ hne hav
    · exact h3 c hl hr h0 ⟨F, hF3, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = true := hq (162, true) (by decide)
    cases e180 : c 180 with
    | true =>
      exact go [(129, true), (130, false), (131, true), (162, true), (180, true)] (by decide) (by simp [e129, e130, e131, e162, e180])
    | false =>
      cases e160 : c 160 with
      | true =>
        exact go [(129, true), (130, false), (131, true), (162, true), (180, false), (160, true)] (by decide) (by simp [e129, e130, e131, e162, e180, e160])
      | false =>
        cases e170 : c 170 with
        | true =>
          exact go [(129, true), (130, false), (131, true), (162, true), (180, false), (160, false), (170, true)] (by decide) (by simp [e129, e130, e131, e162, e180, e160, e170])
        | false =>
          cases e105 : c 105 with
          | true =>
            exact go [(129, true), (130, false), (131, true), (162, true), (180, false), (160, false), (170, false), (105, true)] (by decide) (by simp [e129, e130, e131, e162, e180, e160, e170, e105])
          | false =>
            cases e185 : c 185 with
            | true =>
              exact go [(129, true), (130, false), (131, true), (162, true), (180, false), (160, false), (170, false), (105, false), (185, true)] (by decide) (by simp [e129, e130, e131, e162, e180, e160, e170, e105, e185])
            | false =>
              cases e200 : c 200 with
              | true =>
                exact go [(129, true), (130, false), (131, true), (162, true), (180, false), (160, false), (170, false), (105, false), (185, false), (200, true)] (by decide) (by simp [e129, e130, e131, e162, e180, e160, e170, e105, e185, e200])
              | false =>
                exact go [(129, true), (130, false), (131, true), (162, true), (180, false), (160, false), (170, false), (105, false), (185, false), (200, false)] (by decide) (by simp [e129, e130, e131, e162, e180, e160, e170, e105, e185, e200])
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e142 : c 142 = true := hq (142, true) (by decide)
    have e180 : c 180 = true := hq (180, true) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e163 : c 163 = true := hq (163, true) (by decide)
    exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, true)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e157, e163])
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = false := hq (131, false) (by decide)
    have e154 : c 154 = false := hq (154, false) (by decide)
    have e122 : c 122 = true := hq (122, true) (by decide)
    have e170 : c 170 = true := hq (170, true) (by decide)
    have e156 : c 156 = true := hq (156, true) (by decide)
    exact go [(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e170, e156])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
