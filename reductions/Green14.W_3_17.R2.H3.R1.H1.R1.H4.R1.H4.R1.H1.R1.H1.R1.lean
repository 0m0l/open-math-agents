import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H1` into 4 groups of cubes of one complete refutation tree
(2,635,481 leaves for the whole blue `k = 4` slice). A cube is a list of prescribed cells.
-/

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1

/-- Blue first agreement at `k = 4` on the cubes listed below (3 prescribed partial colourings). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, false)],
      [(129, true), (130, false), (131, false), (154, false), (122, true), (170, false)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on the cubes listed below (3 prescribed partial colourings). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, true), (162, true)],
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on the cubes listed below (3 prescribed partial colourings). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, false), (154, true), (120, false), (170, true)],
      [(129, true), (130, false), (131, false), (154, true), (120, false), (170, false), (175, false)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on the cubes listed below (7 prescribed partial colourings). -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, true)],
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, false)],
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, true)],
      [(129, true), (130, false), (131, false), (154, true), (120, true)],
      [(129, true), (130, false), (131, false), (154, true), (120, false), (170, false), (175, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, false)], [(129, true), (130, false), (131, false), (154, false), (122, true), (170, false)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, false), (131, true), (162, true)], [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, true)], [(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, false), (131, false), (154, true), (120, false), (170, true)], [(129, true), (130, false), (131, false), (154, true), (120, false), (170, false), (175, false)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, true)], [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, false)], [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, true)], [(129, true), (130, false), (131, false), (154, true), (120, true)], [(129, true), (130, false), (131, false), (154, true), (120, false), (170, false), (175, true)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF | hF) | hF) | hF
    · exact h1 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h3 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h4 c hl hr h0 ⟨F, hF, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = true := hq (162, true) (by decide)
    exact go [(129, true), (130, false), (131, true), (162, true)] (by decide) (by simp [e129, e130, e131, e162])
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e142 : c 142 = true := hq (142, true) (by decide)
    have e180 : c 180 = true := hq (180, true) (by decide)
    cases e157 : c 157 with
    | true =>
      exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, true)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e157])
    | false =>
      cases e163 : c 163 with
      | true =>
        exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, true)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e157, e163])
      | false =>
        exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, false)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e157, e163])
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e142 : c 142 = true := hq (142, true) (by decide)
    have e180 : c 180 = false := hq (180, false) (by decide)
    have e144 : c 144 = true := hq (144, true) (by decide)
    exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, true)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e144])
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = false := hq (131, false) (by decide)
    cases e154 : c 154 with
    | true =>
      cases e120 : c 120 with
      | true =>
        exact go [(129, true), (130, false), (131, false), (154, true), (120, true)] (by decide) (by simp [e129, e130, e131, e154, e120])
      | false =>
        cases e170 : c 170 with
        | true =>
          exact go [(129, true), (130, false), (131, false), (154, true), (120, false), (170, true)] (by decide) (by simp [e129, e130, e131, e154, e120, e170])
        | false =>
          cases e175 : c 175 with
          | true =>
            exact go [(129, true), (130, false), (131, false), (154, true), (120, false), (170, false), (175, true)] (by decide) (by simp [e129, e130, e131, e154, e120, e170, e175])
          | false =>
            exact go [(129, true), (130, false), (131, false), (154, true), (120, false), (170, false), (175, false)] (by decide) (by simp [e129, e130, e131, e154, e120, e170, e175])
    | false =>
      cases e122 : c 122 with
      | true =>
        cases e170 : c 170 with
        | true =>
          cases e156 : c 156 with
          | true =>
            exact go [(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e170, e156])
          | false =>
            exact go [(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, false)] (by decide) (by simp [e129, e130, e131, e154, e122, e170, e156])
        | false =>
          exact go [(129, true), (130, false), (131, false), (154, false), (122, true), (170, false)] (by decide) (by simp [e129, e130, e131, e154, e122, e170])
      | false =>
        cases e142 : c 142 with
        | true =>
          exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142])
        | false =>
          cases e134 : c 134 with
          | true =>
            exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134])
          | false =>
            cases e158 : c 158 with
            | true =>
              exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e158])
            | false =>
              exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e158])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
