import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Balanced 4-way cube split of `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H1.R1.H4` into slim CI-safe leaves. -/
-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1

/-- Group 1 (1 prescribed cube(s), 143187 leaves). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true), (194, false), (178, false), (104, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 2 (1 prescribed cube(s), 135507 leaves). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, false), (198, false), (98, false), (202, false), (100, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 3 (7 prescribed cube(s), 125928 leaves). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, false), (154, true), (120, false), (170, false), (175, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true), (194, true)],
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, false), (198, false), (98, false), (202, true)],
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, false)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, false), (198, true)],
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 4 (6 prescribed cube(s), 117453 leaves). -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, false), (154, true), (120, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, false), (198, false), (98, false), (202, false), (100, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, false), (198, false), (98, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true), (194, false), (178, false), (104, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true), (194, false), (178, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true), (194, false), (178, false), (104, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, false), (198, false), (98, false), (202, false), (100, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, false), (131, false), (154, true), (120, false), (170, false), (175, true)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true), (194, true)], [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, true)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, false), (198, false), (98, false), (202, true)], [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, false)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, false), (198, true)], [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, false), (131, false), (154, true), (120, true)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, false), (198, false), (98, false), (202, false), (100, true)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, true)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, false), (198, false), (98, true)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true), (194, false), (178, false), (104, true)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true), (194, false), (178, true)]] : List (List (ℕ × Bool))) →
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
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e142 : c 142 = true := hq (142, true) (by decide)
    have e180 : c 180 = true := hq (180, true) (by decide)
    have e157 : c 157 = true := hq (157, true) (by decide)
    exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, true)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e157])
  ·
    have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e142 : c 142 = true := hq (142, true) (by decide)
    have e180 : c 180 = true := hq (180, true) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e163 : c 163 = false := hq (163, false) (by decide)
    exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, false)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e157, e163])
  ·
    have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e142 : c 142 = true := hq (142, true) (by decide)
    have e180 : c 180 = false := hq (180, false) (by decide)
    have e144 : c 144 = true := hq (144, true) (by decide)
    exact go [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, true)] (by decide) (by simp [e129, e130, e131, e162, e142, e180, e144])
  ·
    have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = false := hq (131, false) (by decide)
    have e154 : c 154 = true := hq (154, true) (by decide)
    have e120 : c 120 = true := hq (120, true) (by decide)
    exact go [(129, true), (130, false), (131, false), (154, true), (120, true)] (by decide) (by simp [e129, e130, e131, e154, e120])
  ·
    have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = false := hq (131, false) (by decide)
    have e154 : c 154 = true := hq (154, true) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e170 : c 170 = false := hq (170, false) (by decide)
    have e175 : c 175 = true := hq (175, true) (by decide)
    exact go [(129, true), (130, false), (131, false), (154, true), (120, false), (170, false), (175, true)] (by decide) (by simp [e129, e130, e131, e154, e120, e170, e175])
  ·
    have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = false := hq (131, false) (by decide)
    have e154 : c 154 = false := hq (154, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e142 : c 142 = true := hq (142, true) (by decide)
    cases e200 : c 200 with
    | true =>
      exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e200])
    | false =>
      cases e198 : c 198 with
      | true =>
        exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, false), (198, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e200, e198])
      | false =>
        cases e98 : c 98 with
        | true =>
          exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, false), (198, false), (98, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e200, e198, e98])
        | false =>
          cases e202 : c 202 with
          | true =>
            exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, false), (198, false), (98, false), (202, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e200, e198, e98, e202])
          | false =>
            cases e100 : c 100 with
            | true =>
              exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, false), (198, false), (98, false), (202, false), (100, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e200, e198, e98, e202, e100])
            | false =>
              exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true), (200, false), (198, false), (98, false), (202, false), (100, false)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e200, e198, e98, e202, e100])
  ·
    have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = false := hq (131, false) (by decide)
    have e154 : c 154 = false := hq (154, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e142 : c 142 = false := hq (142, false) (by decide)
    have e134 : c 134 = true := hq (134, true) (by decide)
    cases e194 : c 194 with
    | true =>
      exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true), (194, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e194])
    | false =>
      cases e178 : c 178 with
      | true =>
        exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true), (194, false), (178, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e194, e178])
      | false =>
        cases e104 : c 104 with
        | true =>
          exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true), (194, false), (178, false), (104, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e194, e178, e104])
        | false =>
          exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true), (194, false), (178, false), (104, false)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e194, e178, e104])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1
