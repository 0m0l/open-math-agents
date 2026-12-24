import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Splits `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1` into 4 groups of cubes of the complete `k = 4` blue refutation tree
so each group's kernel-checked `reject4` certificate stays strictly under the 512 KiB proof limit.
-/

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- Blue first agreement at `k = 4` on group 1 (2 prescribed partial colourings). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, false), (82, false), (182, false), (202, false), (78, false)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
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
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, false), (82, false), (182, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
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
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, false), (82, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, false), (82, false), (182, false), (202, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, false), (82, false), (182, false), (202, false), (78, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on group 4 (3 prescribed partial colourings). -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, true)],
      [(129, true), (130, false), (131, false), (154, false), (122, true), (170, false), (162, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, false), (82, false), (182, false), (202, false), (78, false)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, true)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, false), (82, false), (182, true)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, false), (82, true)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, false), (82, false), (182, false), (202, true)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, false), (82, false), (182, false), (202, false), (78, true)], [(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, true)], [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, true)], [(129, true), (130, false), (131, false), (154, false), (122, true), (170, false), (162, true)]] : List (List (ℕ × Bool))) →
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
    have e131 : c 131 = false := hq (131, false) (by decide)
    have e154 : c 154 = false := hq (154, false) (by decide)
    have e122 : c 122 = true := hq (122, true) (by decide)
    have e170 : c 170 = true := hq (170, true) (by decide)
    have e156 : c 156 = false := hq (156, false) (by decide)
    exact go [(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, false)] (by decide) (by simp [e129, e130, e131, e154, e122, e170, e156])
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = false := hq (131, false) (by decide)
    have e154 : c 154 = false := hq (154, false) (by decide)
    have e122 : c 122 = true := hq (122, true) (by decide)
    have e170 : c 170 = false := hq (170, false) (by decide)
    have e162 : c 162 = true := hq (162, true) (by decide)
    exact go [(129, true), (130, false), (131, false), (154, false), (122, true), (170, false), (162, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e170, e162])
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = false := hq (131, false) (by decide)
    have e154 : c 154 = false := hq (154, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e142 : c 142 = false := hq (142, false) (by decide)
    have e134 : c 134 = false := hq (134, false) (by decide)
    have e158 : c 158 = false := hq (158, false) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e126 : c 126 = false := hq (126, false) (by decide)
    cases e178 : c 178 with
    | true =>
      exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e158, e162, e126, e178])
    | false =>
      cases e190 : c 190 with
      | true =>
        exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e158, e162, e126, e178, e190])
      | false =>
        cases e194 : c 194 with
        | true =>
          exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e158, e162, e126, e178, e190, e194])
        | false =>
          cases e198 : c 198 with
          | true =>
            exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e158, e162, e126, e178, e190, e194, e198])
          | false =>
            cases e86 : c 86 with
            | true =>
              exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e158, e162, e126, e178, e190, e194, e198, e86])
            | false =>
              cases e82 : c 82 with
              | true =>
                exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, false), (82, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e158, e162, e126, e178, e190, e194, e198, e86, e82])
              | false =>
                cases e182 : c 182 with
                | true =>
                  exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, false), (82, false), (182, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e158, e162, e126, e178, e190, e194, e198, e86, e82, e182])
                | false =>
                  cases e202 : c 202 with
                  | true =>
                    exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, false), (82, false), (182, false), (202, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e158, e162, e126, e178, e190, e194, e198, e86, e82, e182, e202])
                  | false =>
                    cases e78 : c 78 with
                    | true =>
                      exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, false), (82, false), (182, false), (202, false), (78, true)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e158, e162, e126, e178, e190, e194, e198, e86, e82, e182, e202, e78])
                    | false =>
                      exact go [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false), (178, false), (190, false), (194, false), (198, false), (86, false), (82, false), (182, false), (202, false), (78, false)] (by decide) (by simp [e129, e130, e131, e154, e122, e142, e134, e158, e162, e126, e178, e190, e194, e198, e86, e82, e182, e202, e78])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
