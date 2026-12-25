import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Balanced 3-way cube split of `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3.R1.H2` into slim sub-250 KiB `reject4Fast` leaves. -/
-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-- Group 1 (1 prescribed cube(s), 55725 leaves). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, false), (201, false), (199, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 2 (3 prescribed cube(s), 42367 leaves). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, false), (201, false), (199, true)],
      [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, true)],
      [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 3 (4 prescribed cube(s), 49009 leaves). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, true)],
      [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, false), (201, true)],
      [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, true)],
      [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, false), (201, false), (199, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, false), (201, false), (199, true)], [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, true)], [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, true)], [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, false), (201, true)], [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, true)], [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF1 | hF2) | hF3)
    · exact h1 c hl hr h0 ⟨F, hF1, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF2, hq⟩ hne hav
    · exact h3 c hl hr h0 ⟨F, hF3, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  ·
    have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = true := hq (130, true) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e141 : c 141 = true := hq (141, true) (by decide)
    have e181 : c 181 = false := hq (181, false) (by decide)
    have e175 : c 175 = false := hq (175, false) (by decide)
    have e189 : c 189 = false := hq (189, false) (by decide)
    cases e197 : c 197 with
    | true =>
      exact go [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, true)] (by decide) (by simp [e129, e130, e131, e141, e181, e175, e189, e197])
    | false =>
      cases e75 : c 75 with
      | true =>
        exact go [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, true)] (by decide) (by simp [e129, e130, e131, e141, e181, e175, e189, e197, e75])
      | false =>
        cases e77 : c 77 with
        | true =>
          exact go [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, true)] (by decide) (by simp [e129, e130, e131, e141, e181, e175, e189, e197, e75, e77])
        | false =>
          cases e79 : c 79 with
          | true =>
            exact go [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, true)] (by decide) (by simp [e129, e130, e131, e141, e181, e175, e189, e197, e75, e77, e79])
          | false =>
            cases e201 : c 201 with
            | true =>
              exact go [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, false), (201, true)] (by decide) (by simp [e129, e130, e131, e141, e181, e175, e189, e197, e75, e77, e79, e201])
            | false =>
              cases e199 : c 199 with
              | true =>
                exact go [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, false), (201, false), (199, true)] (by decide) (by simp [e129, e130, e131, e141, e181, e175, e189, e197, e75, e77, e79, e201, e199])
              | false =>
                exact go [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, false), (201, false), (199, false)] (by decide) (by simp [e129, e130, e131, e141, e181, e175, e189, e197, e75, e77, e79, e201, e199])
  ·
    have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = true := hq (130, true) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e141 : c 141 = true := hq (141, true) (by decide)
    have e181 : c 181 = false := hq (181, false) (by decide)
    have e175 : c 175 = false := hq (175, false) (by decide)
    have e189 : c 189 = true := hq (189, true) (by decide)
    exact go [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, true)] (by decide) (by simp [e129, e130, e131, e141, e181, e175, e189])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
