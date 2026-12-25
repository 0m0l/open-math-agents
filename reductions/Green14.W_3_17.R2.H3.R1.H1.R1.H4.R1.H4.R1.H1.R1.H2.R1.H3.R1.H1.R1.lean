import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Balanced 3-way cube split of `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1` into slim sub-250 KiB `reject4Fast` leaves. -/
-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1

/-- Group 1 (1 prescribed cube(s), 68650 leaves). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, false), (80, false), (196, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 2 (3 prescribed cube(s), 45326 leaves). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 3 (4 prescribed cube(s), 43704 leaves). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, false), (80, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, false), (80, false), (196, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, false), (80, false), (196, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, true)], [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, true)], [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, true)], [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, true)], [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, false), (80, true)], [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, false), (80, false), (196, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF1 | hF2) | hF3)
    · exact h1 c hl hr h0 ⟨F, hF1, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF2, hq⟩ hne hav
    · exact h3 c hl hr h0 ⟨F, hF3, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have e129 : c 129 = false := hq (129, false) (by decide)
  have e130 : c 130 = true := hq (130, true) (by decide)
  have e131 : c 131 = true := hq (131, true) (by decide)
  have e141 : c 141 = false := hq (141, false) (by decide)
  have e144 : c 144 = true := hq (144, true) (by decide)
  have e174 : c 174 = false := hq (174, false) (by decide)
  have e202 : c 202 = false := hq (202, false) (by decide)
  cases e76 : c 76 with
  | true =>
    exact go [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e174, e202, e76])
  | false =>
    cases e200 : c 200 with
    | true =>
      exact go [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e174, e202, e76, e200])
    | false =>
      cases e198 : c 198 with
      | true =>
        exact go [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e174, e202, e76, e200, e198])
      | false =>
        cases e194 : c 194 with
        | true =>
          exact go [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e174, e202, e76, e200, e198, e194])
        | false =>
          cases e78 : c 78 with
          | true =>
            exact go [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e174, e202, e76, e200, e198, e194, e78])
          | false =>
            cases e80 : c 80 with
            | true =>
              exact go [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, false), (80, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e174, e202, e76, e200, e198, e194, e78, e80])
            | false =>
              cases e196 : c 196 with
              | true =>
                exact go [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, false), (80, false), (196, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e174, e202, e76, e200, e198, e194, e78, e80, e196])
              | false =>
                exact go [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, false), (80, false), (196, false)] (by decide) (by simp [e129, e130, e131, e141, e144, e174, e202, e76, e200, e198, e194, e78, e80, e196])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
