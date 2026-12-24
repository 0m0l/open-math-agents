import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true), (105, false), (101, false)],
    [(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, false), (179, false), (99, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, false), (117, false), (111, true)],
    [(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, true)],
    [(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, false), (105, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true), (110, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, true), (110, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true), (110, false), (135, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true), (105, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, false), (117, true)],
    [(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, false), (179, false), (99, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, true), (123, false), (103, true), (163, false), (171, false), (131, true)],
    [(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, true)],
    [(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, true)],
    [(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, false), (105, false), (101, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, true), (110, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true), (110, false), (135, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, false), (105, false), (101, false)],
    [(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, false), (179, true)],
    [(145, true), (123, false), (103, false), (115, false), (119, true), (99, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, false), (117, false), (111, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true), (105, false), (101, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e119 : c 119 = true := hq (119, true) (by decide)
    cases e99 : c 99 with
    | true =>
      exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, true), (99, true)], by decide, by simp [e145, e123, e103, e115, e119, e99]⟩ hne hav
    | false =>
      cases e91 : c 91 with
      | true =>
        exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, true)], by decide, by simp [e145, e123, e103, e115, e119, e99, e91]⟩ hne hav
      | false =>
        cases e97 : c 97 with
        | true =>
          exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, true)], by decide, by simp [e145, e123, e103, e115, e119, e99, e91, e97]⟩ hne hav
        | false =>
          cases e105 : c 105 with
          | true =>
            exact h1 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, false), (105, true)], by decide, by simp [e145, e123, e103, e115, e119, e99, e91, e97, e105]⟩ hne hav
          | false =>
            cases e101 : c 101 with
            | true =>
              exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, false), (105, false), (101, true)], by decide, by simp [e145, e123, e103, e115, e119, e99, e91, e97, e105, e101]⟩ hne hav
            | false =>
              exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, false), (105, false), (101, false)], by decide, by simp [e145, e123, e103, e115, e119, e99, e91, e97, e105, e101]⟩ hne hav
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = true := hq (103, true) (by decide)
    have e163 : c 163 = false := hq (163, false) (by decide)
    have e171 : c 171 = false := hq (171, false) (by decide)
    cases e131 : c 131 with
    | true =>
      exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, true), (163, false), (171, false), (131, true)], by decide, by simp [e145, e123, e103, e163, e171, e131]⟩ hne hav
    | false =>
      cases e115 : c 115 with
      | true =>
        exact h1 c hl hr h0 ⟨[(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, true)], by decide, by simp [e145, e123, e103, e163, e171, e131, e115]⟩ hne hav
      | false =>
        cases e179 : c 179 with
        | true =>
          exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, false), (179, true)], by decide, by simp [e145, e123, e103, e163, e171, e131, e115, e179]⟩ hne hav
        | false =>
          cases e99 : c 99 with
          | true =>
            exact h2 c hl hr h0 ⟨[(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, false), (179, false), (99, true)], by decide, by simp [e145, e123, e103, e163, e171, e131, e115, e179, e99]⟩ hne hav
          | false =>
            exact h1 c hl hr h0 ⟨[(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, false), (179, false), (99, false)], by decide, by simp [e145, e123, e103, e163, e171, e131, e115, e179, e99]⟩ hne hav
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e119 : c 119 = false := hq (119, false) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    cases e105 : c 105 with
    | true =>
      exact h2 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true), (105, true)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e105]⟩ hne hav
    | false =>
      cases e101 : c 101 with
      | true =>
        exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true), (105, false), (101, true)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e105, e101]⟩ hne hav
      | false =>
        exact h1 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true), (105, false), (101, false)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e105, e101]⟩ hne hav
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = true := hq (151, true) (by decide)
    have e100 : c 100 = true := hq (100, true) (by decide)
    have e97 : c 97 = false := hq (97, false) (by decide)
    have e85 : c 85 = false := hq (85, false) (by decide)
    have e73 : c 73 = false := hq (73, false) (by decide)
    have e61 : c 61 = true := hq (61, true) (by decide)
    cases e119 : c 119 with
    | true =>
      exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e119]⟩ hne hav
    | false =>
      cases e113 : c 113 with
      | true =>
        exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e119, e113]⟩ hne hav
      | false =>
        cases e117 : c 117 with
        | true =>
          exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, false), (117, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e119, e113, e117]⟩ hne hav
        | false =>
          cases e111 : c 111 with
          | true =>
            exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, false), (117, false), (111, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e119, e113, e117, e111]⟩ hne hav
          | false =>
            exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, false), (117, false), (111, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e119, e113, e117, e111]⟩ hne hav
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = true := hq (151, true) (by decide)
    have e100 : c 100 = false := hq (100, false) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    cases e110 : c 110 with
    | true =>
      exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true), (110, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e110]⟩ hne hav
    | false =>
      cases e135 : c 135 with
      | true =>
        exact h3 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true), (110, false), (135, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e110, e135]⟩ hne hav
      | false =>
        exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true), (110, false), (135, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e110, e135]⟩ hne hav
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = true := hq (151, true) (by decide)
    have e100 : c 100 = false := hq (100, false) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    have e136 : c 136 = true := hq (136, true) (by decide)
    cases e110 : c 110 with
    | true =>
      exact h3 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, true), (110, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e110]⟩ hne hav
    | false =>
      exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, true), (110, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e110]⟩ hne hav

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
