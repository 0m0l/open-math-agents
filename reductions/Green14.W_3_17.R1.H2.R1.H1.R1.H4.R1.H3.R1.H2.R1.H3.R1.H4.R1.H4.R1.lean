import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true)],
    [(145, true), (123, true), (102, false), (122, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true)],
    [(145, true), (123, false), (103, true), (163, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false)],
    [(145, true), (123, false), (103, false), (115, true), (167, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true)],
    [(145, true), (123, false), (103, false), (115, true), (167, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, true)],
    [(145, true), (123, false), (103, true), (163, false), (171, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, true), (123, false), (103, false), (115, false), (119, true)],
    [(145, true), (123, false), (103, true), (163, false), (171, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = true := hq (123, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    exact h1 c hl hr h0 ⟨[(145, true), (123, true), (102, false), (122, false)], by decide, by simp [e145, e123, e102, e122]⟩ hne hav
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = true := hq (103, true) (by decide)
    cases e163 : c 163 with
    | true =>
      exact h1 c hl hr h0 ⟨[(145, true), (123, false), (103, true), (163, true)], by decide, by simp [e145, e123, e103, e163]⟩ hne hav
    | false =>
      cases e171 : c 171 with
      | true =>
        exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, true), (163, false), (171, true)], by decide, by simp [e145, e123, e103, e163, e171]⟩ hne hav
      | false =>
        exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, true), (163, false), (171, false)], by decide, by simp [e145, e123, e103, e163, e171]⟩ hne hav
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    cases e167 : c 167 with
    | true =>
      exact h2 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, true), (167, true)], by decide, by simp [e145, e123, e103, e115, e167]⟩ hne hav
    | false =>
      exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, true), (167, false)], by decide, by simp [e145, e123, e103, e115, e167]⟩ hne hav
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e119 : c 119 = true := hq (119, true) (by decide)
    exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, true)], by decide, by simp [e145, e123, e103, e115, e119]⟩ hne hav
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e119 : c 119 = false := hq (119, false) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    cases e131 : c 131 with
    | true =>
      exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131]⟩ hne hav
    | false =>
      cases e143 : c 143 with
      | true =>
        exact h1 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e143]⟩ hne hav
      | false =>
        cases e151 : c 151 with
        | true =>
          exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, true)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e143, e151]⟩ hne hav
        | false =>
          exact h2 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e143, e151]⟩ hne hav
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = true := hq (151, true) (by decide)
    cases e100 : c 100 with
    | true =>
      cases e97 : c 97 with
      | true =>
        exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97]⟩ hne hav
      | false =>
        cases e85 : c 85 with
        | true =>
          exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85]⟩ hne hav
        | false =>
          cases e73 : c 73 with
          | true =>
            exact h3 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73]⟩ hne hav
          | false =>
            cases e61 : c 61 with
            | true =>
              exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61]⟩ hne hav
            | false =>
              cases e103 : c 103 with
              | true =>
                exact h3 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e103]⟩ hne hav
              | false =>
                cases e91 : c 91 with
                | true =>
                  exact h3 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e103, e91]⟩ hne hav
                | false =>
                  exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e103, e91]⟩ hne hav
    | false =>
      cases e112 : c 112 with
      | true =>
        exact h3 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112]⟩ hne hav
      | false =>
        cases e124 : c 124 with
        | true =>
          exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124]⟩ hne hav
        | false =>
          cases e118 : c 118 with
          | true =>
            exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118]⟩ hne hav
          | false =>
            cases e136 : c 136 with
            | true =>
              exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136]⟩ hne hav
            | false =>
              cases e142 : c 142 with
              | true =>
                exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142]⟩ hne hav
              | false =>
                cases e106 : c 106 with
                | true =>
                  exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e106]⟩ hne hav
                | false =>
                  exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e106]⟩ hne hav

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
