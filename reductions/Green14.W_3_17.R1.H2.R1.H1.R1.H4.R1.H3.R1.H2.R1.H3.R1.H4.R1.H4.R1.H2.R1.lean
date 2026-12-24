import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, false), (159, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, true), (112, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, false), (159, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, true), (193, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, false), (110, false), (135, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, false), (110, false), (135, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, true), (193, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, true), (99, false), (95, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true), (91, false), (106, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, true), (112, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, false), (181, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, false), (193, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, false), (181, false), (205, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, true), (99, false), (95, true)],
    [(145, true), (123, false), (103, false), (115, true), (167, true), (99, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, false), (181, false), (205, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true), (91, true)],
    [(145, true), (123, false), (103, false), (115, true), (167, true), (99, false), (97, false), (105, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true), (91, false), (106, false)],
    [(145, true), (123, false), (103, false), (115, true), (167, true), (99, false), (97, false), (105, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, false), (110, true)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, true), (99, true)],
    [(145, true), (123, false), (103, false), (115, true), (167, true), (99, false), (97, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, false), (193, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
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
    have e61 : c 61 = false := hq (61, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e91 : c 91 = false := hq (91, false) (by decide)
    cases e67 : c 67 with
    | true =>
      cases e193 : c 193 with
      | true =>
        exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e103, e91, e67, e193]⟩ hne hav
      | false =>
        cases e181 : c 181 with
        | true =>
          exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, false), (181, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e103, e91, e67, e193, e181]⟩ hne hav
        | false =>
          cases e205 : c 205 with
          | true =>
            exact h3 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, false), (181, false), (205, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e103, e91, e67, e193, e181, e205]⟩ hne hav
          | false =>
            exact h3 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, false), (181, false), (205, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e103, e91, e67, e193, e181, e205]⟩ hne hav
    | false =>
      cases e55 : c 55 with
      | true =>
        cases e193 : c 193 with
        | true =>
          exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, true), (193, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e103, e91, e67, e55, e193]⟩ hne hav
        | false =>
          exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, true), (193, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e103, e91, e67, e55, e193]⟩ hne hav
      | false =>
        cases e193 : c 193 with
        | true =>
          exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, false), (193, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e103, e91, e67, e55, e193]⟩ hne hav
        | false =>
          exact h3 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, false), (193, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e103, e91, e67, e55, e193]⟩ hne hav
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e119 : c 119 = false := hq (119, false) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    have e131 : c 131 = false := hq (131, false) (by decide)
    have e143 : c 143 = false := hq (143, false) (by decide)
    have e151 : c 151 = false := hq (151, false) (by decide)
    cases e155 : c 155 with
    | true =>
      cases e99 : c 99 with
      | true =>
        exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, true), (99, true)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e143, e151, e155, e99]⟩ hne hav
      | false =>
        cases e95 : c 95 with
        | true =>
          exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, true), (99, false), (95, true)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e143, e151, e155, e99, e95]⟩ hne hav
        | false =>
          exact h2 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, true), (99, false), (95, false)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e143, e151, e155, e99, e95]⟩ hne hav
    | false =>
      cases e159 : c 159 with
      | true =>
        exact h1 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, false), (159, true)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e143, e151, e155, e159]⟩ hne hav
      | false =>
        exact h1 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, false), (159, false)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e143, e151, e155, e159]⟩ hne hav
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
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e142 : c 142 = false := hq (142, false) (by decide)
    have e106 : c 106 = false := hq (106, false) (by decide)
    cases e103 : c 103 with
    | true =>
      cases e120 : c 120 with
      | true =>
        exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e106, e103, e120]⟩ hne hav
      | false =>
        cases e110 : c 110 with
        | true =>
          exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, false), (110, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e106, e103, e120, e110]⟩ hne hav
        | false =>
          cases e135 : c 135 with
          | true =>
            exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, false), (110, false), (135, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e106, e103, e120, e110, e135]⟩ hne hav
          | false =>
            exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, false), (110, false), (135, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e106, e103, e120, e110, e135]⟩ hne hav
    | false =>
      exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e106, e103]⟩ hne hav
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e167 : c 167 = true := hq (167, true) (by decide)
    cases e99 : c 99 with
    | true =>
      exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, true), (167, true), (99, true)], by decide, by simp [e145, e123, e103, e115, e167, e99]⟩ hne hav
    | false =>
      cases e97 : c 97 with
      | true =>
        exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, true), (167, true), (99, false), (97, true)], by decide, by simp [e145, e123, e103, e115, e167, e99, e97]⟩ hne hav
      | false =>
        cases e105 : c 105 with
        | true =>
          exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, true), (167, true), (99, false), (97, false), (105, true)], by decide, by simp [e145, e123, e103, e115, e167, e99, e97, e105]⟩ hne hav
        | false =>
          exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, true), (167, true), (99, false), (97, false), (105, false)], by decide, by simp [e145, e123, e103, e115, e167, e99, e97, e105]⟩ hne hav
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
    have e136 : c 136 = false := hq (136, false) (by decide)
    have e142 : c 142 = true := hq (142, true) (by decide)
    cases e91 : c 91 with
    | true =>
      exact h3 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true), (91, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e91]⟩ hne hav
    | false =>
      cases e106 : c 106 with
      | true =>
        exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true), (91, false), (106, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e91, e106]⟩ hne hav
      | false =>
        exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true), (91, false), (106, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e91, e106]⟩ hne hav
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = true := hq (151, true) (by decide)
    have e100 : c 100 = true := hq (100, true) (by decide)
    have e97 : c 97 = false := hq (97, false) (by decide)
    have e85 : c 85 = true := hq (85, true) (by decide)
    cases e112 : c 112 with
    | true =>
      exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, true), (112, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e112]⟩ hne hav
    | false =>
      exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, true), (112, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e112]⟩ hne hav

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
