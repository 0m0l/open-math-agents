import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true), (166, false), (112, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true), (166, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, false), (132, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, false), (132, false), (102, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, false), (160, false), (165, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, false), (132, false), (102, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, false), (160, false), (165, true)],
    [(145, true), (123, true), (102, false), (122, false), (142, false), (152, false), (132, false), (157, false)],
    [(145, true), (123, true), (102, false), (122, false), (142, true), (106, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, true)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, false), (95, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true), (166, false), (112, true)],
    [(145, true), (123, true), (102, false), (122, false), (142, false), (152, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, true), (123, false), (103, true), (163, true), (117, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, false), (160, true)],
    [(145, true), (123, true), (102, false), (122, false), (142, false), (152, false), (132, false), (157, true)],
    [(145, true), (123, true), (102, false), (122, false), (142, false), (152, false), (132, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, true)],
    [(145, true), (123, false), (103, true), (163, true), (117, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, false), (95, false), (91, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, true)],
    [(145, true), (123, true), (102, false), (122, false), (142, true), (106, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, true)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, false), (95, false), (91, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
    have e100 : c 100 = false := hq (100, false) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e118 : c 118 = true := hq (118, true) (by decide)
    cases e135 : c 135 with
    | true =>
      exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e135]⟩ hne hav
    | false =>
      cases e110 : c 110 with
      | true =>
        exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e135, e110]⟩ hne hav
      | false =>
        cases e125 : c 125 with
        | true =>
          exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e135, e110, e125]⟩ hne hav
        | false =>
          cases e120 : c 120 with
          | true =>
            exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e135, e110, e125, e120]⟩ hne hav
          | false =>
            cases e155 : c 155 with
            | true =>
              exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e135, e110, e125, e120, e155]⟩ hne hav
            | false =>
              cases e160 : c 160 with
              | true =>
                exact h3 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, false), (160, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e135, e110, e125, e120, e155, e160]⟩ hne hav
              | false =>
                cases e165 : c 165 with
                | true =>
                  exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, false), (160, false), (165, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e135, e110, e125, e120, e155, e160, e165]⟩ hne hav
                | false =>
                  exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, false), (160, false), (165, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e135, e110, e125, e120, e155, e160, e165]⟩ hne hav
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
    have e106 : c 106 = true := hq (106, true) (by decide)
    cases e97 : c 97 with
    | true =>
      exact h3 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e106, e97]⟩ hne hav
    | false =>
      cases e137 : c 137 with
      | true =>
        exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e106, e97, e137]⟩ hne hav
      | false =>
        cases e122 : c 122 with
        | true =>
          exact h3 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e106, e97, e137, e122]⟩ hne hav
        | false =>
          cases e132 : c 132 with
          | true =>
            exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, false), (132, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e106, e97, e137, e122, e132]⟩ hne hav
          | false =>
            cases e102 : c 102 with
            | true =>
              exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, false), (132, false), (102, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e106, e97, e137, e122, e132, e102]⟩ hne hav
            | false =>
              exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, false), (132, false), (102, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136, e142, e106, e97, e137, e122, e132, e102]⟩ hne hav
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = true := hq (123, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    cases e142 : c 142 with
    | true =>
      cases e106 : c 106 with
      | true =>
        exact h4 c hl hr h0 ⟨[(145, true), (123, true), (102, false), (122, false), (142, true), (106, true)], by decide, by simp [e145, e123, e102, e122, e142, e106]⟩ hne hav
      | false =>
        exact h2 c hl hr h0 ⟨[(145, true), (123, true), (102, false), (122, false), (142, true), (106, false)], by decide, by simp [e145, e123, e102, e122, e142, e106]⟩ hne hav
    | false =>
      cases e152 : c 152 with
      | true =>
        exact h2 c hl hr h0 ⟨[(145, true), (123, true), (102, false), (122, false), (142, false), (152, true)], by decide, by simp [e145, e123, e102, e122, e142, e152]⟩ hne hav
      | false =>
        cases e132 : c 132 with
        | true =>
          exact h3 c hl hr h0 ⟨[(145, true), (123, true), (102, false), (122, false), (142, false), (152, false), (132, true)], by decide, by simp [e145, e123, e102, e122, e142, e152, e132]⟩ hne hav
        | false =>
          cases e157 : c 157 with
          | true =>
            exact h3 c hl hr h0 ⟨[(145, true), (123, true), (102, false), (122, false), (142, false), (152, false), (132, false), (157, true)], by decide, by simp [e145, e123, e102, e122, e142, e152, e132, e157]⟩ hne hav
          | false =>
            exact h2 c hl hr h0 ⟨[(145, true), (123, true), (102, false), (122, false), (142, false), (152, false), (132, false), (157, false)], by decide, by simp [e145, e123, e102, e122, e142, e152, e132, e157]⟩ hne hav
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e119 : c 119 = false := hq (119, false) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    have e131 : c 131 = false := hq (131, false) (by decide)
    have e143 : c 143 = true := hq (143, true) (by decide)
    cases e99 : c 99 with
    | true =>
      exact h2 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, true)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e143, e99]⟩ hne hav
    | false =>
      cases e95 : c 95 with
      | true =>
        exact h2 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, false), (95, true)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e143, e99, e95]⟩ hne hav
      | false =>
        cases e91 : c 91 with
        | true =>
          exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, false), (95, false), (91, true)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e143, e99, e95, e91]⟩ hne hav
        | false =>
          exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, false), (95, false), (91, false)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e143, e99, e95, e91]⟩ hne hav
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = true := hq (151, true) (by decide)
    have e100 : c 100 = true := hq (100, true) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    cases e166 : c 166 with
    | true =>
      exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true), (166, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e166]⟩ hne hav
    | false =>
      cases e112 : c 112 with
      | true =>
        exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true), (166, false), (112, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e166, e112]⟩ hne hav
      | false =>
        exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true), (166, false), (112, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e166, e112]⟩ hne hav
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = true := hq (103, true) (by decide)
    have e163 : c 163 = true := hq (163, true) (by decide)
    cases e117 : c 117 with
    | true =>
      exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, true), (163, true), (117, true)], by decide, by simp [e145, e123, e103, e163, e117]⟩ hne hav
    | false =>
      exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, true), (163, true), (117, false)], by decide, by simp [e145, e123, e103, e163, e117]⟩ hne hav

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
