import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true), (181, false), (193, false)],
    [(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, false), (117, false), (157, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, true)],
    [(145, true), (123, false), (103, true), (163, false), (171, true), (157, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, false), (110, false), (155, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, true), (103, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true), (181, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, false), (110, true)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, true), (99, true)],
    [(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, false), (117, false), (157, true)],
    [(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, true), (162, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true), (181, false), (193, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, false), (110, false), (155, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, true), (99, false), (95, false)],
    [(145, true), (123, false), (103, true), (163, false), (171, true), (157, false), (167, false), (117, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, true), (162, false)],
    [(145, true), (123, false), (103, true), (163, false), (171, true), (157, false), (167, true)],
    [(145, true), (123, false), (103, true), (163, false), (171, true), (157, false), (167, false), (117, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, true)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, true), (103, false)],
    [(145, true), (123, false), (103, false), (115, true), (167, false), (112, true)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, true), (99, false), (95, true)],
    [(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, false), (117, true)],
    [(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = true := hq (151, true) (by decide)
    have e100 : c 100 = false := hq (100, false) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    cases e135 : c 135 with
    | true =>
      cases e162 : c 162 with
      | true =>
        exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, true), (162, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e135, e162]⟩ hne hav
      | false =>
        exact h3 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, true), (162, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e135, e162]⟩ hne hav
    | false =>
      cases e125 : c 125 with
      | true =>
        exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e135, e125]⟩ hne hav
      | false =>
        cases e110 : c 110 with
        | true =>
          exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, false), (110, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e135, e125, e110]⟩ hne hav
        | false =>
          cases e155 : c 155 with
          | true =>
            exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, false), (110, false), (155, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e135, e125, e110, e155]⟩ hne hav
          | false =>
            exact h3 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, false), (110, false), (155, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e112, e135, e125, e110, e155]⟩ hne hav
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e167 : c 167 = false := hq (167, false) (by decide)
    cases e112 : c 112 with
    | true =>
      exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, true), (167, false), (112, true)], by decide, by simp [e145, e123, e103, e115, e167, e112]⟩ hne hav
    | false =>
      cases e142 : c 142 with
      | true =>
        exact h2 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, true)], by decide, by simp [e145, e123, e103, e115, e167, e112, e142]⟩ hne hav
      | false =>
        cases e152 : c 152 with
        | true =>
          exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, true)], by decide, by simp [e145, e123, e103, e115, e167, e112, e142, e152]⟩ hne hav
        | false =>
          cases e117 : c 117 with
          | true =>
            exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, false), (117, true)], by decide, by simp [e145, e123, e103, e115, e167, e112, e142, e152, e117]⟩ hne hav
          | false =>
            cases e157 : c 157 with
            | true =>
              exact h2 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, false), (117, false), (157, true)], by decide, by simp [e145, e123, e103, e115, e167, e112, e142, e152, e117, e157]⟩ hne hav
            | false =>
              exact h1 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, false), (117, false), (157, false)], by decide, by simp [e145, e123, e103, e115, e167, e112, e142, e152, e117, e157]⟩ hne hav
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e119 : c 119 = false := hq (119, false) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    have e131 : c 131 = false := hq (131, false) (by decide)
    have e143 : c 143 = false := hq (143, false) (by decide)
    have e151 : c 151 = true := hq (151, true) (by decide)
    cases e99 : c 99 with
    | true =>
      exact h2 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, true), (99, true)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e143, e151, e99]⟩ hne hav
    | false =>
      cases e95 : c 95 with
      | true =>
        exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, true), (99, false), (95, true)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e143, e151, e99, e95]⟩ hne hav
      | false =>
        exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, true), (99, false), (95, false)], by decide, by simp [e145, e123, e103, e115, e119, e135, e131, e143, e151, e99, e95]⟩ hne hav
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = true := hq (103, true) (by decide)
    have e163 : c 163 = false := hq (163, false) (by decide)
    have e171 : c 171 = true := hq (171, true) (by decide)
    cases e157 : c 157 with
    | true =>
      exact h1 c hl hr h0 ⟨[(145, true), (123, false), (103, true), (163, false), (171, true), (157, true)], by decide, by simp [e145, e123, e103, e163, e171, e157]⟩ hne hav
    | false =>
      cases e167 : c 167 with
      | true =>
        exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, true), (163, false), (171, true), (157, false), (167, true)], by decide, by simp [e145, e123, e103, e163, e171, e157, e167]⟩ hne hav
      | false =>
        cases e117 : c 117 with
        | true =>
          exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, true), (163, false), (171, true), (157, false), (167, false), (117, true)], by decide, by simp [e145, e123, e103, e163, e171, e157, e167, e117]⟩ hne hav
        | false =>
          exact h3 c hl hr h0 ⟨[(145, true), (123, false), (103, true), (163, false), (171, true), (157, false), (167, false), (117, false)], by decide, by simp [e145, e123, e103, e163, e171, e157, e167, e117]⟩ hne hav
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
    have e103 : c 103 = true := hq (103, true) (by decide)
    cases e181 : c 181 with
    | true =>
      exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true), (181, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e103, e181]⟩ hne hav
    | false =>
      cases e193 : c 193 with
      | true =>
        exact h2 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true), (181, false), (193, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e103, e181, e193]⟩ hne hav
      | false =>
        exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true), (181, false), (193, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e103, e181, e193]⟩ hne hav
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = true := hq (151, true) (by decide)
    have e100 : c 100 = true := hq (100, true) (by decide)
    have e97 : c 97 = false := hq (97, false) (by decide)
    have e85 : c 85 = false := hq (85, false) (by decide)
    have e73 : c 73 = true := hq (73, true) (by decide)
    cases e103 : c 103 with
    | true =>
      exact h1 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, true), (103, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e103]⟩ hne hav
    | false =>
      exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, true), (103, false)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e103]⟩ hne hav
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
    have e91 : c 91 = true := hq (91, true) (by decide)
    exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, true)], by decide, by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61, e103, e91]⟩ hne hav

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
