import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, true), (123, true), (102, true), (146, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, true), (91, false), (83, true)],
    [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, false), (82, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, true), (91, false), (83, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, true), (91, true)],
    [(145, true), (123, true), (102, false), (122, true), (103, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, true), (123, true), (102, true), (146, true)],
    [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, false), (82, true)],
    [(145, true), (123, true), (102, false), (122, true), (103, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    (∃ F ∈ ([
    [(145, true), (123, true), (102, false), (122, false)],
    [(145, true), (123, false), (103, true)],
    [(145, true), (123, false), (103, false), (115, true)],
    [(145, true), (123, false), (103, false), (115, false), (119, true)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  have go : ∀ F ∈ ([
    [(145, true), (123, true), (102, true), (146, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, true), (91, false), (83, true)],
    [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, false), (82, false)]] : List (List (ℕ × Bool))) ++
      ([
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, true), (91, false), (83, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, true), (91, true)],
    [(145, true), (123, true), (102, false), (122, true), (103, false)]] : List (List (ℕ × Bool))) ++
      ([
    [(145, true), (123, true), (102, true), (146, true)],
    [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, false), (82, true)],
    [(145, true), (123, true), (102, false), (122, true), (103, true)]] : List (List (ℕ × Bool))) ++
      ([
    [(145, true), (123, true), (102, false), (122, false)],
    [(145, true), (123, false), (103, true)],
    [(145, true), (123, false), (103, false), (115, true)],
    [(145, true), (123, false), (103, false), (115, false), (119, true)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, false)],
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true)]] : List (List (ℕ × Bool))),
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
  rcases hF with rfl | rfl | rfl
  · have e145 : c 145 = true := hq (145, true) (by decide)
    cases e123 : c 123 with
    | true =>
      cases e102 : c 102 with
      | true =>
        cases e146 : c 146 with
        | true =>
          exact go [(145, true), (123, true), (102, true), (146, true)] (by decide) (by simp [e145, e123, e102, e146])
        | false =>
          exact go [(145, true), (123, true), (102, true), (146, false)] (by decide) (by simp [e145, e123, e102, e146])
      | false =>
        cases e122 : c 122 with
        | true =>
          cases e103 : c 103 with
          | true =>
            exact go [(145, true), (123, true), (102, false), (122, true), (103, true)] (by decide) (by simp [e145, e123, e102, e122, e103])
          | false =>
            exact go [(145, true), (123, true), (102, false), (122, true), (103, false)] (by decide) (by simp [e145, e123, e102, e122, e103])
        | false =>
          exact go [(145, true), (123, true), (102, false), (122, false)] (by decide) (by simp [e145, e123, e102, e122])
    | false =>
      cases e103 : c 103 with
      | true =>
        exact go [(145, true), (123, false), (103, true)] (by decide) (by simp [e145, e123, e103])
      | false =>
        cases e115 : c 115 with
        | true =>
          exact go [(145, true), (123, false), (103, false), (115, true)] (by decide) (by simp [e145, e123, e103, e115])
        | false =>
          cases e119 : c 119 with
          | true =>
            exact go [(145, true), (123, false), (103, false), (115, false), (119, true)] (by decide) (by simp [e145, e123, e103, e115, e119])
          | false =>
            cases e135 : c 135 with
            | true =>
              cases e117 : c 117 with
              | true =>
                cases e91 : c 91 with
                | true =>
                  exact go [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, true), (91, true)] (by decide) (by simp [e145, e123, e103, e115, e119, e135, e117, e91])
                | false =>
                  cases e83 : c 83 with
                  | true =>
                    exact go [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, true), (91, false), (83, true)] (by decide) (by simp [e145, e123, e103, e115, e119, e135, e117, e91, e83])
                  | false =>
                    exact go [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, true), (91, false), (83, false)] (by decide) (by simp [e145, e123, e103, e115, e119, e135, e117, e91, e83])
              | false =>
                exact go [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, false)] (by decide) (by simp [e145, e123, e103, e115, e119, e135, e117])
            | false =>
              exact go [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false)] (by decide) (by simp [e145, e123, e103, e115, e119, e135])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e179 : c 179 = true := hq (179, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e142 : c 142 = false := hq (142, false) (by decide)
    have e92 : c 92 = false := hq (92, false) (by decide)
    cases e82 : c 82 with
    | true =>
      exact go [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, false), (82, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e112, e142, e92, e82])
    | false =>
      exact go [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, false), (82, false)] (by decide) (by simp [e145, e133, e155, e115, e179, e112, e142, e92, e82])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = true := hq (151, true) (by decide)
    exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151])

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
