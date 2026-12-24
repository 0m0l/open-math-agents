import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    c 145 = true → c 123 = false → c 103 = false → c 115 = false → c 119 = false → c 135 = true → c 117 = false →
    (∃ F ∈ ([
    [(105, false), (101, false), (97, true), (114, false), (112, true), (83, false), (71, false)],
    [(105, false), (101, false), (97, true), (114, true), (91, false), (67, false), (75, false)],
    [(105, false), (101, false), (97, true), (114, true), (91, true)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, false), (120, true), (110, false), (108, false)],
    [(105, false), (101, true), (112, true), (99, false), (91, false), (83, false)],
    [(105, false), (101, false), (97, false), (99, true), (112, false), (116, false)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, false), (120, true), (110, true)],
    [(105, false), (101, false), (97, true), (114, true), (91, false), (67, false), (75, true)],
    [(105, false), (101, true), (112, false), (114, false), (116, false), (120, false)],
    [(105, false), (101, true), (112, false), (114, false), (116, true)],
    [(105, false), (101, true), (112, true), (99, false), (91, false), (83, true)],
    [(105, true), (112, false), (122, true), (106, true)],
    [(105, false), (101, true), (112, true), (99, false), (91, true)],
    [(105, true), (112, true), (116, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    c 145 = true → c 123 = false → c 103 = false → c 115 = false → c 119 = false → c 135 = true → c 117 = false →
    (∃ F ∈ ([
    [(105, false), (101, true), (112, false), (114, false), (116, false), (120, true)],
    [(105, false), (101, false), (97, false), (99, true), (112, true), (168, false), (177, false)],
    [(105, true), (112, true), (116, false), (172, false)],
    [(105, true), (112, false), (122, true), (106, false), (183, false)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, false), (120, false), (110, false)],
    [(105, false), (101, false), (97, true), (114, false), (112, true), (83, true)],
    [(105, false), (101, false), (97, true), (114, false), (112, true), (83, false), (71, true)],
    [(105, false), (101, true), (112, false), (114, true), (91, false), (75, true)],
    [(105, false), (101, false), (97, false), (99, true), (112, false), (116, true)],
    [(105, false), (101, true), (112, true), (99, true)],
    [(105, false), (101, true), (112, false), (114, true), (91, true)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, false), (120, true), (110, false), (108, true)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, true), (104, false), (110, true)],
    [(105, true), (112, false), (122, true), (106, false), (183, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true → c (150 - 1) = true → c 128 = true →
    c 145 = true → c 123 = false → c 103 = false → c 115 = false → c 119 = false → c 135 = true → c 117 = false →
    (∃ F ∈ ([
    [(105, true), (112, false), (122, false), (118, false), (116, false), (114, true)],
    [(105, true), (112, false), (122, false), (118, true)],
    [(105, false), (101, false), (97, false), (99, false), (118, false)],
    [(105, false), (101, false), (97, true), (114, true), (91, false), (67, true)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, true), (104, false), (110, false)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, false), (120, false), (110, true)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, true), (104, true)],
    [(105, false), (101, false), (97, false), (99, false), (118, true)],
    [(105, false), (101, true), (112, false), (114, true), (91, false), (75, false)],
    [(105, true), (112, true), (116, false), (172, true)],
    [(105, false), (101, false), (97, false), (99, true), (112, true), (168, true)],
    [(105, true), (112, false), (122, false), (118, false), (116, true)],
    [(105, false), (101, false), (97, false), (99, true), (112, true), (168, false), (177, true)],
    [(105, true), (112, false), (122, false), (118, false), (116, false), (114, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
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
    [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false)],
    [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h4 c hl hr h0 ⟨[(145, true), (123, true), (102, false), (122, false)], by decide, hq⟩ hne hav
  · exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, true)], by decide, hq⟩ hne hav
  · exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, true)], by decide, hq⟩ hne hav
  · exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, true)], by decide, hq⟩ hne hav
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e119 : c 119 = false := hq (119, false) (by decide)
    have e135 : c 135 = true := hq (135, true) (by decide)
    have e117 : c 117 = false := hq (117, false) (by decide)
    have go : ∀ F ∈ ([
    [(105, false), (101, false), (97, true), (114, false), (112, true), (83, false), (71, false)],
    [(105, false), (101, false), (97, true), (114, true), (91, false), (67, false), (75, false)],
    [(105, false), (101, false), (97, true), (114, true), (91, true)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, false), (120, true), (110, false), (108, false)],
    [(105, false), (101, true), (112, true), (99, false), (91, false), (83, false)],
    [(105, false), (101, false), (97, false), (99, true), (112, false), (116, false)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, false), (120, true), (110, true)],
    [(105, false), (101, false), (97, true), (114, true), (91, false), (67, false), (75, true)],
    [(105, false), (101, true), (112, false), (114, false), (116, false), (120, false)],
    [(105, false), (101, true), (112, false), (114, false), (116, true)],
    [(105, false), (101, true), (112, true), (99, false), (91, false), (83, true)],
    [(105, true), (112, false), (122, true), (106, true)],
    [(105, false), (101, true), (112, true), (99, false), (91, true)],
    [(105, true), (112, true), (116, true)]] : List (List (ℕ × Bool))) ++
        ([
    [(105, false), (101, true), (112, false), (114, false), (116, false), (120, true)],
    [(105, false), (101, false), (97, false), (99, true), (112, true), (168, false), (177, false)],
    [(105, true), (112, true), (116, false), (172, false)],
    [(105, true), (112, false), (122, true), (106, false), (183, false)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, false), (120, false), (110, false)],
    [(105, false), (101, false), (97, true), (114, false), (112, true), (83, true)],
    [(105, false), (101, false), (97, true), (114, false), (112, true), (83, false), (71, true)],
    [(105, false), (101, true), (112, false), (114, true), (91, false), (75, true)],
    [(105, false), (101, false), (97, false), (99, true), (112, false), (116, true)],
    [(105, false), (101, true), (112, true), (99, true)],
    [(105, false), (101, true), (112, false), (114, true), (91, true)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, false), (120, true), (110, false), (108, true)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, true), (104, false), (110, true)],
    [(105, true), (112, false), (122, true), (106, false), (183, true)]] : List (List (ℕ × Bool))) ++
        ([
    [(105, true), (112, false), (122, false), (118, false), (116, false), (114, true)],
    [(105, true), (112, false), (122, false), (118, true)],
    [(105, false), (101, false), (97, false), (99, false), (118, false)],
    [(105, false), (101, false), (97, true), (114, true), (91, false), (67, true)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, true), (104, false), (110, false)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, false), (120, false), (110, true)],
    [(105, false), (101, false), (97, true), (114, false), (112, false), (118, true), (104, true)],
    [(105, false), (101, false), (97, false), (99, false), (118, true)],
    [(105, false), (101, true), (112, false), (114, true), (91, false), (75, false)],
    [(105, true), (112, true), (116, false), (172, true)],
    [(105, false), (101, false), (97, false), (99, true), (112, true), (168, true)],
    [(105, true), (112, false), (122, false), (118, false), (116, true)],
    [(105, false), (101, false), (97, false), (99, true), (112, true), (168, false), (177, true)],
    [(105, true), (112, false), (122, false), (118, false), (116, false), (114, false)]] : List (List (ℕ × Bool))),
        (∀ q ∈ F, c q.1 = q.2) → False := by
      intro T ht hT
      simp only [List.mem_append] at ht
      rcases ht with (ht | ht) | ht
      · exact h1 c hl hr h0 e145 e123 e103 e115 e119 e135 e117 ⟨T, ht, hT⟩ hne hav
      · exact h2 c hl hr h0 e145 e123 e103 e115 e119 e135 e117 ⟨T, ht, hT⟩ hne hav
      · exact h3 c hl hr h0 e145 e123 e103 e115 e119 e135 e117 ⟨T, ht, hT⟩ hne hav
    cases e105 : c 105 with
    | true =>
      cases e112 : c 112 with
      | true =>
        cases e116 : c 116 with
        | true =>
          exact go [(105, true), (112, true), (116, true)] (by decide) (by simp [e105, e112, e116])
        | false =>
          cases e172 : c 172 with
          | true =>
            exact go [(105, true), (112, true), (116, false), (172, true)] (by decide) (by simp [e105, e112, e116, e172])
          | false =>
            exact go [(105, true), (112, true), (116, false), (172, false)] (by decide) (by simp [e105, e112, e116, e172])
      | false =>
        cases e122 : c 122 with
        | true =>
          cases e106 : c 106 with
          | true =>
            exact go [(105, true), (112, false), (122, true), (106, true)] (by decide) (by simp [e105, e112, e122, e106])
          | false =>
            cases e183 : c 183 with
            | true =>
              exact go [(105, true), (112, false), (122, true), (106, false), (183, true)] (by decide) (by simp [e105, e112, e122, e106, e183])
            | false =>
              exact go [(105, true), (112, false), (122, true), (106, false), (183, false)] (by decide) (by simp [e105, e112, e122, e106, e183])
        | false =>
          cases e118 : c 118 with
          | true =>
            exact go [(105, true), (112, false), (122, false), (118, true)] (by decide) (by simp [e105, e112, e122, e118])
          | false =>
            cases e116 : c 116 with
            | true =>
              exact go [(105, true), (112, false), (122, false), (118, false), (116, true)] (by decide) (by simp [e105, e112, e122, e118, e116])
            | false =>
              cases e114 : c 114 with
              | true =>
                exact go [(105, true), (112, false), (122, false), (118, false), (116, false), (114, true)] (by decide) (by simp [e105, e112, e122, e118, e116, e114])
              | false =>
                exact go [(105, true), (112, false), (122, false), (118, false), (116, false), (114, false)] (by decide) (by simp [e105, e112, e122, e118, e116, e114])
    | false =>
      cases e101 : c 101 with
      | true =>
        cases e112 : c 112 with
        | true =>
          cases e99 : c 99 with
          | true =>
            exact go [(105, false), (101, true), (112, true), (99, true)] (by decide) (by simp [e105, e101, e112, e99])
          | false =>
            cases e91 : c 91 with
            | true =>
              exact go [(105, false), (101, true), (112, true), (99, false), (91, true)] (by decide) (by simp [e105, e101, e112, e99, e91])
            | false =>
              cases e83 : c 83 with
              | true =>
                exact go [(105, false), (101, true), (112, true), (99, false), (91, false), (83, true)] (by decide) (by simp [e105, e101, e112, e99, e91, e83])
              | false =>
                exact go [(105, false), (101, true), (112, true), (99, false), (91, false), (83, false)] (by decide) (by simp [e105, e101, e112, e99, e91, e83])
        | false =>
          cases e114 : c 114 with
          | true =>
            cases e91 : c 91 with
            | true =>
              exact go [(105, false), (101, true), (112, false), (114, true), (91, true)] (by decide) (by simp [e105, e101, e112, e114, e91])
            | false =>
              cases e75 : c 75 with
              | true =>
                exact go [(105, false), (101, true), (112, false), (114, true), (91, false), (75, true)] (by decide) (by simp [e105, e101, e112, e114, e91, e75])
              | false =>
                exact go [(105, false), (101, true), (112, false), (114, true), (91, false), (75, false)] (by decide) (by simp [e105, e101, e112, e114, e91, e75])
          | false =>
            cases e116 : c 116 with
            | true =>
              exact go [(105, false), (101, true), (112, false), (114, false), (116, true)] (by decide) (by simp [e105, e101, e112, e114, e116])
            | false =>
              cases e120 : c 120 with
              | true =>
                exact go [(105, false), (101, true), (112, false), (114, false), (116, false), (120, true)] (by decide) (by simp [e105, e101, e112, e114, e116, e120])
              | false =>
                exact go [(105, false), (101, true), (112, false), (114, false), (116, false), (120, false)] (by decide) (by simp [e105, e101, e112, e114, e116, e120])
      | false =>
        cases e97 : c 97 with
        | true =>
          cases e114 : c 114 with
          | true =>
            cases e91 : c 91 with
            | true =>
              exact go [(105, false), (101, false), (97, true), (114, true), (91, true)] (by decide) (by simp [e105, e101, e97, e114, e91])
            | false =>
              cases e67 : c 67 with
              | true =>
                exact go [(105, false), (101, false), (97, true), (114, true), (91, false), (67, true)] (by decide) (by simp [e105, e101, e97, e114, e91, e67])
              | false =>
                cases e75 : c 75 with
                | true =>
                  exact go [(105, false), (101, false), (97, true), (114, true), (91, false), (67, false), (75, true)] (by decide) (by simp [e105, e101, e97, e114, e91, e67, e75])
                | false =>
                  exact go [(105, false), (101, false), (97, true), (114, true), (91, false), (67, false), (75, false)] (by decide) (by simp [e105, e101, e97, e114, e91, e67, e75])
          | false =>
            cases e112 : c 112 with
            | true =>
              cases e83 : c 83 with
              | true =>
                exact go [(105, false), (101, false), (97, true), (114, false), (112, true), (83, true)] (by decide) (by simp [e105, e101, e97, e114, e112, e83])
              | false =>
                cases e71 : c 71 with
                | true =>
                  exact go [(105, false), (101, false), (97, true), (114, false), (112, true), (83, false), (71, true)] (by decide) (by simp [e105, e101, e97, e114, e112, e83, e71])
                | false =>
                  exact go [(105, false), (101, false), (97, true), (114, false), (112, true), (83, false), (71, false)] (by decide) (by simp [e105, e101, e97, e114, e112, e83, e71])
            | false =>
              cases e118 : c 118 with
              | true =>
                cases e104 : c 104 with
                | true =>
                  exact go [(105, false), (101, false), (97, true), (114, false), (112, false), (118, true), (104, true)] (by decide) (by simp [e105, e101, e97, e114, e112, e118, e104])
                | false =>
                  cases e110 : c 110 with
                  | true =>
                    exact go [(105, false), (101, false), (97, true), (114, false), (112, false), (118, true), (104, false), (110, true)] (by decide) (by simp [e105, e101, e97, e114, e112, e118, e104, e110])
                  | false =>
                    exact go [(105, false), (101, false), (97, true), (114, false), (112, false), (118, true), (104, false), (110, false)] (by decide) (by simp [e105, e101, e97, e114, e112, e118, e104, e110])
              | false =>
                cases e120 : c 120 with
                | true =>
                  cases e110 : c 110 with
                  | true =>
                    exact go [(105, false), (101, false), (97, true), (114, false), (112, false), (118, false), (120, true), (110, true)] (by decide) (by simp [e105, e101, e97, e114, e112, e118, e120, e110])
                  | false =>
                    cases e108 : c 108 with
                    | true =>
                      exact go [(105, false), (101, false), (97, true), (114, false), (112, false), (118, false), (120, true), (110, false), (108, true)] (by decide) (by simp [e105, e101, e97, e114, e112, e118, e120, e110, e108])
                    | false =>
                      exact go [(105, false), (101, false), (97, true), (114, false), (112, false), (118, false), (120, true), (110, false), (108, false)] (by decide) (by simp [e105, e101, e97, e114, e112, e118, e120, e110, e108])
                | false =>
                  cases e110 : c 110 with
                  | true =>
                    exact go [(105, false), (101, false), (97, true), (114, false), (112, false), (118, false), (120, false), (110, true)] (by decide) (by simp [e105, e101, e97, e114, e112, e118, e120, e110])
                  | false =>
                    exact go [(105, false), (101, false), (97, true), (114, false), (112, false), (118, false), (120, false), (110, false)] (by decide) (by simp [e105, e101, e97, e114, e112, e118, e120, e110])
        | false =>
          cases e99 : c 99 with
          | true =>
            cases e112 : c 112 with
            | true =>
              cases e168 : c 168 with
              | true =>
                exact go [(105, false), (101, false), (97, false), (99, true), (112, true), (168, true)] (by decide) (by simp [e105, e101, e97, e99, e112, e168])
              | false =>
                cases e177 : c 177 with
                | true =>
                  exact go [(105, false), (101, false), (97, false), (99, true), (112, true), (168, false), (177, true)] (by decide) (by simp [e105, e101, e97, e99, e112, e168, e177])
                | false =>
                  exact go [(105, false), (101, false), (97, false), (99, true), (112, true), (168, false), (177, false)] (by decide) (by simp [e105, e101, e97, e99, e112, e168, e177])
            | false =>
              cases e116 : c 116 with
              | true =>
                exact go [(105, false), (101, false), (97, false), (99, true), (112, false), (116, true)] (by decide) (by simp [e105, e101, e97, e99, e112, e116])
              | false =>
                exact go [(105, false), (101, false), (97, false), (99, true), (112, false), (116, false)] (by decide) (by simp [e105, e101, e97, e99, e112, e116])
          | false =>
            cases e118 : c 118 with
            | true =>
              exact go [(105, false), (101, false), (97, false), (99, false), (118, true)] (by decide) (by simp [e105, e101, e97, e99, e118])
            | false =>
              exact go [(105, false), (101, false), (97, false), (99, false), (118, false)] (by decide) (by simp [e105, e101, e97, e99, e118])
  · exact h4 c hl hr h0 ⟨[(145, true), (123, false), (103, false), (115, false), (119, false), (135, false)], by decide, hq⟩ hne hav
  · exact h4 c hl hr h0 ⟨[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true)], by decide, hq⟩ hne hav

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1
