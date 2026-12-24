import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1` into 4 groups of cubes of one complete refutation tree
(4914997 leaves for the whole red `k = 1` slice). A cube is a list of prescribed cells.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-- Red first agreement at `k = 1` on the cubes listed below (4 prescribed cell assignments). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,true),(155,true)],
      [(145,false),(133,true),(155,false),(115,true),(179,true),(112,false),(142,true),(67,false),(92,false),(82,false),(62,false)],
      [(145,false),(133,false),(121,false),(115,true),(181,true),(163,true)],
      [(145,false),(133,false),(121,false),(115,true),(181,false),(163,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red first agreement at `k = 1` on the cubes listed below (3 prescribed cell assignments). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,false),(121,false),(115,true),(181,false),(163,false),(157,false),(151,false),(160,true),(175,false),(211,false),(193,true),(131,false),(111,false)],
      [(145,false),(133,false),(121,false),(115,true),(181,false),(163,false),(157,false),(151,false),(160,true),(175,false),(211,false),(193,false),(217,false)],
      [(145,false),(133,false),(121,false),(115,true),(181,false),(163,false),(157,false),(151,false),(160,false),(142,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red first agreement at `k = 1` on the cubes listed below (2 prescribed cell assignments). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,false),(121,false),(115,true),(181,false),(163,false),(157,false),(151,true)],
      [(145,false),(133,false),(121,false),(115,true),(181,false),(163,false),(157,false),(151,false),(160,false),(142,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red first agreement at `k = 1` on the cubes listed below (11 prescribed cell assignments). -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,true),(155,false),(115,true),(179,true),(112,false),(142,true),(67,true)],
      [(145,false),(133,true),(155,false),(115,true),(179,true),(112,false),(142,true),(67,false),(92,true)],
      [(145,false),(133,true),(155,false),(115,true),(179,true),(112,false),(142,true),(67,false),(92,false),(82,true)],
      [(145,false),(133,true),(155,false),(115,true),(179,true),(112,false),(142,true),(67,false),(92,false),(82,false),(62,true)],
      [(145,false),(133,false),(121,false),(115,true),(181,true),(163,false)],
      [(145,false),(133,false),(121,false),(115,true),(181,false),(163,false),(157,true)],
      [(145,false),(133,false),(121,false),(115,true),(181,false),(163,false),(157,false),(151,false),(160,true),(175,true)],
      [(145,false),(133,false),(121,false),(115,true),(181,false),(163,false),(157,false),(151,false),(160,true),(175,false),(211,true)],
      [(145,false),(133,false),(121,false),(115,true),(181,false),(163,false),(157,false),(151,false),(160,true),(175,false),(211,false),(193,true),(131,true)],
      [(145,false),(133,false),(121,false),(115,true),(181,false),(163,false),(157,false),(151,false),(160,true),(175,false),(211,false),(193,true),(131,false),(111,true)],
      [(145,false),(133,false),(121,false),(115,true),(181,false),(163,false),(157,false),(151,false),(160,true),(175,false),(211,false),(193,false),(217,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(145, false), (133, true), (155, true)], [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, false), (92, false), (82, false), (62, false)], [(145, false), (133, false), (121, false), (115, true), (181, true), (163, true)], [(145, false), (133, false), (121, false), (115, true), (181, false), (163, true)]] : List (List (ℕ × Bool))) ++
      ([[(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, true), (131, false), (111, false)], [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, false), (217, false)], [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, false), (142, false)]] : List (List (ℕ × Bool))) ++
      ([[(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, true)], [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, false), (142, true)]] : List (List (ℕ × Bool))) ++
      ([[(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, true)], [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, false), (92, true)], [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, false), (92, false), (82, true)], [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, false), (92, false), (82, false), (62, true)], [(145, false), (133, false), (121, false), (115, true), (181, true), (163, false)], [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, true)], [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, true)], [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, true)], [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, true), (131, true)], [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, true), (131, false), (111, true)], [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, false), (217, true)]] : List (List (ℕ × Bool))) →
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
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = true := hq (155, true) (by decide)
    exact go [(145, false), (133, true), (155, true)] (by decide) (by simp [e145, e133, e155])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e179 : c 179 = true := hq (179, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e142 : c 142 = true := hq (142, true) (by decide)
    cases e67 : c 67 with
    | true =>
      exact go [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e112, e142, e67])
    | false =>
      cases e92 : c 92 with
      | true =>
        exact go [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, false), (92, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e112, e142, e67, e92])
      | false =>
        cases e82 : c 82 with
        | true =>
          exact go [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, false), (92, false), (82, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e112, e142, e67, e92, e82])
        | false =>
          cases e62 : c 62 with
          | true =>
            exact go [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, false), (92, false), (82, false), (62, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e112, e142, e67, e92, e82, e62])
          | false =>
            exact go [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, false), (92, false), (82, false), (62, false)] (by decide) (by simp [e145, e133, e155, e115, e179, e112, e142, e67, e92, e82, e62])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    cases e181 : c 181 with
    | true =>
      cases e163 : c 163 with
      | true =>
        exact go [(145, false), (133, false), (121, false), (115, true), (181, true), (163, true)] (by decide) (by simp [e145, e133, e121, e115, e181, e163])
      | false =>
        exact go [(145, false), (133, false), (121, false), (115, true), (181, true), (163, false)] (by decide) (by simp [e145, e133, e121, e115, e181, e163])
    | false =>
      cases e163 : c 163 with
      | true =>
        exact go [(145, false), (133, false), (121, false), (115, true), (181, false), (163, true)] (by decide) (by simp [e145, e133, e121, e115, e181, e163])
      | false =>
        cases e157 : c 157 with
        | true =>
          exact go [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, true)] (by decide) (by simp [e145, e133, e121, e115, e181, e163, e157])
        | false =>
          cases e151 : c 151 with
          | true =>
            exact go [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, true)] (by decide) (by simp [e145, e133, e121, e115, e181, e163, e157, e151])
          | false =>
            cases e160 : c 160 with
            | true =>
              cases e175 : c 175 with
              | true =>
                exact go [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, true)] (by decide) (by simp [e145, e133, e121, e115, e181, e163, e157, e151, e160, e175])
              | false =>
                cases e211 : c 211 with
                | true =>
                  exact go [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, true)] (by decide) (by simp [e145, e133, e121, e115, e181, e163, e157, e151, e160, e175, e211])
                | false =>
                  cases e193 : c 193 with
                  | true =>
                    cases e131 : c 131 with
                    | true =>
                      exact go [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, true), (131, true)] (by decide) (by simp [e145, e133, e121, e115, e181, e163, e157, e151, e160, e175, e211, e193, e131])
                    | false =>
                      cases e111 : c 111 with
                      | true =>
                        exact go [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, true), (131, false), (111, true)] (by decide) (by simp [e145, e133, e121, e115, e181, e163, e157, e151, e160, e175, e211, e193, e131, e111])
                      | false =>
                        exact go [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, true), (131, false), (111, false)] (by decide) (by simp [e145, e133, e121, e115, e181, e163, e157, e151, e160, e175, e211, e193, e131, e111])
                  | false =>
                    cases e217 : c 217 with
                    | true =>
                      exact go [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, false), (217, true)] (by decide) (by simp [e145, e133, e121, e115, e181, e163, e157, e151, e160, e175, e211, e193, e217])
                    | false =>
                      exact go [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, false), (217, false)] (by decide) (by simp [e145, e133, e121, e115, e181, e163, e157, e151, e160, e175, e211, e193, e217])
            | false =>
              cases e142 : c 142 with
              | true =>
                exact go [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, false), (142, true)] (by decide) (by simp [e145, e133, e121, e115, e181, e163, e157, e151, e160, e142])
              | false =>
                exact go [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, false), (142, false)] (by decide) (by simp [e145, e133, e121, e115, e181, e163, e157, e151, e160, e142])

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
