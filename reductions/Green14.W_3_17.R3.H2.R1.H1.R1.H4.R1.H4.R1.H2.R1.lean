import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H2` into 4 groups of cubes of one complete refutation tree
(4914997 leaves for the whole red `k = 1` slice). A cube is a list of prescribed cells.
-/

namespace OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

/-- Red first agreement at `k = 1` on the cubes listed below (3 prescribed cell assignments). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,true),(155,true)],
      [(145,false),(133,true),(155,false),(115,true),(179,true),(112,false),(142,true)],
      [(145,false),(133,false),(121,false),(115,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red first agreement at `k = 1` on the cubes listed below (2 prescribed cell assignments). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,true),(155,false),(115,true),(179,false),(95,false),(158,false),(144,false),(116,false)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red first agreement at `k = 1` on the cubes listed below (3 prescribed cell assignments). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,true)],
      [(145,false),(133,true),(155,false),(115,true),(179,true),(112,false),(142,false),(92,false)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red first agreement at `k = 1` on the cubes listed below (9 prescribed cell assignments). -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,true),(155,false),(115,true),(179,true),(112,true)],
      [(145,false),(133,true),(155,false),(115,true),(179,true),(112,false),(142,false),(92,true)],
      [(145,false),(133,true),(155,false),(115,true),(179,false),(95,true)],
      [(145,false),(133,true),(155,false),(115,true),(179,false),(95,false),(158,true)],
      [(145,false),(133,true),(155,false),(115,true),(179,false),(95,false),(158,false),(144,true)],
      [(145,false),(133,true),(155,false),(115,true),(179,false),(95,false),(158,false),(144,false),(116,true)],
      [(145,false),(133,true),(155,false),(115,false)],
      [(145,false),(133,false),(121,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 c hl hr h0 hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(145, false), (133, true), (155, true)], [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true)], [(145, false), (133, false), (121, false), (115, true)]] : List (List (ℕ × Bool))) ++
      ([[(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, false), (116, false)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false)]] : List (List (ℕ × Bool))) ++
      ([[(145, true)], [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, false)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true)]] : List (List (ℕ × Bool))) ++
      ([[(145, false), (133, true), (155, false), (115, true), (179, true), (112, true)], [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, true)], [(145, false), (133, true), (155, false), (115, true), (179, false), (95, true)], [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, true)], [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, true)], [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, false), (116, true)], [(145, false), (133, true), (155, false), (115, false)], [(145, false), (133, false), (121, true)], [(145, false), (133, false), (121, false), (115, false), (157, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF | hF) | hF) | hF
    · exact h1 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h3 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h4 c hl hr h0 ⟨F, hF, hq⟩ hne hav
  cases e145 : c 145 with
  | true =>
    exact go [(145, true)] (by decide) (by simp [e145])
  | false =>
    cases e133 : c 133 with
    | true =>
      cases e155 : c 155 with
      | true =>
        exact go [(145, false), (133, true), (155, true)] (by decide) (by simp [e145, e133, e155])
      | false =>
        cases e115 : c 115 with
        | true =>
          cases e179 : c 179 with
          | true =>
            cases e112 : c 112 with
            | true =>
              exact go [(145, false), (133, true), (155, false), (115, true), (179, true), (112, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e112])
            | false =>
              cases e142 : c 142 with
              | true =>
                exact go [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e112, e142])
              | false =>
                cases e92 : c 92 with
                | true =>
                  exact go [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e112, e142, e92])
                | false =>
                  exact go [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, false)] (by decide) (by simp [e145, e133, e155, e115, e179, e112, e142, e92])
          | false =>
            cases e95 : c 95 with
            | true =>
              exact go [(145, false), (133, true), (155, false), (115, true), (179, false), (95, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e95])
            | false =>
              cases e158 : c 158 with
              | true =>
                exact go [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e95, e158])
              | false =>
                cases e144 : c 144 with
                | true =>
                  exact go [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e95, e158, e144])
                | false =>
                  cases e116 : c 116 with
                  | true =>
                    exact go [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, false), (116, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e95, e158, e144, e116])
                  | false =>
                    exact go [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, false), (116, false)] (by decide) (by simp [e145, e133, e155, e115, e179, e95, e158, e144, e116])
        | false =>
          exact go [(145, false), (133, true), (155, false), (115, false)] (by decide) (by simp [e145, e133, e155, e115])
    | false =>
      cases e121 : c 121 with
      | true =>
        exact go [(145, false), (133, false), (121, true)] (by decide) (by simp [e145, e133, e121])
      | false =>
        cases e115 : c 115 with
        | true =>
          exact go [(145, false), (133, false), (121, false), (115, true)] (by decide) (by simp [e145, e133, e121, e115])
        | false =>
          cases e157 : c 157 with
          | true =>
            exact go [(145, false), (133, false), (121, false), (115, false), (157, true)] (by decide) (by simp [e145, e133, e121, e115, e157])
          | false =>
            cases e151 : c 151 with
            | true =>
              exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151])
            | false =>
              exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false)] (by decide) (by simp [e145, e133, e121, e115, e157, e151])

end OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
