import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1.H4` into 4 groups of cubes of one complete refutation tree
(4914997 leaves for the whole red `k = 1` slice). A cube is a list of prescribed cells.
-/

namespace OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1

/-- Red first agreement at `k = 1` on the cubes listed below (3 prescribed cell assignments). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,true),(155,false),(115,false),(175,true),(99,false),(147,true),(103,false)],
      [(145,false),(133,true),(155,false),(115,false),(175,true),(99,false),(147,false)],
      [(145,false),(133,true),(155,false),(115,false),(175,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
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
      [(145,false),(133,true),(155,false),(115,true),(179,false),(95,false),(158,false),(144,true),(167,false)],
      [(145,false),(133,false),(121,false),(115,false),(157,true),(103,true),(135,false),(140,false)],
      [(145,false),(133,false),(121,false),(115,false),(157,true),(103,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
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
      [(145,false),(133,false),(121,true),(155,true),(95,false),(99,false)],
      [(145,false),(133,false),(121,true),(155,false),(115,false),(160,false)],
      [(145,false),(133,false),(121,false),(115,false),(157,true),(103,true),(135,false),(140,true),(147,false),(163,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red first agreement at `k = 1` on the cubes listed below (15 prescribed cell assignments). -/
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
      [(145,false),(133,true),(155,false),(115,true),(179,false),(95,false),(158,false),(144,true),(167,true)],
      [(145,false),(133,true),(155,false),(115,true),(179,false),(95,false),(158,false),(144,false),(116,true)],
      [(145,false),(133,true),(155,false),(115,false),(175,true),(99,true)],
      [(145,false),(133,true),(155,false),(115,false),(175,true),(99,false),(147,true),(103,true)],
      [(145,false),(133,false),(121,true),(155,true),(95,true)],
      [(145,false),(133,false),(121,true),(155,true),(95,false),(99,true)],
      [(145,false),(133,false),(121,true),(155,false),(115,true)],
      [(145,false),(133,false),(121,true),(155,false),(115,false),(160,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,true),(103,true),(135,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,true),(103,true),(135,false),(140,true),(147,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,true),(103,true),(135,false),(140,true),(147,false),(163,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(145, false), (133, true), (155, false), (115, false), (175, true), (99, false), (147, true), (103, false)], [(145, false), (133, true), (155, false), (115, false), (175, true), (99, false), (147, false)], [(145, false), (133, true), (155, false), (115, false), (175, false)]] : List (List (ℕ × Bool))) ++
      ([[(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, true), (167, false)], [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, false), (140, false)], [(145, false), (133, false), (121, false), (115, false), (157, true), (103, false)]] : List (List (ℕ × Bool))) ++
      ([[(145, false), (133, false), (121, true), (155, true), (95, false), (99, false)], [(145, false), (133, false), (121, true), (155, false), (115, false), (160, false)], [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, false), (140, true), (147, false), (163, false)]] : List (List (ℕ × Bool))) ++
      ([[(145, false), (133, true), (155, false), (115, true), (179, true), (112, true)], [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, true)], [(145, false), (133, true), (155, false), (115, true), (179, false), (95, true)], [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, true)], [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, true), (167, true)], [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, false), (116, true)], [(145, false), (133, true), (155, false), (115, false), (175, true), (99, true)], [(145, false), (133, true), (155, false), (115, false), (175, true), (99, false), (147, true), (103, true)], [(145, false), (133, false), (121, true), (155, true), (95, true)], [(145, false), (133, false), (121, true), (155, true), (95, false), (99, true)], [(145, false), (133, false), (121, true), (155, false), (115, true)], [(145, false), (133, false), (121, true), (155, false), (115, false), (160, true)], [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, true)], [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, false), (140, true), (147, true)], [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, false), (140, true), (147, false), (163, true)]] : List (List (ℕ × Bool))) →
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
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e179 : c 179 = true := hq (179, true) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    exact go [(145, false), (133, true), (155, false), (115, true), (179, true), (112, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e112])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e179 : c 179 = true := hq (179, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e142 : c 142 = false := hq (142, false) (by decide)
    have e92 : c 92 = true := hq (92, true) (by decide)
    exact go [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e112, e142, e92])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e179 : c 179 = false := hq (179, false) (by decide)
    have e95 : c 95 = true := hq (95, true) (by decide)
    exact go [(145, false), (133, true), (155, false), (115, true), (179, false), (95, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e95])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e179 : c 179 = false := hq (179, false) (by decide)
    have e95 : c 95 = false := hq (95, false) (by decide)
    have e158 : c 158 = true := hq (158, true) (by decide)
    exact go [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e95, e158])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e179 : c 179 = false := hq (179, false) (by decide)
    have e95 : c 95 = false := hq (95, false) (by decide)
    have e158 : c 158 = false := hq (158, false) (by decide)
    have e144 : c 144 = true := hq (144, true) (by decide)
    cases e167 : c 167 with
    | true =>
      exact go [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, true), (167, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e95, e158, e144, e167])
    | false =>
      exact go [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, true), (167, false)] (by decide) (by simp [e145, e133, e155, e115, e179, e95, e158, e144, e167])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e179 : c 179 = false := hq (179, false) (by decide)
    have e95 : c 95 = false := hq (95, false) (by decide)
    have e158 : c 158 = false := hq (158, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    exact go [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, false), (116, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e95, e158, e144, e116])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    cases e175 : c 175 with
    | true =>
      cases e99 : c 99 with
      | true =>
        exact go [(145, false), (133, true), (155, false), (115, false), (175, true), (99, true)] (by decide) (by simp [e145, e133, e155, e115, e175, e99])
      | false =>
        cases e147 : c 147 with
        | true =>
          cases e103 : c 103 with
          | true =>
            exact go [(145, false), (133, true), (155, false), (115, false), (175, true), (99, false), (147, true), (103, true)] (by decide) (by simp [e145, e133, e155, e115, e175, e99, e147, e103])
          | false =>
            exact go [(145, false), (133, true), (155, false), (115, false), (175, true), (99, false), (147, true), (103, false)] (by decide) (by simp [e145, e133, e155, e115, e175, e99, e147, e103])
        | false =>
          exact go [(145, false), (133, true), (155, false), (115, false), (175, true), (99, false), (147, false)] (by decide) (by simp [e145, e133, e155, e115, e175, e99, e147])
    | false =>
      exact go [(145, false), (133, true), (155, false), (115, false), (175, false)] (by decide) (by simp [e145, e133, e155, e115, e175])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = true := hq (121, true) (by decide)
    cases e155 : c 155 with
    | true =>
      cases e95 : c 95 with
      | true =>
        exact go [(145, false), (133, false), (121, true), (155, true), (95, true)] (by decide) (by simp [e145, e133, e121, e155, e95])
      | false =>
        cases e99 : c 99 with
        | true =>
          exact go [(145, false), (133, false), (121, true), (155, true), (95, false), (99, true)] (by decide) (by simp [e145, e133, e121, e155, e95, e99])
        | false =>
          exact go [(145, false), (133, false), (121, true), (155, true), (95, false), (99, false)] (by decide) (by simp [e145, e133, e121, e155, e95, e99])
    | false =>
      cases e115 : c 115 with
      | true =>
        exact go [(145, false), (133, false), (121, true), (155, false), (115, true)] (by decide) (by simp [e145, e133, e121, e155, e115])
      | false =>
        cases e160 : c 160 with
        | true =>
          exact go [(145, false), (133, false), (121, true), (155, false), (115, false), (160, true)] (by decide) (by simp [e145, e133, e121, e155, e115, e160])
        | false =>
          exact go [(145, false), (133, false), (121, true), (155, false), (115, false), (160, false)] (by decide) (by simp [e145, e133, e121, e155, e115, e160])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = true := hq (157, true) (by decide)
    cases e103 : c 103 with
    | true =>
      cases e135 : c 135 with
      | true =>
        exact go [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e103, e135])
      | false =>
        cases e140 : c 140 with
        | true =>
          cases e147 : c 147 with
          | true =>
            exact go [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, false), (140, true), (147, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e103, e135, e140, e147])
          | false =>
            cases e163 : c 163 with
            | true =>
              exact go [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, false), (140, true), (147, false), (163, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e103, e135, e140, e147, e163])
            | false =>
              exact go [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, false), (140, true), (147, false), (163, false)] (by decide) (by simp [e145, e133, e121, e115, e157, e103, e135, e140, e147, e163])
        | false =>
          exact go [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, false), (140, false)] (by decide) (by simp [e145, e133, e121, e115, e157, e103, e135, e140])
    | false =>
      exact go [(145, false), (133, false), (121, false), (115, false), (157, true), (103, false)] (by decide) (by simp [e145, e133, e121, e115, e157, e103])

end OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1
