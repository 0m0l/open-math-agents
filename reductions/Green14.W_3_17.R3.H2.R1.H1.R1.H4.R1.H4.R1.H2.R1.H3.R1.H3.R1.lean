import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3` into 2 groups of cubes of one complete refutation tree
(4914997 leaves for the whole red `k = 1` slice). A cube is a list of prescribed cells.
-/

namespace OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1

/-- Red first agreement at `k = 1` on the cubes listed below (2 prescribed cell assignments). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,true),(100,false),(112,true),(135,true),(162,false)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,true),(100,false),(112,false),(124,false),(118,false),(136,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red first agreement at `k = 1` on the cubes listed below (5 prescribed cell assignments). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,true),(155,false),(115,true),(179,true),(112,false),(142,false),(92,false),(82,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,true),(100,false),(112,true),(135,true),(162,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,true),(100,false),(112,false),(124,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,true),(100,false),(112,false),(124,false),(118,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,true),(100,false),(112,false),(124,false),(118,false),(136,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, true), (162, false)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false)]] : List (List (ℕ × Bool))) ++
      ([[(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, false), (82, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, true), (162, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with hF | hF
    · exact h1 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e179 : c 179 = true := hq (179, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e142 : c 142 = false := hq (142, false) (by decide)
    have e92 : c 92 = false := hq (92, false) (by decide)
    have e82 : c 82 = true := hq (82, true) (by decide)
    exact go [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, false), (82, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e112, e142, e92, e82])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = true := hq (151, true) (by decide)
    have e100 : c 100 = false := hq (100, false) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    have e135 : c 135 = true := hq (135, true) (by decide)
    cases e162 : c 162 with
    | true =>
      exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, true), (162, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e100, e112, e135, e162])
    | false =>
      exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, true), (162, false)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e100, e112, e135, e162])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = true := hq (151, true) (by decide)
    have e100 : c 100 = false := hq (100, false) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    cases e124 : c 124 with
    | true =>
      exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124])
    | false =>
      cases e118 : c 118 with
      | true =>
        exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118])
      | false =>
        cases e136 : c 136 with
        | true =>
          exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136])
        | false =>
          exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e100, e112, e124, e118, e136])

end OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
