import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3` into 2 groups of cubes of one complete refutation tree
(4914997 leaves for the whole red `k = 1` slice). A cube is a list of prescribed cells.
-/

namespace OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1

/-- Red first agreement at `k = 1` on the cubes listed below (2 prescribed cell assignments). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,false),(121,true),(155,false),(115,false),(160,false),(140,false),(120,true),(154,false),(142,false)],
      [(145,false),(133,false),(121,true),(155,false),(115,false),(160,false),(140,false),(120,false),(165,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red first agreement at `k = 1` on the cubes listed below (6 prescribed cell assignments). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,false),(121,true),(155,true),(95,false),(99,false)],
      [(145,false),(133,false),(121,true),(155,false),(115,false),(160,false),(140,true)],
      [(145,false),(133,false),(121,true),(155,false),(115,false),(160,false),(140,false),(120,true),(154,true)],
      [(145,false),(133,false),(121,true),(155,false),(115,false),(160,false),(140,false),(120,true),(154,false),(142,true)],
      [(145,false),(133,false),(121,true),(155,false),(115,false),(160,false),(140,false),(120,false),(165,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,true),(103,true),(135,false),(140,true),(147,false),(163,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(145, false), (133, false), (121, true), (155, false), (115, false), (160, false), (140, false), (120, true), (154, false), (142, false)], [(145, false), (133, false), (121, true), (155, false), (115, false), (160, false), (140, false), (120, false), (165, false)]] : List (List (ℕ × Bool))) ++
      ([[(145, false), (133, false), (121, true), (155, true), (95, false), (99, false)], [(145, false), (133, false), (121, true), (155, false), (115, false), (160, false), (140, true)], [(145, false), (133, false), (121, true), (155, false), (115, false), (160, false), (140, false), (120, true), (154, true)], [(145, false), (133, false), (121, true), (155, false), (115, false), (160, false), (140, false), (120, true), (154, false), (142, true)], [(145, false), (133, false), (121, true), (155, false), (115, false), (160, false), (140, false), (120, false), (165, true)], [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, false), (140, true), (147, false), (163, false)]] : List (List (ℕ × Bool))) →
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
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = true := hq (121, true) (by decide)
    have e155 : c 155 = true := hq (155, true) (by decide)
    have e95 : c 95 = false := hq (95, false) (by decide)
    have e99 : c 99 = false := hq (99, false) (by decide)
    exact go [(145, false), (133, false), (121, true), (155, true), (95, false), (99, false)] (by decide) (by simp [e145, e133, e121, e155, e95, e99])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = true := hq (121, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e160 : c 160 = false := hq (160, false) (by decide)
    cases e140 : c 140 with
    | true =>
      exact go [(145, false), (133, false), (121, true), (155, false), (115, false), (160, false), (140, true)] (by decide) (by simp [e145, e133, e121, e155, e115, e160, e140])
    | false =>
      cases e120 : c 120 with
      | true =>
        cases e154 : c 154 with
        | true =>
          exact go [(145, false), (133, false), (121, true), (155, false), (115, false), (160, false), (140, false), (120, true), (154, true)] (by decide) (by simp [e145, e133, e121, e155, e115, e160, e140, e120, e154])
        | false =>
          cases e142 : c 142 with
          | true =>
            exact go [(145, false), (133, false), (121, true), (155, false), (115, false), (160, false), (140, false), (120, true), (154, false), (142, true)] (by decide) (by simp [e145, e133, e121, e155, e115, e160, e140, e120, e154, e142])
          | false =>
            exact go [(145, false), (133, false), (121, true), (155, false), (115, false), (160, false), (140, false), (120, true), (154, false), (142, false)] (by decide) (by simp [e145, e133, e121, e155, e115, e160, e140, e120, e154, e142])
      | false =>
        cases e165 : c 165 with
        | true =>
          exact go [(145, false), (133, false), (121, true), (155, false), (115, false), (160, false), (140, false), (120, false), (165, true)] (by decide) (by simp [e145, e133, e121, e155, e115, e160, e140, e120, e165])
        | false =>
          exact go [(145, false), (133, false), (121, true), (155, false), (115, false), (160, false), (140, false), (120, false), (165, false)] (by decide) (by simp [e145, e133, e121, e155, e115, e160, e140, e120, e165])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = true := hq (157, true) (by decide)
    have e103 : c 103 = true := hq (103, true) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    have e140 : c 140 = true := hq (140, true) (by decide)
    have e147 : c 147 = false := hq (147, false) (by decide)
    have e163 : c 163 = false := hq (163, false) (by decide)
    exact go [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, false), (140, true), (147, false), (163, false)] (by decide) (by simp [e145, e133, e121, e115, e157, e103, e135, e140, e147, e163])

end OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1
