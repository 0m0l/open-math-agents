import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H4.R1.H1` into 2 groups of cubes of one complete refutation tree
(4914997 leaves for the whole red `k = 1` slice). A cube is a list of prescribed cells.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1

/-- Red first agreement at `k = 1` on the cubes listed below (3 prescribed cell assignments). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,true),(155,false),(115,false),(175,true),(99,false),(147,false)],
      [(145,false),(133,true),(155,false),(115,false),(175,false),(135,false),(140,true),(159,false),(119,false),(143,false)],
      [(145,false),(133,true),(155,false),(115,false),(175,false),(135,false),(140,false),(160,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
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
      [(145,false),(133,true),(155,false),(115,false),(175,true),(99,false),(147,true),(103,false)],
      [(145,false),(133,true),(155,false),(115,false),(175,false),(135,true)],
      [(145,false),(133,true),(155,false),(115,false),(175,false),(135,false),(140,true),(159,true)],
      [(145,false),(133,true),(155,false),(115,false),(175,false),(135,false),(140,true),(159,false),(119,true)],
      [(145,false),(133,true),(155,false),(115,false),(175,false),(135,false),(140,true),(159,false),(119,false),(143,true)],
      [(145,false),(133,true),(155,false),(115,false),(175,false),(135,false),(140,false),(160,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(145, false), (133, true), (155, false), (115, false), (175, true), (99, false), (147, false)], [(145, false), (133, true), (155, false), (115, false), (175, false), (135, false), (140, true), (159, false), (119, false), (143, false)], [(145, false), (133, true), (155, false), (115, false), (175, false), (135, false), (140, false), (160, false)]] : List (List (ℕ × Bool))) ++
      ([[(145, false), (133, true), (155, false), (115, false), (175, true), (99, false), (147, true), (103, false)], [(145, false), (133, true), (155, false), (115, false), (175, false), (135, true)], [(145, false), (133, true), (155, false), (115, false), (175, false), (135, false), (140, true), (159, true)], [(145, false), (133, true), (155, false), (115, false), (175, false), (135, false), (140, true), (159, false), (119, true)], [(145, false), (133, true), (155, false), (115, false), (175, false), (135, false), (140, true), (159, false), (119, false), (143, true)], [(145, false), (133, true), (155, false), (115, false), (175, false), (135, false), (140, false), (160, true)]] : List (List (ℕ × Bool))) →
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
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e175 : c 175 = true := hq (175, true) (by decide)
    have e99 : c 99 = false := hq (99, false) (by decide)
    have e147 : c 147 = true := hq (147, true) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    exact go [(145, false), (133, true), (155, false), (115, false), (175, true), (99, false), (147, true), (103, false)] (by decide) (by simp [e145, e133, e155, e115, e175, e99, e147, e103])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e175 : c 175 = true := hq (175, true) (by decide)
    have e99 : c 99 = false := hq (99, false) (by decide)
    have e147 : c 147 = false := hq (147, false) (by decide)
    exact go [(145, false), (133, true), (155, false), (115, false), (175, true), (99, false), (147, false)] (by decide) (by simp [e145, e133, e155, e115, e175, e99, e147])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e175 : c 175 = false := hq (175, false) (by decide)
    cases e135 : c 135 with
    | true =>
      exact go [(145, false), (133, true), (155, false), (115, false), (175, false), (135, true)] (by decide) (by simp [e145, e133, e155, e115, e175, e135])
    | false =>
      cases e140 : c 140 with
      | true =>
        cases e159 : c 159 with
        | true =>
          exact go [(145, false), (133, true), (155, false), (115, false), (175, false), (135, false), (140, true), (159, true)] (by decide) (by simp [e145, e133, e155, e115, e175, e135, e140, e159])
        | false =>
          cases e119 : c 119 with
          | true =>
            exact go [(145, false), (133, true), (155, false), (115, false), (175, false), (135, false), (140, true), (159, false), (119, true)] (by decide) (by simp [e145, e133, e155, e115, e175, e135, e140, e159, e119])
          | false =>
            cases e143 : c 143 with
            | true =>
              exact go [(145, false), (133, true), (155, false), (115, false), (175, false), (135, false), (140, true), (159, false), (119, false), (143, true)] (by decide) (by simp [e145, e133, e155, e115, e175, e135, e140, e159, e119, e143])
            | false =>
              exact go [(145, false), (133, true), (155, false), (115, false), (175, false), (135, false), (140, true), (159, false), (119, false), (143, false)] (by decide) (by simp [e145, e133, e155, e115, e175, e135, e140, e159, e119, e143])
      | false =>
        cases e160 : c 160 with
        | true =>
          exact go [(145, false), (133, true), (155, false), (115, false), (175, false), (135, false), (140, false), (160, true)] (by decide) (by simp [e145, e133, e155, e115, e175, e135, e140, e160])
        | false =>
          exact go [(145, false), (133, true), (155, false), (115, false), (175, false), (135, false), (140, false), (160, false)] (by decide) (by simp [e145, e133, e155, e115, e175, e135, e140, e160])

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1
