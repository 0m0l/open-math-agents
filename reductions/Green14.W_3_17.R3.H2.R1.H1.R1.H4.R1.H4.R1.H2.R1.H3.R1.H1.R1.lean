import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1` into 2 groups of cubes of one complete refutation tree
(4914997 leaves for the whole red `k = 1` slice). A cube is a list of prescribed cells.
-/

namespace OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-- Red first agreement at `k = 1` on the cubes listed below (3 prescribed cell assignments). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,true),(123,true),(102,true),(146,false)],
      [(145,true),(123,false),(103,false),(115,false),(119,false),(135,true),(117,true),(91,false),(83,false)],
      [(145,true),(123,false),(103,false),(115,false),(119,false),(135,false),(131,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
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
      [(145,true),(123,false),(103,false),(115,false),(119,true)],
      [(145,true),(123,false),(103,false),(115,false),(119,false),(135,true),(117,true),(91,true)],
      [(145,true),(123,false),(103,false),(115,false),(119,false),(135,true),(117,true),(91,false),(83,true)],
      [(145,true),(123,false),(103,false),(115,false),(119,false),(135,true),(117,false)],
      [(145,true),(123,false),(103,false),(115,false),(119,false),(135,false),(131,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(145, true), (123, true), (102, true), (146, false)], [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, true), (91, false), (83, false)], [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false)]] : List (List (ℕ × Bool))) ++
      ([[(145, true), (123, false), (103, false), (115, false), (119, true)], [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, true), (91, true)], [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, true), (91, false), (83, true)], [(145, true), (123, false), (103, false), (115, false), (119, false), (135, true), (117, false)], [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with hF | hF
    · exact h1 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = true := hq (123, true) (by decide)
    have e102 : c 102 = true := hq (102, true) (by decide)
    have e146 : c 146 = false := hq (146, false) (by decide)
    exact go [(145, true), (123, true), (102, true), (146, false)] (by decide) (by simp [e145, e123, e102, e146])
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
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
        cases e131 : c 131 with
        | true =>
          exact go [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true)] (by decide) (by simp [e145, e123, e103, e115, e119, e135, e131])
        | false =>
          exact go [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false)] (by decide) (by simp [e145, e123, e103, e115, e119, e135, e131])

end OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
