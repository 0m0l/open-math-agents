import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2` into 2 groups of cubes of one complete refutation tree
(4914997 leaves for the whole red `k = 1` slice). A cube is a list of prescribed cells.
-/

namespace OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-- Red first agreement at `k = 1` on the cubes listed below (2 prescribed cell assignments). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,true),(100,true),(97,false),(85,false),(73,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,true),(100,true),(97,false),(85,false),(73,false),(61,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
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
      [(145,true),(123,true),(102,true),(146,true)],
      [(145,true),(123,true),(102,false),(122,false)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,true),(100,true),(97,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,true),(100,true),(97,false),(85,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,true),(100,true),(97,false),(85,false),(73,false),(61,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false)]] : List (List (ℕ × Bool))) ++
      ([[(145, true), (123, true), (102, true), (146, true)], [(145, true), (123, true), (102, false), (122, false)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with hF | hF
    · exact h1 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = true := hq (123, true) (by decide)
    have e102 : c 102 = true := hq (102, true) (by decide)
    have e146 : c 146 = true := hq (146, true) (by decide)
    exact go [(145, true), (123, true), (102, true), (146, true)] (by decide) (by simp [e145, e123, e102, e146])
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = true := hq (123, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    exact go [(145, true), (123, true), (102, false), (122, false)] (by decide) (by simp [e145, e123, e102, e122])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = true := hq (151, true) (by decide)
    have e100 : c 100 = true := hq (100, true) (by decide)
    cases e97 : c 97 with
    | true =>
      exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e100, e97])
    | false =>
      cases e85 : c 85 with
      | true =>
        exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85])
      | false =>
        cases e73 : c 73 with
        | true =>
          exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73])
        | false =>
          cases e61 : c 61 with
          | true =>
            exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61])
          | false =>
            exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e100, e97, e85, e73, e61])

end OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
