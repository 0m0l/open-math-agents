import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H4` into 2 groups of cubes of one complete refutation tree
(4914997 leaves for the whole red `k = 1` slice). A cube is a list of prescribed cells.
-/

namespace OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1

/-- Red first agreement at `k = 1` on the cubes listed below (3 prescribed cell assignments). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,true),(124,true),(103,false),(91,false),(97,true),(131,false),(143,false),(147,false)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,true),(124,true),(103,false),(91,false),(97,false),(79,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,false),(103,false),(175,true),(97,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red first agreement at `k = 1` on the cubes listed below (7 prescribed cell assignments). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,true),(124,true),(103,false),(91,true),(155,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,true),(124,true),(103,false),(91,true),(155,false),(125,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,true),(124,true),(103,false),(91,false),(97,true),(131,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,true),(124,true),(103,false),(91,false),(97,true),(131,false),(143,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,true),(124,true),(103,false),(91,false),(97,true),(131,false),(143,false),(147,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,false),(103,true),(175,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,false),(103,false),(175,true),(97,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, true), (131, false), (143, false), (147, false)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, false), (79, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, false), (175, true), (97, false)]] : List (List (ℕ × Bool))) ++
      ([[(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, true), (155, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, true), (155, false), (125, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, true), (131, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, true), (131, false), (143, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, true), (131, false), (143, false), (147, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, true), (175, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, false), (175, true), (97, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with hF | hF
    · exact h1 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = false := hq (151, false) (by decide)
    have e163 : c 163 = true := hq (163, true) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e91 : c 91 = true := hq (91, true) (by decide)
    have e155 : c 155 = true := hq (155, true) (by decide)
    exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, true), (155, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e124, e103, e91, e155])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = false := hq (151, false) (by decide)
    have e163 : c 163 = true := hq (163, true) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e91 : c 91 = true := hq (91, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e125 : c 125 = true := hq (125, true) (by decide)
    exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, true), (155, false), (125, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e124, e103, e91, e155, e125])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = false := hq (151, false) (by decide)
    have e163 : c 163 = true := hq (163, true) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e91 : c 91 = false := hq (91, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    cases e131 : c 131 with
    | true =>
      exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, true), (131, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e124, e103, e91, e97, e131])
    | false =>
      cases e143 : c 143 with
      | true =>
        exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, true), (131, false), (143, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e124, e103, e91, e97, e131, e143])
      | false =>
        cases e147 : c 147 with
        | true =>
          exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, true), (131, false), (143, false), (147, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e124, e103, e91, e97, e131, e143, e147])
        | false =>
          exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, true), (131, false), (143, false), (147, false)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e124, e103, e91, e97, e131, e143, e147])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = false := hq (151, false) (by decide)
    have e163 : c 163 = true := hq (163, true) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e91 : c 91 = false := hq (91, false) (by decide)
    have e97 : c 97 = false := hq (97, false) (by decide)
    have e79 : c 79 = true := hq (79, true) (by decide)
    exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, false), (79, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e124, e103, e91, e97, e79])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = false := hq (151, false) (by decide)
    have e163 : c 163 = false := hq (163, false) (by decide)
    have e103 : c 103 = true := hq (103, true) (by decide)
    have e175 : c 175 = true := hq (175, true) (by decide)
    exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, true), (175, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e103, e175])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = false := hq (151, false) (by decide)
    have e163 : c 163 = false := hq (163, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e175 : c 175 = true := hq (175, true) (by decide)
    cases e97 : c 97 with
    | true =>
      exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, false), (175, true), (97, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e103, e175, e97])
    | false =>
      exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, false), (175, true), (97, false)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e103, e175, e97])

end OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
