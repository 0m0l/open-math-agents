import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2` into 2 groups of cubes of one complete refutation tree
(4914997 leaves for the whole red `k = 1` slice). A cube is a list of prescribed cells.
-/

namespace OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-- Red first agreement at `k = 1` on the cubes listed below (3 prescribed cell assignments). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 1) = true →
    c (150 - 1) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,true),(124,false),(136,true),(103,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,true),(124,false),(136,true),(103,false),(119,false),(131,false),(111,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,false),(103,true),(175,false),(181,false),(187,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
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
      [(145,false),(133,true),(155,false),(115,true),(179,false),(95,false),(158,false),(144,false),(116,false),(172,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,true),(124,true),(103,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,true),(124,false),(136,true),(103,false),(119,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,true),(124,false),(136,true),(103,false),(119,false),(131,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,true),(124,false),(136,true),(103,false),(119,false),(131,false),(111,false)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,false),(103,true),(175,false),(181,true)],
      [(145,false),(133,false),(121,false),(115,false),(157,false),(151,false),(163,false),(103,true),(175,false),(181,false),(187,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, false), (119, false), (131, false), (111, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, true), (175, false), (181, false), (187, false)]] : List (List (ℕ × Bool))) ++
      ([[(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, false), (116, false), (172, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, false), (119, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, false), (119, false), (131, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, false), (119, false), (131, false), (111, false)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, true), (175, false), (181, true)], [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, true), (175, false), (181, false), (187, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with hF | hF
    · exact h1 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e179 : c 179 = false := hq (179, false) (by decide)
    have e95 : c 95 = false := hq (95, false) (by decide)
    have e158 : c 158 = false := hq (158, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e172 : c 172 = true := hq (172, true) (by decide)
    exact go [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, false), (116, false), (172, true)] (by decide) (by simp [e145, e133, e155, e115, e179, e95, e158, e144, e116, e172])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = false := hq (151, false) (by decide)
    have e163 : c 163 = true := hq (163, true) (by decide)
    have e124 : c 124 = true := hq (124, true) (by decide)
    have e103 : c 103 = true := hq (103, true) (by decide)
    exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e124, e103])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = false := hq (151, false) (by decide)
    have e163 : c 163 = true := hq (163, true) (by decide)
    have e124 : c 124 = false := hq (124, false) (by decide)
    have e136 : c 136 = true := hq (136, true) (by decide)
    cases e103 : c 103 with
    | true =>
      exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e124, e136, e103])
    | false =>
      cases e119 : c 119 with
      | true =>
        exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, false), (119, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e124, e136, e103, e119])
      | false =>
        cases e131 : c 131 with
        | true =>
          exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, false), (119, false), (131, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e124, e136, e103, e119, e131])
        | false =>
          cases e111 : c 111 with
          | true =>
            exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, false), (119, false), (131, false), (111, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e124, e136, e103, e119, e131, e111])
          | false =>
            exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, false), (119, false), (131, false), (111, false)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e124, e136, e103, e119, e131, e111])
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = false := hq (133, false) (by decide)
    have e121 : c 121 = false := hq (121, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e157 : c 157 = false := hq (157, false) (by decide)
    have e151 : c 151 = false := hq (151, false) (by decide)
    have e163 : c 163 = false := hq (163, false) (by decide)
    have e103 : c 103 = true := hq (103, true) (by decide)
    have e175 : c 175 = false := hq (175, false) (by decide)
    cases e181 : c 181 with
    | true =>
      exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, true), (175, false), (181, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e103, e175, e181])
    | false =>
      cases e187 : c 187 with
      | true =>
        exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, true), (175, false), (181, false), (187, true)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e103, e175, e181, e187])
      | false =>
        exact go [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, true), (175, false), (181, false), (187, false)] (by decide) (by simp [e145, e133, e121, e115, e157, e151, e163, e103, e175, e181, e187])

end OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
