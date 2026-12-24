import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-!
Splits `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2.R1.H3` into 2 groups of cubes of the complete `k = 4` blue refutation tree
so each group's kernel-checked `reject4` certificate stays strictly under the 512 KiB proof limit.
-/

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1

/-- Blue first agreement at `k = 4` on group 1 (2 prescribed partial colourings). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, false), (90, true), (190, false)],
      [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, false), (90, true), (190, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 4` on group 2 (2 prescribed partial colourings). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, true)],
      [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, false), (90, true), (190, false)], [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, false), (90, true), (190, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, true)], [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with (hF1 | hF2)
    · exact h1 c hl hr h0 ⟨F, hF1, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF2, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e142 : c 142 = false := hq (142, false) (by decide)
    have e126 : c 126 = false := hq (126, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    have e98 : c 98 = false := hq (98, false) (by decide)
    have e86 : c 86 = false := hq (86, false) (by decide)
    have e82 : c 82 = false := hq (82, false) (by decide)
    have e78 : c 78 = false := hq (78, false) (by decide)
    have e74 : c 74 = false := hq (74, false) (by decide)
    have e194 : c 194 = false := hq (194, false) (by decide)
    have e90 : c 90 = true := hq (90, true) (by decide)
    cases e190 : c 190 with
    | true =>
      exact go [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, false), (90, true), (190, true)] (by decide) (by simp [e129, e130, e131, e162, e142, e126, e122, e118, e98, e86, e82, e78, e74, e194, e90, e190])
    | false =>
      exact go [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, false), (90, true), (190, false)] (by decide) (by simp [e129, e130, e131, e162, e142, e126, e122, e118, e98, e86, e82, e78, e74, e194, e90, e190])
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e142 : c 142 = false := hq (142, false) (by decide)
    have e126 : c 126 = false := hq (126, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    have e98 : c 98 = false := hq (98, false) (by decide)
    have e86 : c 86 = false := hq (86, false) (by decide)
    have e82 : c 82 = false := hq (82, false) (by decide)
    have e78 : c 78 = false := hq (78, false) (by decide)
    have e74 : c 74 = true := hq (74, true) (by decide)
    exact go [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, true)] (by decide) (by simp [e129, e130, e131, e162, e142, e126, e122, e118, e98, e86, e82, e78, e74])
  · have e129 : c 129 = true := hq (129, true) (by decide)
    have e130 : c 130 = false := hq (130, false) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e162 : c 162 = false := hq (162, false) (by decide)
    have e142 : c 142 = false := hq (142, false) (by decide)
    have e126 : c 126 = false := hq (126, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    have e98 : c 98 = false := hq (98, false) (by decide)
    have e86 : c 86 = false := hq (86, false) (by decide)
    have e82 : c 82 = false := hq (82, false) (by decide)
    have e78 : c 78 = false := hq (78, false) (by decide)
    have e74 : c 74 = false := hq (74, false) (by decide)
    have e194 : c 194 = true := hq (194, true) (by decide)
    exact go [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, true)] (by decide) (by simp [e129, e130, e131, e162, e142, e126, e122, e118, e98, e86, e82, e78, e74, e194])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
