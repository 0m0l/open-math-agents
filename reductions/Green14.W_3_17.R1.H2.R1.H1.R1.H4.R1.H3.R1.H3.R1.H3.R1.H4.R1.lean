import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, true), (159, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, true), (159, false), (163, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, true), (159, false), (163, false), (171, true), (140, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, true), (159, false), (163, false), (171, true), (140, false), (120, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, true), (159, false), (163, false), (171, true), (140, false), (120, false), (115, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, true), (159, false), (163, false), (171, true), (140, false), (120, false), (115, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, true), (159, false), (163, false), (171, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro k1 k2 k3 k4 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w131 : c 131 = false := hq (131, false) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w149 : c 149 = false := hq (149, false) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w142 : c 142 = true := hq (142, true) (by decide)
    cases w159 : c 159 with
    | true =>
      exact k1 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, true), (159, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w159, and_self]⟩ ha
    | false =>
      cases w163 : c 163 with
      | true =>
        exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, true), (159, false), (163, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w159, w163, and_self]⟩ ha
      | false =>
        cases w171 : c 171 with
        | true =>
          cases w140 : c 140 with
          | true =>
            exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, true), (159, false), (163, false), (171, true), (140, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w159, w163, w171, w140, and_self]⟩ ha
          | false =>
            cases w120 : c 120 with
            | true =>
              exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, true), (159, false), (163, false), (171, true), (140, false), (120, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w159, w163, w171, w140, w120, and_self]⟩ ha
            | false =>
              cases w115 : c 115 with
              | true =>
                exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, true), (159, false), (163, false), (171, true), (140, false), (120, false), (115, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w159, w163, w171, w140, w120, w115, and_self]⟩ ha
              | false =>
                exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, true), (159, false), (163, false), (171, true), (140, false), (120, false), (115, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w159, w163, w171, w140, w120, w115, and_self]⟩ ha
        | false =>
          exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, true), (159, false), (163, false), (171, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w159, w163, w171, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w131 : c 131 = false := hq (131, false) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w149 : c 149 = false := hq (149, false) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w144 : c 144 = true := hq (144, true) (by decide)
    exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w131 : c 131 = false := hq (131, false) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w149 : c 149 = false := hq (149, false) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w132 : c 132 = true := hq (132, true) (by decide)
    exact k4 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1
