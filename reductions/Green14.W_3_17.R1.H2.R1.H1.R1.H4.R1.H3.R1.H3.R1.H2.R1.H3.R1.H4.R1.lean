import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, true), (123, false), (114, false), (117, false), (120, false), (105, true), (139, false)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, true), (123, false), (114, false), (117, false), (120, false), (105, false)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, true), (159, true)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, true), (159, false), (162, true), (139, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, true), (159, false), (162, true), (139, false)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, true), (159, false), (162, false)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, false), (159, true), (117, true), (146, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, false), (159, true), (117, true), (146, false)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, false), (159, true), (117, false)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, false), (159, false), (120, true), (165, true)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, false), (159, false), (120, true), (165, false), (171, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, false), (159, false), (120, true), (165, false), (171, false)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, false), (159, false), (120, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro k1 k2 k3 k4 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = false := hq (129, false) (by decide)
    have w130 : c 130 = true := hq (130, true) (by decide)
    have w131 : c 131 = false := hq (131, false) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w141 : c 141 = false := hq (141, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w153 : c 153 = false := hq (153, false) (by decide)
    have w156 : c 156 = true := hq (156, true) (by decide)
    have w123 : c 123 = false := hq (123, false) (by decide)
    have w114 : c 114 = false := hq (114, false) (by decide)
    have w117 : c 117 = false := hq (117, false) (by decide)
    have w120 : c 120 = false := hq (120, false) (by decide)
    have w105 : c 105 = true := hq (105, true) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    exact k1 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, true), (123, false), (114, false), (117, false), (120, false), (105, true), (139, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w141, w135, w153, w156, w123, w114, w117, w120, w105, w139, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = false := hq (129, false) (by decide)
    have w130 : c 130 = true := hq (130, true) (by decide)
    have w131 : c 131 = false := hq (131, false) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w141 : c 141 = false := hq (141, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w153 : c 153 = false := hq (153, false) (by decide)
    have w156 : c 156 = true := hq (156, true) (by decide)
    have w123 : c 123 = false := hq (123, false) (by decide)
    have w114 : c 114 = false := hq (114, false) (by decide)
    have w117 : c 117 = false := hq (117, false) (by decide)
    have w120 : c 120 = false := hq (120, false) (by decide)
    have w105 : c 105 = false := hq (105, false) (by decide)
    exact k1 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, true), (123, false), (114, false), (117, false), (120, false), (105, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w141, w135, w153, w156, w123, w114, w117, w120, w105, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = false := hq (129, false) (by decide)
    have w130 : c 130 = true := hq (130, true) (by decide)
    have w131 : c 131 = false := hq (131, false) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w141 : c 141 = false := hq (141, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w153 : c 153 = false := hq (153, false) (by decide)
    have w156 : c 156 = false := hq (156, false) (by decide)
    cases w123 : c 123 with
    | true =>
      cases w159 : c 159 with
      | true =>
        exact k1 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, true), (159, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w141, w135, w153, w156, w123, w159, and_self]⟩ ha
      | false =>
        cases w162 : c 162 with
        | true =>
          cases w139 : c 139 with
          | true =>
            exact k1 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, true), (159, false), (162, true), (139, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w141, w135, w153, w156, w123, w159, w162, w139, and_self]⟩ ha
          | false =>
            exact k2 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, true), (159, false), (162, true), (139, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w141, w135, w153, w156, w123, w159, w162, w139, and_self]⟩ ha
        | false =>
          exact k2 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, true), (159, false), (162, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w141, w135, w153, w156, w123, w159, w162, and_self]⟩ ha
    | false =>
      cases w159 : c 159 with
      | true =>
        cases w117 : c 117 with
        | true =>
          cases w146 : c 146 with
          | true =>
            exact k2 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, false), (159, true), (117, true), (146, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w141, w135, w153, w156, w123, w159, w117, w146, and_self]⟩ ha
          | false =>
            exact k3 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, false), (159, true), (117, true), (146, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w141, w135, w153, w156, w123, w159, w117, w146, and_self]⟩ ha
        | false =>
          exact k3 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, false), (159, true), (117, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w141, w135, w153, w156, w123, w159, w117, and_self]⟩ ha
      | false =>
        cases w120 : c 120 with
        | true =>
          cases w165 : c 165 with
          | true =>
            exact k3 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, false), (159, false), (120, true), (165, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w141, w135, w153, w156, w123, w159, w120, w165, and_self]⟩ ha
          | false =>
            cases w171 : c 171 with
            | true =>
              exact k3 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, false), (159, false), (120, true), (165, false), (171, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w141, w135, w153, w156, w123, w159, w120, w165, w171, and_self]⟩ ha
            | false =>
              exact k4 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, false), (159, false), (120, true), (165, false), (171, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w141, w135, w153, w156, w123, w159, w120, w165, w171, and_self]⟩ ha
        | false =>
          exact k4 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false), (123, false), (159, false), (120, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w141, w135, w153, w156, w123, w159, w120, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
