import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, true), (162, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, true), (162, false), (166, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, true), (162, false), (166, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, false), (114, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, false), (114, false), (134, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, false), (114, false), (134, false), (146, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, false), (114, false), (134, false), (146, false), (122, true), (166, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, false), (114, false), (134, false), (146, false), (122, true), (166, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, false), (114, false), (134, false), (146, false), (122, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro k1 k2 k3 k4 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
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
    cases w154 : c 154 with
    | true =>
      exact k1 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w154, and_self]⟩ ha
    | false =>
      cases w158 : c 158 with
      | true =>
        exact k1 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w154, w158, and_self]⟩ ha
      | false =>
        cases w118 : c 118 with
        | true =>
          cases w162 : c 162 with
          | true =>
            exact k1 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, true), (162, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w154, w158, w118, w162, and_self]⟩ ha
          | false =>
            cases w166 : c 166 with
            | true =>
              exact k1 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, true), (162, false), (166, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w154, w158, w118, w162, w166, and_self]⟩ ha
            | false =>
              exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, true), (162, false), (166, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w154, w158, w118, w162, w166, and_self]⟩ ha
        | false =>
          cases w114 : c 114 with
          | true =>
            exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, false), (114, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w154, w158, w118, w114, and_self]⟩ ha
          | false =>
            cases w134 : c 134 with
            | true =>
              exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, false), (114, false), (134, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w154, w158, w118, w114, w134, and_self]⟩ ha
            | false =>
              cases w146 : c 146 with
              | true =>
                exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, false), (114, false), (134, false), (146, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w154, w158, w118, w114, w134, w146, and_self]⟩ ha
              | false =>
                cases w122 : c 122 with
                | true =>
                  cases w166 : c 166 with
                  | true =>
                    exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, false), (114, false), (134, false), (146, false), (122, true), (166, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w154, w158, w118, w114, w134, w146, w122, w166, and_self]⟩ ha
                  | false =>
                    exact k4 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, false), (114, false), (134, false), (146, false), (122, true), (166, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w154, w158, w118, w114, w134, w146, w122, w166, and_self]⟩ ha
                | false =>
                  exact k4 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, true), (154, false), (158, false), (118, false), (114, false), (134, false), (146, false), (122, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w154, w158, w118, w114, w134, w146, w122, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
