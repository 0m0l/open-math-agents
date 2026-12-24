import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, true), (137, true), (138, true), (139, false), (140, true), (150, true), (278, false)],
      [(126, false), (128, true), (129, true), (137, true), (138, true), (139, false), (140, true), (149, true), (150, false), (278, false)],
      [(126, false), (128, false), (129, true), (137, true), (138, true), (139, false), (140, true), (149, true), (150, true), (278, false)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, true)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, true), (117, true)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, true), (117, false), (142, true), (162, true)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, true), (117, false), (142, true), (162, false), (113, true)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, true), (117, false), (142, true), (162, false), (113, false), (106, true), (176, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, true), (117, false), (142, true), (162, false), (113, false), (106, true), (176, false)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, true), (117, false), (142, true), (162, false), (113, false), (106, false)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, true), (117, false), (142, false)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, true), (119, true), (112, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, true), (119, true), (112, false)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, true), (119, false)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, true)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, true)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, true), (155, true)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, true), (155, false), (125, true)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, true), (155, false), (125, false), (165, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, true), (155, false), (125, false), (165, false)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, false)],
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro k1 k2 k3 k4 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have w126 : c 126 = false := hq (126, false) (by decide)
    have w128 : c 128 = true := hq (128, true) (by decide)
    have w137 : c 137 = true := hq (137, true) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = true := hq (140, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    exact k1 c ⟨[(126, false), (128, true), (137, true), (138, true), (139, false), (140, true), (150, true), (278, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    cases w135 : c 135 with
    | true =>
      exact k1 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, and_self]⟩ ha
    | false =>
      cases w115 : c 115 with
      | true =>
        cases w117 : c 117 with
        | true =>
          exact k1 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, true), (117, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w117, and_self]⟩ ha
        | false =>
          cases w142 : c 142 with
          | true =>
            cases w162 : c 162 with
            | true =>
              exact k1 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, true), (117, false), (142, true), (162, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w117, w142, w162, and_self]⟩ ha
            | false =>
              cases w113 : c 113 with
              | true =>
                exact k1 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, true), (117, false), (142, true), (162, false), (113, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w117, w142, w162, w113, and_self]⟩ ha
              | false =>
                cases w106 : c 106 with
                | true =>
                  cases w176 : c 176 with
                  | true =>
                    exact k1 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, true), (117, false), (142, true), (162, false), (113, false), (106, true), (176, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w117, w142, w162, w113, w106, w176, and_self]⟩ ha
                  | false =>
                    exact k2 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, true), (117, false), (142, true), (162, false), (113, false), (106, true), (176, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w117, w142, w162, w113, w106, w176, and_self]⟩ ha
                | false =>
                  exact k2 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, true), (117, false), (142, true), (162, false), (113, false), (106, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w117, w142, w162, w113, w106, and_self]⟩ ha
          | false =>
            exact k2 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, true), (117, false), (142, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w117, w142, and_self]⟩ ha
      | false =>
        cases w145 : c 145 with
        | true =>
          cases w119 : c 119 with
          | true =>
            cases w112 : c 112 with
            | true =>
              exact k2 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, true), (119, true), (112, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w145, w119, w112, and_self]⟩ ha
            | false =>
              exact k3 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, true), (119, true), (112, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w145, w119, w112, and_self]⟩ ha
          | false =>
            exact k3 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, true), (119, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w145, w119, and_self]⟩ ha
        | false =>
          cases w136 : c 136 with
          | true =>
            exact k3 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w145, w136, and_self]⟩ ha
          | false =>
            cases w142 : c 142 with
            | true =>
              exact k3 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w145, w136, w142, and_self]⟩ ha
            | false =>
              cases w124 : c 124 with
              | true =>
                cases w155 : c 155 with
                | true =>
                  exact k3 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, true), (155, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w145, w136, w142, w124, w155, and_self]⟩ ha
                | false =>
                  cases w125 : c 125 with
                  | true =>
                    exact k3 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, true), (155, false), (125, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w145, w136, w142, w124, w155, w125, and_self]⟩ ha
                  | false =>
                    cases w165 : c 165 with
                    | true =>
                      exact k3 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, true), (155, false), (125, false), (165, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w145, w136, w142, w124, w155, w125, w165, and_self]⟩ ha
                    | false =>
                      exact k4 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, true), (155, false), (125, false), (165, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w145, w136, w142, w124, w155, w125, w165, and_self]⟩ ha
              | false =>
                exact k4 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w145, w136, w142, w124, and_self]⟩ ha
  · have w126 : c 126 = false := hq (126, false) (by decide)
    have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w137 : c 137 = true := hq (137, true) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = true := hq (140, true) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    exact k1 c ⟨[(126, false), (128, true), (129, true), (137, true), (138, true), (139, false), (140, true), (149, true), (150, false), (278, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, and_self]⟩ ha
  · have w126 : c 126 = false := hq (126, false) (by decide)
    have w128 : c 128 = false := hq (128, false) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    exact k4 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, and_self]⟩ ha
  · have w126 : c 126 = false := hq (126, false) (by decide)
    have w128 : c 128 = false := hq (128, false) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w137 : c 137 = true := hq (137, true) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = true := hq (140, true) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    exact k1 c ⟨[(126, false), (128, false), (129, true), (137, true), (138, true), (139, false), (140, true), (149, true), (150, true), (278, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
