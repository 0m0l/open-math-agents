import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, true)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, true)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, true), (156, true)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, true), (156, false), (114, true)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, true), (156, false), (114, false), (168, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, true), (156, false), (114, false), (168, false)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, true), (110, true)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, true), (110, false), (165, true)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, true), (110, false), (165, false), (125, true)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, true), (110, false), (165, false), (125, false), (120, true)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, true), (110, false), (165, false), (125, false), (120, false), (160, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, true), (110, false), (165, false), (125, false), (120, false), (160, false)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, false), (148, true)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, false), (148, false), (151, true), (144, true)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, false), (148, false), (151, true), (144, false), (137, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, false), (148, false), (151, true), (144, false), (137, false)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, false), (148, false), (151, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro k1 k2 k3 k4 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w145 : c 145 = false := hq (145, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w133 : c 133 = false := hq (133, false) (by decide)
    cases w124 : c 124 with
    | true =>
      exact k1 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, and_self]⟩ ha
    | false =>
      cases w154 : c 154 with
      | true =>
        exact k1 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, and_self]⟩ ha
      | false =>
        cases w136 : c 136 with
        | true =>
          cases w156 : c 156 with
          | true =>
            exact k1 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, true), (156, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, w136, w156, and_self]⟩ ha
          | false =>
            cases w114 : c 114 with
            | true =>
              exact k1 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, true), (156, false), (114, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, w136, w156, w114, and_self]⟩ ha
            | false =>
              cases w168 : c 168 with
              | true =>
                exact k1 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, true), (156, false), (114, false), (168, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, w136, w156, w114, w168, and_self]⟩ ha
              | false =>
                exact k2 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, true), (156, false), (114, false), (168, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, w136, w156, w114, w168, and_self]⟩ ha
        | false =>
          cases w142 : c 142 with
          | true =>
            cases w110 : c 110 with
            | true =>
              exact k2 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, true), (110, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, w136, w142, w110, and_self]⟩ ha
            | false =>
              cases w165 : c 165 with
              | true =>
                exact k2 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, true), (110, false), (165, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, w136, w142, w110, w165, and_self]⟩ ha
              | false =>
                cases w125 : c 125 with
                | true =>
                  exact k2 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, true), (110, false), (165, false), (125, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, w136, w142, w110, w165, w125, and_self]⟩ ha
                | false =>
                  cases w120 : c 120 with
                  | true =>
                    exact k2 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, true), (110, false), (165, false), (125, false), (120, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, w136, w142, w110, w165, w125, w120, and_self]⟩ ha
                  | false =>
                    cases w160 : c 160 with
                    | true =>
                      exact k2 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, true), (110, false), (165, false), (125, false), (120, false), (160, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, w136, w142, w110, w165, w125, w120, w160, and_self]⟩ ha
                    | false =>
                      exact k3 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, true), (110, false), (165, false), (125, false), (120, false), (160, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, w136, w142, w110, w165, w125, w120, w160, and_self]⟩ ha
          | false =>
            cases w148 : c 148 with
            | true =>
              exact k3 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, false), (148, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, w136, w142, w148, and_self]⟩ ha
            | false =>
              cases w151 : c 151 with
              | true =>
                cases w144 : c 144 with
                | true =>
                  exact k3 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, false), (148, false), (151, true), (144, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, w136, w142, w148, w151, w144, and_self]⟩ ha
                | false =>
                  cases w137 : c 137 with
                  | true =>
                    exact k3 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, false), (148, false), (151, true), (144, false), (137, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, w136, w142, w148, w151, w144, w137, and_self]⟩ ha
                  | false =>
                    exact k4 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, false), (148, false), (151, true), (144, false), (137, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, w136, w142, w148, w151, w144, w137, and_self]⟩ ha
              | false =>
                exact k4 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, false), (124, false), (154, false), (136, false), (142, false), (148, false), (151, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, w124, w154, w136, w142, w148, w151, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
