import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, true), (155, false), (125, false), (165, false)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, false)],
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, true), (116, true), (168, true)],
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, true), (116, true), (168, false), (152, true)],
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, true), (116, true), (168, false), (152, false), (136, true)],
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, true), (116, true), (168, false), (152, false), (136, false), (132, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, true), (116, true), (168, false), (152, false), (136, false), (132, false)],
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, true), (116, false)],
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, true)],
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, false), (136, true)],
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, false), (136, false), (132, true)],
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, false), (136, false), (132, false), (152, true)],
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, false), (136, false), (132, false), (152, false), (156, true), (145, true)],
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, false), (136, false), (132, false), (152, false), (156, true), (145, false), (133, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, false), (136, false), (132, false), (152, false), (156, true), (145, false), (133, false)],
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, false), (136, false), (132, false), (152, false), (156, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro k1 k2 k3 k4 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w115 : c 115 = false := hq (115, false) (by decide)
    have w145 : c 145 = false := hq (145, false) (by decide)
    have w136 : c 136 = false := hq (136, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w124 : c 124 = true := hq (124, true) (by decide)
    have w155 : c 155 = false := hq (155, false) (by decide)
    have w125 : c 125 = false := hq (125, false) (by decide)
    have w165 : c 165 = false := hq (165, false) (by decide)
    exact k1 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, true), (155, false), (125, false), (165, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w145, w136, w142, w124, w155, w125, w165, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w115 : c 115 = false := hq (115, false) (by decide)
    have w145 : c 145 = false := hq (145, false) (by decide)
    have w136 : c 136 = false := hq (136, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w124 : c 124 = false := hq (124, false) (by decide)
    exact k1 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, w135, w115, w145, w136, w142, w124, and_self]⟩ ha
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
    cases w157 : c 157 with
    | true =>
      cases w116 : c 116 with
      | true =>
        cases w168 : c 168 with
        | true =>
          exact k1 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, true), (116, true), (168, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, w157, w116, w168, and_self]⟩ ha
        | false =>
          cases w152 : c 152 with
          | true =>
            exact k1 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, true), (116, true), (168, false), (152, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, w157, w116, w168, w152, and_self]⟩ ha
          | false =>
            cases w136 : c 136 with
            | true =>
              exact k1 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, true), (116, true), (168, false), (152, false), (136, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, w157, w116, w168, w152, w136, and_self]⟩ ha
            | false =>
              cases w132 : c 132 with
              | true =>
                exact k1 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, true), (116, true), (168, false), (152, false), (136, false), (132, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, w157, w116, w168, w152, w136, w132, and_self]⟩ ha
              | false =>
                exact k2 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, true), (116, true), (168, false), (152, false), (136, false), (132, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, w157, w116, w168, w152, w136, w132, and_self]⟩ ha
      | false =>
        exact k2 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, true), (116, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, w157, w116, and_self]⟩ ha
    | false =>
      cases w112 : c 112 with
      | true =>
        exact k2 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, w157, w112, and_self]⟩ ha
      | false =>
        cases w124 : c 124 with
        | true =>
          exact k3 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, w157, w112, w124, and_self]⟩ ha
        | false =>
          cases w136 : c 136 with
          | true =>
            exact k3 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, false), (136, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, w157, w112, w124, w136, and_self]⟩ ha
          | false =>
            cases w132 : c 132 with
            | true =>
              exact k3 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, false), (136, false), (132, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, w157, w112, w124, w136, w132, and_self]⟩ ha
            | false =>
              cases w152 : c 152 with
              | true =>
                exact k3 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, false), (136, false), (132, false), (152, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, w157, w112, w124, w136, w132, w152, and_self]⟩ ha
              | false =>
                cases w156 : c 156 with
                | true =>
                  cases w145 : c 145 with
                  | true =>
                    exact k3 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, false), (136, false), (132, false), (152, false), (156, true), (145, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, w157, w112, w124, w136, w132, w152, w156, w145, and_self]⟩ ha
                  | false =>
                    cases w133 : c 133 with
                    | true =>
                      exact k3 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, false), (136, false), (132, false), (152, false), (156, true), (145, false), (133, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, w157, w112, w124, w136, w132, w152, w156, w145, w133, and_self]⟩ ha
                    | false =>
                      exact k4 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, false), (136, false), (132, false), (152, false), (156, true), (145, false), (133, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, w157, w112, w124, w136, w132, w152, w156, w145, w133, and_self]⟩ ha
                | false =>
                  exact k4 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false), (157, false), (112, false), (124, false), (136, false), (132, false), (152, false), (156, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, w157, w112, w124, w136, w132, w152, w156, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
