import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, true), (121, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, true), (121, false), (145, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, true), (121, false), (145, false), (133, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, true), (121, false), (145, false), (133, false), (127, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, true), (121, false), (145, false), (133, false), (127, false), (142, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, true), (121, false), (145, false), (133, false), (127, false), (142, false)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, true), (155, true), (176, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, true), (155, true), (176, false), (156, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, true), (155, true), (176, false), (156, false), (136, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, true), (155, true), (176, false), (156, false), (136, false)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, true), (155, false)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, true), (123, true), (159, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, true), (123, true), (159, false), (163, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, true), (123, true), (159, false), (163, false), (179, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, true), (123, true), (159, false), (163, false), (179, false), (183, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, true), (123, true), (159, false), (163, false), (179, false), (183, false)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, true), (123, false)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, true), (132, true), (163, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro k1 k2 k3 k4 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have w128 : c 128 = false := hq (128, false) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w143 : c 143 = true := hq (143, true) (by decide)
    cases w121 : c 121 with
    | true =>
      exact k1 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, true), (121, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w121, and_self]⟩ ha
    | false =>
      cases w145 : c 145 with
      | true =>
        exact k1 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, true), (121, false), (145, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w121, w145, and_self]⟩ ha
      | false =>
        cases w133 : c 133 with
        | true =>
          exact k1 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, true), (121, false), (145, false), (133, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w121, w145, w133, and_self]⟩ ha
        | false =>
          cases w127 : c 127 with
          | true =>
            exact k1 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, true), (121, false), (145, false), (133, false), (127, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w121, w145, w133, w127, and_self]⟩ ha
          | false =>
            cases w142 : c 142 with
            | true =>
              exact k1 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, true), (121, false), (145, false), (133, false), (127, false), (142, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w121, w145, w133, w127, w142, and_self]⟩ ha
            | false =>
              exact k2 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, true), (121, false), (145, false), (133, false), (127, false), (142, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w121, w145, w133, w127, w142, and_self]⟩ ha
  · have w128 : c 128 = false := hq (128, false) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w135 : c 135 = true := hq (135, true) (by decide)
    exact k2 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, and_self]⟩ ha
  · have w128 : c 128 = false := hq (128, false) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w133 : c 133 = true := hq (133, true) (by decide)
    cases w155 : c 155 with
    | true =>
      cases w176 : c 176 with
      | true =>
        exact k2 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, true), (155, true), (176, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w155, w176, and_self]⟩ ha
      | false =>
        cases w156 : c 156 with
        | true =>
          exact k2 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, true), (155, true), (176, false), (156, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w155, w176, w156, and_self]⟩ ha
        | false =>
          cases w136 : c 136 with
          | true =>
            exact k2 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, true), (155, true), (176, false), (156, false), (136, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w155, w176, w156, w136, and_self]⟩ ha
          | false =>
            exact k3 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, true), (155, true), (176, false), (156, false), (136, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w155, w176, w156, w136, and_self]⟩ ha
    | false =>
      exact k3 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, true), (155, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w155, and_self]⟩ ha
  · have w128 : c 128 = false := hq (128, false) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w133 : c 133 = false := hq (133, false) (by decide)
    have w145 : c 145 = true := hq (145, true) (by decide)
    cases w123 : c 123 with
    | true =>
      cases w159 : c 159 with
      | true =>
        exact k3 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, true), (123, true), (159, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w123, w159, and_self]⟩ ha
      | false =>
        cases w163 : c 163 with
        | true =>
          exact k3 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, true), (123, true), (159, false), (163, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w123, w159, w163, and_self]⟩ ha
        | false =>
          cases w179 : c 179 with
          | true =>
            exact k3 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, true), (123, true), (159, false), (163, false), (179, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w123, w159, w163, w179, and_self]⟩ ha
          | false =>
            cases w183 : c 183 with
            | true =>
              exact k3 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, true), (123, true), (159, false), (163, false), (179, false), (183, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w123, w159, w163, w179, w183, and_self]⟩ ha
            | false =>
              exact k4 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, true), (123, true), (159, false), (163, false), (179, false), (183, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w123, w159, w163, w179, w183, and_self]⟩ ha
    | false =>
      exact k4 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, true), (123, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w123, and_self]⟩ ha
  · have w128 : c 128 = false := hq (128, false) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w133 : c 133 = false := hq (133, false) (by decide)
    have w145 : c 145 = false := hq (145, false) (by decide)
    have w118 : c 118 = true := hq (118, true) (by decide)
    have w132 : c 132 = true := hq (132, true) (by decide)
    have w163 : c 163 = true := hq (163, true) (by decide)
    exact k4 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, true), (132, true), (163, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w118, w132, w163, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
