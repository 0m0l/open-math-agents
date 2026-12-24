import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 3 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, true), (98, false), (103, true), (131, false), (163, false)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, true), (98, false), (103, false)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, false), (103, true), (141, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, false), (103, true), (141, false), (144, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, false), (103, true), (141, false), (144, false)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, false), (103, false)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, false), (168, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, false), (168, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro k1 k2 k3 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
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
    have w118 : c 118 = false := hq (118, false) (by decide)
    have w123 : c 123 = false := hq (123, false) (by decide)
    have w113 : c 113 = false := hq (113, false) (by decide)
    have w153 : c 153 = true := hq (153, true) (by decide)
    have w98 : c 98 = false := hq (98, false) (by decide)
    have w103 : c 103 = true := hq (103, true) (by decide)
    have w131 : c 131 = false := hq (131, false) (by decide)
    have w163 : c 163 = false := hq (163, false) (by decide)
    exact k1 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, true), (98, false), (103, true), (131, false), (163, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w118, w123, w113, w153, w98, w103, w131, w163, and_self]⟩ ha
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
    have w118 : c 118 = false := hq (118, false) (by decide)
    have w123 : c 123 = false := hq (123, false) (by decide)
    have w113 : c 113 = false := hq (113, false) (by decide)
    have w153 : c 153 = true := hq (153, true) (by decide)
    have w98 : c 98 = false := hq (98, false) (by decide)
    have w103 : c 103 = false := hq (103, false) (by decide)
    exact k1 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, true), (98, false), (103, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w118, w123, w113, w153, w98, w103, and_self]⟩ ha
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
    have w118 : c 118 = false := hq (118, false) (by decide)
    have w123 : c 123 = false := hq (123, false) (by decide)
    have w113 : c 113 = false := hq (113, false) (by decide)
    have w153 : c 153 = false := hq (153, false) (by decide)
    cases w158 : c 158 with
    | true =>
      exact k1 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w118, w123, w113, w153, w158, and_self]⟩ ha
    | false =>
      cases w163 : c 163 with
      | true =>
        cases w98 : c 98 with
        | true =>
          exact k1 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w118, w123, w113, w153, w158, w163, w98, and_self]⟩ ha
        | false =>
          cases w103 : c 103 with
          | true =>
            cases w141 : c 141 with
            | true =>
              exact k1 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, false), (103, true), (141, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w118, w123, w113, w153, w158, w163, w98, w103, w141, and_self]⟩ ha
            | false =>
              cases w144 : c 144 with
              | true =>
                exact k1 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, false), (103, true), (141, false), (144, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w118, w123, w113, w153, w158, w163, w98, w103, w141, w144, and_self]⟩ ha
              | false =>
                exact k2 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, false), (103, true), (141, false), (144, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w118, w123, w113, w153, w158, w163, w98, w103, w141, w144, and_self]⟩ ha
          | false =>
            exact k2 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, false), (103, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w118, w123, w113, w153, w158, w163, w98, w103, and_self]⟩ ha
      | false =>
        cases w168 : c 168 with
        | true =>
          exact k2 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, false), (168, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w118, w123, w113, w153, w158, w163, w168, and_self]⟩ ha
        | false =>
          exact k3 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, false), (168, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w143, w135, w133, w145, w118, w123, w113, w153, w158, w163, w168, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
