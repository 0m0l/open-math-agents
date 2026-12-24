import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, true)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, true), (123, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, true), (123, false)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, true), (154, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, true), (154, false)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro k1 k2 k3 k4 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w135 : c 135 = true := hq (135, true) (by decide)
    exact k1 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w143 : c 143 = true := hq (143, true) (by decide)
    exact k2 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w145 : c 145 = true := hq (145, true) (by decide)
    cases w123 : c 123 with
    | true =>
      exact k2 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, true), (123, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w123, and_self]⟩ ha
    | false =>
      exact k3 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, true), (123, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w123, and_self]⟩ ha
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
    have w140 : c 140 = true := hq (140, true) (by decide)
    cases w154 : c 154 with
    | true =>
      exact k3 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, true), (154, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w154, and_self]⟩ ha
    | false =>
      exact k4 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, true), (154, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w154, and_self]⟩ ha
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
    have w133 : c 133 = true := hq (133, true) (by decide)
    exact k4 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false), (135, false), (143, false), (145, false), (140, false), (133, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, w135, w143, w145, w140, w133, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
