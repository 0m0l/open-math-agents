import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Blue inward agreement at k = 3 with cell 128 red, split into its three prescribed colourings.
Cells 129 and 130 are not both red, because 128, 129, 130 is a progression. -/

namespace OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-- Prescribed cells: 128 red, 131, 147, 150 blue, cells 148, 149 red and 129, 130 blue. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Prescribed cells: 128 red, 131, 147, 150 blue, cells 130, 149 red and 129, 148 blue. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Prescribed cells: 128 red, 131, 147, 150 blue, cells 129, 148 red and 130, 149 blue. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

private lemma flip {x y : Bool} (h : x ≠ y) : y = !x := by cases x <;> cases y <;> simp_all

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 c w131 w147 w128 hn ha
  have e0 : c 150 = !(c 128) := flip (hn 0 (by decide))
  have e1 : c 149 = !(c 129) := flip (hn 1 (by decide))
  have e2 : c 148 = !(c 130) := flip (hn 2 (by decide))
  have w131 : c 131 = false := w131
  have w147 : c 147 = false := w147
  rw [w128] at e0
  have w150 : c 150 = false := e0
  cases w129 : c 129 with
  | false =>
    rw [w129] at e1
    have w149 : c 149 = true := e1
    cases w130 : c 130 with
    | false =>
      rw [w130] at e2
      have w148 : c 148 = true := e2
      exact h1 c ⟨[(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, and_self]⟩ ha
    | true =>
      rw [w130] at e2
      have w148 : c 148 = false := e2
      exact h2 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, and_self]⟩ ha
  | true =>
    rw [w129] at e1
    have w149 : c 149 = false := e1
    cases w130 : c 130 with
    | false =>
      rw [w130] at e2
      have w148 : c 148 = true := e2
      exact h3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, and_self]⟩ ha
    | true =>
      exfalso
      apply ha true 128 1 (by decide) (by decide)
      intro t ht
      have ht2 : t ≤ 2 := ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact w128
      · exact w129
      · exact w130

end OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
