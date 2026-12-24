import OMAStatements.S_oeis_a139004
import Mathlib

/-!
# Knuth's conjecture via limiting phases

Take the fractional part of the logarithm to base two of the logarithm
to base two. A square root subtracts one before rounding. Factorials
give the magnification that produces the two sequences in H1.
H2 gives a topological obstruction to a countable limit set.
H3 asks to upgrade uncountability of this particular set to density.
-/

namespace OMA.R_oeis_a139004_R1

open OMA.S_oeis_a139004

def H1 : Prop :=
  let T := AddCircle (1 : ℝ)
  let L := fun x : ℝ => Real.logb 2 (Real.logb 2 x)
  let K : Set T := ⋂ n : ℕ, closure {p | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
    (n : ℝ) ≤ L b ∧ (L b : T) = p}
  let D := fun A : Set T => {t | AccPt t (Filter.principal A)}
  let C := fun t : T => t ∈ K ∧ ∃ (a : ℝ) (x y : ℕ → T), 1/4 ≤ a ∧ a ≤ 1/2 ∧
    ∀ h : ℕ, x h ∈ K ∧ y h ∈ K ∧ 2 • x (h+1) = x h + t ∧
      2 • y (h+1) = y h + t ∧ y h - x h = ((a / (2:ℝ)^h : ℝ) : T)
  IsClosed K ∧ K.Nonempty ∧ D K ⊆ {t | C t} ∧ (∀ n : ℕ, (D^[n] K).Nonempty) ∧
    ∀ n : ℕ, 1 ≤ n → (L ((n^2+1 : ℕ) : ℝ) : T) ∈ K → Reach n

def H2 : Prop :=
  let T := AddCircle (1 : ℝ)
  ∀ K : Set T,
  let D := fun A : Set T => {t | AccPt t (Filter.principal A)}
  let C := fun t : T => t ∈ K ∧ ∃ (a : ℝ) (x y : ℕ → T), 1/4 ≤ a ∧ a ≤ 1/2 ∧
    ∀ h : ℕ, x h ∈ K ∧ y h ∈ K ∧ 2 • x (h+1) = x h + t ∧
      2 • y (h+1) = y h + t ∧ y h - x h = ((a / (2:ℝ)^h : ℝ) : T)
  IsClosed K → K.Nonempty → D K ⊆ {t | C t} → (∀ n : ℕ, (D^[n] K).Nonempty) → ¬ K.Countable

def H3 : Prop :=
  let T := AddCircle (1 : ℝ)
  let L := fun x : ℝ => Real.logb 2 (Real.logb 2 x)
  let K : Set T := ⋂ n : ℕ, closure {p | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
    (n : ℝ) ≤ L b ∧ (L b : T) = p}
  ¬ K.Countable → K = Set.univ

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a139004.main := by
  intro one two three n hn
  obtain ⟨cl, ne, centers, stages, recover⟩ := one
  have full := three (two _ cl ne centers stages)
  apply recover n hn
  rw [full]
  exact Set.mem_univ _

end OMA.R_oeis_a139004_R1
