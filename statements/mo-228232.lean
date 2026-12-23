import Mathlib

/-!
# MathOverflow 228232: A limsup representation for the upper Buck density

Source: https://mathoverflow.net/questions/228232
Credit: @YevhenDiachenko0

The upper Buck density of a set X of positive integers is the infimum of the upper asymptotic
densities limsup |A ∩ [1, n]| / n over all finite unions A of arithmetic progressions with X ⊆ A.
Question: is there a sequence of real-valued functions f_n, each defined on the subsets of
{1, ..., n}, such that the upper Buck density of X equals limsup f_n (X ∩ {1, ..., n}) for every X?

Conventions: sets of positive integers are sets of naturals all of whose elements are at least 1.
An arithmetic progression is {a + k d : k = 0, 1, 2, ...} with a ≥ 1 and d ≥ 1; a finite union is
indexed by a finite set of pairs (a, d) (the empty union is allowed). Restricting to full residue
classes (a ≤ d) gives the same density. `f n` is a function on all sets of naturals but is only
evaluated at subsets of {1, ..., n}. The limsup of the values `f n (X ∩ [1, n])` is taken in the
extended reals, so that it is the true limsup for every sequence of reals; the densities
themselves are limsups and infima of bounded real families.
-/

namespace OMA.S_mo_228232

open Filter

/-- The arithmetic progression `{a, a + d, a + 2 d, ...}`. -/
def AP (a d : ℕ) : Set ℕ := {m | ∃ k : ℕ, m = a + k * d}

/-- Finite unions of arithmetic progressions of positive integers (first term and difference
at least `1`), indexed by a finite set of pairs `(a, d)`. -/
def IsAPUnion (A : Set ℕ) : Prop :=
  ∃ I : Finset (ℕ × ℕ), (∀ p ∈ I, 1 ≤ p.1 ∧ 1 ≤ p.2) ∧ A = ⋃ p ∈ I, AP p.1 p.2

/-- The classical upper asymptotic density `limsup |A ∩ [1, n]| / n`. -/
noncomputable def upperDensity (A : Set ℕ) : ℝ :=
  limsup (fun n : ℕ => ((A ∩ Set.Icc 1 n).ncard : ℝ) / n) atTop

/-- The upper Buck density: infimum of the upper densities of the finite unions of
arithmetic progressions containing `X`. -/
noncomputable def upperBuck (X : Set ℕ) : ℝ :=
  sInf {δ : ℝ | ∃ A : Set ℕ, IsAPUnion A ∧ X ⊆ A ∧ δ = upperDensity A}

theorem main : ∃ f : ℕ → Set ℕ → ℝ, ∀ X : Set ℕ, (∀ x ∈ X, 1 ≤ x) →
    ((upperBuck X : ℝ) : EReal) =
      limsup (fun n : ℕ => ((f n (X ∩ Set.Icc 1 n) : ℝ) : EReal)) atTop := by
  sorry

end OMA.S_mo_228232
