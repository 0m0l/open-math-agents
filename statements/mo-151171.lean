import Mathlib

/-!
# The Erdős–Turán conjecture on additive bases

Source: https://mathoverflow.net/questions/151171
Credit: @King-ty

The source defines `R_B(n)` using representations as a sum of at most `k`
elements and conjectures a logarithmic lower bound infinitely often. As in the
existing formal-conjectures representation counts, nondecreasing tuples ensure
that permutations of a representation are counted only once.
-/

namespace OMA.S_mo_151171

open Filter

/-- `B` is an asymptotic additive basis of order `k`: every natural number
outside a finite exceptional set is a sum of `k` elements of `B`. -/
def IsAsymptoticAddBasis (B : Set ℕ) (k : ℕ) : Prop :=
  ∀ᶠ n : ℕ in cofinite, ∃ f : Fin k → ℕ, (∀ i, f i ∈ B) ∧ ∑ i, f i = n

/-- The number of representations of `n` as a sum of at most `k` elements of
`B`, counting nondecreasing tuples and hence ignoring the order of summands. -/
noncomputable def representationCount (B : Set ℕ) (k n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1),
    {f : Fin j → ℕ | Monotone f ∧ Set.range f ⊆ B ∧ ∑ i, f i = n}.ncard

/-- The Erdős–Turán conjecture: for every asymptotic additive basis, some
positive constant gives a logarithmic lower bound on the representation count
for infinitely many natural numbers. -/
theorem main : ∀ (B : Set ℕ) (k : ℕ), IsAsymptoticAddBasis B k →
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      c * Real.log n < (representationCount B k n : ℝ) := by
  sorry

end OMA.S_mo_151171
