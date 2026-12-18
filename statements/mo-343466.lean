import Mathlib

/-!
# A shift of one parity changes the regularized Euler characteristic

Source: https://mathoverflow.net/questions/343466
Credit: @kent234535

This answers Question 1b, which explicitly asks whether two commensurate
complexes with the extension property have equal regularized characteristics.
Use the zero-differential complex with one rational basis vector in each parity
for each natural number. Put the even basis vector indexed by n at weight n+1
in both filtrations, and the odd one at n+1 or n+2, respectively.

The complex is given in split coordinates. Each weight slice consists of
the individual homogeneous basis vectors having that weight. In each parity
there is at most one basis vector at a given weight, so the slice dimension
is the indicator of the existence of its index. The sublevel coordinates
span the corresponding filtered subspaces. They are locally finite and
exhaust all finitely supported vectors.

The identity is a filtered map in each direction with scaling factor two.
Its composites are identities, with zero chain homotopies. The two Euler
series have only finitely many nonzero coefficients after taking the Euler
characteristic of each slice. Their entire extensions are 0 and exp(-s).
-/

namespace OMA.S_mo_343466

abbrev Chains := (ℕ →₀ ℚ) × (ℕ →₀ ℚ)


def atMost (offset : ℝ) (L : ℝ) (x : ℕ →₀ ℚ) : Prop :=
  ∀ n ∈ x.support, (n : ℝ) + offset ≤ L

def sublevel (oddOffset : ℝ) (L : ℝ) (x : Chains) : Prop :=
  atMost 1 L x.1 ∧ atMost oddOffset L x.2

/-- The split associated-graded slice has one coordinate for each index of weight L. -/
abbrev WeightSlice (offset L : ℝ) := {n : ℕ // (n : ℝ) + offset = L} → ℚ

noncomputable def sliceDimension (offset L : ℝ) : ℤ := by
  classical
  exact if ∃ n : ℕ, (n : ℝ) + offset = L then 1 else 0

noncomputable def series (oddOffset : ℝ) (s : ℂ) : ℂ :=
  ∑' L : ℝ,
    ((sliceDimension 1 L - sliceDimension oddOffset L : ℤ) : ℂ) *
      Complex.exp (-((L : ℝ) : ℂ) * s)

theorem main :
    (∀ offset L : ℝ, (Module.finrank ℚ (WeightSlice offset L) : ℤ) =
      sliceDimension offset L) ∧
    (∀ L : ℝ, 0 ≤ L → ∀ x : Chains, sublevel 1 L x → sublevel 2 (2 * L) x) ∧
    (∀ L : ℝ, 0 ≤ L → ∀ x : Chains, sublevel 2 L x → sublevel 1 (2 * L) x) ∧
    (∀ L : ℝ, 0 ≤ L → ∀ j : ℝ,
      Set.Finite {n : ℕ | (n : ℝ) + j ≤ L}) ∧
    (∀ x : Chains, ∃ L : ℝ, 0 ≤ L ∧ sublevel 1 L x ∧ sublevel 2 L x) ∧
    ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧
      (∀ s : ℂ, series 1 s = f s ∧ series 2 s = g s) ∧
      f 0 ≠ g 0 := by
  sorry

end OMA.S_mo_343466
