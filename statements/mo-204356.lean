import Mathlib

/-!
# Generalized arithmetic progressions contained in Bohr sets
Source: https://mathoverflow.net/questions/204356

The proposed uniform bound fails for arbitrary integer steps, already
in dimension two with both coefficient bounds equal to one and nine
distinct sums. The counterexample uses a large common divisor of the
two steps.

For positive coprime steps the conclusion holds in dimension two with
C = 3 and arbitrary coefficient bounds. A Bézout identity produces a
frequency for which the truncated Bohr set lies in three translates of
the original progression. The bound uses the cardinality of the
progression itself and allows repeated representations. The integer
witness in the Bohr set definition expresses distance to the integers.
There was no posted answer on the source page.
-/

namespace OMA.S_mo_204356

noncomputable def progression (p q : ℤ) : Finset ℤ :=
  ((Finset.Icc (-1 : ℤ) 1).product (Finset.Icc (-1 : ℤ) 1)).image
    (fun ij => ij.1 * p + ij.2 * q)

noncomputable def truncatedBohr (α ε : ℝ) (N : ℤ) : Finset ℤ := by
  classical
  exact (Finset.Icc (-N) N).filter fun n => ∃ z : ℤ, |(n : ℝ) * α - z| ≤ ε

/-- Two-step progression with arbitrary nonnegative coefficient bounds. -/
noncomputable def boundedProgression (p q : ℤ) (L R : ℕ) : Finset ℤ :=
  ((Finset.Icc (-(L : ℤ)) (L : ℤ)).product (Finset.Icc (-(R : ℤ)) (R : ℤ))).image
    (fun ij ↦ ij.1 * p + ij.2 * q)

theorem main :
    (∀ C : ℝ, 0 < C →
      ∃ p q : ℤ, (progression p q).card = 9 ∧ ∀ (α ε : ℝ) (N : ℤ), 0 < ε →
        progression p q ⊆ truncatedBohr α ε N →
          C * ((progression p q).card : ℝ) < ((truncatedBohr α ε N).card : ℝ)) ∧
    (∀ (p q : ℤ), 0 < p → 0 < q → IsCoprime p q → ∀ (L R : ℕ),
      ∃ (α ε : ℝ) (N : ℤ), 0 < ε ∧
        boundedProgression p q L R ⊆ truncatedBohr α ε N ∧
        (truncatedBohr α ε N).card ≤ 3 * (boundedProgression p q L R).card) := by
  sorry

end OMA.S_mo_204356
