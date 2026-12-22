import Mathlib

/-!
# Absolute values and the normalized field norm in finite extensions

MathOverflow question 514319 by Thomas Browning
https://mathoverflow.net/questions/514319

The first assertion states the extension result for an arbitrary real-valued
absolute value. Extension means agreement after applying the field inclusion.
The post asks for a uniform proof and proposes the triangle inequality for
the normalized field norm over a complete base as a sufficient step. The
second assertion states that inequality for all complete normed fields, with
the base norm representing its absolute value. The field norm is
`Algebra.norm`, and the positive extension degree gives the reciprocal
exponent in the real power.
-/

namespace OMA.S_mo_514319

universe u v

noncomputable def normalizedFieldNorm (K : Type u) (L : Type v)
    [NormedField K] [Field L] [Algebra K L] [FiniteDimensional K L] (x : L) : ℝ :=
  ‖Algebra.norm K x‖ ^ (1 / (Module.finrank K L : ℝ))

theorem main :
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
      (a : AbsoluteValue K ℝ),
      ∃ b : AbsoluteValue L ℝ, ∀ x : K, b (algebraMap K L x) = a x) ∧
    (∀ (K : Type u) (L : Type v) [NormedField K] [CompleteSpace K]
      [Field L] [Algebra K L] [FiniteDimensional K L] (x y : L),
      normalizedFieldNorm K L (x + y) ≤ normalizedFieldNorm K L x + normalizedFieldNorm K L y) := by
  sorry

end OMA.S_mo_514319
