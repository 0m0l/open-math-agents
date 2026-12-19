import Mathlib

/-!
# Dirichlet's unit theorem

The question compares the Leopoldt conjecture with Minkowski's proof of Dirichlet's unit theorem, via
the logarithm map `x ↦ (log |σ(x)|)_σ` on a number field `K`. Formalized here: Dirichlet's unit
theorem: the unit group of the ring of integers of `K` has rank `r + s - 1`, where `r + s` is the
number of infinite places of `K`, and every unit is uniquely a root of unity times a product of
powers of a fundamental system.

Source: https://mathoverflow.net/questions/247089
-/

namespace OMA.S_mo_247089

theorem main : ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℤ (Additive (NumberField.RingOfIntegers K)ˣ) =
        Fintype.card (NumberField.InfinitePlace K) - 1 := by
  sorry

end OMA.S_mo_247089
