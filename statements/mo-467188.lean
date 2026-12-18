import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Set.Finite.Basic

/-!
# Gaussian primes in affine lattices

[MathOverflow question 467188](https://mathoverflow.net/questions/467188) by Daniel Lang.
Credit @deepqntm.

The question asks when a lattice translate in the Gaussian integers contains infinitely
many Gaussian primes. Here a lattice in the Gaussian plane has rank two over the
integers. The criterion is that no Gaussian prime divides the shift and both
lattice generators.
-/

namespace OMA.S_mo_467188

theorem main :
    ∀ a x w : GaussianInt, x.re * w.im - x.im * w.re ≠ 0 →
      ({z : GaussianInt | Prime z ∧ ∃ s t : ℤ, z = a + s • x + t • w}.Infinite ↔
        ∀ π : GaussianInt, Prime π → ¬ (π ∣ a ∧ π ∣ x ∧ π ∣ w)) := by
  sorry

end OMA.S_mo_467188
