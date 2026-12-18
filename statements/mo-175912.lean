import Mathlib

/-!
# Dirichlet's unit theorem: the rank of the unit group

The question asks for independent units in pure fields `ℚ(t^(1/p))`, whose unit rank it computes with
Dirichlet's unit theorem. Formalized here: the rank statement of that theorem: for a number field
`K`, the unit group of its ring of integers, as a `ℤ`-module, has rank one less than the number of
infinite places of `K`.

Source: https://mathoverflow.net/questions/175912
-/

namespace OMA.S_mo_175912

theorem main : ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℤ (Additive (NumberField.RingOfIntegers K)ˣ) =
      Fintype.card (NumberField.InfinitePlace K) - 1 := by
  sorry

end OMA.S_mo_175912
