import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Triviality of third Galois cohomology with integer coefficients

Source https://mathoverflow.net/questions/511945
Credit @deepqntm

For each number field, the absolute Galois group carries Mathlib's Krull topology.
The coefficient module is the discrete additive group of integers with trivial
Galois action. The statement uses continuous inhomogeneous cochains on the
Cartesian powers of the group. In degree three, vanishing means every continuous
3-cocycle is the coboundary of a continuous 2-cochain.
-/

namespace OMA.S_mo_511945

open Field

universe u

theorem main :
    ∀ (K : Type u) [Field K] [NumberField K],
      ∀ c : C(absoluteGaloisGroup K × absoluteGaloisGroup K × absoluteGaloisGroup K, ℤ),
        (∀ g h k l,
          c (h, k, l) - c (g * h, k, l) + c (g, h * k, l) -
            c (g, h, k * l) + c (g, h, k) = 0) →
        ∃ b : C(absoluteGaloisGroup K × absoluteGaloisGroup K, ℤ),
          ∀ g h k, c (g, h, k) = b (h, k) - b (g * h, k) + b (g, h * k) - b (g, h) := by
  sorry

end OMA.S_mo_511945
