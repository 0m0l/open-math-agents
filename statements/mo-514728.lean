import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Analysis.Seminorm
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# A separating seminorm on the universal enveloping algebra

Source https://mathoverflow.net/questions/514728
Credit @deepqntm

The scalar field is a characteristic-zero normed field, as in the
setting of Ado's theorem cited in the question. A seminorm is absolutely
homogeneous for the scalar norm and must satisfy the submultiplicative
inequality for every pair of enveloping algebra elements. The element
to be separated is the image of the given nonzero Lie algebra element
under the canonical map to the enveloping algebra. The seminorm may
depend on that element.
-/

namespace OMA.S_mo_514728

theorem main :
    ∀ (𝕜 : Type*) [NormedField 𝕜] [CharZero 𝕜]
      (L : Type*) [LieRing L] [LieAlgebra 𝕜 L] [FiniteDimensional 𝕜 L]
      (x : L), x ≠ 0 →
      ∃ p : Seminorm 𝕜 (UniversalEnvelopingAlgebra 𝕜 L),
        (∀ a b : UniversalEnvelopingAlgebra 𝕜 L, p (a * b) ≤ p a * p b) ∧
        0 < p (UniversalEnvelopingAlgebra.ι 𝕜 x) := by
  sorry

end OMA.S_mo_514728

