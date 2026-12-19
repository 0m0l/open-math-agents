import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.CharP.Basic

namespace OMA.S_mo_263444

/-- The pushforward question as written, including characteristic three.

Work at the generic point with function field K. Choose bases for B¹ (of
rank p−1 by the question) and for the p−1 tensor powers of the cotangent
line. Both ordinary fibers then have coordinates V. The given sequence
0 → K → F_*K → B¹ → 0 has first map a ↦ a^p. Its last map q is additive,
K-linear for the twisted source action, onto, with kernel the p-th powers.

The fiber of F_*B¹ has the same additive group as V with scalar action
a ⋅ v = a^p • v, by the definition of direct image under absolute Frobenius.
An isomorphism from the direct sum to F_*B¹ would restrict to a surjective
additive map f satisfying the displayed scalar law. Even such a surjection
is impossible. This statement concerns direct image, not inverse image. -/
theorem main :
    ∀ (p : ℕ) (_hp : 2 < p) (K : Type) [Field K] [CharP K p],
      let V := Fin (p - 1) → K
      ∀ (q : K →+ V),
        (∀ a x : K, q (a ^ p * x) = a • q x) →
        (∀ x : K, q x = 0 ↔ ∃ a : K, a ^ p = x) →
        Function.Surjective q →
        ¬ ∃ f : V →+ V, Function.Surjective f ∧
          ∀ (a : K) (v : V), f (a • v) = (a ^ p) • f v := by
  sorry

end OMA.S_mo_263444
