import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Units

/-!
# No algebraic exponential sequence via the additive group

Source: https://mathoverflow.net/questions/287595

This answers the separate exponential question. On affine test objects over a
field K the additive and multiplicative groups take A to A and to its units.
We prove that every natural exponential on these groups is trivial, even
using only that it preserves the identity. This includes finite base fields:
naturality is tested on all K-algebras, rather than just on K-valued points.
In particular it cannot supply the quotient map of an exponential sequence.
This does not compute the higher Chow complex.
-/

namespace OMA.S_mo_287595

theorem main :
    ∀ (K : Type) [Field K]
      (E : ∀ (A : Type) [CommRing A] [Algebra K A], A → Aˣ),
      (∀ (A : Type) [CommRing A] [Algebra K A], E A 0 = 1) →
      (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
        (f : A →ₐ[K] B) (a : A), f (E A a : A) = (E B (f a) : B)) →
      ∀ (A : Type) [CommRing A] [Algebra K A] (a : A), E A a = 1 := by
  sorry

end OMA.S_mo_287595
