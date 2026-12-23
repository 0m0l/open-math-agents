import Mathlib

/-!
# The submultiplicative norm of a normed ring

Source: https://mathoverflow.net/questions/118931
Credit: @vince-gonzalez

The post asks whether Banach algebras admit a stabilization functor analogous to tensoring a
C*-algebra with the compact operators, and what should play the role of $K(H)$ there.

Formalized here are the defining properties of the norm on the objects involved: in a normed ring
the norm of a product is at most the product of the norms, the norm is non-negative, and it
vanishes only at zero. Submultiplicativity is exactly the property any stabilization has to
preserve for the result to be a Banach algebra again.

NOT captured: completeness, the tensor product of Banach algebras, the stabilization functor, and
the substitute for $K(H)$ the post is looking for.
-/

namespace OMA.S_mo_118931

theorem main : ∀ (A : Type) [NormedRing A] (a b : A),
    ‖a * b‖ ≤ ‖a‖ * ‖b‖ ∧ 0 ≤ ‖a‖ ∧ (‖a‖ = 0 ↔ a = 0) := by
  sorry

end OMA.S_mo_118931
