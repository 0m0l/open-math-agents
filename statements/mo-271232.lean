import Mathlib

/-!
# A star product need not extend to the de Rham DGA (MO 271232)

Use real three-space with the linear so(3) Poisson structure, normalized so
the first commutator has cyclic coordinate brackets x,y,z. Equivalently the
first product coefficient is half that bracket. The question grants existence
of a star product. The obstruction below works for any quantization of this
bracket, with arbitrary higher coefficients.

We state the contradiction using only degrees zero and one of a putative
extension. A is the deformed function ring, M the bimodule of one-forms,
h the formal parameter. P and L are the commutators divided by h, which exist
since degree zero is central modulo h. The differential may itself deform.
The maps e and w are constant coefficients evaluated at the origin. There
the Poisson bivector vanishes, and the coordinate differentials form a frame:
modulo h every form is a combination of dx,dy,dz. Their values are the three
standard basis vectors. The cyclic commutators need only hold modulo h².

No connection, representation, skew-symmetry of its matrices, positivity,
or flatness assumption is imposed. We derive the incompatible real matrix
relations from associativity of the bimodule and the differential rule.
-/

namespace OMA.S_mo_271232

open MulOpposite

abbrev V := Fin 3 → ℝ

theorem main : ∀ (A M : Type) [Ring A] [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    (h x y z : A) (d : A →+ M) (P : A → A → A) (L : A → M → M)
    (e : A →+ ℝ) (w : M →+ V),
    Function.Injective (fun m : M => h • m) →
    (∀ m : M, op h • m = h • m) →
    (∀ a b, a * b - b * a = h * P a b) →
    (∀ a m, a • m - op a • m = h • L a m) →
    (∀ a b, d (a * b) = a • d b + op b • d a) →
    (∀ a, d (h * a) = h • d a) →
    (∀ a m, w (a • m) = e a • w m) →
    e h = 0 → (∀ a b, e (P a b) = 0) →
    w (d x) = ![1,0,0] → w (d y) = ![0,1,0] → w (d z) = ![0,0,1] →
    (∀ m : M, ∃ a b c : A, ∃ n : M, m = a • d x + b • d y + c • d z + h • n) →
    (∃ r, P x y = z + h * r) → (∃ r, P y z = x + h * r) →
    (∃ r, P z x = y + h * r) → False := by
  sorry

end OMA.S_mo_271232
