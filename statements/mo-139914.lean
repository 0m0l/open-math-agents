import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/139914
Credit: @Kay0k1

An explicit isotrivial degeneration for the plane model of X₁(11)
given by y² + y = x³ - x². In homogeneous coordinates take
X³ - t²ZX² - (Y²Z + t³YZ²). Treating X as the polynomial variable
over R = k[t,Y,Z] gives the homogeneous coordinate algebra. We prove
it free with cubic defining polynomial over any nontrivial coefficient
ring, so in particular flat over the parameter ring. Scaling X,Y by
t²,t³ identifies every nonzero fiber with the original plane cubic.
The zero fiber is the binomial cubic X³ = Y²Z and we parametrize its
entire affine chart over any field.

The modular identification over the rationals is external. The result
is at the level of equations and coordinate algebras, not a Proj
construction or a uniform result for large primes.
-/

namespace OMA.S_mo_139914
open Polynomial

noncomputable def cubic {R : Type} [CommRing R] (t y z : R) : R[X] :=
  X ^ 3 - (C (t ^ 2 * z) * X ^ 2 + C (y ^ 2 * z + t ^ 3 * y * z ^ 2))

theorem main :
    (∀ (R : Type) [CommRing R] [Nontrivial R] (t y z : R),
      (cubic t y z).natDegree = 3 ∧ Module.Free R (AdjoinRoot (cubic t y z)) ∧
        Module.Finite R (AdjoinRoot (cubic t y z))) ∧
    (∀ (K : Type) [Field K] (t x y z : K), t ≠ 0 →
      ((cubic t (t ^ 3 * y) z).eval (t ^ 2 * x) = 0 ↔
        (cubic 1 y z).eval x = 0)) ∧
    (∀ (K : Type) [Field K] (x y : K),
      (cubic 0 y 1).eval x = 0 ↔ ∃ s : K, x = s ^ 2 ∧ y = s ^ 3) := by
  sorry

end OMA.S_mo_139914
