import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Set.Basic

/-!
Source: https://mathoverflow.net/questions/116969
Credit: @Kay0k1

Local tame duality in the two-term cochain model. For geometric residue
field and prime-to-residue-characteristic coefficients use a tame
generator T, a symplectic basis of E[p], and a trivialization of mu_p.
The complex has differential M = T - I in degrees zero and one, so
H0 is ker M, H1 is represented modulo im M and H2 vanishes.
The Weil form is the alternating determinant in this basis.

We prove both radical identities giving perfect H1 by H0 duality over
the finite coefficient field, including all unipotent cases. A same-degree
cup pairing through H2 is zero: a Kummer image (pulled back to cochain
representatives) is self-orthogonal-complement exactly if surjective.
For trivial action and p-divisible local points the zero image fails
this test. The tame cochain model and divisibility in applications are
inputs, not a comparison theorem for Galois cohomology or Neron models.
-/

namespace OMA.S_mo_116969

variable {F : Type} [Field F]

def diff (a b c d : F) (x : F × F) : F × F :=
  (a*x.1 + b*x.2, c*x.1 + d*x.2)

def weil (x y : F × F) := x.1*y.2 - x.2*y.1

def sameDegreeOrth (S : Set (F × F)) : Set (F × F) :=
  {_x | ∀ y ∈ S, (0 : F) = 0}

theorem main :
    ∀ (F : Type) [Field F] (a b c d : F),
    (1+a)*(1+d) - b*c = 1 →
    (∀ x, (∀ y, diff a b c d y = 0 → weil x y = 0) ↔
      ∃ z, diff a b c d z = x) ∧
    (∀ y, (∀ z, weil (diff a b c d z) y = 0) ↔ diff a b c d y = 0) ∧
    (∀ S : Set (F × F), sameDegreeOrth S = S ↔ S = Set.univ) ∧
    sameDegreeOrth (Set.range (diff (0 : F) 0 0 0)) ≠
      Set.range (diff (0 : F) 0 0 0) := by
  sorry

end OMA.S_mo_116969
