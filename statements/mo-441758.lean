import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
For the ordinary ring of Grothendieck differential operators on the affine
node, the following gives a two-branch presentation order by order.
Use the normal form f(x,y) = f(x,0) + f(0,y) - f(0,0) modulo xy.
Thus functions are pairs of polynomials agreeing at zero.

A module for the ordinary differential operator ring can therefore be
specified using pairs of one-variable operators acting on the branches.
Such a pair has to induce the same map on the common residue field.
Addition and composition act componentwise by the displayed pointwise
formula. No assertion about a derived direct image or a different
definition of D-modules on singular schemes is intended.
-/
namespace OMA.S_mo_441758
open Polynomial

variable (K : Type) [Field K]

def node : Subalgebra K (K[X] × K[X]) where
  carrier := {z | z.1.coeff 0 = z.2.coeff 0}
  add_mem' := by
    intro x y hx hy
    change x.1.coeff 0 = x.2.coeff 0 at hx
    change y.1.coeff 0 = y.2.coeff 0 at hy
    change (x.1 + y.1).coeff 0 = (x.2 + y.2).coeff 0
    rw [coeff_add, coeff_add, hx, hy]
  mul_mem' := by
    intro x y hx hy
    change x.1.coeff 0 = x.2.coeff 0 at hx
    change y.1.coeff 0 = y.2.coeff 0 at hy
    change (x.1 * y.1).coeff 0 = (x.2 * y.2).coeff 0
    exact (map_mul constantCoeff x.1 y.1).trans ((congrArg₂ (· * ·) hx hy).trans (map_mul constantCoeff x.2 y.2).symm)
  algebraMap_mem' := by intro r; rfl

def orderLE {A : Type} [CommRing A] : Nat → (A → A) → Prop
  | 0, D => ∀ a x, D (a * x) = a * D x
  | n+1, D => ∀ a, orderLE n (fun x => D (a * x) - a * D x)

abbrev left (x : node K) : K[X] := x.val.1
abbrev right (x : node K) : K[X] := x.val.2

def acts (D : node K →ₗ[K] node K) (L R : K[X] →ₗ[K] K[X]) : Prop :=
  ∀ x, left K (D x) = L (left K x) ∧ right K (D x) = R (right K x)

theorem main :
    ∀ (K : Type) [Field K] (n : Nat),
    (∀ D : node K →ₗ[K] node K, orderLE n D →
      ∃ L R : K[X] →ₗ[K] K[X], acts K D L R ∧ orderLE n L ∧ orderLE n R ∧
        (∀ x y : K[X], x.coeff 0 = y.coeff 0 → (L x).coeff 0 = (R y).coeff 0)) ∧
    (∀ L R : K[X] →ₗ[K] K[X], orderLE n L → orderLE n R →
      (∀ x y : K[X], x.coeff 0 = y.coeff 0 → (L x).coeff 0 = (R y).coeff 0) →
      ∃! D : node K →ₗ[K] node K, acts K D L R ∧ orderLE n D) := by
  sorry

end OMA.S_mo_441758
