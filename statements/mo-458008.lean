import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Degree.Units

/-!
# A smooth multiplicative quiver variety with no contraction
https://mathoverflow.net/questions/458008

Property 4 fails. Use the Jordan quiver, dimension one, parameter one,
zero stability and no framing. Over every commutative complex algebra
the doubled representation consists of two scalars x,y. The multiplicative
moment equation is (1+xy)(1+yx)⁻¹ = 1 on the open where the factors are
invertible. Base change at the vertex acts by simultaneous conjugation.

We verify the equation and gauge action on *all* test algebras. The action
is trivial, hence the full ring is invariant, and the affine quotient X₀
(and X at zero stability) is the smooth principal open represented below.
This is also the basic single-pair multiplicative hypertoric space for
the trivial reducing subtorus.

Even allowing unrelated algebraic orbit curves for different points, there
is no common limiting point. An algebraic contracting action would restrict
on each orbit to such an affine-line map, taking 1 to the given point and
0 to the center.
-/
noncomputable section
namespace OMA.S_mo_458008

open MvPolynomial

abbrev B := MvPolynomial Bool ℂ
def z : B := 1 + X false * X true
abbrev A := Localization.Away z
def a : A := algebraMap B A (X false)
def b : A := algebraMap B A (X true)

def fibre {T : Type} [CommRing T] (x y : T) : Prop :=
  IsUnit (1 + x*y) ∧ IsUnit (1 + y*x) ∧ 1 + x*y = 1 + y*x

def commonCenter : Prop :=
  ∃ c : A →ₐ[ℂ] ℂ, ∀ p : A →ₐ[ℂ] ℂ, ∃ f : A →ₐ[ℂ] Polynomial ℂ,
    ∀ r, Polynomial.eval 0 (f r) = c r ∧ Polynomial.eval 1 (f r) = p r

theorem main :
    (∀ (T : Type) [CommRing T] [Algebra ℂ T] (x y : T),
      (fibre x y ↔ ∃! p : A →ₐ[ℂ] T, p a = x ∧ p b = y) ∧
      (∀ g : Tˣ, (g : T) * x * (↑g⁻¹ : T) = x ∧ (g : T) * y * (↑g⁻¹ : T) = y)) ∧
    Algebra.Smooth ℂ A ∧ ¬ commonCenter := by
  sorry

end OMA.S_mo_458008
