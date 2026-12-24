import Mathlib

/-!
# Computing structure sheaf cohomology on a quasiprojective variety

Source: https://mathoverflow.net/questions/476264 (Yellow Pig)
Credit: @Cameron-Lyons (Codex)

Use the affine Čech description of sheaf cohomology (Stacks Project,
tag 01X8). Write the given variety as a finite union of D₊(fᵢ) in its
projective closure Proj R. Take π to be the quotient map from the
polynomial ring to R. By taking positive powers the fᵢ can be assumed
homogeneous of a common positive degree D. The intersection indexed by
a nonempty face I is affine, with coordinate ring the degree-zero part
of R localized at the product of the fᵢ for i in I.

The following is a coordinate answer in all degrees, also valid for
nonreduced schemes. It uses actual ring localizations. A cochain on
q-fold intersections has cohomological degree q-1. Set the term for
the empty face to zero to get ordinary, unaugmented cohomology.

For each e there is a finite linear complex of homogeneous numerators.
Its differential and transition to larger e are explicit matrices.
Every Čech cocycle comes from a finite stage, and the boundary test is
exactly being a boundary at some later finite stage. Applied to the
difference of two classes brought to a common stage, this gives the
equality criterion. Thus the answer is the direct limit of the finite
matrix cohomologies. It need not be a single finite-dimensional space.
-/

namespace OMA.S_mo_476264

open MvPolynomial

variable {k σ R : Type} [Field k] [CommRing R] [Algebra k R] {m q : ℕ}

abbrev Face (m q : ℕ) := Fin q ↪o Fin m

def deleteAt (I : Face m (q+1)) (j : Fin (q+1)) : Face m q :=
  (Fin.succAboveOrderEmb j).trans I

def den (f : Fin m → R) (I : Face m q) := ∏ j, f (I j)

/-- Image of the homogeneous part of the specified degree. -/
noncomputable def piece (π : MvPolynomial σ k →ₐ[k] R) (n : ℕ) : Submodule k R :=
  (homogeneousSubmodule σ k n).map π.toLinearMap

/-- Finite stage in cohomological degree q-1. -/
noncomputable def stage (π : MvPolynomial σ k →ₐ[k] R) (m D q e : ℕ) :
    Submodule k (Face m q → R) :=
  if q = 0 then ⊥ else Submodule.pi Set.univ (fun _ => piece π (D*q*e))

/-- Matrix of the differential after clearing denominators. -/
def matrixD (f : Fin m → R) (e : ℕ) (p : Face m q → R) (I : Face m (q+1)) : R :=
  ∑ j, (-1 : R)^j.val * f (I j)^e * p (deleteAt I j)

/-- Transition from exponent e to exponent e+r. -/
def advance (f : Fin m → R) (r : ℕ) (p : Face m q → R) (I : Face m q) : R :=
  den f I ^ r * p I

abbrev Charts (f : Fin m → R) (q : ℕ) :=
  (I : Face m q) → Localization.Away (den f I)

noncomputable def frac (x : R) (e : ℕ) (p : R) : Localization.Away x :=
  algebraMap R _ p * IsLocalization.Away.invSelf x ^ e

noncomputable def realize (f : Fin m → R) (e : ℕ) (p : Face m q → R) : Charts f q :=
  fun I => frac (den f I) e (p I)

/-- Actual degree-zero local sections in the Čech complex. Each chart
may start with an unrelated denominator exponent. -/
def regular (π : MvPolynomial σ k →ₐ[k] R) (D : ℕ) (f : Fin m → R)
    (z : Charts f q) : Prop :=
  (q = 0 → z = 0) ∧ ∀ I, ∃ e p, p ∈ piece π (D*q*e) ∧ frac (den f I) e p = z I

/-- The restriction between affine intersections. -/
noncomputable def restrict (f : Fin m → R) (I : Face m (q+1)) (j : Fin (q+1)) :
    Localization.Away (den f (deleteAt I j)) →+* Localization.Away (den f I) :=
  IsLocalization.Away.lift (den f (deleteAt I j))
    (IsLocalization.Away.isUnit_of_dvd (den f I)
      (show den f (deleteAt I j) ∣ den f I from
        dvd_of_mul_left_eq (f (I j)) (Fin.prod_univ_succAbove (fun i => f (I i)) j).symm))

/-- Ordinary alternating Čech coboundary, before any denominator clearing. -/
noncomputable def cechD (f : Fin m → R) (z : Charts f q) : Charts f (q+1) :=
  fun I => ∑ j, (-1)^j.val * restrict f I j (z (deleteAt I j))

theorem main :
    ∀ (k σ R : Type) [Field k] [Finite σ] [CommRing R] [Algebra k R]
      (π : MvPolynomial σ k →ₐ[k] R) (m D : ℕ) (f : Fin m → R),
      (∀ i, f i ∈ piece π D) → ∀ q : ℕ,
    (∀ e r : ℕ, (stage π m D q e).FG ∧
      IsLinearMap k (matrixD (q := q) f e) ∧ IsLinearMap k (advance (q := q) f r) ∧
      ∀ p ∈ stage π m D q e,
        matrixD f e p ∈ stage π m D (q+1) e ∧
        advance f r p ∈ stage π m D q (e+r) ∧
        matrixD f e (matrixD f e p) = 0 ∧
        matrixD f (e+r) (advance f r p) = advance f r (matrixD f e p) ∧
        regular π D f (realize f e p) ∧
        cechD f (realize f e p) = realize f e (matrixD f e p) ∧
        realize f (e+r) (advance f r p) = realize f e p) ∧
    (∀ z : Charts f (q+1), regular π D f z → cechD f z = 0 →
      ∃ e p, p ∈ stage π m D (q+1) e ∧ matrixD f e p = 0 ∧ realize f e p = z) ∧
    (∀ e : ℕ, ∀ p ∈ stage π m D (q+1) e,
      (∃ y : Charts f q, regular π D f y ∧ cechD f y = realize f e p) ↔
        ∃ r a, a ∈ stage π m D q (e+r) ∧ matrixD f (e+r) a = advance f r p) := by
  sorry

end OMA.S_mo_476264
