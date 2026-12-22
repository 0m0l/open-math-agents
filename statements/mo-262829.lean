import Mathlib

/-!
Source: https://mathoverflow.net/questions/262829

How large must the support of a nonzero integer weighting of bivariate
polynomials be if its sum on every fiber of every line restriction is zero?
Can the elementary bound of order q squared divided by d be improved by a
factor growing with d, even for weights zero, one and minus one?

We use polynomials in y with coefficients in K[x]. The coefficient condition
is a bound on total degree. An integer-valued function on the finite set of
polynomials of bounded degree is extended by zero to a finitely supported
function on all polynomials. Pushing it forward along restriction sums the
weights in each fiber. The two coordinate formulas cover all affine lines.

The lower bound uses all nonvertical lines. The examples over extension
fields K of finite fields k have degree d equal to twice the size of k and
support at most eight times q squared divided by d, where q is the size of K.
Thus the order of the bound is attained up to an absolute constant along
families with both d and q/d arbitrarily large, even with signed unit weights.
There is no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_262829

open Polynomial

abbrev Biv (K : Type*) [Semiring K] := Polynomial (Polynomial K)

def DegreeAtMost {K : Type*} [Field K] (d : ℕ) (Q : Biv K) : Prop :=
  ∀ i j : ℕ, (Q.coeff j).coeff i ≠ 0 → i+j ≤ d

noncomputable def slope {K : Type*} [Field K] (a b : K) : Biv K →+* Polynomial K :=
  evalRingHom (C a * X + C b)

noncomputable def vertical {K : Type*} [Field K] (b : K) : Biv K →+* Polynomial K :=
  mapRingHom (evalRingHom b)

def Balanced {K : Type*} [Field K] (f : Biv K →₀ ℤ) : Prop :=
  (∀ a b : K, Finsupp.mapDomain (slope a b) f = 0) ∧
  (∀ b : K, Finsupp.mapDomain (vertical b) f = 0)

theorem main :
    (∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
      ∀ (d : ℕ) (f : Biv K →₀ ℤ), d < Fintype.card K → f ≠ 0 →
      (∀ Q ∈ f.support, DegreeAtMost d Q) → Balanced f →
      (Fintype.card K)^2 ≤ d * (f.support.card - 1)) ∧
    (∀ (k K : Type) [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K],
      Odd (Fintype.card K) → 2 * Fintype.card k < Fintype.card K →
      ∃ f : Biv K →₀ ℤ, f ≠ 0 ∧ Balanced f ∧
        (∀ Q ∈ f.support, DegreeAtMost (2 * Fintype.card k) Q) ∧
        (∀ Q, f Q = 0 ∨ f Q = 1 ∨ f Q = -1) ∧
        Fintype.card k * f.support.card ≤ 4 * (Fintype.card K)^2) := by
  sorry

end OMA.S_mo_262829

