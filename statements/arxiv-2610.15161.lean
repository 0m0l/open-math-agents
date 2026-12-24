import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.Fixed
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Integral line bundles on projected Richardson varieties

Source: https://arxiv.org/abs/2610.15161
Credit: @Cameron-Lyons

Anderson–Payne, Conjecture 4 and Corollary 3. We use the fractional-ideal
presentation of line bundles on the cover by translated big cells. The
assertion is proved for arbitrary rings of charts with the properties
below. This includes every projected Richardson variety of the paper.
The proof file explains the geometric dictionary and the degree-map
consequence in every characteristic.

Work over a finite Galois field of definition k in the function field F,
with group G. R i j are the rings of the twofold intersections over k,
A i j their integral models and D the integral ring on the intersection
of all charts. Diagonal entries mean single charts. Integers act through
the natural inclusion, and G acts on constants and functions. No Picard
group, trivialization theorem or extension property is taken as data.
-/

noncomputable section
namespace OMA.S_arxiv_2610_15161
open Polynomial

variable {F I J : Type} [Field F]

/-- The affine chart is normal, with a polynomial contraction to a k-point.
Here F is its function field. -/
def Contracted (k : Subfield F) (R : Subring F) : Prop :=
  k.toSubring ≤ R ∧ IsIntegrallyClosedIn R F ∧
    ∃ h : R →+* F[X], ∀ a : R,
      (h a).eval 1 = (a : F) ∧ (h a).eval 0 ∈ k ∧ ∀ n, (h a).coeff n ∈ R

/-- Ring conditions on the cover. The last two tests are respectively
injectivity of restriction modulo p and scalar extension on functions. -/
def Cover (k : Subfield F) (G : Subgroup (F ≃+* F)) (D : Subring F)
    (A R : I → I → Subring F) : Prop :=
  (∀ i, Contracted k (R i i)) ∧
  (∀ i j, R i i ≤ R i j ∧ R j j ≤ R i j ∧ A i j ≤ D ∧ A i j ≤ R i j) ∧
  (∀ s : G, ∀ a ∈ k, (s.val a) ∈ k) ∧
  (∀ s t : G, (∀ a ∈ k, s.val a = t.val a) → s = t) ∧
  (∀ s : G, ∀ i, ∀ a ∈ R i i, (s.val a) ∈ R i i) ∧
  (∀ s : G, ∀ a ∈ D, s.val a = a) ∧
  (∀ p : ℕ, p.Prime → Prime (p : D)) ∧
  (∀ i j, ∀ p : ℕ, p.Prime → ∀ a ∈ D, (p : F) * a ∈ A i j → a ∈ A i j) ∧
  (∀ i j, ∀ a ∈ R i j, (∀ s : G, s.val a = a) → ∃ n : ℕ, 0 < n ∧ (n : F) * a ∈ A i j)

/-- Local generators and dual generators of an invertible fractional ideal.
The diagonal products generate the unit ideal. Cross products express
equality of the modules on the overlaps, in both directions. -/
def InvertibleData [Fintype J] (R : I → I → Subring F) (x y : I → J → F) : Prop :=
  (∀ i, ∑ a, x i a * y i a = 1) ∧
  ∀ i j a b, x i a * y j b ∈ R i j

/-- Equality of the class with every Galois conjugate, allowing one rational
multiplier per isomorphism. No compatibility of the multipliers is required. -/
def InvariantClass (G : Subgroup (F ≃+* F)) (R : I → I → Subring F)
    (x y : I → J → F) : Prop :=
  ∀ s : G, ∃ z : F, z ≠ 0 ∧ ∀ i a b,
    s.val (x i a) * y i b / z ∈ R i i ∧ x i a * s.val (y i b) * z ∈ R i i

/-- Integral transition functions with an isomorphism to the given generic
bundle. Both orders of i,j are tested. The cocycle identity holds by cancellation.
The w_i are normalized to be units on the total intersection. -/
def IntegralModel (D : Subring F) (A R : I → I → Subring F) (x y : I → J → F) : Prop :=
  ∃ (z : F) (w : I → F), z ≠ 0 ∧
    (∀ i, w i ≠ 0 ∧ w i ∈ D ∧ (w i)⁻¹ ∈ D) ∧
    (∀ i j, w i / w j ∈ A i j) ∧
    ∀ i a, x i a / (z * w i) ∈ R i i ∧ z * w i * y i a ∈ R i i

theorem main :
    ∀ (F I J : Type) [Field F] [CharZero F] [Nonempty I] [Fintype I] [Fintype J]
      (k : Subfield F) (G : Subgroup (F ≃+* F)) [Fintype G]
      (D : Subring F) (A R : I → I → Subring F) (x y : I → J → F),
      Cover k G D A R → InvertibleData R x y →
      (InvariantClass G R x y ↔ IntegralModel D A R x y) := by
  sorry

end OMA.S_arxiv_2610_15161
