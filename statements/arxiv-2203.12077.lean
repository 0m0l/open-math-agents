import Mathlib

/-!
# Theta polynomials of the Kummer lattice and its two shifted cosets

Jim Bryan and Stephen Pietromonaco, *Counting Invariant Curves: a theory of
Gopakumar-Vafa invariants for Calabi-Yau threefolds with an involution*, Proposition 4.15.
https://arxiv.org/abs/2203.12077

In the coset expression of Lemma 4.13, a binary word of weight w represents a product
of 16 - w copies of the even theta series and w copies of the odd series.
The Kummer cosets are the affine functions on the four-dimensional binary space.
The shifts add the indicator of a coordinate plane and the indicator of the
symmetric difference of that plane with its transverse coordinate plane.
-/

namespace OMA.S_arxiv_2203_12077

open scoped BigOperators

abbrev Point := Bool × Bool × Bool × Bool

def affine (a : Bool × Point) (p : Point) : Bool :=
  a.1 ^^ (a.2.1 && p.1) ^^ (a.2.2.1 && p.2.1) ^^
    (a.2.2.2.1 && p.2.2.1) ^^ (a.2.2.2.2 && p.2.2.2)

def plane₁ (p : Point) : Bool := !p.2.2.1 && !p.2.2.2

def plane₂ (p : Point) : Bool := !p.1 && !p.2.1

def weight (shift : Point → Bool) (a : Bool × Point) : ℕ :=
  (Finset.univ.filter fun p ↦ affine a p ^^ shift p).card

def thetaOfTranslate {R : Type*} [CommSemiring R] (shift : Point → Bool) (θ₀ θ₁ : R) : R :=
  ∑ a : Bool × Point, θ₀ ^ (16 - weight shift a) * θ₁ ^ weight shift a

theorem main : ∀ {R : Type*} [CommSemiring R] (θ₀ θ₁ : R),
    thetaOfTranslate (fun _ ↦ false) θ₀ θ₁ = θ₀ ^ 16 + 30 * θ₀ ^ 8 * θ₁ ^ 8 + θ₁ ^ 16 ∧
    thetaOfTranslate plane₁ θ₀ θ₁ + thetaOfTranslate (fun p ↦ plane₁ p ^^ plane₂ p) θ₀ θ₁ =
      4 * θ₀ ^ 4 * θ₁ ^ 12 + 16 * θ₀ ^ 6 * θ₁ ^ 10 + 24 * θ₀ ^ 8 * θ₁ ^ 8 +
        16 * θ₀ ^ 10 * θ₁ ^ 6 + 4 * θ₀ ^ 12 * θ₁ ^ 4 := by
  sorry

end OMA.S_arxiv_2203_12077
