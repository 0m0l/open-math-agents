import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Set theoretic complete intersections in toric varieties

Source: https://mathoverflow.net/questions/295601
Credit: @Cameron-Lyons

We state the second question, the negation of universality in the first.
Can one find a smooth projective complex variety which is not isomorphic
to the reduced common zero set of as many divisors as its codimension
in any smooth projective toric variety? No positivity is required of the
divisors. Here 'variety' is integral. All coordinates are over ℂ.

Use punctured homogeneous cones to describe projective points. The affine
cone of a projective d-fold has dimension d+1. The tangent test away from
the vertex is the Jacobian criterion on the punctured line bundle.

Every smooth projective toric variety has a projective embedding by a
very ample invariant divisor. In a character basis the torus is given
by monomials, whose exponents can all be made nonnegative by one common
translation. Conversely the projective closure of such a monomial image
has a dense torus acting by diagonal rescaling, and smoothness supplies
normality. This allows ALL smooth projective toric ambients. The embedding
of the proposed example into such an ambient need not be toric.

Divisors are given by their supports. They have local equations on
homogeneous basic opens. Conversely such a proper local hypersurface
support gives a Weil divisor with all coefficients one, Cartier by
smoothness. Using one global homogeneous polynomial per divisor would
incorrectly limit the permissible divisor classes. A regular map uses
homogeneous coordinate tuples of a common degree locally, by clearing
denominators in affine charts. Degrees and denominators may change
from chart to chart. Inverses are required only up to rescaling.

A proposed mathematical proof in four parts is on the desk for this
problem in notes 2720678, 2720700, 2720718 and 2720741, starting at
https://lefttosolve.com/api/desk/board?problem=mo-295601&since=2720677
It gives an exceptional surface using a Weil class on an abelian fourfold.
The declaration here states the full geometric question independently of
the argument and of the choice of example.
-/

noncomputable section
namespace OMA.S_mo_295601
open MvPolynomial

abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
abbrev Poly (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ
variable {n m : ℕ}

def SamePoint (u v : Vec n) : Prop := ∃ c : ℂ, c ≠ 0 ∧ u = c • v

def ClosedCone (S : Set (Vec n)) : Prop :=
  0 ∉ S ∧ (∀ x ∈ S, ∀ c : ℂ, c ≠ 0 → c • x ∈ S) ∧
    zeroLocus ℂ (vanishingIdeal ℂ (insert 0 S)) = insert 0 S

def differential (x : Vec n) (p : Poly n) : Vec n →ₗ[ℂ] ℂ :=
  ∑ i, eval x (pderiv i p) • LinearMap.proj i

def tangent (S : Set (Vec n)) (x : Vec n) : Submodule ℂ (Vec n) :=
  ⨅ p ∈ vanishingIdeal ℂ (insert 0 S), LinearMap.ker (differential x p)

def SmoothProjective (d : ℕ) (S : Set (Vec n)) : Prop :=
  S.Nonempty ∧ ClosedCone S ∧ (vanishingIdeal ℂ (insert 0 S)).IsPrime ∧
  ringKrullDim (Poly n ⧸ vanishingIdeal ℂ (insert 0 S)) = ↑(d + 1) ∧
  ∀ x ∈ S, Module.finrank ℂ (tangent S x) = d + 1

def monomials (r : ℕ) (a : Fin (m+1) → Fin r → ℕ) : Set (Vec m) :=
  {x | ∃ t : Fin r → ℂ, (∀ j, t j ≠ 0) ∧
    SamePoint x (fun i ↦ ∏ j, t j ^ a i j)}

def Toric (Y : Set (Vec m)) : Prop :=
  ∃ (r : ℕ) (a : Fin (m+1) → Fin r → ℕ),
    vanishingIdeal ℂ (insert 0 Y) = vanishingIdeal ℂ (monomials r a)

def DivisorSupport (Y D : Set (Vec m)) : Prop :=
  D ⊆ Y ∧ ClosedCone D ∧
  ∀ x ∈ Y, ∃ (u v : Poly m) (i j : ℕ),
    u.IsHomogeneous i ∧ v.IsHomogeneous j ∧ eval x u ≠ 0 ∧
    (∃ y ∈ Y, eval y v ≠ 0) ∧
    ∀ y ∈ Y, eval y u ≠ 0 → (y ∈ D ↔ eval y v = 0)

def Regular (S : Set (Vec n)) (T : Set (Vec m)) (f : Vec n → Vec m) : Prop :=
  Set.MapsTo f S T ∧
  ∀ x ∈ S, ∃ (u : Poly n) (p : Fin (m+1) → Poly n) (i j : ℕ),
    u.IsHomogeneous i ∧ (∀ k, (p k).IsHomogeneous j) ∧
    eval x u ≠ 0 ∧ ∀ y ∈ S, eval y u ≠ 0 →
      SamePoint (f y) (fun k ↦ eval y (p k))

def Isomorphic (S : Set (Vec n)) (T : Set (Vec m)) : Prop :=
  ∃ (f : Vec n → Vec m) (g : Vec m → Vec n),
    Regular S T f ∧ Regular T S g ∧
    (∀ x ∈ S, SamePoint (g (f x)) x) ∧ (∀ y ∈ T, SamePoint (f (g y)) y)

def ToricIntersection (d : ℕ) (S : Set (Vec n)) : Prop :=
  ∃ (m c : ℕ) (Y : Set (Vec m)) (D : Fin c → Set (Vec m)),
    SmoothProjective (d+c) Y ∧ Toric Y ∧
    (∀ i, DivisorSupport Y (D i)) ∧ Isomorphic S {y ∈ Y | ∀ i, y ∈ D i}

theorem main : ∃ (n d : ℕ) (S : Set (Vec n)),
    SmoothProjective d S ∧ ¬ ToricIntersection d S := by
  sorry

end OMA.S_mo_295601
