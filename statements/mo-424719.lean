import Mathlib

/-!
# Relative hyperplane divisors on an arithmetic quadric

Source: https://mathoverflow.net/questions/424719

Let p be a prime and X = Proj ℤ[x₀,x₁,x₂]/(x₀x₁ − p x₂²). The post asks why
the hyperplane linear system of X contains effective divisors that are not
relative over Spec ℤ, and how to select the relative effective divisors.

For each prime p, the sections x₀ and x₁ give effective Cartier divisors
that are not flat over ℤ, while x₂ gives a flat effective Cartier divisor
in the same system. For every integral linear form defining an effective
Cartier divisor, the divisor is flat over ℤ if and only if the section
is a non-zero-divisor on every closed fiber.

We use the three standard affine charts of X. On D₊(x₀) set t = x₂/x₀,
so x₁/x₀ = p t². On D₊(x₁) set t = x₂/x₁, so x₀/x₁ = p t².
On D₊(x₂) use u = x₀/x₂ and v = x₁/x₂, with uv = p. An effective Cartier
divisor is defined by multiplication-injective chart equations. Flatness
over ℤ is flatness of their quotient chart rings. The affine rings of the
fiber at a prime q result from quotienting the chart rings by q.

This treats the concrete hyperplane question. The further question about
comparing relative Picard functors under blowup is outside this claim.
-/

namespace OMA.S_mo_424719

open Polynomial

abbrev Line := Polynomial ℤ
abbrev Plane := Polynomial Line

/-- The chart D₊(x₂), with inner variable u and outer variable v. -/
abbrev NodeChart (p : ℕ) :=
  Plane ⧸ Ideal.span ({C (X : Line) * X - C (C (p : ℤ))} : Set Plane)

/-- The equation of the hyperplane a x₀ + b x₁ + c x₂ on D₊(x₀). -/
noncomputable def eqOnZero (p : ℕ) (a b c : ℤ) : Line :=
  C a + C (b * p) * X ^ 2 + C c * X

/-- The equation on D₊(x₁). -/
noncomputable def eqOnOne (p : ℕ) (a b c : ℤ) : Line :=
  eqOnZero p b a c

/-- The equation on D₊(x₂). -/
noncomputable def eqOnTwo (p : ℕ) (a b c : ℤ) : NodeChart p :=
  Ideal.Quotient.mk _ (C (C a * X) + C (C b) * X + C (C c))

abbrev Cut {A : Type*} [CommRing A] (s : A) :=
  A ⧸ Ideal.span ({s} : Set A)

/-- Multiplication by the chart equation has zero kernel. -/
def RegularEquation {A : Type*} [CommRing A] (s : A) : Prop :=
  ∀ g : A, s * g = 0 → g = 0

def Effective (p : ℕ) (a b c : ℤ) : Prop :=
  RegularEquation (eqOnZero p a b c) ∧
  RegularEquation (eqOnOne p a b c) ∧
  RegularEquation (eqOnTwo p a b c)

def FlatOverBase (p : ℕ) (a b c : ℤ) : Prop :=
  Module.Flat ℤ (Cut (eqOnZero p a b c)) ∧
  Module.Flat ℤ (Cut (eqOnOne p a b c)) ∧
  Module.Flat ℤ (Cut (eqOnTwo p a b c))

def RegularOnClosedFibers {A : Type*} [CommRing A] (s : A) : Prop :=
  ∀ q : ℕ, q.Prime →
    RegularEquation (Ideal.Quotient.mk (Ideal.span ({(q : A)} : Set A)) s)

theorem main : ∀ p : ℕ, p.Prime →
    (Effective p 1 0 0 ∧ ¬ FlatOverBase p 1 0 0) ∧
    (Effective p 0 1 0 ∧ ¬ FlatOverBase p 0 1 0) ∧
    (Effective p 0 0 1 ∧ FlatOverBase p 0 0 1) ∧
    (∀ a b c : ℤ, Effective p a b c →
      (FlatOverBase p a b c ↔
        RegularOnClosedFibers (eqOnZero p a b c) ∧
        RegularOnClosedFibers (eqOnOne p a b c) ∧
        RegularOnClosedFibers (eqOnTwo p a b c))) := by
  sorry

end OMA.S_mo_424719
