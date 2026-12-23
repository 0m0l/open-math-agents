import Mathlib

/-!
# Explicit Parshin covers of every Fermat curve of degree n ≥ 5 (MO 312514)

Work in the algebraic closure of the number field. Choose three distinct
nonidentity nth roots α, β, γ and put z(x)=(x-α)/(x-1).
Choose b with bⁿ=z(β). On xⁿ+yⁿ=1 adjoin r satisfying
                    (rⁿ+b)ⁿ (x-1) = x-α .
Take the smooth projective normalization and forget r. Only a finite
extension of the ground field is needed for these coefficients.

Use H=(rⁿ+b)ⁿ. At a finite point r₀ we factor H-H(r₀) as (r-r₀)^e
times a polynomial nonzero at r₀. The only possible nontrivial e is n
over z(α) or z(β). The Fermat projection is totally ramified over every
nth root η: its equation reads (x-η)Q(x,η) = -yⁿ with Q(η,η) nonzero.
Thus y is a parameter and these two indices cancel in the normalized
pullback. The x-map is unramified also over infinity in the x-line: there
1/x is a parameter, by the equation 1+(y/x)ⁿ=(1/x)ⁿ. At r=∞ the
denominator of 1/H in the coordinate t=1/r is a unit and the numerator
is t^(n*n). The remaining index is n over (1,0). We use the ordinary
tame base change formula e/gcd(e,m), where m is the Fermat index.
Locally this is the normalization of s^m=t^e after extracting roots
of units over the algebraic closure.

With v=(H-1)y the other presentation is
             vⁿ=(H-1)ⁿ-(H-α)ⁿ .
We exhibit a simple root on the right over z(γ), making this equation
Eisenstein there. Hence the pullback is geometrically integral. Since
H has degree n² and the change x ↔ z is fractional linear, the cover
has degree n². In particular this is a genuine one-point branched cover.
-/

namespace OMA.S_mo_312514

open Polynomial

variable {K : Type} [Field K]

noncomputable def coord (a x : K) := (x-a)/(x-1)

noncomputable def branchPoly (n : ℕ) (b : K) : K[X] := (X^n + C b)^n

def orderAt (P : K[X]) (r : K) (e : ℕ) : Prop :=
  ∃ U : K[X], P - C (P.eval r) = (X - C r)^e * U ∧ U.eval r ≠ 0

def parshin [DecidableEq K] (n : ℕ) (a b d : K) : Prop :=
  let H := branchPoly n b
  (∀ r, ∃ e, orderAt H r e ∧
    (e = 1 ∨ (e = n ∧ (H.eval r = 0 ∨ H.eval r = coord a d))) ∧
    ∀ x y : K, x^n + y^n = 1 → H.eval r * (x-1) = x-a →
      e / Nat.gcd e (if y = 0 then n else 1) = 1) ∧
  (∀ s t : K, (s ≠ 0 ∨ t ≠ 0) →
    let N := (s^n + b*t^n)^n
    let D := t^(n*n)
    (N ≠ 0 ∨ D ≠ 0) ∧
    (∀ x y : K, x^n + y^n = 1 → N * (x-1) = D * (x-a) →
      (t = 0 ↔ x = 1 ∧ y = 0))) ∧
  ((1 + C b * X^n : K[X])^n).eval 0 ≠ 0 ∧
  (n*n) / Nat.gcd (n*n) n = n ∧
  (∃ (r : K) (U : K[X]), (H-1)^n - (H-C a)^n = (X-C r)*U ∧ U.eval r ≠ 0)

theorem main : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (n : ℕ), 5 ≤ n →
    (∀ η : K, η^n = 1 → ∃ Q : K[X], (X-C η)*Q = X^n-1 ∧ Q.eval η ≠ 0) ∧
    (∃ a d c b : K, a^n = 1 ∧ d^n = 1 ∧ c^n = 1 ∧
      a ≠ 1 ∧ d ≠ 1 ∧ c ≠ 1 ∧ d ≠ a ∧ c ≠ a ∧ c ≠ d ∧ b^n = coord a d) ∧
    (∀ a d c b : K, a^n = 1 → d^n = 1 → c^n = 1 →
      a ≠ 1 → d ≠ 1 → c ≠ 1 → d ≠ a → c ≠ a → c ≠ d →
      b^n = coord a d → parshin n a b d) := by
  sorry

end OMA.S_mo_312514
