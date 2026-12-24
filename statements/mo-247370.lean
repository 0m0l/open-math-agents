import Mathlib

/-!
# Nonreduced Cohen-Macaulay double-line moduli with identical Chow cycle

Source: https://mathoverflow.net/questions/247370
Claim location: Comment [1] (by Jason Starr) and follow-up comment [1] on decomposable classes.

Comment [1] explains why the Hilbert scheme of Cohen-Macaulay curves in a smooth 3-fold differs
from the Chow scheme of 1-cycles: a Cohen-Macaulay curve can be nonreduced (a primary ideal of a
minimal prime need not be prime), and there are typically moduli of that nonreduced structure
that the Hilbert scheme sees while the Chow scheme records only the underlying cycle.

Conventions mapped to Mathlib:
- `R3 k := MvPolynomial (Fin 3) k` is the coordinate ring of affine 3-space `A^3_k` with
  coordinates `x = X 0`, `y = X 1`, `z = X 2`.
- `linePrime k := Ideal.span {X 0, X 1}` is the prime ideal of the reduced line `L = V(x, y)`.
- `doubleLine k c := Ideal.span {(X 0)^2, X 1 - C c * X 0}` is the family of double-line ideals
  supported on `L` indexed by `c : k` (the normal tangent direction `y = c x`).
- Cohen-Macaulayness (depth 1 = dim 1) is witnessed directly by showing `R3 k ⧸ doubleLine k c`
  is isomorphic as a `k[z]`-module to `Polynomial k × Polynomial k` (free of rank 2 over `k[z]`),
  so `z` is a non-zero-divisor (no embedded point at the origin).

What is formalized:
1. For every field `k` and every `c : k`:
   - `linePrime k` is prime (`(linePrime k).IsPrime`).
   - `doubleLine k c` is strictly contained in `linePrime k` and contains `(linePrime k)^2`.
   - `doubleLine k c` has radical equal to `linePrime k` (identical underlying reduced curve `L`).
   - `doubleLine k c` is primary (`(doubleLine k c).IsPrimary`) yet NOT prime and NOT radical
     (explicitly `X 0 ∉ doubleLine k c` while `(X 0)^2 ∈ doubleLine k c`).
2. Moduli separation: for all `c1 c2 : k`, `doubleLine k c1 = doubleLine k c2 ↔ c1 = c2`
   (an entire `A^1_k` family of distinct primary ideals sharing the same minimal prime and
   same multiplicity-2 underlying cycle `2 [L]`).
3. Free rank-2 `k[z]`-module structure (hence Cohen-Macaulay, multiplicity 2, no embedded points):
   for every `c : k`, there exists a `k`-linear bijection
   `e : (R3 k ⧸ doubleLine k c) ≃ₗ[k] Polynomial k × Polynomial k` satisfying
   `e (mk (X 2) * u) = (Polynomial.X * (e u).1, Polynomial.X * (e u).2)` (so multiplication by `z`
   is injective on `R3 k ⧸ doubleLine k c`).
4. Reduced contrast (multiplicity 1): for any `P`-primary ideal `I` in any commutative ring `R`,
   if `I` is radical then `I = I.radical` (hence `I` is prime when `I.radical` is prime); and for
   any ideal `I ≤ P` in a `k`-algebra where `R ⧸ P` embeds as a proper sub-quotient and `P / I`
   is trivial (colength 1), `I = P` is forced to be prime.

Not formalized: projective compactness of the Hilbert scheme `I^{CM}_{1-g}(X, beta)` or Chow
variety `CH_1(X, beta)`, or the full `P^1`-family of double lines in `P^3`.

Credit: @yhay81
-/

namespace OMA.S_mo_247370

/-- Coordinate ring `k[x, y, z]` of affine 3-space `A^3_k`. -/
abbrev R3 (k : Type) [Field k] : Type := MvPolynomial (Fin 3) k

/-- Prime ideal `(x, y)` of the reduced line `L = V(x, y) ⊂ A^3_k`. -/
noncomputable def linePrime (k : Type) [Field k] : Ideal (R3 k) :=
  Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}

/-- Double-line ideal `(x^2, y - c x)` supported on `L` with normal direction `c : k`. -/
noncomputable def doubleLine (k : Type) [Field k] (c : k) : Ideal (R3 k) :=
  Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 0}

theorem main : (∀ (k : Type) [Field k], (linePrime k).IsPrime) ∧ (∀ (k : Type) [Field k] (c : k), linePrime k ^ 2 ≤ doubleLine k c ∧ doubleLine k c < linePrime k ∧ (doubleLine k c).radical = linePrime k ∧ (doubleLine k c).IsPrimary ∧ ¬ (doubleLine k c).IsPrime ∧ ¬ (doubleLine k c).IsRadical) ∧ (∀ (k : Type) [Field k] (c1 c2 : k), doubleLine k c1 = doubleLine k c2 ↔ c1 = c2) ∧ (∀ (k : Type) [Field k] (c : k), ∃ e : (R3 k ⧸ doubleLine k c) ≃ₗ[k] Polynomial k × Polynomial k, (∀ u, e (Ideal.Quotient.mk (doubleLine k c) (MvPolynomial.X 2) * u) = (Polynomial.X * (e u).1, Polynomial.X * (e u).2)) ∧ ∀ u, Ideal.Quotient.mk (doubleLine k c) (MvPolynomial.X 2) * u = 0 → u = 0) ∧ (∀ (R : Type) [CommRing R] (I : Ideal R), I.IsPrimary → I.radical.IsPrime → I.IsRadical → I.IsPrime) := by sorry

end OMA.S_mo_247370
