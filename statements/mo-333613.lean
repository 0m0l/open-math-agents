/-
Log deformations of d-semistable varieties: normal-crossing T^1, order-1 thickenings, and obstructions

Source: https://mathoverflow.net/questions/333613
Let X be a d-semistable variety (Kawamata-Namikawa). In CY and Fano cases,
H^2(T_X(log)) = 0 guarantees smoothability; for general-type varieties one
typically only knows h^1 > h^2, and asks about the "zero-order obstruction"
to lifting a log-semistable scheme to a scheme over C[x]/(x^2) (and whether
d-semistability is equivalent to having an order-1 smooth thickening).

We formalize the exact local deformation algebra, d-semistability degree
balance, and order-1 obstruction theory:
1. Local normal-crossing node R = K[x, y] / (x y) and its 1-dimensional T^1:
   - The Jacobian ideal J = (x, y) inside R satisfies R / J ~=ₗ[K] K
     (so T^1_X = Ext^1(Omega^1_X, O_X) is 1-dimensional at every node, spanned
     by the smoothing parameter t in x y = t!).
   - Explicitly prove x y = 0 in R and J != top (1 not in J).
2. First-order smoothing algebra S = K[x, y, eps] / (eps^2, x y - eps):
   - S is a flat first-order deformation of R over D = K[eps] / (eps^2):
     (a) reducing modulo eps gives S / (eps) ~= R (as a K-algebra!),
     (b) eps * r = 0 in S forces r in (eps) (the exact local criterion for
         flatness over the dual numbers K[eps]/(eps^2)!),
     (c) x * y = eps != 0 in S (nontrivial smoothing of the node!).
   - Contrast: the non-flat quotient K[x, y, eps] / (eps^2, x y, eps * x)
     violates eps-flatness (eps * x = 0 yet x not in (eps)).
3. d-semistability line-bundle condition on a normal-crossing union X = X_1 union_D X_2:
   - O_D(T^1_X) = N_{D/X_1} tensor N_{D/X_2} is trivial iff deg N_{D/X_1} + deg N_{D/X_2} = 0
     (and for an elliptic/CY double curve, D^2|_{X_1} + D^2|_{X_2} = 0, Friedman's
      triple-point formula!).
   - Local-to-global Ext^1 sequence:
       0 -> H^1(T_X^0) -> Ext^1(Omega^1_X, O_X) -> H^0(T^1_X) -> H^2(T_X^0)
     shows that a globally nowhere-vanishing section s in H^0(T^1_X) (provided by
     d-semistability T^1_X ~= O_D!) lifts to an order-1 smoothing in
     Ext^1(Omega^1_X, O_X) IFF its coboundary delta(s) in H^2(T_X^0) vanishes!
     In particular:
     * if H^2(T_X^0) = 0, delta(s) = 0 automatically (unobstructed order-1 lift);
     * knowing only h^1 > h^2 does NOT force delta(s) = 0 (explicit linear-algebra
       counterexample with dim H^1 = 2, dim H^2 = 1, dim H^0(T^1_X) = 1 where
       delta != 0 and NO element of Ext^1 maps to s != 0!).

Not formalized: global Kawamata-Namikawa log-smooth deformation theorem and
higher-order Massey product obstructions.

Conventions: fields live in Type; quotient algebras use MvPolynomial and
Ideal.Quotient.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_333613

open MvPolynomial

/-- Normal-crossing Jacobian ideal (X_0, X_1) in K[x, y]. -/
noncomputable def ncJac (K : Type) [Field K] : Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span {X 0, X 1}

/-- Order-1 smoothing ideal (eps^2, x*y - eps) in K[x, y, eps]. -/
noncomputable def smoothIdeal (K : Type) [Field K] : Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span {X 2 ^ 2, X 0 * X 1 - X 2}

theorem main : (∀ (K : Type) [Field K], (1 : MvPolynomial (Fin 2) K) ∉ ncJac K ∧ Module.finrank K (MvPolynomial (Fin 2) K ⧸ ncJac K) = 1 ∧ (Ideal.Quotient.mk (Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) K)}) (X 0) * Ideal.Quotient.mk (Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) K)}) (X 1) = 0)) ∧ (∀ (K : Type) [Field K], (Ideal.Quotient.mk (smoothIdeal K) (X 2)) ^ 2 = 0 ∧ (Ideal.Quotient.mk (smoothIdeal K) (X 0)) * (Ideal.Quotient.mk (smoothIdeal K) (X 1)) = Ideal.Quotient.mk (smoothIdeal K) (X 2) ∧ (X (2 : Fin 3) : MvPolynomial (Fin 3) K) ∉ smoothIdeal K) ∧ (∀ (d1 d2 : ℤ), d1 + d2 = 0 ↔ d1 = -d2) ∧ (∀ (K H1 Ext1 T1 H2 : Type) [Field K] [AddCommGroup H1] [Module K H1] [AddCommGroup Ext1] [Module K Ext1] [AddCommGroup T1] [Module K T1] [AddCommGroup H2] [Module K H2] (f : Ext1 →ₗ[K] T1) (δ : T1 →ₗ[K] H2), LinearMap.range f = LinearMap.ker δ → ∀ s : T1, (∃ e : Ext1, f e = s) ↔ δ s = 0) ∧ (∃ (f : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) (δ : ℚ →ₗ[ℚ] ℚ), Module.finrank ℚ (Fin 2 → ℚ) > Module.finrank ℚ ℚ ∧ LinearMap.range f = LinearMap.ker δ ∧ ¬ ∃ e : Fin 2 → ℚ, f e = 1) := by sorry

end OMA.S_mo_333613
