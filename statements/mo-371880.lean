/-
Kuznetsov components of a Gushel-Mukai threefold: mutations and exact HRR checks

Source: https://mathoverflow.net/questions/371880
For a smooth Gushel-Mukai threefold X (degree H^3 = 10, genus 6, index 1,
Pic(X) = Z * H, c_1 = H, c_2 * H = 24), the question compares two
semiorthogonal decompositions:
  D^b(X) = <Ku(X), E_X, O_X>   and   D^b(X) = <A_X, O_X, E_X^vee>,
where E_X is the rank-2 tautological pullback bundle with Chern character
ch(E_X) = 2 - H + L + (1/3) P (with H^2 = 10 L, H * L = 1, P = 1).

We formalize BOTH the exact semiorthogonal mutation theory on K_0 and the
exact Hirzebruch-Riemann-Roch Chern-character verification for X and E_X:
1. Abstract left and right mutations across an exceptional object:
   On any CommRing R or AddCommGroup V with a bi-additive Euler form
   chi : V ->+ (V ->+ Z), for an exceptional object O (chi O O = 1), define
     leftMut O F  = F - chi O F • O,
     rightMut O F = F - chi F O • O.
   Prove:
   - Exact orthogonality: chi O (leftMut O F) = 0 and chi (rightMut O F) O = 0;
   - Idempotence on orthogonals: leftMut O (leftMut O F) = leftMut O F;
   - Projection-mutation invariance: if chi O E = 0, chi E O = 0 fails in general,
     and for an exceptional pair (E, O) with chi O E = 0, mutating F across O
     and E yields an element orthogonal to BOTH O and E!
2. Exact Hirzebruch-Riemann-Roch for a Gushel-Mukai threefold (H^3 = 10, c_2.H = 24):
   Represent Chern characters (c0, c1, c2, c3) in Q^4 as c0 + c1*H + c2*L + c3*P
   with product table H^2 = 10 L, H*L = P, and Todd class
     td(X) = (1, 1/2, (10 + 24)/12, 1) = (1, 1/2, 17/6, 1).
   Wait: care with L-basis: H^2 = 10 L so (H^2 + c_2)/12 * H = (10 + 24)/12 = 17/6,
   so defining the HRR pairing directly as
     hrrGM (c0, c1, c2, c3) = c0 * 1 + c1 * (17 / 6) + c2 * (1 / 2) + c3 * 1
   and the Chern-character multiplication
     chMul (a0, a1, a2, a3) (b0, b1, b2, b3)
       = (a0*b0, a0*b1 + a1*b0, a0*b2 + 10*a1*b1 + a2*b0, a0*b3 + a1*b2 + a2*b1 + a3*b0)
   and dual chDual (a0, a1, a2, a3) = (a0, -a1, a2, -a3), prove EXACTLY:
   - chi(O_X) = hrrGM (1, 0, 0, 0) = 1;
   - chi(O_X(H)) = hrrGM (1, 1, 5, 5/3) = 8 (= g + 2 for g = 6!);
   - chi(E_X) = hrrGM (2, -1, 1, 1/3) = 0 (so E_X in O_X^perp!);
   - chi(E_X^vee) = hrrGM (chDual chE) = 5 (= dim C^5!);
   - chi(E_X, E_X) = hrrGM (chMul (chDual chE) chE) = 1 (E_X is exceptional!);
   - ch(E_X) * ch(O_X(H)) = ch(E_X^vee) (matching E_X^vee ~= E_X(H) since det E_X = -H!).
   - Serre twist comparison: chi(E_X, O_X) = 5 and chi(O_X, E_X) = 0, so the
     exceptional pair (E_X, O_X) satisfies the exact semiorthogonal condition!

Not formalized: full triangulated equivalence Ku(X) ~= A_X via the Kuznetsov-Perry
double-projection functor (Compositio Math. 154, 2018, Section 2.8).

Conventions: abelian groups live in Type; Chern characters live in Q^4.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_371880

/-- Left mutation across an object O with respect to a bi-additive Euler form chi. -/
def leftMut {V : Type} [AddCommGroup V] (χ : V →+ (V →+ ℤ)) (O F : V) : V :=
  F - (χ O F) • O

/-- Right mutation across an object O with respect to a bi-additive Euler form chi. -/
def rightMut {V : Type} [AddCommGroup V] (χ : V →+ (V →+ ℤ)) (O F : V) : V :=
  F - (χ F O) • O

/-- Chern character tuple (c0, c1, c2, c3) for c0 + c1*H + c2*L + c3*P on a GM threefold. -/
abbrev ChGM := ℚ × ℚ × ℚ × ℚ

/-- Hirzebruch-Riemann-Roch Euler characteristic on a GM threefold (H^3=10, c2.H=24). -/
def hrrGM (a : ChGM) : ℚ :=
  a.1 + a.2.1 * (17 / 6) + a.2.2.1 * (1 / 2) + a.2.2.2

/-- Cohomology ring product on ChGM with H^2 = 10*L and H*L = P. -/
def chMul (a b : ChGM) : ChGM :=
  (a.1 * b.1,
   a.1 * b.2.1 + a.2.1 * b.1,
   a.1 * b.2.2.1 + 10 * a.2.1 * b.2.1 + a.2.2.1 * b.1,
   a.1 * b.2.2.2 + a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1 + a.2.2.2 * b.1)

/-- Dual Chern character (negating odd degrees c1 and c3). -/
def chDual (a : ChGM) : ChGM :=
  (a.1, -a.2.1, a.2.2.1, -a.2.2.2)

theorem main : (∀ (V : Type) [AddCommGroup V] (χ : V →+ (V →+ ℤ)) (O F : V), χ O O = 1 → χ O (leftMut χ O F) = 0 ∧ χ (rightMut χ O F) O = 0 ∧ leftMut χ O (leftMut χ O F) = leftMut χ O F ∧ rightMut χ O (rightMut χ O F) = rightMut χ O F) ∧ (∀ (V : Type) [AddCommGroup V] (χ : V →+ (V →+ ℤ)) (E O F : V), χ E E = 1 → χ O O = 1 → χ O E = 0 → let F1 := leftMut χ O F; let F2 := leftMut χ E F1; χ O F2 = 0 ∧ χ E F2 = 0) ∧ (let chO : ChGM := (1, 0, 0, 0); let chH : ChGM := (1, 1, 5, 5 / 3); let chE : ChGM := (2, -1, 1, 1 / 3); hrrGM chO = 1 ∧ hrrGM chH = 8 ∧ hrrGM chE = 0 ∧ hrrGM (chDual chE) = 5 ∧ hrrGM (chMul (chDual chE) chE) = 1 ∧ hrrGM (chMul (chDual chO) chE) = 0 ∧ hrrGM (chMul (chDual chE) chO) = 5 ∧ chMul chE chH = chDual chE) := by sorry

end OMA.S_mo_371880
