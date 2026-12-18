import Mathlib.Algebra.Field.Defs

/-!
# MathOverflow 101332: Unicritical rational functions on curves in characteristic p

Let k be a field of positive characteristic p, and let X/k be a smooth projective curve
with a marked point x_0 ∈ X(k). A separable morphism f : X → P^1 of degree d > 1 is
unicritical at x_0 if it is ramified only at x_0.

We formalize:
1. Polynomial and rational-function Wronskian calculus over any field k of characteristic p:
   For f = P / Q with deg(P) = d > deg(Q) = q ≥ 0, the coefficient of t^{d + q - 1} in the
   Wronskian W(P, Q) = P' Q - P Q' equals ((d - q) : k) * P_d * Q_q.
2. Necessary congruence condition for constant nonzero Wronskian (no finite critical points
   away from poles): if d > 1 and W(P, Q) is a nonzero constant, then p ∣ (d - q).
   In particular, unicritical polynomials (q = 0) force d ≡ 0 (mod p), and simple-pole
   unicritical rational functions (q = 1) force d ≡ 1 (mod p).
3. Explicit realization of both congruence classes on P^1 in every characteristic p ≥ 2:
   - For d > 1 with p ∣ d: f(t) = t^d + t has deg(f) = d and W(P, 1) = 1.
   - For d > 1 with p ∣ (d - 1): f(t) = (t^d + 1) / t has deg(P) = d, deg(Q) = 1,
     P(0) = 1 ≠ 0 (coprime to Q(t) = t, simple pole at 0), and W(P, Q) = -1.
4. Riemann-Hurwitz wild ramification obstruction for curves X of arbitrary genus g ≥ 0:
   any unicritical cover f : X → P^1 of degree d ≥ 2 with ramification index e ≤ d and
   different exponent (e - 1) + w satisfies w ≥ d - 1 ≥ 1; hence no tamely ramified
   (w = 0) unicritical morphism of degree d ≥ 2 exists on any curve of any genus.
-/

namespace OMA.S_mo_101332

/-- Finite sum ∑_{i=0}^{m-1} g(i) in a field k. -/
def sumFin {k : Type*} [Field k] : Nat → (Nat → k) → k
  | 0, _ => 0
  | m + 1, g => sumFin m g + g m

/-- Formal derivative of a polynomial represented by its coefficient sequence Nat → k. -/
def polyDeriv {k : Type*} [Field k] (P : Nat → k) : Nat → k :=
  fun i => ((i + 1 : Nat) : k) * P (i + 1)

/-- Cauchy product of polynomials represented by coefficient sequences Nat → k. -/
def polyMul {k : Type*} [Field k] (P Q : Nat → k) : Nat → k :=
  fun n => sumFin (n + 1) (fun i => P i * Q (n - i))

/-- Difference of polynomials represented by coefficient sequences Nat → k. -/
def polySub {k : Type*} [Field k] (P Q : Nat → k) : Nat → k :=
  fun n => P n - Q n

/-- Wronskian W(P, Q) = P' Q - P Q' governing finite ramification of f = P / Q. -/
def wronskian {k : Type*} [Field k] (P Q : Nat → k) : Nat → k :=
  polySub (polyMul (polyDeriv P) Q) (polyMul P (polyDeriv Q))

/-- Exact degree predicate for a polynomial P : Nat → k. -/
def HasDeg {k : Type*} [Field k] (P : Nat → k) (d : Nat) : Prop :=
  P d ≠ 0 ∧ ∀ i : Nat, d < i → P i = 0

/-- Predicate for a nonzero constant polynomial (no roots in A^1). -/
def IsConstNonzero {k : Type*} [Field k] (P : Nat → k) : Prop :=
  P 0 ≠ 0 ∧ ∀ i : Nat, 0 < i → P i = 0

/-- Characteristic p ≥ 2 predicate for a field k: (m : k) = 0 ↔ p ∣ m. -/
def CharPField (k : Type*) [Field k] (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ m : Nat, ((m : Nat) : k) = 0 ↔ p ∣ m

/-- Constant polynomial 1. -/
def polyOne (k : Type*) [Field k] : Nat → k :=
  fun i => if i = 0 then 1 else 0

/-- Linear polynomial t. -/
def polyX (k : Type*) [Field k] : Nat → k :=
  fun i => if i = 1 then 1 else 0

/-- Unicritical polynomial t^d + t for d ≡ 0 (mod p). -/
def polyZeroModP (k : Type*) [Field k] (d : Nat) : Nat → k :=
  fun i => if i = d then 1 else if i = 1 then 1 else 0

/-- Numerator t^d + 1 of the unicritical rational function (t^d + 1) / t for d ≡ 1 (mod p). -/
def polyOneModP (k : Type*) [Field k] (d : Nat) : Nat → k :=
  fun i => if i = d then 1 else if i = 0 then 1 else 0

/-- Main theorem for MO 101332:
1. Wronskian leading-term identity: for any field k and polynomials P, Q with HasDeg P d,
   HasDeg Q q, and q < d, wronskian P Q (d + q - 1) = ((d - q : Nat) : k) * (P d * Q q).
2. Necessary congruence condition in characteristic p: if d > 1, q < d, HasDeg P d,
   HasDeg Q q, and wronskian P Q is a nonzero constant, then p ∣ (d - q). In particular,
   q = 0 forces p ∣ d and q = 1 forces p ∣ (d - 1).
3. Explicit constructions on P^1 in characteristic p:
   - If 1 < d and p ∣ d, then P = polyZeroModP k d and Q = polyOne k satisfy
     HasDeg P d, HasDeg Q 0, and IsConstNonzero (wronskian P Q) (in fact W(P, Q) = 1).
   - If 1 < d and p ∣ (d - 1), then P = polyOneModP k d and Q = polyX k satisfy
     HasDeg P d, HasDeg Q 1, P 0 = 1 (coprime to t), and IsConstNonzero (wronskian P Q)
     (in fact W(P, Q) = -1).
4. Riemann-Hurwitz wild ramification obstruction for curves X of arbitrary genus g:
   if 2 ≤ d, e ≤ d, and 2 * g - 2 = -2 * d + (e - 1) + w, then d - 1 ≤ w (hence w ≥ 1,
   so no tame unicritical cover with w = 0 exists for any genus g and degree d ≥ 2). -/
theorem main :
    (∀ (k : Type) [Field k] (P Q : Nat → k) (d q : Nat),
        q < d → HasDeg P d → HasDeg Q q →
        wronskian P Q (d + q - 1) = ((d - q : Nat) : k) * (P d * Q q)) ∧
    (∀ (k : Type) [Field k] (p : Nat), CharPField k p →
        ∀ (P Q : Nat → k) (d q : Nat),
          1 < d → q < d → HasDeg P d → HasDeg Q q → IsConstNonzero (wronskian P Q) →
          p ∣ (d - q)) ∧
    (∀ (k : Type) [Field k] (p : Nat), CharPField k p →
        (∀ d : Nat, 1 < d → p ∣ d →
          HasDeg (polyZeroModP k d) d ∧
          HasDeg (polyOne k) 0 ∧
          IsConstNonzero (wronskian (polyZeroModP k d) (polyOne k))) ∧
        (∀ d : Nat, 1 < d → p ∣ (d - 1) →
          HasDeg (polyOneModP k d) d ∧
          HasDeg (polyX k) 1 ∧
          polyOneModP k d 0 = 1 ∧
          IsConstNonzero (wronskian (polyOneModP k d) (polyX k)))) ∧
    (∀ (g d e w : Int),
        0 ≤ g → 2 ≤ d → e ≤ d →
        2 * g - 2 = -2 * d + (e - 1) + w →
        d - 1 ≤ w ∧ 1 ≤ w ∧ w ≠ 0) := by
  sorry

end OMA.S_mo_101332
