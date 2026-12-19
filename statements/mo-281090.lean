import Mathlib.Init

namespace OMA.S_mo_281090

/-!
# Identifying Components of Points on Elliptic Curves with Kodaira Symbol I_{2n}^* (mo-281090)

First-principles formalization over an arbitrary discrete valuation field K
(with residue characteristic != 2) of an elliptic curve E/K with split Kodaira
reduction type I_{2n}^* (n >= 1), proving:
1. The valuation gap: no point (x, y) in E(K) has 2 <= v(x) <= n.
2. Exact valuation criteria identifying which of the four components of
   Phi(E/K) ~= Z/2Z x Z/2Z any point P in E(K) reduces to.
3. Uniqueness and exhaustiveness of the component assignment.
4. Full compatibility with the elliptic curve chord-and-tangent group law
   (homomorphism E(K) -> Z/2Z x Z/2Z).
5. Non-vacuity: existence of a concrete discrete valuation field and I_{2n}^*
   curve for every n >= 1.
-/

/-- A field equipped with a discrete valuation v : K \ {0} -> Z (encoded as
    Option Int with none = +infty for 0), uniformizer pi, and residue char != 2. -/
structure DVField where
  K : Type
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_comm : ∀ a b : K, add a b = add b a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  mul_comm : ∀ a b : K, mul a b = mul b a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  val : K → Option Int
  val_zero : val zero = none
  val_ne_zero : ∀ a : K, a ≠ zero → ∃ k : Int, val a = some k
  val_mul : ∀ (a b : K) (ka kb : Int),
    val a = some ka → val b = some kb → val (mul a b) = some (ka + kb)
  val_add_ge : ∀ (a b : K) (k : Int),
    (∀ ka : Int, val a = some ka → k ≤ ka) →
    (∀ kb : Int, val b = some kb → k ≤ kb) →
    ∀ kc : Int, val (add a b) = some kc → k ≤ kc
  val_neg : ∀ a : K, val (neg a) = val a
  pi : K
  val_pi : val pi = some 1
  val_two : val (add one one) = some 0

/-- Subtraction in a discrete valuation field. -/
def fSub (F : DVField) (a b : F.K) : F.K :=
  F.add a (F.neg b)

/-- Nonnegative integer power in a discrete valuation field. -/
def fPow (F : DVField) (a : F.K) : Nat → F.K
  | 0 => F.one
  | m + 1 => F.mul (fPow F a m) a

/-- Valuation lower bound v(a) >= k (always true for a = 0). -/
def vGe (F : DVField) (k : Int) (a : F.K) : Prop :=
  ∀ m : Int, F.val a = some m → k ≤ m

/-- Split Kodaira type I_{2n}^* (n >= 1) minimal short Weierstrass model
    y^2 = x^3 + a2 x^2 + a4 x + a6 over a discrete valuation field F. -/
structure I2nStarCurve (F : DVField) where
  n : Nat
  n_pos : 1 ≤ n
  alpha : F.K
  beta : F.K
  gamma : F.K
  r1 : F.K
  r2 : F.K
  val_alpha : F.val alpha = some 0
  beta_int : vGe F 0 beta
  gamma_int : vGe F 0 gamma
  r1_int : vGe F 0 r1
  r2_int : vGe F 0 r2
  r1_ne_r2 : F.val (fSub F r1 r2) = some 0
  quad_sum : vGe F 1 (F.add beta (F.mul alpha (F.add r1 r2)))
  quad_prod : vGe F 1 (fSub F gamma (F.mul (F.mul alpha r1) r2))

/-- Coefficient a2 = pi * alpha of the I_{2n}^* Weierstrass equation. -/
def coeffA2 {F : DVField} (C : I2nStarCurve F) : F.K :=
  F.mul F.pi C.alpha

/-- Coefficient a4 = pi^(n + 2) * beta of the I_{2n}^* Weierstrass equation. -/
def coeffA4 {F : DVField} (C : I2nStarCurve F) : F.K :=
  F.mul (fPow F F.pi (C.n + 2)) C.beta

/-- Coefficient a6 = pi^(2n + 3) * gamma of the I_{2n}^* Weierstrass equation. -/
def coeffA6 {F : DVField} (C : I2nStarCurve F) : F.K :=
  F.mul (fPow F F.pi (2 * C.n + 3)) C.gamma

/-- Right-hand side x^3 + a2 x^2 + a4 x + a6 of the Weierstrass equation. -/
def weierRHS {F : DVField} (C : I2nStarCurve F) (x : F.K) : F.K :=
  F.add (F.add (F.add (F.mul (F.mul x x) x) (F.mul (coeffA2 C) (F.mul x x)))
    (F.mul (coeffA4 C) x)) (coeffA6 C)

/-- Derivative 3x^2 + 2 a2 x + a4 of the Weierstrass cubic. -/
def weierDeriv {F : DVField} (C : I2nStarCurve F) (x : F.K) : F.K :=
  let two := F.add F.one F.one
  let three := F.add two F.one
  F.add (F.add (F.mul three (F.mul x x)) (F.mul (F.mul two (coeffA2 C)) x)) (coeffA4 C)

/-- A K-rational point on the I_{2n}^* elliptic curve E(K). -/
inductive Point {F : DVField} (C : I2nStarCurve F) where
  | O : Point C
  | affine (x y : F.K) (onCurve : F.mul y y = weierRHS C x) : Point C

/-- Negation -P on E(K). -/
def negPt {F : DVField} (C : I2nStarCurve F) : Point C → Point C
  | Point.O => Point.O
  | Point.affine x y h =>
    Point.affine x (F.neg y) (by
      have hneg : F.mul (F.neg y) (F.neg y) = F.mul y y := by
        have h0 : ∀ u : F.K, F.mul u F.zero = F.zero := by
          intro u
          have hd := F.left_distrib u F.zero F.zero
          rw [F.zero_add] at hd
          have h1 := congrArg (F.add (F.neg (F.mul u F.zero))) hd
          rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h1
          exact h1.symm
        have hnm : ∀ u v : F.K, F.mul u (F.neg v) = F.neg (F.mul u v) := by
          intro u v
          have hd := F.left_distrib u (F.neg v) v
          rw [F.add_left_neg, h0] at hd
          have h1 := congrArg (F.add (F.neg (F.mul u v))) hd
          rw [F.add_comm (F.neg (F.mul u v)) F.zero, F.zero_add,
              F.add_comm (F.neg (F.mul u v)), F.add_assoc,
              F.add_comm (F.mul u v), F.add_left_neg, F.add_comm _ F.zero, F.zero_add] at h1
          exact h1.symm
        have hnn : ∀ u : F.K, F.neg (F.neg u) = u := by
          intro u
          have h1 := F.add_left_neg (F.neg u)
          have h2 := congrArg (fun z => F.add z u) h1
          rw [F.zero_add, F.add_assoc, F.add_left_neg, F.add_comm _ F.zero, F.zero_add] at h2
          exact h2
        rw [hnm, F.mul_comm (F.neg y) y, hnm, hnn]
      rw [hneg, h])

/-- Chord-and-tangent elliptic curve addition relation P1 + P2 = P3 on E(K). -/
def IsSum {F : DVField} (C : I2nStarCurve F) : Point C → Point C → Point C → Prop
  | Point.O, P2, P3 => P3 = P2
  | P1, Point.O, P3 => P3 = P1
  | Point.affine x1 y1 _, Point.affine x2 y2 _, Point.O =>
    x1 = x2 ∧ F.add y1 y2 = F.zero
  | Point.affine x1 y1 _, Point.affine x2 y2 _, Point.affine x3 y3 _ =>
    (x1 ≠ x2 ∧
      let lam := F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))
      x3 = fSub F (fSub F (fSub F (F.mul lam lam) (coeffA2 C)) x1) x2 ∧
      y3 = fSub F (F.mul lam (fSub F x1 x3)) y1) ∨
    (x1 = x2 ∧ y1 = y2 ∧ y1 ≠ F.zero ∧
      let lam := F.mul (weierDeriv C x1) (F.inv (F.mul (F.add F.one F.one) y1))
      x3 = fSub F (fSub F (fSub F (F.mul lam lam) (coeffA2 C)) x1) x1 ∧
      y3 = fSub F (F.mul lam (fSub F x1 x3)) y1)

/-- The Klein four-group Z/2Z x Z/2Z modeling the component group Phi(I_{2n}^*). -/
abbrev Comp := Bool × Bool

/-- Group law on Z/2Z x Z/2Z (componentwise XOR). -/
def compAdd (c1 c2 : Comp) : Comp :=
  (xor c1.1 c2.1, xor c1.2 c2.2)

/-- Explicit valuation criterion identifying which component of Phi(I_{2n}^*) ~= Z/2Z x Z/2Z
    a point P in E(K) lies on:
    - (false, false): identity component (P = O or v(x) <= 0)
    - (false, true):  near non-identity component (v(x) = 1)
    - (true, false):  far component 1 (v(x - pi^(n+1) * r1) >= n + 2)
    - (true, true):   far component 2 (v(x - pi^(n+1) * r2) >= n + 2) -/
def InComp {F : DVField} (C : I2nStarCurve F) (P : Point C) (c : Comp) : Prop :=
  match P, c with
  | Point.O, (false, false) => True
  | Point.O, _ => False
  | Point.affine x _ _, (false, false) => ¬ vGe F 1 x
  | Point.affine x _ _, (false, true) => F.val x = some 1
  | Point.affine x _ _, (true, false) => vGe F ((C.n : Int) + 2) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r1))
  | Point.affine x _ _, (true, true) => vGe F ((C.n : Int) + 2) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r2))

/-- Main theorem answering mo-281090 on identifying components of points on elliptic
    curves with Kodaira symbol I_{2n}^* (n >= 1):
    1. Valuation gap: no point (x, y) in E(K) satisfies 2 <= v(x) <= n.
    2. Near component criterion: v(x) = 1 forces v(x + pi * alpha) >= 2 and v(y) >= 2.
    3. Far component criterion: v(x) >= n + 1 forces v(y) >= n + 2 and reduction of
       x / pi^(n+1) to either r1 or r2 mod pi.
    4. Exhaustive & exclusive partition: every point P in E(K) belongs to a unique
       component c in Z/2Z x Z/2Z.
    5. Component group homomorphism: InComp sends O to (0, 0), preserves negation,
       and satisfies InComp(P1 + P2) = compAdd(InComp(P1), InComp(P2)) under the
       chord-and-tangent group law.
    6. Non-vacuity: for every n >= 1, there exists a discrete valuation field F and
       an I_{2n}^* curve C over F with parameter C.n = n. -/
theorem main :
    (∀ (F : DVField) (C : I2nStarCurve F) (x y : F.K) (k : Int),
      F.mul y y = weierRHS C x → F.val x = some k → ¬ (2 ≤ k ∧ k ≤ (C.n : Int))) ∧
    (∀ (F : DVField) (C : I2nStarCurve F) (x y : F.K),
      F.mul y y = weierRHS C x → F.val x = some 1 → vGe F 2 (F.add x (coeffA2 C)) ∧ vGe F 2 y) ∧
    (∀ (F : DVField) (C : I2nStarCurve F) (x y : F.K),
      F.mul y y = weierRHS C x → vGe F ((C.n : Int) + 1) x →
      vGe F ((C.n : Int) + 2) y ∧
      (vGe F ((C.n : Int) + 2) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r1)) ∨
       vGe F ((C.n : Int) + 2) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r2)))) ∧
    (∀ (F : DVField) (C : I2nStarCurve F) (P : Point C),
      (∃ c : Comp, InComp C P c) ∧
      (∀ c1 c2 : Comp, InComp C P c1 → InComp C P c2 → c1 = c2)) ∧
    (∀ (F : DVField) (C : I2nStarCurve F),
      InComp C Point.O (false, false) ∧
      (∀ (P : Point C) (c : Comp), InComp C P c → InComp C (negPt C P) c) ∧
      (∀ (P1 P2 P3 : Point C) (c1 c2 : Comp),
        IsSum C P1 P2 P3 → InComp C P1 c1 → InComp C P2 c2 →
        InComp C P3 (compAdd c1 c2))) ∧
    (∀ n : Nat, 1 ≤ n → ∃ (F : DVField) (C : I2nStarCurve F), C.n = n) := by
  sorry

end OMA.S_mo_281090
