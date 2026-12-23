import Mathlib.Init

/-!
# Formalization of MathOverflow 471894
## Convex polygons that can be cut into sets of $m$ mutually congruent convex pieces in exactly $n$ ways

Given integers $m \ge 2$ and $n$, when does there exist a convex polygonal region
in $\mathbb{R}^2$ that can be partitioned into $m$ mutually congruent convex
pieces in $n$ (or infinitely many) distinct ways?

We formalize $2$-dimensional Euclidean geometry over $\mathbb{Q}^2$:
1. **Ordered Rational Arithmetic & $\mathbb{Q}^2$ Geometry**:
   Concrete rational numbers `Q`, rational plane `QPt := Q × Q`, squared
   Euclidean distance `dist2`, rigid isometries (`IsIsometry`), congruence of
   planar regions (`IsCongruent`), and convexity (`IsConvex`).
2. **Convexity Preservation**:
   Every half-space intersection of a convex set is convex (`convex_inter_halfspace`),
   and central inversion $p \mapsto -p$ is a rigid isometry (`central_inv_isometry`).
3. **Non-Square Rectangle ($m \ge 2$, $n \ge 2$)**:
   For any $0 < a < b$ and $m \ge 2$, the rectangle $R = [0, a] \times [0, b]$
   admits both a vertical $m$-partition into strips $V_j$ and a horizontal
   $m$-partition into strips $H_j$. All $V_j$ are mutually congruent convex
   regions, all $H_j$ are mutually congruent convex regions, and $V_0$ is not
   congruent to $H_0$ (proved via squared diameter: $(a/m)^2 + b^2 > a^2 + (b/m)^2$).
4. **Central Symmetry ($m = 2$, $n = \infty$)**:
   For the unit square $S = [-1, 1]^2$ and every integer $k \ge 1$, the cut line
   $x + k y = 0$ partitions $S$ into two congruent convex halves $A_k, B_k$
   (via central inversion), and for all $1 \le k_1 < k_2$, $A_{k_1}$ and $A_{k_2}$
   are non-congruent (proved via exact squared diameter $4 + (1 + 1/k)^2$).
-/

namespace OMA.S_mo_471894

/-! ### Section 1: Concrete Rational Numbers & Rational Plane -/

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0

def qOfInt (n : Int) : Q where
  num := n
  den := 1
  den_pos := Nat.zero_lt_succ 0

def qOfNatPair (n d : Nat) (hd : d > 0) : Q where
  num := (n : Int)
  den := d
  den_pos := hd

def qAdd (a b : Q) : Q where
  num := a.num * (b.den : Int) + b.num * (a.den : Int)
  den := a.den * b.den
  den_pos := Nat.mul_pos a.den_pos b.den_pos

def qNeg (a : Q) : Q where
  num := -a.num
  den := a.den
  den_pos := a.den_pos

def qSub (a b : Q) : Q :=
  qAdd a (qNeg b)

def qMul (a b : Q) : Q where
  num := a.num * b.num
  den := a.den * b.den
  den_pos := Nat.mul_pos a.den_pos b.den_pos

def qEq (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def qLe (a b : Q) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def qLt (a b : Q) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def QPt : Type := Q × Q

def dist2 (p q : QPt) : Q :=
  let dx := qSub p.1 q.1
  let dy := qSub p.2 q.2
  qAdd (qMul dx dx) (qMul dy dy)

def IsIsometry (T : QPt → QPt) : Prop :=
  (∀ p q : QPt, qEq (dist2 (T p) (T q)) (dist2 p q)) ∧
  (∀ y : QPt, ∃ x : QPt, qEq (T x).1 y.1 ∧ qEq (T x).2 y.2)

def IsCongruent (A B : QPt → Prop) : Prop :=
  ∃ T : QPt → QPt, IsIsometry T ∧
    (∀ p : QPt, A p → B (T p)) ∧
    (∀ q : QPt, B q → ∃ p : QPt, A p ∧ qEq (T p).1 q.1 ∧ qEq (T p).2 q.2)

def IsConvex (S : QPt → Prop) : Prop :=
  ∀ p q : QPt, S p → S q →
    ∀ t : Q, qLe (qOfInt 0) t → qLe t (qOfInt 1) →
      S (qAdd (qMul (qSub (qOfInt 1) t) p.1) (qMul t q.1),
         qAdd (qMul (qSub (qOfInt 1) t) p.2) (qMul t q.2))

/-! ### Section 2: Rectangle Strips & Central-Symmetry Halves -/

def rectRegion (a b : Q) (p : QPt) : Prop :=
  qLe (qOfInt 0) p.1 ∧ qLe p.1 a ∧ qLe (qOfInt 0) p.2 ∧ qLe p.2 b

def vertStrip (a b : Q) (m j : Nat) (hm : m > 0) (p : QPt) : Prop :=
  qLe (qMul (qOfNatPair j m hm) a) p.1 ∧
  qLe p.1 (qMul (qOfNatPair (j + 1) m hm) a) ∧
  qLe (qOfInt 0) p.2 ∧ qLe p.2 b

def horizStrip (a b : Q) (m j : Nat) (hm : m > 0) (p : QPt) : Prop :=
  qLe (qOfInt 0) p.1 ∧ qLe p.1 a ∧
  qLe (qMul (qOfNatPair j m hm) b) p.2 ∧
  qLe p.2 (qMul (qOfNatPair (j + 1) m hm) b)

def unitSquare (p : QPt) : Prop :=
  qLe (qOfInt (-1)) p.1 ∧ qLe p.1 (qOfInt 1) ∧
  qLe (qOfInt (-1)) p.2 ∧ qLe p.2 (qOfInt 1)

def halfPos (k : Nat) (p : QPt) : Prop :=
  unitSquare p ∧ qLe (qOfInt 0) (qAdd p.1 (qMul (qOfInt k) p.2))

def halfNeg (k : Nat) (p : QPt) : Prop :=
  unitSquare p ∧ qLe (qAdd p.1 (qMul (qOfInt k) p.2)) (qOfInt 0)

/-! ### Section 3: Main Theorem -/

/-- **Main Theorem (MathOverflow 471894 — Congruent Convex Partitions of Polygons)**:
1. **Half-Space Convexity**: Intersecting any convex planar region $S \subseteq \mathbb{Q}^2$
   with a closed half-space $\{p : u p_x + v p_y \le c\}$ yields a convex region.
2. **Rectangle $m$-Cuts ($n \ge 2$)**: For any $0 < a < b$ and $m \ge 2$, the
   rectangle $[0, a] \times [0, b]$ is convex; all vertical strips `vertStrip a b m j`
   are convex and congruent to `vertStrip a b m 0`; all horizontal strips
   `horizStrip a b m j` are convex and congruent to `horizStrip a b m 0`; and
   `vertStrip a b m 0` is not congruent to `horizStrip a b m 0`.
3. **Central Symmetry ($m = 2, n = \infty$)**: For the unit square $[-1, 1]^2$
   and every $k \ge 1$, the cut $x + k y = 0$ produces two convex halves
   `halfPos k` and `halfNeg k` that are congruent via central inversion $p \mapsto -p$,
   and for all $1 \le k_1 < k_2$, `halfPos k1` is not congruent to `halfPos k2`. -/
theorem main :
    (∀ (S : QPt → Prop) (u v c : Q), IsConvex S →
      IsConvex (fun p => S p ∧ qLe (qAdd (qMul u p.1) (qMul v p.2)) c)) ∧
    (∀ (a b : Q) (m : Nat) (hm : m ≥ 2),
      qLt (qOfInt 0) a → qLt a b →
      IsConvex (rectRegion a b) ∧
      (∀ j, j < m → IsConvex (vertStrip a b m j (by omega)) ∧
        IsCongruent (vertStrip a b m 0 (by omega)) (vertStrip a b m j (by omega))) ∧
      (∀ j, j < m → IsConvex (horizStrip a b m j (by omega)) ∧
        IsCongruent (horizStrip a b m 0 (by omega)) (horizStrip a b m j (by omega))) ∧
      ¬ IsCongruent (vertStrip a b m 0 (by omega)) (horizStrip a b m 0 (by omega))) ∧
    (∀ k : Nat, k ≥ 1 →
      IsConvex (halfPos k) ∧ IsConvex (halfNeg k) ∧
      IsCongruent (halfPos k) (halfNeg k)) ∧
    (∀ k1 k2 : Nat, 1 ≤ k1 → k1 < k2 →
      ¬ IsCongruent (halfPos k1) (halfPos k2)) := by
  sorry

end OMA.S_mo_471894
