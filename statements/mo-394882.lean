import Mathlib.Algebra.Ring.Defs

/-!
# MathOverflow 394882: Scheme-theoretic support of 1-dimensional sheaves on a smooth quadric surface

On a smooth quadric surface Q ≅ P^1 × P^1 with Picard group Pic(Q) = Z H_1 ⊕ Z H_2,
intersection pairing (a, b) · (c, d) = a d + b c, and canonical class K_Q = (-2, -2),
every pure (in particular, semistable) 1-dimensional coherent sheaf F with linear Hilbert
bipolynomial chi_F(x, y) = m x + n y + t has determinantal/Fitting support divisor class
C_F = c_1(F) = (n, m), i.e., C_F ∈ |O_Q(n, m)|.

The coordinate swap (m, n) ↦ (n, m) arises directly from the intersection pairing with the
two rulings H_1 = (1, 0) and H_2 = (0, 1): a divisor D = (a, b) satisfies D · H_1 = b
(the x-coefficient) and D · H_2 = a (the y-coefficient).
-/

namespace OMA.S_mo_394882

/-- Elements of Pic(Q) ≅ Z H_1 ⊕ Z H_2 for the smooth quadric surface Q ≅ P^1 × P^1. -/
abbrev PicQ := Int × Int

/-- Addition in Pic(Q). -/
def picAdd (D E : PicQ) : PicQ := (D.1 + E.1, D.2 + E.2)

/-- Subtraction in Pic(Q). -/
def picSub (D E : PicQ) : PicQ := (D.1 - E.1, D.2 - E.2)

/-- Integer scalar multiplication in Pic(Q). -/
def picScale (k : Int) (D : PicQ) : PicQ := (k * D.1, k * D.2)

/-- Intersection pairing on Pic(Q) determined by H_1^2 = 0, H_2^2 = 0, H_1 · H_2 = 1. -/
def interQ (D E : PicQ) : Int := D.1 * E.2 + D.2 * E.1

/-- Canonical divisor class K_Q = -2 H_1 - 2 H_2 on Q ≅ P^1 × P^1. -/
def canonicalQ : PicQ := (-2, -2)

/-- Even cohomology / Chern character class (rk, c_1, ch_2) in H^{even}(Q, Z).
Because the intersection form on Q is even (D^2 = 2 D_1 D_2), ch_2 is integral. -/
structure ChQ where
  rk : Int
  c1 : PicQ
  ch2 : Int

/-- Addition in H^{even}(Q, Z). -/
def chAdd (u v : ChQ) : ChQ :=
  ⟨u.rk + v.rk, picAdd u.c1 v.c1, u.ch2 + v.ch2⟩

/-- Subtraction in H^{even}(Q, Z). -/
def chSub (u v : ChQ) : ChQ :=
  ⟨u.rk - v.rk, picSub u.c1 v.c1, u.ch2 - v.ch2⟩

/-- Cup product in H^{even}(Q, Z). -/
def chMul (u v : ChQ) : ChQ :=
  ⟨u.rk * v.rk,
   picAdd (picScale u.rk v.c1) (picScale v.rk u.c1),
   u.rk * v.ch2 + interQ u.c1 v.c1 + v.rk * u.ch2⟩

/-- Chern character ch(O_Q(D)) = (1, D, D^2 / 2) of a line bundle O_Q(D). -/
def chLine (D : PicQ) : ChQ := ⟨1, D, D.1 * D.2⟩

/-- Todd class td(Q) = (1, -K_Q / 2, chi(O_Q)) = (1, (1, 1), 1) of Q ≅ P^1 × P^1. -/
def toddQ : ChQ := ⟨1, (1, 1), 1⟩

/-- Hirzebruch-Riemann-Roch Euler characteristic chi(F) = ∫_Q ch(F) · td(Q). -/
def hrrChi (u : ChQ) : Int := (chMul u toddQ).ch2

/-- Hilbert bipolynomial chi_F(x, y) = chi(F ⊗ O_Q(x, y)) via HRR on Q. -/
def hilbBiPoly (u : ChQ) (x y : Int) : Int := hrrChi (chMul u (chLine (x, y)))

/-- Chern character of a vector bundle of rank r with Chern classes (c_1, c_2). -/
def chBundle (r : Int) (c1 : PicQ) (c2 : Int) : ChQ :=
  ⟨r, c1, c1.1 * c1.2 - c2⟩

/-- Chern character of O_C for an effective divisor C ∈ |O_Q(D)| from the exact sequence
0 → O_Q(-D) → O_Q → O_C → 0. -/
def chIdealCurve (D : PicQ) : ChQ :=
  chSub (chLine (0, 0)) (chLine (picSub (0, 0) D))

/-- Chern character of a 0-dimensional coherent sheaf of length len. -/
def chZeroDim (len : Int) : ChQ := ⟨0, (0, 0), len⟩

/-- Integer scaling of a Chern character class. -/
def chScale (k : Int) (u : ChQ) : ChQ :=
  ⟨k * u.rk, picScale k u.c1, k * u.ch2⟩

/-- Chern character of a weighted 1-cycle ∑ r_i [O_{C_i}] on Q. -/
def chCycle : List (Nat × PicQ) → ChQ
  | [] => ⟨0, (0, 0), 0⟩
  | (r, D) :: rest => chAdd (chScale (r : Int) (chIdealCurve D)) (chCycle rest)

/-- Total divisor class ∑ r_i D_i in Pic(Q) of a weighted 1-cycle. -/
def cycleClass : List (Nat × PicQ) → PicQ
  | [] => (0, 0)
  | (r, D) :: rest => picAdd (picScale (r : Int) D) (cycleClass rest)

/-- Main theorem for MO 394882:
1. Kunneth/HRR formula for line bundles O_Q(a, b) and structure sheaves O_C of curves
   C ∈ |O_Q(a, b)|, showing the swapped linear coefficients (b, a) and arithmetic genus
   p_a(C) = (a - 1)(b - 1), together with intersection with the two rulings.
2. For any 1-dimensional sheaf F admitting a 2-term locally free resolution
   0 → E_1 → E_0 → F → 0 with rk(E_0) = rk(E_1) and determinantal support class
   C_F = c_1(E_0) - c_1(E_1), the Hilbert bipolynomial is linear with swapped leading
   coefficients: chi_F(x, y) = C_F.2 * x + C_F.1 * y + chi(F). Consequently,
   chi_F(x, y) = m x + n y + t forces C_F = (n, m), i.e. C_F ∈ |O_Q(n, m)|, and
   C_F is recovered by the first differences of chi_F.
3. For any multi-component 1-cycle ∑ r_i C_i modified by a 0-dimensional sheaf of
   arbitrary length, chi_F(x, y) = m x + n y + t uniquely determines the total support
   class cycleClass = (n, m), and effectiveness of all components implies n ≥ 0, m ≥ 0.
4. Ring structure of H^{even}(Q, Z), multiplicativity of chLine, twist-shift compatibility
   of hilbBiPoly, non-degeneracy and evenness of interQ, and the Riemann-Roch adjunction
   identity 2 chi(O_Q(D)) = 2 + D · (D - K_Q). -/
theorem main :
    (∀ a b x y : Int,
        hilbBiPoly (chLine (a, b)) x y = (a + x + 1) * (b + y + 1) ∧
        hilbBiPoly (chIdealCurve (a, b)) x y = b * x + a * y + (a + b - a * b) ∧
        1 - hrrChi (chIdealCurve (a, b)) = (a - 1) * (b - 1) ∧
        interQ (a, b) (1, 0) = b ∧
        interQ (a, b) (0, 1) = a) ∧
    (∀ (r c20 c21 : Int) (c10 c11 : PicQ),
        let uF := chSub (chBundle r c10 c20) (chBundle r c11 c21)
        let CF := picSub c10 c11
        (∀ x y : Int, hilbBiPoly uF x y = CF.2 * x + CF.1 * y + hrrChi uF) ∧
        (∀ m n t : Int, (∀ x y : Int, hilbBiPoly uF x y = m * x + n * y + t) →
          CF = (n, m) ∧ hrrChi uF = t) ∧
        CF.2 = hilbBiPoly uF 1 0 - hilbBiPoly uF 0 0 ∧
        CF.1 = hilbBiPoly uF 0 1 - hilbBiPoly uF 0 0) ∧
    (∀ (cy : List (Nat × PicQ)) (len : Int),
        let u := chAdd (chCycle cy) (chZeroDim len)
        let D := cycleClass cy
        u.rk = 0 ∧
        u.c1 = D ∧
        (∀ x y : Int, hilbBiPoly u x y = D.2 * x + D.1 * y + hrrChi u) ∧
        (∀ m n t : Int, (∀ x y : Int, hilbBiPoly u x y = m * x + n * y + t) →
          D = (n, m) ∧
          ((∀ p ∈ cy, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) → 0 ≤ n ∧ 0 ≤ m))) ∧
    ((∀ u v : ChQ, chMul u v = chMul v u) ∧
     (∀ u v w : ChQ, chMul (chMul u v) w = chMul u (chMul v w)) ∧
     (∀ u : ChQ, chMul u (chLine (0, 0)) = u) ∧
     (∀ D E : PicQ, chMul (chLine D) (chLine E) = chLine (picAdd D E)) ∧
     (∀ (u : ChQ) (x1 y1 x2 y2 : Int),
        hilbBiPoly (chMul u (chLine (x1, y1))) x2 y2 = hilbBiPoly u (x1 + x2) (y1 + y2)) ∧
     (∀ D E : PicQ, interQ D E = interQ E D) ∧
     (∀ D : PicQ, interQ D D = 2 * (D.1 * D.2)) ∧
     (∀ D : PicQ, (∀ E : PicQ, interQ D E = 0) → D = (0, 0)) ∧
     (∀ D : PicQ, 2 * hilbBiPoly (chLine D) 0 0 = 2 + interQ D (picSub D canonicalQ))) := by
  sorry

end OMA.S_mo_394882
