import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_380168

/-!
# MathOverflow 380168: Differentials in spectral sequences and Massey products

This formalization establishes the exact relationship between differentials in
the multiplicative spectral sequence of a filtered differential graded algebra
(filtered DGA) and triple Massey products:

1. Triple Massey cocycle theorem: for homogeneous cocycles a_1, a_2, a_3 with
   d(u) = a_1 a_2 and d(v) = a_2 a_3, the Massey representative
   m(a_1, a_2, a_3; u, v) = sgn(|a_1|+1)(a_1 v) + u a_3 is a cocycle.
2. May's Leibniz rule for differentials on Massey products: for arbitrary
   homogeneous a_1, a_2, a_3 with d(u) = a_1 a_2 and d(v) = a_2 a_3,
   d(m) = sgn(|a_1|+1)((d a_1) v) + sgn(|a_1|+|a_2|-1)(u (d a_3)),
   and m survives to E_r whenever a_i in Z_r and u, v have matching filtration.
3. Spectral-sequence differential hitting a Massey product of differentials
   (direct answer to MO 380168): for homogeneous x_1, x_2, x_3 with x_i in Z_{r_i}^{p_i}
   and a_i = d(x_i) whose pairwise products vanish via u, v, the canonical element
   xi satisfies d(xi) = m(d x_1, d x_2, d x_3; u, v) with explicit filtration
   bounds (specializing in the equal-page case r_1 = r_2 = r_3 = r, s_1 = s_2 = s <= r
   to xi in Z_{2r-s}^{p_1+p_2+p_3+r}, and for s = r - 1 to d_{r+1}(xi) = m).
4. Indeterminacy formula: shifting (u, v) by cocycles (alpha, beta) shifts m by
   sgn(|a_1|+1)(a_1 beta) + alpha a_3 while preserving d(xi') = m'.
5. Concrete non-degenerate positive and contrast witness in a filtered DGA:
   exhibits x_1, x_2, x_3 with d x_i != 0 and two valid nullhomotopy pairs (u, v)
   and (u', v) such that m(d x_1, d x_2, d x_3; u, v) != 0 lies in F^5 \ F^6
   and is hit by d(xi) with xi in F^3, whereas m(d x_1, d x_2, d x_3; u', v) = 0.
-/

/-- A filtered differential graded algebra (filtered DGA) over Z. -/
structure FilteredDGA where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  d : Carrier → Carrier
  -- Abelian group laws
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  -- Associative ring laws
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  add_mul : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  -- Differential laws
  d_add : ∀ x y, d (add x y) = add (d x) (d y)
  d_d : ∀ x, d (d x) = zero
  -- Homogeneity (degree predicate)
  HasDeg : Int → Carrier → Prop
  deg_zero : ∀ p, HasDeg p zero
  deg_add : ∀ p x y, HasDeg p x → HasDeg p y → HasDeg p (add x y)
  deg_neg : ∀ p x, HasDeg p x → HasDeg p (neg x)
  deg_mul : ∀ p q x y, HasDeg p x → HasDeg q y → HasDeg (p + q) (mul x y)
  deg_d : ∀ p x, HasDeg p x → HasDeg (p + 1) (d x)
  -- Graded Leibniz rule
  d_mul : ∀ p x y, HasDeg p x →
    d (mul x y) = add (mul (d x) y) (mul (if p % 2 = 0 then x else neg x) (d y))
  -- Decreasing multiplicative filtration F^p A compatible with d
  Filt : Int → Carrier → Prop
  filt_mono : ∀ p q x, p ≤ q → Filt q x → Filt p x
  filt_zero : ∀ p, Filt p zero
  filt_add : ∀ p x y, Filt p x → Filt p y → Filt p (add x y)
  filt_neg : ∀ p x, Filt p x → Filt p (neg x)
  filt_d : ∀ p x, Filt p x → Filt p (d x)
  filt_mul : ∀ p q x y, Filt p x → Filt q y → Filt (p + q) (mul x y)

namespace FilteredDGA

def sub (A : FilteredDGA) (x y : A.Carrier) : A.Carrier :=
  A.add x (A.neg y)

/-- Koszul sign action (-1)^p * x. -/
def sgn (A : FilteredDGA) (p : Int) (x : A.Carrier) : A.Carrier :=
  if p % 2 = 0 then x else A.neg x

/-- Spectral-sequence r-cycles Z_r^p = { x in F^p A | d(x) in F^{p+r} A }. -/
def InZr (A : FilteredDGA) (r p : Int) (x : A.Carrier) : Prop :=
  A.Filt p x ∧ A.Filt (p + r) (A.d x)

/-- Triple Massey product representative m(a1, a2, a3; u, v) = (-1)^{|a1|+1} a1 v + u a3. -/
def masseyRep (A : FilteredDGA) (degA1 : Int) (a1 a3 u v : A.Carrier) : A.Carrier :=
  A.add (A.sgn (degA1 + 1) (A.mul a1 v)) (A.mul u a3)

/-- Canonical spectral-sequence cochain xi whose differential equals m(d x1, d x2, d x3; u, v):
    xi = (-1)^{|x1|} x1 v + (-1)^{|x1| + |x2| + 1} (u x3 - x1 (d x2) x3). -/
def masseyTransgression (A : FilteredDGA) (degX1 degX2 : Int)
    (x1 x2 x3 u v : A.Carrier) : A.Carrier :=
  A.add (A.sgn degX1 (A.mul x1 v))
    (A.sgn (degX1 + degX2 + 1) (A.sub (A.mul u x3) (A.mul (A.mul x1 (A.d x2)) x3)))

end FilteredDGA

/-- 1. Triple Massey cocycle theorem:
       For homogeneous cocycles a1, a2, a3 with d(u) = a1 a2 and d(v) = a2 a3,
       the Massey representative m(a1, a2, a3; u, v) is a cocycle of degree
       d1 + d2 + d3 - 1. -/
def MasseyCocycleTheorem : Prop :=
  ∀ (A : FilteredDGA) (d1 d2 d3 : Int) (a1 a2 a3 u v : A.Carrier),
    A.HasDeg d1 a1 → A.HasDeg d2 a2 → A.HasDeg d3 a3 →
    A.HasDeg (d1 + d2 - 1) u → A.HasDeg (d2 + d3 - 1) v →
    A.d a1 = A.zero → A.d a2 = A.zero → A.d a3 = A.zero →
    A.d u = A.mul a1 a2 → A.d v = A.mul a2 a3 →
    A.HasDeg (d1 + d2 + d3 - 1) (A.masseyRep d1 a1 a3 u v) ∧
    A.d (A.masseyRep d1 a1 a3 u v) = A.zero

/-- 2. May's Leibniz rule for differentials on Massey products in a filtered DGA:
       For homogeneous a1, a2, a3 with d(u) = a1 a2 and d(v) = a2 a3,
       d(m) = (-1)^{d1+1} (d a1) v + (-1)^{d1+d2-1} u (d a3).
       Moreover, if a_i in Z_r^{p_i}, u in F^{p1+p2-s}, v in F^{p2+p3-s},
       then m in Z_r^{p1+p2+p3-s}. -/
def MayMasseyLeibnizTheorem : Prop :=
  ∀ (A : FilteredDGA) (d1 d2 d3 p1 p2 p3 r s : Int) (a1 a2 a3 u v : A.Carrier),
    A.HasDeg d1 a1 → A.HasDeg d2 a2 → A.HasDeg d3 a3 →
    A.HasDeg (d1 + d2 - 1) u → A.HasDeg (d2 + d3 - 1) v →
    A.d u = A.mul a1 a2 → A.d v = A.mul a2 a3 →
    A.d (A.masseyRep d1 a1 a3 u v) =
      A.add (A.sgn (d1 + 1) (A.mul (A.d a1) v))
            (A.sgn (d1 + d2 - 1) (A.mul u (A.d a3))) ∧
    (A.InZr r p1 a1 → A.InZr r p2 a2 → A.InZr r p3 a3 →
     A.Filt (p1 + p2 - s) u → A.Filt (p2 + p3 - s) v →
     A.InZr r (p1 + p2 + p3 - s) (A.masseyRep d1 a1 a3 u v))

/-- 3. Direct answer to MO 380168 (differential hitting a Massey product of differentials):
       For homogeneous x1, x2, x3 with x_i in Z_{r_i}^{p_i}, a_i = d(x_i),
       and nullhomotopies d(u) = a1 a2 in F^{p1+p2+r1+r2-s1},
       d(v) = a2 a3 in F^{p2+p3+r2+r3-s2}:
       (a) d(xi) = m(d x1, d x2, d x3; u, v),
       (b) xi lies in F^{p1+p2+p3 + min(r2+r3-s2, min(r1+r2-s1, r2))},
       (c) d(xi) lies in F^{p1+p2+p3 + r1+r2+r3 - max(s1, s2)},
       (d) In the equal-page case (r1 = r2 = r3 = r, s1 = s2 = s <= r),
           xi in Z_{2r-s}^{p1+p2+p3+r} and d(xi) = m(d x1, d x2, d x3; u, v). -/
def DifferentialHitsMasseyTheorem : Prop :=
  ∀ (A : FilteredDGA) (dx1 dx2 dx3 p1 p2 p3 r1 r2 r3 s1 s2 : Int)
    (x1 x2 x3 u v : A.Carrier),
    A.HasDeg dx1 x1 → A.HasDeg dx2 x2 → A.HasDeg dx3 x3 →
    A.HasDeg (dx1 + dx2 + 1) u → A.HasDeg (dx2 + dx3 + 1) v →
    A.d u = A.mul (A.d x1) (A.d x2) → A.d v = A.mul (A.d x2) (A.d x3) →
    A.d (A.masseyTransgression dx1 dx2 x1 x2 x3 u v) =
      A.masseyRep (dx1 + 1) (A.d x1) (A.d x3) u v ∧
    (A.InZr r1 p1 x1 → A.InZr r2 p2 x2 → A.InZr r3 p3 x3 →
     A.Filt (p1 + p2 + r1 + r2 - s1) u → A.Filt (p2 + p3 + r2 + r3 - s2) v →
     A.Filt (p1 + p2 + p3 + min (r2 + r3 - s2) (min (r1 + r2 - s1) r2))
       (A.masseyTransgression dx1 dx2 x1 x2 x3 u v) ∧
     A.Filt (p1 + p2 + p3 + r1 + r2 + r3 - max s1 s2)
       (A.d (A.masseyTransgression dx1 dx2 x1 x2 x3 u v))) ∧
    (∀ r s : Int, s ≤ r →
     A.InZr r p1 x1 → A.InZr r p2 x2 → A.InZr r p3 x3 →
     A.Filt (p1 + p2 + r + r - s) u → A.Filt (p2 + p3 + r + r - s) v →
     A.InZr (r + r - s) (p1 + p2 + p3 + r)
       (A.masseyTransgression dx1 dx2 x1 x2 x3 u v))

/-- 4. Indeterminacy formula:
       Shifting nullhomotopies (u, v) by cocycles (alpha, beta) shifts the Massey
       cocycle by (-1)^{d1+1} a1 beta + alpha a3. -/
def MasseyIndeterminacyTheorem : Prop :=
  ∀ (A : FilteredDGA) (d1 : Int) (a1 a3 u v α β : A.Carrier),
    A.sub (A.masseyRep d1 a1 a3 (A.add u α) (A.add v β))
          (A.masseyRep d1 a1 a3 u v) =
    A.add (A.sgn (d1 + 1) (A.mul a1 β)) (A.mul α a3)

/-- 5. Non-degenerate concrete positive and contrast witness:
       There exists a filtered DGA A with homogeneous x1, x2, x3 in Z_2^0
       (with d x1 != 0, d x2 != 0, d x3 != 0) and two valid nullhomotopy pairs
       (u, v) and (u', v) for (d x1)(d x2) and (d x2)(d x3) such that:
       - Positive: m(d x1, d x2, d x3; u, v) != 0, lies in F^5 \ F^6, and is
         hit by d(xi) = m with xi in F^3 (nonzero spectral-sequence differential
         landing on a nonzero Massey product),
       - Contrast (indeterminacy): m(d x1, d x2, d x3; u', v) = 0. -/
def ConcreteNonDegenerateWitness : Prop :=
  ∃ (A : FilteredDGA) (x1 x2 x3 u u' v : A.Carrier),
    A.HasDeg 1 x1 ∧ A.HasDeg 1 x2 ∧ A.HasDeg 1 x3 ∧
    A.HasDeg 3 u ∧ A.HasDeg 3 u' ∧ A.HasDeg 3 v ∧
    A.InZr 2 0 x1 ∧ A.InZr 2 0 x2 ∧ A.InZr 2 0 x3 ∧
    A.d x1 ≠ A.zero ∧ A.d x2 ≠ A.zero ∧ A.d x3 ≠ A.zero ∧
    A.d u = A.mul (A.d x1) (A.d x2) ∧
    A.d u' = A.mul (A.d x1) (A.d x2) ∧
    A.d v = A.mul (A.d x2) (A.d x3) ∧
    A.Filt 2 u ∧ A.Filt 2 u' ∧ A.Filt 2 v ∧
    A.masseyRep 2 (A.d x1) (A.d x3) u v ≠ A.zero ∧
    A.Filt 5 (A.masseyRep 2 (A.d x1) (A.d x3) u v) ∧
    ¬ A.Filt 6 (A.masseyRep 2 (A.d x1) (A.d x3) u v) ∧
    A.Filt 3 (A.masseyTransgression 1 1 x1 x2 x3 u v) ∧
    A.d (A.masseyTransgression 1 1 x1 x2 x3 u v) =
      A.masseyRep 2 (A.d x1) (A.d x3) u v ∧
    A.masseyRep 2 (A.d x1) (A.d x3) u' v = A.zero

/-- Main theorem for MathOverflow 380168 combining all five results. -/
theorem main :
    MasseyCocycleTheorem ∧
    MayMasseyLeibnizTheorem ∧
    DifferentialHitsMasseyTheorem ∧
    MasseyIndeterminacyTheorem ∧
    ConcreteNonDegenerateWitness := by
  sorry

end OMA.S_mo_380168
