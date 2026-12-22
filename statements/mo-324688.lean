/-
  Formalization of MathOverflow 324688:
  Is there some nice Nakayama-like method to test whether a holonomic D-module is 0?
  Source: https://lefttosolve.com/api/problems/mo-324688

  Mathematical resolution:
    Over a field K of characteristic 0 and the first Weyl algebra
    A_1(K) = K<x, d> / ([d, x] - 1):
    1. Naive Nakayama FAILS for holonomic D-modules: the nonzero simple
       holonomic Dirac delta module M_delta = A_1(K) / A_1(K) x has
       vanishing naive fiber H^0(i_p^* M_delta) = M_delta / (x - p) M_delta = 0
       at EVERY point p in K. However, at p = 0 its derived fiber has
       H^{-1}(L i_0^* M_delta) = ker(x) != 0, while at every p != 0 both
       H^{-1} and H^0 vanish.
    2. Finiteness / holonomicity is ESSENTIAL for derived point-fiber Nakayama:
       the nonzero rational-function D-module K(x) has vanishing derived
       fibers L i_p^* K(x) = 0 (both H^{-1} = 0 and H^0 = 0) at EVERY point
       p in K, precisely because K(x) is NOT finitely generated over A_1(K).
    3. Derived Point-Fiber Nakayama Criteria (Positive Theorems):
       (a) Generic finite-rank / holonomic criterion: any finitely generated
           A_1(K)-module M that is a finite-dimensional K(x)-vector space of
           rank d equipped with a K(x)-connection (modeling a holonomic
           D-module whose derived fibers vanish at all closed points) must
           satisfy d = 0 and M = 0.
       (b) Torsion point detection: if a nonzero element v of any A_1(K)-module
           is annihilated by a split polynomial prod_i (x - p_i), then some
           point p_i has H^{-1}(L i_{p_i}^* M) = ker(x - p_i) != 0.
       (c) Smooth-point H^0 detection: for any nonzero D in K[x] and rank d >= 1,
           at every point p with D(p) != 0, multiplication by (x - p) on
           K[x][D^{-1}]^d is not surjective (H^0(i_p^* M) != 0).
    4. Graded Nakayama / Characteristic-Variety Criterion:
       For any exhaustive increasing filtration F_bullet M on a Weyl module M,
       M = 0 iff gr^F(M) = 0 (modeling Ch(M) = empty).
    5. Non-vacuity: there exists a characteristic-0 field (constructed as Q).
-/

import Mathlib.Init

namespace OMA.S_mo_324688

/-! ## Section 1: Characteristic-0 Fields and Univariate Polynomials -/

/-- A field of characteristic 0 with decidable equality, constructed from first principles. -/
structure FieldChar0 where
  Carrier : Type
  decEq : DecidableEq Carrier
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  inv : Carrier → Carrier
  one_ne_zero : one ≠ zero
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  nat_ne_zero : ∀ n : Nat, n ≠ 0 →
    Nat.rec zero (fun _ acc => add acc one) n ≠ zero

/-- Canonical embedding of Nat into a characteristic-0 field. -/
def fieldOfNat (K : FieldChar0) : Nat → K.Carrier
  | 0 => K.zero
  | n + 1 => K.add (fieldOfNat K n) K.one

/-- Univariate polynomials over K represented as coefficient lists [a_0, a_1, ...]. -/
abbrev Poly (K : FieldChar0) : Type := List K.Carrier

/-- The n-th coefficient of a polynomial (0 beyond its list length). -/
def polyCoeff (K : FieldChar0) : Poly K → Nat → K.Carrier
  | [], _ => K.zero
  | c :: _, 0 => c
  | _ :: cs, n + 1 => polyCoeff K cs n

/-- Coefficient-wise equality of polynomials. -/
def PolyEq (K : FieldChar0) (p q : Poly K) : Prop :=
  ∀ n : Nat, polyCoeff K p n = polyCoeff K q n

/-- A polynomial is nonzero if some coefficient is nonzero. -/
def PolyNonZero (K : FieldChar0) (p : Poly K) : Prop :=
  ∃ n : Nat, polyCoeff K p n ≠ K.zero

/-- Polynomial addition. -/
def polyAdd (K : FieldChar0) : Poly K → Poly K → Poly K
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => K.add a b :: polyAdd K ps qs

/-- Polynomial negation. -/
def polyNeg (K : FieldChar0) (p : Poly K) : Poly K :=
  p.map K.neg

/-- Scalar multiplication of a polynomial. -/
def polyScale (K : FieldChar0) (c : K.Carrier) (p : Poly K) : Poly K :=
  p.map (K.mul c)

/-- Polynomial multiplication. -/
def polyMul (K : FieldChar0) : Poly K → Poly K → Poly K
  | [], _ => []
  | c :: cs, q => polyAdd K (polyScale K c q) (K.zero :: polyMul K cs q)

/-- Natural power of a polynomial. -/
def polyPow (K : FieldChar0) (p : Poly K) : Nat → Poly K
  | 0 => [K.one]
  | k + 1 => polyMul K p (polyPow K p k)

/-- Auxiliary formal derivative shifting by index k. -/
def polyDerivAux (K : FieldChar0) (k : Nat) : Poly K → Poly K
  | [] => []
  | c :: cs => K.mul (fieldOfNat K k) c :: polyDerivAux K (k + 1) cs

/-- Formal derivative of a polynomial. -/
def polyDeriv (K : FieldChar0) : Poly K → Poly K
  | [] => []
  | _ :: cs => polyDerivAux K 1 cs

/-- Horner evaluation of a polynomial at a point a in K. -/
def polyEval (K : FieldChar0) : Poly K → K.Carrier → K.Carrier
  | [], _ => K.zero
  | c :: cs, a => K.add c (K.mul a (polyEval K cs a))

/-- The linear polynomial x - p = [-p, 1]. -/
def polyXSub (K : FieldChar0) (p : K.Carrier) : Poly K :=
  [K.neg p, K.one]

/-! ## Section 2: Rational Function Fractions over K[x] -/

/-- A raw fraction pair (numerator, denominator) over K[x]. -/
abbrev Frac (K : FieldChar0) : Type := Poly K × Poly K

/-- A valid rational function pair (p, q) with q nonzero. -/
abbrev RatFunPair (K : FieldChar0) : Type :=
  { pq : Frac K // PolyNonZero K pq.2 }

/-- Fraction equivalence (p1, q1) ~ (p2, q2) iff p1 * q2 = p2 * q1 as polynomials. -/
def fracEq (K : FieldChar0) (u v : Frac K) : Prop :=
  PolyEq K (polyMul K u.1 v.2) (polyMul K v.1 u.2)

/-- Zero fraction 0 / 1. -/
def fracZero (K : FieldChar0) : Frac K := ([], [K.one])

/-- Addition of fractions: (p1/q1) + (p2/q2) = (p1*q2 + p2*q1) / (q1*q2). -/
def fracAdd (K : FieldChar0) (u v : Frac K) : Frac K :=
  (polyAdd K (polyMul K u.1 v.2) (polyMul K v.1 u.2), polyMul K u.2 v.2)

/-- Negation of a fraction: -(p/q) = (-p)/q. -/
def fracNeg (K : FieldChar0) (u : Frac K) : Frac K :=
  (polyNeg K u.1, u.2)

/-- Scalar multiplication of a fraction: a * (p/q) = (a*p)/q. -/
def fracSmul (K : FieldChar0) (a : K.Carrier) (u : Frac K) : Frac K :=
  (polyScale K a u.1, u.2)

/-- Multiplication of fractions: (p1/q1) * (p2/q2) = (p1*p2)/(q1*q2). -/
def fracMul (K : FieldChar0) (u v : Frac K) : Frac K :=
  (polyMul K u.1 v.1, polyMul K u.2 v.2)

/-- Multiplication of a fraction by the indeterminate x. -/
def fracMulX (K : FieldChar0) (u : Frac K) : Frac K :=
  (K.zero :: u.1, u.2)

/-- Quotient-rule formal derivative of a fraction: (p/q)' = (p'q - pq') / q^2. -/
def fracDeriv (K : FieldChar0) (u : Frac K) : Frac K :=
  (polyAdd K (polyMul K (polyDeriv K u.1) u.2)
             (polyNeg K (polyMul K u.1 (polyDeriv K u.2))),
   polyMul K u.2 u.2)

/-- Finite sum of fractions indexed by Fin d. -/
def fracSum (K : FieldChar0) : ∀ (d : Nat), (Fin d → Frac K) → Frac K
  | 0, _ => fracZero K
  | d + 1, f => fracAdd K (f 0) (fracSum K d (fun j => f j.succ))

/-! ## Section 3: Left Modules over the First Weyl Algebra A_1(K) -/

/-- A left module over the first Weyl algebra A_1(K) = K<x, d> / ([d, x] - 1):
    a K-vector space equipped with K-linear operators actX (x) and actD (d)
    satisfying d(x v) - x(d v) = v. -/
structure WeylMod (K : FieldChar0) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  zero_add : ∀ v, add zero v = v
  add_neg : ∀ v, add v (neg v) = zero
  smul_add : ∀ a u v, smul a (add u v) = add (smul a u) (smul a v)
  add_smul : ∀ a b v, smul (K.add a b) v = add (smul a v) (smul b v)
  mul_smul : ∀ a b v, smul (K.mul a b) v = smul a (smul b v)
  one_smul : ∀ v, smul K.one v = v
  actX : Carrier → Carrier
  actX_add : ∀ u v, actX (add u v) = add (actX u) (actX v)
  actX_smul : ∀ a v, actX (smul a v) = smul a (actX v)
  actD : Carrier → Carrier
  actD_add : ∀ u v, actD (add u v) = add (actD u) (actD v)
  actD_smul : ∀ a v, actD (smul a v) = smul a (actD v)
  weyl_comm : ∀ v, add (actD (actX v)) (neg (actX (actD v))) = v

/-- Action of (x - p) on a Weyl module M. -/
def actXSub {K : FieldChar0} (M : WeylMod K) (p : K.Carrier) (v : M.Carrier) : M.Carrier :=
  M.add (M.actX v) (M.neg (M.smul p v))

/-- Action of a split polynomial prod_{p in ps} (x - p) on a Weyl module M. -/
def actSplitPoly {K : FieldChar0} (M : WeylMod K) : List K.Carrier → M.Carrier → M.Carrier
  | [], v => v
  | p :: ps, v => actXSub M p (actSplitPoly M ps v)

/-- Vanishing of the naive fiber H^0(i_p^* M) = M / (x - p) M:
    multiplication by (x - p) is surjective on M. -/
def H0ZeroAt {K : FieldChar0} (M : WeylMod K) (p : K.Carrier) : Prop :=
  ∀ v : M.Carrier, ∃ u : M.Carrier, actXSub M p u = v

/-- Vanishing of H^{-1}(L i_p^* M) = ker(x - p : M -> M):
    multiplication by (x - p) is injective on M. -/
def HNeg1ZeroAt {K : FieldChar0} (M : WeylMod K) (p : K.Carrier) : Prop :=
  ∀ u : M.Carrier, actXSub M p u = M.zero → u = M.zero

/-- Vanishing of the full derived pullback L i_p^* M at the closed point p in K:
    both H^{-1}(L i_p^* M) = 0 and H^0(L i_p^* M) = 0 (i.e. (x - p) is bijective). -/
def DerivedFiberZeroAt {K : FieldChar0} (M : WeylMod K) (p : K.Carrier) : Prop :=
  HNeg1ZeroAt M p ∧ H0ZeroAt M p

/-- Elements belonging to the A_1(K)-submodule generated by a subset S of M. -/
inductive InWeylSubmod {K : FieldChar0} (M : WeylMod K) (S : M.Carrier → Prop) :
    M.Carrier → Prop where
  | gen {v} : S v → InWeylSubmod M S v
  | zero : InWeylSubmod M S M.zero
  | add {u v} : InWeylSubmod M S u → InWeylSubmod M S v → InWeylSubmod M S (M.add u v)
  | neg {v} : InWeylSubmod M S v → InWeylSubmod M S (M.neg v)
  | smul (a : K.Carrier) {v} : InWeylSubmod M S v → InWeylSubmod M S (M.smul a v)
  | actX {v} : InWeylSubmod M S v → InWeylSubmod M S (M.actX v)
  | actD {v} : InWeylSubmod M S v → InWeylSubmod M S (M.actD v)

/-- A Weyl module M is finitely generated over A_1(K) if it is generated as an
    A_1(K)-module by finitely many elements g_1, ..., g_r. -/
def IsFinitelyGenerated {K : FieldChar0} (M : WeylMod K) : Prop :=
  ∃ (r : Nat) (g : Fin r → M.Carrier),
    ∀ v : M.Carrier, InWeylSubmod M (fun x => ∃ i : Fin r, g i = x) v

/-- A Weyl module M equipped with a rank-d K(x)-vector space structure and a
    K(x)-connection matrix conn_{i,j} in K(x):
    models a holonomic D-module whose derived fibers vanish at all closed points
    (so M is a d-dimensional K(x)-vector space with nabla_d(f)_i = f_i' + sum_j conn_{i,j} f_j). -/
structure HasRatFunConnection {K : FieldChar0} (M : WeylMod K) (d : Nat) where
  coord : M.Carrier → Fin d → RatFunPair K
  conn : Fin d → Fin d → RatFunPair K
  coord_inj : ∀ u v, (∀ i, fracEq K (coord u i).1 (coord v i).1) → u = v
  coord_surj : ∀ f : Fin d → RatFunPair K,
    ∃ v : M.Carrier, ∀ i, fracEq K (coord v i).1 (f i).1
  coord_zero : ∀ i, fracEq K (coord M.zero i).1 (fracZero K)
  coord_add : ∀ u w i,
    fracEq K (coord (M.add u w) i).1 (fracAdd K (coord u i).1 (coord w i).1)
  coord_neg : ∀ u i, fracEq K (coord (M.neg u) i).1 (fracNeg K (coord u i).1)
  coord_smul : ∀ a u i, fracEq K (coord (M.smul a u) i).1 (fracSmul K a (coord u i).1)
  coord_actX : ∀ u i, fracEq K (coord (M.actX u) i).1 (fracMulX K (coord u i).1)
  coord_actD : ∀ u i,
    fracEq K (coord (M.actD u) i).1
      (fracAdd K (fracDeriv K (coord u i).1)
                 (fracSum K d (fun j => fracMul K (conn i j).1 (coord u j).1)))

/-! ## Section 4: Localized Free Modules K[x][D^{-1}]^d (Smooth-Point H^0 Detection) -/

/-- Elements of K[x][D^{-1}]^d represented as tuples of pairs (numerator, power of D). -/
def LocFreeElem (K : FieldChar0) (d : Nat) : Type :=
  Fin d → Poly K × Nat

/-- Equivalence on K[x][D^{-1}]^d: (p_i / D^{k_i}) ~ (q_i / D^{m_i})
    iff p_i * D^{m_i} = q_i * D^{k_i} as polynomials for every i. -/
def LocFreeEq (K : FieldChar0) (D : Poly K) {d : Nat} (u v : LocFreeElem K d) : Prop :=
  ∀ i : Fin d,
    PolyEq K (polyMul K (u i).1 (polyPow K D (v i).2))
             (polyMul K (v i).1 (polyPow K D (u i).2))

/-- Multiplication by (x - p) on K[x][D^{-1}]^d. -/
def locFreeMulXSub (K : FieldChar0) {d : Nat} (p : K.Carrier)
    (u : LocFreeElem K d) : LocFreeElem K d :=
  fun i => (polyMul K (polyXSub K p) (u i).1, (u i).2)

/-! ## Section 5: Exhaustive Increasing Filtrations (Graded Nakayama) -/

/-- An exhaustive increasing non-negative filtration F_0 <= F_1 <= ... on a Weyl module M. -/
structure ExhaustiveFilt {K : FieldChar0} (M : WeylMod K) where
  mem : Nat → M.Carrier → Prop
  zero_mem : mem 0 M.zero
  mono : ∀ k v, mem k v → mem (k + 1) v
  exhaustive : ∀ v, ∃ k, mem k v

/-- Vanishing of the associated graded module gr^F(M):
    F_0 M = 0 and F_{k+1} M = F_k M for every k. -/
def AssocGradedZero {K : FieldChar0} {M : WeylMod K} (F : ExhaustiveFilt M) : Prop :=
  (∀ v, F.mem 0 v → v = M.zero) ∧ (∀ k v, F.mem (k + 1) v → F.mem k v)

/-! ## Section 6: Main Theorem (Complete Resolution of MO 324688) -/

/-- Complete formalization and resolution of MathOverflow 324688:
    1. Failure of naive Nakayama on holonomic D-modules (Dirac delta module):
       Over every characteristic-0 field K, there exists a nonzero finitely
       generated Weyl module M_delta such that:
         - H^0(i_p^* M_delta) = M_delta / (x - p) M_delta = 0 for EVERY p in K;
         - at p = 0, H^{-1}(L i_0^* M_delta) = ker(x) != 0 (detecting M_delta != 0);
         - at every p != 0, the full derived fiber L i_p^* M_delta vanishes.
    2. Necessity of finiteness / holonomicity (rational function module K(x)):
       Over every characteristic-0 field K, there exists a nonzero Weyl module
       M_rat (modeling K(x)) such that:
         - the full derived fiber L i_p^* M_rat vanishes at EVERY p in K;
         - M_rat is NOT finitely generated over A_1(K).
    3. Derived Point-Fiber Nakayama Criteria:
       (a) Generic finite-rank / holonomic Nakayama: for any finitely generated
           Weyl module M over K equipped with a rank-d K(x)-connection
           (all closed-point derived fibers vanish), necessarily d = 0 and M = 0.
       (b) Torsion point detection: if a nonzero v in any Weyl module M is
           annihilated by a split polynomial prod_{p in ps} (x - p), then some
           p in ps has H^{-1}(L i_p^* M) != 0.
       (c) Smooth-point H^0 detection: for any nonzero polynomial D in K[x],
           rank d >= 1, and point p in K with D(p) != 0, multiplication by
           (x - p) on K[x][D^{-1}]^d is NOT surjective (H^0(i_p^* M) != 0).
    4. Graded Nakayama (characteristic-variety criterion):
       For every Weyl module M and exhaustive increasing filtration F on M,
       M = 0 iff gr^F(M) = 0.
    5. Non-vacuity: there exists a characteristic-0 field (constructed as Q). -/
theorem main :
    -- Part 1: Naive Nakayama fails on the holonomic Dirac delta D-module
    (∀ K : FieldChar0, ∃ M : WeylMod K,
      (∃ v : M.Carrier, v ≠ M.zero) ∧
      IsFinitelyGenerated M ∧
      (∀ p : K.Carrier, H0ZeroAt M p) ∧
      ¬ HNeg1ZeroAt M K.zero ∧
      (∀ p : K.Carrier, p ≠ K.zero → DerivedFiberZeroAt M p)) ∧
    -- Part 2: Finiteness / holonomicity is essential (K(x) has all derived fibers 0)
    (∀ K : FieldChar0, ∃ M : WeylMod K,
      (∃ v : M.Carrier, v ≠ M.zero) ∧
      (∀ p : K.Carrier, DerivedFiberZeroAt M p) ∧
      ¬ IsFinitelyGenerated M) ∧
    -- Part 3: Positive Nakayama-like criteria for holonomic / finitely generated D-modules
    ((∀ (K : FieldChar0) (M : WeylMod K) (d : Nat),
        IsFinitelyGenerated M →
        HasRatFunConnection M d →
        d = 0 ∧ ∀ v : M.Carrier, v = M.zero) ∧
     (∀ (K : FieldChar0) (M : WeylMod K) (ps : List K.Carrier) (v : M.Carrier),
        v ≠ M.zero →
        actSplitPoly M ps v = M.zero →
        ∃ p : K.Carrier, p ∈ ps ∧ ¬ HNeg1ZeroAt M p) ∧
     (∀ (K : FieldChar0) (D : Poly K) (d : Nat) (p : K.Carrier),
        0 < d →
        polyEval K D p ≠ K.zero →
        ∃ target : LocFreeElem K d,
          ∀ u : LocFreeElem K d, ¬ LocFreeEq K D (locFreeMulXSub K p u) target)) ∧
    -- Part 4: Graded Nakayama (M = 0 iff gr^F(M) = 0)
    (∀ (K : FieldChar0) (M : WeylMod K) (F : ExhaustiveFilt M),
      (∀ v : M.Carrier, v = M.zero) ↔ AssocGradedZero F) ∧
    -- Part 5: Non-vacuity witness (characteristic-0 field exists)
    Nonempty FieldChar0 := by
  sorry

end OMA.S_mo_324688
