import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_426111

/-- A field with decidable equality (constructive base field `k`). -/
structure FieldK where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  decEq : DecidableEq Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

instance instDecidableEqFieldK (k : FieldK) : DecidableEq k.Carrier := k.decEq

/-- Natural-number cast into a field `k`. -/
def fieldNatCast (k : FieldK) : Nat → k.Carrier
  | 0 => k.zero
  | n + 1 => k.add (fieldNatCast k n) k.one

/-- Univariate polynomials over `k` represented as coefficient lists (lowest degree first). -/
abbrev Poly (k : FieldK) : Type := List k.Carrier

/-- Coefficient of `x^i` in a polynomial. -/
def polyCoeff {k : FieldK} : Poly k → Nat → k.Carrier
  | [], _ => k.zero
  | c :: _, 0 => c
  | _ :: cs, i + 1 => polyCoeff cs i

/-- Extensional equality of polynomials. -/
def PolyEq {k : FieldK} (f g : Poly k) : Prop :=
  ∀ i : Nat, polyCoeff f i = polyCoeff g i

/-- Strip trailing zero coefficients to obtain the canonical list representation. -/
def polyTrim {k : FieldK} : Poly k → Poly k
  | [] => []
  | c :: cs =>
      match polyTrim cs with
      | [] => if k.decEq c k.zero |>.decide then [] else [c]
      | rest => c :: rest

/-- Canonical (trimmed) polynomials over `k`. -/
abbrev CanonicalPoly (k : FieldK) : Type :=
  { f : Poly k // polyTrim f = f }

def polyZero (k : FieldK) : Poly k := []
def polyOne (k : FieldK) : Poly k := [k.one]
def polyX (k : FieldK) : Poly k := [k.zero, k.one]

def polyAdd {k : FieldK} : Poly k → Poly k → Poly k
  | [], g => g
  | f, [] => f
  | a :: as, b :: bs => k.add a b :: polyAdd as bs

def polyScale {k : FieldK} (c : k.Carrier) : Poly k → Poly k
  | [] => []
  | a :: as => k.mul c a :: polyScale c as

def polyMul {k : FieldK} : Poly k → Poly k → Poly k
  | [], _ => []
  | a :: as, g => polyAdd (polyScale a g) (k.zero :: polyMul as g)

def polyPow {k : FieldK} (f : Poly k) : Nat → Poly k
  | 0 => polyOne k
  | n + 1 => polyMul f (polyPow f n)

/-- Degree of a polynomial (0 for zero or nonzero constants). -/
def polyDeg {k : FieldK} (f : Poly k) : Nat :=
  (polyTrim f).length - 1

/-- Nonzero polynomial predicate. -/
def IsNonzero {k : FieldK} (f : Poly k) : Prop :=
  ¬ PolyEq f (polyZero k)

/-- Monic polynomial predicate. -/
def IsMonic {k : FieldK} (f : Poly k) : Prop :=
  polyCoeff f (polyDeg f) = k.one ∧ ∀ i, polyDeg f < i → polyCoeff f i = k.zero

/-- Divisibility in `k[x]`. -/
def PolyDivides {k : FieldK} (d f : Poly k) : Prop :=
  ∃ q : Poly k, PolyEq (polyMul d q) f

/-- Irreducible polynomial in `k[x]`. -/
def IsIrred {k : FieldK} (p : Poly k) : Prop :=
  1 ≤ polyDeg p ∧ ∀ a b : Poly k, PolyEq (polyMul a b) p → (polyDeg a = 0 ∨ polyDeg b = 0)

/-- Closed points of the affine line `A^1_k = Spec k[x]`: canonical monic irreducible polynomials. -/
abbrev MonicIrred (k : FieldK) : Type :=
  { p : Poly k // polyTrim p = p ∧ IsMonic p ∧ IsIrred p }

/-- Closed points of the affine line with a double origin `X = U_1 cup_V U_2`,
where `q1` and `q2` are the two origins and `away p hne` are the points of `V = Spec k[x, x^-1]`. -/
inductive DoubleOriginPt (k : FieldK) where
  | q1 : DoubleOriginPt k
  | q2 : DoubleOriginPt k
  | away (p : MonicIrred k) (hne : p.val ≠ polyX k) : DoubleOriginPt k

/-- Boolean equality on coefficient lists. -/
def polyListEqb {k : FieldK} : Poly k → Poly k → Bool
  | [], [] => true
  | a :: as, b :: bs => (k.decEq a b).decide && polyListEqb as bs
  | _, _ => false

/-- Boolean equality on closed points of `X`. -/
def ptEqb {k : FieldK} : DoubleOriginPt k → DoubleOriginPt k → Bool
  | .q1, .q1 => true
  | .q2, .q2 => true
  | .away p1 _, .away p2 _ => polyListEqb p1.val p2.val
  | _, _ => false

/-- Open chart embedding `U_1 = Spec k[s] -> X` sending `(s) |-> q1`. -/
def embedU1 {k : FieldK} (p : MonicIrred k) : DoubleOriginPt k :=
  if h : p.val = polyX k then DoubleOriginPt.q1 else DoubleOriginPt.away p h

/-- Open chart embedding `U_2 = Spec k[t] -> X` sending `(t) |-> q2`. -/
def embedU2 {k : FieldK} (p : MonicIrred k) : DoubleOriginPt k :=
  if h : p.val = polyX k then DoubleOriginPt.q2 else DoubleOriginPt.away p h

/-- Underlying irreducible polynomial of a closed point in its local chart (`x` at both origins). -/
def ptPoly {k : FieldK} : DoubleOriginPt k → Poly k
  | .q1 => polyX k
  | .q2 => polyX k
  | .away p _ => p.val

/-- Zariski-closed subset of `A^1_k` (on closed points): either all of `A^1_k` or finite. -/
def IsAffClosed {k : FieldK} (S : MonicIrred k → Prop) : Prop :=
  (∀ p, S p) ∨ (∃ L : List (MonicIrred k), ∀ p, S p → p ∈ L)

/-- Zariski-closed subset of the glued scheme `X`: closed on both affine charts `U_1` and `U_2`. -/
def IsZariskiClosed {k : FieldK} (Z : DoubleOriginPt k → Prop) : Prop :=
  IsAffClosed (fun p => Z (embedU1 p)) ∧ IsAffClosed (fun p => Z (embedU2 p))

/-- Zariski-open subset of `X`. -/
def IsZariskiOpen {k : FieldK} (U : DoubleOriginPt k → Prop) : Prop :=
  IsZariskiClosed (fun q => ¬ U q)

/-- Global sections `O_X(X)`: pairs `(f_1, f_2) in k[s] x k[t]` agreeing in `k[x, x^-1]`. -/
abbrev GlobalSection (k : FieldK) : Type :=
  { pair : Poly k × Poly k //
    polyTrim pair.1 = pair.1 ∧ polyTrim pair.2 = pair.2 ∧
    ∃ n : Nat, PolyEq (polyMul (polyPow (polyX k) n) pair.1)
                      (polyMul (polyPow (polyX k) n) pair.2) }

/-- Nonzero rational functions `K(X)^* = k(x)^*` represented as fractions `num / den`. -/
structure RatFun (k : FieldK) where
  num : Poly k
  den : Poly k
  num_ne : IsNonzero num
  den_ne : IsNonzero den

/-- Exact order of vanishing `ord_p(f) = n` in `k[x]`. -/
def HasOrdAt {k : FieldK} (p f : Poly k) (n : Nat) : Prop :=
  PolyDivides (polyPow p n) f ∧ ¬ PolyDivides (polyPow p (n + 1)) f

/-- Formal 0-cycles on `X` (finite `Z`-linear combinations of closed points). -/
abbrev ZeroCycle (k : FieldK) : Type := List (DoubleOriginPt k × Int)

def zcZero {k : FieldK} : ZeroCycle k := []
def zcPoint {k : FieldK} (q : DoubleOriginPt k) : ZeroCycle k := [(q, 1)]
def zcAdd {k : FieldK} (z₁ z₂ : ZeroCycle k) : ZeroCycle k := z₁ ++ z₂
def zcNeg {k : FieldK} (z : ZeroCycle k) : ZeroCycle k := z.map (fun e => (e.1, -e.2))
def zcSmul {k : FieldK} (n : Int) (z : ZeroCycle k) : ZeroCycle k := z.map (fun e => (e.1, n * e.2))

/-- Coefficient of a closed point `q` in a formal 0-cycle `z`. -/
def zcCoeff {k : FieldK} : ZeroCycle k → DoubleOriginPt k → Int
  | [], _ => 0
  | (q', c) :: rest, q => (if ptEqb q' q then c else 0) + zcCoeff rest q

/-- `z` is the principal divisor `div(r)` of a nonzero rational function `r in K(X)^*`. -/
def IsPrincipalDivisor {k : FieldK} (r : RatFun k) (z : ZeroCycle k) : Prop :=
  ∀ q : DoubleOriginPt k, ∃ a b : Nat,
    HasOrdAt (ptPoly q) r.num a ∧ HasOrdAt (ptPoly q) r.den b ∧
    zcCoeff z q = (a : Int) - (b : Int)

/-- Rational equivalence of 0-cycles on `X`. -/
def RatEquiv {k : FieldK} (z₁ z₂ : ZeroCycle k) : Prop :=
  ∃ r : RatFun k, IsPrincipalDivisor r (zcAdd z₁ (zcNeg z₂))

/-- The 0-cycle Chow group `A_0(X) = A^1(X) = Z_0(X) / Rat_0(X)`. -/
abbrev A0 (k : FieldK) : Type := Quot (@RatEquiv k)

/-- Class of a 0-cycle in `A_0(X)`. -/
def classOf {k : FieldK} (z : ZeroCycle k) : A0 k := Quot.mk (@RatEquiv k) z

/-- Class `[q]` of a closed point `q` in `A_0(X)`. -/
def ptClass {k : FieldK} (q : DoubleOriginPt k) : A0 k := classOf (zcPoint q)

/-- Graded Chow ring `A^*(X) = A^0(X) oplus A^1(X) = Z[X] oplus A_0(X)` for the 1-dimensional smooth scheme `X`. -/
abbrev ChowRing (k : FieldK) : Type := Int × A0 k

/-- Dual numbers `Z[eps] / (eps^2)` with `(a, b) = a + b eps`. -/
abbrev DualNumbersZ : Type := Int × Int

def dualZero : DualNumbersZ := (0, 0)
def dualOne : DualNumbersZ := (1, 0)
def dualEps : DualNumbersZ := (0, 1)
def dualAdd (x y : DualNumbersZ) : DualNumbersZ := (x.1 + y.1, x.2 + y.2)
def dualNeg (x : DualNumbersZ) : DualNumbersZ := (-x.1, -x.2)
def dualMul (x y : DualNumbersZ) : DualNumbersZ := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

/-- Units of `k[x, x^-1]` representing Cartier transition functions `c * x^n` on `V = U_1 cap U_2`. -/
abbrev LaurentUnit (k : FieldK) : Type := { c : k.Carrier // c ≠ k.zero } × Int

/-- Coboundary equivalence on `H^1({U_1, U_2}, O_X^*) = k[x, x^-1]^* / (k[s]^* * k[t]^*)`. -/
def PicRel {k : FieldK} (u v : LaurentUnit k) : Prop :=
  ∃ c₁ c₂ : { c : k.Carrier // c ≠ k.zero },
    k.mul u.1.val c₁.val = k.mul v.1.val c₂.val ∧ u.2 = v.2

/-- Picard group `Pic(X)` of the affine line with a double origin. -/
abbrev PicX (k : FieldK) : Type := Quot (@PicRel k)

/-- Main Theorem (MO-426111):
For every field `k`, the affine line with a double origin `X = U_1 cup_V U_2` over `k`
is an irreducible, non-separated smooth 1-dimensional scheme with global sections `O_X(X) = k[x]`,
fundamental cycle group `A^0(X) = A_1(X) = Z[X]`, 0-cycle Chow group `A^1(X) = A_0(X) = Z[q_1]`,
Picard group `Pic(X) = A^1(X) = Z`, and Fulton graded Chow ring
`A^*(X) = Z[X] oplus Z[q_1] = Z[eps] / (eps^2)` (with `[q_1] + [q_2] = 0`, `[q] = 0` for `q notin {q_1, q_2}`,
`[q_1]` of infinite order, and `[q_1]^2 = 0`), together with concrete characteristic-2 and characteristic-0
field witnesses. -/
theorem main :
    (∀ k : FieldK,
      -- Part 1: Gluing charts and global sections O_X(X) = k[x]
      ((∀ p₁ p₂, embedU1 (k := k) p₁ = embedU1 p₂ → p₁ = p₂) ∧
       (∀ p₁ p₂, embedU2 (k := k) p₁ = embedU2 p₂ → p₁ = p₂) ∧
       (∀ p : MonicIrred k, p.val ≠ polyX k → embedU1 p = embedU2 p) ∧
       (∀ q : DoubleOriginPt k, (∃ p, embedU1 p = q) ∨ (∃ p, embedU2 p = q)) ∧
       (DoubleOriginPt.q1 (k := k) ≠ DoubleOriginPt.q2) ∧
       (∃ g : GlobalSection k ≃ CanonicalPoly k,
          ∀ f : CanonicalPoly k, (g.symm f).val = (f.val, f.val))) ∧
      -- Part 2: Zariski topology (irreducibility, non-separatedness, open non-closed charts, A_1(X) = Z[X])
      ((∀ U V : DoubleOriginPt k → Prop,
          IsZariskiOpen U → IsZariskiOpen V →
          (∃ q, U q) → (∃ q, V q) → ∃ q, U q ∧ V q) ∧
       (∀ U V : DoubleOriginPt k → Prop,
          IsZariskiOpen U → IsZariskiOpen V →
          U DoubleOriginPt.q1 → V DoubleOriginPt.q2 → ∃ q, U q ∧ V q) ∧
       (IsZariskiOpen (fun q : DoubleOriginPt k => ∃ p, embedU1 p = q) ∧
        ¬ IsZariskiClosed (fun q : DoubleOriginPt k => ∃ p, embedU1 p = q)) ∧
       (IsZariskiOpen (fun q : DoubleOriginPt k => ∃ p, embedU2 p = q) ∧
        ¬ IsZariskiClosed (fun q : DoubleOriginPt k => ∃ p, embedU2 p = q)) ∧
       (∀ Z : DoubleOriginPt k → Prop,
          IsZariskiClosed Z →
          (¬ ∃ L : List (DoubleOriginPt k), ∀ q, Z q → q ∈ L) →
          ∀ q, Z q)) ∧
      -- Part 3: Chow ring A^*(X) = Z[X] oplus Z[q_1] = Z[eps]/(eps^2) and Picard group Pic(X) = A^1(X)
      (∃ (a0Add : A0 k → A0 k → A0 k) (a0Neg : A0 k → A0 k) (a0Smul : Int → A0 k → A0 k)
         (e : ChowRing k ≃ DualNumbersZ) (c1 : PicX k ≃ A0 k),
        let a0Zero : A0 k := classOf zcZero
        let chowAdd : ChowRing k → ChowRing k → ChowRing k :=
          fun x y => (x.1 + y.1, a0Add x.2 y.2)
        let chowMul : ChowRing k → ChowRing k → ChowRing k :=
          fun x y => (x.1 * y.1, a0Add (a0Smul x.1 y.2) (a0Smul y.1 x.2))
        (∀ z₁ z₂, a0Add (classOf z₁) (classOf z₂) = classOf (zcAdd z₁ z₂)) ∧
        (∀ z, a0Neg (classOf z) = classOf (zcNeg z)) ∧
        (∀ n z, a0Smul n (classOf z) = classOf (zcSmul n z)) ∧
        (e (1, a0Zero) = dualOne) ∧
        (e (0, ptClass DoubleOriginPt.q1) = dualEps) ∧
        (e (0, ptClass DoubleOriginPt.q2) = dualNeg dualEps) ∧
        (∀ (p : MonicIrred k) (h : p.val ≠ polyX k),
          e (0, ptClass (DoubleOriginPt.away p h)) = dualZero) ∧
        (∀ x y, e (chowAdd x y) = dualAdd (e x) (e y)) ∧
        (∀ x y, e (chowMul x y) = dualMul (e x) (e y)) ∧
        (a0Add (ptClass DoubleOriginPt.q1) (ptClass DoubleOriginPt.q2) = a0Zero) ∧
        (∀ (p : MonicIrred k) (h : p.val ≠ polyX k),
          ptClass (DoubleOriginPt.away p h) = a0Zero) ∧
        (∀ n : Int, n ≠ 0 → a0Smul n (ptClass DoubleOriginPt.q1) ≠ a0Zero) ∧
        (chowMul (0, ptClass DoubleOriginPt.q1) (0, ptClass DoubleOriginPt.q1) = (0, a0Zero)) ∧
        (∀ u : LaurentUnit k,
          c1 (Quot.mk (@PicRel k) u) = a0Smul u.2 (ptClass DoubleOriginPt.q1))) ∧
      -- Part 4: Existence of a closed point away from the double origin over every field k
      (∃ p : MonicIrred k, p.val ≠ polyX k)) ∧
    -- Part 5: Concrete non-degenerate field witnesses (char 2 and char 0)
    (∃ k₂ : FieldK, k₂.add k₂.one k₂.one = k₂.zero) ∧
    (∃ k₀ : FieldK, ∀ n : Nat, fieldNatCast k₀ (n + 1) ≠ k₀.zero) := by
  sorry

end OMA.S_mo_426111
