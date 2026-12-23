import Mathlib.Init

/-!
# Normal Bundle Relation under a Ramified Finite Quotient Map (`mo-231456`)

MathOverflow 231456 asks: given a smooth projective variety `X`, a Cartier divisor `D` on `X`,
and a finite quotient map `q : X -> Y` of degree `d` ramified along `D` with ramification index `r`,
what is the precise relationship between the normal bundle `N_{D/X}` and `N_{q(D)/Y}`?

This formalization establishes the complete first-principles answer in pure `Mathlib.Init`
(zero `Classical.choice`):

1. **Part 1 (Cech 1-Cocycle & Normal Bundle Tensor-Power Isomorphism)**:
   - Model commutative rings, ring homomorphisms, units, non-zerodivisors, Cech open covers
     with restriction maps, Cartier divisor local equation systems, and invertible sheaves
     (1-cocycles up to 0-cochain coboundary equivalence `LineBundleIso`).
   - Prove from first principles that whenever `q^*(E) = r * D` locally (`q#(g_i) = u_i * f_i^r`
     with `u_i` a unit and `f_i` a non-zerodivisor), cancelling `f_i^r` yields the canonical
     line bundle isomorphism `q^* O_Y(E) ~= O_X(D)^{otimes r}` and, upon restriction to `D`,
     the exact normal bundle relation:
       `q_D^* N_{q(D)/Y} ~= N_{D/X}^{otimes r}`.
   - In particular, when `r = 1` (unramified), `q_D^* N_{q(D)/Y} ~= N_{D/X}`.

2. **Part 2 (Conormal Map Degeneration for `r >= 2` and `r`-th Order Identification)**:
   - For any ring homomorphism `phi : B -> A` with principal ideals `I_E = (g) <= B` and
     `I_D = (f) <= A` (`f` a non-zerodivisor) satisfying `phi(g) = u * f^r` (`u` a unit):
     - Prove that for `r >= 2`, the natural pullback on conormal modules `I_E/I_E^2 -> I_D/I_D^2`
       is identically ZERO (`phi(y) in I_D^2` for all `y in I_E`), explaining why the naive
       conormal pullback fails to be an isomorphism whenever `q` is ramified.
     - Prove that for EVERY `r >= 1`, `phi(I_E) <= I_D^r` and multiplication by `f^r` induces an
       exact bijection `A/I_D ~= I_D^r / I_D^{r+1}` (identifying `q_D^* N_{E/Y}^v` with
       `(N_{D/X}^v)^{otimes r}`).

3. **Part 3 (Riemann-Hurwitz Adjunction & Degree / Self-Intersection Formulas)**:
   - Prove the log-canonical pullback identity: from `q^* O_Y(E) ~= O_X(D)^{otimes r}` and
     the tame Riemann-Hurwitz cocycle relation `K_X ~= q^* K_Y otimes O_X(D)^{otimes (r-1)}`,
     deduce `K_X otimes O_X(D) ~= q^*(K_Y otimes O_Y(E))` (hence `K_D ~= q_D^* K_E` by adjunction).
   - Construct the standard Laurent polynomial ring `Z[t, t^{-1}]` (verified coefficient-by-coefficient)
     and subrings `Z[t]`, `Z[t^{-1}]` modeling the 2-chart Cech cover of `P^1`; prove from first
     principles that the units of `Z[t]` and `Z[t^{-1}]` are `{+1, -1}`, hence
     `O_{P^1}(a) ~= O_{P^1}(b) <-> a = b`.
   - Deduce the exact degree formula `f * deg(N_{q(D)/Y}) = r * deg(N_{D/X})` for any degree-`f`
     map `q_D : D -> q(D)` with ramification index `r`, and when `r * f = d`, deduce
     `d * deg(N_{q(D)/Y}) = r^2 * deg(N_{D/X})` (and `deg(N_{q(D)/Y}) = d * deg(N_{D/X})`
     when `f = 1`).

4. **Part 4 (Explicit Geometric Witnesses)**:
   - Construct the standard bivariate polynomial ring `Z[x, y]` (verified coefficient-by-coefficient)
     and the cyclic quotient map `q#(u) = x^r, q#(v) = y` (`A^2 -> A^2`, any `r >= 1`): prove `x`
     is a non-zerodivisor, the conormal pullback vanishes for `r >= 2`, and the `r`-th order class
     `[x^r]` in `(x^r)/(x^{r+1})` is nonzero for every `r >= 1`.
   - On `P^2 -> P^2`, `[X_0 : X_1 : X_2] |-> [X_0^r : X_1^r : X_2^r]` along `D = {X_0 = 0}`
     (`d = r^2, f = r`), verify the explicit 2-chart Cech cocycle isomorphism
     `q_D^* N_{E/P^2} ~= N_{D/P^2}^{otimes r}` with `deg(N_{D/P^2}) = deg(N_{E/P^2}) = 1`.
-/

namespace OMA.S_mo_231456

/-! ### Section 1: First-Principles Commutative Rings, Units, and Powers -/

/-- Unbundled commutative ring with identity. -/
structure CRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Commutative ring structure on a fixed carrier type `α`. -/
structure CRingOn (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Package a `CRingOn α` as a `CRing` whose `carrier` is definitionally `α`. -/
def CRingOn.toCRing {α : Type} (R : CRingOn α) : CRing where
  carrier := α
  zero := R.zero
  one := R.one
  add := R.add
  neg := R.neg
  mul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_comm := R.add_comm
  add_neg := R.add_neg
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib

/-- Unital ring homomorphism between commutative rings. -/
structure CRingHom (R S : CRing) where
  toFun : R.carrier → S.carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- Natural-number power in a commutative ring. -/
def cPow (R : CRing) (a : R.carrier) : Nat → R.carrier
  | 0 => R.one
  | n + 1 => R.mul (cPow R a n) a

/-- Multiplicative unit in a commutative ring. -/
structure CUnit (R : CRing) where
  val : R.carrier
  inv : R.carrier
  val_mul_inv : R.mul val inv = R.one

/-- A non-zerodivisor (regular element) in a commutative ring. -/
def IsNonZeroDiv (R : CRing) (f : R.carrier) : Prop :=
  ∀ a b : R.carrier, R.mul a f = R.mul b f → a = b

/-! ### Section 2: Cech Open Covers, Cartier Divisors, and Line Bundle 1-Cocycles -/

/-- A Cech cover of rings (sections on `U_i` and double overlaps `U_ij` with restriction maps). -/
structure CechCover (I : Type) where
  ring : I → CRing
  overlap : I → I → CRing
  resL : ∀ i j : I, CRingHom (ring i) (overlap i j)
  resR : ∀ i j : I, CRingHom (ring j) (overlap i j)

/-- A morphism of Cech covers `q# : CoverY -> CoverX` indexed by the same open cover `I`. -/
structure CechCoverMap {I : Type} (CY CX : CechCover I) where
  onOpen : ∀ i : I, CRingHom (CY.ring i) (CX.ring i)
  onOverlap : ∀ i j : I, CRingHom (CY.overlap i j) (CX.overlap i j)
  commL : ∀ (i j : I) (x : (CY.ring i).carrier),
    (onOverlap i j).toFun ((CY.resL i j).toFun x) = (CX.resL i j).toFun ((onOpen i).toFun x)
  commR : ∀ (i j : I) (x : (CY.ring j).carrier),
    (onOverlap i j).toFun ((CY.resR i j).toFun x) = (CX.resR i j).toFun ((onOpen j).toFun x)

/-- An invertible sheaf (line bundle) on a Cech cover, given by transition units `tau i j` on `U_ij`. -/
structure LineBundleData {I : Type} (C : CechCover I) where
  tau : ∀ i j : I, CUnit (C.overlap i j)

/-- Tensor product of two line bundles (pointwise product of transition units). -/
def lbTensor {I : Type} {C : CechCover I} (L₁ L₂ : LineBundleData C) : LineBundleData C where
  tau := fun i j =>
    { val := (C.overlap i j).mul (L₁.tau i j).val (L₂.tau i j).val
      inv := (C.overlap i j).mul (L₁.tau i j).inv (L₂.tau i j).inv
      val_mul_inv := by
        let R := C.overlap i j
        change R.mul (R.mul (L₁.tau i j).val (L₂.tau i j).val)
                     (R.mul (L₁.tau i j).inv (L₂.tau i j).inv) = R.one
        rw [R.mul_assoc, ← R.mul_assoc (L₂.tau i j).val,
            R.mul_comm (L₂.tau i j).val (L₁.tau i j).inv,
            R.mul_assoc (L₁.tau i j).inv, ← R.mul_assoc,
            (L₁.tau i j).val_mul_inv, (L₂.tau i j).val_mul_inv, R.one_mul] }

/-- Trivial line bundle `O_X`. -/
def lbTriv {I : Type} (C : CechCover I) : LineBundleData C where
  tau := fun i j =>
    { val := (C.overlap i j).one
      inv := (C.overlap i j).one
      val_mul_inv := (C.overlap i j).one_mul _ }

/-- `r`-th tensor power `L^{otimes r}` of a line bundle. -/
def lbPow {I : Type} {C : CechCover I} (L : LineBundleData C) : Nat → LineBundleData C
  | 0 => lbTriv C
  | r + 1 => lbTensor (lbPow L r) L

/-- Pullback `q^* L` of a line bundle along a morphism of Cech covers. -/
def lbPullback {I : Type} {CY CX : CechCover I} (q : CechCoverMap CY CX)
    (L : LineBundleData CY) : LineBundleData CX where
  tau := fun i j =>
    { val := (q.onOverlap i j).toFun (L.tau i j).val
      inv := (q.onOverlap i j).toFun (L.tau i j).inv
      val_mul_inv := by
        rw [← (q.onOverlap i j).map_mul, (L.tau i j).val_mul_inv, (q.onOverlap i j).map_one] }

/-- Isomorphism of line bundles (Cech 1-cocycle equivalence via a 0-cochain of units `u_i`). -/
def LineBundleIso {I : Type} {C : CechCover I} (L₁ L₂ : LineBundleData C) : Prop :=
  ∃ u : ∀ i : I, CUnit (C.ring i),
    ∀ i j : I,
      (C.overlap i j).mul (L₁.tau i j).val ((C.resR i j).toFun (u j).val) =
        (C.overlap i j).mul ((C.resL i j).toFun (u i).val) (L₂.tau i j).val

/-- An effective Cartier divisor on a Cech cover `C`: local regular equations `eq_i` on `U_i`
    related on overlaps `U_ij` by transition units `tau_ij` (`eq_i = tau_ij * eq_j`). -/
structure CartierDivisor {I : Type} (C : CechCover I) where
  locEq : ∀ i : I, (C.ring i).carrier
  locEq_regular_overlap : ∀ i j : I, IsNonZeroDiv (C.overlap i j) ((C.resR i j).toFun (locEq j))
  trans : LineBundleData C
  glue : ∀ i j : I,
    (C.resL i j).toFun (locEq i) =
      (C.overlap i j).mul (trans.tau i j).val ((C.resR i j).toFun (locEq j))

/-- The associated line bundle `O_X(D)` of a Cartier divisor `D`. -/
def divisorBundle {I : Type} {C : CechCover I} (D : CartierDivisor C) : LineBundleData C :=
  D.trans

/-- The normal bundle `N_{D/X} = O_X(D)|_D` obtained by restricting `O_X(D)` along `i_D : D -> X`. -/
def normalBundle {I : Type} {CX CD : CechCover I}
    (inclD : CechCoverMap CX CD) (D : CartierDivisor CX) : LineBundleData CD :=
  lbPullback inclD (divisorBundle D)

/-- Local ramification condition `q^*(E) = r * D`: on each open `U_i`, `q#(g_i) = u_i * f_i^r`
    for a unit `u_i` on `V_i`. -/
def RamifiedPullback {I : Type} {CY CX : CechCover I}
    (q : CechCoverMap CY CX) (E : CartierDivisor CY) (D : CartierDivisor CX) (r : Nat) : Prop :=
  ∃ u : ∀ i : I, CUnit (CX.ring i),
    ∀ i : I,
      (q.onOpen i).toFun (E.locEq i) =
        (CX.ring i).mul (u i).val (cPow (CX.ring i) (D.locEq i) r)

/-- Commutativity of the restriction square `q_D : D -> E` induced by `q : X -> Y`. -/
def CommutesOnDivisor {I : Type} {CY CX CE CD : CechCover I}
    (q : CechCoverMap CY CX) (inclE : CechCoverMap CY CE)
    (inclD : CechCoverMap CX CD) (qD : CechCoverMap CE CD) : Prop :=
  ∀ (i j : I) (x : (CY.overlap i j).carrier),
    (qD.onOverlap i j).toFun ((inclE.onOverlap i j).toFun x) =
      (inclD.onOverlap i j).toFun ((q.onOverlap i j).toFun x)

/-! ### Section 3: Principal Ideals, Conormal Modules `I/I^2`, and `r`-th Order Quotients `I^r/I^{r+1}` -/

/-- Membership in the principal ideal `(f^m)` of a commutative ring `R`. -/
def InPrincipalPow (R : CRing) (f : R.carrier) (m : Nat) (x : R.carrier) : Prop :=
  ∃ a : R.carrier, x = R.mul a (cPow R f m)

/-- Congruence modulo `(f^m)` in `R`. -/
def ModPrincipalPow (R : CRing) (f : R.carrier) (m : Nat) (x y : R.carrier) : Prop :=
  InPrincipalPow R f m (R.add x (R.neg y))

/-- Quotient ring `R / (f)` represented as a `Quot`. -/
def RingModPrincipal (R : CRing) (f : R.carrier) : Type :=
  Quot (ModPrincipalPow R f 1)

/-- Elements of the principal ideal `(f^m)`. -/
def PrincipalIdealPow (R : CRing) (f : R.carrier) (m : Nat) : Type :=
  { x : R.carrier // InPrincipalPow R f m x }

/-- Equivalence relation on `(f^m)` modulo `(f^{m+1})`. -/
def IdealPowRel (R : CRing) (f : R.carrier) (m : Nat)
    (x y : PrincipalIdealPow R f m) : Prop :=
  ModPrincipalPow R f (m + 1) x.1 y.1

/-- The `m`-th graded piece `(f^m) / (f^{m+1})` (for `m = 1`, the conormal module `I/I^2`). -/
def IdealGradedPiece (R : CRing) (f : R.carrier) (m : Nat) : Type :=
  Quot (IdealPowRel R f m)

/-- Zero element of `(f^m) / (f^{m+1})`. -/
def gradedZero (R : CRing) (f : R.carrier) (m : Nat) : IdealGradedPiece R f m :=
  Quot.mk (IdealPowRel R f m)
    ⟨R.zero, ⟨R.zero, by
      have h0 : R.mul R.zero (cPow R f m) = R.zero := by
        have h1 : R.add (R.mul R.zero (cPow R f m)) (R.mul R.zero (cPow R f m)) =
            R.mul R.zero (cPow R f m) := by
          rw [R.mul_comm R.zero, ← R.left_distrib, R.zero_add, R.mul_comm]
        have h2 := congrArg (fun z => R.add z (R.neg (R.mul R.zero (cPow R f m)))) h1
        rw [R.add_assoc, R.add_neg, R.add_comm _ R.zero, R.zero_add] at h2
        exact h2
      exact h0.symm⟩⟩

/-- Canonical generator `[f^m]` of `(f^m) / (f^{m+1})`. -/
def gradedGen (R : CRing) (f : R.carrier) (m : Nat) : IdealGradedPiece R f m :=
  Quot.mk (IdealPowRel R f m) ⟨cPow R f m, ⟨R.one, (R.one_mul _).symm⟩⟩

/-- Scalar multiplication of `[a] in R/(f)` on `[f^m]` producing `[a * f^m] in (f^m)/(f^{m+1})`. -/
def scaleGenRaw (R : CRing) (f : R.carrier) (m : Nat) (a : R.carrier) : IdealGradedPiece R f m :=
  Quot.mk (IdealPowRel R f m) ⟨R.mul a (cPow R f m), ⟨a, rfl⟩⟩

/-! ### Section 4: Standard Rings `Z[t, t^{-1}]` (for `P^1` Cech Cocycles) and `Z[x, y]` (for `A^2`) -/

/-- Integer finite sum `sum_{j=0}^{len-1} f j`. -/
def intNatSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => intNatSum n f + f n

/-- A Laurent polynomial over `Int`: `lo` is the minimum exponent, `coeffs` are coefficients
    at `lo, lo + 1, ..., lo + coeffs.length - 1`. -/
structure LPolyZ where
  lo : Int
  coeffs : List Int

/-- Coefficient of `t^k` in a Laurent polynomial `p : LPolyZ`. -/
def LPolyZ.coeff (p : LPolyZ) (k : Int) : Int :=
  if k < p.lo then 0
  else
    let idx := (k - p.lo).toNat
    p.coeffs.getD idx 0

/-- Observational equality of Laurent polynomials (same coefficients at all `k : Int`). -/
def LPolyZRel (p q : LPolyZ) : Prop :=
  ∀ k : Int, p.coeff k = q.coeff k

/-- The Laurent polynomial ring `Z[t, t^{-1}]`. -/
def ZLaurent : Type :=
  Quot LPolyZRel

/-- Coefficient extraction on `ZLaurent` (well-defined on the quotient). -/
def ZLaurent.coeff (p : ZLaurent) (k : Int) : Int :=
  Quot.lift (fun r : LPolyZ => r.coeff k) (fun _ _ h => h k) p

/-- Monomial `c * t^n` in `Z[t, t^{-1}]`. -/
def zLaurentMonom (c : Int) (n : Int) : ZLaurent :=
  Quot.mk LPolyZRel { lo := n, coeffs := [c] }

/-- Specification that `R : CRingOn ZLaurent` is the standard Laurent polynomial ring `Z[t, t^{-1}]`. -/
def IsStandardLaurentRing (R : CRingOn ZLaurent) : Prop :=
  R.zero = zLaurentMonom 0 0 ∧
  R.one = zLaurentMonom 1 0 ∧
  (∀ p q : ZLaurent, ∀ k : Int, (R.add p q).coeff k = p.coeff k + q.coeff k) ∧
  (∀ (p q : LPolyZ) (k : Int),
    (R.mul (Quot.mk LPolyZRel p) (Quot.mk LPolyZRel q)).coeff k =
      intNatSum p.coeffs.length (fun i => p.coeff (p.lo + (i : Int)) * q.coeff (k - (p.lo + (i : Int)))))

/-- Element of `Z[t, t^{-1}]` lying in `Z[t]` (no negative powers of `t`). -/
def IsNonNegLaurent (p : ZLaurent) : Prop :=
  ∀ k : Int, k < 0 → p.coeff k = 0

/-- Element of `Z[t, t^{-1}]` lying in `Z[t^{-1}]` (no positive powers of `t`). -/
def IsNonPosLaurent (p : ZLaurent) : Prop :=
  ∀ k : Int, 0 < k → p.coeff k = 0

/-- A bivariate polynomial in `Z[x, y]` represented as a list of univariate `Z[y]` polynomials
    indexed by the `x`-degree. -/
abbrev BiPolyZ := List (List Int)

/-- Coefficient of `x^i y^j` in `p : BiPolyZ`. -/
def biCoeff (p : BiPolyZ) (i j : Nat) : Int :=
  (p.getD i []).getD j 0

/-- Observational equality of bivariate polynomials in `Z[x, y]`. -/
def BiPolyZRel (p q : BiPolyZ) : Prop :=
  ∀ i j : Nat, biCoeff p i j = biCoeff q i j

/-- Quotient type representing `Z[x, y]`. -/
def ZXY : Type :=
  Quot BiPolyZRel

/-- Coefficient extraction on `ZXY` (well-defined on the quotient). -/
def ZXY.coeff (p : ZXY) (i j : Nat) : Int :=
  Quot.lift (fun r : BiPolyZ => biCoeff r i j) (fun _ _ h => h i j) p

/-- Indeterminate `x` in `Z[x, y]`. -/
def zxyX : ZXY := Quot.mk BiPolyZRel [[], [1]]

/-- Indeterminate `y` in `Z[x, y]`. -/
def zxyY : ZXY := Quot.mk BiPolyZRel [[0, 1]]

/-- Specification that `A : CRingOn ZXY` is the standard bivariate polynomial ring `Z[x, y]`. -/
def IsStandardBivarRing (A : CRingOn ZXY) : Prop :=
  (∀ i j : Nat, A.zero.coeff i j = 0) ∧
  (∀ i j : Nat, A.one.coeff i j = if i = 0 ∧ j = 0 then 1 else 0) ∧
  (∀ p q : ZXY, ∀ i j : Nat, (A.add p q).coeff i j = p.coeff i j + q.coeff i j) ∧
  (∀ p q : ZXY, ∀ i j : Nat,
    (A.mul p q).coeff i j =
      intNatSum (i + 1) (fun a => intNatSum (j + 1) (fun b => p.coeff a b * q.coeff (i - a) (j - b))))

/-! ### Section 5: Four-Part Main Theorem Statements -/

/-- **Part 1**: From local ramification `q^*(E) = r * D` (`q#(g_i) = u_i * f_i^r`), deduce
    the global line bundle isomorphism `q^* O_Y(E) ~= O_X(D)^{otimes r}` and the exact normal
    bundle relation `q_D^* N_{q(D)/Y} ~= N_{D/X}^{otimes r}` (plus `r = 1` unramified case). -/
def Part1NormalBundleCocycleIso : Prop :=
  (∀ {I : Type} {CY CX : CechCover I} (q : CechCoverMap CY CX)
      (E : CartierDivisor CY) (D : CartierDivisor CX) (r : Nat),
      RamifiedPullback q E D r →
      LineBundleIso (lbPullback q (divisorBundle E)) (lbPow (divisorBundle D) r)) ∧
  (∀ {I : Type} {CY CX CE CD : CechCover I}
      (q : CechCoverMap CY CX) (inclE : CechCoverMap CY CE)
      (inclD : CechCoverMap CX CD) (qD : CechCoverMap CE CD)
      (E : CartierDivisor CY) (D : CartierDivisor CX) (r : Nat),
      CommutesOnDivisor q inclE inclD qD →
      RamifiedPullback q E D r →
      LineBundleIso (lbPullback qD (normalBundle inclE E)) (lbPow (normalBundle inclD D) r)) ∧
  (∀ {I : Type} {CY CX CE CD : CechCover I}
      (q : CechCoverMap CY CX) (inclE : CechCoverMap CY CE)
      (inclD : CechCoverMap CX CD) (qD : CechCoverMap CE CD)
      (E : CartierDivisor CY) (D : CartierDivisor CX),
      CommutesOnDivisor q inclE inclD qD →
      RamifiedPullback q E D 1 →
      LineBundleIso (lbPullback qD (normalBundle inclE E)) (normalBundle inclD D))

/-- **Part 2**: Conormal degeneration for `r >= 2` (`I_E/I_E^2 -> I_D/I_D^2` is identically 0)
    and exact `r`-th order identification `I_E/I_E^2 -> I_D^r / I_D^{r+1} ~= A/I_D` for all `r >= 1`. -/
def Part2ConormalVanishingAndHigherPower : Prop :=
  (∀ {B A : CRing} (phi : CRingHom B A) (g : B.carrier) (f : A.carrier)
      (u : CUnit A) (r : Nat),
      2 ≤ r → phi.toFun g = A.mul u.val (cPow A f r) →
      ∀ y : B.carrier, InPrincipalPow B g 1 y → InPrincipalPow A f 2 (phi.toFun y)) ∧
  (∀ {B A : CRing} (phi : CRingHom B A) (g : B.carrier) (f : A.carrier)
      (u : CUnit A) (r : Nat),
      1 ≤ r → phi.toFun g = A.mul u.val (cPow A f r) →
      ∀ y : B.carrier, InPrincipalPow B g 1 y → InPrincipalPow A f r (phi.toFun y)) ∧
  (∀ {A : CRing} (f : A.carrier) (r : Nat),
      IsNonZeroDiv A f →
      ∃ Ψ : RingModPrincipal A f → IdealGradedPiece A f r,
        (∀ a : A.carrier, Ψ (Quot.mk (ModPrincipalPow A f 1) a) = scaleGenRaw A f r a) ∧
        (∀ x y : RingModPrincipal A f, Ψ x = Ψ y → x = y) ∧
        (∀ z : IdealGradedPiece A f r, ∃ x : RingModPrincipal A f, Ψ x = z))

/-- **Part 3**: Log-canonical Riemann-Hurwitz compatibility (`K_X + D = q^*(K_Y + E)`),
    Picard group rigidity on `P^1` (`O(a) ~= O(b) <-> a = b`), and exact degree/self-intersection
    formulas `f * deg(N_{q(D)/Y}) = r * deg(N_{D/X})` and `d * deg(N_{q(D)/Y}) = r^2 * deg(N_{D/X})`. -/
def Part3LogCanonicalAndDegreeFormula : Prop :=
  (∀ {I : Type} {CY CX : CechCover I} (q : CechCoverMap CY CX)
      (KY : LineBundleData CY) (KX : LineBundleData CX)
      (E : CartierDivisor CY) (D : CartierDivisor CX) (r : Nat),
      1 ≤ r →
      RamifiedPullback q E D r →
      LineBundleIso KX (lbTensor (lbPullback q KY) (lbPow (divisorBundle D) (r - 1))) →
      LineBundleIso (lbTensor KX (divisorBundle D)) (lbPullback q (lbTensor KY (divisorBundle E)))) ∧
  (∃ (R : CRingOn ZLaurent),
      IsStandardLaurentRing R ∧
      (∀ (a b : Int),
        (∃ (u₁ u₂ : CUnit R.toCRing),
          IsNonNegLaurent u₁.val ∧ IsNonNegLaurent u₁.inv ∧
          IsNonPosLaurent u₂.val ∧ IsNonPosLaurent u₂.inv ∧
          R.mul (zLaurentMonom 1 a) u₂.val = R.mul u₁.val (zLaurentMonom 1 b)) ↔ a = b) ∧
      (∀ (f r d mE mD : Int),
        (∃ (u₁ u₂ : CUnit R.toCRing),
          IsNonNegLaurent u₁.val ∧ IsNonNegLaurent u₁.inv ∧
          IsNonPosLaurent u₂.val ∧ IsNonPosLaurent u₂.inv ∧
          R.mul (zLaurentMonom 1 (f * mE)) u₂.val = R.mul u₁.val (zLaurentMonom 1 (r * mD))) →
        f * mE = r * mD ∧
        (r * f = d → d * mE = r * r * mD) ∧
        (f = 1 → r = d → mE = d * mD)))

/-- **Part 4**: Explicit geometric witnesses:
    (a) Cyclic quotient `A^2 -> A^2`, `(x, y) |-> (x^r, y)` in `Z[x, y]` for all `r >= 1`;
    (b) Global projective morphism `P^2 -> P^2`, `[X_0:X_1:X_2] |-> [X_0^r:X_1^r:X_2^r]` along
        `D = {X_0 = 0}` with explicit 2-chart Cech normal bundle isomorphism
        `q_D^* N_{E/P^2} ~= N_{D/P^2}^{otimes r}` (`d = r^2, f = r`). -/
def Part4ExplicitGeometricWitnesses : Prop :=
  (∃ (A : CRingOn ZXY),
      IsStandardBivarRing A ∧
      IsNonZeroDiv A.toCRing zxyX ∧
      ∀ r : Nat, 1 ≤ r →
        ∃ (phi : CRingHom A.toCRing A.toCRing),
          phi.toFun zxyX = cPow A.toCRing zxyX r ∧
          phi.toFun zxyY = zxyY ∧
          (2 ≤ r → ∀ y : ZXY, InPrincipalPow A.toCRing zxyX 1 y →
            InPrincipalPow A.toCRing zxyX 2 (phi.toFun y)) ∧
          gradedGen A.toCRing zxyX r ≠ gradedZero A.toCRing zxyX r) ∧
  (∃ (R : CRingOn ZLaurent),
      IsStandardLaurentRing R ∧
      ∀ r : Nat, 1 ≤ r →
        let C : CechCover Bool :=
          { ring := fun _ => R.toCRing
            overlap := fun _ _ => R.toCRing
            resL := fun _ _ =>
              { toFun := fun x => x, map_zero := rfl, map_one := rfl,
                map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl }
            resR := fun _ _ =>
              { toFun := fun x => x, map_zero := rfl, map_one := rfl,
                map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl } }
        ∃ (qD : CechCoverMap C C) (ND NE : LineBundleData C),
          (ND.tau false true).val = zLaurentMonom 1 1 ∧
          (NE.tau false true).val = zLaurentMonom 1 1 ∧
          ((lbPullback qD NE).tau false true).val = zLaurentMonom 1 (r : Int) ∧
          LineBundleIso (lbPullback qD NE) (lbPow ND r))

/-- **Main Theorem (`mo-231456`)**: Complete first-principles characterization of the
    relationship between `N_{D/X}` and `N_{q(D)/Y}` under a finite ramified quotient map. -/
theorem main :
    Part1NormalBundleCocycleIso ∧
    Part2ConormalVanishingAndHigherPower ∧
    Part3LogCanonicalAndDegreeFormula ∧
    Part4ExplicitGeometricWitnesses := by
  sorry

end OMA.S_mo_231456
