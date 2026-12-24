import Mathlib.Logic.Equiv.Defs

/-!
# MO-176907: Concrete Interpretations of Hochschild Homology Groups HH_0, HH_1, HH_2

Formalizes the canonical algebraic interpretations of the low-degree Hochschild homology
groups HH_0(A, M), HH_1(A, M), and HH_2(A, M) of an associative unital Z-algebra A with
coefficients in an A-bimodule M (Loday, Cyclic Homology; Weibel, Homological Algebra):
1. Canonical Hochschild chain complex (C_0, C_1, C_2, C_3) with boundaries b_1, b_2, b_3:
   - Exact chain complex identities b_1 o b_2 = 0 and b_2 o b_3 = 0 for ALL associative
     algebras A and ALL A-bimodules M (without commutativity or symmetry).
   - Universal interpretation of HH_0(A, M) = M / [A, M] (coinvariants): an additive map
     phi : M -> N vanishes on Im(b_1) iff phi is a trace functional (phi(m*a) = phi(a*m)).
2. Canonical Kaehler differential & HKR interpretations of HH_1(A, M) and HH_2(A, M)
   for commutative A and symmetric bimodule M:
   - b_1 vanishes identically, so every 1-chain is a 1-cycle (Z_1 = C_1).
   - Universal interpretation of HH_1(A, M) ~= M otimes_A Omega^1_{A/Z}: a bi-additive
     pairing omega : M x A -> N vanishes on Im(b_2) iff omega satisfies the Kaehler
     Leibniz 1-form law omega(m, a*b) = omega(m*a, b) + omega(m*b, a).
   - HKR interpretation of HH_2(A, M) -> M otimes_A Omega^2_{A/Z}: every Kaehler 2-form
     eta : M x A x A -> N (tri-additive, alternating, Leibniz in both algebra slots)
     vanishes on Im(b_3) (hence descends to HH_2(A, M)); the canonical antisymmetrization
     map sh_2(m, a, b) = m otimes a otimes b - m otimes b otimes a lands in Z_2(A, M)
     and satisfies eta(sh_2(m, a, b)) = 2 * eta(m, a, b).
3. Tightly-coupled concrete positive and negative witnesses on the same structures:
   - Commutative algebra A = Z[x, y]/(x^2, y^2) (`poly2Alg`) with M = A: explicit Kaehler
     1-form omega_x proving 1 otimes x in Z_1 \ B_1 (HH_1 != 0) and explicit Kaehler
     2-form eta_xy proving sh_2(1, x, y) in Z_2 \ B_2 with eta_xy(sh_2(1, x, y)) = 2 != 0
     (HH_2 != 0).
   - Non-commutative negative witness M_2(Z) (`mat2Alg`): b_1(E_12 otimes E_21) != 0
     (commutativity is essential for b_1 = 0), while the matrix trace vanishes on Im(b_1)
     and detects I notin Im(b_1) (HH_0 != 0).
-/

namespace OMA.S_mo_176907

/-- Abelian group in Type 0. -/
structure AbGrp where
  car : Type
  zero : car
  add : car → car → car
  neg : car → car
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x

/-- Subtraction in an abelian group. -/
def AbGrp.sub (G : AbGrp) (x y : G.car) : G.car :=
  G.add x (G.neg y)

/-- Natural-number scalar multiplication in an abelian group. -/
def AbGrp.nsmul (G : AbGrp) : Nat → G.car → G.car
  | 0, _ => G.zero
  | n + 1, x => G.add (G.nsmul n x) x

/-- Integer scalar multiplication in an abelian group. -/
def AbGrp.zsmul (G : AbGrp) : Int → G.car → G.car
  | Int.ofNat n, x => G.nsmul n x
  | Int.negSucc n, x => G.neg (G.nsmul (n + 1) x)

/-- Associative unital Z-algebra (ring) in Type 0. -/
structure AssocAlg where
  ab : AbGrp
  one : ab.car
  mul : ab.car → ab.car → ab.car
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (ab.add b c) = ab.add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (ab.add a b) c = ab.add (mul a c) (mul b c)

/-- Commutativity predicate for an associative algebra. -/
def AssocAlg.IsComm (A : AssocAlg) : Prop :=
  ∀ a b : A.ab.car, A.mul a b = A.mul b a

/-- A-bimodule over an associative unital Z-algebra A. -/
structure Bimodule (A : AssocAlg) where
  ab : AbGrp
  lsmul : A.ab.car → ab.car → ab.car
  rsmul : ab.car → A.ab.car → ab.car
  lsmul_one : ∀ m, lsmul A.one m = m
  rsmul_one : ∀ m, rsmul m A.one = m
  lsmul_mul : ∀ a b m, lsmul (A.mul a b) m = lsmul a (lsmul b m)
  rsmul_mul : ∀ m a b, rsmul m (A.mul a b) = rsmul (rsmul m a) b
  bimod_assoc : ∀ a m b, rsmul (lsmul a m) b = lsmul a (rsmul m b)
  lsmul_add_left : ∀ a b m, lsmul (A.ab.add a b) m = ab.add (lsmul a m) (lsmul b m)
  lsmul_add_right : ∀ a m n, lsmul a (ab.add m n) = ab.add (lsmul a m) (lsmul a n)
  rsmul_add_left : ∀ m n a, rsmul (ab.add m n) a = ab.add (rsmul m a) (rsmul n a)
  rsmul_add_right : ∀ m a b, rsmul m (A.ab.add a b) = ab.add (rsmul m a) (rsmul m b)

/-- Symmetry predicate for an A-bimodule (a * m = m * a). -/
def Bimodule.IsSym {A : AssocAlg} (M : Bimodule A) : Prop :=
  ∀ a : A.ab.car, ∀ m : M.ab.car, M.lsmul a m = M.rsmul m a

/-- Regular bimodule A over itself. -/
def regularBimod (A : AssocAlg) : Bimodule A where
  ab := A.ab
  lsmul := A.mul
  rsmul := A.mul
  lsmul_one := A.one_mul
  rsmul_one := A.mul_one
  lsmul_mul := A.mul_assoc
  rsmul_mul := fun m a b => (A.mul_assoc m a b).symm
  bimod_assoc := A.mul_assoc
  lsmul_add_left := A.right_distrib
  lsmul_add_right := A.left_distrib
  rsmul_add_left := A.right_distrib
  rsmul_add_right := A.left_distrib

/-- Formal Hochschild 1-chains C_1(A, M) = FreeAb(M x A). -/
abbrev C1 (A : AssocAlg) (M : Bimodule A) := List (Int × M.ab.car × A.ab.car)

/-- Formal Hochschild 2-chains C_2(A, M) = FreeAb(M x A x A). -/
abbrev C2 (A : AssocAlg) (M : Bimodule A) := List (Int × M.ab.car × A.ab.car × A.ab.car)

/-- Formal Hochschild 3-chains C_3(A, M) = FreeAb(M x A x A x A). -/
abbrev C3 (A : AssocAlg) (M : Bimodule A) := List (Int × M.ab.car × A.ab.car × A.ab.car × A.ab.car)

/-- Canonical Hochschild boundary b_1 : C_1(A, M) -> M, b_1(m otimes a) = m*a - a*m. -/
def b1 {A : AssocAlg} {M : Bimodule A} : C1 A M → M.ab.car
  | [] => M.ab.zero
  | (k, m, a) :: rest =>
      M.ab.add (M.ab.zsmul k (M.ab.sub (M.rsmul m a) (M.lsmul a m))) (b1 rest)

/-- Canonical Hochschild boundary b_2 : C_2(A, M) -> C_1(A, M),
    b_2(m otimes a otimes b) = (m*a) otimes b - m otimes (a*b) + (b*m) otimes a. -/
def b2 {A : AssocAlg} {M : Bimodule A} : C2 A M → C1 A M
  | [] => []
  | (k, m, a, b) :: rest =>
      (k, M.rsmul m a, b) :: (-k, m, A.mul a b) :: (k, M.lsmul b m, a) :: b2 rest

/-- Canonical Hochschild boundary b_3 : C_3(A, M) -> C_2(A, M),
    b_3(m otimes a otimes b otimes c) =
      (m*a) otimes b otimes c - m otimes (a*b) otimes c
      + m otimes a otimes (b*c) - (c*m) otimes a otimes b. -/
def b3 {A : AssocAlg} {M : Bimodule A} : C3 A M → C2 A M
  | [] => []
  | (k, m, a, b, c) :: rest =>
      (k, M.rsmul m a, b, c) ::
      (-k, m, A.mul a b, c) ::
      (k, m, a, A.mul b c) ::
      (-k, M.lsmul c m, a, b) :: b3 rest

/-- Canonical evaluation of a 1-chain under a pairing f : M x A -> N. -/
def eval1 {A : AssocAlg} {M : Bimodule A} (N : AbGrp)
    (f : M.ab.car → A.ab.car → N.car) : C1 A M → N.car
  | [] => N.zero
  | (k, m, a) :: rest => N.add (N.zsmul k (f m a)) (eval1 N f rest)

/-- Canonical evaluation of a 2-chain under a pairing f : M x A x A -> N. -/
def eval2 {A : AssocAlg} {M : Bimodule A} (N : AbGrp)
    (f : M.ab.car → A.ab.car → A.ab.car → N.car) : C2 A M → N.car
  | [] => N.zero
  | (k, m, a, b) :: rest => N.add (N.zsmul k (f m a b)) (eval2 N f rest)

/-- Additive homomorphism between abelian groups. -/
def IsAddHom (G H : AbGrp) (f : G.car → H.car) : Prop :=
  ∀ x y, f (G.add x y) = H.add (f x) (f y)

/-- Bi-additive pairing M x A -> N (defines a homomorphism M otimes_Z A -> N). -/
def IsBiAdd {A : AssocAlg} {M : Bimodule A} (N : AbGrp)
    (f : M.ab.car → A.ab.car → N.car) : Prop :=
  (∀ m1 m2 a, f (M.ab.add m1 m2) a = N.add (f m1 a) (f m2 a)) ∧
  (∀ m a1 a2, f m (A.ab.add a1 a2) = N.add (f m a1) (f m a2))

/-- Tri-additive pairing M x A x A -> N (defines a homomorphism M otimes_Z A otimes_Z A -> N). -/
def IsTriAdd {A : AssocAlg} {M : Bimodule A} (N : AbGrp)
    (f : M.ab.car → A.ab.car → A.ab.car → N.car) : Prop :=
  (∀ m1 m2 a b, f (M.ab.add m1 m2) a b = N.add (f m1 a b) (f m2 a b)) ∧
  (∀ m a1 a2 b, f m (A.ab.add a1 a2) b = N.add (f m a1 b) (f m a2 b)) ∧
  (∀ m a b1 b2, f m a (A.ab.add b1 b2) = N.add (f m a b1) (f m a b2))

/-- Trace functional on M: additive phi : M -> N satisfying phi(m*a) = phi(a*m). -/
def IsTrace {A : AssocAlg} {M : Bimodule A} (N : AbGrp) (phi : M.ab.car → N.car) : Prop :=
  IsAddHom M.ab N phi ∧ ∀ m a, phi (M.rsmul m a) = phi (M.lsmul a m)

/-- Kaehler 1-form pairing (representing M otimes_A Omega^1_{A/Z} -> N):
    bi-additive omega : M x A -> N satisfying the Leibniz rule
    omega(m, a*b) = omega(m*a, b) + omega(m*b, a). -/
def IsKahler1Form {A : AssocAlg} {M : Bimodule A} (N : AbGrp)
    (omega : M.ab.car → A.ab.car → N.car) : Prop :=
  IsBiAdd N omega ∧
  ∀ m a b, omega m (A.mul a b) = N.add (omega (M.rsmul m a) b) (omega (M.rsmul m b) a)

/-- Kaehler 2-form pairing (representing M otimes_A Omega^2_{A/Z} -> N):
    tri-additive, alternating in (a, b), and Leibniz in both algebra slots. -/
def IsKahler2Form {A : AssocAlg} {M : Bimodule A} (N : AbGrp)
    (eta : M.ab.car → A.ab.car → A.ab.car → N.car) : Prop :=
  IsTriAdd N eta ∧
  (∀ m a, eta m a a = N.zero) ∧
  (∀ m a b c, eta m (A.mul a b) c = N.add (eta (M.rsmul m a) b c) (eta (M.rsmul m b) a c)) ∧
  (∀ m a b c, eta m a (A.mul b c) = N.add (eta (M.rsmul m b) a c) (eta (M.rsmul m c) a b))

/-- Canonical antisymmetrization (HKR shuffle) 2-chain m otimes a otimes b - m otimes b otimes a. -/
def sh2 {A : AssocAlg} {M : Bimodule A} (m : M.ab.car) (a b : A.ab.car) : C2 A M :=
  [(1, m, a, b), (-1, m, b, a)]

/-- Membership in B_1(A, M) = Im(b_2) inside M otimes_Z A (via universal property). -/
def InB1 {A : AssocAlg} {M : Bimodule A} (c : C1 A M) : Prop :=
  ∃ d : C2 A M, ∀ (N : AbGrp) (f : M.ab.car → A.ab.car → N.car),
    IsBiAdd N f → eval1 N f c = eval1 N f (b2 d)

/-- Membership in Z_2(A, M) = ker(b_2) inside M otimes_Z A. -/
def InZ2 {A : AssocAlg} {M : Bimodule A} (d : C2 A M) : Prop :=
  ∀ (N : AbGrp) (f : M.ab.car → A.ab.car → N.car),
    IsBiAdd N f → eval1 N f (b2 d) = N.zero

/-- Membership in B_2(A, M) = Im(b_3) inside M otimes_Z A otimes_Z A. -/
def InB2 {A : AssocAlg} {M : Bimodule A} (d : C2 A M) : Prop :=
  ∃ e : C3 A M, ∀ (N : AbGrp) (f : M.ab.car → A.ab.car → A.ab.car → N.car),
    IsTriAdd N f → eval2 N f d = eval2 N f (b3 e)

/-- Standard integer abelian group Z. -/
def intAbGrp : AbGrp where
  car := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_neg_cancel := Int.add_right_neg
  add_comm := Int.add_comm

/-- Elements of the commutative algebra Z[x, y] / (x^2, y^2): a + b*x + c*y + d*x*y. -/
structure Poly2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

/-- Commutative unital Z-algebra Z[x, y] / (x^2, y^2). -/
def poly2Alg : AssocAlg where
  ab := {
    car := Poly2
    zero := ⟨0, 0, 0, 0⟩
    add := fun p q => ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩
    neg := fun p => ⟨-p.a, -p.b, -p.c, -p.d⟩
    add_assoc := fun p q r => by
      cases p; cases q; cases r
      simp [Int.add_assoc]
    zero_add := fun p => by cases p; simp
    add_zero := fun p => by cases p; simp
    add_neg_cancel := fun p => by cases p; simp [Int.add_right_neg]
    add_comm := fun p q => by cases p; cases q; simp [Int.add_comm]
  }
  one := ⟨1, 0, 0, 0⟩
  mul := fun p q =>
    ⟨p.a * q.a,
     p.a * q.b + p.b * q.a,
     p.a * q.c + p.c * q.a,
     p.a * q.d + p.b * q.c + p.c * q.b + p.d * q.a⟩
  mul_assoc := fun p q r => by
    cases p; cases q; cases r
    simp only [Poly2.mk.injEq, Int.mul_add, Int.add_mul, Int.mul_assoc]
    exact ⟨trivial, by ac_rfl, by ac_rfl, by ac_rfl⟩
  one_mul := fun p => by cases p; simp
  mul_one := fun p => by cases p; simp
  left_distrib := fun p q r => by
    cases p; cases q; cases r
    simp only [Poly2.mk.injEq, Int.mul_add]
    exact ⟨trivial, by ac_rfl, by ac_rfl, by ac_rfl⟩
  right_distrib := fun p q r => by
    cases p; cases q; cases r
    simp only [Poly2.mk.injEq]
    refine ⟨Int.add_mul _ _ _, ?_, ?_, ?_⟩
    · simp only [Int.add_mul, Int.add_assoc]
      ac_rfl
    · simp only [Int.add_mul, Int.add_assoc]
      ac_rfl
    · simp only [Int.add_mul, Int.add_assoc]
      ac_rfl

/-- Generators x and y of Z[x, y]/(x^2, y^2). -/
def polyX : Poly2 := ⟨0, 1, 0, 0⟩
def polyY : Poly2 := ⟨0, 0, 1, 0⟩

/-- Explicit Kaehler 1-form omega_x(m, p) = m.a * p.b on Z[x, y]/(x^2, y^2). -/
def omegaX (m p : Poly2) : Int := m.a * p.b

/-- Explicit Kaehler 2-form eta_xy(m, p, q) = m.a * (p.b * q.c - p.c * q.b) on Z[x, y]/(x^2, y^2). -/
def etaXY (m p q : Poly2) : Int := m.a * (p.b * q.c - p.c * q.b)

/-- 2x2 integer matrices (non-commutative negative witness). -/
structure Mat2 where
  m11 : Int
  m12 : Int
  m21 : Int
  m22 : Int
deriving DecidableEq

/-- Non-commutative unital Z-algebra M_2(Z). -/
def mat2Alg : AssocAlg where
  ab := {
    car := Mat2
    zero := ⟨0, 0, 0, 0⟩
    add := fun x y => ⟨x.m11 + y.m11, x.m12 + y.m12, x.m21 + y.m21, x.m22 + y.m22⟩
    neg := fun x => ⟨-x.m11, -x.m12, -x.m21, -x.m22⟩
    add_assoc := fun x y z => by cases x; cases y; cases z; simp [Int.add_assoc]
    zero_add := fun x => by cases x; simp
    add_zero := fun x => by cases x; simp
    add_neg_cancel := fun x => by cases x; simp [Int.add_right_neg]
    add_comm := fun x y => by cases x; cases y; simp [Int.add_comm]
  }
  one := ⟨1, 0, 0, 1⟩
  mul := fun x y =>
    ⟨x.m11 * y.m11 + x.m12 * y.m21,
     x.m11 * y.m12 + x.m12 * y.m22,
     x.m21 * y.m11 + x.m22 * y.m21,
     x.m21 * y.m12 + x.m22 * y.m22⟩
  mul_assoc := fun x y z => by
    cases x; cases y; cases z
    simp only [Mat2.mk.injEq, Int.mul_add, Int.add_mul, Int.mul_assoc]
    exact ⟨by ac_rfl, by ac_rfl, by ac_rfl, by ac_rfl⟩
  one_mul := fun x => by cases x; simp
  mul_one := fun x => by cases x; simp
  left_distrib := fun x y z => by
    cases x; cases y; cases z
    simp only [Mat2.mk.injEq, Int.mul_add]
    exact ⟨by ac_rfl, by ac_rfl, by ac_rfl, by ac_rfl⟩
  right_distrib := fun x y z => by
    cases x; cases y; cases z
    simp only [Mat2.mk.injEq, Int.add_mul]
    exact ⟨by ac_rfl, by ac_rfl, by ac_rfl, by ac_rfl⟩

/-- Matrix units E_12, E_21 and matrix trace on M_2(Z). -/
def matE12 : Mat2 := ⟨0, 1, 0, 0⟩
def matE21 : Mat2 := ⟨0, 0, 1, 0⟩
def matTrace (x : Mat2) : Int := x.m11 + x.m22

/-- Part 1: Universal Hochschild chain complex laws (b_1 o b_2 = 0, b_2 o b_3 = 0)
    and universal trace characterization of HH_0(A, M) = M / [A, M]. -/
def part1_complex_and_hh0 : Prop :=
  (∀ (A : AssocAlg) (M : Bimodule A) (d : C2 A M), b1 (b2 d) = M.ab.zero) ∧
  (∀ (A : AssocAlg) (M : Bimodule A) (e : C3 A M) (N : AbGrp)
    (f : M.ab.car → A.ab.car → N.car),
    eval1 N f (b2 (b3 e)) = N.zero) ∧
  (∀ (A : AssocAlg) (M : Bimodule A) (N : AbGrp) (phi : M.ab.car → N.car),
    IsAddHom M.ab N phi →
    ((∀ c : C1 A M, phi (b1 c) = N.zero) ↔ IsTrace N phi))

/-- Part 2: Canonical Kaehler 1-form interpretation of HH_1(A, M) and HKR 2-form
    interpretation of HH_2(A, M) for commutative A and symmetric bimodule M. -/
def part2_hh1_hh2_hkr : Prop :=
  ∀ (A : AssocAlg) (M : Bimodule A), A.IsComm → M.IsSym →
    (∀ c : C1 A M, b1 c = M.ab.zero) ∧
    (∀ (N : AbGrp) (omega : M.ab.car → A.ab.car → N.car),
      IsBiAdd N omega →
      ((∀ d : C2 A M, eval1 N omega (b2 d) = N.zero) ↔ IsKahler1Form N omega)) ∧
    (∀ (N : AbGrp) (eta : M.ab.car → A.ab.car → A.ab.car → N.car),
      IsKahler2Form N eta →
      ∀ e : C3 A M, eval2 N eta (b3 e) = N.zero) ∧
    (∀ (m : M.ab.car) (a b : A.ab.car),
      InZ2 (sh2 (A := A) (M := M) m a b) ∧
      ∀ (N : AbGrp) (eta : M.ab.car → A.ab.car → A.ab.car → N.car),
        IsKahler2Form N eta →
        eval2 N eta (sh2 (A := A) (M := M) m a b) = N.add (eta m a b) (eta m a b))

/-- Part 3: Concrete non-degenerate positive witnesses on Z[x, y]/(x^2, y^2)
    (proving HH_1 != 0 and HH_2 != 0 via omega_x and eta_xy) and non-commutative
    negative witness M_2(Z) (b_1 != 0, while trace witnesses HH_0 != 0). -/
def part3_witnesses : Prop :=
  poly2Alg.IsComm ∧
  (regularBimod poly2Alg).IsSym ∧
  IsKahler1Form (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp omegaX ∧
  (b1 (A := poly2Alg) (M := regularBimod poly2Alg) [(1, poly2Alg.one, polyX)] = poly2Alg.ab.zero) ∧
  ¬ InB1 (A := poly2Alg) (M := regularBimod poly2Alg) [(1, poly2Alg.one, polyX)] ∧
  IsKahler2Form (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp etaXY ∧
  InZ2 (sh2 (A := poly2Alg) (M := regularBimod poly2Alg) poly2Alg.one polyX polyY) ∧
  eval2 (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp etaXY
    (sh2 (A := poly2Alg) (M := regularBimod poly2Alg) poly2Alg.one polyX polyY) = (2 : Int) ∧
  ¬ InB2 (A := poly2Alg) (M := regularBimod poly2Alg)
    (sh2 (A := poly2Alg) (M := regularBimod poly2Alg) poly2Alg.one polyX polyY) ∧
  ¬ mat2Alg.IsComm ∧
  (b1 (A := mat2Alg) (M := regularBimod mat2Alg) [(1, matE12, matE21)] ≠ mat2Alg.ab.zero) ∧
  IsTrace (A := mat2Alg) (M := regularBimod mat2Alg) intAbGrp matTrace ∧
  (∀ c : C1 mat2Alg (regularBimod mat2Alg), b1 c ≠ mat2Alg.one)

theorem main : part1_complex_and_hh0 ∧ part2_hh1_hh2_hkr ∧ part3_witnesses := by
  sorry

end OMA.S_mo_176907
