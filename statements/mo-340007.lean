import Mathlib.Logic.Basic

namespace OMA.S_mo_340007

/-- Elementary primality predicate for natural numbers. -/
def IsPrimeNat (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- 2x2 integer matrix [[a, b], [c, d]]. -/
structure Mat2Z where
  a : Int
  b : Int
  c : Int
  d : Int

/-- Matrix multiplication in M_2(Z). -/
def matMul (M N : Mat2Z) : Mat2Z :=
  { a := M.a * N.a + M.b * N.c
    b := M.a * N.b + M.b * N.d
    c := M.c * N.a + M.d * N.c
    d := M.c * N.b + M.d * N.d }

/-- Determinant of a 2x2 integer matrix. -/
def matDet (M : Mat2Z) : Int := M.a * M.d - M.b * M.c

/-- Trace of a 2x2 integer matrix. -/
def matTrace (M : Mat2Z) : Int := M.a + M.d

/-- Characteristic discriminant tr(M)^2 - 4 det(M). -/
def matDisc (M : Mat2Z) : Int := matTrace M * matTrace M - 4 * matDet M

/-- Elements of SL_2(Z): 2x2 integer matrices of determinant 1. -/
structure SL2Z where
  mat : Mat2Z
  det_eq_one : matDet mat = 1

/-- Matrix inverse in SL_2(Z). -/
def SL2Z.invMat (g : SL2Z) : Mat2Z :=
  { a := g.mat.d, b := -g.mat.b, c := -g.mat.c, d := g.mat.a }

/-- Primitivity of a 2x2 integer matrix: no integer k > 1 divides all four entries. -/
def IsPrimitive (M : Mat2Z) : Prop :=
  ∀ k : Nat, k > 0 →
    ((k : Int) ∣ M.a) → ((k : Int) ∣ M.b) → ((k : Int) ∣ M.c) → ((k : Int) ∣ M.d) → k = 1

/-- The set M_n^* of primitive 2x2 integer matrices of determinant n. -/
def IsPrimDet (n : Nat) (M : Mat2Z) : Prop :=
  matDet M = (n : Int) ∧ IsPrimitive M

/-- Upper-triangular Hermite normal form representative in M_n^*. -/
def IsHNF (n : Nat) (M : Mat2Z) : Prop :=
  IsPrimDet n M ∧ M.c = 0 ∧ M.a > 0 ∧ M.d > 0 ∧ 0 ≤ M.b ∧ M.b < M.d

/-- Left SL_2(Z)-orbit equivalence on M_2(Z). -/
def SL2ZEquiv (M N : Mat2Z) : Prop :=
  ∃ g : SL2Z, matMul g.mat M = N

/-- An abstract abelian group (modeling ideal class groups Cl(O_D)). -/
structure AbGroup where
  G : Type
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ x y z : G, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : G, mul one x = x
  inv_mul : ∀ x : G, mul (inv x) x = one
  mul_comm : ∀ x y : G, mul x y = mul y x

/-- Carrier of the generalized dihedral group Dih(C) = C ⋊ (Z/2Z). -/
abbrev GenDih (C : AbGroup) := C.G × Bool

/-- Identity element of Dih(C). -/
def gdOne (C : AbGroup) : GenDih C := (C.one, false)

/-- Group multiplication in Dih(C) = C ⋊ (Z/2Z) where conjugation acts by inversion. -/
def gdMul (C : AbGroup) (x y : GenDih C) : GenDih C :=
  (C.mul x.1 (if x.2 then C.inv y.1 else y.1), xor x.2 y.2)

/-- Group inverse in Dih(C). -/
def gdInv (C : AbGroup) (x : GenDih C) : GenDih C :=
  (if x.2 then x.1 else C.inv x.1, x.2)

/-- Group commutator [x, y] = x y x^{-1} y^{-1} in Dih(C). -/
def gdComm (C : AbGroup) (x y : GenDih C) : GenDih C :=
  gdMul C (gdMul C x y) (gdMul C (gdInv C x) (gdInv C y))

/-- Classical modular polynomial Phi_2(X, Y) in Z[X, Y]. -/
def phi2 (X Y : Int) : Int :=
  X * X * X + Y * Y * Y - X * X * Y * Y +
    1488 * (X * X * Y + X * Y * Y) -
    162000 * (X * X + Y * Y) +
    40773375 * (X * Y) +
    8748000000 * (X + Y) -
    157464000000000

/-- Main theorem for mo-340007 (What is the Galois group of the modular equation Phi_n(X, X)?):
    (1) Exact SL_2(Z)\M_n^* orbit classification (Hermite Normal Form) and prime degree:
        for every n >= 1, every primitive matrix M in M_n^* is SL_2(Z)-equivalent to a
        unique HNF representative [[a, b], [0, d]]; for every prime p, the HNF
        representatives of SL_2(Z)\M_p^* are in explicit bijection with Fin (p + 1).
    (2) Fixed-point CM discriminant invariance and classification:
        for all g in SL_2(Z) and M in M_2(Z), the characteristic discriminant
        Delta(M) = tr(M)^2 - 4 det(M) is SL_2(Z)-conjugation invariant, satisfies
        Delta(M) mod 4 in {0, 1}, and for det(M) = n we have Delta(M) < 0 iff
        tr(M)^2 < 4n, with exact CM discriminants {-8, -7, -4} for n = 2,
        {-12, -11, -8, -3} for n = 3, and {-20, -19, -16, -11, -4} for n = 5.
    (3) Generalized dihedral Galois structure and metabelianity:
        for every abelian group C (modeling Cl(O_D)), Dih(C) = C ⋊ (Z/2Z) is a group
        whose commutators all lie in the abelian index-2 subgroup C x {false}, so every
        finite direct product (and hence any subgroup, modeling the Galois group of a
        compositum of ring class fields) is metabelian (derived length <= 2).
    (4) Explicit diagonal modular polynomials and splitting behavior:
        (a) Phi_2(X, X) = -(X - 1728)(X + 3375)^2(X - 8000) splits completely over Z
            (trivial Galois group over Q);
        (b) the ring class polynomial factor H_{-20}(X) = X^2 - 1264000 X - 681472000
            of Phi_5(X, X) has no rational root (Galois group Z/2Z over Q). -/
theorem main :
    (∀ n : Nat, n ≥ 1 →
      (∀ M : Mat2Z, IsPrimDet n M → ∃ H : Mat2Z, IsHNF n H ∧ SL2ZEquiv M H) ∧
      (∀ H1 H2 : Mat2Z, IsHNF n H1 → IsHNF n H2 → SL2ZEquiv H1 H2 → H1 = H2)) ∧
    (∀ p : Nat, IsPrimeNat p →
      ∃ f : Fin (p + 1) → Mat2Z,
        (∀ i : Fin (p + 1), IsHNF p (f i)) ∧
        (∀ i j : Fin (p + 1), f i = f j → i = j) ∧
        (∀ H : Mat2Z, IsHNF p H → ∃ i : Fin (p + 1), f i = H)) ∧
    ((∀ (g : SL2Z) (M : Mat2Z),
        matDisc (matMul (matMul g.mat M) g.invMat) = matDisc M) ∧
     (∀ M : Mat2Z, matDisc M % 4 = 0 ∨ matDisc M % 4 = 1) ∧
     (∀ (n : Nat) (M : Mat2Z), matDet M = (n : Int) →
        (matDisc M < 0 ↔ matTrace M * matTrace M < 4 * (n : Int))) ∧
     (∀ M : Mat2Z, matDet M = 2 → matDisc M < 0 →
        matDisc M = -8 ∨ matDisc M = -7 ∨ matDisc M = -4) ∧
     (∀ M : Mat2Z, matDet M = 3 → matDisc M < 0 →
        matDisc M = -12 ∨ matDisc M = -11 ∨ matDisc M = -8 ∨ matDisc M = -3) ∧
     (∀ M : Mat2Z, matDet M = 5 → matDisc M < 0 →
        matDisc M = -20 ∨ matDisc M = -19 ∨ matDisc M = -16 ∨
        matDisc M = -11 ∨ matDisc M = -4)) ∧
    ((∀ C : AbGroup,
        (∀ x y z : GenDih C, gdMul C (gdMul C x y) z = gdMul C x (gdMul C y z)) ∧
        (∀ x : GenDih C, gdMul C (gdOne C) x = x) ∧
        (∀ x : GenDih C, gdMul C (gdInv C x) x = gdOne C) ∧
        (∀ x y : GenDih C, (gdComm C x y).2 = false)) ∧
     (∀ (k : Nat) (Cs : Fin k → AbGroup)
        (x1 x2 x3 x4 : ∀ i : Fin k, GenDih (Cs i)) (i : Fin k),
        gdComm (Cs i) (gdComm (Cs i) (x1 i) (x2 i)) (gdComm (Cs i) (x3 i) (x4 i)) =
          gdOne (Cs i))) ∧
    ((∀ x : Int, phi2 x x = -((x - 1728) * (x + 3375) * (x + 3375) * (x - 8000))) ∧
     (∀ p q : Int, q ≠ 0 → p * p - 1264000 * p * q - 681472000 * q * q ≠ 0)) := by
  sorry

end OMA.S_mo_340007
