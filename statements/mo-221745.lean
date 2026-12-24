import Mathlib.Init

namespace OMA.S_mo_221745

/-- Sum of a list of natural numbers (total degree of a hypergeometric parameter list). -/
def natSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natSum xs

/-- 2-adic valuation v_2(n) of a natural number (0 for n = 0 or odd n). -/
def v2Nat (n : Nat) : Nat :=
  if h : n = 0 ∨ n % 2 = 1 then 0
  else 1 + v2Nat (n / 2)
termination_by n
decreasing_by
  have hne0 : n ≠ 0 := fun h0 => h (Or.inl h0)
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hne0) (by decide)

/-- Odd part of a natural number: n = 2^(v2Nat n) * oddPartNat n for n >= 1. -/
def oddPartNat (n : Nat) : Nat :=
  if h : n = 0 ∨ n % 2 = 1 then n
  else oddPartNat (n / 2)
termination_by n
decreasing_by
  have hne0 : n ≠ 0 := fun h0 => h (Or.inl h0)
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hne0) (by decide)

/-- 2x2 integer matrix (a, b, c, d) representing a lattice action in M_2(Z). -/
abbrev Mat2Z := Int × Int × Int × Int

/-- 2x2 matrix over F_2 represented by 4 booleans (false = 0, true = 1). -/
abbrev Mat2F2 := Bool × Bool × Bool × Bool

def mat2ZId : Mat2Z := (1, 0, 0, 1)

def mat2ZMul (A B : Mat2Z) : Mat2Z :=
  (A.1 * B.1 + A.2.1 * B.2.2.1,
   A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
   A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

def mat2ZTr (A : Mat2Z) : Int := A.1 + A.2.2.2

def mat2ZDet (A : Mat2Z) : Int := A.1 * A.2.2.2 - A.2.1 * A.2.2.1

/-- Reduction of an integer modulo 2 into F_2 = Bool. -/
def redInt2 (x : Int) : Bool := x % 2 != 0

/-- Reduction of a 2x2 integer matrix modulo 2 into M_2(F_2). -/
def redMat2 (A : Mat2Z) : Mat2F2 :=
  (redInt2 A.1, redInt2 A.2.1, redInt2 A.2.2.1, redInt2 A.2.2.2)

def mat2F2Id : Mat2F2 := (true, false, false, true)

def mat2F2Mul (A B : Mat2F2) : Mat2F2 :=
  (xor (A.1 && B.1) (A.2.1 && B.2.2.1),
   xor (A.1 && B.2.1) (A.2.1 && B.2.2.2),
   xor (A.2.2.1 && B.1) (A.2.2.2 && B.2.2.1),
   xor (A.2.2.1 && B.2.1) (A.2.2.2 && B.2.2.2))

def mat2F2Tr (A : Mat2F2) : Bool := xor A.1 A.2.2.2

def mat2F2Det (A : Mat2F2) : Bool := xor (A.1 && A.2.2.2) (A.2.1 && A.2.2.1)

def mat2F2Pow (M : Mat2F2) : Nat → Mat2F2
  | 0 => mat2F2Id
  | k + 1 => mat2F2Mul M (mat2F2Pow M k)

/-- Main theorem for mo-221745 (Residual Representation of a Motive at l = 2):
    Part 1: Unique 2-adic factorization of hypergeometric cyclotomic exponents
            n = 2^(v_2(n)) * odd(n) and degree-balance preservation under mod-2 splitting.
    Part 2: Mod-2 reduction homomorphism M_2(Z) -> M_2(F_2), compatibility with trace
            and determinant, and lattice-independence (conjugation invariance of trace
            and determinant mod 2).
    Part 3: Exact order-6 classification of GL_2(F_2) = S_3 by Frobenius trace parity:
            tr(M) = 0 implies M^2 = I; tr(M) = 1 implies M != I and M^3 = I; always M^6 = I.
    Part 4: Concrete mod-2 residual image criterion for any representation G -> GL_2(F_2):
            all Frobenius traces even implies an abelian 2-torsion image, while any odd
            Frobenius trace forces a non-trivial element of exact order 3 in the image. -/
theorem main :
    ((∀ n : Nat, 1 ≤ n →
        2 ^ v2Nat n * oddPartNat n = n ∧
        oddPartNat n % 2 = 1 ∧
        ∀ v m : Nat, 2 ^ v * m = n → m % 2 = 1 → v = v2Nat n ∧ m = oddPartNat n) ∧
     (∀ as bs : List Nat,
        (∀ a ∈ as, 1 ≤ a) → (∀ b ∈ bs, 1 ≤ b) →
        natSum as = natSum bs →
        natSum (as.map (fun a => 2 ^ v2Nat a * oddPartNat a)) =
        natSum (bs.map (fun b => 2 ^ v2Nat b * oddPartNat b)))) ∧
    ((redMat2 mat2ZId = mat2F2Id) ∧
     (∀ A B : Mat2Z, redMat2 (mat2ZMul A B) = mat2F2Mul (redMat2 A) (redMat2 B)) ∧
     (∀ A : Mat2Z, mat2F2Tr (redMat2 A) = redInt2 (mat2ZTr A) ∧
                   mat2F2Det (redMat2 A) = redInt2 (mat2ZDet A)) ∧
     (∀ P Q A : Mat2F2, mat2F2Mul P Q = mat2F2Id →
        mat2F2Tr (mat2F2Mul (mat2F2Mul P A) Q) = mat2F2Tr A ∧
        mat2F2Det (mat2F2Mul (mat2F2Mul P A) Q) = mat2F2Det A)) ∧
    (∀ M : Mat2F2, mat2F2Det M = true →
      (mat2F2Tr M = false → mat2F2Mul M M = mat2F2Id) ∧
      (mat2F2Tr M = true → M ≠ mat2F2Id ∧ mat2F2Pow M 3 = mat2F2Id) ∧
      mat2F2Pow M 6 = mat2F2Id) ∧
    (∀ (G : Type) (mulG : G → G → G) (rhoBar : G → Mat2F2),
      (∀ g h : G, rhoBar (mulG g h) = mat2F2Mul (rhoBar g) (rhoBar h)) →
      (∀ g : G, mat2F2Det (rhoBar g) = true) →
      ((∀ g : G, mat2F2Tr (rhoBar g) = false) →
        (∀ g : G, mat2F2Mul (rhoBar g) (rhoBar g) = mat2F2Id) ∧
        (∀ g h : G, mat2F2Mul (rhoBar g) (rhoBar h) = mat2F2Mul (rhoBar h) (rhoBar g))) ∧
      (∀ g : G, mat2F2Tr (rhoBar g) = true →
        rhoBar g ≠ mat2F2Id ∧ mat2F2Pow (rhoBar g) 3 = mat2F2Id)) := by
  sorry

end OMA.S_mo_221745
