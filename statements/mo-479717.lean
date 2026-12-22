import Mathlib.Logic.Basic

/-
Formalization of MathOverflow 479717 ("Obscure action of derivations on group schemes (SGA 3 Exp III)"):
In SGA 3, Exp. III, Prop. 0.8, let R be a commutative ring with a square-zero ideal J (J^2 = 0),
let X be an R-scheme with an R-morphism P : X x X -> X whose reduction X_J over R/J is a group
scheme with group law P_J, and let L_X be the abelian group of J-valued derivations at the
identity section (the Lie algebra tensored with J). Then on points one has
  P(m · x, m' · x') = (m + Ad(x)(m')) · P(x, x').
The question asks why this does not produce spurious cross-terms m(x') + m'(x) in the abelian
example alpha_p over a characteristic-p ring with J^2 = 0.

We formalize this from first principles (with zero Classical.choice):
(1) Non-abelian SGA 3 Exp. III Prop. 0.8 for GL_n with arbitrary square-zero perturbation:
    Over any commutative ring R with square-zero ideal J, for any n and any multiplication
    P(A, B) = A B + E(A, B) where E(A, B) in M_n(J) depends only on (A mod J, B mod J)
    (so X need not be a group scheme over R, only X_J = GL_n(R/J) is), the left-translation
    action m · A = (I + m) A of M_n(J) on GL_n(R) and adjoint action Ad(A)(m') = A m' A^{-1}
    satisfy:
    - m · A is a group action of (M_n(J), +) on GL_n(R) preserving A mod J;
    - Ad(A)(m') lies in M_n(J), depends only on A mod J, and satisfies Ad(AB) = Ad(A) o Ad(B);
    - P(m · A, m' · B) = (m + Ad(A)(m')) · P(A, B).
(2) Exact resolution of the OP's alpha_p example:
    Over any commutative ring R of characteristic p >= 1 with square-zero ideal J, the
    convolution action of a derivation at the identity (determined by c_m = m(T) in J) on
    alpha_p(R) = {x in R : x^p = 0} is translation m · x = x + c_m (NOT linear multiplication
    x + c_m x). It preserves alpha_p(R) via (x + c_m)^p = x^p + p x^{p-1} c_m = 0, forms a
    group action of (J, +), and satisfies (m · x) + (m' · x') = (m + m') · (x + x') identically.
(3) Explicit refutation of the OP's naive linear-action formula m * x = x + c_m x:
    In the characteristic-2 commutative ring F_2[pi, eps]/(pi^2, eps^2) with J = (pi),
    there exist x, x' in alpha_2(R) and c_m, c_m' in J for which
    (x + c_m x) + (x' + c_m' x') != (x + x') + (c_m + c_m')(x + x').
(4) Necessity of the adjoint term Ad(A) in non-abelian group schemes:
    In GL_2(Z[pi]/(pi^2)) with J = (pi), there exist A, B in GL_2(R) and m, m' in M_2(J)
    such that P(m · A, m' · B) != (m + m') · P(A, B).
-/

namespace OMA.S_mo_479717

/-- A commutative ring with unity. -/
structure CommRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A square-zero ideal J in a commutative ring R (J^2 = 0). -/
structure SqZeroIdeal (R : CommRing) where
  mem : R.Carrier → Prop
  zero_mem : mem R.zero
  add_mem : ∀ {a b}, mem a → mem b → mem (R.add a b)
  neg_mem : ∀ {a}, mem a → mem (R.neg a)
  mul_mem_left : ∀ (r : R.Carrier) {a}, mem a → mem (R.mul r a)
  sq_zero : ∀ {a b}, mem a → mem b → R.mul a b = R.zero

/-- Natural-number power a^k in R. -/
def rpow (R : CommRing) (a : R.Carrier) : Nat → R.Carrier
  | 0 => R.one
  | k + 1 => R.mul a (rpow R a k)

/-- Natural-number multiple k · a in R. -/
def rnsmul (R : CommRing) : Nat → R.Carrier → R.Carrier
  | 0, _ => R.zero
  | k + 1, a => R.add a (rnsmul R k a)

/-- Finite sum over Fin n in R. -/
def sumFin (R : CommRing) : ∀ (n : Nat), (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin R n (fun i => f i.succ))

/-- n x n matrices over R. -/
def Mat (R : CommRing) (n : Nat) : Type :=
  Fin n → Fin n → R.Carrier

/-- Matrix addition. -/
def matAdd {R : CommRing} {n : Nat} (A B : Mat R n) : Mat R n :=
  fun i j => R.add (A i j) (B i j)

/-- Identity matrix I_n. -/
def matId (R : CommRing) (n : Nat) : Mat R n :=
  fun i j => if i = j then R.one else R.zero

/-- Matrix multiplication. -/
def matMul {R : CommRing} {n : Nat} (A B : Mat R n) : Mat R n :=
  fun i j => sumFin R n (fun k => R.mul (A i k) (B k j))

/-- Congruence of matrices modulo J: every entry difference A_{ij} - B_{ij} lies in J. -/
def MatCong {R : CommRing} (J : SqZeroIdeal R) {n : Nat} (A B : Mat R n) : Prop :=
  ∀ i j : Fin n, J.mem (R.add (A i j) (R.neg (B i j)))

/-- Lie algebra M_n(J) of n x n matrices with entries in J. -/
structure LieMat {R : CommRing} (J : SqZeroIdeal R) (n : Nat) where
  mat : Mat R n
  entries_mem : ∀ i j : Fin n, J.mem (mat i j)

/-- Addition in the abelian group M_n(J). -/
def lieAdd {R : CommRing} {J : SqZeroIdeal R} {n : Nat}
    (m₁ m₂ : LieMat J n) : LieMat J n where
  mat := matAdd m₁.mat m₂.mat
  entries_mem := fun i j => J.add_mem (m₁.entries_mem i j) (m₂.entries_mem i j)

/-- Zero element of M_n(J). -/
def lieZero {R : CommRing} (J : SqZeroIdeal R) (n : Nat) : LieMat J n where
  mat := fun _ _ => R.zero
  entries_mem := fun _ _ => J.zero_mem

/-- Invertible n x n matrices GL_n(R) with explicit inverse. -/
structure GLMat (R : CommRing) (n : Nat) where
  mat : Mat R n
  inv : Mat R n
  mul_inv : matMul mat inv = matId R n
  inv_mul : matMul inv mat = matId R n

/-- Left-translation action m · A = (I + m) A of M_n(J) on M_n(R). -/
def lieActMat {R : CommRing} {J : SqZeroIdeal R} {n : Nat}
    (m : LieMat J n) (A : Mat R n) : Mat R n :=
  matAdd A (matMul m.mat A)

/-- Adjoint matrix Ad(A)(m') = A m' A^{-1} in M_n(R). -/
def adMat {R : CommRing} {J : SqZeroIdeal R} {n : Nat}
    (A : GLMat R n) (m : LieMat J n) : Mat R n :=
  matMul (matMul A.mat m.mat) A.inv

/-- An R-point of the finite group scheme alpha_p(R) = {x in R : x^p = 0}. -/
def IsAlphaP (R : CommRing) (p : Nat) (x : R.Carrier) : Prop :=
  rpow R x p = R.zero

/-- A J-valued derivation on R[T]/(T^p) at the identity T |-> 0, determined by c_m = m(T) in J. -/
structure AlphaPDer {R : CommRing} (J : SqZeroIdeal R) where
  valT : R.Carrier
  valT_mem : J.mem valT

/-- Addition of derivations in L_{alpha_p}(R). -/
def alphaPDerAdd {R : CommRing} {J : SqZeroIdeal R}
    (m₁ m₂ : AlphaPDer J) : AlphaPDer J where
  valT := R.add m₁.valT m₂.valT
  valT_mem := J.add_mem m₁.valT_mem m₂.valT_mem

/-- Convolution action of m in L_{alpha_p}(R) on x in alpha_p(R):
    (m · x)(T) = x(T) + m(T)·1 + m(1)·x(T) = x + c_m. -/
def alphaPAct {R : CommRing} {J : SqZeroIdeal R}
    (m : AlphaPDer J) (x : R.Carrier) : R.Carrier :=
  R.add x m.valT

/--
Main theorem for MathOverflow 479717 (SGA 3, Exp. III, Prop. 0.8):
1. For any commutative ring R, square-zero ideal J, dimension n, and perturbed multiplication
   P(A, B) = A B + E(A, B) with E(A, B) in M_n(J) depending only on (A mod J, B mod J):
   (a) m · A = A + m A is an action of (M_n(J), +) on M_n(R) preserving A mod J and GL_n(R);
   (b) Ad(A)(m') = A m' A^{-1} lands in M_n(J), depends only on A mod J, and satisfies
       Ad(A B)(m') = Ad(A)(Ad(B)(m'));
   (c) SGA 3 Exp. III Prop. 0.8 holds: P(m · A, m' · B) = (m + Ad(A)(m')) · P(A, B).
2. For alpha_p over any characteristic-p (p >= 1) ring R with square-zero ideal J:
   the convolution action m · x = x + c_m preserves alpha_p(R), is a group action of
   (L_{alpha_p}(R), +), and satisfies (m · x) + (m' · x') = (m + m') · (x + x').
3. The naive linear-action formula m * x = x + c_m x fails to satisfy
   (m * x) + (m' * x') = (m + m') * (x + x') on alpha_2 over F_2[pi, eps]/(pi^2, eps^2).
4. In GL_2(Z[pi]/(pi^2)) with J = (pi), the adjoint factor Ad(A) is necessary:
   there exist A, B in GL_2(R) and m, m' in M_2(J) with
   matMul (lieActMat m A.mat) (lieActMat m' B.mat) != lieActMat (lieAdd m m') (matMul A.mat B.mat).
-/
theorem main :
    -- (1) Non-abelian SGA 3 Exp. III Prop. 0.8 for GL_n with arbitrary square-zero perturbation P
    (∀ (R : CommRing) (J : SqZeroIdeal R) (n : Nat),
      (∀ (A : Mat R n), lieActMat (lieZero J n) A = A) ∧
      (∀ (m₁ m₂ : LieMat J n) (A : Mat R n),
        lieActMat m₁ (lieActMat m₂ A) = lieActMat (lieAdd m₁ m₂) A) ∧
      (∀ (m : LieMat J n) (A : Mat R n), MatCong J (lieActMat m A) A) ∧
      (∀ (m : LieMat J n) (A : GLMat R n),
        ∃ inv' : Mat R n,
          matMul (lieActMat m A.mat) inv' = matId R n ∧
          matMul inv' (lieActMat m A.mat) = matId R n) ∧
      (∀ (A : GLMat R n) (m : LieMat J n) (i j : Fin n), J.mem (adMat A m i j)) ∧
      (∀ (A B : GLMat R n) (m : LieMat J n),
        MatCong J A.mat B.mat → adMat A m = adMat B m) ∧
      (∀ (A B : GLMat R n) (m : LieMat J n) (AB : GLMat R n),
        AB.mat = matMul A.mat B.mat →
        adMat AB m = matMul (matMul A.mat (adMat B m)) A.inv) ∧
      (∀ (E : Mat R n → Mat R n → LieMat J n)
         (_hE : ∀ A₁ A₂ B₁ B₂, MatCong J A₁ A₂ → MatCong J B₁ B₂ → (E A₁ B₁).mat = (E A₂ B₂).mat)
         (A B : GLMat R n) (m m' : LieMat J n),
        let P : Mat R n → Mat R n → Mat R n := fun X Y => matAdd (matMul X Y) (E X Y).mat
        P (lieActMat m A.mat) (lieActMat m' B.mat) =
          matAdd (P A.mat B.mat) (matMul (matAdd m.mat (adMat A m')) (P A.mat B.mat)))) ∧
    -- (2) Resolution of the OP's alpha_p example over any char-p ring with J^2 = 0
    (∀ (R : CommRing) (J : SqZeroIdeal R) (p : Nat)
       (_hp : p ≥ 1) (_hchar : rnsmul R p R.one = R.zero),
      (∀ (m : AlphaPDer J) (x : R.Carrier), IsAlphaP R p x → IsAlphaP R p (alphaPAct m x)) ∧
      (∀ (m₁ m₂ : AlphaPDer J) (x : R.Carrier),
        alphaPAct m₁ (alphaPAct m₂ x) = alphaPAct (alphaPDerAdd m₁ m₂) x) ∧
      (∀ (m m' : AlphaPDer J) (x x' : R.Carrier),
        R.add (alphaPAct m x) (alphaPAct m' x') = alphaPAct (alphaPDerAdd m m') (R.add x x'))) ∧
    -- (3) Explicit refutation of the naive linear-action formula m * x = x + c_m x on alpha_2
    (∃ (R : CommRing) (J : SqZeroIdeal R) (x x' : R.Carrier) (m m' : AlphaPDer J),
      rnsmul R 2 R.one = R.zero ∧
      IsAlphaP R 2 x ∧ IsAlphaP R 2 x' ∧
      R.add (R.add x (R.mul m.valT x)) (R.add x' (R.mul m'.valT x')) ≠
        R.add (R.add x x') (R.mul (R.add m.valT m'.valT) (R.add x x'))) ∧
    -- (4) Necessity of Ad(A) in non-abelian GL_2 over Z[pi]/(pi^2)
    (∃ (R : CommRing) (J : SqZeroIdeal R) (A B : GLMat R 2) (m m' : LieMat J 2),
      matMul (lieActMat m A.mat) (lieActMat m' B.mat) ≠
        lieActMat (lieAdd m m') (matMul A.mat B.mat)) := by
  sorry

end OMA.S_mo_479717
