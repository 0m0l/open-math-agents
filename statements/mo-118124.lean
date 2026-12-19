import Mathlib.Logic.Basic

namespace OMA.S_mo_118124

-- ============================================================================
-- 1. Sign 2-Cocycles and Doi-Takeuchi Twists of Bigraded Algebras / Coalgebras
-- ============================================================================

/-- Abelian group of exponent 2 (such as `(Z/2Z)^n`), written additively. -/
structure Elem2Grp (G : Type) where
  zero : G
  add : G → G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_self : ∀ a, add a a = zero

/-- Sign-valued normalized 2-cocycle `sigma : G x G -> {+1, -1}` on an `Elem2Grp G`. -/
structure SignCocycle {G : Type} (grp : Elem2Grp G) where
  val : G → G → Int
  is_sign : ∀ g h, val g h = 1 ∨ val g h = -1
  norm_left : ∀ g, val grp.zero g = 1
  norm_right : ∀ g, val g grp.zero = 1
  cocycle : ∀ g h k, val g h * val (grp.add g h) k = val h k * val g (grp.add h k)

/-- Alternating bicharacter `beta_sigma(g, h) = sigma(g, h) * sigma(h, g) in {+1, -1}`. -/
def altBichar {G : Type} {grp : Elem2Grp G} (σ : SignCocycle grp) (g h : G) : Int :=
  σ.val g h * σ.val h g

/-- Homogeneous bigraded commutative `Z`-algebra with grading in `G x G`:
    multiplication on homogeneous elements of degrees `(l1, r1)` and `(l2, r2)`
    lands in degree `(l1 + l2, r1 + r2)`. -/
structure BigradedCommAlg {G : Type} (grp : Elem2Grp G) where
  carrier : G → G → Type
  smul : ∀ {l r}, Int → carrier l r → carrier l r
  one : carrier grp.zero grp.zero
  mul : ∀ {l1 r1 l2 r2}, carrier l1 r1 → carrier l2 r2 → carrier (grp.add l1 l2) (grp.add r1 r2)
  smul_one : ∀ {l r} (x : carrier l r), smul 1 x = x
  smul_mul_assoc : ∀ {l r} (a b : Int) (x : carrier l r), smul a (smul b x) = smul (a * b) x
  mul_smul_left : ∀ {l1 r1 l2 r2} (a : Int) (x : carrier l1 r1) (y : carrier l2 r2),
    mul (smul a x) y = smul a (mul x y)
  mul_smul_right : ∀ {l1 r1 l2 r2} (a : Int) (x : carrier l1 r1) (y : carrier l2 r2),
    mul x (smul a y) = smul a (mul x y)
  one_mul : ∀ {l r} (x : carrier l r),
    mul one x = Eq.rec (Eq.rec x (grp.zero_add r).symm) (grp.zero_add l).symm
  mul_one : ∀ {l r} (x : carrier l r),
    mul x one = Eq.rec (Eq.rec x ((grp.add_comm r grp.zero).trans (grp.zero_add r)).symm)
                       ((grp.add_comm l grp.zero).trans (grp.zero_add l)).symm
  mul_assoc : ∀ {l1 r1 l2 r2 l3 r3} (x : carrier l1 r1) (y : carrier l2 r2) (z : carrier l3 r3),
    mul (mul x y) z =
      Eq.rec (Eq.rec (mul x (mul y z)) (grp.add_assoc r1 r2 r3).symm) (grp.add_assoc l1 l2 l3).symm
  mul_comm : ∀ {l1 r1 l2 r2} (x : carrier l1 r1) (y : carrier l2 r2),
    mul x y = Eq.rec (Eq.rec (mul y x) (grp.add_comm r2 r1)) (grp.add_comm l2 l1)

/-- Doi-Takeuchi 2-cocycle twisted product on homogeneous elements of a bigraded algebra:
    `x *_sigma y = sigma(l1, l2) * sigma(r1, r2) * (x * y)`. -/
def doiTakeuchiMul {G : Type} {grp : Elem2Grp G} (A : BigradedCommAlg grp)
    (σ : SignCocycle grp) {l1 r1 l2 r2 : G}
    (x : A.carrier l1 r1) (y : A.carrier l2 r2) :
    A.carrier (grp.add l1 l2) (grp.add r1 r2) :=
  A.smul (σ.val l1 l2 * σ.val r1 r2) (A.mul x y)

/-- Comultiplication termwise compatibility factor: in `Delta(x) *_sigma Delta(y)` for
    matrix-type comultiplication `Delta(u_{l, r}) = sum_k u_{l, k} (x) u_{k, r}`,
    the middle cocycle factors `sigma(k1, k2) * sigma(k1, k2)` cancel identically. -/
def comulTwistFactor {G : Type} {grp : Elem2Grp G} (σ : SignCocycle grp)
    (l1 l2 k1 k2 r1 r2 : G) : Int :=
  (σ.val l1 l2 * σ.val k1 k2) * (σ.val k1 k2 * σ.val r1 r2)

-- ============================================================================
-- 2. Integer Matrix Algebra `M_n(Z)` and Zakrzewski's `2 x 2` Model for `SL_{-1}(2)`
-- ============================================================================

/-- Finite integer sum `sum_{k < n} f k`. -/
def intSumAux : (k n : Nat) → k ≤ n → (Fin n → Int) → Int
  | 0, _, _, _ => 0
  | k + 1, n, h, f => intSumAux k n (Nat.le_of_succ_le h) f + f ⟨k, h⟩

/-- Finite integer sum `sum_{i : Fin n} f i`. -/
def intSum {n : Nat} (f : Fin n → Int) : Int :=
  intSumAux n n (Nat.le_refl n) f

/-- `n x n` integer matrix type. -/
def Mat (n : Nat) : Type :=
  Fin n → Fin n → Int

/-- Zero `n x n` integer matrix. -/
def matZero (n : Nat) : Mat n :=
  fun _ _ => 0

/-- Identity `n x n` integer matrix. -/
def matId (n : Nat) : Mat n :=
  fun i j => if i = j then 1 else 0

/-- Addition of `n x n` integer matrices. -/
def matAdd {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => A i j + B i j

/-- Negation of an `n x n` integer matrix. -/
def matNeg {n : Nat} (A : Mat n) : Mat n :=
  fun i j => - A i j

/-- Scalar multiplication of an `n x n` integer matrix by `c : Int`. -/
def matSmul {n : Nat} (c : Int) (A : Mat n) : Mat n :=
  fun i j => c * A i j

/-- Multiplication of `n x n` integer matrices. -/
def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => intSum (fun k : Fin n => A i k * B k j)

/-- Zakrzewski `2 x 2` matrix model diagonal sign matrix `E_A = diag(1, -1)`. -/
def zakEA : Mat 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 1 => -1
  | _, _ => 0

/-- Zakrzewski `2 x 2` matrix model skew matrix `E_B = [[0, 1], [-1, 0]]`. -/
def zakEB : Mat 2 := fun i j =>
  match i.val, j.val with
  | 0, 1 => 1
  | 1, 0 => -1
  | _, _ => 0

/-- Zakrzewski `2 x 2` matrix model for `SL_{-1}(2)` evaluated at classical `(a, b, c, d)`:
    `A = a E_A`, `B = b E_B`, `C = c E_B`, `D = d E_A`. -/
def zakModel (a b c d : Int) : Mat 2 × Mat 2 × Mat 2 × Mat 2 :=
  (matSmul a zakEA, matSmul b zakEB, matSmul c zakEB, matSmul d zakEA)

-- ============================================================================
-- 3. Banica-Bichon `4 x 4` Matrix Model for `O_{-1}(3)` / `SO_{-1}(3)`
-- ============================================================================

/-- Left quaternion multiplication matrices `J_0, J_1, J_2 in M_4(Z)` (for `i, j, k` on `H = Z^4`). -/
def quatL (idx : Fin 3) : Mat 4 := fun r c =>
  match idx.val, r.val, c.val with
  | 0, 0, 1 => -1 | 0, 1, 0 => 1  | 0, 2, 3 => -1 | 0, 3, 2 => 1
  | 1, 0, 2 => -1 | 1, 1, 3 => 1  | 1, 2, 0 => 1  | 1, 3, 1 => -1
  | 2, 0, 3 => -1 | 2, 1, 2 => -1 | 2, 2, 1 => 1  | 2, 3, 0 => 1
  | _, _, _ => 0

/-- Right quaternion multiplication matrices `R_0, R_1, R_2 in M_4(Z)` (for `i, j, k` on `H = Z^4`). -/
def quatR (idx : Fin 3) : Mat 4 := fun r c =>
  match idx.val, r.val, c.val with
  | 0, 0, 1 => -1 | 0, 1, 0 => 1  | 0, 2, 3 => 1  | 0, 3, 2 => -1
  | 1, 0, 2 => -1 | 1, 1, 3 => -1 | 1, 2, 0 => 1  | 1, 3, 1 => 1
  | 2, 0, 3 => -1 | 2, 1, 2 => 1  | 2, 2, 1 => -1 | 2, 3, 0 => 1
  | _, _, _ => 0

/-- Banica-Bichon `4 x 4` matrix model generators for `O_{-1}(3)` / `SO_{-1}(3)`:
    given classical `g : Mat 3`, `U_{ij}(g) = g_{ij} * (J_i * R_j) in M_4(Z)`. -/
def banicaBichonGen (g : Mat 3) (i j : Fin 3) : Mat 4 :=
  matSmul (g i j) (matMul (quatL i) (quatR j))

/-- Classical orthogonality predicate `g * g^T = I_n` and `g^T * g = I_n` on `Mat n`. -/
def IsClassicalOrth {n : Nat} (g : Mat n) : Prop :=
  (∀ i j : Fin n, intSum (fun k : Fin n => g i k * g j k) = if i = j then 1 else 0) ∧
  (∀ i j : Fin n, intSum (fun k : Fin n => g k i * g k j) = if i = j then 1 else 0)

-- ============================================================================
-- 4. Universal Higher-Dimensional `O_{-1}(n)` Cocycle Twist & Matrix Model (All `n >= 2`)
-- ============================================================================

/-- Elementary abelian 2-group `(Z/2Z)^n` represented as `Fin n -> Bool` under XOR. -/
def BoolVec (n : Nat) : Type :=
  Fin n → Bool

/-- XOR addition on `BoolVec n`. -/
def boolVecAdd {n : Nat} (u v : BoolVec n) : BoolVec n :=
  fun i => xor (u i) (v i)

/-- Standard basis vector `e_i` in `BoolVec n`. -/
def boolBasis {n : Nat} (i : Fin n) : BoolVec n :=
  fun k => decide (k = i)

/-- `Elem2Grp` structure on `BoolVec n`. -/
def boolVecGrp (n : Nat) : Elem2Grp (BoolVec n) where
  zero := fun _ => false
  add := boolVecAdd
  add_assoc := fun a b c => funext (fun i => by dsimp only [boolVecAdd]; cases a i <;> cases b i <;> cases c i <;> rfl)
  zero_add := fun a => funext (fun i => by dsimp only [boolVecAdd]; cases a i <;> rfl)
  add_comm := fun a b => funext (fun i => by dsimp only [boolVecAdd]; cases a i <;> cases b i <;> rfl)
  add_self := fun a => funext (fun i => by dsimp only [boolVecAdd]; cases a i <;> rfl)

/-- Finite XOR sum `xor_{k < m} f k`. -/
def boolXorAux : (k m : Nat) → k ≤ m → (Fin m → Bool) → Bool
  | 0, _, _, _ => false
  | k + 1, m, h, f => xor (boolXorAux k m (Nat.le_of_succ_le h) f) (f ⟨k, h⟩)

/-- Finite XOR sum `xor_{i : Fin m} f i`. -/
def boolXorSum {m : Nat} (f : Fin m → Bool) : Bool :=
  boolXorAux m m (Nat.le_refl m) f

/-- Strictly upper-triangular `F_2`-bilinear form `c_n(u, v) = xor_{i < j} (u_i && v_j)` on `(Z/2Z)^n`. -/
def upperForm (n : Nat) (u v : BoolVec n) : Bool :=
  boolXorSum (fun i : Fin n => boolXorSum (fun j : Fin n => decide (i.val < j.val) && u i && v j))

/-- Sign function `sigma_n(u, v) = (-1)^(upperForm n u v) in {+1, -1}`. -/
def upperSign (n : Nat) (u v : BoolVec n) : Int :=
  if upperForm n u v then -1 else 1

/-- Endomorphism of the free `Z`-module `Z[(Z/2Z)^n]` (dimension `2^n`), acting on `BoolVec n -> Int`. -/
def RegEnd (n : Nat) : Type :=
  (BoolVec n → Int) → (BoolVec n → Int)

/-- Composition of endomorphisms in `RegEnd n`. -/
def regComp {n : Nat} (T S : RegEnd n) : RegEnd n :=
  fun f => T (S f)

/-- Identity endomorphism in `RegEnd n`. -/
def regId (n : Nat) : RegEnd n :=
  fun f => f

/-- Scalar multiplication on `RegEnd n`. -/
def regSmul {n : Nat} (c : Int) (T : RegEnd n) : RegEnd n :=
  fun f x => c * T f x

/-- Negation on `RegEnd n`. -/
def regNeg {n : Nat} (T : RegEnd n) : RegEnd n :=
  fun f x => - T f x

/-- Finite sum of endomorphisms in `RegEnd n`. -/
def regSum {n m : Nat} (F : Fin m → RegEnd n) : RegEnd n :=
  fun f x => intSum (fun k : Fin m => F k f x)

/-- Left `sigma_n`-twisted regular representation `L_{sigma_n}(g)` on `Z[(Z/2Z)^n]`:
    `(L(g) f)(x) = sigma_n(g, x) * f(g + x)`. -/
def leftTwistedReg (n : Nat) (g : BoolVec n) : RegEnd n :=
  fun f x => upperSign n g x * f (boolVecAdd g x)

/-- Right `sigma_n`-twisted regular representation `R_{sigma_n}(h)` on `Z[(Z/2Z)^n]`:
    `(R(h) f)(x) = sigma_n(x, h) * f(x + h)`. -/
def rightTwistedReg (n : Nat) (h : BoolVec n) : RegEnd n :=
  fun f x => upperSign n x h * f (boolVecAdd x h)

/-- Universal `2^n x 2^n` matrix model for `O_{-1}(n)` evaluated at a classical matrix `g : Mat n`:
    `U_{ij}(g) = g_{ij} * (L_{sigma_n}(e_i) o R_{sigma_n}(e_j))` in `End_Z(Z[(Z/2Z)^n])`. -/
def univOminus1Gen {n : Nat} (g : Mat n) (i j : Fin n) : RegEnd n :=
  regSmul (g i j) (regComp (leftTwistedReg n (boolBasis i)) (rightTwistedReg n (boolBasis j)))

-- ============================================================================
-- 5. Main Theorem for MO 118124
-- ============================================================================

/-- Main Theorem for MO 118124 (Matrix Models and 2-Cocycle Twists for `q = -1` Quantum Groups):
    1. General Doi-Takeuchi 2-cocycle twist theorem: for any `Elem2Grp G`, any sign 2-cocycle
       `sigma`, and any `G x G`-bigraded commutative algebra `A`, the twisted product `*_sigma`
       is associative, unital, compatible with matrix-type comultiplication (`comulTwistFactor`),
       and satisfies the alternating-bicharacter commutation law `x *_sigma y = beta(l1,l2)*beta(r1,r2)*(y *_sigma x)`.
    2. Zakrzewski's `2 x 2` matrix model for `SL_{-1}(2)`: for all `a, b, c, d : Int`, the
       `2 x 2` matrices `(A, B, C, D) = zakModel a b c d` satisfy all six `q = -1` Manin-Woronowicz
       relations, preserve the quantum determinant `A*D + B*C = (a*d - b*c) * I_2`, and the four
       basis matrices `{I_2, E_A, E_B, E_A * E_B}` are `Z`-linearly independent in `M_2(Z)`.
    3. Banica-Bichon's `4 x 4` matrix model for `O_{-1}(3)` / `SO_{-1}(3)`: for any `g : Mat 3`,
       the `4 x 4` matrices `U_{ij}(g) = g_{ij} (J_i R_j)` satisfy all `O_{-1}(3)` `q = -1`
       commutation relations, preserve orthogonality (`IsClassicalOrth g -> U U^T = U^T U = I_3 (x) I_4`),
       and all nine matrices `{J_i R_j}` are `Z`-linearly independent in `M_4(Z)`.
    4. Universal higher-dimensional cocycle twist & `2^n x 2^n` matrix model for `O_{-1}(n)`
       (all `n >= 2`): `upperSign n` is a normalized 2-cocycle on `(Z/2Z)^n` with alternating
       bicharacter `beta_n(e_i, e_j) = if i = j then 1 else -1`; `leftTwistedReg` and `rightTwistedReg`
       are commuting projective representations; and for every `g : Mat n`, `U_{ij}(g) = univOminus1Gen g i j`
       satisfies all `O_{-1}(n)` `q = -1` commutation relations, preserves orthogonality for every
       `g` with `IsClassicalOrth g`, and has non-vanishing generators `L(e_i) o R(e_j) != 0`. -/
theorem main :
    -- Part 1: General Doi-Takeuchi 2-cocycle twist theory
    (∀ (G : Type) (grp : Elem2Grp G) (σ : SignCocycle grp) (A : BigradedCommAlg grp),
      (∀ {l1 r1 l2 r2 l3 r3} (x : A.carrier l1 r1) (y : A.carrier l2 r2) (z : A.carrier l3 r3),
        doiTakeuchiMul A σ (doiTakeuchiMul A σ x y) z =
          Eq.rec (Eq.rec (doiTakeuchiMul A σ x (doiTakeuchiMul A σ y z))
            (grp.add_assoc r1 r2 r3).symm) (grp.add_assoc l1 l2 l3).symm) ∧
      (∀ {l r} (x : A.carrier l r),
        doiTakeuchiMul A σ A.one x =
          Eq.rec (Eq.rec x (grp.zero_add r).symm) (grp.zero_add l).symm ∧
        doiTakeuchiMul A σ x A.one =
          Eq.rec (Eq.rec x ((grp.add_comm r grp.zero).trans (grp.zero_add r)).symm)
                 ((grp.add_comm l grp.zero).trans (grp.zero_add l)).symm) ∧
      (∀ l1 l2 k1 k2 r1 r2,
        comulTwistFactor σ l1 l2 k1 k2 r1 r2 = σ.val l1 l2 * σ.val r1 r2) ∧
      (∀ {l1 r1 l2 r2} (x : A.carrier l1 r1) (y : A.carrier l2 r2),
        doiTakeuchiMul A σ x y =
          Eq.rec (Eq.rec (A.smul (altBichar σ l1 l2 * altBichar σ r1 r2) (doiTakeuchiMul A σ y x))
            (grp.add_comm r2 r1)) (grp.add_comm l2 l1))) ∧
    -- Part 2: Zakrzewski's 2 x 2 matrix model for SL_{-1}(2)
    ((∀ a b c d : Int,
        let (A, B, C, D) := zakModel a b c d
        matMul A B = matNeg (matMul B A) ∧
        matMul A C = matNeg (matMul C A) ∧
        matMul B D = matNeg (matMul D B) ∧
        matMul C D = matNeg (matMul D C) ∧
        matMul B C = matMul C B ∧
        matMul A D = matMul D A ∧
        matAdd (matMul A D) (matMul B C) = matSmul (a * d - b * c) (matId 2)) ∧
      (∀ c0 c1 c2 c3 : Int,
        matAdd (matAdd (matSmul c0 (matId 2)) (matSmul c1 zakEA))
               (matAdd (matSmul c2 zakEB) (matSmul c3 (matMul zakEA zakEB))) = matZero 2 →
        c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0)) ∧
    -- Part 3: Banica-Bichon's 4 x 4 matrix model for O_{-1}(3) / SO_{-1}(3)
    ((∀ (g : Mat 3) (i j k l : Fin 3),
        (i = k → j ≠ l → matMul (banicaBichonGen g i j) (banicaBichonGen g k l) =
          matNeg (matMul (banicaBichonGen g k l) (banicaBichonGen g i j))) ∧
        (i ≠ k → j = l → matMul (banicaBichonGen g i j) (banicaBichonGen g k l) =
          matNeg (matMul (banicaBichonGen g k l) (banicaBichonGen g i j))) ∧
        (i ≠ k → j ≠ l → matMul (banicaBichonGen g i j) (banicaBichonGen g k l) =
          matMul (banicaBichonGen g k l) (banicaBichonGen g i j))) ∧
      (∀ (g : Mat 3), IsClassicalOrth g →
        (∀ i j : Fin 3,
          (fun r c => intSum (fun k : Fin 3 => matMul (banicaBichonGen g i k) (banicaBichonGen g j k) r c)) =
            if i = j then matId 4 else matZero 4) ∧
        (∀ i j : Fin 3,
          (fun r c => intSum (fun k : Fin 3 => matMul (banicaBichonGen g k i) (banicaBichonGen g k j) r c)) =
            if i = j then matId 4 else matZero 4)) ∧
      (∀ (c : Fin 3 → Fin 3 → Int),
        (fun r c' => intSum (fun i : Fin 3 => intSum (fun j : Fin 3 =>
          c i j * matMul (quatL i) (quatR j) r c'))) = matZero 4 →
        ∀ i j : Fin 3, c i j = 0)) ∧
    -- Part 4: Universal higher-dimensional cocycle twist & 2^n x 2^n matrix model for O_{-1}(n) (all n >= 2)
    (∀ (n : Nat), 2 ≤ n →
      ∃ σ : SignCocycle (boolVecGrp n),
        (∀ u v, σ.val u v = upperSign n u v) ∧
        (∀ i j : Fin n, altBichar σ (boolBasis i) (boolBasis j) = if i = j then 1 else -1) ∧
        (∀ u v : BoolVec n,
          regComp (leftTwistedReg n u) (leftTwistedReg n v) =
            regSmul (σ.val v u) (leftTwistedReg n (boolVecAdd u v)) ∧
          regComp (rightTwistedReg n u) (rightTwistedReg n v) =
            regSmul (σ.val u v) (rightTwistedReg n (boolVecAdd u v)) ∧
          regComp (leftTwistedReg n u) (rightTwistedReg n v) =
            regComp (rightTwistedReg n v) (leftTwistedReg n u)) ∧
        (∀ (g : Mat n) (i j k l : Fin n),
          (i = k → j ≠ l → regComp (univOminus1Gen g i j) (univOminus1Gen g k l) =
            regNeg (regComp (univOminus1Gen g k l) (univOminus1Gen g i j))) ∧
          (i ≠ k → j = l → regComp (univOminus1Gen g i j) (univOminus1Gen g k l) =
            regNeg (regComp (univOminus1Gen g k l) (univOminus1Gen g i j))) ∧
          (i ≠ k → j ≠ l → regComp (univOminus1Gen g i j) (univOminus1Gen g k l) =
            regComp (univOminus1Gen g k l) (univOminus1Gen g i j))) ∧
        (∀ (g : Mat n), IsClassicalOrth g →
          (∀ i j : Fin n,
            regSum (fun k : Fin n => regComp (univOminus1Gen g i k) (univOminus1Gen g j k)) =
              if i = j then regId n else regSmul 0 (regId n)) ∧
          (∀ i j : Fin n,
            regSum (fun k : Fin n => regComp (univOminus1Gen g k i) (univOminus1Gen g k j)) =
              if i = j then regId n else regSmul 0 (regId n))) ∧
        (∀ i j : Fin n,
          regComp (leftTwistedReg n (boolBasis i)) (rightTwistedReg n (boolBasis j)) ≠
            regSmul 0 (regId n))) := by
  sorry

end OMA.S_mo_118124
