import Mathlib.Init

namespace OMA.S_mo_241628

/-- A supercommutative ring A = A_0 ⊕ A_1 with explicit even (E0) and odd (E1) parts. -/
structure SuperCommRing where
  E0 : Type
  E1 : Type
  zero0 : E0
  one0 : E0
  add0 : E0 → E0 → E0
  neg0 : E0 → E0
  zero1 : E1
  add1 : E1 → E1 → E1
  neg1 : E1 → E1
  mul00 : E0 → E0 → E0
  mul01 : E0 → E1 → E1
  mul10 : E1 → E0 → E1
  mul11 : E1 → E1 → E0
  add0_assoc : ∀ a b c, add0 (add0 a b) c = add0 a (add0 b c)
  add0_comm : ∀ a b, add0 a b = add0 b a
  zero0_add : ∀ a, add0 zero0 a = a
  add0_left_neg : ∀ a, add0 (neg0 a) a = zero0
  add1_assoc : ∀ x y z, add1 (add1 x y) z = add1 x (add1 y z)
  add1_comm : ∀ x y, add1 x y = add1 y x
  zero1_add : ∀ x, add1 zero1 x = x
  add1_left_neg : ∀ x, add1 (neg1 x) x = zero1
  mul00_assoc : ∀ a b c, mul00 (mul00 a b) c = mul00 a (mul00 b c)
  mul00_comm : ∀ a b, mul00 a b = mul00 b a
  one0_mul00 : ∀ a, mul00 one0 a = a
  mul00_add : ∀ a b c, mul00 a (add0 b c) = add0 (mul00 a b) (mul00 a c)
  mul01_assoc : ∀ a b x, mul01 (mul00 a b) x = mul01 a (mul01 b x)
  one0_mul01 : ∀ x, mul01 one0 x = x
  mul01_add0 : ∀ a b x, mul01 (add0 a b) x = add1 (mul01 a x) (mul01 b x)
  mul01_add1 : ∀ a x y, mul01 a (add1 x y) = add1 (mul01 a x) (mul01 a y)
  mul10_eq : ∀ x a, mul10 x a = mul01 a x
  mul11_anticomm : ∀ x y, mul11 x y = neg0 (mul11 y x)
  mul11_add_left : ∀ x y z, mul11 (add1 x y) z = add0 (mul11 x z) (mul11 y z)
  mul11_add_right : ∀ x y z, mul11 x (add1 y z) = add0 (mul11 x y) (mul11 x z)
  mul00_mul11 : ∀ a x y, mul00 a (mul11 x y) = mul11 (mul01 a x) y
  mul10_mul11 : ∀ x y z, mul01 (mul11 x y) z = mul10 x (mul11 y z)

def sumFin {α : Type} (z : α) (add : α → α → α) : (n : Nat) → (Fin n → α) → α
  | 0, _ => z
  | n + 1, f => add (sumFin z add n (fun i => f i.castSucc)) (f (Fin.last n))

abbrev Mat0 (R : SuperCommRing) (m n : Nat) := Fin m → Fin n → R.E0
abbrev Mat1 (R : SuperCommRing) (m n : Nat) := Fin m → Fin n → R.E1

def mat1Zero (R : SuperCommRing) (m n : Nat) : Mat1 R m n := fun _ _ => R.zero1

def mat0Id (R : SuperCommRing) (n : Nat) : Mat0 R n n :=
  fun i j => if i = j then R.one0 else R.zero0

def mat0Add (R : SuperCommRing) {m n : Nat} (A B : Mat0 R m n) : Mat0 R m n :=
  fun i j => R.add0 (A i j) (B i j)

def mat0Neg (R : SuperCommRing) {m n : Nat} (A : Mat0 R m n) : Mat0 R m n :=
  fun i j => R.neg0 (A i j)

def mat1Add (R : SuperCommRing) {m n : Nat} (A B : Mat1 R m n) : Mat1 R m n :=
  fun i j => R.add1 (A i j) (B i j)

def mat00Mul (R : SuperCommRing) {m k n : Nat} (A : Mat0 R m k) (B : Mat0 R k n) : Mat0 R m n :=
  fun i j => sumFin R.zero0 R.add0 k (fun t => R.mul00 (A i t) (B t j))

def mat01Mul (R : SuperCommRing) {m k n : Nat} (A : Mat0 R m k) (B : Mat1 R k n) : Mat1 R m n :=
  fun i j => sumFin R.zero1 R.add1 k (fun t => R.mul01 (A i t) (B t j))

def mat10Mul (R : SuperCommRing) {m k n : Nat} (A : Mat1 R m k) (B : Mat0 R k n) : Mat1 R m n :=
  fun i j => sumFin R.zero1 R.add1 k (fun t => R.mul10 (A i t) (B t j))

def mat11Mul (R : SuperCommRing) {m k n : Nat} (A : Mat1 R m k) (B : Mat1 R k n) : Mat0 R m n :=
  fun i j => sumFin R.zero0 R.add0 k (fun t => R.mul11 (A i t) (B t j))

/-- An even (m|n) × (k|l) supermatrix over R: a 4-block matrix [[P, Xi], [Theta, Q]]. -/
structure EvenSuperMat (R : SuperCommRing) (m n k l : Nat) where
  P : Mat0 R m k
  Xi : Mat1 R m l
  Theta : Mat1 R n k
  Q : Mat0 R n l

def smatId (R : SuperCommRing) (k l : Nat) : EvenSuperMat R k l k l where
  P := mat0Id R k
  Xi := mat1Zero R k l
  Theta := mat1Zero R l k
  Q := mat0Id R l

def smatMul {R : SuperCommRing} {m n k l r s : Nat}
    (M : EvenSuperMat R m n k l) (N : EvenSuperMat R k l r s) : EvenSuperMat R m n r s where
  P := mat0Add R (mat00Mul R M.P N.P) (mat11Mul R M.Xi N.Theta)
  Xi := mat1Add R (mat01Mul R M.P N.Xi) (mat10Mul R M.Xi N.Q)
  Theta := mat1Add R (mat10Mul R M.Theta N.P) (mat01Mul R M.Q N.Theta)
  Q := mat0Add R (mat11Mul R M.Theta N.Xi) (mat00Mul R M.Q N.Q)

/-- An invertible even k×k matrix in GL_k(R_0). -/
structure GL0 (R : SuperCommRing) (k : Nat) where
  mat : Mat0 R k k
  inv : Mat0 R k k
  mul_inv : mat00Mul R mat inv = mat0Id R k
  inv_mul : mat00Mul R inv mat = mat0Id R k

/-- An invertible even (k|l) × (k|l) supermatrix in GL(k|l; R). -/
structure GLSuper (R : SuperCommRing) (k l : Nat) where
  mat : EvenSuperMat R k l k l
  inv : EvenSuperMat R k l k l
  mul_inv : smatMul mat inv = smatId R k l
  inv_mul : smatMul inv mat = smatId R k l

/-- Equivalence of super-Grassmannian frames modulo right GL(k|l; R) action. -/
def SuperFrameEquiv {R : SuperCommRing} {m n k l : Nat}
    (M₁ M₂ : EvenSuperMat R m n k l) : Prop :=
  ∃ g : GLSuper R k l, smatMul M₁ g.mat = M₂

/-- Equivalence of pairs of ordinary Grassmannian frames modulo GL_k(R_0) × GL_l(R_0). -/
def PairFrameEquiv {R : SuperCommRing} {m n k l : Nat}
    (P₁ : Mat0 R m k) (Q₁ : Mat0 R n l) (P₂ : Mat0 R m k) (Q₂ : Mat0 R n l) : Prop :=
  ∃ (g0 : GL0 R k) (g1 : GL0 R l), mat00Mul R P₁ g0.mat = P₂ ∧ mat00Mul R Q₁ g1.mat = Q₂

/-- Natural embedding of a pair of matrices (P, Q) as a block-diagonal even supermatrix. -/
def embedPair {R : SuperCommRing} {m n k l : Nat}
    (P : Mat0 R m k) (Q : Mat0 R n l) : EvenSuperMat R m n k l where
  P := P
  Xi := mat1Zero R m l
  Theta := mat1Zero R n k
  Q := Q

/-- Top (k|l) × (k|l) block of an ((k+p)|(l+q)) × (k|l) even supermatrix. -/
def topBlock {R : SuperCommRing} {k l p q : Nat}
    (M : EvenSuperMat R (k + p) (l + q) k l) : EvenSuperMat R k l k l where
  P := fun i j => M.P ⟨i.val, by omega⟩ j
  Xi := fun i j => M.Xi ⟨i.val, by omega⟩ j
  Theta := fun i j => M.Theta ⟨i.val, by omega⟩ j
  Q := fun i j => M.Q ⟨i.val, by omega⟩ j

/-- A frame lies in the standard big cell U_0 of G(k|l; (k+p)|(l+q)) if its top block is in GL(k|l; R). -/
def InBigCell {R : SuperCommRing} {k l p q : Nat}
    (M : EvenSuperMat R (k + p) (l + q) k l) : Prop :=
  ∃ g : GLSuper R k l, g.mat = topBlock M

/-- Canonical big-cell representative parameterized by 4 free matrices (X, Y, Xi, Theta). -/
def canonicalBigCell {R : SuperCommRing} {k l p q : Nat}
    (X : Mat0 R p k) (Y : Mat0 R q l) (Xi : Mat1 R p l) (Theta : Mat1 R q k) :
    EvenSuperMat R (k + p) (l + q) k l where
  P := fun i j => if h : i.val < k then mat0Id R k ⟨i.val, h⟩ j else X ⟨i.val - k, by omega⟩ j
  Xi := fun i j => if h : i.val < k then R.zero1 else Xi ⟨i.val - k, by omega⟩ j
  Theta := fun i j => if h : i.val < l then R.zero1 else Theta ⟨i.val - l, by omega⟩ j
  Q := fun i j => if h : i.val < l then mat0Id R l ⟨i.val, h⟩ j else Y ⟨i.val - l, by omega⟩ j

/-- Main theorem answering MO-241628 on matrix representations of elements in super Grassmannians. -/
theorem main :
    -- (1) Schur complement invertibility criterion for GL(k|l; R)
    (∀ (R : SuperCommRing) (k l : Nat) (M : EvenSuperMat R k l k l) (Dinv : GL0 R l),
      Dinv.mat = M.Q →
      (∃ Sinv : GL0 R k, Sinv.mat = mat0Add R M.P (mat0Neg R (mat11Mul R M.Xi (mat01Mul R Dinv.inv M.Theta)))) →
      ∃ g : GLSuper R k l, g.mat = M) ∧
    -- (2) Big-cell classification: every element in the big cell of G(k|l; (k+p)|(l+q)) has a
    --     UNIQUE canonical representative given by a QUADRUPLE of matrices (X, Y, Xi, Theta)
    (∀ (R : SuperCommRing) (k l p q : Nat) (M : EvenSuperMat R (k + p) (l + q) k l),
      InBigCell M →
      ∃ X Y Xi Theta,
        SuperFrameEquiv M (canonicalBigCell X Y Xi Theta) ∧
        ∀ X' Y' Xi' Theta',
          SuperFrameEquiv M (canonicalBigCell X' Y' Xi' Theta') →
          X' = X ∧ Y' = Y ∧ Xi' = Xi ∧ Theta' = Theta) ∧
    -- (3) Pair-of-matrices reduction: when R is purely even (R_1 = 0), every element of
    --     G(k|l; m|n)(R) is faithfully represented by a pair of matrices (P, Q) mod GL_k × GL_l;
    --     and on canonical big-cell pairs, embedPair is always faithful over ANY SuperCommRing R
    (∀ (R : SuperCommRing) (m n k l : Nat),
      (∀ x : R.E1, x = R.zero1) →
      (∀ M : EvenSuperMat R m n k l, M = embedPair M.P M.Q) ∧
      (∀ M₁ M₂ : EvenSuperMat R m n k l,
        SuperFrameEquiv M₁ M₂ ↔ PairFrameEquiv M₁.P M₁.Q M₂.P M₂.Q)) ∧
    (∀ (R : SuperCommRing) (k l p q : Nat) (X₁ X₂ : Mat0 R p k) (Y₁ Y₂ : Mat0 R q l),
      SuperFrameEquiv
        (canonicalBigCell X₁ Y₁ (mat1Zero R p l) (mat1Zero R q k))
        (canonicalBigCell X₂ Y₂ (mat1Zero R p l) (mat1Zero R q k)) ↔
      X₁ = X₂ ∧ Y₁ = Y₂) ∧
    -- (4) Obstruction when R_1 ≠ 0: whenever odd dimension p*l + q*k > 0 and R has a nonzero
    --     odd element, there exists a big-cell element NOT representable as any pair of matrices
    (∀ (R : SuperCommRing) (k l p q : Nat),
      (∃ θ : R.E1, θ ≠ R.zero1) →
      (0 < p * l + q * k) →
      ∃ M : EvenSuperMat R (k + p) (l + q) k l,
        InBigCell M ∧
        ∀ (P : Mat0 R (k + p) k) (Q : Mat0 R (l + q) l),
          ¬ SuperFrameEquiv M (embedPair P Q)) ∧
    -- (5) Concrete witness: over an explicit supercommutative ring with nonzero odd part,
    --     G(1|1; 2|2) contains a big-cell element not representable as any pair of matrices
    (∃ (R : SuperCommRing) (M : EvenSuperMat R (1 + 1) (1 + 1) 1 1),
      InBigCell M ∧
      ∀ (P : Mat0 R (1 + 1) 1) (Q : Mat0 R (1 + 1) 1),
        ¬ SuperFrameEquiv M (embedPair P Q)) := by
  sorry

end OMA.S_mo_241628
