import Mathlib.Init

namespace OMA.S_mo_233006

/-!
# mo-233006: Fully dualizability of dg-algebras

First-principles formalization of the Morita 2-dualizability characterization of
differential graded algebras (smoothness and properness) over any commutative ring R:

1. **Part 1 (DG-algebras, Koszul opposite A^op, and enveloping action A^e)**:
   For any Z-graded differential graded R-algebra A (with Z/2-parity splitting),
   the Koszul-sign opposite multiplication makes A^op a dg-algebra with (A^op)^op = A,
   and A is a left dg-module over the enveloping dg-algebra A^e = A tensor A^op
   (satisfying exact Koszul-sign associativity and graded Leibniz rule), witnessing
   Morita 1-dualizability of A.
2. **Part 2 (Properness and Smoothness dualizability criteria)**:
   - Properness (finite R-dual basis): yields explicit evaluation/coevaluation snake
     identities and an R-linear isomorphism Hom_R(A, M) ~= A^v tensor_R M.
   - Smoothness (separability idempotent in A tensor A^op): splits the multiplication
     map mu : A^e -> A and forces every R-derivation D : A -> M into any (A, A)-bimodule
     to be inner (HH^1(A, M) = 0).
3. **Part 3 (Smoothness vs. Properness trichotomy)**:
   Over any nontrivial commutative ring R:
   - Matrix dg-algebras M_n(R) (n >= 1) are both proper (n^2-element dual basis) and
     smooth (explicit separability idempotent of length n), hence fully dualizable.
   - Dual-numbers dg-algebra R[eps]/(eps^2) is proper (2-element dual basis) but NOT
     smooth (no separability idempotent exists).
   - Polynomial dg-algebra R[x] is homologically smooth (exact 2-term free R[x,y]-resolution
     0 -> R[x,y] --(x-y)--> R[x,y] --mu--> R[x] -> 0) but NOT proper (no finite R-dual basis).
-/

/-- Commutative ring axioms on raw operations (no Mathlib typeclasses). -/
def IsCommRing (R : Type) (z o : R) (addR : R → R → R) (negR : R → R)
    (mulR : R → R → R) : Prop :=
  (∀ a b c, addR (addR a b) c = addR a (addR b c)) ∧
  (∀ a b, addR a b = addR b a) ∧
  (∀ a, addR z a = a) ∧
  (∀ a, addR (negR a) a = z) ∧
  (∀ a b c, mulR (mulR a b) c = mulR a (mulR b c)) ∧
  (∀ a b, mulR a b = mulR b a) ∧
  (∀ a, mulR o a = a) ∧
  (∀ a b c, mulR a (addR b c) = addR (mulR a b) (mulR a c))

/-- R-module axioms on raw operations. -/
def IsRModule (R : Type) (o : R) (addR : R → R → R) (mulR : R → R → R)
    (M : Type) (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M) : Prop :=
  (∀ u v w, addM (addM u v) w = addM u (addM v w)) ∧
  (∀ u v, addM u v = addM v u) ∧
  (∀ u, addM zM u = u) ∧
  (∀ u, addM (negM u) u = zM) ∧
  (∀ a u v, smulM a (addM u v) = addM (smulM a u) (smulM a v)) ∧
  (∀ a b u, smulM (addR a b) u = addM (smulM a u) (smulM b u)) ∧
  (∀ a b u, smulM (mulR a b) u = smulM a (smulM b u)) ∧
  (∀ u, smulM o u = u)

/-- R-linearity of a map f : M -> N. -/
def IsRLinear {R M N : Type} (addM : M → M → M) (smulM : R → M → M)
    (addN : N → N → N) (smulN : R → N → N) (f : M → N) : Prop :=
  (∀ u v, f (addM u v) = addN (f u) (f v)) ∧
  (∀ a u, f (smulM a u) = smulN a (f u))

/-- R-bilinearity of a map B : M1 -> M2 -> N. -/
def IsRBilinear {R M1 M2 N : Type}
    (add1 : M1 → M1 → M1) (smul1 : R → M1 → M1)
    (add2 : M2 → M2 → M2) (smul2 : R → M2 → M2)
    (addN : N → N → N) (smulN : R → N → N)
    (B : M1 → M2 → N) : Prop :=
  (∀ x, IsRLinear add2 smul2 addN smulN (B x)) ∧
  (∀ y, IsRLinear add1 smul1 addN smulN (fun x => B x y))

/-- Associative unital R-algebra axioms. -/
def IsRAlgebra (R : Type) (o : R) (addR : R → R → R) (mulR : R → R → R)
    (A : Type) (zA oA : A) (addA : A → A → A) (negA : A → A)
    (smulA : R → A → A) (mulA : A → A → A) : Prop :=
  IsRModule R o addR mulR A zA addA negA smulA ∧
  IsRBilinear addA smulA addA smulA addA smulA mulA ∧
  (∀ x y w, mulA (mulA x y) w = mulA x (mulA y w)) ∧
  (∀ x, mulA oA x = x) ∧
  (∀ x, mulA x oA = x)

/-- Koszul sign (-1)^(m * n) in R using Nat parity of Int.natAbs. -/
def koszulSign {R : Type} (o : R) (negR : R → R) (m n : Int) : R :=
  if m.natAbs % 2 == 1 && n.natAbs % 2 == 1 then negR o else o

/-- Differential graded R-algebra with Z-grading and Z/2-parity splitting (evenP, oddP). -/
def IsDGAlgebra (R : Type) (o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
    (A : Type) (zA oA : A) (addA : A → A → A) (negA : A → A)
    (smulA : R → A → A) (mulA : A → A → A) (dA : A → A)
    (isHomog : Int → A → Prop) (evenP oddP : A → A) : Prop :=
  IsRAlgebra R o addR mulR A zA oA addA negA smulA mulA ∧
  IsRLinear addA smulA addA smulA dA ∧
  (∀ x, dA (dA x) = zA) ∧
  (∀ n, isHomog n zA) ∧
  (∀ n x y, isHomog n x → isHomog n y → isHomog n (addA x y)) ∧
  (∀ n a x, isHomog n x → isHomog n (smulA a x)) ∧
  isHomog 0 oA ∧
  (∀ n x, isHomog n x → isHomog (n + 1) (dA x)) ∧
  (∀ m n x y, isHomog m x → isHomog n y → isHomog (m + n) (mulA x y)) ∧
  (∀ m x y, isHomog m x →
    dA (mulA x y) = addA (mulA (dA x) y) (smulA (koszulSign o negR m 1) (mulA x (dA y)))) ∧
  IsRLinear addA smulA addA smulA evenP ∧
  IsRLinear addA smulA addA smulA oddP ∧
  (∀ x, addA (evenP x) (oddP x) = x) ∧
  (∀ x, evenP (evenP x) = evenP x ∧ evenP (oddP x) = zA) ∧
  (∀ n x, isHomog n x → n.natAbs % 2 = 0 → evenP x = x ∧ oddP x = zA) ∧
  (∀ n x, isHomog n x → n.natAbs % 2 = 1 → evenP x = zA ∧ oddP x = x) ∧
  (∀ x y,
    evenP (mulA x y) = addA (mulA (evenP x) (evenP y)) (mulA (oddP x) (oddP y)) ∧
    oddP (mulA x y) = addA (mulA (evenP x) (oddP y)) (mulA (oddP x) (evenP y))) ∧
  (∀ x, evenP (dA x) = dA (oddP x) ∧ oddP (dA x) = dA (evenP x)) ∧
  (∀ x y,
    dA (mulA x y) =
      addA (mulA (dA x) y)
           (addA (mulA (evenP x) (dA y)) (negA (mulA (oddP x) (dA y)))))

/-- Explicit Koszul opposite multiplication on a parity-split dg-algebra:
    x *_op y = y_0 x_0 + y_1 x_0 + y_0 x_1 - y_1 x_1. -/
def dgOpMul {A : Type} (addA : A → A → A) (negA : A → A)
    (mulA : A → A → A) (evenP oddP : A → A) (x y : A) : A :=
  addA (addA (mulA (evenP y) (evenP x)) (mulA (oddP y) (evenP x)))
       (addA (mulA (evenP y) (oddP x)) (negA (mulA (oddP y) (oddP x))))

/-- Enveloping action of (a, b) in A x A^op on x in A with Koszul sign:
    (a tensor b) . x = a (x_0 b_0 + x_0 b_1 + x_1 b_0 - x_1 b_1). -/
def dgEnvAct {A : Type} (addA : A → A → A) (negA : A → A)
    (mulA : A → A → A) (evenP oddP : A → A) (a b x : A) : A :=
  mulA a (addA (addA (mulA (evenP x) (evenP b)) (mulA (evenP x) (oddP b)))
               (addA (mulA (oddP x) (evenP b)) (negA (mulA (oddP x) (oddP b)))))

/-- Finite list sum in an additive monoid. -/
def listSum {M : Type} (zM : M) (addM : M → M → M) : List M → M
  | [] => zM
  | x :: xs => addM x (listSum zM addM xs)

/-- Finite R-dual basis (properness / compact dualizability over R). -/
def HasFiniteDualBasis {R A : Type} (zA : A) (addA : A → A → A) (smulA : R → A → A)
    (addR : R → R → R) (mulR : R → R → R) (basis : List (A × (A → R))) : Prop :=
  (∀ p ∈ basis, IsRLinear addA smulA addR mulR p.2) ∧
  (∀ x : A, listSum zA addA (basis.map (fun p => smulA (p.2 x) p.1)) = x)

/-- Separability idempotent in A tensor_R A^op (algebraic smoothness / splitting of mu : A^e -> A). -/
def HasSeparabilityIdempotent {R A : Type} (o : R) (addR mulR : R → R → R)
    (zA oA : A) (addA : A → A → A)
    (smulA : R → A → A) (mulA : A → A → A) (sep : List (A × A)) : Prop :=
  listSum zA addA (sep.map (fun p => mulA p.1 p.2)) = oA ∧
  (∀ (M : Type) (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M)
     (B : A → A → M),
     IsRModule R o addR mulR M zM addM negM smulM →
     IsRBilinear addA smulA addA smulA addM smulM B →
     ∀ a : A,
       listSum zM addM (sep.map (fun p => B (mulA a p.1) p.2)) =
       listSum zM addM (sep.map (fun p => B p.1 (mulA p.2 a))))

/-- (A, A)-bimodule axioms on an R-module M. -/
def IsABimodule {R A M : Type} (o : R) (addR : R → R → R) (mulR : R → R → R)
    (oA : A) (addA : A → A → A) (smulA : R → A → A) (mulA : A → A → A)
    (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M)
    (lAct : A → M → M) (rAct : M → A → M) : Prop :=
  IsRModule R o addR mulR M zM addM negM smulM ∧
  IsRBilinear addA smulA addM smulM addM smulM lAct ∧
  IsRBilinear addM smulM addA smulA addM smulM rAct ∧
  (∀ a b m, lAct (mulA a b) m = lAct a (lAct b m)) ∧
  (∀ m, lAct oA m = m) ∧
  (∀ m a b, rAct m (mulA a b) = rAct (rAct m a) b) ∧
  (∀ m, rAct m oA = m) ∧
  (∀ a m b, lAct a (rAct m b) = rAct (lAct a m) b)

/-- R-derivation D : A -> M into an (A, A)-bimodule. -/
def IsDerivation {R A M : Type} (addA : A → A → A) (smulA : R → A → A)
    (mulA : A → A → A) (addM : M → M → M) (smulM : R → M → M)
    (lAct : A → M → M) (rAct : M → A → M) (D : A → M) : Prop :=
  IsRLinear addA smulA addM smulM D ∧
  (∀ a b, D (mulA a b) = addM (lAct a (D b)) (rAct (D a) b))

/-- Finite sum over Fin n. -/
def finSum {M : Type} (zM : M) (addM : M → M → M) : ∀ {n : Nat}, (Fin n → M) → M
  | 0, _ => zM
  | k + 1, f => addM (f ⟨0, Nat.zero_lt_succ k⟩) (finSum zM addM (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

/-- Matrix type M_n(R) = Fin n -> Fin n -> R. -/
def Mat (R : Type) (n : Nat) : Type := Fin n → Fin n → R

def matZero {R : Type} (z : R) (n : Nat) : Mat R n := fun _ _ => z

def matOne {R : Type} (z o : R) (n : Nat) : Mat R n :=
  fun i j => if i.1 == j.1 then o else z

def matAdd {R : Type} (addR : R → R → R) {n : Nat} (A B : Mat R n) : Mat R n :=
  fun i j => addR (A i j) (B i j)

def matNeg {R : Type} (negR : R → R) {n : Nat} (A : Mat R n) : Mat R n :=
  fun i j => negR (A i j)

def matSmul {R : Type} (mulR : R → R → R) {n : Nat} (c : R) (A : Mat R n) : Mat R n :=
  fun i j => mulR c (A i j)

def matMul {R : Type} (z : R) (addR mulR : R → R → R) {n : Nat} (A B : Mat R n) : Mat R n :=
  fun i j => finSum z addR (fun k => mulR (A i k) (B k j))

/-- Dual numbers R[eps]/(eps^2) = R x R. -/
def DualNum (R : Type) : Type := R × R

def dnZero {R : Type} (z : R) : DualNum R := (z, z)
def dnOne {R : Type} (z o : R) : DualNum R := (o, z)
def dnAdd {R : Type} (addR : R → R → R) (u v : DualNum R) : DualNum R :=
  (addR u.1 v.1, addR u.2 v.2)
def dnNeg {R : Type} (negR : R → R) (u : DualNum R) : DualNum R :=
  (negR u.1, negR u.2)
def dnSmul {R : Type} (mulR : R → R → R) (a : R) (u : DualNum R) : DualNum R :=
  (mulR a u.1, mulR a u.2)
def dnMul {R : Type} (addR mulR : R → R → R) (u v : DualNum R) : DualNum R :=
  (mulR u.1 v.1, addR (mulR u.1 v.2) (mulR u.2 v.1))

/-- Univariate polynomials R[x] as coefficient lists modulo trailing zeros. -/
def polyCoeff {R : Type} (z : R) : List R → Nat → R
  | [], _ => z
  | a :: _, 0 => a
  | _ :: p, k + 1 => polyCoeff z p k

def PolyRel {R : Type} (z : R) (p q : List R) : Prop :=
  ∀ n : Nat, polyCoeff z p n = polyCoeff z q n

def Poly (R : Type) (z : R) : Type := Quot (PolyRel z)

def polyAddList {R : Type} (addR : R → R → R) : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => addR a b :: polyAddList addR p q

def polySmulList {R : Type} (mulR : R → R → R) (c : R) : List R → List R
  | [] => []
  | a :: p => mulR c a :: polySmulList mulR c p

/-- Finite sum over Nat 0..k inclusive: f(0) + f(1) + ... + f(k). -/
def natSum {R : Type} (z : R) (addR : R → R → R) (f : Nat → R) : Nat → R
  | 0 => f 0
  | k + 1 => addR (natSum z addR f k) (f (k + 1))

/-- Bivariate polynomials R[x, y] as finitely supported functions Nat -> Nat -> R
    represented by bounded grids (bound : Nat) and coefficient table. -/
def BiPoly (R : Type) (z : R) : Type :=
  { f : Nat → Nat → R // ∃ D : Nat, ∀ i j : Nat, D < i + j → f i j = z }

/-- Multiplication by (x - y) on R[x, y]: coeff_{i,j}((x-y)P) = P_{i-1,j} - P_{i,j-1}. -/
def biMulXSubYFn {R : Type} (z : R) (addR : R → R → R) (negR : R → R)
    (P : Nat → Nat → R) : Nat → Nat → R
  | 0, 0 => z
  | 0, j + 1 => negR (P 0 j)
  | i + 1, 0 => P i 0
  | i + 1, j + 1 => addR (P i (j + 1)) (negR (P (i + 1) j))

/-- Diagonal evaluation mu : R[x, y] -> R[x], coeff_k(mu(P)) = sum_{r=0}^k P_{r, k-r}. -/
def biDiagCoeff {R : Type} (z : R) (addR : R → R → R) (P : Nat → Nat → R) (k : Nat) : R :=
  natSum z addR (fun r => P r (k - r)) k

/-- Main theorem for mo-233006:
    Full dualizability of dg-algebras (Koszul opposite & enveloping action,
    properness & smoothness dualizability criteria, and the exact trichotomy
    across M_n(R), R[eps]/(eps^2), and R[x]). -/
theorem main :
    -- Part 1: Koszul opposite dg-algebra A^op, involution (A^op)^op = A,
    -- and left enveloping A^e-dg-module action on A (Morita 1-dualizability).
    (∀ (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
       (A : Type) (zA oA : A) (addA : A → A → A) (negA : A → A)
       (smulA : R → A → A) (mulA : A → A → A) (dA : A → A)
       (isHomog : Int → A → Prop) (evenP oddP : A → A),
       IsCommRing R z o addR negR mulR →
       IsDGAlgebra R o addR negR mulR A zA oA addA negA smulA mulA dA isHomog evenP oddP →
       let mulOp := dgOpMul addA negA mulA evenP oddP
       let envAct := dgEnvAct addA negA mulA evenP oddP
       IsDGAlgebra R o addR negR mulR A zA oA addA negA smulA mulOp dA isHomog evenP oddP ∧
       (∀ x y, dgOpMul addA negA mulOp evenP oddP x y = mulA x y) ∧
       (∀ m n x y, isHomog m x → isHomog n y →
         mulOp x y = smulA (koszulSign o negR m n) (mulA y x)) ∧
       (∀ x, envAct oA oA x = x) ∧
       (∀ p1 q1 p2 q2 r a1 b1 a2 b2 x,
         isHomog p1 a1 → isHomog q1 b1 → isHomog p2 a2 → isHomog q2 b2 → isHomog r x →
         envAct a1 b1 (envAct a2 b2 x) =
           smulA (koszulSign o negR q1 p2) (envAct (mulA a1 a2) (mulOp b1 b2) x)) ∧
       (∀ p q r a b x,
         isHomog p a → isHomog q b → isHomog r x →
         dA (envAct a b x) =
           addA (addA (envAct (dA a) b x)
                      (smulA (koszulSign o negR p 1) (envAct a (dA b) x)))
                (smulA (koszulSign o negR (p + q) 1) (envAct a b (dA x))))) ∧
    -- Part 2: Properness (finite R-dual basis -> snake identities & Hom_R(A,M) ~= A^v tensor_R M)
    -- and Smoothness (separability idempotent -> inner derivations HH^1(A,M) = 0).
    (∀ (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
       (A : Type) (zA oA : A) (addA : A → A → A) (negA : A → A)
       (smulA : R → A → A) (mulA : A → A → A),
       IsCommRing R z o addR negR mulR →
       IsRAlgebra R o addR mulR A zA oA addA negA smulA mulA →
       (∀ (basis : List (A × (A → R))),
         HasFiniteDualBasis zA addA smulA addR mulR basis →
         (∀ (alpha : A → R), IsRLinear addA smulA addR mulR alpha →
           ∀ x : A, listSum z addR (basis.map (fun p => mulR (alpha p.1) (p.2 x))) = alpha x) ∧
         (∀ (M : Type) (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M),
           IsRModule R o addR mulR M zM addM negM smulM →
           ∀ (f : A → M), IsRLinear addA smulA addM smulM f →
             ∀ x : A, listSum zM addM (basis.map (fun p => smulM (p.2 x) (f p.1))) = f x)) ∧
       (∀ (sep : List (A × A)),
         HasSeparabilityIdempotent o addR mulR zA oA addA smulA mulA sep →
         ∀ (M : Type) (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M)
           (lAct : A → M → M) (rAct : M → A → M) (D : A → M),
           IsABimodule o addR mulR oA addA smulA mulA zM addM negM smulM lAct rAct →
           IsDerivation addA smulA mulA addM smulM lAct rAct D →
           ∃ m : M, ∀ a : A, D a = addM (lAct a m) (negM (rAct m a)))) ∧
    -- Part 3: Exact trichotomy of smoothness vs. properness over any nontrivial commutative ring R.
    (∀ (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R),
       IsCommRing R z o addR negR mulR → o ≠ z →
       -- (3a) M_n(R) (n >= 1): dg-algebra that is BOTH proper and smooth (fully dualizable).
       (∀ (n : Nat), 0 < n →
         IsDGAlgebra R o addR negR mulR (Mat R n) (matZero z n) (matOne z o n)
           (matAdd addR) (matNeg negR) (matSmul mulR) (matMul z addR mulR)
           (fun _ => matZero z n) (fun k M => k = 0 ∨ M = matZero z n) id (fun _ => matZero z n) ∧
         (∃ basis : List (Mat R n × (Mat R n → R)),
           HasFiniteDualBasis (matZero z n) (matAdd addR) (matSmul mulR) addR mulR basis) ∧
         (∃ sep : List (Mat R n × Mat R n),
           HasSeparabilityIdempotent o addR mulR (matZero z n) (matOne z o n) (matAdd addR)
             (matSmul mulR) (matMul z addR mulR) sep)) ∧
       -- (3b) R[eps]/(eps^2): dg-algebra that is proper but NOT smooth.
       (IsDGAlgebra R o addR negR mulR (DualNum R) (dnZero z) (dnOne z o)
          (dnAdd addR) (dnNeg negR) (dnSmul mulR) (dnMul addR mulR)
          (fun _ => dnZero z) (fun k u => k = 0 ∨ u = dnZero z) id (fun _ => dnZero z) ∧
        (∃ basis : List (DualNum R × (DualNum R → R)),
          HasFiniteDualBasis (dnZero z) (dnAdd addR) (dnSmul mulR) addR mulR basis) ∧
        (∀ sep : List (DualNum R × DualNum R),
          ¬ HasSeparabilityIdempotent o addR mulR (dnZero z) (dnOne z o) (dnAdd addR)
              (dnSmul mulR) (dnMul addR mulR) sep)) ∧
       -- (3c) R[x]: homologically smooth (exact 2-term free R[x,y]-resolution) but NOT proper.
       ((∀ (P : BiPoly R z),
           (∀ i j, biMulXSubYFn z addR negR P.1 i j = z) → ∀ i j, P.1 i j = z) ∧
        (∀ (P : BiPoly R z) (k : Nat),
           biDiagCoeff z addR (biMulXSubYFn z addR negR P.1) k = z) ∧
        (∀ (Q : BiPoly R z),
           (∀ k : Nat, biDiagCoeff z addR Q.1 k = z) →
           ∃ P : BiPoly R z, ∀ i j : Nat, biMulXSubYFn z addR negR P.1 i j = Q.1 i j) ∧
        (∀ (addP : Poly R z → Poly R z → Poly R z) (smulP : R → Poly R z → Poly R z),
           (∀ p q, addP (Quot.mk (PolyRel z) p) (Quot.mk (PolyRel z) q) =
             Quot.mk (PolyRel z) (polyAddList addR p q)) →
           (∀ a p, smulP a (Quot.mk (PolyRel z) p) =
             Quot.mk (PolyRel z) (polySmulList mulR a p)) →
           ∀ (basis : List (Poly R z × (Poly R z → R))),
             ¬ HasFiniteDualBasis (Quot.mk (PolyRel z) []) addP smulP addR mulR basis))) := by
  sorry

end OMA.S_mo_233006
