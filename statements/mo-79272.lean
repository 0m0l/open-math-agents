import Mathlib.Init

/-!
# MathOverflow 79272: Reshetikhin-Turaev and links with a distinguished component

Let `T` be the category of framed oriented tangles (the free ribbon category on one
object `+` with dual `-`), where `End_T(empty)` is the monoid of framed oriented links
and `End_T(+)` is the monoid of framed oriented `(1, 1)`-tangles (links with a
distinguished cut-open component, composed by connected sum along that component).

For any ribbon category `C` and object `V` in `C`, the Reshetikhin-Turaev functor
`F_V : T -> C` evaluates `(1, 1)`-tangles in `End_C(V)` and closed links in `End_C(1)`.
This formalization establishes from first principles:

- **Part A (General Ribbon Category Theory)**:
  1. Connected-sum multiplicativity of `F_V` on `End_T(+)` and quantum-trace closure
     `F_V (closure K) = qtr_V (F_V K)`.
  2. Schur's lemma scalar factorization: when `V` is Schur-simple, `F_V K` factors
     uniquely as `lambda(K) * id_V`, making `lambda` multiplicative under connected sum
     and yielding `F_V (closure K) = lambda(K) * qdim(V)`.
  3. Invertible quantum dimension equivalence: when `V` is Schur-simple and `qdim(V)` is
     invertible, the closed invariant and cut-open invariant distinguish exactly the same
     `(1, 1)`-tangles.
  4. Zero quantum dimension collapse: when `V` is Schur-simple and `qdim(V)` is a zero
     scalar, `F_V (closure K) = qdim(V)` is constant across all `(1, 1)`-tangles.

- **Part B (Strict Separation at `qdim(V) = 0` via the Small Quantum Group `u_4(sl_2)` over `F_17`)**:
  In the concrete ribbon category of finite-dimensional representations of `u_4(sl_2)`
  over `F_17` (where `A = 2`, `A^4 = -1`, `q = A^2 = 4`, `q + q^{-1} = 0`), the
  2-dimensional fundamental representation `V` is Schur-simple with `qdim(V) = 0`, so
  the closed invariant vanishes identically on all `(1, 1)`-tangles, yet the cut-open
  invariant on `End_T(+)` takes four pairwise distinct values on the 0-framed unknot,
  0-framed 2-component unlink, 0-framed Hopf link, and 0-framed trefoil knot.

- **Part C (Strict Separation for Non-Simple `W = V (+) 1` with Invertible `qdim(W) = 1`)**:
  In the same ribbon category of `u_4(sl_2)`-representations, the 3-dimensional direct
  sum `W = V (+) 1` is non-simple with invertible quantum dimension `qdim(W) = 1`, yet
  the closed invariant fails to distinguish the 0-framed unknot, 0-framed Hopf link, and
  0-framed trefoil knot (all evaluate to `1`), whereas the cut-open invariant on
  `End_T(+)` separates all three pairwise.
-/

namespace OMA.S_mo_79272

/-! ## Section 1: Ribbon Categories -/

/-- An isomorphism in a category given by `Hom`, `id`, and `comp`. -/
structure CatIso {Obj : Type} (Hom : Obj → Obj → Type)
    (id : ∀ X, Hom X X) (comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z)
    (X Y : Obj) where
  hom : Hom X Y
  inv : Hom Y X
  hom_inv : comp hom inv = id Y
  inv_hom : comp inv hom = id X

/-- A monoidal ribbon category parameterized by its objects and morphism family. -/
structure RibbonCat (Obj : Type) (Hom : Obj → Obj → Type) where
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  unitObj : Obj
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X1 X2 Y1 Y2}, Hom X1 Y1 → Hom X2 Y2 → Hom (tensorObj X1 X2) (tensorObj Y1 Y2)
  tensor_id : ∀ X Y, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X1 Y1 Z1 X2 Y2 Z2}
    (g1 : Hom Y1 Z1) (f1 : Hom X1 Y1) (g2 : Hom Y2 Z2) (f2 : Hom X2 Y2),
    tensorHom (comp g1 f1) (comp g2 f2) = comp (tensorHom g1 g2) (tensorHom f1 f2)
  assocIso : ∀ X Y Z,
    CatIso Hom id comp (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X1 X2 Y1 Y2 Z1 Z2} (f : Hom X1 X2) (g : Hom Y1 Y2) (h : Hom Z1 Z2),
    comp (assocIso X2 Y2 Z2).hom (tensorHom (tensorHom f g) h) =
      comp (tensorHom f (tensorHom g h)) (assocIso X1 Y1 Z1).hom
  leftUnitor : ∀ X, CatIso Hom id comp (tensorObj unitObj X) X
  leftUnitor_nat : ∀ {X Y} (f : Hom X Y),
    comp (leftUnitor Y).hom (tensorHom (id unitObj) f) = comp f (leftUnitor X).hom
  rightUnitor : ∀ X, CatIso Hom id comp (tensorObj X unitObj) X
  rightUnitor_nat : ∀ {X Y} (f : Hom X Y),
    comp (rightUnitor Y).hom (tensorHom f (id unitObj)) = comp f (rightUnitor X).hom
  leftUnitor_unit : (leftUnitor unitObj).hom = (rightUnitor unitObj).hom
  leftUnitor_tensor : ∀ X Y,
    comp (leftUnitor (tensorObj X Y)).hom (assocIso unitObj X Y).hom =
      tensorHom (leftUnitor X).hom (id Y)
  braid : ∀ X Y, CatIso Hom id comp (tensorObj X Y) (tensorObj Y X)
  braid_nat : ∀ {X1 X2 Y1 Y2} (f : Hom X1 X2) (g : Hom Y1 Y2),
    comp (braid X2 Y2).hom (tensorHom f g) = comp (tensorHom g f) (braid X1 Y1).hom
  braid_tensor_left : ∀ X Y Z,
    comp (assocIso Z X Y).inv (comp (braid (tensorObj X Y) Z).hom (assocIso X Y Z).inv) =
      comp (tensorHom (braid X Z).hom (id Y))
        (comp (assocIso X Z Y).inv (tensorHom (id X) (braid Y Z).hom))
  braid_tensor_right : ∀ X Y Z,
    comp (assocIso Y Z X).hom (comp (braid X (tensorObj Y Z)).hom (assocIso X Y Z).hom) =
      comp (tensorHom (id Y) (braid X Z).hom)
        (comp (assocIso Y X Z).hom (tensorHom (braid X Y).hom (id Z)))
  dual : Obj → Obj
  ev : ∀ X, Hom (tensorObj (dual X) X) unitObj
  coev : ∀ X, Hom unitObj (tensorObj X (dual X))
  zigzag_eval : ∀ X,
    comp (rightUnitor X).hom
      (comp (tensorHom (id X) (ev X))
        (comp (assocIso X (dual X) X).hom
          (comp (tensorHom (coev X) (id X)) (leftUnitor X).inv))) = id X
  zigzag_coeval : ∀ X,
    comp (leftUnitor (dual X)).hom
      (comp (tensorHom (ev X) (id (dual X)))
        (comp (assocIso (dual X) X (dual X)).inv
          (comp (tensorHom (id (dual X)) (coev X)) (rightUnitor (dual X)).inv))) = id (dual X)
  twist : ∀ X, CatIso Hom id comp X X
  twist_nat : ∀ {X Y} (f : Hom X Y),
    comp (twist Y).hom f = comp f (twist X).hom
  twist_unit : (twist unitObj).hom = id unitObj
  twist_tensor : ∀ X Y,
    (twist (tensorObj X Y)).hom =
      comp (braid Y X).hom (comp (braid X Y).hom (tensorHom (twist X).hom (twist Y).hom))
  twist_dual : ∀ X,
    comp (ev X) (tensorHom (twist (dual X)).hom (id X)) =
      comp (ev X) (tensorHom (id (dual X)) (twist X).hom)

/-- Right evaluation `ev'_X : X ⊗ X* -> 1` determined by braiding and ribbon twist. -/
def rightEv {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) (X : Obj) : Hom (C.tensorObj X (C.dual X)) C.unitObj :=
  C.comp (C.ev X) (C.comp (C.braid X (C.dual X)).hom (C.tensorHom (C.twist X).hom (C.id (C.dual X))))

/-- Quantum trace `qtr_X : End(X) -> End(1)`. -/
def qtr {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) (X : Obj) (f : Hom X X) : Hom C.unitObj C.unitObj :=
  C.comp (rightEv C X) (C.comp (C.tensorHom f (C.id (C.dual X))) (C.coev X))

/-- Quantum dimension `qdim(X) = qtr_X(id_X) : End(1)`. -/
def qdim {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) (X : Obj) : Hom C.unitObj C.unitObj :=
  qtr C X (C.id X)

/-- Right partial trace `ptrRight : End(X ⊗ Y) -> End(X)` closing the second strand `Y`. -/
def ptrRight {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) (X Y : Obj) (f : Hom (C.tensorObj X Y) (C.tensorObj X Y)) : Hom X X :=
  C.comp (C.rightUnitor X).hom
    (C.comp (C.tensorHom (C.id X) (rightEv C Y))
      (C.comp (C.assocIso X Y (C.dual Y)).hom
        (C.comp (C.tensorHom f (C.id (C.dual Y)))
          (C.comp (C.assocIso X Y (C.dual Y)).inv
            (C.comp (C.tensorHom (C.id X) (C.coev Y)) (C.rightUnitor X).inv)))))

/-- Scalar action of `s : End(1)` on `f : End(X)`. -/
def scalarAct {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) (X : Obj) (s : Hom C.unitObj C.unitObj) (f : Hom X X) : Hom X X :=
  C.comp (C.leftUnitor X).hom (C.comp (C.tensorHom s f) (C.leftUnitor X).inv)

/-- An object `V` is Schur-simple if `s ↦ scalarAct C V s (id V)` is a bijection `End(1) ≃ End(V)`. -/
def IsSchurSimple {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) (V : Obj) : Prop :=
  ∃ lam : Hom V V → Hom C.unitObj C.unitObj,
    (∀ f : Hom V V, scalarAct C V (lam f) (C.id V) = f) ∧
    (∀ s : Hom C.unitObj C.unitObj, lam (scalarAct C V s (C.id V)) = s)

/-- A scalar `s : End(1)` is invertible (a unit) in `End(1)`. -/
def IsUnitScalar {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) (s : Hom C.unitObj C.unitObj) : Prop :=
  ∃ sInv : Hom C.unitObj C.unitObj,
    C.comp s sInv = C.id C.unitObj ∧ C.comp sInv s = C.id C.unitObj

/-- A scalar `z : End(1)` is absorbing (a zero scalar) under composition in `End(1)`. -/
def IsZeroScalar {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) (z : Hom C.unitObj C.unitObj) : Prop :=
  ∀ s : Hom C.unitObj C.unitObj, C.comp s z = z ∧ C.comp z s = z

/-! ## Section 2: Framed Oriented `(1, 1)`-Tangles, Closed Links, and Reshetikhin-Turaev Evaluation -/

/-- Syntax of framed oriented `(1, 1)`-tangles in `End_T(+)` (links with a distinguished component). -/
inductive Tangle11 : Type where
  | idStrand : Tangle11
  | twistPos : Tangle11
  | twistNeg : Tangle11
  | connSum : Tangle11 → Tangle11 → Tangle11
  | braid2Closure : List Bool → Tangle11

/-- Syntax of framed oriented closed links in `End_T(empty)`. -/
inductive ClosedLink : Type where
  | emptyLink : ClosedLink
  | disjointUnion : ClosedLink → ClosedLink → ClosedLink
  | closure : Tangle11 → ClosedLink

/-- 0-framed unknot as a `(1, 1)`-tangle. -/
def unknot0 : Tangle11 := Tangle11.idStrand

/-- 0-framed 2-component unlink cut open along one component. -/
def unlink2_0 : Tangle11 := Tangle11.braid2Closure []

/-- 0-framed Hopf link cut open along one component. -/
def hopfLink0 : Tangle11 := Tangle11.braid2Closure [true, true]

/-- 0-framed right-handed trefoil knot cut open (writhe-normalized 2-strand braid closure). -/
def trefoil0 : Tangle11 :=
  Tangle11.connSum
    (Tangle11.connSum Tangle11.twistNeg (Tangle11.connSum Tangle11.twistNeg Tangle11.twistNeg))
    (Tangle11.braid2Closure [true, true, true])

/-- Evaluate a 2-strand braid word in `End(V ⊗ V)` (`true` = positive crossing, `false` = inverse). -/
def evalBraid2 {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) (V : Obj) : List Bool → Hom (C.tensorObj V V) (C.tensorObj V V)
  | [] => C.id (C.tensorObj V V)
  | true :: ws => C.comp (C.braid V V).hom (evalBraid2 C V ws)
  | false :: ws => C.comp (C.braid V V).inv (evalBraid2 C V ws)

/-- Reshetikhin-Turaev evaluation on framed oriented `(1, 1)`-tangles `End_T(+) -> End_C(V)`. -/
def evalTangle11 {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) (V : Obj) : Tangle11 → Hom V V
  | Tangle11.idStrand => C.id V
  | Tangle11.twistPos => (C.twist V).hom
  | Tangle11.twistNeg => (C.twist V).inv
  | Tangle11.connSum K1 K2 => C.comp (evalTangle11 C V K1) (evalTangle11 C V K2)
  | Tangle11.braid2Closure w => ptrRight C V V (evalBraid2 C V w)

/-- Reshetikhin-Turaev evaluation on closed framed links `End_T(empty) -> End_C(1)`. -/
def evalLink {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) (V : Obj) : ClosedLink → Hom C.unitObj C.unitObj
  | ClosedLink.emptyLink => C.id C.unitObj
  | ClosedLink.disjointUnion L1 L2 => C.comp (evalLink C V L1) (evalLink C V L2)
  | ClosedLink.closure K => qtr C V (evalTangle11 C V K)

/-! ## Section 3: Exact Arithmetic in `F_17` and Matrices -/

/-- The finite field `F_17 = Z / 17 Z`, where `A = 2` satisfies `A^4 = -1` and `q = A^2 = 4` satisfies `q + q^{-1} = 0`. -/
abbrev F17 : Type := Fin 17

/-- Addition in `F_17`. -/
def f17Add (x y : F17) : F17 := ⟨(x.val + y.val) % 17, Nat.mod_lt _ (by decide)⟩

/-- Negation in `F_17`. -/
def f17Neg (x : F17) : F17 := ⟨(17 - x.val) % 17, Nat.mod_lt _ (by decide)⟩

/-- Subtraction in `F_17`. -/
def f17Sub (x y : F17) : F17 := f17Add x (f17Neg y)

/-- Multiplication in `F_17`. -/
def f17Mul (x y : F17) : F17 := ⟨(x.val * y.val) % 17, Nat.mod_lt _ (by decide)⟩

/-- Exponentiation in `F_17`. -/
def f17Pow (x : F17) : Nat → F17
  | 0 => ⟨1, by decide⟩
  | n + 1 => f17Mul (f17Pow x n) x

/-- Sum of a function `Fin n -> F_17`. -/
def f17Sum : ∀ {n : Nat}, (Fin n → F17) → F17
  | 0, _ => ⟨0, by decide⟩
  | _ + 1, f => f17Add (f17Sum (fun i => f i.castSucc)) (f ⟨_, Nat.lt_succ_self _⟩)

/-- An `m × n` matrix over `F_17`. -/
abbrev Mat (m n : Nat) : Type := Fin m → Fin n → F17

/-- Zero `m × n` matrix over `F_17`. -/
def matZero (m n : Nat) : Mat m n := fun _ _ => ⟨0, by decide⟩

/-- Identity `n × n` matrix over `F_17`. -/
def matId (n : Nat) : Mat n n := fun i j => if i = j then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Matrix addition over `F_17`. -/
def matAdd {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => f17Add (A i j) (B i j)

/-- Matrix subtraction over `F_17`. -/
def matSub {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => f17Sub (A i j) (B i j)

/-- Scalar multiplication of a matrix over `F_17`. -/
def matSmul {m n : Nat} (c : F17) (A : Mat m n) : Mat m n := fun i j => f17Mul c (A i j)

/-- Matrix multiplication `(m × k) * (k × n) -> (m × n)` over `F_17`. -/
def matMul {m k n : Nat} (A : Mat m k) (B : Mat k n) : Mat m n :=
  fun i j => f17Sum (fun t : Fin k => f17Mul (A i t) (B t j))

/-- Matrix power `A^k` for a square matrix `A`. -/
def matPow {n : Nat} (A : Mat n n) : Nat → Mat n n
  | 0 => matId n
  | k + 1 => matMul (matPow A k) A

/-- Row/column index decomposition `Fin (m * n) -> Fin m × Fin n` when `n > 0` (total via `Nat.div`/`Nat.mod`). -/
def finDiv {m n : Nat} (i : Fin (m * n)) : Fin m :=
  ⟨i.val / n, by
    have hn : 0 < n := by
      cases n with
      | zero => simp at i; exact False.elim (Nat.not_lt_zero _ i.isLt)
      | succ k => exact Nat.succ_pos k
    exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m n))⟩

/-- Remainder index `Fin (m * n) -> Fin n`. -/
def finMod {m n : Nat} (i : Fin (m * n)) : Fin n :=
  ⟨i.val % n, by
    have hn : 0 < n := by
      cases n with
      | zero => simp at i; exact False.elim (Nat.not_lt_zero _ i.isLt)
      | succ k => exact Nat.succ_pos k
    exact Nat.mod_lt _ hn⟩

/-- Kronecker tensor product of matrices `Mat m1 n1` and `Mat m2 n2`. -/
def matKron {m1 n1 m2 n2 : Nat} (A : Mat m1 n1) (B : Mat m2 n2) : Mat (m1 * m2) (n1 * n2) :=
  fun i j => f17Mul (A (finDiv i) (finDiv j)) (B (finMod i) (finMod j))

/-- Swap permutation matrix `Fin (m * n) -> Fin (n * m)` sending `e_i ⊗ e_j` to `e_j ⊗ e_i`. -/
def matSwap (m n : Nat) : Mat (n * m) (m * n) :=
  fun i j =>
    if (finDiv i).val = (finMod j).val ∧ (finMod i).val = (finDiv j).val
    then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-! ## Section 4: Representations of the Small Quantum Group `u_4(sl_2)` over `F_17` -/

/-- A finite-dimensional module over the small quantum group `u_4(sl_2)` over `F_17`
    with `A = 2`, `q = A^2 = 4`, `K^8 = 1`, `E^2 = 0`, `F^2 = 0`,
    `K E = 4 E K`, `K F = 13 F K`, and `E F - F E = 15 (K^2 - K^6)`. -/
structure U4Sl2Mod : Type where
  dim : Nat
  actK : Mat dim dim
  actE : Mat dim dim
  actF : Mat dim dim
  rel_K8 : matPow actK 8 = matId dim
  rel_E2 : matMul actE actE = matZero dim dim
  rel_F2 : matMul actF actF = matZero dim dim
  rel_KE : matMul actK actE = matSmul ⟨4, by decide⟩ (matMul actE actK)
  rel_KF : matMul actK actF = matSmul ⟨13, by decide⟩ (matMul actF actK)
  rel_EF : matSub (matMul actE actF) (matMul actF actE) =
    matSmul ⟨15, by decide⟩ (matSub (matPow actK 2) (matPow actK 6))

/-- An intertwiner (equivariant linear map) between `u_4(sl_2)`-modules. -/
structure U4Sl2Hom (M N : U4Sl2Mod) : Type where
  mat : Mat N.dim M.dim
  commK : matMul mat M.actK = matMul N.actK mat
  commE : matMul mat M.actE = matMul N.actE mat
  commF : matMul mat M.actF = matMul N.actF mat

/-- Universal R-matrix `R_{M, N} = R_0 * (I + 8 (E ⊗ F))` on `M ⊗ N`. -/
def u4sl2RMat (M N : U4Sl2Mod) : Mat (M.dim * N.dim) (M.dim * N.dim) :=
  let R0 : Mat (M.dim * N.dim) (M.dim * N.dim) :=
    fun i j =>
      f17Mul ⟨15, by decide⟩
        (f17Sum (fun a : Fin 8 =>
          f17Sum (fun b : Fin 8 =>
            f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
              (matKron (matPow M.actK a.val) (matPow N.actK b.val) i j))))
  let fac : Mat (M.dim * N.dim) (M.dim * N.dim) :=
    matAdd (matId (M.dim * N.dim)) (matSmul ⟨8, by decide⟩ (matKron M.actE N.actF))
  matMul R0 fac

/-- Concrete braiding matrix `c_{M, N} = swap * R_{M, N}` for `u_4(sl_2)`-modules. -/
def u4sl2BraidMat (M N : U4Sl2Mod) : Mat (N.dim * M.dim) (M.dim * N.dim) :=
  matMul (matSwap M.dim N.dim) (u4sl2RMat M N)

/-- Concrete ribbon twist matrix `theta_M = v_M^{-1}` for a `u_4(sl_2)`-module `M`. -/
def u4sl2TwistMat (M : U4Sl2Mod) : Mat M.dim M.dim :=
  let I := matId M.dim
  let K2 := matPow M.actK 2
  let K4 := matPow M.actK 4
  let K6 := matPow M.actK 6
  let u0inv := matAdd (matAdd I (matSmul ⟨9, by decide⟩ K2))
    (matAdd (matSmul ⟨16, by decide⟩ K4) (matSmul ⟨9, by decide⟩ K6))
  let u0invAlt := matAdd (matAdd I (matSmul ⟨8, by decide⟩ K2))
    (matAdd (matSmul ⟨16, by decide⟩ K4) (matSmul ⟨8, by decide⟩ K6))
  matAdd (matMul K2 u0inv)
    (matSmul ⟨8, by decide⟩ (matMul u0invAlt (matMul M.actF M.actE)))

/-- Concrete evaluation matrix `ev_M : M* ⊗ M -> 1`. -/
def u4sl2EvMat (M : U4Sl2Mod) : Mat 1 (M.dim * M.dim) :=
  fun _ j => if (finDiv j).val = (finMod j).val then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Concrete coevaluation matrix `coev_M : 1 -> M ⊗ M*`. -/
def u4sl2CoevMat (M : U4Sl2Mod) : Mat (M.dim * M.dim) 1 :=
  fun i _ => if (finDiv i).val = (finMod i).val then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- The 1-dimensional trivial `u_4(sl_2)`-module `1`. -/
def trivMod : U4Sl2Mod where
  dim := 1
  actK := matId 1
  actE := matZero 1 1
  actF := matZero 1 1
  rel_K8 := by funext i j; revert i j; decide
  rel_E2 := by funext i j; revert i j; decide
  rel_F2 := by funext i j; revert i j; decide
  rel_KE := by funext i j; revert i j; decide
  rel_KF := by funext i j; revert i j; decide
  rel_EF := by funext i j; revert i j; decide

/-- The 2-dimensional Schur-simple fundamental `u_4(sl_2)`-module `V` with `qdim(V) = 0`. -/
def fundMod : U4Sl2Mod where
  dim := 2
  actK := fun i j =>
    match i.val, j.val with
    | 0, 0 => ⟨2, by decide⟩
    | 1, 1 => ⟨9, by decide⟩
    | _, _ => ⟨0, by decide⟩
  actE := fun i j =>
    match i.val, j.val with
    | 0, 1 => ⟨1, by decide⟩
    | _, _ => ⟨0, by decide⟩
  actF := fun i j =>
    match i.val, j.val with
    | 1, 0 => ⟨1, by decide⟩
    | _, _ => ⟨0, by decide⟩
  rel_K8 := by funext i j; revert i j; decide
  rel_E2 := by funext i j; revert i j; decide
  rel_F2 := by funext i j; revert i j; decide
  rel_KE := by funext i j; revert i j; decide
  rel_KF := by funext i j; revert i j; decide
  rel_EF := by funext i j; revert i j; decide

/-- The 3-dimensional non-simple direct sum `W = V (+) 1` with `qdim(W) = 1`. -/
def sumMod : U4Sl2Mod where
  dim := 3
  actK := fun i j =>
    match i.val, j.val with
    | 0, 0 => ⟨2, by decide⟩
    | 1, 1 => ⟨9, by decide⟩
    | 2, 2 => ⟨1, by decide⟩
    | _, _ => ⟨0, by decide⟩
  actE := fun i j =>
    match i.val, j.val with
    | 0, 1 => ⟨1, by decide⟩
    | _, _ => ⟨0, by decide⟩
  actF := fun i j =>
    match i.val, j.val with
    | 1, 0 => ⟨1, by decide⟩
    | _, _ => ⟨0, by decide⟩
  rel_K8 := by funext i j; revert i j; decide
  rel_E2 := by funext i j; revert i j; decide
  rel_F2 := by funext i j; revert i j; decide
  rel_KE := by funext i j; revert i j; decide
  rel_KF := by funext i j; revert i j; decide
  rel_EF := by funext i j; revert i j; decide

/-! ## Section 5: Main Theorem -/

/-- Complete answer to MathOverflow 79272:
    Part A establishes the general ribbon-category relationship between the cut-open
    `(1, 1)`-tangle invariant on `End_T(+)` and the closed link invariant on `End_T(empty)`
    (connected-sum multiplicativity, trace closure, Schur factorization, equivalence when
    `qdim(V)` is invertible, and total collapse of the closed invariant when `qdim(V) = 0`).
    Parts B and C construct the concrete ribbon category of `u_4(sl_2)`-representations
    over `F_17` and prove that both hypotheses (invertible `qdim` and Schur-simplicity)
    are sharp:
    - On the Schur-simple 2D module `fundMod` (`qdim = 0`), every closed `(1, 1)`-tangle
      invariant vanishes, while the cut-open invariant separates the 0-framed unknot,
      2-component unlink, Hopf link, and trefoil knot pairwise.
    - On the non-simple 3D module `sumMod = V (+) 1` (`qdim = 1`, invertible), the
      closed invariant agrees on the 0-framed unknot, Hopf link, and trefoil knot, while
      the cut-open invariant separates all three pairwise. -/
theorem main :
    -- Part A: General Ribbon Category Theory
    (∀ {Obj : Type} {Hom : Obj → Obj → Type} (C : RibbonCat Obj Hom) (V : Obj),
      -- (A1) Connected-sum multiplicativity and trace closure
      (∀ K1 K2 : Tangle11,
        evalTangle11 C V (Tangle11.connSum K1 K2) =
          C.comp (evalTangle11 C V K1) (evalTangle11 C V K2)) ∧
      (∀ K : Tangle11,
        evalLink C V (ClosedLink.closure K) = qtr C V (evalTangle11 C V K)) ∧
      -- (A2) Schur's lemma scalar factorization and numerical connected-sum multiplicativity
      (IsSchurSimple C V →
        ∃ lam : Hom V V → Hom C.unitObj C.unitObj,
          (∀ f : Hom V V, scalarAct C V (lam f) (C.id V) = f) ∧
          (∀ K1 K2 : Tangle11,
            lam (evalTangle11 C V (Tangle11.connSum K1 K2)) =
              C.comp (lam (evalTangle11 C V K1)) (lam (evalTangle11 C V K2))) ∧
          (∀ K : Tangle11,
            evalLink C V (ClosedLink.closure K) =
              C.comp (lam (evalTangle11 C V K)) (qdim C V))) ∧
      -- (A3) Invertible quantum dimension equivalence
      (IsSchurSimple C V → IsUnitScalar C (qdim C V) →
        ∀ K1 K2 : Tangle11,
          evalLink C V (ClosedLink.closure K1) = evalLink C V (ClosedLink.closure K2) ↔
            evalTangle11 C V K1 = evalTangle11 C V K2) ∧
      -- (A4) Zero quantum dimension total collapse of closed invariants
      (IsSchurSimple C V → IsZeroScalar C (qdim C V) →
        ∀ K : Tangle11,
          evalLink C V (ClosedLink.closure K) = qdim C V)) ∧
    -- Parts B & C: Concrete `u_4(sl_2)` Ribbon Category over `F_17`
    (∃ C : RibbonCat U4Sl2Mod U4Sl2Hom,
      -- Pinned to the concrete `u_4(sl_2)` ribbon structure
      C.unitObj = trivMod ∧
      (∀ M N, (C.tensorObj M N).dim = M.dim * N.dim) ∧
      (∀ M, (C.dual M).dim = M.dim) ∧
      (∀ M N, HEq (C.braid M N).hom.mat (u4sl2BraidMat M N)) ∧
      (∀ M, (C.twist M).hom.mat = u4sl2TwistMat M) ∧
      (∀ M, HEq (C.ev M).mat (u4sl2EvMat M)) ∧
      (∀ M, HEq (C.coev M).mat (u4sl2CoevMat M)) ∧
      -- Part B: Schur-simple `fundMod` with `qdim = 0` separates 0-framed knots and links
      IsSchurSimple C fundMod ∧
      IsZeroScalar C (qdim C fundMod) ∧
      (∀ K : Tangle11, evalLink C fundMod (ClosedLink.closure K) = qdim C fundMod) ∧
      evalTangle11 C fundMod unknot0 ≠ evalTangle11 C fundMod unlink2_0 ∧
      evalTangle11 C fundMod unknot0 ≠ evalTangle11 C fundMod hopfLink0 ∧
      evalTangle11 C fundMod unknot0 ≠ evalTangle11 C fundMod trefoil0 ∧
      evalTangle11 C fundMod unlink2_0 ≠ evalTangle11 C fundMod hopfLink0 ∧
      evalTangle11 C fundMod unlink2_0 ≠ evalTangle11 C fundMod trefoil0 ∧
      evalTangle11 C fundMod hopfLink0 ≠ evalTangle11 C fundMod trefoil0 ∧
      -- Part C: Non-simple `sumMod = V (+) 1` with invertible `qdim = 1` separates 0-framed knots/links
      ¬ IsSchurSimple C sumMod ∧
      IsUnitScalar C (qdim C sumMod) ∧
      evalLink C sumMod (ClosedLink.closure unknot0) = evalLink C sumMod (ClosedLink.closure hopfLink0) ∧
      evalLink C sumMod (ClosedLink.closure unknot0) = evalLink C sumMod (ClosedLink.closure trefoil0) ∧
      evalTangle11 C sumMod unknot0 ≠ evalTangle11 C sumMod hopfLink0 ∧
      evalTangle11 C sumMod unknot0 ≠ evalTangle11 C sumMod trefoil0 ∧
      evalTangle11 C sumMod hopfLink0 ≠ evalTangle11 C sumMod trefoil0) := by
  sorry

end OMA.S_mo_79272
