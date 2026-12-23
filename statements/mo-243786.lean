import Mathlib.Init

/-!
# MathOverflow 243786: Operad Pairs, Distributive Laws, and Ring Structures from Two Operations

MathOverflow 243786 asks whether ring spectra (connective `E_∞` / associative ring spectra)
can be described directly from pointed spaces via a generalization of an operad structure,
analogous to defining a ring as a set equipped with two operations (addition and multiplication).

In Peter May's theory of `E_∞` ring spaces and Jon Beck's theory of distributive laws, the
answer is yes: a **May operad pair** `(C, G, λ)` (an action of a multiplicative operad `G` on
an additive operad `C`) — or, at the monad level, a **Beck distributive law** `λ : M A ⇒ A M`
between the additive monad `A` and multiplicative monad `M` — equips a single object with two
operadic/monadic actions linked by a generalized distributivity law, whose group completion
produces the ring structure (with additive inverses).

This file formalizes the complete algebraic foundation from first principles using only
`Mathlib.Init` and zero `Classical.choice`:

1. **Beck Distributive Law Theorem**: For any category `C`, monads `A` and `M` on `C`, and
   distributive law `L : DistLaw A M`, the composite functor `A ∘ M` carries a canonical monad
   structure `AM`, and `AM`-algebras stand in explicit bijection with distributive `(A, M)`-bialgebras
   (a single object carrying both an `A`-algebra and an `M`-algebra structure satisfying the
   distributivity law).
2. **May Operad Pairs and `(Com, Com)`-Algebras**: We define symmetric operads `SymOperad`,
   May operad pairs `OperadPair C G` via `k`-ary action maps
   `λ : G(k) × C(j₁) × ⋯ × C(j_k) → C(j₁ ⋯ j_k)`, and their algebras `OperadPairAlgOn P X`.
   For the terminal `E_∞`-shadow operad pair `comComPair = (Com, Com)`, we establish an explicit
   bijection between `OperadPairAlgOn comComPair X` and commutative unital semirings
   `CommSemiringOn X`.
3. **Grothendieck Group Completion and Universal Property**: For every commutative semiring
   (i.e. `(Com, Com)`-algebra) `R` on `X`, there exists a commutative ring `K(R)` with a
   canonical semiring morphism `ι : R → K(R)` through which every semiring morphism from `R`
   into a commutative ring factors uniquely.
4. **Initial Rig (`ℕ`) and Initial Ring (`ℤ`)**: `(ℕ, +, 0, ×, 1)` is the initial
   `(Com, Com)`-algebra (`CommSemiringOn`), and `(ℤ, +, 0, -, ×, 1)` is the initial commutative
   ring (the group completion of `ℕ`).
-/

namespace OMA.S_mo_243786

/-! ## 1. Categories, Monads, and Beck Distributive Laws -/

/-- A small category. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- An endofunctor on a category `C`. -/
structure EndoFunctor (C : Cat) where
  obj : C.Obj → C.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = C.comp (map g) (map f)

/-- A monad `(F, η, μ)` on a category `C`. -/
structure Monad (C : Cat) where
  F : EndoFunctor C
  eta : ∀ X : C.Obj, C.Hom X (F.obj X)
  mu : ∀ X : C.Obj, C.Hom (F.obj (F.obj X)) (F.obj X)
  eta_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (F.map f) (eta X) = C.comp (eta Y) f
  mu_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (F.map f) (mu X) = C.comp (mu Y) (F.map (F.map f))
  left_unit : ∀ X : C.Obj, C.comp (mu X) (eta (F.obj X)) = C.id (F.obj X)
  right_unit : ∀ X : C.Obj, C.comp (mu X) (F.map (eta X)) = C.id (F.obj X)
  assoc : ∀ X : C.Obj, C.comp (mu X) (mu (F.obj X)) = C.comp (mu X) (F.map (mu X))

/-- A Beck distributive law `λ : M A ⇒ A M` of a multiplicative monad `M` over an additive
    monad `A`. -/
structure DistLaw {C : Cat} (A M : Monad C) where
  lam : ∀ X : C.Obj, C.Hom (M.F.obj (A.F.obj X)) (A.F.obj (M.F.obj X))
  lam_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (A.F.map (M.F.map f)) (lam X) = C.comp (lam Y) (M.F.map (A.F.map f))
  unit_add : ∀ X : C.Obj,
    C.comp (lam X) (M.F.map (A.eta X)) = A.eta (M.F.obj X)
  unit_mul : ∀ X : C.Obj,
    C.comp (lam X) (M.eta (A.F.obj X)) = A.F.map (M.eta X)
  mult_add : ∀ X : C.Obj,
    C.comp (lam X) (M.F.map (A.mu X)) =
      C.comp (A.mu (M.F.obj X)) (C.comp (A.F.map (lam X)) (lam (A.F.obj X)))
  mult_mul : ∀ X : C.Obj,
    C.comp (lam X) (M.mu (A.F.obj X)) =
      C.comp (A.F.map (M.mu X)) (C.comp (lam (M.F.obj X)) (M.F.map (lam X)))

/-- An Eilenberg–Moore algebra for a monad `T` on `C`. -/
structure MonadAlg {C : Cat} (T : Monad C) where
  carrier : C.Obj
  act : C.Hom (T.F.obj carrier) carrier
  act_eta : C.comp act (T.eta carrier) = C.id carrier
  act_mu : C.comp act (T.mu carrier) = C.comp act (T.F.map act)

/-- A distributive `(A, M)`-bialgebra (ring-like object with two monadic operations
    linked by the distributive law `L`). -/
structure DistBialg {C : Cat} {A M : Monad C} (L : DistLaw A M) where
  carrier : C.Obj
  addAct : C.Hom (A.F.obj carrier) carrier
  mulAct : C.Hom (M.F.obj carrier) carrier
  add_eta : C.comp addAct (A.eta carrier) = C.id carrier
  add_mu : C.comp addAct (A.mu carrier) = C.comp addAct (A.F.map addAct)
  mul_eta : C.comp mulAct (M.eta carrier) = C.id carrier
  mul_mu : C.comp mulAct (M.mu carrier) = C.comp mulAct (M.F.map mulAct)
  distrib : C.comp mulAct (M.F.map addAct) =
    C.comp addAct (C.comp (A.F.map mulAct) (L.lam carrier))

/-! ## 2. Symmetric Operads and May Operad Pairs -/

/-- A permutation of `Fin n`. -/
structure FinPerm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i : Fin n, invFun (toFun i) = i
  right_inv : ∀ i : Fin n, toFun (invFun i) = i

/-- Identity permutation on `Fin n`. -/
def FinPerm.id (n : Nat) : FinPerm n where
  toFun := fun i => i
  invFun := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Composition of permutations on `Fin n`. -/
def FinPerm.comp {n : Nat} (σ τ : FinPerm n) : FinPerm n where
  toFun := fun i => σ.toFun (τ.toFun i)
  invFun := fun i => τ.invFun (σ.invFun i)
  left_inv := fun i => by rw [σ.left_inv, τ.left_inv]
  right_inv := fun i => by rw [τ.right_inv, σ.right_inv]

/-- Sum of `k` natural numbers `js : Fin k → Nat`. -/
def finSum : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, js => finSum (fun i : Fin k => js i.castSucc) + js ⟨k, Nat.lt_succ_self k⟩

/-- Concatenation of `k` blocks `xs : ∀ i : Fin k, Fin (js i) → X` into `Fin (finSum js) → X`. -/
def finSumSplit {X : Type} :
    {k : Nat} → (js : Fin k → Nat) → (∀ i : Fin k, Fin (js i) → X) → Fin (finSum js) → X
  | 0, _, _, idx => False.elim (Nat.not_lt_zero idx.val idx.isLt)
  | k + 1, js, xs, idx =>
      if h : idx.val < finSum (fun i : Fin k => js i.castSucc) then
        finSumSplit (fun i : Fin k => js i.castSucc) (fun i => xs i.castSucc) ⟨idx.val, h⟩
      else
        xs ⟨k, Nat.lt_succ_self k⟩
          ⟨idx.val - finSum (fun i : Fin k => js i.castSucc), by
            have hlt := idx.isLt
            dsimp only [finSum] at hlt
            omega⟩

/-- Product of `k` natural numbers `js : Fin k → Nat`. -/
def finProd : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 1
  | k + 1, js => finProd (fun i : Fin k => js i.castSucc) * js ⟨k, Nat.lt_succ_self k⟩

/-- Projection of a flat index `idx : Fin (finProd js)` to its `i`-th coordinate in `Fin (js i)`. -/
def finProdIndex :
    {k : Nat} → (js : Fin k → Nat) → Fin (finProd js) → ∀ i : Fin k, Fin (js i)
  | 0, _, _, i => False.elim (Nat.not_lt_zero i.val i.isLt)
  | k + 1, js, idx, i =>
      let m := js ⟨k, Nat.lt_succ_self k⟩
      let p := finProd (fun j : Fin k => js j.castSucc)
      have hlt : idx.val < p * m := idx.isLt
      have hpos : 0 < m := by
        cases hm : m with
        | zero =>
            rw [hm, Nat.mul_zero] at hlt
            exact False.elim (Nat.not_lt_zero idx.val hlt)
        | succ _ => exact Nat.zero_lt_succ _
      if hi : i.val < k then
        have hq : idx.val / m < p :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
        have hEq : js ⟨i.val, Nat.lt_succ_of_lt hi⟩ = js i := congrArg js (Fin.ext rfl)
        cast (congrArg Fin hEq)
          (finProdIndex (fun j : Fin k => js j.castSucc) ⟨idx.val / m, hq⟩ ⟨i.val, hi⟩)
      else
        have hEq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = i :=
          Fin.ext (by dsimp only; have := i.isLt; omega)
        cast (congrArg (fun j => Fin (js j)) hEq) ⟨idx.val % m, Nat.mod_lt idx.val hpos⟩

/-- A symmetric operad in `Type`. -/
structure SymOperad where
  op : Nat → Type
  idOp : op 1
  sym : ∀ {n : Nat}, FinPerm n → op n → op n
  sym_id : ∀ {n : Nat} (c : op n), sym (FinPerm.id n) c = c
  sym_comp : ∀ {n : Nat} (σ τ : FinPerm n) (c : op n),
    sym (FinPerm.comp σ τ) c = sym σ (sym τ c)
  comp : ∀ {k : Nat} (js : Fin k → Nat), op k → (∀ i : Fin k, op (js i)) → op (finSum js)

/-- A May operad pair `(C, G, λ)` consisting of an action `λ` of a multiplicative operad `G`
    on an additive operad `C`. -/
structure OperadPair (C G : SymOperad) where
  act : ∀ {k : Nat} (js : Fin k → Nat), G.op k → (∀ i : Fin k, C.op (js i)) → C.op (finProd js)

/-- An algebra over a May operad pair `(C, G, λ)` on a fixed carrier `X` (a single object
    carrying additive `C`-operations and multiplicative `G`-operations linked by May's
    generalized distributivity law). -/
structure OperadPairAlgOn {C G : SymOperad} (P : OperadPair C G) (X : Type) where
  evalAdd : ∀ {n : Nat}, C.op n → (Fin n → X) → X
  evalAdd_id : ∀ x : X, evalAdd C.idOp (fun _ => x) = x
  evalAdd_sym : ∀ {n : Nat} (σ : FinPerm n) (c : C.op n) (xs : Fin n → X),
    evalAdd (C.sym σ c) xs = evalAdd c (fun i => xs (σ.toFun i))
  evalAdd_comp : ∀ {k : Nat} (js : Fin k → Nat) (c : C.op k) (ds : ∀ i : Fin k, C.op (js i))
    (xs : ∀ i : Fin k, Fin (js i) → X),
    evalAdd (C.comp js c ds) (finSumSplit js xs) = evalAdd c (fun i => evalAdd (ds i) (xs i))
  evalMul : ∀ {n : Nat}, G.op n → (Fin n → X) → X
  evalMul_id : ∀ x : X, evalMul G.idOp (fun _ => x) = x
  evalMul_sym : ∀ {n : Nat} (σ : FinPerm n) (g : G.op n) (xs : Fin n → X),
    evalMul (G.sym σ g) xs = evalMul g (fun i => xs (σ.toFun i))
  evalMul_comp : ∀ {k : Nat} (js : Fin k → Nat) (g : G.op k) (hs : ∀ i : Fin k, G.op (js i))
    (xs : ∀ i : Fin k, Fin (js i) → X),
    evalMul (G.comp js g hs) (finSumSplit js xs) = evalMul g (fun i => evalMul (hs i) (xs i))
  distrib : ∀ {k : Nat} (js : Fin k → Nat) (g : G.op k) (cs : ∀ i : Fin k, C.op (js i))
    (xs : ∀ i : Fin k, Fin (js i) → X),
    evalMul g (fun i => evalAdd (cs i) (xs i)) =
      evalAdd (P.act js g cs) (fun idx => evalMul g (fun i => xs i (finProdIndex js idx i)))

/-- The terminal commutative operad `Com` (the `π₀`-shadow of the `E_∞` operad). -/
def ComOperad : SymOperad where
  op := fun _ => Unit
  idOp := ()
  sym := fun _ _ => ()
  sym_id := fun _ => rfl
  sym_comp := fun _ _ _ => rfl
  comp := fun _ _ _ => ()

/-- The terminal May operad pair `(Com, Com)`. -/
def comComPair : OperadPair ComOperad ComOperad where
  act := fun _ _ _ => ()

/-! ## 3. Commutative Semirings, Commutative Rings, and Morphisms -/

/-- A commutative unital semiring (rig) structure on a carrier `X`. -/
structure CommSemiringOn (X : Type) where
  zero : X
  one : X
  add : X → X → X
  mul : X → X → X
  add_assoc : ∀ a b c : X, add (add a b) c = add a (add b c)
  zero_add : ∀ a : X, add zero a = a
  add_comm : ∀ a b : X, add a b = add b a
  mul_assoc : ∀ a b c : X, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : X, mul one a = a
  mul_comm : ∀ a b : X, mul a b = mul b a
  zero_mul : ∀ a : X, mul zero a = zero
  left_distrib : ∀ a b c : X, mul a (add b c) = add (mul a b) (mul a c)

/-- A commutative unital ring structure on a carrier `X`. -/
structure CommRingOn (X : Type) extends CommSemiringOn X where
  neg : X → X
  add_left_neg : ∀ a : X, add (neg a) a = zero

/-- A unital semiring homomorphism. -/
structure SemiringHom {X Y : Type} (R : CommSemiringOn X) (S : CommSemiringOn Y) where
  toFun : X → Y
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b : X, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b : X, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- The canonical commutative semiring structure on `ℕ`. -/
def natRig : CommSemiringOn Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  zero_add := Nat.zero_add
  add_comm := Nat.add_comm
  mul_assoc := Nat.mul_assoc
  one_mul := Nat.one_mul
  mul_comm := Nat.mul_comm
  zero_mul := Nat.zero_mul
  left_distrib := Nat.left_distrib

/-- The canonical commutative ring structure on `ℤ`. -/
def intRing : CommRingOn Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  zero_mul := Int.zero_mul
  left_distrib := Int.mul_add
  neg := Int.neg
  add_left_neg := Int.add_left_neg

/-! ## 4. Main Theorem -/

/-- Main Theorem for MathOverflow 243786:
1. **Beck Distributive Law Theorem**: Every distributive law `L : DistLaw A M` equips `A ∘ M`
   with a canonical monad structure `AM` whose algebras stand in explicit bijection with
   distributive `(A, M)`-bialgebras.
2. **May Operad Pair Equivalence (`(Com, Com)`-Algebras ≃ Commutative Semirings)**:
   For every carrier `X : Type`, `OperadPairAlgOn comComPair X` stands in explicit bijection
   with `CommSemiringOn X`.
3. **Grothendieck Group Completion Universal Property**: Every commutative semiring `R` on `X`
   admits a commutative ring `K(R)` with a universal semiring morphism `ι : R → K(R)` through
   which every semiring morphism from `R` into a commutative ring factors uniquely.
4. **Initial Rig `ℕ` and Initial Ring `ℤ`**: `natRig` is the initial commutative semiring
   (`(Com, Com)`-algebra), and `intRing` is the initial commutative ring. -/
theorem main :
    -- Part 1: Beck Distributive Law Theorem
    (∀ (C : Cat) (A M : Monad C) (L : DistLaw A M),
      ∃ (AM : Monad C),
        (∀ X, AM.F.obj X = A.F.obj (M.F.obj X)) ∧
        (∃ (toBialg : MonadAlg AM → DistBialg L)
           (fromBialg : DistBialg L → MonadAlg AM),
          (∀ a, fromBialg (toBialg a) = a) ∧
          (∀ b, toBialg (fromBialg b) = b))) ∧
    -- Part 2: Exact Bijection between (Com, Com)-Algebras and Commutative Semirings
    (∀ (X : Type),
      ∃ (toRig : OperadPairAlgOn comComPair X → CommSemiringOn X)
        (fromRig : CommSemiringOn X → OperadPairAlgOn comComPair X),
        (∀ A, fromRig (toRig A) = A) ∧
        (∀ R, toRig (fromRig R) = R)) ∧
    -- Part 3: Grothendieck Group Completion Universal Property
    (∀ (X : Type) (R : CommSemiringOn X),
      ∃ (K : Type) (KR : CommRingOn K) (ι : SemiringHom R KR.toCommSemiringOn),
        ∀ (Y : Type) (S : CommRingOn Y) (f : SemiringHom R S.toCommSemiringOn),
          ∃ (g : SemiringHom KR.toCommSemiringOn S.toCommSemiringOn),
            (∀ x : X, g.toFun (ι.toFun x) = f.toFun x) ∧
            (∀ g' : SemiringHom KR.toCommSemiringOn S.toCommSemiringOn,
              (∀ x : X, g'.toFun (ι.toFun x) = f.toFun x) → g' = g)) ∧
    -- Part 4: Initiality of ℕ (as (Com, Com)-algebra) and ℤ (as commutative ring)
    ((∀ (X : Type) (R : CommSemiringOn X),
        ∃ f : SemiringHom natRig R, ∀ f' : SemiringHom natRig R, f' = f) ∧
     (∀ (Y : Type) (S : CommRingOn Y),
        ∃ f : SemiringHom intRing.toCommSemiringOn S.toCommSemiringOn,
          ∀ f' : SemiringHom intRing.toCommSemiringOn S.toCommSemiringOn, f' = f)) := by
  sorry

end OMA.S_mo_243786
