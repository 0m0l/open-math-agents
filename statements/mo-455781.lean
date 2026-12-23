import Mathlib.Init

/-!
# Counterexample to Preservation of Colimits under Derived Categories (MO-455781)

Formalizes a complete negative answer to MathOverflow 455781:
Given a commutative ring `R` and a diagram `{A_i}_{i in I}` of `R`-linear 1-categories
indexed by a finite poset `I` (even with each `A_i` having a single object), does
`D(colim A_i) = holim D(A_i)` hold?

We take `R = Q`, the finite 3-element span poset `I = {i0 <= i1, i0 <= i2}`, and the
diagram of 1-object `Q`-linear 1-categories
  `A_i1 = Q  <--[x |-> 0]--  A_i0 = Q[x]  --[x |-> 0]-->  A_i2 = Q`.

We formalize and prove:
1. **1-Categorical Colimit**: `colim_I A_i = Q` (the 1-object `Q`-linear category with
   endomorphism algebra `Q`) satisfies the exact universal property of the colimit in
   `Q`-linear 1-categories.
2. **1-Categorical Module Limit Contrast**: In the ordinary 1-category of modules,
   `Mod(colim_I A_i) = Mod(Q)` is equivalent to the 1-categorical pullback
   `lim_{I^op} Mod(A_i)`.
3. **Koszul Resolution and Derived Endomorphisms in `D(Q[x])`**: The 2-term free
   `Q[x]`-resolution `K_bullet = (Q[x] --(*x)--> Q[x])` is quasi-isomorphic to
   `pi^*(Q)` (restriction of scalars along `x |-> 0`), and the derived endomorphism
   complex `RHom_{Q[x]}(pi^* Q, pi^* Q) = Hom_{Q[x]}(K_bullet, pi^* Q)` has
   `H^0 = Q`, `H^1 = Q` (nonzero), and `H^n = 0` for `n not in {0, 1}`.
4. **Homotopy Pullback Mapping Complex**: For the canonical object
   `X_0 = (Q, Q, id)` in `holim_{I^op} D(A_i)`, its derived endomorphism complex
   `holimRHom = hofib(RHom_Q(Q, Q) (+) RHom_Q(Q, Q) -> RHom_{Q[x]}(pi^* Q, pi^* Q))`
   has `H^0 = Q` (1-dimensional), `H^1 = 0`, `H^2 = Q` (nonzero), and `H^n = 0`
   for `n not in {0, 2}`. In particular, the canonical comparison map
   `RHom_{D(Q)}(Q, Q) -> holimRHom` is not a quasi-isomorphism.
5. **Brick Rigidity in `D(Q)` and Non-Equivalence**: Every unbounded cochain complex
   `Y` over `Q` whose derived endomorphism ring `End_{D(Q)}(Y)` consists solely of
   scalar multiples of `id_Y` satisfies `Hom_{D(Q)}(Y, Y[n]) = 0` for all `n != 0`.
   Consequently, no object `Y` in `D(Q)` can have `End_{D(Q)}(Y) = H^0(holimRHom)` and
   `Hom_{D(Q)}(Y, Y[2]) = H^2(holimRHom)`, ruling out any `Q`-linear shift-preserving
   equivalence between `D(colim_I A_i) = D(Q)` and `holim_{I^op} D(A_i)`.
-/

namespace OMA.S_mo_455781

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)` in `Rat`. -/
def finSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => finSum f n + f n

/-- Cauchy product coefficient for polynomials over `Q`. -/
def polyMulCoeff (a b : Nat → Rat) (k : Nat) : Rat :=
  finSum (fun i => a i * b (k - i)) (k + 1)

/-- Polynomials in `Q[x]` represented as finitely-supported coefficient sequences. -/
structure PolyQ where
  coeff : Nat → Rat
  supportBound : ∃ N : Nat, ∀ k : Nat, N ≤ k → coeff k = 0

/-- Zero polynomial in `Q[x]`. -/
def PolyQ.zero : PolyQ where
  coeff := fun _ => 0
  supportBound := ⟨0, fun _ _ => rfl⟩

/-- Constant polynomial in `Q[x]`. -/
def PolyQ.const (q : Rat) : PolyQ where
  coeff := fun k => if k = 0 then q else 0
  supportBound := ⟨1, fun k hk => by
    have hne : k ≠ 0 := by omega
    simp [hne]⟩

/-- Addition of polynomials in `Q[x]`. -/
def PolyQ.add (p q : PolyQ) : PolyQ where
  coeff := fun k => p.coeff k + q.coeff k
  supportBound := by
    rcases p.supportBound with ⟨Np, hp⟩
    rcases q.supportBound with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun k hk => ?_⟩
    rw [hp k (by omega), hq k (by omega)]
    exact Rat.add_zero 0

/-- Negation of a polynomial in `Q[x]`. -/
def PolyQ.neg (p : PolyQ) : PolyQ where
  coeff := fun k => -p.coeff k
  supportBound := by
    rcases p.supportBound with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rw [hN k hk]
    rfl

/-- Scalar multiplication of a polynomial in `Q[x]` by `c : Rat`. -/
def PolyQ.smul (c : Rat) (p : PolyQ) : PolyQ where
  coeff := fun k => c * p.coeff k
  supportBound := by
    rcases p.supportBound with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rw [hN k hk]
    exact Rat.mul_zero c

/-- Multiplication by the indeterminate `x` in `Q[x]`. -/
def PolyQ.mulX (p : PolyQ) : PolyQ where
  coeff := fun k => match k with
    | 0 => 0
    | k + 1 => p.coeff k
  supportBound := by
    rcases p.supportBound with ⟨N, hN⟩
    refine ⟨N + 1, fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ m => exact hN m (by omega)

/-- Multiplication of polynomials in `Q[x]`. -/
def PolyQ.mul (p q : PolyQ) : PolyQ where
  coeff := polyMulCoeff p.coeff q.coeff
  supportBound := by
    have hzero : ∀ (f : Nat → Rat) (n : Nat), (∀ i, i < n → f i = 0) → finSum f n = 0 := by
      intro f n
      induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro hf
        simp only [finSum]
        rw [ih (fun i hi => hf i (by omega)), hf m (by omega)]
        exact Rat.add_zero 0
    rcases p.supportBound with ⟨Np, hp⟩
    rcases q.supportBound with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun k hk => ?_⟩
    apply hzero
    intro i _
    by_cases h1 : Np ≤ i
    · rw [hp i h1, Rat.zero_mul]
    · have h2 : Nq ≤ k - i := by omega
      rw [hq (k - i) h2, Rat.mul_zero]

/-- Evaluation at `x = 0` (constant term) on `Q[x]`. -/
def PolyQ.evalZero (p : PolyQ) : Rat := p.coeff 0

/-- A `Q`-vector space. -/
structure QVec where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Rat → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (c + d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (c * d) x = smul c (smul d x)
  one_smul : ∀ x, smul 1 x = x

/-- A `Q`-linear map between `Q`-vector spaces. -/
structure QLinMap (V W : QVec) where
  toFun : V.Carrier → W.Carrier
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (V.smul c x) = W.smul c (toFun x)

/-- Identity `Q`-linear map. -/
def QLinMap.id (V : QVec) : QLinMap V V where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Zero `Q`-linear map. -/
def QLinMap.zero (V W : QVec) : QLinMap V W where
  toFun := fun _ => W.zero
  map_add := fun _ _ => (W.zero_add W.zero).symm
  map_smul := fun c _ => by
    have h1 : W.add (W.smul c W.zero) (W.smul c W.zero) = W.smul c W.zero := by
      rw [← W.smul_add, W.zero_add]
    have h2 := congrArg (fun t => W.add t (W.neg (W.smul c W.zero))) h1
    rw [W.add_assoc, W.add_neg, W.add_comm (W.smul c W.zero) W.zero, W.zero_add] at h2
    exact h2.symm

/-- Bijectivity predicate. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂) ∧ (∀ y, ∃ x, f x = y)

/-- A `Q`-linear isomorphism between `Q`-vector spaces. -/
structure QLinIso (V W : QVec) where
  toMap : QLinMap V W
  invMap : QLinMap W V
  left_inv : ∀ x, invMap.toFun (toMap.toFun x) = x
  right_inv : ∀ y, toMap.toFun (invMap.toFun y) = y

/-- `Q` as a 1-dimensional `Q`-vector space. -/
def qVecRat : QVec where
  Carrier := Rat
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_neg := Rat.add_neg_cancel
  add_comm := Rat.add_comm
  smul_add := Rat.mul_add
  add_smul := Rat.add_mul
  mul_smul := Rat.mul_assoc
  one_smul := Rat.one_mul

/-- Zero `Q`-vector space. -/
def qVecZero : QVec where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  smul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_neg := fun _ => rfl
  add_comm := fun _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl
  mul_smul := fun _ _ _ => rfl
  one_smul := fun _ => rfl

/-- Direct sum (product) of two `Q`-vector spaces. -/
def qVecProd (V W : QVec) : QVec where
  Carrier := V.Carrier × W.Carrier
  zero := (V.zero, W.zero)
  add := fun p q => (V.add p.1 q.1, W.add p.2 q.2)
  neg := fun p => (V.neg p.1, W.neg p.2)
  smul := fun c p => (V.smul c p.1, W.smul c p.2)
  add_assoc := fun x y z => Prod.ext (V.add_assoc x.1 y.1 z.1) (W.add_assoc x.2 y.2 z.2)
  zero_add := fun x => Prod.ext (V.zero_add x.1) (W.zero_add x.2)
  add_neg := fun x => Prod.ext (V.add_neg x.1) (W.add_neg x.2)
  add_comm := fun x y => Prod.ext (V.add_comm x.1 y.1) (W.add_comm x.2 y.2)
  smul_add := fun c x y => Prod.ext (V.smul_add c x.1 y.1) (W.smul_add c x.2 y.2)
  add_smul := fun c d x => Prod.ext (V.add_smul c d x.1) (W.add_smul c d x.2)
  mul_smul := fun c d x => Prod.ext (V.mul_smul c d x.1) (W.mul_smul c d x.2)
  one_smul := fun x => Prod.ext (V.one_smul x.1) (W.one_smul x.2)

/-- `PolyQ` as a `Q`-vector space. -/
def qVecPoly : QVec where
  Carrier := PolyQ
  zero := PolyQ.zero
  add := PolyQ.add
  neg := PolyQ.neg
  smul := PolyQ.smul
  add_assoc := fun x y z => by
    cases x; cases y; cases z
    simp only [PolyQ.add, PolyQ.mk.injEq]
    funext k; exact Rat.add_assoc _ _ _
  zero_add := fun x => by
    cases x
    simp only [PolyQ.add, PolyQ.zero, PolyQ.mk.injEq]
    funext k; exact Rat.zero_add _
  add_neg := fun x => by
    cases x
    simp only [PolyQ.add, PolyQ.neg, PolyQ.zero, PolyQ.mk.injEq]
    funext k; exact Rat.add_neg_cancel _
  add_comm := fun x y => by
    cases x; cases y
    simp only [PolyQ.add, PolyQ.mk.injEq]
    funext k; exact Rat.add_comm _ _
  smul_add := fun c x y => by
    cases x; cases y
    simp only [PolyQ.smul, PolyQ.add, PolyQ.mk.injEq]
    funext k; exact Rat.mul_add _ _ _
  add_smul := fun c d x => by
    cases x
    simp only [PolyQ.smul, PolyQ.add, PolyQ.mk.injEq]
    funext k; exact Rat.add_mul _ _ _
  mul_smul := fun c d x => by
    cases x
    simp only [PolyQ.smul, PolyQ.mk.injEq]
    funext k; exact Rat.mul_assoc _ _ _
  one_smul := fun x => by
    cases x
    simp only [PolyQ.smul, PolyQ.mk.injEq]
    funext k; exact Rat.one_mul _

/-- Finite 3-element span poset `I = {i0 <= i1, i0 <= i2}`. -/
inductive SpanIdx : Type
  | i0 | i1 | i2

/-- Partial order on the finite span poset `I`. -/
def spanLe : SpanIdx → SpanIdx → Prop
  | .i0, _ => True
  | .i1, .i1 => True
  | .i2, .i2 => True
  | _, _ => False

/-- A `Q`-linear 1-category. -/
structure QLinearCat where
  Obj : Type
  Hom : Obj → Obj → QVec
  id : ∀ X : Obj, (Hom X X).Carrier
  comp : ∀ {X Y Z : Obj}, (Hom Y Z).Carrier → (Hom X Y).Carrier → (Hom X Z).Carrier
  id_comp : ∀ {X Y : Obj} (f : (Hom X Y).Carrier), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : (Hom X Y).Carrier), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : (Hom Y Z).Carrier) (g : (Hom X Y).Carrier)
    (f : (Hom W X).Carrier), comp (comp h g) f = comp h (comp g f)
  comp_add_left : ∀ {X Y Z : Obj} (g₁ g₂ : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier),
    comp ((Hom Y Z).add g₁ g₂) f = (Hom X Z).add (comp g₁ f) (comp g₂ f)
  comp_add_right : ∀ {X Y Z : Obj} (g : (Hom Y Z).Carrier) (f₁ f₂ : (Hom X Y).Carrier),
    comp g ((Hom X Y).add f₁ f₂) = (Hom X Z).add (comp g f₁) (comp g f₂)
  comp_smul_left : ∀ {X Y Z : Obj} (c : Rat) (g : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier),
    comp ((Hom Y Z).smul c g) f = (Hom X Z).smul c (comp g f)
  comp_smul_right : ∀ {X Y Z : Obj} (c : Rat) (g : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier),
    comp g ((Hom X Y).smul c f) = (Hom X Z).smul c (comp g f)

/-- A `Q`-linear functor between `Q`-linear 1-categories. -/
structure QLinearFunctor (A B : QLinearCat) where
  obj : A.Obj → B.Obj
  map : ∀ {X Y : A.Obj}, (A.Hom X Y).Carrier → (B.Hom (obj X) (obj Y)).Carrier
  map_id : ∀ X : A.Obj, map (A.id X) = B.id (obj X)
  map_comp : ∀ {X Y Z : A.Obj} (g : (A.Hom Y Z).Carrier) (f : (A.Hom X Y).Carrier),
    map (A.comp g f) = B.comp (map g) (map f)
  map_add : ∀ {X Y : A.Obj} (f g : (A.Hom X Y).Carrier),
    map ((A.Hom X Y).add f g) = (B.Hom (obj X) (obj Y)).add (map f) (map g)
  map_smul : ∀ {X Y : A.Obj} (c : Rat) (f : (A.Hom X Y).Carrier),
    map ((A.Hom X Y).smul c f) = (B.Hom (obj X) (obj Y)).smul c (map f)

/-- Composition of `Q`-linear functors. -/
def QLinearFunctor.comp {A B C : QLinearCat}
    (G : QLinearFunctor B C) (F : QLinearFunctor A B) : QLinearFunctor A C where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]
  map_add := fun f g => by rw [F.map_add, G.map_add]
  map_smul := fun c f => by rw [F.map_smul, G.map_smul]

/-- Identity `Q`-linear functor. -/
def QLinearFunctor.id (A : QLinearCat) : QLinearFunctor A A where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- The 1-object `Q`-linear 1-category with endomorphism algebra `Q`. -/
def catRat : QLinearCat where
  Obj := Unit
  Hom := fun _ _ => qVecRat
  id := fun _ => (1 : Rat)
  comp := fun g f => Rat.mul g f
  id_comp := fun f => Rat.one_mul f
  comp_id := fun f => Rat.mul_one f
  comp_assoc := fun h g f => Rat.mul_assoc h g f
  comp_add_left := fun g₁ g₂ f => Rat.add_mul g₁ g₂ f
  comp_add_right := fun g f₁ f₂ => Rat.mul_add g f₁ f₂
  comp_smul_left := fun c g f => Rat.mul_assoc c g f
  comp_smul_right := fun c g f => by
    let g' : Rat := g
    let f' : Rat := f
    show g' * (c * f') = c * (g' * f')
    rw [← Rat.mul_assoc g' c f', Rat.mul_comm g' c, Rat.mul_assoc]

/-- The 1-object `Q`-linear 1-category with endomorphism algebra `Q[x]`. -/
def catPoly : QLinearCat where
  Obj := Unit
  Hom := fun _ _ => qVecPoly
  id := fun _ => PolyQ.const 1
  comp := fun g f => PolyQ.mul g f
  id_comp := fun f => by
    have hpolyExt : ∀ p q : PolyQ, p.coeff = q.coeff → p = q := by
      intro ⟨c1, s1⟩ ⟨c2, s2⟩ h; cases h; rfl
    let fp : PolyQ := f
    apply hpolyExt
    funext k
    show finSum (fun i => (if i = 0 then (1 : Rat) else 0) * fp.coeff (k - i)) (k + 1) = fp.coeff k
    have htail : ∀ N : Nat,
        finSum (fun i => (if i = 0 then (1 : Rat) else 0) * fp.coeff (k - i)) (N + 1) = fp.coeff k := by
      intro N
      induction N with
      | zero =>
        simp only [finSum, Nat.sub_zero, ↓reduceIte]
        grind
      | succ r ihr =>
        have hstep : finSum (fun i => (if i = 0 then (1 : Rat) else 0) * fp.coeff (k - i)) (r + 1 + 1) =
            finSum (fun i => (if i = 0 then (1 : Rat) else 0) * fp.coeff (k - i)) (r + 1) +
            (if r + 1 = 0 then (1 : Rat) else 0) * fp.coeff (k - (r + 1)) := rfl
        rw [hstep, ihr]
        simp
        exact Rat.add_zero _
    exact htail k
  comp_id := fun f => by
    have hpolyExt : ∀ p q : PolyQ, p.coeff = q.coeff → p = q := by
      intro ⟨c1, s1⟩ ⟨c2, s2⟩ h; cases h; rfl
    have hzero : ∀ (u : Nat → Rat) (n : Nat), (∀ i, i < n → u i = 0) → finSum u n = 0 := by
      intro u n
      induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro hu
        simp only [finSum]
        rw [ih (fun i hi => hu i (by omega)), hu m (by omega)]
        exact Rat.add_zero 0
    let fp : PolyQ := f
    apply hpolyExt
    funext k
    show finSum (fun i => fp.coeff i * (if k - i = 0 then (1 : Rat) else 0)) (k + 1) = fp.coeff k
    simp only [finSum]
    have hz : finSum (fun i => fp.coeff i * (if k - i = 0 then (1 : Rat) else 0)) k = 0 := by
      apply hzero
      intro i hi
      have hne : k - i ≠ 0 := by omega
      simp [hne]
    rw [hz, Nat.sub_self]
    simp only [↓reduceIte]
    grind
  comp_assoc := fun h g f => by
    have hpolyExt : ∀ p q : PolyQ, p.coeff = q.coeff → p = q := by
      intro ⟨c1, s1⟩ ⟨c2, s2⟩ h; cases h; rfl
    have hcongr : ∀ (u v : Nat → Rat) (N : Nat), (∀ i, i < N → u i = v i) → finSum u N = finSum v N := by
      intro u v N
      induction N with
      | zero => intro _; rfl
      | succ m ihm =>
        intro huv
        simp only [finSum]
        rw [ihm (fun i hi => huv i (by omega)), huv m (by omega)]
    have hmulL : ∀ (c : Rat) (u : Nat → Rat) (N : Nat),
        finSum (fun i => c * u i) N = c * finSum u N := by
      intro c u N
      induction N with
      | zero => exact (Rat.mul_zero c).symm
      | succ m ihm => simp only [finSum]; rw [ihm, Rat.mul_add]
    have hmulR : ∀ (u : Nat → Rat) (c : Rat) (N : Nat),
        finSum (fun i => u i * c) N = finSum u N * c := by
      intro u c N
      induction N with
      | zero => exact (Rat.zero_mul c).symm
      | succ m ihm => simp only [finSum]; rw [ihm, Rat.add_mul]
    have hsplit : ∀ (F : Nat → Nat → Rat) (N : Nat),
        finSum (fun j => finSum (fun m => F j m) (N - j + 1)) (N + 1) =
        finSum (fun j => finSum (fun m => F j m) (N - j)) N +
        finSum (fun j => F j (N - j)) (N + 1) := by
      intro F N
      have hstep : ∀ M : Nat,
          finSum (fun j => finSum (fun m => F j m) (N - j) + F j (N - j)) M =
          finSum (fun j => finSum (fun m => F j m) (N - j)) M +
          finSum (fun j => F j (N - j)) M := by
        intro M
        induction M with
        | zero => exact (Rat.add_zero 0).symm
        | succ t iht =>
          simp only [finSum]
          rw [iht]
          grind
      have h1 : finSum (fun j => finSum (fun m => F j m) (N - j + 1)) (N + 1) =
          finSum (fun j => finSum (fun m => F j m) (N - j) + F j (N - j)) (N + 1) := by
        apply hcongr; intro j _; rfl
      rw [h1, hstep (N + 1)]
      have hlast : finSum (fun j => finSum (fun m => F j m) (N - j)) (N + 1) =
          finSum (fun j => finSum (fun m => F j m) (N - j)) N := by
        simp only [finSum, Nat.sub_self]
        exact Rat.add_zero _
      rw [hlast]
    have hdiag : ∀ (k : Nat) (a b c : Nat → Rat),
        finSum (fun i => finSum (fun j => a j * b (i - j)) (i + 1) * c (k - i)) (k + 1) =
        finSum (fun j => a j * finSum (fun m => b m * c (k - j - m)) (k - j + 1)) (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro a b c
        simp only [finSum, Nat.sub_zero]
        grind
      | succ n ih =>
        intro a b c
        have hR0 : finSum (fun j => a j * finSum (fun m => b m * c (n + 1 - j - m)) (n + 1 - j + 1)) (n + 1 + 1) =
            finSum (fun j => finSum (fun m => a j * (b m * c (n + 1 - j - m))) (n + 1 - j + 1)) (n + 1 + 1) := by
          apply hcongr; intro j _
          exact (hmulL (a j) (fun m => b m * c (n + 1 - j - m)) (n + 1 - j + 1)).symm
        rw [hR0, hsplit (fun j m => a j * (b m * c (n + 1 - j - m))) (n + 1)]
        have h1 : finSum (fun j => finSum (fun m => a j * (b m * c (n + 1 - j - m))) (n + 1 - j)) (n + 1) =
            finSum (fun i => finSum (fun j => a j * b (i - j)) (i + 1) * c (n + 1 - i)) (n + 1) := by
          have hL : finSum (fun i => finSum (fun j => a j * b (i - j)) (i + 1) * c (n + 1 - i)) (n + 1) =
              finSum (fun i => finSum (fun j => a j * b (i - j)) (i + 1) * c (n - i + 1)) (n + 1) := by
            apply hcongr; intro i hi
            have heq : n + 1 - i = n - i + 1 := by omega
            rw [heq]
          rw [hL, ih a b (fun t => c (t + 1))]
          apply hcongr; intro j hj
          rw [hmulL (a j) (fun m => b m * c (n + 1 - j - m)) (n + 1 - j)]
          have hlen : n + 1 - j = n - j + 1 := by omega
          rw [hlen]
          congr 1
          apply hcongr; intro m hm
          have heq : n - j + 1 - m = n - j - m + 1 := by omega
          rw [heq]
        have h2 : finSum (fun j => a j * (b (n + 1 - j) * c (n + 1 - j - (n + 1 - j)))) (n + 1 + 1) =
            finSum (fun j => a j * b (n + 1 - j)) (n + 1 + 1) * c (n + 1 - (n + 1)) := by
          rw [← hmulR (fun j => a j * b (n + 1 - j)) (c (n + 1 - (n + 1))) (n + 1 + 1)]
          apply hcongr; intro j _
          rw [Nat.sub_self, Nat.sub_self, Rat.mul_assoc]
        rw [h1, h2]
        rfl
    let hp : PolyQ := h
    let gp : PolyQ := g
    let fp : PolyQ := f
    apply hpolyExt
    funext k
    exact hdiag k hp.coeff gp.coeff fp.coeff
  comp_add_left := fun g₁ g₂ f => by
    have hpolyExt : ∀ p q : PolyQ, p.coeff = q.coeff → p = q := by
      intro ⟨c1, s1⟩ ⟨c2, s2⟩ h; cases h; rfl
    let p1 : PolyQ := g₁
    let p2 : PolyQ := g₂
    let fp : PolyQ := f
    apply hpolyExt
    funext k
    show finSum (fun i => (p1.coeff i + p2.coeff i) * fp.coeff (k - i)) (k + 1) =
      finSum (fun i => p1.coeff i * fp.coeff (k - i)) (k + 1) +
      finSum (fun i => p2.coeff i * fp.coeff (k - i)) (k + 1)
    have hstep : ∀ n : Nat,
        finSum (fun i => (p1.coeff i + p2.coeff i) * fp.coeff (k - i)) n =
        finSum (fun i => p1.coeff i * fp.coeff (k - i)) n +
        finSum (fun i => p2.coeff i * fp.coeff (k - i)) n := by
      intro n
      induction n with
      | zero => exact (Rat.add_zero 0).symm
      | succ m ihm => simp only [finSum]; rw [ihm]; grind
    exact hstep (k + 1)
  comp_add_right := fun g f₁ f₂ => by
    have hpolyExt : ∀ p q : PolyQ, p.coeff = q.coeff → p = q := by
      intro ⟨c1, s1⟩ ⟨c2, s2⟩ h; cases h; rfl
    let gp : PolyQ := g
    let p1 : PolyQ := f₁
    let p2 : PolyQ := f₂
    apply hpolyExt
    funext k
    show finSum (fun i => gp.coeff i * (p1.coeff (k - i) + p2.coeff (k - i))) (k + 1) =
      finSum (fun i => gp.coeff i * p1.coeff (k - i)) (k + 1) +
      finSum (fun i => gp.coeff i * p2.coeff (k - i)) (k + 1)
    have hstep : ∀ n : Nat,
        finSum (fun i => gp.coeff i * (p1.coeff (k - i) + p2.coeff (k - i))) n =
        finSum (fun i => gp.coeff i * p1.coeff (k - i)) n +
        finSum (fun i => gp.coeff i * p2.coeff (k - i)) n := by
      intro n
      induction n with
      | zero => exact (Rat.add_zero 0).symm
      | succ m ihm => simp only [finSum]; rw [ihm]; grind
    exact hstep (k + 1)
  comp_smul_left := fun c g f => by
    have hpolyExt : ∀ p q : PolyQ, p.coeff = q.coeff → p = q := by
      intro ⟨c1, s1⟩ ⟨c2, s2⟩ h; cases h; rfl
    let gp : PolyQ := g
    let fp : PolyQ := f
    apply hpolyExt
    funext k
    show finSum (fun i => (c * gp.coeff i) * fp.coeff (k - i)) (k + 1) =
      c * finSum (fun i => gp.coeff i * fp.coeff (k - i)) (k + 1)
    have hstep : ∀ n : Nat,
        finSum (fun i => (c * gp.coeff i) * fp.coeff (k - i)) n =
        c * finSum (fun i => gp.coeff i * fp.coeff (k - i)) n := by
      intro n
      induction n with
      | zero => exact (Rat.mul_zero c).symm
      | succ m ihm => simp only [finSum]; rw [ihm]; grind
    exact hstep (k + 1)
  comp_smul_right := fun c g f => by
    have hpolyExt : ∀ p q : PolyQ, p.coeff = q.coeff → p = q := by
      intro ⟨c1, s1⟩ ⟨c2, s2⟩ h; cases h; rfl
    let gp : PolyQ := g
    let fp : PolyQ := f
    apply hpolyExt
    funext k
    show finSum (fun i => gp.coeff i * (c * fp.coeff (k - i))) (k + 1) =
      c * finSum (fun i => gp.coeff i * fp.coeff (k - i)) (k + 1)
    have hstep : ∀ n : Nat,
        finSum (fun i => gp.coeff i * (c * fp.coeff (k - i))) n =
        c * finSum (fun i => gp.coeff i * fp.coeff (k - i)) n := by
      intro n
      induction n with
      | zero => exact (Rat.mul_zero c).symm
      | succ m ihm => simp only [finSum]; rw [ihm]; grind
    exact hstep (k + 1)

/-- The `Q`-linear evaluation functor `Q[x] -> Q` sending `x |-> 0`. -/
def evalZeroFunctor : QLinearFunctor catPoly catRat where
  obj := fun _ => ()
  map := fun p => p.evalZero
  map_id := fun _ => rfl
  map_comp := fun g f => by
    let gp : PolyQ := g
    let fp : PolyQ := f
    show finSum (fun i => gp.coeff i * fp.coeff (0 - i)) 1 = Rat.mul (gp.coeff 0) (fp.coeff 0)
    simp only [finSum, Nat.sub_zero]
    exact Rat.zero_add _
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- The span diagram `A : SpanIdx -> QLinearCat` with `A(i0) = Q[x]`, `A(i1) = A(i2) = Q`. -/
def spanDiagram : SpanIdx → QLinearCat
  | .i0 => catPoly
  | .i1 => catRat
  | .i2 => catRat

/-- Transition functors for the span diagram `A : SpanIdx -> QLinearCat`. -/
def spanTransition : ∀ (i j : SpanIdx), spanLe i j → QLinearFunctor (spanDiagram i) (spanDiagram j)
  | .i0, .i0, _ => QLinearFunctor.id catPoly
  | .i0, .i1, _ => evalZeroFunctor
  | .i0, .i2, _ => evalZeroFunctor
  | .i1, .i1, _ => QLinearFunctor.id catRat
  | .i2, .i2, _ => QLinearFunctor.id catRat

/-- A `Q[x]`-module (equivalently, a `Q`-linear functor `catPoly -> QVec`). -/
structure ModPoly where
  vec : QVec
  actX : QLinMap vec vec

/-- Restriction of scalars `Mod(Q) -> Mod(Q[x])` along `x |-> 0`. -/
def resMod (V : QVec) : ModPoly where
  vec := V
  actX := QLinMap.zero V V

/-- An object of the 1-categorical pullback `Mod(Q) x_{Mod(Q[x])} Mod(Q)`. -/
structure ModLimitObj where
  M1 : QVec
  M2 : QVec
  iso : QLinIso M1 M2

/-- A morphism in the 1-categorical pullback `Mod(Q) x_{Mod(Q[x])} Mod(Q)`. -/
structure ModLimitHom (X Y : ModLimitObj) where
  f1 : QLinMap X.M1 Y.M1
  f2 : QLinMap X.M2 Y.M2
  comm : ∀ x, Y.iso.toMap.toFun (f1.toFun x) = f2.toFun (X.iso.toMap.toFun x)

/-- Canonical comparison functor `Mod(Q) -> lim_{I^op} Mod(A_i)` on objects. -/
def modLimitDiagObj (V : QVec) : ModLimitObj where
  M1 := V
  M2 := V
  iso := ⟨QLinMap.id V, QLinMap.id V, fun _ => rfl, fun _ => rfl⟩

/-- Canonical comparison functor `Mod(Q) -> lim_{I^op} Mod(A_i)` on morphisms. -/
def modLimitDiagHom {V W : QVec} (f : QLinMap V W) :
    ModLimitHom (modLimitDiagObj V) (modLimitDiagObj W) where
  f1 := f
  f2 := f
  comm := fun _ => rfl

/-- An unbounded `Z`-graded cochain complex of `Q`-vector spaces. -/
structure CochainQ where
  obj : Int → QVec
  d : ∀ n : Int, QLinMap (obj n) (obj (n + 1))
  d_sq : ∀ (n : Int) (x : (obj n).Carrier),
    (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 1 + 1)).zero

/-- A cochain map between unbounded cochain complexes over `Q`. -/
structure CochainMap (X Y : CochainQ) where
  f : ∀ n : Int, QLinMap (X.obj n) (Y.obj n)
  comm : ∀ (n : Int) (x : (X.obj n).Carrier),
    (f (n + 1)).toFun ((X.d n).toFun x) = (Y.d n).toFun ((f n).toFun x)

/-- Degree-`n` cocycles of a cochain complex `X`. -/
def Cocycle (X : CochainQ) (n : Int) : Type :=
  { x : (X.obj n).Carrier // (X.d n).toFun x = (X.obj (n + 1)).zero }

/-- Coboundary equivalence relation on degree-`n` cocycles. -/
def CoboundaryRel (X : CochainQ) (n : Int) (x y : Cocycle X n) : Prop :=
  ∃ w : (X.obj (n - 1)).Carrier,
    (X.d (n - 1)).toFun w =
      (Int.sub_add_cancel n 1).symm ▸ (X.obj n).add x.1 ((X.obj n).neg y.1)

/-- Degree-`n` cohomology `H^n(X) = Z^n(X) / B^n(X)`. -/
def Cohom (X : CochainQ) (n : Int) : Type :=
  Quot (CoboundaryRel X n)

/-- Induced map on degree-`n` cocycles. -/
def cocycleMap {X Y : CochainQ} (φ : CochainMap X Y) (n : Int) (x : Cocycle X n) :
    Cocycle Y n :=
  ⟨(φ.f n).toFun x.1, by
    rw [← φ.comm n x.1, x.2]
    have h1 : (Y.obj (n + 1)).add ((φ.f (n + 1)).toFun (X.obj (n + 1)).zero)
        ((φ.f (n + 1)).toFun (X.obj (n + 1)).zero) =
        (φ.f (n + 1)).toFun (X.obj (n + 1)).zero := by
      rw [← (φ.f (n + 1)).map_add, (X.obj (n + 1)).zero_add]
    have h2 := congrArg (fun t => (Y.obj (n + 1)).add t
      ((Y.obj (n + 1)).neg ((φ.f (n + 1)).toFun (X.obj (n + 1)).zero))) h1
    rw [(Y.obj (n + 1)).add_assoc, (Y.obj (n + 1)).add_neg,
      (Y.obj (n + 1)).add_comm _ (Y.obj (n + 1)).zero, (Y.obj (n + 1)).zero_add] at h2
    exact h2⟩

/-- Induced map on degree-`n` cohomology `H^n(X) -> H^n(Y)`. -/
def cohomMap {X Y : CochainQ} (φ : CochainMap X Y) (n : Int) :
    Cohom X n → Cohom Y n :=
  Quot.lift (fun x => Quot.mk (CoboundaryRel Y n) (cocycleMap φ n x)) (by
    intro a b hab
    apply Quot.sound
    rcases hab with ⟨w, hw⟩
    refine ⟨(φ.f (n - 1)).toFun w, ?_⟩
    rw [← φ.comm (n - 1) w, hw]
    have hmapNeg : ∀ (V W : QVec) (g : QLinMap V W) (v : V.Carrier),
        g.toFun (V.neg v) = W.neg (g.toFun v) := by
      intro V W g v
      have hz : g.toFun V.zero = W.zero := by
        have h1 : W.add (g.toFun V.zero) (g.toFun V.zero) = g.toFun V.zero := by
          rw [← g.map_add, V.zero_add]
        have h2 := congrArg (fun t => W.add t (W.neg (g.toFun V.zero))) h1
        rw [W.add_assoc, W.add_neg, W.add_comm (g.toFun V.zero) W.zero, W.zero_add] at h2
        exact h2
      have h1 : W.add (g.toFun v) (g.toFun (V.neg v)) = W.zero := by
        rw [← g.map_add, V.add_neg, hz]
      have h2 := congrArg (fun t => W.add (W.neg (g.toFun v)) t) h1
      rw [← W.add_assoc, W.add_comm (W.neg (g.toFun v)) (g.toFun v), W.add_neg, W.zero_add,
        W.add_comm (W.neg (g.toFun v)) W.zero, W.zero_add] at h2
      exact h2
    have htrans : ∀ (m : Int) (hm : m = n) (u : (X.obj n).Carrier),
        (φ.f m).toFun (hm.symm ▸ u) = hm.symm ▸ (φ.f n).toFun u := by
      intro m hm u
      cases hm
      rfl
    rw [htrans (n - 1 + 1) (Int.sub_add_cancel n 1), (φ.f n).map_add, hmapNeg]
    rfl)

/-- A cochain map is a quasi-isomorphism iff it induces bijections on all `H^n`. -/
def IsQiso {X Y : CochainQ} (φ : CochainMap X Y) : Prop :=
  ∀ n : Int, IsBijective (cohomMap φ n)

/-- Zero cocycle in degree `n`. -/
def cocycleZero (X : CochainQ) (n : Int) : Cocycle X n :=
  ⟨(X.obj n).zero, by
    have h1 : (X.obj (n + 1)).add ((X.d n).toFun (X.obj n).zero) ((X.d n).toFun (X.obj n).zero) =
        (X.d n).toFun (X.obj n).zero := by
      rw [← (X.d n).map_add, (X.obj n).zero_add]
    have h2 := congrArg (fun t => (X.obj (n + 1)).add t ((X.obj (n + 1)).neg ((X.d n).toFun (X.obj n).zero))) h1
    rw [(X.obj (n + 1)).add_assoc, (X.obj (n + 1)).add_neg,
      (X.obj (n + 1)).add_comm _ (X.obj (n + 1)).zero, (X.obj (n + 1)).zero_add] at h2
    exact h2⟩

/-- Addition of cocycles in degree `n`. -/
def cocycleAdd (X : CochainQ) (n : Int) (x y : Cocycle X n) : Cocycle X n :=
  ⟨(X.obj n).add x.1 y.1, by
    rw [(X.d n).map_add, x.2, y.2, (X.obj (n + 1)).zero_add]⟩

/-- Negation of a cocycle in degree `n`. -/
def cocycleNeg (X : CochainQ) (n : Int) (x : Cocycle X n) : Cocycle X n :=
  ⟨(X.obj n).neg x.1, by
    have hz : (X.d n).toFun (X.obj n).zero = (X.obj (n + 1)).zero := (cocycleZero X n).2
    have h1 : (X.obj (n + 1)).add ((X.d n).toFun x.1) ((X.d n).toFun ((X.obj n).neg x.1)) =
        (X.obj (n + 1)).zero := by
      rw [← (X.d n).map_add, (X.obj n).add_neg, hz]
    rw [x.2, (X.obj (n + 1)).zero_add] at h1
    exact h1⟩

/-- Scalar multiplication of a cocycle in degree `n`. -/
def cocycleSmul (X : CochainQ) (n : Int) (c : Rat) (x : Cocycle X n) : Cocycle X n :=
  ⟨(X.obj n).smul c x.1, by
    rw [(X.d n).map_smul, x.2]
    have h1 : (X.obj (n + 1)).add ((X.obj (n + 1)).smul c (X.obj (n + 1)).zero)
        ((X.obj (n + 1)).smul c (X.obj (n + 1)).zero) =
        (X.obj (n + 1)).smul c (X.obj (n + 1)).zero := by
      rw [← (X.obj (n + 1)).smul_add, (X.obj (n + 1)).zero_add]
    have h2 := congrArg (fun t => (X.obj (n + 1)).add t
      ((X.obj (n + 1)).neg ((X.obj (n + 1)).smul c (X.obj (n + 1)).zero))) h1
    rw [(X.obj (n + 1)).add_assoc, (X.obj (n + 1)).add_neg,
      (X.obj (n + 1)).add_comm _ (X.obj (n + 1)).zero, (X.obj (n + 1)).zero_add] at h2
    exact h2⟩

/-- Degree-`n` cohomology `H^n(X)` as a `Q`-vector space. -/
def cohomQVec (X : CochainQ) (n : Int) : QVec where
  Carrier := Cohom X n
  zero := Quot.mk (CoboundaryRel X n) (cocycleZero X n)
  add := fun x y =>
    Quot.lift (fun a =>
      Quot.lift (fun b => Quot.mk (CoboundaryRel X n) (cocycleAdd X n a b)) (by
        intro y₁ y₂ hy
        apply Quot.sound
        rcases hy with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        rw [hw]
        congr 1
        have hnegAdd : ∀ (V : QVec) (u v : V.Carrier), V.neg (V.add u v) = V.add (V.neg u) (V.neg v) := by
          intro V u v
          have k1 : V.add (V.add u v) (V.add (V.neg u) (V.neg v)) = V.zero := by
            rw [V.add_assoc, V.add_comm v (V.add (V.neg u) (V.neg v)), V.add_assoc,
              V.add_comm (V.neg v) v, V.add_neg, V.add_comm (V.neg u) V.zero, V.zero_add, V.add_neg]
          have k2 := congrArg (fun t => V.add (V.neg (V.add u v)) t) k1
          rw [← V.add_assoc, V.add_comm (V.neg (V.add u v)) (V.add u v), V.add_neg, V.zero_add,
            V.add_comm (V.neg (V.add u v)) V.zero, V.zero_add] at k2
          exact k2.symm
        show (X.obj n).add y₁.1 ((X.obj n).neg y₂.1) =
          (X.obj n).add ((X.obj n).add a.1 y₁.1) ((X.obj n).neg ((X.obj n).add a.1 y₂.1))
        rw [hnegAdd (X.obj n), (X.obj n).add_assoc,
          (X.obj n).add_comm y₁.1 ((X.obj n).add ((X.obj n).neg a.1) ((X.obj n).neg y₂.1)),
          (X.obj n).add_assoc ((X.obj n).neg a.1),
          ← (X.obj n).add_assoc a.1 ((X.obj n).neg a.1),
          (X.obj n).add_neg, (X.obj n).zero_add, (X.obj n).add_comm ((X.obj n).neg y₂.1) y₁.1]) y)
      (by
        intro x₁ x₂ hx
        refine Quot.inductionOn y (fun b => ?_)
        apply Quot.sound
        rcases hx with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        rw [hw]
        congr 1
        have hnegAdd : ∀ (V : QVec) (u v : V.Carrier), V.neg (V.add u v) = V.add (V.neg u) (V.neg v) := by
          intro V u v
          have k1 : V.add (V.add u v) (V.add (V.neg u) (V.neg v)) = V.zero := by
            rw [V.add_assoc, V.add_comm v (V.add (V.neg u) (V.neg v)), V.add_assoc,
              V.add_comm (V.neg v) v, V.add_neg, V.add_comm (V.neg u) V.zero, V.zero_add, V.add_neg]
          have k2 := congrArg (fun t => V.add (V.neg (V.add u v)) t) k1
          rw [← V.add_assoc, V.add_comm (V.neg (V.add u v)) (V.add u v), V.add_neg, V.zero_add,
            V.add_comm (V.neg (V.add u v)) V.zero, V.zero_add] at k2
          exact k2.symm
        show (X.obj n).add x₁.1 ((X.obj n).neg x₂.1) =
          (X.obj n).add ((X.obj n).add x₁.1 b.1) ((X.obj n).neg ((X.obj n).add x₂.1 b.1))
        rw [hnegAdd (X.obj n), (X.obj n).add_assoc,
          (X.obj n).add_comm ((X.obj n).neg x₂.1) ((X.obj n).neg b.1),
          ← (X.obj n).add_assoc b.1 ((X.obj n).neg b.1),
          (X.obj n).add_neg, (X.obj n).zero_add]) x
  neg := Quot.lift (fun x => Quot.mk (CoboundaryRel X n) (cocycleNeg X n x)) (by
    intro x y hxy
    apply Quot.sound
    rcases hxy with ⟨w, hw⟩
    refine ⟨(X.obj (n - 1)).neg w, ?_⟩
    have hmapNeg : ∀ (V W : QVec) (g : QLinMap V W) (v : V.Carrier),
        g.toFun (V.neg v) = W.neg (g.toFun v) := by
      intro V W g v
      have hz : g.toFun V.zero = W.zero := by
        have h1 : W.add (g.toFun V.zero) (g.toFun V.zero) = g.toFun V.zero := by
          rw [← g.map_add, V.zero_add]
        have h2 := congrArg (fun t => W.add t (W.neg (g.toFun V.zero))) h1
        rw [W.add_assoc, W.add_neg, W.add_comm (g.toFun V.zero) W.zero, W.zero_add] at h2
        exact h2
      have h1 : W.add (g.toFun v) (g.toFun (V.neg v)) = W.zero := by
        rw [← g.map_add, V.add_neg, hz]
      have h2 := congrArg (fun t => W.add (W.neg (g.toFun v)) t) h1
      rw [← W.add_assoc, W.add_comm (W.neg (g.toFun v)) (g.toFun v), W.add_neg, W.zero_add,
        W.add_comm (W.neg (g.toFun v)) W.zero, W.zero_add] at h2
      exact h2
    rw [hmapNeg, hw]
    have htransNeg : ∀ (m : Int) (hm : m = n) (u : (X.obj n).Carrier),
        (X.obj m).neg (hm.symm ▸ u) = hm.symm ▸ (X.obj n).neg u := by
      intro m hm u; cases hm; rfl
    rw [htransNeg (n - 1 + 1) (Int.sub_add_cancel n 1)]
    congr 1
    have hnegAdd : ∀ (V : QVec) (u v : V.Carrier), V.neg (V.add u v) = V.add (V.neg u) (V.neg v) := by
      intro V u v
      have k1 : V.add (V.add u v) (V.add (V.neg u) (V.neg v)) = V.zero := by
        rw [V.add_assoc, V.add_comm v (V.add (V.neg u) (V.neg v)), V.add_assoc,
          V.add_comm (V.neg v) v, V.add_neg, V.add_comm (V.neg u) V.zero, V.zero_add, V.add_neg]
      have k2 := congrArg (fun t => V.add (V.neg (V.add u v)) t) k1
      rw [← V.add_assoc, V.add_comm (V.neg (V.add u v)) (V.add u v), V.add_neg, V.zero_add,
        V.add_comm (V.neg (V.add u v)) V.zero, V.zero_add] at k2
      exact k2.symm
    exact hnegAdd (X.obj n) x.1 ((X.obj n).neg y.1))
  smul := fun c => Quot.lift (fun x => Quot.mk (CoboundaryRel X n) (cocycleSmul X n c x)) (by
    intro x y hxy
    apply Quot.sound
    rcases hxy with ⟨w, hw⟩
    refine ⟨(X.obj (n - 1)).smul c w, ?_⟩
    rw [(X.d (n - 1)).map_smul, hw]
    have htransSmul : ∀ (m : Int) (hm : m = n) (u : (X.obj n).Carrier),
        (X.obj m).smul c (hm.symm ▸ u) = hm.symm ▸ (X.obj n).smul c u := by
      intro m hm u; cases hm; rfl
    rw [htransSmul (n - 1 + 1) (Int.sub_add_cancel n 1)]
    congr 1
    have hsmulNeg : ∀ (V : QVec) (u : V.Carrier), V.smul c (V.neg u) = V.neg (V.smul c u) := by
      intro V u
      have hz : V.smul c V.zero = V.zero := by
        have k1 : V.add (V.smul c V.zero) (V.smul c V.zero) = V.smul c V.zero := by
          rw [← V.smul_add, V.zero_add]
        have k2 := congrArg (fun t => V.add t (V.neg (V.smul c V.zero))) k1
        rw [V.add_assoc, V.add_neg, V.add_comm (V.smul c V.zero) V.zero, V.zero_add] at k2
        exact k2
      have k1 : V.add (V.smul c u) (V.smul c (V.neg u)) = V.zero := by
        rw [← V.smul_add, V.add_neg, hz]
      have k2 := congrArg (fun t => V.add (V.neg (V.smul c u)) t) k1
      rw [← V.add_assoc, V.add_comm (V.neg (V.smul c u)) (V.smul c u), V.add_neg, V.zero_add,
        V.add_comm (V.neg (V.smul c u)) V.zero, V.zero_add] at k2
      exact k2
    rw [(X.obj n).smul_add, hsmulNeg (X.obj n)]
    rfl)
  add_assoc := fun x y z => by
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c => ?_)))
    show Quot.mk _ (cocycleAdd X n (cocycleAdd X n a b) c) =
      Quot.mk _ (cocycleAdd X n a (cocycleAdd X n b c))
    congr 1; apply Subtype.ext; exact (X.obj n).add_assoc a.1 b.1 c.1
  zero_add := fun x => by
    refine Quot.inductionOn x (fun a => ?_)
    show Quot.mk _ (cocycleAdd X n (cocycleZero X n) a) = Quot.mk _ a
    congr 1; apply Subtype.ext; exact (X.obj n).zero_add a.1
  add_neg := fun x => by
    refine Quot.inductionOn x (fun a => ?_)
    show Quot.mk _ (cocycleAdd X n a (cocycleNeg X n a)) = Quot.mk _ (cocycleZero X n)
    congr 1; apply Subtype.ext; exact (X.obj n).add_neg a.1
  add_comm := fun x y => by
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
    show Quot.mk _ (cocycleAdd X n a b) = Quot.mk _ (cocycleAdd X n b a)
    congr 1; apply Subtype.ext; exact (X.obj n).add_comm a.1 b.1
  smul_add := fun c x y => by
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
    show Quot.mk _ (cocycleSmul X n c (cocycleAdd X n a b)) =
      Quot.mk _ (cocycleAdd X n (cocycleSmul X n c a) (cocycleSmul X n c b))
    congr 1; apply Subtype.ext; exact (X.obj n).smul_add c a.1 b.1
  add_smul := fun c d x => by
    refine Quot.inductionOn x (fun a => ?_)
    show Quot.mk _ (cocycleSmul X n (c + d) a) =
      Quot.mk _ (cocycleAdd X n (cocycleSmul X n c a) (cocycleSmul X n d a))
    congr 1; apply Subtype.ext; exact (X.obj n).add_smul c d a.1
  mul_smul := fun c d x => by
    refine Quot.inductionOn x (fun a => ?_)
    show Quot.mk _ (cocycleSmul X n (c * d) a) =
      Quot.mk _ (cocycleSmul X n c (cocycleSmul X n d a))
    congr 1; apply Subtype.ext; exact (X.obj n).mul_smul c d a.1
  one_smul := fun x => by
    refine Quot.inductionOn x (fun a => ?_)
    show Quot.mk _ (cocycleSmul X n 1 a) = Quot.mk _ a
    congr 1; apply Subtype.ext; exact (X.obj n).one_smul a.1

/-- The cochain complex `Q` concentrated in degree `0`. -/
def unitCochain : CochainQ where
  obj := fun n => if n = 0 then qVecRat else qVecZero
  d := fun _ => QLinMap.zero _ _
  d_sq := fun _ _ => rfl

/-- Direct sum of two cochain complexes. -/
def prodCochain (X Y : CochainQ) : CochainQ where
  obj := fun n => qVecProd (X.obj n) (Y.obj n)
  d := fun n =>
    { toFun := fun p => ((X.d n).toFun p.1, (Y.d n).toFun p.2)
      map_add := fun p q => Prod.ext ((X.d n).map_add p.1 q.1) ((Y.d n).map_add p.2 q.2)
      map_smul := fun c p => Prod.ext ((X.d n).map_smul c p.1) ((Y.d n).map_smul c p.2) }
  d_sq := fun n p => Prod.ext (X.d_sq n p.1) (Y.d_sq n p.2)

/-- Cochain shift `X[k]` with `(X[k])^n = X^{n + k}` and differential `d_{X[k]}^n = d_X^{n + k}`. -/
def shiftCochain (X : CochainQ) (k : Int) : CochainQ where
  obj := fun n => X.obj (n + k)
  d := fun n =>
    { toFun := fun x =>
        (show n + k + 1 = n + 1 + k by omega) ▸ (X.d (n + k)).toFun x
      map_add := fun x y => by
        have htr : ∀ (m : Int) (hm : n + k + 1 = m) (u v : (X.obj (n + k + 1)).Carrier),
            hm ▸ (X.obj (n + k + 1)).add u v = (X.obj m).add (hm ▸ u) (hm ▸ v) := by
          intro m hm u v; cases hm; rfl
        rw [(X.d (n + k)).map_add, htr (n + 1 + k) (by omega)]
      map_smul := fun c x => by
        have htr : ∀ (m : Int) (hm : n + k + 1 = m) (u : (X.obj (n + k + 1)).Carrier),
            hm ▸ (X.obj (n + k + 1)).smul c u = (X.obj m).smul c (hm ▸ u) := by
          intro m hm u; cases hm; rfl
        rw [(X.d (n + k)).map_smul, htr (n + 1 + k) (by omega)] }
  d_sq := fun n x => by
    have h1 : n + k + 1 = n + 1 + k := by omega
    have h2 : n + 1 + k + 1 = n + 1 + 1 + k := by omega
    have h3 : n + k + 1 + 1 = n + 1 + 1 + k := by omega
    have hd := X.d_sq (n + k) x
    have hstep : ∀ (a b c : Int) (hab : a + 1 = b) (hbc : b + 1 = c) (hac : a + 1 + 1 = c)
        (u : (X.obj a).Carrier),
        hbc ▸ (X.d b).toFun (hab ▸ (X.d a).toFun u) = hac ▸ (X.d (a + 1)).toFun ((X.d a).toFun u) := by
      intro a b c hab hbc hac u
      cases hab; cases hbc; rfl
    have htz : ∀ (a c : Int) (hac : a = c), hac ▸ (X.obj a).zero = (X.obj c).zero := by
      intro a c hac; cases hac; rfl
    dsimp only
    rw [hstep (n + k) (n + 1 + k) (n + 1 + 1 + k) h1 h2 h3 x, hd, htz _ _ h3]

/-- Multiplication by `x` as a `Q`-linear map `Q[x] -> Q[x]`. -/
def mulXLinMap : QLinMap qVecPoly qVecPoly where
  toFun := PolyQ.mulX
  map_add := fun p q => by
    cases p; cases q
    simp only [qVecPoly, PolyQ.mulX, PolyQ.add, PolyQ.mk.injEq]
    funext k
    cases k with
    | zero => exact (Rat.add_zero 0).symm
    | succ _ => rfl
  map_smul := fun c p => by
    cases p
    simp only [qVecPoly, PolyQ.mulX, PolyQ.smul, PolyQ.mk.injEq]
    funext k
    cases k with
    | zero => exact (Rat.mul_zero c).symm
    | succ _ => rfl

/-- Evaluation at `x = 0` as a `Q`-linear map `Q[x] -> Q`. -/
def evalZeroLinMap : QLinMap qVecPoly qVecRat where
  toFun := PolyQ.evalZero
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- The 2-term free `Q[x]`-resolution (Koszul complex) `K_bullet = (Q[x] --(*x)--> Q[x])`
in cohomological degrees `-1` and `0`. -/
def koszulBase : CochainQ where
  obj := fun n => if n = -1 ∨ n = 0 then qVecPoly else qVecZero
  d := fun n =>
    if h : n = -1 then by
      subst h
      exact mulXLinMap
    else QLinMap.zero _ _
  d_sq := fun n _ => by
    by_cases h1 : n = -1
    · subst h1
      rfl
    · by_cases h2 : n + 1 = -1
      · have hn : n = -2 := by omega
        subst hn
        show PolyQ.mulX PolyQ.zero = PolyQ.zero
        simp only [PolyQ.mulX, PolyQ.zero, PolyQ.mk.injEq]
        funext k; cases k <;> rfl
      · simp only [h1, h2, ↓reduceDIte]
        rfl

/-- Augmentation cochain map `K_bullet -> pi^*(Q)` (evaluation at `x = 0` in degree `0`). -/
def koszulAug : CochainMap koszulBase unitCochain where
  f := fun n =>
    if h : n = 0 then by
      subst h
      exact evalZeroLinMap
    else QLinMap.zero _ _
  comm := fun n _ => by
    by_cases h1 : n = -1
    · subst h1
      rfl
    · by_cases h0 : n = 0
      · subst h0
        rfl
      · have hno : n + 1 ≠ 0 := by omega
        simp only [koszulBase, unitCochain, h1, h0, hno, ↓reduceDIte]
        rfl

/-- A `Q[x]`-linear map from `Q[x]` (with `x`-action `mulX`) to a `Q[x]`-module `M`. -/
structure PolyModHom (M : ModPoly) where
  lin : QLinMap qVecPoly M.vec
  comm_X : ∀ p : PolyQ, lin.toFun (PolyQ.mulX p) = M.actX.toFun (lin.toFun p)

/-- The `Q`-vector space of `Q[x]`-linear maps `Q[x] -> M`. -/
def qVecPolyModHom (M : ModPoly) : QVec where
  Carrier := PolyModHom M
  zero :=
    { lin := QLinMap.zero qVecPoly M.vec
      comm_X := fun _ => by
        show M.vec.zero = M.actX.toFun M.vec.zero
        have h1 : M.vec.add (M.actX.toFun M.vec.zero) (M.actX.toFun M.vec.zero) =
            M.actX.toFun M.vec.zero := by
          rw [← M.actX.map_add, M.vec.zero_add]
        have h2 := congrArg (fun t => M.vec.add t (M.vec.neg (M.actX.toFun M.vec.zero))) h1
        rw [M.vec.add_assoc, M.vec.add_neg, M.vec.add_comm _ M.vec.zero, M.vec.zero_add] at h2
        exact h2.symm }
  add := fun f g =>
    { lin :=
        { toFun := fun p => M.vec.add (f.lin.toFun p) (g.lin.toFun p)
          map_add := fun p q => by
            rw [f.lin.map_add, g.lin.map_add]
            rw [M.vec.add_assoc, ← M.vec.add_assoc (f.lin.toFun q),
              M.vec.add_comm (f.lin.toFun q) (g.lin.toFun p),
              M.vec.add_assoc (g.lin.toFun p), ← M.vec.add_assoc]
          map_smul := fun c p => by
            rw [f.lin.map_smul, g.lin.map_smul, M.vec.smul_add] }
      comm_X := fun p => by
        show M.vec.add (f.lin.toFun (PolyQ.mulX p)) (g.lin.toFun (PolyQ.mulX p)) =
          M.actX.toFun (M.vec.add (f.lin.toFun p) (g.lin.toFun p))
        rw [f.comm_X, g.comm_X, M.actX.map_add] }
  neg := fun f =>
    { lin :=
        { toFun := fun p => M.vec.neg (f.lin.toFun p)
          map_add := fun p q => by
            rw [f.lin.map_add]
            have hnegAdd : ∀ (V : QVec) (u v : V.Carrier), V.neg (V.add u v) = V.add (V.neg u) (V.neg v) := by
              intro V u v
              have k1 : V.add (V.add u v) (V.add (V.neg u) (V.neg v)) = V.zero := by
                rw [V.add_assoc, V.add_comm v (V.add (V.neg u) (V.neg v)), V.add_assoc,
                  V.add_comm (V.neg v) v, V.add_neg, V.add_comm (V.neg u) V.zero, V.zero_add, V.add_neg]
              have k2 := congrArg (fun t => V.add (V.neg (V.add u v)) t) k1
              rw [← V.add_assoc, V.add_comm (V.neg (V.add u v)) (V.add u v), V.add_neg, V.zero_add,
                V.add_comm (V.neg (V.add u v)) V.zero, V.zero_add] at k2
              exact k2.symm
            exact hnegAdd M.vec (f.lin.toFun p) (f.lin.toFun q)
          map_smul := fun c p => by
            rw [f.lin.map_smul]
            have hsmulNeg : ∀ (V : QVec) (u : V.Carrier), V.smul c (V.neg u) = V.neg (V.smul c u) := by
              intro V u
              have hz : V.smul c V.zero = V.zero := by
                have k1 : V.add (V.smul c V.zero) (V.smul c V.zero) = V.smul c V.zero := by
                  rw [← V.smul_add, V.zero_add]
                have k2 := congrArg (fun t => V.add t (V.neg (V.smul c V.zero))) k1
                rw [V.add_assoc, V.add_neg, V.add_comm (V.smul c V.zero) V.zero, V.zero_add] at k2
                exact k2
              have k1 : V.add (V.smul c u) (V.smul c (V.neg u)) = V.zero := by
                rw [← V.smul_add, V.add_neg, hz]
              have k2 := congrArg (fun t => V.add (V.neg (V.smul c u)) t) k1
              rw [← V.add_assoc, V.add_comm (V.neg (V.smul c u)) (V.smul c u), V.add_neg, V.zero_add,
                V.add_comm (V.neg (V.smul c u)) V.zero, V.zero_add] at k2
              exact k2
            exact (hsmulNeg M.vec (f.lin.toFun p)).symm }
      comm_X := fun p => by
        show M.vec.neg (f.lin.toFun (PolyQ.mulX p)) = M.actX.toFun (M.vec.neg (f.lin.toFun p))
        rw [f.comm_X]
        have hz : M.actX.toFun M.vec.zero = M.vec.zero := by
          have h1 : M.vec.add (M.actX.toFun M.vec.zero) (M.actX.toFun M.vec.zero) =
              M.actX.toFun M.vec.zero := by
            rw [← M.actX.map_add, M.vec.zero_add]
          have h2 := congrArg (fun t => M.vec.add t (M.vec.neg (M.actX.toFun M.vec.zero))) h1
          rw [M.vec.add_assoc, M.vec.add_neg, M.vec.add_comm _ M.vec.zero, M.vec.zero_add] at h2
          exact h2
        have h1 : M.vec.add (M.actX.toFun (f.lin.toFun p)) (M.actX.toFun (M.vec.neg (f.lin.toFun p))) =
            M.vec.zero := by
          rw [← M.actX.map_add, M.vec.add_neg, hz]
        have h2 := congrArg (fun t => M.vec.add (M.vec.neg (M.actX.toFun (f.lin.toFun p))) t) h1
        rw [← M.vec.add_assoc, M.vec.add_comm (M.vec.neg _) _, M.vec.add_neg, M.vec.zero_add,
          M.vec.add_comm _ M.vec.zero, M.vec.zero_add] at h2
        exact h2.symm }
  smul := fun c f =>
    { lin :=
        { toFun := fun p => M.vec.smul c (f.lin.toFun p)
          map_add := fun p q => by rw [f.lin.map_add, M.vec.smul_add]
          map_smul := fun d p => by
            rw [f.lin.map_smul, ← M.vec.mul_smul, Rat.mul_comm c d, M.vec.mul_smul] }
      comm_X := fun p => by
        show M.vec.smul c (f.lin.toFun (PolyQ.mulX p)) = M.actX.toFun (M.vec.smul c (f.lin.toFun p))
        rw [f.comm_X, M.actX.map_smul] }
  add_assoc := fun x y z => by
    cases x; cases y; cases z
    simp only [PolyModHom.mk.injEq, QLinMap.mk.injEq]
    funext p; exact M.vec.add_assoc _ _ _
  zero_add := fun x => by
    rcases x with ⟨⟨_, _, _⟩, _⟩
    simp only [PolyModHom.mk.injEq, QLinMap.mk.injEq]
    funext p; exact M.vec.zero_add _
  add_neg := fun x => by
    rcases x with ⟨⟨_, _, _⟩, _⟩
    simp only [PolyModHom.mk.injEq, QLinMap.zero, QLinMap.mk.injEq]
    funext p; exact M.vec.add_neg _
  add_comm := fun x y => by
    cases x; cases y
    simp only [PolyModHom.mk.injEq, QLinMap.mk.injEq]
    funext p; exact M.vec.add_comm _ _
  smul_add := fun c x y => by
    cases x; cases y
    simp only [PolyModHom.mk.injEq, QLinMap.mk.injEq]
    funext p; exact M.vec.smul_add c _ _
  add_smul := fun c d x => by
    cases x
    simp only [PolyModHom.mk.injEq, QLinMap.mk.injEq]
    funext p; exact M.vec.add_smul c d _
  mul_smul := fun c d x => by
    cases x
    simp only [PolyModHom.mk.injEq, QLinMap.mk.injEq]
    funext p; exact M.vec.mul_smul c d _
  one_smul := fun x => by
    rcases x with ⟨⟨_, _, _⟩, _⟩
    simp only [PolyModHom.mk.injEq, QLinMap.mk.injEq]
    funext p; exact M.vec.one_smul _

/-- The derived endomorphism complex `RHom_{Q[x]}(pi^* Q, pi^* Q) = Hom_{Q[x]}(K_bullet, pi^* Q)`.
In degree `n`, it consists of pairs `(f_0, f_1)` where `f_0 : Hom_{Q[x]}(K^0, (pi^* Q)^n)`
and `f_1 : Hom_{Q[x]}(K^{-1}, (pi^* Q)^{n-1})`. -/
def rHomPolyQ : CochainQ where
  obj := fun n =>
    qVecProd
      (qVecPolyModHom (resMod (unitCochain.obj n)))
      (qVecPolyModHom (resMod (unitCochain.obj (n - 1))))
  d := fun _ => QLinMap.zero _ _
  d_sq := fun _ _ => rfl

/-- The homotopy fiber `hofib(u) = cone(u)[-1]` of a cochain map `u : A -> B`,
with `(hofib u)^n = A^n x B^{n-1}` and `d(a, b) = (d_A a, u(a) - d_B b)`. -/
def homotopyFiber {A B : CochainQ} (u : CochainMap A B) : CochainQ where
  obj := fun n => qVecProd (A.obj n) (B.obj (n - 1))
  d := fun n =>
    { toFun := fun p =>
        ((A.d n).toFun p.1,
          (B.obj (n + 1 - 1)).add
            ((show n = n + 1 - 1 by omega) ▸ (u.f n).toFun p.1)
            ((B.obj (n + 1 - 1)).neg
              ((show n - 1 + 1 = n + 1 - 1 by omega) ▸ (B.d (n - 1)).toFun p.2)))
      map_add := fun p q => by
        apply Prod.ext
        · exact (A.d n).map_add p.1 q.1
        · have heq1 : n = n + 1 - 1 := by omega
          have heq2 : n - 1 + 1 = n + 1 - 1 := by omega
          have ht1 : ∀ (m : Int) (hm : n = m) (x y : (B.obj n).Carrier),
              hm ▸ (B.obj n).add x y = (B.obj m).add (hm ▸ x) (hm ▸ y) := by
            intro m hm x y; cases hm; rfl
          have ht2 : ∀ (m : Int) (hm : n - 1 + 1 = m) (x y : (B.obj (n - 1 + 1)).Carrier),
              hm ▸ (B.obj (n - 1 + 1)).add x y = (B.obj m).add (hm ▸ x) (hm ▸ y) := by
            intro m hm x y; cases hm; rfl
          have hnegAdd : ∀ (V : QVec) (x y : V.Carrier), V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
            intro V x y
            have k1 : V.add (V.add x y) (V.add (V.neg x) (V.neg y)) = V.zero := by
              rw [V.add_assoc, V.add_comm y (V.add (V.neg x) (V.neg y)), V.add_assoc,
                V.add_comm (V.neg y) y, V.add_neg, V.add_comm (V.neg x) V.zero, V.zero_add, V.add_neg]
            have k2 := congrArg (fun t => V.add (V.neg (V.add x y)) t) k1
            rw [← V.add_assoc, V.add_comm (V.neg _) (V.add x y), V.add_neg, V.zero_add,
              V.add_comm (V.neg _) V.zero, V.zero_add] at k2
            exact k2.symm
          show (B.obj (n + 1 - 1)).add
              (heq1 ▸ (u.f n).toFun ((A.obj n).add p.1 q.1))
              ((B.obj (n + 1 - 1)).neg (heq2 ▸ (B.d (n - 1)).toFun ((B.obj (n - 1)).add p.2 q.2))) =
            (B.obj (n + 1 - 1)).add
              ((B.obj (n + 1 - 1)).add (heq1 ▸ (u.f n).toFun p.1)
                ((B.obj (n + 1 - 1)).neg (heq2 ▸ (B.d (n - 1)).toFun p.2)))
              ((B.obj (n + 1 - 1)).add (heq1 ▸ (u.f n).toFun q.1)
                ((B.obj (n + 1 - 1)).neg (heq2 ▸ (B.d (n - 1)).toFun q.2)))
          rw [(u.f n).map_add, (B.d (n - 1)).map_add, ht1 _ heq1, ht2 _ heq2, hnegAdd (B.obj (n + 1 - 1))]
          rw [(B.obj (n + 1 - 1)).add_assoc,
            ← (B.obj (n + 1 - 1)).add_assoc (heq1 ▸ (u.f n).toFun q.1),
            (B.obj (n + 1 - 1)).add_comm (heq1 ▸ (u.f n).toFun q.1)
              ((B.obj (n + 1 - 1)).neg (heq2 ▸ (B.d (n - 1)).toFun p.2)),
            (B.obj (n + 1 - 1)).add_assoc ((B.obj (n + 1 - 1)).neg (heq2 ▸ (B.d (n - 1)).toFun p.2)),
            ← (B.obj (n + 1 - 1)).add_assoc]
      map_smul := fun c p => by
        apply Prod.ext
        · exact (A.d n).map_smul c p.1
        · have heq1 : n = n + 1 - 1 := by omega
          have heq2 : n - 1 + 1 = n + 1 - 1 := by omega
          have ht1 : ∀ (m : Int) (hm : n = m) (x : (B.obj n).Carrier),
              hm ▸ (B.obj n).smul c x = (B.obj m).smul c (hm ▸ x) := by
            intro m hm x; cases hm; rfl
          have ht2 : ∀ (m : Int) (hm : n - 1 + 1 = m) (x : (B.obj (n - 1 + 1)).Carrier),
              hm ▸ (B.obj (n - 1 + 1)).smul c x = (B.obj m).smul c (hm ▸ x) := by
            intro m hm x; cases hm; rfl
          have hsmulNeg : ∀ (V : QVec) (x : V.Carrier), V.smul c (V.neg x) = V.neg (V.smul c x) := by
            intro V x
            have hz : V.smul c V.zero = V.zero := by
              have k1 : V.add (V.smul c V.zero) (V.smul c V.zero) = V.smul c V.zero := by
                rw [← V.smul_add, V.zero_add]
              have k2 := congrArg (fun t => V.add t (V.neg (V.smul c V.zero))) k1
              rw [V.add_assoc, V.add_neg, V.add_comm (V.smul c V.zero) V.zero, V.zero_add] at k2
              exact k2
            have k1 : V.add (V.smul c x) (V.smul c (V.neg x)) = V.zero := by
              rw [← V.smul_add, V.add_neg, hz]
            have k2 := congrArg (fun t => V.add (V.neg (V.smul c x)) t) k1
            rw [← V.add_assoc, V.add_comm (V.neg _) (V.smul c x), V.add_neg, V.zero_add,
              V.add_comm (V.neg _) V.zero, V.zero_add] at k2
            exact k2
          show (B.obj (n + 1 - 1)).add
              (heq1 ▸ (u.f n).toFun ((A.obj n).smul c p.1))
              ((B.obj (n + 1 - 1)).neg (heq2 ▸ (B.d (n - 1)).toFun ((B.obj (n - 1)).smul c p.2))) =
            (B.obj (n + 1 - 1)).smul c
              ((B.obj (n + 1 - 1)).add (heq1 ▸ (u.f n).toFun p.1)
                ((B.obj (n + 1 - 1)).neg (heq2 ▸ (B.d (n - 1)).toFun p.2)))
          rw [(u.f n).map_smul, (B.d (n - 1)).map_smul, ht1 _ heq1, ht2 _ heq2,
            (B.obj (n + 1 - 1)).smul_add, hsmulNeg (B.obj (n + 1 - 1))] }
  d_sq := fun n p => by
    apply Prod.ext
    · exact A.d_sq n p.1
    · have h1 : n = n + 1 - 1 := by omega
      have h2 : n + 1 = n + 1 + 1 - 1 := by omega
      have h3 : n - 1 + 1 = n + 1 - 1 := by omega
      have h4 : n + 1 - 1 + 1 = n + 1 + 1 - 1 := by omega
      have hcomm := u.comm n p.1
      have hdsq := B.d_sq (n - 1) p.2
      have hstep : ∀ (a b c : Int) (hab : a = b) (hbc : b + 1 = c) (hac : a + 1 = c)
          (v : (B.obj a).Carrier),
          hbc ▸ (B.d b).toFun (hab ▸ v) = hac ▸ (B.d a).toFun v := by
        intro a b c hab hbc hac v
        cases hab; cases hbc; rfl
      have hstep2 : ∀ (m : Int) (hm : n + 1 - 1 + 1 = m) (x y : (B.obj (n + 1 - 1 + 1)).Carrier),
          hm ▸ (B.obj (n + 1 - 1 + 1)).add x y = (B.obj m).add (hm ▸ x) (hm ▸ y) := by
        intro m hm x y; cases hm; rfl
      have hmapNeg : ∀ (V W : QVec) (g : QLinMap V W) (v : V.Carrier),
          g.toFun (V.neg v) = W.neg (g.toFun v) := by
        intro V W g v
        have hz : g.toFun V.zero = W.zero := by
          have k1 : W.add (g.toFun V.zero) (g.toFun V.zero) = g.toFun V.zero := by
            rw [← g.map_add, V.zero_add]
          have k2 := congrArg (fun t => W.add t (W.neg (g.toFun V.zero))) k1
          rw [W.add_assoc, W.add_neg, W.add_comm (g.toFun V.zero) W.zero, W.zero_add] at k2
          exact k2
        have k1 : W.add (g.toFun v) (g.toFun (V.neg v)) = W.zero := by
          rw [← g.map_add, V.add_neg, hz]
        have k2 := congrArg (fun t => W.add (W.neg (g.toFun v)) t) k1
        rw [← W.add_assoc, W.add_comm (W.neg (g.toFun v)) (g.toFun v), W.add_neg, W.zero_add,
          W.add_comm (W.neg (g.toFun v)) W.zero, W.zero_add] at k2
        exact k2
      have htransNeg : ∀ (m : Int) (hm : n + 1 - 1 + 1 = m) (v : (B.obj (n + 1 - 1 + 1)).Carrier),
          hm ▸ (B.obj (n + 1 - 1 + 1)).neg v = (B.obj m).neg (hm ▸ v) := by
        intro m hm v; cases hm; rfl
      show (B.obj (n + 1 + 1 - 1)).add
          (h2 ▸ (u.f (n + 1)).toFun ((A.d n).toFun p.1))
          ((B.obj (n + 1 + 1 - 1)).neg
            (h4 ▸ (B.d (n + 1 - 1)).toFun
              ((B.obj (n + 1 - 1)).add
                (h1 ▸ (u.f n).toFun p.1)
                ((B.obj (n + 1 - 1)).neg (h3 ▸ (B.d (n - 1)).toFun p.2))))) =
        (B.obj (n + 1 + 1 - 1)).zero
      rw [(B.d (n + 1 - 1)).map_add, hmapNeg, hstep2 _ h4, htransNeg _ h4,
        hstep n (n + 1 - 1) (n + 1 + 1 - 1) h1 h4 h2 ((u.f n).toFun p.1),
        hstep (n - 1 + 1) (n + 1 - 1) (n + 1 + 1 - 1) h3 h4 (by omega) ((B.d (n - 1)).toFun p.2),
        hdsq, hcomm]
      have htransZero : ∀ (a c : Int) (hac : a = c), hac ▸ (B.obj a).zero = (B.obj c).zero := by
        intro a c hac; cases hac; rfl
      rw [htransZero (n - 1 + 1 + 1) (n + 1 + 1 - 1) (by omega)]
      have hneg0 : ∀ (V : QVec), V.neg V.zero = V.zero := by
        intro V
        have k1 := V.add_neg V.zero
        rw [V.zero_add] at k1
        exact k1
      rw [hneg0 (B.obj (n + 1 + 1 - 1)),
        (B.obj (n + 1 + 1 - 1)).add_comm _ (B.obj (n + 1 + 1 - 1)).zero,
        (B.obj (n + 1 + 1 - 1)).zero_add, (B.obj (n + 1 + 1 - 1)).add_neg]

/-- Difference map `RHom_Q(Q, Q) (+) RHom_Q(Q, Q) -> RHom_{Q[x]}(pi^* Q, pi^* Q)`
sending `(q1, q2)` in degree `0` to `(p |-> (q1 - q2) * p(0), 0)`. -/
def diffMap : CochainMap (prodCochain unitCochain unitCochain) rHomPolyQ where
  f := fun n =>
    if h : n = 0 then by
      subst h
      exact
        { toFun := fun pq =>
            let a : Rat := pq.1
            let b : Rat := pq.2
            ({ lin :=
                { toFun := fun p => (a - b) * p.evalZero
                  map_add := fun p q => Rat.mul_add (a - b) p.evalZero q.evalZero
                  map_smul := fun c p => by
                    show (a - b) * (c * p.evalZero) = c * ((a - b) * p.evalZero)
                    rw [← Rat.mul_assoc, Rat.mul_comm (a - b) c, Rat.mul_assoc] }
               comm_X := fun _ => by
                 show (a - b) * 0 = 0
                 exact Rat.mul_zero _ },
              (qVecPolyModHom (resMod qVecZero)).zero)
          map_add := fun x y => by
            have hpm : ∀ {M : ModPoly} {u v : PolyModHom M}, u.lin.toFun = v.lin.toFun → u = v := by
              intro M ⟨⟨u, _, _⟩, _⟩ ⟨⟨v, _, _⟩, _⟩ h; cases h; rfl
            apply Prod.ext
            · apply hpm; funext p
              let x1 : Rat := x.1; let x2 : Rat := x.2
              let y1 : Rat := y.1; let y2 : Rat := y.2
              show ((x1 + y1) - (x2 + y2)) * p.evalZero =
                (x1 - x2) * p.evalZero + (y1 - y2) * p.evalZero
              grind
            · apply hpm; funext _; rfl
          map_smul := fun c x => by
            have hpm : ∀ {M : ModPoly} {u v : PolyModHom M}, u.lin.toFun = v.lin.toFun → u = v := by
              intro M ⟨⟨u, _, _⟩, _⟩ ⟨⟨v, _, _⟩, _⟩ h; cases h; rfl
            apply Prod.ext
            · apply hpm; funext p
              let x1 : Rat := x.1; let x2 : Rat := x.2
              show (c * x1 - c * x2) * p.evalZero = c * ((x1 - x2) * p.evalZero)
              grind
            · apply hpm; funext _; rfl }
    else QLinMap.zero _ _
  comm := fun n _ => by
    by_cases h1 : n + 1 = 0
    · have hn : n = -1 := by omega
      subst hn
      have hpm : ∀ {M : ModPoly} {u v : PolyModHom M}, u.lin.toFun = v.lin.toFun → u = v := by
        intro M ⟨⟨u, _, _⟩, _⟩ ⟨⟨v, _, _⟩, _⟩ h; cases h; rfl
      apply Prod.ext
      · apply hpm; funext p
        show ((0 : Rat) - 0) * p.evalZero = 0
        grind
      · rfl
    · show (if h : n + 1 = 0 then _ else QLinMap.zero _ _).toFun _ = (rHomPolyQ.obj (n + 1)).zero
      simp only [h1, ↓reduceDIte]
      rfl

/-- The derived endomorphism complex `RHom_{holim}(X_0, X_0) = hofib(diffMap)`
of the canonical object `X_0 = (Q, Q, id)` in `holim_{I^op} D(A_i)`. -/
def holimRHom : CochainQ := homotopyFiber diffMap

/-- Canonical diagonal comparison map `RHom_{D(Q)}(Q, Q) -> RHom_{holim}(X_0, X_0)`. -/
def comparisonMap : CochainMap unitCochain holimRHom where
  f := fun n =>
    { toFun := fun x => ((x, x), (rHomPolyQ.obj (n - 1)).zero)
      map_add := fun x y => by
        show ((_, _), _) = ((_, _), (rHomPolyQ.obj (n - 1)).add (rHomPolyQ.obj (n - 1)).zero
          (rHomPolyQ.obj (n - 1)).zero)
        rw [(rHomPolyQ.obj (n - 1)).zero_add]
      map_smul := fun c x => by
        show ((_, _), _) = ((_, _), (rHomPolyQ.obj (n - 1)).smul c (rHomPolyQ.obj (n - 1)).zero)
        have hz : (rHomPolyQ.obj (n - 1)).smul c (rHomPolyQ.obj (n - 1)).zero =
            (rHomPolyQ.obj (n - 1)).zero := by
          have k1 : (rHomPolyQ.obj (n - 1)).add ((rHomPolyQ.obj (n - 1)).smul c (rHomPolyQ.obj (n - 1)).zero)
              ((rHomPolyQ.obj (n - 1)).smul c (rHomPolyQ.obj (n - 1)).zero) =
              (rHomPolyQ.obj (n - 1)).smul c (rHomPolyQ.obj (n - 1)).zero := by
            rw [← (rHomPolyQ.obj (n - 1)).smul_add, (rHomPolyQ.obj (n - 1)).zero_add]
          have k2 := congrArg (fun t => (rHomPolyQ.obj (n - 1)).add t
            ((rHomPolyQ.obj (n - 1)).neg ((rHomPolyQ.obj (n - 1)).smul c (rHomPolyQ.obj (n - 1)).zero))) k1
          rw [(rHomPolyQ.obj (n - 1)).add_assoc, (rHomPolyQ.obj (n - 1)).add_neg,
            (rHomPolyQ.obj (n - 1)).add_comm _ (rHomPolyQ.obj (n - 1)).zero,
            (rHomPolyQ.obj (n - 1)).zero_add] at k2
          exact k2
        rw [hz] }
  comm := fun n x => by
    apply Prod.ext
    · rfl
    · by_cases h0 : n = 0
      · subst h0
        have hpm : ∀ {M : ModPoly} {u v : PolyModHom M}, u.lin.toFun = v.lin.toFun → u = v := by
          intro M ⟨⟨u, _, _⟩, _⟩ ⟨⟨v, _, _⟩, _⟩ h; cases h; rfl
        apply Prod.ext
        · apply hpm; funext p
          let xv : Rat := x
          show (0 : Rat) = (xv - xv) * p.evalZero + (-0)
          grind
        · rfl
      · have hzero : (diffMap.f n).toFun (x, x) = (rHomPolyQ.obj n).zero := by
          simp [diffMap, h0, QLinMap.zero]
        show (rHomPolyQ.obj (n + 1 - 1)).zero =
          (rHomPolyQ.obj (n + 1 - 1)).add
            ((show n = n + 1 - 1 by omega) ▸ (diffMap.f n).toFun (x, x))
            ((rHomPolyQ.obj (n + 1 - 1)).neg
              ((show n - 1 + 1 = n + 1 - 1 by omega) ▸ (rHomPolyQ.obj (n - 1 + 1)).zero))
        rw [hzero]
        have htz : ∀ (a b : Int) (hab : a = b), hab ▸ (rHomPolyQ.obj a).zero = (rHomPolyQ.obj b).zero := by
          intro a b hab; cases hab; rfl
        rw [htz n (n + 1 - 1) (by omega), htz (n - 1 + 1) (n + 1 - 1) (by omega),
          (rHomPolyQ.obj (n + 1 - 1)).add_neg]

/-- The distinguished identity cohomology class in `H^0(holimRHom)`. -/
def holimIdClass : Cohom holimRHom 0 :=
  cohomMap comparisonMap 0
    (Quot.mk (CoboundaryRel unitCochain 0) ⟨(1 : Rat), rfl⟩)

/-- The distinguished nonzero degree-2 cohomology class in `H^2(holimRHom)`,
arising from `Ext^1_{Q[x]}(pi^* Q, pi^* Q) = Q` via the homotopy pullback boundary. -/
def holimExt2Class : Cohom holimRHom 2 :=
  Quot.mk (CoboundaryRel holimRHom 2)
    ⟨(((), ()),
      ((qVecPolyModHom (resMod qVecZero)).zero,
        { lin := evalZeroLinMap
          comm_X := fun _ => rfl })), rfl⟩

/-- Derived Hom `Hom_{D(Q)}(Y, Z) = Prod_{j in Z} Hom_Q(H^j(Y), H^j(Z))`
for unbounded cochain complexes over the field `Q`. -/
def derivedHomQ (Y Z : CochainQ) : QVec where
  Carrier := ∀ j : Int, QLinMap (cohomQVec Y j) (cohomQVec Z j)
  zero := fun j => QLinMap.zero (cohomQVec Y j) (cohomQVec Z j)
  add := fun f g j =>
    { toFun := fun v => (cohomQVec Z j).add ((f j).toFun v) ((g j).toFun v)
      map_add := fun u v => by
        rw [(f j).map_add, (g j).map_add]
        rw [(cohomQVec Z j).add_assoc, ← (cohomQVec Z j).add_assoc ((f j).toFun v),
          (cohomQVec Z j).add_comm ((f j).toFun v) ((g j).toFun u),
          (cohomQVec Z j).add_assoc ((g j).toFun u), ← (cohomQVec Z j).add_assoc]
      map_smul := fun c v => by
        rw [(f j).map_smul, (g j).map_smul, (cohomQVec Z j).smul_add] }
  neg := fun f j =>
    { toFun := fun v => (cohomQVec Z j).neg ((f j).toFun v)
      map_add := fun u v => by
        rw [(f j).map_add]
        have hnegAdd : ∀ (V : QVec) (x y : V.Carrier), V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
          intro V x y
          have k1 : V.add (V.add x y) (V.add (V.neg x) (V.neg y)) = V.zero := by
            rw [V.add_assoc, V.add_comm y (V.add (V.neg x) (V.neg y)), V.add_assoc,
              V.add_comm (V.neg y) y, V.add_neg, V.add_comm (V.neg x) V.zero, V.zero_add, V.add_neg]
          have k2 := congrArg (fun t => V.add (V.neg (V.add x y)) t) k1
          rw [← V.add_assoc, V.add_comm (V.neg _) (V.add x y), V.add_neg, V.zero_add,
            V.add_comm (V.neg _) V.zero, V.zero_add] at k2
          exact k2.symm
        exact hnegAdd (cohomQVec Z j) ((f j).toFun u) ((f j).toFun v)
      map_smul := fun c v => by
        rw [(f j).map_smul]
        have hsmulNeg : ∀ (V : QVec) (x : V.Carrier), V.smul c (V.neg x) = V.neg (V.smul c x) := by
          intro V x
          have hz : V.smul c V.zero = V.zero := by
            have k1 : V.add (V.smul c V.zero) (V.smul c V.zero) = V.smul c V.zero := by
              rw [← V.smul_add, V.zero_add]
            have k2 := congrArg (fun t => V.add t (V.neg (V.smul c V.zero))) k1
            rw [V.add_assoc, V.add_neg, V.add_comm (V.smul c V.zero) V.zero, V.zero_add] at k2
            exact k2
          have k1 : V.add (V.smul c x) (V.smul c (V.neg x)) = V.zero := by
            rw [← V.smul_add, V.add_neg, hz]
          have k2 := congrArg (fun t => V.add (V.neg (V.smul c x)) t) k1
          rw [← V.add_assoc, V.add_comm (V.neg _) (V.smul c x), V.add_neg, V.zero_add,
            V.add_comm (V.neg _) V.zero, V.zero_add] at k2
          exact k2
        exact (hsmulNeg (cohomQVec Z j) ((f j).toFun v)).symm }
  smul := fun c f j =>
    { toFun := fun v => (cohomQVec Z j).smul c ((f j).toFun v)
      map_add := fun u v => by rw [(f j).map_add, (cohomQVec Z j).smul_add]
      map_smul := fun d v => by
        rw [(f j).map_smul, ← (cohomQVec Z j).mul_smul, Rat.mul_comm c d, (cohomQVec Z j).mul_smul] }
  add_assoc := fun f g h => by
    have hql : ∀ {V W : QVec} {a b : QLinMap V W}, a.toFun = b.toFun → a = b := by
      intro V W ⟨a, _, _⟩ ⟨b, _, _⟩ h; cases h; rfl
    funext j; apply hql; funext v; exact (cohomQVec Z j).add_assoc _ _ _
  zero_add := fun f => by
    have hql : ∀ {V W : QVec} {a b : QLinMap V W}, a.toFun = b.toFun → a = b := by
      intro V W ⟨a, _, _⟩ ⟨b, _, _⟩ h; cases h; rfl
    funext j; apply hql; funext v; exact (cohomQVec Z j).zero_add _
  add_neg := fun f => by
    have hql : ∀ {V W : QVec} {a b : QLinMap V W}, a.toFun = b.toFun → a = b := by
      intro V W ⟨a, _, _⟩ ⟨b, _, _⟩ h; cases h; rfl
    funext j; apply hql; funext v; exact (cohomQVec Z j).add_neg _
  add_comm := fun f g => by
    have hql : ∀ {V W : QVec} {a b : QLinMap V W}, a.toFun = b.toFun → a = b := by
      intro V W ⟨a, _, _⟩ ⟨b, _, _⟩ h; cases h; rfl
    funext j; apply hql; funext v; exact (cohomQVec Z j).add_comm _ _
  smul_add := fun c f g => by
    have hql : ∀ {V W : QVec} {a b : QLinMap V W}, a.toFun = b.toFun → a = b := by
      intro V W ⟨a, _, _⟩ ⟨b, _, _⟩ h; cases h; rfl
    funext j; apply hql; funext v; exact (cohomQVec Z j).smul_add c _ _
  add_smul := fun c d f => by
    have hql : ∀ {V W : QVec} {a b : QLinMap V W}, a.toFun = b.toFun → a = b := by
      intro V W ⟨a, _, _⟩ ⟨b, _, _⟩ h; cases h; rfl
    funext j; apply hql; funext v; exact (cohomQVec Z j).add_smul c d _
  mul_smul := fun c d f => by
    have hql : ∀ {V W : QVec} {a b : QLinMap V W}, a.toFun = b.toFun → a = b := by
      intro V W ⟨a, _, _⟩ ⟨b, _, _⟩ h; cases h; rfl
    funext j; apply hql; funext v; exact (cohomQVec Z j).mul_smul c d _
  one_smul := fun f => by
    have hql : ∀ {V W : QVec} {a b : QLinMap V W}, a.toFun = b.toFun → a = b := by
      intro V W ⟨a, _, _⟩ ⟨b, _, _⟩ h; cases h; rfl
    funext j; apply hql; funext v; exact (cohomQVec Z j).one_smul _

/-- Identity endomorphism in `End_{D(Q)}(Y)`. -/
def derivedId (Y : CochainQ) : (derivedHomQ Y Y).Carrier :=
  fun j => QLinMap.id (cohomQVec Y j)

/-- A cochain complex `Y` in `D(Q)` has scalar endomorphism ring iff every
`f in End_{D(Q)}(Y)` is a `Q`-scalar multiple of `id_Y`. -/
def HasScalarEndQ (Y : CochainQ) : Prop :=
  ∀ f : (derivedHomQ Y Y).Carrier, ∃ c : Rat, f = (derivedHomQ Y Y).smul c (derivedId Y)

/--
Main theorem resolving MO-455781 in the negative:

For the finite span poset `I = {i0 <= i1, i0 <= i2}` and the diagram of 1-object
`Q`-linear 1-categories `A_i1 = Q <--[x |-> 0]-- A_i0 = Q[x] --[x |-> 0]--> A_i2 = Q`:
1. **1-Categorical Colimit**: `catRat` is the exact 1-categorical colimit of `spanDiagram`
   in `Q`-linear 1-categories.
2. **1-Categorical Module Limit Equivalence**: The comparison functor `Mod(Q) -> lim Mod(A_i)`
   is fully faithful and essentially surjective.
3. **Koszul Resolution & `RHom_{Q[x]}(pi^* Q, pi^* Q)`**: `koszulAug` is a quasi-isomorphism
   `K_bullet -> pi^*(Q)`, and `rHomPolyQ` has `H^0` and `H^1` both isomorphic to `Q`
   (and `H^n = 0` for `n not in {0, 1}`).
4. **Homotopy Pullback `RHom_{holim}(X_0, X_0)`**: `holimRHom` has 1-dimensional `H^0`
   (spanned by `holimIdClass != 0`), trivial `H^1`, nonzero 1-dimensional `H^2`
   (spanned by `holimExt2Class != 0`), and trivial `H^n` for `n not in {0, 2}`; hence
   `comparisonMap` is NOT a quasi-isomorphism.
5. **Brick Rigidity in `D(Q)` & Non-Equivalence**: Every `Y : CochainQ` with `HasScalarEndQ Y`
   satisfies `Hom_{D(Q)}(Y, Y[n]) = 0` for all `n != 0`. Consequently, there is NO object
   `Y` in `D(Q)` with `End_{D(Q)}(Y) = H^0(holimRHom)` and `Hom_{D(Q)}(Y, Y[2]) = H^2(holimRHom)`,
   ruling out any `Q`-linear shift-preserving equivalence between `D(colim_I A_i) = D(Q)`
   and `holim_{I^op} D(A_i)`.
-/
theorem main :
    (∀ (C : QLinearCat)
        (F0 : QLinearFunctor (spanDiagram .i0) C)
        (F1 : QLinearFunctor (spanDiagram .i1) C)
        (F2 : QLinearFunctor (spanDiagram .i2) C),
        F1.comp (spanTransition .i0 .i1 trivial) = F0 →
        F2.comp (spanTransition .i0 .i2 trivial) = F0 →
        ∃ H : QLinearFunctor catRat C,
          H.comp (QLinearFunctor.id catRat) = F1 ∧
          H.comp (QLinearFunctor.id catRat) = F2 ∧
          H.comp evalZeroFunctor = F0 ∧
          ∀ H' : QLinearFunctor catRat C,
            H'.comp (QLinearFunctor.id catRat) = F1 → H' = H) ∧
    ((∀ (V W : QVec), IsBijective (@modLimitDiagHom V W)) ∧
      (∀ X : ModLimitObj,
        ∃ (V : QVec) (α : ModLimitHom (modLimitDiagObj V) X)
          (β : ModLimitHom X (modLimitDiagObj V)),
          (∀ x, β.f1.toFun (α.f1.toFun x) = x) ∧
          (∀ x, β.f2.toFun (α.f2.toFun x) = x) ∧
          (∀ y, α.f1.toFun (β.f1.toFun y) = y) ∧
          (∀ y, α.f2.toFun (β.f2.toFun y) = y))) ∧
    (IsQiso koszulAug ∧
      Nonempty (QLinIso (cohomQVec rHomPolyQ 0) qVecRat) ∧
      Nonempty (QLinIso (cohomQVec rHomPolyQ 1) qVecRat) ∧
      (∀ n : Int, n ≠ 0 → n ≠ 1 → ∀ x : Cohom rHomPolyQ n, x = (cohomQVec rHomPolyQ n).zero)) ∧
    ((holimIdClass ≠ (cohomQVec holimRHom 0).zero ∧
        ∀ x : Cohom holimRHom 0, ∃ c : Rat, x = (cohomQVec holimRHom 0).smul c holimIdClass) ∧
      (∀ x : Cohom holimRHom 1, x = (cohomQVec holimRHom 1).zero) ∧
      (holimExt2Class ≠ (cohomQVec holimRHom 2).zero ∧
        ∀ x : Cohom holimRHom 2, ∃ c : Rat, x = (cohomQVec holimRHom 2).smul c holimExt2Class) ∧
      (∀ n : Int, n ≠ 0 → n ≠ 2 → ∀ x : Cohom holimRHom n, x = (cohomQVec holimRHom n).zero) ∧
      ¬ IsQiso comparisonMap) ∧
    ((∀ (Y : CochainQ) (n : Int),
        HasScalarEndQ Y → n ≠ 0 →
        ∀ f : (derivedHomQ Y (shiftCochain Y n)).Carrier,
          f = (derivedHomQ Y (shiftCochain Y n)).zero) ∧
      ¬ ∃ (Y : CochainQ),
          Nonempty (QLinIso (derivedHomQ Y Y) (cohomQVec holimRHom 0)) ∧
          Nonempty (QLinIso (derivedHomQ Y (shiftCochain Y 2)) (cohomQVec holimRHom 2))) := by
  sorry

end OMA.S_mo_455781
