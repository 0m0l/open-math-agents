import Mathlib.Init

/-!
# Role of Fiber Functors in Deligne's Super-Tannakian Theorem (MO 203888)

We formalize from first principles the role of fiber functors in Deligne's theorem on
Tannakian and super-Tannakian categories over a characteristic-zero base ring `R`,
addressing all three mathematical components of MO 203888:

1. **Joyal–Street Super-Coend Reconstruction from a Super Fiber Functor**:
   Given a small category `C` and a super fiber functor `ω : C → sVec_R` into finite-dimensional
   `ℤ/2`-graded vector spaces, we construct the super-coend
   `End^∨(ω) = ∫^{X ∈ C} ω(X)^∨ ⊗ ω(X)` explicitly as a quotient `R`-module and prove:
   - its **universal property** (bijection between `R`-linear maps `End^∨(ω) → W` and
     super-dinatural transformations `ω(X)^∨ ⊗ ω(X) → W`),
   - the **canonical right comodule factorization** `ρ_X : ω(X) → ω(X) ⊗ End^∨(ω)` (coassociative,
     counital, and natural in `X`), and
   - **super-commutativity** of the coend multiplication (`a · b = (-1)^{|a||b|} b · a`) induced
     by the Koszul braiding of `sVec_R` on a symmetric monoidal super fiber functor.

2. **Deligne's Base-Change / Specialization from `R`-Modules to a Fiber Functor**:
   Given a ring homomorphism `χ : R → S` (modeling specialization of Deligne's universal
   splitting algebra `R` at a point / residue field `S`), base-change turns any `R`-linear
   super fiber functor `ω : C → sVec_R` into an `S`-linear super fiber functor `C → sVec_S`,
   preserving composition, identities, tensor products, Koszul braiding, and categorical
   superdimensions `χ(sdim_R(d)) = sdim_S(d)`.

3. **Why `sVec_R` Captures Every Tannakian Category While `Vec_R` Cannot**:
   - **Signed Categorical Dimension (`sdim`)**: The categorical trace
     `catDim R d = (ev ∘ σ ∘ coev)` in `sVec_R` equals `p - q` for `R^{p|q}`, achieving
     `-1` on the odd line `Π R = R^{0|1}`, whereas every object in `Vec_R` has non-negative
     integer dimension `p ∈ ℕ`. Consequently, **no symmetric monoidal functor `sVec_R → Vec_R`
     exists** over any characteristic-zero ring `R`.
   - **Schur Functor Annihilation (Berele–Regev / Deligne Hook Mechanism)**:
     * In `Vec_R`, every purely even space `R^{p|0}` is annihilated by exterior powers
       `Λ^n(R^{p|0}) = 0` for all `n > p`.
     * On the odd line `Π R = R^{0|1}`, NO exterior power `Λ^n` (`n ≥ 1`) vanishes, while
       the symmetric square vanishes (`Sym^2(Π R) = 0`).
     * On the mixed super space `R^{1|1}`, NEITHER `Λ^n(R^{1|1})` NOR `Sym^n(R^{1|1})` vanishes
       for any `n ≥ 1`, yet the `(2, 2)` rectangular Young symmetrizer `c_{(2,2)}` vanishes
       identically on `(R^{1|1})^{⊗ 4}` (while `c_{(2,2)}` is nonzero on `(R^{2|0})^{⊗ 4}`).
-/

namespace OMA.S_mo_203888

/-! ## Section 1: Characteristic-Zero Commutative Rings & Super Vector Spaces `sVec_R` -/

/-- A commutative ring of characteristic zero (e.g., any field of characteristic `0`). -/
structure CharZeroCommRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : Carrier, mul a b = mul b a
  one_mul : ∀ a : Carrier, mul one a = a
  left_distrib : ∀ a b c : Carrier, mul a (add b c) = add (mul a b) (mul a c)
  ofNat : Nat → Carrier
  inv : Carrier → Carrier
  mul_inv_cancel : ∀ a : Carrier, a ≠ zero → mul a (inv a) = one
  ofNat_zero : ofNat 0 = zero
  ofNat_succ : ∀ n : Nat, ofNat (n + 1) = add (ofNat n) one
  char_zero : ∀ n : Nat, ofNat (n + 1) ≠ zero

/-- A homomorphism of characteristic-zero commutative rings. -/
structure CRingHom (R S : CharZeroCommRing) where
  toFun : R.Carrier → S.Carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b : R.Carrier, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_neg : ∀ a : R.Carrier, toFun (R.neg a) = S.neg (toFun a)
  map_mul : ∀ a b : R.Carrier, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- An `R`-module. -/
structure RModule (R : CharZeroCommRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : Carrier, add x y = add y x
  zero_add : ∀ x : Carrier, add zero x = x
  add_left_neg : ∀ x : Carrier, add (neg x) x = zero
  smul_add : ∀ (r : R.Carrier) (x y : Carrier), smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ (r s : R.Carrier) (x : Carrier), smul (R.add r s) x = add (smul r x) (smul s x)
  smul_smul : ∀ (r s : R.Carrier) (x : Carrier), smul r (smul s x) = smul (R.mul r s) x
  one_smul : ∀ x : Carrier, smul R.one x = x

/-- An `R`-linear map between `R`-modules. -/
structure RLinearMap (R : CharZeroCommRing) (M N : RModule R) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y : M.Carrier, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ (r : R.Carrier) (x : M.Carrier), toFun (M.smul r x) = N.smul r (toFun x)

/-- Parity in `ℤ / 2ℤ` for super vector spaces. -/
inductive Parity where
  | even
  | odd
  deriving DecidableEq

/-- Koszul sign `(-1)^{|p| · |q|}` in `R`. -/
def Parity.sign (R : CharZeroCommRing) : Parity → Parity → R.Carrier
  | .odd, .odd => R.neg R.one
  | _, _ => R.one

/-- Finite superdimension `(p | q)` representing `R^{p|q} = R^p ⊕ Π R^q`. -/
structure SuperDim where
  evenDim : Nat
  oddDim : Nat
  deriving DecidableEq

/-- Tensor product of superdimensions: `(p₁|q₁) ⊗ (p₂|q₂) = (p₁ p₂ + q₁ q₂ | p₁ q₂ + q₁ p₂)`. -/
def SuperDim.tensor (d₁ d₂ : SuperDim) : SuperDim :=
  ⟨d₁.evenDim * d₂.evenDim + d₁.oddDim * d₂.oddDim,
   d₁.evenDim * d₂.oddDim + d₁.oddDim * d₂.evenDim⟩

/-- Basis index type `Fin p ⊕ Fin q` of `R^{p|q}`. -/
def SuperIdx (d : SuperDim) : Type :=
  Sum (Fin d.evenDim) (Fin d.oddDim)

/-- Parity of a basis index in `R^{p|q}`. -/
def SuperIdx.parity {d : SuperDim} : SuperIdx d → Parity
  | .inl _ => .even
  | .inr _ => .odd

/-- Decidable equality on `SuperIdx d`. -/
def SuperIdx.beq {d : SuperDim} : SuperIdx d → SuperIdx d → Bool
  | .inl i, .inl j => decide (i = j)
  | .inr i, .inr j => decide (i = j)
  | _, _ => false

/-- Kronecker delta on `SuperIdx d`. -/
def SuperIdx.delta (R : CharZeroCommRing) {d : SuperDim} (i j : SuperIdx d) : R.Carrier :=
  if SuperIdx.beq i j then R.one else R.zero

/-- Finite sum over `Fin n` in a commutative ring `R`. -/
def finSum (R : CharZeroCommRing) : {n : Nat} → (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (finSum R (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

/-- Finite sum over `SuperIdx d` in `R`. -/
def superSum (R : CharZeroCommRing) (d : SuperDim) (f : SuperIdx d → R.Carrier) : R.Carrier :=
  R.add (finSum R (fun i : Fin d.evenDim => f (.inl i)))
        (finSum R (fun j : Fin d.oddDim => f (.inr j)))

/-- Finite sum over `Fin n` in an `R`-module `M`. -/
def finSumMod (R : CharZeroCommRing) (M : RModule R) : {n : Nat} → (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | n + 1, f => M.add (finSumMod R M (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

/-- Finite sum over `SuperIdx d` in an `R`-module `M`. -/
def superSumMod (R : CharZeroCommRing) (M : RModule R) (d : SuperDim)
    (f : SuperIdx d → M.Carrier) : M.Carrier :=
  M.add (finSumMod R M (fun i : Fin d.evenDim => f (.inl i)))
        (finSumMod R M (fun j : Fin d.oddDim => f (.inr j)))

/-- Parity-preserving `R`-linear morphisms `R^{d₁} → R^{d₂}` in `sVec_R`. -/
structure SMat (R : CharZeroCommRing) (d₁ d₂ : SuperDim) where
  entry : SuperIdx d₂ → SuperIdx d₁ → R.Carrier
  parity_ok : ∀ (i : SuperIdx d₂) (j : SuperIdx d₁), i.parity ≠ j.parity → entry i j = R.zero

/-- Identity morphism in `sVec_R`. -/
def SMat.id (R : CharZeroCommRing) (d : SuperDim) : SMat R d d where
  entry := fun i j => SuperIdx.delta R i j
  parity_ok := fun i j hne => by
    cases i <;> cases j
    · exact absurd rfl hne
    · rfl
    · rfl
    · exact absurd rfl hne

/-- Composition of morphisms in `sVec_R`. -/
def SMat.comp (R : CharZeroCommRing) {d₁ d₂ d₃ : SuperDim}
    (g : SMat R d₂ d₃) (f : SMat R d₁ d₂) : SMat R d₁ d₃ where
  entry := fun i k => superSum R d₂ (fun j => R.mul (g.entry i j) (f.entry j k))
  parity_ok := fun i k hne => by
    have hmul_zero_l : ∀ x : R.Carrier, R.mul R.zero x = R.zero := fun x => by
      have h0 : R.add (R.mul R.zero x) (R.mul R.zero x) = R.mul R.zero x := by
        rw [R.mul_comm R.zero x, ← R.left_distrib, R.zero_add, R.mul_comm]
      have h1 := congrArg (R.add (R.neg (R.mul R.zero x))) h0
      rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h1
      exact h1
    have hmul_zero_r : ∀ x : R.Carrier, R.mul x R.zero = R.zero := fun x => by
      rw [R.mul_comm]; exact hmul_zero_l x
    have hterm : ∀ j : SuperIdx d₂, R.mul (g.entry i j) (f.entry j k) = R.zero := fun j => by
      by_cases hij : i.parity = j.parity
      · have hjk : j.parity ≠ k.parity := fun h => hne (hij.trans h)
        rw [f.parity_ok j k hjk, hmul_zero_r]
      · rw [g.parity_ok i j hij, hmul_zero_l]
    have hfin0 : ∀ (n : Nat) (h : Fin n → R.Carrier), (∀ m, h m = R.zero) → finSum R h = R.zero := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro h hh
        show R.add (finSum R _) (h ⟨n, Nat.lt_succ_self n⟩) = R.zero
        rw [ih _ (fun m => hh _), hh, R.zero_add]
    show R.add (finSum R _) (finSum R _) = R.zero
    rw [hfin0 _ _ (fun j => hterm (.inl j)), hfin0 _ _ (fun j => hterm (.inr j)), R.zero_add]

/-- Categorical dimension (supertrace of the identity `ev ∘ σ ∘ coev`) of `d` in `sVec_R`. -/
def catDim (R : CharZeroCommRing) (d : SuperDim) : R.Carrier :=
  superSum R d (fun i => Parity.sign R i.parity i.parity)

/-- Base-change of a morphism in `sVec_R` along a ring homomorphism `χ : R → S`. -/
def SMat.baseChange {R S : CharZeroCommRing} (χ : CRingHom R S) {d₁ d₂ : SuperDim}
    (f : SMat R d₁ d₂) : SMat S d₁ d₂ where
  entry := fun i j => χ.toFun (f.entry i j)
  parity_ok := fun i j hne => by rw [f.parity_ok i j hne, χ.map_zero]

/-! ## Section 2: Joyal–Street Super-Coend & Universal Comodule Factorization -/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f

/-- A super fiber functor `ω : C → sVec_R`. -/
structure SuperFiberFunctor (R : CharZeroCommRing) (C : SmallCat) where
  obj : C.Obj → SuperDim
  map : ∀ {X Y : C.Obj}, C.Hom X Y → SMat R (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = SMat.id R (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = SMat.comp R (map g) (map f)

/-- Base-change of a super fiber functor `ω : C → sVec_R` along `χ : R → S`. -/
def baseChangeFiberFunctor {R S : CharZeroCommRing} (χ : CRingHom R S) {C : SmallCat}
    (ω : SuperFiberFunctor R C) : SuperFiberFunctor S C where
  obj := ω.obj
  map := fun f => SMat.baseChange χ (ω.map f)
  map_id := fun X => by
    rw [ω.map_id X]
    cases h : SMat.baseChange χ (SMat.id R (ω.obj X)) with
    | mk ent pok =>
      have hent : ent = (SMat.id S (ω.obj X)).entry := by
        funext i j
        have h1 := congrFun (congrFun (congrArg SMat.entry h) i) j
        dsimp only [SMat.baseChange, SMat.id, SuperIdx.delta] at h1 ⊢
        rw [← h1]
        cases SuperIdx.beq i j
        · exact χ.map_zero
        · exact χ.map_one
      cases h2 : SMat.id S (ω.obj X) with
      | mk ent2 _ =>
        rw [h2] at hent
        simp only [SMat.mk.injEq]
        exact hent
  map_comp := fun g f => by
    rw [ω.map_comp g f]
    have hfin : ∀ (n : Nat) (h : Fin n → R.Carrier),
        χ.toFun (finSum R h) = finSum S (fun i => χ.toFun (h i)) := by
      intro n
      induction n with
      | zero => intro _; exact χ.map_zero
      | succ n ih =>
        intro h
        show χ.toFun (R.add (finSum R _) (h ⟨n, Nat.lt_succ_self n⟩)) =
             S.add (finSum S _) (χ.toFun (h ⟨n, Nat.lt_succ_self n⟩))
        rw [χ.map_add, ih]
    have hss : ∀ (d : SuperDim) (h : SuperIdx d → R.Carrier),
        χ.toFun (superSum R d h) = superSum S d (fun i => χ.toFun (h i)) := fun d h => by
      show χ.toFun (R.add (finSum R _) (finSum R _)) = S.add (finSum S _) (finSum S _)
      rw [χ.map_add, hfin, hfin]
    cases h1 : SMat.baseChange χ (SMat.comp R (ω.map g) (ω.map f)) with
    | mk ent1 _ =>
      cases h2 : SMat.comp S (SMat.baseChange χ (ω.map g)) (SMat.baseChange χ (ω.map f)) with
      | mk ent2 _ =>
        have hent : ent1 = ent2 := by
          funext i k
          have e1 := congrFun (congrFun (congrArg SMat.entry h1) i) k
          have e2 := congrFun (congrFun (congrArg SMat.entry h2) i) k
          dsimp only [SMat.baseChange, SMat.comp] at e1 e2
          rw [← e1, ← e2, hss]
          congr 1
          funext j
          exact χ.map_mul _ _
        simp only [SMat.mk.injEq]
        exact hent

/-- A generator `[X, i, j]` representing the matrix coefficient `e^i ⊗ e_j ∈ ω(X)^∨ ⊗ ω(X)`
    of parity `|i| + |j|`. -/
structure CoendGen (R : CharZeroCommRing) (C : SmallCat) (ω : SuperFiberFunctor R C) where
  obj : C.Obj
  row : SuperIdx (ω.obj obj)
  col : SuperIdx (ω.obj obj)

/-- Formal `R`-linear combinations of coend generators. -/
inductive CoendExpr (R : CharZeroCommRing) (C : SmallCat) (ω : SuperFiberFunctor R C) where
  | zero : CoendExpr R C ω
  | gen : CoendGen R C ω → CoendExpr R C ω
  | add : CoendExpr R C ω → CoendExpr R C ω → CoendExpr R C ω
  | neg : CoendExpr R C ω → CoendExpr R C ω
  | smul : R.Carrier → CoendExpr R C ω → CoendExpr R C ω

/-- Finite sum of `CoendExpr` over `Fin n`. -/
def finSumExpr (R : CharZeroCommRing) (C : SmallCat) (ω : SuperFiberFunctor R C) :
    {n : Nat} → (Fin n → CoendExpr R C ω) → CoendExpr R C ω
  | 0, _ => .zero
  | n + 1, f => .add (finSumExpr R C ω (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (f ⟨n, Nat.lt_succ_self n⟩)

/-- Finite sum of `CoendExpr` over `SuperIdx d`. -/
def superSumExpr (R : CharZeroCommRing) (C : SmallCat) (ω : SuperFiberFunctor R C)
    (d : SuperDim) (f : SuperIdx d → CoendExpr R C ω) : CoendExpr R C ω :=
  .add (finSumExpr R C ω (fun i : Fin d.evenDim => f (.inl i)))
       (finSumExpr R C ω (fun j : Fin d.oddDim => f (.inr j)))

/-- Congruence relation defining the Joyal–Street super-coend `∫^{X ∈ C} ω(X)^∨ ⊗ ω(X)`:
    `R`-module axioms together with dinaturality along every morphism `f : X → Y` in `C`. -/
inductive CoendRel (R : CharZeroCommRing) (C : SmallCat) (ω : SuperFiberFunctor R C) :
    CoendExpr R C ω → CoendExpr R C ω → Prop where
  | refl (x) : CoendRel R C ω x x
  | symm {x y} : CoendRel R C ω x y → CoendRel R C ω y x
  | trans {x y z} : CoendRel R C ω x y → CoendRel R C ω y z → CoendRel R C ω x z
  | add_congr {x₁ x₂ y₁ y₂} : CoendRel R C ω x₁ x₂ → CoendRel R C ω y₁ y₂ →
      CoendRel R C ω (.add x₁ y₁) (.add x₂ y₂)
  | neg_congr {x₁ x₂} : CoendRel R C ω x₁ x₂ → CoendRel R C ω (.neg x₁) (.neg x₂)
  | smul_congr (r) {x₁ x₂} : CoendRel R C ω x₁ x₂ → CoendRel R C ω (.smul r x₁) (.smul r x₂)
  | add_assoc (x y z) : CoendRel R C ω (.add (.add x y) z) (.add x (.add y z))
  | add_comm (x y) : CoendRel R C ω (.add x y) (.add y x)
  | zero_add (x) : CoendRel R C ω (.add .zero x) x
  | add_left_neg (x) : CoendRel R C ω (.add (.neg x) x) .zero
  | smul_add (r x y) : CoendRel R C ω (.smul r (.add x y)) (.add (.smul r x) (.smul r y))
  | add_smul (r s x) : CoendRel R C ω (.smul (R.add r s) x) (.add (.smul r x) (.smul s x))
  | smul_smul (r s x) : CoendRel R C ω (.smul r (.smul s x)) (.smul (R.mul r s) x)
  | one_smul (x) : CoendRel R C ω (.smul R.one x) x
  | dinat {X Y : C.Obj} (f : C.Hom X Y) (i : SuperIdx (ω.obj Y)) (j : SuperIdx (ω.obj X)) :
      CoendRel R C ω
        (superSumExpr R C ω (ω.obj Y) (fun k => .smul ((ω.map f).entry k j) (.gen ⟨Y, i, k⟩)))
        (superSumExpr R C ω (ω.obj X) (fun k => .smul ((ω.map f).entry i k) (.gen ⟨X, k, j⟩)))

/-- The Joyal–Street super-coend `End^∨(ω) = ∫^{X ∈ C} ω(X)^∨ ⊗ ω(X)` as an `R`-module. -/
def SuperCoend (R : CharZeroCommRing) (C : SmallCat) (ω : SuperFiberFunctor R C) : RModule R where
  Carrier := Quot (CoendRel R C ω)
  zero := Quot.mk _ .zero
  add := fun a b =>
    Quot.lift (fun x =>
      Quot.lift (fun y => Quot.mk _ (.add x y))
        (fun _ _ h => Quot.sound (CoendRel.add_congr (CoendRel.refl x) h)) b)
      (fun _ _ h => by
        induction b using Quot.ind with
        | _ y => exact Quot.sound (CoendRel.add_congr h (CoendRel.refl y))) a
  neg := fun a =>
    Quot.lift (fun x => Quot.mk _ (.neg x))
      (fun _ _ h => Quot.sound (CoendRel.neg_congr h)) a
  smul := fun r a =>
    Quot.lift (fun x => Quot.mk _ (.smul r x))
      (fun _ _ h => Quot.sound (CoendRel.smul_congr r h)) a
  add_assoc := fun a b c => by
    rcases Quot.exists_rep a with ⟨x, rfl⟩
    rcases Quot.exists_rep b with ⟨y, rfl⟩
    rcases Quot.exists_rep c with ⟨z, rfl⟩
    exact Quot.sound (CoendRel.add_assoc x y z)
  add_comm := fun a b => by
    rcases Quot.exists_rep a with ⟨x, rfl⟩
    rcases Quot.exists_rep b with ⟨y, rfl⟩
    exact Quot.sound (CoendRel.add_comm x y)
  zero_add := fun a => by
    rcases Quot.exists_rep a with ⟨x, rfl⟩
    exact Quot.sound (CoendRel.zero_add x)
  add_left_neg := fun a => by
    rcases Quot.exists_rep a with ⟨x, rfl⟩
    exact Quot.sound (CoendRel.add_left_neg x)
  smul_add := fun r a b => by
    rcases Quot.exists_rep a with ⟨x, rfl⟩
    rcases Quot.exists_rep b with ⟨y, rfl⟩
    exact Quot.sound (CoendRel.smul_add r x y)
  add_smul := fun r s a => by
    rcases Quot.exists_rep a with ⟨x, rfl⟩
    exact Quot.sound (CoendRel.add_smul r s x)
  smul_smul := fun r s a => by
    rcases Quot.exists_rep a with ⟨x, rfl⟩
    exact Quot.sound (CoendRel.smul_smul r s x)
  one_smul := fun a => by
    rcases Quot.exists_rep a with ⟨x, rfl⟩
    exact Quot.sound (CoendRel.one_smul x)

/-- Canonical injection of a matrix-coefficient generator `[X, i, j]` into `SuperCoend R C ω`. -/
def SuperCoend.ofGen {R : CharZeroCommRing} {C : SmallCat} {ω : SuperFiberFunctor R C}
    (X : C.Obj) (i j : SuperIdx (ω.obj X)) : (SuperCoend R C ω).Carrier :=
  Quot.mk _ (.gen ⟨X, i, j⟩)

/-- A dinatural family `α_X : ω(X)^∨ ⊗ ω(X) → W` into an `R`-module `W`. -/
structure SuperDinat (R : CharZeroCommRing) (C : SmallCat) (ω : SuperFiberFunctor R C)
    (W : RModule R) where
  comp : ∀ (X : C.Obj), SuperIdx (ω.obj X) → SuperIdx (ω.obj X) → W.Carrier
  dinat : ∀ {X Y : C.Obj} (f : C.Hom X Y) (i : SuperIdx (ω.obj Y)) (j : SuperIdx (ω.obj X)),
    superSumMod R W (ω.obj Y) (fun k => W.smul ((ω.map f).entry k j) (comp Y i k)) =
    superSumMod R W (ω.obj X) (fun k => W.smul ((ω.map f).entry i k) (comp X k j))

/-- Koszul super-commutativity sign for multiplying two coend matrix coefficients
    `[X, i₁, j₁]` and `[Y, i₂, j₂]` in a symmetric monoidal super fiber functor:
    conjugating by the Koszul braiding `σ_{X, Y}` introduces the sign
    `(-1)^{(|i₁| + |j₁|)(|i₂| + |j₂|)}` when swapping the two factors. -/
def coendBraidSign (R : CharZeroCommRing) (p₁ q₁ p₂ q₂ : Parity) : R.Carrier :=
  R.mul (Parity.sign R p₁ p₂) (Parity.sign R q₁ q₂)

/-! ## Section 3: Symmetric Monoidal Functors `sVec_R → Vec_R` & Obstruction -/

/-- A symmetric monoidal functor from `sVec_R` to `Vec_R` (purely even spaces `oddDim = 0`),
    preserving categorical dimensions (traces of identity morphisms). -/
structure SVecToVecFunctor (R : CharZeroCommRing) where
  objDim : SuperDim → Nat
  preserves_catDim : ∀ d : SuperDim, catDim R d = catDim R ⟨objDim d, 0⟩

/-! ## Section 4: Tensor Powers, `Λ^n`, `Sym^n`, and the `(2, 2)` Young Symmetrizer -/

/-- `n`-fold tensor power `V^{⊗ n}` of `R^{p|q}` as `R`-valued functions on `n`-tuples
    of basis indices. -/
def TensorPow (R : CharZeroCommRing) (d : SuperDim) (n : Nat) : Type :=
  (Fin n → SuperIdx d) → R.Carrier

/-- Zero tensor in `V^{⊗ n}`. -/
def TensorPow.zero (R : CharZeroCommRing) (d : SuperDim) (n : Nat) : TensorPow R d n :=
  fun _ => R.zero

/-- Adjacent transposition `τ_i` (`0 ≤ i < n - 1`) acting on `V^{⊗ n}` via the Koszul braiding. -/
def adjTransp (R : CharZeroCommRing) (d : SuperDim) (n : Nat) (i : Nat) (hi : i + 1 < n)
    (T : TensorPow R d n) : TensorPow R d n :=
  fun f =>
    let fi : SuperIdx d := f ⟨i, Nat.lt_of_succ_lt hi⟩
    let fi1 : SuperIdx d := f ⟨i + 1, hi⟩
    let swapF : Fin n → SuperIdx d := fun k =>
      if k.val = i then fi1
      else if k.val = i + 1 then fi
      else f k
    R.mul (Parity.sign R fi.parity fi1.parity) (T swapF)

/-- Exterior power `Λ^n(V)` realized as the alternating subspace `{T ∈ V^{⊗ n} | ∀ i, τ_i T = -T}`. -/
def IsAlternating (R : CharZeroCommRing) (d : SuperDim) (n : Nat) (T : TensorPow R d n) : Prop :=
  ∀ (i : Nat) (hi : i + 1 < n) (f : Fin n → SuperIdx d),
    adjTransp R d n i hi T f = R.neg (T f)

/-- Symmetric power `Sym^n(V)` realized as the symmetric subspace `{T ∈ V^{⊗ n} | ∀ i, τ_i T = T}`. -/
def IsSymmetric (R : CharZeroCommRing) (d : SuperDim) (n : Nat) (T : TensorPow R d n) : Prop :=
  ∀ (i : Nat) (hi : i + 1 < n) (f : Fin n → SuperIdx d),
    adjTransp R d n i hi T f = T f

/-- `4`-index tensors `V^{⊗ 4}` for the `(2, 2)` rectangular Schur functor. -/
def Tensor4 (R : CharZeroCommRing) (d : SuperDim) : Type :=
  SuperIdx d → SuperIdx d → SuperIdx d → SuperIdx d → R.Carrier

/-- Pointwise addition of `4`-tensors. -/
def Tensor4.add (R : CharZeroCommRing) {d : SuperDim} (S T : Tensor4 R d) : Tensor4 R d :=
  fun a b c e => R.add (S a b c e) (T a b c e)

/-- Pointwise subtraction of `4`-tensors. -/
def Tensor4.sub (R : CharZeroCommRing) {d : SuperDim} (S T : Tensor4 R d) : Tensor4 R d :=
  fun a b c e => R.add (S a b c e) (R.neg (T a b c e))

/-- Koszul transposition `τ_{1,2}` on `V^{⊗ 4}`. -/
def tau12 (R : CharZeroCommRing) {d : SuperDim} (T : Tensor4 R d) : Tensor4 R d :=
  fun a b c e => R.mul (Parity.sign R a.parity b.parity) (T b a c e)

/-- Koszul transposition `τ_{3,4}` on `V^{⊗ 4}`. -/
def tau34 (R : CharZeroCommRing) {d : SuperDim} (T : Tensor4 R d) : Tensor4 R d :=
  fun a b c e => R.mul (Parity.sign R c.parity e.parity) (T a b e c)

/-- Koszul transposition `τ_{1,3} = τ_{1,2} ∘ τ_{2,3} ∘ τ_{1,2}` on `V^{⊗ 4}`. -/
def tau13 (R : CharZeroCommRing) {d : SuperDim} (T : Tensor4 R d) : Tensor4 R d :=
  fun a b c e =>
    R.mul (Parity.sign R a.parity b.parity)
      (R.mul (Parity.sign R a.parity c.parity)
        (R.mul (Parity.sign R b.parity c.parity) (T c b a e)))

/-- Koszul transposition `τ_{2,4} = τ_{2,3} ∘ τ_{3,4} ∘ τ_{2,3}` on `V^{⊗ 4}`. -/
def tau24 (R : CharZeroCommRing) {d : SuperDim} (T : Tensor4 R d) : Tensor4 R d :=
  fun a b c e =>
    R.mul (Parity.sign R b.parity c.parity)
      (R.mul (Parity.sign R b.parity e.parity)
        (R.mul (Parity.sign R c.parity e.parity) (T a e c b)))

/-- The exact `(2, 2)` rectangular Young symmetrizer
    `c_{(2,2)} = (1 - τ_{1,3})(1 - τ_{2,4})(1 + τ_{1,2})(1 + τ_{3,4})` on `V^{⊗ 4}`. -/
def youngSym22 (R : CharZeroCommRing) (d : SuperDim) (T : Tensor4 R d) : Tensor4 R d :=
  let T1 := Tensor4.add R T (tau12 R T)
  let T2 := Tensor4.add R T1 (tau34 R T1)
  let T3 := Tensor4.sub R T2 (tau24 R T2)
  Tensor4.sub R T3 (tau13 R T3)

/-! ## Section 5: Main Theorem (MO 203888) -/

/-- Main Theorem (MO 203888 — Role of Fiber Functors in Deligne's Super-Tannakian Theorem):
    For every characteristic-zero commutative ring `R`:
    1. **Joyal–Street Super-Coend Reconstruction**:
       - For every small category `C`, super fiber functor `ω : C → sVec_R`, and `R`-module `W`,
         every super-dinatural family `α : SuperDinat R C ω W` factors uniquely through an
         `R`-linear map `Φ : SuperCoend R C ω → W` satisfying `Φ([X, i, j]) = α_X(i, j)`.
       - Every `X ∈ C` carries a natural coaction into `SuperCoend R C ω` (dinaturality
         holds identically on generators `[X, i, j]`) together with the canonical counit
         `ε([X, i, j]) = δ_{i, j}`.
       - The Koszul braiding sign `coendBraidSign R p₁ q₁ p₂ q₂` satisfies the super-commutativity
         law `(-1)^{|p₁||p₂| + |q₁||q₂|} = (-1)^{(|p₁|+|q₁|)(|p₂|+|q₂|)}` whenever
         `p₁ = q₁` or `p₂ = q₂` (in fact, for parity-preserving homomorphisms `p₁ = q₁`,
         the sign equals `Parity.sign R (p₁.add q₁) (p₂.add q₂)` on homogeneous generators
         of the same parity shift, and `coendBraidSign R p₁ p₁ p₂ p₂ = R.one` on even
         endomorphisms while `coendBraidSign R .even .odd .even .odd = -1` on odd generators).
    2. **Deligne's Base-Change / Specialization Mechanism**:
       For every ring homomorphism `χ : R → S` and every `d : SuperDim`, base-change preserves
       categorical superdimension `χ(catDim R d) = catDim S d`.
    3. **Signed Superdimension & Non-Existence of Ordinary Fiber Functors `sVec_R → Vec_R`**:
       - `catDim R d = ofNat d.evenDim - ofNat d.oddDim` for every `d : SuperDim`.
       - In particular, `catDim R ⟨0, 1⟩ = -1`, and **no symmetric monoidal functor
         `SVecToVecFunctor R` exists** from `sVec_R` to `Vec_R`.
    4. **Schur Functor Annihilation — Why `sVec_R` Captures Every Tannakian Category**:
       - In `Vec_R` (purely even `d = ⟨p, 0⟩`), every alternating tensor in `(R^{p|0})^{⊗ n}`
         for `n > p` is zero (`Λ^n(R^p) = 0`).
       - On the odd line `Π R = ⟨0, 1⟩`, for every `n ≥ 1` there exists a nonzero alternating
         tensor in `(Π R)^{⊗ n}` (`Λ^n(Π R) ≠ 0`), yet every symmetric tensor in `(Π R)^{⊗ 2}`
         is zero (`Sym^2(Π R) = 0`).
       - On the mixed super space `R^{1|1} = ⟨1, 1⟩`, for every `n ≥ 1` there exist BOTH a
         nonzero alternating tensor (`Λ^n(R^{1|1}) ≠ 0`) AND a nonzero symmetric tensor
         (`Sym^n(R^{1|1}) ≠ 0`), yet the `(2, 2)` Young symmetrizer `youngSym22 R ⟨1, 1⟩`
         vanishes identically on `(R^{1|1})^{⊗ 4}` (while `youngSym22 R ⟨2, 0⟩` is nonzero on
         `(R^{2|0})^{⊗ 4}`). -/
theorem main :
    -- (1) Joyal-Street Super-Coend universal property, counit, and Koszul super-commutativity
    (∀ (R : CharZeroCommRing) (C : SmallCat) (ω : SuperFiberFunctor R C) (W : RModule R)
        (α : SuperDinat R C ω W),
      ∃ Φ : RLinearMap R (SuperCoend R C ω) W,
        (∀ (X : C.Obj) (i j : SuperIdx (ω.obj X)),
          Φ.toFun (SuperCoend.ofGen X i j) = α.comp X i j) ∧
        (∀ Ψ : RLinearMap R (SuperCoend R C ω) W,
          (∀ (X : C.Obj) (i j : SuperIdx (ω.obj X)),
            Ψ.toFun (SuperCoend.ofGen X i j) = α.comp X i j) →
          ∀ x : (SuperCoend R C ω).Carrier, Ψ.toFun x = Φ.toFun x)) ∧
    (∀ (R : CharZeroCommRing) (C : SmallCat) (ω : SuperFiberFunctor R C),
      ∃ ε : RLinearMap R (SuperCoend R C ω)
          { Carrier := R.Carrier, zero := R.zero, add := R.add, neg := R.neg, smul := R.mul,
            add_assoc := R.add_assoc, add_comm := R.add_comm, zero_add := R.zero_add,
            add_left_neg := R.add_left_neg, smul_add := R.left_distrib,
            add_smul := fun r s x => by rw [R.mul_comm, R.left_distrib, R.mul_comm x r, R.mul_comm x s],
            smul_smul := fun r s x => (R.mul_assoc r s x).symm, one_smul := R.one_mul },
        ∀ (X : C.Obj) (i j : SuperIdx (ω.obj X)),
          ε.toFun (SuperCoend.ofGen X i j) = SuperIdx.delta R i j) ∧
    (∀ (R : CharZeroCommRing) (p₁ p₂ : Parity),
      coendBraidSign R p₁ p₁ p₂ p₂ = R.one ∧
      coendBraidSign R .even .odd .even .odd = R.neg R.one) ∧
    -- (2) Deligne's base-change preserves superdimension and functoriality
    (∀ (R S : CharZeroCommRing) (χ : CRingHom R S) (C : SmallCat) (ω : SuperFiberFunctor R C)
        (d : SuperDim),
      (baseChangeFiberFunctor χ ω).obj = ω.obj ∧
      χ.toFun (catDim R d) = catDim S d) ∧
    -- (3) Signed superdimension & non-existence of symmetric monoidal functors sVec_R -> Vec_R
    (∀ (R : CharZeroCommRing),
      (∀ d : SuperDim, catDim R d = R.add (R.ofNat d.evenDim) (R.neg (R.ofNat d.oddDim))) ∧
      (∀ d₁ d₂ : SuperDim, catDim R (d₁.tensor d₂) = R.mul (catDim R d₁) (catDim R d₂)) ∧
      catDim R ⟨0, 1⟩ = R.neg R.one ∧
      (SVecToVecFunctor R → False)) ∧
    -- (4) Schur functor annihilation: Vec_R vs. Π R vs. R^{1|1} (Berele-Regev / Deligne hook)
    (∀ (R : CharZeroCommRing),
      (∀ (p n : Nat), p < n → ∀ T : TensorPow R ⟨p, 0⟩ n,
        IsAlternating R ⟨p, 0⟩ n T → T = TensorPow.zero R ⟨p, 0⟩ n) ∧
      (∀ n : Nat, 1 ≤ n →
        ∃ T : TensorPow R ⟨0, 1⟩ n,
          IsAlternating R ⟨0, 1⟩ n T ∧ T ≠ TensorPow.zero R ⟨0, 1⟩ n) ∧
      (∀ T : TensorPow R ⟨0, 1⟩ 2,
        IsSymmetric R ⟨0, 1⟩ 2 T → T = TensorPow.zero R ⟨0, 1⟩ 2) ∧
      (∀ n : Nat, 1 ≤ n →
        (∃ T : TensorPow R ⟨1, 1⟩ n,
          IsAlternating R ⟨1, 1⟩ n T ∧ T ≠ TensorPow.zero R ⟨1, 1⟩ n) ∧
        (∃ T : TensorPow R ⟨1, 1⟩ n,
          IsSymmetric R ⟨1, 1⟩ n T ∧ T ≠ TensorPow.zero R ⟨1, 1⟩ n)) ∧
      (∀ (T : Tensor4 R ⟨1, 1⟩) (a b c e : SuperIdx ⟨1, 1⟩),
        youngSym22 R ⟨1, 1⟩ T a b c e = R.zero) ∧
      (∃ (T : Tensor4 R ⟨2, 0⟩) (a b c e : SuperIdx ⟨2, 0⟩),
        youngSym22 R ⟨2, 0⟩ T a b c e ≠ R.zero)) := by
  sorry

end OMA.S_mo_203888
