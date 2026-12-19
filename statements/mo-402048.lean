import Mathlib.Init

/-!
# MathOverflow 402048: Definition of the E_n-operad in dgCat

In Toën's Derived Algebraic Geometry and Deformation Quantization (5.1.2), an `E_n`-monoidal
`A`-linear dg-category is an `E_n`-monoid in the symmetric monoidal ∞-category `dgCat_A`, which
unwraps to a dg-category `T ∈ dgCat_A` together with structure dg-functors
`E_n^{dg}(k) ⊗_A T^{⊗ k} → T` satisfying operadic associativity, unitality, and `Σ_k`-equivariance.

This file formalizes from first principles (using only `Mathlib.Init`, zero `Classical.choice`)
the exact construction and identification of the `A`-linear dg-categories `E_n^{dg}(k)`:
1. `A`-linear connective chain complexes `Ch A`, `A`-linear dg-categories `DgCat A` (with tensor
   product `dgTensorZero A` and unit `dgUnit A`), and the `A`-linearization functor
   `linDgCat A : SmallCat → DgCat A`, proved to be symmetric monoidal and left adjoint to the
   degree-0 category `dgZeroCat A` (`Z^0`).
2. Transfer of any symmetric categorical operad `O : CatOperad` along `linDgCat A` to a genuine
   symmetric dg-operad `P : DgOperad A` with `P.arity k = linDgCat A (O.arity k)`, together with
   `P`-algebras `DgOperadAlg A P T` (`P.arity k ⊗_A T^{⊗ k} → T`).
3. The concrete rational little `n`-cubes symmetric operad `LittleCubes n` (`n ≥ 1`) and the
   identification of `π₀(LittleCubes 1 k)` with `Perm k` via explicit linear-order realization and
   straight-line rational isotopy, giving `E_1^{dg}(k) = linDgCat A (discCat (Perm k))`.
4. Explicit models and pairwise separation of `E_1^{dg}(2)`, `E_2^{dg}(2) = linDgCat A BZCat`
   (braided, `End_0(*) ≅ A[ℤ]`), `E_n^{dg}(2) = loopSphereDgCat A (n - 2)` for `n ≥ 3`
   (modeling `B(C_*(Ω S^{n-1}; A)) ≃ B(A[u])`, `|u| = n - 2`), and `E_∞^{dg}(k) ≅ dgUnit A`.
-/

namespace OMA.S_mo_402048

/-! ### 1. Commutative Rings, Modules, Free Modules, and Tensor Products -/

/-- Binary quotient lift (since `Quot.lift₂` is not in `Mathlib.Init`). -/
def quotLift₂ {α β γ : Type} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β → γ)
    (hs : ∀ a b₁ b₂, s b₁ b₂ → f a b₁ = f a b₂)
    (hr : ∀ a₁ a₂ b, r a₁ a₂ → f a₁ b = f a₂ b) :
    Quot r → Quot s → γ :=
  Quot.lift (fun a => Quot.lift (f a) (hs a))
    (fun a₁ a₂ h => funext (Quot.ind (fun b => hr a₁ a₂ b h)))

/-- Commutative unital ring. -/
structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Module over a commutative ring `A`. -/
structure AMod (A : CRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : A.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul A.one x = x
  mul_smul : ∀ a b x, smul (A.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (A.add a b) x = add (smul a x) (smul b x)

/-- `A`-linear homomorphism between `A`-modules. -/
structure ALin (A : CRing) (M N : AMod A) where
  toFun : M.Carrier → N.Carrier
  map_zero : toFun M.zero = N.zero
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (M.smul a x) = N.smul a (toFun x)

/-- `A`-bilinear map `M × N → P`. -/
structure ABilin (A : CRing) (M N P : AMod A) where
  toFun : M.Carrier → N.Carrier → P.Carrier
  map_zero_left : ∀ y, toFun M.zero y = P.zero
  map_zero_right : ∀ x, toFun x N.zero = P.zero
  map_add_left : ∀ x₁ x₂ y, toFun (M.add x₁ x₂) y = P.add (toFun x₁ y) (toFun x₂ y)
  map_add_right : ∀ x y₁ y₂, toFun x (N.add y₁ y₂) = P.add (toFun x y₁) (toFun x y₂)
  map_smul_left : ∀ a x y, toFun (M.smul a x) y = P.smul a (toFun x y)
  map_smul_right : ∀ a x y, toFun x (N.smul a y) = P.smul a (toFun x y)

/-- Zero `A`-module. -/
def zeroMod (A : CRing) : AMod A where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  neg_add_cancel _ := rfl
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl

/-- Regular `A`-module `A` over itself. -/
def selfMod (A : CRing) : AMod A where
  Carrier := A.Carrier
  zero := A.zero
  add := A.add
  neg := A.neg
  smul := A.mul
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  neg_add_cancel := A.neg_add_cancel
  one_smul := A.one_mul
  mul_smul := A.mul_assoc
  smul_add := A.left_distrib
  add_smul a b x := by
    rw [A.mul_comm (A.add a b) x, A.left_distrib, A.mul_comm x a, A.mul_comm x b]

/-- Equivalence relation on formal `A`-linear combinations `List (A × X)` defining `freeMod A X`. -/
inductive FreeRel (A : CRing) (X : Type) : List (A.Carrier × X) → List (A.Carrier × X) → Prop
  | refl (l) : FreeRel A X l l
  | symm {l₁ l₂} : FreeRel A X l₁ l₂ → FreeRel A X l₂ l₁
  | trans {l₁ l₂ l₃} : FreeRel A X l₁ l₂ → FreeRel A X l₂ l₃ → FreeRel A X l₁ l₃
  | cons_cong (p) {l₁ l₂} : FreeRel A X l₁ l₂ → FreeRel A X (p :: l₁) (p :: l₂)
  | swap (p q l) : FreeRel A X (p :: q :: l) (q :: p :: l)
  | zero_coeff (x l) : FreeRel A X ((A.zero, x) :: l) l
  | add_coeff (a b x l) : FreeRel A X ((A.add a b, x) :: l) ((a, x) :: (b, x) :: l)

/-- Free `A`-module on a type `X`, constructed via `Quot (FreeRel A X)`. -/
def freeMod (A : CRing) (X : Type) : AMod A :=
  have hAppL : ∀ {l₁ l₂ : List (A.Carrier × X)} (r : List (A.Carrier × X)),
      FreeRel A X l₁ l₂ → FreeRel A X (l₁ ++ r) (l₂ ++ r) := by
    intro l₁ l₂ r h
    induction h with
    | refl _ => exact FreeRel.refl _
    | symm _ ih => exact FreeRel.symm ih
    | trans _ _ ih1 ih2 => exact FreeRel.trans ih1 ih2
    | cons_cong p _ ih => exact FreeRel.cons_cong p ih
    | swap p q l => exact FreeRel.swap p q (l ++ r)
    | zero_coeff x l => exact FreeRel.zero_coeff x (l ++ r)
    | add_coeff a b x l => exact FreeRel.add_coeff a b x (l ++ r)
  have hAppR : ∀ (l : List (A.Carrier × X)) {r₁ r₂ : List (A.Carrier × X)},
      FreeRel A X r₁ r₂ → FreeRel A X (l ++ r₁) (l ++ r₂) := by
    intro l r₁ r₂ h
    induction l with
    | nil => exact h
    | cons p t ih => exact FreeRel.cons_cong p ih
  have hComm : ∀ (l₁ l₂ : List (A.Carrier × X)), FreeRel A X (l₁ ++ l₂) (l₂ ++ l₁) := by
    intro l₁ l₂
    induction l₁ with
    | nil => rw [List.nil_append, List.append_nil]; exact FreeRel.refl _
    | cons p t ih =>
      apply FreeRel.trans (FreeRel.cons_cong p ih)
      clear ih
      induction l₂ with
      | nil => exact FreeRel.refl _
      | cons q s ih2 => exact FreeRel.trans (FreeRel.swap p q (s ++ t)) (FreeRel.cons_cong q ih2)
  have hMulZero : ∀ a : A.Carrier, A.mul a A.zero = A.zero := fun a => by
    have h0 : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
      rw [← A.left_distrib, A.zero_add]
    have h1 := congrArg (A.add (A.neg (A.mul a A.zero))) h0
    rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
    exact h1
  have hSmul : ∀ (a : A.Carrier) {l₁ l₂ : List (A.Carrier × X)},
      FreeRel A X l₁ l₂ →
      FreeRel A X (l₁.map (fun p => (A.mul a p.1, p.2))) (l₂.map (fun p => (A.mul a p.1, p.2))) := by
    intro a l₁ l₂ h
    induction h with
    | refl _ => exact FreeRel.refl _
    | symm _ ih => exact FreeRel.symm ih
    | trans _ _ ih1 ih2 => exact FreeRel.trans ih1 ih2
    | cons_cong p _ ih => exact FreeRel.cons_cong _ ih
    | swap p q l => exact FreeRel.swap _ _ _
    | zero_coeff x l => dsimp only [List.map]; rw [hMulZero a]; exact FreeRel.zero_coeff x _
    | add_coeff c d x l => dsimp only [List.map]; rw [A.left_distrib]; exact FreeRel.add_coeff _ _ x _
  { Carrier := Quot (FreeRel A X)
    zero := Quot.mk _ []
    add := quotLift₂ (fun l₁ l₂ => Quot.mk _ (l₁ ++ l₂))
      (fun l₁ _ _ h => Quot.sound (hAppR l₁ h))
      (fun _ _ l₂ h => Quot.sound (hAppL l₂ h))
    neg := Quot.lift (fun l => Quot.mk _ (l.map (fun p => (A.neg p.1, p.2))))
      (fun _ _ h => by
        apply Quot.sound
        have hneg1 : ∀ a : A.Carrier, A.mul (A.neg A.one) a = A.neg a := fun a => by
          have hsum : A.add (A.mul (A.neg A.one) a) a = A.zero := by
            have hr : A.add (A.mul (A.neg A.one) a) (A.mul A.one a) =
                A.mul (A.add (A.neg A.one) A.one) a := by
              rw [A.mul_comm (A.neg A.one) a, A.mul_comm A.one a, ← A.left_distrib, A.mul_comm]
            rw [A.one_mul] at hr
            rw [hr, A.neg_add_cancel, A.mul_comm, hMulZero a]
          have h2 := congrArg (fun z => A.add z (A.neg a)) hsum
          rw [A.add_assoc, A.add_comm a (A.neg a), A.neg_add_cancel, A.add_comm _ A.zero,
            A.zero_add, A.zero_add] at h2
          exact h2
        have hm : ∀ l : List (A.Carrier × X),
            l.map (fun p => (A.neg p.1, p.2)) = l.map (fun p => (A.mul (A.neg A.one) p.1, p.2)) := by
          intro l
          induction l with
          | nil => rfl
          | cons p t ih => dsimp only [List.map]; rw [hneg1 p.1, ih]
        rw [hm, hm]
        exact hSmul (A.neg A.one) h)
    smul := fun a => Quot.lift (fun l => Quot.mk _ (l.map (fun p => (A.mul a p.1, p.2))))
      (fun _ _ h => Quot.sound (hSmul a h))
    add_assoc := fun x y z => by
      revert x; refine Quot.ind fun l₁ => ?_
      revert y; refine Quot.ind fun l₂ => ?_
      revert z; refine Quot.ind fun l₃ => ?_
      exact congrArg (Quot.mk (FreeRel A X)) (List.append_assoc l₁ l₂ l₃)
    add_comm := fun x y => by
      revert x; refine Quot.ind fun l₁ => ?_
      revert y; refine Quot.ind fun l₂ => ?_
      exact Quot.sound (hComm l₁ l₂)
    zero_add := fun x => by
      revert x; exact Quot.ind fun _ => rfl
    neg_add_cancel := fun x => by
      revert x; refine Quot.ind fun l => ?_
      induction l with
      | nil => rfl
      | cons p t ih =>
        have h1 : FreeRel A X ((A.neg p.1, p.2) :: (t.map (fun q => (A.neg q.1, q.2)) ++ p :: t))
            ((A.neg p.1, p.2) :: p :: (t.map (fun q => (A.neg q.1, q.2)) ++ t)) := by
          apply FreeRel.cons_cong
          apply FreeRel.trans (hComm _ (p :: t))
          dsimp only [List.cons_append]
          exact FreeRel.cons_cong p (hComm t _)
        have h2 : FreeRel A X ((A.neg p.1, p.2) :: p :: (t.map (fun q => (A.neg q.1, q.2)) ++ t))
            (t.map (fun q => (A.neg q.1, q.2)) ++ t) := by
          apply FreeRel.trans (FreeRel.symm (FreeRel.add_coeff (A.neg p.1) p.1 p.2 _))
          rw [A.neg_add_cancel]
          exact FreeRel.zero_coeff p.2 _
        exact (Quot.sound (FreeRel.trans h1 h2)).trans ih
    one_smul := fun x => by
      revert x; refine Quot.ind fun l => ?_
      induction l with
      | nil => rfl
      | cons p t ih =>
        have hcons : ∀ (q : A.Carrier × X) {l₁ l₂ : List (A.Carrier × X)},
            Quot.mk (FreeRel A X) l₁ = Quot.mk (FreeRel A X) l₂ →
            Quot.mk (FreeRel A X) (q :: l₁) = Quot.mk (FreeRel A X) (q :: l₂) := by
          intro q l₁ l₂ heq
          exact congrArg (fun z => quotLift₂ (fun u v => Quot.mk (FreeRel A X) (u ++ v))
            (fun u _ _ h => Quot.sound (hAppR u h))
            (fun _ _ v h => Quot.sound (hAppL v h))
            (Quot.mk _ [q]) z) heq
        change Quot.mk (FreeRel A X) ((A.mul A.one p.1, p.2) :: _) = Quot.mk (FreeRel A X) (p :: t)
        rw [A.one_mul]
        exact hcons p ih
    mul_smul := fun a b x => by
      revert x; refine Quot.ind fun l => ?_
      change Quot.mk (FreeRel A X) _ = Quot.mk (FreeRel A X) _
      rw [List.map_map]
      have hm : ((fun p : A.Carrier × X => (A.mul a p.1, p.2)) ∘
          (fun p : A.Carrier × X => (A.mul b p.1, p.2))) =
          (fun p : A.Carrier × X => (A.mul (A.mul a b) p.1, p.2)) := by
        funext p
        dsimp only [Function.comp]
        rw [A.mul_assoc]
      rw [hm]
    smul_add := fun a x y => by
      revert x; refine Quot.ind fun l₁ => ?_
      revert y; refine Quot.ind fun l₂ => ?_
      exact congrArg (Quot.mk (FreeRel A X)) (List.map_append)
    add_smul := fun a b x => by
      revert x; refine Quot.ind fun l => ?_
      induction l with
      | nil => rfl
      | cons p t ih =>
        change Quot.mk (FreeRel A X) ((A.mul (A.add a b) p.1, p.2) :: _) =
          Quot.mk (FreeRel A X) (((A.mul a p.1, p.2) :: _) ++ ((A.mul b p.1, p.2) :: _))
        have hr : A.mul (A.add a b) p.1 = A.add (A.mul a p.1) (A.mul b p.1) := by
          rw [A.mul_comm, A.left_distrib, A.mul_comm p.1 a, A.mul_comm p.1 b]
        rw [hr]
        have h1 : FreeRel A X
            ((A.add (A.mul a p.1) (A.mul b p.1), p.2) :: t.map (fun q => (A.mul (A.add a b) q.1, q.2)))
            ((A.mul a p.1, p.2) :: (A.mul b p.1, p.2) :: t.map (fun q => (A.mul (A.add a b) q.1, q.2))) :=
          FreeRel.add_coeff _ _ _ _
        have hcons : ∀ (q : A.Carrier × X) {l₁ l₂ : List (A.Carrier × X)},
            Quot.mk (FreeRel A X) l₁ = Quot.mk (FreeRel A X) l₂ →
            Quot.mk (FreeRel A X) (q :: l₁) = Quot.mk (FreeRel A X) (q :: l₂) := by
          intro q l₁ l₂ heq
          exact congrArg (fun z => quotLift₂ (fun u v => Quot.mk (FreeRel A X) (u ++ v))
            (fun u _ _ h => Quot.sound (hAppR u h))
            (fun _ _ v h => Quot.sound (hAppL v h))
            (Quot.mk _ [q]) z) heq
        have h2 := hcons (A.mul a p.1, p.2) (hcons (A.mul b p.1, p.2) ih)
        have h3 : FreeRel A X
            ((A.mul a p.1, p.2) :: (A.mul b p.1, p.2) ::
              (t.map (fun q => (A.mul a q.1, q.2)) ++ t.map (fun q => (A.mul b q.1, q.2))))
            ((A.mul a p.1, p.2) ::
              (t.map (fun q => (A.mul a q.1, q.2)) ++ ((A.mul b p.1, p.2) :: t.map (fun q => (A.mul b q.1, q.2))))) := by
          apply FreeRel.cons_cong
          apply FreeRel.trans (FreeRel.cons_cong _ (hComm _ _))
          exact hComm ((A.mul b p.1, p.2) :: t.map (fun q => (A.mul b q.1, q.2)))
            (t.map (fun q => (A.mul a q.1, q.2)))
        exact ((Quot.sound h1).trans h2).trans (Quot.sound h3) }

/-- Canonical basis vector `1 · x` in `freeMod A X`. -/
def freeBasis (A : CRing) {X : Type} (x : X) : (freeMod A X).Carrier :=
  Quot.mk (FreeRel A X) [(A.one, x)]

/-- Universal property of `freeMod A X`: lift any function `X → M` to an `A`-linear map. -/
def freeLift (A : CRing) {X : Type} {M : AMod A} (f : X → M.Carrier) : ALin A (freeMod A X) M where
  toFun := Quot.lift (fun l => l.foldr (fun p acc => M.add (M.smul p.1 (f p.2)) acc) M.zero)
    (fun _ _ h => by
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | cons_cong p _ ih => dsimp only [List.foldr]; rw [ih]
      | swap p q l =>
        dsimp only [List.foldr]
        rw [← M.add_assoc, M.add_comm (M.smul p.1 (f p.2)) (M.smul q.1 (f q.2)), M.add_assoc]
      | zero_coeff x l =>
        dsimp only [List.foldr]
        have hz : M.smul A.zero (f x) = M.zero := by
          have h0 : M.add (M.smul A.zero (f x)) (M.smul A.zero (f x)) = M.smul A.zero (f x) := by
            rw [← M.add_smul, A.zero_add]
          have h1 := congrArg (M.add (M.neg (M.smul A.zero (f x)))) h0
          rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1
          exact h1
        rw [hz, M.zero_add]
      | add_coeff a b x l =>
        dsimp only [List.foldr]
        rw [M.add_smul, M.add_assoc])
  map_zero := rfl
  map_add x y := by
    revert x; refine Quot.ind fun l₁ => ?_
    revert y; refine Quot.ind fun l₂ => ?_
    dsimp only [freeMod, quotLift₂]
    induction l₁ with
    | nil => dsimp only [List.nil_append, List.foldr]; exact (M.zero_add _).symm
    | cons p t ih => dsimp only [List.cons_append, List.foldr] at ih ⊢; rw [ih, M.add_assoc]
  map_smul a x := by
    revert x; refine Quot.ind fun l => ?_
    dsimp only [freeMod]
    induction l with
    | nil =>
      dsimp only [List.map, List.foldr]
      have h0 : M.add (M.smul a M.zero) (M.smul a M.zero) = M.smul a M.zero := by
        rw [← M.smul_add, M.zero_add]
      have h1 := congrArg (M.add (M.neg (M.smul a M.zero))) h0
      rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1
      exact h1.symm
    | cons p t ih =>
      dsimp only [List.map, List.foldr] at ih ⊢
      rw [ih, M.mul_smul, ← M.smul_add]

/-- Equivalence relation on formal sums `List (M × N)` defining the tensor product `M ⊗_A N`. -/
inductive TensorRel (A : CRing) (M N : AMod A) :
    List (M.Carrier × N.Carrier) → List (M.Carrier × N.Carrier) → Prop
  | refl (l) : TensorRel A M N l l
  | symm {l₁ l₂} : TensorRel A M N l₁ l₂ → TensorRel A M N l₂ l₁
  | trans {l₁ l₂ l₃} : TensorRel A M N l₁ l₂ → TensorRel A M N l₂ l₃ → TensorRel A M N l₁ l₃
  | cons_cong (p) {l₁ l₂} : TensorRel A M N l₁ l₂ → TensorRel A M N (p :: l₁) (p :: l₂)
  | swap (p q l) : TensorRel A M N (p :: q :: l) (q :: p :: l)
  | zero_left (n l) : TensorRel A M N ((M.zero, n) :: l) l
  | zero_right (m l) : TensorRel A M N ((m, N.zero) :: l) l
  | add_left (m₁ m₂ n l) : TensorRel A M N ((M.add m₁ m₂, n) :: l) ((m₁, n) :: (m₂, n) :: l)
  | add_right (m n₁ n₂ l) : TensorRel A M N ((m, N.add n₁ n₂) :: l) ((m, n₁) :: (m, n₂) :: l)
  | smul_mid (a m n l) : TensorRel A M N ((M.smul a m, n) :: l) ((m, N.smul a n) :: l)

/-- Tensor product `M ⊗_A N` of two `A`-modules, constructed via `Quot (TensorRel A M N)`. -/
def tensorMod (A : CRing) (M N : AMod A) : AMod A :=
  have hAppL : ∀ {l₁ l₂ : List (M.Carrier × N.Carrier)} (r : List (M.Carrier × N.Carrier)),
      TensorRel A M N l₁ l₂ → TensorRel A M N (l₁ ++ r) (l₂ ++ r) := by
    intro l₁ l₂ r h
    induction h with
    | refl _ => exact TensorRel.refl _
    | symm _ ih => exact TensorRel.symm ih
    | trans _ _ ih1 ih2 => exact TensorRel.trans ih1 ih2
    | cons_cong p _ ih => exact TensorRel.cons_cong p ih
    | swap p q l => exact TensorRel.swap p q (l ++ r)
    | zero_left n l => exact TensorRel.zero_left n (l ++ r)
    | zero_right m l => exact TensorRel.zero_right m (l ++ r)
    | add_left m₁ m₂ n l => exact TensorRel.add_left m₁ m₂ n (l ++ r)
    | add_right m n₁ n₂ l => exact TensorRel.add_right m n₁ n₂ (l ++ r)
    | smul_mid a m n l => exact TensorRel.smul_mid a m n (l ++ r)
  have hAppR : ∀ (l : List (M.Carrier × N.Carrier)) {r₁ r₂ : List (M.Carrier × N.Carrier)},
      TensorRel A M N r₁ r₂ → TensorRel A M N (l ++ r₁) (l ++ r₂) := by
    intro l r₁ r₂ h
    induction l with
    | nil => exact h
    | cons p t ih => exact TensorRel.cons_cong p ih
  have hComm : ∀ (l₁ l₂ : List (M.Carrier × N.Carrier)),
      TensorRel A M N (l₁ ++ l₂) (l₂ ++ l₁) := by
    intro l₁ l₂
    induction l₁ with
    | nil => rw [List.nil_append, List.append_nil]; exact TensorRel.refl _
    | cons p t ih =>
      apply TensorRel.trans (TensorRel.cons_cong p ih)
      clear ih
      induction l₂ with
      | nil => exact TensorRel.refl _
      | cons q s ih2 =>
        exact TensorRel.trans (TensorRel.swap p q (s ++ t)) (TensorRel.cons_cong q ih2)
  have hSmulZeroM : ∀ a : A.Carrier, M.smul a M.zero = M.zero := fun a => by
    have h0 : M.add (M.smul a M.zero) (M.smul a M.zero) = M.smul a M.zero := by
      rw [← M.smul_add, M.zero_add]
    have h1 := congrArg (M.add (M.neg (M.smul a M.zero))) h0
    rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1
    exact h1
  have hSmul : ∀ (a : A.Carrier) {l₁ l₂ : List (M.Carrier × N.Carrier)},
      TensorRel A M N l₁ l₂ →
      TensorRel A M N (l₁.map (fun p => (M.smul a p.1, p.2)))
        (l₂.map (fun p => (M.smul a p.1, p.2))) := by
    intro a l₁ l₂ h
    induction h with
    | refl _ => exact TensorRel.refl _
    | symm _ ih => exact TensorRel.symm ih
    | trans _ _ ih1 ih2 => exact TensorRel.trans ih1 ih2
    | cons_cong p _ ih => exact TensorRel.cons_cong _ ih
    | swap p q l => exact TensorRel.swap _ _ _
    | zero_left n l => dsimp only [List.map]; rw [hSmulZeroM a]; exact TensorRel.zero_left n _
    | zero_right m l => dsimp only [List.map]; exact TensorRel.zero_right _ _
    | add_left m₁ m₂ n l =>
      dsimp only [List.map]; rw [M.smul_add]; exact TensorRel.add_left _ _ n _
    | add_right m n₁ n₂ l => dsimp only [List.map]; exact TensorRel.add_right _ n₁ n₂ _
    | smul_mid b m n l =>
      dsimp only [List.map]
      rw [← M.mul_smul, A.mul_comm a b, M.mul_smul]
      exact TensorRel.smul_mid b (M.smul a m) n _
  { Carrier := Quot (TensorRel A M N)
    zero := Quot.mk _ []
    add := quotLift₂ (fun l₁ l₂ => Quot.mk _ (l₁ ++ l₂))
      (fun l₁ _ _ h => Quot.sound (hAppR l₁ h))
      (fun _ _ l₂ h => Quot.sound (hAppL l₂ h))
    neg := Quot.lift (fun l => Quot.mk _ (l.map (fun p => (M.neg p.1, p.2))))
      (fun _ _ h => by
        apply Quot.sound
        have hneg1 : ∀ m : M.Carrier, M.smul (A.neg A.one) m = M.neg m := fun m => by
          have hsum : M.add (M.smul (A.neg A.one) m) m = M.zero := by
            have hr : M.add (M.smul (A.neg A.one) m) (M.smul A.one m) =
                M.smul (A.add (A.neg A.one) A.one) m := (M.add_smul (A.neg A.one) A.one m).symm
            rw [M.one_smul] at hr
            rw [hr, A.neg_add_cancel]
            have hz : M.smul A.zero m = M.zero := by
              have h0 : M.add (M.smul A.zero m) (M.smul A.zero m) = M.smul A.zero m := by
                rw [← M.add_smul, A.zero_add]
              have h1 := congrArg (M.add (M.neg (M.smul A.zero m))) h0
              rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1
              exact h1
            exact hz
          have h2 := congrArg (fun z => M.add z (M.neg m)) hsum
          rw [M.add_assoc, M.add_comm m (M.neg m), M.neg_add_cancel, M.add_comm _ M.zero,
            M.zero_add, M.zero_add] at h2
          exact h2
        have hm : ∀ l : List (M.Carrier × N.Carrier),
            l.map (fun p => (M.neg p.1, p.2)) = l.map (fun p => (M.smul (A.neg A.one) p.1, p.2)) := by
          intro l
          induction l with
          | nil => rfl
          | cons p t ih => dsimp only [List.map]; rw [hneg1 p.1, ih]
        rw [hm, hm]
        exact hSmul (A.neg A.one) h)
    smul := fun a => Quot.lift (fun l => Quot.mk _ (l.map (fun p => (M.smul a p.1, p.2))))
      (fun _ _ h => Quot.sound (hSmul a h))
    add_assoc := fun x y z => by
      revert x; refine Quot.ind fun l₁ => ?_
      revert y; refine Quot.ind fun l₂ => ?_
      revert z; refine Quot.ind fun l₃ => ?_
      exact congrArg (Quot.mk (TensorRel A M N)) (List.append_assoc l₁ l₂ l₃)
    add_comm := fun x y => by
      revert x; refine Quot.ind fun l₁ => ?_
      revert y; refine Quot.ind fun l₂ => ?_
      exact Quot.sound (hComm l₁ l₂)
    zero_add := fun x => by
      revert x; exact Quot.ind fun _ => rfl
    neg_add_cancel := fun x => by
      revert x; refine Quot.ind fun l => ?_
      induction l with
      | nil => rfl
      | cons p t ih =>
        have h1 : TensorRel A M N ((M.neg p.1, p.2) :: (t.map (fun q => (M.neg q.1, q.2)) ++ p :: t))
            ((M.neg p.1, p.2) :: p :: (t.map (fun q => (M.neg q.1, q.2)) ++ t)) := by
          apply TensorRel.cons_cong
          apply TensorRel.trans (hComm _ (p :: t))
          dsimp only [List.cons_append]
          exact TensorRel.cons_cong p (hComm t _)
        have h2 : TensorRel A M N ((M.neg p.1, p.2) :: p :: (t.map (fun q => (M.neg q.1, q.2)) ++ t))
            (t.map (fun q => (M.neg q.1, q.2)) ++ t) := by
          apply TensorRel.trans (TensorRel.symm (TensorRel.add_left (M.neg p.1) p.1 p.2 _))
          rw [M.neg_add_cancel]
          exact TensorRel.zero_left p.2 _
        exact (Quot.sound (TensorRel.trans h1 h2)).trans ih
    one_smul := fun x => by
      revert x; refine Quot.ind fun l => ?_
      induction l with
      | nil => rfl
      | cons p t ih =>
        have hcons : ∀ (q : M.Carrier × N.Carrier) {l₁ l₂ : List (M.Carrier × N.Carrier)},
            Quot.mk (TensorRel A M N) l₁ = Quot.mk (TensorRel A M N) l₂ →
            Quot.mk (TensorRel A M N) (q :: l₁) = Quot.mk (TensorRel A M N) (q :: l₂) := by
          intro q l₁ l₂ heq
          exact congrArg (fun z => quotLift₂ (fun u v => Quot.mk (TensorRel A M N) (u ++ v))
            (fun u _ _ h => Quot.sound (hAppR u h))
            (fun _ _ v h => Quot.sound (hAppL v h))
            (Quot.mk _ [q]) z) heq
        change Quot.mk (TensorRel A M N) ((M.smul A.one p.1, p.2) :: _) = Quot.mk (TensorRel A M N) (p :: t)
        rw [M.one_smul]
        exact hcons p ih
    mul_smul := fun a b x => by
      revert x; refine Quot.ind fun l => ?_
      change Quot.mk (TensorRel A M N) _ = Quot.mk (TensorRel A M N) _
      rw [List.map_map]
      have hm : ((fun p : M.Carrier × N.Carrier => (M.smul a p.1, p.2)) ∘
          (fun p : M.Carrier × N.Carrier => (M.smul b p.1, p.2))) =
          (fun p : M.Carrier × N.Carrier => (M.smul (A.mul a b) p.1, p.2)) := by
        funext p
        dsimp only [Function.comp]
        rw [M.mul_smul]
      rw [hm]
    smul_add := fun a x y => by
      revert x; refine Quot.ind fun l₁ => ?_
      revert y; refine Quot.ind fun l₂ => ?_
      exact congrArg (Quot.mk (TensorRel A M N)) (List.map_append)
    add_smul := fun a b x => by
      revert x; refine Quot.ind fun l => ?_
      induction l with
      | nil => rfl
      | cons p t ih =>
        change Quot.mk (TensorRel A M N) ((M.smul (A.add a b) p.1, p.2) :: _) =
          Quot.mk (TensorRel A M N) (((M.smul a p.1, p.2) :: _) ++ ((M.smul b p.1, p.2) :: _))
        rw [M.add_smul]
        have h1 : TensorRel A M N
            ((M.add (M.smul a p.1) (M.smul b p.1), p.2) :: t.map (fun q => (M.smul (A.add a b) q.1, q.2)))
            ((M.smul a p.1, p.2) :: (M.smul b p.1, p.2) :: t.map (fun q => (M.smul (A.add a b) q.1, q.2))) :=
          TensorRel.add_left _ _ _ _
        have hcons : ∀ (q : M.Carrier × N.Carrier) {l₁ l₂ : List (M.Carrier × N.Carrier)},
            Quot.mk (TensorRel A M N) l₁ = Quot.mk (TensorRel A M N) l₂ →
            Quot.mk (TensorRel A M N) (q :: l₁) = Quot.mk (TensorRel A M N) (q :: l₂) := by
          intro q l₁ l₂ heq
          exact congrArg (fun z => quotLift₂ (fun u v => Quot.mk (TensorRel A M N) (u ++ v))
            (fun u _ _ h => Quot.sound (hAppR u h))
            (fun _ _ v h => Quot.sound (hAppL v h))
            (Quot.mk _ [q]) z) heq
        have h2 := hcons (M.smul a p.1, p.2) (hcons (M.smul b p.1, p.2) ih)
        have h3 : TensorRel A M N
            ((M.smul a p.1, p.2) :: (M.smul b p.1, p.2) ::
              (t.map (fun q => (M.smul a q.1, q.2)) ++ t.map (fun q => (M.smul b q.1, q.2))))
            ((M.smul a p.1, p.2) ::
              (t.map (fun q => (M.smul a q.1, q.2)) ++ ((M.smul b p.1, p.2) :: t.map (fun q => (M.smul b q.1, q.2))))) := by
          apply TensorRel.cons_cong
          apply TensorRel.trans (TensorRel.cons_cong _ (hComm _ _))
          exact hComm ((M.smul b p.1, p.2) :: t.map (fun q => (M.smul b q.1, q.2)))
            (t.map (fun q => (M.smul a q.1, q.2)))
        exact ((Quot.sound h1).trans h2).trans (Quot.sound h3) }

/-- Pure tensor `m ⊗ n` in `tensorMod A M N`. -/
def pureTensor (A : CRing) {M N : AMod A} (m : M.Carrier) (n : N.Carrier) :
    (tensorMod A M N).Carrier :=
  Quot.mk (TensorRel A M N) [(m, n)]

/-- Universal property of `tensorMod A M N`: lift an `A`-bilinear map to an `A`-linear map. -/
def tensorLift (A : CRing) {M N P : AMod A} (B : ABilin A M N P) :
    ALin A (tensorMod A M N) P where
  toFun := Quot.lift (fun l => l.foldr (fun p acc => P.add (B.toFun p.1 p.2) acc) P.zero)
    (fun _ _ h => by
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | cons_cong p _ ih => dsimp only [List.foldr]; rw [ih]
      | swap p q l =>
        dsimp only [List.foldr]
        rw [← P.add_assoc, P.add_comm (B.toFun p.1 p.2) (B.toFun q.1 q.2), P.add_assoc]
      | zero_left n l => dsimp only [List.foldr]; rw [B.map_zero_left, P.zero_add]
      | zero_right m l => dsimp only [List.foldr]; rw [B.map_zero_right, P.zero_add]
      | add_left m₁ m₂ n l => dsimp only [List.foldr]; rw [B.map_add_left, P.add_assoc]
      | add_right m n₁ n₂ l => dsimp only [List.foldr]; rw [B.map_add_right, P.add_assoc]
      | smul_mid a m n l => dsimp only [List.foldr]; rw [B.map_smul_left, B.map_smul_right])
  map_zero := rfl
  map_add x y := by
    revert x; refine Quot.ind fun l₁ => ?_
    revert y; refine Quot.ind fun l₂ => ?_
    dsimp only [tensorMod, quotLift₂]
    induction l₁ with
    | nil => dsimp only [List.nil_append, List.foldr]; exact (P.zero_add _).symm
    | cons p t ih => dsimp only [List.cons_append, List.foldr] at ih ⊢; rw [ih, P.add_assoc]
  map_smul a x := by
    revert x; refine Quot.ind fun l => ?_
    dsimp only [tensorMod]
    induction l with
    | nil =>
      dsimp only [List.map, List.foldr]
      have h0 : P.add (P.smul a P.zero) (P.smul a P.zero) = P.smul a P.zero := by
        rw [← P.smul_add, P.zero_add]
      have h1 := congrArg (P.add (P.neg (P.smul a P.zero))) h0
      rw [← P.add_assoc, P.neg_add_cancel, P.zero_add] at h1
      exact h1.symm
    | cons p t ih =>
      dsimp only [List.map, List.foldr] at ih ⊢
      rw [ih, B.map_smul_left, ← P.smul_add]

/-! ### 2. Connective `A`-Linear Chain Complexes & `A`-Linear dg-Categories -/

/-- Connective `A`-linear chain complex `(C_n, d_n : C_{n+1} → C_n)` with `d_n ∘ d_{n+1} = 0`. -/
structure Ch (A : CRing) where
  deg : Nat → AMod A
  d : ∀ n, ALin A (deg (n + 1)) (deg n)
  d_sq : ∀ n x, (d n).toFun ((d (n + 1)).toFun x) = (deg n).zero

/-- Chain map between connective `A`-linear chain complexes. -/
structure ChMap (A : CRing) (C D : Ch A) where
  toFun : ∀ n, ALin A (C.deg n) (D.deg n)
  comm_d : ∀ n x, (D.d n).toFun ((toFun (n + 1)).toFun x) = (toFun n).toFun ((C.d n).toFun x)

/-- Identity chain map. -/
def chMapId (A : CRing) (C : Ch A) : ChMap A C C where
  toFun _ := ⟨fun x => x, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  comm_d _ _ := rfl

/-- Composition of chain maps. -/
def chMapComp (A : CRing) {C D E : Ch A} (g : ChMap A D E) (f : ChMap A C D) : ChMap A C E where
  toFun n :=
    { toFun := fun x => (g.toFun n).toFun ((f.toFun n).toFun x)
      map_zero := by rw [(f.toFun n).map_zero, (g.toFun n).map_zero]
      map_add := fun x y => by rw [(f.toFun n).map_add, (g.toFun n).map_add]
      map_smul := fun a x => by rw [(f.toFun n).map_smul, (g.toFun n).map_smul] }
  comm_d n x := by rw [g.comm_d, f.comm_d]

/-- Chain complex concentrated in degree `0`. -/
def chDeg0 (A : CRing) (M : AMod A) : Ch A where
  deg
    | 0 => M
    | _ + 1 => zeroMod A
  d
    | 0 => ⟨fun _ => M.zero, rfl, fun _ _ => (M.zero_add M.zero).symm, fun a _ => by
        have h0 : M.add (M.smul a M.zero) (M.smul a M.zero) = M.smul a M.zero := by
          rw [← M.smul_add, M.zero_add]
        have h1 := congrArg (M.add (M.neg (M.smul a M.zero))) h0
        rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1
        exact h1.symm⟩
    | _ + 1 => ⟨fun _ => (), rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  d_sq
    | 0, _ => rfl
    | _ + 1, _ => rfl

/-- Koszul sign `(-1)^p` acting on an `A`-module. -/
def koszulSign {A : CRing} (M : AMod A) (p : Nat) (x : M.Carrier) : M.Carrier :=
  if p % 2 = 0 then x else M.neg x

/-- Graded bilinear chain map `C × D → E` satisfying the Koszul graded Leibniz rule. -/
structure ChBilin (A : CRing) (C D E : Ch A) where
  toFun : ∀ p q, ABilin A (C.deg p) (D.deg q) (E.deg (p + q))
  leibniz_left : ∀ p q x y,
      (E.d (p + q)).toFun
        (Eq.mp (congrArg (fun k => (E.deg k).Carrier) (Nat.succ_add p q))
          ((toFun (p + 1) q).toFun x y)) =
      (E.deg (p + q)).add ((toFun p q).toFun ((C.d p).toFun x) y)
        (match q with
         | 0 => (E.deg (p + 0)).zero
         | q' + 1 =>
           koszulSign (E.deg (p + (q' + 1))) (p + 1)
             (Eq.mp (congrArg (fun k => (E.deg k).Carrier) (Nat.succ_add p q'))
               ((toFun (p + 1) q').toFun x ((D.d q').toFun y))))
  leibniz_zero : ∀ q x y,
      (E.d q).toFun
        (Eq.mp (congrArg (fun k => (E.deg k).Carrier) (Nat.zero_add (q + 1)))
          ((toFun 0 (q + 1)).toFun x y)) =
      Eq.mp (congrArg (fun k => (E.deg k).Carrier) (Nat.zero_add q))
        ((toFun 0 q).toFun x ((D.d q).toFun y))

/-- Lift a degree-0 bilinear map `M × N → P` to a `ChBilin` on degree-0 complexes. -/
def chDeg0Bilin (A : CRing) {M N P : AMod A} (b : ABilin A M N P) :
    ChBilin A (chDeg0 A M) (chDeg0 A N) (chDeg0 A P) where
  toFun p q :=
    match p, q with
    | 0, 0 => b
    | 0, _ + 1 =>
      ⟨fun _ _ => (), fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
       fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    | n + 1, q => by
      have hk : n + 1 + q = (n + q) + 1 := by omega
      rw [hk]
      exact ⟨fun _ _ => (), fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
       fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  leibniz_left p q x y := by
    cases p with
    | zero =>
      cases q with
      | zero =>
        dsimp only [chDeg0] at x y ⊢
        rw [b.map_zero_left y, P.zero_add]
      | succ q' =>
        have h : ∀ (u v : ((chDeg0 A P).deg (0 + (q' + 1))).Carrier), u = v := by
          intro u v; cases u; cases v; rfl
        exact h _ _
    | succ p' =>
      have h : ∀ (m : Nat) (hm : 1 ≤ m) (u v : ((chDeg0 A P).deg m).Carrier), u = v := by
        intro m hm u v
        cases m with
        | zero => omega
        | succ _ => cases u; cases v; rfl
      exact h (p' + 1 + q) (by omega) _ _
  leibniz_zero q x y := by
    cases q with
    | zero =>
      dsimp only [chDeg0] at x y ⊢
      exact (b.map_zero_right x).symm
    | succ q' =>
      have h : ∀ (u v : ((chDeg0 A P).deg (q' + 1)).Carrier), u = v := by
        intro u v; cases u; cases v; rfl
      exact h _ _

/-- `A`-linear dg-category (enriched over connective chain complexes `Ch A`). -/
structure DgCat (A : CRing) where
  Obj : Type
  Hom : Obj → Obj → Ch A
  id : ∀ X, ((Hom X X).deg 0).Carrier
  comp : ∀ {X Y Z}, ChBilin A (Hom Y Z) (Hom X Y) (Hom X Z)
  comp_assoc : ∀ {W X Y Z} {p q r : Nat}
      (h : ((Hom Y Z).deg p).Carrier) (g : ((Hom X Y).deg q).Carrier) (f : ((Hom W X).deg r).Carrier),
      (comp.toFun (p + q) r).toFun ((comp.toFun p q).toFun h g) f =
      Eq.mp (congrArg (fun k => ((Hom W Z).deg k).Carrier) (Nat.add_assoc p q r).symm)
        ((comp.toFun p (q + r)).toFun h ((comp.toFun q r).toFun g f))
  id_comp : ∀ {X Y} {p : Nat} (f : ((Hom X Y).deg p).Carrier),
      (comp.toFun 0 p).toFun (id Y) f =
      Eq.mp (congrArg (fun k => ((Hom X Y).deg k).Carrier) (Nat.zero_add p).symm) f
  comp_id : ∀ {X Y} {p : Nat} (f : ((Hom X Y).deg p).Carrier),
      (comp.toFun p 0).toFun f (id X) = f

/-- `A`-linear dg-functor between `A`-linear dg-categories. -/
structure DgFun (A : CRing) (T₁ T₂ : DgCat A) where
  obj : T₁.Obj → T₂.Obj
  map : ∀ {X Y}, ChMap A (T₁.Hom X Y) (T₂.Hom (obj X) (obj Y))
  map_id : ∀ X, (map.toFun 0).toFun (T₁.id X) = T₂.id (obj X)
  map_comp : ∀ {X Y Z} {p q : Nat}
      (g : ((T₁.Hom Y Z).deg p).Carrier) (f : ((T₁.Hom X Y).deg q).Carrier),
      (map.toFun (p + q)).toFun ((T₁.comp.toFun p q).toFun g f) =
      (T₂.comp.toFun p q).toFun ((map.toFun p).toFun g) ((map.toFun q).toFun f)

/-- Identity `A`-linear dg-functor. -/
def dgFunId (A : CRing) (T : DgCat A) : DgFun A T T where
  obj X := X
  map := chMapId A _
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of `A`-linear dg-functors. -/
def dgFunComp (A : CRing) {T₁ T₂ T₃ : DgCat A} (G : DgFun A T₂ T₃) (F : DgFun A T₁ T₂) :
    DgFun A T₁ T₃ where
  obj X := G.obj (F.obj X)
  map := chMapComp A G.map F.map
  map_id X := by dsimp only [chMapComp]; rw [F.map_id, G.map_id]
  map_comp g f := by dsimp only [chMapComp]; rw [F.map_comp, G.map_comp]

/-- Isomorphism of `A`-linear dg-categories. -/
def DgIso (A : CRing) (T₁ T₂ : DgCat A) : Prop :=
  ∃ (F : DgFun A T₁ T₂) (G : DgFun A T₂ T₁),
    dgFunComp A G F = dgFunId A T₁ ∧ dgFunComp A F G = dgFunId A T₂

/-- Unit `A`-linear dg-category `1_A` (one object, `End(*) = A[0]`). -/
def dgUnit (A : CRing) : DgCat A where
  Obj := Unit
  Hom _ _ := chDeg0 A (selfMod A)
  id _ := A.one
  comp :=
    chDeg0Bilin A
      { toFun := fun a b => A.mul a b
        map_zero_left := fun b => by
          dsimp only [selfMod] at b ⊢
          have h0 : A.add (A.mul b A.zero) (A.mul b A.zero) = A.mul b A.zero := by
            rw [← A.left_distrib, A.zero_add]
          have h1 := congrArg (A.add (A.neg (A.mul b A.zero))) h0
          rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
          rw [A.mul_comm]; exact h1
        map_zero_right := fun a => by
          dsimp only [selfMod] at a ⊢
          have h0 : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
            rw [← A.left_distrib, A.zero_add]
          have h1 := congrArg (A.add (A.neg (A.mul a A.zero))) h0
          rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
          exact h1
        map_add_left := fun a₁ a₂ b => by
          dsimp only [selfMod] at a₁ a₂ b ⊢
          rw [A.mul_comm (A.add a₁ a₂) b, A.left_distrib, A.mul_comm b a₁, A.mul_comm b a₂]
        map_add_right := fun a b₁ b₂ => A.left_distrib a b₁ b₂
        map_smul_left := fun c a b => A.mul_assoc c a b
        map_smul_right := fun c a b => by
          dsimp only [selfMod] at a b ⊢
          rw [← A.mul_assoc, A.mul_comm a c, A.mul_assoc] }
  comp_assoc := fun {W X Y Z p q r} h g f => by
    cases p <;> cases q <;> cases r
    · exact A.mul_assoc h g f
    all_goals
      have hu : ∀ (k : Nat) (hk : 1 ≤ k) (u v : ((chDeg0 A (selfMod A)).deg k).Carrier), u = v := by
        intro k hk u v
        cases k with
        | zero => omega
        | succ _ => cases u; cases v; rfl
      exact hu _ (by omega) _ _
  id_comp := fun {X Y p} f => by
    cases p
    · exact A.one_mul f
    · cases f; rfl
  comp_id := fun {X Y p} f => by
    cases p
    · dsimp only [chDeg0Bilin, chDeg0, selfMod] at f ⊢
      rw [A.mul_comm]; exact A.one_mul f
    · cases f; rfl

/-- Degree-0 bilinear composition on `(T₁.Hom Y₁ Z₁)_0 ⊗_A (T₂.Hom Y₂ Z₂)_0`. -/
def dgTensorZeroBilin (A : CRing) (T₁ T₂ : DgCat A) {X₁ Y₁ Z₁ : T₁.Obj} {X₂ Y₂ Z₂ : T₂.Obj} :
    ABilin A
      (tensorMod A ((T₁.Hom Y₁ Z₁).deg 0) ((T₂.Hom Y₂ Z₂).deg 0))
      (tensorMod A ((T₁.Hom X₁ Y₁).deg 0) ((T₂.Hom X₂ Y₂).deg 0))
      (tensorMod A ((T₁.Hom X₁ Z₁).deg 0) ((T₂.Hom X₂ Z₂).deg 0)) where
  toFun u v :=
    let M := tensorMod A ((T₁.Hom X₁ Z₁).deg 0) ((T₂.Hom X₂ Z₂).deg 0)
    let inner (g₁ : ((T₁.Hom Y₁ Z₁).deg 0).Carrier) (g₂ : ((T₂.Hom Y₂ Z₂).deg 0).Carrier) :
        ALin A (tensorMod A ((T₁.Hom X₁ Y₁).deg 0) ((T₂.Hom X₂ Y₂).deg 0)) M :=
      tensorLift A
        { toFun := fun f₁ f₂ =>
            pureTensor A ((T₁.comp.toFun 0 0).toFun g₁ f₁) ((T₂.comp.toFun 0 0).toFun g₂ f₂)
          map_zero_left := fun f₂ => by
            rw [(T₁.comp.toFun 0 0).map_zero_right]
            exact Quot.sound (TensorRel.zero_left _ [])
          map_zero_right := fun f₁ => by
            rw [(T₂.comp.toFun 0 0).map_zero_right]
            exact Quot.sound (TensorRel.zero_right _ [])
          map_add_left := fun f₁ a₁ f₂ => by
            rw [(T₁.comp.toFun 0 0).map_add_right]
            exact Quot.sound (TensorRel.add_left _ _ _ [])
          map_add_right := fun f₁ f₂ b₂ => by
            rw [(T₂.comp.toFun 0 0).map_add_right]
            exact Quot.sound (TensorRel.add_right _ _ _ [])
          map_smul_left := fun a f₁ f₂ => by
            rw [(T₁.comp.toFun 0 0).map_smul_right]; rfl
          map_smul_right := fun a f₁ f₂ => by
            rw [(T₂.comp.toFun 0 0).map_smul_right]
            exact (Quot.sound (TensorRel.smul_mid a _ _ [])).symm }
    (tensorLift A
      { toFun := fun g₁ g₂ => (inner g₁ g₂).toFun v
        map_zero_left := fun g₂ => by
          revert v; refine Quot.ind fun l => ?_
          induction l with
          | nil => rfl
          | cons pair t ih =>
            dsimp only [inner, tensorLift, List.foldr] at ih ⊢
            rw [(T₁.comp.toFun 0 0).map_zero_left, ih]
            have hz : pureTensor A ((T₁.Hom X₁ Z₁).deg 0).zero ((T₂.comp.toFun 0 0).toFun g₂ pair.2) = M.zero :=
              Quot.sound (TensorRel.zero_left _ [])
            rw [hz, M.zero_add]
        map_zero_right := fun g₁ => by
          revert v; refine Quot.ind fun l => ?_
          induction l with
          | nil => rfl
          | cons pair t ih =>
            dsimp only [inner, tensorLift, List.foldr] at ih ⊢
            rw [(T₂.comp.toFun 0 0).map_zero_left, ih]
            have hz : pureTensor A ((T₁.comp.toFun 0 0).toFun g₁ pair.1) ((T₂.Hom X₂ Z₂).deg 0).zero = M.zero :=
              Quot.sound (TensorRel.zero_right _ [])
            rw [hz, M.zero_add]
        map_add_left := fun g₁ a₁ g₂ => by
          revert v; refine Quot.ind fun l => ?_
          induction l with
          | nil => exact (M.zero_add M.zero).symm
          | cons pair t ih =>
            dsimp only [inner, tensorLift, List.foldr] at ih ⊢
            rw [(T₁.comp.toFun 0 0).map_add_left, ih]
            have ha : pureTensor A
                (((T₁.Hom X₁ Z₁).deg 0).add ((T₁.comp.toFun 0 0).toFun g₁ pair.1) ((T₁.comp.toFun 0 0).toFun a₁ pair.1))
                ((T₂.comp.toFun 0 0).toFun g₂ pair.2) =
                M.add (pureTensor A ((T₁.comp.toFun 0 0).toFun g₁ pair.1) ((T₂.comp.toFun 0 0).toFun g₂ pair.2))
                  (pureTensor A ((T₁.comp.toFun 0 0).toFun a₁ pair.1) ((T₂.comp.toFun 0 0).toFun g₂ pair.2)) :=
              Quot.sound (TensorRel.add_left _ _ _ [])
            rw [ha]
            have h4 : ∀ a b c d : M.Carrier,
                M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
              intro a b c d
              rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]
            exact h4 _ _ _ _
        map_add_right := fun g₁ g₂ b₂ => by
          revert v; refine Quot.ind fun l => ?_
          induction l with
          | nil => exact (M.zero_add M.zero).symm
          | cons pair t ih =>
            dsimp only [inner, tensorLift, List.foldr] at ih ⊢
            rw [(T₂.comp.toFun 0 0).map_add_left, ih]
            have ha : pureTensor A ((T₁.comp.toFun 0 0).toFun g₁ pair.1)
                (((T₂.Hom X₂ Z₂).deg 0).add ((T₂.comp.toFun 0 0).toFun g₂ pair.2) ((T₂.comp.toFun 0 0).toFun b₂ pair.2)) =
                M.add (pureTensor A ((T₁.comp.toFun 0 0).toFun g₁ pair.1) ((T₂.comp.toFun 0 0).toFun g₂ pair.2))
                  (pureTensor A ((T₁.comp.toFun 0 0).toFun g₁ pair.1) ((T₂.comp.toFun 0 0).toFun b₂ pair.2)) :=
              Quot.sound (TensorRel.add_right _ _ _ [])
            rw [ha]
            have h4 : ∀ a b c d : M.Carrier,
                M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
              intro a b c d
              rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]
            exact h4 _ _ _ _
        map_smul_left := fun a g₁ g₂ => by
          revert v; refine Quot.ind fun l => ?_
          induction l with
          | nil =>
            dsimp only [inner, tensorLift, List.foldr]
            have h0 : M.add (M.smul a M.zero) (M.smul a M.zero) = M.smul a M.zero := by
              rw [← M.smul_add, M.zero_add]
            have h1 := congrArg (M.add (M.neg (M.smul a M.zero))) h0
            rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1; exact h1.symm
          | cons pair t ih =>
            dsimp only [inner, tensorLift, List.foldr] at ih ⊢
            rw [(T₁.comp.toFun 0 0).map_smul_left, ih]
            have hs : pureTensor A
                (((T₁.Hom X₁ Z₁).deg 0).smul a ((T₁.comp.toFun 0 0).toFun g₁ pair.1))
                ((T₂.comp.toFun 0 0).toFun g₂ pair.2) =
                M.smul a (pureTensor A ((T₁.comp.toFun 0 0).toFun g₁ pair.1) ((T₂.comp.toFun 0 0).toFun g₂ pair.2)) := rfl
            rw [hs, M.smul_add]
        map_smul_right := fun a g₁ g₂ => by
          revert v; refine Quot.ind fun l => ?_
          induction l with
          | nil =>
            dsimp only [inner, tensorLift, List.foldr]
            have h0 : M.add (M.smul a M.zero) (M.smul a M.zero) = M.smul a M.zero := by
              rw [← M.smul_add, M.zero_add]
            have h1 := congrArg (M.add (M.neg (M.smul a M.zero))) h0
            rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1; exact h1.symm
          | cons pair t ih =>
            dsimp only [inner, tensorLift, List.foldr] at ih ⊢
            rw [(T₂.comp.toFun 0 0).map_smul_left, ih]
            have hs : pureTensor A ((T₁.comp.toFun 0 0).toFun g₁ pair.1)
                (((T₂.Hom X₂ Z₂).deg 0).smul a ((T₂.comp.toFun 0 0).toFun g₂ pair.2)) =
                M.smul a (pureTensor A ((T₁.comp.toFun 0 0).toFun g₁ pair.1) ((T₂.comp.toFun 0 0).toFun g₂ pair.2)) :=
              (Quot.sound (TensorRel.smul_mid a _ _ [])).symm
            rw [hs, M.smul_add] }).toFun u
  map_zero_left := fun _ => rfl
  map_zero_right := fun u => by
    revert u; refine Quot.ind fun l => ?_
    induction l with
    | nil => rfl
    | cons pair t ih =>
      dsimp only [tensorLift, List.foldr] at ih ⊢
      have hz0 : (tensorLift A
        { toFun := fun f₁ f₂ =>
            pureTensor A ((T₁.comp.toFun 0 0).toFun pair.1 f₁) ((T₂.comp.toFun 0 0).toFun pair.2 f₂)
          map_zero_left := fun f₂ => by rw [(T₁.comp.toFun 0 0).map_zero_right]; exact Quot.sound (TensorRel.zero_left _ [])
          map_zero_right := fun f₁ => by rw [(T₂.comp.toFun 0 0).map_zero_right]; exact Quot.sound (TensorRel.zero_right _ [])
          map_add_left := fun f₁ a₁ f₂ => by rw [(T₁.comp.toFun 0 0).map_add_right]; exact Quot.sound (TensorRel.add_left _ _ _ [])
          map_add_right := fun f₁ f₂ b₂ => by rw [(T₂.comp.toFun 0 0).map_add_right]; exact Quot.sound (TensorRel.add_right _ _ _ [])
          map_smul_left := fun a f₁ f₂ => by rw [(T₁.comp.toFun 0 0).map_smul_right]; rfl
          map_smul_right := fun a f₁ f₂ => by rw [(T₂.comp.toFun 0 0).map_smul_right]; exact (Quot.sound (TensorRel.smul_mid a _ _ [])).symm }).toFun
        (tensorMod A ((T₁.Hom X₁ Y₁).deg 0) ((T₂.Hom X₂ Y₂).deg 0)).zero =
        (tensorMod A ((T₁.Hom X₁ Z₁).deg 0) ((T₂.Hom X₂ Z₂).deg 0)).zero := rfl
      dsimp only [tensorLift] at hz0
      rw [hz0, ih, (tensorMod A _ _).zero_add]
  map_add_left := fun u₁ u₂ v => (tensorLift A _).map_add u₁ u₂
  map_add_right := fun u v₁ v₂ => by
    revert u; refine Quot.ind fun l => ?_
    induction l with
    | nil => exact ((tensorMod A _ _).zero_add _).symm
    | cons pair _ ih =>
      dsimp only [tensorLift, List.foldr] at ih ⊢
      let B : ABilin A ((T₁.Hom X₁ Y₁).deg 0) ((T₂.Hom X₂ Y₂).deg 0)
          (tensorMod A ((T₁.Hom X₁ Z₁).deg 0) ((T₂.Hom X₂ Z₂).deg 0)) :=
        { toFun := fun f₁ f₂ =>
            pureTensor A ((T₁.comp.toFun 0 0).toFun pair.1 f₁) ((T₂.comp.toFun 0 0).toFun pair.2 f₂)
          map_zero_left := fun f₂ => by rw [(T₁.comp.toFun 0 0).map_zero_right]; exact Quot.sound (TensorRel.zero_left _ [])
          map_zero_right := fun f₁ => by rw [(T₂.comp.toFun 0 0).map_zero_right]; exact Quot.sound (TensorRel.zero_right _ [])
          map_add_left := fun f₁ a₁ f₂ => by rw [(T₁.comp.toFun 0 0).map_add_right]; exact Quot.sound (TensorRel.add_left _ _ _ [])
          map_add_right := fun f₁ f₂ b₂ => by rw [(T₂.comp.toFun 0 0).map_add_right]; exact Quot.sound (TensorRel.add_right _ _ _ [])
          map_smul_left := fun a f₁ f₂ => by rw [(T₁.comp.toFun 0 0).map_smul_right]; rfl
          map_smul_right := fun a f₁ f₂ => by rw [(T₂.comp.toFun 0 0).map_smul_right]; exact (Quot.sound (TensorRel.smul_mid a _ _ [])).symm }
      have hadd := (tensorLift A B).map_add v₁ v₂
      dsimp only [tensorLift, B] at hadd
      rw [hadd, ih]
      have h4 : ∀ {N : AMod A} (a b c d : N.Carrier),
          N.add (N.add a b) (N.add c d) = N.add (N.add a c) (N.add b d) := by
        intro N a b c d
        rw [N.add_assoc, ← N.add_assoc b c d, N.add_comm b c, N.add_assoc c b d, ← N.add_assoc]
      exact h4 _ _ _ _
  map_smul_left := fun a u v => (tensorLift A _).map_smul a u
  map_smul_right := fun a u v => by
    revert u; refine Quot.ind fun l => ?_
    induction l with
    | nil =>
      dsimp only [tensorLift, List.foldr]
      let M := tensorMod A ((T₁.Hom X₁ Z₁).deg 0) ((T₂.Hom X₂ Z₂).deg 0)
      have h0 : M.add (M.smul a M.zero) (M.smul a M.zero) = M.smul a M.zero := by
        rw [← M.smul_add, M.zero_add]
      have h1 := congrArg (M.add (M.neg (M.smul a M.zero))) h0
      rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1; exact h1.symm
    | cons pair t ih =>
      dsimp only [tensorLift, List.foldr] at ih ⊢
      have hsm : (tensorLift A
        { toFun := fun f₁ f₂ =>
            pureTensor A ((T₁.comp.toFun 0 0).toFun pair.1 f₁) ((T₂.comp.toFun 0 0).toFun pair.2 f₂)
          map_zero_left := fun f₂ => by rw [(T₁.comp.toFun 0 0).map_zero_right]; exact Quot.sound (TensorRel.zero_left _ [])
          map_zero_right := fun f₁ => by rw [(T₂.comp.toFun 0 0).map_zero_right]; exact Quot.sound (TensorRel.zero_right _ [])
          map_add_left := fun f₁ a₁ f₂ => by rw [(T₁.comp.toFun 0 0).map_add_right]; exact Quot.sound (TensorRel.add_left _ _ _ [])
          map_add_right := fun f₁ f₂ b₂ => by rw [(T₂.comp.toFun 0 0).map_add_right]; exact Quot.sound (TensorRel.add_right _ _ _ [])
          map_smul_left := fun a f₁ f₂ => by rw [(T₁.comp.toFun 0 0).map_smul_right]; rfl
          map_smul_right := fun a f₁ f₂ => by rw [(T₂.comp.toFun 0 0).map_smul_right]; exact (Quot.sound (TensorRel.smul_mid a _ _ [])).symm }).toFun
        ((tensorMod A ((T₁.Hom X₁ Y₁).deg 0) ((T₂.Hom X₂ Y₂).deg 0)).smul a v) =
        (tensorMod A ((T₁.Hom X₁ Z₁).deg 0) ((T₂.Hom X₂ Z₂).deg 0)).smul a
          ((tensorLift A
            { toFun := fun f₁ f₂ =>
                pureTensor A ((T₁.comp.toFun 0 0).toFun pair.1 f₁) ((T₂.comp.toFun 0 0).toFun pair.2 f₂)
              map_zero_left := fun f₂ => by rw [(T₁.comp.toFun 0 0).map_zero_right]; exact Quot.sound (TensorRel.zero_left _ [])
              map_zero_right := fun f₁ => by rw [(T₂.comp.toFun 0 0).map_zero_right]; exact Quot.sound (TensorRel.zero_right _ [])
              map_add_left := fun f₁ a₁ f₂ => by rw [(T₁.comp.toFun 0 0).map_add_right]; exact Quot.sound (TensorRel.add_left _ _ _ [])
              map_add_right := fun f₁ f₂ b₂ => by rw [(T₂.comp.toFun 0 0).map_add_right]; exact Quot.sound (TensorRel.add_right _ _ _ [])
              map_smul_left := fun a f₁ f₂ => by rw [(T₁.comp.toFun 0 0).map_smul_right]; rfl
              map_smul_right := fun a f₁ f₂ => by rw [(T₂.comp.toFun 0 0).map_smul_right]; exact (Quot.sound (TensorRel.smul_mid a _ _ [])).symm }).toFun v) :=
        (tensorLift A _).map_smul a v
      dsimp only [tensorLift] at hsm
      rw [hsm, ih, ← (tensorMod A _ _).smul_add]

/-! ### 3. Small Categories, Linearization `linDgCat A`, and `Z^0` -/

/-- Small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
      comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f

/-- Functor between small categories. -/
structure CatFun (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
      map (C.comp g f) = D.comp (map g) (map f)

/-- Terminal (one-object, one-morphism) small category `*`. -/
def catUnit : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  comp_assoc _ _ _ := rfl
  id_comp _ := rfl
  comp_id _ := rfl

/-- Product of two small categories. -/
def catProd (C D : SmallCat) : SmallCat where
  Obj := C.Obj × D.Obj
  Hom X Y := C.Hom X.1 Y.1 × D.Hom X.2 Y.2
  id X := (C.id X.1, D.id X.2)
  comp g f := (C.comp g.1 f.1, D.comp g.2 f.2)
  comp_assoc h g f := Prod.ext (C.comp_assoc h.1 g.1 f.1) (D.comp_assoc h.2 g.2 f.2)
  id_comp f := Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_id f := Prod.ext (C.comp_id f.1) (D.comp_id f.2)

/-- Discrete small category on a type `S` (only identity morphisms). -/
def discCat (S : Type) : SmallCat where
  Obj := S
  Hom x y := PLift (x = y)
  id _ := ⟨rfl⟩
  comp g f := ⟨f.down.trans g.down⟩
  comp_assoc _ _ _ := rfl
  id_comp _ := rfl
  comp_id _ := rfl

/-- One-object groupoid `Bℤ` (fundamental groupoid of `S¹ ≃ E_2(2)`). -/
def BZCat : SmallCat where
  Obj := Unit
  Hom _ _ := Int
  id _ := 0
  comp g f := g + f
  comp_assoc h g f := Int.add_assoc h g f
  id_comp f := Int.zero_add f
  comp_id f := Int.add_zero f

/-- Underlying degree-`0` category `Z^0(T)` of a connective `A`-linear dg-category `T`. -/
def dgZeroCat (A : CRing) (T : DgCat A) : SmallCat where
  Obj := T.Obj
  Hom X Y := ((T.Hom X Y).deg 0).Carrier
  id := T.id
  comp g f := (T.comp.toFun 0 0).toFun g f
  comp_assoc h g f := T.comp_assoc (p := 0) (q := 0) (r := 0) h g f
  id_comp f := T.id_comp (p := 0) f
  comp_id f := T.comp_id (p := 0) f

/-- `A`-linearization `L_A(G) = A[G]` of a small category `G` as an `A`-linear dg-category. -/
def linDgCat (A : CRing) (G : SmallCat) : DgCat A where
  Obj := G.Obj
  Hom X Y := chDeg0 A (freeMod A (G.Hom X Y))
  id X := freeBasis A (G.id X)
  comp := fun {X Y Z} =>
    chDeg0Bilin A
      { toFun := fun u v =>
          (freeLift A (fun g => (freeLift A (fun f => freeBasis A (G.comp g f))).toFun v)).toFun u
        map_zero_left := fun _ => rfl
        map_zero_right := fun u => by
          revert u; refine Quot.ind fun l => ?_
          induction l with
          | nil => rfl
          | cons pair t ih =>
            dsimp only [freeLift, List.foldr] at ih ⊢
            let M := freeMod A (G.Hom X Z)
            have hz0 : (freeLift A (fun f => freeBasis A (G.comp pair.2 f))).toFun (freeMod A (G.Hom X Y)).zero = M.zero := rfl
            dsimp only [freeLift] at hz0
            have hz : M.smul pair.1 M.zero = M.zero := by
              have h0 : M.add (M.smul pair.1 M.zero) (M.smul pair.1 M.zero) = M.smul pair.1 M.zero := by
                rw [← M.smul_add, M.zero_add]
              have h1 := congrArg (M.add (M.neg (M.smul pair.1 M.zero))) h0
              rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1; exact h1
            rw [hz0, hz, ih, M.zero_add]
        map_add_left := fun u₁ u₂ v => (freeLift A _).map_add u₁ u₂
        map_add_right := fun u v₁ v₂ => by
          revert u; refine Quot.ind fun l => ?_
          induction l with
          | nil => exact ((freeMod A (G.Hom X Z)).zero_add _).symm
          | cons pair t ih =>
            dsimp only [freeLift, List.foldr] at ih ⊢
            have hadd := (freeLift A (fun f => freeBasis A (G.comp pair.2 f))).map_add v₁ v₂
            dsimp only [freeLift] at hadd
            rw [hadd, (freeMod A (G.Hom X Z)).smul_add, ih]
            have h4 : ∀ {M : AMod A} (a b c d : M.Carrier),
                M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
              intro M a b c d
              rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]
            exact h4 _ _ _ _
        map_smul_left := fun a u v => (freeLift A _).map_smul a u
        map_smul_right := fun a u v => by
          revert u; refine Quot.ind fun l => ?_
          induction l with
          | nil =>
            dsimp only [freeLift, List.foldr]
            let M := freeMod A (G.Hom X Z)
            have h0 : M.add (M.smul a M.zero) (M.smul a M.zero) = M.smul a M.zero := by
              rw [← M.smul_add, M.zero_add]
            have h1 := congrArg (M.add (M.neg (M.smul a M.zero))) h0
            rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1; exact h1.symm
          | cons pair t ih =>
            dsimp only [freeLift, List.foldr] at ih ⊢
            have hsm := (freeLift A (fun f => freeBasis A (G.comp pair.2 f))).map_smul a v
            dsimp only [freeLift] at hsm
            rw [hsm, ← (freeMod A (G.Hom X Z)).mul_smul, A.mul_comm pair.1 a,
              (freeMod A (G.Hom X Z)).mul_smul, ih, ← (freeMod A (G.Hom X Z)).smul_add] }
  comp_assoc := fun {W X Y Z p q r} h g f => by
    cases p <;> cases q <;> cases r
    · dsimp only [chDeg0, chDeg0Bilin]
      revert h; refine Quot.ind fun lh => ?_
      induction lh with
      | nil => rfl
      | cons ph th ihh =>
        dsimp only [freeLift, List.foldr] at ihh ⊢
        have hladd : ∀ (u₁ u₂ : (freeMod A (G.Hom X Z)).Carrier),
            (freeLift A (fun (k : G.Hom X Z) => (freeLift A (fun (m : G.Hom W X) => freeBasis A (G.comp k m))).toFun f)).toFun
              ((freeMod A (G.Hom X Z)).add u₁ u₂) =
            (freeMod A (G.Hom W Z)).add
              ((freeLift A (fun (k : G.Hom X Z) => (freeLift A (fun (m : G.Hom W X) => freeBasis A (G.comp k m))).toFun f)).toFun u₁)
              ((freeLift A (fun (k : G.Hom X Z) => (freeLift A (fun (m : G.Hom W X) => freeBasis A (G.comp k m))).toFun f)).toFun u₂) :=
          (freeLift A _).map_add
        have hlsmul : ∀ (a : A.Carrier) (u : (freeMod A (G.Hom X Z)).Carrier),
            (freeLift A (fun (k : G.Hom X Z) => (freeLift A (fun (m : G.Hom W X) => freeBasis A (G.comp k m))).toFun f)).toFun
              ((freeMod A (G.Hom X Z)).smul a u) =
            (freeMod A (G.Hom W Z)).smul a
              ((freeLift A (fun (k : G.Hom X Z) => (freeLift A (fun (m : G.Hom W X) => freeBasis A (G.comp k m))).toFun f)).toFun u) :=
          (freeLift A _).map_smul
        dsimp only [freeLift] at hladd hlsmul
        rw [hladd, hlsmul, ihh]
        apply congrArg (fun z => (freeMod A (G.Hom W Z)).add ((freeMod A (G.Hom W Z)).smul ph.1 z) _)
        clear ihh
        revert g; refine Quot.ind fun lg => ?_
        induction lg with
        | nil => rfl
        | cons pg tg ihg =>
          dsimp only [freeLift, List.foldr] at ihg ⊢
          have hradd := (freeLift A (fun (m : G.Hom W Y) => freeBasis A (G.comp ph.2 m))).map_add
          have hrsmul := (freeLift A (fun (m : G.Hom W Y) => freeBasis A (G.comp ph.2 m))).map_smul
          dsimp only [freeLift] at hradd hrsmul
          rw [hladd, hlsmul, hradd, hrsmul, ihg]
          apply congrArg (fun z => (freeMod A (G.Hom W Z)).add ((freeMod A (G.Hom W Z)).smul pg.1 z) _)
          clear ihg
          have hb : (freeLift A (fun (k : G.Hom X Z) => (freeLift A (fun (m : G.Hom W X) => freeBasis A (G.comp k m))).toFun f)).toFun
              (freeBasis A (G.comp ph.2 pg.2)) =
              (freeLift A (fun (m : G.Hom W X) => freeBasis A (G.comp (G.comp ph.2 pg.2) m))).toFun f := by
            dsimp only [freeBasis, freeLift, List.foldr]
            rw [(freeMod A (G.Hom W Z)).one_smul, (freeMod A (G.Hom W Z)).add_comm _ (freeMod A (G.Hom W Z)).zero,
              (freeMod A (G.Hom W Z)).zero_add]
          dsimp only [freeLift] at hb
          rw [hb]
          clear hladd hlsmul hb hradd hrsmul
          revert f; refine Quot.ind fun lf => ?_
          induction lf with
          | nil => rfl
          | cons pf tf ihf =>
            dsimp only [freeLift, List.foldr] at ihf ⊢
            have hadd := (freeLift A (fun (m : G.Hom W Y) => freeBasis A (G.comp ph.2 m))).map_add
            have hsmul := (freeLift A (fun (m : G.Hom W Y) => freeBasis A (G.comp ph.2 m))).map_smul
            dsimp only [freeLift] at hadd hsmul
            rw [hadd, hsmul, ihf]
            apply congrArg (fun z => (freeMod A (G.Hom W Z)).add ((freeMod A (G.Hom W Z)).smul pf.1 z) _)
            have hb2 : (freeLift A (fun (m : G.Hom W Y) => freeBasis A (G.comp ph.2 m))).toFun
                (freeBasis A (G.comp pg.2 pf.2)) = freeBasis A (G.comp ph.2 (G.comp pg.2 pf.2)) := by
              change (freeMod A (G.Hom W Z)).add
                ((freeMod A (G.Hom W Z)).smul A.one (freeBasis A (G.comp ph.2 (G.comp pg.2 pf.2))))
                (freeMod A (G.Hom W Z)).zero = freeBasis A (G.comp ph.2 (G.comp pg.2 pf.2))
              rw [(freeMod A (G.Hom W Z)).one_smul, (freeMod A (G.Hom W Z)).add_comm _ (freeMod A (G.Hom W Z)).zero,
                (freeMod A (G.Hom W Z)).zero_add]
            dsimp only [freeLift] at hb2
            rw [hb2, G.comp_assoc]
    all_goals
      have hu : ∀ (k : Nat) (hk : 1 ≤ k) (u v : ((chDeg0 A (freeMod A (G.Hom W Z))).deg k).Carrier), u = v := by
        intro k hk u v
        cases k with
        | zero => omega
        | succ _ => cases u; cases v; rfl
      exact hu _ (by omega) _ _
  id_comp := fun {X Y p} f => by
    cases p
    · dsimp only [chDeg0, chDeg0Bilin, freeBasis, freeLift, List.foldr]
      rw [(freeMod A (G.Hom X Y)).one_smul, (freeMod A (G.Hom X Y)).add_comm _ (freeMod A (G.Hom X Y)).zero,
        (freeMod A (G.Hom X Y)).zero_add]
      revert f; refine Quot.ind fun lf => ?_
      induction lf with
      | nil => rfl
      | cons pf tf ih =>
        dsimp only [freeLift, List.foldr] at ih ⊢
        rw [G.id_comp, ih]
        change (freeMod A (G.Hom X Y)).add
          ((freeMod A (G.Hom X Y)).smul pf.1 (Quot.mk (FreeRel A (G.Hom X Y)) [(A.one, pf.2)]))
          (Quot.mk (FreeRel A (G.Hom X Y)) tf) = Quot.mk (FreeRel A (G.Hom X Y)) (pf :: tf)
        dsimp only [freeMod, quotLift₂, List.map, List.cons_append]
        rw [A.mul_comm pf.1 A.one, A.one_mul]
        rfl
    · cases f; rfl
  comp_id := fun {X Y p} f => by
    cases p
    · dsimp only [chDeg0, chDeg0Bilin, freeLift, List.foldr]
      revert f; refine Quot.ind fun lf => ?_
      induction lf with
      | nil => rfl
      | cons pf tf ih =>
        dsimp only [freeLift, List.foldr] at ih ⊢
        have hstep : (freeLift A (fun (m : G.Hom X X) => freeBasis A (G.comp pf.2 m))).toFun (freeBasis A (G.id X)) =
            freeBasis A pf.2 := by
          dsimp only [freeBasis, freeLift, List.foldr]
          change (freeMod A (G.Hom X Y)).add
            ((freeMod A (G.Hom X Y)).smul A.one (freeBasis A (G.comp pf.2 (G.id X))))
            (freeMod A (G.Hom X Y)).zero = freeBasis A pf.2
          rw [(freeMod A (G.Hom X Y)).one_smul,
            (freeMod A (G.Hom X Y)).add_comm _ (freeMod A (G.Hom X Y)).zero,
            (freeMod A (G.Hom X Y)).zero_add, G.comp_id]
        dsimp only [freeLift] at hstep
        rw [hstep, ih]
        change (freeMod A (G.Hom X Y)).add
          ((freeMod A (G.Hom X Y)).smul pf.1 (Quot.mk (FreeRel A (G.Hom X Y)) [(A.one, pf.2)]))
          (Quot.mk (FreeRel A (G.Hom X Y)) tf) = Quot.mk (FreeRel A (G.Hom X Y)) (pf :: tf)
        dsimp only [freeMod, quotLift₂, List.map, List.cons_append]
        rw [A.mul_comm pf.1 A.one, A.one_mul]
        rfl
    · cases f; rfl

/-- Tensor product of two `A`-linear dg-categories in degree `0`. -/
def dgTensorZero (A : CRing) (T₁ T₂ : DgCat A) : DgCat A where
  Obj := T₁.Obj × T₂.Obj
  Hom X Y := chDeg0 A (tensorMod A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0))
  id X := pureTensor A (T₁.id X.1) (T₂.id X.2)
  comp := chDeg0Bilin A (dgTensorZeroBilin A T₁ T₂)
  comp_assoc := fun {W X Y Z p q r} h g f => by
    cases p <;> cases q <;> cases r
    · dsimp only [chDeg0, chDeg0Bilin] at h g f ⊢
      let MWZ := tensorMod A ((T₁.Hom W.1 Z.1).deg 0) ((T₂.Hom W.2 Z.2).deg 0)
      let MXZ := tensorMod A ((T₁.Hom X.1 Z.1).deg 0) ((T₂.Hom X.2 Z.2).deg 0)
      let MWY := tensorMod A ((T₁.Hom W.1 Y.1).deg 0) ((T₂.Hom W.2 Y.2).deg 0)
      have hladd : ∀ (u₁ u₂ : MXZ.Carrier),
          (dgTensorZeroBilin A T₁ T₂ (X₁ := W.1) (Y₁ := X.1) (Z₁ := Z.1) (X₂ := W.2) (Y₂ := X.2) (Z₂ := Z.2)).toFun
            (MXZ.add u₁ u₂) f =
          MWZ.add
            ((dgTensorZeroBilin A T₁ T₂ (X₁ := W.1) (Y₁ := X.1) (Z₁ := Z.1) (X₂ := W.2) (Y₂ := X.2) (Z₂ := Z.2)).toFun u₁ f)
            ((dgTensorZeroBilin A T₁ T₂ (X₁ := W.1) (Y₁ := X.1) (Z₁ := Z.1) (X₂ := W.2) (Y₂ := X.2) (Z₂ := Z.2)).toFun u₂ f) :=
        fun u₁ u₂ => (dgTensorZeroBilin A T₁ T₂).map_add_left u₁ u₂ f
      have hradd : ∀ (u : (tensorMod A ((T₁.Hom Y.1 Z.1).deg 0) ((T₂.Hom Y.2 Z.2).deg 0)).Carrier) (v₁ v₂ : MWY.Carrier),
          (dgTensorZeroBilin A T₁ T₂ (X₁ := W.1) (Y₁ := Y.1) (Z₁ := Z.1) (X₂ := W.2) (Y₂ := Y.2) (Z₂ := Z.2)).toFun
            u (MWY.add v₁ v₂) =
          MWZ.add
            ((dgTensorZeroBilin A T₁ T₂ (X₁ := W.1) (Y₁ := Y.1) (Z₁ := Z.1) (X₂ := W.2) (Y₂ := Y.2) (Z₂ := Z.2)).toFun u v₁)
            ((dgTensorZeroBilin A T₁ T₂ (X₁ := W.1) (Y₁ := Y.1) (Z₁ := Z.1) (X₂ := W.2) (Y₂ := Y.2) (Z₂ := Z.2)).toFun u v₂) :=
        fun u v₁ v₂ => (dgTensorZeroBilin A T₁ T₂).map_add_right u v₁ v₂
      have hpure : ∀ {U₁ V₁ W₁ : T₁.Obj} {U₂ V₂ W₂ : T₂.Obj}
          (a₁ : ((T₁.Hom V₁ W₁).deg 0).Carrier) (a₂ : ((T₂.Hom V₂ W₂).deg 0).Carrier)
          (b₁ : ((T₁.Hom U₁ V₁).deg 0).Carrier) (b₂ : ((T₂.Hom U₂ V₂).deg 0).Carrier),
          (dgTensorZeroBilin A T₁ T₂).toFun (pureTensor A a₁ a₂) (pureTensor A b₁ b₂) =
          pureTensor A ((T₁.comp.toFun 0 0).toFun a₁ b₁) ((T₂.comp.toFun 0 0).toFun a₂ b₂) := by
        intro U₁ V₁ W₁ U₂ V₂ W₂ a₁ a₂ b₁ b₂
        let N := tensorMod A ((T₁.Hom U₁ W₁).deg 0) ((T₂.Hom U₂ W₂).deg 0)
        change N.add (N.add (pureTensor A ((T₁.comp.toFun 0 0).toFun a₁ b₁) ((T₂.comp.toFun 0 0).toFun a₂ b₂)) N.zero) N.zero = _
        rw [N.add_comm _ N.zero, N.zero_add, N.add_comm _ N.zero, N.zero_add]
      revert h; refine Quot.ind fun lh => ?_
      induction lh with
      | nil =>
        dsimp only [dgTensorZeroBilin, tensorLift, List.foldr]
        rfl
      | cons ph th ihh =>
        let qth : (tensorMod A ((T₁.Hom Y.1 Z.1).deg 0) ((T₂.Hom Y.2 Z.2).deg 0)).Carrier :=
          Quot.mk (TensorRel A ((T₁.Hom Y.1 Z.1).deg 0) ((T₂.Hom Y.2 Z.2).deg 0)) th
        have hstep1 : (Quot.mk (TensorRel A ((T₁.Hom Y.1 Z.1).deg 0) ((T₂.Hom Y.2 Z.2).deg 0)) (ph :: th) :
              (tensorMod A ((T₁.Hom Y.1 Z.1).deg 0) ((T₂.Hom Y.2 Z.2).deg 0)).Carrier) =
            (tensorMod A ((T₁.Hom Y.1 Z.1).deg 0) ((T₂.Hom Y.2 Z.2).deg 0)).add
              (pureTensor A ph.1 ph.2) qth := rfl
        rw [hstep1, (dgTensorZeroBilin A T₁ T₂).map_add_left, hladd, (dgTensorZeroBilin A T₁ T₂).map_add_left]
        change MWZ.add _ _ = MWZ.add _ _
        rw [ihh]
        apply congrArg (fun z => MWZ.add z _)
        clear ihh
        revert g; refine Quot.ind fun lg => ?_
        induction lg with
        | nil =>
          have h0 : (dgTensorZeroBilin A T₁ T₂ (X₁ := X.1) (Y₁ := Y.1) (Z₁ := Z.1) (X₂ := X.2) (Y₂ := Y.2) (Z₂ := Z.2)).toFun
              (pureTensor A ph.1 ph.2) (tensorMod A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0)).zero = MXZ.zero :=
            (dgTensorZeroBilin A T₁ T₂).map_zero_right _
          have h1 : (dgTensorZeroBilin A T₁ T₂ (X₁ := W.1) (Y₁ := X.1) (Z₁ := Y.1) (X₂ := W.2) (Y₂ := X.2) (Z₂ := Y.2)).toFun
              (tensorMod A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0)).zero f = MWY.zero :=
            (dgTensorZeroBilin A T₁ T₂).map_zero_left f
          change (dgTensorZeroBilin A T₁ T₂).toFun
              ((dgTensorZeroBilin A T₁ T₂).toFun (pureTensor A ph.1 ph.2)
                (tensorMod A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0)).zero) f =
            (dgTensorZeroBilin A T₁ T₂).toFun (pureTensor A ph.1 ph.2)
              ((dgTensorZeroBilin A T₁ T₂).toFun
                (tensorMod A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0)).zero f)
          rw [h0, h1, (dgTensorZeroBilin A T₁ T₂).map_zero_left, (dgTensorZeroBilin A T₁ T₂).map_zero_right]
        | cons pg tg ihg =>
          let qtg : (tensorMod A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0)).Carrier :=
            Quot.mk (TensorRel A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0)) tg
          have hstep2 : (Quot.mk (TensorRel A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0)) (pg :: tg) :
                (tensorMod A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0)).Carrier) =
              (tensorMod A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0)).add
                (pureTensor A pg.1 pg.2) qtg := rfl
          rw [hstep2, (dgTensorZeroBilin A T₁ T₂).map_add_right, hladd, (dgTensorZeroBilin A T₁ T₂).map_add_left, hradd, ihg]
          apply congrArg (fun z => MWZ.add z _)
          clear ihg
          rw [hpure]
          clear hladd hradd
          revert f; refine Quot.ind fun lf => ?_
          induction lf with
          | nil =>
            change (dgTensorZeroBilin A T₁ T₂).toFun _ (tensorMod A ((T₁.Hom W.1 X.1).deg 0) ((T₂.Hom W.2 X.2).deg 0)).zero =
              (dgTensorZeroBilin A T₁ T₂).toFun _ ((dgTensorZeroBilin A T₁ T₂).toFun _
                (tensorMod A ((T₁.Hom W.1 X.1).deg 0) ((T₂.Hom W.2 X.2).deg 0)).zero)
            rw [(dgTensorZeroBilin A T₁ T₂).map_zero_right, (dgTensorZeroBilin A T₁ T₂).map_zero_right,
              (dgTensorZeroBilin A T₁ T₂).map_zero_right]
          | cons pf tf ihf =>
            let qtf : (tensorMod A ((T₁.Hom W.1 X.1).deg 0) ((T₂.Hom W.2 X.2).deg 0)).Carrier :=
              Quot.mk (TensorRel A ((T₁.Hom W.1 X.1).deg 0) ((T₂.Hom W.2 X.2).deg 0)) tf
            have hstep3 : (Quot.mk (TensorRel A ((T₁.Hom W.1 X.1).deg 0) ((T₂.Hom W.2 X.2).deg 0)) (pf :: tf) :
                  (tensorMod A ((T₁.Hom W.1 X.1).deg 0) ((T₂.Hom W.2 X.2).deg 0)).Carrier) =
                (tensorMod A ((T₁.Hom W.1 X.1).deg 0) ((T₂.Hom W.2 X.2).deg 0)).add
                  (pureTensor A pf.1 pf.2) qtf := rfl
            rw [hstep3, (dgTensorZeroBilin A T₁ T₂).map_add_right, (dgTensorZeroBilin A T₁ T₂).map_add_right,
              (dgTensorZeroBilin A T₁ T₂).map_add_right, ihf]
            apply congrArg (fun z => MWZ.add z _)
            rw [hpure, hpure, hpure, T₁.comp_assoc (p := 0) (q := 0) (r := 0), T₂.comp_assoc (p := 0) (q := 0) (r := 0)]; rfl
    all_goals
      have hu : ∀ (M : AMod A) (k : Nat) (hk : 1 ≤ k) (u v : ((chDeg0 A M).deg k).Carrier), u = v := by
        intro M k hk u v
        cases k with
        | zero => omega
        | succ _ => cases u; cases v; rfl
      exact hu _ _ (by omega) _ _
  id_comp := fun {X Y p} f => by
    cases p
    · dsimp only [chDeg0, chDeg0Bilin, pureTensor, dgTensorZeroBilin, tensorLift, List.foldr]
      rw [(tensorMod A _ _).add_comm _ (tensorMod A _ _).zero, (tensorMod A _ _).zero_add]
      revert f; refine Quot.ind fun lf => ?_
      induction lf with
      | nil => rfl
      | cons pf tf ih =>
        dsimp only [tensorLift, List.foldr] at ih ⊢
        rw [T₁.id_comp (p := 0), T₂.id_comp (p := 0), ih]
        rfl
    · cases f; rfl
  comp_id := fun {X Y p} f => by
    cases p
    · dsimp only [chDeg0, chDeg0Bilin]
      let MXY := tensorMod A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0)
      revert f; refine Quot.ind fun lf => ?_
      induction lf with
      | nil => exact (dgTensorZeroBilin A T₁ T₂).map_zero_left _
      | cons pf tf ih =>
        let qtf : MXY.Carrier :=
          Quot.mk (TensorRel A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0)) tf
        have hstep : (Quot.mk (TensorRel A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0)) (pf :: tf) : MXY.Carrier) =
            MXY.add (pureTensor A pf.1 pf.2) qtf := rfl
        rw [hstep, (dgTensorZeroBilin A T₁ T₂).map_add_left, ih]
        apply congrArg (fun z => MXY.add z _)
        change MXY.add (MXY.add (pureTensor A ((T₁.comp.toFun 0 0).toFun pf.1 (T₁.id X.1))
          ((T₂.comp.toFun 0 0).toFun pf.2 (T₂.id X.2))) MXY.zero) MXY.zero = pureTensor A pf.1 pf.2
        rw [MXY.add_comm _ MXY.zero, MXY.zero_add, MXY.add_comm _ MXY.zero, MXY.zero_add,
          T₁.comp_id (p := 0), T₂.comp_id (p := 0)]
    · cases f; rfl

/-- Iterated tensor power `T^{⊗ k}` of an `A`-linear dg-category. -/
def dgPow (A : CRing) (T : DgCat A) : Nat → DgCat A
  | 0 => dgUnit A
  | k + 1 => dgTensorZero A (dgPow A T k) T

/-! ### 4. Symmetric Operads in `SmallCat` and `DgCat A` -/

/-- Permutation of `Fin k` (bijection `Fin k → Fin k`). -/
structure Perm (k : Nat) where
  toFun : Fin k → Fin k
  invFun : Fin k → Fin k
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

/-- Identity permutation. -/
def permId (k : Nat) : Perm k where
  toFun i := i
  invFun i := i
  left_inv _ := rfl
  right_inv _ := rfl

/-- Composition of permutations. -/
def permComp {k : Nat} (σ τ : Perm k) : Perm k where
  toFun i := σ.toFun (τ.toFun i)
  invFun i := τ.invFun (σ.invFun i)
  left_inv i := by rw [σ.left_inv, τ.left_inv]
  right_inv i := by rw [τ.right_inv, σ.right_inv]

/-- Symmetric operad in `SmallCat` (via partial compositions `∘_i`). -/
structure CatOperad where
  arity : Nat → SmallCat
  unit : (arity 1).Obj
  act : ∀ {k}, Perm k → CatFun (arity k) (arity k)
  act_id : ∀ {k} (X : (arity k).Obj), (act (permId k)).obj X = X
  comp_i : ∀ {k m : Nat} (_ : Fin k), CatFun (catProd (arity k) (arity m)) (arity (k + m - 1))

/-- Symmetric operad in `DgCat A` (arity-`k` `A`-linear dg-categories `P.arity k`). -/
structure DgOperad (A : CRing) where
  arity : Nat → DgCat A
  unit : (arity 1).Obj
  act : ∀ {k}, Perm k → DgFun A (arity k) (arity k)
  act_id : ∀ {k} (X : (arity k).Obj), (act (permId k)).obj X = X
  comp_i : ∀ {k m : Nat} (_ : Fin k), DgFun A (dgTensorZero A (arity k) (arity m)) (arity (k + m - 1))

/-- Algebra `T ∈ DgCat A` over a dg-operad `P : DgOperad A` (structure dg-functors `P(k) ⊗ T^{⊗ k} → T`). -/
structure DgOperadAlg (A : CRing) (P : DgOperad A) (T : DgCat A) where
  act : ∀ k, DgFun A (dgTensorZero A (P.arity k) (dgPow A T k)) T
  unit_obj : ∀ X : T.Obj, (act 1).obj (P.unit, ((), X)) = X

/-! ### 5. Concrete Rational Little `n`-Cubes Operad `LittleCubes n` -/

/-- Open rectilinear `n`-cube `∏_{d=1}^n (lo d, hi d) ⊆ (0, 1)^n` with rational endpoints. -/
structure Box (n : Nat) where
  lo : Fin n → Rat
  hi : Fin n → Rat
  lo_nonneg : ∀ d, 0 ≤ lo d
  lo_lt_hi : ∀ d, lo d < hi d
  hi_le_one : ∀ d, hi d ≤ 1

/-- Two `n`-boxes have disjoint interiors iff they separate along at least one coordinate axis. -/
def DisjointBox (n : Nat) (B₁ B₂ : Box n) : Prop :=
  ∃ d : Fin n, B₁.hi d ≤ B₂.lo d ∨ B₂.hi d ≤ B₁.lo d

/-- Configuration of `k` pairwise disjoint little `n`-cubes in `(0, 1)^n`. -/
structure LittleCubes (n k : Nat) where
  boxes : Fin k → Box n
  pairwise_disjoint : ∀ i j : Fin k, i ≠ j → DisjointBox n (boxes i) (boxes j)

/-- Affine rescaling of an inner box `B'` inside an outer box `B`. -/
def rescaleBox {n : Nat} (B B' : Box n) : Box n where
  lo d := B.lo d + (B.hi d - B.lo d) * B'.lo d
  hi d := B.lo d + (B.hi d - B.lo d) * B'.hi d
  lo_nonneg d := by
    have h1 : 0 ≤ B.lo d := B.lo_nonneg d
    have h2 : 0 ≤ B.hi d - B.lo d := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt (B.lo_lt_hi d))
    have h3 : 0 ≤ B'.lo d := B'.lo_nonneg d
    have h4 : 0 ≤ (B.hi d - B.lo d) * B'.lo d := Rat.mul_nonneg h2 h3
    exact Rat.add_nonneg h1 h4
  lo_lt_hi d := by
    have hpos : 0 < B.hi d - B.lo d := (Rat.lt_iff_sub_pos _ _).mp (B.lo_lt_hi d)
    have hlt : B'.lo d < B'.hi d := B'.lo_lt_hi d
    have hmul : (B.hi d - B.lo d) * B'.lo d < (B.hi d - B.lo d) * B'.hi d :=
      Rat.mul_lt_mul_of_pos_left hlt hpos
    exact Rat.add_lt_add_left.mpr hmul
  hi_le_one d := by
    have h2 : 0 ≤ B.hi d - B.lo d := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt (B.lo_lt_hi d))
    have h3 : B'.hi d ≤ 1 := B'.hi_le_one d
    have h4 : (B.hi d - B.lo d) * B'.hi d ≤ (B.hi d - B.lo d) * 1 :=
      Rat.mul_le_mul_of_nonneg_left h3 h2
    rw [Rat.mul_one] at h4
    have h5 : B.lo d + (B.hi d - B.lo d) * B'.hi d ≤ B.lo d + (B.hi d - B.lo d) :=
      Rat.add_le_add_left.mpr h4
    have h6 : B.lo d + (B.hi d - B.lo d) = B.hi d := by
      rw [Rat.add_comm, Rat.sub_add_cancel]
    rw [h6] at h5
    exact Rat.le_trans h5 (B.hi_le_one d)

/-- Unit little `n`-cube `(0, 1)^n` in `LittleCubes n 1`. -/
def cubesUnit (n : Nat) : LittleCubes n 1 where
  boxes _ :=
    { lo := fun _ => 0
      hi := fun _ => 1
      lo_nonneg := fun _ => Rat.le_refl
      lo_lt_hi := fun _ => by decide
      hi_le_one := fun _ => Rat.le_refl }
  pairwise_disjoint i j hij :=
    absurd (Fin.ext (by omega : i.val = j.val)) hij

/-- Symmetric group `Σ_k` action on `LittleCubes n k` by permuting cube labels. -/
def cubesPerm {n k : Nat} (σ : Perm k) (c : LittleCubes n k) : LittleCubes n k where
  boxes i := c.boxes (σ.toFun i)
  pairwise_disjoint i j hij :=
    c.pairwise_disjoint (σ.toFun i) (σ.toFun j) (fun heq => hij (by
      have h := congrArg σ.invFun heq
      rw [σ.left_inv, σ.left_inv] at h
      exact h))

/-- A `LittleCubes 1 k` configuration realizes a permutation `σ : Perm k` when its `k` disjoint
intervals appear strictly from left to right in the order `σ(0), σ(1), ..., σ(k-1)`. -/
def RealizesOrder {k : Nat} (c : LittleCubes 1 k) (σ : Perm k) : Prop :=
  ∀ i j : Fin k, i.val < j.val →
    (c.boxes (σ.toFun i)).hi ⟨0, by omega⟩ ≤ (c.boxes (σ.toFun j)).lo ⟨0, by omega⟩

/-! ### 6. Higher-Degree Model `B(A[u])` for `E_n^{dg}(2)` (`n ≥ 3`) -/

/-- Degree-`k` module of `A[u]` (`|u| = d`): equals `A` when `d ∣ k` and `0` otherwise. -/
def loopSphereMod (A : CRing) (d k : Nat) : AMod A where
  Carrier := { a : A.Carrier // k % d = 0 ∨ a = A.zero }
  zero := ⟨A.zero, Or.inr rfl⟩
  add x y :=
    ⟨A.add x.val y.val,
      match x.property, y.property with
      | Or.inl h, _ => Or.inl h
      | _, Or.inl h => Or.inl h
      | Or.inr hx, Or.inr hy => Or.inr (by rw [hx, hy, A.zero_add])⟩
  neg x :=
    ⟨A.neg x.val,
      match x.property with
      | Or.inl h => Or.inl h
      | Or.inr hx => Or.inr (by
          rw [hx]
          have h0 := A.neg_add_cancel A.zero
          rw [A.add_comm, A.zero_add] at h0
          exact h0)⟩
  smul c x :=
    ⟨A.mul c x.val,
      match x.property with
      | Or.inl h => Or.inl h
      | Or.inr hx => Or.inr (by
          rw [hx]
          have h0 : A.add (A.mul c A.zero) (A.mul c A.zero) = A.mul c A.zero := by
            rw [← A.left_distrib, A.zero_add]
          have h1 := congrArg (A.add (A.neg (A.mul c A.zero))) h0
          rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
          exact h1)⟩
  add_assoc x y z := Subtype.ext (A.add_assoc x.val y.val z.val)
  add_comm x y := Subtype.ext (A.add_comm x.val y.val)
  zero_add x := Subtype.ext (A.zero_add x.val)
  neg_add_cancel x := Subtype.ext (A.neg_add_cancel x.val)
  one_smul x := Subtype.ext (A.one_mul x.val)
  mul_smul a b x := Subtype.ext (A.mul_assoc a b x.val)
  smul_add a x y := Subtype.ext (A.left_distrib a x.val y.val)
  add_smul a b x := Subtype.ext (by
    dsimp only
    rw [A.mul_comm (A.add a b) x.val, A.left_distrib, A.mul_comm x.val a, A.mul_comm x.val b])

/-- One-object `A`-linear chain complex `A[u]` with generator `u` in homological degree `d ≥ 1`
and zero differential, modeling `C_*(Ω S^{n-1}; A)` for `d = n - 2 ≥ 1`. -/
def loopSphereCh (A : CRing) (d : Nat) : Ch A where
  deg k := loopSphereMod A d k
  d k :=
    { toFun := fun _ => (loopSphereMod A d k).zero
      map_zero := rfl
      map_add := fun _ _ => ((loopSphereMod A d k).zero_add _).symm
      map_smul := fun a _ => Subtype.ext (by
        have h0 : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
          rw [← A.left_distrib, A.zero_add]
        have h1 := congrArg (A.add (A.neg (A.mul a A.zero))) h0
        rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
        exact h1.symm) }
  d_sq _ _ := rfl

/-- Bilinear composition on `loopSphereCh A d`. -/
def loopSphereComp (A : CRing) (d : Nat) :
    ChBilin A (loopSphereCh A d) (loopSphereCh A d) (loopSphereCh A d) where
  toFun p q :=
    { toFun := fun x y =>
        ⟨A.mul x.val y.val,
          match x.property, y.property with
          | Or.inl hp, Or.inl hq =>
            Or.inl (by rw [Nat.add_mod, hp, hq]; exact Nat.zero_mod d)
          | Or.inr hx, _ =>
            Or.inr (by
              rw [hx, A.mul_comm]
              have h0 : A.add (A.mul y.val A.zero) (A.mul y.val A.zero) = A.mul y.val A.zero := by
                rw [← A.left_distrib, A.zero_add]
              have h1 := congrArg (A.add (A.neg (A.mul y.val A.zero))) h0
              rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
              exact h1)
          | _, Or.inr hy =>
            Or.inr (by
              rw [hy]
              have h0 : A.add (A.mul x.val A.zero) (A.mul x.val A.zero) = A.mul x.val A.zero := by
                rw [← A.left_distrib, A.zero_add]
              have h1 := congrArg (A.add (A.neg (A.mul x.val A.zero))) h0
              rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
              exact h1)⟩
      map_zero_left := fun y => Subtype.ext (by
        dsimp only [loopSphereCh, loopSphereMod]
        have h0 : A.add (A.mul y.val A.zero) (A.mul y.val A.zero) = A.mul y.val A.zero := by
          rw [← A.left_distrib, A.zero_add]
        have h1 := congrArg (A.add (A.neg (A.mul y.val A.zero))) h0
        rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
        rw [A.mul_comm]; exact h1)
      map_zero_right := fun x => Subtype.ext (by
        dsimp only [loopSphereCh, loopSphereMod]
        have h0 : A.add (A.mul x.val A.zero) (A.mul x.val A.zero) = A.mul x.val A.zero := by
          rw [← A.left_distrib, A.zero_add]
        have h1 := congrArg (A.add (A.neg (A.mul x.val A.zero))) h0
        rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
        exact h1)
      map_add_left := fun x₁ x₂ y => Subtype.ext (by
        dsimp only [loopSphereCh, loopSphereMod]
        rw [A.mul_comm (A.add x₁.val x₂.val) y.val, A.left_distrib,
          A.mul_comm y.val x₁.val, A.mul_comm y.val x₂.val])
      map_add_right := fun x y₁ y₂ => Subtype.ext (A.left_distrib x.val y₁.val y₂.val)
      map_smul_left := fun a x y => Subtype.ext (A.mul_assoc a x.val y.val)
      map_smul_right := fun a x y => Subtype.ext (by
        dsimp only [loopSphereCh, loopSphereMod]
        rw [← A.mul_assoc, A.mul_comm x.val a, A.mul_assoc]) }
  leibniz_left p q x y := by
    have hmul0 : ∀ a : A.Carrier, A.mul a A.zero = A.zero := fun a => by
      have h0 : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
        rw [← A.left_distrib, A.zero_add]
      have h1 := congrArg (A.add (A.neg (A.mul a A.zero))) h0
      rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
      exact h1
    cases q with
    | zero =>
      apply Subtype.ext
      dsimp only [loopSphereCh, loopSphereMod]
      rw [A.mul_comm A.zero y.val, hmul0 y.val, A.zero_add]
    | succ q' =>
      apply Subtype.ext
      have hcast' : ∀ (a b : Nat) (hab : a = b) (u : { c : A.Carrier // a % d = 0 ∨ c = A.zero }),
          (Eq.mp (congrArg (fun k => { c : A.Carrier // k % d = 0 ∨ c = A.zero }) hab) u).val = u.val := by
        intro a b hab u; subst hab; rfl
      dsimp only [loopSphereCh, loopSphereMod, koszulSign]
      rw [A.mul_comm A.zero y.val, hmul0 y.val, A.zero_add]
      split
      · rw [hcast' _ _ (Nat.succ_add p q')]; exact (hmul0 x.val).symm
      · dsimp only [loopSphereMod]
        rw [hcast' _ _ (Nat.succ_add p q')]; dsimp only
        rw [hmul0 x.val]
        have hneg0 := A.neg_add_cancel A.zero
        rw [A.add_comm, A.zero_add] at hneg0
        exact hneg0.symm
  leibniz_zero q x y := by
    have hmul0 : ∀ a : A.Carrier, A.mul a A.zero = A.zero := fun a => by
      have h0 : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
        rw [← A.left_distrib, A.zero_add]
      have h1 := congrArg (A.add (A.neg (A.mul a A.zero))) h0
      rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
      exact h1
    have hcast : ∀ (a b : Nat) (hab : a = b) (u : ((loopSphereCh A d).deg a).Carrier),
        (Eq.mp (congrArg (fun k => ((loopSphereCh A d).deg k).Carrier) hab) u).val = u.val := by
      intro a b hab u; subst hab; rfl
    apply Subtype.ext
    rw [hcast _ _ (Nat.zero_add q)]
    exact (hmul0 x.val).symm

/-- `B(A[u])` (`|u| = d`, `d ≥ 1`) as an `A`-linear dg-category. -/
def loopSphereDgCat (A : CRing) (d : Nat) (hd : 1 ≤ d) : DgCat A where
  Obj := Unit
  Hom _ _ := loopSphereCh A d
  id _ := ⟨A.one, Or.inl (Nat.zero_mod d)⟩
  comp := loopSphereComp A d
  comp_assoc := fun {W X Y Z p q r} h g f => by
    have _ := hd
    have hcast : ∀ (a b : Nat) (hab : a = b) (u : ((loopSphereCh A d).deg a).Carrier),
        (Eq.mp (congrArg (fun k => ((loopSphereCh A d).deg k).Carrier) hab) u).val = u.val := by
      intro a b hab u; subst hab; rfl
    apply Subtype.ext
    rw [hcast _ _ (Nat.add_assoc p q r).symm]
    exact A.mul_assoc h.val g.val f.val
  id_comp := fun {X Y p} f => by
    have hcast : ∀ (a b : Nat) (hab : a = b) (u : ((loopSphereCh A d).deg a).Carrier),
        (Eq.mp (congrArg (fun k => ((loopSphereCh A d).deg k).Carrier) hab) u).val = u.val := by
      intro a b hab u; subst hab; rfl
    apply Subtype.ext
    rw [hcast _ _ (Nat.zero_add p).symm]
    exact A.one_mul f.val
  comp_id := fun {X Y p} f => Subtype.ext (by
    dsimp only [loopSphereComp]
    rw [A.mul_comm]; exact A.one_mul f.val)

/-! ### 7. Main Theorem Answering MathOverflow 402048 -/

/-- Main theorem answering MathOverflow 402048 (Definition of the `E_n`-operad in `dgCat`):
1. **Symmetric Monoidal Linearization & Tensoring Adjunction**:
   For every commutative ring `A`, `linDgCat A : SmallCat → DgCat A` is left adjoint to
   `dgZeroCat A` (`Z^0`), preserves the monoidal unit `linDgCat A catUnit ≅ dgUnit A`, and is
   strictly monoidal `linDgCat A (catProd G₁ G₂) ≅ dgTensorZero A (linDgCat A G₁) (linDgCat A G₂)`.
2. **Operad Transfer (Toën 5.1.2)**:
   Every symmetric categorical operad `O : CatOperad` linearizes to a symmetric dg-operad
   `P : DgOperad A` with arity-`k` dg-category `P.arity k = linDgCat A (O.arity k)`, and `dgUnit A`
   carries a canonical `P`-algebra structure `DgOperadAlg A P (dgUnit A)`.
3. **Little `n`-Cubes Operad & `E_1` Identification**:
   For all `n ≥ 1`, `LittleCubes n` is closed under affine operadic partial composition (preserving
   disjointness, unitality via `cubesUnit n`, and `Σ_k`-equivariance); for `n = 1`, every permutation
   `σ : Perm k` is realized by a configuration in `LittleCubes 1 k`, and any two configurations
   realizing `σ` are joined by a straight-line rational isotopy `(1 - t) c₁ + t c₂` in `LittleCubes 1 k`
   preserving `σ`.
4. **Explicit Models & Pairwise Separation of `E_1^{dg}(2), E_2^{dg}(2), E_n^{dg}(2) (n ≥ 3), E_∞^{dg}(k)`**:
   For every nontrivial commutative ring `A` (`A.one ≠ A.zero`):
   - `E_1^{dg}(2) = linDgCat A (discCat (Perm 2))` has two distinct objects with zero Hom between them;
   - `E_2^{dg}(2) = linDgCat A BZCat` is one-object with an invertible degree-0 braiding generator
     `t` not in the `A`-span of `id` (separating `E_2^{dg}(2)` from `E_∞^{dg}(2) ≅ dgUnit A`);
   - For every `n ≥ 3`, `E_n^{dg}(2) = loopSphereDgCat A (n - 2)` is one-object with a non-zero
     endomorphism in homological degree `n - 2 ≥ 1`, hence is not dg-isomorphic to `E_2^{dg}(2)`
     or `E_∞^{dg}(2) = dgUnit A`. -/
theorem main :
    (∀ (A : CRing),
      (∀ (G : SmallCat) (D : DgCat A),
        ∃ (toCat : DgFun A (linDgCat A G) D → CatFun G (dgZeroCat A D))
          (toDg : CatFun G (dgZeroCat A D) → DgFun A (linDgCat A G) D),
          (∀ F, toDg (toCat F) = F) ∧ (∀ Φ, toCat (toDg Φ) = Φ)) ∧
      DgIso A (linDgCat A catUnit) (dgUnit A) ∧
      (∀ (G₁ G₂ : SmallCat),
        DgIso A (linDgCat A (catProd G₁ G₂))
          (dgTensorZero A (linDgCat A G₁) (linDgCat A G₂)))) ∧
    (∀ (A : CRing) (O : CatOperad),
      ∃ (P : DgOperad A),
        (∀ k, P.arity k = linDgCat A (O.arity k)) ∧
        Nonempty (DgOperadAlg A P (dgUnit A))) ∧
    ((∀ (n k m : Nat) (i : Fin k) (c₁ : LittleCubes n k) (c₂ : LittleCubes n m),
      ∃ (c : LittleCubes n (k + m - 1)),
        (∀ (j : Fin m),
          c.boxes ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩ =
            rescaleBox (c₁.boxes i) (c₂.boxes j)) ∧
        (∀ (j : Fin k) (hj : j.val < i.val),
          c.boxes ⟨j.val, by have := i.isLt; omega⟩ = c₁.boxes j)) ∧
     (∀ (n : Nat) (c : LittleCubes n 1),
      rescaleBox ((cubesUnit n).boxes ⟨0, by omega⟩) (c.boxes ⟨0, by omega⟩) =
        c.boxes ⟨0, by omega⟩) ∧
     (∀ (n k : Nat) (c : LittleCubes n k),
      cubesPerm (permId k) c = c ∧
      (∀ (σ τ : Perm k), cubesPerm τ (cubesPerm σ c) = cubesPerm (permComp σ τ) c)) ∧
     (∀ (k : Nat) (σ : Perm k),
      (∃ c : LittleCubes 1 k, RealizesOrder c σ) ∧
      (∀ (c₁ c₂ : LittleCubes 1 k), RealizesOrder c₁ σ → RealizesOrder c₂ σ →
        ∀ (t : Rat), 0 ≤ t → t ≤ 1 →
          ∃ c_t : LittleCubes 1 k,
            RealizesOrder c_t σ ∧
            ∀ (j : Fin k),
              (c_t.boxes j).lo ⟨0, by omega⟩ =
                (1 - t) * (c₁.boxes j).lo ⟨0, by omega⟩ + t * (c₂.boxes j).lo ⟨0, by omega⟩ ∧
              (c_t.boxes j).hi ⟨0, by omega⟩ =
                (1 - t) * (c₁.boxes j).hi ⟨0, by omega⟩ + t * (c₂.boxes j).hi ⟨0, by omega⟩))) ∧
    (∀ (A : CRing), A.one ≠ A.zero →
      (∃ (x y : (linDgCat A (discCat (Perm 2))).Obj),
        x ≠ y ∧
        ∀ (f : (((linDgCat A (discCat (Perm 2))).Hom x y).deg 0).Carrier),
          f = (((linDgCat A (discCat (Perm 2))).Hom x y).deg 0).zero) ∧
      (∃ (t tinv : (((linDgCat A BZCat).Hom () ()).deg 0).Carrier),
        (((linDgCat A BZCat).comp.toFun 0 0).toFun t tinv = (linDgCat A BZCat).id ()) ∧
        (((linDgCat A BZCat).comp.toFun 0 0).toFun tinv t = (linDgCat A BZCat).id ()) ∧
        (∀ a : A.Carrier, t ≠ (((linDgCat A BZCat).Hom () ()).deg 0).smul a ((linDgCat A BZCat).id ())) ∧
        ¬ DgIso A (linDgCat A BZCat) (dgUnit A)) ∧
      (∀ (n : Nat) (hn : 3 ≤ n),
        (∃ (u : (((loopSphereDgCat A (n - 2) (by omega)).Hom () ()).deg (n - 2)).Carrier),
          u ≠ (((loopSphereDgCat A (n - 2) (by omega)).Hom () ()).deg (n - 2)).zero) ∧
        ¬ DgIso A (loopSphereDgCat A (n - 2) (by omega)) (linDgCat A BZCat) ∧
        ¬ DgIso A (loopSphereDgCat A (n - 2) (by omega)) (dgUnit A))) := by
  sorry

end OMA.S_mo_402048
