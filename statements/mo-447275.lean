import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_447275

/-!
# Quantum Groups as Bialgebra Cohomology Classes (`mo-447275`)

We formalize the Gerstenhaber-Schack bialgebra cohomology bicomplex
`C^{p,q}_{bi}(A) = Hom_K(A^{\otimes p}, A^{\otimes q})` (`p, q >= 1`) from first
principles over an arbitrary characteristic-zero field `K`, establish its
bicomplex identities and classification of first-order bialgebra deformations,
prove the universal coboundary `r`-matrix 2-cocycle construction and gauge
invariance of the primitive skew-symmetrization, compute the exact Chevalley-
Eilenberg / Whitehead cohomology of `sl_2(K)` together with the 1-dimensional
invariant space `(Lambda^3 sl_2)^{sl_2}`, construct the universal enveloping
bialgebra `U(sl_2)` characterized by its universal property, and prove that the
standard Drinfeld-Jimbo quantum group class `[U_q(sl_2)]` is a nontrivial
Gerstenhaber-Schack 2-cocycle whose classical Yang-Baxter obstruction spans
`(Lambda^3 sl_2)^{sl_2}`.
-/

/-- Characteristic zero condition on a field `K`. -/
def CharZeroK (K : Type) [Field K] : Prop :=
  ∀ n : Nat, ((n + 1 : Nat) : K) ≠ 0

/-! ## Section 1: Vector Spaces, Linear/Bilinear Maps, and Tensor Products -/

/-- A `K`-vector space from first principles. -/
structure LinSpace (K : Type) [Field K] where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : K → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (c + d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (c * d) x = smul c (smul d x)
  one_smul : ∀ x, smul 1 x = x

/-- Subtraction in a `LinSpace K`. -/
def LinSpace.sub {K : Type} [Field K] (V : LinSpace K) (x y : V.carrier) : V.carrier :=
  V.add x (V.neg y)

/-- A `K`-linear map between `LinSpace K`s. -/
structure LinMap {K : Type} [Field K] (V W : LinSpace K) where
  toFun : V.carrier → W.carrier
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (V.smul c x) = W.smul c (toFun x)

/-- Identity linear map. -/
def LinMap.id {K : Type} [Field K] (V : LinSpace K) : LinMap V V where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Composition of linear maps. -/
def LinMap.comp {K : Type} [Field K] {U V W : LinSpace K}
    (g : LinMap V W) (f : LinMap U V) : LinMap U W where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun c x => by rw [f.map_smul, g.map_smul]

/-- Zero linear map. -/
def LinMap.zeroMap {K : Type} [Field K] (V W : LinSpace K) : LinMap V W where
  toFun := fun _ => W.zero
  map_add := fun _ _ => (W.zero_add W.zero).symm
  map_smul := fun c _ => by
    have ha : W.add (W.smul c W.zero) (W.smul c W.zero) = W.smul c W.zero := by
      rw [← W.smul_add, W.zero_add]
    have hb := congrArg (W.add (W.neg (W.smul c W.zero))) ha
    rw [← W.add_assoc, W.add_left_neg, W.zero_add] at hb
    exact hb.symm

/-- Pointwise sum of linear maps. -/
def LinMap.addMap {K : Type} [Field K] {V W : LinSpace K}
    (f g : LinMap V W) : LinMap V W where
  toFun := fun x => W.add (f.toFun x) (g.toFun x)
  map_add := fun x y => by
    rw [f.map_add, g.map_add, W.add_assoc, ← W.add_assoc (f.toFun y),
      W.add_comm (f.toFun y) (g.toFun x), W.add_assoc (g.toFun x), ← W.add_assoc]
  map_smul := fun c x => by rw [f.map_smul, g.map_smul, W.smul_add]

/-- Pointwise negation of a linear map. -/
def LinMap.negMap {K : Type} [Field K] {V W : LinSpace K}
    (f : LinMap V W) : LinMap V W where
  toFun := fun x => W.neg (f.toFun x)
  map_add := fun x y => by
    rw [f.map_add]
    have h1 : W.add (W.add (W.neg (f.toFun x)) (W.neg (f.toFun y)))
        (W.add (f.toFun x) (f.toFun y)) = W.zero := by
      rw [W.add_assoc, ← W.add_assoc (W.neg (f.toFun y)), W.add_comm (W.neg (f.toFun y)),
        W.add_assoc (f.toFun x), W.add_left_neg, W.add_comm (f.toFun x) W.zero,
        W.zero_add, W.add_left_neg]
    have h2 := congrArg (fun z => W.add z (W.neg (W.add (f.toFun x) (f.toFun y)))) h1
    rw [W.add_assoc, W.add_comm (W.add (f.toFun x) (f.toFun y)), W.add_left_neg,
      W.add_comm _ W.zero, W.zero_add, W.zero_add] at h2
    exact h2.symm
  map_smul := fun c x => by
    rw [f.map_smul]
    have h0 : W.smul c W.zero = W.zero := by
      have ha : W.add (W.smul c W.zero) (W.smul c W.zero) = W.smul c W.zero := by
        rw [← W.smul_add, W.zero_add]
      have hb := congrArg (W.add (W.neg (W.smul c W.zero))) ha
      rw [← W.add_assoc, W.add_left_neg, W.zero_add] at hb
      exact hb
    have h1 : W.add (W.smul c (W.neg (f.toFun x))) (W.smul c (f.toFun x)) = W.zero := by
      rw [← W.smul_add, W.add_left_neg, h0]
    have h2 := congrArg (fun z => W.add z (W.neg (W.smul c (f.toFun x)))) h1
    rw [W.add_assoc, W.add_comm (W.smul c (f.toFun x)), W.add_left_neg,
      W.add_comm _ W.zero, W.zero_add, W.zero_add] at h2
    exact h2.symm

/-- Pointwise scalar multiple of a linear map. -/
def LinMap.smulMap {K : Type} [Field K] {V W : LinSpace K}
    (c : K) (f : LinMap V W) : LinMap V W where
  toFun := fun x => W.smul c (f.toFun x)
  map_add := fun x y => by rw [f.map_add, W.smul_add]
  map_smul := fun d x => by rw [f.map_smul, ← W.mul_smul, mul_comm c d, W.mul_smul]

/-- The `K`-vector space `Hom_K(V, W)` of linear maps. -/
def homSpace {K : Type} [Field K] (V W : LinSpace K) : LinSpace K where
  carrier := LinMap V W
  zero := LinMap.zeroMap V W
  add := LinMap.addMap
  neg := LinMap.negMap
  smul := LinMap.smulMap
  add_assoc := fun f g h => by
    cases f; cases g; cases h
    simp only [LinMap.addMap, LinMap.mk.injEq]
    funext x; exact W.add_assoc _ _ _
  add_comm := fun f g => by
    cases f; cases g
    simp only [LinMap.addMap, LinMap.mk.injEq]
    funext x; exact W.add_comm _ _
  zero_add := fun f => by
    cases f
    simp only [LinMap.addMap, LinMap.zeroMap, LinMap.mk.injEq]
    funext x; exact W.zero_add _
  add_left_neg := fun f => by
    cases f
    simp only [LinMap.addMap, LinMap.negMap, LinMap.zeroMap, LinMap.mk.injEq]
    funext x; exact W.add_left_neg _
  smul_add := fun c f g => by
    cases f; cases g
    simp only [LinMap.smulMap, LinMap.addMap, LinMap.mk.injEq]
    funext x; exact W.smul_add _ _ _
  add_smul := fun c d f => by
    cases f
    simp only [LinMap.smulMap, LinMap.addMap, LinMap.mk.injEq]
    funext x; exact W.add_smul _ _ _
  mul_smul := fun c d f => by
    cases f
    simp only [LinMap.smulMap, LinMap.mk.injEq]
    funext x; exact W.mul_smul _ _ _
  one_smul := fun f => by
    cases f
    simp only [LinMap.smulMap, LinMap.mk.injEq]
    funext x; exact W.one_smul _

/-- A `K`-bilinear map `V × W → U`. -/
structure BilinMap {K : Type} [Field K] (V W U : LinSpace K) where
  toFun : V.carrier → W.carrier → U.carrier
  map_add_left : ∀ x₁ x₂ y, toFun (V.add x₁ x₂) y = U.add (toFun x₁ y) (toFun x₂ y)
  map_smul_left : ∀ c x y, toFun (V.smul c x) y = U.smul c (toFun x y)
  map_add_right : ∀ x y₁ y₂, toFun x (W.add y₁ y₂) = U.add (toFun x y₁) (toFun x y₂)
  map_smul_right : ∀ c x y, toFun x (W.smul c y) = U.smul c (toFun x y)

/-- Free formal expressions for the tensor product `V ⊗_K W`. -/
inductive TensorExpr (K : Type) [Field K] (V W : LinSpace K) where
  | zero : TensorExpr K V W
  | pure : V.carrier → W.carrier → TensorExpr K V W
  | add : TensorExpr K V W → TensorExpr K V W → TensorExpr K V W
  | neg : TensorExpr K V W → TensorExpr K V W
  | smul : K → TensorExpr K V W → TensorExpr K V W

/-- Defining relations of the tensor product `V ⊗_K W`. -/
inductive TensorRel {K : Type} [Field K] (V W : LinSpace K) :
    TensorExpr K V W → TensorExpr K V W → Prop where
  | add_assoc (x y z) : TensorRel V W (.add (.add x y) z) (.add x (.add y z))
  | add_comm (x y) : TensorRel V W (.add x y) (.add y x)
  | zero_add (x) : TensorRel V W (.add .zero x) x
  | add_left_neg (x) : TensorRel V W (.add (.neg x) x) .zero
  | smul_add (c x y) : TensorRel V W (.smul c (.add x y)) (.add (.smul c x) (.smul c y))
  | add_smul (c d x) : TensorRel V W (.smul (c + d) x) (.add (.smul c x) (.smul d x))
  | mul_smul (c d x) : TensorRel V W (.smul (c * d) x) (.smul c (.smul d x))
  | one_smul (x) : TensorRel V W (.smul 1 x) x
  | pure_add_left (x₁ x₂ y) :
      TensorRel V W (.pure (V.add x₁ x₂) y) (.add (.pure x₁ y) (.pure x₂ y))
  | pure_smul_left (c x y) :
      TensorRel V W (.pure (V.smul c x) y) (.smul c (.pure x y))
  | pure_add_right (x y₁ y₂) :
      TensorRel V W (.pure x (W.add y₁ y₂)) (.add (.pure x y₁) (.pure x y₂))
  | pure_smul_right (c x y) :
      TensorRel V W (.pure x (W.smul c y)) (.smul c (.pure x y))
  | add_congr_left {x₁ x₂} (y) : TensorRel V W x₁ x₂ → TensorRel V W (.add x₁ y) (.add x₂ y)
  | add_congr_right (x) {y₁ y₂} : TensorRel V W y₁ y₂ → TensorRel V W (.add x y₁) (.add x y₂)
  | neg_congr {x₁ x₂} : TensorRel V W x₁ x₂ → TensorRel V W (.neg x₁) (.neg x₂)
  | smul_congr (c) {x₁ x₂} : TensorRel V W x₁ x₂ → TensorRel V W (.smul c x₁) (.smul c x₂)

/-- The tensor product `V ⊗_K W` as a `LinSpace K`. -/
def tensorSpace {K : Type} [Field K] (V W : LinSpace K) : LinSpace K where
  carrier := Quot (TensorRel V W)
  zero := Quot.mk (TensorRel V W) .zero
  add := fun x y =>
    Quot.lift (fun a => Quot.lift (fun b => Quot.mk (TensorRel V W) (.add a b))
      (fun _ _ h => Quot.sound (TensorRel.add_congr_right a h)) y)
      (fun _ _ h => Quot.inductionOn y fun b => Quot.sound (TensorRel.add_congr_left b h)) x
  neg := Quot.lift (fun x => Quot.mk (TensorRel V W) (.neg x))
    (fun _ _ h => Quot.sound (TensorRel.neg_congr h))
  smul := fun c => Quot.lift (fun x => Quot.mk (TensorRel V W) (.smul c x))
    (fun _ _ h => Quot.sound (TensorRel.smul_congr c h))
  add_assoc := fun x y z =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
      Quot.sound (TensorRel.add_assoc a b c)
  add_comm := fun x y =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (TensorRel.add_comm a b)
  zero_add := fun x => Quot.inductionOn x fun a => Quot.sound (TensorRel.zero_add a)
  add_left_neg := fun x => Quot.inductionOn x fun a => Quot.sound (TensorRel.add_left_neg a)
  smul_add := fun c x y =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (TensorRel.smul_add c a b)
  add_smul := fun c d x => Quot.inductionOn x fun a => Quot.sound (TensorRel.add_smul c d a)
  mul_smul := fun c d x => Quot.inductionOn x fun a => Quot.sound (TensorRel.mul_smul c d a)
  one_smul := fun x => Quot.inductionOn x fun a => Quot.sound (TensorRel.one_smul a)

/-- Pure tensor `v ⊗ w ∈ V ⊗_K W`. -/
def tPure {K : Type} [Field K] {V W : LinSpace K} (v : V.carrier) (w : W.carrier) :
    (tensorSpace V W).carrier :=
  Quot.mk (TensorRel V W) (.pure v w)

/-- Evaluate a bilinear map on a `TensorExpr`. -/
def evalTensorExpr {K : Type} [Field K] {V W U : LinSpace K}
    (f : BilinMap V W U) : TensorExpr K V W → U.carrier
  | .zero => U.zero
  | .pure v w => f.toFun v w
  | .add x y => U.add (evalTensorExpr f x) (evalTensorExpr f y)
  | .neg x => U.neg (evalTensorExpr f x)
  | .smul c x => U.smul c (evalTensorExpr f x)

/-- Universal property of `tensorSpace`: lift a bilinear map to `V ⊗_K W →ₗ U`. -/
def tensorLift {K : Type} [Field K] {V W U : LinSpace K}
    (f : BilinMap V W U) : LinMap (tensorSpace V W) U where
  toFun := Quot.lift (evalTensorExpr f) (by
    intro x y h
    induction h with
    | add_assoc a b c => exact U.add_assoc _ _ _
    | add_comm a b => exact U.add_comm _ _
    | zero_add a => exact U.zero_add _
    | add_left_neg a => exact U.add_left_neg _
    | smul_add c a b => exact U.smul_add c _ _
    | add_smul c d a => exact U.add_smul c d _
    | mul_smul c d a => exact U.mul_smul c d _
    | one_smul a => exact U.one_smul _
    | pure_add_left x₁ x₂ y => exact f.map_add_left x₁ x₂ y
    | pure_smul_left c x y => exact f.map_smul_left c x y
    | pure_add_right x y₁ y₂ => exact f.map_add_right x y₁ y₂
    | pure_smul_right c x y => exact f.map_smul_right c x y
    | add_congr_left _ _ ih => exact congrArg (fun z => U.add z _) ih
    | add_congr_right _ _ ih => exact congrArg (fun z => U.add _ z) ih
    | neg_congr _ ih => exact congrArg U.neg ih
    | smul_congr c _ ih => exact congrArg (U.smul c) ih)
  map_add := fun x y => Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl
  map_smul := fun _ x => Quot.inductionOn x fun _ => rfl

/-- Functorial tensor product of two linear maps `f ⊗ g`. -/
def tensorMap {K : Type} [Field K] {V₁ V₂ W₁ W₂ : LinSpace K}
    (f : LinMap V₁ V₂) (g : LinMap W₁ W₂) :
    LinMap (tensorSpace V₁ W₁) (tensorSpace V₂ W₂) :=
  tensorLift
    { toFun := fun v w => tPure (f.toFun v) (g.toFun w)
      map_add_left := fun x₁ x₂ y => by
        rw [f.map_add]; exact Quot.sound (TensorRel.pure_add_left (f.toFun x₁) (f.toFun x₂) (g.toFun y))
      map_smul_left := fun c x y => by
        rw [f.map_smul]; exact Quot.sound (TensorRel.pure_smul_left c (f.toFun x) (g.toFun y))
      map_add_right := fun x y₁ y₂ => by
        rw [g.map_add]; exact Quot.sound (TensorRel.pure_add_right (f.toFun x) (g.toFun y₁) (g.toFun y₂))
      map_smul_right := fun c x y => by
        rw [g.map_smul]; exact Quot.sound (TensorRel.pure_smul_right c (f.toFun x) (g.toFun y)) }

/-- Symmetry flip `τ : V ⊗ W → W ⊗ V`. -/
def tensorSwap {K : Type} [Field K] (V W : LinSpace K) :
    LinMap (tensorSpace V W) (tensorSpace W V) :=
  tensorLift
    { toFun := fun v w => tPure w v
      map_add_left := fun x₁ x₂ y => Quot.sound (TensorRel.pure_add_right y x₁ x₂)
      map_smul_left := fun c x y => Quot.sound (TensorRel.pure_smul_right c y x)
      map_add_right := fun x y₁ y₂ => Quot.sound (TensorRel.pure_add_left y₁ y₂ x)
      map_smul_right := fun c x y => Quot.sound (TensorRel.pure_smul_left c y x) }

/-- Uncurry a linear map `V →ₗ Hom_K(W, U)` into a bilinear map `V × W → U`. -/
def uncurryLin {K : Type} [Field K] {V W U : LinSpace K}
    (f : LinMap V (homSpace W U)) : BilinMap V W U where
  toFun := fun v w => (f.toFun v).toFun w
  map_add_left := fun x₁ x₂ y => by rw [f.map_add]; rfl
  map_smul_left := fun c x y => by rw [f.map_smul]; rfl
  map_add_right := fun x y₁ y₂ => (f.toFun x).map_add y₁ y₂
  map_smul_right := fun c x y => (f.toFun x).map_smul c y

/-- Right associator `(U ⊗ V) ⊗ W → U ⊗ (V ⊗ W)`. -/
def tensorAssoc {K : Type} [Field K] (U V W : LinSpace K) :
    LinMap (tensorSpace (tensorSpace U V) W) (tensorSpace U (tensorSpace V W)) :=
  let curry : LinMap (tensorSpace U V) (homSpace W (tensorSpace U (tensorSpace V W))) :=
    tensorLift
      { toFun := fun u v =>
          { toFun := fun w => tPure u (tPure v w)
            map_add := fun w₁ w₂ => by
              have h : tPure v (W.add w₁ w₂) = (tensorSpace V W).add (tPure v w₁) (tPure v w₂) :=
                Quot.sound (TensorRel.pure_add_right v w₁ w₂)
              rw [h]; exact Quot.sound (TensorRel.pure_add_right u (tPure v w₁) (tPure v w₂))
            map_smul := fun c w => by
              have h : tPure v (W.smul c w) = (tensorSpace V W).smul c (tPure v w) :=
                Quot.sound (TensorRel.pure_smul_right c v w)
              rw [h]; exact Quot.sound (TensorRel.pure_smul_right c u (tPure v w)) }
        map_add_left := fun u₁ u₂ v => by
          simp only [homSpace, LinMap.addMap, LinMap.mk.injEq]
          funext w; exact Quot.sound (TensorRel.pure_add_left u₁ u₂ (tPure v w))
        map_smul_left := fun c u v => by
          simp only [homSpace, LinMap.smulMap, LinMap.mk.injEq]
          funext w; exact Quot.sound (TensorRel.pure_smul_left c u (tPure v w))
        map_add_right := fun u v₁ v₂ => by
          simp only [homSpace, LinMap.addMap, LinMap.mk.injEq]
          funext w
          have h : tPure (V.add v₁ v₂) w = (tensorSpace V W).add (tPure v₁ w) (tPure v₂ w) :=
            Quot.sound (TensorRel.pure_add_left v₁ v₂ w)
          rw [h]; exact Quot.sound (TensorRel.pure_add_right u (tPure v₁ w) (tPure v₂ w))
        map_smul_right := fun c u v => by
          simp only [homSpace, LinMap.smulMap, LinMap.mk.injEq]
          funext w
          have h : tPure (V.smul c v) w = (tensorSpace V W).smul c (tPure v w) :=
            Quot.sound (TensorRel.pure_smul_left c v w)
          rw [h]; exact Quot.sound (TensorRel.pure_smul_right c u (tPure v w)) }
  tensorLift (uncurryLin curry)

/-- Componentwise tensor product of a bilinear multiplication:
`(a₁ ⊗ a₂) · (b₁ ⊗ b₂) = (a₁ b₁) ⊗ (a₂ b₂)`. -/
def tensorMul {K : Type} [Field K] {V : LinSpace K} (mul : BilinMap V V V) :
    BilinMap (tensorSpace V V) (tensorSpace V V) (tensorSpace V V) :=
  let step (a₁ a₂ : V.carrier) : LinMap (tensorSpace V V) (tensorSpace V V) :=
    tensorLift
      { toFun := fun b₁ b₂ => tPure (mul.toFun a₁ b₁) (mul.toFun a₂ b₂)
        map_add_left := fun x₁ x₂ y => by
          rw [mul.map_add_right]; exact Quot.sound (TensorRel.pure_add_left _ _ _)
        map_smul_left := fun c x y => by
          rw [mul.map_smul_right]; exact Quot.sound (TensorRel.pure_smul_left _ _ _)
        map_add_right := fun x y₁ y₂ => by
          rw [mul.map_add_right]; exact Quot.sound (TensorRel.pure_add_right _ _ _)
        map_smul_right := fun c x y => by
          rw [mul.map_smul_right]; exact Quot.sound (TensorRel.pure_smul_right _ _ _) }
  let curry : LinMap (tensorSpace V V) (homSpace (tensorSpace V V) (tensorSpace V V)) :=
    tensorLift
      { toFun := step
        map_add_left := fun x₁ x₂ a₂ => by
          simp only [step, tensorLift, homSpace, LinMap.addMap]; congr 1
          funext y
          refine Quot.inductionOn y fun e => ?_
          dsimp only
          induction e with
          | zero => exact ((tensorSpace V V).zero_add _).symm
          | pure b₁ b₂ =>
              change tPure (mul.toFun (V.add x₁ x₂) b₁) (mul.toFun a₂ b₂) = _
              rw [mul.map_add_left]; exact Quot.sound (TensorRel.pure_add_left _ _ _)
          | add u v ihu ihv =>
              dsimp only [evalTensorExpr]
              rw [ihu, ihv]
              let S := tensorSpace V V
              have h4 : ∀ p q r s : S.carrier, S.add (S.add p q) (S.add r s) = S.add (S.add p r) (S.add q s) :=
                fun p q r s => by rw [S.add_assoc, ← S.add_assoc q r s, S.add_comm q r, S.add_assoc r q s, ← S.add_assoc]
              exact h4 _ _ _ _
          | neg u ihu =>
              dsimp only [evalTensorExpr]
              rw [ihu]
              exact (LinMap.negMap (LinMap.id (tensorSpace V V))).map_add _ _
          | smul c u ihu =>
              dsimp only [evalTensorExpr]
              rw [ihu, (tensorSpace V V).smul_add]
        map_smul_left := fun c a₁ a₂ => by
          simp only [step, tensorLift, homSpace, LinMap.smulMap]; congr 1
          funext y
          refine Quot.inductionOn y fun e => ?_
          dsimp only
          induction e with
          | zero => exact ((LinMap.zeroMap (tensorSpace V V) (tensorSpace V V)).map_smul c (tensorSpace V V).zero)
          | pure b₁ b₂ =>
              change tPure (mul.toFun (V.smul c a₁) b₁) (mul.toFun a₂ b₂) = _
              rw [mul.map_smul_left]; exact Quot.sound (TensorRel.pure_smul_left _ _ _)
          | add u v ihu ihv =>
              dsimp only [evalTensorExpr]
              rw [ihu, ihv, ← (tensorSpace V V).smul_add]
          | neg u ihu =>
              dsimp only [evalTensorExpr]
              rw [ihu]
              exact (LinMap.negMap (LinMap.id (tensorSpace V V))).map_smul c _
          | smul d u ihu =>
              dsimp only [evalTensorExpr]
              rw [ihu, ← (tensorSpace V V).mul_smul, mul_comm d c, (tensorSpace V V).mul_smul]
        map_add_right := fun a₁ x₁ x₂ => by
          simp only [step, tensorLift, homSpace, LinMap.addMap]; congr 1
          funext y
          refine Quot.inductionOn y fun e => ?_
          dsimp only
          induction e with
          | zero => exact ((tensorSpace V V).zero_add _).symm
          | pure b₁ b₂ =>
              change tPure (mul.toFun a₁ b₁) (mul.toFun (V.add x₁ x₂) b₂) = _
              rw [mul.map_add_left]; exact Quot.sound (TensorRel.pure_add_right _ _ _)
          | add u v ihu ihv =>
              dsimp only [evalTensorExpr]
              rw [ihu, ihv]
              let S := tensorSpace V V
              have h4 : ∀ p q r s : S.carrier, S.add (S.add p q) (S.add r s) = S.add (S.add p r) (S.add q s) :=
                fun p q r s => by rw [S.add_assoc, ← S.add_assoc q r s, S.add_comm q r, S.add_assoc r q s, ← S.add_assoc]
              exact h4 _ _ _ _
          | neg u ihu =>
              dsimp only [evalTensorExpr]
              rw [ihu]
              exact (LinMap.negMap (LinMap.id (tensorSpace V V))).map_add _ _
          | smul c u ihu =>
              dsimp only [evalTensorExpr]
              rw [ihu, (tensorSpace V V).smul_add]
        map_smul_right := fun c a₁ a₂ => by
          simp only [step, tensorLift, homSpace, LinMap.smulMap]; congr 1
          funext y
          refine Quot.inductionOn y fun e => ?_
          dsimp only
          induction e with
          | zero => exact ((LinMap.zeroMap (tensorSpace V V) (tensorSpace V V)).map_smul c (tensorSpace V V).zero)
          | pure b₁ b₂ =>
              change tPure (mul.toFun a₁ b₁) (mul.toFun (V.smul c a₂) b₂) = _
              rw [mul.map_smul_left]; exact Quot.sound (TensorRel.pure_smul_right _ _ _)
          | add u v ihu ihv =>
              dsimp only [evalTensorExpr]
              rw [ihu, ihv, ← (tensorSpace V V).smul_add]
          | neg u ihu =>
              dsimp only [evalTensorExpr]
              rw [ihu]
              exact (LinMap.negMap (LinMap.id (tensorSpace V V))).map_smul c _
          | smul d u ihu =>
              dsimp only [evalTensorExpr]
              rw [ihu, ← (tensorSpace V V).mul_smul, mul_comm d c, (tensorSpace V V).mul_smul] }
  uncurryLin curry

/-! ## Section 2: Bialgebras and the Gerstenhaber-Schack Bicomplex -/

/-- An associative unital `K`-algebra (used for the universal property of `U(sl_2)`). -/
structure AssocAlg (K : Type) [Field K] where
  V : LinSpace K
  one : V.carrier
  mul : BilinMap V V V
  mul_assoc : ∀ a b c, mul.toFun (mul.toFun a b) c = mul.toFun a (mul.toFun b c)
  one_mul : ∀ a, mul.toFun one a = a
  mul_one : ∀ a, mul.toFun a one = a

/-- A `K`-bialgebra: an associative unital algebra with a coassociative algebra-homomorphism coproduct. -/
structure Bialgebra (K : Type) [Field K] extends AssocAlg K where
  comul : LinMap V (tensorSpace V V)
  coassoc : ∀ a,
    (tensorAssoc V V V).toFun
      ((tensorMap comul (LinMap.id V)).toFun (comul.toFun a)) =
    (tensorMap (LinMap.id V) comul).toFun (comul.toFun a)
  comul_one : comul.toFun one = tPure one one
  comul_mul : ∀ a b,
    comul.toFun (mul.toFun a b) =
      (tensorMul mul).toFun (comul.toFun a) (comul.toFun b)

/-- A bialgebra is cocommutative if `τ ∘ Δ = Δ`. -/
def IsCocommutative {K : Type} [Field K] (A : Bialgebra K) : Prop :=
  ∀ a, (tensorSwap A.V A.V).toFun (A.comul.toFun a) = A.comul.toFun a

/-- An element `x ∈ A` is primitive if `Δ(x) = x ⊗ 1 + 1 ⊗ x`. -/
def IsPrimitive {K : Type} [Field K] (A : Bialgebra K) (x : A.V.carrier) : Prop :=
  A.comul.toFun x = (tensorSpace A.V A.V).add (tPure x A.one) (tPure A.one x)

/-- Skew-symmetrization `w - τ(w)` in `V ⊗ V`. -/
def skewSymm {K : Type} [Field K] (V : LinSpace K) (w : (tensorSpace V V).carrier) :
    (tensorSpace V V).carrier :=
  (tensorSpace V V).sub w ((tensorSwap V V).toFun w)

/-- The canonical 4-fold middle-swap `(V ⊗ V) ⊗ (V ⊗ V) → (V ⊗ V) ⊗ (V ⊗ V)`
mapping `(a₁ ⊗ a₂) ⊗ (b₁ ⊗ b₂) ↦ (a₁ ⊗ b₁) ⊗ (a₂ ⊗ b₂)`. -/
def tensorMiddleSwap {K : Type} [Field K] (V : LinSpace K) :
    LinMap (tensorSpace (tensorSpace V V) (tensorSpace V V))
           (tensorSpace (tensorSpace V V) (tensorSpace V V)) :=
  let step (a₁ a₂ : V.carrier) :
      LinMap (tensorSpace V V) (tensorSpace (tensorSpace V V) (tensorSpace V V)) :=
    tensorLift
      { toFun := fun b₁ b₂ => tPure (tPure a₁ b₁) (tPure a₂ b₂)
        map_add_left := fun x₁ x₂ y => by
          have h : tPure a₁ (V.add x₁ x₂) = (tensorSpace V V).add (tPure a₁ x₁) (tPure a₁ x₂) :=
            Quot.sound (TensorRel.pure_add_right a₁ x₁ x₂)
          rw [h]; exact Quot.sound (TensorRel.pure_add_left _ _ _)
        map_smul_left := fun c x y => by
          have h : tPure a₁ (V.smul c x) = (tensorSpace V V).smul c (tPure a₁ x) :=
            Quot.sound (TensorRel.pure_smul_right c a₁ x)
          rw [h]; exact Quot.sound (TensorRel.pure_smul_left _ _ _)
        map_add_right := fun x y₁ y₂ => by
          have h : tPure a₂ (V.add y₁ y₂) = (tensorSpace V V).add (tPure a₂ y₁) (tPure a₂ y₂) :=
            Quot.sound (TensorRel.pure_add_right a₂ y₁ y₂)
          rw [h]; exact Quot.sound (TensorRel.pure_add_right _ _ _)
        map_smul_right := fun c x y => by
          have h : tPure a₂ (V.smul c y) = (tensorSpace V V).smul c (tPure a₂ y) :=
            Quot.sound (TensorRel.pure_smul_right c a₂ y)
          rw [h]; exact Quot.sound (TensorRel.pure_smul_right _ _ _) }
  let curry : LinMap (tensorSpace V V)
      (homSpace (tensorSpace V V) (tensorSpace (tensorSpace V V) (tensorSpace V V))) :=
    tensorLift
      { toFun := step
        map_add_left := fun x₁ x₂ a₂ => by
          simp only [step, tensorLift, homSpace, LinMap.addMap]; congr 1
          funext y
          refine Quot.inductionOn y fun e => ?_
          dsimp only
          induction e with
          | zero => exact ((tensorSpace (tensorSpace V V) (tensorSpace V V)).zero_add _).symm
          | pure b₁ b₂ =>
              change tPure (tPure (V.add x₁ x₂) b₁) (tPure a₂ b₂) = _
              have h : tPure (V.add x₁ x₂) b₁ = (tensorSpace V V).add (tPure x₁ b₁) (tPure x₂ b₁) :=
                Quot.sound (TensorRel.pure_add_left x₁ x₂ b₁)
              rw [h]; exact Quot.sound (TensorRel.pure_add_left _ _ _)
          | add u v ihu ihv =>
              let S := tensorSpace (tensorSpace V V) (tensorSpace V V)
              dsimp only [evalTensorExpr]
              rw [ihu, ihv]
              have h4 : ∀ p q r s : S.carrier, S.add (S.add p q) (S.add r s) = S.add (S.add p r) (S.add q s) :=
                fun p q r s => by rw [S.add_assoc, ← S.add_assoc q r s, S.add_comm q r, S.add_assoc r q s, ← S.add_assoc]
              exact h4 _ _ _ _
          | neg u ihu =>
              let S := tensorSpace (tensorSpace V V) (tensorSpace V V)
              dsimp only [evalTensorExpr]
              rw [ihu]; exact (LinMap.negMap (LinMap.id S)).map_add _ _
          | smul c u ihu =>
              let S := tensorSpace (tensorSpace V V) (tensorSpace V V)
              dsimp only [evalTensorExpr]
              rw [ihu, S.smul_add]
        map_smul_left := fun c a₁ a₂ => by
          simp only [step, tensorLift, homSpace, LinMap.smulMap]; congr 1
          funext y
          refine Quot.inductionOn y fun e => ?_
          dsimp only
          induction e with
          | zero =>
              let S := tensorSpace (tensorSpace V V) (tensorSpace V V)
              exact (LinMap.zeroMap S S).map_smul c S.zero
          | pure b₁ b₂ =>
              change tPure (tPure (V.smul c a₁) b₁) (tPure a₂ b₂) = _
              have h : tPure (V.smul c a₁) b₁ = (tensorSpace V V).smul c (tPure a₁ b₁) :=
                Quot.sound (TensorRel.pure_smul_left c a₁ b₁)
              rw [h]; exact Quot.sound (TensorRel.pure_smul_left _ _ _)
          | add u v ihu ihv =>
              let S := tensorSpace (tensorSpace V V) (tensorSpace V V)
              dsimp only [evalTensorExpr]
              rw [ihu, ihv, ← S.smul_add]
          | neg u ihu =>
              let S := tensorSpace (tensorSpace V V) (tensorSpace V V)
              dsimp only [evalTensorExpr]
              rw [ihu]; exact (LinMap.negMap (LinMap.id S)).map_smul c _
          | smul d u ihu =>
              let S := tensorSpace (tensorSpace V V) (tensorSpace V V)
              dsimp only [evalTensorExpr]
              rw [ihu, ← S.mul_smul, mul_comm d c, S.mul_smul]
        map_add_right := fun a₁ x₁ x₂ => by
          simp only [step, tensorLift, homSpace, LinMap.addMap]; congr 1
          funext y
          refine Quot.inductionOn y fun e => ?_
          dsimp only
          induction e with
          | zero => exact ((tensorSpace (tensorSpace V V) (tensorSpace V V)).zero_add _).symm
          | pure b₁ b₂ =>
              change tPure (tPure a₁ b₁) (tPure (V.add x₁ x₂) b₂) = _
              have h : tPure (V.add x₁ x₂) b₂ = (tensorSpace V V).add (tPure x₁ b₂) (tPure x₂ b₂) :=
                Quot.sound (TensorRel.pure_add_left x₁ x₂ b₂)
              rw [h]; exact Quot.sound (TensorRel.pure_add_right _ _ _)
          | add u v ihu ihv =>
              let S := tensorSpace (tensorSpace V V) (tensorSpace V V)
              dsimp only [evalTensorExpr]
              rw [ihu, ihv]
              have h4 : ∀ p q r s : S.carrier, S.add (S.add p q) (S.add r s) = S.add (S.add p r) (S.add q s) :=
                fun p q r s => by rw [S.add_assoc, ← S.add_assoc q r s, S.add_comm q r, S.add_assoc r q s, ← S.add_assoc]
              exact h4 _ _ _ _
          | neg u ihu =>
              let S := tensorSpace (tensorSpace V V) (tensorSpace V V)
              dsimp only [evalTensorExpr]
              rw [ihu]; exact (LinMap.negMap (LinMap.id S)).map_add _ _
          | smul c u ihu =>
              let S := tensorSpace (tensorSpace V V) (tensorSpace V V)
              dsimp only [evalTensorExpr]
              rw [ihu, S.smul_add]
        map_smul_right := fun c a₁ a₂ => by
          simp only [step, tensorLift, homSpace, LinMap.smulMap]; congr 1
          funext y
          refine Quot.inductionOn y fun e => ?_
          dsimp only
          induction e with
          | zero =>
              let S := tensorSpace (tensorSpace V V) (tensorSpace V V)
              exact (LinMap.zeroMap S S).map_smul c S.zero
          | pure b₁ b₂ =>
              change tPure (tPure a₁ b₁) (tPure (V.smul c a₂) b₂) = _
              have h : tPure (V.smul c a₂) b₂ = (tensorSpace V V).smul c (tPure a₂ b₂) :=
                Quot.sound (TensorRel.pure_smul_left c a₂ b₂)
              rw [h]; exact Quot.sound (TensorRel.pure_smul_right _ _ _)
          | add u v ihu ihv =>
              let S := tensorSpace (tensorSpace V V) (tensorSpace V V)
              dsimp only [evalTensorExpr]
              rw [ihu, ihv, ← S.smul_add]
          | neg u ihu =>
              let S := tensorSpace (tensorSpace V V) (tensorSpace V V)
              dsimp only [evalTensorExpr]
              rw [ihu]; exact (LinMap.negMap (LinMap.id S)).map_smul c _
          | smul d u ihu =>
              let S := tensorSpace (tensorSpace V V) (tensorSpace V V)
              dsimp only [evalTensorExpr]
              rw [ihu, ← S.mul_smul, mul_comm d c, S.mul_smul] }
  tensorLift (uncurryLin curry)

/-- Induced coproduct `Δ_{A⊗A} : A⊗A → (A⊗A)⊗(A⊗A)`. -/
def comul2 {K : Type} [Field K] (A : Bialgebra K) :
    LinMap (tensorSpace A.V A.V) (tensorSpace (tensorSpace A.V A.V) (tensorSpace A.V A.V)) :=
  LinMap.comp (tensorMiddleSwap A.V) (tensorMap A.comul A.comul)

/-- Horizontal (Hochschild) differential `d_h^{1,1} : C^{1,1}(A) → C^{2,1}(A)`,
`(d_h f)(a ⊗ b) = a f(b) - f(ab) + f(a) b`. -/
def gsDh11 {K : Type} [Field K] (A : Bialgebra K)
    (f : LinMap A.V A.V) : LinMap (tensorSpace A.V A.V) A.V :=
  tensorLift
    { toFun := fun a b =>
        A.V.add (A.V.sub (A.mul.toFun a (f.toFun b)) (f.toFun (A.mul.toFun a b)))
          (A.mul.toFun (f.toFun a) b)
      map_add_left := fun a₁ a₂ b => by
        rw [A.mul.map_add_left, A.mul.map_add_left, f.map_add, f.map_add, A.mul.map_add_left]
        have hneg : ∀ x y, A.V.neg (A.V.add x y) = A.V.add (A.V.neg x) (A.V.neg y) := (LinMap.negMap (LinMap.id A.V)).map_add
        have h4 : ∀ p q r s : A.V.carrier,
            A.V.add (A.V.add p q) (A.V.add r s) = A.V.add (A.V.add p r) (A.V.add q s) := fun p q r s => by
          rw [A.V.add_assoc, ← A.V.add_assoc q r s, A.V.add_comm q r, A.V.add_assoc r q s, ← A.V.add_assoc]
        simp only [LinSpace.sub]
        rw [hneg, h4 (A.mul.toFun a₁ (f.toFun b)) (A.mul.toFun a₂ (f.toFun b)), h4]
      map_smul_left := fun c a b => by
        rw [A.mul.map_smul_left, A.mul.map_smul_left, f.map_smul, f.map_smul, A.mul.map_smul_left]
        have hneg : ∀ x, A.V.neg (A.V.smul c x) = A.V.smul c (A.V.neg x) := (LinMap.negMap (LinMap.id A.V)).map_smul c
        simp only [LinSpace.sub]
        rw [hneg, ← A.V.smul_add, ← A.V.smul_add]
      map_add_right := fun a b₁ b₂ => by
        rw [f.map_add, A.mul.map_add_right, A.mul.map_add_right, f.map_add, A.mul.map_add_right]
        have hneg : ∀ x y, A.V.neg (A.V.add x y) = A.V.add (A.V.neg x) (A.V.neg y) := (LinMap.negMap (LinMap.id A.V)).map_add
        have h4 : ∀ p q r s : A.V.carrier,
            A.V.add (A.V.add p q) (A.V.add r s) = A.V.add (A.V.add p r) (A.V.add q s) := fun p q r s => by
          rw [A.V.add_assoc, ← A.V.add_assoc q r s, A.V.add_comm q r, A.V.add_assoc r q s, ← A.V.add_assoc]
        simp only [LinSpace.sub]
        rw [hneg, h4 (A.mul.toFun a (f.toFun b₁)) (A.mul.toFun a (f.toFun b₂)), h4]
      map_smul_right := fun c a b => by
        rw [f.map_smul, A.mul.map_smul_right, A.mul.map_smul_right, f.map_smul, A.mul.map_smul_right]
        have hneg : ∀ x, A.V.neg (A.V.smul c x) = A.V.smul c (A.V.neg x) := (LinMap.negMap (LinMap.id A.V)).map_smul c
        simp only [LinSpace.sub]
        rw [hneg, ← A.V.smul_add, ← A.V.smul_add] }

/-- Horizontal (Hochschild) differential `d_h^{2,1} : C^{2,1}(A) → C^{3,1}(A)` evaluated on `(a, b, c)`:
`a g(b ⊗ c) - g(ab ⊗ c) + g(a ⊗ bc) - g(a ⊗ b) c`. -/
def gsDh21 {K : Type} [Field K] (A : Bialgebra K)
    (g : LinMap (tensorSpace A.V A.V) A.V) (a b c : A.V.carrier) : A.V.carrier :=
  A.V.sub
    (A.V.add
      (A.V.sub (A.mul.toFun a (g.toFun (tPure b c))) (g.toFun (tPure (A.mul.toFun a b) c)))
      (g.toFun (tPure a (A.mul.toFun b c))))
    (A.mul.toFun (g.toFun (tPure a b)) c)

/-- Horizontal (Hochschild) differential `d_h^{1,2} : C^{1,2}(A) → C^{2,2}(A)` evaluated on `(a, b)`:
`Δ(a) · h(b) - h(ab) + h(a) · Δ(b)`. -/
def gsDh12 {K : Type} [Field K] (A : Bialgebra K)
    (h : LinMap A.V (tensorSpace A.V A.V)) (a b : A.V.carrier) : (tensorSpace A.V A.V).carrier :=
  let S := tensorSpace A.V A.V
  let m2 := tensorMul A.mul
  S.add (S.sub (m2.toFun (A.comul.toFun a) (h.toFun b)) (h.toFun (A.mul.toFun a b)))
    (m2.toFun (h.toFun a) (A.comul.toFun b))

/-- Vertical (Cartier) differential `d_v^{1,1} : C^{1,1}(A) → C^{1,2}(A)`,
`(d_v f)(a) = (id ⊗ f)(Δ a) - Δ(f(a)) + (f ⊗ id)(Δ a)`. -/
def gsDv11 {K : Type} [Field K] (A : Bialgebra K)
    (f : LinMap A.V A.V) : LinMap A.V (tensorSpace A.V A.V) :=
  LinMap.addMap
    (LinMap.addMap
      (LinMap.comp (tensorMap (LinMap.id A.V) f) A.comul)
      (LinMap.negMap (LinMap.comp A.comul f)))
    (LinMap.comp (tensorMap f (LinMap.id A.V)) A.comul)

/-- Vertical (Cartier) differential `d_v^{2,1} : C^{2,1}(A) → C^{2,2}(A)` evaluated on `(a, b)`:
`(m ⊗ g)(Δ_{A⊗A}(a ⊗ b)) - Δ(g(a ⊗ b)) + (g ⊗ m)(Δ_{A⊗A}(a ⊗ b))`. -/
def gsDv21 {K : Type} [Field K] (A : Bialgebra K)
    (g : LinMap (tensorSpace A.V A.V) A.V) (a b : A.V.carrier) : (tensorSpace A.V A.V).carrier :=
  let S := tensorSpace A.V A.V
  let mLin := tensorLift A.mul
  let dab := (comul2 A).toFun (tPure a b)
  S.add
    (S.sub ((tensorMap mLin g).toFun dab) (A.comul.toFun (g.toFun (tPure a b))))
    ((tensorMap g mLin).toFun dab)

/-- Vertical (Cartier) differential `d_v^{1,2} : C^{1,2}(A) → C^{1,3}(A)` evaluated on `a`:
`(id ⊗ h)(Δ a) - α((Δ ⊗ id)(h(a))) + (id ⊗ Δ)(h(a)) - α((h ⊗ id)(Δ a))`. -/
def gsDv12 {K : Type} [Field K] (A : Bialgebra K)
    (h : LinMap A.V (tensorSpace A.V A.V)) (a : A.V.carrier) :
    (tensorSpace A.V (tensorSpace A.V A.V)).carrier :=
  let T := tensorSpace A.V (tensorSpace A.V A.V)
  let α := tensorAssoc A.V A.V A.V
  T.sub
    (T.add
      (T.sub ((tensorMap (LinMap.id A.V) h).toFun (A.comul.toFun a))
             (α.toFun ((tensorMap A.comul (LinMap.id A.V)).toFun (h.toFun a))))
      ((tensorMap (LinMap.id A.V) A.comul).toFun (h.toFun a)))
    (α.toFun ((tensorMap h (LinMap.id A.V)).toFun (A.comul.toFun a)))

/-- A pair `(m₁, Δ₁) ∈ C^{2,1}(A) ⊕ C^{1,2}(A)` is a Gerstenhaber-Schack 2-cocycle. -/
def IsGS2Cocycle {K : Type} [Field K] (A : Bialgebra K)
    (m₁ : LinMap (tensorSpace A.V A.V) A.V)
    (Δ₁ : LinMap A.V (tensorSpace A.V A.V)) : Prop :=
  (∀ a b c, gsDh21 A m₁ a b c = A.V.zero) ∧
  (∀ a, gsDv12 A Δ₁ a = (tensorSpace A.V (tensorSpace A.V A.V)).zero) ∧
  (∀ a b, (tensorSpace A.V A.V).add (gsDv21 A m₁ a b) (gsDh12 A Δ₁ a b) =
    (tensorSpace A.V A.V).zero)

/-- A pair `(m₁, Δ₁)` is a Gerstenhaber-Schack 2-coboundary `D(f) = (d_h f, -d_v f)`. -/
def IsGS2Coboundary {K : Type} [Field K] (A : Bialgebra K)
    (m₁ : LinMap (tensorSpace A.V A.V) A.V)
    (Δ₁ : LinMap A.V (tensorSpace A.V A.V)) : Prop :=
  ∃ f : LinMap A.V A.V,
    (∀ a b, m₁.toFun (tPure a b) = (gsDh11 A f).toFun (tPure a b)) ∧
    (∀ a, Δ₁.toFun a = (tensorSpace A.V A.V).neg ((gsDv11 A f).toFun a))

/-- First-order bialgebra deformation equations over `K[ħ]/(ħ²)`:
associativity, coassociativity, and bialgebra compatibility at order `ħ`. -/
def IsFirstOrderDeform {K : Type} [Field K] (A : Bialgebra K)
    (m₁ : LinMap (tensorSpace A.V A.V) A.V)
    (Δ₁ : LinMap A.V (tensorSpace A.V A.V)) : Prop :=
  (∀ a b c,
    A.V.add (m₁.toFun (tPure (A.mul.toFun a b) c)) (A.mul.toFun (m₁.toFun (tPure a b)) c) =
    A.V.add (m₁.toFun (tPure a (A.mul.toFun b c))) (A.mul.toFun a (m₁.toFun (tPure b c)))) ∧
  (∀ a,
    let T := tensorSpace A.V (tensorSpace A.V A.V)
    let α := tensorAssoc A.V A.V A.V
    T.add (α.toFun ((tensorMap Δ₁ (LinMap.id A.V)).toFun (A.comul.toFun a)))
          (α.toFun ((tensorMap A.comul (LinMap.id A.V)).toFun (Δ₁.toFun a))) =
    T.add ((tensorMap (LinMap.id A.V) Δ₁).toFun (A.comul.toFun a))
          ((tensorMap (LinMap.id A.V) A.comul).toFun (Δ₁.toFun a))) ∧
  (∀ a b,
    let S := tensorSpace A.V A.V
    let m2 := tensorMul A.mul
    let mLin := tensorLift A.mul
    let dab := (comul2 A).toFun (tPure a b)
    S.add (A.comul.toFun (m₁.toFun (tPure a b))) (Δ₁.toFun (A.mul.toFun a b)) =
    S.add
      (S.add ((tensorMap mLin m₁).toFun dab) ((tensorMap m₁ mLin).toFun dab))
      (S.add (m2.toFun (A.comul.toFun a) (Δ₁.toFun b))
             (m2.toFun (Δ₁.toFun a) (A.comul.toFun b))))

/-- Coboundary coproduct deformation `Δ_r(a) = Δ(a) · r - r · Δ(a)` for `r ∈ A ⊗ A`. -/
def rMatrixDelta {K : Type} [Field K] (A : Bialgebra K)
    (r : (tensorSpace A.V A.V).carrier) : LinMap A.V (tensorSpace A.V A.V) where
  toFun := fun a =>
    (tensorSpace A.V A.V).sub
      ((tensorMul A.mul).toFun (A.comul.toFun a) r)
      ((tensorMul A.mul).toFun r (A.comul.toFun a))
  map_add := fun x y => by
    let S := tensorSpace A.V A.V
    rw [A.comul.map_add, (tensorMul A.mul).map_add_left, (tensorMul A.mul).map_add_right]
    have hneg : ∀ p q, S.neg (S.add p q) = S.add (S.neg p) (S.neg q) := (LinMap.negMap (LinMap.id S)).map_add
    simp only [LinSpace.sub]
    rw [hneg, S.add_assoc, ← S.add_assoc ((tensorMul A.mul).toFun (A.comul.toFun y) r),
      S.add_comm ((tensorMul A.mul).toFun (A.comul.toFun y) r),
      S.add_assoc (S.neg ((tensorMul A.mul).toFun r (A.comul.toFun x))), ← S.add_assoc]
  map_smul := fun c x => by
    let S := tensorSpace A.V A.V
    rw [A.comul.map_smul, (tensorMul A.mul).map_smul_left, (tensorMul A.mul).map_smul_right]
    have hneg : ∀ p, S.neg (S.smul c p) = S.smul c (S.neg p) := (LinMap.negMap (LinMap.id S)).map_smul c
    simp only [LinSpace.sub]
    rw [hneg, ← S.smul_add]

/-! ## Section 3: The Simple Lie Algebra `sl_2(K)`, Chevalley-Eilenberg Cohomology, and `U(sl_2)` -/

/-- Underlying vector space `K^3` for `sl_2(K)` with basis `0 ↦ E`, `1 ↦ H`, `2 ↦ F`. -/
def sl2Space (K : Type) [Field K] : LinSpace K where
  carrier := Fin 3 → K
  zero := fun _ => 0
  add := fun u v i => u i + v i
  neg := fun u i => -u i
  smul := fun c u i => c * u i
  add_assoc := fun _ _ _ => funext fun _ => add_assoc _ _ _
  add_comm := fun _ _ => funext fun _ => add_comm _ _
  zero_add := fun _ => funext fun _ => zero_add _
  add_left_neg := fun _ => funext fun _ => neg_add_cancel _
  smul_add := fun _ _ _ => funext fun _ => mul_add _ _ _
  add_smul := fun _ _ _ => funext fun _ => add_mul _ _ _
  mul_smul := fun _ _ _ => funext fun _ => mul_assoc _ _ _
  one_smul := fun _ => funext fun _ => one_mul _

/-- Basis vectors `E, H, F` of `sl_2(K)`. -/
def sl2E (K : Type) [Field K] : Fin 3 → K := fun i => if i.1 = 0 then 1 else 0
def sl2H (K : Type) [Field K] : Fin 3 → K := fun i => if i.1 = 1 then 1 else 0
def sl2F (K : Type) [Field K] : Fin 3 → K := fun i => if i.1 = 2 then 1 else 0

/-- The Lie bracket `[x, y]` on `sl_2(K)`: `[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = H`. -/
def sl2Bracket {K : Type} [Field K] (x y : Fin 3 → K) : Fin 3 → K := fun i =>
  match i.1 with
  | 0 => ((2 : Nat) : K) * (x 1 * y 0 - x 0 * y 1)
  | 1 => x 0 * y 2 - x 2 * y 0
  | _ => ((2 : Nat) : K) * (x 2 * y 1 - x 1 * y 2)

/-- Exterior square `Λ²(sl_2)` represented in the basis `0 ↦ E∧H`, `1 ↦ E∧F`, `2 ↦ H∧F`. -/
def adLambda2 {K : Type} [Field K] (x : Fin 3 → K) (r : Fin 3 → K) : Fin 3 → K := fun i =>
  match i.1 with
  | 0 => ((2 : Nat) : K) * x 1 * r 0 + x 0 * r 1
  | 1 => ((2 : Nat) : K) * x 2 * r 0 - ((2 : Nat) : K) * x 0 * r 2
  | _ => -x 2 * r 1 - ((2 : Nat) : K) * x 1 * r 2

/-- A Lie 1-cocycle `δ : sl_2 → Λ²(sl_2)` (i.e. a Lie bialgebra cobracket on `sl_2`). -/
def IsSl2BialgCocycle {K : Type} [Field K] (δ : (Fin 3 → K) → (Fin 3 → K)) : Prop :=
  (∀ x y, δ (fun i => x i + y i) = fun i => δ x i + δ y i) ∧
  (∀ c x, δ (fun i => c * x i) = fun i => c * δ x i) ∧
  (∀ x y, δ (sl2Bracket x y) = fun i => adLambda2 x (δ y) i - adLambda2 y (δ x) i)

/-- A Chevalley-Eilenberg 2-cocycle `μ : sl_2 × sl_2 → sl_2`. -/
def IsSl2CE2Cocycle {K : Type} [Field K] (μ : (Fin 3 → K) → (Fin 3 → K) → (Fin 3 → K)) : Prop :=
  (∀ x y, μ x y = fun i => -μ y x i) ∧
  (∀ x₁ x₂ y, μ (fun i => x₁ i + x₂ i) y = fun i => μ x₁ y i + μ x₂ y i) ∧
  (∀ c x y, μ (fun i => c * x i) y = fun i => c * μ x y i) ∧
  (∀ x y z i,
    sl2Bracket x (μ y z) i - sl2Bracket y (μ x z) i + sl2Bracket z (μ x y) i -
    μ (sl2Bracket x y) z i + μ (sl2Bracket x z) y i - μ (sl2Bracket y z) x i = 0)

/-- The Cartan 3-tensor `Ω = E ∧ H ∧ F ∈ sl_2^{⊗ 3}` represented as a 3-tensor `Fin 3 → Fin 3 → Fin 3 → K`. -/
def cartan3Tensor (K : Type) [Field K] : Fin 3 → Fin 3 → Fin 3 → K := fun i j k =>
  match i.1, j.1, k.1 with
  | 0, 1, 2 => 1
  | 0, 2, 1 => -1
  | 1, 2, 0 => 1
  | 1, 0, 2 => -1
  | 2, 0, 1 => 1
  | 2, 1, 0 => -1
  | _, _, _ => 0

/-- Adjoint action of `sl_2(K)` on 3-tensors `sl_2^{⊗ 3}`. -/
def adTensor3 {K : Type} [Field K] (x : Fin 3 → K)
    (T : Fin 3 → Fin 3 → Fin 3 → K) : Fin 3 → Fin 3 → Fin 3 → K :=
  fun i j k =>
    let basis (m : Fin 3) : Fin 3 → K := fun n => if n = m then 1 else 0
    (sl2Bracket x (basis 0) i * T 0 j k + sl2Bracket x (basis 1) i * T 1 j k +
     sl2Bracket x (basis 2) i * T 2 j k) +
    (sl2Bracket x (basis 0) j * T i 0 k + sl2Bracket x (basis 1) j * T i 1 k +
     sl2Bracket x (basis 2) j * T i 2 k) +
    (sl2Bracket x (basis 0) k * T i j 0 + sl2Bracket x (basis 1) k * T i j 1 +
     sl2Bracket x (basis 2) k * T i j 2)

/-- Skew-symmetry of a 3-tensor in `Λ³(sl_2) ⊂ sl_2^{⊗ 3}`. -/
def IsAlternating3 {K : Type} [Field K] (T : Fin 3 → Fin 3 → Fin 3 → K) : Prop :=
  (∀ i j k, T j i k = -T i j k) ∧ (∀ i j k, T i k j = -T i j k)

/-- Classical Yang-Baxter expression `[r₁₂, r₁₃] + [r₁₂, r₂₃] + [r₁₃, r₂₃] ∈ sl_2^{⊗ 3}`
for a bivector `r : Fin 3 → Fin 3 → K`. -/
def cybTensor {K : Type} [Field K] (r : Fin 3 → Fin 3 → K) : Fin 3 → Fin 3 → Fin 3 → K :=
  let basis (m : Fin 3) : Fin 3 → K := fun n => if n = m then 1 else 0
  let sum3 (f : Fin 3 → K) : K := f 0 + f 1 + f 2
  fun i j k =>
    sum3 (fun a => sum3 (fun b => r a j * r b k * sl2Bracket (basis a) (basis b) i)) +
    sum3 (fun a => sum3 (fun b => r i a * r b k * sl2Bracket (basis a) (basis b) j)) +
    sum3 (fun a => sum3 (fun b => r i a * r j b * sl2Bracket (basis a) (basis b) k))

/-- Standard Drinfeld-Jimbo classical `r`-matrix `r_std = E ⊗ F - F ⊗ E` as a 2-tensor. -/
def rStdTensor (K : Type) [Field K] : Fin 3 → Fin 3 → K := fun i j =>
  match i.1, j.1 with
  | 0, 2 => 1
  | 2, 0 => -1
  | _, _ => 0

/-- Characterization of the universal enveloping bialgebra `U(sl_2)` via its universal property. -/
def IsUniversalEnvelopingSl2 {K : Type} [Field K]
    (U : Bialgebra K) (ι : LinMap (sl2Space K) U.V) : Prop :=
  IsCocommutative U ∧
  (∀ x, IsPrimitive U (ι.toFun x)) ∧
  (∀ x y, U.V.sub (U.mul.toFun (ι.toFun x) (ι.toFun y))
                  (U.mul.toFun (ι.toFun y) (ι.toFun x)) =
          ι.toFun (sl2Bracket x y)) ∧
  (∀ (B : AssocAlg K) (φ : LinMap (sl2Space K) B.V),
    (∀ x y, B.V.sub (B.mul.toFun (φ.toFun x) (φ.toFun y))
                    (B.mul.toFun (φ.toFun y) (φ.toFun x)) =
            φ.toFun (sl2Bracket x y)) →
    ∃ ψ : LinMap U.V B.V,
      ψ.toFun U.one = B.one ∧
      (∀ a b, ψ.toFun (U.mul.toFun a b) = B.mul.toFun (ψ.toFun a) (ψ.toFun b)) ∧
      (∀ x, ψ.toFun (ι.toFun x) = φ.toFun x))

/-! ## Main Theorem (`mo-447275`) -/

/--
**Main Theorem (`mo-447275`: Quantum groups as bialgebra cohomology classes).**
Over any field `K` of characteristic zero:

1. **Gerstenhaber-Schack Bicomplex & First-Order Deformations**: For every
   `K`-bialgebra `A`, the differentials satisfy `d_h^2 = 0`, `d_v^2 = 0`, and
   `d_v ∘ d_h = d_h ∘ d_v` (so every 2-coboundary `D(f) = (d_h f, -d_v f)` is a
   2-cocycle), and `(m₁, Δ₁)` is a Gerstenhaber-Schack 2-cocycle if and only if
   `(m + ħ m₁, Δ + ħ Δ₁)` satisfies the first-order bialgebra deformation equations.
2. **Coboundary `r`-Matrix Cocycles & Gauge Invariance**: For every cocommutative
   `K`-bialgebra `A`:
   (a) Every 2-coboundary `(d_h f, -d_v f)` has vanishing primitive skew-symmetrization
       `skewSymm((-d_v f)(x)) = 0` for all primitive `x ∈ P(A)`.
   (b) For every pair of primitives `x, y ∈ P(A)`, the bivector `r = x ⊗ y - y ⊗ x`
       induces a genuine Gerstenhaber-Schack 2-cocycle `(0, Δ_r)` in `Z²_{bi}(A)`.
3. **Cohomology of `sl_2(K)`**:
   (a) *Whitehead's First Lemma*: Every Lie bialgebra 1-cocycle `δ : sl_2 → Λ²(sl_2)`
       is uniquely coboundary `δ(x) = ad_x(r)` for a unique `r ∈ Λ²(sl_2)`.
   (b) *Whitehead's Second Lemma*: Every Chevalley-Eilenberg 2-cocycle
       `μ : Λ²(sl_2) → sl_2` is a coboundary `μ(x, y) = [x, f(y)] - [y, f(x)] - f([x, y])`.
   (c) *Cartan 3-Tensor*: The invariant space `(Λ³ sl_2)^{sl_2}` is 1-dimensional,
       spanned by `Ω = E ∧ H ∧ F`, and the classical Yang-Baxter tensor of the
       standard `r`-matrix `r_std = E ⊗ F - F ⊗ E` satisfies `CYB(r_std) = -Ω ≠ 0`.
4. **Universal Enveloping Bialgebra `U(sl_2)` and the Generating Class `[U_q(sl_2)]`**:
   There exists a universal enveloping bialgebra `(U, ι)` of `sl_2(K)` satisfying
   `IsUniversalEnvelopingSl2 U ι`; and for EVERY such `(U, ι)`, setting
   `r_U = ι(E) ⊗ ι(F) - ι(F) ⊗ ι(E)` and `Δ_std = (-1/2) · Δ_{r_U}`, the pair
   `(0, Δ_std)` is a **nontrivial** Gerstenhaber-Schack 2-cocycle (`IsGS2Cocycle`
   and `¬ IsGS2Coboundary`) whose primitive skew-symmetrization matches the exact
   first-order Drinfeld-Jimbo quantum group cobracket on `E, H, F`.
-/
theorem main : ∀ {K : Type} [Field K], CharZeroK K →
    -- Part 1: Gerstenhaber-Schack bicomplex identities & deformation classification
    (∀ (A : Bialgebra K),
      (∀ (f : LinMap A.V A.V),
        (∀ a b c, gsDh21 A (gsDh11 A f) a b c = A.V.zero) ∧
        (∀ a, gsDv12 A (gsDv11 A f) a = (tensorSpace A.V (tensorSpace A.V A.V)).zero) ∧
        (∀ a b, gsDv21 A (gsDh11 A f) a b = gsDh12 A (gsDv11 A f) a b) ∧
        IsGS2Cocycle A (gsDh11 A f) (LinMap.negMap (gsDv11 A f))) ∧
      (∀ (m₁ : LinMap (tensorSpace A.V A.V) A.V) (Δ₁ : LinMap A.V (tensorSpace A.V A.V)),
        IsGS2Cocycle A m₁ Δ₁ ↔ IsFirstOrderDeform A m₁ Δ₁)) ∧
    -- Part 2: Gauge invariance on primitives & universal r-matrix 2-cocycles
    (∀ (A : Bialgebra K), IsCocommutative A →
      (∀ (f : LinMap A.V A.V) (x : A.V.carrier), IsPrimitive A x →
        skewSymm A.V ((LinMap.negMap (gsDv11 A f)).toFun x) = (tensorSpace A.V A.V).zero) ∧
      (∀ (x y : A.V.carrier), IsPrimitive A x → IsPrimitive A y →
        let r := (tensorSpace A.V A.V).sub (tPure x y) (tPure y x)
        IsGS2Cocycle A (LinMap.zeroMap (tensorSpace A.V A.V) A.V) (rMatrixDelta A r))) ∧
    -- Part 3: Exact Whitehead cohomology of sl_2(K) and Cartan 3-tensor CYB obstruction
    ((∀ δ, IsSl2BialgCocycle (K := K) δ →
        ∃ r : Fin 3 → K, (∀ x, δ x = adLambda2 x r) ∧
          (∀ r', (∀ x, δ x = adLambda2 x r') → r' = r)) ∧
     (∀ μ, IsSl2CE2Cocycle (K := K) μ →
        ∃ f : (Fin 3 → K) → (Fin 3 → K),
          (∀ x y, f (fun i => x i + y i) = fun i => f x i + f y i) ∧
          (∀ c x, f (fun i => c * x i) = fun i => c * f x i) ∧
          (∀ x y i, μ x y i =
            sl2Bracket x (f y) i - sl2Bracket y (f x) i - f (sl2Bracket x y) i)) ∧
     (IsAlternating3 (cartan3Tensor K) ∧
      (∀ x i j k, adTensor3 x (cartan3Tensor K) i j k = 0) ∧
      (∀ T : Fin 3 → Fin 3 → Fin 3 → K,
        IsAlternating3 T → (∀ x i j k, adTensor3 x T i j k = 0) →
        ∃ c : K, ∀ i j k, T i j k = c * cartan3Tensor K i j k) ∧
      (∀ i j k, cybTensor (rStdTensor K) i j k = -cartan3Tensor K i j k) ∧
      cartan3Tensor K 0 1 2 ≠ 0)) ∧
    -- Part 4: Existence of U(sl_2) and nontriviality of the quantum group class [U_q(sl_2)]
    ((∃ (U : Bialgebra K) (ι : LinMap (sl2Space K) U.V), IsUniversalEnvelopingSl2 U ι) ∧
     (∀ (U : Bialgebra K) (ι : LinMap (sl2Space K) U.V), IsUniversalEnvelopingSl2 U ι →
        let eU := ι.toFun (sl2E K)
        let hU := ι.toFun (sl2H K)
        let fU := ι.toFun (sl2F K)
        let rU := (tensorSpace U.V U.V).sub (tPure eU fU) (tPure fU eU)
        let Δ_std := LinMap.smulMap (-(((2 : Nat) : K)⁻¹)) (rMatrixDelta U rU)
        let m₀ := LinMap.zeroMap (tensorSpace U.V U.V) U.V
        IsGS2Cocycle U m₀ Δ_std ∧
        ¬ IsGS2Coboundary U m₀ Δ_std ∧
        skewSymm U.V (Δ_std.toFun eU) = (tensorSpace U.V U.V).sub (tPure hU eU) (tPure eU hU) ∧
        skewSymm U.V (Δ_std.toFun fU) = (tensorSpace U.V U.V).sub (tPure hU fU) (tPure fU hU) ∧
        skewSymm U.V (Δ_std.toFun hU) = (tensorSpace U.V U.V).zero)) := by
  sorry

end OMA.S_mo_447275
