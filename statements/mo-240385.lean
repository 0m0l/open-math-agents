import Mathlib

/-!
# Is the bar resolution of complexes dg-functorial?

Source: https://mathoverflow.net/questions/240385
Credit: @Andyi955

Let `k` be a commutative ring and `A` a small dg-category over `k` (taking `A` to be the
one-object dg-category with endomorphism complex `k` concentrated in degree `0` recovers
the dg-category of cochain complexes of `k`-modules). For any right `A`-dg-module `M`,
Keller's bar resolution `B(M)` is the sum-total complex with bar-degree-`p` component at
an object `X` given by

  `⨁_{A_0, ..., A_p} M(A_p) ⊗_k A(A_{p-1}, A_p)[1] ⊗_k ... ⊗_k A(A_0, A_1)[1] ⊗_k A(X, A_0)`,

equipped with the total differential `d_int + d_bar` and the augmentation `η_M : B(M) → M`
sending `m ⊗ a_0 ↦ m · a_0` in bar degree `0` and `0` in bar degree `p > 0`.

MathOverflow #240385 asks whether `B(-)` defines a dg-functor on the dg-category of
complexes (and more generally right `A`-dg-modules) and whether the augmentations
`B(M) → M` define a natural transformation of dg-functors.
-/

namespace OMA.S_mo_240385

open scoped TensorProduct

/-- A bundled `k`-module, used to define the recursive bar tensor layers without mutual recursion. -/
structure KMod (k : Type) [CommRing k] where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module k carrier

instance {k : Type} [CommRing k] (M : KMod k) : AddCommGroup M.carrier := M.addCommGroup
instance {k : Type} [CommRing k] (M : KMod k) : Module k M.carrier := M.module

/-- A `ℤ`-graded cochain complex of `k`-modules, given by a `k`-module with an internal
`ℤ`-grading and a degree `+1` `k`-linear differential `d` satisfying `d ∘ d = 0`. -/
structure Cochain (k : Type) [CommRing k] where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module k carrier
  grade : ℤ → Submodule k carrier
  decomp : DirectSum.Decomposition grade
  d : carrier →ₗ[k] carrier
  d_grade : ∀ n x, x ∈ grade n → d x ∈ grade (n + 1)
  d_comp_d : ∀ x, d (d x) = 0

instance {k : Type} [CommRing k] (V : Cochain k) : AddCommGroup V.carrier := V.addCommGroup
instance {k : Type} [CommRing k] (V : Cochain k) : Module k V.carrier := V.module
instance {k : Type} [CommRing k] (V : Cochain k) : DirectSum.Decomposition V.grade := V.decomp

/-- The grading parity involution on a cochain complex, sending a homogeneous element of
degree `n` to `(-1)^n` times itself. -/
noncomputable def Cochain.parity {k : Type} [CommRing k] (V : Cochain k) :
    V.carrier →ₗ[k] V.carrier :=
  (DirectSum.toModule k ℤ V.carrier fun n =>
    (Int.negOnePow n : ℤ) • (V.grade n).subtype).comp
    (DirectSum.decomposeLinearEquiv V.grade).toLinearMap

/-- A `k`-linear map between two `ℤ`-graded differential `k`-modules is a quasi-isomorphism
if it has degree `0`, commutes with differentials, and induces a bijection on cohomology
`H^n = Z^n / B^n` for every `n : ℤ`. -/
def IsQuasiIso {k : Type} [CommRing k]
    {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (gV : ℤ → Submodule k V) (dV : V →ₗ[k] V)
    (gW : ℤ → Submodule k W) (dW : W →ₗ[k] W)
    (f : V →ₗ[k] W) : Prop :=
  (∀ n x, x ∈ gV n → f x ∈ gW n) ∧
  (∀ x, dW (f x) = f (dV x)) ∧
  (∀ n : ℤ,
    (∀ w ∈ gW n, dW w = 0 →
      ∃ v ∈ gV n, dV v = 0 ∧ ∃ u ∈ gW (n - 1), f v - w = dW u) ∧
    (∀ v ∈ gV n, dV v = 0 →
      (∃ u ∈ gW (n - 1), f v = dW u) →
      ∃ y ∈ gV (n - 1), v = dV y))

/-- A small dg-category over a commutative ring `k`. -/
structure DgCat (k : Type) [CommRing k] where
  Obj : Type
  Hom : Obj → Obj → Cochain k
  id : ∀ X, (Hom X X).carrier
  id_mem : ∀ X, id X ∈ (Hom X X).grade 0
  d_id : ∀ X, (Hom X X).d (id X) = 0
  comp : ∀ {X Y Z}, (Hom Y Z).carrier →ₗ[k] (Hom X Y).carrier →ₗ[k] (Hom X Z).carrier
  comp_grade : ∀ {X Y Z p q} {g f},
    g ∈ (Hom Y Z).grade p → f ∈ (Hom X Y).grade q → comp g f ∈ (Hom X Z).grade (p + q)
  comp_assoc : ∀ {W X Y Z} (h : (Hom Y Z).carrier) (g : (Hom X Y).carrier) (f : (Hom W X).carrier),
    comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {X Y} (f : (Hom X Y).carrier), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : (Hom X Y).carrier), comp f (id X) = f
  d_comp : ∀ {X Y Z p} {g f},
    g ∈ (Hom Y Z).grade p →
    (Hom X Z).d (comp g f) =
      comp ((Hom Y Z).d g) f + (Int.negOnePow p : ℤ) • comp g ((Hom X Y).d f)

/-- A right dg-module over a small dg-category `A`. -/
structure RightDgMod (k : Type) [CommRing k] (A : DgCat k) where
  obj : A.Obj → Cochain k
  act : ∀ {X Y}, (obj Y).carrier →ₗ[k] (A.Hom X Y).carrier →ₗ[k] (obj X).carrier
  act_grade : ∀ {X Y p q} {m a},
    m ∈ (obj Y).grade p → a ∈ (A.Hom X Y).grade q → act m a ∈ (obj X).grade (p + q)
  act_id : ∀ {X} (m : (obj X).carrier), act m (A.id X) = m
  act_assoc : ∀ {X Y Z} (m : (obj Z).carrier) (b : (A.Hom Y Z).carrier) (a : (A.Hom X Y).carrier),
    act (act m b) a = act m (A.comp b a)
  d_act : ∀ {X Y p} {m a},
    m ∈ (obj Y).grade p →
    (obj X).d (act m a) =
      act ((obj Y).d m) a + (Int.negOnePow p : ℤ) • act m ((A.Hom X Y).d a)

/-- A family of `k`-linear maps `f_X : M(X) → N(X)` is a homogeneous degree-`n` morphism of
right `A`-dg-modules if it shifts degrees by `n` and commutes with the right `A`-action. -/
def IsDgModHomDeg (k : Type) [CommRing k] (A : DgCat k)
    (M N : RightDgMod k A) (n : ℤ)
    (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) : Prop :=
  (∀ X p x, x ∈ (M.obj X).grade p → f X x ∈ (N.obj X).grade (n + p)) ∧
  (∀ {X Y} m a, f X (M.act m a) = N.act (f Y m) a)

/-- The differential on the Hom-complex of right `A`-dg-modules applied to a degree-`n` morphism:
`(d_Hom f)(m) = d_N(f(m)) - (-1)^n f(d_M(m))`. -/
def dgHomD (k : Type) [CommRing k] (A : DgCat k)
    (M N : RightDgMod k A) (n : ℤ)
    (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) :
    ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier :=
  fun X => (N.obj X).d.comp (f X) - (Int.negOnePow n : ℤ) • (f X).comp (M.obj X).d

/-- Helper contracting the two right factors in `(U ⊗_k V) ⊗_k W → Z` via
`(u ⊗ₜ v) ⊗ₜ w ↦ j (l u ⊗ₜ m v w)`. -/
noncomputable def contractPair {k : Type} [CommRing k]
    {U V W R Z : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup R] [Module k R]
    [AddCommGroup Z] [Module k Z]
    (l : U →ₗ[k] U) (m : V →ₗ[k] W →ₗ[k] R) (j : U ⊗[k] R →ₗ[k] Z) :
    (U ⊗[k] V) ⊗[k] W →ₗ[k] Z :=
  j.comp ((TensorProduct.map l (TensorProduct.lift m)).comp
    (TensorProduct.assoc k U V W).toLinearMap)

/-- Helper lifting a family of linear maps `F i ⊗_k W → Z` to `(DirectSum ι F) ⊗_k W → Z`. -/
noncomputable def directSumTensorLift {k : Type} [CommRing k] {ι : Type} [DecidableEq ι]
    (F : ι → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module k (F i)]
    {W Z : Type} [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
    (g : ∀ i, F i ⊗[k] W →ₗ[k] Z) :
    (DirectSum ι F) ⊗[k] W →ₗ[k] Z :=
  TensorProduct.lift (DirectSum.toModule k ι (W →ₗ[k] Z) fun i => TensorProduct.curry (g i))

/-- The `p`-th left bar tensor layer
`BarLeftMod k A M p Y ≃ ⨁_{A_1, ..., A_p} M(A_p) ⊗_k A(A_{p-1}, A_p)[1] ⊗_k ... ⊗_k A(Y, A_1)[1]`. -/
noncomputable def BarLeftMod (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) : ℕ → A.Obj → KMod k
  | 0, Y => ⟨(M.obj Y).carrier, inferInstance, inferInstance⟩
  | p + 1, Y =>
      ⟨DirectSum A.Obj (fun Z => (BarLeftMod k A M p Z).carrier ⊗[k] (A.Hom Y Z).carrier),
        inferInstance, inferInstance⟩

/-- Total cohomological grading on `BarLeftMod k A M p Y`, where each bar slot `A(A_{i-1}, A_i)`
is shifted by `[1]` (contributing `deg - 1`). -/
noncomputable def barLeftGrade (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) : (p : ℕ) → (Y : A.Obj) → ℤ → Submodule k (BarLeftMod k A M p Y).carrier
  | 0, Y, n => (M.obj Y).grade n
  | p + 1, Y, n =>
      letI : DecidableEq A.Obj := Classical.decEq A.Obj
      ⨆ (Z : A.Obj) (i : ℤ),
        Submodule.map
          ((DirectSum.lof k A.Obj
            (fun Z => (BarLeftMod k A M p Z).carrier ⊗[k] (A.Hom Y Z).carrier) Z).comp
            (TensorProduct.map
              (barLeftGrade k A M p Z i).subtype
              ((A.Hom Y Z).grade (n - i + 1)).subtype))
          ⊤

/-- Parity involution on `BarLeftMod k A M p Y`, multiplying homogeneous degree-`d` elements
by `(-1)^d`. Each shifted bar slot flips parity by `-1`. -/
noncomputable def barLeftParity (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) :
    (p : ℕ) → (Y : A.Obj) →
      (BarLeftMod k A M p Y).carrier →ₗ[k] (BarLeftMod k A M p Y).carrier
  | 0, Y => (M.obj Y).parity
  | p + 1, Y =>
      letI : DecidableEq A.Obj := Classical.decEq A.Obj
      DirectSum.toModule k A.Obj _ fun Z =>
        (DirectSum.lof k A.Obj _ Z).comp
          (TensorProduct.map (barLeftParity k A M p Z) (-(A.Hom Y Z).parity))

/-- Internal differential on `BarLeftMod k A M p Y`. Each shifted bar slot has differential
`-d_A`. -/
noncomputable def barLeftDInt (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) :
    (p : ℕ) → (Y : A.Obj) →
      (BarLeftMod k A M p Y).carrier →ₗ[k] (BarLeftMod k A M p Y).carrier
  | 0, Y => (M.obj Y).d
  | p + 1, Y =>
      letI : DecidableEq A.Obj := Classical.decEq A.Obj
      DirectSum.toModule k A.Obj _ fun Z =>
        (DirectSum.lof k A.Obj _ Z).comp
          (TensorProduct.map (barLeftDInt k A M p Z) LinearMap.id -
           TensorProduct.map (barLeftParity k A M p Z) (A.Hom Y Z).d)

/-- Left bar differential `mu_L : BarLeftMod k A M (p + 1) Y → BarLeftMod k A M p Y`,
contracting adjacent slots inside the left bar tensor layer. -/
noncomputable def barLeftMu (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) :
    (p : ℕ) → (Y : A.Obj) →
      (BarLeftMod k A M (p + 1) Y).carrier →ₗ[k] (BarLeftMod k A M p Y).carrier
  | 0, _ =>
      letI : DecidableEq A.Obj := Classical.decEq A.Obj
      DirectSum.toModule k A.Obj _ fun Z =>
        TensorProduct.lift (M.act.comp (M.obj Z).parity)
  | p + 1, Y =>
      letI : DecidableEq A.Obj := Classical.decEq A.Obj
      DirectSum.toModule k A.Obj _ fun Z =>
        let t1 :
            (DirectSum A.Obj fun W =>
              (BarLeftMod k A M p W).carrier ⊗[k] (A.Hom Z W).carrier) ⊗[k] (A.Hom Y Z).carrier →ₗ[k]
            (BarLeftMod k A M (p + 1) Y).carrier :=
          (DirectSum.lof k A.Obj
            (fun Z => (BarLeftMod k A M p Z).carrier ⊗[k] (A.Hom Y Z).carrier) Z).comp
            (TensorProduct.map (barLeftMu k A M p Z) LinearMap.id)
        let t2 :
            (DirectSum A.Obj fun W =>
              (BarLeftMod k A M p W).carrier ⊗[k] (A.Hom Z W).carrier) ⊗[k] (A.Hom Y Z).carrier →ₗ[k]
            (BarLeftMod k A M (p + 1) Y).carrier :=
          directSumTensorLift
            (fun W => (BarLeftMod k A M p W).carrier ⊗[k] (A.Hom Z W).carrier)
            (fun W =>
              contractPair
                (barLeftParity k A M p W)
                (A.comp.comp (A.Hom Z W).parity)
                (DirectSum.lof k A.Obj
                  (fun W => (BarLeftMod k A M p W).carrier ⊗[k] (A.Hom Y W).carrier) W))
        t1 - t2

/-- Bar-degree-`p` column of the bar resolution `B(M)` evaluated at `X`:
`B_p(M)(X) = ⨁_Y BarLeftMod k A M p Y ⊗_k A(X, Y)`. -/
noncomputable def BarCol (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) (p : ℕ) (X : A.Obj) : Type :=
  DirectSum A.Obj (fun Y => (BarLeftMod k A M p Y).carrier ⊗[k] (A.Hom X Y).carrier)

noncomputable instance barColAddCommGroup (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) (p : ℕ) (X : A.Obj) : AddCommGroup (BarCol k A M p X) :=
  inferInstanceAs (AddCommGroup (DirectSum A.Obj _))

noncomputable instance barColModule (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) (p : ℕ) (X : A.Obj) : Module k (BarCol k A M p X) :=
  inferInstanceAs (Module k (DirectSum A.Obj _))

/-- Underlying `k`-module of the bar resolution `B(M)(X) = ⨁_{p : ℕ} B_p(M)(X)`. -/
noncomputable def BarResCarrier (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) (X : A.Obj) : Type :=
  DirectSum ℕ (fun p => BarCol k A M p X)

noncomputable instance barResAddCommGroup (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) (X : A.Obj) : AddCommGroup (BarResCarrier k A M X) :=
  inferInstanceAs (AddCommGroup (DirectSum ℕ _))

noncomputable instance barResModule (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) (X : A.Obj) : Module k (BarResCarrier k A M X) :=
  inferInstanceAs (Module k (DirectSum ℕ _))

/-- Total cohomological grading on `B(M)(X)`. -/
noncomputable def barGrade (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) (X : A.Obj) (n : ℤ) : Submodule k (BarResCarrier k A M X) :=
  letI : DecidableEq A.Obj := Classical.decEq A.Obj
  ⨆ (p : ℕ) (Y : A.Obj) (i : ℤ),
    Submodule.map
      ((DirectSum.lof k ℕ (fun p => BarCol k A M p X) p).comp
        ((DirectSum.lof k A.Obj
          (fun Y => (BarLeftMod k A M p Y).carrier ⊗[k] (A.Hom X Y).carrier) Y).comp
          (TensorProduct.map
            (barLeftGrade k A M p Y i).subtype
            ((A.Hom X Y).grade (n - i)).subtype)))
      ⊤

/-- Internal differential on `B(M)(X)`, preserving bar degree `p`. -/
noncomputable def barDInt (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) (X : A.Obj) :
    BarResCarrier k A M X →ₗ[k] BarResCarrier k A M X :=
  letI : DecidableEq A.Obj := Classical.decEq A.Obj
  DirectSum.toModule k ℕ _ fun p =>
    (DirectSum.lof k ℕ (fun q => BarCol k A M q X) p).comp
      (DirectSum.toModule k A.Obj _ fun Y =>
        (DirectSum.lof k A.Obj
          (fun Y => (BarLeftMod k A M p Y).carrier ⊗[k] (A.Hom X Y).carrier) Y).comp
          (TensorProduct.map (barLeftDInt k A M p Y) LinearMap.id +
           TensorProduct.map (barLeftParity k A M p Y) (A.Hom X Y).d))

/-- Bar differential on `B(M)(X)`, decreasing bar degree `p + 1` to `p` and vanishing on `p = 0`. -/
noncomputable def barDBar (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) (X : A.Obj) :
    BarResCarrier k A M X →ₗ[k] BarResCarrier k A M X :=
  letI : DecidableEq A.Obj := Classical.decEq A.Obj
  DirectSum.toModule k ℕ _ fun p =>
    match p with
    | 0 => 0
    | p + 1 =>
        (DirectSum.lof k ℕ (fun q => BarCol k A M q X) p).comp
          (DirectSum.toModule k A.Obj _ fun Y =>
            let t1 :
                (DirectSum A.Obj fun W =>
                  (BarLeftMod k A M p W).carrier ⊗[k] (A.Hom Y W).carrier) ⊗[k] (A.Hom X Y).carrier →ₗ[k]
                BarCol k A M p X :=
              (DirectSum.lof k A.Obj
                (fun Y => (BarLeftMod k A M p Y).carrier ⊗[k] (A.Hom X Y).carrier) Y).comp
                (TensorProduct.map (barLeftMu k A M p Y) LinearMap.id)
            let t2 :
                (DirectSum A.Obj fun W =>
                  (BarLeftMod k A M p W).carrier ⊗[k] (A.Hom Y W).carrier) ⊗[k] (A.Hom X Y).carrier →ₗ[k]
                BarCol k A M p X :=
              directSumTensorLift
                (fun W => (BarLeftMod k A M p W).carrier ⊗[k] (A.Hom Y W).carrier)
                (fun W =>
                  contractPair
                    (barLeftParity k A M p W)
                    A.comp
                    (DirectSum.lof k A.Obj
                      (fun W => (BarLeftMod k A M p W).carrier ⊗[k] (A.Hom X W).carrier) W))
            t1 - t2)

/-- Total differential `d_B = d_int + d_bar` on `B(M)(X)`. -/
noncomputable def barD (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) (X : A.Obj) :
    BarResCarrier k A M X →ₗ[k] BarResCarrier k A M X :=
  barDInt k A M X + barDBar k A M X

/-- Right `A`-action on `B(M)`, multiplying on the right in the final `A(X, Y)` factor. -/
noncomputable def barAct (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) {X Y : A.Obj} :
    BarResCarrier k A M Y →ₗ[k] (A.Hom X Y).carrier →ₗ[k] BarResCarrier k A M X :=
  letI : DecidableEq A.Obj := Classical.decEq A.Obj
  DirectSum.toModule k ℕ _ fun p =>
    DirectSum.toModule k A.Obj _ fun Z =>
      TensorProduct.curry
        (contractPair
          LinearMap.id
          A.comp
          ((DirectSum.lof k ℕ (fun q => BarCol k A M q X) p).comp
            (DirectSum.lof k A.Obj
              (fun Z => (BarLeftMod k A M p Z).carrier ⊗[k] (A.Hom X Z).carrier) Z)))

/-- Canonical augmentation `η_M : B(M) → M`, acting by `m ⊗ a_0 ↦ m · a_0` in bar degree `0`
and vanishing in bar degrees `p > 0`. -/
noncomputable def barAug (k : Type) [CommRing k] (A : DgCat k)
    (M : RightDgMod k A) (X : A.Obj) :
    BarResCarrier k A M X →ₗ[k] (M.obj X).carrier :=
  letI : DecidableEq A.Obj := Classical.decEq A.Obj
  DirectSum.toModule k ℕ _ fun p =>
    match p with
    | 0 => DirectSum.toModule k A.Obj _ fun _ => TensorProduct.lift M.act
    | _ + 1 => 0

/-- Induced map on the `p`-th left bar layer `BarLeftMod k A M p Y → BarLeftMod k A N p Y`
from a family of `k`-linear maps `f_X : M(X) → N(X)`. -/
noncomputable def barLeftMap (k : Type) [CommRing k] (A : DgCat k)
    {M N : RightDgMod k A} (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) :
    (p : ℕ) → (Y : A.Obj) →
      (BarLeftMod k A M p Y).carrier →ₗ[k] (BarLeftMod k A N p Y).carrier
  | 0, Y => f Y
  | p + 1, _ =>
      letI : DecidableEq A.Obj := Classical.decEq A.Obj
      DirectSum.toModule k A.Obj _ fun Z =>
        (DirectSum.lof k A.Obj _ Z).comp
          (TensorProduct.map (barLeftMap k A f p Z) LinearMap.id)

/-- Induced map `B(f) : B(M) → B(N)` on bar resolutions, acting on the leftmost `M` slot. -/
noncomputable def barMap (k : Type) [CommRing k] (A : DgCat k)
    {M N : RightDgMod k A} (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) (X : A.Obj) :
    BarResCarrier k A M X →ₗ[k] BarResCarrier k A N X :=
  letI : DecidableEq A.Obj := Classical.decEq A.Obj
  DirectSum.toModule k ℕ _ fun p =>
    (DirectSum.lof k ℕ (fun q => BarCol k A N q X) p).comp
      (DirectSum.toModule k A.Obj _ fun Y =>
        (DirectSum.lof k A.Obj
          (fun Y => (BarLeftMod k A N p Y).carrier ⊗[k] (A.Hom X Y).carrier) Y).comp
          (TensorProduct.map (barLeftMap k A f p Y) LinearMap.id))

/-- **MathOverflow #240385**: For every commutative ring `k` and every small dg-category `A`
over `k` (in particular, taking `A = k` yields cochain complexes of `k`-modules), the bar
resolution `B(M)` of every right `A`-dg-module `M` is a right `A`-dg-module equipped with
a right `A`-linear quasi-isomorphism `η_M : B(M) → M`, the assignment `M ↦ B(M)`, `f ↦ B(f)`
defines a dg-functor from the dg-category of right `A`-dg-modules to itself, and the
augmentations `η_M : B(M) → M` define a natural transformation of dg-functors `B ⇒ Id`. -/
theorem main :
    ∀ (k : Type) [CommRing k] (A : DgCat k),
      -- (1) For every right A-dg-module M, B(M) is a right A-dg-module
      (∀ (M : RightDgMod k A),
        (∀ X, DirectSum.IsInternal (barGrade k A M X)) ∧
        (∀ X n x, x ∈ barGrade k A M X n → barD k A M X x ∈ barGrade k A M X (n + 1)) ∧
        (∀ X x, barD k A M X (barD k A M X x) = 0) ∧
        (∀ {X Y p q} {x a},
          x ∈ barGrade k A M Y p → a ∈ (A.Hom X Y).grade q →
          barAct k A M x a ∈ barGrade k A M X (p + q)) ∧
        (∀ {X} x, barAct k A M x (A.id X) = x) ∧
        (∀ {X Y Z} (x : BarResCarrier k A M Z) (b : (A.Hom Y Z).carrier) (a : (A.Hom X Y).carrier),
          barAct k A M (barAct k A M x b) a = barAct k A M x (A.comp b a)) ∧
        (∀ {X Y p} {x a},
          x ∈ barGrade k A M Y p →
          barD k A M X (barAct k A M x a) =
            barAct k A M (barD k A M Y x) a +
              (Int.negOnePow p : ℤ) • barAct k A M x ((A.Hom X Y).d a))) ∧
      -- (2) For every M, barAug M : B(M) → M is a right A-linear quasi-isomorphism
      (∀ (M : RightDgMod k A),
        (∀ {X Y} x a, barAug k A M X (barAct k A M x a) = M.act (barAug k A M Y x) a) ∧
        (∀ X, IsQuasiIso (barGrade k A M X) (barD k A M X)
          (M.obj X).grade (M.obj X).d (barAug k A M X))) ∧
      -- (3) B(-) is a strict dg-functor on the dg-category of right A-dg-modules
      ((∀ (M N : RightDgMod k A)
          (f g : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) X,
          barMap k A (M := M) (N := N) (fun Y => f Y + g Y) X =
            barMap k A f X + barMap k A g X) ∧
        (∀ (M N : RightDgMod k A) (c : k)
          (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) X,
          barMap k A (M := M) (N := N) (fun Y => c • f Y) X =
            c • barMap k A f X) ∧
        (∀ (M : RightDgMod k A) X,
          barMap k A (M := M) (N := M) (fun Y => LinearMap.id) X = LinearMap.id) ∧
        (∀ (M N P : RightDgMod k A)
          (g : ∀ X, (N.obj X).carrier →ₗ[k] (P.obj X).carrier)
          (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) X,
          barMap k A (M := M) (N := P) (fun Y => (g Y).comp (f Y)) X =
            (barMap k A g X).comp (barMap k A f X)) ∧
        (∀ (M N : RightDgMod k A) n
          (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier),
          IsDgModHomDeg k A M N n f →
          (∀ X p x, x ∈ barGrade k A M X p → barMap k A f X x ∈ barGrade k A N X (n + p)) ∧
          (∀ {X Y} x a,
            barMap k A f X (barAct k A M x a) = barAct k A N (barMap k A f Y x) a) ∧
          (∀ X,
            (barD k A N X).comp (barMap k A f X) -
              (Int.negOnePow n : ℤ) • (barMap k A f X).comp (barD k A M X) =
            barMap k A (dgHomD k A M N n f) X))) ∧
      -- (4) barAug : B ⇒ Id is a natural transformation of dg-functors
      (∀ (M N : RightDgMod k A) n
        (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier),
        IsDgModHomDeg k A M N n f →
        ∀ X, (f X).comp (barAug k A M X) = (barAug k A N X).comp (barMap k A f X)) := by
  sorry

end OMA.S_mo_240385
