import Mathlib

/-!
# Tilting complexes arising from homotopy equivalences

Source: https://mathoverflow.net/questions/481811

Let `k` be a field and let `A` and `B` be finite-dimensional selfinjective `k`-algebras.
Suppose `F : K^b(A-mod) ≃ K^b(B-mod)` is a `k`-linear triangulated equivalence of bounded
homotopy categories of finite-dimensional modules that descends to a derived equivalence
`D^b(A-mod) ≃ D^b(B-mod)` (preserving and reflecting acyclicity and quasi-isomorphisms).

By Rickard's theorem and Corollary 5.5 of Rickard, *Derived equivalences as derived functors*
(J. London Math. Soc. 43 (1991), 37–48), there exists a two-sided tilting complex `T` of
finite-dimensional `B-A`-bimodules (bounded, with each term projective as a left `B`-module
and as a right `A`-module) such that `T ⊗_A -` induces an equivalence of homotopy categories
`K^b(A-mod) ≃ K^b(B-mod)` descending to `D^b(A-mod) ≃ D^b(B-mod)`. The question asks whether
one can choose or modify `T` so that the induced homotopy equivalence `T ⊗_A -` agrees on
objects (up to isomorphism in `K^b(B-mod)`) with the given equivalence `F`.
-/

namespace OMA.S_mo_481811

/-- A finite-dimensional left `A`-module over a field `k`. -/
structure FinMod (k A : Type) [Field k] [Ring A] [Algebra k A] where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  modK : Module k carrier
  modA : Module A carrier
  isScalarTower : IsScalarTower k A carrier
  finDim : FiniteDimensional k carrier

instance {k A : Type} [Field k] [Ring A] [Algebra k A] (M : FinMod k A) :
    AddCommGroup M.carrier := M.addCommGroup
instance {k A : Type} [Field k] [Ring A] [Algebra k A] (M : FinMod k A) :
    Module k M.carrier := M.modK
instance {k A : Type} [Field k] [Ring A] [Algebra k A] (M : FinMod k A) :
    Module A M.carrier := M.modA
instance {k A : Type} [Field k] [Ring A] [Algebra k A] (M : FinMod k A) :
    IsScalarTower k A M.carrier := M.isScalarTower
instance {k A : Type} [Field k] [Ring A] [Algebra k A] (M : FinMod k A) :
    FiniteDimensional k M.carrier := M.finDim

/-- A finite-dimensional `B-A`-bimodule over a field `k` (left `B`-module, right `A`-module
encoded as left `Aᵐᵒᵖ`-module, compatible with the central `k`-action). -/
structure FinBimod (k B A : Type) [Field k] [Ring B] [Ring A]
    [Algebra k B] [Algebra k A] where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  modK : Module k carrier
  modB : Module B carrier
  modAop : Module Aᵐᵒᵖ carrier
  smulComm : SMulCommClass B Aᵐᵒᵖ carrier
  towerB : IsScalarTower k B carrier
  towerAop : IsScalarTower k Aᵐᵒᵖ carrier
  finDim : FiniteDimensional k carrier

instance {k B A : Type} [Field k] [Ring B] [Ring A] [Algebra k B] [Algebra k A]
    (M : FinBimod k B A) : AddCommGroup M.carrier := M.addCommGroup
instance {k B A : Type} [Field k] [Ring B] [Ring A] [Algebra k B] [Algebra k A]
    (M : FinBimod k B A) : Module k M.carrier := M.modK
instance {k B A : Type} [Field k] [Ring B] [Ring A] [Algebra k B] [Algebra k A]
    (M : FinBimod k B A) : Module B M.carrier := M.modB
instance {k B A : Type} [Field k] [Ring B] [Ring A] [Algebra k B] [Algebra k A]
    (M : FinBimod k B A) : Module Aᵐᵒᵖ M.carrier := M.modAop
instance {k B A : Type} [Field k] [Ring B] [Ring A] [Algebra k B] [Algebra k A]
    (M : FinBimod k B A) : SMulCommClass B Aᵐᵒᵖ M.carrier := M.smulComm
instance {k B A : Type} [Field k] [Ring B] [Ring A] [Algebra k B] [Algebra k A]
    (M : FinBimod k B A) : IsScalarTower k B M.carrier := M.towerB
instance {k B A : Type} [Field k] [Ring B] [Ring A] [Algebra k B] [Algebra k A]
    (M : FinBimod k B A) : IsScalarTower k Aᵐᵒᵖ M.carrier := M.towerAop
instance {k B A : Type} [Field k] [Ring B] [Ring A] [Algebra k B] [Algebra k A]
    (M : FinBimod k B A) : FiniteDimensional k M.carrier := M.finDim

/-- Direct sum (product) of two finite-dimensional `A`-modules over `k`. -/
def prodFinMod {k A : Type} [Field k] [Ring A] [Algebra k A]
    (M N : FinMod k A) : FinMod k A where
  carrier := M.carrier × N.carrier
  addCommGroup := inferInstance
  modK := inferInstance
  modA := inferInstance
  isScalarTower := inferInstance
  finDim := inferInstance

/-- A bounded cochain complex of finite-dimensional left `A`-modules over `k`. -/
structure BComplex (k A : Type) [Field k] [Ring A] [Algebra k A] where
  obj : ℤ → FinMod k A
  d : ∀ n : ℤ, (obj n).carrier →ₗ[A] (obj (n + 1)).carrier
  d_comp_d : ∀ n : ℤ, ∀ x, d (n + 1) (d n x) = 0
  lo : ℤ
  hi : ℤ
  zero_lt : ∀ n : ℤ, n < lo → Subsingleton (obj n).carrier
  zero_gt : ∀ n : ℤ, hi < n → Subsingleton (obj n).carrier

/-- A chain map between bounded cochain complexes. -/
structure ChainMap {k A : Type} [Field k] [Ring A] [Algebra k A]
    (X Y : BComplex k A) where
  f : ∀ n : ℤ, (X.obj n).carrier →ₗ[A] (Y.obj n).carrier
  comm : ∀ n : ℤ, ∀ x, Y.d n (f n x) = f (n + 1) (X.d n x)

/-- Identity chain map. -/
def ChainMap.id {k A : Type} [Field k] [Ring A] [Algebra k A]
    (X : BComplex k A) : ChainMap X X where
  f := fun _ => LinearMap.id
  comm := fun _ _ => rfl

/-- Composition of chain maps (`g ∘ f`). -/
def ChainMap.comp {k A : Type} [Field k] [Ring A] [Algebra k A]
    {X Y Z : BComplex k A} (g : ChainMap Y Z) (f : ChainMap X Y) : ChainMap X Z where
  f := fun n => (g.f n).comp (f.f n)
  comm := fun n x => Eq.trans (g.comm n (f.f n x)) (congrArg (g.f (n + 1)) (f.comm n x))

/-- Sum of chain maps. -/
def ChainMap.add {k A : Type} [Field k] [Ring A] [Algebra k A]
    {X Y : BComplex k A} (g₁ g₂ : ChainMap X Y) : ChainMap X Y where
  f := fun n => g₁.f n + g₂.f n
  comm := fun n x =>
    Eq.trans (map_add (Y.d n) (g₁.f n x) (g₂.f n x))
      (congrArg₂ (· + ·) (g₁.comm n x) (g₂.comm n x))

/-- Scalar multiplication of a chain map by `c : k`. -/
def ChainMap.smul {k A : Type} [Field k] [Ring A] [Algebra k A]
    {X Y : BComplex k A} (c : k) (g : ChainMap X Y) : ChainMap X Y where
  f := fun n => c • g.f n
  comm := fun n x =>
    Eq.trans (congrArg (Y.d n) (algebraMap_smul A c (g.f n x)).symm)
      (Eq.trans (map_smul (Y.d n) (algebraMap k A c) (g.f n x))
        (Eq.trans (algebraMap_smul A c (Y.d n (g.f n x)))
          (congrArg (c • ·) (g.comm n x))))

/-- Two chain maps are chain homotopic (`g₁ - g₂ = d ∘ h + h ∘ d`, indexed at `n + 1`). -/
def ChainHomotopic {k A : Type} [Field k] [Ring A] [Algebra k A]
    {X Y : BComplex k A} (g₁ g₂ : ChainMap X Y) : Prop :=
  ∃ h : ∀ n : ℤ, (X.obj (n + 1)).carrier →ₗ[A] (Y.obj n).carrier,
    ∀ n : ℤ, ∀ x : (X.obj (n + 1)).carrier,
      g₁.f (n + 1) x - g₂.f (n + 1) x = Y.d n (h n x) + h (n + 1) (X.d (n + 1) x)

/-- Two bounded complexes are isomorphic in `K^b(A-mod)` (homotopy equivalent). -/
def HomotopyEquiv {k A : Type} [Field k] [Ring A] [Algebra k A]
    (X Y : BComplex k A) : Prop :=
  ∃ (f : ChainMap X Y) (g : ChainMap Y X),
    ChainHomotopic (g.comp f) (ChainMap.id X) ∧
    ChainHomotopic (f.comp g) (ChainMap.id Y)

/-- The cohomological shift `X[1]`: `(X[1])^n = X^{n+1}`, `d_{X[1]}^n = -d_X^{n+1}`. -/
def shiftObj {k A : Type} [Field k] [Ring A] [Algebra k A]
    (X : BComplex k A) : BComplex k A where
  obj n := X.obj (n + 1)
  d n := -X.d (n + 1)
  d_comp_d n x :=
    Eq.trans (LinearMap.neg_apply (X.d (n + 1 + 1)) ((-X.d (n + 1)) x))
      (Eq.trans (congrArg (fun u => -(X.d (n + 1 + 1) u)) (LinearMap.neg_apply (X.d (n + 1)) x))
        (Eq.trans (congrArg Neg.neg (map_neg (X.d (n + 1 + 1)) (X.d (n + 1) x)))
          (Eq.trans (neg_neg (X.d (n + 1 + 1) (X.d (n + 1) x))) (X.d_comp_d (n + 1) x))))
  lo := X.lo - 1
  hi := X.hi - 1
  zero_lt n h := X.zero_lt (n + 1) (lt_sub_iff_add_lt.mp h)
  zero_gt n h := X.zero_gt (n + 1) (sub_lt_iff_lt_add.mp h)

/-- Shift of a chain map `g[1]`. -/
def shiftMap {k A : Type} [Field k] [Ring A] [Algebra k A]
    {X Y : BComplex k A} (g : ChainMap X Y) : ChainMap (shiftObj X) (shiftObj Y) where
  f n := g.f (n + 1)
  comm n x :=
    Eq.trans (LinearMap.neg_apply (Y.d (n + 1)) (g.f (n + 1) x))
      (Eq.trans (congrArg Neg.neg (g.comm (n + 1) x))
        (Eq.trans (map_neg (g.f (n + 1 + 1)) (X.d (n + 1) x)).symm
          (congrArg (g.f (n + 1 + 1)) (LinearMap.neg_apply (X.d (n + 1)) x).symm)))

/-- Differential of the mapping cone of `f : ChainMap X Y`. -/
def mappingConeD {k A : Type} [Field k] [Ring A] [Algebra k A]
    {X Y : BComplex k A} (f : ChainMap X Y) (n : ℤ) :
    (prodFinMod (X.obj (n + 1)) (Y.obj n)).carrier →ₗ[A]
      (prodFinMod (X.obj (n + 1 + 1)) (Y.obj (n + 1))).carrier where
  toFun p := (-X.d (n + 1) p.1, f.f (n + 1) p.1 + Y.d n p.2)
  map_add' p q :=
    Prod.ext
      (Eq.trans (congrArg Neg.neg (map_add (X.d (n + 1)) p.1 q.1))
        (neg_add_rev (X.d (n + 1) p.1) (X.d (n + 1) q.1) ▸
          add_comm (-X.d (n + 1) q.1) (-X.d (n + 1) p.1)))
      (Eq.trans (congrArg₂ (· + ·) (map_add (f.f (n + 1)) p.1 q.1) (map_add (Y.d n) p.2 q.2))
        (add_add_add_comm (f.f (n + 1) p.1) (f.f (n + 1) q.1) (Y.d n p.2) (Y.d n q.2)))
  map_smul' a p :=
    Prod.ext
      (Eq.trans (congrArg Neg.neg (map_smul (X.d (n + 1)) a p.1))
        (smul_neg a (X.d (n + 1) p.1)).symm)
      (Eq.trans (congrArg₂ (· + ·) (map_smul (f.f (n + 1)) a p.1) (map_smul (Y.d n) a p.2))
        (smul_add a (f.f (n + 1) p.1) (Y.d n p.2)).symm)

/-- The mapping cone `Cone(f)` of a chain map `f : ChainMap X Y`. -/
def mappingCone {k A : Type} [Field k] [Ring A] [Algebra k A]
    {X Y : BComplex k A} (f : ChainMap X Y) : BComplex k A where
  obj n := prodFinMod (X.obj (n + 1)) (Y.obj n)
  d := mappingConeD f
  d_comp_d n p :=
    Prod.ext
      (Eq.trans (congrArg Neg.neg (map_neg (X.d (n + 1 + 1)) (X.d (n + 1) p.1)))
        (Eq.trans (neg_neg (X.d (n + 1 + 1) (X.d (n + 1) p.1))) (X.d_comp_d (n + 1) p.1)))
      (Eq.trans
        (congrArg₂ (· + ·) (map_neg (f.f (n + 1 + 1)) (X.d (n + 1) p.1))
          (Eq.trans (map_add (Y.d (n + 1)) (f.f (n + 1) p.1) (Y.d n p.2))
            (Eq.trans (congrArg (Y.d (n + 1) (f.f (n + 1) p.1) + ·) (Y.d_comp_d n p.2))
              (add_zero (Y.d (n + 1) (f.f (n + 1) p.1))))))
        (Eq.trans (congrArg (-f.f (n + 1 + 1) (X.d (n + 1) p.1) + ·) (f.comm (n + 1) p.1))
          (neg_add_cancel (f.f (n + 1 + 1) (X.d (n + 1) p.1)))))
  lo := min (X.lo - 1) Y.lo
  hi := max (X.hi - 1) Y.hi
  zero_lt n h :=
    Subsingleton.intro fun a b =>
      Prod.ext
        (@Subsingleton.elim _ (X.zero_lt (n + 1) (lt_sub_iff_add_lt.mp (lt_min_iff.mp h).1))
          a.1 b.1)
        (@Subsingleton.elim _ (Y.zero_lt n (lt_min_iff.mp h).2) a.2 b.2)
  zero_gt n h :=
    Subsingleton.intro fun a b =>
      Prod.ext
        (@Subsingleton.elim _ (X.zero_gt (n + 1) (sub_lt_iff_lt_add.mp (max_lt_iff.mp h).1))
          a.1 b.1)
        (@Subsingleton.elim _ (Y.zero_gt n (max_lt_iff.mp h).2) a.2 b.2)

/-- The canonical inclusion `Y → Cone(f)`. -/
def coneIn {k A : Type} [Field k] [Ring A] [Algebra k A]
    {X Y : BComplex k A} (f : ChainMap X Y) : ChainMap Y (mappingCone f) where
  f n := LinearMap.inr A (X.obj (n + 1)).carrier (Y.obj n).carrier
  comm n y :=
    Prod.ext
      (Eq.trans (congrArg Neg.neg (map_zero (X.d (n + 1)))) neg_zero)
      (Eq.trans (congrArg (· + Y.d n y) (map_zero (f.f (n + 1)))) (zero_add (Y.d n y)))

/-- The canonical projection `Cone(f) → X[1]`. -/
def coneOut {k A : Type} [Field k] [Ring A] [Algebra k A]
    {X Y : BComplex k A} (f : ChainMap X Y) : ChainMap (mappingCone f) (shiftObj X) where
  f n := LinearMap.fst A (X.obj (n + 1)).carrier (Y.obj n).carrier
  comm _ _ := rfl

/-- A bounded complex `X` is acyclic if every cocycle is a coboundary (`H^n(X) = 0` for all `n`). -/
def IsAcyclic {k A : Type} [Field k] [Ring A] [Algebra k A] (X : BComplex k A) : Prop :=
  ∀ n : ℤ, ∀ x : (X.obj (n + 1)).carrier, X.d (n + 1) x = 0 →
    ∃ y : (X.obj n).carrier, X.d n y = x

/-- A chain map `f` is a quasi-isomorphism if its mapping cone is acyclic. -/
def IsQuasiIso {k A : Type} [Field k] [Ring A] [Algebra k A]
    {X Y : BComplex k A} (f : ChainMap X Y) : Prop :=
  IsAcyclic (mappingCone f)

/-- A `k`-linear triangulated equivalence `F : K^b(A-mod) ≃ K^b(B-mod)` that descends to a
derived equivalence `D^b(A-mod) ≃ D^b(B-mod)` (preserving and reflecting acyclicity and
quasi-isomorphisms). -/
structure KbTriEquiv (k A B : Type) [Field k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] where
  obj : BComplex k A → BComplex k B
  map : ∀ {X Y : BComplex k A}, ChainMap X Y → ChainMap (obj X) (obj Y)
  map_homotopic : ∀ {X Y : BComplex k A} {f g : ChainMap X Y},
    ChainHomotopic f g → ChainHomotopic (map f) (map g)
  map_id : ∀ X : BComplex k A, ChainHomotopic (map (ChainMap.id X)) (ChainMap.id (obj X))
  map_comp : ∀ {X Y Z : BComplex k A} (f : ChainMap X Y) (g : ChainMap Y Z),
    ChainHomotopic (map (g.comp f)) ((map g).comp (map f))
  map_add : ∀ {X Y : BComplex k A} (f g : ChainMap X Y),
    ChainHomotopic (map (f.add g)) ((map f).add (map g))
  map_smul : ∀ {X Y : BComplex k A} (c : k) (f : ChainMap X Y),
    ChainHomotopic (map (f.smul c)) ((map f).smul c)
  invObj : BComplex k B → BComplex k A
  invMap : ∀ {X Y : BComplex k B}, ChainMap X Y → ChainMap (invObj X) (invObj Y)
  invMap_homotopic : ∀ {X Y : BComplex k B} {f g : ChainMap X Y},
    ChainHomotopic f g → ChainHomotopic (invMap f) (invMap g)
  unit : ∀ X : BComplex k A, ChainMap X (invObj (obj X))
  unitInv : ∀ X : BComplex k A, ChainMap (invObj (obj X)) X
  unit_left : ∀ X, ChainHomotopic ((unitInv X).comp (unit X)) (ChainMap.id X)
  unit_right : ∀ X, ChainHomotopic ((unit X).comp (unitInv X)) (ChainMap.id (invObj (obj X)))
  unit_nat : ∀ {X Y : BComplex k A} (f : ChainMap X Y),
    ChainHomotopic ((invMap (map f)).comp (unit X)) ((unit Y).comp f)
  counit : ∀ Y : BComplex k B, ChainMap (obj (invObj Y)) Y
  counitInv : ∀ Y : BComplex k B, ChainMap Y (obj (invObj Y))
  counit_left : ∀ Y, ChainHomotopic ((counitInv Y).comp (counit Y)) (ChainMap.id (obj (invObj Y)))
  counit_right : ∀ Y, ChainHomotopic ((counit Y).comp (counitInv Y)) (ChainMap.id Y)
  counit_nat : ∀ {X Y : BComplex k B} (g : ChainMap X Y),
    ChainHomotopic (g.comp (counit X)) ((counit Y).comp (map (invMap g)))
  shiftIso : ∀ X : BComplex k A, ChainMap (obj (shiftObj X)) (shiftObj (obj X))
  shiftIsoInv : ∀ X : BComplex k A, ChainMap (shiftObj (obj X)) (obj (shiftObj X))
  shiftIso_left : ∀ X,
    ChainHomotopic ((shiftIsoInv X).comp (shiftIso X)) (ChainMap.id (obj (shiftObj X)))
  shiftIso_right : ∀ X,
    ChainHomotopic ((shiftIso X).comp (shiftIsoInv X)) (ChainMap.id (shiftObj (obj X)))
  shiftIso_nat : ∀ {X Y : BComplex k A} (f : ChainMap X Y),
    ChainHomotopic ((shiftMap (map f)).comp (shiftIso X)) ((shiftIso Y).comp (map (shiftMap f)))
  preservesCone : ∀ {X Y : BComplex k A} (f : ChainMap X Y),
    ∃ (c : ChainMap (obj (mappingCone f)) (mappingCone (map f)))
      (cInv : ChainMap (mappingCone (map f)) (obj (mappingCone f))),
      ChainHomotopic (cInv.comp c) (ChainMap.id (obj (mappingCone f))) ∧
      ChainHomotopic (c.comp cInv) (ChainMap.id (mappingCone (map f))) ∧
      ChainHomotopic (c.comp (map (coneIn f))) (coneIn (map f)) ∧
      ChainHomotopic ((coneOut (map f)).comp c) ((shiftIso X).comp (map (coneOut f)))
  preservesAcyclic : ∀ X : BComplex k A, IsAcyclic X ↔ IsAcyclic (obj X)
  preservesQuasiIso : ∀ {X Y : BComplex k A} (f : ChainMap X Y),
    IsQuasiIso f ↔ IsQuasiIso (map f)

/-- A `B-A`-bimodule homomorphism over `k`. -/
structure BimodHom {k B A : Type} [Field k] [Ring B] [Ring A]
    [Algebra k B] [Algebra k A] (M N : FinBimod k B A) where
  toFun : M.carrier → N.carrier
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul_left : ∀ (b : B) (x : M.carrier), toFun (b • x) = b • toFun x
  map_smul_right : ∀ (a : Aᵐᵒᵖ) (x : M.carrier), toFun (a • x) = a • toFun x

/-- A bounded cochain complex of finite-dimensional `B-A`-bimodules over `k`. -/
structure BimodComplex (k B A : Type) [Field k] [Ring B] [Ring A]
    [Algebra k B] [Algebra k A] where
  obj : ℤ → FinBimod k B A
  d : ∀ n : ℤ, BimodHom (obj n) (obj (n + 1))
  d_comp_d : ∀ n : ℤ, ∀ x, (d (n + 1)).toFun ((d n).toFun x) = 0
  lo : ℤ
  hi : ℤ
  zero_lt : ∀ n : ℤ, n < lo → Subsingleton (obj n).carrier
  zero_gt : ∀ n : ℤ, hi < n → Subsingleton (obj n).carrier

/-- Balancing submodule inside `N ⊗_k M` defining `N ⊗_A M` for a `B-A`-bimodule `N` and a
left `A`-module `M`. -/
def bimodTensorRel {k B A : Type} [Field k] [Ring B] [Ring A]
    [Algebra k B] [Algebra k A] (N : FinBimod k B A) (M : FinMod k A) :
    Submodule B (TensorProduct k N.carrier M.carrier) :=
  Submodule.span B
    {t | ∃ (n : N.carrier) (a : A) (m : M.carrier),
      t = TensorProduct.tmul k (MulOpposite.op a • n) m -
          TensorProduct.tmul k n (a • m)}

/-- Tensor product `N ⊗_A M` as a finite-dimensional left `B`-module over `k`, defined as the
quotient of `N ⊗_k M` by the balancing relations `(n · a) ⊗ m - n ⊗ (a · m)`. -/
def bimodTensor {k B A : Type} [Field k] [Ring B] [Ring A]
    [Algebra k B] [Algebra k A] (N : FinBimod k B A) (M : FinMod k A) : FinMod k B where
  carrier := (TensorProduct k N.carrier M.carrier) ⧸ bimodTensorRel N M
  addCommGroup := inferInstance
  modK := inferInstance
  modA := inferInstance
  isScalarTower := inferInstance
  finDim := inferInstance

/-- Koszul sign `(-1)^p` in a ring `k`. -/
def koszulSign (k : Type) [Ring k] (p : ℤ) : k :=
  if Even p then 1 else -1

/-- Degree-`n` term of the total tensor complex `T ⊗_A X`. -/
def tensorComplexObj {k B A : Type} [Field k] [Ring B] [Ring A]
    [Algebra k B] [Algebra k A] (T : BimodComplex k B A) (X : BComplex k A) (n : ℤ) :
    FinMod k B where
  carrier := ∀ p : Finset.Icc T.lo T.hi, (bimodTensor (T.obj p.1) (X.obj (n - p.1))).carrier
  addCommGroup := inferInstance
  modK := inferInstance
  modA := inferInstance
  isScalarTower := inferInstance
  finDim := inferInstance

/-- Single-summand pure tensor element `(t ⊗_A x)` at index `p` inside `(T ⊗_A X)^n`. -/
noncomputable def tensorPure {k B A : Type} [Field k] [Ring B] [Ring A]
    [Algebra k B] [Algebra k A] (T : BimodComplex k B A) (X : BComplex k A)
    (n : ℤ) (p : Finset.Icc T.lo T.hi)
    (t : (T.obj p.1).carrier) (x : (X.obj (n - p.1)).carrier) :
    (tensorComplexObj T X n).carrier :=
  fun q => if h : q = p then h ▸ Submodule.Quotient.mk (TensorProduct.tmul k t x) else 0

/-- `Z` is the total tensor product complex `T ⊗_A X`: each degree `Z^n` is `B`-linearly
isomorphic to `∏_{p ∈ [T.lo, T.hi]} T^p ⊗_A X^{n - p}` with the standard Koszul total
differential `d(t ⊗ x) = (d_T t) ⊗ x + (-1)^p t ⊗ (d_X x)`. -/
def IsTensorComplex {k B A : Type} [Field k] [Ring B] [Ring A]
    [Algebra k B] [Algebra k A] (T : BimodComplex k B A)
    (X : BComplex k A) (Z : BComplex k B) : Prop :=
  ∃ e : ∀ n : ℤ, (Z.obj n).carrier ≃ₗ[B] (tensorComplexObj T X n).carrier,
    ∀ (n : ℤ) (p : Finset.Icc T.lo T.hi)
      (t : (T.obj p.1).carrier) (x : (X.obj (n - p.1)).carrier),
      e (n + 1) (Z.d n ((e n).symm (tensorPure T X n p t x))) =
        (if hp : p.1 + 1 ∈ Finset.Icc T.lo T.hi then
          tensorPure T X (n + 1) ⟨p.1 + 1, hp⟩ ((T.d p.1).toFun t)
            ((add_sub_add_right_eq_sub n p.1 1).symm ▸ x)
        else 0) +
        koszulSign k p.1 •
          tensorPure T X (n + 1) p t ((sub_add_eq_add_sub n p.1 1) ▸ X.d (n - p.1) x)

/-- A two-sided tilting complex `T` of finite-dimensional `B-A`-bimodules in the sense of
Rickard (1991, Corollary 5.5) together with its induced homotopy equivalence `G = T ⊗_A -`:
each term `T^p` is projective as a left `B`-module and as a right `A`-module, and `G` is a
`k`-linear triangulated equivalence `K^b(A-mod) ≃ K^b(B-mod)` descending to `D^b` whose
action on objects is given by `T ⊗_A X`. -/
def IsTwoSidedTilting {k B A : Type} [Field k] [Ring B] [Ring A]
    [Algebra k B] [Algebra k A] (T : BimodComplex k B A) (G : KbTriEquiv k A B) : Prop :=
  (∀ p : ℤ, Module.Projective B (T.obj p).carrier ∧
    Module.Projective Aᵐᵒᵖ (T.obj p).carrier) ∧
  (∀ X : BComplex k A, IsTensorComplex T X (G.obj X))

/-- MathOverflow 481811: for any finite-dimensional selfinjective `k`-algebras `A, B` and any
`k`-linear triangulated equivalence `F : K^b(A-mod) ≃ K^b(B-mod)` descending to a derived
equivalence `D^b(A-mod) ≃ D^b(B-mod)`, does there exist a two-sided tilting complex `T`
whose induced homotopy equivalence `G = T ⊗_A -` agrees on objects (up to homotopy
equivalence in `K^b(B-mod)`) with `F`? -/
theorem main :
    ∀ (k : Type) [Field k]
      (A B : Type) [Ring A] [Ring B] [Algebra k A] [Algebra k B]
      [FiniteDimensional k A] [FiniteDimensional k B]
      [Module.Injective A A] [Module.Injective Aᵐᵒᵖ A]
      [Module.Injective B B] [Module.Injective Bᵐᵒᵖ B]
      (F : KbTriEquiv k A B),
      ∃ (T : BimodComplex k B A) (G : KbTriEquiv k A B),
        IsTwoSidedTilting T G ∧
        ∀ X : BComplex k A, HomotopyEquiv (G.obj X) (F.obj X) := by
  sorry

end OMA.S_mo_481811
