import Mathlib

/-!
# Tensor Product of Injective and Projective Resolutions over Finite-Dimensional Algebras

Let `k` be a field and let `A` be a finite-dimensional `k`-algebra. Let `M` be a left
`A`-module and `N` be a right `A`-module (modeled as a left `Aᵐᵒᵖ`-module).

Given:
1. an injective resolution `E₁` of `M` over `A` and an injective resolution `E₂` of `N` over `Aᵐᵒᵖ`,
   their total cochain complex `E₁ ⊗[k] E₂` is an injective resolution of `M ⊗[k] N` as an
   `(A ⊗[k] Aᵐᵒᵖ)`-module (`A`-`A`-bimodule);
2. a projective resolution `P₁` of `M` over `A` and a projective resolution `P₂` of `N` over `Aᵐᵒᵖ`,
   their total chain complex `P₁ ⊗[k] P₂` is a projective resolution of `M ⊗[k] N` as an
   `(A ⊗[k] Aᵐᵒᵖ)`-module (`A`-`A`-bimodule).
-/

universe u

namespace OMA.S_mo_347647

open scoped TensorProduct

section Bimodule

/-- Left `A`-action on `X ⊗[k] Y` acting on the first tensor factor. -/
noncomputable def leftActionHom (k A X Y : Type*) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y] [Module A X]
    [IsScalarTower k A X] : A →ₐ[k] Module.End k (X ⊗[k] Y) where
  toFun a := TensorProduct.map (Algebra.lsmul k k X a) LinearMap.id
  map_one' := by
    ext x y
    simp
  map_mul' a₁ a₂ := by
    ext x y
    simp
  map_zero' := by
    ext x y
    simp
  map_add' a₁ a₂ := by
    ext x y
    simp [TensorProduct.add_tmul]
  commutes' c := by
    ext x y
    simp [TensorProduct.smul_tmul']

/-- Right `B`-action (as left `B`-action) on `X ⊗[k] Y` acting on the second tensor factor. -/
noncomputable def rightActionHom (k B X Y : Type*) [CommRing k] [Ring B] [Algebra k B]
    [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y] [Module B Y]
    [IsScalarTower k B Y] : B →ₐ[k] Module.End k (X ⊗[k] Y) where
  toFun b := TensorProduct.map LinearMap.id (Algebra.lsmul k k Y b)
  map_one' := by
    ext x y
    simp
  map_mul' b₁ b₂ := by
    ext x y
    simp
  map_zero' := by
    ext x y
    simp
  map_add' b₁ b₂ := by
    ext x y
    simp [TensorProduct.tmul_add]
  commutes' c := by
    ext x y
    simp

/-- Induced `(A ⊗[k] B)`-algebra action on `X ⊗[k] Y`. -/
noncomputable def bimodActionHom (k A B X Y : Type*) [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y]
    [Module A X] [Module B Y] [IsScalarTower k A X] [IsScalarTower k B Y] :
    (A ⊗[k] B) →ₐ[k] Module.End k (X ⊗[k] Y) :=
  Algebra.TensorProduct.lift (leftActionHom k A X Y) (rightActionHom k B X Y) fun a b => by
    ext x y
    simp [leftActionHom, rightActionHom]

/-- Wrapper equipping `X ⊗[k] Y` with the standard `(A ⊗[k] B)`-module structure
`(a ⊗ₜ b) • (x ⊗ₜ y) = (a • x) ⊗ₜ (b • y)`, avoiding typeclass diamonds on `X ⊗[k] Y`. -/
structure TensorBimod (k A B X Y : Type*) [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] [Module A X] [Module B Y]
    [IsScalarTower k A X] [IsScalarTower k B Y] where
  /-- The underlying element of `X ⊗[k] Y`. -/
  toTensor : X ⊗[k] Y

namespace TensorBimod

variable {k A B X Y : Type*} [CommRing k] [Ring A] [Ring B]
  [Algebra k A] [Algebra k B] [AddCommGroup X] [AddCommGroup Y]
  [Module k X] [Module k Y] [Module A X] [Module B Y]
  [IsScalarTower k A X] [IsScalarTower k B Y]

instance instZero : Zero (TensorBimod k A B X Y) := ⟨⟨0⟩⟩
instance instAdd : Add (TensorBimod k A B X Y) := ⟨fun z w => ⟨z.toTensor + w.toTensor⟩⟩
instance instNeg : Neg (TensorBimod k A B X Y) := ⟨fun z => ⟨-z.toTensor⟩⟩
instance instSub : Sub (TensorBimod k A B X Y) := ⟨fun z w => ⟨z.toTensor - w.toTensor⟩⟩
instance instSMulNat : SMul ℕ (TensorBimod k A B X Y) := ⟨fun n z => ⟨n • z.toTensor⟩⟩
instance instSMulInt : SMul ℤ (TensorBimod k A B X Y) := ⟨fun n z => ⟨n • z.toTensor⟩⟩
instance instSMulK : SMul k (TensorBimod k A B X Y) := ⟨fun c z => ⟨c • z.toTensor⟩⟩
noncomputable instance instSMulTensor : SMul (A ⊗[k] B) (TensorBimod k A B X Y) :=
  ⟨fun r z => ⟨bimodActionHom k A B X Y r z.toTensor⟩⟩

instance instAddCommGroup : AddCommGroup (TensorBimod k A B X Y) :=
  Function.Injective.addCommGroup TensorBimod.toTensor (fun z w h => by cases z; cases w; cases h; rfl)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instModuleK : Module k (TensorBimod k A B X Y) :=
  Function.Injective.module k
    { toFun := TensorBimod.toTensor, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun z w h => by cases z; cases w; cases h; rfl) (fun _ _ => rfl)

noncomputable instance instModuleTensor : Module (A ⊗[k] B) (TensorBimod k A B X Y) where
  one_smul z := congrArg TensorBimod.mk (by
    change bimodActionHom k A B X Y 1 z.toTensor = z.toTensor
    rw [map_one]
    rfl)
  mul_smul r₁ r₂ z := congrArg TensorBimod.mk (by
    change bimodActionHom k A B X Y (r₁ * r₂) z.toTensor =
      bimodActionHom k A B X Y r₁ (bimodActionHom k A B X Y r₂ z.toTensor)
    rw [map_mul]
    rfl)
  smul_zero r := congrArg TensorBimod.mk (by
    change bimodActionHom k A B X Y r 0 = 0
    rw [map_zero])
  smul_add r z w := congrArg TensorBimod.mk (by
    change bimodActionHom k A B X Y r (z.toTensor + w.toTensor) =
      bimodActionHom k A B X Y r z.toTensor + bimodActionHom k A B X Y r w.toTensor
    rw [map_add])
  add_smul r₁ r₂ z := congrArg TensorBimod.mk (by
    change bimodActionHom k A B X Y (r₁ + r₂) z.toTensor =
      bimodActionHom k A B X Y r₁ z.toTensor + bimodActionHom k A B X Y r₂ z.toTensor
    rw [map_add]
    rfl)
  zero_smul z := congrArg TensorBimod.mk (by
    change bimodActionHom k A B X Y 0 z.toTensor = 0
    rw [map_zero]
    rfl)

instance instIsScalarTower : IsScalarTower k (A ⊗[k] B) (TensorBimod k A B X Y) where
  smul_assoc c r z := congrArg TensorBimod.mk (by
    change bimodActionHom k A B X Y (c • r) z.toTensor =
      c • bimodActionHom k A B X Y r z.toTensor
    rw [map_smul]
    rfl)

private noncomputable def mapK {X' Y' : Type*}
    [AddCommGroup X'] [AddCommGroup Y'] [Module k X'] [Module k Y']
    [Module A X'] [Module B Y'] [IsScalarTower k A X'] [IsScalarTower k B Y']
    (f : X →ₗ[A] X') (g : Y →ₗ[B] Y') :
    TensorBimod k A B X Y →ₗ[k] TensorBimod k A B X' Y' where
  toFun z := ⟨TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) z.toTensor⟩
  map_add' z w := congrArg TensorBimod.mk (by
    change TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) (z.toTensor + w.toTensor) =
      TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) z.toTensor +
      TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) w.toTensor
    rw [map_add])
  map_smul' c z := congrArg TensorBimod.mk (by
    change TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) (c • z.toTensor) =
      c • TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) z.toTensor
    rw [map_smul])

/-- Tensor product of an `A`-linear map and a `B`-linear map as an `(A ⊗[k] B)`-linear map
between `TensorBimod` wrappers. -/
noncomputable def map {X' Y' : Type*}
    [AddCommGroup X'] [AddCommGroup Y'] [Module k X'] [Module k Y']
    [Module A X'] [Module B Y'] [IsScalarTower k A X'] [IsScalarTower k B Y']
    (f : X →ₗ[A] X') (g : Y →ₗ[B] Y') :
    TensorBimod k A B X Y →ₗ[A ⊗[k] B] TensorBimod k A B X' Y' where
  toFun z := mapK f g z
  map_add' z w := map_add (mapK f g) z w
  map_smul' r z := by
    have htmul : ∀ (a : A) (b : B) (w : TensorBimod k A B X Y),
        mapK f g ((a ⊗ₜ[k] b) • w) = (a ⊗ₜ[k] b) • mapK f g w := by
      intro a b w
      obtain ⟨t⟩ := w
      induction t using TensorProduct.induction_on with
      | zero =>
        change mapK f g ((a ⊗ₜ[k] b) • (0 : TensorBimod k A B X Y)) =
          (a ⊗ₜ[k] b) • mapK f g (0 : TensorBimod k A B X Y)
        simp only [smul_zero, map_zero]
      | tmul x y =>
        refine congrArg TensorBimod.mk ?_
        change TensorProduct.map (f.restrictScalars k) (g.restrictScalars k)
          (bimodActionHom k A B X Y (a ⊗ₜ[k] b) (x ⊗ₜ[k] y)) =
          bimodActionHom k A B X' Y' (a ⊗ₜ[k] b) (f x ⊗ₜ[k] g y)
        simp [bimodActionHom, leftActionHom, rightActionHom]
      | add u v ihu ihv =>
        have hmk : (⟨u + v⟩ : TensorBimod k A B X Y) = ⟨u⟩ + ⟨v⟩ := rfl
        rw [hmk, smul_add, map_add, ihu, ihv, map_add, smul_add]
    dsimp
    induction r using TensorProduct.induction_on with
    | zero =>
      change mapK f g ((0 : A ⊗[k] B) • z) = (0 : A ⊗[k] B) • mapK f g z
      rw [zero_smul, map_zero, zero_smul]
    | tmul a b => exact htmul a b z
    | add r₁ r₂ ih₁ ih₂ =>
      simp only [add_smul, map_add, ih₁, ih₂]

end TensorBimod

end Bimodule

section Complexes

/-- Non-negative `ℕ`-indexed cochain complex of `R`-modules over `k`. -/
structure CochainComplex (k R : Type u) [CommRing k] [Ring R] [Algebra k R] where
  /-- Cochain object in degree `n`. -/
  obj : ℕ → Type u
  /-- Abelian group structure on `obj n`. -/
  addCommGroup : ∀ n, AddCommGroup (obj n)
  /-- `k`-vector space structure on `obj n`. -/
  moduleK : ∀ n, Module k (obj n)
  /-- `R`-module structure on `obj n`. -/
  moduleR : ∀ n, Module R (obj n)
  /-- Compatibility of `k`- and `R`-actions on `obj n`. -/
  scalarTower : ∀ n, IsScalarTower k R (obj n)
  /-- Coboundary map `d^n : obj n →ₗ[R] obj (n + 1)`. -/
  d : ∀ n, @LinearMap R R _ _ (RingHom.id R) (obj n) (obj (n + 1))
    (addCommGroup n).toAddCommMonoid (addCommGroup (n + 1)).toAddCommMonoid
    (moduleR n) (moduleR (n + 1))
  /-- Differential squares to zero: `d (n + 1) ∘ d n = 0`. -/
  d_comp : ∀ n x, d (n + 1) (d n x) = 0

instance instCochainAddCommGroup {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (E : CochainComplex k R) (n : ℕ) : AddCommGroup (E.obj n) :=
  E.addCommGroup n

instance instCochainModuleK {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (E : CochainComplex k R) (n : ℕ) : Module k (E.obj n) :=
  E.moduleK n

instance instCochainModuleR {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (E : CochainComplex k R) (n : ℕ) : Module R (E.obj n) :=
  E.moduleR n

instance instCochainScalarTower {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (E : CochainComplex k R) (n : ℕ) : IsScalarTower k R (E.obj n) :=
  E.scalarTower n

/-- Non-negative `ℕ`-indexed chain complex of `R`-modules over `k`. -/
structure ChainComplex (k R : Type u) [CommRing k] [Ring R] [Algebra k R] where
  /-- Chain object in degree `n`. -/
  obj : ℕ → Type u
  /-- Abelian group structure on `obj n`. -/
  addCommGroup : ∀ n, AddCommGroup (obj n)
  /-- `k`-vector space structure on `obj n`. -/
  moduleK : ∀ n, Module k (obj n)
  /-- `R`-module structure on `obj n`. -/
  moduleR : ∀ n, Module R (obj n)
  /-- Compatibility of `k`- and `R`-actions on `obj n`. -/
  scalarTower : ∀ n, IsScalarTower k R (obj n)
  /-- Boundary map `d_n : obj (n + 1) →ₗ[R] obj n`. -/
  d : ∀ n, @LinearMap R R _ _ (RingHom.id R) (obj (n + 1)) (obj n)
    (addCommGroup (n + 1)).toAddCommMonoid (addCommGroup n).toAddCommMonoid
    (moduleR (n + 1)) (moduleR n)
  /-- Differential squares to zero: `d n ∘ d (n + 1) = 0`. -/
  d_comp : ∀ n x, d n (d (n + 1) x) = 0

instance instChainAddCommGroup {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (P : ChainComplex k R) (n : ℕ) : AddCommGroup (P.obj n) :=
  P.addCommGroup n

instance instChainModuleK {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (P : ChainComplex k R) (n : ℕ) : Module k (P.obj n) :=
  P.moduleK n

instance instChainModuleR {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (P : ChainComplex k R) (n : ℕ) : Module R (P.obj n) :=
  P.moduleR n

instance instChainScalarTower {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (P : ChainComplex k R) (n : ℕ) : IsScalarTower k R (P.obj n) :=
  P.scalarTower n

/-- Predicate that `(E, ε)` is an injective resolution of the `R`-module `M`. -/
def IsInjectiveResolution {k R M : Type u} [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (E : CochainComplex k R) (ε : M →ₗ[R] E.obj 0) : Prop :=
  (∀ n, Module.Injective R (E.obj n)) ∧
  Function.Injective ε ∧
  LinearMap.range ε = LinearMap.ker (E.d 0) ∧
  (∀ n, LinearMap.range (E.d n) = LinearMap.ker (E.d (n + 1)))

/-- Predicate that `(P, π)` is a projective resolution of the `R`-module `M`. -/
def IsProjectiveResolution {k R M : Type u} [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (P : ChainComplex k R) (π : P.obj 0 →ₗ[R] M) : Prop :=
  (∀ n, Module.Projective R (P.obj n)) ∧
  Function.Surjective π ∧
  LinearMap.range (P.d 0) = LinearMap.ker π ∧
  (∀ n, LinearMap.range (P.d (n + 1)) = LinearMap.ker (P.d n))

end Complexes

section TotalComplexes

section Cochain

/-- Bigraded ambient direct sum `⨁_{p,q} TensorBimod (E₁^p) (E₂^q)`. -/
abbrev CochainAmbient {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (E₁ : CochainComplex k A) (E₂ : CochainComplex k Aᵐᵒᵖ) :=
  Π₀ pq : ℕ × ℕ, TensorBimod k A Aᵐᵒᵖ (E₁.obj pq.1) (E₂.obj pq.2)

/-- Degree-`n` summand `⨁_{p+q=n} E₁^p ⊗[k] E₂^q` as an `(A ⊗[k] Aᵐᵒᵖ)`-submodule. -/
def totalCochainTerm {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (E₁ : CochainComplex k A) (E₂ : CochainComplex k Aᵐᵒᵖ) (n : ℕ) :
    Submodule (A ⊗[k] Aᵐᵒᵖ) (CochainAmbient E₁ E₂) where
  carrier := {x | ∀ pq : ℕ × ℕ, pq.1 + pq.2 ≠ n → x pq = 0}
  add_mem' hx hy pq hpq := by simp [hx pq hpq, hy pq hpq]
  zero_mem' pq _ := rfl
  smul_mem' r x hx pq hpq := by simp [hx pq hpq]

/-- Total coboundary on the ambient bigraded sum:
`d (single (p, q) z) = single (p + 1, q) ((d₁ p ⊗ id) z) + (-1)^p • single (p, q + 1) ((id ⊗ d₂ q) z)`. -/
noncomputable def totalCochainDiffAmbient {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (E₁ : CochainComplex k A) (E₂ : CochainComplex k Aᵐᵒᵖ) :
    CochainAmbient E₁ E₂ →ₗ[A ⊗[k] Aᵐᵒᵖ] CochainAmbient E₁ E₂ :=
  DFinsupp.lsum ℕ fun pq =>
    (DFinsupp.lsingle (pq.1 + 1, pq.2)).comp
      (TensorBimod.map (E₁.d pq.1) LinearMap.id) +
    ((-1 : ℤ) ^ pq.1) •
      ((DFinsupp.lsingle (pq.1, pq.2 + 1)).comp
        (TensorBimod.map LinearMap.id (E₂.d pq.2)))

/-- Degree-`n` differential on `totalCochainTerm`. -/
private noncomputable def totalCochainDiff {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (E₁ : CochainComplex k A) (E₂ : CochainComplex k Aᵐᵒᵖ) (n : ℕ) :
    totalCochainTerm E₁ E₂ n →ₗ[A ⊗[k] Aᵐᵒᵖ] totalCochainTerm E₁ E₂ (n + 1) where
  toFun x := ⟨totalCochainDiffAmbient E₁ E₂ x.1, by
    have hsingle : ∀ (pq : ℕ × ℕ) (z : TensorBimod k A Aᵐᵒᵖ (E₁.obj pq.1) (E₂.obj pq.2)),
        totalCochainDiffAmbient E₁ E₂ (DFinsupp.single pq z) =
          DFinsupp.single (pq.1 + 1, pq.2)
            (TensorBimod.map (E₁.d pq.1) (LinearMap.id : E₂.obj pq.2 →ₗ[Aᵐᵒᵖ] E₂.obj pq.2) z) +
          ((-1 : ℤ) ^ pq.1) •
            DFinsupp.single (pq.1, pq.2 + 1)
              (TensorBimod.map (LinearMap.id : E₁.obj pq.1 →ₗ[A] E₁.obj pq.1) (E₂.d pq.2) z) :=
      fun pq z => by simp [totalCochainDiffAmbient]
    have hmem : ∀ {m : ℕ} {y : CochainAmbient E₁ E₂},
        y ∈ totalCochainTerm E₁ E₂ m →
        totalCochainDiffAmbient E₁ E₂ y ∈ totalCochainTerm E₁ E₂ (m + 1) := by
      intro m y hy
      induction y using DFinsupp.induction with
      | h0 => simp only [map_zero, Submodule.zero_mem]
      | ha pq z y₀ hne hzero ih =>
        have hsum : pq.1 + pq.2 = m := by
          by_contra hne_sum
          have h0 := hy pq hne_sum
          simp [hne] at h0
          exact hzero h0
        have hy₀ : y₀ ∈ totalCochainTerm E₁ E₂ m := by
          intro pq' hpq'
          have hval := hy pq' hpq'
          by_cases heq : pq' = pq
          · subst heq; exact hne
          · rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne heq, zero_add] at hval
            exact hval
        rw [map_add]
        refine Submodule.add_mem _ ?_ (ih hy₀)
        rw [hsingle]
        refine Submodule.add_mem _ ?_ ?_
        · intro pq' hpq'
          rw [DFinsupp.single_apply]
          split_ifs with heq
          · subst heq; omega
          · rfl
        · intro pq' hpq'
          rw [DFinsupp.coe_smul, Pi.smul_apply, DFinsupp.single_apply]
          split_ifs with heq
          · subst heq; omega
          · simp only [smul_zero]
    exact hmem x.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

/-- Total cochain complex `E₁ ⊗[k] E₂` of two cochain complexes over `A` and `Aᵐᵒᵖ`. -/
noncomputable def tensorCochain {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (E₁ : CochainComplex k A) (E₂ : CochainComplex k Aᵐᵒᵖ) :
    CochainComplex k (A ⊗[k] Aᵐᵒᵖ) where
  obj n := totalCochainTerm E₁ E₂ n
  addCommGroup n := inferInstance
  moduleK n := inferInstance
  moduleR n := inferInstance
  scalarTower n := inferInstance
  d n := totalCochainDiff E₁ E₂ n
  d_comp _n x := Subtype.ext (by
    change totalCochainDiffAmbient E₁ E₂ (totalCochainDiffAmbient E₁ E₂ x.1) = 0
    have hsingle : ∀ (pq : ℕ × ℕ) (z : TensorBimod k A Aᵐᵒᵖ (E₁.obj pq.1) (E₂.obj pq.2)),
        totalCochainDiffAmbient E₁ E₂ (DFinsupp.single pq z) =
          DFinsupp.single (pq.1 + 1, pq.2)
            (TensorBimod.map (E₁.d pq.1) (LinearMap.id : E₂.obj pq.2 →ₗ[Aᵐᵒᵖ] E₂.obj pq.2) z) +
          ((-1 : ℤ) ^ pq.1) •
            DFinsupp.single (pq.1, pq.2 + 1)
              (TensorBimod.map (LinearMap.id : E₁.obj pq.1 →ₗ[A] E₁.obj pq.1) (E₂.d pq.2) z) :=
      fun pq z => by simp [totalCochainDiffAmbient]
    have hsingle_comp : ∀ (pq : ℕ × ℕ) (z : TensorBimod k A Aᵐᵒᵖ (E₁.obj pq.1) (E₂.obj pq.2)),
        totalCochainDiffAmbient E₁ E₂ (totalCochainDiffAmbient E₁ E₂ (DFinsupp.single pq z)) = 0 := by
      intro pq z
      obtain ⟨t⟩ := z
      induction t using TensorProduct.induction_on with
      | zero =>
        have hz : (⟨(0 : E₁.obj pq.1 ⊗[k] E₂.obj pq.2)⟩ :
            TensorBimod k A Aᵐᵒᵖ (E₁.obj pq.1) (E₂.obj pq.2)) = 0 := rfl
        simp only [hz, DFinsupp.single_zero, map_zero]
      | tmul u v =>
        rw [hsingle, map_add, map_zsmul]
        change totalCochainDiffAmbient E₁ E₂
            (DFinsupp.single (pq.1 + 1, pq.2) ⟨E₁.d pq.1 u ⊗ₜ[k] v⟩) +
          (-1 : ℤ) ^ pq.1 •
            totalCochainDiffAmbient E₁ E₂
              (DFinsupp.single (pq.1, pq.2 + 1) ⟨u ⊗ₜ[k] E₂.d pq.2 v⟩) = 0
        rw [hsingle, hsingle]
        have h00 : (⟨0 ⊗ₜ[k] v⟩ : TensorBimod k A Aᵐᵒᵖ (E₁.obj (pq.1 + 2)) (E₂.obj pq.2)) = 0 :=
          congrArg TensorBimod.mk (TensorProduct.zero_tmul _ _)
        have h01 : (⟨u ⊗ₜ[k] (0 : E₂.obj (pq.2 + 2))⟩ :
            TensorBimod k A Aᵐᵒᵖ (E₁.obj pq.1) (E₂.obj (pq.2 + 2))) = 0 :=
          congrArg TensorBimod.mk (TensorProduct.tmul_zero _ _)
        have hmap1 : TensorBimod.map (E₁.d (pq.1 + 1))
            (LinearMap.id : E₂.obj pq.2 →ₗ[Aᵐᵒᵖ] E₂.obj pq.2)
            ⟨E₁.d pq.1 u ⊗ₜ[k] v⟩ = 0 := by
          change (⟨E₁.d (pq.1 + 1) (E₁.d pq.1 u) ⊗ₜ[k] v⟩ :
            TensorBimod k A Aᵐᵒᵖ (E₁.obj (pq.1 + 2)) (E₂.obj pq.2)) = 0
          rw [E₁.d_comp]
          exact h00
        have hmap2 : TensorBimod.map (LinearMap.id : E₁.obj pq.1 →ₗ[A] E₁.obj pq.1)
            (E₂.d (pq.2 + 1))
            ⟨u ⊗ₜ[k] E₂.d pq.2 v⟩ = 0 := by
          change (⟨u ⊗ₜ[k] E₂.d (pq.2 + 1) (E₂.d pq.2 v)⟩ :
            TensorBimod k A Aᵐᵒᵖ (E₁.obj pq.1) (E₂.obj (pq.2 + 2))) = 0
          rw [E₂.d_comp]
          exact h01
        rw [hmap1, hmap2, DFinsupp.single_zero, DFinsupp.single_zero, smul_zero, zero_add, add_zero]
        dsimp only
        have hsign : (-1 : ℤ) ^ (pq.1 + 1) + (-1 : ℤ) ^ pq.1 = 0 := by rw [pow_succ]; ring
        have heq1 : TensorBimod.map (LinearMap.id : E₁.obj (pq.1 + 1) →ₗ[A] E₁.obj (pq.1 + 1))
            (E₂.d pq.2) ⟨E₁.d pq.1 u ⊗ₜ[k] v⟩ =
            ⟨E₁.d pq.1 u ⊗ₜ[k] E₂.d pq.2 v⟩ := rfl
        have heq2 : TensorBimod.map (E₁.d pq.1)
            (LinearMap.id : E₂.obj (pq.2 + 1) →ₗ[Aᵐᵒᵖ] E₂.obj (pq.2 + 1))
            ⟨u ⊗ₜ[k] E₂.d pq.2 v⟩ =
            ⟨E₁.d pq.1 u ⊗ₜ[k] E₂.d pq.2 v⟩ := rfl
        rw [heq1, heq2, ← add_zsmul, hsign, zero_zsmul]
      | add a b iha ihb =>
        have hmk : (⟨a + b⟩ : TensorBimod k A Aᵐᵒᵖ (E₁.obj pq.1) (E₂.obj pq.2)) =
            ⟨a⟩ + ⟨b⟩ := rfl
        rw [hmk, DFinsupp.single_add, map_add, map_add, iha, ihb, add_zero]
    generalize x.1 = y
    induction y using DFinsupp.induction with
    | h0 => simp only [map_zero]
    | ha pq z _ _ _ ih =>
      rw [map_add, map_add, ih, add_zero]
      exact hsingle_comp pq z)

/-- Augmentation `M ⊗[k] N → (E₁ ⊗[k] E₂)⁰` induced by `ε₁` and `ε₂`. -/
noncomputable def tensorCochainAug {k A M N : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N] [Module A M] [Module Aᵐᵒᵖ N]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    (E₁ : CochainComplex k A) (E₂ : CochainComplex k Aᵐᵒᵖ)
    (ε₁ : M →ₗ[A] E₁.obj 0) (ε₂ : N →ₗ[Aᵐᵒᵖ] E₂.obj 0) :
    TensorBimod k A Aᵐᵒᵖ M N →ₗ[A ⊗[k] Aᵐᵒᵖ] (tensorCochain E₁ E₂).obj 0 where
  toFun z :=
    ⟨DFinsupp.single (0, 0) (TensorBimod.map ε₁ ε₂ z), fun pq hpq =>
      DFinsupp.single_eq_of_ne fun h => hpq (by subst h; rfl)⟩
  map_add' z w := Subtype.ext (by
    dsimp
    rw [map_add, DFinsupp.single_add]
    rfl)
  map_smul' r z := Subtype.ext (by
    dsimp
    rw [map_smul, DFinsupp.single_smul]
    rfl)

end Cochain

section Chain

/-- Bigraded ambient direct sum `⨁_{p,q} TensorBimod (P₁_p) (P₂_q)`. -/
abbrev ChainAmbient {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ) :=
  Π₀ pq : ℕ × ℕ, TensorBimod k A Aᵐᵒᵖ (P₁.obj pq.1) (P₂.obj pq.2)

/-- Degree-`n` summand `⨁_{p+q=n} P₁_p ⊗[k] P₂_q` as an `(A ⊗[k] Aᵐᵒᵖ)`-submodule. -/
def totalChainTerm {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ) (n : ℕ) :
    Submodule (A ⊗[k] Aᵐᵒᵖ) (ChainAmbient P₁ P₂) where
  carrier := {x | ∀ pq : ℕ × ℕ, pq.1 + pq.2 ≠ n → x pq = 0}
  add_mem' hx hy pq hpq := by simp [hx pq hpq, hy pq hpq]
  zero_mem' pq _ := rfl
  smul_mem' r x hx pq hpq := by simp [hx pq hpq]

/-- Horizontal boundary component on degree `(p, q)` (zero when `p = 0`). -/
noncomputable def totalChainHorizSingle {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ) :
    ∀ pq : ℕ × ℕ,
      TensorBimod k A Aᵐᵒᵖ (P₁.obj pq.1) (P₂.obj pq.2) →ₗ[A ⊗[k] Aᵐᵒᵖ] ChainAmbient P₁ P₂
  | (0, _) => 0
  | (p + 1, q) => (DFinsupp.lsingle (p, q)).comp (TensorBimod.map (P₁.d p) LinearMap.id)

/-- Vertical boundary component on degree `(p, q)` with Koszul sign `(-1)^p` (zero when `q = 0`). -/
noncomputable def totalChainVertSingle {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ) :
    ∀ pq : ℕ × ℕ,
      TensorBimod k A Aᵐᵒᵖ (P₁.obj pq.1) (P₂.obj pq.2) →ₗ[A ⊗[k] Aᵐᵒᵖ] ChainAmbient P₁ P₂
  | (_, 0) => 0
  | (p, q + 1) =>
    ((-1 : ℤ) ^ p) •
      ((DFinsupp.lsingle (p, q)).comp (TensorBimod.map LinearMap.id (P₂.d q)))

/-- Total boundary on the ambient bigraded sum. -/
noncomputable def totalChainDiffAmbient {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ) :
    ChainAmbient P₁ P₂ →ₗ[A ⊗[k] Aᵐᵒᵖ] ChainAmbient P₁ P₂ :=
  DFinsupp.lsum ℕ fun pq =>
    totalChainHorizSingle P₁ P₂ pq + totalChainVertSingle P₁ P₂ pq

/-- Degree-`n` boundary on `totalChainTerm`. -/
private noncomputable def totalChainDiff {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ) (n : ℕ) :
    totalChainTerm P₁ P₂ (n + 1) →ₗ[A ⊗[k] Aᵐᵒᵖ] totalChainTerm P₁ P₂ n where
  toFun x := ⟨totalChainDiffAmbient P₁ P₂ x.1, by
    have hsingle : ∀ (pq : ℕ × ℕ) (z : TensorBimod k A Aᵐᵒᵖ (P₁.obj pq.1) (P₂.obj pq.2)),
        totalChainDiffAmbient P₁ P₂ (DFinsupp.single pq z) =
          totalChainHorizSingle P₁ P₂ pq z + totalChainVertSingle P₁ P₂ pq z :=
      fun pq z => by simp [totalChainDiffAmbient]
    have hmem : ∀ {m : ℕ} {y : ChainAmbient P₁ P₂},
        y ∈ totalChainTerm P₁ P₂ (m + 1) →
        totalChainDiffAmbient P₁ P₂ y ∈ totalChainTerm P₁ P₂ m := by
      intro m y hy
      induction y using DFinsupp.induction with
      | h0 => simp only [map_zero, Submodule.zero_mem]
      | ha pq z y₀ hne hzero ih =>
        have hsum : pq.1 + pq.2 = m + 1 := by
          by_contra hne_sum
          have h0 := hy pq hne_sum
          simp [hne] at h0
          exact hzero h0
        have hy₀ : y₀ ∈ totalChainTerm P₁ P₂ (m + 1) := by
          intro pq' hpq'
          have hval := hy pq' hpq'
          by_cases heq : pq' = pq
          · subst heq; exact hne
          · rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne heq, zero_add] at hval
            exact hval
        rw [map_add]
        refine Submodule.add_mem _ ?_ (ih hy₀)
        rw [hsingle]
        refine Submodule.add_mem _ ?_ ?_
        · rcases pq with ⟨p, q⟩
          cases p with
          | zero => simp only [totalChainHorizSingle, LinearMap.zero_apply, Submodule.zero_mem]
          | succ p =>
            intro pq' hpq'
            simp only [totalChainHorizSingle, LinearMap.coe_comp, Function.comp_apply,
              DFinsupp.lsingle_apply]
            rw [DFinsupp.single_apply]
            split_ifs with heq
            · subst heq; omega
            · rfl
        · rcases pq with ⟨p, q⟩
          cases q with
          | zero => simp only [totalChainVertSingle, LinearMap.zero_apply, Submodule.zero_mem]
          | succ q =>
            intro pq' hpq'
            simp only [totalChainVertSingle, LinearMap.smul_apply, LinearMap.coe_comp,
              Function.comp_apply, DFinsupp.lsingle_apply, DFinsupp.coe_smul, Pi.smul_apply]
            rw [DFinsupp.single_apply]
            split_ifs with heq
            · subst heq; omega
            · simp only [smul_zero]
    exact hmem x.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

/-- Total chain complex `P₁ ⊗[k] P₂` of two chain complexes over `A` and `Aᵐᵒᵖ`. -/
noncomputable def tensorChain {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ) :
    ChainComplex k (A ⊗[k] Aᵐᵒᵖ) where
  obj n := totalChainTerm P₁ P₂ n
  addCommGroup n := inferInstance
  moduleK n := inferInstance
  moduleR n := inferInstance
  scalarTower n := inferInstance
  d n := totalChainDiff P₁ P₂ n
  d_comp _n x := Subtype.ext (by
    change totalChainDiffAmbient P₁ P₂ (totalChainDiffAmbient P₁ P₂ x.1) = 0
    have hsingle : ∀ (pq : ℕ × ℕ) (z : TensorBimod k A Aᵐᵒᵖ (P₁.obj pq.1) (P₂.obj pq.2)),
        totalChainDiffAmbient P₁ P₂ (DFinsupp.single pq z) =
          totalChainHorizSingle P₁ P₂ pq z + totalChainVertSingle P₁ P₂ pq z :=
      fun pq z => by simp [totalChainDiffAmbient]
    have hsingle_tmul : ∀ (p q : ℕ) (u : P₁.obj p) (v : P₂.obj q),
        totalChainDiffAmbient P₁ P₂
          (totalChainDiffAmbient P₁ P₂ (DFinsupp.single (p, q) ⟨u ⊗ₜ[k] v⟩)) = 0 := by
      intro p q u v
      cases p with
      | zero =>
        cases q with
        | zero =>
          simp only [hsingle, totalChainHorizSingle, totalChainVertSingle, LinearMap.zero_apply,
            add_zero, map_zero]
        | succ q =>
          rw [hsingle]
          simp only [totalChainHorizSingle, LinearMap.zero_apply, zero_add]
          cases q with
          | zero =>
            simp only [totalChainVertSingle, LinearMap.coe_comp,
              Function.comp_apply, DFinsupp.lsingle_apply, pow_zero, one_smul, hsingle,
              totalChainHorizSingle, LinearMap.zero_apply, add_zero]
          | succ q =>
            simp only [totalChainVertSingle, LinearMap.coe_comp,
              Function.comp_apply, DFinsupp.lsingle_apply, pow_zero, one_smul]
            rw [hsingle]
            have hmap : TensorBimod.map (LinearMap.id : P₁.obj 0 →ₗ[A] P₁.obj 0) (P₂.d q)
                (TensorBimod.map (LinearMap.id : P₁.obj 0 →ₗ[A] P₁.obj 0) (P₂.d (q + 1))
                  ⟨u ⊗ₜ[k] v⟩) = 0 := by
              change (⟨u ⊗ₜ[k] P₂.d q (P₂.d (q + 1) v)⟩ :
                TensorBimod k A Aᵐᵒᵖ (P₁.obj 0) (P₂.obj q)) = 0
              rw [P₂.d_comp]
              exact congrArg TensorBimod.mk (TensorProduct.tmul_zero _ _)
            simp only [totalChainHorizSingle, totalChainVertSingle, LinearMap.zero_apply,
              LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply,
              hmap, DFinsupp.single_zero, smul_zero, add_zero]
      | succ p =>
        cases q with
        | zero =>
          rw [hsingle]
          simp only [totalChainVertSingle, LinearMap.zero_apply, add_zero]
          cases p with
          | zero =>
            simp only [totalChainHorizSingle, LinearMap.coe_comp, Function.comp_apply,
              DFinsupp.lsingle_apply, hsingle, totalChainVertSingle, LinearMap.zero_apply,
              add_zero]
          | succ p =>
            simp only [totalChainHorizSingle, LinearMap.coe_comp, Function.comp_apply,
              DFinsupp.lsingle_apply]
            rw [hsingle]
            have hmap : TensorBimod.map (P₁.d p) (LinearMap.id : P₂.obj 0 →ₗ[Aᵐᵒᵖ] P₂.obj 0)
                (TensorBimod.map (P₁.d (p + 1)) (LinearMap.id : P₂.obj 0 →ₗ[Aᵐᵒᵖ] P₂.obj 0)
                  ⟨u ⊗ₜ[k] v⟩) = 0 := by
              change (⟨P₁.d p (P₁.d (p + 1) u) ⊗ₜ[k] v⟩ :
                TensorBimod k A Aᵐᵒᵖ (P₁.obj p) (P₂.obj 0)) = 0
              rw [P₁.d_comp]
              exact congrArg TensorBimod.mk (TensorProduct.zero_tmul _ _)
            simp only [totalChainHorizSingle, totalChainVertSingle, LinearMap.zero_apply,
              LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply, hmap,
              DFinsupp.single_zero, add_zero]
        | succ q =>
          rw [hsingle]
          simp only [totalChainHorizSingle, totalChainVertSingle, LinearMap.coe_comp,
            Function.comp_apply, DFinsupp.lsingle_apply, LinearMap.smul_apply]
          rw [map_add, map_zsmul, hsingle, hsingle]
          have hhoriz : totalChainHorizSingle P₁ P₂ (p, q + 1)
              (TensorBimod.map (P₁.d p) (LinearMap.id : P₂.obj (q + 1) →ₗ[Aᵐᵒᵖ] P₂.obj (q + 1))
                ⟨u ⊗ₜ[k] v⟩) = 0 := by
            cases p with
            | zero => simp only [totalChainHorizSingle, LinearMap.zero_apply]
            | succ p =>
              have hmap : TensorBimod.map (P₁.d p)
                  (LinearMap.id : P₂.obj (q + 1) →ₗ[Aᵐᵒᵖ] P₂.obj (q + 1))
                  (TensorBimod.map (P₁.d (p + 1))
                    (LinearMap.id : P₂.obj (q + 1) →ₗ[Aᵐᵒᵖ] P₂.obj (q + 1)) ⟨u ⊗ₜ[k] v⟩) = 0 := by
                change (⟨P₁.d p (P₁.d (p + 1) u) ⊗ₜ[k] v⟩ :
                  TensorBimod k A Aᵐᵒᵖ (P₁.obj p) (P₂.obj (q + 1))) = 0
                rw [P₁.d_comp]
                exact congrArg TensorBimod.mk (TensorProduct.zero_tmul _ _)
              simp only [totalChainHorizSingle, LinearMap.coe_comp, Function.comp_apply,
                DFinsupp.lsingle_apply, hmap, DFinsupp.single_zero]
          have hvert : totalChainVertSingle P₁ P₂ (p + 1, q)
              (TensorBimod.map (LinearMap.id : P₁.obj (p + 1) →ₗ[A] P₁.obj (p + 1)) (P₂.d q)
                ⟨u ⊗ₜ[k] v⟩) = 0 := by
            cases q with
            | zero => simp only [totalChainVertSingle, LinearMap.zero_apply]
            | succ q =>
              have hmap : TensorBimod.map (LinearMap.id : P₁.obj (p + 1) →ₗ[A] P₁.obj (p + 1))
                  (P₂.d q)
                  (TensorBimod.map (LinearMap.id : P₁.obj (p + 1) →ₗ[A] P₁.obj (p + 1))
                    (P₂.d (q + 1)) ⟨u ⊗ₜ[k] v⟩) = 0 := by
                change (⟨u ⊗ₜ[k] P₂.d q (P₂.d (q + 1) v)⟩ :
                  TensorBimod k A Aᵐᵒᵖ (P₁.obj (p + 1)) (P₂.obj q)) = 0
                rw [P₂.d_comp]
                exact congrArg TensorBimod.mk (TensorProduct.tmul_zero _ _)
              simp only [totalChainVertSingle, LinearMap.smul_apply, LinearMap.coe_comp,
                Function.comp_apply, DFinsupp.lsingle_apply, hmap, DFinsupp.single_zero, smul_zero]
          rw [hhoriz, hvert, zero_add, add_zero]
          simp only [totalChainVertSingle, totalChainHorizSingle, LinearMap.smul_apply,
            LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply]
          have heq1 : TensorBimod.map (LinearMap.id : P₁.obj p →ₗ[A] P₁.obj p) (P₂.d q)
              (TensorBimod.map (P₁.d p) (LinearMap.id : P₂.obj (q + 1) →ₗ[Aᵐᵒᵖ] P₂.obj (q + 1))
                ⟨u ⊗ₜ[k] v⟩) =
              ⟨P₁.d p u ⊗ₜ[k] P₂.d q v⟩ := rfl
          have heq2 : TensorBimod.map (P₁.d p) (LinearMap.id : P₂.obj q →ₗ[Aᵐᵒᵖ] P₂.obj q)
              (TensorBimod.map (LinearMap.id : P₁.obj (p + 1) →ₗ[A] P₁.obj (p + 1)) (P₂.d q)
                ⟨u ⊗ₜ[k] v⟩) =
              ⟨P₁.d p u ⊗ₜ[k] P₂.d q v⟩ := rfl
          have hsign : (-1 : ℤ) ^ p + (-1 : ℤ) ^ (p + 1) = 0 := by rw [pow_succ]; ring
          rw [heq1, heq2, ← add_zsmul, hsign, zero_zsmul]
    have hsingle_comp : ∀ (p q : ℕ) (z : TensorBimod k A Aᵐᵒᵖ (P₁.obj p) (P₂.obj q)),
        totalChainDiffAmbient P₁ P₂ (totalChainDiffAmbient P₁ P₂ (DFinsupp.single (p, q) z)) = 0 := by
      intro p q z
      obtain ⟨t⟩ := z
      induction t using TensorProduct.induction_on with
      | zero =>
        have hz : (⟨(0 : P₁.obj p ⊗[k] P₂.obj q)⟩ :
            TensorBimod k A Aᵐᵒᵖ (P₁.obj p) (P₂.obj q)) = 0 := rfl
        simp only [hz, DFinsupp.single_zero, map_zero]
      | tmul u v => exact hsingle_tmul p q u v
      | add a b iha ihb =>
        have hmk : (⟨a + b⟩ : TensorBimod k A Aᵐᵒᵖ (P₁.obj p) (P₂.obj q)) = ⟨a⟩ + ⟨b⟩ := rfl
        rw [hmk, DFinsupp.single_add, map_add, map_add, iha, ihb, add_zero]
    generalize x.1 = y
    induction y using DFinsupp.induction with
    | h0 => simp only [map_zero]
    | ha pq z _ _ _ ih =>
      rw [map_add, map_add, ih, add_zero]
      rcases pq with ⟨p, q⟩
      exact hsingle_comp p q z)

/-- Augmentation `(P₁ ⊗[k] P₂)₀ → M ⊗[k] N` induced by `π₁` and `π₂`. -/
noncomputable def tensorChainAug {k A M N : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N] [Module A M] [Module Aᵐᵒᵖ N]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ)
    (π₁ : P₁.obj 0 →ₗ[A] M) (π₂ : P₂.obj 0 →ₗ[Aᵐᵒᵖ] N) :
    (tensorChain P₁ P₂).obj 0 →ₗ[A ⊗[k] Aᵐᵒᵖ] TensorBimod k A Aᵐᵒᵖ M N where
  toFun x := TensorBimod.map π₁ π₂ (x.1 (0, 0))
  map_add' x y := by
    change TensorBimod.map π₁ π₂ (x.1 (0, 0) + y.1 (0, 0)) = _
    rw [map_add]
  map_smul' r x := by
    change TensorBimod.map π₁ π₂ (r • x.1 (0, 0)) = _
    rw [map_smul]
    rfl

end Chain

end TotalComplexes

/--
Main theorem (MO 347647): Let `A` be a finite-dimensional algebra over a field `k`,
`M` a left `A`-module, and `N` a right `A`-module (left `Aᵐᵒᵖ`-module).
1. The tensor product total cochain complex of an injective resolution of `M` over `A` and
   an injective resolution of `N` over `Aᵐᵒᵖ` is an injective resolution of `M ⊗[k] N`
   over `A ⊗[k] Aᵐᵒᵖ` (`A`-`A`-bimodules).
2. The tensor product total chain complex of a projective resolution of `M` over `A` and
   a projective resolution of `N` over `Aᵐᵒᵖ` is a projective resolution of `M ⊗[k] N`
   over `A ⊗[k] Aᵐᵒᵖ` (`A`-`A`-bimodules).
-/
theorem main :
    ∀ {k : Type u} [Field k]
      {A : Type u} [Ring A] [Algebra k A] [FiniteDimensional k A]
      {M : Type u} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
      {N : Type u} [AddCommGroup N] [Module k N] [Module Aᵐᵒᵖ N] [IsScalarTower k Aᵐᵒᵖ N],
    (∀ (E₁ : CochainComplex k A) (ε₁ : M →ₗ[A] E₁.obj 0)
        (E₂ : CochainComplex k Aᵐᵒᵖ) (ε₂ : N →ₗ[Aᵐᵒᵖ] E₂.obj 0),
        IsInjectiveResolution E₁ ε₁ →
        IsInjectiveResolution E₂ ε₂ →
        IsInjectiveResolution (tensorCochain E₁ E₂) (tensorCochainAug E₁ E₂ ε₁ ε₂)) ∧
    (∀ (P₁ : ChainComplex k A) (π₁ : P₁.obj 0 →ₗ[A] M)
        (P₂ : ChainComplex k Aᵐᵒᵖ) (π₂ : P₂.obj 0 →ₗ[Aᵐᵒᵖ] N),
        IsProjectiveResolution P₁ π₁ →
        IsProjectiveResolution P₂ π₂ →
        IsProjectiveResolution (tensorChain P₁ P₂) (tensorChainAug P₁ P₂ π₁ π₂)) := by
  sorry

end OMA.S_mo_347647
