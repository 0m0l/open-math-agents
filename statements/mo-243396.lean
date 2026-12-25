import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# 'Noether normalization' for finite group schemes

Source: https://mathoverflow.net/questions/243396

Let `p` be a prime and `k` be a field of characteristic `p`. For a finite group scheme `G` over `k`
(represented by its finite-dimensional commutative coordinate Hopf `k`-algebra `G.coord`), let
`kG = Hom_k(G.coord, k)` be its group algebra with the convolution product, and write
`H^*(G, k) = ⨁_{n ≥ 0} Ext^n_{kG}(k, k)` for the Yoneda cohomology ring of the trivial `kG`-module
`k`. Every morphism `φ : G → H` of finite group schemes over `k` induces a ring homomorphism
`H^*(H, k) →+* H^*(G, k)` and hence a `H^*(H, k)`-module structure on `H^*(G, k)`.

The question asks whether, for every finite group scheme `G` over `k`, there exist a finite group
scheme `H` over `k` and a morphism `φ : G → H` such that `H^*(H, k)` is a regular ring and
`H^*(G, k)` is finitely generated as a `H^*(H, k)`-module.
-/

namespace OMA.S_mo_243396

open CategoryTheory CategoryTheory.Abelian Coalgebra WithConv
open scoped DirectSum

universe u

/-- A finite group scheme `G` over a field `k`, represented via Cartier duality by its
finite-dimensional commutative coordinate Hopf `k`-algebra `G.coord`. -/
structure FiniteGroupScheme (k : Type u) [Field k] : Type (u + 1) where
  coord : Type u
  [commRing : CommRing coord]
  [hopfAlgebra : HopfAlgebra k coord]
  [finite : Module.Finite k coord]

instance instCoordCommRing {k : Type u} [Field k] (G : FiniteGroupScheme.{u} k) :
    CommRing G.coord := G.commRing

instance instCoordHopfAlgebra {k : Type u} [Field k] (G : FiniteGroupScheme.{u} k) :
    HopfAlgebra k G.coord := G.hopfAlgebra

instance instCoordFinite {k : Type u} [Field k] (G : FiniteGroupScheme.{u} k) :
    Module.Finite k G.coord := G.finite

/-- A morphism `G → H` of finite group schemes over `k`, represented contravariantly by a
`k`-bialgebra (hence automatically Hopf algebra) homomorphism `H.coord →ₐc[k] G.coord`. -/
abbrev FiniteGroupScheme.Hom {k : Type u} [Field k]
    (G H : FiniteGroupScheme.{u} k) : Type u :=
  H.coord →ₐc[k] G.coord

/-- The group algebra `kG = Hom_k(G.coord, k)` of a finite group scheme `G` over `k`, equipped with
its convolution `k`-algebra structure. -/
abbrev groupAlgebra {k : Type u} [Field k] (G : FiniteGroupScheme.{u} k) : Type u :=
  WithConv (G.coord →ₗ[k] k)

/-- The augmentation ring homomorphism `ε : kG →+* k` given by evaluation at `1 ∈ G.coord`. -/
noncomputable def augmentation {k : Type u} [Field k]
    (G : FiniteGroupScheme.{u} k) : groupAlgebra G →+* k where
  toFun α := α.ofConv 1
  map_one' := Bialgebra.counit_one (R := k) (A := G.coord)
  map_mul' α β :=
    (congrArg (fun t => LinearMap.mul' k k (TensorProduct.map α.ofConv β.ofConv t))
      (Bialgebra.comul_one (R := k) (A := G.coord))).trans rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The pushforward ring homomorphism `kG →+* kH` induced by a morphism `φ : G → H` of finite group
schemes over `k`. -/
noncomputable def groupAlgebraMap {k : Type u} [Field k] {G H : FiniteGroupScheme.{u} k}
    (φ : G.Hom H) : groupAlgebra G →+* groupAlgebra H where
  toFun α := toConv (α.ofConv.comp φ.toLinearMap)
  map_one' := WithConv.ext (LinearMap.ext (fun x =>
    congrArg (algebraMap k k) (CoalgHomClass.counit_comp_apply φ x)))
  map_mul' α β := WithConv.ext (LinearMap.ext (fun x =>
    (congrArg (fun t => LinearMap.mul' k k (TensorProduct.map α.ofConv β.ofConv t))
      (CoalgHomClass.map_comp_comul_apply φ x).symm).trans
      (congrArg (fun g => LinearMap.mul' k k (g (comul x)))
        (TensorProduct.map_comp α.ofConv β.ofConv φ.toLinearMap φ.toLinearMap).symm)))
  map_zero' := WithConv.ext rfl
  map_add' _ _ := WithConv.ext rfl

/-- The trivial left `kG`-module `k`, with `kG` acting via `augmentation G`. -/
noncomputable def trivialModule {k : Type u} [Field k]
    (G : FiniteGroupScheme.{u} k) : ModuleCat.{u} (groupAlgebra G) :=
  letI : Module (groupAlgebra G) k := Module.compHom k (augmentation G)
  ModuleCat.of (groupAlgebra G) k

/-- The canonical isomorphism between the restriction of `trivialModule H` along `φ : G → H` and
`trivialModule G`. -/
noncomputable def restrictTrivialIso {k : Type u} [Field k] {G H : FiniteGroupScheme.{u} k}
    (φ : G.Hom H) :
    (ModuleCat.restrictScalars.{u} (groupAlgebraMap φ)).obj (trivialModule H) ≅
      trivialModule G :=
  LinearEquiv.toModuleIso
    ({ toFun := id
       invFun := id
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       map_add' := fun _ _ => rfl
       map_smul' := fun α (c : k) =>
         congrArg (fun t : k => t * c) (congrArg α.ofConv (map_one φ)) } :
      ((ModuleCat.restrictScalars.{u} (groupAlgebraMap φ)).obj (trivialModule H))
        ≃ₗ[groupAlgebra G] trivialModule G)

/-- The Yoneda multiplication on the graded family `n ↦ Ext^n_{kG}(k, k)`. -/
noncomputable instance instExtGMul {k : Type u} [Field k] (G : FiniteGroupScheme.{u} k) :
    GradedMonoid.GMul (fun n : ℕ => Ext.{u} (trivialModule G) (trivialModule G) n) where
  mul α β := α.comp β rfl

/-- The Yoneda identity element `1 ∈ Ext^0_{kG}(k, k)`. -/
noncomputable instance instExtGOne {k : Type u} [Field k] (G : FiniteGroupScheme.{u} k) :
    GradedMonoid.GOne (fun n : ℕ => Ext.{u} (trivialModule G) (trivialModule G) n) where
  one := Ext.mk₀ (𝟙 (trivialModule G))

/-- The graded Yoneda semiring structure on `n ↦ Ext^n_{kG}(k, k)`. -/
noncomputable instance instExtGSemiring {k : Type u} [Field k] (G : FiniteGroupScheme.{u} k) :
    DirectSum.GSemiring (fun n : ℕ => Ext.{u} (trivialModule G) (trivialModule G) n) where
  mul_zero {a b} α := Ext.comp_zero α (trivialModule G) b (a + b) rfl
  zero_mul {a b} β := Ext.zero_comp (X := trivialModule G) (n := a) β (a + b) rfl
  mul_add α β₁ β₂ := Ext.comp_add α β₁ β₂ rfl
  add_mul α₁ α₂ β := Ext.add_comp α₁ α₂ β rfl
  one_mul := fun ⟨n, α⟩ =>
    Sigma.ext (zero_add n)
      ((@Eq.rec ℕ (0 + n)
        (fun c (h : 0 + n = c) => HEq ((Ext.mk₀ (𝟙 (trivialModule G))).comp α rfl)
          ((Ext.mk₀ (𝟙 (trivialModule G))).comp α h))
        HEq.rfl n (zero_add n)).trans (heq_of_eq α.mk₀_id_comp))
  mul_one := fun ⟨n, α⟩ =>
    Sigma.ext (add_zero n)
      ((@Eq.rec ℕ (n + 0)
        (fun c (h : n + 0 = c) => HEq (α.comp (Ext.mk₀ (𝟙 (trivialModule G))) rfl)
          (α.comp (Ext.mk₀ (𝟙 (trivialModule G))) h))
        HEq.rfl n (add_zero n)).trans (heq_of_eq α.comp_mk₀_id))
  mul_assoc := fun ⟨a, α⟩ ⟨b, β⟩ ⟨c, γ⟩ =>
    let T := trivialModule G
    let hgen : ∀ {x y d : ℕ} (u : Ext.{u} T T x) (v : Ext.{u} T T y) (hd : x + y = d),
        HEq (u.comp v hd) (u.comp v rfl) :=
      fun u v hd => @Eq.rec ℕ _ (fun _ h => HEq (u.comp v h) (u.comp v rfl)) HEq.rfl _ hd
    Sigma.ext (add_assoc a b c)
      ((hgen (α.comp β rfl) γ (add_assoc a b c)).symm.trans
        (heq_of_eq (Ext.comp_assoc α β γ rfl rfl (add_assoc a b c))))
  natCast n := n • Ext.mk₀ (𝟙 (trivialModule G))
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n

/-- The graded Yoneda ring structure on `n ↦ Ext^n_{kG}(k, k)`. -/
noncomputable instance instExtGRing {k : Type u} [Field k] (G : FiniteGroupScheme.{u} k) :
    DirectSum.GRing (fun n : ℕ => Ext.{u} (trivialModule G) (trivialModule G) n) where
  intCast z := z • Ext.mk₀ (𝟙 (trivialModule G))
  intCast_ofNat := natCast_zsmul (Ext.mk₀ (𝟙 (trivialModule G)))
  intCast_negSucc_ofNat := negSucc_zsmul (Ext.mk₀ (𝟙 (trivialModule G)))

/-- The cohomology ring `H^*(G, k) = ⨁_{n : ℕ} Ext^n_{kG}(k, k)` of a finite group scheme `G` over
`k`, equipped with the Yoneda product. -/
abbrev cohomologyRing {k : Type u} [Field k] (G : FiniteGroupScheme.{u} k) : Type u :=
  ⨁ n : ℕ, Ext.{u} (trivialModule G) (trivialModule G) n

/-- Conjugate `e : Ext^n(S, S)` by an isomorphism `ι : S ≅ T`. -/
noncomputable def conjExtAddHom {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    {S T : C} (ι : S ≅ T) (n : ℕ) : Ext.{u} S S n →+ Ext.{u} T T n where
  toFun e := (Ext.mk₀ ι.inv).comp (e.comp (Ext.mk₀ ι.hom) (add_zero n)) (zero_add n)
  map_zero' :=
    (congrArg (fun y => (Ext.mk₀ ι.inv).comp y (zero_add n))
      (Ext.zero_comp (X := S) (n := n) (Ext.mk₀ ι.hom) n (add_zero n))).trans
      (Ext.comp_zero (Ext.mk₀ ι.inv) T n n (zero_add n))
  map_add' e₁ e₂ :=
    (congrArg (fun y => (Ext.mk₀ ι.inv).comp y (zero_add n))
      (Ext.add_comp e₁ e₂ (Ext.mk₀ ι.hom) (add_zero n))).trans
      (Ext.comp_add (Ext.mk₀ ι.inv) _ _ (zero_add n))

/-- The degree-`n` map on `Ext^n(T₁, T₁) →+ Ext^n(T₂, T₂)` induced by an exact functor `F : C ⥤ D`
and an isomorphism `ι : F.obj T₁ ≅ T₂`. -/
noncomputable def exactFunctorExtDeg {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasExt.{u} C] [HasExt.{u} D]
    (F : C ⥤ D) [F.Additive] [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    {T₁ : C} {T₂ : D} (ι : F.obj T₁ ≅ T₂) (n : ℕ) :
    Ext.{u} T₁ T₁ n →+ Ext.{u} T₂ T₂ n :=
  (conjExtAddHom ι n).comp (F.mapExtAddHom T₁ T₁ n)

/-- Restriction of scalars along any ring homomorphism preserves finite limits. -/
instance instRestrictScalarsPreservesFiniteLimits {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
    Limits.PreservesFiniteLimits (ModuleCat.restrictScalars.{u} f) :=
  (((Functor.exact_tfae (ModuleCat.restrictScalars.{u} f)).out 1 3 rfl rfl).mp
    (fun K hK => (K.map (ModuleCat.restrictScalars.{u} f)).moduleCat_exact_iff.mpr
      (K.moduleCat_exact_iff.mp hK))).1

/-- Restriction of scalars along any ring homomorphism preserves finite colimits. -/
instance instRestrictScalarsPreservesFiniteColimits {R S : Type u} [Ring R] [Ring S]
    (f : R →+* S) : Limits.PreservesFiniteColimits (ModuleCat.restrictScalars.{u} f) :=
  (((Functor.exact_tfae (ModuleCat.restrictScalars.{u} f)).out 1 3 rfl rfl).mp
    (fun K hK => (K.map (ModuleCat.restrictScalars.{u} f)).moduleCat_exact_iff.mpr
      (K.moduleCat_exact_iff.mp hK))).2

/-- The induced ring homomorphism `φ^* : H^*(H, k) →+* H^*(G, k)` associated to a morphism
`φ : G → H` of finite group schemes over `k`. -/
noncomputable def cohomologyMap {k : Type u} [Field k] {G H : FiniteGroupScheme.{u} k}
    (φ : G.Hom H) : cohomologyRing H →+* cohomologyRing G :=
  let F := ModuleCat.restrictScalars.{u} (groupAlgebraMap φ)
  let ι := restrictTrivialIso φ
  let deg := exactFunctorExtDeg F ι
  let ofG := DirectSum.of (fun m : ℕ => Ext.{u} (trivialModule G) (trivialModule G) m)
  DirectSum.toSemiring (fun n => (ofG n).comp (deg n))
    (congrArg (ofG 0)
      ((congrArg (conjExtAddHom ι 0)
        ((Ext.mapExactFunctor_mk₀ F (𝟙 (trivialModule H))).trans
          (congrArg Ext.mk₀ (F.map_id (trivialModule H))))).trans
        ((congrArg (fun y => (Ext.mk₀ ι.inv).comp y (zero_add 0))
          ((Ext.mk₀_comp_mk₀ (𝟙 (F.obj (trivialModule H))) ι.hom).trans
            (congrArg Ext.mk₀ (Category.id_comp ι.hom)))).trans
          ((Ext.mk₀_comp_mk₀ ι.inv ι.hom).trans (congrArg Ext.mk₀ ι.inv_hom_id)))))
    (fun {a b} α β =>
      let α' := α.mapExactFunctor F
      let β' := β.mapExactFunctor F
      have hins : β' = (Ext.mk₀ ι.hom).comp ((Ext.mk₀ ι.inv).comp β' (zero_add b)) (zero_add b) :=
        (β'.mk₀_id_comp.symm.trans (congrArg (fun z => z.comp β' (zero_add b))
          ((congrArg Ext.mk₀ ι.hom_inv_id.symm).trans (Ext.mk₀_comp_mk₀ ι.hom ι.inv).symm))).trans
          (Ext.comp_assoc (Ext.mk₀ ι.hom) (Ext.mk₀ ι.inv) β' (zero_add 0) (zero_add b) (zero_add b))
      have hmid : (α'.comp β' rfl).comp (Ext.mk₀ ι.hom) (add_zero (a + b)) =
          (α'.comp (Ext.mk₀ ι.hom) (add_zero a)).comp (conjExtAddHom ι b β') rfl :=
        (congrArg (fun x => (α'.comp x rfl).comp (Ext.mk₀ ι.hom) (add_zero (a + b))) hins).trans
          ((congrArg (fun w => w.comp (Ext.mk₀ ι.hom) (add_zero (a + b)))
            (Ext.comp_assoc α' (Ext.mk₀ ι.hom) ((Ext.mk₀ ι.inv).comp β' (zero_add b))
              (add_zero a) (zero_add b) rfl).symm).trans
            ((Ext.comp_assoc (α'.comp (Ext.mk₀ ι.hom) (add_zero a))
              ((Ext.mk₀ ι.inv).comp β' (zero_add b)) (Ext.mk₀ ι.hom)
              rfl (add_zero b) (add_zero (a + b))).trans
              (congrArg ((α'.comp (Ext.mk₀ ι.hom) (add_zero a)).comp · rfl)
                (Ext.comp_assoc (Ext.mk₀ ι.inv) β' (Ext.mk₀ ι.hom)
                  (zero_add b) (add_zero b) (zero_add b)))))
      have hmul : deg (a + b) (α.comp β rfl) = (deg a α).comp (deg b β) rfl :=
        (congrArg (conjExtAddHom ι (a + b)) (Ext.mapExactFunctor_comp F α β rfl)).trans
          ((congrArg (fun y => (Ext.mk₀ ι.inv).comp y (zero_add (a + b))) hmid).trans
            (Ext.comp_assoc (Ext.mk₀ ι.inv) (α'.comp (Ext.mk₀ ι.hom) (add_zero a))
              (conjExtAddHom ι b β') (zero_add a) rfl (congrArg (· + b) (zero_add a))).symm)
      (congrArg (ofG (a + b)) hmul).trans (DirectSum.of_mul_of (deg a α) (deg b β)).symm)

/-- Upgrade a ring with commutative multiplication to a `CommRing`. -/
abbrev commRingOfMulComm {R : Type u} [Ring R] (hcomm : ∀ a b : R, a * b = b * a) : CommRing R :=
  { (inferInstance : Ring R) with mul_comm := hcomm }

/-- A cohomology ring `R` is a regular ring (commutative, Noetherian, and locally a regular local
ring at every prime ideal, via `IsRegularRing`). -/
def IsCommRegularRing (R : Type u) [Ring R] : Prop :=
  ∃ hcomm : ∀ a b : R, a * b = b * a,
    @IsRegularRing R (commRingOfMulComm hcomm)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
      (G : FiniteGroupScheme.{u} k),
      ∃ (H : FiniteGroupScheme.{u} k) (φ : G.Hom H),
        IsCommRegularRing (cohomologyRing H) ∧
        (let _ : Module (cohomologyRing H) (cohomologyRing G) :=
           Module.compHom (cohomologyRing G) (cohomologyMap φ)
         Module.Finite (cohomologyRing H) (cohomologyRing G)) := by
  sorry

end OMA.S_mo_243396
