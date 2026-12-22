import OMAStatements.S_mo_241754

/-!
Crux. For every field k, commutative Hopf k-algebra H, commutative k-algebra A,
A-module M with a k-module structure making k, A, M a scalar tower, action on A,
and isomorphism L : (pullback (act action)).obj F ≅ (pullback (proj k H A)).obj F
where F is tilde (ModuleCat.of A M), let c be any k-linear map M →ₗ[k] H ⊗[k] M. Suppose that for every m : M,
L.hom applied to the action pullback of tildeGlobal m equals the image of c m
under the comparison that sends each h ⊗ₜ m' to the projection pullback of
tildeGlobal m' scaled by h ⊗ₜ 1. Then the equality
  (pullIsoAlong (idTimesAct action) L).hom ≫
    (pullbackCongr (projAct action)).hom.app F ≫
    (pullIsoAlong (proj23 k H A) L).hom ≫
    (pullbackCongr (projMul (k := k) (H := H) (A := A))).hom.app F =
  (pullbackCongr (actAssoc action)).hom.app F ≫
    (pullIsoAlong (mulTimesIdSpec k H A) L).hom
holds if and only if, for every m : M,
  TensorProduct.map LinearMap.id c (c m) =
    TensorProduct.assoc k H H M
      (TensorProduct.map Coalgebra.comul LinearMap.id (c m)).
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules OMA.S_mo_241754
open scoped TensorProduct
universe u

noncomputable section
namespace OMA.AffineEquiv

variable {A B : Type u} [CommRing A] [CommRing B]

local instance affineModule (F : (affineSpec A).Modules) : Module A Γ(F, ⊤) :=
  Module.compHom _ (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

lemma scaleGlobal_eq_smul {F : (affineSpec A).Modules} (a : A) (s : Γ(F, ⊤)) :
    scaleGlobal a s = a • s := rfl

lemma appTop_mapSpec (f : A →+* B) (a : A) :
    (mapSpec f).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (f a) := by
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm) a

def pullSections (f : A →+* B) (F : (affineSpec A).Modules) :
    Γ(F, ⊤) →ₛₗ[f] Γ((pullback (mapSpec f)).obj F, ⊤) where
  toFun := pullGlobal (mapSpec f) F
  map_add' := (((pullbackPushforwardAdjunction (mapSpec f)).unit.app F).app ⊤).hom.map_add
  map_smul' a s := by
    rw [← scaleGlobal_eq_smul, ← scaleGlobal_eq_smul]
    change (((pullbackPushforwardAdjunction (mapSpec f)).unit.app F).val.app (.op ⊤))
        (((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) • s) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (f a) • pullGlobal (mapSpec f) F s
    have h := (((pullbackPushforwardAdjunction (mapSpec f)).unit.app F).val.app
      (.op ⊤)).hom.map_smul ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) s
    change _ = (mapSpec f).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) •
      pullGlobal (mapSpec f) F s at h
    exact h.trans (congrArg (fun b => b • pullGlobal (mapSpec f) F s) (appTop_mapSpec f a))

def globalMap {F G : (affineSpec A).Modules} (φ : F ⟶ G) :
    Γ(F, ⊤) →ₗ[A] Γ(G, ⊤) :=
  { toFun := φ.app ⊤
    map_add' := map_add _
    map_smul' := fun a s => (φ.val.app (.op ⊤)).hom.map_smul
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) s }

lemma globalMap_apply {F G : (affineSpec A).Modules} (φ : F ⟶ G) (s : Γ(F, ⊤)) :
    globalMap φ s = φ.app ⊤ s := rfl

def homPull {X : Scheme.{u}} (f : X ⟶ affineSpec A) (M : ModuleCat A) (G : X.Modules) :
    ((pullback f).obj (tilde M) ⟶ G) ≃ (M ⟶ (moduleSpecΓFunctor (R := CommRingCat.of A)).obj
      ((pushforward f).obj G)) :=
  ((tilde.adjunction (R := CommRingCat.of A)).comp (pullbackPushforwardAdjunction f)).homEquiv M G

lemma homPull_apply {X : Scheme.{u}} (f : X ⟶ affineSpec A) (M : ModuleCat A) (G : X.Modules)
    (φ : (pullback f).obj (tilde M) ⟶ G) (m : M) :
    homPull f M G φ m = φ.app ⊤ (pullGlobal f (tilde M) (tildeGlobal (A := A) m)) := by
  simp only [homPull, Adjunction.homEquiv_unit, Adjunction.comp_unit_app, Category.assoc,
    ModuleCat.comp_apply, Functor.comp_map, ← Functor.map_comp]
  rfl

lemma homPull_ext {X : Scheme.{u}} (f : X ⟶ affineSpec A) (M : ModuleCat A) (G : X.Modules)
    {φ ψ : (pullback f).obj (tilde M) ⟶ G}
    (h : ∀ m : M, φ.app ⊤ (pullGlobal f (tilde M) (tildeGlobal (A := A) m)) =
      ψ.app ⊤ (pullGlobal f (tilde M) (tildeGlobal (A := A) m))) : φ = ψ := by
  apply (homPull f M G).injective
  ext m
  exact (homPull_apply f M G φ m).trans ((h m).trans (homPull_apply f M G ψ m).symm)

def liftPull (f : A →+* B) (M : ModuleCat A) (G : (affineSpec B).Modules)
    (l : M →ₛₗ[f] Γ(G, ⊤)) : (pullback (mapSpec f)).obj (tilde M) ⟶ G :=
  by
    let N : ModuleCat A := (moduleSpecΓFunctor (R := CommRingCat.of A)).obj ((pushforward (mapSpec f)).obj G)
    refine (homPull (mapSpec f) M G).symm ?_
    change M ⟶ N
    let l' : M →ₗ[A] N :=
      { toFun := l
        map_add' := map_add l
        map_smul' := by
          intro a m
          rw [l.map_smulₛₗ]
          change _ = (mapSpec f).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) • l m
          rw [appTop_mapSpec]
          rfl }
    exact ConcreteCategory.ofHom (C := ModuleCat A) (X := M) (Y := N) l'

lemma liftPull_apply (f : A →+* B) (M : ModuleCat A) (G : (affineSpec B).Modules)
    (l : M →ₛₗ[f] Γ(G, ⊤)) (m : M) :
    (liftPull f M G l).app ⊤ (pullGlobal (mapSpec f) (tilde M) (tildeGlobal (A := A) m)) =
      l m := by
  rw [← homPull_apply, liftPull, Equiv.apply_symm_apply]
  rfl

lemma pullGlobal_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) {F G : Y.Modules}
    (φ : F ⟶ G) (s : Γ(F, ⊤)) :
    ((pullback f).map φ).app ⊤ (pullGlobal f F s) = pullGlobal f G (φ.app ⊤ s) := by
  have h := (pullbackPushforwardAdjunction f).unit.naturality φ
  exact DFunLike.congr_fun (congrArg (fun v => (v.app ⊤).hom) h.symm) s

lemma pullGlobal_comp_inv {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Z.Modules) (s : Γ(F, ⊤)) :
    ((pullbackComp f g).inv.app F).app ⊤ (pullGlobal (f ≫ g) F s) =
      pullGlobal f ((pullback g).obj F) (pullGlobal g F s) := by
  have h := unit_conjugateEquiv ((pullbackPushforwardAdjunction g).comp
    (pullbackPushforwardAdjunction f)) (pullbackPushforwardAdjunction (f ≫ g))
    (pullbackComp f g).inv F
  rw [conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h
  have h' := DFunLike.congr_fun (congrArg (fun v => (v.app ⊤).hom) h.symm) s
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, pushforward_map_app,
    pushforwardComp_hom_app_app] at h'
  exact h'

lemma pullGlobal_comp_hom {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Z.Modules) (s : Γ(F, ⊤)) :
    ((pullbackComp f g).hom.app F).app ⊤
      (pullGlobal f ((pullback g).obj F) (pullGlobal g F s)) = pullGlobal (f ≫ g) F s := by
  rw [← pullGlobal_comp_inv]
  exact DFunLike.congr_fun
    (congrArg (fun v => (v.app ⊤).hom) ((pullbackComp f g).app F).inv_hom_id) _

lemma pullGlobal_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (F : Y.Modules) (s : Γ(F, ⊤)) :
    ((pullbackCongr h).hom.app F).app ⊤ (pullGlobal f F s) = pullGlobal g F s := by
  subst g
  simp [pullbackCongr]

lemma pullIsoAlong_eval {X Y Z : Scheme.{u}} (f : X ⟶ Y) {g h : Y ⟶ Z}
    {F : Z.Modules} (i : (pullback g).obj F ≅ (pullback h).obj F) (s : Γ(F, ⊤)) :
    (pullIsoAlong f i).hom.app ⊤ (pullGlobal (f ≫ g) F s) =
       ((pullbackComp f h).hom.app F).app ⊤
         (pullGlobal f ((pullback h).obj F) (i.hom.app ⊤ (pullGlobal g F s))) := by
  simp only [pullIsoAlong, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
    Functor.mapIso_hom, Hom.comp_app, ConcreteCategory.comp_apply, pullGlobal_comp_inv,
    pullGlobal_naturality]
  congr 1
  exact pullGlobal_naturality f i.hom _

section Tensor

open TensorProduct

variable {k H A M N : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]

private abbrev rightIncl : A →ₐ[k] H ⊗[k] A :=
  Algebra.TensorProduct.includeRight

private abbrev leftIncl : H →ₐ[k] H ⊗[k] A :=
  Algebra.TensorProduct.includeLeft

private def tensorEnd : H ⊗[k] A →ₗ[k] Module.End k (H ⊗[k] M) :=
  TensorProduct.curry (tensorScalar (k := k) (H := H) (A := A) (M := M))

private lemma tensorEnd_apply (b : H ⊗[k] A) (z : H ⊗[k] M) :
    tensorEnd b z = tensorScalar (H := H) (b ⊗ₜ[k] z) := rfl

private lemma tensorEnd_tmul (h x : H) (a : A) (m : M) :
    tensorEnd (h ⊗ₜ[k] a) (x ⊗ₜ[k] m) = (h * x) ⊗ₜ[k] (a • m) := by
  simp [tensorEnd_apply, Algebra.lsmul_coe]

private def tensorRingEnd : (H ⊗[k] A) →+* Module.End k (H ⊗[k] M) :=
  { tensorEnd.toAddMonoidHom with
    map_one' := by
      apply TensorProduct.ext'
      intro h m
      simp [Algebra.TensorProduct.one_def, tensorEnd_tmul]
    map_mul' := by
      intro b c
      change tensorEnd (b * c) = tensorEnd b * tensorEnd c
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add b₁ b₂ h₁ h₂ => simp [add_mul, h₁, h₂]
      | tmul h a =>
        induction c using TensorProduct.induction_on with
        | zero => simp
        | add c₁ c₂ h₁ h₂ => simp [mul_add, h₁, h₂]
        | tmul x b =>
          apply TensorProduct.ext'
          intro y m
          simp [Algebra.TensorProduct.tmul_mul_tmul, tensorEnd_tmul, mul_assoc, mul_smul] }

local instance tensorModule : Module (H ⊗[k] A) (H ⊗[k] M) :=
  Module.compHom _ (tensorRingEnd (M := M))

private lemma tensor_smul (b : H ⊗[k] A) (z : H ⊗[k] M) :
    b • z = tensorScalar (H := H) (b ⊗ₜ[k] z) := rfl

private lemma tensor_smul_tmul (h x : H) (a : A) (m : M) :
    (h ⊗ₜ[k] a) • (x ⊗ₜ[k] m) = (h * x) ⊗ₜ[k] (a • m) :=
  tensorEnd_tmul h x a m

local instance tensorScalarTower : IsScalarTower k (H ⊗[k] A) (H ⊗[k] M) :=
  IsScalarTower.of_algebraMap_smul fun r z => by
    change tensorEnd (algebraMap k (H ⊗[k] A) r) z = r • z
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul, LinearMap.smul_apply]
    congr 1
    change tensorRingEnd 1 z = z
    rw [map_one]
    rfl

private def toKLinear [CommRing N] [Algebra k N]
    {P : Type u} [AddCommGroup P] [Module N P] [Module k P] [IsScalarTower k N P]
    (f : A →ₐ[k] N) (l : M →ₛₗ[f.toRingHom] P) : M →ₗ[k] P where
  toFun := l
  map_add' := l.map_add
  map_smul' r m := by
    change l (r • m) = r • l m
    rw [← IsScalarTower.algebraMap_smul A r m, ← IsScalarTower.algebraMap_smul N r (l m),
      l.map_smulₛₗ]
    exact congrArg (fun b : N => b • l m) (f.commutes r)

private def oneTensor : M →ₛₗ[(rightIncl (k := k) (H := H) (A := A)).toRingHom] H ⊗[k] M where
  toFun m := 1 ⊗ₜ[k] m
  map_add' m n := tmul_add _ _ _
  map_smul' a m := by
    change 1 ⊗ₜ[k] (a • m) = (1 ⊗ₜ[k] a : H ⊗[k] A) • (1 ⊗ₜ[k] m)
    rw [tensor_smul_tmul, one_mul]

private def projLift {P : Type u} [AddCommGroup P] [Module (H ⊗[k] A) P]
    [Module k P] [IsScalarTower k (H ⊗[k] A) P]
    (f : M →ₛₗ[(rightIncl (k := k) (H := H) (A := A)).toRingHom] P) :
    H ⊗[k] M →ₗ[H ⊗[k] A] P := by
  letI : Module H P := Module.compHom P (leftIncl (k := k) (H := H) (A := A)).toRingHom
  letI : IsScalarTower k H P := IsScalarTower.of_algebraMap_smul fun r x => by
    change (leftIncl (A := A) (k := k) (algebraMap k H r) : H ⊗[k] A) • x = r • x
    rw [AlgHom.commutes, IsScalarTower.algebraMap_smul]
  let l := (toKLinear rightIncl f).liftBaseChange H
  refine { toFun := l, map_add' := l.map_add, map_smul' := ?_ }
  intro b z
  change l (b • z) = b • l z
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add b c hb hc => simp [add_smul, hb, hc]
  | tmul h a =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp [smul_add, hz, hw]
    | tmul x m =>
      rw [tensor_smul_tmul]
      change ((h * x) ⊗ₜ[k] (1 : A)) • f (a • m) =
        (h ⊗ₜ[k] a) • (x ⊗ₜ[k] (1 : A)) • f m
      rw [f.map_smulₛₗ]
      change _ • (1 ⊗ₜ[k] a : H ⊗[k] A) • _ = _
      simp [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul]

private lemma projLift_tmul {P : Type u} [AddCommGroup P] [Module (H ⊗[k] A) P]
    [Module k P] [IsScalarTower k (H ⊗[k] A) P]
    (f : M →ₛₗ[(rightIncl (k := k) (H := H) (A := A)).toRingHom] P)
    (h : H) (m : M) :
    projLift f (h ⊗ₜ[k] m) = (h ⊗ₜ[k] (1 : A)) • f m := rfl



private def tensorLift {C P : Type u} [CommRing C] [Algebra k C] [AddCommGroup P]
    [Module C P] [Module k P] [IsScalarTower k C P]
    (f : H ⊗[k] A →ₐ[k] C)
    (g : M →ₛₗ[(f.comp rightIncl).toRingHom] P) :
    H ⊗[k] M →ₛₗ[f.toRingHom] P := by
  letI : Module H P := Module.compHom P (f.comp leftIncl).toRingHom
  letI : IsScalarTower k H P := IsScalarTower.of_algebraMap_smul fun r x => by
    change (f.comp leftIncl) (algebraMap k H r) • x = r • x
    rw [AlgHom.commutes, IsScalarTower.algebraMap_smul]
  let l := (toKLinear (f.comp rightIncl) g).liftBaseChange H
  refine { toFun := l, map_add' := l.map_add, map_smul' := ?_ }
  intro b z
  change l (b • z) = f b • l z
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add b c hb hc => simp [add_smul, hb, hc]
  | tmul h a =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp [smul_add, hz, hw]
    | tmul x m =>
      rw [tensor_smul_tmul]
      change f ((h * x) ⊗ₜ[k] (1 : A)) • g (a • m) =
        f (h ⊗ₜ[k] a) • f (x ⊗ₜ[k] (1 : A)) • g m
      rw [g.map_smulₛₗ]
      change _ • f (1 ⊗ₜ[k] a : H ⊗[k] A) • _ = _
      simp [← mul_smul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]

private lemma tensorLift_tmul {C P : Type u} [CommRing C] [Algebra k C] [AddCommGroup P]
    [Module C P] [Module k P] [IsScalarTower k C P]
    (f : H ⊗[k] A →ₐ[k] C)
    (g : M →ₛₗ[(f.comp rightIncl).toRingHom] P) (h : H) (m : M) :
    tensorLift f g (h ⊗ₜ[k] m) = f (h ⊗ₜ[k] (1 : A)) • g m := rfl

section ProjIso

open TensorProduct


private def tildeLin (P : ModuleCat.{u} A) :
    P →ₗ[A] Γ(tilde (R := CommRingCat.of A) P, ⊤) :=
  (tilde.toOpen (R := CommRingCat.of A) P ⊤).hom

private def tildeHom {G : (affineSpec A).Modules} (M : ModuleCat.{u} A)
    (l : M →ₗ[A] Γ(G, ⊤)) : tilde (R := CommRingCat.of A) M ⟶ G :=
  (tilde.adjunction (R := CommRingCat.of A) |>.homEquiv M G).symm <| by
    let N : ModuleCat A := (moduleSpecΓFunctor (R := CommRingCat.of A)).obj G
    change M ⟶ N
    refine ConcreteCategory.ofHom (C := ModuleCat A) (X := M) (Y := N) ?_
    exact l

private lemma tildeHomEquiv_apply {G : (affineSpec A).Modules} (M : ModuleCat.{u} A)
    (f : tilde (R := CommRingCat.of A) M ⟶ G) (m : M) :
    ((tilde.adjunction (R := CommRingCat.of A)).homEquiv M G f) m =
      f.app ⊤ (tildeGlobal (A := A) m) := by
  let adj := tilde.adjunction (R := CommRingCat.of A)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (adj.homEquiv_unit M G f)) m

private lemma tildeHom_app {G : (affineSpec A).Modules} (M : ModuleCat.{u} A)
    (l : M →ₗ[A] Γ(G, ⊤)) (m : M) :
    (tildeHom M l).app ⊤ (tildeGlobal (A := A) m) = l m := by
  let adj := tilde.adjunction (R := CommRingCat.of A)
  have h : (adj.homEquiv M G (tildeHom M l)) m = l m := by
    simp only [tildeHom, Equiv.apply_symm_apply, adj]
    rfl
  exact (tildeHomEquiv_apply M (tildeHom M l) m).symm.trans h

private lemma tildeHom_ext {G : (affineSpec A).Modules} (M : ModuleCat.{u} A)
    {f g : tilde (R := CommRingCat.of A) M ⟶ G}
    (h : ∀ m : M, f.app ⊤ (tildeGlobal (A := A) m) = g.app ⊤ (tildeGlobal (A := A) m)) :
    f = g := by
  let adj := tilde.adjunction (R := CommRingCat.of A)
  apply (adj.homEquiv M G).injective
  ext m
  exact (tildeHomEquiv_apply M f m).trans ((h m).trans (tildeHomEquiv_apply M g m).symm)

private abbrev projF (k H A : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing A] [Algebra k A] (M : ModuleCat.{u} A) :=
  (pullback (proj k H A)).obj (tilde (R := CommRingCat.of A) M)

private abbrev tensorCat (k H A : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing A] [Algebra k A] (M : Type u)
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] :=
  ModuleCat.of (H ⊗[k] A) (H ⊗[k] M)

private def projComparison :
    H ⊗[k] M →ₗ[H ⊗[k] A] Γ(projF k H A (ModuleCat.of A M), ⊤) := by
  let P := projF k H A (ModuleCat.of A M)
  letI : Module k Γ(P, ⊤) := Module.compHom _ (algebraMap k (H ⊗[k] A))
  letI : IsScalarTower k (H ⊗[k] A) Γ(P, ⊤) := IsScalarTower.of_compHom _ _ _
  exact projLift ((pullSections rightIncl.toRingHom (tilde (ModuleCat.of A M))).comp
    (tildeLin (ModuleCat.of A M)))

private lemma projComparison_tmul (h : H) (m : M) :
    projComparison (h ⊗ₜ[k] m) =
      (h ⊗ₜ[k] (1 : A)) • pullGlobal (proj k H A) (tilde (ModuleCat.of A M))
        (tildeGlobal (A := A) m) := rfl

private def projToTilde :
    projF k H A (ModuleCat.of A M) ⟶ tilde (R := CommRingCat.of (H ⊗[k] A)) (tensorCat k H A M) :=
  liftPull rightIncl.toRingHom (ModuleCat.of A M) _ ((tildeLin _).comp oneTensor)

private def tildeToProj :
    tilde (R := CommRingCat.of (H ⊗[k] A)) (tensorCat k H A M) ⟶ projF k H A (ModuleCat.of A M) :=
  tildeHom (tensorCat k H A M) projComparison

private lemma projToTilde_eval (m : M) :
    (projToTilde (k := k) (H := H)).app ⊤
      (pullGlobal (proj k H A) (tilde (ModuleCat.of A M)) (tildeGlobal (A := A) m)) =
    tildeGlobal (A := H ⊗[k] A) ((1 : H) ⊗ₜ[k] m) :=
  liftPull_apply (rightIncl (k := k) (H := H) (A := A)).toRingHom (ModuleCat.of A M)
    (tilde (R := CommRingCat.of (H ⊗[k] A)) (tensorCat k H A M))
    ((tildeLin (tensorCat k H A M)).comp oneTensor) m

private lemma tildeToProj_eval (z : H ⊗[k] M) :
    (tildeToProj (A := A)).app ⊤ (tildeGlobal (A := H ⊗[k] A) z) = projComparison z :=
  tildeHom_app _ _ _

private lemma projToTilde_comparison (z : H ⊗[k] M) :
    globalMap (projToTilde (k := k) (H := H) (A := A)) (projComparison z) =
      tildeLin (tensorCat k H A M) z := by
  let p := projToTilde (k := k) (H := H) (A := A) (M := M)
  change globalMap p (projComparison z) = tildeLin (tensorCat k H A M) z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul h m =>
    let b : H ⊗[k] A := h ⊗ₜ[k] (1 : A)
    let t : H ⊗[k] M := 1 ⊗ₜ[k] m
    let g := pullGlobal (proj k H A) (tilde (ModuleCat.of A M)) (tildeGlobal (A := A) m)
    have h₁ : projComparison (h ⊗ₜ[k] m) = b • g := projComparison_tmul h m
    have h₂ : globalMap p g = tildeLin (tensorCat k H A M) t :=
      projToTilde_eval (k := k) (H := H) (A := A) (M := M) m
    have h₃ : b • t = h ⊗ₜ[k] m := by
      change (h ⊗ₜ[k] (1 : A)) • ((1 : H) ⊗ₜ[k] m) = h ⊗ₜ[k] m
      rw [tensor_smul_tmul, mul_one, one_smul]
    calc
      globalMap p (projComparison (h ⊗ₜ[k] m)) = globalMap p (b • g) :=
        congrArg (globalMap p) h₁
      _ = b • globalMap p g := (globalMap p).map_smul b g
      _ = b • tildeLin (tensorCat k H A M) t := congrArg (b • ·) h₂
      _ = tildeLin (tensorCat k H A M) (b • t) := (tildeLin (tensorCat k H A M)).map_smul b t |>.symm
      _ = tildeLin (tensorCat k H A M) (h ⊗ₜ[k] m) := congrArg (tildeLin (tensorCat k H A M)) h₃

private lemma projComparison_one (m : M) :
    projComparison ((1 : H) ⊗ₜ[k] m) =
      pullGlobal (proj k H A) (tilde (ModuleCat.of A M)) (tildeGlobal (A := A) m) := by
  rw [projComparison_tmul, ← Algebra.TensorProduct.one_def, one_smul]

private def projIso :
    tilde (R := CommRingCat.of (H ⊗[k] A)) (tensorCat k H A M) ≅ projF k H A (ModuleCat.of A M) where
  hom := tildeToProj
  inv := projToTilde
  hom_inv_id := by
    apply tildeHom_ext
    intro z
    change globalMap projToTilde (globalMap tildeToProj (tildeLin (tensorCat k H A M) z)) =
      tildeLin (tensorCat k H A M) z
    exact (congrArg (globalMap projToTilde) (tildeToProj_eval (A := A) z)).trans
      (projToTilde_comparison z)
  inv_hom_id := by
    apply homPull_ext (proj k H A) (ModuleCat.of A M) (projF k H A (ModuleCat.of A M))
    intro m
    let g := pullGlobal (proj k H A) (tilde (ModuleCat.of A M)) (tildeGlobal (A := A) m)
    change globalMap tildeToProj (globalMap projToTilde g) = g
    exact (congrArg (globalMap tildeToProj) (projToTilde_eval (H := H) m)).trans
      ((tildeToProj_eval (A := A) ((1 : H) ⊗ₜ[k] m)).trans (projComparison_one m))

private def projGlobalIso :
    H ⊗[k] M ≃ₗ[H ⊗[k] A] Γ(projF k H A (ModuleCat.of A M), ⊤) :=
  LinearEquiv.ofBijective (projComparison (A := A)) <| by
    let j := (tilde.isoTop (R := CommRingCat.of (H ⊗[k] A)) (tensorCat k H A M)).hom
    have h₁ : Function.Bijective (tildeLin (tensorCat k H A M)) :=
      (ConcreteCategory.isIso_iff_bijective j).mp (by dsimp [j]; infer_instance)
    let i := projIso (k := k) (H := H) (A := A) (M := M)
    have h₂ : Function.Bijective (globalMap i.hom) :=
      (ConcreteCategory.isIso_iff_bijective (i.hom.app ⊤)).mp inferInstance
    have h : (fun z => globalMap i.hom (tildeLin (tensorCat k H A M) z)) =
        (projComparison (A := A) : H ⊗[k] M → _) :=
      funext fun z => tildeToProj_eval (A := A) z
    rw [← h]
    exact h₂.comp h₁

private lemma projGlobalIso_apply (z : H ⊗[k] M) :
    projGlobalIso (A := A) z = projComparison z := rfl

end ProjIso

section Coaction

open TensorProduct

variable {k H M : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M]

private abbrev S : H →ₗ[k] H := HopfAlgebra.antipode k
private abbrev Δ : H →ₗ[k] H ⊗[k] H := Coalgebra.comul
private abbrev ε : H →ₗ[k] k := Coalgebra.counit

private def coactionUnit (c : M →ₗ[k] H ⊗[k] M) : M →ₗ[k] M :=
  (TensorProduct.lid k M).toLinearMap ∘ₗ TensorProduct.map ε LinearMap.id ∘ₗ c

private def Coassoc (c : M →ₗ[k] H ⊗[k] M) : Prop :=
  ∀ m, TensorProduct.map LinearMap.id c (c m) =
    TensorProduct.assoc k H H M (TensorProduct.map Δ LinearMap.id (c m))

private def extendCoact (c : M →ₗ[k] H ⊗[k] M) (s : H →ₗ[k] H) :
    H ⊗[k] M →ₗ[H] H ⊗[k] M :=
  (TensorProduct.map s LinearMap.id ∘ₗ c).liftBaseChange H

private lemma extendCoact_tmul (c : M →ₗ[k] H ⊗[k] M) (s : H →ₗ[k] H) (h : H) (m : M) :
    extendCoact c s (h ⊗ₜ[k] m) = h • TensorProduct.map s LinearMap.id (c m) := rfl

private def contract (s t : H →ₗ[k] H) : H ⊗[k] (H ⊗[k] M) →ₗ[k] H ⊗[k] M :=
  TensorProduct.map (LinearMap.mul' k H ∘ₗ TensorProduct.map s t) LinearMap.id ∘ₗ
    (TensorProduct.assoc k H H M).symm.toLinearMap

private lemma contract_tmul (s t : H →ₗ[k] H) (x y : H) (m : M) :
    contract s t (x ⊗ₜ[k] (y ⊗ₜ[k] m)) = (s x * t y) ⊗ₜ[k] m := by
  simp [contract]

private lemma extendCoact_contract (c : M →ₗ[k] H ⊗[k] M) (s t : H →ₗ[k] H)
    (z : H ⊗[k] M) :
    extendCoact c t (TensorProduct.map s LinearMap.id z) =
      contract s t (TensorProduct.map LinearMap.id c z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul h m =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, extendCoact_tmul]
    induction c m using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, tmul_add, smul_add, hx, hy]
    | tmul x v =>
      rw [contract_tmul, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.smul_tmul']
      rfl

private lemma extendCoact_cancel (c : M →ₗ[k] H ⊗[k] M) (hc : Coassoc c)
    (hu : ∀ m, coactionUnit c m = m) (s t : H →ₗ[k] H)
    (h : ∀ x, LinearMap.mul' k H (TensorProduct.map s t (Δ x)) = algebraMap k H (ε x)) :
    ∀ z, extendCoact c t (extendCoact c s z) = z := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x m =>
    rw [extendCoact_tmul, LinearMap.map_smul, extendCoact_contract, hc m]
    have h' (z : H ⊗[k] M) :
        contract s t (TensorProduct.assoc k H H M (TensorProduct.map Δ LinearMap.id z)) =
          1 ⊗ₜ[k] TensorProduct.lid k M (TensorProduct.map ε LinearMap.id z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, tmul_add, ha, hb]
      | tmul a m =>
        simp only [contract, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
          TensorProduct.map_tmul, LinearMap.id_apply, h, TensorProduct.lid_tmul]
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        simp [Algebra.smul_def]
    rw [h']
    change x • ((1 : H) ⊗ₜ[k] coactionUnit c m) = x ⊗ₜ[k] m
    rw [hu, ← TensorProduct.tmul_eq_smul_one_tmul]

private lemma extendCoact_bijective (c : M →ₗ[k] H ⊗[k] M) (hc : Coassoc c)
    (hu : ∀ m, coactionUnit c m = m) :
    Function.Bijective (extendCoact c LinearMap.id) := by
  have left : Function.LeftInverse (extendCoact c S) (extendCoact c LinearMap.id) :=
    extendCoact_cancel c hc hu _ _ <| fun x =>
      HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) x
  have right : Function.RightInverse (extendCoact c S) (extendCoact c LinearMap.id) :=
    extendCoact_cancel c hc hu _ _ <| fun x =>
      HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) x
  exact ⟨left.injective, right.surjective⟩

private lemma coactionUnit_eq (c : M →ₗ[k] H ⊗[k] M) (hc : Coassoc c)
    (hi : Function.Injective c) (m : M) : coactionUnit c m = m := by
  let E : H ⊗[k] (H ⊗[k] M) →ₗ[k] H ⊗[k] M :=
    (TensorProduct.lid k (H ⊗[k] M)).toLinearMap ∘ₗ TensorProduct.map ε LinearMap.id
  have l (z : H ⊗[k] M) :
      E (TensorProduct.map LinearMap.id c z) =
        c (TensorProduct.lid k M (TensorProduct.map ε LinearMap.id z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp [E]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x m => simp [E]
  have r (z : H ⊗[k] M) :
      E (TensorProduct.assoc k H H M (TensorProduct.map Δ LinearMap.id z)) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp [E]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x m =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      have h (v : H ⊗[k] H) :
          E (TensorProduct.assoc k H H M (v ⊗ₜ[k] m)) =
            TensorProduct.lid k H (TensorProduct.map ε LinearMap.id v) ⊗ₜ[k] m := by
        induction v using TensorProduct.induction_on with
        | zero => simp [E]
        | add y z hy hz => simp only [add_tmul, map_add, hy, hz]
        | tmul y z => simp [E, TensorProduct.smul_tmul']
      rw [h]
      congr 1
      change TensorProduct.lid k H (ε.rTensor H (Δ x)) = x
      rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  exact hi ((l (c m)).symm.trans ((congrArg E (hc m)).trans (r (c m))))

end Coaction

section Twist

open TensorProduct

variable {k H A M : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
variable (action : AlgebraAction k H A)

private lemma tensor_left_smul (h : H) (z : H ⊗[k] M) :
    (h ⊗ₜ[k] (1 : A)) • z = h • z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, hx, hy]
  | tmul x m => rw [tensor_smul_tmul, TensorProduct.smul_tmul', one_smul] <;> rfl

private def twistAlg : H ⊗[k] A →ₐ[k] H ⊗[k] A :=
  Algebra.TensorProduct.productMap leftIncl action.coact

private lemma twistAlg_right : (twistAlg action).comp rightIncl = action.coact :=
  Algebra.TensorProduct.productMap_right _ _

private lemma twistAlg_left (h : H) :
    twistAlg action (h ⊗ₜ[k] (1 : A)) = h ⊗ₜ[k] (1 : A) :=
  Algebra.TensorProduct.productMap_left_apply _ _ h

private lemma tmul_one_mul (h : H) (z : H ⊗[k] A) :
    (h ⊗ₜ[k] (1 : A)) * z = h • z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [mul_add, smul_add, hx, hy]
  | tmul x a => rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul', one_mul] <;> rfl

private lemma twistAlg_bijective : Function.Bijective (twistAlg action) := by
  let c := action.coact.toLinearMap
  have hc : Coassoc c := fun a =>
    DFunLike.congr_fun action.coassoc a
  have hu : ∀ a, coactionUnit c a = a := fun a =>
    DFunLike.congr_fun action.counit a
  have h (z : H ⊗[k] A) : twistAlg action z = extendCoact c LinearMap.id z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x a =>
      rw [twistAlg, Algebra.TensorProduct.productMap_apply_tmul, extendCoact_tmul,
        TensorProduct.map_id, LinearMap.id_apply]
      exact tmul_one_mul x (action.coact a)
  change Function.Bijective (fun z => twistAlg action z)
  rw [funext h]
  exact extendCoact_bijective c hc hu

private def rationalSemi (r : RationalModuleStructure action M) :
    M →ₛₗ[action.coact.toRingHom] H ⊗[k] M where
  toFun := r.coact
  map_add' := r.coact.map_add
  map_smul' a m := r.compatible a m

private def twistedSemi {P : Type u} [AddCommGroup P] [Module (H ⊗[k] A) P]
    (f : M →ₛₗ[action.coact.toRingHom] P) :
    M →ₛₗ[((twistAlg action).comp rightIncl).toRingHom] P where
  toFun := f
  map_add' := f.map_add
  map_smul' a m := by
    change f (a • m) = ((twistAlg action).comp rightIncl) a • f m
    rw [twistAlg_right]
    exact f.map_smulₛₗ a m

private def rationalTwist (r : RationalModuleStructure action M) :
    H ⊗[k] M →ₛₗ[(twistAlg action).toRingHom] H ⊗[k] M :=
  tensorLift (twistAlg action) (twistedSemi action (rationalSemi action r))

private lemma twistedSemi_apply {P : Type u} [AddCommGroup P] [Module (H ⊗[k] A) P]
    (f : M →ₛₗ[action.coact.toRingHom] P) (m : M) :
    twistedSemi action f m = f m := rfl

private lemma rationalTwist_tmul (r : RationalModuleStructure action M) (h : H) (m : M) :
    rationalTwist action r (h ⊗ₜ[k] m) = h • r.coact m := by
  rw [rationalTwist, tensorLift_tmul, twistAlg_left, twistedSemi_apply, tensor_left_smul] <;> rfl

private lemma rationalTwist_bijective (r : RationalModuleStructure action M) :
    Function.Bijective (rationalTwist action r) := by
  have h (z : H ⊗[k] M) : rationalTwist action r z = extendCoact r.coact LinearMap.id z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul h m => rw [rationalTwist_tmul, extendCoact_tmul, TensorProduct.map_id, LinearMap.id_apply]
  change Function.Bijective (fun z => rationalTwist action r z)
  rw [funext h]
  exact extendCoact_bijective r.coact r.coassoc r.counit

end Twist

section Cocycle


variable {k H A M : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
variable (action : AlgebraAction k H A)

private abbrev baseF := tilde (R := CommRingCat.of A) (ModuleCat.of A M)
private abbrev actionF := (pullback (act action)).obj (baseF (A := A) (M := M))
private abbrev projectionF := projF k H A (ModuleCat.of A M)
private abbrev evalGenerator {X : Scheme.{u}} (f : X ⟶ affineSpec A)
    (m : M) := pullGlobal f (baseF (A := A) (M := M)) (tildeGlobal (A := A) m)

private def reroutePull {X Y Z : Scheme.{u}} (f q : X ⟶ Y) (p g : Y ⟶ Z)
    (e : f ≫ p = q ≫ g) (F : Z.Modules) :
    (pullback f).obj ((pullback p).obj F) ⟶ (pullback q).obj ((pullback g).obj F) :=
  (pullbackComp f p).hom.app F ≫ (pullbackCongr e).hom.app F ≫ (pullbackComp q g).inv.app F

private lemma reroutePull_eval {X Y Z : Scheme.{u}} (f q : X ⟶ Y) (p g : Y ⟶ Z)
    (e : f ≫ p = q ≫ g) (F : Z.Modules) (s : Γ(F, ⊤)) :
    (reroutePull f q p g e F).app ⊤
        (pullGlobal f ((pullback p).obj F) (pullGlobal p F s)) =
      pullGlobal q ((pullback g).obj F) (pullGlobal g F s) := by
  simp only [reroutePull, Hom.comp_app, ConcreteCategory.comp_apply]
  rw [pullGlobal_comp_hom f p F s, pullGlobal_congr e F s, pullGlobal_comp_inv q g F s]

private def pathLeft {X Y Z : Scheme.{u}} (f q r : X ⟶ Y) (g p : Y ⟶ Z)
    (e₁ : f ≫ p = q ≫ g) (e₂ : q ≫ p = r ≫ p) {F : Z.Modules}
    (L : (pullback g).obj F ≅ (pullback p).obj F) :
    (pullback (f ≫ g)).obj F ⟶ (pullback (r ≫ p)).obj F :=
  (pullIsoAlong f L).hom ≫ (pullbackCongr e₁).hom.app F ≫
    (pullIsoAlong q L).hom ≫ (pullbackCongr e₂).hom.app F

private def pathRight {X Y Z : Scheme.{u}} (f r : X ⟶ Y) (g p : Y ⟶ Z)
    (e₃ : f ≫ g = r ≫ g) {F : Z.Modules} (L : (pullback g).obj F ≅ (pullback p).obj F) :
    (pullback (f ≫ g)).obj F ⟶ (pullback (r ≫ p)).obj F :=
  (pullbackCongr e₃).hom.app F ≫ (pullIsoAlong r L).hom

private def toNestedPull {X Y Z : Scheme.{u}} (q r : X ⟶ Y) (p : Y ⟶ Z)
    (e₂ : q ≫ p = r ≫ p) (F : Z.Modules) :
    (pullback (r ≫ p)).obj F ≅ (pullback q).obj ((pullback p).obj F) :=
  ((pullbackCongr e₂).app F).symm ≪≫ ((pullbackComp q p).app F).symm

private lemma pathLeft_eval {X Y Z : Scheme.{u}} (f q r : X ⟶ Y) (g p : Y ⟶ Z)
    (e₁ : f ≫ p = q ≫ g) (e₂ : q ≫ p = r ≫ p) {F : Z.Modules}
    (L : (pullback g).obj F ≅ (pullback p).obj F) (s : Γ(F, ⊤)) :
    (pathLeft f q r g p e₁ e₂ L ≫ (toNestedPull q r p e₂ F).hom).app ⊤
        (pullGlobal (f ≫ g) F s) =
      (reroutePull f q p g e₁ F ≫ (pullback q).map L.hom).app ⊤
        (pullGlobal f ((pullback p).obj F) (L.hom.app ⊤ (pullGlobal g F s))) := by
  have h : pathLeft f q r g p e₁ e₂ L ≫ (toNestedPull q r p e₂ F).hom =
      ((pullbackComp f g).inv.app F ≫ (pullback f).map L.hom) ≫
        (reroutePull f q p g e₁ F ≫ (pullback q).map L.hom) := by
    simp only [pathLeft, toNestedPull, reroutePull, pullIsoAlong, Iso.trans_hom, Iso.symm_hom,
      Iso.app_inv, Iso.app_hom, Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_app_assoc,
      Iso.hom_inv_id_app, Functor.comp_obj, Category.comp_id]
  rw [h]
  simp only [Hom.comp_app, ConcreteCategory.comp_apply]
  rw [pullGlobal_comp_inv f g F s, pullGlobal_naturality f L.hom (pullGlobal g F s)]

private lemma pullCongr_inv {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    (pullbackCongr h).inv = (pullbackCongr h.symm).hom := by
  subst g
  simp [pullbackCongr]

private lemma pathRight_eval {X Y Z : Scheme.{u}} (f q r : X ⟶ Y) (g p : Y ⟶ Z)
    (e₂ : q ≫ p = r ≫ p) (e₃ : f ≫ g = r ≫ g) {F : Z.Modules}
    (L : (pullback g).obj F ≅ (pullback p).obj F) (s : Γ(F, ⊤)) :
    (pathRight f r g p e₃ L ≫ (toNestedPull q r p e₂ F).hom).app ⊤ (pullGlobal (f ≫ g) F s) =
      (reroutePull r q p p e₂.symm F).app ⊤
        (pullGlobal r ((pullback p).obj F) (L.hom.app ⊤ (pullGlobal g F s))) := by
  have h : pathRight f r g p e₃ L ≫ (toNestedPull q r p e₂ F).hom =
      (pullbackCongr e₃).hom.app F ≫ ((pullbackComp r g).inv.app F ≫ (pullback r).map L.hom) ≫
        reroutePull r q p p e₂.symm F := by
    simp only [pathRight, toNestedPull, reroutePull, pullIsoAlong, Iso.trans_hom, Iso.symm_hom,
      Iso.app_inv, Iso.app_hom, Functor.mapIso_hom, Category.assoc, pullCongr_inv]
  rw [h]
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, pullGlobal_congr, pullGlobal_comp_inv]
  exact congrArg _ (pullGlobal_naturality r L.hom _)

private lemma pathLeft_global_eval {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f q r : affineSpec T ⟶ affineSpec S) (g p : affineSpec S ⟶ affineSpec R)
    (e₁ : f ≫ p = q ≫ g) (e₂ : q ≫ p = r ≫ p) {F : (affineSpec R).Modules}
    (L : (pullback g).obj F ≅ (pullback p).obj F) (s : Γ(F, ⊤)) :
    (pathLeft f q r g p e₁ e₂ L ≫ (toNestedPull q r p e₂ F).hom).app ⊤
        (pullGlobal (f ≫ g) F s) =
      globalMap (reroutePull f q p g e₁ F ≫ (pullback q).map L.hom)
        (pullGlobal f ((pullback p).obj F) (L.hom.app ⊤ (pullGlobal g F s))) :=
  (pathLeft_eval f q r g p e₁ e₂ L s).trans (globalMap_apply _ _).symm

private lemma pathRight_global_eval {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f q r : affineSpec T ⟶ affineSpec S) (g p : affineSpec S ⟶ affineSpec R)
    (e₂ : q ≫ p = r ≫ p) (e₃ : f ≫ g = r ≫ g) {F : (affineSpec R).Modules}
    (L : (pullback g).obj F ≅ (pullback p).obj F) (s : Γ(F, ⊤)) :
    (pathRight f r g p e₃ L ≫ (toNestedPull q r p e₂ F).hom).app ⊤ (pullGlobal (f ≫ g) F s) =
      globalMap (reroutePull r q p p e₂.symm F)
        (pullGlobal r ((pullback p).obj F) (L.hom.app ⊤ (pullGlobal g F s))) :=
  (pathRight_eval f q r g p e₂ e₃ L s).trans (globalMap_apply _ _).symm

private abbrev projB := proj23 k H A
private abbrev fAct := idTimesAct action
private abbrev fMul := mulTimesIdSpec k H A
private abbrev pAct := projAct action
private abbrev pMul := projMul (k := k) (H := H) (A := A)
private abbrev aAssoc := actAssoc action

private abbrev P2 := (pullback (projB (k := k) (H := H) (A := A))).obj
  (projectionF (k := k) (H := H) (A := A) (M := M))

private def projComparison₂ :
    H ⊗[k] (H ⊗[k] M) →ₗ[H ⊗[k] (H ⊗[k] A)] Γ(P2 (k := k) (H := H) (A := A) (M := M), ⊤) :=
  globalMap ((pullback (projB (k := k) (H := H) (A := A))).map
    (projIso (k := k) (H := H) (A := A) (M := M)).hom) ∘ₗ
      (projGlobalIso (k := k) (H := H) (A := H ⊗[k] A) (M := H ⊗[k] M)).toLinearMap

private lemma projComparison₂_injective :
    Function.Injective (projComparison₂ (k := k) (H := H) (A := A) (M := M)) := by
  let q := projB (k := k) (H := H) (A := A)
  let i := projIso (k := k) (H := H) (A := A) (M := M)
  let j := projGlobalIso (k := k) (H := H) (A := H ⊗[k] A) (M := H ⊗[k] M)
  have h : Function.Injective (((pullback q).map i.hom).app ⊤) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance |>.injective
  exact h.comp j.injective

private lemma projComparison₂_tmul (h : H) (z : H ⊗[k] M) :
    projComparison₂ (A := A) (h ⊗ₜ[k] z) =
      (h ⊗ₜ[k] (1 : H ⊗[k] A)) • pullGlobal (projB (k := k) (H := H) (A := A))
        (projectionF (k := k) (H := H) (A := A) (M := M)) (projComparison z) := by
  let q := projB (k := k) (H := H) (A := A)
  let i := projIso (k := k) (H := H) (A := A) (M := M)
  let F := tilde (R := CommRingCat.of (H ⊗[k] A)) (tensorCat k H A M)
  let b : H ⊗[k] (H ⊗[k] A) := h ⊗ₜ[k] (1 : H ⊗[k] A)
  let t := tildeGlobal (A := H ⊗[k] A) z
  let J := globalMap ((pullback q).map i.hom)
  change J (projComparison (A := H ⊗[k] A) (h ⊗ₜ[k] z)) = _
  have h₁ : projComparison (A := H ⊗[k] A) (h ⊗ₜ[k] z) = b • pullGlobal q F t :=
    projComparison_tmul (A := H ⊗[k] A) h z
  have h₂ : J (pullGlobal q F t) =
      pullGlobal q (projectionF (k := k) (H := H) (A := A) (M := M)) (projComparison z) :=
    (pullGlobal_naturality q i.hom t).trans
      (congrArg (pullGlobal q _) (tildeToProj_eval (A := A) z))
  exact (congrArg J h₁).trans
    ((J.map_smul b (pullGlobal q F t)).trans (congrArg (b • ·) h₂))

private lemma pullGlobal_mapSpec_smul {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (G : (affineSpec R).Modules) (b : R) (s : Γ(G, ⊤)) :
    pullGlobal (mapSpec f) G (b • s) = f b • pullGlobal (mapSpec f) G s :=
  (pullSections f G).map_smulₛₗ b s

private lemma reroutePull_map_global_eval {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f q : affineSpec T ⟶ affineSpec S) (p g : affineSpec S ⟶ affineSpec R)
    (e : f ≫ p = q ≫ g) {F : (affineSpec R).Modules}
    (L : (pullback g).obj F ⟶ (pullback p).obj F) (s : Γ(F, ⊤)) {v : Γ((pullback p).obj F, ⊤)}
    (hv : L.app ⊤ (pullGlobal g F s) = v) :
    globalMap (A := T) (reroutePull f q p g e F ≫ (pullback q).map L)
        (pullGlobal f ((pullback p).obj F) (pullGlobal p F s)) =
      pullGlobal q ((pullback p).obj F) v := by
  rw [← hv]
  rw [globalMap_apply, Hom.comp_app, ConcreteCategory.comp_apply, reroutePull_eval f q p g e F s]
  exact pullGlobal_naturality q L (pullGlobal g F s)

private lemma reroutePull_global_eval {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f q : affineSpec T ⟶ affineSpec S) (p g : affineSpec S ⟶ affineSpec R)
    (e : f ≫ p = q ≫ g) (F : (affineSpec R).Modules) (s : Γ(F, ⊤)) :
    globalMap (A := T) (reroutePull f q p g e F)
        (pullGlobal f ((pullback p).obj F) (pullGlobal p F s)) =
      pullGlobal q ((pullback g).obj F) (pullGlobal g F s) :=
  (globalMap_apply _ _).trans (reroutePull_eval f q p g e F s)

private lemma transfer_smul {S T : Type u} [CommRing S] [CommRing T]
    (φ : S →+* T) (P : (affineSpec S).Modules) {Q : (affineSpec T).Modules}
    (J : (pullback (mapSpec φ)).obj P ⟶ Q)
    {b : S} {d : T} {x t : Γ(P, ⊤)} {y v : Γ(Q, ⊤)}
    (hx : x = b • t) (hd : φ b = d)
    (hv : globalMap (A := T) J (pullGlobal (mapSpec φ) P t) = v)
    (hy : y = d • v) :
    globalMap (A := T) J (pullGlobal (mapSpec φ) P x) = y := by
  rw [hx, pullGlobal_mapSpec_smul, LinearMap.map_smul, hd, hv, hy]

private lemma left_scalar {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (φ : S →+* T) (q : affineSpec T ⟶ affineSpec S) (p g : affineSpec S ⟶ affineSpec R)
    (e : mapSpec φ ≫ p = q ≫ g) {F : (affineSpec R).Modules}
    (L : (pullback g).obj F ⟶ (pullback p).obj F) (s : Γ(F, ⊤))
    {b : S} {d : T} {x v : Γ((pullback p).obj F, ⊤)}
    {y : Γ((pullback q).obj ((pullback p).obj F), ⊤)}
    (hx : x = b • pullGlobal p F s) (hd : φ b = d)
    (hv : L.app ⊤ (pullGlobal g F s) = v)
    (hy : y = d • pullGlobal q ((pullback p).obj F) v) :
    globalMap (A := T) (reroutePull (mapSpec φ) q p g e F ≫ (pullback q).map L)
      (pullGlobal (mapSpec φ) ((pullback p).obj F) x) = y :=
  transfer_smul φ ((pullback p).obj F) _ hx hd
    (reroutePull_map_global_eval (R := R) (S := S) (T := T) (mapSpec φ) q p g e L s hv) hy

private lemma right_scalar {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (φ : S →+* T) (q : affineSpec T ⟶ affineSpec S) (p : affineSpec S ⟶ affineSpec R)
    (e : mapSpec φ ≫ p = q ≫ p) {F : (affineSpec R).Modules} (s : Γ(F, ⊤))
    {b : S} {d : T} {x : Γ((pullback p).obj F, ⊤)}
    {y : Γ((pullback q).obj ((pullback p).obj F), ⊤)}
    (hx : x = b • pullGlobal p F s) (hd : φ b = d)
    (hy : y = d • pullGlobal q ((pullback p).obj F) (pullGlobal p F s)) :
    globalMap (A := T) (reroutePull (mapSpec φ) q p p e F)
      (pullGlobal (mapSpec φ) ((pullback p).obj F) x) = y :=
  transfer_smul φ ((pullback p).obj F) _ hx hd
    (reroutePull_global_eval (R := R) (S := S) (T := T) (mapSpec φ) q p p e F s) hy

private abbrev actionRingHom := (Algebra.TensorProduct.map (AlgHom.id k H) action.coact).toRingHom

private lemma actionRingHom_tmul_one (h : H) :
    actionRingHom action (h ⊗ₜ[k] (1 : A)) = h ⊗ₜ[k] (1 : H ⊗[k] A) :=
  (Algebra.TensorProduct.map_tmul (AlgHom.id k H) action.coact h (1 : A)).trans
    (congrArg (fun a : H ⊗[k] A => h ⊗ₜ[k] a) (map_one action.coact))

private lemma pullGlobal_zero {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules) :
    pullGlobal f F 0 = 0 := (((pullbackPushforwardAdjunction f).unit.app F).app ⊤).hom.map_zero

private lemma pullGlobal_add {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules)
    (x y : Γ(F, ⊤)) : pullGlobal f F (x + y) = pullGlobal f F x + pullGlobal f F y :=
  (((pullbackPushforwardAdjunction f).unit.app F).app ⊤).hom.map_add x y

private lemma projComparison₂_assoc_tmul (v : H ⊗[k] H) (m : M) :
    projComparison₂ (A := A) (TensorProduct.assoc k H H M (v ⊗ₜ[k] m)) =
      Algebra.TensorProduct.assoc k k k H H A (v ⊗ₜ[k] (1 : A)) •
        pullGlobal (projB (k := k) (H := H) (A := A))
          (projectionF (k := k) (H := H) (A := A) (M := M)) (evalGenerator (proj k H A) m) := by
  induction v using TensorProduct.induction_on with
  | zero =>
    simp only [TensorProduct.zero_tmul, map_zero]
    let w := pullGlobal (projB (k := k) (H := H) (A := A))
      (projectionF (k := k) (H := H) (A := A) (M := M)) (evalGenerator (proj k H A) m)
    exact (zero_smul (H ⊗[k] (H ⊗[k] A)) w).symm
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, add_smul, hx, hy]
  | tmul x y =>
    rw [TensorProduct.assoc_tmul, Algebra.TensorProduct.assoc_tmul,
      projComparison₂_tmul, projComparison_tmul, pullGlobal_mapSpec_smul]
    have hs :
        (rightIncl (k := k) (H := H) (A := H ⊗[k] A)).toRingHom (y ⊗ₜ[k] (1 : A)) =
          (1 : H) ⊗ₜ[k] (y ⊗ₜ[k] (1 : A)) := rfl
    let T := H ⊗[k] (H ⊗[k] A)
    let b : T := x ⊗ₜ[k] (1 : H ⊗[k] A)
    let d : T := (rightIncl (k := k) (H := H) (A := H ⊗[k] A)).toRingHom (y ⊗ₜ[k] (1 : A))
    have hb : b * d = x ⊗ₜ[k] (y ⊗ₜ[k] (1 : A)) := by
      change (x ⊗ₜ[k] (1 : H ⊗[k] A)) *
        (rightIncl (k := k) (H := H) (A := H ⊗[k] A)).toRingHom (y ⊗ₜ[k] (1 : A)) = _
      rw [hs, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    let w := pullGlobal (projB (k := k) (H := H) (A := A))
      (projectionF (k := k) (H := H) (A := A) (M := M)) (evalGenerator (proj k H A) m)
    exact (mul_smul b d w).symm.trans (congrArg (fun a : T => a • w) hb)

private lemma mulTimesId_tmul_one (h : H) :
    (mulTimesId k H A).toRingHom (h ⊗ₜ[k] (1 : A)) =
      Algebra.TensorProduct.assoc k k k H H A ((Coalgebra.comul (R := k) h) ⊗ₜ[k] (1 : A)) := by
  change Algebra.TensorProduct.assoc k k k H H A
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k A) (h ⊗ₜ[k] (1 : A))) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rfl

private lemma compare_pullback_homs {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ affineSpec R) (N : ModuleCat R) {G Q : X.Modules}
    (L K : (pullback f).obj (tilde N) ⟶ G) (C : G ≅ Q)
    {V : Type u} (J : V → Γ(Q, ⊤)) (hJ : Function.Injective J)
    (v w : N → V)
    (hL : ∀ n, (L ≫ C.hom).app ⊤ (pullGlobal f (tilde N) (tildeGlobal (A := R) n)) = J (v n))
    (hK : ∀ n, (K ≫ C.hom).app ⊤ (pullGlobal f (tilde N) (tildeGlobal (A := R) n)) = J (w n)) :
    L = K ↔ ∀ n, v n = w n := by
  constructor
  · intro h n
    have hn := congrArg
      (fun P => (P ≫ C.hom).app ⊤ (pullGlobal f (tilde N) (tildeGlobal (A := R) n))) h
    exact hJ ((hL n).symm.trans (hn.trans (hK n)))
  · intro h
    apply (cancel_mono C.hom).1
    apply homPull_ext f N
    intro n
    exact (hL n).trans ((congrArg J (h n)).trans (hK n).symm)

private lemma compare_paths {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f q r : affineSpec T ⟶ affineSpec S) (g p : affineSpec S ⟶ affineSpec R)
    (e₁ : f ≫ p = q ≫ g) (e₂ : q ≫ p = r ≫ p) (e₃ : f ≫ g = r ≫ g)
    (N : ModuleCat R) (L : (pullback g).obj (tilde N) ≅ (pullback p).obj (tilde N))
    {V : Type u} (J : V → Γ((pullback q).obj ((pullback p).obj (tilde N)), ⊤))
    (hJ : Function.Injective J) (w : N → Γ((pullback p).obj (tilde N), ⊤))
    (vL vR : N → V)
    (he : ∀ n, L.hom.app ⊤ (pullGlobal g (tilde N) (tildeGlobal (A := R) n)) = w n)
    (hL : ∀ n, globalMap (A := T) (reroutePull f q p g e₁ (tilde N) ≫ (pullback q).map L.hom)
        (pullGlobal f ((pullback p).obj (tilde N)) (w n)) = J (vL n))
    (hR : ∀ n, globalMap (A := T) (reroutePull r q p p e₂.symm (tilde N))
        (pullGlobal r ((pullback p).obj (tilde N)) (w n)) = J (vR n)) :
    pathLeft f q r g p e₁ e₂ L = pathRight f r g p e₃ L ↔ ∀ n, vL n = vR n := by
  apply compare_pullback_homs (f ≫ g) N _ _ (toNestedPull q r p e₂ (tilde N)) J hJ vL vR
  · intro n
    rw [pathLeft_global_eval f q r g p e₁ e₂ L, he n]
    exact hL n
  · intro n
    rw [pathRight_global_eval f q r g p e₂ e₃ L, he n]
    exact hR n

private def sectionsTransfer {S T : Type u} [CommRing S] [CommRing T]
    (f : affineSpec T ⟶ affineSpec S) (P : (affineSpec S).Modules) {Q : (affineSpec T).Modules}
    (J : (pullback f).obj P ⟶ Q) (x : Γ(P, ⊤)) : Γ(Q, ⊤) :=
  globalMap J (pullGlobal f P x)

private lemma sectionsTransfer_zero {S T : Type u} [CommRing S] [CommRing T]
    (f : affineSpec T ⟶ affineSpec S) (P : (affineSpec S).Modules) {Q : (affineSpec T).Modules}
    (J : (pullback f).obj P ⟶ Q) : sectionsTransfer f P J 0 = 0 := by
  rw [sectionsTransfer, pullGlobal_zero, map_zero]

private lemma sectionsTransfer_add {S T : Type u} [CommRing S] [CommRing T]
    (f : affineSpec T ⟶ affineSpec S) (P : (affineSpec S).Modules) {Q : (affineSpec T).Modules}
    (J : (pullback f).obj P ⟶ Q) (x y : Γ(P, ⊤)) :
    sectionsTransfer f P J (x + y) = sectionsTransfer f P J x + sectionsTransfer f P J y := by
  simp only [sectionsTransfer, pullGlobal_add, map_add]

private lemma rightTransfer_scalar {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (φ : S →+* T) (q : affineSpec T ⟶ affineSpec S) (p : affineSpec S ⟶ affineSpec R)
    (e : mapSpec φ ≫ p = q ≫ p) (F : (affineSpec R).Modules) (s : Γ(F, ⊤))
    {b : S} {d : T} {x : Γ((pullback p).obj F, ⊤)}
    {y : Γ((pullback q).obj ((pullback p).obj F), ⊤)}
    (hx : x = b • pullGlobal p F s) (hd : φ b = d)
    (hy : y = d • pullGlobal q ((pullback p).obj F) (pullGlobal p F s)) :
    sectionsTransfer (mapSpec φ) ((pullback p).obj F) (reroutePull (mapSpec φ) q p p e F) x = y :=
  right_scalar φ q p e s hx hd hy

private lemma sectionsTransfer_tensor {K S T U V : Type u}
    [CommRing K] [CommRing S] [CommRing T]
    [AddCommGroup U] [AddCommGroup V] [Module K U] [Module K V]
    (f : affineSpec T ⟶ affineSpec S) (P : (affineSpec S).Modules) {Q : (affineSpec T).Modules}
    (J : (pullback f).obj P ⟶ Q)
    (C : U ⊗[K] V → Γ(P, ⊤)) (D : U ⊗[K] V → Γ(Q, ⊤))
    (hC0 : C 0 = 0) (hD0 : D 0 = 0)
    (hCa : ∀ x y, C (x + y) = C x + C y) (hDa : ∀ x y, D (x + y) = D x + D y)
    (h : ∀ (x : U) (y : V), sectionsTransfer f P J (C (x ⊗ₜ[K] y)) = D (x ⊗ₜ[K] y))
    (z : U ⊗[K] V) : sectionsTransfer f P J (C z) = D z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [hC0, hD0, sectionsTransfer_zero]
  | tmul x y => exact h x y
  | add x y hx hy => rw [hCa, hDa, sectionsTransfer_add, hx, hy]

private def compareComul (z : H ⊗[k] M) :=
  projComparison₂ (A := A)
    (TensorProduct.assoc k H H M (TensorProduct.map Coalgebra.comul LinearMap.id z))

private lemma compareComul_zero : compareComul (A := A) (0 : H ⊗[k] M) = 0 := by
  simp only [compareComul, map_zero]

private lemma compareComul_add (z w : H ⊗[k] M) :
    compareComul (A := A) (z + w) = compareComul (A := A) z + compareComul (A := A) w := by
  simp only [compareComul, map_add]

private lemma compareComul_tmul (h : H) (m : M) :
    compareComul (A := A) (h ⊗ₜ[k] m) =
      projComparison₂ (A := A) (TensorProduct.assoc k H H M (Coalgebra.comul h ⊗ₜ[k] m)) := by
  rw [compareComul, TensorProduct.map_tmul, LinearMap.id_apply]

private def transferR_eval (z : H ⊗[k] M) := by
  let φ := (mulTimesId k H A).toRingHom
  let q := projB (k := k) (H := H) (A := A)
  let p := proj k H A
  let e := (pMul (k := k) (H := H) (A := A)).symm
  let F := baseF (A := A) (M := M)
  have core := sectionsTransfer_tensor (K := k) (S := H ⊗[k] A) (T := H ⊗[k] (H ⊗[k] A))
      (mapSpec φ) ((pullback p).obj F) (reroutePull (mapSpec φ) q p p e F)
      (fun z : H ⊗[k] M => projComparison (A := A) z) (fun z => compareComul (A := A) z)
      (map_zero (projComparison (k := k) (H := H) (A := A) (M := M))) (compareComul_zero (k := k) (H := H) (A := A) (M := M))
      (map_add (projComparison (k := k) (H := H) (A := A) (M := M))) (compareComul_add (k := k) (H := H) (A := A) (M := M))
  refine core ?_ z
  intro h m
  have hy := (compareComul_tmul (k := k) (H := H) (A := A) (M := M) h m).trans
    (projComparison₂_assoc_tmul (k := k) (H := H) (A := A) (M := M) (Coalgebra.comul h) m)
  have hx := rightTransfer_scalar (R := A) (S := H ⊗[k] A) (T := H ⊗[k] (H ⊗[k] A))
    φ q p e F (tildeGlobal (A := A) m)
    (projComparison_tmul (A := A) h m) (mulTimesId_tmul_one (A := A) h) hy
  exact hx


private def leftSectionsTransfer {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (φ : S →+* T) (q : affineSpec T ⟶ affineSpec S) (p g : affineSpec S ⟶ affineSpec R)
    (e : mapSpec φ ≫ p = q ≫ g) (F : (affineSpec R).Modules)
    (L : (pullback g).obj F ⟶ (pullback p).obj F) (x : Γ((pullback p).obj F, ⊤)) :
    Γ((pullback q).obj ((pullback p).obj F), ⊤) :=
  sectionsTransfer (mapSpec φ) ((pullback p).obj F)
    (reroutePull (mapSpec φ) q p g e F ≫ (pullback q).map L) x

private lemma leftSectionsTransfer_tensor {K R S T U V : Type u}
    [CommRing K] [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup U] [AddCommGroup V] [Module K U] [Module K V]
    (φ : S →+* T) (q : affineSpec T ⟶ affineSpec S) (p g : affineSpec S ⟶ affineSpec R)
    (e : mapSpec φ ≫ p = q ≫ g) (F : (affineSpec R).Modules)
    (L : (pullback g).obj F ⟶ (pullback p).obj F)
    (C : U ⊗[K] V → Γ((pullback p).obj F, ⊤))
    (D : U ⊗[K] V → Γ((pullback q).obj ((pullback p).obj F), ⊤))
    (hC0 : C 0 = 0) (hD0 : D 0 = 0)
    (hCa : ∀ x y, C (x + y) = C x + C y) (hDa : ∀ x y, D (x + y) = D x + D y)
    (h : ∀ (x : U) (y : V), leftSectionsTransfer φ q p g e F L (C (x ⊗ₜ[K] y)) = D (x ⊗ₜ[K] y))
    (z : U ⊗[K] V) : leftSectionsTransfer φ q p g e F L (C z) = D z :=
  sectionsTransfer_tensor (mapSpec φ) ((pullback p).obj F) _ C D hC0 hD0 hCa hDa h z

private lemma leftTransfer_scalar {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (φ : S →+* T) (q : affineSpec T ⟶ affineSpec S) (p g : affineSpec S ⟶ affineSpec R)
    (e : mapSpec φ ≫ p = q ≫ g) (F : (affineSpec R).Modules)
    (L : (pullback g).obj F ⟶ (pullback p).obj F) (s : Γ(F, ⊤))
    {b : S} {d : T} {x v : Γ((pullback p).obj F, ⊤)}
    {y : Γ((pullback q).obj ((pullback p).obj F), ⊤)}
    (hx : x = b • pullGlobal p F s) (hd : φ b = d)
    (hv : L.app ⊤ (pullGlobal g F s) = v)
    (hy : y = d • pullGlobal q ((pullback p).obj F) v) :
    leftSectionsTransfer φ q p g e F L x = y :=
  left_scalar φ q p g e L s hx hd hv hy

private def compareIter (c : M →ₗ[k] H ⊗[k] M) (z : H ⊗[k] M) :=
  projComparison₂ (A := A) (TensorProduct.map LinearMap.id c z)

private lemma compareIter_zero (c : M →ₗ[k] H ⊗[k] M) :
    compareIter (A := A) c 0 = 0 := by
  simp only [compareIter, map_zero]

private lemma compareIter_add (c : M →ₗ[k] H ⊗[k] M) (z w : H ⊗[k] M) :
    compareIter (A := A) c (z + w) = compareIter (A := A) c z + compareIter (A := A) c w := by
  simp only [compareIter, map_add]

private lemma compareIter_tmul (c : M →ₗ[k] H ⊗[k] M) (h : H) (m : M) :
    compareIter (A := A) c (h ⊗ₜ[k] m) = projComparison₂ (A := A) (h ⊗ₜ[k] c m) := by
  rw [compareIter, TensorProduct.map_tmul, LinearMap.id_apply]

private def transferL_eval (L : actionF (M := M) action ⟶ projectionF (k := k) (H := H) (A := A) (M := M))
    (c : M →ₗ[k] H ⊗[k] M)
    (he : ∀ m, L.app ⊤ (evalGenerator (act action) m) = projComparison (A := A) (c m))
    (z : H ⊗[k] M) := by
  let φ := actionRingHom action
  let q := projB (k := k) (H := H) (A := A)
  let p := proj k H A
  let g := act action
  let e := pAct action
  let F := baseF (A := A) (M := M)
  have core := leftSectionsTransfer_tensor (K := k) (R := A) (S := H ⊗[k] A) (T := H ⊗[k] (H ⊗[k] A))
      φ q p g e F L
      (fun z : H ⊗[k] M => projComparison (A := A) z) (fun z => compareIter (A := A) c z)
      (map_zero (projComparison (k := k) (H := H) (A := A) (M := M))) (compareIter_zero (A := A) c)
      (map_add (projComparison (k := k) (H := H) (A := A) (M := M))) (compareIter_add (A := A) c)
  have pure' (h : H) (m : M) :
      leftSectionsTransfer φ q p g e F L (projComparison (A := A) (h ⊗ₜ[k] m)) =
          compareIter (A := A) c (h ⊗ₜ[k] m) := by
    have hy := (compareIter_tmul (A := A) c h m).trans (projComparison₂_tmul (A := A) h (c m))
    have hx := leftTransfer_scalar (R := A) (S := H ⊗[k] A) (T := H ⊗[k] (H ⊗[k] A))
      φ q p g e F L (tildeGlobal (A := A) m)
      (projComparison_tmul (A := A) h m) (actionRingHom_tmul_one action h) (he m) hy
    exact hx

  exact core pure' z

private lemma compare_transfer_paths {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f q r : affineSpec T ⟶ affineSpec S) (g p : affineSpec S ⟶ affineSpec R)
    (e₁ : f ≫ p = q ≫ g) (e₂ : q ≫ p = r ≫ p) (e₃ : f ≫ g = r ≫ g)
    (φ : S →+* T) (hf : mapSpec φ = f) (e₁' : mapSpec φ ≫ p = q ≫ g)
    {W : Type u} [AddCommGroup W] [Module R W]
    (L : (pullback g).obj (tilde (ModuleCat.of R W)) ≅ (pullback p).obj (tilde (ModuleCat.of R W)))
    {V : Type u} (J : V → Γ((pullback q).obj ((pullback p).obj (tilde (ModuleCat.of R W))), ⊤))
    (hJ : Function.Injective J) (w : W → Γ((pullback p).obj (tilde (ModuleCat.of R W)), ⊤))
    (vL vR : W → V) (C : Prop) (hC : (∀ n, vL n = vR n) ↔ C)
    (he : ∀ n, L.hom.app ⊤ (pullGlobal g (tilde (ModuleCat.of R W)) (tildeGlobal (A := R) n)) = w n)
    (hL : ∀ n, leftSectionsTransfer φ q p g e₁' (tilde (ModuleCat.of R W)) L.hom (w n) = J (vL n))
    (hR : ∀ n, sectionsTransfer r ((pullback p).obj (tilde (ModuleCat.of R W)))
        (reroutePull r q p p e₂.symm (tilde (ModuleCat.of R W))) (w n) = J (vR n)) :
    ((pullIsoAlong f L).hom ≫ (pullbackCongr e₁).hom.app (tilde (ModuleCat.of R W)) ≫
      (pullIsoAlong q L).hom ≫ (pullbackCongr e₂).hom.app (tilde (ModuleCat.of R W)) =
      (pullbackCongr e₃).hom.app (tilde (ModuleCat.of R W)) ≫ (pullIsoAlong r L).hom) ↔ C := by
  subst f
  exact (compare_paths (mapSpec φ) q r g p e₁ e₂ e₃ (ModuleCat.of R W) L J hJ w vL vR he hL hR).trans hC

private lemma cocycle_iff
    (L : (pullback (act action)).obj (tilde (ModuleCat.of A M)) ≅
      (pullback (proj k H A)).obj (tilde (ModuleCat.of A M)))
    (c : M →ₗ[k] H ⊗[k] M)
    (he : ∀ m, L.hom.app ⊤ (evalGenerator (act action) m) = projComparison (A := A) (c m)) :
    ((pullIsoAlong (idTimesAct action) L).hom ≫
      (pullbackCongr (projAct action)).hom.app (tilde (ModuleCat.of A M)) ≫
      (pullIsoAlong (proj23 k H A) L).hom ≫
      (pullbackCongr (projMul (k := k) (H := H) (A := A))).hom.app (tilde (ModuleCat.of A M)) =
    (pullbackCongr (actAssoc action)).hom.app (tilde (ModuleCat.of A M)) ≫
      (pullIsoAlong (mulTimesIdSpec k H A) L).hom) ↔ Coassoc c := by
  have core := compare_transfer_paths (R := A) (S := H ⊗[k] A) (T := H ⊗[k] (H ⊗[k] A))
    (idTimesAct action) (proj23 k H A)
    (mulTimesIdSpec k H A) (act action) (proj k H A)
    (projAct action) (projMul (k := k) (H := H) (A := A)) (actAssoc action)
    (actionRingHom action) rfl (projAct action) (W := M) L
    (fun z : H ⊗[k] (H ⊗[k] M) => projComparison₂ (A := A) z)
    (projComparison₂_injective (k := k) (H := H) (A := A) (M := M))
    (fun m => projComparison (A := A) (c m))
    (fun m => TensorProduct.map LinearMap.id c (c m))
    (fun m => TensorProduct.assoc k H H M (TensorProduct.map Coalgebra.comul LinearMap.id (c m)))
    (Coassoc c) Iff.rfl he
  have cert := core (by
    intro m
    have hx := transferL_eval (k := k) (H := H) (A := A) (M := M) action L.hom c he (c m)
    exact hx) (by
    intro m
    have hx := transferR_eval (k := k) (H := H) (A := A) (M := M) (c m)
    exact hx)
  exact cert

end Cocycle

section Forward

open TensorProduct

variable {k H A M : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
variable (action : AlgebraAction k H A)


private def generatorSemi :
    M →ₛₗ[action.coact.toRingHom] Γ((actionF (M := M) action), ⊤) :=
  (pullSections action.coact.toRingHom (baseF (A := A) (M := M))).comp (tildeLin (ModuleCat.of A M))

private def actionLift :
    (H ⊗[k] M) →ₛₗ[(twistAlg action).toRingHom] Γ((actionF (M := M) action), ⊤) := by
  letI : Module k Γ((actionF (M := M) action), ⊤) := Module.compHom _ (algebraMap k (H ⊗[k] A))
  letI : IsScalarTower k (H ⊗[k] A) Γ((actionF (M := M) action), ⊤) := IsScalarTower.of_compHom _ _ _
  exact tensorLift (twistAlg action) (twistedSemi action (generatorSemi (M := M) action))

private lemma actionLift_tmul (h : H) (m : M) :
    actionLift action (h ⊗ₜ[k] m) = (h ⊗ₜ[k] (1 : A)) • evalGenerator (act action) m := by
  letI : Module k Γ((actionF (M := M) action), ⊤) := Module.compHom _ (algebraMap k (H ⊗[k] A))
  letI : IsScalarTower k (H ⊗[k] A) Γ((actionF (M := M) action), ⊤) := IsScalarTower.of_compHom _ _ _
  exact (tensorLift_tmul (twistAlg action) (twistedSemi action (generatorSemi action)) h m).trans
    (congrArg (fun b : (H ⊗[k] A) => b • evalGenerator (act action) m) (twistAlg_left action h))

private def forwardMap (r : RationalModuleStructure action M) : (actionF (M := M) action) ⟶ (projectionF (k := k) (H := H) (A := A) (M := M)) :=
  liftPull action.coact.toRingHom (ModuleCat.of A M) (projectionF (k := k) (H := H) (A := A) (M := M)) (projComparison.comp (rationalSemi action r))

private lemma forwardMap_eval (r : RationalModuleStructure action M) (m : M) :
    (forwardMap action r).app ⊤ (evalGenerator (act action) m) = projComparison (A := A) (r.coact m) :=
  liftPull_apply action.coact.toRingHom (ModuleCat.of A M) (projectionF (k := k) (H := H) (A := A) (M := M))
    (projComparison.comp (rationalSemi action r)) m

private lemma forwardMap_actionLift (r : RationalModuleStructure action M) (z : (H ⊗[k] M)) :
    globalMap (forwardMap action r) (actionLift action z) =
      projComparison (A := A) (rationalTwist action r z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul h m =>
    rw [actionLift_tmul, LinearMap.map_smul, globalMap_apply, forwardMap_eval,
      rationalTwist_tmul, ← tensor_left_smul (A := A), LinearMap.map_smul]

private def twistEquiv (r : RationalModuleStructure action M) : (H ⊗[k] M) ≃ (H ⊗[k] M) :=
  Equiv.ofBijective (rationalTwist action r) (rationalTwist_bijective action r)

private lemma twistEquiv_apply (r : RationalModuleStructure action M) (z : (H ⊗[k] M)) :
    twistEquiv action r z = rationalTwist action r z := rfl

private def inverseLinear (r : RationalModuleStructure action M) : (H ⊗[k] M) →ₗ[(H ⊗[k] A)] Γ((actionF (M := M) action), ⊤) where
  toFun z := actionLift action ((twistEquiv action r).symm z)
  map_add' := by
    intro x y
    let t := twistEquiv action r
    let J := actionLift (M := M) action
    change J (t.symm (x + y)) = J (t.symm x) + J (t.symm y)
    have h : t.symm (x + y) = t.symm x + t.symm y := by
      apply t.injective
      calc
        t (t.symm (x + y)) = x + y := t.apply_symm_apply _
        _ = t (t.symm x) + t (t.symm y) := by rw [t.apply_symm_apply, t.apply_symm_apply]
        _ = t (t.symm x + t.symm y) := ((rationalTwist action r).map_add _ _).symm
    exact (congrArg J h).trans (J.map_add _ _)
  map_smul' := by
    intro b x
    obtain ⟨a, rfl⟩ := (twistAlg_bijective action).surjective b
    let t := twistEquiv action r
    let J := actionLift (M := M) action
    change J (t.symm (twistAlg action a • x)) = twistAlg action a • J (t.symm x)
    have h : t.symm (twistAlg action a • x) = a • t.symm x := by
      apply t.injective
      calc
        t (t.symm (twistAlg action a • x)) = twistAlg action a • x := t.apply_symm_apply _
        _ = twistAlg action a • t (t.symm x) := by rw [t.apply_symm_apply]
        _ = t (a • t.symm x) := ((rationalTwist action r).map_smulₛₗ _ _).symm
    exact (congrArg J h).trans (J.map_smulₛₗ _ _)

private def inverseMap (r : RationalModuleStructure action M) : (projectionF (k := k) (H := H) (A := A) (M := M)) ⟶ (actionF (M := M) action) :=
  projToTilde ≫ tildeHom (tensorCat k H A M) (inverseLinear action r)

private lemma inverseMap_eval (r : RationalModuleStructure action M) (z : (H ⊗[k] M)) :
    (inverseMap action r).app ⊤ (projComparison z) = actionLift action ((twistEquiv action r).symm z) := by
  change globalMap (tildeHom (tensorCat k H A M) (inverseLinear action r))
    (globalMap projToTilde (projComparison z)) = _
  rw [projToTilde_comparison]
  exact tildeHom_app _ _ _

private def forwardIso (r : RationalModuleStructure action M) : (actionF (M := M) action) ≅ (projectionF (k := k) (H := H) (A := A) (M := M)) where
  hom := forwardMap action r
  inv := inverseMap action r
  hom_inv_id := by
    apply homPull_ext (act action) (ModuleCat.of A M) (actionF (M := M) action)
    intro m
    simp only [Hom.comp_app, ConcreteCategory.comp_apply, forwardMap_eval, inverseMap_eval]
    have ht : twistEquiv action r ((1 : H) ⊗ₜ[k] m) = r.coact m := by
      rw [twistEquiv_apply, rationalTwist_tmul, one_smul]
    rw [← ht, Equiv.symm_apply_apply, actionLift_tmul, ← Algebra.TensorProduct.one_def, one_smul]
    rfl
  inv_hom_id := by
    apply homPull_ext (proj k H A) (ModuleCat.of A M) (projectionF (k := k) (H := H) (A := A) (M := M))
    intro m
    rw [← projComparison_one]
    simp only [Hom.comp_app, ConcreteCategory.comp_apply, inverseMap_eval]
    rw [← globalMap_apply, forwardMap_actionLift, ← twistEquiv_apply, Equiv.apply_symm_apply]
    rfl

end Forward

section Reverse

open TensorProduct

variable {k H A M : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
variable (action : AlgebraAction k H A)

private lemma pullGlobal_id {X : Scheme.{u}} (F : X.Modules) (s : Γ(F, ⊤)) :
    ((pullbackId X).hom.app F).app ⊤ (pullGlobal (𝟙 X) F s) = s := by
  have h := unit_conjugateEquiv Adjunction.id (pullbackPushforwardAdjunction (𝟙 X))
    (pullbackId X).hom F
  rw [conjugateEquiv_pullbackId_hom] at h
  have h' := DFunLike.congr_fun (congrArg (fun v => (v.app ⊤).hom) h.symm) s
  exact h'

private lemma pullGlobal_injective_of_section {X Y : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : g ≫ f = 𝟙 Y) (F : Y.Modules) : Function.Injective (pullGlobal f F) := by
  intro x y he
  have h₁ := congrArg (pullGlobal g ((pullback f).obj F)) he
  rw [← pullGlobal_comp_inv, ← pullGlobal_comp_inv] at h₁
  have h₂ := (ConcreteCategory.isIso_iff_bijective ((pullbackComp g f).inv.app F |>.app ⊤)).mp
    inferInstance |>.injective h₁
  have h₃ := congrArg (((pullbackCongr h).hom.app F).app ⊤) h₂
  rw [pullGlobal_congr, pullGlobal_congr] at h₃
  have h₄ := congrArg (((pullbackId Y).hom.app F).app ⊤) h₃
  simpa only [pullGlobal_id] using h₄

private def unitCoordinates : H ⊗[k] A →ₐ[k] A :=
  (Algebra.TensorProduct.lid k A).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k A))

private lemma unitSection :
    mapSpec (unitCoordinates (k := k) (H := H) (A := A)).toRingHom ≫ act action = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  exact congrArg (fun f : A →ₐ[k] A => CommRingCat.ofHom f.toRingHom) action.counit

private lemma evalGenerator_injective :
    Function.Injective (evalGenerator (M := M) (act action)) := by
  apply (pullGlobal_injective_of_section (unitSection action) (baseF (A := A) (M := M))).comp
  exact (ConcreteCategory.isIso_iff_bijective (tilde.isoTop (R := CommRingCat.of A) (ModuleCat.of A M)).hom).mp
    inferInstance |>.injective

private def evaluatedSemi
    (L : actionF (M := M) action ⟶ projectionF (k := k) (H := H) (A := A) (M := M)) :
    M →ₛₗ[action.coact.toRingHom] H ⊗[k] M :=
  ((projGlobalIso (A := A)).symm.toLinearMap.comp (globalMap L)).comp
    (generatorSemi action)

private def evaluatedCoact
    (L : actionF (M := M) action ⟶ projectionF (k := k) (H := H) (A := A) (M := M)) :
    M →ₗ[k] H ⊗[k] M :=
  toKLinear action.coact (evaluatedSemi action L)

private lemma evaluatedCoact_spec
    (L : actionF (M := M) action ⟶ projectionF (k := k) (H := H) (A := A) (M := M)) (m : M) :
    L.app ⊤ (evalGenerator (act action) m) =
      projComparison (A := A) (evaluatedCoact action L m) := by
  exact (projGlobalIso (A := A) (M := M)).apply_symm_apply _ |>.symm

private lemma evaluatedCoact_injective
    (L : actionF (M := M) action ≅ projectionF (k := k) (H := H) (A := A) (M := M)) :
    Function.Injective (evaluatedCoact action L.hom) := by
  intro m n h
  apply evalGenerator_injective action
  apply (ConcreteCategory.isIso_iff_bijective (L.hom.app ⊤)).mp inferInstance |>.injective
  rw [evaluatedCoact_spec action L.hom, evaluatedCoact_spec action L.hom, h]

private def forward (r : RationalModuleStructure action M) :
    EquivariantSheafStructure action (tilde (ModuleCat.of A M)) where
  linearization := forwardIso action r
  cocycle := (cocycle_iff action (forwardIso action r) r.coact (forwardMap_eval action r)).mpr r.coassoc

private def reverse (e : EquivariantSheafStructure action (tilde (ModuleCat.of A M))) :
    RationalModuleStructure action M := by
  let c := evaluatedCoact action e.linearization.hom
  have h : Coassoc c := (cocycle_iff action e.linearization c (evaluatedCoact_spec action _)).mp e.cocycle
  exact {
    coact := c
    coassoc := h
    counit := coactionUnit_eq c h (evaluatedCoact_injective action e.linearization)
    compatible := (evaluatedSemi action e.linearization.hom).map_smulₛₗ
  }

private lemma rational_ext {r s : RationalModuleStructure action M} (h : r.coact = s.coact) : r = s := by
  cases r
  cases s
  cases h
  rfl

private lemma equivariant_ext {e e' : EquivariantSheafStructure action (tilde (ModuleCat.of A M))}
    (h : e.linearization.hom = e'.linearization.hom) : e = e' := by
  have h' : e.linearization = e'.linearization := Iso.ext h
  cases e
  cases e'
  cases h'
  rfl

private def affineCorrespondence :
    RationalModuleStructure action M ≃ EquivariantSheafStructure action (tilde (ModuleCat.of A M)) where
  toFun := forward action
  invFun := reverse action
  left_inv r := by
    apply rational_ext action
    ext m
    apply (projGlobalIso (A := A) (M := M)).injective
    change projComparison ((reverse action (forward action r)).coact m) = projComparison (A := A) (r.coact m)
    exact (evaluatedCoact_spec action (forwardMap action r) m).symm.trans (forwardMap_eval action r m)
  right_inv e := by
    apply equivariant_ext action
    apply homPull_ext (act action) (ModuleCat.of A M)
    intro m
    exact (forwardMap_eval action (reverse action e) m).trans
      (evaluatedCoact_spec action e.linearization.hom m).symm

private lemma affineCorrespondence_matches (r : RationalModuleStructure action M) :
    MatchesCoaction action r (affineCorrespondence action r) := by
  intro m n h v eq
  change (forwardMap action r).app ⊤ (evalGenerator (act action) m) =
    ∑ i, scaleGlobal (h i ⊗ₜ[k] (1 : A)) (evalGenerator (proj k H A) (v i))
  rw [forwardMap_eval, eq, map_sum]
  simp only [projComparison_tmul, scaleGlobal_eq_smul]

end Reverse

end Tensor
end OMA.AffineEquiv

open OMA.AffineEquiv in
theorem OMA.solution : type_of% @OMA.S_mo_241754.main := by
  intro k H A M hk hH hopf ft hA alg hM modA smooth action
  letI : Module k M := Module.compHom M (algebraMap k A)
  letI : IsScalarTower k A M := IsScalarTower.of_compHom k A M
  exact ⟨affineCorrespondence action, affineCorrespondence_matches action⟩
