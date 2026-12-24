import OMAStatements.S_mo_6775
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalLeftAction ZeroObject TensorProduct

namespace MO6775

variable (k : Type 0) [Field k]

structure DGV : Type 1 where
  val : Discrete Bool ⥤ FGModuleCat.{0} k

private noncomputable instance dgvCat : Category.{0} (DGV k) where
  Hom V W := V.val ⟶ W.val
  id V := 𝟙 V.val
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

private noncomputable def dgvEquiv : DGV k ≌ (Discrete Bool ⥤ FGModuleCat.{0} k) where
  functor := { obj := DGV.val, map := fun f => f, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  inverse := { obj := DGV.mk, map := fun f => f, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  unitIso := NatIso.ofComponents (fun V => Iso.refl (C := DGV k) V) (fun f => by
    change f ≫ 𝟙 _ = 𝟙 _ ≫ f; simp)
  counitIso := NatIso.ofComponents (fun F => Iso.refl (C := Discrete Bool ⥤ FGModuleCat.{0} k) F)
    (fun f => by change f ≫ 𝟙 _ = 𝟙 _ ≫ f; simp)
  functor_unitIso_comp V := by
    change 𝟙 V.val ≫ 𝟙 V.val = 𝟙 V.val; simp

private noncomputable instance dgvPreadd : Preadditive (DGV k) where
  homGroup V W := @Preadditive.homGroup (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ V.val W.val
  add_comp _ _ _ f f' g :=
    @Preadditive.add_comp (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ _ _ f f' g
  comp_add _ _ _ f g g' :=
    @Preadditive.comp_add (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ _ _ f g g'

private noncomputable instance dgvLinear : Linear k (DGV k) where
  homModule V W :=
    @Linear.homModule k _ (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ V.val W.val
  smul_comp _ _ _ r f g :=
    @Linear.smul_comp k _ (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ _ _ _ r f g
  comp_smul _ _ _ f r g :=
    @Linear.comp_smul k _ (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ _ _ _ f r g

private noncomputable instance dgvHasFinProd : HasFiniteProducts (DGV k) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (dgvEquiv k).functor⟩

private noncomputable instance dgvAbelian : Abelian (DGV k) :=
  abelianOfEquivalence (dgvEquiv k).functor

private noncomputable instance dgvHasFinBiprod : HasFiniteBiproducts (DGV k) :=
  HasFiniteBiproducts.of_hasFiniteProducts

private noncomputable instance fgHasFinBiprod : HasFiniteBiproducts (FGModuleCat.{0} k) :=
  HasFiniteBiproducts.of_hasFiniteProducts

private abbrev mkFG (V : Type 0) [AddCommGroup V] [Module k V] [Module.Finite k V] :
    FGModuleCat.{0} k :=
  FGModuleCat.of k V

private def linHom {k : Type 0} [Field k] {V W : FGModuleCat.{0} k}
    (f : V.obj →ₗ[k] W.obj) : V ⟶ W :=
  ObjectProperty.homMk (ModuleCat.ofHom f)

private lemma fg_hom_ext {k : Type 0} [Field k] {V W : FGModuleCat.{0} k} {f g : V ⟶ W}
    (h : f.hom.hom = g.hom.hom) : f = g := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact h

private lemma fg_mono_injective {k : Type 0} [Field k] {V W : FGModuleCat.{0} k} (f : V ⟶ W)
    [hf : Mono f] : Function.Injective f.hom.hom := by
  intro x y hxy
  let gx : FGModuleCat.of k k ⟶ V :=
    linHom (V := FGModuleCat.of k k) (W := V) (LinearMap.toSpanSingleton k V.obj x)
  let gy : FGModuleCat.of k k ⟶ V :=
    linHom (V := FGModuleCat.of k k) (W := V) (LinearMap.toSpanSingleton k V.obj y)
  have heq : gx ≫ f = gy ≫ f := fg_hom_ext (LinearMap.ext fun c => by
    change f.hom.hom (c • x) = f.hom.hom (c • y)
    rw [map_smul, map_smul, hxy])
  have h1 := congrArg (fun g : FGModuleCat.of k k ⟶ V => g.hom.hom (1 : k))
    ((cancel_mono f).mp heq)
  simpa [gx, gy, linHom] using h1

private def linIso {k : Type 0} [Field k] {V W : FGModuleCat.{0} k}
    (e : V.obj ≃ₗ[k] W.obj) : V ≅ W where
  hom := linHom e.toLinearMap
  inv := linHom e.symm.toLinearMap
  hom_inv_id := fg_hom_ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := fg_hom_ext (LinearMap.ext e.apply_symm_apply)

private abbrev mkD (A B : FGModuleCat.{0} k) : DGV k :=
  ⟨Discrete.functor fun b => match b with | false => A | true => B⟩

private def mkNat {k : Type 0} [Field k] {V W : DGV k}
    (f0 : V.val.obj ⟨false⟩ ⟶ W.val.obj ⟨false⟩)
    (f1 : V.val.obj ⟨true⟩ ⟶ W.val.obj ⟨true⟩) : V ⟶ W :=
  Discrete.natTrans fun ⟨b⟩ => match b with | false => f0 | true => f1

private lemma dgv_hom_ext {k : Type 0} [Field k] {V W : DGV k} {f g : V ⟶ W}
    (h0 : (f.app ⟨false⟩).hom.hom = (g.app ⟨false⟩).hom.hom)
    (h1 : (f.app ⟨true⟩).hom.hom = (g.app ⟨true⟩).hom.hom) : f = g :=
  NatTrans.ext (funext fun ⟨b⟩ => match b with
    | false => fg_hom_ext h0
    | true => fg_hom_ext h1)

private def mkIsoD {k : Type 0} [Field k] {V W : DGV k}
    (e0 : V.val.obj ⟨false⟩ ≅ W.val.obj ⟨false⟩)
    (e1 : V.val.obj ⟨true⟩ ≅ W.val.obj ⟨true⟩) : V ≅ W where
  hom := mkNat e0.hom e1.hom
  inv := mkNat e0.inv e1.inv
  hom_inv_id := NatTrans.ext (funext fun ⟨b⟩ => match b with
    | false => e0.hom_inv_id | true => e1.hom_inv_id)
  inv_hom_id := NatTrans.ext (funext fun ⟨b⟩ => match b with
    | false => e0.inv_hom_id | true => e1.inv_hom_id)

private lemma lid_map_eq {k : Type 0} [Field k] {M N : Type 0}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (g : M →ₗ[k] N) (c : k) (a : M) :
    (TensorProduct.lid k N) (c ⊗ₜ[k] g a) = g ((TensorProduct.lid k M) (c ⊗ₜ[k] a)) := by
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, map_smul]

private lemma rid_map_eq {k : Type 0} [Field k] {M N : Type 0}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (g : M →ₗ[k] N) (a : M) (c : k) :
    (TensorProduct.rid k N) (g a ⊗ₜ[k] c) = g ((TensorProduct.rid k M) (a ⊗ₜ[k] c)) := by
  rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_smul]

private lemma lid_rid_eq {k : Type 0} [Field k] {M N : Type 0}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (a : M) (c : k) (y : N) :
    a ⊗ₜ[k] (TensorProduct.lid k N) (c ⊗ₜ[k] y) =
      (TensorProduct.rid k M) (a ⊗ₜ[k] c) ⊗ₜ[k] y := by
  rw [TensorProduct.lid_tmul, TensorProduct.rid_tmul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']

private lemma zero_tmul_punit {k : Type 0} [Field k] {M : Type 0}
    [AddCommGroup M] [Module k M] (u : PUnit.{1}) (a : M) :
    u ⊗ₜ[k] a = 0 := by
  rw [Subsingleton.elim u 0, TensorProduct.zero_tmul]

private lemma tmul_zero_punit {k : Type 0} [Field k] {M : Type 0}
    [AddCommGroup M] [Module k M] (a : M) (u : PUnit.{1}) :
    a ⊗ₜ[k] u = 0 := by
  rw [Subsingleton.elim u 0, TensorProduct.tmul_zero]

private lemma t_ext {k : Type 0} [Field k] {A B C : Type 0}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] {f g : A ⊗[k] B →ₗ[k] C}
    (h : ∀ a b, f (a ⊗ₜ[k] b) = g (a ⊗ₜ[k] b)) : f = g :=
  TensorProduct.ext' h

private lemma lmap_prod_to_ext {k : Type 0} [Field k] {A B C : Type 0}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] {f g : A × B →ₗ[k] C}
    (h1 : ∀ a, f (a, 0) = g (a, 0)) (h2 : ∀ b, f (0, b) = g (0, b)) : f = g := by
  apply LinearMap.ext; rintro ⟨a, b⟩
  rw [show (a, b) = (a, 0) + (0, b) by ext <;> simp, map_add, map_add, h1 a, h2 b]

private lemma t1_ext {k : Type 0} [Field k] {A B C D E : Type 0}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    [AddCommGroup E] [Module k E]
    {f g : (A ⊗[k] B) × (C ⊗[k] D) →ₗ[k] E}
    (h1 : ∀ a b, f (a ⊗ₜ[k] b, 0) = g (a ⊗ₜ[k] b, 0))
    (h2 : ∀ c d, f (0, c ⊗ₜ[k] d) = g (0, c ⊗ₜ[k] d)) : f = g :=
  lmap_prod_to_ext
    (LinearMap.congr_fun (t_ext (f := f.comp (LinearMap.inl k _ _))
      (g := g.comp (LinearMap.inl k _ _)) h1))
    (LinearMap.congr_fun (t_ext (f := f.comp (LinearMap.inr k _ _))
      (g := g.comp (LinearMap.inr k _ _)) h2))

private lemma t_tmul_pair_ext {k : Type 0} [Field k]
    {A B C D E F : Type 0}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    {f g : ((A ⊗[k] B) × (C ⊗[k] D)) ⊗[k] E →ₗ[k] F}
    (h1 : ∀ a b e, f ((a ⊗ₜ[k] b, 0) ⊗ₜ[k] e) = g ((a ⊗ₜ[k] b, 0) ⊗ₜ[k] e))
    (h2 : ∀ c d e, f ((0, c ⊗ₜ[k] d) ⊗ₜ[k] e) = g ((0, c ⊗ₜ[k] d) ⊗ₜ[k] e)) : f = g := by
  refine t_ext fun p e => ?_
  rcases p with ⟨x, y⟩
  rw [show (x, y) = (x, 0) + (0, y) by ext <;> simp, TensorProduct.add_tmul, map_add, map_add]
  let L := ((TensorProduct.mk k ((A ⊗[k] B) × (C ⊗[k] D)) E).flip e).comp (LinearMap.inl k (A ⊗[k] B) (C ⊗[k] D))
  let R := ((TensorProduct.mk k ((A ⊗[k] B) × (C ⊗[k] D)) E).flip e).comp (LinearMap.inr k (A ⊗[k] B) (C ⊗[k] D))
  have ex1 : f.comp L = g.comp L := TensorProduct.ext' fun a b => h1 a b e
  have ex2 : f.comp R = g.comp R := TensorProduct.ext' fun c d => h2 c d e
  exact congrArg₂ (· + ·) (LinearMap.congr_fun ex1 x) (LinearMap.congr_fun ex2 y)

private lemma t_pair_tmul_ext {k : Type 0} [Field k]
    {A B C D E F : Type 0}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    {f g : A ⊗[k] ((B ⊗[k] C) × (D ⊗[k] E)) →ₗ[k] F}
    (h1 : ∀ a b c, f (a ⊗ₜ[k] (b ⊗ₜ[k] c, 0)) = g (a ⊗ₜ[k] (b ⊗ₜ[k] c, 0)))
    (h2 : ∀ a d e, f (a ⊗ₜ[k] (0, d ⊗ₜ[k] e)) = g (a ⊗ₜ[k] (0, d ⊗ₜ[k] e))) : f = g := by
  refine t_ext fun a p => ?_
  rcases p with ⟨x, y⟩
  rw [show (x, y) = (x, 0) + (0, y) by ext <;> simp, TensorProduct.tmul_add, map_add, map_add]
  let L := (TensorProduct.mk k A ((B ⊗[k] C) × (D ⊗[k] E)) a).comp (LinearMap.inl k (B ⊗[k] C) (D ⊗[k] E))
  let R := (TensorProduct.mk k A ((B ⊗[k] C) × (D ⊗[k] E)) a).comp (LinearMap.inr k (B ⊗[k] C) (D ⊗[k] E))
  have ex1 : f.comp L = g.comp L := TensorProduct.ext' fun b c => h1 a b c
  have ex2 : f.comp R = g.comp R := TensorProduct.ext' fun d e => h2 a d e
  exact congrArg₂ (· + ·) (LinearMap.congr_fun ex1 x) (LinearMap.congr_fun ex2 y)

private lemma t_tmul_tmul_pair_ext {k : Type 0} [Field k]
    {A B C1 C0 D E F G : Type 0}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C1] [Module k C1] [AddCommGroup C0] [Module k C0]
    [AddCommGroup D] [Module k D]
    [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    [AddCommGroup G] [Module k G]
    {f g : ((((A ⊗[k] B) ⊗[k] C1) × (((A ⊗[k] D) × (E ⊗[k] B)) ⊗[k] C0)) ⊗[k] F) →ₗ[k] G}
    (h1 : ∀ a b c1 f', f ((a ⊗ₜ[k] b ⊗ₜ[k] c1, 0) ⊗ₜ[k] f') =
      g ((a ⊗ₜ[k] b ⊗ₜ[k] c1, 0) ⊗ₜ[k] f'))
    (h2 : ∀ a d c0 f', f ((0, (a ⊗ₜ[k] d, 0) ⊗ₜ[k] c0) ⊗ₜ[k] f') =
      g ((0, (a ⊗ₜ[k] d, 0) ⊗ₜ[k] c0) ⊗ₜ[k] f'))
    (h3 : ∀ e b c0 f', f ((0, (0, e ⊗ₜ[k] b) ⊗ₜ[k] c0) ⊗ₜ[k] f') =
      g ((0, (0, e ⊗ₜ[k] b) ⊗ₜ[k] c0) ⊗ₜ[k] f')) : f = g := by
  refine t_ext fun p f' => ?_
  rcases p with ⟨x, y⟩
  rw [show (x, y) = (x, 0) + (0, y) by ext <;> simp, TensorProduct.add_tmul, map_add, map_add]
  let L := ((TensorProduct.mk k (((A ⊗[k] B) ⊗[k] C1) × (((A ⊗[k] D) × (E ⊗[k] B)) ⊗[k] C0)) F).flip f').comp
    (LinearMap.inl k ((A ⊗[k] B) ⊗[k] C1) (((A ⊗[k] D) × (E ⊗[k] B)) ⊗[k] C0))
  let R := ((TensorProduct.mk k (((A ⊗[k] B) ⊗[k] C1) × (((A ⊗[k] D) × (E ⊗[k] B)) ⊗[k] C0)) F).flip f').comp
    (LinearMap.inr k ((A ⊗[k] B) ⊗[k] C1) (((A ⊗[k] D) × (E ⊗[k] B)) ⊗[k] C0))
  have ex1 : f.comp L = g.comp L := TensorProduct.ext_threefold fun a b c1 => h1 a b c1 f'
  have ex2 : f.comp R = g.comp R := t_tmul_pair_ext (fun a d c0 => h2 a d c0 f') (fun e b c0 => h3 e b c0 f')
  exact congrArg₂ (· + ·) (LinearMap.congr_fun ex1 x) (LinearMap.congr_fun ex2 y)

private abbrev unitD : DGV k := mkD k (FGModuleCat.of k k) (FGModuleCat.of k PUnit.{1})
private abbrev xD : DGV k := mkD k (FGModuleCat.of k PUnit.{1}) (FGModuleCat.of k k)

private abbrev t0 {k : Type 0} [Field k] (V W : DGV k) : FGModuleCat.{0} k :=
  mkFG k ((V.val.obj ⟨false⟩).obj ⊗[k] (W.val.obj ⟨false⟩).obj)

private abbrev t1 {k : Type 0} [Field k] (V W : DGV k) : FGModuleCat.{0} k :=
  mkFG k (((V.val.obj ⟨false⟩).obj ⊗[k] (W.val.obj ⟨true⟩).obj) ×
          ((V.val.obj ⟨true⟩).obj ⊗[k] (W.val.obj ⟨false⟩).obj))

private abbrev tObj {k : Type 0} [Field k] (V W : DGV k) : DGV k :=
  mkD k (t0 V W) (t1 V W)

private def tHom {k : Type 0} [Field k] {V₁ V₂ W₁ W₂ : DGV k}
    (f : V₁ ⟶ V₂) (g : W₁ ⟶ W₂) : tObj V₁ W₁ ⟶ tObj V₂ W₂ :=
  mkNat
    (linHom (TensorProduct.map (f.app ⟨false⟩).hom.hom (g.app ⟨false⟩).hom.hom))
    (linHom ((TensorProduct.map (f.app ⟨false⟩).hom.hom (g.app ⟨true⟩).hom.hom).prodMap
             (TensorProduct.map (f.app ⟨true⟩).hom.hom (g.app ⟨false⟩).hom.hom)))

private def assoc0 {k : Type 0} [Field k] (U V W : DGV k) :
    (t0 (tObj U V) W).obj ≃ₗ[k] (t0 U (tObj V W)).obj :=
  TensorProduct.assoc k (U.val.obj ⟨false⟩).obj (V.val.obj ⟨false⟩).obj (W.val.obj ⟨false⟩).obj

private def assoc1 {k : Type 0} [Field k] (U V W : DGV k) :
    (t1 (tObj U V) W).obj ≃ₗ[k] (t1 U (tObj V W)).obj :=
  let U0 := (U.val.obj ⟨false⟩).obj; let U1 := (U.val.obj ⟨true⟩).obj
  let V0 := (V.val.obj ⟨false⟩).obj; let V1 := (V.val.obj ⟨true⟩).obj
  let W0 := (W.val.obj ⟨false⟩).obj; let W1 := (W.val.obj ⟨true⟩).obj
  let e1 : (t1 (tObj U V) W).obj ≃ₗ[k]
      ((U0 ⊗[k] V0) ⊗[k] W1) × (((U0 ⊗[k] V1) ⊗[k] W0) × ((U1 ⊗[k] V0) ⊗[k] W0)) :=
    LinearEquiv.prodCongr (LinearEquiv.refl k _)
      (TensorProduct.prodLeft k k (U0 ⊗[k] V1) (U1 ⊗[k] V0) W0)
  let e2 := LinearEquiv.prodAssoc k ((U0 ⊗[k] V0) ⊗[k] W1)
      ((U0 ⊗[k] V1) ⊗[k] W0) ((U1 ⊗[k] V0) ⊗[k] W0)
  let e3 := LinearEquiv.prodCongr
      (LinearEquiv.prodCongr (TensorProduct.assoc k U0 V0 W1)
        (TensorProduct.assoc k U0 V1 W0))
      (TensorProduct.assoc k U1 V0 W0)
  let e4 := LinearEquiv.prodCongr
      (TensorProduct.prodRight k k U0 (V0 ⊗[k] W1) (V1 ⊗[k] W0)).symm
      (LinearEquiv.refl k _)
  e1.trans (e2.symm.trans (e3.trans e4))

private def lunit0 {k : Type 0} [Field k] (V : DGV k) :
    (t0 (unitD k) V).obj ≃ₗ[k] (V.val.obj ⟨false⟩).obj :=
  TensorProduct.lid k (V.val.obj ⟨false⟩).obj

private def lunit1 {k : Type 0} [Field k] (V : DGV k) :
    (t1 (unitD k) V).obj ≃ₗ[k] (V.val.obj ⟨true⟩).obj where
  toFun p := TensorProduct.lid k (V.val.obj ⟨true⟩).obj p.1
  invFun v := ((1 : k) ⊗ₜ[k] v, 0)
  map_add' p q := map_add _ p.1 q.1
  map_smul' c p := map_smul _ c p.1
  left_inv p := by
    apply Prod.ext
    · exact (TensorProduct.lid k (V.val.obj ⟨true⟩).obj).symm_apply_apply p.1
    · induction p.2 using TensorProduct.induction_on with
      | zero => rfl
      | tmul u v => exact (zero_tmul_punit (k := k) u v).symm
      | add a b ha hb => rw [← ha, ← hb, add_zero]
  right_inv v := by
    change (TensorProduct.lid k (V.val.obj ⟨true⟩).obj) ((1 : k) ⊗ₜ[k] v) = v
    rw [TensorProduct.lid_tmul, one_smul]

private def runit0 {k : Type 0} [Field k] (V : DGV k) :
    (t0 V (unitD k)).obj ≃ₗ[k] (V.val.obj ⟨false⟩).obj :=
  TensorProduct.rid k (V.val.obj ⟨false⟩).obj

private def runit1 {k : Type 0} [Field k] (V : DGV k) :
    (t1 V (unitD k)).obj ≃ₗ[k] (V.val.obj ⟨true⟩).obj where
  toFun p := TensorProduct.rid k (V.val.obj ⟨true⟩).obj p.2
  invFun v := (0, v ⊗ₜ[k] (1 : k))
  map_add' p q := map_add _ p.2 q.2
  map_smul' c p := map_smul _ c p.2
  left_inv p := by
    apply Prod.ext
    · induction p.1 using TensorProduct.induction_on with
      | zero => rfl
      | tmul v u => exact (tmul_zero_punit (k := k) v u).symm
      | add a b ha hb => rw [← ha, ← hb, add_zero]
    · exact (TensorProduct.rid k (V.val.obj ⟨true⟩).obj).symm_apply_apply p.2
  right_inv v := by
    change (TensorProduct.rid k (V.val.obj ⟨true⟩).obj) (v ⊗ₜ[k] (1 : k)) = v
    rw [TensorProduct.rid_tmul, one_smul]

private def braid0 {k : Type 0} [Field k] (V W : DGV k) :
    (t0 V W).obj ≃ₗ[k] (t0 W V).obj :=
  TensorProduct.comm k (V.val.obj ⟨false⟩).obj (W.val.obj ⟨false⟩).obj

private def braid1 {k : Type 0} [Field k] (V W : DGV k) :
    (t1 V W).obj ≃ₗ[k] (t1 W V).obj :=
  (LinearEquiv.prodCongr
      (TensorProduct.comm k (V.val.obj ⟨false⟩).obj (W.val.obj ⟨true⟩).obj)
      (TensorProduct.comm k (V.val.obj ⟨true⟩).obj (W.val.obj ⟨false⟩).obj)).trans
    (LinearEquiv.prodComm k _ _)

private lemma dgv_triangle (X Y : DGV k) :
    ((linIso (assoc1 X (unitD k) Y)).hom ≫
      (tHom (𝟙 X) (mkNat (linIso (lunit0 Y)).hom (linIso (lunit1 Y)).hom)).app ⟨true⟩).hom.hom =
    ((tHom (mkNat (linIso (runit0 X)).hom (linIso (runit1 X)).hom) (𝟙 Y)).app ⟨true⟩).hom.hom := by
  let L : (t1 (tObj X (unitD k)) Y).obj →ₗ[k] (t1 X Y).obj :=
    ((linIso (assoc1 X (unitD k) Y)).hom ≫
      (tHom (𝟙 X) (mkNat (linIso (lunit0 Y)).hom (linIso (lunit1 Y)).hom)).app ⟨true⟩).hom.hom
  let R : (t1 (tObj X (unitD k)) Y).obj →ₗ[k] (t1 X Y).obj :=
    ((tHom (mkNat (linIso (runit0 X)).hom (linIso (runit1 X)).hom) (𝟙 Y)).app ⟨true⟩).hom.hom
  change L = R
  refine lmap_prod_to_ext
    (A := ((X.val.obj ⟨false⟩).obj ⊗[k] k) ⊗[k] (Y.val.obj ⟨true⟩).obj)
    (B := (((X.val.obj ⟨false⟩).obj ⊗[k] PUnit.{1}) × ((X.val.obj ⟨true⟩).obj ⊗[k] k)) ⊗[k] (Y.val.obj ⟨false⟩).obj)
    (f := L) (g := R) ?_ ?_
  · exact LinearMap.congr_fun (by
      show L.comp (LinearMap.inl k _ _) = R.comp (LinearMap.inl k _ _)
      exact TensorProduct.ext_threefold fun a c y => Prod.ext (lid_rid_eq (k := k) a c y) rfl)
  · exact LinearMap.congr_fun (t_tmul_pair_ext
      (A := (X.val.obj ⟨false⟩).obj) (B := PUnit.{1})
      (C := (X.val.obj ⟨true⟩).obj) (D := k)
      (E := (Y.val.obj ⟨false⟩).obj)
      (F := (t1 X Y).obj)
      (f := L.comp (LinearMap.inr k _ _)) (g := R.comp (LinearMap.inr k _ _))
      (fun a u y => by
        have h0 : a ⊗ₜ[k] u = (0 : (X.val.obj ⟨false⟩).obj ⊗[k] PUnit.{1}) := tmul_zero_punit a u
        show L ((0 : _), (a ⊗ₜ[k] u, (0 : (X.val.obj ⟨true⟩).obj ⊗[k] k)) ⊗ₜ[k] y) =
          R ((0 : _), (a ⊗ₜ[k] u, (0 : (X.val.obj ⟨true⟩).obj ⊗[k] k)) ⊗ₜ[k] y)
        rw [h0, Prod.mk_zero_zero, TensorProduct.zero_tmul, Prod.mk_zero_zero, map_zero, map_zero])
      (fun a c y => Prod.ext rfl (lid_rid_eq (k := k) a c y)))

private noncomputable def dgvMonoidalStruct : MonoidalCategoryStruct (DGV k) where
  tensorObj := tObj
  whiskerLeft X {_ _} f := tHom (𝟙 X) f
  whiskerRight {_ _} f Y := tHom f (𝟙 Y)
  tensorHom f g := tHom f g
  tensorUnit := unitD k
  associator U V W := mkIsoD (linIso (assoc0 U V W)) (linIso (assoc1 U V W))
  leftUnitor V := mkIsoD (linIso (lunit0 V)) (linIso (lunit1 V))
  rightUnitor V := mkIsoD (linIso (runit0 V)) (linIso (runit1 V))

private noncomputable instance dgvMonoidal : MonoidalCategory.{0} (DGV k) :=
  letI := dgvMonoidalStruct k
  { toMonoidalCategoryStruct := dgvMonoidalStruct k,
    tensorHom_def := fun f g => dgv_hom_ext
        (t_ext fun _ _ => rfl)
        (t1_ext (fun _ _ => rfl) (fun _ _ => rfl)),
    id_tensorHom_id := fun X Y => dgv_hom_ext
        (t_ext fun _ _ => rfl)
        (t1_ext (fun _ _ => rfl) (fun _ _ => rfl)),
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => dgv_hom_ext
        (t_ext fun _ _ => rfl)
        (t1_ext (fun _ _ => rfl) (fun _ _ => rfl)),
    whiskerLeft_id := fun X Y => dgv_hom_ext
        (t_ext fun _ _ => rfl)
        (t1_ext (fun _ _ => rfl) (fun _ _ => rfl)),
    id_whiskerRight := fun X Y => dgv_hom_ext
        (t_ext fun _ _ => rfl)
        (t1_ext (fun _ _ => rfl) (fun _ _ => rfl)),
    associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f g h => dgv_hom_ext
        (TensorProduct.ext_threefold fun _ _ _ => rfl)
        (lmap_prod_to_ext
          (A := ((X₁.val.obj ⟨false⟩).obj ⊗[k] (X₂.val.obj ⟨false⟩).obj) ⊗[k] (X₃.val.obj ⟨true⟩).obj)
          (B := (t1 X₁ X₂).obj ⊗[k] (X₃.val.obj ⟨false⟩).obj)
          (LinearMap.congr_fun (by
            show ((((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ Y₁ Y₂ Y₃).hom).app ⟨true⟩).hom.hom.comp (LinearMap.inl k _ _) =
              (((α_ X₁ X₂ X₃).hom ≫ (f ⊗ₘ g ⊗ₘ h)).app ⟨true⟩).hom.hom.comp (LinearMap.inl k _ _)
            exact TensorProduct.ext_threefold fun _ _ _ => rfl))
          (LinearMap.congr_fun (t_tmul_pair_ext
            (A := (X₁.val.obj ⟨false⟩).obj) (B := (X₂.val.obj ⟨true⟩).obj)
            (C := (X₁.val.obj ⟨true⟩).obj) (D := (X₂.val.obj ⟨false⟩).obj)
            (E := (X₃.val.obj ⟨false⟩).obj) (F := (t1 Y₁ (tObj Y₂ Y₃)).obj)
            (f := ((((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ Y₁ Y₂ Y₃).hom).app ⟨true⟩).hom.hom.comp (LinearMap.inr k _ _))
            (g := (((α_ X₁ X₂ X₃).hom ≫ (f ⊗ₘ g ⊗ₘ h)).app ⟨true⟩).hom.hom.comp (LinearMap.inr k _ _))
            (fun _ _ _ => rfl) (fun _ _ _ => rfl)))),
    leftUnitor_naturality := fun {X Y} f => dgv_hom_ext
        (t_ext (A := k) (B := (X.val.obj ⟨false⟩).obj) fun c a =>
          lid_map_eq (f.app ⟨false⟩).hom.hom c a)
        (t1_ext (A := k) (B := (X.val.obj ⟨true⟩).obj) (C := PUnit.{1}) (D := (X.val.obj ⟨false⟩).obj)
          (fun c a => lid_map_eq (f.app ⟨true⟩).hom.hom c a)
          (fun u a => by
            have h0 : u ⊗ₜ[k] a = (0 : PUnit.{1} ⊗[k] (X.val.obj ⟨false⟩).obj) := zero_tmul_punit u a
            change (TensorProduct.lid k (Y.val.obj ⟨true⟩).obj) (0 : k ⊗[k] (Y.val.obj ⟨true⟩).obj) =
              (f.app ⟨true⟩).hom.hom ((lunit1 X) (0, u ⊗ₜ[k] a))
            rw [h0]; change (TensorProduct.lid k _) 0 = (f.app ⟨true⟩).hom.hom ((TensorProduct.lid k _) 0)
            rw [map_zero, map_zero, map_zero])),
    rightUnitor_naturality := fun {X Y} f => dgv_hom_ext
        (t_ext (A := (X.val.obj ⟨false⟩).obj) (B := k) fun a c =>
          rid_map_eq (f.app ⟨false⟩).hom.hom a c)
        (t1_ext (A := (X.val.obj ⟨false⟩).obj) (B := PUnit.{1}) (C := (X.val.obj ⟨true⟩).obj) (D := k)
          (fun a u => by
            have h0 : a ⊗ₜ[k] u = (0 : (X.val.obj ⟨false⟩).obj ⊗[k] PUnit.{1}) := tmul_zero_punit a u
            change (TensorProduct.rid k (Y.val.obj ⟨true⟩).obj) (0 : (Y.val.obj ⟨true⟩).obj ⊗[k] k) =
              (f.app ⟨true⟩).hom.hom ((runit1 X) (a ⊗ₜ[k] u, 0))
            rw [h0]; change (TensorProduct.rid k _) 0 = (f.app ⟨true⟩).hom.hom ((TensorProduct.rid k _) 0)
            rw [map_zero, map_zero, map_zero])
          (fun a c => rid_map_eq (f.app ⟨true⟩).hom.hom a c)),
    pentagon := fun W X Y Z => dgv_hom_ext
        (t_ext fun wxy z =>
          LinearMap.congr_fun (by
            show ((((α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom).app ⟨false⟩).hom.hom.comp
                ((TensorProduct.mk k (t0 (tObj W X) Y).obj (Z.val.obj ⟨false⟩).obj).flip z)) =
              ((((α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom).app ⟨false⟩).hom.hom.comp
                ((TensorProduct.mk k (t0 (tObj W X) Y).obj (Z.val.obj ⟨false⟩).obj).flip z))
            exact TensorProduct.ext_threefold fun _ _ _ => rfl) wxy)
        (lmap_prod_to_ext
          (A := (t0 (tObj W X) Y).obj ⊗[k] (Z.val.obj ⟨true⟩).obj)
          (B := (t1 (tObj W X) Y).obj ⊗[k] (Z.val.obj ⟨false⟩).obj)
          (LinearMap.congr_fun (t_ext
            (A := (t0 (tObj W X) Y).obj) (B := (Z.val.obj ⟨true⟩).obj)
            (C := (t1 W (tObj X (tObj Y Z))).obj)
            (f := (((α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom).app ⟨true⟩).hom.hom.comp
              (LinearMap.inl k ((t0 (tObj W X) Y).obj ⊗[k] (Z.val.obj ⟨true⟩).obj) _))
            (g := (((α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom).app ⟨true⟩).hom.hom.comp
              (LinearMap.inl k ((t0 (tObj W X) Y).obj ⊗[k] (Z.val.obj ⟨true⟩).obj) _))
            fun wxy z =>
              LinearMap.congr_fun (by
                show ((((α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom).app ⟨true⟩).hom.hom.comp
                    ((LinearMap.inl k ((t0 (tObj W X) Y).obj ⊗[k] (Z.val.obj ⟨true⟩).obj) _).comp
                      ((TensorProduct.mk k (t0 (tObj W X) Y).obj (Z.val.obj ⟨true⟩).obj).flip z))) =
                  ((((α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom).app ⟨true⟩).hom.hom.comp
                    ((LinearMap.inl k ((t0 (tObj W X) Y).obj ⊗[k] (Z.val.obj ⟨true⟩).obj) _).comp
                      ((TensorProduct.mk k (t0 (tObj W X) Y).obj (Z.val.obj ⟨true⟩).obj).flip z)))
                exact TensorProduct.ext_threefold fun _ _ _ => rfl) wxy))
          (LinearMap.congr_fun (t_tmul_tmul_pair_ext
            (A := (W.val.obj ⟨false⟩).obj) (B := (X.val.obj ⟨false⟩).obj)
            (C1 := (Y.val.obj ⟨true⟩).obj) (C0 := (Y.val.obj ⟨false⟩).obj)
            (D := (X.val.obj ⟨true⟩).obj) (E := (W.val.obj ⟨true⟩).obj)
            (F := (Z.val.obj ⟨false⟩).obj)
            (G := (t1 W (tObj X (tObj Y Z))).obj)
            (f := (((α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom).app ⟨true⟩).hom.hom.comp
              (LinearMap.inr k ((t0 (tObj W X) Y).obj ⊗[k] (Z.val.obj ⟨true⟩).obj) _))
            (g := (((α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom).app ⟨true⟩).hom.hom.comp
              (LinearMap.inr k ((t0 (tObj W X) Y).obj ⊗[k] (Z.val.obj ⟨true⟩).obj) _))
            (fun _ _ _ _ => rfl)
            (fun _ _ _ _ => rfl)
            (fun _ _ _ _ => rfl)))),
    triangle := fun X Y => dgv_hom_ext
        (TensorProduct.ext_threefold (R := k)
          (M := (X.val.obj ⟨false⟩).obj) (N := k) (P := (Y.val.obj ⟨false⟩).obj)
          fun a c y => lid_rid_eq (k := k) a c y)
        (dgv_triangle k X Y)
  }

private lemma dgv_hex_fwd (X Y Z : DGV k) :
    ((linIso (assoc1 X Y Z)).hom ≫ (linIso (braid1 X (tObj Y Z))).hom ≫ (linIso (assoc1 Y Z X)).hom).hom.hom =
    ((tHom (mkNat (linIso (braid0 X Y)).hom (linIso (braid1 X Y)).hom) (𝟙 Z)).app ⟨true⟩ ≫
      (linIso (assoc1 Y X Z)).hom ≫
      (tHom (𝟙 Y) (mkNat (linIso (braid0 X Z)).hom (linIso (braid1 X Z)).hom)).app ⟨true⟩).hom.hom := by
  let L : (t1 (tObj X Y) Z).obj →ₗ[k] (t1 Y (tObj Z X)).obj :=
    ((linIso (assoc1 X Y Z)).hom ≫ (linIso (braid1 X (tObj Y Z))).hom ≫ (linIso (assoc1 Y Z X)).hom).hom.hom
  let R : (t1 (tObj X Y) Z).obj →ₗ[k] (t1 Y (tObj Z X)).obj :=
    ((tHom (mkNat (linIso (braid0 X Y)).hom (linIso (braid1 X Y)).hom) (𝟙 Z)).app ⟨true⟩ ≫
      (linIso (assoc1 Y X Z)).hom ≫
      (tHom (𝟙 Y) (mkNat (linIso (braid0 X Z)).hom (linIso (braid1 X Z)).hom)).app ⟨true⟩).hom.hom
  change L = R
  refine lmap_prod_to_ext
    (A := (t0 X Y).obj ⊗[k] (Z.val.obj ⟨true⟩).obj)
    (B := (t1 X Y).obj ⊗[k] (Z.val.obj ⟨false⟩).obj)
    (f := L) (g := R) ?_ ?_
  · exact LinearMap.congr_fun (by
      show L.comp (LinearMap.inl k _ _) = R.comp (LinearMap.inl k _ _)
      exact TensorProduct.ext_threefold fun _ _ _ => rfl)
  · exact LinearMap.congr_fun (t_tmul_pair_ext
      (A := (X.val.obj ⟨false⟩).obj) (B := (Y.val.obj ⟨true⟩).obj)
      (C := (X.val.obj ⟨true⟩).obj) (D := (Y.val.obj ⟨false⟩).obj)
      (E := (Z.val.obj ⟨false⟩).obj) (F := (t1 Y (tObj Z X)).obj)
      (f := L.comp (LinearMap.inr k _ _)) (g := R.comp (LinearMap.inr k _ _))
      (fun _ _ _ => rfl) (fun _ _ _ => rfl))

private lemma dgv_hex_rev (X Y Z : DGV k) :
    ((linIso (assoc1 X Y Z)).inv ≫ (linIso (braid1 (tObj X Y) Z)).hom ≫ (linIso (assoc1 Z X Y)).inv).hom.hom =
    ((tHom (𝟙 X) (mkNat (linIso (braid0 Y Z)).hom (linIso (braid1 Y Z)).hom)).app ⟨true⟩ ≫
      (linIso (assoc1 X Z Y)).inv ≫
      (tHom (mkNat (linIso (braid0 X Z)).hom (linIso (braid1 X Z)).hom) (𝟙 Y)).app ⟨true⟩).hom.hom := by
  let L : (t1 X (tObj Y Z)).obj →ₗ[k] (t1 (tObj Z X) Y).obj :=
    ((linIso (assoc1 X Y Z)).inv ≫ (linIso (braid1 (tObj X Y) Z)).hom ≫ (linIso (assoc1 Z X Y)).inv).hom.hom
  let R : (t1 X (tObj Y Z)).obj →ₗ[k] (t1 (tObj Z X) Y).obj :=
    ((tHom (𝟙 X) (mkNat (linIso (braid0 Y Z)).hom (linIso (braid1 Y Z)).hom)).app ⟨true⟩ ≫
      (linIso (assoc1 X Z Y)).inv ≫
      (tHom (mkNat (linIso (braid0 X Z)).hom (linIso (braid1 X Z)).hom) (𝟙 Y)).app ⟨true⟩).hom.hom
  change L = R
  refine lmap_prod_to_ext
    (A := (X.val.obj ⟨false⟩).obj ⊗[k] (t1 Y Z).obj)
    (B := (X.val.obj ⟨true⟩).obj ⊗[k] (t0 Y Z).obj)
    (f := L) (g := R) ?_ ?_
  · exact LinearMap.congr_fun (t_pair_tmul_ext
      (A := (X.val.obj ⟨false⟩).obj) (B := (Y.val.obj ⟨false⟩).obj)
      (C := (Z.val.obj ⟨true⟩).obj) (D := (Y.val.obj ⟨true⟩).obj)
      (E := (Z.val.obj ⟨false⟩).obj) (F := (t1 (tObj Z X) Y).obj)
      (f := L.comp (LinearMap.inl k _ _)) (g := R.comp (LinearMap.inl k _ _))
      (fun _ _ _ => rfl) (fun _ _ _ => rfl))
  · exact LinearMap.congr_fun (t_ext
      (A := (X.val.obj ⟨true⟩).obj) (B := (t0 Y Z).obj) (C := (t1 (tObj Z X) Y).obj)
      (f := L.comp (LinearMap.inr k _ _)) (g := R.comp (LinearMap.inr k _ _))
      fun x yz => LinearMap.congr_fun (by
        show L.comp ((LinearMap.inr k _ _).comp (TensorProduct.mk k (X.val.obj ⟨true⟩).obj (t0 Y Z).obj x)) =
          R.comp ((LinearMap.inr k _ _).comp (TensorProduct.mk k (X.val.obj ⟨true⟩).obj (t0 Y Z).obj x))
        exact t_ext fun _ _ => rfl) yz)

private noncomputable instance dgvSymmetric : SymmetricCategory (DGV k) where
  braiding V W := mkIsoD (linIso (braid0 V W)) (linIso (braid1 V W))
  braiding_naturality_right V {W₁ W₂} f := dgv_hom_ext
    (t_ext fun _ _ => rfl)
    (t1_ext (fun _ _ => rfl) (fun _ _ => rfl))
  braiding_naturality_left {V₁ V₂} f W := dgv_hom_ext
    (t_ext fun _ _ => rfl)
    (t1_ext (fun _ _ => rfl) (fun _ _ => rfl))
  hexagon_forward X Y Z := dgv_hom_ext
    (TensorProduct.ext_threefold fun _ _ _ => rfl)
    (dgv_hex_fwd k X Y Z)
  hexagon_reverse X Y Z := dgv_hom_ext
    (t_ext (A := (X.val.obj ⟨false⟩).obj) (B := (t0 Y Z).obj) (C := (t0 (tObj Z X) Y).obj)
      fun x yz => LinearMap.congr_fun (by
        let L0 : (X.val.obj ⟨false⟩).obj ⊗[k] (t0 Y Z).obj →ₗ[k] (t0 (tObj Z X) Y).obj :=
          (assoc0 Z X Y).symm.toLinearMap.comp
            ((braid0 (tObj X Y) Z).toLinearMap.comp (assoc0 X Y Z).symm.toLinearMap)
        let R0 : (X.val.obj ⟨false⟩).obj ⊗[k] (t0 Y Z).obj →ₗ[k] (t0 (tObj Z X) Y).obj :=
          (TensorProduct.map (braid0 X Z).toLinearMap LinearMap.id).comp
            ((assoc0 X Z Y).symm.toLinearMap.comp
              (TensorProduct.map LinearMap.id (braid0 Y Z).toLinearMap))
        show L0.comp (TensorProduct.mk k (X.val.obj ⟨false⟩).obj (t0 Y Z).obj x) =
          R0.comp (TensorProduct.mk k (X.val.obj ⟨false⟩).obj (t0 Y Z).obj x)
        exact t_ext fun _ _ => rfl) yz)
    (dgv_hex_rev k X Y Z)
  symmetry V W := dgv_hom_ext
    (t_ext fun _ _ => rfl)
    (t1_ext (fun _ _ => rfl) (fun _ _ => rfl))

private noncomputable def modAct : MonoidalLeftAction (DGV k) (FGModuleCat.{0} k) where
  actionObj V W := mkFG k ((V.val.obj ⟨false⟩).obj ⊗[k] W.obj)
  actionHomLeft f W := linHom (TensorProduct.map (f.app ⟨false⟩).hom.hom LinearMap.id)
  actionHomRight V {_ _} g := linHom (TensorProduct.map LinearMap.id g.hom.hom)
  actionHom f g := linHom (TensorProduct.map (f.app ⟨false⟩).hom.hom g.hom.hom)
  actionAssocIso U V W :=
    linIso (TensorProduct.assoc k (U.val.obj ⟨false⟩).obj (V.val.obj ⟨false⟩).obj W.obj)
  actionUnitIso W := linIso (TensorProduct.lid k W.obj)
  actionHom_def _ _ := fg_hom_ext (t_ext fun _ _ => rfl)
  actionHomRight_id _ _ := fg_hom_ext (t_ext fun _ _ => rfl)
  id_actionHomLeft _ _ := fg_hom_ext (t_ext fun _ _ => rfl)
  actionHom_comp _ _ _ _ := fg_hom_ext (t_ext fun _ _ => rfl)
  actionAssocIso_hom_naturality _ _ _ := fg_hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  actionUnitIso_hom_naturality {d d'} f := fg_hom_ext (t_ext (A := k) (B := d.obj) fun c a => by
    change f.hom.hom ((TensorProduct.lid k d.obj) (c ⊗ₜ[k] a)) =
      (TensorProduct.lid k d'.obj) (c ⊗ₜ[k] f.hom.hom a)
    rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, map_smul])
  whiskerLeft_actionHomLeft _ _ _ _ _ := fg_hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  whiskerRight_actionHomLeft _ _ _ := fg_hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  associator_actionHom U V W X := fg_hom_ext (t_ext
    (A := ((U.val.obj ⟨false⟩).obj ⊗[k] (V.val.obj ⟨false⟩).obj) ⊗[k] (W.val.obj ⟨false⟩).obj)
    (B := X.obj)
    (C := (U.val.obj ⟨false⟩).obj ⊗[k] ((V.val.obj ⟨false⟩).obj ⊗[k] ((W.val.obj ⟨false⟩).obj ⊗[k] X.obj)))
    fun uvw x => LinearMap.congr_fun (by
      let U0 := (U.val.obj ⟨false⟩).obj
      let V0 := (V.val.obj ⟨false⟩).obj
      let W0 := (W.val.obj ⟨false⟩).obj
      let L : ((U0 ⊗[k] V0) ⊗[k] W0) ⊗[k] X.obj →ₗ[k] U0 ⊗[k] (V0 ⊗[k] (W0 ⊗[k] X.obj)) :=
        (TensorProduct.assoc k U0 V0 (W0 ⊗[k] X.obj)).toLinearMap.comp
          (TensorProduct.assoc k (U0 ⊗[k] V0) W0 X.obj).toLinearMap
      let R : ((U0 ⊗[k] V0) ⊗[k] W0) ⊗[k] X.obj →ₗ[k] U0 ⊗[k] (V0 ⊗[k] (W0 ⊗[k] X.obj)) :=
        (TensorProduct.map (LinearMap.id (R := k) (M := U0))
          (TensorProduct.assoc k V0 W0 X.obj).toLinearMap).comp
          ((TensorProduct.assoc k U0 (V0 ⊗[k] W0) X.obj).toLinearMap.comp
            (TensorProduct.map (TensorProduct.assoc k U0 V0 W0).toLinearMap
              (LinearMap.id (R := k) (M := X.obj))))
      show R.comp ((TensorProduct.mk k ((U0 ⊗[k] V0) ⊗[k] W0) X.obj).flip x) =
        L.comp ((TensorProduct.mk k ((U0 ⊗[k] V0) ⊗[k] W0) X.obj).flip x)
      exact TensorProduct.ext_threefold fun _ _ _ => rfl) uvw)
  leftUnitor_actionHom V W := fg_hom_ext (t_ext
    (A := k ⊗[k] (V.val.obj ⟨false⟩).obj) (B := W.obj)
    (C := (V.val.obj ⟨false⟩).obj ⊗[k] W.obj)
    fun ca y => by
      induction ca using TensorProduct.induction_on with
      | zero =>
        change (TensorProduct.map (TensorProduct.lid k (V.val.obj ⟨false⟩).obj).toLinearMap LinearMap.id)
            ((0 : k ⊗[k] (V.val.obj ⟨false⟩).obj) ⊗ₜ[k] y) =
          (TensorProduct.lid k ((V.val.obj ⟨false⟩).obj ⊗[k] W.obj))
            ((TensorProduct.assoc k k (V.val.obj ⟨false⟩).obj W.obj) ((0 : k ⊗[k] (V.val.obj ⟨false⟩).obj) ⊗ₜ[k] y))
        rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
      | tmul c a =>
        change (TensorProduct.lid k (V.val.obj ⟨false⟩).obj) (c ⊗ₜ[k] a) ⊗ₜ[k] y =
          (TensorProduct.lid k ((V.val.obj ⟨false⟩).obj ⊗[k] W.obj)) (c ⊗ₜ[k] (a ⊗ₜ[k] y))
        rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, TensorProduct.smul_tmul']
      | add p q hp hq =>
        change (TensorProduct.map (TensorProduct.lid k (V.val.obj ⟨false⟩).obj).toLinearMap LinearMap.id)
            ((p + q) ⊗ₜ[k] y) =
          (TensorProduct.lid k ((V.val.obj ⟨false⟩).obj ⊗[k] W.obj))
            ((TensorProduct.assoc k k (V.val.obj ⟨false⟩).obj W.obj) ((p + q) ⊗ₜ[k] y))
        rw [TensorProduct.add_tmul, map_add, map_add, map_add]
        exact congrArg₂ (· + ·) hp hq)
  rightUnitor_actionHom V W := fg_hom_ext (TensorProduct.ext_threefold
    (M := (V.val.obj ⟨false⟩).obj) (N := k) (P := W.obj)
    fun v c y => (lid_rid_eq (k := k) v c y).symm)

private lemma simple_fg_k {k : Type 0} [Field k] : Simple (FGModuleCat.of k k) where
  mono_isIso_iff_nonzero {Z} f hf := by
    constructor
    · intro _ hz
      have hiz : IsZero Z := (Limits.IsZero.iff_id_eq_zero Z).mpr
        ((cancel_mono f).mp (by rw [Category.id_comp, Limits.zero_comp, hz]))
      have hinv0 : inv f = 0 := hiz.eq_of_tgt _ _
      have h1 : (1 : k) = 0 := by
        have := congrArg (fun g : FGModuleCat.of k k ⟶ FGModuleCat.of k k => g.hom.hom (1 : k))
          (show 𝟙 (FGModuleCat.of k k) = 0 by
            rw [← IsIso.inv_hom_id f, hinv0, Limits.zero_comp])
        simp at this
      exact one_ne_zero h1
    · intro hnz
      have hinj : Function.Injective f.hom.hom := fg_mono_injective f
      have hne : ∃ z : Z.obj, f.hom.hom z ≠ 0 := by
        by_contra hall; push Not at hall
        exact hnz (fg_hom_ext (LinearMap.ext hall))
      obtain ⟨z0, hz0⟩ := hne
      have hsurj : Function.Surjective f.hom.hom := fun c =>
        ⟨(c * (f.hom.hom z0)⁻¹) • z0, by
          simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz0]⟩
      let e := LinearEquiv.ofBijective f.hom.hom ⟨hinj, hsurj⟩
      have : f = (linIso e).hom := fg_hom_ext rfl
      rw [this]; infer_instance

private lemma simple_one : Simple (unitD k) where
  mono_isIso_iff_nonzero {Z} f hf := by
    let : Simple (FGModuleCat.of k k) := simple_fg_k
    let f0 : Z.val.obj ⟨false⟩ ⟶ FGModuleCat.of k k := f.app ⟨false⟩
    let f1 : Z.val.obj ⟨true⟩ ⟶ FGModuleCat.of k PUnit.{1} := f.app ⟨true⟩
    constructor
    · intro hI hz
      have h0 : f0 = 0 := by
        change f.app ⟨false⟩ = (0 : Z.val ⟶ (unitD k).val).app ⟨false⟩
        exact congrArg (fun g : Z.val ⟶ (unitD k).val => g.app ⟨false⟩) hz
      have hI' : @IsIso (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category Z.val (unitD k).val f :=
        ⟨⟨@inv (DGV k) (dgvCat k) _ _ f hI, @IsIso.hom_inv_id _ _ _ _ f hI,
          @IsIso.inv_hom_id _ _ _ _ f hI⟩⟩
      have : IsIso f0 :=
        ⟨⟨((@inv (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ f hI').app ⟨false⟩),
          congrArg (fun g => g.app ⟨false⟩) (@IsIso.hom_inv_id (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ f hI'),
          congrArg (fun g => g.app ⟨false⟩) (@IsIso.inv_hom_id (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ f hI')⟩⟩
      have h1 : (1 : k) = 0 := by
        have hcomp : inv f0 ≫ f0 = 𝟙 (FGModuleCat.of k k) := IsIso.inv_hom_id f0
        have hzero : inv f0 ≫ f0 = 0 :=
          (congrArg (inv f0 ≫ ·) h0).trans Limits.comp_zero
        have := congrArg (fun g : FGModuleCat.of k k ⟶ FGModuleCat.of k k => g.hom.hom (1 : k))
          (hcomp.symm.trans hzero)
        simp at this
      exact one_ne_zero h1
    · intro hnz
      have h0nz : f0 ≠ 0 := fun h0 =>
        hnz (dgv_hom_ext (show (f.app ⟨false⟩).hom.hom = _ from congrArg (fun g => g.hom.hom) h0)
          (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{1}) _ _))
      have hm : @Mono (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category Z.val (unitD k).val f :=
        ⟨fun g h hgh => (@Mono.right_cancellation (DGV k) (dgvCat k) Z (unitD k) f hf _ g h hgh)⟩
      have hmf : Mono f0 := ((NatTrans.mono_iff_mono_app f).mp hm) ⟨false⟩
      have hmt : Mono f1 := ((NatTrans.mono_iff_mono_app f).mp hm) ⟨true⟩
      have : IsIso f0 := (Simple.mono_isIso_iff_nonzero f0).mpr h0nz
      have hsub : Subsingleton (Z.val.obj ⟨true⟩).obj := by
        constructor; intro a b
        exact (fg_mono_injective f1) (Subsingleton.elim (α := PUnit.{1}) _ _)
      have : IsIso f1 :=
        ⟨⟨0, fg_hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _),
          fg_hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{1}) _ _)⟩⟩
      have : ∀ b : Discrete Bool, IsIso ((f : Z.val ⟶ (unitD k).val).app b) := fun ⟨b⟩ => match b with
        | false => inferInstance | true => inferInstance
      have hIf : @IsIso (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category Z.val (unitD k).val f :=
        NatIso.isIso_of_isIso_app (f : Z.val ⟶ (unitD k).val)
      exact ⟨⟨@inv (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ f hIf,
        @IsIso.hom_inv_id (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ f hIf,
        @IsIso.inv_hom_id (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ f hIf⟩⟩

private lemma simple_x : Simple (xD k) where
  mono_isIso_iff_nonzero {Z} f hf := by
    let : Simple (FGModuleCat.of k k) := simple_fg_k
    let f0 : Z.val.obj ⟨false⟩ ⟶ FGModuleCat.of k PUnit.{1} := f.app ⟨false⟩
    let f1 : Z.val.obj ⟨true⟩ ⟶ FGModuleCat.of k k := f.app ⟨true⟩
    constructor
    · intro hI hz
      have h1 : f1 = 0 := by
        change f.app ⟨true⟩ = (0 : Z.val ⟶ (xD k).val).app ⟨true⟩
        exact congrArg (fun g : Z.val ⟶ (xD k).val => g.app ⟨true⟩) hz
      have hI' : @IsIso (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category Z.val (xD k).val f :=
        ⟨⟨@inv (DGV k) (dgvCat k) _ _ f hI, @IsIso.hom_inv_id _ _ _ _ f hI,
          @IsIso.inv_hom_id _ _ _ _ f hI⟩⟩
      have : IsIso f1 :=
        ⟨⟨((@inv (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ f hI').app ⟨true⟩),
          congrArg (fun g => g.app ⟨true⟩) (@IsIso.hom_inv_id (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ f hI'),
          congrArg (fun g => g.app ⟨true⟩) (@IsIso.inv_hom_id (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ f hI')⟩⟩
      have hone : (1 : k) = 0 := by
        have hcomp : inv f1 ≫ f1 = 𝟙 (FGModuleCat.of k k) := IsIso.inv_hom_id f1
        have hzero : inv f1 ≫ f1 = 0 :=
          (congrArg (inv f1 ≫ ·) h1).trans Limits.comp_zero
        have := congrArg (fun g : FGModuleCat.of k k ⟶ FGModuleCat.of k k => g.hom.hom (1 : k))
          (hcomp.symm.trans hzero)
        simp at this
      exact one_ne_zero hone
    · intro hnz
      have h1nz : f1 ≠ 0 := fun h1 =>
        hnz (dgv_hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{1}) _ _)
          (show (f.app ⟨true⟩).hom.hom = _ from congrArg (fun g => g.hom.hom) h1))
      have hm : @Mono (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category Z.val (xD k).val f :=
        ⟨fun g h hgh => (@Mono.right_cancellation (DGV k) (dgvCat k) Z (xD k) f hf _ g h hgh)⟩
      have hmf : Mono f0 := ((NatTrans.mono_iff_mono_app f).mp hm) ⟨false⟩
      have hmt : Mono f1 := ((NatTrans.mono_iff_mono_app f).mp hm) ⟨true⟩
      have : IsIso f1 := (Simple.mono_isIso_iff_nonzero f1).mpr h1nz
      have hsub : Subsingleton (Z.val.obj ⟨false⟩).obj := by
        constructor; intro a b
        exact (fg_mono_injective f0) (Subsingleton.elim (α := PUnit.{1}) _ _)
      have : IsIso f0 :=
        ⟨⟨0, fg_hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _),
          fg_hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{1}) _ _)⟩⟩
      have : ∀ b : Discrete Bool, IsIso ((f : Z.val ⟶ (xD k).val).app b) := fun ⟨b⟩ => match b with
        | false => inferInstance | true => inferInstance
      have hIf : @IsIso (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category Z.val (xD k).val f :=
        NatIso.isIso_of_isIso_app (f : Z.val ⟶ (xD k).val)
      exact ⟨⟨@inv (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ f hIf,
        @IsIso.hom_inv_id (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ f hIf,
        @IsIso.inv_hom_id (Discrete Bool ⥤ FGModuleCat.{0} k) Functor.category _ _ f hIf⟩⟩

private noncomputable def fgBiprodIsoK {k : Type 0} [Field k] (V : FGModuleCat.{0} k) :
    V ≅ biproduct (fun _ : Fin (Module.finrank k V.obj) => FGModuleCat.of k k) := by
  let n := Module.finrank k V.obj
  let b := Module.finBasis k V.obj
  let F : Fin n → FGModuleCat.{0} k := fun _ => FGModuleCat.of k k
  let toF : V ⟶ biproduct F := biproduct.lift fun i => linHom (b.coord i)
  let invF : biproduct F ⟶ V :=
    biproduct.desc fun i =>
      linHom (V := FGModuleCat.of k k) (W := V) (LinearMap.toSpanSingleton k V.obj (b i))
  refine ⟨toF, invF, ?_, ?_⟩
  · apply fg_hom_ext; apply LinearMap.ext; intro v
    have hsum : toF ≫ invF = ∑ i : Fin n,
        linHom (b.coord i) ≫
          linHom (V := FGModuleCat.of k k) (W := V) (LinearMap.toSpanSingleton k V.obj (b i)) := by
      simp [toF, invF, biproduct.lift_desc]
    have hsum_hom : ∀ (S : Finset (Fin n)) (g : Fin n → (V ⟶ V)),
        (∑ i ∈ S, g i).hom.hom v = ∑ i ∈ S, (g i).hom.hom v := by
      intro S g
      induction S using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (g a).hom.hom v + (∑ i ∈ s, g i).hom.hom v = _
        rw [ih]
    have hv : (toF ≫ invF).hom.hom v = ∑ i : Fin n, b.coord i v • b i := by
      rw [hsum, hsum_hom]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (b.coord i v) • b i = b.coord i v • b i; rfl
    exact hv.trans (b.sum_repr v)
  · apply biproduct.hom_ext'; intro i
    apply biproduct.hom_ext; intro j
    simp only [toF, invF, Category.assoc, Category.comp_id, biproduct.ι_desc_assoc]
    rw [biproduct.lift_π]
    by_cases h : i = j
    · subst h
      rw [biproduct.ι_π_self]
      apply fg_hom_ext; apply LinearMap.ext; intro c
      change b.coord i (c • b i) = c
      simp [map_smul, b.repr_self]
    · rw [biproduct.ι_π_ne _ h]
      apply fg_hom_ext; apply LinearMap.ext; intro c
      change b.coord j (c • b i) = 0
      simp [map_smul, b.repr_self, Ne.symm h]

private lemma biproduct_sum_iso {m n : ℕ} (b : Discrete Bool) :
    Nonempty ((biproduct (Sum.elim (fun _ : Fin m => unitD k) (fun _ : Fin n => xD k))).val.obj b ≅
      match b.as with
      | false => biproduct (fun _ : Fin m => FGModuleCat.of k k)
      | true => biproduct (fun _ : Fin n => FGModuleCat.of k k)) := by
  let F : Fin m ⊕ Fin n → DGV k :=
    Sum.elim (fun _ : Fin m => unitD k) (fun _ : Fin n => xD k)
  let G : Fin m ⊕ Fin n → FGModuleCat.{0} k := fun j => (F j).val.obj b
  have htotal : ∑ j : Fin m ⊕ Fin n, (biproduct.π F j).app b ≫ (biproduct.ι F j).app b =
      𝟙 ((biproduct F).val.obj b) := by
    have h1 := biproduct.total (f := F)
    have hsum_app : ∀ (S : Finset (Fin m ⊕ Fin n)) (g : Fin m ⊕ Fin n → (biproduct F ⟶ biproduct F)),
        (∑ j ∈ S, g j).app b = ∑ j ∈ S, (g j).app b := by
      intro S g
      induction S using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (g a).app b + (∑ j ∈ s, g j).app b = _
        rw [ih]
    have h2 := hsum_app Finset.univ (fun j => biproduct.π F j ≫ biproduct.ι F j)
    have h3 : (∑ j : Fin m ⊕ Fin n, biproduct.π F j ≫ biproduct.ι F j).app b =
        𝟙 ((biproduct F).val.obj b) :=
      congrArg (fun g : biproduct F ⟶ biproduct F => g.app b) h1
    exact h2.symm.trans h3
  let eB : (biproduct F).val.obj b ≅ biproduct G :=
    { hom := biproduct.lift fun j => (biproduct.π F j).app b
      inv := biproduct.desc fun j => (biproduct.ι F j).app b
      hom_inv_id := by
        simpa [biproduct.lift_desc] using htotal
      inv_hom_id := by
        apply biproduct.hom_ext'; intro i
        apply biproduct.hom_ext; intro j
        simp only [Category.assoc, Category.comp_id, biproduct.ι_desc_assoc]
        rw [biproduct.lift_π]
        by_cases h : i = j
        · subst h
          rw [biproduct.ι_π_self]
          exact congrArg (fun g : F i ⟶ F i => g.app b) (biproduct.ι_π_self F i)
        · rw [biproduct.ι_π_ne _ h]
          exact congrArg (fun g : F i ⟶ F j => g.app b) (biproduct.ι_π_ne F h) }
  cases b with
  | mk bv =>
    cases bv
    · refine ⟨eB ≪≫ ?_⟩
      refine ⟨
        biproduct.desc (f := G) (fun j => match j with
          | Sum.inl i => biproduct.ι (fun _ : Fin m => FGModuleCat.of k k) i
          | Sum.inr _ => 0),
        biproduct.desc (f := fun _ : Fin m => FGModuleCat.of k k)
          (fun i => biproduct.ι G (Sum.inl i)),
        ?_, ?_⟩
      · apply biproduct.hom_ext'; intro j
        cases j with
        | inl i =>
          simp only [biproduct.ι_desc_assoc, Category.comp_id]
          exact biproduct.ι_desc _ i
        | inr r =>
          simp only [biproduct.ι_desc_assoc, Limits.zero_comp, Category.comp_id]
          exact fg_hom_ext (LinearMap.ext fun u => by
            have hu : u = 0 := Subsingleton.elim (α := PUnit.{1}) u 0
            change (0 : (biproduct G).obj) = (biproduct.ι G (Sum.inr r)).hom.hom u
            rw [hu, map_zero])
      · apply biproduct.hom_ext'; intro i
        simp only [Category.comp_id]
        rw [← Category.assoc,
          biproduct.ι_desc (f := fun _ : Fin m => FGModuleCat.of k k)
            (fun i => (biproduct.ι G (Sum.inl i) : FGModuleCat.of k k ⟶ biproduct G)) i]
        exact biproduct.ι_desc (f := G) _ (Sum.inl i)
    · refine ⟨eB ≪≫ ?_⟩
      refine ⟨
        biproduct.desc (f := G) (fun j => match j with
          | Sum.inl _ => 0
          | Sum.inr i => biproduct.ι (fun _ : Fin n => FGModuleCat.of k k) i),
        biproduct.desc (f := fun _ : Fin n => FGModuleCat.of k k)
          (fun i => biproduct.ι G (Sum.inr i)),
        ?_, ?_⟩
      · apply biproduct.hom_ext'; intro j
        cases j with
        | inl l =>
          simp only [biproduct.ι_desc_assoc, Limits.zero_comp, Category.comp_id]
          exact fg_hom_ext (LinearMap.ext fun u => by
            have hu : u = 0 := Subsingleton.elim (α := PUnit.{1}) u 0
            change (0 : (biproduct G).obj) = (biproduct.ι G (Sum.inl l)).hom.hom u
            rw [hu, map_zero])
        | inr i =>
          simp only [biproduct.ι_desc_assoc, Category.comp_id]
          exact biproduct.ι_desc _ i
      · apply biproduct.hom_ext'; intro i
        simp only [Category.comp_id]
        rw [← Category.assoc,
          biproduct.ι_desc (f := fun _ : Fin n => FGModuleCat.of k k)
            (fun i => (biproduct.ι G (Sum.inr i) : FGModuleCat.of k k ⟶ biproduct G)) i]
        exact biproduct.ι_desc (f := G) _ (Sum.inr i)

private lemma not_isZero_fg_k {k : Type 0} [Field k] : ¬ IsZero (FGModuleCat.of k k) := by
  intro hz
  have h1 : (1 : k) = 0 := by
    have := congrArg (fun g : FGModuleCat.of k k ⟶ FGModuleCat.of k k => g.hom.hom (1 : k))
      (hz.eq_of_src (𝟙 _) 0)
    simp at this
  exact one_ne_zero h1

private lemma whiskerLeft_zero_dgv {A X Y : DGV k} : A ◁ (0 : X ⟶ Y) = 0 :=
  dgv_hom_ext
    (t_ext fun a _ => by
      change a ⊗ₜ[k] (0 : (Y.val.obj ⟨false⟩).obj) = 0; simp)
    (t1_ext
      (fun a _ => by
        change (a ⊗ₜ[k] (0 : (Y.val.obj ⟨true⟩).obj), (0 : (A.val.obj ⟨true⟩).obj ⊗[k] (Y.val.obj ⟨false⟩).obj)) = (0, 0)
        simp)
      (fun a _ => by
        change ((0 : (A.val.obj ⟨false⟩).obj ⊗[k] (Y.val.obj ⟨true⟩).obj), a ⊗ₜ[k] (0 : (Y.val.obj ⟨false⟩).obj)) = (0, 0)
        simp))

private lemma whiskerRight_zero_dgv {X Y A : DGV k} : (0 : X ⟶ Y) ▷ A = 0 :=
  dgv_hom_ext
    (t_ext fun _ a => by
      change (0 : (Y.val.obj ⟨false⟩).obj) ⊗ₜ[k] a = 0; simp)
    (t1_ext
      (fun _ a => by
        change ((0 : (Y.val.obj ⟨false⟩).obj) ⊗ₜ[k] a, (0 : (Y.val.obj ⟨true⟩).obj ⊗[k] (A.val.obj ⟨false⟩).obj)) = (0, 0)
        simp)
      (fun _ a => by
        change ((0 : (Y.val.obj ⟨false⟩).obj ⊗[k] (A.val.obj ⟨true⟩).obj), (0 : (Y.val.obj ⟨true⟩).obj) ⊗ₜ[k] a) = (0, 0)
        simp))

private lemma isZero_x_tensor_x : IsZero (xD k ⊗ xD k) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  exact dgv_hom_ext
    (t_ext (A := PUnit.{1}) (B := PUnit.{1}) fun u _ => by
      rw [zero_tmul_punit]; exact (map_zero _).trans (map_zero _).symm)
    (t1_ext (A := PUnit.{1}) (B := k) (C := k) (D := PUnit.{1})
      (fun u _ => by
        rw [zero_tmul_punit]
        change ((0 : PUnit.{1} ⊗[k] k), (0 : k ⊗[k] PUnit.{1})) = (0, 0)
        simp)
      (fun _ v => by
        rw [tmul_zero_punit]
        change ((0 : PUnit.{1} ⊗[k] k), (0 : k ⊗[k] PUnit.{1})) = (0, 0)
        simp))

private lemma isZero_obj_of_mod_isZero {A : DGV k} [MonObj A]
    {N : Mod (DGV k) A} (hN : IsZero N) : IsZero N.X := by
  have hsmul : ModObj.smul ≫ (0 : N.X ⟶ N.X) = (A ⊴ₗ (0 : N.X ⟶ N.X)) ≫ ModObj.smul := by
    rw [Limits.comp_zero, show (A ⊴ₗ (0 : N.X ⟶ N.X)) = 0 from whiskerLeft_zero_dgv k,
      Limits.zero_comp]
  let zeroModHom : N ⟶ N := { hom := 0, isModHom := { smul_hom := hsmul } }
  have h1 : 𝟙 N = zeroModHom := hN.eq_of_src _ _
  exact (Limits.IsZero.iff_id_eq_zero N.X).mpr (congrArg (fun f => f.hom) h1)

end MO6775

open MO6775

theorem OMA.solution : type_of% @OMA.S_mo_6775.main := by
  intro k _
  let one : DGV k := unitD k
  let x : DGV k := xD k
  let m₀ : FGModuleCat.{0} k := FGModuleCat.of k k
  refine ⟨DGV k, inferInstance, dgvMonoidal k, dgvSymmetric k, inferInstance, inferInstance,
    inferInstance, one, x, FGModuleCat.{0} k, inferInstance, inferInstance, inferInstance,
    inferInstance, modAct k, m₀, ?_⟩
  refine ⟨⟨Iso.refl (unitD k)⟩, simple_one k, simple_x k, ?_, ?_, isZero_x_tensor_x k, ?_,
    simple_fg_k, ?_, ?_, ?_⟩
  · -- IsEmpty (one ≅ x)
    refine ⟨fun e => ?_⟩
    have h1 : (1 : k) = 0 := by
      have hcomp := congrArg (fun g : FGModuleCat.of k k ⟶ FGModuleCat.of k k => g.hom.hom (1 : k))
        (congrArg (fun f : one ⟶ one => f.app ⟨false⟩) e.hom_inv_id)
      have hz : (e.hom.app ⟨false⟩).hom.hom (1 : k) = (0 : PUnit.{1}) :=
        Subsingleton.elim (α := PUnit.{1}) _ _
      change (e.inv.app ⟨false⟩).hom.hom ((e.hom.app ⟨false⟩).hom.hom (1 : k)) = (1 : k) at hcomp
      rw [hz, map_zero] at hcomp
      exact hcomp.symm
    exact one_ne_zero h1
  · -- Semisimplicity of DGV k
    intro V
    let m := Module.finrank k (V.val.obj ⟨false⟩).obj
    let n := Module.finrank k (V.val.obj ⟨true⟩).obj
    refine ⟨m, n, ?_⟩
    obtain ⟨e0⟩ := biproduct_sum_iso k (m := m) (n := n) ⟨false⟩
    obtain ⟨e1⟩ := biproduct_sum_iso k (m := m) (n := n) ⟨true⟩
    exact ⟨mkIsoD (fgBiprodIsoK (V.val.obj ⟨false⟩) ≪≫ e0.symm)
                  (fgBiprodIsoK (V.val.obj ⟨true⟩) ≪≫ e1.symm)⟩
  · -- ¬ ∃ y, Nonempty (ExactPairing x y)
    rintro ⟨y, ⟨ep⟩⟩
    have hxx : IsZero (x ⊗ x) := isZero_x_tensor_x k
    have hxxy : IsZero ((x ⊗ x) ⊗ y) := by
      rw [Limits.IsZero.iff_id_eq_zero, ← id_whiskerRight (X := x ⊗ x) (Y := y),
        hxx.eq_of_src (𝟙 (x ⊗ x)) 0]
      exact dgv_hom_ext
        (t_ext fun _ _ => by
          change (0 : (t0 x x).obj) ⊗ₜ[k] _ = 0; simp)
        (t1_ext
          (fun _ _ => by
            change ((0 : (t0 x x).obj) ⊗ₜ[k] _, (0 : (t1 x x).obj ⊗[k] (y.val.obj ⟨false⟩).obj)) = (0, 0)
            simp)
          (fun _ _ => by
            change ((0 : (t0 x x).obj ⊗[k] (y.val.obj ⟨true⟩).obj), (0 : (t1 x x).obj) ⊗ₜ[k] _) = (0, 0)
            simp))
    have hxyx : IsZero (x ⊗ (y ⊗ x)) :=
      hxxy.of_iso (whiskerLeftIso x (β_ y x) ≪≫ (α_ x x y).symm)
    have hid : 𝟙 x = 0 := by
      have hev := ep.evaluation_coevaluation'
      have hmid : x ◁ ExactPairing.evaluation' (X := x) (Y := y) = 0 := hxyx.eq_of_src _ _
      rw [hmid, Limits.comp_zero, Limits.comp_zero] at hev
      have hlam : (λ_ x).hom = 0 := by
        rw [← Category.comp_id (λ_ x).hom, ← (ρ_ x).inv_hom_id, ← Category.assoc,
          ← hev, Limits.zero_comp]
      rw [← (λ_ x).inv_hom_id, hlam, Limits.comp_zero]
    have h1 : (1 : k) = 0 := by
      have := congrArg (fun f : x ⟶ x => (f.app ⟨true⟩).hom.hom (1 : k)) hid
      exact this
    exact one_ne_zero h1
  · -- Semisimplicity of M = FGModuleCat k
    intro m
    exact ⟨Module.finrank k m.obj, ⟨fgBiprodIsoK m⟩⟩
  · -- ∀ m : M, IsZero (x ⊙ₗ m)
    intro m
    rw [Limits.IsZero.iff_id_eq_zero]
    apply fg_hom_ext
    apply LinearMap.ext; intro t
    have hid0 : ∀ s : PUnit.{1} ⊗[k] m.obj, s = 0 := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => rfl
      | tmul u a => exact zero_tmul_punit u a
      | add p q hp hq => rw [hp, hq, add_zero]
    rw [show t = 0 from hid0 t, map_zero, map_zero]
  · -- Non-realizability
    intro A hMon act hact ⟨E, hE⟩
    let : MonObj A := hMon
    let : MonoidalLeftAction (DGV k) (FGModuleCat.{0} k) := modAct k
    let regMod : Mod (DGV k) A :=
      { X := A
        mod :=
          { smul := MonObj.mul (X := A)
            one_smul := MonObj.one_mul A
            mul_smul := MonObj.mul_assoc A } }
    have hxreg_M : IsZero ((modAct k).actionObj x (E.functor.obj regMod)) := by
      rw [Limits.IsZero.iff_id_eq_zero]
      apply fg_hom_ext
      apply LinearMap.ext; intro t
      have hid0 : ∀ s : PUnit.{1} ⊗[k] (E.functor.obj regMod).obj, s = 0 := fun s => by
        induction s using TensorProduct.induction_on with
        | zero => rfl
        | tmul u a => exact zero_tmul_punit u a
        | add p q hp hq => rw [hp, hq, add_zero]
      rw [show t = 0 from hid0 t, map_zero, map_zero]
    obtain ⟨eAct⟩ := hE x regMod
    have hE0 : IsZero (E.functor.obj (act.actionObj x regMod)) := hxreg_M.of_iso eAct
    have hAct0 : IsZero (act.actionObj x regMod) :=
      { unique_to := fun Y =>
          ⟨⟨E.functor.preimage (hE0.to_ (E.functor.obj Y))⟩, fun g =>
            E.functor.map_injective (hE0.eq_of_src _ _)⟩
        unique_from := fun Y =>
          ⟨⟨E.functor.preimage (hE0.from_ (E.functor.obj Y))⟩, fun g =>
            E.functor.map_injective (hE0.eq_of_tgt _ _)⟩ }
    have hX0 : IsZero (act.actionObj x regMod).X := isZero_obj_of_mod_isZero k hAct0
    obtain ⟨eX⟩ := hact x regMod
    have hxA0 : IsZero (x ⊗ A) := hX0.of_iso eX.symm
    have hxA_id : 𝟙 (x ⊗ A) = 0 := hxA0.eq_of_src _ _
    have hA0_sub : Subsingleton (A.val.obj ⟨false⟩).obj := by
      constructor; intro a b
      have hsub_eq : ∀ u : (A.val.obj ⟨false⟩).obj, u = 0 := fun u => by
        have h := congrArg
          (fun f : x ⊗ A ⟶ x ⊗ A =>
            (f.app ⟨true⟩).hom.hom ((0 : PUnit.{1} ⊗[k] (A.val.obj ⟨true⟩).obj), (1 : k) ⊗ₜ[k] u))
          hxA_id
        have h2 : (1 : k) ⊗ₜ[k] u = 0 := congrArg Prod.snd h
        simpa [TensorProduct.lid_tmul] using congrArg (TensorProduct.lid k (A.val.obj ⟨false⟩).obj) h2
      rw [hsub_eq a, hsub_eq b]
    have hη_zero : ((MonObj.one (X := A)).app ⟨false⟩).hom.hom = 0 :=
      LinearMap.ext fun _ => Subsingleton.elim _ _
    have hη_whisker : MonObj.one (X := A) ▷ A = 0 := dgv_hom_ext
      (t_ext (A := k) (B := (A.val.obj ⟨false⟩).obj) fun c a => by
        have ha : a = 0 := Subsingleton.elim a 0
        subst ha
        change ((((MonObj.one (X := A)).app ⟨false⟩).hom.hom c) ⊗ₜ[k] (0 : (A.val.obj ⟨false⟩).obj)) = 0
        exact TensorProduct.tmul_zero _ _)
      (t1_ext (A := k) (B := (A.val.obj ⟨true⟩).obj) (C := PUnit.{1}) (D := (A.val.obj ⟨false⟩).obj)
        (fun c a => by
          change (((MonObj.one (X := A)).app ⟨false⟩).hom.hom c ⊗ₜ[k] a,
            (0 : (A.val.obj ⟨true⟩).obj ⊗[k] (A.val.obj ⟨false⟩).obj)) = (0, 0)
          exact Prod.ext (by
            have hc0 : ((MonObj.one (X := A)).app ⟨false⟩).hom.hom c = 0 :=
              Subsingleton.elim _ _
            rw [hc0, TensorProduct.zero_tmul]) rfl)
        (fun u a => by
          have ha : a = 0 := Subsingleton.elim a 0
          subst ha
          change ((0 : (A.val.obj ⟨false⟩).obj ⊗[k] (A.val.obj ⟨true⟩).obj),
            ((MonObj.one (X := A)).app ⟨true⟩).hom.hom u ⊗ₜ[k] (0 : (A.val.obj ⟨false⟩).obj)) = (0, 0)
          exact Prod.ext rfl (TensorProduct.tmul_zero _ _)))
    have hA_zero : IsZero A := by
      rw [Limits.IsZero.iff_id_eq_zero]
      have hmul : (0 : 𝟙_ (DGV k) ⊗ A ⟶ A) = (λ_ A).hom := by
        simpa [hη_whisker] using MonObj.one_mul A
      rw [← (λ_ A).inv_hom_id, ← hmul, Limits.comp_zero]
    let N' : Mod (DGV k) A := E.inverse.obj m₀
    have hN'_zero : IsZero N' := by
      have hη_all : MonObj.one (X := A) = 0 := hA_zero.eq_of_tgt _ _
      have hηN : MonObj.one (X := A) ▷ N'.X = 0 := by
        rw [hη_all]; exact whiskerRight_zero_dgv k
      have hsm : (λ_ N'.X).hom = 0 := by
        have h1 : MonObj.one (X := A) ▷ N'.X ≫ N'.mod.smul = (λ_ N'.X).hom :=
          N'.mod.one_smul
        rw [← h1, hηN, Limits.zero_comp]
      have hNX_zero : IsZero N'.X := by
        rw [Limits.IsZero.iff_id_eq_zero, ← (λ_ N'.X).inv_hom_id, hsm, Limits.comp_zero]
      exact
        { unique_to := fun Y =>
            let hsm0 : N'.mod.smul ≫ hNX_zero.to_ Y.X = (A ⊴ₗ hNX_zero.to_ Y.X) ≫ Y.mod.smul := by
              have hz : hNX_zero.to_ Y.X = 0 := hNX_zero.eq_of_src _ _
              rw [hz, Limits.comp_zero,
                show (A ⊴ₗ (0 : N'.X ⟶ Y.X)) = 0 from whiskerLeft_zero_dgv k,
                Limits.zero_comp]
            ⟨{ default := { hom := hNX_zero.to_ Y.X, isModHom := { smul_hom := hsm0 } }
               uniq := fun g => Mod.hom_ext _ _ (hNX_zero.eq_of_src _ _) }⟩
          unique_from := fun Y =>
            let hsm1 : Y.mod.smul ≫ hNX_zero.from_ Y.X = (A ⊴ₗ hNX_zero.from_ Y.X) ≫ N'.mod.smul := by
              have hz : hNX_zero.from_ Y.X = 0 := hNX_zero.eq_of_tgt _ _
              rw [hz, Limits.comp_zero,
                show (A ⊴ₗ (0 : Y.X ⟶ N'.X)) = 0 from whiskerLeft_zero_dgv k,
                Limits.zero_comp]
            ⟨{ default := { hom := hNX_zero.from_ Y.X, isModHom := { smul_hom := hsm1 } }
               uniq := fun g => Mod.hom_ext _ _ (hNX_zero.eq_of_tgt _ _) }⟩ }
    have hE_zero : IsZero (E.functor.obj N') :=
      { unique_to := fun Y =>
          ⟨{ default := E.functor.map (hN'_zero.to_ (E.inverse.obj Y)) ≫ (E.counitIso.app Y).hom
             uniq := fun g => by
               have : E.functor.preimage (g ≫ (E.counitIso.app Y).inv) = hN'_zero.to_ (E.inverse.obj Y) :=
                 hN'_zero.eq_of_src _ _
               have := congrArg (fun h => E.functor.map h ≫ (E.counitIso.app Y).hom) this
               simpa using this }⟩
        unique_from := fun Y =>
          ⟨{ default := (E.counitIso.app Y).inv ≫ E.functor.map (hN'_zero.from_ (E.inverse.obj Y))
             uniq := fun g => by
               have : E.functor.preimage ((E.counitIso.app Y).hom ≫ g) = hN'_zero.from_ (E.inverse.obj Y) :=
                 hN'_zero.eq_of_tgt _ _
               have := congrArg (fun h => (E.counitIso.app Y).inv ≫ E.functor.map h) this
               simpa using this }⟩ }
    have hm0_zero : IsZero m₀ := hE_zero.of_iso (E.counitIso.app m₀).symm
    exact not_isZero_fg_k hm0_zero
