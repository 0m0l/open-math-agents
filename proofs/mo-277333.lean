import OMAStatements.S_mo_277333
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Sheaves.Over
import Mathlib.Topology.Sheaves.Sheafify

namespace MO277333
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OMA.S_mo_277333
abbrev CMod : Type 1 := ModuleCat.{0} ℂ
noncomputable abbrev cOne : CMod := ModuleCat.of ℂ ℂ
noncomputable abbrev constC (Y : TopCat.{0}) : CSheaf Y :=
  constantCSheaf Y cOne
private noncomputable instance linearCSheaf (Y : TopCat.{0}) : Linear ℂ (CSheaf Y) where
  homModule _ _ :=
    { smul := fun c f => ObjectProperty.homMk (c • f.hom)
      one_smul := fun f => ObjectProperty.hom_ext _ (one_smul ℂ f.hom)
      mul_smul := fun a b f => ObjectProperty.hom_ext _ (mul_smul a b f.hom)
      smul_zero := fun a => ObjectProperty.hom_ext _ (smul_zero a)
      smul_add := fun a f g => ObjectProperty.hom_ext _ (smul_add a f.hom g.hom)
      add_smul := fun a b f => ObjectProperty.hom_ext _ (add_smul a b f.hom)
      zero_smul := fun f => ObjectProperty.hom_ext _ (zero_smul ℂ f.hom) }
  smul_comp _ _ _ c f g := ObjectProperty.hom_ext _ (Linear.smul_comp _ _ _ c f.hom g.hom)
  comp_smul _ _ _ f c g := ObjectProperty.hom_ext _ (Linear.comp_smul _ _ _ f.hom c g.hom)
noncomputable abbrev stalkAt {Y : TopCat.{0}} (x : Y) : CSheaf Y ⥤ CMod :=
  TopCat.Sheaf.forget CMod Y ⋙ TopCat.Presheaf.stalkFunctor CMod x
lemma mono_of_stalk_mono {Y : TopCat.{0}} {A B : CSheaf Y} (f : A ⟶ B)
    (hf : ∀ x : Y, Mono ((stalkAt x).map f)) : Mono f :=
  Preadditive.mono_of_cancel_zero f (fun {Z} g hg => by
    have hk : IsZero (kernel f) := by
      rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
      intro x
      have := hf x
      let hlim := isLimitForkMapOfIsLimit (stalkAt x) _ (kernelIsKernel f)
      rw [IsZero.iff_id_eq_zero]
      apply Fork.IsLimit.hom_ext hlim
      have h0 : (stalkAt x).map (kernel.ι f) = 0 := by
        rw [← cancel_mono ((stalkAt x).map f), zero_comp, ← Functor.map_comp,
          kernel.condition, Functor.map_zero]
      change 𝟙 _ ≫ (stalkAt x).map (kernel.ι f) = 0 ≫ (stalkAt x).map (kernel.ι f)
      rw [Category.id_comp, zero_comp, h0]
    have hl : kernel.lift f g hg ≫ kernel.ι f = g := kernel.lift_ι f g hg
    rw [← hl, hk.eq_of_tgt (kernel.lift f g hg) 0, zero_comp])
lemma epi_of_stalk_epi {Y : TopCat.{0}} {A B : CSheaf Y} (f : A ⟶ B)
    (hf : ∀ x : Y, Epi ((stalkAt x).map f)) : Epi f :=
  Preadditive.epi_of_cancel_zero f (fun {Z} g hg => by
    have hc : IsZero (cokernel f) := by
      rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
      intro x
      have := hf x
      let hcolim := isColimitCoforkMapOfIsColimit (stalkAt x) _ (cokernelIsCokernel f)
      rw [IsZero.iff_id_eq_zero]
      apply Cofork.IsColimit.hom_ext hcolim
      have h0 : (stalkAt x).map (cokernel.π f) = 0 := by
        rw [← cancel_epi ((stalkAt x).map f), comp_zero, ← Functor.map_comp,
          cokernel.condition, Functor.map_zero]
      change (stalkAt x).map (cokernel.π f) ≫ 𝟙 _ = (stalkAt x).map (cokernel.π f) ≫ 0
      rw [Category.comp_id, comp_zero, h0]
    have hd : cokernel.π f ≫ cokernel.desc f g hg = g := cokernel.π_desc f g hg
    rw [← hd, hc.eq_of_src (cokernel.desc f g hg) 0, comp_zero])
lemma shortExact_of_isZero_X₁_iso_g {S : ShortComplex CMod}
    (h₁ : IsZero S.X₁) [IsIso S.g] : S.ShortExact where
  mono_f := ⟨fun u v _ => h₁.eq_of_tgt u v⟩
  epi_g := inferInstance
  exact := (ShortComplex.moduleCat_exact_iff S).mpr fun b hb =>
    ⟨0, by
      rw [map_zero]
      have : b = 0 := by
        have h := congrArg (inv S.g) hb
        rw [← ConcreteCategory.comp_apply, IsIso.hom_inv_id, ConcreteCategory.id_apply,
          map_zero] at h
        exact h
      exact this.symm⟩
lemma shortExact_of_isZero_X₃_iso_f {S : ShortComplex CMod}
    (h₃ : IsZero S.X₃) [IsIso S.f] : S.ShortExact where
  mono_f := inferInstance
  epi_g := ⟨fun u v _ => h₃.eq_of_src u v⟩
  exact := (ShortComplex.moduleCat_exact_iff S).mpr fun b _ =>
    ⟨inv S.f b, by rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id]; rfl⟩
def lcComap {α β M : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (hf : Continuous f) (g : LocallyConstant β M) : LocallyConstant α M :=
  ⟨fun a => g (f a), g.2.comp_continuous hf⟩
lemma isIso_of_stalk_isIso {Y : TopCat.{0}} {A B : CSheaf Y} (f : A ⟶ B)
    (hf : ∀ x : Y, IsIso ((stalkAt x).map f)) : IsIso f := by
  have : Mono f := mono_of_stalk_mono f (fun x => by have := hf x; infer_instance)
  have : Epi f := epi_of_stalk_epi f (fun x => by have := hf x; infer_instance)
  exact isIso_of_mono_of_epi f
lemma shortExact_of_stalk {Y : TopCat.{0}} (S : ShortComplex (CSheaf Y))
    (hS : ∀ x : Y, (S.map (stalkAt x)).ShortExact) : S.ShortExact where
  exact := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mpr (fun x => (hS x).exact)
  mono_f := mono_of_stalk_mono S.f (fun x => (hS x).mono_f)
  epi_g := epi_of_stalk_epi S.g (fun x => (hS x).epi_g)
noncomputable def isTerminalTopOpens (Y : TopCat.{0}) : IsTerminal (⊤ : Opens Y) :=
  IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
noncomputable def sheafStalkPullbackHom {Y' Y : TopCat.{0}} (f : Y' ⟶ Y) (G : CSheaf Y)
    (x : Y') : (stalkAt (f x)).obj G ⟶ (stalkAt x).obj ((TopCat.Sheaf.pullback CMod f).obj G) :=
  (TopCat.Presheaf.stalkFunctor CMod (f x)).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CMod f).unit.app G).hom ≫
    TopCat.Presheaf.stalkPushforward CMod f ((TopCat.Sheaf.pullback CMod f).obj G).obj x
lemma germ_sheafStalkPullbackHom {Y' Y : TopCat.{0}} (f : Y' ⟶ Y) (G : CSheaf Y) (x : Y')
    (W : Opens Y) (hxW : f x ∈ W) :
    TopCat.Presheaf.germ G.obj W (f x) hxW ≫ sheafStalkPullbackHom f G x =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CMod f).unit.app G).hom.app (op W) ≫
        TopCat.Presheaf.germ ((TopCat.Sheaf.pullback CMod f).obj G).obj
          ((Opens.map f).obj W) x hxW :=
  (TopCat.Presheaf.stalkFunctor_map_germ_assoc W (f x) hxW
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CMod f).unit.app G).hom _).trans
    (congrArg (_ ≫ ·)
      (TopCat.Presheaf.stalkPushforward_germ CMod f
        ((TopCat.Sheaf.pullback CMod f).obj G).obj W x hxW))
noncomputable def sheafStalkPullbackIso {Y' Y : TopCat.{0}} (f : Y' ⟶ Y) (G : CSheaf Y)
    (x : Y') : (stalkAt (f x)).obj G ≅ (stalkAt x).obj ((TopCat.Sheaf.pullback CMod f).obj G) := by
  let psh : TopCat.Presheaf CMod Y' := (TopCat.Presheaf.pullback CMod f).obj G.obj
  let pbIso : ((presheafToSheaf (Opens.grothendieckTopology Y') CMod).obj psh) ≅
      (TopCat.Sheaf.pullback CMod f).obj G := (TopCat.Sheaf.pullbackIso CMod f).symm.app G
  let tsh := CategoryTheory.toSheafify (Opens.grothendieckTopology Y') psh
  have htsh : IsIso ((TopCat.Presheaf.stalkFunctor CMod x).map tsh) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CMod psh
  let hhom : (stalkAt (f x)).obj G ⟶ (stalkAt x).obj ((TopCat.Sheaf.pullback CMod f).obj G) :=
    TopCat.Presheaf.stalkPullbackHom CMod f G.obj x ≫
      (TopCat.Presheaf.stalkFunctor CMod x).map tsh ≫ (stalkAt x).map pbIso.hom
  have hpbIso : IsIso ((stalkAt x).map pbIso.hom) :=
    Iso.isIso_hom ((stalkAt x).mapIso pbIso)
  have h1 : IsIso ((TopCat.Presheaf.stalkFunctor CMod x).map tsh ≫ (stalkAt x).map pbIso.hom) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ htsh hpbIso
  have h2 : IsIso (TopCat.Presheaf.stalkPullbackHom CMod f G.obj x) :=
    Iso.isIso_hom (TopCat.Presheaf.stalkPullbackIso CMod f G.obj x)
  have h3 : IsIso hhom := @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h1
  have heq : hhom = sheafStalkPullbackHom f G x :=
    TopCat.Presheaf.stalk_hom_ext G.obj fun W hxW => by
      have s1 := TopCat.Presheaf.germ_stalkPullbackHom_assoc CMod f G.obj x W hxW
        ((TopCat.Presheaf.stalkFunctor CMod x).map tsh ≫ (stalkAt x).map pbIso.hom)
      have s2 := TopCat.Presheaf.stalkFunctor_map_germ_assoc ((Opens.map f).obj W)
        x hxW tsh ((stalkAt x).map pbIso.hom)
      have s3 := TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map f).obj W)
        x hxW pbIso.hom.hom
      let u0 := ((TopCat.Presheaf.pullbackPushforwardAdjunction CMod f).unit.app G.obj).app (op W)
      let u1 := tsh.app (op ((Opens.map f).obj W))
      let u2 := pbIso.hom.hom.app (op ((Opens.map f).obj W))
      let uS := ((TopCat.Sheaf.pullbackPushforwardAdjunction CMod f).unit.app G).hom.app (op W)
      let gm := TopCat.Presheaf.germ ((TopCat.Sheaf.pullback CMod f).obj G).obj
        ((Opens.map f).obj W) x hxW
      have hadj := Adjunction.unit_leftAdjointUniq_hom_app
        (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f) CMod
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology Y'))
        (TopCat.Sheaf.pullbackPushforwardAdjunction CMod f) G
      have hu : u0 ≫ u1 ≫ u2 = uS := by
        have happ := congrArg (fun t => t.hom.app (op W)) hadj
        exact (Category.assoc u0 u1 u2).symm.trans
          ((congrArg (· ≫ u2) (congrArg (u0 ≫ ·) (Category.id_comp u1).symm)).trans happ)
      exact (s1.trans (congrArg (u0 ≫ ·) (s2.trans (congrArg (u1 ≫ ·) s3)))).trans <|
        ((congrArg (u0 ≫ ·) (Category.assoc u1 u2 gm).symm).trans
          (Category.assoc u0 (u1 ≫ u2) gm).symm).trans <|
        (congrArg (· ≫ gm) hu).trans (germ_sheafStalkPullbackHom f G x W hxW).symm
  exact @asIso _ _ _ _ (sheafStalkPullbackHom f G x) (heq ▸ h3)
lemma sheafStalkPullbackHom_nat {Y' Y : TopCat.{0}} (f : Y' ⟶ Y) {A B : CSheaf Y}
    (g : A ⟶ B) (x : Y') :
    (stalkAt (f x)).map g ≫ sheafStalkPullbackHom f B x =
      sheafStalkPullbackHom f A x ≫ (stalkAt x).map ((TopCat.Sheaf.pullback CMod f).map g) :=
  TopCat.Presheaf.stalk_hom_ext A.obj fun W hxW =>
    have hunit := congrArg (fun t => t.hom.app (op W))
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CMod f).unit.naturality g)
    ((TopCat.Presheaf.stalkFunctor_map_germ_assoc W (f x) hxW g.hom _).trans <|
      (congrArg (_ ≫ ·) (germ_sheafStalkPullbackHom f B x W hxW)).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) hunit).trans (Category.assoc _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (germ_sheafStalkPullbackHom f A x W hxW)).trans <|
        (Category.assoc _ _ _).trans <|
        congrArg (_ ≫ ·) (TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map f).obj W) x hxW
          ((TopCat.Sheaf.pullback CMod f).map g).hom)).symm
noncomputable def pullbackStalkNatIso {Y' Y : TopCat.{0}} (f : Y' ⟶ Y) (x : Y') :
    TopCat.Sheaf.pullback CMod f ⋙ stalkAt x ≅ stalkAt (f x) :=
  NatIso.ofComponents
    (fun G => (sheafStalkPullbackIso f G x).symm)
    (fun {A B} g => by
      rw [← cancel_epi (sheafStalkPullbackIso f A x).hom,
        ← cancel_mono (sheafStalkPullbackIso f B x).hom]
      have hA : (sheafStalkPullbackIso f A x).hom ≫ (sheafStalkPullbackIso f A x).inv = 𝟙 _ :=
        (sheafStalkPullbackIso f A x).hom_inv_id
      have hB : (sheafStalkPullbackIso f B x).inv ≫ (sheafStalkPullbackIso f B x).hom = 𝟙 _ :=
        (sheafStalkPullbackIso f B x).inv_hom_id
      let m1 := (stalkAt x).map ((TopCat.Sheaf.pullback CMod f).map g)
      let m2 := (stalkAt (f x)).map g
      have lhs : (sheafStalkPullbackIso f A x).hom ≫
          (m1 ≫ (sheafStalkPullbackIso f B x).inv) ≫ (sheafStalkPullbackIso f B x).hom =
          sheafStalkPullbackHom f A x ≫ m1 :=
        congrArg ((sheafStalkPullbackIso f A x).hom ≫ ·)
          ((Category.assoc m1 _ _).trans ((congrArg (m1 ≫ ·) hB).trans (Category.comp_id m1)))
      have rhs : (sheafStalkPullbackIso f A x).hom ≫
          ((sheafStalkPullbackIso f A x).inv ≫ m2) ≫ (sheafStalkPullbackIso f B x).hom =
          m2 ≫ sheafStalkPullbackHom f B x :=
        (Category.assoc _ _ _).symm.trans <|
          congrArg (· ≫ (sheafStalkPullbackIso f B x).hom)
            ((Category.assoc _ _ m2).symm.trans
              ((congrArg (· ≫ m2) hA).trans (Category.id_comp m2)))
      exact lhs.trans ((sheafStalkPullbackHom_nat f g x).symm.trans rhs.symm))
lemma pullback_preserves_mono {Y' Y : TopCat.{0}} (f : Y' ⟶ Y) :
    (TopCat.Sheaf.pullback CMod f).PreservesMonomorphisms where
  preserves {A B} g _ := by
    apply mono_of_stalk_mono
    intro x
    have h : (stalkAt x).map ((TopCat.Sheaf.pullback CMod f).map g) ≫
        (pullbackStalkNatIso f x).hom.app B =
        (pullbackStalkNatIso f x).hom.app A ≫ (stalkAt (f x)).map g :=
      (pullbackStalkNatIso f x).hom.naturality g
    have hm : Mono ((stalkAt x).map ((TopCat.Sheaf.pullback CMod f).map g) ≫
        (pullbackStalkNatIso f x).hom.app B) := h.symm ▸ mono_comp _ _
    exact @mono_of_mono _ _ _ _ _ ((stalkAt x).map ((TopCat.Sheaf.pullback CMod f).map g))
      ((pullbackStalkNatIso f x).hom.app B) hm
private noncomputable instance pullback_additive {Y' Y : TopCat.{0}} (f : Y' ⟶ Y) :
    (TopCat.Sheaf.pullback CMod f).Additive := by
  have : PreservesColimitsOfSize.{0, 0} (TopCat.Sheaf.pullback CMod f) :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction CMod f).leftAdjoint_preservesColimits
  have : PreservesBinaryBiproducts (TopCat.Sheaf.pullback CMod f) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _
lemma pullback_map_exact {Y' Y : TopCat.{0}} (f : Y' ⟶ Y) {S : ShortComplex (CSheaf Y)}
    (hS : S.Exact) : (S.map (TopCat.Sheaf.pullback CMod f)).Exact := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  exact ShortComplex.exact_of_iso (S.mapNatIso (pullbackStalkNatIso f x)).symm
    ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS (f x))
lemma pf_pInj {Y' Y : TopCat.{0}} (f : Y' ⟶ Y) :
    (TopCat.Sheaf.pushforward CMod f).PreservesInjectiveObjects := by
  have := pullback_preserves_mono f
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction CMod f)
noncomputable def openInc {Y : TopCat.{0}} (U : Opens Y) : TopCat.of U ⟶ Y :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
noncomputable def preimOpen {Y : TopCat.{0}} (U W : Opens Y) : Opens (TopCat.of U) :=
  ⟨Subtype.val ⁻¹' (W : Set Y), W.2.preimage continuous_subtype_val⟩
noncomputable def imOpen {Y : TopCat.{0}} (U : Opens Y) (V : Opens (TopCat.of U)) : Opens Y :=
  ⟨Subtype.val '' (V : Set U), (U.isOpenEmbedding'.isOpen_iff_image_isOpen).mp V.2⟩
noncomputable def openRes {Y : TopCat.{0}} (U : Opens Y) : CSheaf Y ⥤ CSheaf (TopCat.of U) :=
  U.sheafRestrict
private noncomputable instance or_add {Y : TopCat.{0}} (U : Opens Y) :
    (openRes U).Additive where
  map_add := ObjectProperty.hom_ext _ rfl
abbrev zeroCMod : CMod := ModuleCat.of ℂ (Fin 0 → ℂ)
lemma zeroCMod_subsingleton : Subsingleton zeroCMod :=
  ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
noncomputable def extZeroObj {Y : TopCat.{0}} (U : Opens Y)
    (F : TopCat.Presheaf CMod (TopCat.of U)) (W : Opens Y) : CMod :=
  open Classical in
  if W ≤ U then F.obj (op (preimOpen U W)) else zeroCMod
lemma extZeroObj_pos {Y : TopCat.{0}} (U : Opens Y)
    (F : TopCat.Presheaf CMod (TopCat.of U)) {W : Opens Y} (h : W ≤ U) :
    extZeroObj U F W = F.obj (op (preimOpen U W)) := by
  classical exact if_pos h
lemma extZeroObj_neg {Y : TopCat.{0}} (U : Opens Y)
    (F : TopCat.Presheaf CMod (TopCat.of U)) {W : Opens Y} (h : ¬ W ≤ U) :
    extZeroObj U F W = zeroCMod := by
  classical exact if_neg h
lemma extZeroObj_hom_eq {Y : TopCat.{0}} {U : Opens Y}
    {F : TopCat.Presheaf CMod (TopCat.of U)} {W : Opens Y} (h : ¬ W ≤ U)
    {M : CMod} (u v : extZeroObj U F W ⟶ M) : u = v := by
  have : Subsingleton (extZeroObj U F W) := (extZeroObj_neg U F h) ▸ zeroCMod_subsingleton
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  rw [Subsingleton.elim x 0, map_zero, map_zero]
open Classical in
noncomputable def extZeroPsh {Y : TopCat.{0}} (U : Opens Y) :
    TopCat.Presheaf CMod (TopCat.of U) ⥤ TopCat.Presheaf CMod Y where
  obj F :=
    { obj := fun W => extZeroObj U F W.unop
      map := fun {W₁ W₂} f =>
        if h₁ : W₁.unop ≤ U then
          eqToHom (extZeroObj_pos U F h₁) ≫
            F.map (homOfLE (show preimOpen U W₂.unop ≤ preimOpen U W₁.unop from
              fun _ hy => f.unop.le hy)).op ≫
            eqToHom (extZeroObj_pos U F (le_trans (leOfHom f.unop) h₁)).symm
        else 0
      map_id := fun W => by
        by_cases h : W.unop ≤ U
        · rw [dif_pos h]
          have hid : (homOfLE (show preimOpen U W.unop ≤ preimOpen U W.unop from
              fun _ hy => (𝟙 W.unop).le hy)).op = 𝟙 _ := Subsingleton.elim _ _
          rw [hid, F.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
        · exact extZeroObj_hom_eq h _ _
      map_comp := fun {W₁ W₂ W₃} f g => by
        by_cases h₁ : W₁.unop ≤ U
        · have h₂ : W₂.unop ≤ U := le_trans (leOfHom f.unop) h₁
          simp only [dif_pos h₁, dif_pos h₂, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (F.map _), ← F.map_comp]
          exact congrArg (fun t => _ ≫ F.map t ≫ _) (Subsingleton.elim _ _)
        · exact extZeroObj_hom_eq h₁ _ _ }
  map {F G} η :=
    { app := fun W =>
        if h : W.unop ≤ U then
          eqToHom (extZeroObj_pos U F h) ≫ η.app (op (preimOpen U W.unop)) ≫
            eqToHom (extZeroObj_pos U G h).symm
        else 0
      naturality := fun {W₁ W₂} f => by
        by_cases h₁ : W₁.unop ≤ U
        · have h₂ : W₂.unop ≤ U := le_trans (leOfHom f.unop) h₁
          simp only [dif_pos h₁, dif_pos h₂, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp, η.naturality_assoc]
        · exact extZeroObj_hom_eq h₁ _ _ }
  map_id F := by
    apply NatTrans.ext; funext W
    by_cases h : W.unop ≤ U
    · dsimp; exact (dif_pos h).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))
    · exact extZeroObj_hom_eq h _ _
  map_comp η₁ η₂ := by
    apply NatTrans.ext; funext W
    by_cases h : W.unop ≤ U
    · dsimp; simp only [dif_pos h, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
    · exact extZeroObj_hom_eq h _ _
lemma extZeroPsh_preserves_mono {Y : TopCat.{0}} (U : Opens Y) :
    (extZeroPsh U).PreservesMonomorphisms where
  preserves {F G} η _ := by
    rw [NatTrans.mono_iff_mono_app]
    intro W
    by_cases h : W.unop ≤ U
    · dsimp [extZeroPsh]; rw [dif_pos h]; exact mono_comp _ _
    · exact ⟨fun u v _ => by
        have hs : Subsingleton (extZeroObj U F W.unop) :=
          (extZeroObj_neg U F h) ▸ zeroCMod_subsingleton
        exact ModuleCat.hom_ext (LinearMap.ext fun z => @Subsingleton.elim _ hs _ _)⟩
lemma imOpen_le {Y : TopCat.{0}} (U : Opens Y) (V : Opens (TopCat.of U)) :
    imOpen U V ≤ U := by rintro _ ⟨z, _, rfl⟩; exact z.2
lemma preimOpen_imOpen {Y : TopCat.{0}} (U : Opens Y) (V : Opens (TopCat.of U)) :
    preimOpen U (imOpen U V) = V :=
  Opens.ext (Set.preimage_image_eq _ Subtype.val_injective)
lemma imOpen_preimOpen {Y : TopCat.{0}} {U W : Opens Y} (h : W ≤ U) :
    imOpen U (preimOpen U W) = W :=
  Opens.ext (Set.image_preimage_eq_iff.mpr fun y hy => ⟨⟨y, h hy⟩, rfl⟩)
noncomputable def extZeroToRes {Y : TopCat.{0}} (U : Opens Y)
    (F : CSheaf (TopCat.of U)) (G : CSheaf Y)
    (α : (extZeroPsh U).obj F.obj ⟶ G.obj) : F ⟶ (openRes U).obj G :=
  ObjectProperty.homMk
    { app := fun V =>
        F.obj.map (eqToHom (preimOpen_imOpen U V.unop)).op ≫
          eqToHom (extZeroObj_pos U F.obj (imOpen_le U V.unop)).symm ≫
          α.app (op (imOpen U V.unop))
      naturality := fun {V₁ V₂} f => by
        have h₁ := imOpen_le U V₁.unop
        have h₂ := imOpen_le U V₂.unop
        have him : imOpen U V₂.unop ≤ imOpen U V₁.unop :=
          Set.image_mono fun _ hy => f.unop.le hy
        have hnat : ((eqToHom (extZeroObj_pos U F.obj h₁) ≫
              F.obj.map (homOfLE (show preimOpen U (imOpen U V₂.unop) ≤
                preimOpen U (imOpen U V₁.unop) from fun _ hy => him hy)).op ≫
              eqToHom (extZeroObj_pos U F.obj h₂).symm) ≫ α.app (op (imOpen U V₂.unop))) =
            α.app (op (imOpen U V₁.unop)) ≫ G.obj.map (homOfLE him).op := by
          have hn := α.naturality (homOfLE him).op
          dsimp [extZeroPsh] at hn
          rw [dif_pos h₁] at hn
          exact hn
        let tail := eqToHom (extZeroObj_pos U F.obj h₂).symm ≫ α.app (op (imOpen U V₂.unop))
        let e₁ := eqToHom (extZeroObj_pos U F.obj h₁)
        let e₁i := eqToHom (extZeroObj_pos U F.obj h₁).symm
        let fm := F.obj.map (homOfLE (show preimOpen U (imOpen U V₂.unop) ≤
          preimOpen U (imOpen U V₁.unop) from fun _ hy => him hy)).op
        have hstep : e₁i ≫ (α.app (op (imOpen U V₁.unop)) ≫ G.obj.map (homOfLE him).op) =
            fm ≫ tail := by
          have h1 : e₁i ≫ (e₁ ≫ fm ≫ tail) = fm ≫ tail :=
            (Category.assoc e₁i e₁ _).symm.trans
              ((congrArg (· ≫ _) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
                (Category.id_comp _))
          exact (congrArg (e₁i ≫ ·) (hnat.symm.trans (Category.assoc e₁ _ _))).trans h1
        have hfm : F.obj.map f ≫ F.obj.map (eqToHom (preimOpen_imOpen U V₂.unop)).op =
            F.obj.map (eqToHom (preimOpen_imOpen U V₁.unop)).op ≫ fm :=
          (F.obj.map_comp _ _).symm.trans
            ((congrArg F.obj.map (Subsingleton.elim _ _)).trans (F.obj.map_comp _ _))
        exact ((Category.assoc _ _ tail).symm.trans
          ((congrArg (· ≫ tail) hfm).trans (Category.assoc _ fm tail))).trans
          ((congrArg (_ ≫ ·) hstep.symm).trans
            ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
              (Category.assoc _ _ _).symm)) }
open Classical in
noncomputable def resToExtZero {Y : TopCat.{0}} (U : Opens Y)
    (F : CSheaf (TopCat.of U)) (G : CSheaf Y)
    (β : F ⟶ (openRes U).obj G) : (extZeroPsh U).obj F.obj ⟶ G.obj where
  app W :=
    if h : W.unop ≤ U then
      eqToHom (extZeroObj_pos U F.obj h) ≫ β.hom.app (op (preimOpen U W.unop)) ≫
        G.obj.map (eqToHom (congrArg op (imOpen_preimOpen h)))
    else 0
  naturality {W₁ W₂} f := by
    by_cases h₁ : W₁.unop ≤ U
    · have h₂ : W₂.unop ≤ U := le_trans (leOfHom f.unop) h₁
      let e₁ := eqToHom (extZeroObj_pos U F.obj h₁)
      let e₂ := eqToHom (extZeroObj_pos U F.obj h₂)
      let e₂i := eqToHom (extZeroObj_pos U F.obj h₂).symm
      let fm := F.obj.map (homOfLE (show preimOpen U W₂.unop ≤ preimOpen U W₁.unop from
        fun _ hy => f.unop.le hy)).op
      let b₁ := β.hom.app (op (preimOpen U W₁.unop))
      let b₂ := β.hom.app (op (preimOpen U W₂.unop))
      let g₁ := G.obj.map (eqToHom (congrArg op (imOpen_preimOpen h₁)))
      let g₂ := G.obj.map (eqToHom (congrArg op (imOpen_preimOpen h₂)))
      have hl : (e₁ ≫ fm ≫ e₂i) ≫ (e₂ ≫ b₂ ≫ g₂) = e₁ ≫ fm ≫ b₂ ≫ g₂ := by
        dsimp [e₂, e₂i]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hmid : fm ≫ b₂ ≫ g₂ = b₁ ≫ g₁ ≫ G.obj.map f :=
        (Category.assoc fm b₂ g₂).symm.trans <|
          (congrArg (· ≫ g₂) (β.hom.naturality _)).trans <|
          (Category.assoc b₁ _ g₂).trans <|
          congrArg (b₁ ≫ ·) ((G.obj.map_comp _ _).symm.trans
            ((congrArg G.obj.map (Subsingleton.elim _ _)).trans (G.obj.map_comp _ _)))
      have hd1 : ((extZeroPsh U).obj F.obj).map f = e₁ ≫ fm ≫ e₂i := dif_pos h₁
      have ha1 : (if h : W₁.unop ≤ U then eqToHom (extZeroObj_pos U F.obj h) ≫
          β.hom.app (op (preimOpen U W₁.unop)) ≫
          G.obj.map (eqToHom (congrArg op (imOpen_preimOpen h))) else 0) = e₁ ≫ b₁ ≫ g₁ :=
        dif_pos h₁
      exact (congrArg₂ (· ≫ ·) hd1 (dif_pos h₂)).trans <|
        hl.trans <| (congrArg (e₁ ≫ ·) hmid).trans <|
        (congrArg (e₁ ≫ ·) (Category.assoc b₁ g₁ _).symm).trans <|
        (Category.assoc e₁ _ _).symm.trans (congrArg (· ≫ G.obj.map f) ha1.symm)
    · exact extZeroObj_hom_eq h₁ _ _
open Classical in
noncomputable def extZeroPshEquiv {Y : TopCat.{0}} (U : Opens Y)
    (F : CSheaf (TopCat.of U)) (G : CSheaf Y) :
    ((extZeroPsh U).obj F.obj ⟶ G.obj) ≃ (F ⟶ (openRes U).obj G) where
  toFun := extZeroToRes U F G
  invFun := resToExtZero U F G
  left_inv α := NatTrans.ext <| funext fun W => by
    by_cases h : W.unop ≤ U
    · have hnat := α.naturality (eqToHom (congrArg op (imOpen_preimOpen h)))
      dsimp [extZeroPsh] at hnat
      have h' := imOpen_le U (preimOpen U W.unop)
      rw [dif_pos h'] at hnat
      let eW := eqToHom (extZeroObj_pos U F.obj h)
      let eWi := eqToHom (extZeroObj_pos U F.obj h).symm
      let eP := eqToHom (extZeroObj_pos U F.obj h')
      let ePi := eqToHom (extZeroObj_pos U F.obj h').symm
      let f1 := F.obj.map (eqToHom (preimOpen_imOpen U (preimOpen U W.unop))).op
      let f2 := F.obj.map (homOfLE (show preimOpen U W.unop ≤
        preimOpen U (imOpen U (preimOpen U W.unop)) from
        fun _ hy => (eqToHom (congrArg op (imOpen_preimOpen h))).unop.le hy)).op
      let aP := α.app (op (imOpen U (preimOpen U W.unop)))
      let gW := G.obj.map (eqToHom (congrArg op (imOpen_preimOpen h)))
      have hn' : aP ≫ gW = eP ≫ f2 ≫ eWi ≫ α.app W :=
        hnat.symm.trans (Category.assoc eP _ _)
      have hfid : f1 ≫ f2 = 𝟙 _ := (F.obj.map_comp _ _).symm.trans
        ((congrArg F.obj.map (Subsingleton.elim _ _)).trans (F.obj.map_id _))
      have hbody : eW ≫ (f1 ≫ ePi ≫ aP) ≫ gW = α.app W := by
        have s1 : (f1 ≫ ePi ≫ aP) ≫ gW = f1 ≫ f2 ≫ eWi ≫ α.app W := by
          simp only [Category.assoc]
          exact congrArg (f1 ≫ ·) ((congrArg (ePi ≫ ·) hn').trans
            (by dsimp [eP, ePi]; simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]))
        refine (congrArg (eW ≫ ·) (s1.trans ((Category.assoc f1 f2 _).symm.trans
          ((congrArg (· ≫ _) hfid).trans (Category.id_comp _))))).trans ?_
        exact (Category.assoc eW eWi _).symm.trans
          ((congrArg (· ≫ _) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
            (Category.id_comp _))
      exact (dif_pos h).trans hbody
    · exact extZeroObj_hom_eq h _ _
  right_inv β := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun V => by
    have hle : imOpen U V.unop ≤ U := imOpen_le U V.unop
    let f1 := F.obj.map (eqToHom (preimOpen_imOpen U V.unop)).op
    let f2 := eqToHom (extZeroObj_pos U F.obj hle).symm
    let f3 := eqToHom (extZeroObj_pos U F.obj hle)
    let b0 := β.hom.app (op (preimOpen U (imOpen U V.unop)))
    let g0 := G.obj.map (eqToHom (congrArg op (imOpen_preimOpen hle)))
    have hd : (resToExtZero U F G β).app (op (imOpen U V.unop)) = f3 ≫ b0 ≫ g0 := dif_pos hle
    have hc : f2 ≫ f3 ≫ b0 ≫ g0 = b0 ≫ g0 :=
      (Category.assoc f2 f3 _).symm.trans
        ((congrArg (· ≫ _) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
          (Category.id_comp _))
    refine (congrArg (f1 ≫ ·) ((congrArg (f2 ≫ ·) hd).trans hc)).trans ?_
    have hnat := β.hom.naturality (eqToHom (preimOpen_imOpen U V.unop)).op
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
    exact (G.obj.map_comp _ _).symm.trans
      ((congrArg G.obj.map (Subsingleton.elim _ _)).trans (G.obj.map_id _))
open Classical in
noncomputable def extZeroSheafAdj {Y : TopCat.{0}} (U : Opens Y) :
    TopCat.Sheaf.forget CMod (TopCat.of U) ⋙ extZeroPsh U ⋙
        presheafToSheaf (Opens.grothendieckTopology Y) CMod ⊣ openRes U :=
  let shAdj := sheafificationAdjunction (Opens.grothendieckTopology Y) CMod
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F G => (shAdj.homEquiv _ G).trans (extZeroPshEquiv U F G)
      homEquiv_naturality_left_symm := fun {F₁ F₂ G} η β =>
        (shAdj.homEquiv ((extZeroPsh U).obj F₁.obj) G).injective <|
          (Equiv.apply_symm_apply _ _).trans <| Eq.trans
            (NatTrans.ext <| funext fun W => by
              by_cases h : W.unop ≤ U
              · let e1 := eqToHom (extZeroObj_pos U F₁.obj h)
                let e2i := eqToHom (extZeroObj_pos U F₂.obj h).symm
                let e2 := eqToHom (extZeroObj_pos U F₂.obj h)
                let nW := η.hom.app (op (preimOpen U W.unop))
                let bW := β.hom.app (op (preimOpen U W.unop))
                let gW := G.obj.map (eqToHom (congrArg op (imOpen_preimOpen h)))
                have hL : (resToExtZero U F₁ G (η ≫ β)).app W = e1 ≫ (nW ≫ bW) ≫ gW := dif_pos h
                have hM : ((extZeroPsh U).map η.hom).app W = e1 ≫ nW ≫ e2i := dif_pos h
                have hR : (resToExtZero U F₂ G β).app W = e2 ≫ bW ≫ gW := dif_pos h
                refine hL.trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) hM hR).symm)
                have hcan : e2i ≫ e2 ≫ bW ≫ gW = bW ≫ gW :=
                  (Category.assoc e2i e2 _).symm.trans
                    ((congrArg (· ≫ _) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
                      (Category.id_comp _))
                exact (congrArg (e1 ≫ ·) ((Category.assoc nW bW gW).trans
                  ((congrArg (nW ≫ ·) hcan.symm).trans
                    (Category.assoc nW e2i _).symm))).trans
                  (Category.assoc e1 (nW ≫ e2i) _).symm
              · exact extZeroObj_hom_eq h _ _)
            ((shAdj.homEquiv_naturality_left ((extZeroPsh U).map η.hom) _).trans
              (congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _))).symm
      homEquiv_naturality_right := fun {F G₁ G₂} α γ =>
        (congrArg (extZeroToRes U F G₂) (shAdj.homEquiv_naturality_right α γ)).trans
          (ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun V => by
            let a := F.obj.map (eqToHom (preimOpen_imOpen U V.unop)).op
            let b := eqToHom (extZeroObj_pos U F.obj (imOpen_le U V.unop)).symm
            let c := (shAdj.homEquiv _ G₁ α).app (op (imOpen U V.unop))
            let d := γ.hom.app (op (imOpen U V.unop))
            exact ((Category.assoc a (b ≫ c) d).trans
              (congrArg (a ≫ ·) (Category.assoc b c d))).symm) }
lemma or_pInj {Y : TopCat.{0}} (U : Opens Y) :
    (openRes U).PreservesInjectiveObjects := by
  have := extZeroPsh_preserves_mono U
  have hpm : (TopCat.Sheaf.forget CMod (TopCat.of U) ⋙ extZeroPsh U ⋙
      presheafToSheaf (Opens.grothendieckTopology Y) CMod).PreservesMonomorphisms :=
    { preserves := fun {A B} f hf => by
        have h1 : Mono f.hom :=
          @Functor.map_mono _ _ _ _ (TopCat.Sheaf.forget CMod (TopCat.of U)) _ _ _ f hf
        have h2 : Mono ((extZeroPsh U).map f.hom) :=
          @Functor.map_mono _ _ _ _ (extZeroPsh U) _ _ _ f.hom h1
        exact @Functor.map_mono _ _ _ _
          (presheafToSheaf (Opens.grothendieckTopology Y) CMod) _ _ _ _ h2 }
  exact @Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    _ _ _ _ _ _ (extZeroSheafAdj U) hpm
noncomputable def resStalkHomCocone {Y : TopCat.{0}} (U : Opens Y) (x : U) (G : CSheaf Y) :
    let xU : TopCat.of U := x
    let PU : TopCat.Presheaf CMod (TopCat.of U) := ((openRes U).obj G).obj
    Cocone ((OpenNhds.inclusion xU).op ⋙ PU) :=
  let xU : TopCat.of U := x
  let P : TopCat.Presheaf CMod Y := G.obj
  { pt := TopCat.Presheaf.stalk P x.1
    ι :=
      { app := fun V =>
          let Vn : OpenNhds xU := unop V
          show P.obj (op (imOpen U Vn.1)) ⟶ TopCat.Presheaf.stalk P x.1 from
            TopCat.Presheaf.germ P (imOpen U Vn.1) x.1
              (show x.1 ∈ imOpen U Vn.1 from ⟨x, Vn.2, rfl⟩)
        naturality := fun V₁ V₂ f =>
          let Vn₁ : OpenNhds xU := unop V₁
          let Vn₂ : OpenNhds xU := unop V₂
          have hle : imOpen U Vn₂.1 ≤ imOpen U Vn₁.1 :=
            Set.image_mono fun _ hy => (unop f).le hy
          (TopCat.Presheaf.germ_res P (homOfLE hle) x.1
            (show x.1 ∈ imOpen U Vn₂.1 from ⟨x, Vn₂.2, rfl⟩)).trans
            (Category.comp_id _).symm } }
noncomputable def resStalkInvCocone {Y : TopCat.{0}} (U : Opens Y) (x : U) (G : CSheaf Y) :
    let P : TopCat.Presheaf CMod Y := G.obj
    Cocone ((OpenNhds.inclusion x.1).op ⋙ P) :=
  let xU : TopCat.of U := x
  let P : TopCat.Presheaf CMod Y := G.obj
  let PU : TopCat.Presheaf CMod (TopCat.of U) := ((openRes U).obj G).obj
  { pt := TopCat.Presheaf.stalk PU xU
    ι :=
      { app := fun W =>
          let Wn : OpenNhds x.1 := unop W
          have hle : imOpen U (preimOpen U Wn.1) ≤ Wn.1 := by rintro _ ⟨_, hz, rfl⟩; exact hz
          show P.obj (op Wn.1) ⟶ TopCat.Presheaf.stalk PU xU from
            P.map (homOfLE hle).op ≫
              TopCat.Presheaf.germ PU (preimOpen U Wn.1) xU (show xU ∈ preimOpen U Wn.1 from Wn.2)
        naturality := fun W₁ W₂ f => by
          let Wn₁ : OpenNhds x.1 := unop W₁
          let Wn₂ : OpenNhds x.1 := unop W₂
          have hle : Wn₂.1 ≤ Wn₁.1 := (unop f).le
          have hp : preimOpen U Wn₂.1 ≤ preimOpen U Wn₁.1 := fun _ hy => hle hy
          have hi1 : imOpen U (preimOpen U Wn₁.1) ≤ Wn₁.1 := by rintro _ ⟨_, hz, rfl⟩; exact hz
          have hi2 : imOpen U (preimOpen U Wn₂.1) ≤ Wn₂.1 := by rintro _ ⟨_, hz, rfl⟩; exact hz
          have hres := TopCat.Presheaf.germ_res PU (homOfLE hp) xU
            (show xU ∈ preimOpen U Wn₂.1 from Wn₂.2)
          have hm : P.map (homOfLE hle).op ≫ P.map (homOfLE hi2).op =
              P.map (homOfLE hi1).op ≫ PU.map (homOfLE hp).op :=
            (P.map_comp _ _).symm.trans
              ((congrArg P.map (Subsingleton.elim _ _)).trans (P.map_comp _ _))
          exact ((Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hm).trans <|
            (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hres)).trans
            (Category.comp_id _).symm } }
noncomputable def srStIso {Y : TopCat.{0}} (U : Opens Y) (x : U) :
    (openRes U) ⋙ stalkAt (x : TopCat.of U) ≅ stalkAt x.1 :=
  let xU : TopCat.of U := x
  NatIso.ofComponents
    (fun G =>
      let P : TopCat.Presheaf CMod Y := G.obj
      let PU : TopCat.Presheaf CMod (TopCat.of U) := ((openRes U).obj G).obj
      let fHom : TopCat.Presheaf.stalk PU xU ⟶ TopCat.Presheaf.stalk P x.1 :=
        colimit.desc _ (resStalkHomCocone U x G)
      let fInv : TopCat.Presheaf.stalk P x.1 ⟶ TopCat.Presheaf.stalk PU xU :=
        colimit.desc _ (resStalkInvCocone U x G)
      { hom := fHom
        inv := fInv
        hom_inv_id := TopCat.Presheaf.stalk_hom_ext PU fun V (hxV : xU ∈ V) => by
          have hmem : x.1 ∈ imOpen U V := ⟨x, hxV, rfl⟩
          have s1 : TopCat.Presheaf.germ PU V xU hxV ≫ fHom =
              TopCat.Presheaf.germ P (imOpen U V) x.1 hmem :=
            colimit.ι_desc (resStalkHomCocone U x G) (op (⟨V, hxV⟩ : OpenNhds xU))
          have hi : imOpen U (preimOpen U (imOpen U V)) ≤ imOpen U V := by
            rintro _ ⟨_, hz, rfl⟩; exact hz
          have s2 : TopCat.Presheaf.germ P (imOpen U V) x.1 hmem ≫ fInv =
              P.map (homOfLE hi).op ≫ TopCat.Presheaf.germ PU (preimOpen U (imOpen U V)) xU hmem :=
            colimit.ι_desc (resStalkInvCocone U x G) (op (⟨imOpen U V, hmem⟩ : OpenNhds x.1))
          have hvp : V ≤ preimOpen U (imOpen U V) := fun y hy => ⟨y, hy, rfl⟩
          have hres := TopCat.Presheaf.germ_res PU (homOfLE hvp) xU hxV
          have hcomp : P.map (homOfLE hi).op ≫ PU.map (homOfLE hvp).op = 𝟙 _ :=
            (P.map_comp _ _).symm.trans
              ((congrArg P.map (Subsingleton.elim _ _)).trans (P.map_id _))
          have hmid : P.map (homOfLE hi).op ≫
              TopCat.Presheaf.germ PU (preimOpen U (imOpen U V)) xU hmem =
              TopCat.Presheaf.germ PU V xU hxV :=
            (congrArg (P.map (homOfLE hi).op ≫ ·) hres.symm).trans <|
              (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ _) hcomp).trans (Category.id_comp _)
          exact ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) s1).trans (s2.trans hmid))).trans (Category.comp_id _).symm
        inv_hom_id := TopCat.Presheaf.stalk_hom_ext P fun W (hxW : x.1 ∈ W) => by
          have hi : imOpen U (preimOpen U W) ≤ W := by rintro _ ⟨_, hz, rfl⟩; exact hz
          have hmem : x.1 ∈ imOpen U (preimOpen U W) := ⟨x, hxW, rfl⟩
          have s1 : TopCat.Presheaf.germ P W x.1 hxW ≫ fInv =
              P.map (homOfLE hi).op ≫ TopCat.Presheaf.germ PU (preimOpen U W) xU hxW :=
            colimit.ι_desc (resStalkInvCocone U x G) (op (⟨W, hxW⟩ : OpenNhds x.1))
          have s2 : TopCat.Presheaf.germ PU (preimOpen U W) xU hxW ≫ fHom =
              TopCat.Presheaf.germ P (imOpen U (preimOpen U W)) x.1 hmem :=
            colimit.ι_desc (resStalkHomCocone U x G) (op (⟨preimOpen U W, hxW⟩ : OpenNhds xU))
          exact ((Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) s1).trans <|
            (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) s2).trans <|
            TopCat.Presheaf.germ_res P (homOfLE hi) x.1 hmem).trans
            (Category.comp_id _).symm })
    (fun {G₁ G₂} η =>
      let PU₁ : TopCat.Presheaf CMod (TopCat.of U) := ((openRes U).obj G₁).obj
      TopCat.Presheaf.stalk_hom_ext PU₁ fun V (hxV : xU ∈ V) =>
        let vo : (OpenNhds xU)ᵒᵖ := op ⟨V, hxV⟩
        ((TopCat.Presheaf.stalkFunctor_map_germ_assoc V xU hxV
          ((openRes U).map η).hom _).trans
          (congrArg (_ ≫ ·) (colimit.ι_desc (resStalkHomCocone U x G₂) vo))).trans
          ((congrArg (· ≫ _) (colimit.ι_desc (resStalkHomCocone U x G₁) vo)).trans
            (TopCat.Presheaf.stalkFunctor_map_germ (imOpen U V) x.1
              (show x.1 ∈ imOpen U V from ⟨x, hxV, rfl⟩) η.hom)).symm)
lemma sr_exact {Y : TopCat.{0}} (U : Opens Y) {S : ShortComplex (CSheaf Y)}
    (hS : S.Exact) : (S.map (openRes U)).Exact := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  exact ShortComplex.exact_of_iso (S.mapNatIso (srStIso U x)).symm
    ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS x.1)
lemma sr_mono {Y : TopCat.{0}} (U : Opens Y) {A B : CSheaf Y} (f : A ⟶ B)
    [Mono f] : Mono ((openRes U).map f) := by
  apply mono_of_stalk_mono
  intro x
  have h := (srStIso U x).hom.naturality f
  dsimp at h
  have h' : (stalkAt x).map ((openRes U).map f) ≫ (srStIso U x).hom.app B =
      (srStIso U x).hom.app A ≫ (stalkAt x.1).map f := h
  have hm : Mono ((stalkAt x).map ((openRes U).map f) ≫
      (srStIso U x).hom.app B) := h'.symm ▸ mono_comp _ _
  exact @mono_of_mono _ _ _ _ _ ((stalkAt x).map ((openRes U).map f))
    ((srStIso U x).hom.app B) hm
noncomputable def ihEquiv {Y : TopCat.{0}} (A B : CSheaf Y) (U : Opens Y) :
    ((internalCSheafHom A B).obj.obj (op U) : Type) ≃ₗ[ℂ]
      ((openRes U).obj A ⟶ (openRes U).obj B) :=
  let e₁ : ((Over.forget U).op ⋙ A.obj ⟶ (Over.forget U).op ⋙ B.obj) ≃ₗ[ℂ]
      (A.over U ⟶ B.over U) :=
    { toFun := fun α => ObjectProperty.homMk α
      invFun := fun α => α.hom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eqv := U.sheafEquivOver (A := CMod)
  let eEq : (A.over U ⟶ B.over U) ≃ ((openRes U).obj A ⟶ (openRes U).obj B) :=
    Functor.FullyFaithful.homEquiv (Functor.FullyFaithful.ofFullyFaithful eqv.functor)
  let e₂ : (A.over U ⟶ B.over U) ≃ₗ[ℂ] ((openRes U).obj A ⟶ (openRes U).obj B) :=
    { toEquiv := eEq
      map_add' := fun _ _ => by apply ObjectProperty.hom_ext; apply NatTrans.ext; funext _; rfl
      map_smul' := fun _ _ => by apply ObjectProperty.hom_ext; apply NatTrans.ext; funext _; rfl }
  e₁.trans e₂
lemma internalHomSectionsEquiv_postcomp {Y : TopCat.{0}} (A : CSheaf Y) {B B' : CSheaf Y}
    (g : B ⟶ B') (U : Opens Y) (α : (internalCSheafHom A B).obj.obj (op U)) :
    ihEquiv A B' U
        (((internalCSheafHomMap (𝟙 A) g).hom.app (op U)) α) =
      ihEquiv A B U α ≫ (openRes U).map g := by
  apply ObjectProperty.hom_ext; apply NatTrans.ext; funext _
  exact Category.id_comp _
lemma internalHomSectionsEquiv_precomp {Y : TopCat.{0}} {A A' : CSheaf Y} (f : A ⟶ A')
    (B : CSheaf Y) (U : Opens Y) (α : (internalCSheafHom A' B).obj.obj (op U)) :
    ihEquiv A B U
        (((internalCSheafHomMap f (𝟙 B)).hom.app (op U)) α) =
      (openRes U).map f ≫ ihEquiv A' B U α := by
  apply ObjectProperty.hom_ext; apply NatTrans.ext; funext V
  exact Category.comp_id (_ ≫ (ihEquiv A' B U α).hom.app V)
noncomputable def restrictCSheafIsoSheafRestrict {Y : TopCat.{0}} (G : CSheaf Y) (U : Opens Y) :
    restrictCSheaf G (U : Set Y) ≅ (openRes U).obj G := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CMod (openInc U)
  let f : G ⟶ (TopCat.Sheaf.pushforward CMod (openInc U)).obj ((openRes U).obj G) :=
    ObjectProperty.homMk
      { app := fun W =>
          G.obj.map (homOfLE (show imOpen U (preimOpen U W.unop) ≤ W.unop from
            by rintro _ ⟨z, hz, rfl⟩; exact hz)).op
        naturality := fun _ _ _ =>
          (G.obj.map_comp _ _).symm.trans
            ((congrArg G.obj.map (Subsingleton.elim _ _)).trans (G.obj.map_comp _ _)) }
  let g : restrictCSheaf G (U : Set Y) ⟶ (openRes U).obj G := (adj.homEquiv _ _).symm f
  have : IsIso g := by
    apply isIso_of_stalk_isIso
    intro x
    let e₁ := sheafStalkPullbackIso (openInc U) G x
    let e₂ := (srStIso U x).app G
    suffices h : e₁.hom ≫ (stalkAt x).map g ≫ e₂.hom = 𝟙 ((stalkAt x.1).obj G) by
      have : IsIso (e₁.hom ≫ (stalkAt x).map g ≫ e₂.hom) := h.symm ▸ inferInstanceAs (IsIso (𝟙 _))
      have hci : IsIso ((stalkAt x).map g ≫ e₂.hom) :=
        @IsIso.of_isIso_comp_left _ _ _ _ _ e₁.hom _ (Iso.isIso_hom e₁) this
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ e₂.hom (Iso.isIso_hom e₂) hci
    apply TopCat.Presheaf.stalk_hom_ext
    intro W hxW
    have hunit : (adj.unit.app G) ≫ (TopCat.Sheaf.pushforward CMod (openInc U)).map g = f :=
      (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
    have happ := congrArg (fun t => t.hom.app (op W)) hunit
    have hstep1 : TopCat.Presheaf.germ G.obj W x.1 hxW ≫
        (e₁.hom ≫ (stalkAt x).map g ≫ e₂.hom) =
        f.hom.app (op W) ≫
          (TopCat.Presheaf.germ ((openRes U).obj G).obj (preimOpen U W) x hxW ≫ e₂.hom) :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ ((stalkAt x).map g ≫ e₂.hom))
          (germ_sheafStalkPullbackHom (openInc U) G x W hxW)).trans <|
        (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (TopCat.Presheaf.stalkFunctor_map_germ_assoc
          (preimOpen U W) x hxW g.hom e₂.hom)).trans <|
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) happ)
    have hi : imOpen U (preimOpen U W) ≤ W := by rintro _ ⟨_, hz, rfl⟩; exact hz
    have hmem : x.1 ∈ imOpen U (preimOpen U W) := ⟨x, hxW, rfl⟩
    have hstep2 : TopCat.Presheaf.germ ((openRes U).obj G).obj (preimOpen U W)
        (x : TopCat.of U) hxW ≫ e₂.hom =
        TopCat.Presheaf.germ G.obj (imOpen U (preimOpen U W)) x.1 hmem :=
      colimit.ι_desc (resStalkHomCocone U x G)
        (op (⟨preimOpen U W, hxW⟩ : OpenNhds (x : TopCat.of U)))
    exact (hstep1.trans ((congrArg (_ ≫ ·) hstep2).trans
      (TopCat.Presheaf.germ_res G.obj (homOfLE hi) x.1 hmem))).trans (Category.comp_id _).symm
  exact asIso g
noncomputable def locConstPsh (Y : TopCat.{0}) (M : CMod) : TopCat.Presheaf CMod Y where
  obj U := ModuleCat.of ℂ (LocallyConstant U.unop M)
  map f := ModuleCat.ofHom
    { toFun := fun g => lcComap (Set.inclusion (leOfHom f.unop))
        (continuous_inclusion (leOfHom f.unop)) g
      map_add' := fun _ _ => LocallyConstant.ext fun _ => rfl
      map_smul' := fun _ _ => LocallyConstant.ext fun _ => rfl }
noncomputable def lcSh (Y : TopCat.{0}) (M : CMod) : CSheaf Y where
  obj := locConstPsh Y M
  property := by
    change TopCat.Presheaf.IsSheaf (locConstPsh Y M)
    rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
    intro ι U sf hsf
    let V : Opens Y := iSup U
    have hcov : ∀ x : V, ∃ i : ι, x.1 ∈ U i := fun x => Opens.mem_iSup.mp x.2
    let sfL : ∀ i, LocallyConstant (U i) M := sf
    let val : V → M := fun x =>
      (sfL (Classical.choose (hcov x))).toFun ⟨x.1, Classical.choose_spec (hcov x)⟩
    have hval : ∀ (i : ι) (x : U i), val ⟨x.1, (le_iSup U i : U i ≤ V) x.2⟩ = (sfL i).toFun x := by
      intro i x
      let j := Classical.choose (hcov ⟨x.1, (le_iSup U i : U i ≤ V) x.2⟩)
      have hj : x.1 ∈ U j := Classical.choose_spec (hcov ⟨x.1, (le_iSup U i : U i ≤ V) x.2⟩)
      exact congrArg (fun g : LocallyConstant (U j ⊓ U i : Opens Y) M =>
        g.toFun ⟨x.1, hj, x.2⟩) (hsf j i)
    have hlc : IsLocallyConstant val := by
      rw [IsLocallyConstant.iff_exists_open]
      intro x
      obtain ⟨i, hi⟩ := hcov x
      obtain ⟨W, hWopen, hxW, hWconst⟩ :=
        (IsLocallyConstant.iff_exists_open _).mp (sfL i).2 ⟨x.1, hi⟩
      obtain ⟨W', hW'open, rfl⟩ := isOpen_induced_iff.mp hWopen
      refine ⟨Subtype.val ⁻¹' (W' ∩ (U i : Set Y)),
        (hW'open.inter (U i).2).preimage continuous_subtype_val, ⟨hxW, hi⟩, ?_⟩
      intro y hy
      rw [hval i ⟨y.1, hy.2⟩, hval i ⟨x.1, hi⟩]
      exact hWconst ⟨y.1, hy.2⟩ hy.1
    refine ⟨(⟨val, hlc⟩ : LocallyConstant V M), fun i => ?_, fun (g : LocallyConstant V M) hg => ?_⟩
    · exact LocallyConstant.ext fun x => hval i x
    · refine LocallyConstant.ext fun x => ?_
      obtain ⟨i, hi⟩ := hcov x
      exact (congrArg (fun h : LocallyConstant (U i) M => h.toFun ⟨x.1, hi⟩) (hg i)).trans
        (hval i ⟨x.1, hi⟩).symm
noncomputable def locConstEval {Y : TopCat.{0}} {M : CMod} (U : Opens Y) (x : U) :
    (lcSh Y M).obj.obj (op U) ⟶ M :=
  ModuleCat.ofHom
    { toFun := fun g => g x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
noncomputable def lcCt {Y : TopCat.{0}} {M : CMod} (U : Opens Y) :
    M ⟶ (lcSh Y M).obj.obj (op U) :=
  ModuleCat.ofHom
    { toFun := fun m => LocallyConstant.const U m
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
noncomputable def locConstConnIso {Y : TopCat.{0}} {M : CMod} (U : Opens Y)
    (hconn : IsPreconnected (U : Set Y)) (x : U) :
    (lcSh Y M).obj.obj (op U) ≅ M where
  hom := locConstEval U x
  inv := lcCt U
  hom_inv_id := by
    have : PreconnectedSpace U := Subtype.preconnectedSpace hconn
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro g
    apply LocallyConstant.ext; intro y
    exact g.2.apply_eq_of_preconnectedSpace x y
  inv_hom_id := rfl
noncomputable def lcStIso (Y : TopCat.{0}) (M : CMod) (x : Y) :
    (stalkAt x).obj (lcSh Y M) ≅ M :=
  let coc : Cocone ((OpenNhds.inclusion x).op ⋙ (lcSh Y M).obj) :=
    { pt := M
      ι :=
        { app := fun U => locConstEval U.unop.1 ⟨x, U.unop.2⟩
          naturality := fun _ _ _ => rfl } }
  { hom := colimit.desc _ coc
    inv := lcCt ⊤ ≫ TopCat.Presheaf.germ (lcSh Y M).obj ⊤ x trivial
    hom_inv_id := by
      apply TopCat.Presheaf.stalk_hom_ext
      intro U hxU
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro (g : LocallyConstant U M)
      obtain ⟨W, hWopen, hxW, hWconst⟩ :=
        (IsLocallyConstant.iff_exists_open _).mp g.2 ⟨x, hxU⟩
      let W' : Opens Y :=
        ⟨Subtype.val '' W, (U.isOpenEmbedding'.isOpen_iff_image_isOpen).mp hWopen⟩
      have hxW' : x ∈ W' := ⟨⟨x, hxU⟩, hxW, rfl⟩
      have hle : W' ≤ U := fun _ ⟨z, _, hz⟩ => hz ▸ z.2
      have hmap : (lcSh Y M).obj.map (homOfLE hle).op g =
          lcCt W' (g ⟨x, hxU⟩) := by
        apply LocallyConstant.ext; rintro ⟨y, z, hzW, hzy⟩
        have hzx : (⟨y, hle ⟨z, hzW, hzy⟩⟩ : U) = z := Subtype.ext hzy.symm
        exact (congrArg g.toFun hzx).trans (hWconst z hzW)
      let uo : (OpenNhds x)ᵒᵖ := op ⟨U, hxU⟩
      have hev : (colimit.desc _ coc) (TopCat.Presheaf.germ (lcSh Y M).obj U x hxU g) =
          g.toFun ⟨x, hxU⟩ :=
        congrArg (· g) (colimit.ι_desc coc uo)
      change TopCat.Presheaf.germ (lcSh Y M).obj ⊤ x trivial
          (lcCt ⊤ ((colimit.desc _ coc) (TopCat.Presheaf.germ (lcSh Y M).obj U x hxU g))) =
        TopCat.Presheaf.germ (lcSh Y M).obj U x hxU g
      rw [hev]
      exact (TopCat.Presheaf.germ_res_apply (lcSh Y M).obj
        (homOfLE (le_top : W' ≤ ⊤)) x hxW' (lcCt ⊤ (g.toFun ⟨x, hxU⟩))).symm.trans
        ((congrArg (TopCat.Presheaf.germ (lcSh Y M).obj W' x hxW') hmap.symm).trans
          (TopCat.Presheaf.germ_res_apply (lcSh Y M).obj (homOfLE hle) x hxW' g))
    inv_hom_id := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (colimit.ι_desc coc (op ⟨⊤, trivial⟩))) }
noncomputable def constantToLocConst (Y : TopCat.{0}) (M : CMod) :
    constantCSheaf Y M ⟶ lcSh Y M :=
  ((constantSheafAdj (Opens.grothendieckTopology Y) CMod (isTerminalTopOpens Y)).homEquiv
    M (lcSh Y M)).symm (lcCt ⊤)
noncomputable def cIsoLC (Y : TopCat.{0}) (M : CMod) :
    constantCSheaf Y M ≅ lcSh Y M := by
  have : IsIso (constantToLocConst Y M) := by
    apply isIso_of_stalk_isIso
    intro x
    let psh : TopCat.Presheaf CMod Y := (Functor.const (Opens Y)ᵒᵖ).obj M
    let toPsh : psh ⟶ (lcSh Y M).obj :=
      { app := fun U => lcCt U.unop
        naturality := fun _ _ _ => rfl }
    have hfac : CategoryTheory.toSheafify (Opens.grothendieckTopology Y) psh ≫
        (constantToLocConst Y M).hom = toPsh := by
      let cadj := constantSheafAdj (Opens.grothendieckTopology Y) CMod (isTerminalTopOpens Y)
      apply NatTrans.ext; funext U
      have htop : (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) psh ≫
          (constantToLocConst Y M).hom).app (op ⊤) = lcCt ⊤ :=
        (cadj.homEquiv M (lcSh Y M)).apply_symm_apply (lcCt ⊤)
      have hnat := (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) psh ≫
        (constantToLocConst Y M).hom).naturality (homOfLE (le_top : U.unop ≤ ⊤)).op
      exact ((Category.id_comp _).symm.trans hnat).trans (congrArg (· ≫ _) htop)
    have hsh : IsIso ((TopCat.Presheaf.stalkFunctor CMod x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) psh)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CMod psh
    suffices h : IsIso ((TopCat.Presheaf.stalkFunctor CMod x).map toPsh) by
      have hcomp0 : (TopCat.Presheaf.stalkFunctor CMod x).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) psh) ≫
          (stalkAt x).map (constantToLocConst Y M) =
          (TopCat.Presheaf.stalkFunctor CMod x).map toPsh :=
        ((TopCat.Presheaf.stalkFunctor CMod x).map_comp _ _).symm.trans
          (congrArg ((TopCat.Presheaf.stalkFunctor CMod x).map) hfac)
      have h' : IsIso ((TopCat.Presheaf.stalkFunctor CMod x).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) psh) ≫
          (stalkAt x).map (constantToLocConst Y M)) := hcomp0.symm ▸ h
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hsh h'
    let coc : Cocone ((OpenNhds.inclusion x).op ⋙ psh) :=
      { pt := M
        ι := { app := fun _ => 𝟙 M
               naturality := fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm } }
    let eStalk : TopCat.Presheaf.stalk psh x ≅ M :=
      { hom := colimit.desc _ coc
        inv := TopCat.Presheaf.germ psh ⊤ x trivial
        hom_inv_id := TopCat.Presheaf.stalk_hom_ext psh fun U hxU =>
          let uo : (OpenNhds x)ᵒᵖ := op ⟨U, hxU⟩
          let gt := TopCat.Presheaf.germ psh ⊤ x trivial
          ((Category.assoc _ _ gt).symm.trans <|
            (congrArg (· ≫ gt) (colimit.ι_desc coc uo)).trans <|
            (TopCat.Presheaf.germ_res psh (homOfLE (le_top : U ≤ ⊤)) x hxU).symm).trans
            (Category.comp_id _).symm
        inv_hom_id := colimit.ι_desc coc (op ⟨⊤, trivial⟩) }
    have hcomp : eStalk.inv ≫ (TopCat.Presheaf.stalkFunctor CMod x).map toPsh ≫
        (lcStIso Y M x).hom = 𝟙 M :=
      (TopCat.Presheaf.stalkFunctor_map_germ_assoc ⊤ x trivial toPsh _).trans
        (lcStIso Y M x).inv_hom_id
    have : IsIso (eStalk.inv ≫ (TopCat.Presheaf.stalkFunctor CMod x).map toPsh ≫
        (lcStIso Y M x).hom) := hcomp.symm ▸ inferInstanceAs (IsIso (𝟙 M))
    have hci : IsIso ((TopCat.Presheaf.stalkFunctor CMod x).map toPsh ≫
        (lcStIso Y M x).hom) :=
      @IsIso.of_isIso_comp_left _ _ _ _ _ eStalk.inv _ (Iso.isIso_inv eStalk) this
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (lcStIso Y M x).hom
      (Iso.isIso_hom _) hci
  exact asIso (constantToLocConst Y M)
noncomputable def lcPbMap {Y' Y : TopCat.{0}} (f : Y' ⟶ Y) (M : CMod) :
    lcSh Y M ⟶ (TopCat.Sheaf.pushforward CMod f).obj (lcSh Y' M) :=
  ObjectProperty.homMk
    { app := fun _ => ModuleCat.ofHom
        { toFun := fun g => lcComap (fun z => ⟨f z.1, z.2⟩)
            ((f.hom.continuous.comp continuous_subtype_val).subtype_mk _) g
          map_add' := fun _ _ => LocallyConstant.ext fun _ => rfl
          map_smul' := fun _ _ => LocallyConstant.ext fun _ => rfl }
      naturality := fun _ _ _ => rfl }
noncomputable def pbLCIso {Y' Y : TopCat.{0}} (f : Y' ⟶ Y) (M : CMod) :
    (TopCat.Sheaf.pullback CMod f).obj (lcSh Y M) ≅ lcSh Y' M := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CMod f
  let g := (adj.homEquiv _ _).symm (lcPbMap f M)
  have : IsIso g := by
    apply isIso_of_stalk_isIso
    intro x
    let e₀ := lcStIso Y M (f x)
    let e₁ := sheafStalkPullbackIso f (lcSh Y M) x
    let e₂ := lcStIso Y' M x
    suffices h : e₀.inv ≫ e₁.hom ≫ (stalkAt x).map g ≫ e₂.hom = 𝟙 M by
      have : IsIso (e₀.inv ≫ e₁.hom ≫ (stalkAt x).map g ≫ e₂.hom) := by rw [h]; infer_instance
      have : IsIso (e₁.hom ≫ (stalkAt x).map g ≫ e₂.hom) := IsIso.of_isIso_comp_left e₀.inv _
      have : IsIso ((stalkAt x).map g ≫ e₂.hom) := IsIso.of_isIso_comp_left e₁.hom _
      exact IsIso.of_isIso_comp_right _ e₂.hom
    have hunit : (adj.unit.app (lcSh Y M)) ≫
        (TopCat.Sheaf.pushforward CMod f).map g = lcPbMap f M :=
      (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
    have happ := congrArg (fun t => t.hom.app (op ⊤)) hunit
    have hmid : TopCat.Presheaf.germ (lcSh Y M).obj ⊤ (f x) trivial ≫
        (e₁.hom ≫ (stalkAt x).map g ≫ e₂.hom) =
        (lcPbMap f M).hom.app (op ⊤) ≫
          (TopCat.Presheaf.germ (lcSh Y' M).obj ⊤ x trivial ≫ e₂.hom) :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ ((stalkAt x).map g ≫ e₂.hom))
          (germ_sheafStalkPullbackHom f (lcSh Y M) x ⊤ trivial)).trans <|
        (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (TopCat.Presheaf.stalkFunctor_map_germ_assoc ⊤ x trivial g.hom e₂.hom)).trans <|
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) happ)
    let to' : (OpenNhds x)ᵒᵖ := op ⟨⊤, trivial⟩
    have hev : TopCat.Presheaf.germ (lcSh Y' M).obj ⊤ x trivial ≫ e₂.hom =
        locConstEval ⊤ ⟨x, trivial⟩ := colimit.ι_desc _ to'
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (hmid.trans (congrArg (_ ≫ ·) hev))).trans rfl)
  exact asIso g
noncomputable def pbCIso {Y' Y : TopCat.{0}} (f : Y' ⟶ Y) :
    (TopCat.Sheaf.pullback CMod f).obj (constC Y) ≅ constC Y' :=
  (TopCat.Sheaf.pullback CMod f).mapIso (cIsoLC Y cOne) ≪≫
    pbLCIso f cOne ≪≫
    (cIsoLC Y' cOne).symm
noncomputable def srLCIso {Y : TopCat.{0}} (U : Opens Y) (M : CMod) :
    (openRes U).obj (lcSh Y M) ≅ lcSh (TopCat.of U) M :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun V =>
      let W : Opens (TopCat.of U) := V.unop
      have hmemU : ∀ z : imOpen U W, z.1 ∈ U := fun z => by
        obtain ⟨w, _, hw⟩ := z.2; exact hw ▸ w.2
      have hmemW : ∀ z : imOpen U W, (⟨z.1, hmemU z⟩ : U) ∈ W := fun z => by
        obtain ⟨w, hwV, hw⟩ := z.2
        have : (⟨z.1, hmemU z⟩ : U) = w := Subtype.ext hw.symm
        exact this ▸ hwV
      let fwd : W → imOpen U W := fun y => ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
      have hfwd : Continuous fwd :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      let bwd : imOpen U W → W := fun z => ⟨⟨z.1, hmemU z⟩, hmemW z⟩
      have hbwd : Continuous bwd :=
        (continuous_subtype_val.subtype_mk hmemU).subtype_mk hmemW
      { hom := ModuleCat.ofHom
          { toFun := fun g : LocallyConstant (imOpen U W) M => lcComap fwd hfwd g
            map_add' := fun _ _ => LocallyConstant.ext fun _ => rfl
            map_smul' := fun _ _ => LocallyConstant.ext fun _ => rfl }
        inv := ModuleCat.ofHom
          { toFun := fun g : LocallyConstant W M => lcComap bwd hbwd g
            map_add' := fun _ _ => LocallyConstant.ext fun _ => rfl
            map_smul' := fun _ _ => LocallyConstant.ext fun _ => rfl }
        hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ => LocallyConstant.ext fun _ => rfl)
        inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ => LocallyConstant.ext fun _ => rfl) })
    (fun _ => rfl))
noncomputable def srCIso {Y : TopCat.{0}} (U : Opens Y) :
    (openRes U).obj (constC Y) ≅ constC (TopCat.of U) :=
  (openRes U).mapIso (cIsoLC Y cOne) ≪≫
    srLCIso U cOne ≪≫
    (cIsoLC (TopCat.of U) cOne).symm
noncomputable def freeOpenPsh {Y : TopCat.{0}} (U : Opens Y) : TopCat.Presheaf CMod Y :=
  yoneda.obj U ⋙ ModuleCat.free ℂ
noncomputable def freeOpen {Y : TopCat.{0}} (U : Opens Y) : CSheaf Y :=
  (presheafToSheaf (Opens.grothendieckTopology Y) CMod).obj (freeOpenPsh U)
noncomputable def freeOpenMap {Y : TopCat.{0}} {U V : Opens Y} (h : U ≤ V) :
    freeOpen U ⟶ freeOpen V :=
  (presheafToSheaf (Opens.grothendieckTopology Y) CMod).map
    (Functor.whiskerRight (yoneda.map (homOfLE h)) (ModuleCat.free ℂ))
lemma freeOpenMap_comp {Y : TopCat.{0}} {U V W : Opens Y} (h₁ : U ≤ V) (h₂ : V ≤ W) :
    freeOpenMap h₁ ≫ freeOpenMap h₂ = freeOpenMap (le_trans h₁ h₂) :=
  (((presheafToSheaf (Opens.grothendieckTopology Y) CMod).map_comp _ _).symm.trans
    (congrArg ((presheafToSheaf (Opens.grothendieckTopology Y) CMod).map)
      ((Functor.whiskerRight_comp _ _ _).symm.trans
        (congrArg (fun t => Functor.whiskerRight t (ModuleCat.free ℂ))
          (yoneda.map_comp _ _).symm))))
noncomputable def foEquiv {Y : TopCat.{0}} (U : Opens Y) (G : CSheaf Y) :
    (freeOpen U ⟶ G) ≃ₗ[ℂ] (G.obj.obj (op U) : Type) :=
  let adj := sheafificationAdjunction (Opens.grothendieckTopology Y) CMod
  { toFun := fun f =>
      ((adj.homEquiv (freeOpenPsh U) G f).app (op U)) (ModuleCat.freeMk (𝟙 U))
    invFun := fun s =>
      (adj.homEquiv (freeOpenPsh U) G).symm
        { app := fun W => ModuleCat.ofHom (Finsupp.linearCombination ℂ
            (fun g : W.unop ⟶ U => G.obj.map (show op U ⟶ W from g.op) s))
          naturality := fun W₁ W₂ k => by
            apply ModuleCat.hom_ext; apply Finsupp.lhom_ext'; intro g
            apply LinearMap.ext_ring
            have hl : (G.obj.map k) (Finsupp.linearCombination ℂ
                (fun h : W₁.unop ⟶ U => G.obj.map (show op U ⟶ W₁ from h.op) s)
                (Finsupp.single g (1 : ℂ))) =
                (G.obj.map (show op U ⟶ W₁ from g.op) ≫ G.obj.map k) s := by
              rw [Finsupp.linearCombination_single, one_smul]; rfl
            have hr : Finsupp.linearCombination ℂ
                (fun h : W₂.unop ⟶ U => G.obj.map (show op U ⟶ W₂ from h.op) s)
                (Finsupp.mapDomain (fun t : W₁.unop ⟶ U => k.unop ≫ t)
                  (Finsupp.single g (1 : ℂ))) =
                G.obj.map (show op U ⟶ W₂ from (k.unop ≫ g).op) s := by
              rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul]
            exact hr.trans ((ConcreteCategory.congr_hom (G.obj.map_comp (show op U ⟶ W₁ from g.op) k) s).trans hl.symm) }
    left_inv := fun f => by
      apply (adj.homEquiv (freeOpenPsh U) G).injective
      rw [Equiv.apply_symm_apply]
      apply NatTrans.ext; funext W
      apply ModuleCat.hom_ext; apply Finsupp.lhom_ext'; intro g
      apply LinearMap.ext_ring
      let α := adj.homEquiv (freeOpenPsh U) G f
      have hnat := ConcreteCategory.congr_hom (α.naturality (show op U ⟶ W from g.op))
        (Finsupp.single (𝟙 U) (1 : ℂ))
      change Finsupp.linearCombination ℂ
        (fun h : W.unop ⟶ U => G.obj.map (show op U ⟶ W from h.op)
          (α.app (op U) (Finsupp.single (𝟙 U) (1 : ℂ)))) (Finsupp.single g (1 : ℂ)) =
        α.app W (Finsupp.single g (1 : ℂ))
      rw [Finsupp.linearCombination_single, one_smul]
      exact hnat.symm.trans (congrArg (α.app W) (by
        change Finsupp.mapDomain (fun t : U ⟶ U => g ≫ t) (Finsupp.single (𝟙 U) (1 : ℂ)) = _
        rw [Finsupp.mapDomain_single, Category.comp_id]))
    right_inv := fun s => by
      let nt : freeOpenPsh U ⟶ G.obj :=
        { app := fun W => ModuleCat.ofHom (Finsupp.linearCombination ℂ
            (fun g : W.unop ⟶ U => G.obj.map (show op U ⟶ W from g.op) s))
          naturality := fun W₁ W₂ k => by
            apply ModuleCat.hom_ext; apply Finsupp.lhom_ext'; intro g; apply LinearMap.ext_ring
            have h1 : Finsupp.mapDomain (fun t : W₁.unop ⟶ U => k.unop ≫ t)
                (Finsupp.single g (1 : ℂ)) = Finsupp.single (k.unop ≫ g) (1 : ℂ) :=
              Finsupp.mapDomain_single
            exact (congrArg (Finsupp.linearCombination ℂ _) h1).trans
              ((Finsupp.linearCombination_single _ _ _).trans <| (one_smul ℂ _).trans <|
                (ConcreteCategory.congr_hom (G.obj.map_comp (show op U ⟶ W₁ from g.op) k) s).trans <|
                congrArg (G.obj.map k) ((one_smul ℂ _).symm.trans
                  (Finsupp.linearCombination_single (R := ℂ)
                    (v := fun h : W₁.unop ⟶ U => G.obj.map (show op U ⟶ W₁ from h.op) s)
                    (a := g) (c := (1 : ℂ))).symm)) }
      have happ : ((adj.homEquiv (freeOpenPsh U) G ((adj.homEquiv (freeOpenPsh U) G).symm nt)).app
          (op U)) (ModuleCat.freeMk (𝟙 U)) = nt.app (op U) (ModuleCat.freeMk (𝟙 U)) :=
        congrArg (fun t : freeOpenPsh U ⟶ G.obj => t.app (op U) (ModuleCat.freeMk (𝟙 U)))
          ((adj.homEquiv (freeOpenPsh U) G).apply_symm_apply nt)
      refine happ.trans ?_
      change Finsupp.linearCombination ℂ (fun g : U ⟶ U => G.obj.map g.op s)
        (Finsupp.single (𝟙 U) (1 : ℂ)) = s
      rw [Finsupp.linearCombination_single, one_smul, op_id, G.obj.map_id]
      rfl
    map_add' := fun f₁ f₂ => by
      have : adj.homEquiv (freeOpenPsh U) G (f₁ + f₂) =
          adj.homEquiv (freeOpenPsh U) G f₁ + adj.homEquiv (freeOpenPsh U) G f₂ :=
        (adj.homEquiv_unit _ _ _).trans <|
          (Preadditive.comp_add _ _ _ _ f₁.hom f₂.hom).trans <|
          congrArg₂ (· + ·) (adj.homEquiv_unit _ _ _).symm (adj.homEquiv_unit _ _ _).symm
      rw [this]; rfl
    map_smul' := fun c f => by
      have : adj.homEquiv (freeOpenPsh U) G (c • f) = c • adj.homEquiv (freeOpenPsh U) G f :=
        (adj.homEquiv_unit _ _ _).trans <|
          (Linear.comp_smul _ _ _ _ c f.hom).trans <|
          congrArg (c • ·) (adj.homEquiv_unit _ _ _).symm
      rw [this]; rfl }
lemma freeOpenHomEquiv_precomp {Y : TopCat.{0}} {U V : Opens Y} (h : U ≤ V)
    (G : CSheaf Y) (f : freeOpen V ⟶ G) :
    foEquiv U G (freeOpenMap h ≫ f) =
      G.obj.map (homOfLE h).op (foEquiv V G f) := by
  let adj := sheafificationAdjunction (Opens.grothendieckTopology Y) CMod
  have hnatL : adj.homEquiv (freeOpenPsh U) G (freeOpenMap h ≫ f) =
      Functor.whiskerRight (yoneda.map (homOfLE h)) (ModuleCat.free ℂ) ≫
        adj.homEquiv (freeOpenPsh V) G f := adj.homEquiv_naturality_left _ _
  change ((adj.homEquiv (freeOpenPsh U) G (freeOpenMap h ≫ f)).app (op U))
    (ModuleCat.freeMk (𝟙 U)) = _
  rw [hnatL]
  let α := adj.homEquiv (freeOpenPsh V) G f
  have hnat := ConcreteCategory.congr_hom (α.naturality (homOfLE h).op) (ModuleCat.freeMk (𝟙 V))
  exact (show α.app (op U) (((ModuleCat.free ℂ).map ((yoneda.map (homOfLE h)).app (op U)))
      (ModuleCat.freeMk (𝟙 U))) = G.obj.map (homOfLE h).op (α.app (op V) (ModuleCat.freeMk (𝟙 V)))
    from (by
      have heq : ((ModuleCat.free ℂ).map ((yoneda.map (homOfLE h)).app (op U)))
          (ModuleCat.freeMk (𝟙 U)) =
          ((freeOpenPsh V).map (homOfLE h).op) (ModuleCat.freeMk (𝟙 V)) := by
        change Finsupp.mapDomain (fun t : U ⟶ U => t ≫ homOfLE h) (Finsupp.single (𝟙 U) (1 : ℂ)) =
          Finsupp.mapDomain (fun t : V ⟶ V => homOfLE h ≫ t) (Finsupp.single (𝟙 V) (1 : ℂ))
        rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Category.id_comp, Category.comp_id]
      rw [heq]; exact hnat))
noncomputable def freeOpenStalkCocone {Y : TopCat.{0}} (U : Opens Y) (x : Y) :
    Cocone ((OpenNhds.inclusion x).op ⋙ freeOpenPsh U) where
  pt := cOne
  ι :=
    { app := fun W =>
        let Wn : OpenNhds x := unop W
        ModuleCat.ofHom (Finsupp.linearCombination ℂ (fun _ : Wn.1 ⟶ U => (1 : ℂ)))
      naturality := fun W₁ W₂ k => by
        let Wn₁ : OpenNhds x := unop W₁
        let Wn₂ : OpenNhds x := unop W₂
        refine (ModuleCat.hom_ext ?_).trans (Category.comp_id _).symm
        apply Finsupp.lhom_ext'; intro (g : Wn₁.1 ⟶ U)
        apply LinearMap.ext_ring
        let fk : (Wn₁.1 ⟶ U) → (Wn₂.1 ⟶ U) :=
          fun t => homOfLE (show Wn₂.1 ≤ Wn₁.1 from (unop k).le) ≫ t
        have h1 : Finsupp.mapDomain fk (Finsupp.single g (1 : ℂ)) =
            Finsupp.single (fk g) (1 : ℂ) := Finsupp.mapDomain_single
        have h2 := Finsupp.linearCombination_single (R := ℂ)
          (v := fun _ : Wn₂.1 ⟶ U => (1 : ℂ)) (a := fk g) (c := (1 : ℂ))
        have h3 := Finsupp.linearCombination_single (R := ℂ)
          (v := fun _ : Wn₁.1 ⟶ U => (1 : ℂ)) (a := g) (c := (1 : ℂ))
        exact (congrArg (Finsupp.linearCombination ℂ _) h1).trans (h2.trans h3.symm) }
noncomputable def foStMem {Y : TopCat.{0}} (U : Opens Y) {x : Y} (hx : x ∈ U) :
    (stalkAt x).obj (freeOpen U) ≅ cOne := by
  let tsh : TopCat.Presheaf.stalk (freeOpenPsh U) x ≅ (stalkAt x).obj (freeOpen U) :=
    @asIso _ _ _ _ _
      (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CMod (freeOpenPsh U))
  let coc := freeOpenStalkCocone U x
  let e : TopCat.Presheaf.stalk (freeOpenPsh U) x ≅ cOne :=
    { hom := colimit.desc _ coc
      inv := ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ (Finsupp.single (𝟙 U) (1 : ℂ))) ≫
        TopCat.Presheaf.germ (freeOpenPsh U) U x hx
      hom_inv_id := by
        apply TopCat.Presheaf.stalk_hom_ext; intro W hxW
        apply ModuleCat.hom_ext; apply Finsupp.lhom_ext'; intro (g : W ⟶ U)
        apply LinearMap.ext_ring
        have hWU : W ≤ U := leOfHom g
        have hg : g = homOfLE hWU := Subsingleton.elim g (homOfLE hWU)
        subst hg
        have h1 : (colimit.desc _ coc)
            (TopCat.Presheaf.germ (freeOpenPsh U) W x hxW
              (Finsupp.single (homOfLE hWU) (1 : ℂ))) = (1 : ℂ) := by
          let wo : (OpenNhds x)ᵒᵖ := op ⟨W, hxW⟩
          exact (ConcreteCategory.congr_hom (colimit.ι_desc coc wo)
            (Finsupp.single (homOfLE hWU) (1 : ℂ))).trans
            ((Finsupp.linearCombination_single (R := ℂ) (v := fun _ : W ⟶ U => (1 : ℂ))
              (a := homOfLE hWU) (c := (1 : ℂ))).trans (one_smul ℂ (1 : ℂ)))
        let dhom : TopCat.Presheaf.stalk (freeOpenPsh U) x ⟶ cOne := colimit.desc _ coc
        have h1' : (dhom (TopCat.Presheaf.germ (freeOpenPsh U) W x hxW
            (Finsupp.single (homOfLE hWU) (1 : ℂ))) : ℂ) = (1 : ℂ) := h1
        change TopCat.Presheaf.germ (freeOpenPsh U) U x hx
            ((dhom (TopCat.Presheaf.germ (freeOpenPsh U) W x hxW
              (Finsupp.single (homOfLE hWU) (1 : ℂ))) : ℂ) • Finsupp.single (𝟙 U) (1 : ℂ)) =
          TopCat.Presheaf.germ (freeOpenPsh U) W x hxW (Finsupp.single (homOfLE hWU) (1 : ℂ))
        refine (congrArg (fun c : ℂ => TopCat.Presheaf.germ (freeOpenPsh U) U x hx
          (c • Finsupp.single (𝟙 U) (1 : ℂ))) h1').trans ?_
        refine (congrArg (TopCat.Presheaf.germ (freeOpenPsh U) U x hx)
          (one_smul ℂ (Finsupp.single (𝟙 U) (1 : ℂ)))).trans <|
          (TopCat.Presheaf.germ_res_apply (freeOpenPsh U) (homOfLE hWU) x hxW
            (Finsupp.single (𝟙 U) (1 : ℂ))).symm.trans
          (congrArg (TopCat.Presheaf.germ (freeOpenPsh U) W x hxW) ?_)
        exact (Finsupp.mapDomain_single (f := fun t : U ⟶ U => homOfLE hWU ≫ t)).trans
          (congrArg (fun t => Finsupp.single t (1 : ℂ)) (Category.comp_id (homOfLE hWU)))
      inv_hom_id := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
        let uo : (OpenNhds x)ᵒᵖ := op ⟨U, hx⟩
        have hd : TopCat.Presheaf.germ (freeOpenPsh U) U x hx ≫ colimit.desc _ coc =
            coc.ι.app uo := colimit.ι_desc coc uo
        refine (ConcreteCategory.congr_hom
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hd)) c).trans ?_
        change Finsupp.linearCombination ℂ (fun _ : U ⟶ U => (1 : ℂ))
          (c • Finsupp.single (𝟙 U) (1 : ℂ)) = c
        exact (congrArg (Finsupp.linearCombination ℂ (fun _ : U ⟶ U => (1 : ℂ))) (Finsupp.smul_single c (𝟙 U) (1 : ℂ))).trans ((Finsupp.linearCombination_single _ _ _).trans (by simp)) }
  exact tsh.symm ≪≫ e
lemma freeOpenStalk_isZero_of_notMem {Y : TopCat.{0}} (U : Opens Y) {x : Y} (hx : x ∉ U) :
    IsZero ((stalkAt x).obj (freeOpen U)) := by
  let tsh : TopCat.Presheaf.stalk (freeOpenPsh U) x ≅ (stalkAt x).obj (freeOpen U) :=
    @asIso _ _ _ _ _
      (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CMod (freeOpenPsh U))
  refine IsZero.of_iso ?_ tsh.symm
  rw [IsZero.iff_id_eq_zero]
  apply TopCat.Presheaf.stalk_hom_ext
  intro W hxW
  apply ModuleCat.hom_ext; apply Finsupp.lhom_ext'; intro g
  exact False.elim (hx (g.le hxW))
lemma freeOpenStalk_map {Y : TopCat.{0}} {U V : Opens Y} (h : U ≤ V) {x : Y} (hx : x ∈ U) :
    (foStMem U hx).inv ≫ (stalkAt x).map (freeOpenMap h) ≫
      (foStMem V (h hx)).hom = 𝟙 cOne := by
  have hsh := CategoryTheory.toSheafify_naturality (Opens.grothendieckTopology Y)
    (Functor.whiskerRight (yoneda.map (homOfLE h)) (ModuleCat.free ℂ))
  have hmap : (TopCat.Presheaf.stalkFunctor CMod x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (freeOpenPsh U)) ≫
      (stalkAt x).map (freeOpenMap h) =
      (TopCat.Presheaf.stalkFunctor CMod x).map
        (Functor.whiskerRight (yoneda.map (homOfLE h)) (ModuleCat.free ℂ)) ≫
      (TopCat.Presheaf.stalkFunctor CMod x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (freeOpenPsh V)) :=
    ((TopCat.Presheaf.stalkFunctor CMod x).map_comp _ _).symm.trans
      ((congrArg ((TopCat.Presheaf.stalkFunctor CMod x).map) hsh.symm).trans
        ((TopCat.Presheaf.stalkFunctor CMod x).map_comp _ _))
  let sf := TopCat.Presheaf.stalkFunctor CMod x
  let tU := CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (freeOpenPsh U)
  let tV := CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (freeOpenPsh V)
  let tshV : TopCat.Presheaf.stalk (freeOpenPsh V) x ≅ (stalkAt x).obj (freeOpen V) :=
    @asIso _ _ _ _ _ (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CMod (freeOpenPsh V))
  let wr := Functor.whiskerRight (yoneda.map (homOfLE h)) (ModuleCat.free ℂ)
  let cocV := freeOpenStalkCocone V x
  let dv : TopCat.Presheaf.stalk (freeOpenPsh V) x ⟶ cOne := colimit.desc _ cocV
  have hcan : sf.map tV ≫ tshV.inv = 𝟙 _ := tshV.hom_inv_id
  have h1 : sf.map tU ≫ (stalkAt x).map (freeOpenMap h) ≫ (tshV.inv ≫ dv) = sf.map wr ≫ dv :=
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hmap).trans <|
      (Category.assoc _ _ _).trans <| congrArg (sf.map wr ≫ ·) <|
      (Category.assoc _ _ dv).symm.trans ((congrArg (· ≫ dv) hcan).trans (Category.id_comp dv))
  have h2 : TopCat.Presheaf.germ (freeOpenPsh U) U x hx ≫ sf.map wr ≫ dv =
      wr.app (op U) ≫ cocV.ι.app (op (⟨U, hx⟩ : OpenNhds x)) :=
    (TopCat.Presheaf.stalkFunctor_map_germ_assoc U x hx wr dv).trans
      (congrArg (wr.app (op U) ≫ ·) (colimit.ι_desc cocV (op (⟨U, hx⟩ : OpenNhds x))))
  let sp := ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ (Finsupp.single (𝟙 U) (1 : ℂ)))
  have htot : (foStMem U hx).inv ≫ (stalkAt x).map (freeOpenMap h) ≫
      (foStMem V (h hx)).hom =
      sp ≫ wr.app (op U) ≫ cocV.ι.app (op (⟨U, hx⟩ : OpenNhds x)) :=
    (Category.assoc sp _ _).trans <| congrArg (sp ≫ ·) <|
      (Category.assoc (TopCat.Presheaf.germ (freeOpenPsh U) U x hx) _ _).trans <|
      (congrArg (TopCat.Presheaf.germ (freeOpenPsh U) U x hx ≫ ·) h1).trans h2
  refine htot.trans (ModuleCat.hom_ext (LinearMap.ext fun c => ?_))
  let fh : (U ⟶ U) → (U ⟶ V) := fun t => t ≫ homOfLE h
  change Finsupp.linearCombination ℂ (fun _ : U ⟶ V => (1 : ℂ))
    (Finsupp.mapDomain fh (c • Finsupp.single (𝟙 U) (1 : ℂ))) = c
  have h1 : Finsupp.mapDomain fh (c • Finsupp.single (𝟙 U) (1 : ℂ)) =
      Finsupp.single (fh (𝟙 U)) c := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]; exact Finsupp.mapDomain_single
  exact (congrArg (Finsupp.linearCombination ℂ _) h1).trans
    ((Finsupp.linearCombination_single _ _ _).trans (mul_one c))
lemma freeOpenStalk_map_eq {Y : TopCat.{0}} {U V : Opens Y} (h : U ≤ V) {x : Y} (hx : x ∈ U) :
    (stalkAt x).map (freeOpenMap h) =
      (foStMem U hx).hom ≫ (foStMem V (h hx)).inv := by
  rw [← cancel_epi (foStMem U hx).inv,
    ← cancel_mono (foStMem V (h hx)).hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  exact freeOpenStalk_map h hx
lemma freeOpenMap_mono {Y : TopCat.{0}} {U V : Opens Y} (h : U ≤ V) :
    Mono (freeOpenMap h) := by
  apply mono_of_stalk_mono
  intro x
  by_cases hx : x ∈ U
  · rw [freeOpenStalk_map_eq h hx]
    infer_instance
  · have hz := freeOpenStalk_isZero_of_notMem U hx
    exact ⟨fun u v _ => hz.eq_of_tgt u v⟩
lemma injective_flasque {Y : TopCat.{0}} (E : CSheaf Y) [Injective E]
    {U V : Opens Y} (h : U ≤ V) (s : E.obj.obj (op U)) :
    ∃ t : E.obj.obj (op V), E.obj.map (homOfLE h).op t = s := by
  have := freeOpenMap_mono h
  let f : freeOpen U ⟶ E := (foEquiv U E).symm s
  let g : freeOpen V ⟶ E := Injective.factorThru f (freeOpenMap h)
  refine ⟨foEquiv V E g, ?_⟩
  rw [← freeOpenHomEquiv_precomp h E g, Injective.comp_factorThru]
  exact (foEquiv U E).apply_symm_apply s
noncomputable def foTopTo (Y : TopCat.{0}) : freeOpen (⊤ : Opens Y) ⟶ constC Y :=
  (foEquiv ⊤ (constC Y)).symm
    ((cIsoLC Y cOne).inv.hom.app (op ⊤) (lcCt ⊤ (1 : ℂ)))
noncomputable def foTopIso (Y : TopCat.{0}) : freeOpen (⊤ : Opens Y) ≅ constC Y := by
  have : IsIso (foTopTo Y) := by
    apply isIso_of_stalk_isIso
    intro x
    let e₁ := foStMem (⊤ : Opens Y) (show x ∈ (⊤ : Opens Y) from trivial)
    let e₂ := (stalkAt x).mapIso (cIsoLC Y cOne) ≪≫ lcStIso Y cOne x
    suffices h : e₁.inv ≫ (stalkAt x).map (foTopTo Y) ≫ e₂.hom = 𝟙 cOne by
      have : IsIso (e₁.inv ≫ (stalkAt x).map (foTopTo Y) ≫ e₂.hom) := by
        rw [h]; infer_instance
      have : IsIso ((stalkAt x).map (foTopTo Y) ≫ e₂.hom) :=
        IsIso.of_isIso_comp_left e₁.inv _
      exact IsIso.of_isIso_comp_right _ e₂.hom
    let adj := sheafificationAdjunction (Opens.grothendieckTopology Y) CMod
    let α := adj.homEquiv (freeOpenPsh ⊤) (constC Y) (foTopTo Y)
    have hα : α = CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (freeOpenPsh ⊤) ≫
        (foTopTo Y).hom := rfl
    have hev : α.app (op ⊤) (ModuleCat.freeMk (𝟙 ⊤)) =
        (cIsoLC Y cOne).inv.hom.app (op ⊤) (lcCt ⊤ (1 : ℂ)) :=
      (foEquiv ⊤ (constC Y)).apply_symm_apply _
    have hcomp : (TopCat.Presheaf.stalkFunctor CMod x).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (freeOpenPsh ⊤)) ≫
        (stalkAt x).map (foTopTo Y) =
        (TopCat.Presheaf.stalkFunctor CMod x).map α :=
      ((TopCat.Presheaf.stalkFunctor CMod x).map_comp _ _).symm
    have hlhs : e₁.inv ≫ (stalkAt x).map (foTopTo Y) ≫ e₂.hom =
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ (Finsupp.single (𝟙 (⊤ : Opens Y)) (1 : ℂ))) ≫
          α.app (op ⊤) ≫ TopCat.Presheaf.germ (constC Y).obj ⊤ x trivial ≫ e₂.hom := by
      let sf := TopCat.Presheaf.stalkFunctor CMod x
      let ts := CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (freeOpenPsh ⊤)
      let tsh : TopCat.Presheaf.stalk (freeOpenPsh ⊤) x ≅ (stalkAt x).obj (freeOpen ⊤) :=
        @asIso _ _ _ _ _ (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CMod _)
      have hth : tsh.hom = sf.map ts := rfl
      have h1 : tsh.hom ≫ (stalkAt x).map (foTopTo Y) ≫ e₂.hom =
          sf.map α ≫ e₂.hom :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e₂.hom) hcomp)
      change (ModuleCat.ofHom _ ≫ TopCat.Presheaf.germ (freeOpenPsh ⊤) ⊤ x trivial ≫ tsh.hom) ≫
        (stalkAt x).map (foTopTo Y) ≫ e₂.hom = _
      exact (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
        (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h1).trans <|
        TopCat.Presheaf.stalkFunctor_map_germ_assoc ⊤ x trivial α e₂.hom
    rw [hlhs]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
    have hsm : (ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _
          (Finsupp.single (𝟙 (⊤ : Opens Y)) (1 : ℂ))) ≫
        α.app (op ⊤) ≫ TopCat.Presheaf.germ (constC Y).obj ⊤ x trivial ≫ e₂.hom) c =
        c • e₂.hom (TopCat.Presheaf.germ (constC Y).obj ⊤ x trivial
          ((cIsoLC Y cOne).inv.hom.app (op ⊤) (lcCt ⊤ (1 : ℂ)))) := by
      let s₀ := (cIsoLC Y cOne).inv.hom.app (op ⊤) (lcCt ⊤ (1 : ℂ))
      have ha : α.app (op ⊤) (c • Finsupp.single (𝟙 (⊤ : Opens Y)) (1 : ℂ)) = c • s₀ :=
        ((α.app (op ⊤)).hom.map_smul c _).trans (congrArg (c • ·) hev)
      have hb : TopCat.Presheaf.germ (constC Y).obj ⊤ x trivial (c • s₀) =
          c • TopCat.Presheaf.germ (constC Y).obj ⊤ x trivial s₀ :=
        (TopCat.Presheaf.germ (constC Y).obj ⊤ x trivial).hom.map_smul c s₀
      exact (congrArg (fun t => e₂.hom (TopCat.Presheaf.germ (constC Y).obj ⊤ x trivial t)) ha).trans
        ((congrArg e₂.hom hb).trans (e₂.hom.hom.map_smul c _))
    refine hsm.trans ?_
    have hg := TopCat.Presheaf.stalkFunctor_map_germ_apply (⊤ : Opens Y) x trivial
      (cIsoLC Y cOne).hom.hom
      ((cIsoLC Y cOne).inv.hom.app (op ⊤) (lcCt ⊤ (1 : ℂ)))
    dsimp [stalkAt]
    have hcancel : ((cIsoLC Y cOne).hom.hom.app (op ⊤))
        (((cIsoLC Y cOne).inv.hom.app (op ⊤)) (lcCt ⊤ (1 : ℂ))) =
        lcCt ⊤ (1 : ℂ) :=
      ConcreteCategory.congr_hom
        (congrArg (fun t => t.hom.app (op ⊤)) (cIsoLC Y cOne).inv_hom_id)
        (lcCt ⊤ (1 : ℂ))
    exact (congrArg (fun t => c • (lcStIso Y cOne x).hom t)
      (hg.trans (congrArg _ hcancel))).trans (by
        have h1 : (lcStIso Y cOne x).hom
            (TopCat.Presheaf.germ (lcSh Y cOne).obj ⊤ x trivial
              (lcCt ⊤ (1 : ℂ))) = (1 : ℂ) :=
          ConcreteCategory.congr_hom (lcStIso Y cOne x).inv_hom_id (1 : ℂ)
        exact (congrArg (c • ·) h1).trans (mul_one c))
  exact asIso (foTopTo Y)
lemma moduleCat_shortExact_mk {A B D : CMod} (f : A ⟶ B) (g : B ⟶ D) (hfg : f ≫ g = 0)
    (hinj : Function.Injective f) (hsurj : Function.Surjective g)
    (hex : ∀ b : B, g b = 0 → ∃ a : A, f a = b) :
    (ShortComplex.mk f g hfg).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective f).mpr hinj
  epi_g := (ModuleCat.epi_iff_surjective g).mpr hsurj
  exact := (ShortComplex.moduleCat_exact_iff _).mpr hex
lemma abMvBase {C : Type*} [Category* C] [Abelian C] (M : C) :
    (ShortComplex.mk (biprod.lift (𝟙 M) (-𝟙 M)) (biprod.desc (𝟙 M) (𝟙 M))
      (by simp)).ShortExact where
  mono_f := ⟨fun _ _ h => by simpa using congrArg (· ≫ biprod.fst) h⟩
  epi_g := ⟨fun _ _ h => by simpa using congrArg (biprod.inl ≫ ·) h⟩
  exact := (ShortComplex.mk _ _ _).exact_of_f_is_kernel
    (KernelFork.IsLimit.ofι _ _ (fun k _ => k ≫ biprod.fst)
      (fun k hk => by
        apply biprod.hom_ext
        · simp
        · have h := (congrArg (k ≫ ·)
            (show biprod.desc (𝟙 M) (𝟙 M) = biprod.fst + biprod.snd by
              apply biprod.hom_ext' <;> simp)).symm.trans hk
          rw [Preadditive.comp_add] at h
          simp [(eq_neg_of_add_eq_zero_right h).symm])
      (fun _ _ _ hm => by simpa using congrArg (· ≫ biprod.fst) hm))
lemma abMvStalk {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesBinaryBiproducts F] {A₀ A₁ A₂ A₃ : C} {M : D}
    (i₁ : A₀ ⟶ A₁) (i₂ : A₀ ⟶ A₂) (j₁ : A₁ ⟶ A₃) (j₂ : A₂ ⟶ A₃)
    (hij : i₁ ≫ j₁ = i₂ ≫ j₂) (p q : Prop)
    (h11 : p → q → ∃ (e₀ : F.obj A₀ ≅ M) (e₁ : F.obj A₁ ≅ M)
      (e₂ : F.obj A₂ ≅ M) (e₃ : F.obj A₃ ≅ M),
      F.map i₁ = e₀.hom ≫ e₁.inv ∧ F.map i₂ = e₀.hom ≫ e₂.inv ∧
      F.map j₁ = e₁.hom ≫ e₃.inv ∧ F.map j₂ = e₂.hom ≫ e₃.inv)
    (h10 : p → ¬q → IsZero (F.obj A₀) ∧ IsZero (F.obj A₂) ∧ IsIso (F.map j₁))
    (h01 : ¬p → q → IsZero (F.obj A₀) ∧ IsZero (F.obj A₁) ∧ IsIso (F.map j₂))
    (h00 : ¬p → ¬q →
      IsZero (F.obj A₀) ∧ IsZero (F.obj A₁) ∧ IsZero (F.obj A₂) ∧ IsZero (F.obj A₃)) :
    ((ShortComplex.mk (biprod.lift i₁ (-i₂)) (biprod.desc j₁ j₂)
      (by rw [biprod.lift_desc, Preadditive.neg_comp, hij, add_neg_cancel])).map F).ShortExact := by
  let S := ShortComplex.mk (biprod.lift i₁ (-i₂)) (biprod.desc j₁ j₂)
    (by rw [biprod.lift_desc, Preadditive.neg_comp, hij, add_neg_cancel])
  let mb := F.mapBiprod A₁ A₂
  have hgt : F.map S.g = F.map biprod.fst ≫ F.map j₁ + F.map biprod.snd ≫ F.map j₂ := by
    rw [← F.map_comp, ← F.map_comp, ← F.map_add]
    exact congrArg F.map (by apply biprod.hom_ext' <;> simp [S])
  have hseZ : ∀ (T : ShortComplex D), IsZero T.X₁ → IsIso T.g → T.ShortExact :=
    fun T hT _ =>
      { mono_f := ⟨fun _ _ _ => hT.eq_of_tgt _ _⟩
        epi_g := inferInstance
        exact := T.exact_of_f_is_kernel (KernelFork.IsLimit.ofι _ _ (fun _ _ => 0)
          (fun _ hk => zero_comp.trans ((cancel_mono T.g).mp (zero_comp.trans hk.symm)))
          (fun _ _ _ _ => hT.eq_of_tgt _ _)) }
  by_cases hp : p <;> by_cases hq : q
  · obtain ⟨e₀, e₁, e₂, e₃, hi₁, hi₂, hj₁, hj₂⟩ := h11 hp hq
    let em : F.obj (A₁ ⊞ A₂) ≅ M ⊞ M := mb ≪≫ biprod.mapIso e₁ e₂
    refine ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk e₀.symm em.symm e₃.symm ?_ ?_) (abMvBase M)
    · show e₀.inv ≫ F.map S.f = biprod.lift (𝟙 M) (-𝟙 M) ≫ em.inv
      rw [← cancel_mono em.hom, Category.assoc, Category.assoc, em.inv_hom_id, Category.comp_id]
      apply biprod.hom_ext
      · simp only [S, em, mb, Iso.trans_hom, biprod.mapIso_hom, Functor.mapBiprod_hom,
          Category.assoc, biprod.map_fst, biprod.lift_fst_assoc, ← F.map_comp_assoc,
          biprod.lift_fst, hi₁, Iso.inv_hom_id, Category.comp_id]
      · simp only [S, em, mb, Iso.trans_hom, biprod.mapIso_hom, Functor.mapBiprod_hom,
          Category.assoc, biprod.map_snd, biprod.lift_snd_assoc, ← F.map_comp_assoc,
          biprod.lift_snd, F.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, hi₂,
          Iso.inv_hom_id, Category.comp_id]
    · show em.inv ≫ F.map S.g = biprod.desc (𝟙 M) (𝟙 M) ≫ e₃.inv
      rw [← cancel_epi em.hom, ← Category.assoc, em.hom_inv_id, Category.id_comp,
        ← cancel_epi mb.inv]
      have hmb : mb.inv ≫ em.hom ≫ biprod.desc (𝟙 M) (𝟙 M) ≫ e₃.inv =
          biprod.map e₁.hom e₂.hom ≫ biprod.desc (𝟙 M) (𝟙 M) ≫ e₃.inv := by
        dsimp only [em, Iso.trans_hom]
        rw [Category.assoc, mb.inv_hom_id_assoc, biprod.mapIso_hom]
      rw [hmb]
      apply biprod.hom_ext' <;>
        simp only [S, mb, Functor.mapBiprod_inv, biprod.inl_map_assoc,
          biprod.inr_map_assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
          biprod.inl_desc, biprod.inr_desc, ← F.map_comp, hj₁, hj₂, Category.id_comp]
  · obtain ⟨hz0, hz2, _⟩ := h10 hp hq
    have : IsIso (biprod.fst : F.obj A₁ ⊞ F.obj A₂ ⟶ F.obj A₁) :=
      ⟨biprod.inl, by apply biprod.hom_ext <;> simp [hz2.eq_of_tgt _ (0 : _ ⟶ F.obj A₂)], by simp⟩
    have : IsIso (F.map (biprod.fst : A₁ ⊞ A₂ ⟶ A₁)) := by
      rw [show F.map (biprod.fst : A₁ ⊞ A₂ ⟶ A₁) = mb.hom ≫ biprod.fst from
        (biprod.lift_fst _ _).symm]; infer_instance
    have : IsIso (S.map F).g := by
      change IsIso (F.map S.g)
      rw [hgt, hz2.eq_of_tgt (F.map biprod.snd) 0, zero_comp, add_zero]; infer_instance
    exact hseZ (S.map F) hz0 inferInstance
  · obtain ⟨hz0, hz1, _⟩ := h01 hp hq
    have : IsIso (biprod.snd : F.obj A₁ ⊞ F.obj A₂ ⟶ F.obj A₂) :=
      ⟨biprod.inr, by apply biprod.hom_ext <;> simp [hz1.eq_of_tgt _ (0 : _ ⟶ F.obj A₁)], by simp⟩
    have : IsIso (F.map (biprod.snd : A₁ ⊞ A₂ ⟶ A₂)) := by
      rw [show F.map (biprod.snd : A₁ ⊞ A₂ ⟶ A₂) = mb.hom ≫ biprod.snd from
        (biprod.lift_snd _ _).symm]; infer_instance
    have : IsIso (S.map F).g := by
      change IsIso (F.map S.g)
      rw [hgt, hz1.eq_of_tgt (F.map biprod.fst) 0, zero_comp, zero_add]; infer_instance
    exact hseZ (S.map F) hz0 inferInstance
  · obtain ⟨hz0, hz1, hz2, hz3⟩ := h00 hp hq
    have hzM : IsZero (F.obj (A₁ ⊞ A₂)) := IsZero.of_iso
      ((IsZero.iff_id_eq_zero _).mpr (by
        apply biprod.hom_ext
        · exact hz1.eq_of_tgt _ _
        · exact hz2.eq_of_tgt _ _)) mb
    exact { mono_f := ⟨fun _ _ _ => hz0.eq_of_tgt _ _⟩
            epi_g := ⟨fun _ _ _ => hz3.eq_of_src _ _⟩
            exact := ShortComplex.exact_of_isZero_X₂ _ hzM }
lemma mayerVietoris_freeOpen_shortExact {Y : TopCat.{0}} (U V : Opens Y) :
    (ShortComplex.mk
      (biprod.lift (freeOpenMap (inf_le_left : U ⊓ V ≤ U))
        (-freeOpenMap (inf_le_right : U ⊓ V ≤ V)))
      (biprod.desc (freeOpenMap (le_sup_left : U ≤ U ⊔ V))
        (freeOpenMap (le_sup_right : V ≤ U ⊔ V)))
      (by
        simp only [biprod.lift_desc, Preadditive.neg_comp, freeOpenMap_comp, add_neg_cancel])).ShortExact
    := by
  apply shortExact_of_stalk; intro x
  have : PreservesBinaryBiproducts (stalkAt (Y := Y) x) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts (stalkAt x)
  have : (stalkAt (Y := Y) x).Additive :=
    Functor.additive_of_preservesBinaryBiproducts (stalkAt x)
  exact abMvStalk (stalkAt x)
    (freeOpenMap (inf_le_left : U ⊓ V ≤ U)) (freeOpenMap (inf_le_right : U ⊓ V ≤ V))
    (freeOpenMap (le_sup_left : U ≤ U ⊔ V)) (freeOpenMap (le_sup_right : V ≤ U ⊔ V))
    ((freeOpenMap_comp _ _).trans (freeOpenMap_comp _ _).symm) (x ∈ U) (x ∈ V)
    (fun hxU hxV =>
      ⟨foStMem (U ⊓ V) ⟨hxU, hxV⟩, foStMem U hxU, foStMem V hxV, foStMem (U ⊔ V) (Or.inl hxU),
        freeOpenStalk_map_eq inf_le_left ⟨hxU, hxV⟩,
        freeOpenStalk_map_eq inf_le_right ⟨hxU, hxV⟩,
        freeOpenStalk_map_eq le_sup_left hxU,
        freeOpenStalk_map_eq le_sup_right hxV⟩)
    (fun hxU hxV => ⟨freeOpenStalk_isZero_of_notMem (U ⊓ V) (fun h => hxV h.2),
      freeOpenStalk_isZero_of_notMem V hxV,
      by rw [freeOpenStalk_map_eq le_sup_left hxU]; infer_instance⟩)
    (fun hxU hxV => ⟨freeOpenStalk_isZero_of_notMem (U ⊓ V) (fun h => hxU h.1),
      freeOpenStalk_isZero_of_notMem U hxU,
      by rw [freeOpenStalk_map_eq le_sup_right hxV]; infer_instance⟩)
    (fun hxU hxV => ⟨freeOpenStalk_isZero_of_notMem (U ⊓ V) (fun h => hxU h.1),
      freeOpenStalk_isZero_of_notMem U hxU,
      freeOpenStalk_isZero_of_notMem V hxV,
      freeOpenStalk_isZero_of_notMem (U ⊔ V) (fun h => h.elim hxU hxV)⟩)
lemma hom_injective_shortExact {Y : TopCat.{0}} {S : ShortComplex (CSheaf Y)}
    (hS : S.ShortExact) (E : CSheaf Y) [Injective E] :
    (ShortComplex.mk
      (ModuleCat.ofHom (R := ℂ) (X := S.X₃ ⟶ E) (Y := S.X₂ ⟶ E)
        { toFun := fun φ => S.g ≫ φ
          map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
          map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ })
      (ModuleCat.ofHom (R := ℂ) (X := S.X₂ ⟶ E) (Y := S.X₁ ⟶ E)
        { toFun := fun φ => S.f ≫ φ
          map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
          map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ })
      (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
        change S.f ≫ S.g ≫ φ = 0
        rw [← Category.assoc, S.zero, zero_comp])).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  exact moduleCat_shortExact_mk _ _ _
    (fun _ _ huv => (cancel_epi S.g).mp huv)
    (fun w => ⟨Injective.factorThru w S.f, Injective.comp_factorThru w S.f⟩)
    (fun u hu => ⟨hS.exact.descToInjective u hu, hS.exact.comp_descToInjective u hu⟩)
lemma sections_mayerVietoris_shortExact {Y : TopCat.{0}} (E : CSheaf Y) [Injective E]
    (U V : Opens Y) :
    (ShortComplex.mk
      (biprod.lift (E.obj.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
        (E.obj.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op))
      (biprod.desc (E.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
        (-E.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op))
      (by
        simp only [biprod.lift_desc, Preadditive.comp_neg, ← Functor.map_comp, ← op_comp]
        exact add_neg_cancel _)).ShortExact := by
  have h := hom_injective_shortExact (mayerVietoris_freeOpen_shortExact U V) E
  let bp := ModuleCat.biprodIsoProd (E.obj.obj (op U)) (E.obj.obj (op V))
  let e₁ : ModuleCat.of ℂ (freeOpen (U ⊔ V) ⟶ E) ≅ E.obj.obj (op (U ⊔ V)) :=
    (foEquiv (U ⊔ V) E).toModuleIso
  let e₂p : (freeOpen U ⊞ freeOpen V ⟶ E) ≃ₗ[ℂ]
      ((E.obj.obj (op U) : Type) × (E.obj.obj (op V) : Type)) :=
    { toFun := fun φ =>
        (foEquiv U E (biprod.inl ≫ φ), foEquiv V E (biprod.inr ≫ φ))
      invFun := fun p =>
        biprod.desc ((foEquiv U E).symm p.1) ((foEquiv V E).symm p.2)
      left_inv := fun φ => by apply biprod.hom_ext' <;> simp
      right_inv := fun ⟨a, b⟩ => by simp
      map_add' := fun _ _ => by ext <;> simp [Preadditive.comp_add]
      map_smul' := fun _ _ => by ext <;> simp [Linear.comp_smul] }
  let e₂ : ModuleCat.of ℂ (freeOpen U ⊞ freeOpen V ⟶ E) ≅
      E.obj.obj (op U) ⊞ E.obj.obj (op V) :=
    e₂p.toModuleIso ≪≫ bp.symm
  let e₃ : ModuleCat.of ℂ (freeOpen (U ⊓ V) ⟶ E) ≅ E.obj.obj (op (U ⊓ V)) :=
    (foEquiv (U ⊓ V) E).toModuleIso
  have hcomm1 : e₁.hom ≫
      biprod.lift (E.obj.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
        (E.obj.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op) =
      ModuleCat.ofHom (R := ℂ)
        { toFun := fun φ : freeOpen (U ⊔ V) ⟶ E =>
            biprod.desc (freeOpenMap (le_sup_left : U ≤ U ⊔ V))
              (freeOpenMap (le_sup_right : V ≤ U ⊔ V)) ≫ φ
          map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
          map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ } ≫ e₂.hom := by
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.assoc]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
      have hr : (e₂.hom ≫ biprod.fst)
          (biprod.desc (freeOpenMap (le_sup_left : U ≤ U ⊔ V))
            (freeOpenMap (le_sup_right : V ≤ U ⊔ V)) ≫ φ) =
          foEquiv U E (biprod.inl ≫ biprod.desc (freeOpenMap le_sup_left)
            (freeOpenMap le_sup_right) ≫ φ) :=
        ConcreteCategory.congr_hom (ModuleCat.biprodIsoProd_inv_comp_fst (E.obj.obj (op U)) (E.obj.obj (op V))) _
      exact (freeOpenHomEquiv_precomp (le_sup_left : U ≤ U ⊔ V) E φ).symm.trans
        ((congrArg (foEquiv U E) (biprod.inl_desc_assoc _ _ φ).symm).trans hr.symm)
    · rw [Category.assoc, biprod.lift_snd, Category.assoc]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
      have hr : (e₂.hom ≫ biprod.snd)
          (biprod.desc (freeOpenMap (le_sup_left : U ≤ U ⊔ V))
            (freeOpenMap (le_sup_right : V ≤ U ⊔ V)) ≫ φ) =
          foEquiv V E (biprod.inr ≫ biprod.desc (freeOpenMap le_sup_left)
            (freeOpenMap le_sup_right) ≫ φ) :=
        ConcreteCategory.congr_hom (ModuleCat.biprodIsoProd_inv_comp_snd (E.obj.obj (op U)) (E.obj.obj (op V))) _
      exact (freeOpenHomEquiv_precomp (le_sup_right : V ≤ U ⊔ V) E φ).symm.trans
        ((congrArg (foEquiv V E) (biprod.inr_desc_assoc _ _ φ).symm).trans hr.symm)
  have hcomm2 : e₂.hom ≫
      biprod.desc (E.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
        (-E.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) =
      ModuleCat.ofHom (R := ℂ)
        { toFun := fun φ : freeOpen U ⊞ freeOpen V ⟶ E =>
            biprod.lift (freeOpenMap (inf_le_left : U ⊓ V ≤ U))
              (-freeOpenMap (inf_le_right : U ⊓ V ≤ V)) ≫ φ
          map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
          map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ } ≫ e₃.hom := by
    have hdesc : bp.inv ≫ biprod.desc (E.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
        (-E.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) =
        (bp.inv ≫ biprod.fst) ≫ E.obj.map (homOfLE inf_le_left).op +
        (bp.inv ≫ biprod.snd) ≫ (-E.obj.map (homOfLE inf_le_right).op) := by
      have ht : biprod.desc (E.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
          (-E.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) =
          biprod.fst ≫ E.obj.map (homOfLE inf_le_left).op +
          biprod.snd ≫ (-E.obj.map (homOfLE inf_le_right).op) := by
        apply biprod.hom_ext' <;> simp
      rw [ht, Preadditive.comp_add, Category.assoc, Category.assoc]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
    have hl : (e₂.hom ≫ biprod.desc (E.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
        (-E.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op)) φ =
        E.obj.map (homOfLE inf_le_left).op (foEquiv U E (biprod.inl ≫ φ)) +
        (-E.obj.map (homOfLE inf_le_right).op (foEquiv V E (biprod.inr ≫ φ))) := by
      change (bp.inv ≫ biprod.desc _ _) (e₂p φ) = _
      rw [hdesc]
      change E.obj.map (homOfLE inf_le_left).op ((bp.inv ≫ biprod.fst) (e₂p φ)) +
        (-E.obj.map (homOfLE inf_le_right).op) ((bp.inv ≫ biprod.snd) (e₂p φ)) = _
      have h1 : (bp.inv ≫ biprod.fst) (e₂p φ) = (e₂p φ).1 :=
        ConcreteCategory.congr_hom
          (ModuleCat.biprodIsoProd_inv_comp_fst (E.obj.obj (op U)) (E.obj.obj (op V))) (e₂p φ)
      have h2 : (bp.inv ≫ biprod.snd) (e₂p φ) = (e₂p φ).2 :=
        ConcreteCategory.congr_hom
          (ModuleCat.biprodIsoProd_inv_comp_snd (E.obj.obj (op U)) (E.obj.obj (op V))) (e₂p φ)
      rw [h1, h2]; rfl
    have hφ : φ = biprod.desc (biprod.inl ≫ φ) (biprod.inr ≫ φ) := by
      apply biprod.hom_ext' <;> simp
    have hr : foEquiv (U ⊓ V) E
        (biprod.lift (freeOpenMap (inf_le_left : U ⊓ V ≤ U))
          (-freeOpenMap (inf_le_right : U ⊓ V ≤ V)) ≫ φ) =
        E.obj.map (homOfLE inf_le_left).op (foEquiv U E (biprod.inl ≫ φ)) +
        (-E.obj.map (homOfLE inf_le_right).op (foEquiv V E (biprod.inr ≫ φ))) := by
      have hlf : biprod.lift (freeOpenMap (inf_le_left : U ⊓ V ≤ U))
          (-freeOpenMap (inf_le_right : U ⊓ V ≤ V)) ≫ φ =
          freeOpenMap inf_le_left ≫ biprod.inl ≫ φ +
          (-freeOpenMap inf_le_right) ≫ biprod.inr ≫ φ := by
        exact (congrArg (biprod.lift (freeOpenMap (inf_le_left : U ⊓ V ≤ U)) (-freeOpenMap (inf_le_right : U ⊓ V ≤ V)) ≫ ·) hφ).trans biprod.lift_desc
      rw [hlf, Preadditive.neg_comp, map_add, map_neg,
        freeOpenHomEquiv_precomp, freeOpenHomEquiv_precomp]
    exact hl.trans hr.symm
  exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk e₁ e₂ e₃ hcomm1 hcomm2) h
noncomputable def secFunctor (Y : TopCat.{0}) (U : Opens Y) : CSheaf Y ⥤ CMod :=
  TopCat.Sheaf.forget CMod Y ⋙ (evaluation (Opens Y)ᵒᵖ CMod).obj (op U)
private noncomputable instance secFunctor_additive (Y : TopCat.{0}) (U : Opens Y) :
    (secFunctor Y U).Additive where
  map_add := rfl
noncomputable def resC {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    (U : Opens Y) : CochainComplex CMod ℕ :=
  ((secFunctor Y U).mapHomologicalComplex _).obj I.cocomplex
noncomputable def rcMap {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {U V : Opens Y} (h : U ≤ V) : resC I V ⟶ resC I U where
  f q := (I.cocomplex.X q).obj.map (homOfLE h).op
  comm' p q _ := (I.cocomplex.d p q).hom.naturality (homOfLE h).op
noncomputable def stdRes (Y : TopCat.{0}) : InjectiveResolution (constC Y) :=
  CategoryTheory.injectiveResolution (constC Y)
noncomputable def mkInjRes {C : Type*} [Category* C] [Abelian C] {A : C}
    (K : CochainComplex C ℕ) [∀ q, Injective (K.X q)]
    (ι₀ : A ⟶ K.X 0) [Mono ι₀] (hι : ι₀ ≫ K.d 0 1 = 0)
    (hex₀ : (ShortComplex.mk ι₀ (K.d 0 1) hι).Exact)
    (hex : ∀ q : ℕ, (K.sc' q (q + 1) (q + 2)).Exact) : InjectiveResolution A where
  cocomplex := K
  injective := inferInstance
  ι := (CochainComplex.fromSingle₀Equiv K A).symm ⟨ι₀, hι⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨hex₀, inferInstance⟩
        refine ShortComplex.isoMk (Iso.refl A) (Iso.refl (K.X 0)) (Iso.refl (K.X 1)) ?_ ?_
        · show 𝟙 A ≫ ι₀ = ((CochainComplex.fromSingle₀Equiv K A).symm ⟨ι₀, hι⟩).f 0 ≫ 𝟙 (K.X 0)
          simp
        · show 𝟙 (K.X 0) ≫ K.d 0 1 = K.d 0 1 ≫ 𝟙 (K.X 1); simp
      · rfl
      · rfl
      · exact K.shape 0 0 (by simp)
    | succ q =>
      rw [quasiIsoAt_iff_exactAt]
      · exact (K.exactAt_iff' q (q + 1) (q + 2) (by simp) (by simp)).mpr (hex q)
      · exact CochainComplex.exactAt_succ_single_obj _ _⟩
noncomputable def sheafH (Y : TopCat.{0}) (q : ℕ) : CMod :=
  (resC (stdRes Y) ⊤).homology q
noncomputable def abResHomIso {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (S : C ⥤ D) [S.Additive] {A : C} (I₁ I₂ : InjectiveResolution A) (q : ℕ) :
    (((S.mapHomologicalComplex _).obj I₁.cocomplex).homology q) ≅
      (((S.mapHomologicalComplex _).obj I₂.cocomplex).homology q) :=
  let F := S.mapHomologicalComplex (ComplexShape.up ℕ)
  let he := InjectiveResolution.homotopyEquiv I₁ I₂
  { hom := HomologicalComplex.homologyMap (F.map he.hom) q
    inv := HomologicalComplex.homologyMap (F.map he.inv) q
    hom_inv_id := (HomologicalComplex.homologyMap_comp _ _ q).symm.trans <|
      (congrArg (fun t => HomologicalComplex.homologyMap t q) (F.map_comp _ _).symm).trans <|
      ((S.mapHomotopy he.homotopyHomInvId).homologyMap_eq q).trans <|
      (congrArg (fun t => HomologicalComplex.homologyMap t q) (F.map_id _)).trans
        (HomologicalComplex.homologyMap_id _ q)
    inv_hom_id := (HomologicalComplex.homologyMap_comp _ _ q).symm.trans <|
      (congrArg (fun t => HomologicalComplex.homologyMap t q) (F.map_comp _ _).symm).trans <|
      ((S.mapHomotopy he.homotopyInvHomId).homologyMap_eq q).trans <|
      (congrArg (fun t => HomologicalComplex.homologyMap t q) (F.map_id _)).trans
        (HomologicalComplex.homologyMap_id _ q) }
noncomputable def resHomologyIso {Y : TopCat.{0}} (I₁ I₂ : InjectiveResolution (constC Y))
    (U : Opens Y) (q : ℕ) :
    (resC I₁ U).homology q ≅ (resC I₂ U).homology q :=
  have := secFunctor_additive Y U
  abResHomIso (secFunctor Y U) I₁ I₂ q
noncomputable def resIR {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    (U : Opens Y) : InjectiveResolution (constC (TopCat.of U)) :=
  let K : CochainComplex (CSheaf (TopCat.of U)) ℕ :=
    ((openRes U).mapHomologicalComplex _).obj I.cocomplex
  have hinj : ∀ q, Injective (K.X q) := fun q => by
    have := or_pInj U
    exact Functor.injective_obj (openRes U) (I.cocomplex.X q)
  let ι₀ : constC (TopCat.of U) ⟶ K.X 0 :=
    (srCIso U).inv ≫ (openRes U).map (I.ι.f 0)
  let f1 : constC (TopCat.of U) ⟶ (openRes U).obj (constC Y) := (srCIso U).inv
  let f2 : (openRes U).obj (constC Y) ⟶ K.X 0 := (openRes U).map (I.ι.f 0)
  have hm : Mono ι₀ :=
    by have : Mono f1 := inferInstance; have : Mono f2 := sr_mono U (I.ι.f 0); exact mono_comp f1 f2
  have hι : ι₀ ≫ K.d 0 1 = 0 :=
    (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (((openRes U).map_comp _ _).symm.trans
        ((congrArg (openRes U).map I.ι_f_zero_comp_complex_d).trans
          ((openRes U).map_zero _ _)))).trans comp_zero
  have hex0 : (ShortComplex.mk ι₀ (K.d 0 1) hι).Exact := by
    refine ShortComplex.exact_of_iso ?_ (sr_exact U (InjectiveResolution.exact₀ I))
    refine ShortComplex.isoMk (srCIso U) (Iso.refl (K.X 0)) (Iso.refl (K.X 1)) ?_ ?_
    · exact (Iso.hom_inv_id_assoc (srCIso U) f2).trans (Category.comp_id f2).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  @mkInjRes _ _ _ (constC (TopCat.of U)) K hinj ι₀ hm hι hex0
    (fun q => sr_exact U (I.exact_succ q))
noncomputable def resComplexIsoOpen {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    (U : Opens Y) (q : ℕ) :
    (resC I U).homology q ≅ sheafH (TopCat.of U) q :=
  have hle1 : imOpen U (⊤ : Opens (TopCat.of U)) ≤ U := imOpen_le U ⊤
  have hle2 : U ≤ imOpen U (⊤ : Opens (TopCat.of U)) := fun y hy => ⟨⟨y, hy⟩, trivial, rfl⟩
  let eqC : resC I U ≅ resC (resIR I U) ⊤ :=
    HomologicalComplex.Hom.isoOfComponents
      (fun r =>
        let P : TopCat.Presheaf CMod Y := (I.cocomplex.X r).obj
        show P.obj (op U) ≅ P.obj (op (imOpen U ⊤)) from
        { hom := P.map (homOfLE hle1).op
          inv := P.map (homOfLE hle2).op
          hom_inv_id := (P.map_comp _ _).symm.trans
            ((congrArg P.map (Subsingleton.elim _ _)).trans (P.map_id _))
          inv_hom_id := (P.map_comp _ _).symm.trans
            ((congrArg P.map (Subsingleton.elim _ _)).trans (P.map_id _)) })
      (fun r s _ => (I.cocomplex.d r s).hom.naturality (homOfLE hle1).op)
  HomologicalComplex.homologyMapIso eqC q ≪≫
    resHomologyIso (resIR I U) (stdRes (TopCat.of U)) ⊤ q
lemma liftCochainOfExact {C : Type*} [Category* C] [Abelian C] {A B : C}
    (K : CochainComplex C ℕ) (ι₀ : A ⟶ K.X 0) [Mono ι₀] (hι : ι₀ ≫ K.d 0 1 = 0)
    (hex₀ : (ShortComplex.mk ι₀ (K.d 0 1) hι).Exact)
    (hK : ∀ q : ℕ, (K.sc' q (q + 1) (q + 2)).Exact)
    (J : InjectiveResolution B) (α : A ⟶ B) :
    ∃ φ : K ⟶ J.cocomplex, ι₀ ≫ φ.f 0 = α ≫ J.ι.f 0 := by
  have : ∀ q, Injective (J.cocomplex.X q) := J.injective
  let g₀ : K.X 0 ⟶ J.cocomplex.X 0 := Injective.factorThru (α ≫ J.ι.f 0) ι₀
  have hg₀ : ι₀ ≫ g₀ = α ≫ J.ι.f 0 := Injective.comp_factorThru _ _
  have hz₀ : ι₀ ≫ (g₀ ≫ J.cocomplex.d 0 1) = 0 :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) hg₀).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) J.ι_f_zero_comp_complex_d).trans comp_zero
  let g₁ : K.X 1 ⟶ J.cocomplex.X 1 := hex₀.descToInjective (g₀ ≫ J.cocomplex.d 0 1) hz₀
  have hg₁ : K.d 0 1 ≫ g₁ = g₀ ≫ J.cocomplex.d 0 1 := hex₀.comp_descToInjective _ hz₀
  let pairs : ∀ q : ℕ,
      { p : (K.X q ⟶ J.cocomplex.X q) × (K.X (q + 1) ⟶ J.cocomplex.X (q + 1)) //
        K.d q (q + 1) ≫ p.2 = p.1 ≫ J.cocomplex.d q (q + 1) } :=
    Nat.rec ⟨(g₀, g₁), hg₁⟩ (fun q prev =>
      have hz : K.d q (q + 1) ≫ (prev.1.2 ≫ J.cocomplex.d (q + 1) (q + 2)) = 0 := by
        rw [← Category.assoc, prev.2, Category.assoc, J.cocomplex.d_comp_d, comp_zero]
      ⟨(prev.1.2, (hK q).descToInjective _ hz), (hK q).comp_descToInjective _ hz⟩)
  refine ⟨{ f := fun q => (pairs q).1.1, comm' := ?_ }, hg₀⟩
  intro q r hqr
  have hr : q + 1 = r := hqr
  subst hr
  exact (pairs q).2.symm
noncomputable def homotopyOfExact {C : Type*} [Category* C] [Abelian C] {A B : C}
    (K : CochainComplex C ℕ) (ι₀ : A ⟶ K.X 0) (hι : ι₀ ≫ K.d 0 1 = 0)
    (hex₀ : (ShortComplex.mk ι₀ (K.d 0 1) hι).Exact)
    (hK : ∀ q : ℕ, (K.sc' q (q + 1) (q + 2)).Exact)
    (J : InjectiveResolution B) (φ ψ : K ⟶ J.cocomplex)
    (h0 : ι₀ ≫ φ.f 0 = ι₀ ≫ ψ.f 0) : Homotopy φ ψ := by
  have : ∀ q, Injective (J.cocomplex.X q) := J.injective
  have hz₀ : ι₀ ≫ (φ.f 0 - ψ.f 0) = 0 := by rw [Preadditive.comp_sub, sub_eq_zero, h0]
  let s₀ : K.X 1 ⟶ J.cocomplex.X 0 := hex₀.descToInjective (φ.f 0 - ψ.f 0) hz₀
  have hs₀ : K.d 0 1 ≫ s₀ = φ.f 0 - ψ.f 0 := hex₀.comp_descToInjective _ hz₀
  let steps : ∀ q : ℕ,
      Σ' (s : K.X (q + 1) ⟶ J.cocomplex.X q),
        K.d q (q + 1) ≫ (φ.f (q + 1) - ψ.f (q + 1) - s ≫ J.cocomplex.d q (q + 1)) = 0 :=
    Nat.rec
      ⟨s₀, by
        change K.d 0 1 ≫ (φ.f 1 - ψ.f 1 - s₀ ≫ J.cocomplex.d 0 1) = 0
        rw [Preadditive.comp_sub, Preadditive.comp_sub, ← Category.assoc, hs₀,
          Preadditive.sub_comp, φ.comm 0 1, ψ.comm 0 1, sub_self]⟩
      (fun q prev =>
        let sNext : K.X (q + 2) ⟶ J.cocomplex.X (q + 1) := (hK q).descToInjective
          (φ.f (q + 1) - ψ.f (q + 1) - prev.1 ≫ J.cocomplex.d q (q + 1)) prev.2
        have hsNext : K.d (q + 1) (q + 2) ≫ sNext =
            φ.f (q + 1) - ψ.f (q + 1) - prev.1 ≫ J.cocomplex.d q (q + 1) :=
          (hK q).comp_descToInjective _ prev.2
        ⟨sNext, by
          change K.d (q + 1) (q + 2) ≫
            (φ.f (q + 2) - ψ.f (q + 2) - sNext ≫ J.cocomplex.d (q + 1) (q + 2)) = 0
          rw [Preadditive.comp_sub, Preadditive.comp_sub, ← Category.assoc, hsNext,
            Preadditive.sub_comp, Preadditive.sub_comp, Category.assoc,
            J.cocomplex.d_comp_d, comp_zero, sub_zero,
            φ.comm (q + 1) (q + 2), ψ.comm (q + 1) (q + 2), sub_self]⟩)
  exact
    { hom := fun p q =>
        if h : q + 1 = p then eqToHom (congrArg K.X h.symm) ≫ (steps q).1 else 0
      zero := fun p q hpq => dif_neg hpq
      comm := fun q => by
        let hm : ∀ a b, K.X a ⟶ J.cocomplex.X b := fun a b =>
          if h : b + 1 = a then eqToHom (congrArg K.X h.symm) ≫ (steps b).1 else 0
        have hd : dNext q hm = K.d q (q + 1) ≫ (steps q).1 :=
          (dNext_eq hm (show (ComplexShape.up ℕ).Rel q (q + 1) from rfl)).trans
            (congrArg (K.d q (q + 1) ≫ ·)
              ((dif_pos rfl).trans (Category.id_comp (steps q).1)))
        cases q with
        | zero =>
          have hp : prevD 0 hm = 0 := prevD_eq_zero hm 0 (by simp)
          change φ.f 0 = dNext 0 hm + prevD 0 hm + ψ.f 0
          rw [hd, hp]; change _ = (K.d 0 1 ≫ s₀) + 0 + ψ.f 0; rw [hs₀]; abel
        | succ r =>
          have hp : prevD (r + 1) hm = (steps r).1 ≫ J.cocomplex.d r (r + 1) :=
            (prevD_eq hm (show (ComplexShape.up ℕ).Rel r (r + 1) from rfl)).trans
              (congrArg (· ≫ J.cocomplex.d r (r + 1))
                ((dif_pos rfl).trans (Category.id_comp (steps r).1)))
          have h : K.d (r + 1) (r + 2) ≫ (steps (r + 1)).1 =
              φ.f (r + 1) - ψ.f (r + 1) - (steps r).1 ≫ J.cocomplex.d r (r + 1) :=
            (hK r).comp_descToInjective _ (steps r).2
          change φ.f (r + 1) = dNext (r + 1) hm + prevD (r + 1) hm + ψ.f (r + 1)
          rw [hd, hp, h]; abel }
noncomputable def pullbackLift {Y' Y : TopCat.{0}} (f : Y' ⟶ Y)
    (I : InjectiveResolution (constC Y)) (I' : InjectiveResolution (constC Y')) :
    { φ : ((TopCat.Sheaf.pullback CMod f).mapHomologicalComplex _).obj I.cocomplex ⟶
        I'.cocomplex //
      (TopCat.Sheaf.pullback CMod f).map (I.ι.f 0) ≫ φ.f 0 =
        (pbCIso f).hom ≫ I'.ι.f 0 } := by
  let Pb : CSheaf Y ⥤ CSheaf Y' := TopCat.Sheaf.pullback CMod f
  let K : CochainComplex (CSheaf Y') ℕ := (Pb.mapHomologicalComplex _).obj I.cocomplex
  let ι₀ : Pb.obj (constC Y) ⟶ K.X 0 := Pb.map (I.ι.f 0)
  have := pullback_preserves_mono f
  have hm : Mono ι₀ := Pb.map_mono (I.ι.f 0)
  have hι : ι₀ ≫ K.d 0 1 = 0 :=
    (Pb.map_comp (I.ι.f 0) (I.cocomplex.d 0 1)).symm.trans
      ((congrArg Pb.map I.ι_f_zero_comp_complex_d).trans (Pb.map_zero _ _))
  exact Classical.indefiniteDescription _ (@liftCochainOfExact _ _ _ _ _ K ι₀ hm hι
    (pullback_map_exact f (InjectiveResolution.exact₀ I))
    (fun r => pullback_map_exact f (I.exact_succ r))
    I' (pbCIso f).hom)
lemma adjEquiv_comm {Y' Y : TopCat.{0}} (f : Y' ⟶ Y) {A₁ A₂ : CSheaf Y} {B₁ B₂ : CSheaf Y'}
    (a : A₁ ⟶ A₂) (b : B₁ ⟶ B₂)
    (u₁ : (TopCat.Sheaf.pullback CMod f).obj A₁ ⟶ B₁)
    (u₂ : (TopCat.Sheaf.pullback CMod f).obj A₂ ⟶ B₂)
    (h : u₁ ≫ b = (TopCat.Sheaf.pullback CMod f).map a ≫ u₂) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction CMod f).homEquiv A₁ B₁ u₁ ≫
        (TopCat.Sheaf.pushforward CMod f).map b =
      a ≫ (TopCat.Sheaf.pullbackPushforwardAdjunction CMod f).homEquiv A₂ B₂ u₂ := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CMod f
  exact (adj.homEquiv_naturality_right u₁ b).symm.trans
    ((congrArg (adj.homEquiv A₁ B₂) h).trans (adj.homEquiv_naturality_left a u₂))
noncomputable def adjSecMap {Y' Y : TopCat.{0}} (f : Y' ⟶ Y)
    {I : InjectiveResolution (constC Y)} {I' : InjectiveResolution (constC Y')}
    (φ : ((TopCat.Sheaf.pullback CMod f).mapHomologicalComplex _).obj I.cocomplex ⟶
      I'.cocomplex) : resC I ⊤ ⟶ resC I' ⊤ where
  f r := ((TopCat.Sheaf.pullbackPushforwardAdjunction CMod f).homEquiv _ _ (φ.f r)).hom.app (op ⊤)
  comm' r s _ :=
    congrArg (fun t => t.hom.app (op ⊤))
      (adjEquiv_comm f (I.cocomplex.d r s) (I'.cocomplex.d r s) (φ.f r) (φ.f s) (φ.comm r s))
noncomputable def sheafHMapBetween {Y' Y : TopCat.{0}} (f : Y' ⟶ Y)
    (I : InjectiveResolution (constC Y)) (I' : InjectiveResolution (constC Y')) (q : ℕ) :
    (resC I ⊤).homology q ⟶ (resC I' ⊤).homology q :=
  HomologicalComplex.homologyMap (adjSecMap f (pullbackLift f I I').1) q
noncomputable def sheafHMap {Y' Y : TopCat.{0}} (f : Y' ⟶ Y) (q : ℕ) :
    sheafH Y q ⟶ sheafH Y' q :=
  sheafHMapBetween f (stdRes Y) (stdRes Y') q
lemma sheafHMapBetween_spec {Y' Y : TopCat.{0}} (f : Y' ⟶ Y)
    (I : InjectiveResolution (constC Y)) (I' : InjectiveResolution (constC Y'))
    (φ : ((TopCat.Sheaf.pullback CMod f).mapHomologicalComplex _).obj I.cocomplex ⟶ I'.cocomplex)
    (hφ : (TopCat.Sheaf.pullback CMod f).map (I.ι.f 0) ≫ φ.f 0 =
      (pbCIso f).hom ≫ I'.ι.f 0) (q : ℕ) :
    sheafHMapBetween f I I' q = HomologicalComplex.homologyMap (adjSecMap f φ) q := by
  let Pb : CSheaf Y ⥤ CSheaf Y' := TopCat.Sheaf.pullback CMod f
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CMod f
  let lift := pullbackLift f I I'
  have hι : Pb.map (I.ι.f 0) ≫ (((Pb.mapHomologicalComplex _).obj I.cocomplex).d 0 1) = 0 :=
    (Pb.map_comp (I.ι.f 0) (I.cocomplex.d 0 1)).symm.trans
      ((congrArg Pb.map I.ι_f_zero_comp_complex_d).trans (Pb.map_zero _ _))
  let hh : Homotopy lift.1 φ :=
    homotopyOfExact ((Pb.mapHomologicalComplex _).obj I.cocomplex) (Pb.map (I.ι.f 0)) hι
    (pullback_map_exact f (InjectiveResolution.exact₀ I))
    (fun r => pullback_map_exact f (I.exact_succ r))
    I' lift.1 φ (lift.2.trans hφ.symm)
  let Pf : CSheaf Y' ⥤ CSheaf Y := TopCat.Sheaf.pushforward CMod f
  have hadd : ∀ {A B} (u v : Pb.obj A ⟶ B),
      adj.homEquiv A B (u + v) = adj.homEquiv A B u + adj.homEquiv A B v := fun u v =>
    (adj.homEquiv_unit _ _ _).trans <|
      ((congrArg (_ ≫ ·) (show Pf.map (u + v) = Pf.map u + Pf.map v from
        ObjectProperty.hom_ext _ rfl)).trans (Preadditive.comp_add _ _ _ _ _ _)).trans <|
      congrArg₂ (· + ·) (adj.homEquiv_unit _ _ _).symm (adj.homEquiv_unit _ _ _).symm
  have hzero : ∀ (A : CSheaf Y) (B : CSheaf Y'), adj.homEquiv A B 0 = 0 := fun A B =>
    (adj.homEquiv_unit A B 0).trans
      ((congrArg (_ ≫ ·) (show Pf.map (0 : Pb.obj A ⟶ B) = 0 from
        ObjectProperty.hom_ext _ rfl)).trans comp_zero)
  let hhSec : Homotopy (adjSecMap f lift.1) (adjSecMap f φ) :=
    { hom := fun r s => (adj.homEquiv _ _ (hh.hom r s)).hom.app (op ⊤)
      zero := fun r s hrs =>
        (congrArg (fun t => (adj.homEquiv _ _ t).hom.app (op ⊤)) (hh.zero r s hrs)).trans
          (congrArg (fun t => t.hom.app (op ⊤)) (hzero (I.cocomplex.X r) (I'.cocomplex.X s)))
      comm := fun r => by
        have h1 : adj.homEquiv _ _ (lift.1.f r) =
            adj.homEquiv _ _ (dNext r hh.hom) + adj.homEquiv _ _ (prevD r hh.hom) +
              adj.homEquiv _ _ (φ.f r) :=
          (congrArg (adj.homEquiv _ _) (hh.comm r)).trans
            ((hadd _ _).trans (congrArg (· + _) (hadd _ _)))
        let hmS : ∀ a b, (resC I ⊤).X a ⟶ (resC I' ⊤).X b :=
          fun a b => (adj.homEquiv _ _ (hh.hom a b)).hom.app (op ⊤)
        have hd : (adj.homEquiv _ _ (dNext r hh.hom)).hom.app (op ⊤) = dNext r hmS :=
          (congrArg (fun t => (adj.homEquiv _ _ t).hom.app (op ⊤))
            (dNext_eq hh.hom (show (ComplexShape.up ℕ).Rel r (r + 1) from rfl))).trans <|
            (congrArg (fun t => t.hom.app (op ⊤))
              (adj.homEquiv_naturality_left (I.cocomplex.d r (r + 1)) (hh.hom (r + 1) r))).trans
            (dNext_eq hmS (show (ComplexShape.up ℕ).Rel r (r + 1) from rfl)).symm
        have hp : (adj.homEquiv _ _ (prevD r hh.hom)).hom.app (op ⊤) = prevD r hmS := by
          cases r with
          | zero =>
            have h01 : prevD 0 hh.hom = 0 := prevD_eq_zero hh.hom 0 (by simp)
            have h02 : prevD 0 hmS = 0 := prevD_eq_zero hmS 0 (by simp)
            have hz0 : (adj.homEquiv (I.cocomplex.X 0) (I'.cocomplex.X 0) 0).hom.app (op ⊤) = 0 :=
              by rw [hzero]; rfl
            exact (congrArg (fun t => (adj.homEquiv _ _ t).hom.app (op ⊤)) h01).trans
              (hz0.trans h02.symm)
          | succ r' =>
            exact (congrArg (fun t => (adj.homEquiv _ _ t).hom.app (op ⊤))
              (prevD_eq hh.hom (show (ComplexShape.up ℕ).Rel r' (r' + 1) from rfl))).trans <|
              (congrArg (fun t => t.hom.app (op ⊤))
                (adj.homEquiv_naturality_right (hh.hom (r' + 1) r')
                  (I'.cocomplex.d r' (r' + 1)))).trans
              (prevD_eq hmS (show (ComplexShape.up ℕ).Rel r' (r' + 1) from rfl)).symm
        have h1' : (adj.homEquiv _ _ (lift.1.f r)).hom.app (op ⊤) =
            ((adj.homEquiv _ _ (dNext r hh.hom)).hom.app (op ⊤) +
              (adj.homEquiv _ _ (prevD r hh.hom)).hom.app (op ⊤)) +
              (adj.homEquiv _ _ (φ.f r)).hom.app (op ⊤) :=
          congrArg (fun t => t.hom.app (op ⊤)) h1
        exact h1'.trans (congrArg (· + _) (congrArg₂ (· + ·) hd hp)) }
  exact hhSec.homologyMap_eq q
lemma sheafHMap_id (Y : TopCat.{0}) (q : ℕ) : sheafHMap (𝟙 Y) q = 𝟙 (sheafH Y q) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CMod (𝟙 Y)
  refine (fun I : InjectiveResolution (constC Y) =>
    (?_ : sheafHMapBetween (𝟙 Y) I I q = 𝟙 ((resC I ⊤).homology q))) (stdRes Y)
  let φ : ((TopCat.Sheaf.pullback CMod (𝟙 Y)).mapHomologicalComplex _).obj I.cocomplex ⟶
      I.cocomplex :=
    { f := fun r => (adj.homEquiv _ _).symm (𝟙 (I.cocomplex.X r))
      comm' := fun r s _ => (adj.homEquiv _ _).injective <|
        (adj.homEquiv_naturality_right _ _).trans <|
          (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans <|
          (Category.id_comp _).trans <| (Category.comp_id _).symm.trans <|
          (congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _).symm).trans
          (adj.homEquiv_naturality_left (I.cocomplex.d r s) _).symm }
  have hpc : adj.homEquiv _ _ (pbCIso (𝟙 Y)).hom = 𝟙 (constC Y) := by
    let eL := cIsoLC Y cOne
    let gL := (pbLCIso (𝟙 Y) cOne).hom
    have s1 := adj.homEquiv_naturality_left eL.hom (gL ≫ eL.inv)
    have s2 := adj.homEquiv_naturality_right gL eL.inv
    have s3 : adj.homEquiv _ _ gL = 𝟙 (lcSh Y cOne) :=
      ((adj.homEquiv _ _).apply_symm_apply _).trans
        (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
          ModuleCat.hom_ext (LinearMap.ext fun _ => LocallyConstant.ext fun _ => rfl))))
    exact s1.trans ((congrArg (eL.hom ≫ ·) (s2.trans
      ((congrArg (· ≫ _) s3).trans (Category.id_comp _)))).trans eL.hom_inv_id)
  have hφ : (TopCat.Sheaf.pullback CMod (𝟙 Y)).map (I.ι.f 0) ≫ φ.f 0 =
      (pbCIso (𝟙 Y)).hom ≫ I.ι.f 0 :=
    (adj.homEquiv _ _).injective <|
      (adj.homEquiv_naturality_left (I.ι.f 0) _).trans <|
        (congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _)).trans <|
        (Category.comp_id _).trans <| (Category.id_comp _).symm.trans <|
        (congrArg (· ≫ _) hpc.symm).trans (adj.homEquiv_naturality_right _ _).symm
  refine (sheafHMapBetween_spec (𝟙 Y) I I φ hφ q).trans ?_
  have hid : adjSecMap (𝟙 Y) φ = 𝟙 (resC I ⊤) :=
    HomologicalComplex.Hom.ext (funext fun r =>
      congrArg (fun t => t.hom.app (op ⊤))
        ((adj.homEquiv (I.cocomplex.X r) (I.cocomplex.X r)).apply_symm_apply (𝟙 _)))
  exact (congrArg (fun t => HomologicalComplex.homologyMap t q) hid).trans
    (HomologicalComplex.homologyMap_id _ q)
lemma pbC_adj {Y' Y : TopCat.{0}} (f : Y' ⟶ Y) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction CMod f).homEquiv _ _ (pbCIso f).hom =
      (cIsoLC Y cOne).hom ≫ lcPbMap f cOne ≫
        (TopCat.Sheaf.pushforward CMod f).map (cIsoLC Y' cOne).inv := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CMod f
  let gL := (pbLCIso f cOne).hom
  exact (adj.homEquiv_naturality_left (cIsoLC Y cOne).hom (gL ≫ _)).trans
    (congrArg (_ ≫ ·) ((adj.homEquiv_naturality_right gL _).trans
      (congrArg (· ≫ _) ((adj.homEquiv _ _).apply_symm_apply (lcPbMap f cOne)))))
lemma pullbackConstCIso_comp {Y'' Y' Y : TopCat.{0}} (f : Y'' ⟶ Y') (g : Y' ⟶ Y) :
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CMod g).homEquiv _ _
      (pbCIso g).hom) ≫
      (TopCat.Sheaf.pushforward CMod g).map
        ((TopCat.Sheaf.pullbackPushforwardAdjunction CMod f).homEquiv _ _
          (pbCIso f).hom) =
    (TopCat.Sheaf.pullbackPushforwardAdjunction CMod (f ≫ g)).homEquiv _ _
      (pbCIso (f ≫ g)).hom := by
  let Pg := TopCat.Sheaf.pushforward CMod g
  rw [pbC_adj g, pbC_adj f, pbC_adj (f ≫ g)]
  have hcan : Pg.map (cIsoLC Y' cOne).inv ≫
      Pg.map ((cIsoLC Y' cOne).hom ≫ lcPbMap f cOne ≫
        (TopCat.Sheaf.pushforward CMod f).map (cIsoLC Y'' cOne).inv) =
      Pg.map (lcPbMap f cOne) ≫
        Pg.map ((TopCat.Sheaf.pushforward CMod f).map (cIsoLC Y'' cOne).inv) := by
    rw [← Pg.map_comp, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Pg.map_comp]
  simp only [Category.assoc]
  rw [hcan, ← Category.assoc (lcPbMap g cOne)]; rfl
lemma sheafHMap_comp {Y'' Y' Y : TopCat.{0}} (f : Y'' ⟶ Y') (g : Y' ⟶ Y) (q : ℕ) :
    sheafHMap (f ≫ g) q = sheafHMap g q ≫ sheafHMap f q := by
  refine (fun (Ig : InjectiveResolution (constC Y)) (If : InjectiveResolution (constC Y'))
      (Ih : InjectiveResolution (constC Y'')) =>
    (?_ : sheafHMapBetween (f ≫ g) Ig Ih q =
      sheafHMapBetween g Ig If q ≫ sheafHMapBetween f If Ih q))
    (stdRes Y) (stdRes Y') (stdRes Y'')
  let adjg := TopCat.Sheaf.pullbackPushforwardAdjunction CMod g
  let adjf := TopCat.Sheaf.pullbackPushforwardAdjunction CMod f
  let adjfg := TopCat.Sheaf.pullbackPushforwardAdjunction CMod (f ≫ g)
  let lg := pullbackLift g Ig If
  let lf := pullbackLift f If Ih
  let Pf := TopCat.Sheaf.pushforward CMod g
  let φ : ((TopCat.Sheaf.pullback CMod (f ≫ g)).mapHomologicalComplex _).obj Ig.cocomplex ⟶
      Ih.cocomplex :=
    { f := fun r => (adjfg.homEquiv _ _).symm
        (adjg.homEquiv _ _ (lg.1.f r) ≫ Pf.map (adjf.homEquiv _ _ (lf.1.f r)))
      comm' := fun r s _ => (adjfg.homEquiv _ _).injective <| by
        have hcg := adjEquiv_comm g (Ig.cocomplex.d r s) (If.cocomplex.d r s)
          (lg.1.f r) (lg.1.f s) (lg.1.comm r s)
        have hcf := adjEquiv_comm f (If.cocomplex.d r s) (Ih.cocomplex.d r s)
          (lf.1.f r) (lf.1.f s) (lf.1.comm r s)
        refine (adjfg.homEquiv_naturality_right _ _).trans <|
          (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans <|
          (Eq.trans ?_ ((congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _).symm).trans
            (adjfg.homEquiv_naturality_left (Ig.cocomplex.d r s) _).symm))
        let ug := adjg.homEquiv _ _ (lg.1.f r)
        let vg := adjg.homEquiv _ _ (lg.1.f s)
        let uf := adjf.homEquiv _ _ (lf.1.f r)
        let vf := adjf.homEquiv _ _ (lf.1.f s)
        have s1 : (ug ≫ Pf.map uf) ≫ (TopCat.Sheaf.pushforward CMod (f ≫ g)).map (Ih.cocomplex.d r s) =
            ug ≫ Pf.map (uf ≫ (TopCat.Sheaf.pushforward CMod f).map (Ih.cocomplex.d r s)) :=
          (Category.assoc _ _ _).trans
            (congrArg (ug ≫ ·) (Pf.map_comp uf
              ((TopCat.Sheaf.pushforward CMod f).map (Ih.cocomplex.d r s))).symm)
        have s2 : ug ≫ Pf.map (uf ≫ (TopCat.Sheaf.pushforward CMod f).map (Ih.cocomplex.d r s)) =
            (ug ≫ Pf.map (If.cocomplex.d r s)) ≫ Pf.map vf :=
          (congrArg (ug ≫ ·) ((congrArg Pf.map hcf).trans (Pf.map_comp _ _))).trans
            (Category.assoc _ _ _).symm
        exact s1.trans (s2.trans ((congrArg (· ≫ Pf.map vf) hcg).trans (Category.assoc _ _ _))) }
  have hφ : (TopCat.Sheaf.pullback CMod (f ≫ g)).map (Ig.ι.f 0) ≫ φ.f 0 =
      (pbCIso (f ≫ g)).hom ≫ Ih.ι.f 0 :=
    (adjfg.homEquiv _ _).injective <| by
      have hg0 := (adjEquiv_comm g (Ig.ι.f 0) (If.ι.f 0) (pbCIso g).hom
        (lg.1.f 0) lg.2.symm).symm
      have hf0 := (adjEquiv_comm f (If.ι.f 0) (Ih.ι.f 0) (pbCIso f).hom
        (lf.1.f 0) lf.2.symm).symm
      refine (adjfg.homEquiv_naturality_left (Ig.ι.f 0) _).trans <|
        (congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _)).trans <|
        (Eq.trans ?_ (adjfg.homEquiv_naturality_right _ _).symm)
      let pg := adjg.homEquiv _ _ (pbCIso g).hom
      let pf := adjf.homEquiv _ _ (pbCIso f).hom
      have s1 : Ig.ι.f 0 ≫ adjg.homEquiv _ _ (lg.1.f 0) ≫ Pf.map (adjf.homEquiv _ _ (lf.1.f 0)) =
          pg ≫ Pf.map (If.ι.f 0 ≫ adjf.homEquiv _ _ (lf.1.f 0)) :=
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hg0).trans <|
          (Category.assoc _ _ _).trans (congrArg (pg ≫ ·) (Pf.map_comp _ _).symm)
      have s2 : pg ≫ Pf.map (If.ι.f 0 ≫ adjf.homEquiv _ _ (lf.1.f 0)) =
          (pg ≫ Pf.map pf) ≫ (TopCat.Sheaf.pushforward CMod (f ≫ g)).map (Ih.ι.f 0) :=
        (congrArg (pg ≫ ·) ((congrArg Pf.map hf0).trans (Pf.map_comp _ _))).trans
          (Category.assoc _ _ _).symm
      exact s1.trans (s2.trans (congrArg (· ≫ _) (pullbackConstCIso_comp f g)))
  refine (sheafHMapBetween_spec (f ≫ g) Ig Ih φ hφ q).trans ?_
  refine (congrArg (fun t => HomologicalComplex.homologyMap t q)
    (HomologicalComplex.Hom.ext (funext fun r =>
      congrArg (fun t => t.hom.app (op ⊤))
        ((adjfg.homEquiv (Ig.cocomplex.X r) (Ih.cocomplex.X r)).apply_symm_apply _)))).trans
    (HomologicalComplex.homologyMap_comp _ _ q)
lemma resComplexIsoOpen_natural {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {U V : Opens Y} (h : U ≤ V) (q : ℕ) :
    HomologicalComplex.homologyMap (rcMap I h) q ≫ (resComplexIsoOpen I U q).hom =
      (resComplexIsoOpen I V q).hom ≫
        sheafHMap (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩) q := by
  let inc : TopCat.of U ⟶ TopCat.of V := TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CMod inc
  let IV := resIR I V
  let IU := resIR I U
  let resNat : ∀ G : CSheaf Y,
      (openRes V).obj G ⟶ (TopCat.Sheaf.pushforward CMod inc).obj ((openRes U).obj G) :=
    fun G => ObjectProperty.homMk
      { app := fun W => G.obj.map (homOfLE (by
          rintro y ⟨z, hz, rfl⟩
          exact ⟨⟨z.1, h z.2⟩, hz, rfl⟩)).op
        naturality := fun _ _ _ =>
          (G.obj.map_comp _ _).symm.trans
            ((congrArg G.obj.map (Subsingleton.elim _ _)).trans (G.obj.map_comp _ _)) }
  have hnatG : ∀ {G₁ G₂ : CSheaf Y} (η : G₁ ⟶ G₂),
      (openRes V).map η ≫ resNat G₂ =
      resNat G₁ ≫ (TopCat.Sheaf.pushforward CMod inc).map ((openRes U).map η) :=
    fun η => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => (η.hom.naturality _).symm))
  let φ : ((TopCat.Sheaf.pullback CMod inc).mapHomologicalComplex _).obj IV.cocomplex ⟶
      IU.cocomplex :=
    { f := fun r =>
        show (TopCat.Sheaf.pullback CMod inc).obj ((openRes V).obj (I.cocomplex.X r)) ⟶
          (openRes U).obj (I.cocomplex.X r) from
        (adj.homEquiv _ _).symm (resNat (I.cocomplex.X r))
      comm' := fun r s _ => (adj.homEquiv _ _).injective <|
        (adj.homEquiv_naturality_right _ _).trans <|
          (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans <|
          (hnatG (I.cocomplex.d r s)).symm.trans <|
          (congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _).symm).trans
          (adj.homEquiv_naturality_left ((openRes V).map (I.cocomplex.d r s)) _).symm }
  have hIV0 : IV.ι.f 0 = (show ((CochainComplex.single₀ _).obj (constC (TopCat.of V))).X 0 ⟶
      IV.cocomplex.X 0 from (srCIso V).inv ≫ (openRes V).map (I.ι.f 0)) := by
    dsimp [IV, resIR, mkInjRes]; simp
  have hIU0 : IU.ι.f 0 = (show ((CochainComplex.single₀ _).obj (constC (TopCat.of U))).X 0 ⟶
      IU.cocomplex.X 0 from (srCIso U).inv ≫ (openRes U).map (I.ι.f 0)) := by
    dsimp [IU, resIR, mkInjRes]; simp
  have hcomm : (srCIso V).inv ≫ resNat (constC Y) =
      adj.homEquiv _ _ (pbCIso inc).hom ≫
        (TopCat.Sheaf.pushforward CMod inc).map (srCIso U).inv := by
    let Pf := TopCat.Sheaf.pushforward CMod inc
    have hpc := pbC_adj inc
    have hlc : (srLCIso V cOne).inv ≫ resNat (lcSh Y cOne) =
        lcPbMap inc cOne ≫ Pf.map (srLCIso U cOne).inv := by
      rw [Iso.inv_comp_eq]
      apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro g
      apply LocallyConstant.ext; intro y; rfl
    rw [hpc]
    dsimp [srCIso]
    have hcan : Pf.map (cIsoLC (TopCat.of U) cOne).inv ≫
        Pf.map ((cIsoLC (TopCat.of U) cOne).hom ≫
          (srLCIso U cOne).inv ≫
          (openRes U).map (cIsoLC Y cOne).inv) =
        Pf.map (srLCIso U cOne).inv ≫
          Pf.map ((openRes U).map (cIsoLC Y cOne).inv) := by
      rw [← Pf.map_comp, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Pf.map_comp]
    have hnC := hnatG (cIsoLC Y cOne).inv
    simp only [Category.assoc]
    rw [hcan, hnC, ← Category.assoc (srLCIso V cOne).inv, hlc, Category.assoc]
  have hφ : (TopCat.Sheaf.pullback CMod inc).map (IV.ι.f 0) ≫ φ.f 0 =
      (pbCIso inc).hom ≫ IU.ι.f 0 :=
    (adj.homEquiv _ _).injective <|
      (adj.homEquiv_naturality_left (IV.ι.f 0) _).trans <|
        (congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _)).trans <|
        ((show IV.ι.f 0 ≫ resNat (I.cocomplex.X 0) =
            adj.homEquiv _ _ (pbCIso inc).hom ≫
              (TopCat.Sheaf.pushforward CMod inc).map (IU.ι.f 0) from by
          let Pf : CSheaf (TopCat.of U) ⥤ CSheaf (TopCat.of V) := TopCat.Sheaf.pushforward CMod inc
          exact (congrArg (· ≫ resNat (I.cocomplex.X 0)) hIV0).trans <|
            (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) (hnatG (I.ι.f 0))).trans <|
            (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ _) hcomm).trans <|
            (Category.assoc _ _ _).trans <|
            congrArg (_ ≫ ·) ((Pf.map_comp _ _).symm.trans (congrArg Pf.map hIU0.symm))).trans
        (adj.homEquiv_naturality_right _ _).symm)
  have hbetween : sheafHMap inc q =
      (resHomologyIso IV (stdRes (TopCat.of V)) ⊤ q).inv ≫
        sheafHMapBetween inc IV IU q ≫
        (resHomologyIso IU (stdRes (TopCat.of U)) ⊤ q).hom := by
    refine (fun (sV : InjectiveResolution (constC (TopCat.of V)))
        (sU : InjectiveResolution (constC (TopCat.of U))) =>
      (?_ : sheafHMapBetween inc sV sU q =
        (resHomologyIso IV sV ⊤ q).inv ≫ sheafHMapBetween inc IV IU q ≫
          (resHomologyIso IU sU ⊤ q).hom)) (stdRes _) (stdRes _)
    let dV := (InjectiveResolution.homotopyEquiv sV IV).hom
    let dU := (InjectiveResolution.homotopyEquiv IU sU).hom
    let ψ : ((TopCat.Sheaf.pullback CMod inc).mapHomologicalComplex _).obj
        sV.cocomplex ⟶ sU.cocomplex :=
      ((TopCat.Sheaf.pullback CMod inc).mapHomologicalComplex _).map dV ≫ φ ≫ dU
    have hψ : (TopCat.Sheaf.pullback CMod inc).map (sV.ι.f 0) ≫ ψ.f 0 =
        (pbCIso inc).hom ≫ sU.ι.f 0 := by
      let Pb : CSheaf (TopCat.of V) ⥤ CSheaf (TopCat.of U) := TopCat.Sheaf.pullback CMod inc
      have hdV : sV.ι.f 0 ≫ dV.f 0 = IV.ι.f 0 :=
        congrArg (fun t => t.f 0) (InjectiveResolution.homotopyEquiv_hom_ι sV IV)
      have hdU : IU.ι.f 0 ≫ dU.f 0 = sU.ι.f 0 :=
        congrArg (fun t => t.f 0) (InjectiveResolution.homotopyEquiv_hom_ι IU sU)
      exact (Category.assoc (Pb.map (sV.ι.f 0)) (Pb.map (dV.f 0)) _).symm.trans <|
        (congrArg (· ≫ _) ((Pb.map_comp _ _).symm.trans (congrArg Pb.map hdV))).trans <|
        (Category.assoc (Pb.map (IV.ι.f 0)) (φ.f 0) (dU.f 0)).symm.trans <|
        (congrArg (· ≫ dU.f 0) hφ).trans <|
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hdU)
    refine (sheafHMapBetween_spec inc _ _ ψ hψ q).trans ?_
    rw [sheafHMapBetween_spec inc IV IU φ hφ q]
    dsimp [resHomologyIso]
    refine Eq.trans ?_ ((HomologicalComplex.homologyMap_comp _ _ q).trans
      (congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp _ _ q)))
    exact congrArg (fun t => HomologicalComplex.homologyMap t q)
      (HomologicalComplex.Hom.ext (funext fun r =>
        congrArg (fun t => t.hom.app (op ⊤))
          ((adj.homEquiv_naturality_left (dV.f r) (φ.f r ≫ dU.f r)).trans
            (congrArg (_ ≫ ·) (adj.homEquiv_naturality_right (φ.f r) (dU.f r))))))
  let rV := resHomologyIso IV (stdRes (TopCat.of V)) ⊤ q
  let rU := resHomologyIso IU (stdRes (TopCat.of U)) ⊤ q
  have hleV : imOpen V (⊤ : Opens (TopCat.of V)) ≤ V := imOpen_le V ⊤
  have hleU : imOpen U (⊤ : Opens (TopCat.of U)) ≤ U := imOpen_le U ⊤
  let mV := (resComplexIsoOpen I V q).hom ≫ rV.inv
  let mU := (resComplexIsoOpen I U q).hom ≫ rU.inv
  have hL : (resComplexIsoOpen I V q).hom ≫ sheafHMap inc q =
      mV ≫ HomologicalComplex.homologyMap (adjSecMap inc φ) q ≫ rU.hom := by
    rw [hbetween, sheafHMapBetween_spec inc IV IU φ hφ q]
    exact (Category.assoc _ rV.inv _).symm.trans <|
      congrArg (· ≫ _) rfl
  have hmU_can : mU ≫ rU.hom = (resComplexIsoOpen I U q).hom :=
    (Category.assoc _ rU.inv rU.hom).trans
      ((congrArg (_ ≫ ·) rU.inv_hom_id).trans (Category.comp_id _))
  have hR : HomologicalComplex.homologyMap (rcMap I h) q ≫ (resComplexIsoOpen I U q).hom =
      (HomologicalComplex.homologyMap (rcMap I h) q ≫ mU) ≫ rU.hom :=
    (congrArg (_ ≫ ·) hmU_can.symm).trans (Category.assoc _ mU rU.hom).symm
  rw [hL, hR, ← Category.assoc mV]
  refine congrArg (· ≫ rU.hom) ?_
  have hmV : mV = HomologicalComplex.homologyMap
      ({ f := fun r => (I.cocomplex.X r).obj.map (homOfLE hleV).op
         comm' := fun r s _ => (I.cocomplex.d r s).hom.naturality (homOfLE hleV).op } :
        resC I V ⟶ resC IV ⊤) q :=
    (Category.assoc _ rV.hom rV.inv).trans
      ((congrArg (_ ≫ ·) rV.hom_inv_id).trans (Category.comp_id _))
  have hmU : mU = HomologicalComplex.homologyMap
      ({ f := fun r => (I.cocomplex.X r).obj.map (homOfLE hleU).op
         comm' := fun r s _ => (I.cocomplex.d r s).hom.naturality (homOfLE hleU).op } :
        resC I U ⟶ resC IU ⊤) q :=
    (Category.assoc _ rU.hom rU.inv).trans
      ((congrArg (_ ≫ ·) rU.hom_inv_id).trans (Category.comp_id _))
  rw [hmV, hmU, ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  refine congrArg (fun t => HomologicalComplex.homologyMap t q)
    (HomologicalComplex.Hom.ext (funext fun r => ?_))
  let P : TopCat.Presheaf CMod Y := (I.cocomplex.X r).obj
  have hadj : (adjSecMap inc φ).f r = (resNat (I.cocomplex.X r)).hom.app (op ⊤) :=
    congrArg (fun t : (openRes V).obj (I.cocomplex.X r) ⟶ _ => t.hom.app (op ⊤))
      (Equiv.apply_symm_apply (adj.homEquiv _ _) (resNat (I.cocomplex.X r)))
  change P.map (homOfLE h).op ≫ P.map (homOfLE hleU).op =
    P.map (homOfLE hleV).op ≫ (adjSecMap inc φ).f r
  rw [hadj]
  exact (P.map_comp _ _).symm.trans
    ((congrArg P.map (Subsingleton.elim _ _)).trans (P.map_comp _ _))
lemma sheafHMap_iso_of_adj {Y' Y : TopCat.{0}} (f : Y' ⟶ Y)
    (I : InjectiveResolution (constC Y)) (I' : InjectiveResolution (constC Y'))
    (φ : ((TopCat.Sheaf.pullback CMod f).mapHomologicalComplex _).obj I.cocomplex ⟶ I'.cocomplex)
    (hφ : (TopCat.Sheaf.pullback CMod f).map (I.ι.f 0) ≫ φ.f 0 =
      (pbCIso f).hom ≫ I'.ι.f 0)
    (q : ℕ) [IsIso (HomologicalComplex.homologyMap (adjSecMap f φ) q)] :
    IsIso (sheafHMap f q) := by
  refine (fun (sY : InjectiveResolution (constC Y)) (sY' : InjectiveResolution (constC Y')) =>
    (?_ : IsIso (sheafHMapBetween f sY sY' q))) (stdRes Y) (stdRes Y')
  let dY := (InjectiveResolution.homotopyEquiv sY I).hom
  let dY' := (InjectiveResolution.homotopyEquiv I' sY').hom
  let ψ := ((TopCat.Sheaf.pullback CMod f).mapHomologicalComplex _).map dY ≫ φ ≫ dY'
  have hψ : (TopCat.Sheaf.pullback CMod f).map (sY.ι.f 0) ≫ ψ.f 0 =
      (pbCIso f).hom ≫ sY'.ι.f 0 := by
    let Pb : CSheaf Y ⥤ CSheaf Y' := TopCat.Sheaf.pullback CMod f
    have h1 : sY.ι.f 0 ≫ dY.f 0 = I.ι.f 0 :=
      congrArg (fun t => t.f 0) (InjectiveResolution.homotopyEquiv_hom_ι sY I)
    have h2 : I'.ι.f 0 ≫ dY'.f 0 = sY'.ι.f 0 :=
      congrArg (fun t => t.f 0) (InjectiveResolution.homotopyEquiv_hom_ι I' sY')
    exact (Category.assoc (Pb.map (sY.ι.f 0)) (Pb.map (dY.f 0)) _).symm.trans <|
      (congrArg (· ≫ _) ((Pb.map_comp _ _).symm.trans (congrArg Pb.map h1))).trans <|
      (Category.assoc (Pb.map (I.ι.f 0)) (φ.f 0) (dY'.f 0)).symm.trans <|
      (congrArg (· ≫ dY'.f 0) hφ).trans <|
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)
  have heq : sheafHMapBetween f sY sY' q =
      (resHomologyIso sY I ⊤ q).hom ≫
        HomologicalComplex.homologyMap (adjSecMap f φ) q ≫
        (resHomologyIso I' sY' ⊤ q).hom := by
    let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CMod f
    refine (sheafHMapBetween_spec f _ _ ψ hψ q).trans ?_
    dsimp [resHomologyIso]
    refine Eq.trans ?_ ((HomologicalComplex.homologyMap_comp _ _ q).trans
      (congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp _ _ q)))
    exact congrArg (fun t => HomologicalComplex.homologyMap t q)
      (HomologicalComplex.Hom.ext (funext fun r =>
        congrArg (fun t => t.hom.app (op ⊤))
          ((adj.homEquiv_naturality_left (dY.f r) (φ.f r ≫ dY'.f r)).trans
            (congrArg (_ ≫ ·) (adj.homEquiv_naturality_right (φ.f r) (dY'.f r))))))
  rw [heq]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _)
    (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (Iso.isIso_hom _))
lemma sec_ι_comp_d_zero {Y : TopCat.{0}} (I : InjectiveResolution (constC Y)) (U : Opens Y) :
    (I.ι.f 0).hom.app (op U) ≫ (resC I U).d 0 1 = 0 :=
  congrArg (fun t : constC Y ⟶ I.cocomplex.X 1 => t.hom.app (op U)) I.ι_f_zero_comp_complex_d
noncomputable def secKernelLimit {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    (U : Opens Y) :
    IsLimit (KernelFork.ofι ((I.ι.f 0).hom.app (op U)) (sec_ι_comp_d_zero I U)) := by
  have h1 : PreservesLimitsOfShape WalkingParallelPair (TopCat.Sheaf.forget CMod Y) :=
    inferInstance
  have h2 : PreservesLimitsOfShape WalkingParallelPair
      ((evaluation (Opens Y)ᵒᵖ CMod).obj (op U)) := inferInstance
  have : PreservesLimitsOfShape WalkingParallelPair (secFunctor Y U) :=
    @Limits.comp_preservesLimitsOfShape _ _ _ _ _ _ _ _
      (TopCat.Sheaf.forget CMod Y) ((evaluation (Opens Y)ᵒᵖ CMod).obj (op U)) h1 h2
  let lim0 := isLimitForkMapOfIsLimit (secFunctor Y U) I.ι_f_zero_comp_complex_d
    (InjectiveResolution.isLimitKernelFork I)
  exact Fork.IsLimit.mk _
    (fun s => Fork.IsLimit.lift lim0 s.ι s.condition)
    (fun _ => Fork.IsLimit.lift_ι lim0)
    (fun s _ hm => Fork.IsLimit.hom_ext lim0 (hm.trans
      (show Fork.IsLimit.lift lim0 s.ι s.condition ≫ (I.ι.f 0).hom.app (op U) = s.ι from
        Fork.IsLimit.lift_ι lim0).symm))
noncomputable def abH0Iso {C : Type*} [Category* C] [Abelian C] {M : C}
    (K : CochainComplex C ℕ) {ι : M ⟶ K.X 0} (h0 : ι ≫ K.d 0 1 = 0)
    (lim : IsLimit (KernelFork.ofι ι h0)) : K.homology 0 ≅ M := by
  let φ : M ⟶ K.cycles 0 := K.liftCycles ι 1 (by simp) h0
  obtain ⟨ψ, hψ⟩ := KernelFork.IsLimit.lift' lim (K.iCycles 0) (K.iCycles_d 0 1)
  have hφ : φ ≫ K.iCycles 0 = ι := K.liftCycles_i ι 1 (by simp) h0
  let ec : M ≅ K.cycles 0 :=
    { hom := φ
      inv := ψ
      hom_inv_id := Fork.IsLimit.hom_ext lim
        ((Category.assoc φ ψ _).trans ((congrArg (φ ≫ ·) hψ).trans
          (hφ.trans (Category.id_comp _).symm)))
      inv_hom_id := (cancel_mono (K.iCycles 0)).mp
        ((Category.assoc ψ φ _).trans ((congrArg (ψ ≫ ·) hφ).trans
          (hψ.trans (Category.id_comp _).symm))) }
  exact K.isoHomologyπ₀.symm ≪≫ ec.symm
lemma abH0IsoNat {C : Type*} [Category* C] [Abelian C] {M N : C}
    {K L : CochainComplex C ℕ} (fm : K ⟶ L)
    {ιK : M ⟶ K.X 0} {ιL : N ⟶ L.X 0}
    (h0K : ιK ≫ K.d 0 1 = 0) (h0L : ιL ≫ L.d 0 1 = 0)
    (limK : IsLimit (KernelFork.ofι ιK h0K)) (limL : IsLimit (KernelFork.ofι ιL h0L))
    (g : M ⟶ N) (hg : ιK ≫ fm.f 0 = g ≫ ιL) :
    (abH0Iso K h0K limK).inv ≫ HomologicalComplex.homologyMap fm 0 ≫
      (abH0Iso L h0L limL).hom = g := by
  let φK : M ⟶ K.cycles 0 := K.liftCycles ιK 1 (by simp) h0K
  let ψL : L.cycles 0 ⟶ N := (KernelFork.IsLimit.lift' limL (L.iCycles 0) (L.iCycles_d 0 1)).1
  have hψL : ψL ≫ ιL = L.iCycles 0 :=
    (KernelFork.IsLimit.lift' limL (L.iCycles 0) (L.iCycles_d 0 1)).2
  have hπ : K.isoHomologyπ₀.hom ≫ HomologicalComplex.homologyMap fm 0 ≫ L.isoHomologyπ₀.inv =
      HomologicalComplex.cyclesMap fm 0 :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ L.isoHomologyπ₀.inv) (HomologicalComplex.homologyπ_naturality fm 0)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) L.isoHomologyπ₀.hom_inv_id).trans (Category.comp_id _))))
  have hmid : (abH0Iso K h0K limK).inv ≫ HomologicalComplex.homologyMap fm 0 ≫
      (abH0Iso L h0L limL).hom = φK ≫ HomologicalComplex.cyclesMap fm 0 ≫ ψL := by
    change (φK ≫ K.isoHomologyπ₀.hom) ≫ HomologicalComplex.homologyMap fm 0 ≫
      (L.isoHomologyπ₀.inv ≫ ψL) = _
    simp only [Category.assoc]
    rw [← Category.assoc (HomologicalComplex.homologyMap fm 0),
      ← Category.assoc K.isoHomologyπ₀.hom, hπ]
  refine hmid.trans (Fork.IsLimit.hom_ext limL ?_)
  change (φK ≫ HomologicalComplex.cyclesMap fm 0 ≫ ψL) ≫ ιL = g ≫ ιL
  rw [Category.assoc, Category.assoc, hψL, HomologicalComplex.cyclesMap_i,
    ← Category.assoc, K.liftCycles_i, hg]
noncomputable def resComplexH0Iso {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    (U : Opens Y) : (resC I U).homology 0 ≅ (constC Y).obj.obj (op U) :=
  abH0Iso (resC I U) (sec_ι_comp_d_zero I U) (secKernelLimit I U)
noncomputable def rcH0Iso {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    (U : Opens Y) (hconn : IsPreconnected (U : Set Y)) (x : U) :
    (resC I U).homology 0 ≅ cOne :=
  resComplexH0Iso I U ≪≫
    (secFunctor Y U).mapIso (cIsoLC Y cOne) ≪≫
    locConstConnIso U hconn x
lemma resComplexH0Iso_natural {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {U V : Opens Y} (h : U ≤ V) :
    (resComplexH0Iso I V).inv ≫
      HomologicalComplex.homologyMap (rcMap I h) 0 ≫
      (resComplexH0Iso I U).hom = (constC Y).obj.map (homOfLE h).op :=
  abH0IsoNat (rcMap I h) (sec_ι_comp_d_zero I V) (sec_ι_comp_d_zero I U)
    (secKernelLimit I V) (secKernelLimit I U) _
    ((I.ι.f 0).hom.naturality (homOfLE h).op).symm
lemma rcH0_res {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {U V : Opens Y} (h : U ≤ V) (hU : IsPreconnected (U : Set Y))
    (hV : IsPreconnected (V : Set Y)) (x : U) :
    (rcH0Iso I V hV ⟨x.1, h x.2⟩).inv ≫
      HomologicalComplex.homologyMap (rcMap I h) 0 ≫
      (rcH0Iso I U hU x).hom = 𝟙 cOne := by
  let cIso := cIsoLC Y cOne
  have h1 : (rcH0Iso I V hV ⟨x.1, h x.2⟩).inv ≫
      HomologicalComplex.homologyMap (rcMap I h) 0 ≫
      (rcH0Iso I U hU x).hom =
      (locConstConnIso V hV ⟨x.1, h x.2⟩).inv ≫ cIso.inv.hom.app (op V) ≫
        ((resComplexH0Iso I V).inv ≫ HomologicalComplex.homologyMap (rcMap I h) 0 ≫
          (resComplexH0Iso I U).hom) ≫
        cIso.hom.hom.app (op U) ≫ (locConstConnIso U hU x).hom := by
    simp only [rcH0Iso, secFunctor, Iso.trans_inv, Iso.trans_hom, Category.assoc]
    rfl
  rw [h1, resComplexH0Iso_natural I h]
  have hnat : (constC Y).obj.map (homOfLE h).op ≫ cIso.hom.hom.app (op U) =
      cIso.hom.hom.app (op V) ≫ (lcSh Y cOne).obj.map (homOfLE h).op :=
    cIso.hom.hom.naturality (homOfLE h).op
  have hcan : cIso.inv.hom.app (op V) ≫ cIso.hom.hom.app (op V) = 𝟙 _ :=
    congrArg (fun t : lcSh Y cOne ⟶ lcSh Y cOne => t.hom.app (op V))
      cIso.inv_hom_id
  have hstep : cIso.inv.hom.app (op V) ≫ (constC Y).obj.map (homOfLE h).op ≫
      cIso.hom.hom.app (op U) ≫ (locConstConnIso U hU x).hom =
      (lcSh Y cOne).obj.map (homOfLE h).op ≫ (locConstConnIso U hU x).hom :=
    (congrArg (cIso.inv.hom.app (op V) ≫ ·)
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hnat).trans (Category.assoc _ _ _)))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hcan).trans (Category.id_comp _)))
  rw [hstep]; rfl
noncomputable def sheafH0ConnIso (Y : TopCat.{0}) [PreconnectedSpace Y] (y : Y) :
    sheafH Y 0 ≅ cOne :=
  rcH0Iso (stdRes Y) ⊤ isPreconnected_univ ⟨y, trivial⟩
lemma sheafH_unique_succ (Y : TopCat.{0}) [Unique Y] (q : ℕ) :
    IsZero (sheafH Y (q + 1)) := by
  let y₀ : Y := default
  let hstalk : secFunctor Y ⊤ ≅ stalkAt y₀ :=
    NatIso.ofComponents
      (fun G =>
        let PG : TopCat.Presheaf CMod Y := G.obj
        let coc : Cocone ((OpenNhds.inclusion y₀).op ⋙ PG) :=
          { pt := PG.obj (op ⊤)
            ι :=
              { app := fun W =>
                  let Wn : OpenNhds y₀ := unop W
                  PG.map (homOfLE (show (⊤ : Opens Y) ≤ Wn.1 from fun z _ =>
                    (Subsingleton.elim z y₀).symm ▸ Wn.2)).op
                naturality := fun _ _ _ =>
                  (PG.map_comp _ _).symm.trans
                    ((congrArg PG.map (Subsingleton.elim _ _)).trans
                      (Category.comp_id _).symm) } }
        let fInv : TopCat.Presheaf.stalk PG y₀ ⟶ PG.obj (op ⊤) := colimit.desc _ coc
        show PG.obj (op ⊤) ≅ TopCat.Presheaf.stalk PG y₀ from
        { hom := TopCat.Presheaf.germ PG ⊤ y₀ trivial
          inv := fInv
          hom_inv_id := (colimit.ι_desc coc (op (⟨⊤, trivial⟩ : OpenNhds y₀))).trans
            ((congrArg PG.map (Subsingleton.elim _ (𝟙 _))).trans (PG.map_id _))
          inv_hom_id := TopCat.Presheaf.stalk_hom_ext PG fun W hxW =>
            ((Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ _) (colimit.ι_desc coc (op (⟨W, hxW⟩ : OpenNhds y₀)))).trans <|
              TopCat.Presheaf.germ_res PG (homOfLE (show (⊤ : Opens Y) ≤ W from fun z _ =>
                (Subsingleton.elim z y₀).symm ▸ hxW)) y₀ trivial).trans
              (Category.comp_id _).symm })
      (fun η => (TopCat.Presheaf.stalkFunctor_map_germ ⊤ y₀ trivial η.hom).symm)
  have hs := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact
    ((stdRes Y).cocomplex.sc' q (q + 1) (q + 2))).mp ((stdRes Y).exact_succ q) y₀
  have hex : ((resC (stdRes Y) ⊤).sc' q (q + 1) (q + 2)).Exact :=
    ShortComplex.exact_of_iso
      (((stdRes Y).cocomplex.sc' q (q + 1) (q + 2)).mapNatIso hstalk).symm hs
  exact (((resC (stdRes Y) ⊤).exactAt_iff' q (q + 1) (q + 2)
    (by simp) (by simp)).mpr hex).isZero_homology
lemma sheafH_empty (Y : TopCat.{0}) [IsEmpty Y] (q : ℕ) :
    IsZero (sheafH Y q) := by
  have hzX : IsZero ((resC (stdRes Y) ⊤).X q) := by
    have heq : (⊤ : Opens Y) = ⊥ := Opens.ext (Set.eq_empty_of_isEmpty _)
    let G := (stdRes Y).cocomplex.X q
    have hT : IsTerminal (G.obj.obj (op ⊥)) :=
      G.isTerminalOfBotCover (⊥ : Opens Y) (fun _ hx => False.elim hx)
    have hT' : IsTerminal (G.obj.obj (op ⊤)) :=
      IsTerminal.ofIso hT
        { hom := G.obj.map (homOfLE (le_of_eq heq)).op
          inv := G.obj.map (homOfLE (le_of_eq heq.symm)).op
          hom_inv_id := (G.obj.map_comp _ _).symm.trans
            ((congrArg G.obj.map (Subsingleton.elim _ _)).trans (G.obj.map_id _))
          inv_hom_id := (G.obj.map_comp _ _).symm.trans
            ((congrArg G.obj.map (Subsingleton.elim _ _)).trans (G.obj.map_id _)) }
    rw [IsZero.iff_id_eq_zero]
    exact hT'.hom_ext _ _
  exact (HomologicalComplex.ExactAt.of_isZero hzX).isZero_homology
noncomputable def biprodComplex {C : Type*} [Category* C] [Abelian C]
    (K L : CochainComplex C ℕ) : CochainComplex C ℕ :=
  CochainComplex.of
    (fun q => K.X q ⊞ L.X q)
    (fun q => biprod.map (K.d q (q + 1)) (L.d q (q + 1)))
    (fun _ => by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp)
noncomputable def biprodComplexFst {C : Type*} [Category* C] [Abelian C]
    (K L : CochainComplex C ℕ) : biprodComplex K L ⟶ K where
  f _ := biprod.fst
  comm' r s hrs := by have h : r + 1 = s := hrs; subst h; simp [biprodComplex]
noncomputable def biprodComplexSnd {C : Type*} [Category* C] [Abelian C]
    (K L : CochainComplex C ℕ) : biprodComplex K L ⟶ L where
  f _ := biprod.snd
  comm' r s hrs := by have h : r + 1 = s := hrs; subst h; simp [biprodComplex]
noncomputable def biprodComplexInl {C : Type*} [Category* C] [Abelian C]
    (K L : CochainComplex C ℕ) : K ⟶ biprodComplex K L where
  f _ := biprod.inl
  comm' r s hrs := by have h : r + 1 = s := hrs; subst h; simp [biprodComplex]
noncomputable def biprodComplexInr {C : Type*} [Category* C] [Abelian C]
    (K L : CochainComplex C ℕ) : L ⟶ biprodComplex K L where
  f _ := biprod.inr
  comm' r s hrs := by have h : r + 1 = s := hrs; subst h; simp [biprodComplex]
noncomputable def biprodComplexHomologyIso {C : Type*} [Category* C] [Abelian C]
    (K L : CochainComplex C ℕ) (q : ℕ) :
    (biprodComplex K L).homology q ≅ K.homology q ⊞ L.homology q where
  hom := biprod.lift (HomologicalComplex.homologyMap (biprodComplexFst K L) q)
    (HomologicalComplex.homologyMap (biprodComplexSnd K L) q)
  inv := biprod.desc (HomologicalComplex.homologyMap (biprodComplexInl K L) q)
    (HomologicalComplex.homologyMap (biprodComplexInr K L) q)
  hom_inv_id := by
    rw [biprod.lift_desc, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_add]
    have h : biprodComplexFst K L ≫ biprodComplexInl K L +
        biprodComplexSnd K L ≫ biprodComplexInr K L = 𝟙 _ :=
      HomologicalComplex.Hom.ext <| funext fun _ => biprod.total
    rw [h, HomologicalComplex.homologyMap_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
        biprod.lift_fst, biprod.lift_snd, Category.id_comp, biprod.inl_fst, biprod.inl_snd,
        biprod.inr_fst, biprod.inr_snd, ← HomologicalComplex.homologyMap_comp]
    · rw [show biprodComplexInl K L ≫ biprodComplexFst K L = 𝟙 K from
        HomologicalComplex.Hom.ext (funext fun _ => biprod.inl_fst),
        HomologicalComplex.homologyMap_id]
    · rw [show biprodComplexInl K L ≫ biprodComplexSnd K L = 0 from
        HomologicalComplex.Hom.ext (funext fun _ => biprod.inl_snd),
        HomologicalComplex.homologyMap_zero]
    · rw [show biprodComplexInr K L ≫ biprodComplexFst K L = 0 from
        HomologicalComplex.Hom.ext (funext fun _ => biprod.inr_fst),
        HomologicalComplex.homologyMap_zero]
    · rw [show biprodComplexInr K L ≫ biprodComplexSnd K L = 𝟙 L from
        HomologicalComplex.Hom.ext (funext fun _ => biprod.inr_snd),
        HomologicalComplex.homologyMap_id]
noncomputable def abMvSC {C : Type*} [Category* C] [Abelian C]
    {K₀ K₁ K₂ K₃ : CochainComplex C ℕ}
    (a₁ : K₀ ⟶ K₁) (a₂ : K₀ ⟶ K₂) (b₁ : K₁ ⟶ K₃) (b₂ : K₂ ⟶ K₃)
    (hab : ∀ q, a₁.f q ≫ b₁.f q = a₂.f q ≫ b₂.f q) :
    ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk
    ({ f := fun q => biprod.lift (a₁.f q) (a₂.f q)
       comm' := fun p q h => by
         cases (h : p + 1 = q); dsimp [biprodComplex]
         apply biprod.hom_ext
         · simp [a₁.comm p (p + 1)]
         · simp [a₂.comm p (p + 1)] } :
      K₀ ⟶ biprodComplex K₁ K₂)
    ({ f := fun q => biprod.desc (b₁.f q) (-b₂.f q)
       comm' := fun p q h => by
         cases (h : p + 1 = q); dsimp [biprodComplex]
         apply biprod.hom_ext'
         · simp [b₁.comm p (p + 1)]
         · simp [b₂.comm p (p + 1)] } :
      biprodComplex K₁ K₂ ⟶ K₃)
    (HomologicalComplex.Hom.ext <| funext fun q => by
      change biprod.lift (a₁.f q) (a₂.f q) ≫ biprod.desc (b₁.f q) (-b₂.f q) = 0
      rw [biprod.lift_desc, Preadditive.comp_neg, hab q, add_neg_cancel])
noncomputable def abMvSCMap {C : Type*} [Category* C] [Abelian C]
    {K₀ K₁ K₂ K₃ L₀ L₁ L₂ L₃ : CochainComplex C ℕ}
    {a₁ : K₀ ⟶ K₁} {a₂ : K₀ ⟶ K₂} {b₁ : K₁ ⟶ K₃} {b₂ : K₂ ⟶ K₃}
    {hab : ∀ q, a₁.f q ≫ b₁.f q = a₂.f q ≫ b₂.f q}
    {a₁' : L₀ ⟶ L₁} {a₂' : L₀ ⟶ L₂} {b₁' : L₁ ⟶ L₃} {b₂' : L₂ ⟶ L₃}
    {hab' : ∀ q, a₁'.f q ≫ b₁'.f q = a₂'.f q ≫ b₂'.f q}
    (t₀ : K₀ ⟶ L₀) (t₁ : K₁ ⟶ L₁) (t₂ : K₂ ⟶ L₂) (t₃ : K₃ ⟶ L₃)
    (hc1 : ∀ q, t₀.f q ≫ a₁'.f q = a₁.f q ≫ t₁.f q)
    (hc2 : ∀ q, t₀.f q ≫ a₂'.f q = a₂.f q ≫ t₂.f q)
    (hd1 : ∀ q, t₁.f q ≫ b₁'.f q = b₁.f q ≫ t₃.f q)
    (hd2 : ∀ q, t₂.f q ≫ b₂'.f q = b₂.f q ≫ t₃.f q) :
    abMvSC a₁ a₂ b₁ b₂ hab ⟶ abMvSC a₁' a₂' b₁' b₂' hab' where
  τ₁ := t₀
  τ₂ := ({ f := fun q => biprod.map (t₁.f q) (t₂.f q)
           comm' := fun p q h => by
             cases (h : p + 1 = q); dsimp only [biprodComplex]
             rw [CochainComplex.of_d, CochainComplex.of_d]
             apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp } :
          biprodComplex K₁ K₂ ⟶ biprodComplex L₁ L₂)
  τ₃ := t₃
  comm₁₂ := HomologicalComplex.Hom.ext <| funext fun q => by
    change t₀.f q ≫ biprod.lift _ _ = biprod.lift _ _ ≫ biprod.map _ _
    apply biprod.hom_ext <;>
      simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, biprod.map_fst,
        biprod.map_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc, hc1 q, hc2 q]
  comm₂₃ := HomologicalComplex.Hom.ext <| funext fun q => by
    change biprod.map _ _ ≫ biprod.desc _ _ = biprod.desc _ _ ≫ t₃.f q
    apply biprod.hom_ext' <;>
      simp only [biprod.inl_map_assoc, biprod.inr_map_assoc, biprod.inl_desc, biprod.inr_desc,
        biprod.inl_desc_assoc, biprod.inr_desc_assoc, Preadditive.comp_neg, Preadditive.neg_comp,
        hd1 q, hd2 q]
lemma rcMap_f_eq {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {W₁ W₂ W₃ W₄ : Opens Y} (h₁ : W₂ ≤ W₁) (h₂ : W₄ ≤ W₂) (h₃ : W₃ ≤ W₁) (h₄ : W₄ ≤ W₃)
    (q : ℕ) :
    (rcMap I h₁).f q ≫ (rcMap I h₂).f q = (rcMap I h₃).f q ≫ (rcMap I h₄).f q :=
  ((I.cocomplex.X q).obj.map_comp _ _).symm.trans
    ((congrArg (I.cocomplex.X q).obj.map (Subsingleton.elim _ _)).trans
      ((I.cocomplex.X q).obj.map_comp _ _))
noncomputable def mvShortComplex {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    (U V : Opens Y) : ShortComplex (CochainComplex CMod ℕ) :=
  abMvSC (rcMap I (le_sup_left : U ≤ U ⊔ V)) (rcMap I (le_sup_right : V ≤ U ⊔ V))
    (rcMap I (inf_le_left : U ⊓ V ≤ U)) (rcMap I (inf_le_right : U ⊓ V ≤ V))
    (rcMap_f_eq I _ _ _ _)
lemma mvShortComplex_shortExact {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    (U V : Opens Y) : (mvShortComplex I U V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact; intro q
  have : Injective (I.cocomplex.X q) := I.injective q
  exact sections_mayerVietoris_shortExact (I.cocomplex.X q) U V
noncomputable def mvShortComplexMap {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {U V U' V' : Opens Y} (hU : U' ≤ U) (hV : V' ≤ V) :
    mvShortComplex I U V ⟶ mvShortComplex I U' V' :=
  abMvSCMap (rcMap I (sup_le_sup hU hV)) (rcMap I hU) (rcMap I hV) (rcMap I (inf_le_inf hU hV))
    (rcMap_f_eq I _ _ _ _) (rcMap_f_eq I _ _ _ _)
    (rcMap_f_eq I _ _ _ _) (rcMap_f_eq I _ _ _ _)
noncomputable def clPush {Y : TopCat.{0}} (S : Set Y) : CSheaf Y :=
  (TopCat.Sheaf.pushforward CMod (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).obj
    (constC (TopCat.of S))
noncomputable def toClPush {Y : TopCat.{0}} (S : Set Y) :
    constC Y ⟶ clPush S :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction CMod
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).homEquiv _ _
    (pbCIso (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom
lemma closedPush_sections_isZero {Y : TopCat.{0}} (S : Set Y) (W : Opens Y)
    (hdisj : ∀ x ∈ S, x ∉ W) : IsZero ((clPush S).obj.obj (op W)) := by
  let W₀ : Opens (TopCat.of S) :=
    ⟨Subtype.val ⁻¹' (W : Set Y), W.2.preimage continuous_subtype_val⟩
  have : IsEmpty W₀ := ⟨fun z => hdisj z.1.1 z.1.2 z.2⟩
  have hz : IsZero ((lcSh (TopCat.of S) cOne).obj.obj (op W₀)) := by
    rw [IsZero.iff_id_eq_zero]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro g
    apply LocallyConstant.ext; intro z; exact False.elim (IsEmpty.false z)
  exact IsZero.of_iso hz
    ((secFunctor (TopCat.of S) W₀).mapIso (cIsoLC (TopCat.of S) cOne))
lemma closedOpen_shortExact {Y : TopCat.{0}} (S : Set Y) (hS : IsClosed S)
    (hbasis : ∀ x : S, ∀ W : Opens Y, x.1 ∈ W →
      ∃ W' : Opens Y, W' ≤ W ∧ x.1 ∈ W' ∧
        IsPreconnected ((Subtype.val ⁻¹' (W' : Set Y)) : Set S)) :
    let O : Opens Y := ⟨Sᶜ, hS.isOpen_compl⟩
    (ShortComplex.mk
      (freeOpenMap (le_top : O ≤ ⊤) ≫ (foTopIso Y).hom)
      (toClPush S)
      (by
        have hz := closedPush_sections_isZero S ⟨Sᶜ, hS.isOpen_compl⟩ (fun _ hx h => h hx)
        apply (foEquiv ⟨Sᶜ, hS.isOpen_compl⟩ (clPush S)).injective
        rw [map_zero]
        exact congrArg (fun t : (clPush S).obj.obj (op ⟨Sᶜ, hS.isOpen_compl⟩) ⟶ _ => t _)
          (hz.eq_of_src (𝟙 _) 0))).ShortExact := by
  intro O
  apply shortExact_of_stalk
  intro x
  by_cases hxS : x ∈ S
  · have hz₁ := freeOpenStalk_isZero_of_notMem O (fun h => h hxS)
    let xS : S := ⟨x, hxS⟩
    let k : TopCat.of S ⟶ Y := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let P := (TopCat.Sheaf.pushforward CMod k).obj (lcSh (TopCat.of S) cOne)
    let eC : (stalkAt x).obj (constC Y) ≅ cOne :=
      (stalkAt x).mapIso (cIsoLC Y cOne) ≪≫ lcStIso Y cOne x
    let PP : TopCat.Presheaf CMod Y := P.obj
    let coc : Cocone ((OpenNhds.inclusion x).op ⋙ PP) :=
      { pt := cOne
        ι :=
          { app := fun W =>
              let Wn : OpenNhds x := unop W
              let WS : Opens (TopCat.of S) :=
                ⟨Subtype.val ⁻¹' (Wn.1 : Set Y), Wn.1.2.preimage continuous_subtype_val⟩
              show PP.obj (op Wn.1) ⟶ cOne from
                locConstEval (Y := TopCat.of S) (M := cOne) WS ⟨xS, Wn.2⟩
            naturality := fun _ _ _ => (Category.comp_id _).symm } }
    let evPush : (stalkAt x).obj P ≅ cOne :=
      { hom := colimit.desc _ coc
        inv := lcCt ⊤ ≫ TopCat.Presheaf.germ P.obj ⊤ x trivial
        hom_inv_id := by
          apply TopCat.Presheaf.stalk_hom_ext; intro W hxW
          obtain ⟨W', hW'W, hxW', hconn⟩ := hbasis xS W hxW
          have : PreconnectedSpace (Subtype.val ⁻¹' (W' : Set Y) : Set S) :=
            Subtype.preconnectedSpace hconn
          let UW : Opens (TopCat.of S) :=
            ⟨Subtype.val ⁻¹' (W : Set Y), W.2.preimage continuous_subtype_val⟩
          let UW' : Opens (TopCat.of S) :=
            ⟨Subtype.val ⁻¹' (W' : Set Y), W'.2.preimage continuous_subtype_val⟩
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro (g : LocallyConstant UW cOne)
          have : PreconnectedSpace UW' := Subtype.preconnectedSpace hconn
          have hsub : (UW' : Set S) ⊆ (UW : Set S) := fun _ hy => hW'W hy
          have hconst : P.obj.map (homOfLE hW'W).op g = lcCt UW' (g.toFun ⟨xS, hxW⟩) :=
            LocallyConstant.ext fun z =>
              (lcComap (Set.inclusion hsub) (continuous_inclusion hsub)
                g).2.apply_eq_of_preconnectedSpace z ⟨xS, hxW'⟩
          have hev : (colimit.desc _ coc) (TopCat.Presheaf.germ P.obj W x hxW g) =
              g.toFun ⟨xS, hxW⟩ :=
            ConcreteCategory.congr_hom (colimit.ι_desc coc (op (⟨W, hxW⟩ : OpenNhds x))) g
          change TopCat.Presheaf.germ P.obj ⊤ x trivial (lcCt ⊤ ((colimit.desc _ coc)
            (TopCat.Presheaf.germ P.obj W x hxW g))) = TopCat.Presheaf.germ P.obj W x hxW g
          rw [hev]
          exact (TopCat.Presheaf.germ_res_apply P.obj (homOfLE (le_top : W' ≤ ⊤)) x hxW'
            (lcCt ⊤ (g.toFun ⟨xS, hxW⟩))).symm.trans
            ((congrArg (TopCat.Presheaf.germ P.obj W' x hxW') hconst.symm).trans
              (TopCat.Presheaf.germ_res_apply P.obj (homOfLE hW'W) x hxW' g))
        inv_hom_id := (Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (colimit.ι_desc coc (op (⟨⊤, trivial⟩ : OpenNhds x)))) }
    let e₃ : (stalkAt x).obj (clPush S) ≅ cOne :=
      (stalkAt x).mapIso ((TopCat.Sheaf.pushforward CMod k).mapIso
        (cIsoLC (TopCat.of S) cOne)) ≪≫ evPush
    have hg : eC.inv ≫ (stalkAt x).map (toClPush S) ≫ e₃.hom = 𝟙 cOne := by
      have hc : toClPush S =
          (cIsoLC Y cOne).hom ≫ lcPbMap k cOne ≫
            (TopCat.Sheaf.pushforward CMod k).map
              (cIsoLC (TopCat.of S) cOne).inv :=
        pbC_adj k
      have hmid : (stalkAt x).map (cIsoLC Y cOne).inv ≫
          (stalkAt x).map (toClPush S) ≫ e₃.hom =
          (stalkAt x).map (lcPbMap k cOne) ≫ evPush.hom := by
        let F := stalkAt x
        let Pk : CSheaf (TopCat.of S) ⥤ CSheaf Y := TopCat.Sheaf.pushforward CMod k
        let cY := cIsoLC Y cOne
        let cS := cIsoLC (TopCat.of S) cOne
        have hstep1 : F.map (toClPush S) =
            F.map cY.hom ≫ F.map (lcPbMap k cOne) ≫ F.map (Pk.map cS.inv) :=
          (congrArg F.map hc).trans
            ((F.map_comp _ _).trans (congrArg (_ ≫ ·) (F.map_comp _ _)))
        have hcanY : F.map cY.inv ≫ F.map cY.hom = 𝟙 _ :=
          (F.map_comp _ _).symm.trans ((congrArg F.map cY.inv_hom_id).trans (F.map_id _))
        have hcanS : F.map (Pk.map cS.inv) ≫ F.map (Pk.map cS.hom) = 𝟙 _ :=
          (F.map_comp _ _).symm.trans
            ((congrArg F.map ((Pk.map_comp _ _).symm.trans
              ((congrArg Pk.map cS.inv_hom_id).trans (Pk.map_id _)))).trans (F.map_id _))
        change F.map cY.inv ≫ F.map (toClPush S) ≫ F.map (Pk.map cS.hom) ≫ evPush.hom = _
        rw [hstep1]
        refine (Category.assoc (F.map cY.inv) _ _).symm.trans ?_
        refine (congrArg (· ≫ _) ((Category.assoc (F.map cY.inv) (F.map cY.hom) _).symm.trans
          ((congrArg (· ≫ _) hcanY).trans (Category.id_comp _)))).trans ?_
        refine (Category.assoc (F.map (lcPbMap k cOne)) _ _).trans
          (congrArg (F.map (lcPbMap k cOne) ≫ ·) ?_)
        exact (Category.assoc _ _ evPush.hom).symm.trans
          ((congrArg (· ≫ evPush.hom) hcanS).trans (Category.id_comp _))
      change ((lcStIso Y cOne x).inv ≫
        (stalkAt x).map (cIsoLC Y cOne).inv) ≫ _ = _
      rw [Category.assoc, hmid]
      exact (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
        (TopCat.Presheaf.stalkFunctor_map_germ_assoc ⊤ x trivial
          (lcPbMap k cOne).hom evPush.hom).trans <|
        congrArg (_ ≫ ·) (colimit.ι_desc coc (op (⟨⊤, trivial⟩ : OpenNhds x)))
    have : IsIso ((stalkAt x).map (toClPush S)) := by
      have h1 : IsIso (eC.inv ≫ (stalkAt x).map (toClPush S) ≫ e₃.hom) :=
        hg.symm ▸ inferInstanceAs (IsIso (𝟙 cOne))
      have h2 : IsIso ((stalkAt x).map (toClPush S) ≫ e₃.hom) :=
        @IsIso.of_isIso_comp_left _ _ _ _ _ eC.inv _ (Iso.isIso_inv eC) h1
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ e₃.hom (Iso.isIso_hom e₃) h2
    exact @shortExact_of_isZero_X₁_iso_g _ hz₁ this
  · have hxO : x ∈ O := hxS
    have hz₃ : IsZero ((stalkAt x).obj (clPush S)) := by
      rw [IsZero.iff_id_eq_zero]
      refine TopCat.Presheaf.stalk_hom_ext (clPush S).obj fun W hxW => ?_
      let W' : Opens Y := W ⊓ O
      have hzW' := closedPush_sections_isZero S W' (fun _ h1 h2 => h2.2 h1)
      have hg0 : TopCat.Presheaf.germ (clPush S).obj W x hxW = 0 :=
        (TopCat.Presheaf.germ_res (clPush S).obj
          (homOfLE (inf_le_left : W' ≤ W)) x ⟨hxW, hxO⟩).symm.trans
          ((congrArg (_ ≫ ·) (hzW'.eq_of_src _ 0)).trans comp_zero)
      exact (Category.comp_id _).trans (hg0.trans comp_zero.symm)
    have hfi : IsIso ((stalkAt x).map
        (freeOpenMap (le_top : O ≤ ⊤) ≫ (foTopIso Y).hom)) := by
      rw [(stalkAt x).map_comp, freeOpenStalk_map_eq (le_top : O ≤ ⊤) hxO]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _
        (@IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) (Iso.isIso_inv _))
        (Iso.isIso_hom ((stalkAt x).mapIso (foTopIso Y)))
    exact @shortExact_of_isZero_X₃_iso_f _ hz₃ hfi
noncomputable def hcNext {Y : TopCat.{0}} (A : CSheaf Y)
    (I : InjectiveResolution (constC Y)) (q : ℕ) :
    ModuleCat.of ℂ (A ⟶ I.cocomplex.X q) ⟶ ModuleCat.of ℂ (A ⟶ I.cocomplex.X (q + 1)) :=
  ModuleCat.ofHom
    { toFun := fun φ => φ ≫ I.cocomplex.d q (q + 1)
      map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun _ _ => Linear.smul_comp _ _ _ _ _ _ }
noncomputable def homC {Y : TopCat.{0}} (A : CSheaf Y)
    (I : InjectiveResolution (constC Y)) : CochainComplex CMod ℕ :=
  CochainComplex.of
    (fun q => ModuleCat.of ℂ (A ⟶ I.cocomplex.X q))
    (hcNext A I)
    (fun q => by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
      change (φ ≫ I.cocomplex.d q (q + 1)) ≫ I.cocomplex.d (q + 1) (q + 1 + 1) = 0
      rw [Category.assoc, I.cocomplex.d_comp_d, comp_zero])
lemma hc_d {Y : TopCat.{0}} (A : CSheaf Y) (I : InjectiveResolution (constC Y))
    (p : ℕ) (φ : A ⟶ I.cocomplex.X p) :
    (homC A I).d p (p + 1) φ = φ ≫ I.cocomplex.d p (p + 1) := by
  have h : (homC A I).d p (p + 1) = hcNext A I p :=
    CochainComplex.of_d (fun q => ModuleCat.of ℂ (A ⟶ I.cocomplex.X q)) (hcNext A I) p
  rw [h]; rfl
noncomputable def excSC {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    (S : Set Y) (hS : IsClosed S) : ShortComplex (CochainComplex CMod ℕ) :=
  let O : Opens Y := ⟨Sᶜ, hS.isOpen_compl⟩
  ShortComplex.mk
    ({ f := fun q => ModuleCat.ofHom
         { toFun := fun φ =>
             foEquiv ⊤ (I.cocomplex.X q)
               ((foTopIso Y).hom ≫ toClPush S ≫ φ)
           map_add' := fun a b =>
             (congrArg (foEquiv ⊤ (I.cocomplex.X q))
               ((congrArg ((foTopIso Y).hom ≫ ·)
                 (Preadditive.comp_add _ _ _ (toClPush S) a b)).trans
                 (Preadditive.comp_add _ _ _ (foTopIso Y).hom _ _))).trans
               (map_add _ _ _)
           map_smul' := fun c a =>
             (congrArg (foEquiv ⊤ (I.cocomplex.X q))
               ((congrArg ((foTopIso Y).hom ≫ ·)
                 (Linear.comp_smul _ _ _ (toClPush S) c a)).trans
                 (Linear.comp_smul _ _ _ (foTopIso Y).hom c _))).trans
               (map_smul _ _ _) }
       comm' := fun p q h => by
         subst h
         apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
         let d0 := I.cocomplex.d p (p + 1)
         symm
         change foEquiv ⊤ _ ((foTopIso Y).hom ≫ toClPush S ≫
             ((homC (clPush S) I).d p (p + 1)) φ) =
           d0.hom.app (op ⊤) (foEquiv ⊤ _
             ((foTopIso Y).hom ≫ toClPush S ≫ φ))
         rw [hc_d (clPush S) I p φ]
         change foEquiv ⊤ _ ((foTopIso Y).hom ≫ toClPush S ≫
             (φ ≫ d0)) = _
         have ha : (foTopIso Y).hom ≫ toClPush S ≫ φ ≫ d0 =
             ((foTopIso Y).hom ≫ toClPush S ≫ φ) ≫ d0 :=
           ((Category.assoc _ _ d0).trans (congrArg (_ ≫ ·) (Category.assoc _ φ d0))).symm
         rw [ha]; rfl } :
      homC (clPush S) I ⟶ resC I ⊤)
    (rcMap I (le_top : O ≤ ⊤))
    (by
      apply HomologicalComplex.Hom.ext; funext q
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
      change (I.cocomplex.X q).obj.map (homOfLE (le_top : O ≤ ⊤)).op
        (foEquiv ⊤ _ ((foTopIso Y).hom ≫ toClPush S ≫ φ)) = 0
      rw [← freeOpenHomEquiv_precomp]
      let a0 := freeOpenMap (le_top : O ≤ ⊤)
      let b0 := (foTopIso Y).hom
      let c0 := toClPush S
      have hassoc : a0 ≫ b0 ≫ c0 ≫ (φ : clPush S ⟶ I.cocomplex.X q) =
          (a0 ≫ b0 ≫ c0) ≫ φ :=
        ((Category.assoc a0 (b0 ≫ c0) φ).trans
          (congrArg (a0 ≫ ·) (Category.assoc b0 c0 φ))).symm
      have h0 : a0 ≫ b0 ≫ c0 = 0 := by
        have hz := closedPush_sections_isZero S O (fun _ hx h => h hx)
        apply (foEquiv O (clPush S)).injective
        rw [map_zero]
        exact congrArg (fun t : (clPush S).obj.obj (op O) ⟶ _ => t _)
          (hz.eq_of_src (𝟙 _) 0)
      exact (congrArg (foEquiv O (I.cocomplex.X q))
        (hassoc.trans ((congrArg (· ≫ (φ : clPush S ⟶ I.cocomplex.X q)) h0).trans
          zero_comp))).trans (map_zero _))
lemma excSC_se {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    (S : Set Y) (hS : IsClosed S)
    (hbasis : ∀ x : S, ∀ W : Opens Y, x.1 ∈ W →
      ∃ W' : Opens Y, W' ≤ W ∧ x.1 ∈ W' ∧
        IsPreconnected ((Subtype.val ⁻¹' (W' : Set Y)) : Set S)) :
    (excSC I S hS).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  have : Injective (I.cocomplex.X q) := I.injective q
  have h := hom_injective_shortExact (closedOpen_shortExact S hS hbasis) (I.cocomplex.X q)
  let O : Opens Y := ⟨Sᶜ, hS.isOpen_compl⟩
  let e₂ : ModuleCat.of ℂ (constC Y ⟶ I.cocomplex.X q) ≅ (I.cocomplex.X q).obj.obj (op ⊤) :=
    (LinearEquiv.toModuleIso
      { toFun := fun ψ => foEquiv ⊤ _ ((foTopIso Y).hom ≫ ψ)
        invFun := fun s => (foTopIso Y).inv ≫ (foEquiv ⊤ _).symm s
        left_inv := fun ψ => by simp
        right_inv := fun s => by simp
        map_add' := fun _ _ => by simp [Preadditive.comp_add]
        map_smul' := fun _ _ => by simp [Linear.comp_smul] })
  let e₃ := (foEquiv O (I.cocomplex.X q)).toModuleIso
  refine ShortComplex.shortExact_of_iso ?_ h
  refine ShortComplex.isoMk (Iso.refl _) e₂ e₃ ?_ ?_
  · exact (Category.id_comp _).symm
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro (ψ : constC Y ⟶ I.cocomplex.X q)
    change (I.cocomplex.X q).obj.map (homOfLE (le_top : O ≤ ⊤)).op
        (foEquiv ⊤ (I.cocomplex.X q) ((foTopIso Y).hom ≫ ψ)) =
      foEquiv O (I.cocomplex.X q)
        ((freeOpenMap (le_top : O ≤ ⊤) ≫ (foTopIso Y).hom) ≫ ψ)
    rw [Category.assoc, freeOpenHomEquiv_precomp]
lemma glue_injective_sections {Y : TopCat.{0}} (E : CSheaf Y) [Injective E]
    (U V : Opens Y) (sU : E.obj.obj (op U)) (sV : E.obj.obj (op V))
    (heq : E.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op sU =
      E.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op sV) :
    ∃ s : E.obj.obj (op (U ⊔ V)),
      E.obj.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op s = sU ∧
      E.obj.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op s = sV := by
  have hSE := sections_mayerVietoris_shortExact E U V
  let p : (E.obj.obj (op U) ⊞ E.obj.obj (op V) : CMod) :=
    (ModuleCat.biprodIsoProd (E.obj.obj (op U)) (E.obj.obj (op V))).inv (sU, sV)
  let EU : CMod := E.obj.obj (op U)
  let EV : CMod := E.obj.obj (op V)
  have hfst : (biprod.fst : EU ⊞ EV ⟶ EU) p = sU :=
    ConcreteCategory.congr_hom (ModuleCat.biprodIsoProd_inv_comp_fst EU EV)
      ((sU, sV) : ModuleCat.of ℂ (EU × EV))
  have hsnd : (biprod.snd : EU ⊞ EV ⟶ EV) p = sV :=
    ConcreteCategory.congr_hom (ModuleCat.biprodIsoProd_inv_comp_snd EU EV)
      ((sU, sV) : ModuleCat.of ℂ (EU × EV))
  have hgp : (biprod.desc (E.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
      (-E.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op)) p = 0 := by
    let inlE : EU ⟶ EU ⊞ EV := biprod.inl
    let inrE : EV ⟶ EU ⊞ EV := biprod.inr
    have hsplit : p = inlE sU + inrE sV := by
      have hid := ConcreteCategory.congr_hom
        (biprod.total : (biprod.fst : EU ⊞ EV ⟶ EU) ≫ inlE +
          (biprod.snd : EU ⊞ EV ⟶ EV) ≫ inrE = 𝟙 (EU ⊞ EV)) p
      exact hid.symm.trans (congrArg₂ (· + ·) (congrArg inlE hfst) (congrArg inrE hsnd))
    rw [hsplit, map_add]
    have h1 := ConcreteCategory.congr_hom
      (biprod.inl_desc (E.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
        (-E.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op)) sU
    have h2 := ConcreteCategory.congr_hom
      (biprod.inr_desc (E.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
        (-E.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op)) sV
    exact (congrArg₂ (· + ·) h1 h2).trans ((sub_eq_add_neg _ _).symm.trans (sub_eq_zero.mpr heq))
  obtain ⟨s, hs⟩ := (ShortComplex.moduleCat_exact_iff _).mp hSE.exact p hgp
  refine ⟨s, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom
      (biprod.lift_fst (E.obj.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
        (E.obj.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op)) s).symm.trans
      ((congrArg (biprod.fst : EU ⊞ EV ⟶ EU) hs).trans hfst)
  · exact (ConcreteCategory.congr_hom
      (biprod.lift_snd (E.obj.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
        (E.obj.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op)) s).symm.trans
      ((congrArg (biprod.snd : EU ⊞ EV ⟶ EV) hs).trans hsnd)
lemma eq_of_restrict_sup {Y : TopCat.{0}} (E : CSheaf Y) [Injective E]
    (U V : Opens Y) (s₁ s₂ : E.obj.obj (op (U ⊔ V)))
    (hU : E.obj.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op s₁ =
      E.obj.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op s₂)
    (hV : E.obj.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op s₁ =
      E.obj.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op s₂) : s₁ = s₂ := by
  have hSE := sections_mayerVietoris_shortExact E U V
  have hm : Mono (biprod.lift (E.obj.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
      (E.obj.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op)) := hSE.mono_f
  refine ((ModuleCat.mono_iff_injective _).mp hm) ?_
  let e := ModuleCat.biprodIsoProd (E.obj.obj (op U)) (E.obj.obj (op V))
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  exact Prod.ext
    ((ConcreteCategory.congr_hom (biprod.lift_fst _ _) s₁).trans
      (hU.trans (ConcreteCategory.congr_hom (biprod.lift_fst _ _) s₂).symm))
    ((ConcreteCategory.congr_hom (biprod.lift_snd _ _) s₁).trans
      (hV.trans (ConcreteCategory.congr_hom (biprod.lift_snd _ _) s₂).symm))
abbrev unitI : Set ℝ := Set.Icc (0 : ℝ) 1
def u0 : unitI := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
def u1 : unitI := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
noncomputable def prodI (Y : TopCat.{0}) : TopCat.{0} := TopCat.of (Y × unitI)
noncomputable def prI (Y : TopCat.{0}) : prodI Y ⟶ Y :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
noncomputable def inlI (Y : TopCat.{0}) (t : unitI) : Y ⟶ prodI Y :=
  TopCat.ofHom ⟨fun y => (y, t), continuous_id.prodMk continuous_const⟩
def prodOpen {Y : TopCat.{0}} (U : Opens Y) (A : Opens (TopCat.of unitI)) : Opens (prodI Y) :=
  ⟨(U : Set Y) ×ˢ (A : Set unitI), U.2.prod A.2⟩
def ivlSub (a b : ℝ) : Set unitI := {t : unitI | a ≤ t.1 ∧ t.1 ≤ b}
def openIvl (a b : ℝ) : Opens (TopCat.of unitI) :=
  ⟨{t : unitI | a < t.1 ∧ t.1 < b},
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)⟩
lemma pconn_ivl (a b : ℝ) : _root_.IsPreconnected (openIvl a b : Set unitI) := by
  have hpc : _root_.IsPreconnected (Set.Icc (0 : ℝ) 1 ∩ Set.Ioo a b) :=
    ((convex_Icc 0 1).inter (convex_Ioo a b)).isPreconnected
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1 ∩ Set.Ioo a b : Set ℝ) :=
    Subtype.preconnectedSpace hpc
  let f : (Set.Icc (0 : ℝ) 1 ∩ Set.Ioo a b : Set ℝ) → unitI := fun z => ⟨z.1, z.2.1⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have him : Set.range f = (openIvl a b : Set unitI) := by
    ext t; exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2.2, fun ht => ⟨⟨t.1, t.2, ht⟩, rfl⟩⟩
  rw [← him]
  exact isPreconnected_range hf
lemma openIvl_widen {A : Opens (TopCat.of unitI)} {a b : ℝ}
    (h : ivlSub a b ⊆ (A : Set unitI)) :
    ∃ ε : ℝ, 0 < ε ∧ openIvl (a - ε) (b + ε) ≤ A := by
  have : CompactSpace unitI := isCompact_iff_compactSpace.mp isCompact_Icc
  let K : Set unitI := (A : Set unitI)ᶜ
  have hK : IsCompact K := A.2.isClosed_compl.isCompact
  by_cases hne : K.Nonempty
  · let g : unitI → ℝ := fun t => max (a - t.1) (t.1 - b)
    have hg : Continuous g :=
      (continuous_const.sub continuous_subtype_val).max
        (continuous_subtype_val.sub continuous_const)
    obtain ⟨t₀, ht₀K, ht₀min⟩ := hK.exists_isMinOn hne hg.continuousOn
    have hpos : 0 < g t₀ := by
      by_contra hle
      push Not at hle
      have h1 : a - t₀.1 ≤ 0 := (le_max_left _ _).trans hle
      have h2 : t₀.1 - b ≤ 0 := (le_max_right _ _).trans hle
      exact ht₀K (h ⟨by linarith, by linarith⟩)
    refine ⟨g t₀, hpos, fun t ht => ?_⟩
    by_contra htK
    have hgt : g t₀ ≤ g t := ht₀min htK
    have ht1 : a - g t₀ < t.1 := ht.1
    have ht2 : t.1 < b + g t₀ := ht.2
    exact not_lt_of_ge hgt (max_lt (by linarith) (by linarith))
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    exact ⟨1, zero_lt_one, fun t _ => show t ∈ (A : Set unitI) from hne.symm ▸ Set.mem_univ t⟩
lemma cocycle_local_exact {Z : TopCat.{0}} (J : InjectiveResolution (constC Z))
    (k : ℕ) (z : Z) (Ω : Opens Z) (hz : z ∈ Ω)
    (s : (J.cocomplex.X (k + 1)).obj.obj (op Ω))
    (hs : (J.cocomplex.d (k + 1) (k + 2)).hom.app (op Ω) s = 0) :
    ∃ (Ω' : Opens Z) (hle : Ω' ≤ Ω), z ∈ Ω' ∧
      ∃ u : (J.cocomplex.X k).obj.obj (op Ω'),
        (J.cocomplex.d k (k + 1)).hom.app (op Ω') u =
          (J.cocomplex.X (k + 1)).obj.map (homOfLE hle).op s := by
  have hex := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp (J.exact_succ k) z
  let P0 : TopCat.Presheaf CMod Z := (J.cocomplex.X k).obj
  let P1 : TopCat.Presheaf CMod Z := (J.cocomplex.X (k + 1)).obj
  let P2 : TopCat.Presheaf CMod Z := (J.cocomplex.X (k + 2)).obj
  have hgs : (stalkAt z).map (J.cocomplex.d (k + 1) (k + 2))
      (TopCat.Presheaf.germ P1 Ω z hz s) = 0 :=
    (ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkFunctor_map_germ Ω z hz (J.cocomplex.d (k + 1) (k + 2)).hom) s).trans
      ((congrArg (TopCat.Presheaf.germ P2 Ω z hz) hs).trans (map_zero _))
  obtain ⟨g₀, hg₀⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex _ hgs
  obtain ⟨Ω₁, hz₁, u₁, rfl⟩ := TopCat.Presheaf.exists_germ_eq P0 g₀
  let Ω₂ : Opens Z := Ω₁ ⊓ Ω
  have hz₂ : z ∈ Ω₂ := ⟨hz₁, hz⟩
  have hge : TopCat.Presheaf.germ P1 Ω₂ z hz₂
      ((J.cocomplex.d k (k + 1)).hom.app (op Ω₂)
        (P0.map (homOfLE (inf_le_left : Ω₂ ≤ Ω₁)).op u₁)) =
      TopCat.Presheaf.germ P1 Ω₂ z hz₂
        (P1.map (homOfLE (inf_le_right : Ω₂ ≤ Ω)).op s) := by
    have hl : TopCat.Presheaf.germ P1 Ω₂ z hz₂
        ((J.cocomplex.d k (k + 1)).hom.app (op Ω₂)
          (P0.map (homOfLE (inf_le_left : Ω₂ ≤ Ω₁)).op u₁)) =
        (stalkAt z).map (J.cocomplex.d k (k + 1)) (TopCat.Presheaf.germ P0 Ω₁ z hz₁ u₁) := by
      have hnat := ConcreteCategory.congr_hom
        ((J.cocomplex.d k (k + 1)).hom.naturality (homOfLE (inf_le_left : Ω₂ ≤ Ω₁)).op) u₁
      exact (congrArg (TopCat.Presheaf.germ P1 Ω₂ z hz₂) hnat).trans
        ((TopCat.Presheaf.germ_res_apply P1 (homOfLE (inf_le_left : Ω₂ ≤ Ω₁)) z hz₂
          ((J.cocomplex.d k (k + 1)).hom.app (op Ω₁) u₁)).trans
          (ConcreteCategory.congr_hom
            (TopCat.Presheaf.stalkFunctor_map_germ Ω₁ z hz₁ (J.cocomplex.d k (k + 1)).hom)
            u₁).symm)
    have hr := ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_res P1 (homOfLE (inf_le_right : Ω₂ ≤ Ω)) z hz₂) s
    exact hl.trans (hg₀.trans hr.symm)
  obtain ⟨Ω', hz', hle₁, hle₂, hfeq⟩ := TopCat.Presheaf.germ_eq P1 z hz₂ hz₂ _ _ hge
  have heq12 : hle₁ = hle₂ := Subsingleton.elim _ _; cases heq12
  have hleΩ : Ω' ≤ Ω := (leOfHom hle₁).trans inf_le_right
  have hleΩ₁ : Ω' ≤ Ω₁ := (leOfHom hle₁).trans inf_le_left
  refine ⟨Ω', hleΩ, hz', P0.map (homOfLE hleΩ₁).op u₁, ?_⟩
  have hn := ConcreteCategory.congr_hom ((J.cocomplex.d k (k + 1)).hom.naturality hle₁.op)
    (P0.map (homOfLE (inf_le_left : Ω₂ ≤ Ω₁)).op u₁)
  have hc0 : P0.map hle₁.op (P0.map (homOfLE (inf_le_left : Ω₂ ≤ Ω₁)).op u₁) =
      P0.map (homOfLE hleΩ₁).op u₁ :=
    (ConcreteCategory.congr_hom (P0.map_comp _ _) u₁).symm.trans
      (ConcreteCategory.congr_hom (congrArg P0.map (Subsingleton.elim _ _)) u₁)
  have hc1 : P1.map hle₁.op (P1.map (homOfLE (inf_le_right : Ω₂ ≤ Ω)).op s) =
      P1.map (homOfLE hleΩ).op s :=
    (ConcreteCategory.congr_hom (P1.map_comp _ _) s).symm.trans
      (ConcreteCategory.congr_hom (congrArg P1.map (Subsingleton.elim _ _)) s)
  exact (congrArg ((J.cocomplex.d k (k + 1)).hom.app (op Ω')) hc0.symm).trans
    (hn.trans (hfeq.trans hc1))
lemma prod_nhd_rect {Y : TopCat.{0}} {Ω : Opens (prodI Y)} {x : Y} {t : unitI}
    (h : (x, t) ∈ Ω) :
    ∃ (W : Opens Y) (A : Opens (TopCat.of unitI)), x ∈ W ∧ t ∈ A ∧ prodOpen W A ≤ Ω := by
  obtain ⟨u, v, hu, hv, hxu, htv, huv⟩ := isOpen_prod_iff.mp Ω.2 x t h
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hxu, htv, huv⟩
lemma prodI_good {Y : TopCat.{0}} [LocallyConnectedSpace Y]
    (J : InjectiveResolution (constC (prodI Y))) :
    ∀ (k : ℕ) (x : Y) (U₀ : Opens Y) (_ : x ∈ U₀) (V₀ : Opens (TopCat.of unitI))
      {a b : ℝ} (_ : 0 ≤ a) (_ : a ≤ b) (_ : b ≤ 1) (_ : ivlSub a b ⊆ (V₀ : Set unitI))
      (s : (J.cocomplex.X (k + 1)).obj.obj (op (prodOpen U₀ V₀))),
      (J.cocomplex.d (k + 1) (k + 2)).hom.app (op (prodOpen U₀ V₀)) s = 0 →
      ∃ (W : Opens Y) (hW : W ≤ U₀) (_ : x ∈ W) (A : Opens (TopCat.of unitI)) (hA : A ≤ V₀),
        ivlSub a b ⊆ (A : Set unitI) ∧
        ∃ u : (J.cocomplex.X k).obj.obj (op (prodOpen W A)),
          (J.cocomplex.d k (k + 1)).hom.app (op (prodOpen W A)) u =
            (J.cocomplex.X (k + 1)).obj.map
              (homOfLE (show prodOpen W A ≤ prodOpen U₀ V₀ from Set.prod_mono hW hA)).op s := by
  let mp : ∀ (r : ℕ) {Ω₁ Ω₂ : Opens (prodI Y)}, Ω₁ ≤ Ω₂ →
      (J.cocomplex.X r).obj.obj (op Ω₂) → (J.cocomplex.X r).obj.obj (op Ω₁) :=
    fun r _ _ h z => (J.cocomplex.X r).obj.map (homOfLE h).op z
  have mp_tr : ∀ (r : ℕ) {Ω₁ Ω₂ Ω₃ : Opens (prodI Y)} (h₁ : Ω₁ ≤ Ω₂) (h₂ : Ω₂ ≤ Ω₃)
      (z : (J.cocomplex.X r).obj.obj (op Ω₃)),
      mp r h₁ (mp r h₂ z) = mp r (h₁.trans h₂) z := fun r _ _ _ h₁ h₂ z =>
    (ConcreteCategory.congr_hom ((J.cocomplex.X r).obj.map_comp (homOfLE h₂).op (homOfLE h₁).op) z).symm
  have mp_add : ∀ (r : ℕ) {Ω₁ Ω₂ : Opens (prodI Y)} (h : Ω₁ ≤ Ω₂) x y,
      mp r h (x + y) = mp r h x + mp r h y := fun r _ _ h x y => map_add _ x y
  have mp_sub : ∀ (r : ℕ) {Ω₁ Ω₂ : Opens (prodI Y)} (h : Ω₁ ≤ Ω₂) x y,
      mp r h (x - y) = mp r h x - mp r h y := fun r _ _ h x y => map_sub _ x y
  have d_res : ∀ (r r' : ℕ) {Ω₁ Ω₂ : Opens (prodI Y)} (h : Ω₁ ≤ Ω₂)
      (z : (J.cocomplex.X r).obj.obj (op Ω₂)),
      (J.cocomplex.d r r').hom.app (op Ω₁) (mp r h z) =
        mp r' h ((J.cocomplex.d r r').hom.app (op Ω₂) z) := fun r r' _ _ h z =>
    ConcreteCategory.congr_hom ((J.cocomplex.d r r').hom.naturality (homOfLE h).op) z
  have pmo : ∀ {P₁ P₂ : Opens Y} {B₁ B₂ : Opens (TopCat.of unitI)},
      P₁ ≤ P₂ → B₁ ≤ B₂ → prodOpen P₁ B₁ ≤ prodOpen P₂ B₂ := fun h₁ h₂ => Set.prod_mono h₁ h₂
  intro k
  induction k with
  | zero =>
    intro x U₀ hxU₀ V₀ a b ha hab hb hIV s hs
    have : Injective (J.cocomplex.X 0) := J.injective 0
    have : Injective (J.cocomplex.X 1) := J.injective 1
    let Good : ℝ → Prop := fun c =>
      ∃ (W : Opens Y) (hW : W ≤ U₀) (_ : x ∈ W) (A : Opens (TopCat.of unitI)) (hA : A ≤ V₀),
        ivlSub a c ⊆ (A : Set unitI) ∧
        ∃ u : (J.cocomplex.X 0).obj.obj (op (prodOpen W A)),
          (J.cocomplex.d 0 1).hom.app (op (prodOpen W A)) u = mp 1 (pmo hW hA) s
    let T : Set ℝ := {c : ℝ | a ≤ c ∧ c ≤ b ∧ Good c}
    have haT : a ∈ T := by
      refine ⟨le_rfl, hab, ?_⟩
      let ta : unitI := ⟨a, ha, hab.trans hb⟩
      obtain ⟨Ω', hle, hxΩ', u, hu⟩ :=
        cocycle_local_exact J 0 (x, ta) (prodOpen U₀ V₀) ⟨hxU₀, hIV ⟨le_rfl, hab⟩⟩ s hs
      obtain ⟨W, A, hxW, htaA, hrect⟩ := prod_nhd_rect hxΩ'
      have hWU : W ≤ U₀ := fun y hy => (hle (hrect (show (y, ta) ∈ prodOpen W A from ⟨hy, htaA⟩))).1
      have hAV : A ≤ V₀ := fun t ht => (hle (hrect (show (x, t) ∈ prodOpen W A from ⟨hxW, ht⟩))).2
      exact ⟨W, hWU, hxW, A, hAV,
        fun t ht => (show t = ta from Subtype.ext (le_antisymm ht.2 ht.1)) ▸ htaA,
        mp 0 hrect u, (d_res 0 1 hrect u).trans ((congrArg _ hu).trans (mp_tr 1 hrect hle s))⟩
    have hbdd : BddAbove T := ⟨b, fun _ hc => hc.2.1⟩
    have hTne : T.Nonempty := ⟨a, haT⟩
    let cs : ℝ := sSup T
    have hacs : a ≤ cs := le_csSup hbdd haT
    have hcsb : cs ≤ b := csSup_le hTne fun _ hc => hc.2.1
    let tcs : unitI := ⟨cs, ha.trans hacs, hcsb.trans hb⟩
    obtain ⟨Ω₂, hle₂, hxΩ₂, u₂₀, hu₂₀⟩ :=
      cocycle_local_exact J 0 (x, tcs) (prodOpen U₀ V₀) ⟨hxU₀, hIV ⟨hacs, hcsb⟩⟩ s hs
    obtain ⟨W₂, A₂, hxW₂, htcsA₂, hrect₂⟩ := prod_nhd_rect hxΩ₂
    have hW₂ : W₂ ≤ U₀ := fun y hy => (hle₂ (hrect₂ (show (y, tcs) ∈ prodOpen W₂ A₂ from ⟨hy, htcsA₂⟩))).1
    have hA₂ : A₂ ≤ V₀ := fun t ht => (hle₂ (hrect₂ (show (x, t) ∈ prodOpen W₂ A₂ from ⟨hxW₂, ht⟩))).2
    let u₂ := mp 0 hrect₂ u₂₀
    have hu₂ : (J.cocomplex.d 0 1).hom.app (op (prodOpen W₂ A₂)) u₂ = mp 1 (pmo hW₂ hA₂) s :=
      (d_res 0 1 hrect₂ u₂₀).trans ((congrArg _ hu₂₀).trans (mp_tr 1 hrect₂ hle₂ s))
    obtain ⟨δ, hδ, hδA₂⟩ := openIvl_widen (A := A₂) (a := cs) (b := cs)
      (fun t ht => (show t = tcs from Subtype.ext (le_antisymm ht.2 ht.1)) ▸ htcsA₂)
    obtain ⟨c₁, hc₁T, hc₁gt⟩ := exists_lt_of_lt_csSup hTne (sub_lt_self cs hδ)
    have hc₁cs : c₁ ≤ cs := le_csSup hbdd hc₁T
    obtain ⟨hac₁, hc₁b, W₁, hW₁, hxW₁, A₁, hA₁, hI₁, u₁, hu₁⟩ := hc₁T
    by_cases hdone : c₁ = b
    · exact hdone ▸ ⟨W₁, hW₁, hxW₁, A₁, hA₁, hI₁, u₁, hu₁⟩
    let cnew : ℝ := min b (cs + δ / 2)
    have hδ2 : 0 < δ / 2 := half_pos hδ
    have hGoodNew : Good cnew := by
      by_cases hsmall : cs - δ < a
      · exact ⟨W₂, hW₂, hxW₂, A₂, hA₂, fun t ht => hδA₂ ⟨lt_of_lt_of_le hsmall ht.1,
          lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (add_lt_add_right (half_lt_self hδ) cs)⟩,
          u₂, hu₂⟩
      · have hage : a ≤ cs - δ := le_of_not_gt hsmall
        obtain ⟨ε, hε, hεA₁⟩ := openIvl_widen hI₁
        let m : ℝ := min (c₁ + ε) (cs + δ)
        have hc₁m : c₁ < m := lt_min (lt_add_of_pos_right c₁ hε) (lt_of_le_of_lt hc₁cs (lt_add_of_pos_right cs hδ))
        let a' : ℝ := (cs - δ + c₁) / 2
        let b' : ℝ := (c₁ + m) / 2
        have ha'1 : cs - δ < a' := left_lt_add_div_two.mpr hc₁gt
        have ha'2 : a' < c₁ := add_div_two_lt_right.mpr hc₁gt
        have hb'1 : c₁ < b' := left_lt_add_div_two.mpr hc₁m
        have hb'2 : b' < m := add_div_two_lt_right.mpr hc₁m
        let A₁' : Opens (TopCat.of unitI) := openIvl (a - ε) b'
        let A₂' : Opens (TopCat.of unitI) := openIvl a' (cs + δ)
        have hA₁' : A₁' ≤ A₁ := fun _ ht =>
          hεA₁ ⟨ht.1, lt_of_lt_of_le ht.2 (hb'2.le.trans (min_le_left _ _))⟩
        have hA₂' : A₂' ≤ A₂ := fun _ ht => hδA₂ ⟨ha'1.trans ht.1, ht.2⟩
        obtain ⟨Wset, hWsub, hWopen, hxW, hWconn⟩ :=
          (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
            (inferInstance : LocallyConnectedSpace Y))
            x ((W₁ ⊓ W₂ : Opens Y) : Set Y) ((W₁ ⊓ W₂).2.mem_nhds ⟨hxW₁, hxW₂⟩)
        let W : Opens Y := ⟨Wset, hWopen⟩
        have hWW₁ : W ≤ W₁ := fun _ hy => (hWsub hy).1
        have hWW₂ : W ≤ W₂ := fun _ hy => (hWsub hy).2
        let Aint : Opens (TopCat.of unitI) := openIvl a' b'
        have hAint1 : Aint ≤ A₁' := fun _ ht => ⟨lt_trans (sub_lt_self a hε) (lt_of_le_of_lt (hage.trans ha'1.le) ht.1), ht.2⟩
        have hAint2 : Aint ≤ A₂' := fun _ ht =>
          ⟨ht.1, lt_of_lt_of_le ht.2 (hb'2.le.trans (min_le_right _ _))⟩
        have hPconn : _root_.IsPreconnected (prodOpen W Aint : Set (prodI Y)) :=
          hWconn.isPreconnected.prod (pconn_ivl a' b')
        let p₀ : prodOpen W Aint := ⟨(x, ⟨c₁, ha.trans hac₁, hc₁b.trans hb⟩), hxW, ⟨ha'2, hb'1⟩⟩
        let u₁r := mp 0 (pmo hWW₁ hA₁') u₁
        let u₂r := mp 0 (pmo hWW₂ hA₂') u₂
        let Ωi := prodOpen W Aint
        let v : (J.cocomplex.X 0).obj.obj (op Ωi) :=
          mp 0 (pmo le_rfl hAint1) u₁r - mp 0 (pmo le_rfl hAint2) u₂r
        have hv : (J.cocomplex.d 0 1).hom.app (op Ωi) v = 0 := by
          dsimp only [v, u₁r, u₂r]
          rw [map_sub, d_res 0 1, d_res 0 1, d_res 0 1, d_res 0 1, hu₁, hu₂,
            mp_tr 1, mp_tr 1, mp_tr 1, mp_tr 1, sub_self]
        let lim0 := secKernelLimit J Ωi
        let vhom : cOne ⟶ (J.cocomplex.X 0).obj.obj (op Ωi) :=
          ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ v)
        have hvhom : vhom ≫ (resC J Ωi).d 0 1 = 0 :=
          ModuleCat.hom_ext (LinearMap.ext_ring (by
            change (J.cocomplex.d 0 1).hom.app (op Ωi) ((1 : ℂ) • v) = 0
            rw [one_smul]; exact hv))
        let g : (constC (prodI Y)).obj.obj (op Ωi) :=
          (Fork.IsLimit.lift lim0 vhom hvhom) (1 : ℂ)
        have hg : (J.ι.f 0).hom.app (op Ωi) g = v :=
          (ConcreteCategory.congr_hom
            (show Fork.IsLimit.lift lim0 vhom hvhom ≫ (J.ι.f 0).hom.app (op Ωi) = vhom from
              Fork.IsLimit.lift_ι lim0) (1 : ℂ)).trans (one_smul ℂ v)
        let cIso := cIsoLC (prodI Y) cOne
        let gL : LocallyConstant Ωi cOne := cIso.hom.hom.app (op Ωi) g
        let Ω2 := prodOpen W A₂'
        let g₂ : (constC (prodI Y)).obj.obj (op Ω2) :=
          cIso.inv.hom.app (op Ω2) (lcCt Ω2 (gL p₀))
        have hg₂res : (constC (prodI Y)).obj.map (homOfLE (pmo (le_refl W) hAint2)).op g₂ = g := by
          let eΩi := ((TopCat.Sheaf.forget CMod (prodI Y)).mapIso cIso).app (op Ωi)
          apply (ModuleCat.mono_iff_injective eΩi.hom).mp inferInstance
          have hnat : cIso.hom.hom.app (op Ωi)
              ((constC (prodI Y)).obj.map (homOfLE (pmo (le_refl W) hAint2)).op g₂) =
              (lcSh (prodI Y) cOne).obj.map (homOfLE (pmo (le_refl W) hAint2)).op
                (cIso.hom.hom.app (op Ω2) g₂) :=
            ConcreteCategory.congr_hom
              (cIso.hom.hom.naturality (homOfLE (pmo (le_refl W) hAint2)).op) g₂
          have hcan : cIso.hom.hom.app (op Ω2) g₂ = lcCt Ω2 (gL p₀) :=
            ConcreteCategory.congr_hom
              (congrArg (fun t : lcSh (prodI Y) cOne ⟶ _ => t.hom.app (op Ω2))
                cIso.inv_hom_id) (lcCt Ω2 (gL p₀))
          refine hnat.trans ?_; rw [hcan]
          have : PreconnectedSpace Ωi := Subtype.preconnectedSpace hPconn
          exact LocallyConstant.ext fun q =>
            (gL.isLocallyConstant.apply_eq_of_preconnectedSpace q p₀).symm
        let u₂' : (J.cocomplex.X 0).obj.obj (op Ω2) :=
          u₂r + (J.ι.f 0).hom.app (op Ω2) g₂
        have hu₂'d : (J.cocomplex.d 0 1).hom.app (op Ω2) u₂' =
            mp 1 (pmo (hWW₂.trans hW₂) (hA₂'.trans hA₂)) s := by
          dsimp only [u₂', u₂r]
          rw [map_add,
            show (J.cocomplex.d 0 1).hom.app (op Ω2) ((J.ι.f 0).hom.app (op Ω2) g₂) = 0 from
              ConcreteCategory.congr_hom (sec_ι_comp_d_zero J Ω2) g₂,
            add_zero, d_res 0 1, hu₂, mp_tr 1]
        let Ω1 := prodOpen W A₁'
        have hinf_eq : Ω1 ⊓ Ω2 = Ωi := Opens.ext (Set.ext fun ⟨_, _⟩ =>
          ⟨fun ⟨⟨hy, ht1⟩, ⟨_, ht2⟩⟩ => ⟨hy, ht2.1, ht1.2⟩,
           fun ⟨hy, ht⟩ => ⟨⟨hy, hAint1 ht⟩, ⟨hy, hAint2 ht⟩⟩⟩)
        have hcompat : mp 0 (inf_le_left : Ω1 ⊓ Ω2 ≤ Ω1) u₁r =
            mp 0 (inf_le_right : Ω1 ⊓ Ω2 ≤ Ω2) u₂' := by
          have hl : mp 0 (le_of_eq hinf_eq.symm) (mp 0 (inf_le_left : Ω1 ⊓ Ω2 ≤ Ω1) u₁r) =
              mp 0 (le_of_eq hinf_eq.symm) (mp 0 (inf_le_right : Ω1 ⊓ Ω2 ≤ Ω2) u₂') := by
            have hng : mp 0 (pmo (le_refl W) hAint2) ((J.ι.f 0).hom.app (op Ω2) g₂) = v :=
              (ConcreteCategory.congr_hom
                ((J.ι.f 0).hom.naturality (homOfLE (pmo (le_refl W) hAint2)).op) g₂).symm.trans
                ((congrArg _ hg₂res).trans hg)
            have hr2 : mp 0 ((le_of_eq hinf_eq.symm).trans (inf_le_right : Ω1 ⊓ Ω2 ≤ Ω2)) u₂' =
                mp 0 (pmo le_rfl hAint1) u₁r :=
              ((mp_add 0 (pmo (le_refl W) hAint2) u₂r _).trans (congrArg _ hng)).trans
                (add_sub_cancel _ _)
            exact (mp_tr 0 _ _ u₁r).trans ((mp_tr 0 _ _ u₁).trans
              ((mp_tr 0 _ _ u₁).symm.trans (hr2.symm.trans (mp_tr 0 _ _ u₂').symm)))
          have hca : ∀ t, mp 0 (le_of_eq hinf_eq) (mp 0 (le_of_eq hinf_eq.symm) t) = t := fun t =>
            (mp_tr 0 _ _ t).trans (ConcreteCategory.congr_hom
              ((J.cocomplex.X 0).obj.map_id (op (Ω1 ⊓ Ω2))) t)
          exact (hca _).symm.trans ((congrArg _ hl).trans (hca _))
        obtain ⟨ug, hug1, hug2⟩ := glue_injective_sections (J.cocomplex.X 0) Ω1 Ω2 u₁r u₂' hcompat
        let A := A₁' ⊔ A₂'
        have hsup_eq : prodOpen W A = Ω1 ⊔ Ω2 := Opens.ext Set.prod_union
        have hWU : W ≤ U₀ := hWW₁.trans hW₁
        have hAV : A ≤ V₀ := sup_le (hA₁'.trans hA₁) (hA₂'.trans hA₂)
        have hIA : ivlSub a cnew ⊆ (A : Set unitI) := fun t ht =>
          if hlt : t.1 < b' then Or.inl ⟨lt_of_lt_of_le (sub_lt_self a hε) ht.1, hlt⟩
          else Or.inr ⟨lt_of_lt_of_le (ha'2.trans hb'1) (le_of_not_gt hlt),
            lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (add_lt_add_right (half_lt_self hδ) cs)⟩
        refine ⟨W, hWU, hxW, A, hAV, hIA, mp 0 (le_of_eq hsup_eq) ug, ?_⟩
        have hdug : (J.cocomplex.d 0 1).hom.app (op (Ω1 ⊔ Ω2)) ug =
            mp 1 ((le_of_eq hsup_eq.symm).trans (pmo hWU hAV)) s := by
          apply eq_of_restrict_sup (J.cocomplex.X 1) Ω1 Ω2
          · change mp 1 le_sup_left _ = mp 1 le_sup_left _
            rw [← d_res 0 1, show mp 0 le_sup_left ug = u₁r from hug1]
            dsimp only [u₁r]; rw [d_res 0 1, hu₁, mp_tr 1, mp_tr 1]
          · change mp 1 le_sup_right _ = mp 1 le_sup_right _
            rw [← d_res 0 1, show mp 0 le_sup_right ug = u₂' from hug2, hu₂'d, mp_tr 1]
        rw [d_res 0 1, hdug, mp_tr 1]
    have hcnewle : cnew ≤ cs :=
      le_csSup hbdd ⟨le_min hab (hacs.trans (lt_add_of_pos_right cs hδ2).le), min_le_left _ _, hGoodNew⟩
    have hcb : cnew = b := min_eq_left (le_of_not_gt fun hgt =>
      not_lt_of_ge hcnewle ((lt_add_of_pos_right cs hδ2).trans_eq (min_eq_right hgt.le).symm))
    exact hcb ▸ hGoodNew
  | succ k' ih =>
    intro x U₀ hxU₀ V₀ a b ha hab hb hIV s hs
    have : Injective (J.cocomplex.X k') := J.injective k'
    have : Injective (J.cocomplex.X (k' + 1)) := J.injective (k' + 1)
    have : Injective (J.cocomplex.X (k' + 2)) := J.injective (k' + 2)
    let Good : ℝ → Prop := fun c =>
      ∃ (W : Opens Y) (hW : W ≤ U₀) (_ : x ∈ W) (A : Opens (TopCat.of unitI)) (hA : A ≤ V₀),
        ivlSub a c ⊆ (A : Set unitI) ∧
        ∃ u : (J.cocomplex.X (k' + 1)).obj.obj (op (prodOpen W A)),
          (J.cocomplex.d (k' + 1) (k' + 2)).hom.app (op (prodOpen W A)) u =
            mp (k' + 2) (pmo hW hA) s
    let T : Set ℝ := {c : ℝ | a ≤ c ∧ c ≤ b ∧ Good c}
    have haT : a ∈ T := by
      refine ⟨le_rfl, hab, ?_⟩
      let ta : unitI := ⟨a, ha, hab.trans hb⟩
      obtain ⟨Ω', hle, hxΩ', u, hu⟩ :=
        cocycle_local_exact J (k' + 1) (x, ta) (prodOpen U₀ V₀) ⟨hxU₀, hIV ⟨le_rfl, hab⟩⟩ s hs
      obtain ⟨W, A, hxW, htaA, hrect⟩ := prod_nhd_rect hxΩ'
      have hWU : W ≤ U₀ := fun y hy => (hle (hrect (show (y, ta) ∈ prodOpen W A from ⟨hy, htaA⟩))).1
      have hAV : A ≤ V₀ := fun t ht => (hle (hrect (show (x, t) ∈ prodOpen W A from ⟨hxW, ht⟩))).2
      exact ⟨W, hWU, hxW, A, hAV,
        fun t ht => (show t = ta from Subtype.ext (le_antisymm ht.2 ht.1)) ▸ htaA,
        mp (k' + 1) hrect u,
        (d_res (k' + 1) (k' + 2) hrect u).trans ((congrArg _ hu).trans (mp_tr (k' + 2) hrect hle s))⟩
    have hbdd : BddAbove T := ⟨b, fun _ hc => hc.2.1⟩
    have hTne : T.Nonempty := ⟨a, haT⟩
    let cs : ℝ := sSup T
    have hacs : a ≤ cs := le_csSup hbdd haT
    have hcsb : cs ≤ b := csSup_le hTne fun _ hc => hc.2.1
    let tcs : unitI := ⟨cs, ha.trans hacs, hcsb.trans hb⟩
    obtain ⟨Ω₂, hle₂, hxΩ₂, u₂₀, hu₂₀⟩ :=
      cocycle_local_exact J (k' + 1) (x, tcs) (prodOpen U₀ V₀) ⟨hxU₀, hIV ⟨hacs, hcsb⟩⟩ s hs
    obtain ⟨W₂, A₂, hxW₂, htcsA₂, hrect₂⟩ := prod_nhd_rect hxΩ₂
    have hW₂ : W₂ ≤ U₀ := fun y hy => (hle₂ (hrect₂ (show (y, tcs) ∈ prodOpen W₂ A₂ from ⟨hy, htcsA₂⟩))).1
    have hA₂ : A₂ ≤ V₀ := fun t ht => (hle₂ (hrect₂ (show (x, t) ∈ prodOpen W₂ A₂ from ⟨hxW₂, ht⟩))).2
    let u₂ := mp (k' + 1) hrect₂ u₂₀
    have hu₂ : (J.cocomplex.d (k' + 1) (k' + 2)).hom.app (op (prodOpen W₂ A₂)) u₂ =
        mp (k' + 2) (pmo hW₂ hA₂) s :=
      (d_res (k' + 1) (k' + 2) hrect₂ u₂₀).trans ((congrArg _ hu₂₀).trans (mp_tr (k' + 2) hrect₂ hle₂ s))
    obtain ⟨δ, hδ, hδA₂⟩ := openIvl_widen (A := A₂) (a := cs) (b := cs)
      (fun t ht => (show t = tcs from Subtype.ext (le_antisymm ht.2 ht.1)) ▸ htcsA₂)
    obtain ⟨c₁, hc₁T, hc₁gt⟩ := exists_lt_of_lt_csSup hTne (sub_lt_self cs hδ)
    have hc₁cs : c₁ ≤ cs := le_csSup hbdd hc₁T
    obtain ⟨hac₁, hc₁b, W₁, hW₁, hxW₁, A₁, hA₁, hI₁, u₁, hu₁⟩ := hc₁T
    by_cases hdone : c₁ = b
    · exact hdone ▸ ⟨W₁, hW₁, hxW₁, A₁, hA₁, hI₁, u₁, hu₁⟩
    let cnew : ℝ := min b (cs + δ / 2)
    have hδ2 : 0 < δ / 2 := half_pos hδ
    have hGoodNew : Good cnew := by
      by_cases hsmall : cs - δ < a
      · exact ⟨W₂, hW₂, hxW₂, A₂, hA₂, fun t ht => hδA₂ ⟨lt_of_lt_of_le hsmall ht.1,
          lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (add_lt_add_right (half_lt_self hδ) cs)⟩,
          u₂, hu₂⟩
      · have hage : a ≤ cs - δ := le_of_not_gt hsmall
        obtain ⟨ε, hε, hεA₁⟩ := openIvl_widen hI₁
        let m : ℝ := min (c₁ + ε) (cs + δ)
        have hc₁m : c₁ < m := lt_min (lt_add_of_pos_right c₁ hε) (lt_of_le_of_lt hc₁cs (lt_add_of_pos_right cs hδ))
        let a' : ℝ := (cs - δ + c₁) / 2
        let b' : ℝ := (c₁ + m) / 2
        have ha'1 : cs - δ < a' := left_lt_add_div_two.mpr hc₁gt
        have ha'2 : a' < c₁ := add_div_two_lt_right.mpr hc₁gt
        have hb'1 : c₁ < b' := left_lt_add_div_two.mpr hc₁m
        have hb'2 : b' < m := add_div_two_lt_right.mpr hc₁m
        let A₀ : Opens (TopCat.of unitI) := openIvl (cs - δ) m
        have hA₀1 : A₀ ≤ A₁ := fun _ ht =>
          hεA₁ ⟨lt_trans (sub_lt_self a hε) (lt_of_le_of_lt hage ht.1),
            lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
        have hA₀2 : A₀ ≤ A₂ := fun _ ht =>
          hδA₂ ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
        have hIb : ivlSub a' (min 1 b') ⊆ (A₀ : Set unitI) := fun _ ht =>
          ⟨lt_of_lt_of_le ha'1 ht.1, lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) hb'2⟩
        let Ω0 := prodOpen (W₁ ⊓ W₂) A₀
        let v : (J.cocomplex.X (k' + 1)).obj.obj (op Ω0) :=
          mp (k' + 1) (pmo inf_le_left hA₀1) u₁ - mp (k' + 1) (pmo inf_le_right hA₀2) u₂
        have hv : (J.cocomplex.d (k' + 1) (k' + 2)).hom.app (op Ω0) v = 0 := by
          dsimp only [v]
          rw [map_sub, d_res (k' + 1) (k' + 2), d_res (k' + 1) (k' + 2), hu₁, hu₂,
            mp_tr (k' + 2), mp_tr (k' + 2), sub_self]
        obtain ⟨W, hWW, hxW, A'', hA'', hIA'', h, hh⟩ :=
          ih x (W₁ ⊓ W₂) ⟨hxW₁, hxW₂⟩ A₀ (ha.trans (hage.trans ha'1.le))
            (le_min (ha'2.le.trans (hc₁b.trans hb)) (ha'2.trans hb'1).le) (min_le_left _ _) hIb v hv
        have hWW₁ : W ≤ W₁ := hWW.trans inf_le_left
        have hWW₂ : W ≤ W₂ := hWW.trans inf_le_right
        let A₁' : Opens (TopCat.of unitI) := openIvl (a - ε) b'
        let A₂' : Opens (TopCat.of unitI) := openIvl a' (cs + δ)
        have hA₁' : A₁' ≤ A₁ := fun _ ht =>
          hεA₁ ⟨ht.1, lt_of_lt_of_le ht.2 (hb'2.le.trans (min_le_left _ _))⟩
        have hA₂' : A₂' ≤ A₂ := fun _ ht => hδA₂ ⟨ha'1.trans ht.1, ht.2⟩
        let Ω1 := prodOpen W A₁'
        let Ω2 := prodOpen W A₂'
        have hinfA'' : Ω1 ⊓ Ω2 ≤ prodOpen W A'' := fun ⟨_, t⟩ ⟨⟨hy, ht1⟩, ⟨_, ht2⟩⟩ =>
          ⟨hy, hIA'' ⟨ht2.1.le, le_min t.2.2 ht1.2.le⟩⟩
        obtain ⟨htilde, hhtilde⟩ :=
          injective_flasque (J.cocomplex.X k') (inf_le_right : Ω1 ⊓ Ω2 ≤ Ω2) (mp k' hinfA'' h)
        let u₁r := mp (k' + 1) (pmo hWW₁ hA₁') u₁
        let u₂' : (J.cocomplex.X (k' + 1)).obj.obj (op Ω2) :=
          mp (k' + 1) (pmo hWW₂ hA₂') u₂ + (J.cocomplex.d k' (k' + 1)).hom.app (op Ω2) htilde
        have hu₂'d : (J.cocomplex.d (k' + 1) (k' + 2)).hom.app (op Ω2) u₂' =
            mp (k' + 2) (pmo (hWW₂.trans hW₂) (hA₂'.trans hA₂)) s := by
          have hdd : (J.cocomplex.d (k' + 1) (k' + 2)).hom.app (op Ω2)
              ((J.cocomplex.d k' (k' + 1)).hom.app (op Ω2) htilde) = 0 :=
            ConcreteCategory.congr_hom
              (congrArg (fun t : J.cocomplex.X k' ⟶ J.cocomplex.X (k' + 2) => t.hom.app (op Ω2))
                (J.cocomplex.d_comp_d k' (k' + 1) (k' + 2))) htilde
          dsimp only [u₂']
          rw [map_add, hdd, add_zero, d_res (k' + 1) (k' + 2), hu₂, mp_tr (k' + 2)]
        have hcompat : mp (k' + 1) (inf_le_left : Ω1 ⊓ Ω2 ≤ Ω1) u₁r =
            mp (k' + 1) (inf_le_right : Ω1 ⊓ Ω2 ≤ Ω2) u₂' := by
          dsimp only [u₂', u₁r]
          rw [mp_add (k' + 1), ← d_res k' (k' + 1),
            show mp k' (inf_le_right : Ω1 ⊓ Ω2 ≤ Ω2) htilde = mp k' hinfA'' h from hhtilde,
            d_res k' (k' + 1),
            show (J.cocomplex.d k' (k' + 1)).hom.app (op (prodOpen W A'')) h =
              mp (k' + 1) (pmo hWW hA'') v from hh]
          have hvv : mp (k' + 1) hinfA'' (mp (k' + 1) (pmo hWW hA'') v) =
              mp (k' + 1) (inf_le_left : Ω1 ⊓ Ω2 ≤ Ω1) u₁r -
                mp (k' + 1) (inf_le_right : Ω1 ⊓ Ω2 ≤ Ω2) (mp (k' + 1) (pmo hWW₂ hA₂') u₂) :=
            (mp_tr (k' + 1) _ _ v).trans ((mp_sub (k' + 1) _ _ _).trans
              (congrArg₂ (· - ·)
                ((mp_tr (k' + 1) _ _ u₁).trans (mp_tr (k' + 1) _ _ u₁).symm)
                ((mp_tr (k' + 1) _ _ u₂).trans (mp_tr (k' + 1) _ _ u₂).symm)))
          exact (add_sub_cancel _ _).symm.trans (congrArg (_ + ·) hvv.symm)
        obtain ⟨ug, hug1, hug2⟩ :=
          glue_injective_sections (J.cocomplex.X (k' + 1)) Ω1 Ω2 u₁r u₂' hcompat
        let A := A₁' ⊔ A₂'
        have hsup_eq : prodOpen W A = Ω1 ⊔ Ω2 := Opens.ext Set.prod_union
        have hWU : W ≤ U₀ := hWW₁.trans hW₁
        have hAV : A ≤ V₀ := sup_le (hA₁'.trans hA₁) (hA₂'.trans hA₂)
        have hIA : ivlSub a cnew ⊆ (A : Set unitI) := fun t ht =>
          if hlt : t.1 < b' then Or.inl ⟨lt_of_lt_of_le (sub_lt_self a hε) ht.1, hlt⟩
          else Or.inr ⟨lt_of_lt_of_le (ha'2.trans hb'1) (le_of_not_gt hlt),
            lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (add_lt_add_right (half_lt_self hδ) cs)⟩
        refine ⟨W, hWU, hxW, A, hAV, hIA, mp (k' + 1) (le_of_eq hsup_eq) ug, ?_⟩
        have hdug : (J.cocomplex.d (k' + 1) (k' + 2)).hom.app (op (Ω1 ⊔ Ω2)) ug =
            mp (k' + 2) ((le_of_eq hsup_eq.symm).trans (pmo hWU hAV)) s := by
          apply eq_of_restrict_sup (J.cocomplex.X (k' + 2)) Ω1 Ω2
          · change mp (k' + 2) le_sup_left _ = mp (k' + 2) le_sup_left _
            rw [← d_res (k' + 1) (k' + 2), show mp (k' + 1) le_sup_left ug = u₁r from hug1]
            dsimp only [u₁r]; rw [d_res (k' + 1) (k' + 2), hu₁, mp_tr (k' + 2), mp_tr (k' + 2)]
          · change mp (k' + 2) le_sup_right _ = mp (k' + 2) le_sup_right _
            rw [← d_res (k' + 1) (k' + 2), show mp (k' + 1) le_sup_right ug = u₂' from hug2,
              hu₂'d, mp_tr (k' + 2)]
        rw [d_res (k' + 1) (k' + 2), hdug, mp_tr (k' + 2)]
    have hcnewle : cnew ≤ cs :=
      le_csSup hbdd ⟨le_min hab (hacs.trans (lt_add_of_pos_right cs hδ2).le), min_le_left _ _, hGoodNew⟩
    have hcb : cnew = b := min_eq_left (le_of_not_gt fun hgt =>
      not_lt_of_ge hcnewle ((lt_add_of_pos_right cs hδ2).trans_eq (min_eq_right hgt.le).symm))
    exact hcb ▸ hGoodNew
noncomputable def constToPushPrIIso (Y : TopCat.{0}) :
    constC Y ≅ (TopCat.Sheaf.pushforward CMod (prI Y)).obj (constC (prodI Y)) := by
  let Pf : CSheaf (prodI Y) ⥤ CSheaf Y := TopCat.Sheaf.pushforward CMod (prI Y)
  have : PreconnectedSpace unitI := Subtype.preconnectedSpace isPreconnected_Icc
  let eLC : lcSh Y cOne ≅ Pf.obj (lcSh (prodI Y) cOne) :=
    { hom := lcPbMap (prI Y) cOne
      inv := ObjectProperty.homMk
        { app := fun U =>
            let VU : Opens (prodI Y) := (Opens.map (prI Y)).obj U.unop
            ModuleCat.ofHom
              { toFun := fun (h : LocallyConstant VU cOne) =>
                  lcComap (fun y : U.unop => (⟨(y.1, u0), y.2⟩ : VU))
                    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _) h
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
          naturality := fun _ _ _ => rfl }
      hom_inv_id := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => rfl))
      inv_hom_id := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun U => by
        let VU : Opens (prodI Y) := (Opens.map (prI Y)).obj U.unop
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro (h : LocallyConstant VU cOne)
        apply LocallyConstant.ext; intro ⟨⟨y, t⟩, hy⟩
        let fib : unitI → VU := fun s => ⟨(y, s), hy⟩
        have hfib : Continuous fib := (continuous_const.prodMk continuous_id).subtype_mk _
        exact (lcComap fib hfib h).isLocallyConstant.apply_eq_of_preconnectedSpace u0 t }
  exact cIsoLC Y cOne ≪≫ eLC ≪≫
    Pf.mapIso (cIsoLC (prodI Y) cOne).symm
noncomputable def prIInjRes (Y : TopCat.{0}) [LocallyConnectedSpace Y]
    (J : InjectiveResolution (constC (prodI Y))) :
    InjectiveResolution (constC Y) := by
  let Pf : CSheaf (prodI Y) ⥤ CSheaf Y := TopCat.Sheaf.pushforward CMod (prI Y)
  let K : CochainComplex (CSheaf Y) ℕ := (Pf.mapHomologicalComplex _).obj J.cocomplex
  have := pf_pInj (prI Y)
  have hinj : ∀ q, Injective (K.X q) := fun q => Functor.injective_obj Pf (J.cocomplex.X q)
  let ι₀ : constC Y ⟶ K.X 0 := (constToPushPrIIso Y).hom ≫ Pf.map (J.ι.f 0)
  have : PreservesLimitsOfSize.{0, 0} Pf :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction CMod (prI Y)).rightAdjoint_preservesLimits
  let g0 : Pf.obj (constC (prodI Y)) ⟶ K.X 0 := Pf.map (J.ι.f 0)
  have hmPf : Mono g0 := Pf.map_mono (J.ι.f 0)
  have hm : Mono ι₀ :=
    by have : Mono g0 := hmPf; exact mono_comp (constToPushPrIIso Y).hom g0
  have hι : ι₀ ≫ K.d 0 1 = 0 :=
    (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) ((Pf.map_comp _ _).symm.trans
        ((congrArg Pf.map J.ι_f_zero_comp_complex_d).trans
          (show Pf.map (0 : constC (prodI Y) ⟶ J.cocomplex.X 1) = 0 from
            ObjectProperty.hom_ext _ rfl)))).trans comp_zero
  have hex₀ : (ShortComplex.mk ι₀ (K.d 0 1) hι).Exact := by
    apply (ShortComplex.mk ι₀ (K.d 0 1) hι).exact_of_f_is_kernel
    let lim0 := isLimitForkMapOfIsLimit Pf J.ι_f_zero_comp_complex_d
      (InjectiveResolution.isLimitKernelFork J)
    exact Fork.IsLimit.mk _
      (fun s => Fork.IsLimit.lift lim0 s.ι s.condition ≫ (constToPushPrIIso Y).inv)
      (fun s => (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc (constToPushPrIIso Y) g0)).trans
          (show Fork.IsLimit.lift lim0 s.ι s.condition ≫ g0 = s.ι from Fork.IsLimit.lift_ι lim0))
      (fun s m hm' => by
        apply (cancel_mono (constToPushPrIIso Y).hom).mp
        refine Eq.trans ?_
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (constToPushPrIIso Y).inv_hom_id).trans (Category.comp_id _))).symm
        exact Fork.IsLimit.hom_ext lim0
          ((Category.assoc m _ g0).trans
            (hm'.trans (show Fork.IsLimit.lift lim0 s.ι s.condition ≫ g0 = s.ι from
              Fork.IsLimit.lift_ι lim0).symm)))
  have hex : ∀ q : ℕ, (K.sc' q (q + 1) (q + 2)).Exact := fun q => by
    have hse : ∀ x : Y, ((stalkAt x).mapShortComplex.obj (K.sc' q (q + 1) (q + 2))).Exact := by
      intro x
      refine (ShortComplex.moduleCat_exact_iff _).mpr fun g hg => ?_
      let P0 : TopCat.Presheaf CMod Y := (K.X q).obj
      let P1 : TopCat.Presheaf CMod Y := (K.X (q + 1)).obj
      let P2 : TopCat.Presheaf CMod Y := (K.X (q + 2)).obj
      obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq P1 g
      have hge : TopCat.Presheaf.germ P2 U x hxU
          ((K.d (q + 1) (q + 2)).hom.app (op U) s) =
          TopCat.Presheaf.germ P2 U x hxU 0 :=
        ((ConcreteCategory.congr_hom
          (TopCat.Presheaf.stalkFunctor_map_germ U x hxU (K.d (q + 1) (q + 2)).hom)
          s).symm.trans hg).trans (map_zero _).symm
      obtain ⟨U₁, hxU₁, hle₁, hle₂, hds⟩ := TopCat.Presheaf.germ_eq P2 x hxU hxU _ _ hge
      have heq12 : hle₁ = hle₂ := Subsingleton.elim _ _; cases heq12
      rw [map_zero] at hds
      let s₁ : P1.obj (op U₁) := P1.map hle₁.op s
      have hds₁ : (K.d (q + 1) (q + 2)).hom.app (op U₁) s₁ = 0 :=
        (ConcreteCategory.congr_hom
          ((K.d (q + 1) (q + 2)).hom.naturality hle₁.op) s).trans hds
      have hpeq : (Opens.map (prI Y)).obj U₁ = prodOpen U₁ ⊤ :=
        Opens.ext (by ext ⟨_, _⟩; exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩)
      let s₁' : (J.cocomplex.X (q + 1)).obj.obj (op (prodOpen U₁ ⊤)) :=
        (J.cocomplex.X (q + 1)).obj.map (homOfLE (le_of_eq hpeq.symm)).op s₁
      have hds₁' : (J.cocomplex.d (q + 1) (q + 2)).hom.app (op (prodOpen U₁ ⊤)) s₁' = 0 :=
        (ConcreteCategory.congr_hom ((J.cocomplex.d (q + 1) (q + 2)).hom.naturality
          (homOfLE (le_of_eq hpeq.symm)).op) s₁).trans
          ((congrArg ((J.cocomplex.X (q + 2)).obj.map (homOfLE (le_of_eq hpeq.symm)).op)
            hds₁).trans (map_zero _))
      obtain ⟨W, hW, hxW, A, _, hIA, u, hu⟩ :=
        prodI_good J q x U₁ hxU₁ ⊤ le_rfl zero_le_one le_rfl (fun _ _ => trivial) s₁' hds₁'
      have hWpeq : (Opens.map (prI Y)).obj W ≤ prodOpen W A := fun ⟨_, t⟩ hy =>
        ⟨hy, hIA t.2⟩
      let u' : P0.obj (op W) := (J.cocomplex.X q).obj.map (homOfLE hWpeq).op u
      have hdu' : (K.d q (q + 1)).hom.app (op W) u' =
          P1.map (homOfLE (hW.trans (leOfHom hle₁))).op s := by
        let Q : TopCat.Presheaf CMod (prodI Y) := (J.cocomplex.X (q + 1)).obj
        have h1 : (J.cocomplex.d q (q + 1)).hom.app (op ((Opens.map (prI Y)).obj W)) u' =
            Q.map (homOfLE hWpeq).op ((J.cocomplex.d q (q + 1)).hom.app (op (prodOpen W A)) u) := by
          exact ConcreteCategory.congr_hom
            ((J.cocomplex.d q (q + 1)).hom.naturality (homOfLE hWpeq).op) u
        refine h1.trans ((congrArg (Q.map (homOfLE hWpeq).op) hu).trans ?_)
        have hcomp_map : ∀ {Ω₁ Ω₂ Ω₃ : Opens (prodI Y)} (a : Ω₁ ≤ Ω₂) (b : Ω₂ ≤ Ω₃)
            (w : Q.obj (op Ω₃)),
            Q.map (homOfLE a).op (Q.map (homOfLE b).op w) = Q.map (homOfLE (a.trans b)).op w :=
          fun a b w => (ConcreteCategory.congr_hom (Q.map_comp (homOfLE b).op (homOfLE a).op) w).symm
        exact (hcomp_map hWpeq _ s₁').trans ((hcomp_map _ (leOfHom (eqToHom hpeq.symm)) s₁).trans
          (hcomp_map _ ((Opens.map (prI Y)).map hle₁).le s))
      refine ⟨TopCat.Presheaf.germ P0 W x hxW u', ?_⟩
      exact (ConcreteCategory.congr_hom
        (TopCat.Presheaf.stalkFunctor_map_germ W x hxW (K.d q (q + 1)).hom) u').trans
        ((congrArg _ hdu').trans
          (ConcreteCategory.congr_hom
            (TopCat.Presheaf.germ_res P1 (homOfLE (hW.trans (leOfHom hle₁))) x hxW) s))
    exact (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr hse
  exact @mkInjRes _ _ _ (constC Y) K hinj ι₀ hm hι hex₀ hex
lemma isIso_sheafHMap_prI (Y : TopCat.{0}) [LocallyConnectedSpace Y] (q : ℕ) :
    IsIso (sheafHMap (prI Y) q) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CMod (prI Y)
  let Pf : CSheaf (prodI Y) ⥤ CSheaf Y := TopCat.Sheaf.pushforward CMod (prI Y)
  let J := stdRes (prodI Y)
  let I := prIInjRes Y J
  let φ : ((TopCat.Sheaf.pullback CMod (prI Y)).mapHomologicalComplex _).obj I.cocomplex ⟶
      J.cocomplex :=
    { f := fun r =>
        show (TopCat.Sheaf.pullback CMod (prI Y)).obj (Pf.obj (J.cocomplex.X r)) ⟶
          J.cocomplex.X r from
        (adj.homEquiv (Pf.obj (J.cocomplex.X r)) (J.cocomplex.X r)).symm (𝟙 _)
      comm' := fun r s _ => (adj.homEquiv _ _).injective <|
        (adj.homEquiv_naturality_right _ _).trans <|
          (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans <|
          (Category.id_comp _).trans <| (Category.comp_id _).symm.trans <|
          (congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _).symm).trans
          (adj.homEquiv_naturality_left _ _).symm }
  have hφ : (TopCat.Sheaf.pullback CMod (prI Y)).map (I.ι.f 0) ≫ φ.f 0 =
      (pbCIso (prI Y)).hom ≫ J.ι.f 0 := by
    apply (adj.homEquiv _ _).injective
    have hl : adj.homEquiv _ _ ((TopCat.Sheaf.pullback CMod (prI Y)).map (I.ι.f 0) ≫ φ.f 0) =
        (constToPushPrIIso Y).hom ≫ Pf.map (J.ι.f 0) := by
      refine (adj.homEquiv_naturality_left (I.ι.f 0) (φ.f 0)).trans ?_
      have h1 : adj.homEquiv _ _ (φ.f 0) = 𝟙 (I.cocomplex.X 0) := Equiv.apply_symm_apply _ _
      have hI0 : I.ι.f 0 = (show ((CochainComplex.single₀ _).obj (constC Y)).X 0 ⟶ I.cocomplex.X 0
          from (constToPushPrIIso Y).hom ≫ Pf.map (J.ι.f 0)) := by
        dsimp [I, prIInjRes, mkInjRes]; simp; rfl
      exact (congrArg (I.ι.f 0 ≫ ·) h1).trans ((Category.comp_id _).trans hI0)
    have hr : adj.homEquiv _ _ ((pbCIso (prI Y)).hom ≫ J.ι.f 0) =
        (constToPushPrIIso Y).hom ≫ Pf.map (J.ι.f 0) := by
      refine (adj.homEquiv_naturality_right _ _).trans (congrArg (· ≫ Pf.map (J.ι.f 0)) ?_)
      exact (pbC_adj (prI Y)).trans
        (Category.assoc (cIsoLC Y cOne).hom
          (lcPbMap (prI Y) cOne) _).symm
    exact hl.trans hr.symm
  let adjIso : resC I ⊤ ≅ resC J ⊤ :=
    HomologicalComplex.Hom.isoOfComponents
      (fun r =>
        let Q : TopCat.Presheaf CMod (prodI Y) := (J.cocomplex.X r).obj
        let h1 : (Opens.map (prI Y)).obj ⊤ ≤ ⊤ := le_top
        let h2 : (⊤ : Opens (prodI Y)) ≤ (Opens.map (prI Y)).obj ⊤ := fun _ _ => trivial
        show Q.obj (op ((Opens.map (prI Y)).obj ⊤)) ≅ Q.obj (op ⊤) from
          { hom := Q.map (homOfLE h2).op
            inv := Q.map (homOfLE h1).op
            hom_inv_id := (Q.map_comp _ _).symm.trans
              ((congrArg Q.map (Subsingleton.elim _ _)).trans (Q.map_id _))
            inv_hom_id := (Q.map_comp _ _).symm.trans
              ((congrArg Q.map (Subsingleton.elim _ _)).trans (Q.map_id _)) })
      (fun r s _ => (J.cocomplex.d r s).hom.naturality _)
  have hadj_id : adjSecMap (prI Y) φ = adjIso.hom :=
    HomologicalComplex.Hom.ext (funext fun r =>
      (congrArg (fun t : I.cocomplex.X r ⟶ _ => t.hom.app (op ⊤))
        (Equiv.apply_symm_apply (adj.homEquiv _ _) (𝟙 _))).trans
        ((J.cocomplex.X r).obj.map_id _).symm)
  have : IsIso (adjSecMap (prI Y) φ) := hadj_id ▸ inferInstance
  have : IsIso (HomologicalComplex.homologyMap (adjSecMap (prI Y) φ) q) := inferInstance
  exact sheafHMap_iso_of_adj (prI Y) I J φ hφ q
lemma sheafHMap_inlI_eq (Y : TopCat.{0}) [LocallyConnectedSpace Y] (q : ℕ) :
    sheafHMap (inlI Y u0) q = sheafHMap (inlI Y u1) q := by
  have := isIso_sheafHMap_prI Y q
  rw [← cancel_epi (sheafHMap (prI Y) q), ← sheafHMap_comp, ← sheafHMap_comp]
  rfl
lemma sheafH_contractible_succ {Y : TopCat.{0}} [LocallyConnectedSpace Y]
    (y₀ : Y) (H : prodI Y ⟶ Y)
    (h0 : ∀ y : Y, H (y, u0) = y₀) (h1 : ∀ y : Y, H (y, u1) = y) (q : ℕ) :
    IsZero (sheafH Y (q + 1)) := by
  let pt : TopCat.{0} := TopCat.of PUnit.{1}
  let toPt : Y ⟶ pt := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  let fromPt : pt ⟶ Y := TopCat.ofHom ⟨fun _ => y₀, continuous_const⟩
  have hf0 : inlI Y u0 ≫ H = toPt ≫ fromPt := by ext y; exact h0 y
  have hf1 : inlI Y u1 ≫ H = 𝟙 Y := by ext y; exact h1 y
  have hid : 𝟙 (sheafH Y (q + 1)) =
      sheafHMap fromPt (q + 1) ≫ sheafHMap toPt (q + 1) := by
    rw [← sheafHMap_id, ← hf1, sheafHMap_comp, ← sheafHMap_inlI_eq, ← sheafHMap_comp,
      hf0, sheafHMap_comp]
  have hz : IsZero (sheafH pt (q + 1)) := sheafH_unique_succ pt q
  have hzf : sheafHMap fromPt (q + 1) = 0 := hz.eq_of_tgt _ 0
  rw [IsZero.iff_id_eq_zero, hid, hzf, zero_comp]
lemma locallyConnected_of_isOpen_normed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV : IsOpen V) : LocallyConnectedSpace (TopCat.of V) := by
  have : LocallyConnectedSpace E :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr fun x U hU => by
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
      exact ⟨Metric.ball x r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr,
        ⟨⟨x, Metric.mem_ball_self hr⟩, (convex_ball x r).isPreconnected⟩⟩
  exact hV.locallyConnectedSpace
def IsStarShapedAt {E : Type} [AddCommGroup E] [Module ℝ E] (V : Set E) (p₀ : E) : Prop :=
  p₀ ∈ V ∧ ∀ y ∈ V, ∀ t : unitI, (1 - t.1) • p₀ + t.1 • y ∈ V
lemma isStarShaped_of_convex {E : Type} [AddCommGroup E] [Module ℝ E] {V : Set E}
    (hV : Convex ℝ V) {p₀ : E} (hp : p₀ ∈ V) : IsStarShapedAt V p₀ :=
  ⟨hp, fun _ hy t => hV hp hy (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 t.1)⟩
lemma pconn_star {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {p₀ : E} (hstar : IsStarShapedAt V p₀) : _root_.IsPreconnected V := by
  have : PreconnectedSpace unitI := Subtype.preconnectedSpace isPreconnected_Icc
  let seg : E → Set E := fun y => Set.range (fun t : unitI => (1 - t.1) • p₀ + t.1 • y)
  let fam : Set (Set E) := {S | ∃ y ∈ V, S = seg y}
  have heq : V = ⋃₀ fam := by
    ext y; constructor
    · intro hy
      refine ⟨seg y, ⟨y, hy, rfl⟩, u1, ?_⟩
      change (1 - (1 : ℝ)) • p₀ + (1 : ℝ) • y = y; simp
    · rintro ⟨_, ⟨z, hz, rfl⟩, t, rfl⟩; exact hstar.2 z hz t
  rw [heq]
  refine isPreconnected_sUnion p₀ fam (fun S hS => ?_) (fun S hS => ?_)
  · rcases hS with ⟨z, _, rfl⟩
    refine ⟨u0, ?_⟩
    change (1 - (0 : ℝ)) • p₀ + (0 : ℝ) • z = p₀; simp
  · rcases hS with ⟨z, _, rfl⟩
    exact isPreconnected_range
      (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const))
lemma sheafH_starShaped_succ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV : IsOpen V) {p₀ : E} (hstar : IsStarShapedAt V p₀) (q : ℕ) :
    IsZero (sheafH (TopCat.of V) (q + 1)) := by
  have : LocallyConnectedSpace (TopCat.of V) := locallyConnected_of_isOpen_normed hV
  let H : prodI (TopCat.of V) ⟶ TopCat.of V :=
    TopCat.ofHom
      { toFun := fun p => ⟨(1 - p.2.1) • p₀ + p.2.1 • p.1.1, hstar.2 p.1.1 p.1.2 p.2⟩
        continuous_toFun :=
          (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
            continuous_const).add
            ((continuous_subtype_val.comp continuous_snd).smul
              (continuous_subtype_val.comp continuous_fst))).subtype_mk _ }
  refine sheafH_contractible_succ (⟨p₀, hstar.1⟩ : TopCat.of V) H (fun y => Subtype.ext ?_)
    (fun y => Subtype.ext ?_) q
  · change (1 - (0 : ℝ)) • p₀ + (0 : ℝ) • y.1 = p₀; simp
  · change (1 - (1 : ℝ)) • p₀ + (1 : ℝ) • y.1 = y.1; simp
def IsOneDim (M : CMod) : Prop := Nonempty (M ≅ cOne)
lemma isOneDim_of_iso {M N : CMod} (e : M ≅ N) (h : IsOneDim N) : IsOneDim M :=
  let ⟨eN⟩ := h; ⟨e ≪≫ eN⟩
lemma cOne_hom_apply (g : cOne ⟶ cOne) (z : ℂ) : g z = z * g (1 : ℂ) := by
  have h : z • (1 : ℂ) = z := (smul_eq_mul z 1).trans (mul_one z)
  conv_lhs => rw [← h]
  exact g.hom.map_smul z (1 : ℂ)
lemma cOne_isIso_of_ne_zero (g : cOne ⟶ cOne) (h : g (1 : ℂ) ≠ 0) : IsIso g :=
  let gi : cOne ⟶ cOne := ModuleCat.ofHom
    { toFun := fun z : ℂ => (g (1 : ℂ))⁻¹ * z
      map_add' := mul_add _
      map_smul' := fun c z => by dsimp; ring }
  ⟨gi,
    ModuleCat.hom_ext <| LinearMap.ext fun z => by
      let a : ℂ := g (1 : ℂ)
      have ha : a ≠ 0 := h
      change a⁻¹ * g z = z
      rw [cOne_hom_apply]; change a⁻¹ * (z * a) = z
      rw [← mul_assoc, mul_comm a⁻¹ z, mul_assoc, inv_mul_cancel₀ ha, mul_one],
    ModuleCat.hom_ext <| LinearMap.ext fun z => by
      let a : ℂ := g (1 : ℂ)
      have ha : a ≠ 0 := h
      change g (a⁻¹ * z) = z
      rw [cOne_hom_apply]; change (a⁻¹ * z) * a = z
      rw [mul_assoc, mul_comm z a, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]⟩
lemma isIso_of_mono_oneDim {M N : CMod} (f : M ⟶ N) [Mono f]
    (hM : IsOneDim M) (hN : IsOneDim N) : IsIso f := by
  rcases hM with ⟨eM⟩; rcases hN with ⟨eN⟩
  let g : cOne ⟶ cOne := eM.inv ≫ f ≫ eN.hom
  have hg : g (1 : ℂ) ≠ 0 := by
    intro h0
    have hgz : g = 0 := ModuleCat.hom_ext <| LinearMap.ext fun z =>
      (cOne_hom_apply g z).trans (by rw [h0, mul_zero]; rfl)
    have hfz : eM.inv ≫ f = 0 := by
      have := congrArg (· ≫ eN.inv) hgz
      simpa [g, Category.assoc] using this
    have heM : eM.inv = 0 := (cancel_mono f).mp (hfz.trans zero_comp.symm)
    have h1 : (1 : ℂ) = 0 := by
      have := ConcreteCategory.congr_hom eM.inv_hom_id (1 : ℂ)
      rw [heM, zero_comp] at this
      exact this.symm
    exact one_ne_zero h1
  have : IsIso g := cOne_isIso_of_ne_zero g hg
  have hfeq : f = eM.hom ≫ g ≫ eN.inv := by simp [g, Category.assoc]
  rw [hfeq]; infer_instance
lemma exists_ne_zero_of_oneDim {M : CMod} (hM : IsOneDim M) : ∃ v : M, v ≠ 0 := by
  rcases hM with ⟨e⟩
  refine ⟨e.inv (1 : ℂ), fun h => (one_ne_zero : (1 : ℂ) ≠ 0) ?_⟩
  have := congrArg e.hom h
  rw [map_zero] at this
  exact (ConcreteCategory.congr_hom e.inv_hom_id (1 : ℂ)).symm.trans this
lemma biprod_isZ {C : Type*} [Category* C] [Abelian C] {K L : CochainComplex C ℕ} {q : ℕ}
    (hK : IsZero (K.homology q)) (hL : IsZero (L.homology q)) :
    IsZero ((biprodComplex K L).homology q) :=
  IsZero.of_iso (by
    rw [IsZero.iff_id_eq_zero]
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [hK.eq_of_src (𝟙 _) 0,
      hL.eq_of_src (𝟙 _) 0]) (biprodComplexHomologyIso K L q)
lemma resComplex_bot_isZero {Y : TopCat.{0}} (I : InjectiveResolution (constC Y)) (q : ℕ) :
    IsZero ((resC I ⊥).homology q) :=
  have : IsEmpty (⊥ : Opens Y) := ⟨fun x => x.2⟩
  IsZero.of_iso (sheafH_empty (TopCat.of (⊥ : Opens Y)) q) (resComplexIsoOpen I ⊥ q)
lemma resComplexMap_comp {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {W₁ W₂ W₃ : Opens Y} (h₁ : W₁ ≤ W₂) (h₂ : W₂ ≤ W₃) :
    rcMap I h₂ ≫ rcMap I h₁ = rcMap I (h₁.trans h₂) :=
  HomologicalComplex.Hom.ext (funext fun r =>
    ((I.cocomplex.X r).obj.map_comp (homOfLE h₂).op (homOfLE h₁).op).symm)
lemma resComplexMap_self {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {W : Opens Y} (h : W ≤ W) : rcMap I h = 𝟙 (resC I W) :=
  HomologicalComplex.Hom.ext (funext fun r =>
    (congrArg (I.cocomplex.X r).obj.map (Subsingleton.elim _ _)).trans
      ((I.cocomplex.X r).obj.map_id _))
noncomputable def rcEqIso {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {U V : Opens Y} (h : U = V) : resC I U ≅ resC I V where
  hom := rcMap I (le_of_eq h.symm)
  inv := rcMap I (le_of_eq h)
  hom_inv_id := (resComplexMap_comp I _ _).trans (resComplexMap_self I _)
  inv_hom_id := (resComplexMap_comp I _ _).trans (resComplexMap_self I _)
lemma upRel (p : ℕ) : (ComplexShape.up ℕ).Rel p (p + 1) := rfl
noncomputable def resComplexDisjH0Iso {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {A B : Opens Y} (hdisj : A ⊓ B = ⊥)
    (hA : _root_.IsPreconnected (A : Set Y)) (hB : _root_.IsPreconnected (B : Set Y))
    (xA : A) (xB : B) :
    (resC I (A ⊔ B)).homology 0 ≅ cOne ⊞ cOne := by
  have hSE := mvShortComplex_shortExact I A B
  have hz : IsZero ((resC I (A ⊓ B)).homology 0) :=
    IsZero.of_iso (resComplex_bot_isZero I 0)
      (HomologicalComplex.homologyMapIso (rcEqIso I hdisj) 0)
  have hepi : Epi (HomologicalComplex.homologyMap (mvShortComplex I A B).f 0) :=
    (hSE.homology_exact₂ 0).epi_f (hz.eq_of_tgt _ 0)
  have hmono : Mono (HomologicalComplex.homologyMap (mvShortComplex I A B).f 0) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    intro u v huv
    let eU := resComplexH0Iso I (A ⊔ B)
    have hcomp : ∀ U' (hU' : U' ≤ A ⊔ B),
        HomologicalComplex.homologyMap (rcMap I hU') 0 =
          eU.hom ≫ (constC Y).obj.map (homOfLE hU').op ≫ (resComplexH0Iso I U').inv := by
      intro U' hU'
      rw [← cancel_epi eU.inv, ← cancel_mono (resComplexH0Iso I U').hom]
      have hL := resComplexH0Iso_natural I hU'
      refine hL.trans ?_
      simp only [eU, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    let bIso := biprodComplexHomologyIso (resC I A) (resC I B) 0
    have hfu := congrArg (bIso.hom ≫ biprod.fst) huv
    have hfv := congrArg (bIso.hom ≫ biprod.snd) huv
    have hm1 : HomologicalComplex.homologyMap (rcMap I (le_sup_left : A ≤ A ⊔ B)) 0 u =
        HomologicalComplex.homologyMap (rcMap I (le_sup_left : A ≤ A ⊔ B)) 0 v := by
      have hf1 : (mvShortComplex I A B).f ≫ biprodComplexFst _ _ =
          rcMap I (le_sup_left : A ≤ A ⊔ B) :=
        HomologicalComplex.Hom.ext (funext fun _ => biprod.lift_fst _ _)
      have hcomm : HomologicalComplex.homologyMap (mvShortComplex I A B).f 0 ≫
          bIso.hom ≫ biprod.fst =
          HomologicalComplex.homologyMap (rcMap I (le_sup_left : A ≤ A ⊔ B)) 0 :=
        (congrArg (_ ≫ ·) (biprod.lift_fst _ _)).trans
          ((HomologicalComplex.homologyMap_comp _ _ 0).symm.trans
            (congrArg (fun t => HomologicalComplex.homologyMap t 0) hf1))
      exact (ConcreteCategory.congr_hom hcomm u).symm.trans
        (hfu.trans (ConcreteCategory.congr_hom hcomm v))
    have hm2 : HomologicalComplex.homologyMap (rcMap I (le_sup_right : B ≤ A ⊔ B)) 0 u =
        HomologicalComplex.homologyMap (rcMap I (le_sup_right : B ≤ A ⊔ B)) 0 v := by
      have hf2 : (mvShortComplex I A B).f ≫ biprodComplexSnd _ _ =
          rcMap I (le_sup_right : B ≤ A ⊔ B) :=
        HomologicalComplex.Hom.ext (funext fun _ => biprod.lift_snd _ _)
      have hcomm : HomologicalComplex.homologyMap (mvShortComplex I A B).f 0 ≫
          bIso.hom ≫ biprod.snd =
          HomologicalComplex.homologyMap (rcMap I (le_sup_right : B ≤ A ⊔ B)) 0 :=
        (congrArg (_ ≫ ·) (biprod.lift_snd _ _)).trans
          ((HomologicalComplex.homologyMap_comp _ _ 0).symm.trans
            (congrArg (fun t => HomologicalComplex.homologyMap t 0) hf2))
      exact (ConcreteCategory.congr_hom hcomm u).symm.trans
        (hfv.trans (ConcreteCategory.congr_hom hcomm v))
    let cIso := cIsoLC Y cOne
    let toLC : (resC I (A ⊔ B)).homology 0 ≅
        (lcSh Y cOne).obj.obj (op (A ⊔ B)) :=
      eU ≪≫ (secFunctor Y (A ⊔ B)).mapIso cIso
    apply (ModuleCat.mono_iff_injective toLC.hom).mp inferInstance
    apply LocallyConstant.ext; intro ⟨y, hy⟩
    rcases hy with hyA | hyB
    · have ha1 : (constC Y).obj.map (homOfLE (le_sup_left : A ≤ A ⊔ B)).op (eU.hom u) =
          (constC Y).obj.map (homOfLE (le_sup_left : A ≤ A ⊔ B)).op (eU.hom v) := by
        apply (ModuleCat.mono_iff_injective (resComplexH0Iso I A).inv).mp inferInstance
        have := hm1; rw [hcomp A le_sup_left] at this; exact this
      have ha2 := congrArg (cIso.hom.hom.app (op A)) ha1
      have hn1 := ConcreteCategory.congr_hom
        (cIso.hom.hom.naturality (homOfLE (le_sup_left : A ≤ A ⊔ B)).op) (eU.hom u)
      have hn2 := ConcreteCategory.congr_hom
        (cIso.hom.hom.naturality (homOfLE (le_sup_left : A ≤ A ⊔ B)).op) (eU.hom v)
      exact congrArg (fun f : LocallyConstant A cOne => f ⟨y, hyA⟩)
        (hn1.symm.trans (ha2.trans hn2))
    · have hb1 : (constC Y).obj.map (homOfLE (le_sup_right : B ≤ A ⊔ B)).op (eU.hom u) =
          (constC Y).obj.map (homOfLE (le_sup_right : B ≤ A ⊔ B)).op (eU.hom v) := by
        apply (ModuleCat.mono_iff_injective (resComplexH0Iso I B).inv).mp inferInstance
        have := hm2; rw [hcomp B le_sup_right] at this; exact this
      have hb2 := congrArg (cIso.hom.hom.app (op B)) hb1
      have hn1 := ConcreteCategory.congr_hom
        (cIso.hom.hom.naturality (homOfLE (le_sup_right : B ≤ A ⊔ B)).op) (eU.hom u)
      have hn2 := ConcreteCategory.congr_hom
        (cIso.hom.hom.naturality (homOfLE (le_sup_right : B ≤ A ⊔ B)).op) (eU.hom v)
      exact congrArg (fun f : LocallyConstant B cOne => f ⟨y, hyB⟩)
        (hn1.symm.trans (hb2.trans hn2))
  let mf0 := HomologicalComplex.homologyMap (mvShortComplex I A B).f 0
  have : IsIso mf0 := @isIso_of_mono_of_epi _ _ _ _ _ mf0 hmono hepi
  exact @asIso _ _ _ _ mf0 this ≪≫
    biprodComplexHomologyIso _ _ 0 ≪≫
    biprod.mapIso (rcH0Iso I A hA xA) (rcH0Iso I B hB xB)
lemma abDisjProj1 {C : Type*} [Category* C] [Abelian C]
    {K₀ K₁ K₂ : CochainComplex C ℕ} {M₁ M₂ : C}
    (a₁ : K₀ ⟶ K₁) (a₂ : K₀ ⟶ K₂) (f : K₀ ⟶ biprodComplex K₁ K₂)
    (hf : ∀ q, f.f q = biprod.lift (a₁.f q) (a₂.f q))
    (m₁ : K₁.homology 0 ⟶ M₁) (m₂ : K₂.homology 0 ⟶ M₂) :
    (HomologicalComplex.homologyMap f 0 ≫ (biprodComplexHomologyIso K₁ K₂ 0).hom ≫
      biprod.map m₁ m₂) ≫ biprod.fst = HomologicalComplex.homologyMap a₁ 0 ≫ m₁ := by
  simp only [biprodComplexHomologyIso, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc,
    ← HomologicalComplex.homologyMap_comp_assoc]
  exact congrArg (fun t => HomologicalComplex.homologyMap t 0 ≫ m₁)
    (HomologicalComplex.Hom.ext (funext fun q =>
      (congrArg (· ≫ biprod.fst) (hf q)).trans (biprod.lift_fst _ _)))
lemma abDisjProj2 {C : Type*} [Category* C] [Abelian C]
    {K₀ K₁ K₂ : CochainComplex C ℕ} {M₁ M₂ : C}
    (a₁ : K₀ ⟶ K₁) (a₂ : K₀ ⟶ K₂) (f : K₀ ⟶ biprodComplex K₁ K₂)
    (hf : ∀ q, f.f q = biprod.lift (a₁.f q) (a₂.f q))
    (m₁ : K₁.homology 0 ⟶ M₁) (m₂ : K₂.homology 0 ⟶ M₂) :
    (HomologicalComplex.homologyMap f 0 ≫ (biprodComplexHomologyIso K₁ K₂ 0).hom ≫
      biprod.map m₁ m₂) ≫ biprod.snd = HomologicalComplex.homologyMap a₂ 0 ≫ m₂ := by
  simp only [biprodComplexHomologyIso, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc,
    ← HomologicalComplex.homologyMap_comp_assoc]
  exact congrArg (fun t => HomologicalComplex.homologyMap t 0 ≫ m₂)
    (HomologicalComplex.Hom.ext (funext fun q =>
      (congrArg (· ≫ biprod.snd) (hf q)).trans (biprod.lift_snd _ _)))
lemma resComplexDisjH0Iso_fst {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {A B : Opens Y} (hdisj : A ⊓ B = ⊥)
    (hA : _root_.IsPreconnected (A : Set Y)) (hB : _root_.IsPreconnected (B : Set Y))
    (xA : A) (xB : B) :
    (resComplexDisjH0Iso I hdisj hA hB xA xB).hom ≫ biprod.fst =
      HomologicalComplex.homologyMap (rcMap I (le_sup_left : A ≤ A ⊔ B)) 0 ≫
        (rcH0Iso I A hA xA).hom :=
  abDisjProj1 (rcMap I le_sup_left) (rcMap I le_sup_right) (mvShortComplex I A B).f
    (fun _ => rfl) (rcH0Iso I A hA xA).hom (rcH0Iso I B hB xB).hom
lemma resComplexDisjH0Iso_snd {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {A B : Opens Y} (hdisj : A ⊓ B = ⊥)
    (hA : _root_.IsPreconnected (A : Set Y)) (hB : _root_.IsPreconnected (B : Set Y))
    (xA : A) (xB : B) :
    (resComplexDisjH0Iso I hdisj hA hB xA xB).hom ≫ biprod.snd =
      HomologicalComplex.homologyMap (rcMap I (le_sup_right : B ≤ A ⊔ B)) 0 ≫
        (rcH0Iso I B hB xB).hom :=
  abDisjProj2 (rcMap I le_sup_left) (rcMap I le_sup_right) (mvShortComplex I A B).f
    (fun _ => rfl) (rcH0Iso I A hA xA).hom (rcH0Iso I B hB xB).hom
lemma resComplexH0ConnIso_indep {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    (U : Opens Y) (hU : _root_.IsPreconnected (U : Set Y)) (x₁ x₂ : U) :
    rcH0Iso I U hU x₁ = rcH0Iso I U hU x₂ := by
  ext : 1
  dsimp [rcH0Iso, locConstConnIso, locConstEval]
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
  let g := (cIsoLC Y cOne).hom.hom.app (op U) ((resComplexH0Iso I U).hom s)
  have : PreconnectedSpace U := Subtype.preconnectedSpace hU
  exact g.isLocallyConstant.apply_eq_of_preconnectedSpace x₁ x₂
lemma resComplexDisj_succ_zero {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {A B : Opens Y} (hdisj : A ⊓ B = ⊥) (q : ℕ)
    (hA : IsZero ((resC I A).homology (q + 1)))
    (hB : IsZero ((resC I B).homology (q + 1))) :
    IsZero ((resC I (A ⊔ B)).homology (q + 1)) := by
  have hSE := mvShortComplex_shortExact I A B
  have hz3 : IsZero ((resC I (A ⊓ B)).homology q) :=
    IsZero.of_iso (resComplex_bot_isZero I q)
      (HomologicalComplex.homologyMapIso (rcEqIso I hdisj) q)
  have hz2 : IsZero ((mvShortComplex I A B).X₂.homology (q + 1)) :=
    biprod_isZ hA hB
  exact (hSE.homology_exact₁ q (q + 1) (upRel q)).isZero_of_both_zeros
    (hz3.eq_of_src _ 0) (hz2.eq_of_tgt _ 0)
lemma abBiprodMat {C : Type*} [Category* C] [Abelian C] {M : C} (φ : M ⊞ M ⟶ M ⊞ M)
    (h11 : biprod.inl ≫ φ ≫ biprod.fst = 𝟙 M)
    (h12 : biprod.inl ≫ φ ≫ biprod.snd = 𝟙 M)
    (h21 : biprod.inr ≫ φ ≫ biprod.fst = -𝟙 M)
    (h22 : biprod.inr ≫ φ ≫ biprod.snd = -𝟙 M) :
    φ = biprod.desc (biprod.lift (𝟙 M) (𝟙 M)) (-biprod.lift (𝟙 M) (𝟙 M)) := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  · simp [Category.assoc, h11]
  · simp [Category.assoc, h12]
  · simp [Category.assoc, h21]
  · simp [Category.assoc, h22]
lemma abDeltaNatIso {C : Type*} [Category* C] [Abelian C]
    {E1 Er : ShortComplex (CochainComplex C ℕ)} (m : E1 ⟶ Er)
    (h1 : E1.ShortExact) (hr : Er.ShortExact) (q : ℕ)
    (h1a : IsZero (E1.X₂.homology (q + 1))) (h1b : IsZero (E1.X₂.homology (q + 2)))
    (hra : IsZero (Er.X₂.homology (q + 1))) (hrb : IsZero (Er.X₂.homology (q + 2)))
    (hτ : IsIso (HomologicalComplex.homologyMap m.τ₃ (q + 1))) :
    IsIso (HomologicalComplex.homologyMap m.τ₁ (q + 2)) := by
  have hd1 : IsIso (h1.δ (q + 1) (q + 2) (upRel (q + 1))) :=
    h1.isIso_δ (q + 1) (q + 2) (upRel (q + 1)) h1a h1b
  have hdr : IsIso (hr.δ (q + 1) (q + 2) (upRel (q + 1))) :=
    hr.isIso_δ (q + 1) (q + 2) (upRel (q + 1)) hra hrb
  have hnat := HomologicalComplex.HomologySequence.δ_naturality m h1 hr (q + 1) (q + 2)
    (upRel (q + 1))
  have hri : IsIso (HomologicalComplex.homologyMap m.τ₃ (q + 1) ≫
      hr.δ (q + 1) (q + 2) (upRel (q + 1))) := @IsIso.comp_isIso C _ _ _ _ _ _ hτ hdr
  exact @IsIso.of_isIso_comp_left C _ _ _ _ (h1.δ (q + 1) (q + 2) (upRel (q + 1))) _ hd1
    (hnat.symm ▸ hri)
lemma abSeZero1 {C : Type*} [Category* C] [Abelian C]
    {E : ShortComplex (CochainComplex C ℕ)} (hSE : E.ShortExact) (q : ℕ)
    (h3 : IsZero (E.X₃.homology q)) (h2 : IsZero (E.X₂.homology (q + 1))) :
    IsZero (E.X₁.homology (q + 1)) :=
  (hSE.homology_exact₁ q (q + 1) (upRel q)).isZero_of_both_zeros
    (h3.eq_of_src _ 0) (h2.eq_of_tgt _ 0)
lemma abSeEpiZero1 {C : Type*} [Category* C] [Abelian C]
    {E : ShortComplex (CochainComplex C ℕ)} (hSE : E.ShortExact)
    (hepi : Epi (HomologicalComplex.homologyMap E.g 0)) (h2 : IsZero (E.X₂.homology 1)) :
    IsZero (E.X₁.homology 1) :=
  (hSE.homology_exact₁ 0 1 (upRel 0)).isZero_of_both_zeros
    ((@cancel_epi _ _ _ _ _ _ hepi _ _).mp ((hSE.comp_δ 0 1 (upRel 0)).trans comp_zero.symm))
    (h2.eq_of_tgt _ 0)
lemma abSeDeltaDim {C : Type*} [Category* C] [Abelian C] {M : C}
    {E : ShortComplex (CochainComplex C ℕ)} (hSE : E.ShortExact) (q : ℕ)
    (h2a : IsZero (E.X₂.homology (q + 1))) (h2b : IsZero (E.X₂.homology (q + 2)))
    (h3 : Nonempty (E.X₃.homology (q + 1) ≅ M)) :
    Nonempty (E.X₁.homology (q + 2) ≅ M) :=
  let ⟨e⟩ := h3; ⟨(hSE.δIso (q + 1) (q + 2) (upRel (q + 1)) h2a h2b).symm ≪≫ e⟩
lemma abExcH2 {C : Type*} [Category* C] [Abelian C] {M : C}
    {E : ShortComplex (CochainComplex C ℕ)} (hSE : E.ShortExact)
    (hg0 : IsIso (HomologicalComplex.homologyMap E.g 0))
    (h2z : ∀ q : ℕ, IsZero (E.X₂.homology (q + 1)))
    (h31 : Nonempty (E.X₃.homology 1 ≅ M))
    (h3z : ∀ q : ℕ, IsZero (E.X₃.homology (q + 2))) :
    Nonempty (E.X₁.homology 2 ≅ M) ∧ ∀ q : ℕ, q ≠ 2 → IsZero (E.X₁.homology q) := by
  have : IsIso (HomologicalComplex.homologyMap E.g 0) := hg0
  have : IsIso (hSE.δ 1 2 (upRel 1)) := hSE.isIso_δ 1 2 (upRel 1) (h2z 0) (h2z 1)
  refine ⟨let ⟨e⟩ := h31; ⟨(asIso (hSE.δ 1 2 (upRel 1))).symm ≪≫ e⟩, fun q hq => ?_⟩
  match q with
  | 0 =>
    have : Mono E.f := hSE.mono_f
    have : Mono (E.f.f 0) := (HomologicalComplex.eval C (ComplexShape.up ℕ) 0).map_mono E.f
    have : Mono (HomologicalComplex.cyclesMap E.f 0 ≫ E.X₂.iCycles 0) := by
      rw [HomologicalComplex.cyclesMap_i]; exact mono_comp _ _
    have : Mono (HomologicalComplex.cyclesMap E.f 0) :=
      mono_of_mono (HomologicalComplex.cyclesMap E.f 0) (E.X₂.iCycles 0)
    have : Mono (E.X₁.isoHomologyπ₀.hom ≫ HomologicalComplex.homologyMap E.f 0) := by
      rw [show E.X₁.isoHomologyπ₀.hom ≫ HomologicalComplex.homologyMap E.f 0 =
        HomologicalComplex.cyclesMap E.f 0 ≫ E.X₂.isoHomologyπ₀.hom from
        HomologicalComplex.homologyπ_naturality E.f 0]
      exact mono_comp _ _
    have : Mono (HomologicalComplex.homologyMap E.f 0) :=
      (Iso.inv_hom_id_assoc E.X₁.isoHomologyπ₀ (HomologicalComplex.homologyMap E.f 0)) ▸
        mono_comp E.X₁.isoHomologyπ₀.inv _
    have h0 : HomologicalComplex.homologyMap E.f 0 = 0 :=
      (cancel_mono (HomologicalComplex.homologyMap E.g 0)).mp (by
        rw [← HomologicalComplex.homologyMap_comp, E.zero, HomologicalComplex.homologyMap_zero,
          zero_comp])
    exact (IsZero.iff_id_eq_zero _).mpr ((cancel_mono (HomologicalComplex.homologyMap E.f 0)).mp
      (by rw [h0, comp_zero, comp_zero]))
  | 1 => exact abSeEpiZero1 hSE inferInstance (h2z 0)
  | 2 => exact False.elim (hq rfl)
  | q' + 3 => exact abSeZero1 hSE (q' + 2) (h3z q') (h2z (q' + 2))
lemma abCyclesCob {H2 H1 : CochainComplex CMod ℕ} (resH : H2 ⟶ H1) (z₁ : H2.cycles 4)
    (ψ : H1.X 3) (hd : H1.d 3 4 ψ = resH.f 4 (H2.iCycles 4 z₁)) :
    HomologicalComplex.homologyMap resH 4 (H2.homologyπ 4 z₁) = 0 := by
  have hψd : H1.toCycles 3 4 ψ = HomologicalComplex.cyclesMap resH 4 z₁ :=
    (ModuleCat.mono_iff_injective (H1.iCycles 4)).mp inferInstance
      ((ConcreteCategory.congr_hom (H1.toCycles_i 3 4) ψ).trans
        (hd.trans (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i resH 4) z₁).symm))
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality resH 4) z₁).trans
    ((congrArg (H1.homologyπ 4) hψd.symm).trans
      (ConcreteCategory.congr_hom (H1.toCycles_comp_homologyπ 3 4) ψ))
lemma abMvH1 {C : Type*} [Category* C] [Abelian C] {H₂ H₃ H₁ M : C}
    (g₀ : H₂ ⟶ H₃) (δ : H₃ ⟶ H₁) [Epi δ] (h0 : g₀ ≫ δ = 0)
    (hex : (ShortComplex.mk g₀ δ h0).Exact)
    (e₂ : H₂ ≅ M ⊞ M) (e₃ : H₃ ≅ M ⊞ M)
    (hg : e₂.inv ≫ g₀ ≫ e₃.hom =
      biprod.desc (biprod.lift (𝟙 M) (𝟙 M)) (-biprod.lift (𝟙 M) (𝟙 M))) :
    ∃ e : H₁ ≅ M, δ ≫ e.hom = e₃.hom ≫ biprod.desc (𝟙 M) (-𝟙 M) := by
  let π : M ⊞ M ⟶ M := biprod.desc (𝟙 M) (-𝟙 M)
  let dg : M ⟶ M ⊞ M := biprod.lift (𝟙 M) (𝟙 M)
  have hgπ : g₀ ≫ (e₃.hom ≫ π) = 0 := (cancel_epi e₂.inv).mp <| by
    have h1 : (e₂.inv ≫ g₀ ≫ e₃.hom) ≫ π = 0 := by
      rw [hg]; apply biprod.hom_ext' <;> simp [π]
    simpa only [Category.assoc, comp_zero] using h1
  let φ : H₁ ⟶ M := hex.desc (e₃.hom ≫ π) hgπ
  have hφ : δ ≫ φ = e₃.hom ≫ π := hex.g_desc (e₃.hom ≫ π) hgπ
  have hdδ : dg ≫ e₃.inv ≫ δ = 0 := by
    have h1 : (biprod.inl : M ⟶ M ⊞ M) ≫ e₂.inv ≫ g₀ ≫ e₃.hom = dg :=
      (congrArg (biprod.inl ≫ ·) hg).trans (biprod.inl_desc _ _)
    rw [← h1]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, h0, comp_zero]
  have hπi : π ≫ (biprod.inl : M ⟶ M ⊞ M) = 𝟙 (M ⊞ M) - biprod.snd ≫ dg := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [π, dg]
  let ψ : M ⟶ H₁ := biprod.inl ≫ e₃.inv ≫ δ
  refine ⟨{ hom := φ, inv := ψ, hom_inv_id := ?_, inv_hom_id := ?_ }, hφ⟩
  · apply (cancel_epi δ).mp
    rw [← Category.assoc, hφ, Category.comp_id]
    calc (e₃.hom ≫ π) ≫ ψ
        = e₃.hom ≫ (π ≫ biprod.inl) ≫ e₃.inv ≫ δ := by simp only [ψ, Category.assoc]
      _ = e₃.hom ≫ e₃.inv ≫ δ - e₃.hom ≫ biprod.snd ≫ (dg ≫ e₃.inv ≫ δ) := by
          simp only [hπi, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
            Category.assoc]
      _ = δ := by rw [Iso.hom_inv_id_assoc, hdδ, comp_zero, comp_zero, sub_zero]
  · simp only [ψ, Category.assoc, hφ, Iso.inv_hom_id_assoc, π, biprod.inl_desc]
lemma abMvGComm {C : Type*} [Category* C] [Abelian C] {M : C}
    {K₁ K₂ K₃ : CochainComplex C ℕ}
    (b₁ : K₁ ⟶ K₃) (b₂ : K₂ ⟶ K₃) (g : biprodComplex K₁ K₂ ⟶ K₃)
    (hg : ∀ q, g.f q = biprod.desc (b₁.f q) (-b₂.f q))
    (eU : K₁.homology 0 ≅ M) (eV : K₂.homology 0 ≅ M) (eI : K₃.homology 0 ≅ M ⊞ M)
    (h11 : eU.inv ≫ HomologicalComplex.homologyMap b₁ 0 ≫ eI.hom ≫ biprod.fst = 𝟙 M)
    (h12 : eU.inv ≫ HomologicalComplex.homologyMap b₁ 0 ≫ eI.hom ≫ biprod.snd = 𝟙 M)
    (h21 : eV.inv ≫ HomologicalComplex.homologyMap b₂ 0 ≫ eI.hom ≫ biprod.fst = 𝟙 M)
    (h22 : eV.inv ≫ HomologicalComplex.homologyMap b₂ 0 ≫ eI.hom ≫ biprod.snd = 𝟙 M) :
    (biprodComplexHomologyIso K₁ K₂ 0 ≪≫ biprod.mapIso eU eV).inv ≫
      HomologicalComplex.homologyMap g 0 ≫ eI.hom =
      biprod.desc (biprod.lift (𝟙 M) (𝟙 M)) (-biprod.lift (𝟙 M) (𝟙 M)) := by
  have hl : biprodComplexInl K₁ K₂ ≫ g = b₁ :=
    HomologicalComplex.Hom.ext (funext fun q =>
      (congrArg (biprod.inl ≫ ·) (hg q)).trans (biprod.inl_desc _ _))
  have hr : biprodComplexInr K₁ K₂ ≫ g = -b₂ :=
    HomologicalComplex.Hom.ext (funext fun q =>
      (congrArg (biprod.inr ≫ ·) (hg q)).trans (biprod.inr_desc _ _))
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  · simp only [biprodComplexHomologyIso, Iso.trans_inv, biprod.mapIso_inv, Category.assoc,
      biprod.inl_map_assoc, biprod.inl_desc_assoc, biprod.lift_fst,
      ← HomologicalComplex.homologyMap_comp_assoc, hl]; exact h11
  · simp only [biprodComplexHomologyIso, Iso.trans_inv, biprod.mapIso_inv, Category.assoc,
      biprod.inl_map_assoc, biprod.inl_desc_assoc, biprod.lift_snd,
      ← HomologicalComplex.homologyMap_comp_assoc, hl]; exact h12
  · simp only [biprodComplexHomologyIso, Iso.trans_inv, biprod.mapIso_inv, Category.assoc,
      biprod.inr_map_assoc, biprod.inr_desc_assoc, biprod.lift_fst, Preadditive.neg_comp,
      Preadditive.comp_neg, ← HomologicalComplex.homologyMap_comp_assoc, hr,
      HomologicalComplex.homologyMap_neg]; exact congrArg Neg.neg h21
  · simp only [biprodComplexHomologyIso, Iso.trans_inv, biprod.mapIso_inv, Category.assoc,
      biprod.inr_map_assoc, biprod.inr_desc_assoc, biprod.lift_snd, Preadditive.neg_comp,
      Preadditive.comp_neg, ← HomologicalComplex.homologyMap_comp_assoc, hr,
      HomologicalComplex.homologyMap_neg]; exact congrArg Neg.neg h22
lemma abMvH1ResIso {C : Type*} [Category* C] [Abelian C] {M : C}
    {S S' : ShortComplex (CochainComplex C ℕ)} (φ : S ⟶ S')
    (hSE : S.ShortExact) (hSE' : S'.ShortExact) (hE : Epi (hSE.δ 0 1 (upRel 0)))
    {r₁ : S.X₁.homology 1 ≅ M} {r₂ : S'.X₁.homology 1 ≅ M}
    {u₁ : S.X₃.homology 0 ⟶ M ⊞ M} {u₂ : S'.X₃.homology 0 ⟶ M ⊞ M}
    (hr₁ : hSE.δ 0 1 (upRel 0) ≫ r₁.hom = u₁ ≫ biprod.desc (𝟙 M) (-𝟙 M))
    (hr₂ : hSE'.δ 0 1 (upRel 0) ≫ r₂.hom = u₂ ≫ biprod.desc (𝟙 M) (-𝟙 M))
    (hc1 : HomologicalComplex.homologyMap φ.τ₃ 0 ≫ u₂ ≫ biprod.fst = u₁ ≫ biprod.fst)
    (hc2 : HomologicalComplex.homologyMap φ.τ₃ 0 ≫ u₂ ≫ biprod.snd = u₁ ≫ biprod.snd) :
    IsIso (HomologicalComplex.homologyMap φ.τ₁ 1) := by
  have hc : HomologicalComplex.homologyMap φ.τ₃ 0 ≫ u₂ = u₁ := by
    apply biprod.hom_ext <;> simp only [Category.assoc, hc1, hc2]
  have hnat := HomologicalComplex.HomologySequence.δ_naturality φ hSE hSE' 0 1 (upRel 0)
  have hm : HomologicalComplex.homologyMap φ.τ₁ 1 = r₁.hom ≫ r₂.inv := by
    rw [← cancel_mono r₂.hom, Category.assoc, r₂.inv_hom_id, Category.comp_id]
    refine (@cancel_epi _ _ _ _ _ _ hE).mp ?_
    rw [← Category.assoc, hnat, Category.assoc, hr₂, ← Category.assoc, hc, hr₁]
  rw [hm]; infer_instance
lemma mvH1OfDisjInter {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {U V A B : Opens Y} (hinter : U ⊓ V = A ⊔ B) (hdisj : A ⊓ B = ⊥)
    (hU : _root_.IsPreconnected (U : Set Y)) (hV : _root_.IsPreconnected (V : Set Y))
    (hA : _root_.IsPreconnected (A : Set Y)) (hB : _root_.IsPreconnected (B : Set Y))
    (xA : A) (xB : B)
    (hU1 : IsZero ((resC I U).homology 1))
    (hV1 : IsZero ((resC I V).homology 1)) :
    ∃ e : (resC I (U ⊔ V)).homology 1 ≅ cOne,
      (mvShortComplex_shortExact I U V).δ 0 1 (upRel 0) ≫ e.hom =
        HomologicalComplex.homologyMap (rcMap I (le_of_eq hinter.symm)) 0 ≫
          (resComplexDisjH0Iso I hdisj hA hB xA xB).hom ≫
          biprod.desc (𝟙 cOne) (-𝟙 cOne) := by
  have hSE := mvShortComplex_shortExact I U V
  have hAU : A ≤ U := (le_sup_left.trans (le_of_eq hinter.symm)).trans inf_le_left
  have hAV : A ≤ V := (le_sup_left.trans (le_of_eq hinter.symm)).trans inf_le_right
  have hBU : B ≤ U := (le_sup_right.trans (le_of_eq hinter.symm)).trans inf_le_left
  have hBV : B ≤ V := (le_sup_right.trans (le_of_eq hinter.symm)).trans inf_le_right
  let eInt : (resC I (U ⊓ V)).homology 0 ≅ cOne ⊞ cOne :=
    HomologicalComplex.homologyMapIso (rcEqIso I hinter) 0 ≪≫
      resComplexDisjH0Iso I hdisj hA hB xA xB
  have hfstE : eInt.hom ≫ biprod.fst =
      HomologicalComplex.homologyMap (rcMap I (le_sup_left.trans (le_of_eq hinter.symm))) 0 ≫
        (rcH0Iso I A hA xA).hom := by
    change HomologicalComplex.homologyMap (rcMap I (le_of_eq hinter.symm)) 0 ≫
      (resComplexDisjH0Iso I hdisj hA hB xA xB).hom ≫ biprod.fst = _
    rw [resComplexDisjH0Iso_fst, ← HomologicalComplex.homologyMap_comp_assoc, resComplexMap_comp]
  have hsndE : eInt.hom ≫ biprod.snd =
      HomologicalComplex.homologyMap (rcMap I (le_sup_right.trans (le_of_eq hinter.symm))) 0 ≫
        (rcH0Iso I B hB xB).hom := by
    change HomologicalComplex.homologyMap (rcMap I (le_of_eq hinter.symm)) 0 ≫
      (resComplexDisjH0Iso I hdisj hA hB xA xB).hom ≫ biprod.snd = _
    rw [resComplexDisjH0Iso_snd, ← HomologicalComplex.homologyMap_comp_assoc, resComplexMap_comp]
  have hcell : ∀ {W P : Opens Y} (hW : _root_.IsPreconnected (W : Set Y))
      (hP : _root_.IsPreconnected (P : Set Y)) (hIW : U ⊓ V ≤ W) (hPI : P ≤ U ⊓ V)
      (xW : W) (xP : P) {pr : cOne ⊞ cOne ⟶ cOne},
      eInt.hom ≫ pr = HomologicalComplex.homologyMap (rcMap I hPI) 0 ≫ (rcH0Iso I P hP xP).hom →
      (rcH0Iso I W hW xW).inv ≫ HomologicalComplex.homologyMap (rcMap I hIW) 0 ≫ eInt.hom ≫ pr =
        𝟙 cOne := by
    intro W P hW hP hIW hPI xW xP pr he
    rw [he, ← HomologicalComplex.homologyMap_comp_assoc, resComplexMap_comp,
      resComplexH0ConnIso_indep I W hW xW ⟨xP.1, hIW (hPI xP.2)⟩,
      rcH0_res I (hPI.trans hIW) hP hW xP]
  have hg_comm := abMvGComm (rcMap I (inf_le_left : U ⊓ V ≤ U))
    (rcMap I (inf_le_right : U ⊓ V ≤ V)) (mvShortComplex I U V).g (fun _ => rfl)
    (rcH0Iso I U hU ⟨xA.1, hAU xA.2⟩) (rcH0Iso I V hV ⟨xA.1, hAV xA.2⟩) eInt
    (hcell hU hA inf_le_left _ _ xA hfstE) (hcell hU hB inf_le_left _ _ xB hsndE)
    (hcell hV hA inf_le_right _ _ xA hfstE) (hcell hV hB inf_le_right _ _ xB hsndE)
  have : Epi (hSE.δ 0 1 (upRel 0)) := hSE.epi_δ 0 1 (upRel 0) (biprod_isZ hU1 hV1)
  obtain ⟨r, hr⟩ := abMvH1 _ (hSE.δ 0 1 (upRel 0)) (hSE.comp_δ 0 1 (upRel 0))
    (hSE.homology_exact₃ 0 1 (upRel 0)) _ eInt hg_comm
  exact ⟨r, hr.trans (Category.assoc _ _ _)⟩
lemma mvH1OfDisjInter_res_isIso {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {U V A B U' V' A' B' : Opens Y}
    (hU'U : U' ≤ U) (hV'V : V' ≤ V) (hA'A : A' ≤ A) (hB'B : B' ≤ B)
    (hinter : U ⊓ V = A ⊔ B) (hdisj : A ⊓ B = ⊥)
    (hinter' : U' ⊓ V' = A' ⊔ B') (hdisj' : A' ⊓ B' = ⊥)
    (hU : _root_.IsPreconnected (U : Set Y)) (hV : _root_.IsPreconnected (V : Set Y))
    (hA : _root_.IsPreconnected (A : Set Y)) (hB : _root_.IsPreconnected (B : Set Y))
    (hU' : _root_.IsPreconnected (U' : Set Y)) (hV' : _root_.IsPreconnected (V' : Set Y))
    (hA' : _root_.IsPreconnected (A' : Set Y)) (hB' : _root_.IsPreconnected (B' : Set Y))
    (xA' : A') (xB' : B')
    (hU1 : IsZero ((resC I U).homology 1)) (hV1 : IsZero ((resC I V).homology 1))
    (hU'1 : IsZero ((resC I U').homology 1))
    (hV'1 : IsZero ((resC I V').homology 1)) :
    IsIso (HomologicalComplex.homologyMap (rcMap I (sup_le_sup hU'U hV'V)) 1) := by
  let xA : A := ⟨xA'.1, hA'A xA'.2⟩
  let xB : B := ⟨xB'.1, hB'B xB'.2⟩
  obtain ⟨r1, hr1⟩ := mvH1OfDisjInter I hinter hdisj hU hV hA hB xA xB hU1 hV1
  obtain ⟨r2, hr2⟩ := mvH1OfDisjInter I hinter' hdisj' hU' hV' hA' hB' xA' xB' hU'1 hV'1
  have hSE := mvShortComplex_shortExact I U V
  have hleg : ∀ {P P' : Opens Y} (hPP : P' ≤ P) (hPI : P ≤ A ⊔ B) (hPI' : P' ≤ A' ⊔ B')
      (hP : _root_.IsPreconnected (P : Set Y)) (hP' : _root_.IsPreconnected (P' : Set Y))
      (xP' : P') {pr : cOne ⊞ cOne ⟶ cOne},
      (resComplexDisjH0Iso I hdisj hA hB xA xB).hom ≫ pr =
        HomologicalComplex.homologyMap (rcMap I hPI) 0 ≫
          (rcH0Iso I P hP ⟨xP'.1, hPP xP'.2⟩).hom →
      (resComplexDisjH0Iso I hdisj' hA' hB' xA' xB').hom ≫ pr =
        HomologicalComplex.homologyMap (rcMap I hPI') 0 ≫ (rcH0Iso I P' hP' xP').hom →
      HomologicalComplex.homologyMap (rcMap I (inf_le_inf hU'U hV'V)) 0 ≫
        (HomologicalComplex.homologyMap (rcMap I (le_of_eq hinter'.symm)) 0 ≫
          (resComplexDisjH0Iso I hdisj' hA' hB' xA' xB').hom) ≫ pr =
      (HomologicalComplex.homologyMap (rcMap I (le_of_eq hinter.symm)) 0 ≫
        (resComplexDisjH0Iso I hdisj hA hB xA xB).hom) ≫ pr := by
    intro P P' hPP hPI hPI' hP hP' xP' pr h1 h2
    rw [Category.assoc, Category.assoc, h1, h2,
        ← HomologicalComplex.homologyMap_comp_assoc, resComplexMap_comp,
        ← HomologicalComplex.homologyMap_comp_assoc, resComplexMap_comp,
        ← HomologicalComplex.homologyMap_comp_assoc, resComplexMap_comp,
        show rcMap I ((hPI'.trans (le_of_eq hinter'.symm)).trans (inf_le_inf hU'U hV'V)) =
          rcMap I (hPI.trans (le_of_eq hinter.symm)) ≫ rcMap I hPP from
          (resComplexMap_comp I _ _).symm,
        HomologicalComplex.homologyMap_comp_assoc]
    refine congrArg (HomologicalComplex.homologyMap _ 0 ≫ ·) ?_
    rw [← cancel_epi (rcH0Iso I P hP ⟨xP'.1, hPP xP'.2⟩).inv, Iso.inv_hom_id]
    exact rcH0_res I hPP hP' hP xP'
  exact abMvH1ResIso (mvShortComplexMap I hU'U hV'V) hSE (mvShortComplex_shortExact I U' V')
    (hSE.epi_δ 0 1 (upRel 0) (biprod_isZ hU1 hV1))
    (hr1.trans (Category.assoc _ _ _).symm) (hr2.trans (Category.assoc _ _ _).symm)
    (hleg hA'A le_sup_left le_sup_left hA hA' xA'
      (resComplexDisjH0Iso_fst I hdisj hA hB xA xB)
      (resComplexDisjH0Iso_fst I hdisj' hA' hB' xA' xB'))
    (hleg hB'B le_sup_right le_sup_right hB hB' xB'
      (resComplexDisjH0Iso_snd I hdisj hA hB xA xB)
      (resComplexDisjH0Iso_snd I hdisj' hA' hB' xA' xB'))
lemma mv_succ_res_isIso {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {U V U' V' : Opens Y} (hU'U : U' ≤ U) (hV'V : V' ≤ V) (q : ℕ)
    (hUq : IsZero ((resC I U).homology (q + 1)))
    (hVq : IsZero ((resC I V).homology (q + 1)))
    (hUq1 : IsZero ((resC I U).homology (q + 2)))
    (hVq1 : IsZero ((resC I V).homology (q + 2)))
    (hU'q : IsZero ((resC I U').homology (q + 1)))
    (hV'q : IsZero ((resC I V').homology (q + 1)))
    (hU'q1 : IsZero ((resC I U').homology (q + 2)))
    (hV'q1 : IsZero ((resC I V').homology (q + 2)))
    (hiso : IsIso (HomologicalComplex.homologyMap (rcMap I (inf_le_inf hU'U hV'V))
      (q + 1))) :
    IsIso (HomologicalComplex.homologyMap (rcMap I (sup_le_sup hU'U hV'V)) (q + 2)) :=
  abDeltaNatIso (mvShortComplexMap I hU'U hV'V) (mvShortComplex_shortExact I U V)
    (mvShortComplex_shortExact I U' V') q (biprod_isZ hUq hVq) (biprod_isZ hUq1 hVq1)
    (biprod_isZ hU'q hV'q) (biprod_isZ hU'q1 hV'q1) hiso
lemma rcMap_iso {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {U V U' V' : Opens Y} (hU : U = U') (hV : V = V') (h : U ≤ V) (h' : U' ≤ V')
    {q q' : ℕ} (hq : q = q')
    (hiso : IsIso (HomologicalComplex.homologyMap (rcMap I h) q)) :
    IsIso (HomologicalComplex.homologyMap (rcMap I h') q') := by
  subst hU; subst hV; subst hq; exact hiso
abbrev E2 : Type := EuclideanSpace ℂ (Fin 2)
noncomputable abbrev X0 : TopCat.{0} := TopCat.of E2
noncomputable def coord (i : Fin 4) : E2 →L[ℝ] ℝ :=
  match i with
  | ⟨0, _⟩ => Complex.reCLM.comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)
  | ⟨1, _⟩ => Complex.imCLM.comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)
  | ⟨2, _⟩ => Complex.reCLM.comp ((EuclideanSpace.proj (1 : Fin 2)).restrictScalars ℝ)
  | ⟨3, _⟩ => Complex.imCLM.comp ((EuclideanSpace.proj (1 : Fin 2)).restrictScalars ℝ)
noncomputable def eVec (i : Fin 4) : E2 :=
  match i with
  | ⟨0, _⟩ => EuclideanSpace.single 0 (1 : ℂ)
  | ⟨1, _⟩ => EuclideanSpace.single 0 Complex.I
  | ⟨2, _⟩ => EuclideanSpace.single 1 (1 : ℂ)
  | ⟨3, _⟩ => EuclideanSpace.single 1 Complex.I
lemma coord_eVec (i j : Fin 4) : coord i (eVec j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [coord, eVec]
lemma norm_eVec (i : Fin 4) : ‖eVec i‖ = 1 := by
  fin_cases i <;> simp [eVec]
lemma z0_eq_zero_iff (z : E2) : z 0 = 0 ↔ coord 0 z = 0 ∧ coord 1 z = 0 := by
  rw [Complex.ext_iff]; rfl
def boxSet (c : E2) (r : ℝ) : Set E2 :=
  {z : E2 | ∀ i : Fin 4, |coord i (z - c)| < r}
lemma isOpen_boxSet (c : E2) (r : ℝ) : IsOpen (boxSet c r) := by
  have : boxSet c r = ⋂ i : Fin 4, {z : E2 | |coord i (z - c)| < r} := by ext z; simp [boxSet]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt ((coord i).continuous.comp (continuous_id.sub continuous_const)).abs continuous_const
def boxOpen (c : E2) (r : ℝ) : Opens X0 := ⟨boxSet c r, isOpen_boxSet c r⟩
lemma mem_box (c : E2) {r : ℝ} (hr : 0 < r) : c ∈ boxSet c r := fun _ => by simp [hr]
lemma conv_box (c : E2) (r : ℝ) : Convex ℝ (boxSet c r) := by
  intro x hx y hy a b ha hb hab i
  have hlin : coord i ((a • x + b • y) - c) = a * coord i (x - c) + b * coord i (y - c) := by
    have : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
      calc (a • x + b • y) - c = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
        _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub, add_sub_add_comm]
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  calc |a * coord i (x - c) + b * coord i (y - c)|
      ≤ |a * coord i (x - c)| + |b * coord i (y - c)| := abs_add_le _ _
    _ = a * |coord i (x - c)| + b * |coord i (y - c)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * r + b * r := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb' : 0 < b := by linarith
          simpa using mul_lt_mul_of_pos_left (hy i) hb'
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i) ha')
            (mul_le_mul_of_nonneg_left (le_of_lt (hy i)) hb)
    _ = r := by rw [← add_mul, hab, one_mul]
lemma shift_mem_boxSet (c : E2) {r s : ℝ} (hs : |s| < r) (j : Fin 4) :
    c + s • eVec j ∈ boxSet c r := fun i => by
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, coord_eVec]
  split_ifs
  · simpa using hs
  · simp [(abs_nonneg s).trans_lt hs]
lemma box_sub {U : Set E2} (hU : IsOpen U) {c : E2} (hc : c ∈ U) :
    ∃ r : ℝ, 0 < r ∧ boxSet c r ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU c hc
  refine ⟨ε / 4, by linarith, fun z hz => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  let d := z - c
  have hd0 : ‖d 0‖ ≤ |coord 0 d| + |coord 1 d| := Complex.norm_le_abs_re_add_abs_im (d 0)
  have hd1 : ‖d 1‖ ≤ |coord 2 d| + |coord 3 d| := Complex.norm_le_abs_re_add_abs_im (d 1)
  have hn : ‖d‖ ≤ ‖d 0‖ + ‖d 1‖ := by
    have hsplit : d = EuclideanSpace.single 0 (d 0) + EuclideanSpace.single 1 (d 1) := by
      ext j; fin_cases j <;> simp
    calc ‖d‖ = ‖EuclideanSpace.single (0 : Fin 2) (d 0) +
          EuclideanSpace.single (1 : Fin 2) (d 1)‖ := congrArg norm hsplit
      _ ≤ ‖EuclideanSpace.single (0 : Fin 2) (d 0)‖ +
          ‖EuclideanSpace.single (1 : Fin 2) (d 1)‖ := norm_add_le _ _
      _ = ‖d 0‖ + ‖d 1‖ := by simp
  linarith [hz 0, hz 1, hz 2, hz 3]
def puncSet (k : ℕ) (c : E2) (r : ℝ) : Set E2 :=
  {z ∈ boxSet c r | ∃ j : Fin 4, j.1 < k ∧ coord j z ≠ 0}
lemma isOpen_puncSet (k : ℕ) (c : E2) (r : ℝ) : IsOpen (puncSet k c r) :=
  (isOpen_boxSet c r).inter <| by
    show IsOpen {z : E2 | ∃ j : Fin 4, j.1 < k ∧ coord j z ≠ 0}
    have heq : {z : E2 | ∃ j : Fin 4, j.1 < k ∧ coord j z ≠ 0} =
        ⋃ j : Fin 4, ⋃ (_ : j.1 < k), {z : E2 | coord j z ≠ 0} := by ext z; simp
    rw [heq]
    exact isOpen_iUnion fun j => isOpen_iUnion fun _ =>
      isOpen_ne_fun (coord j).continuous continuous_const
def puncOpen (k : ℕ) (c : E2) (r : ℝ) : Opens X0 := ⟨puncSet k c r, isOpen_puncSet k c r⟩
def halfPlusSet (k : Fin 4) (c : E2) (r : ℝ) : Set E2 :=
  {z ∈ boxSet c r | 0 < coord k z ∨ ∃ j : Fin 4, j.1 < k.1 ∧ coord j z ≠ 0}
def halfMinusSet (k : Fin 4) (c : E2) (r : ℝ) : Set E2 :=
  {z ∈ boxSet c r | coord k z < 0 ∨ ∃ j : Fin 4, j.1 < k.1 ∧ coord j z ≠ 0}
lemma isOpen_halfPlus (k : Fin 4) (c : E2) (r : ℝ) : IsOpen (halfPlusSet k c r) :=
  (isOpen_boxSet c r).inter <|
    (isOpen_lt continuous_const (coord k).continuous).union <| by
      show IsOpen {z : E2 | ∃ j : Fin 4, j.1 < k.1 ∧ coord j z ≠ 0}
      have heq : {z : E2 | ∃ j : Fin 4, j.1 < k.1 ∧ coord j z ≠ 0} =
          ⋃ j : Fin 4, ⋃ (_ : j.1 < k.1), {z : E2 | coord j z ≠ 0} := by ext z; simp
      rw [heq]
      exact isOpen_iUnion fun j => isOpen_iUnion fun _ =>
        isOpen_ne_fun (coord j).continuous continuous_const
lemma isOpen_halfMinus (k : Fin 4) (c : E2) (r : ℝ) : IsOpen (halfMinusSet k c r) :=
  (isOpen_boxSet c r).inter <|
    (isOpen_lt (coord k).continuous continuous_const).union <| by
      show IsOpen {z : E2 | ∃ j : Fin 4, j.1 < k.1 ∧ coord j z ≠ 0}
      have heq : {z : E2 | ∃ j : Fin 4, j.1 < k.1 ∧ coord j z ≠ 0} =
          ⋃ j : Fin 4, ⋃ (_ : j.1 < k.1), {z : E2 | coord j z ≠ 0} := by ext z; simp
      rw [heq]
      exact isOpen_iUnion fun j => isOpen_iUnion fun _ =>
        isOpen_ne_fun (coord j).continuous continuous_const
def halfPlusOpen (k : Fin 4) (c : E2) (r : ℝ) : Opens X0 :=
  ⟨halfPlusSet k c r, isOpen_halfPlus k c r⟩
def halfMinusOpen (k : Fin 4) (c : E2) (r : ℝ) : Opens X0 :=
  ⟨halfMinusSet k c r, isOpen_halfMinus k c r⟩
lemma starShaped_halfPlus (k : Fin 4) (c : E2) {r : ℝ} (hr : 0 < r)
    (hc : ∀ j : Fin 4, j.1 ≤ k.1 → coord j c = 0) :
    IsStarShapedAt (halfPlusSet k c r) (c + (r / 2) • eVec k) := by
  let p := c + (r / 2) • eVec k
  have hpbox : p ∈ boxSet c r :=
    shift_mem_boxSet c (by rw [abs_of_pos (by linarith)]; linarith) k
  have hpk : coord k p = r / 2 := by
    simp [p, map_add, map_smul, coord_eVec, hc k le_rfl]
  have hpj : ∀ j : Fin 4, j.1 < k.1 → coord j p = 0 := fun j hj => by
    have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hj
    simp [p, map_add, map_smul, coord_eVec, hne, hc j (le_of_lt hj)]
  refine ⟨⟨hpbox, Or.inl (by linarith)⟩, fun z hz t => ?_⟩
  refine ⟨conv_box c r hpbox hz.1 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 t.1), ?_⟩
  rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
  · left; rw [← ht0, sub_zero, one_smul, zero_smul, add_zero, hpk]; exact half_pos hr
  · rcases hz.2 with hzk | ⟨j, hj, hzj⟩
    · left
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hpk]
      linarith [mul_nonneg (sub_nonneg.mpr t.2.2) (le_of_lt (half_pos hr)), mul_pos htpos hzk]
    · right
      refine ⟨j, hj, ?_⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hpj j hj, mul_zero, zero_add]
      exact mul_ne_zero (ne_of_gt htpos) hzj
lemma starShaped_halfMinus (k : Fin 4) (c : E2) {r : ℝ} (hr : 0 < r)
    (hc : ∀ j : Fin 4, j.1 ≤ k.1 → coord j c = 0) :
    IsStarShapedAt (halfMinusSet k c r) (c + (-(r / 2)) • eVec k) := by
  let p := c + (-(r / 2)) • eVec k
  have hpbox : p ∈ boxSet c r :=
    shift_mem_boxSet c (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) k
  have hpk : coord k p = -(r / 2) := by
    simp [p, map_add, map_smul, coord_eVec, hc k le_rfl]
  have hpj : ∀ j : Fin 4, j.1 < k.1 → coord j p = 0 := fun j hj => by
    have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hj
    simp [p, map_add, map_smul, coord_eVec, hne, hc j (le_of_lt hj)]
  refine ⟨⟨hpbox, Or.inl (by linarith)⟩, fun z hz t => ?_⟩
  refine ⟨conv_box c r hpbox hz.1 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 t.1), ?_⟩
  rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
  · left; rw [← ht0, sub_zero, one_smul, zero_smul, add_zero, hpk]; linarith
  · rcases hz.2 with hzk | ⟨j, hj, hzj⟩
    · left
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hpk]
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.2.2)
        (neg_nonpos.mpr (le_of_lt (half_pos hr))), mul_neg_of_pos_of_neg htpos hzk]
    · right
      refine ⟨j, hj, ?_⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hpj j hj, mul_zero, zero_add]
      exact mul_ne_zero (ne_of_gt htpos) hzj
lemma half_sup_eq_punc (k : Fin 4) (c : E2) (r : ℝ) :
    halfPlusOpen k c r ⊔ halfMinusOpen k c r = puncOpen (k.1 + 1) c r := by
  ext z; constructor
  · rintro (⟨hb, hk | ⟨j, hj, hzj⟩⟩ | ⟨hb, hk | ⟨j, hj, hzj⟩⟩)
    · exact ⟨hb, k, Nat.lt_succ_self _, ne_of_gt hk⟩
    · exact ⟨hb, j, Nat.lt_succ_of_lt hj, hzj⟩
    · exact ⟨hb, k, Nat.lt_succ_self _, ne_of_lt hk⟩
    · exact ⟨hb, j, Nat.lt_succ_of_lt hj, hzj⟩
  · rintro ⟨hb, j, hj, hzj⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact Or.inl ⟨hb, Or.inr ⟨j, hlt, hzj⟩⟩
    · have hjk : j = k := Fin.ext heq
      subst hjk
      exact (lt_or_gt_of_ne hzj).elim (fun hn => Or.inr ⟨hb, Or.inl hn⟩)
        (fun hp => Or.inl ⟨hb, Or.inl hp⟩)
lemma half_inf_eq_punc (k : Fin 4) (c : E2) (r : ℝ) :
    halfPlusOpen k c r ⊓ halfMinusOpen k c r = puncOpen k.1 c r := by
  ext z; constructor
  · rintro ⟨⟨hb, h1⟩, ⟨_, h2⟩⟩
    refine ⟨hb, ?_⟩
    rcases h1 with hpos | hj
    · rcases h2 with hneg | hj
      · exact False.elim (lt_asymm hpos hneg)
      · exact hj
    · exact hj
  · rintro ⟨hb, hj⟩; exact ⟨⟨hb, Or.inr hj⟩, ⟨hb, Or.inr hj⟩⟩
lemma half0_inf_eq_bot (c : E2) (r : ℝ) :
    halfPlusOpen 0 c r ⊓ halfMinusOpen 0 c r = ⊥ := by
  rw [half_inf_eq_punc]; ext z; simp [puncOpen, puncSet]
lemma hstar_acyc (I : InjectiveResolution (constC X0)) (k : Fin 4) (c : E2)
    {r : ℝ} (hr : 0 < r) (hc : ∀ j : Fin 4, j.1 ≤ k.1 → coord j c = 0) (q : ℕ) :
    IsZero ((resC I (halfPlusOpen k c r)).homology (q + 1)) ∧
      IsZero ((resC I (halfMinusOpen k c r)).homology (q + 1)) :=
  ⟨IsZero.of_iso (sheafH_starShaped_succ (isOpen_halfPlus k c r)
      (starShaped_halfPlus k c hr hc) q) (resComplexIsoOpen I _ (q + 1)),
   IsZero.of_iso (sheafH_starShaped_succ (isOpen_halfMinus k c r)
      (starShaped_halfMinus k c hr hc) q) (resComplexIsoOpen I _ (q + 1))⟩
lemma pconn_punc (k : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4) (c : E2) {r : ℝ} (hr : 0 < r)
    (hc : ∀ j : Fin 4, j.1 < k → coord j c = 0) :
    _root_.IsPreconnected (puncSet k c r) := by
  let kf : Fin 4 := ⟨k - 1, by omega⟩
  have hkeq : kf.1 + 1 = k := by dsimp [kf]; omega
  have hsup : puncSet k c r = halfPlusSet kf c r ∪ halfMinusSet kf c r := by
    rw [← hkeq]
    exact congrArg (fun U : Opens X0 => (U : Set E2)) (half_sup_eq_punc kf c r).symm
  rw [hsup]
  have hcf : ∀ j : Fin 4, j.1 ≤ kf.1 → coord j c = 0 :=
    fun j hj => hc j (by dsimp [kf] at hj; omega)
  have hne : (halfPlusSet kf c r ∩ halfMinusSet kf c r).Nonempty := by
    refine ⟨c + (r / 2) • eVec 0, ?_⟩
    have hb : c + (r / 2) • eVec 0 ∈ boxSet c r :=
      shift_mem_boxSet c (by rw [abs_of_pos (by linarith)]; linarith) 0
    have h0 : coord 0 (c + (r / 2) • eVec 0) ≠ 0 := by
      simp [map_add, map_smul, coord_eVec, hc 0 (by omega), ne_of_gt hr]
    have h0lt : (0 : Fin 4).1 < kf.1 := by dsimp [kf]; omega
    exact ⟨⟨hb, Or.inr ⟨0, h0lt, h0⟩⟩, ⟨hb, Or.inr ⟨0, h0lt, h0⟩⟩⟩
  exact (pconn_star (starShaped_halfPlus kf c hr hcf)).union' hne
    (pconn_star (starShaped_halfMinus kf c hr hcf))
lemma punc2_homology (I : InjectiveResolution (constC X0)) (c : E2) {r : ℝ} (hr : 0 < r)
    (hc : coord 0 c = 0 ∧ coord 1 c = 0) :
    IsOneDim ((resC I (puncOpen 2 c r)).homology 1) ∧
      ∀ q : ℕ, IsZero ((resC I (puncOpen 2 c r)).homology (q + 2)) := by
  have hc1 : ∀ j : Fin 4, j.1 ≤ (1 : Fin 4).1 → coord j c = 0 := fun j hj => by
    match j with
    | ⟨0, _⟩ => exact hc.1
    | ⟨1, _⟩ => exact hc.2
    | ⟨n + 2, _⟩ => exact False.elim (by change n + 2 ≤ 1 at hj; omega)
  have hc0 : ∀ j : Fin 4, j.1 ≤ (0 : Fin 4).1 → coord j c = 0 := fun j hj => hc1 j (by omega)
  have hinter : halfPlusOpen 1 c r ⊓ halfMinusOpen 1 c r =
      halfPlusOpen 0 c r ⊔ halfMinusOpen 0 c r :=
    (half_inf_eq_punc 1 c r).trans (half_sup_eq_punc 0 c r).symm
  obtain ⟨e1, _⟩ := mvH1OfDisjInter I hinter (half0_inf_eq_bot c r)
    (pconn_star (starShaped_halfPlus 1 c hr hc1))
    (pconn_star (starShaped_halfMinus 1 c hr hc1))
    (pconn_star (starShaped_halfPlus 0 c hr hc0))
    (pconn_star (starShaped_halfMinus 0 c hr hc0))
    ⟨_, (starShaped_halfPlus 0 c hr hc0).1⟩ ⟨_, (starShaped_halfMinus 0 c hr hc0).1⟩
    (hstar_acyc I 1 c hr hc1 0).1 (hstar_acyc I 1 c hr hc1 0).2
  have hsup : halfPlusOpen 1 c r ⊔ halfMinusOpen 1 c r = puncOpen 2 c r := half_sup_eq_punc 1 c r
  refine ⟨⟨HomologicalComplex.homologyMapIso (rcEqIso I hsup.symm) 1 ≪≫ e1⟩, fun q => ?_⟩
  rw [← hsup]
  have hSE := mvShortComplex_shortExact I (halfPlusOpen 1 c r) (halfMinusOpen 1 c r)
  have hz_int :
      IsZero ((resC I (halfPlusOpen 1 c r ⊓ halfMinusOpen 1 c r)).homology (q + 1)) := by
    rw [hinter]
    exact resComplexDisj_succ_zero I (half0_inf_eq_bot c r) q
      (hstar_acyc I 0 c hr hc0 q).1 (hstar_acyc I 0 c hr hc0 q).2
  exact (hSE.homology_exact₁ (q + 1) (q + 2) (upRel (q + 1))).isZero_of_both_zeros
    (hz_int.eq_of_src _ 0)
    ((biprod_isZ (hstar_acyc I 1 c hr hc1 (q + 1)).1
      (hstar_acyc I 1 c hr hc1 (q + 1)).2).eq_of_tgt _ 0)
lemma punc2_res_isIso (I : InjectiveResolution (constC X0))
    {c c' : E2} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hc : coord 0 c = 0 ∧ coord 1 c = 0) (hc' : coord 0 c' = 0 ∧ coord 1 c' = 0)
    (hsub : boxSet c' r' ⊆ boxSet c r) :
    IsIso (HomologicalComplex.homologyMap
      (rcMap I (show puncOpen 2 c' r' ≤ puncOpen 2 c r from
        fun _ hz => ⟨hsub hz.1, hz.2⟩)) 1) := by
  have hc1 : ∀ j : Fin 4, j.1 ≤ (1 : Fin 4).1 → coord j c = 0 := fun j hj => by
    match j with
    | ⟨0, _⟩ => exact hc.1
    | ⟨1, _⟩ => exact hc.2
    | ⟨n + 2, _⟩ => exact False.elim (by change n + 2 ≤ 1 at hj; omega)
  have hc0 : ∀ j : Fin 4, j.1 ≤ (0 : Fin 4).1 → coord j c = 0 := fun j hj => hc1 j (by omega)
  have hc'1 : ∀ j : Fin 4, j.1 ≤ (1 : Fin 4).1 → coord j c' = 0 := fun j hj => by
    match j with
    | ⟨0, _⟩ => exact hc'.1
    | ⟨1, _⟩ => exact hc'.2
    | ⟨n + 2, _⟩ => exact False.elim (by change n + 2 ≤ 1 at hj; omega)
  have hc'0 : ∀ j : Fin 4, j.1 ≤ (0 : Fin 4).1 → coord j c' = 0 := fun j hj => hc'1 j (by omega)
  have hiso := mvH1OfDisjInter_res_isIso I
    (show halfPlusOpen 1 c' r' ≤ halfPlusOpen 1 c r from fun _ hz => ⟨hsub hz.1, hz.2⟩)
    (show halfMinusOpen 1 c' r' ≤ halfMinusOpen 1 c r from fun _ hz => ⟨hsub hz.1, hz.2⟩)
    (show halfPlusOpen 0 c' r' ≤ halfPlusOpen 0 c r from fun _ hz => ⟨hsub hz.1, hz.2⟩)
    (show halfMinusOpen 0 c' r' ≤ halfMinusOpen 0 c r from fun _ hz => ⟨hsub hz.1, hz.2⟩)
    ((half_inf_eq_punc 1 c r).trans (half_sup_eq_punc 0 c r).symm) (half0_inf_eq_bot c r)
    ((half_inf_eq_punc 1 c' r').trans (half_sup_eq_punc 0 c' r').symm) (half0_inf_eq_bot c' r')
    (pconn_star (starShaped_halfPlus 1 c hr hc1))
    (pconn_star (starShaped_halfMinus 1 c hr hc1))
    (pconn_star (starShaped_halfPlus 0 c hr hc0))
    (pconn_star (starShaped_halfMinus 0 c hr hc0))
    (pconn_star (starShaped_halfPlus 1 c' hr' hc'1))
    (pconn_star (starShaped_halfMinus 1 c' hr' hc'1))
    (pconn_star (starShaped_halfPlus 0 c' hr' hc'0))
    (pconn_star (starShaped_halfMinus 0 c' hr' hc'0))
    ⟨_, (starShaped_halfPlus 0 c' hr' hc'0).1⟩
    ⟨_, (starShaped_halfMinus 0 c' hr' hc'0).1⟩
    (hstar_acyc I 1 c hr hc1 0).1 (hstar_acyc I 1 c hr hc1 0).2
    (hstar_acyc I 1 c' hr' hc'1 0).1 (hstar_acyc I 1 c' hr' hc'1 0).2
  exact rcMap_iso I (half_sup_eq_punc 1 c' r') (half_sup_eq_punc 1 c r) _ _
    rfl hiso
lemma abMvH1ZeroConn {C : Type*} [Category* C] [Abelian C] {M : C}
    {K₀ K₁ K₂ K₃ : CochainComplex C ℕ}
    {a₁ : K₀ ⟶ K₁} {a₂ : K₀ ⟶ K₂} {b₁ : K₁ ⟶ K₃} {b₂ : K₂ ⟶ K₃}
    {hab : ∀ q, a₁.f q ≫ b₁.f q = a₂.f q ≫ b₂.f q}
    (hSE : (abMvSC a₁ a₂ b₁ b₂ hab).ShortExact)
    (eU : K₁.homology 0 ≅ M) (eI : K₃.homology 0 ≅ M)
    (hres : eU.inv ≫ HomologicalComplex.homologyMap b₁ 0 ≫ eI.hom = 𝟙 M)
    (hU1 : IsZero (K₁.homology 1)) (hV1 : IsZero (K₂.homology 1)) :
    IsZero (K₀.homology 1) := by
  let g : biprodComplex K₁ K₂ ⟶ K₃ := (abMvSC a₁ a₂ b₁ b₂ hab).g
  have hbg : biprodComplexInl K₁ K₂ ≫ g = b₁ :=
    HomologicalComplex.Hom.ext (funext fun _ => biprod.inl_desc _ _)
  have hsec : (eU.inv ≫ biprod.inl ≫ (biprodComplexHomologyIso K₁ K₂ 0).inv) ≫
      HomologicalComplex.homologyMap g 0 ≫ eI.hom = 𝟙 M := by
    simp only [biprodComplexHomologyIso, Category.assoc, biprod.inl_desc_assoc,
      ← HomologicalComplex.homologyMap_comp_assoc, hbg]
    exact hres
  have he1 : Epi (HomologicalComplex.homologyMap g 0 ≫ eI.hom) :=
    @epi_of_epi _ _ _ _ _ (eU.inv ≫ biprod.inl ≫ (biprodComplexHomologyIso K₁ K₂ 0).inv) _
      (by rw [hsec]; infer_instance)
  have he : Epi (HomologicalComplex.homologyMap g 0) :=
    ⟨fun _ _ huv => (cancel_epi eI.inv).mp (he1.left_cancellation _ _ (by simp [huv]))⟩
  exact abSeEpiZero1 (E := abMvSC a₁ a₂ b₁ b₂ hab) hSE he (biprod_isZ hU1 hV1)
lemma mv_h1_zero_of_conn_inter {Y : TopCat.{0}} (I : InjectiveResolution (constC Y))
    {U V : Opens Y} (hU : _root_.IsPreconnected (U : Set Y))
    (hUV : _root_.IsPreconnected ((U ⊓ V : Opens Y) : Set Y)) (p₀ : (U ⊓ V : Opens Y))
    (hU1 : IsZero ((resC I U).homology 1))
    (hV1 : IsZero ((resC I V).homology 1)) :
    IsZero ((resC I (U ⊔ V)).homology 1) :=
  abMvH1ZeroConn (mvShortComplex_shortExact I U V)
    (rcH0Iso I U hU ⟨p₀.1, p₀.2.1⟩) (rcH0Iso I (U ⊓ V) hUV p₀)
    (rcH0_res I inf_le_left hUV hU p₀) hU1 hV1
lemma punc4_homology (I : InjectiveResolution (constC X0)) {r : ℝ} (hr : 0 < r) :
    IsOneDim ((resC I (puncOpen 4 0 r)).homology 3) ∧
      ∀ q : ℕ, q ≠ 0 → q ≠ 3 → IsZero ((resC I (puncOpen 4 0 r)).homology q) := by
  have hc : ∀ k : Fin 4, ∀ j : Fin 4, j.1 ≤ k.1 → coord j (0 : E2) = 0 :=
    fun _ j _ => map_zero (coord j)
  obtain ⟨h2dim, h2z⟩ := punc2_homology I 0 hr ⟨map_zero _, map_zero _⟩
  let p₀ : E2 := (0 : E2) + (r / 2) • eVec 0
  have hp₀box : p₀ ∈ boxSet 0 r :=
    shift_mem_boxSet 0 (by rw [abs_of_pos (by linarith)]; linarith) 0
  have hp₀c : coord 0 p₀ ≠ 0 := by simp [p₀, map_smul, coord_eVec, ne_of_gt hr]
  have hSE2 := mvShortComplex_shortExact I (halfPlusOpen 2 0 r) (halfMinusOpen 2 0 r)
  have h3dim : IsOneDim ((resC I (puncOpen 3 0 r)).homology 2) :=
    isOneDim_of_iso (HomologicalComplex.homologyMapIso (rcEqIso I (half_sup_eq_punc 2 0 r).symm) 2)
      (abSeDeltaDim hSE2 0
        (biprod_isZ (hstar_acyc I 2 0 hr (hc 2) 0).1 (hstar_acyc I 2 0 hr (hc 2) 0).2)
        (biprod_isZ (hstar_acyc I 2 0 hr (hc 2) 1).1 (hstar_acyc I 2 0 hr (hc 2) 1).2)
        (isOneDim_of_iso (HomologicalComplex.homologyMapIso (rcEqIso I (half_inf_eq_punc 2 0 r)) 1)
          h2dim))
  have h3z1 : IsZero ((resC I (puncOpen 3 0 r)).homology 1) := by
    have hs2 : puncOpen 3 0 r = halfPlusOpen 2 0 r ⊔ halfMinusOpen 2 0 r := (half_sup_eq_punc 2 0 r).symm; rw [hs2]
    refine mv_h1_zero_of_conn_inter I
      (pconn_star (starShaped_halfPlus 2 0 hr (hc 2)))
      (by have hi2 : halfPlusOpen 2 0 r ⊓ halfMinusOpen 2 0 r = puncOpen 2 0 r := half_inf_eq_punc 2 0 r; rw [hi2]
          exact pconn_punc 2 le_rfl (by omega) 0 hr (fun _ _ => map_zero _))
      ⟨p₀, by have hi2 : halfPlusOpen 2 0 r ⊓ halfMinusOpen 2 0 r = puncOpen 2 0 r := half_inf_eq_punc 2 0 r; rw [hi2]; exact ⟨hp₀box, 0, by omega, hp₀c⟩⟩
      (hstar_acyc I 2 0 hr (hc 2) 0).1 (hstar_acyc I 2 0 hr (hc 2) 0).2
  have h3z : ∀ q : ℕ, IsZero ((resC I (puncOpen 3 0 r)).homology (q + 3)) := fun q =>
    IsZero.of_iso (abSeZero1 hSE2 (q + 2)
        (IsZero.of_iso (h2z q)
          (HomologicalComplex.homologyMapIso (rcEqIso I (half_inf_eq_punc 2 0 r)) (q + 2)))
        (biprod_isZ (hstar_acyc I 2 0 hr (hc 2) (q + 2)).1
          (hstar_acyc I 2 0 hr (hc 2) (q + 2)).2))
      (HomologicalComplex.homologyMapIso (rcEqIso I (half_sup_eq_punc 2 0 r).symm) (q + 3))
  have hSE3 := mvShortComplex_shortExact I (halfPlusOpen 3 0 r) (halfMinusOpen 3 0 r)
  have h4dim : IsOneDim ((resC I (puncOpen 4 0 r)).homology 3) :=
    isOneDim_of_iso (HomologicalComplex.homologyMapIso (rcEqIso I (half_sup_eq_punc 3 0 r).symm) 3)
      (abSeDeltaDim hSE3 1
        (biprod_isZ (hstar_acyc I 3 0 hr (hc 3) 1).1 (hstar_acyc I 3 0 hr (hc 3) 1).2)
        (biprod_isZ (hstar_acyc I 3 0 hr (hc 3) 2).1 (hstar_acyc I 3 0 hr (hc 3) 2).2)
        (isOneDim_of_iso (HomologicalComplex.homologyMapIso (rcEqIso I (half_inf_eq_punc 3 0 r)) 2)
          h3dim))
  refine ⟨h4dim, fun q hq0 hq3 => ?_⟩
  match q with
  | 0 => exact False.elim (hq0 rfl)
  | 1 =>
    have hs3 : puncOpen 4 0 r = halfPlusOpen 3 0 r ⊔ halfMinusOpen 3 0 r := (half_sup_eq_punc 3 0 r).symm; rw [hs3]
    exact mv_h1_zero_of_conn_inter I
      (pconn_star (starShaped_halfPlus 3 0 hr (hc 3)))
      (by have hi3 : halfPlusOpen 3 0 r ⊓ halfMinusOpen 3 0 r = puncOpen 3 0 r := half_inf_eq_punc 3 0 r; rw [hi3]
          exact pconn_punc 3 (by omega) (by omega) 0 hr (fun _ _ => map_zero _))
      ⟨p₀, by have hi3 : halfPlusOpen 3 0 r ⊓ halfMinusOpen 3 0 r = puncOpen 3 0 r := half_inf_eq_punc 3 0 r; rw [hi3]; exact ⟨hp₀box, 0, by omega, hp₀c⟩⟩
      (hstar_acyc I 3 0 hr (hc 3) 0).1 (hstar_acyc I 3 0 hr (hc 3) 0).2
  | 2 =>
    exact IsZero.of_iso (abSeZero1 hSE3 1
        (IsZero.of_iso h3z1 (HomologicalComplex.homologyMapIso (rcEqIso I (half_inf_eq_punc 3 0 r)) 1))
        (biprod_isZ (hstar_acyc I 3 0 hr (hc 3) 1).1 (hstar_acyc I 3 0 hr (hc 3) 1).2))
      (HomologicalComplex.homologyMapIso (rcEqIso I (half_sup_eq_punc 3 0 r).symm) 2)
  | 3 => exact False.elim (hq3 rfl)
  | q' + 4 =>
    exact IsZero.of_iso (abSeZero1 hSE3 (q' + 3)
        (IsZero.of_iso (h3z q')
          (HomologicalComplex.homologyMapIso (rcEqIso I (half_inf_eq_punc 3 0 r)) (q' + 3)))
        (biprod_isZ (hstar_acyc I 3 0 hr (hc 3) (q' + 3)).1
          (hstar_acyc I 3 0 hr (hc 3) (q' + 3)).2))
      (HomologicalComplex.homologyMapIso (rcEqIso I (half_sup_eq_punc 3 0 r).symm) (q' + 4))
lemma punc4_res_isIso (I : InjectiveResolution (constC X0))
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hle : r' ≤ r) :
    IsIso (HomologicalComplex.homologyMap
      (rcMap I (show puncOpen 4 0 r' ≤ puncOpen 4 0 r from
        fun _ hz => ⟨fun i => lt_of_lt_of_le (hz.1 i) hle, hz.2⟩)) 3) := by
  have hc : ∀ k : Fin 4, ∀ j : Fin 4, j.1 ≤ k.1 → coord j (0 : E2) = 0 :=
    fun _ j _ => map_zero (coord j)
  have hbox : boxSet 0 r' ⊆ boxSet 0 r := fun _ hz i => lt_of_lt_of_le (hz i) hle
  have h2 := punc2_res_isIso I hr hr' ⟨map_zero _, map_zero _⟩ ⟨map_zero _, map_zero _⟩ hbox
  have h3 := mv_succ_res_isIso I
    (show halfPlusOpen 2 0 r' ≤ halfPlusOpen 2 0 r from fun _ hz => ⟨hbox hz.1, hz.2⟩)
    (show halfMinusOpen 2 0 r' ≤ halfMinusOpen 2 0 r from fun _ hz => ⟨hbox hz.1, hz.2⟩) 0
    (hstar_acyc I 2 0 hr (hc 2) 0).1 (hstar_acyc I 2 0 hr (hc 2) 0).2
    (hstar_acyc I 2 0 hr (hc 2) 1).1 (hstar_acyc I 2 0 hr (hc 2) 1).2
    (hstar_acyc I 2 0 hr' (hc 2) 0).1 (hstar_acyc I 2 0 hr' (hc 2) 0).2
    (hstar_acyc I 2 0 hr' (hc 2) 1).1 (hstar_acyc I 2 0 hr' (hc 2) 1).2
    (rcMap_iso I (half_inf_eq_punc 2 0 r').symm (half_inf_eq_punc 2 0 r).symm
      _ _ rfl h2)
  have h4 := mv_succ_res_isIso I
    (show halfPlusOpen 3 0 r' ≤ halfPlusOpen 3 0 r from fun _ hz => ⟨hbox hz.1, hz.2⟩)
    (show halfMinusOpen 3 0 r' ≤ halfMinusOpen 3 0 r from fun _ hz => ⟨hbox hz.1, hz.2⟩) 1
    (hstar_acyc I 3 0 hr (hc 3) 1).1 (hstar_acyc I 3 0 hr (hc 3) 1).2
    (hstar_acyc I 3 0 hr (hc 3) 2).1 (hstar_acyc I 3 0 hr (hc 3) 2).2
    (hstar_acyc I 3 0 hr' (hc 3) 1).1 (hstar_acyc I 3 0 hr' (hc 3) 1).2
    (hstar_acyc I 3 0 hr' (hc 3) 2).1 (hstar_acyc I 3 0 hr' (hc 3) 2).2
    (rcMap_iso I
      ((half_sup_eq_punc 2 0 r').trans (half_inf_eq_punc 3 0 r').symm)
      ((half_sup_eq_punc 2 0 r).trans (half_inf_eq_punc 3 0 r).symm) _ _ rfl h3)
  exact rcMap_iso I (half_sup_eq_punc 3 0 r') (half_sup_eq_punc 3 0 r) _ _
    rfl h4
def ZSet : Set E2 := {z : E2 | z 0 = 0}
def WSet : Set E2 := {z : E2 | z 0 ≠ 0}
lemma isClosed_ZSet : IsClosed ZSet :=
  isClosed_eq (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const
lemma isOpen_WSet : IsOpen WSet := isClosed_ZSet.isOpen_compl
def WOpen : Opens X0 := ⟨WSet, isOpen_WSet⟩
lemma mem_WSet_iff (z : E2) : z ∈ WSet ↔ coord 0 z ≠ 0 ∨ coord 1 z ≠ 0 := by
  change ¬ z 0 = 0 ↔ _; rw [z0_eq_zero_iff]; tauto
lemma box_inter_WSet (c : E2) (r : ℝ) : boxSet c r ∩ WSet = puncSet 2 c r := by
  ext z; simp only [Set.mem_inter_iff, mem_WSet_iff, puncSet]; change _ ↔ z ∈ boxSet c r ∧ _
  constructor
  · rintro ⟨hb, h0 | h1⟩
    · exact ⟨hb, 0, by omega, h0⟩
    · exact ⟨hb, 1, by omega, h1⟩
  · rintro ⟨hb, j, hj, hzj⟩
    refine ⟨hb, ?_⟩
    match j with
    | ⟨0, _⟩ => exact Or.inl hzj
    | ⟨1, _⟩ => exact Or.inr hzj
    | ⟨n + 2, _⟩ => exact False.elim (by change n + 2 < 2 at hj; omega)
def gPlusOpen (k : Fin 2) : Opens X0 :=
  match k with
  | ⟨0, _⟩ => ⟨{z : E2 | 0 < coord 0 z}, isOpen_lt continuous_const (coord 0).continuous⟩
  | ⟨1, _⟩ => ⟨{z : E2 | 0 < coord 1 z ∨ coord 0 z ≠ 0},
      (isOpen_lt continuous_const (coord 1).continuous).union
        (isOpen_ne_fun (coord 0).continuous continuous_const)⟩
def gMinusOpen (k : Fin 2) : Opens X0 :=
  match k with
  | ⟨0, _⟩ => ⟨{z : E2 | coord 0 z < 0}, isOpen_lt (coord 0).continuous continuous_const⟩
  | ⟨1, _⟩ => ⟨{z : E2 | coord 1 z < 0 ∨ coord 0 z ≠ 0},
      (isOpen_lt (coord 1).continuous continuous_const).union
        (isOpen_ne_fun (coord 0).continuous continuous_const)⟩
lemma starShaped_gPlus0 : IsStarShapedAt (gPlusOpen 0 : Set E2) (eVec 0) :=
  ⟨by change (0 : ℝ) < coord 0 (eVec 0); simp [coord_eVec], fun z (hz : 0 < coord 0 z) t => by
    change 0 < coord 0 ((1 - t.1) • eVec 0 + t.1 • z)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, coord_eVec]
    simp only [↓reduceIte, mul_one]
    rcases eq_or_lt_of_le t.2.1 with ht0 | htp
    · rw [← ht0]; linarith
    · linarith [mul_pos htp hz, sub_nonneg.mpr t.2.2]⟩
lemma starShaped_gMinus0 : IsStarShapedAt (gMinusOpen 0 : Set E2) (-eVec 0) :=
  ⟨by change coord 0 (-eVec 0) < 0; simp [coord_eVec], fun z (hz : coord 0 z < 0) t => by
    change coord 0 ((1 - t.1) • (-eVec 0) + t.1 • z) < 0
    rw [map_add, map_smul, map_neg, map_smul, smul_eq_mul, smul_eq_mul, coord_eVec]
    simp only [↓reduceIte, mul_neg, mul_one]
    rcases eq_or_lt_of_le t.2.1 with ht0 | htp
    · rw [← ht0]; linarith
    · linarith [mul_neg_of_pos_of_neg htp hz, sub_nonneg.mpr t.2.2]⟩
lemma starShaped_gPlus1 : IsStarShapedAt (gPlusOpen 1 : Set E2) (eVec 1) :=
  ⟨Or.inl (by change (0 : ℝ) < coord 1 (eVec 1); simp [coord_eVec]), fun z hz t => by
    rcases eq_or_lt_of_le t.2.1 with ht0 | htp
    · left; change 0 < coord 1 _; simp [← ht0, coord_eVec]
    · rcases hz with h1 | h0
      · left
        change 0 < coord 1 _
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, coord_eVec]
        simp only [↓reduceIte, mul_one]
        linarith [mul_pos htp h1, sub_nonneg.mpr t.2.2]
      · right
        change coord 0 _ ≠ 0
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, coord_eVec]
        simpa using ⟨ne_of_gt htp, h0⟩⟩
lemma starShaped_gMinus1 : IsStarShapedAt (gMinusOpen 1 : Set E2) (-eVec 1) :=
  ⟨Or.inl (by change coord 1 (-eVec 1) < 0; simp [coord_eVec]), fun z hz t => by
    rcases eq_or_lt_of_le t.2.1 with ht0 | htp
    · left; change coord 1 _ < 0; simp [← ht0, coord_eVec]
    · rcases hz with h1 | h0
      · left
        change coord 1 _ < 0
        rw [map_add, map_smul, map_neg, map_smul, smul_eq_mul, smul_eq_mul, coord_eVec]
        simp only [↓reduceIte, mul_neg, mul_one]
        linarith [mul_neg_of_pos_of_neg htp h1, sub_nonneg.mpr t.2.2]
      · right
        change coord 0 _ ≠ 0
        rw [map_add, map_smul, map_neg, map_smul, smul_eq_mul, smul_eq_mul, coord_eVec]
        simpa using ⟨ne_of_gt htp, h0⟩⟩
lemma gOpen1_sup : gPlusOpen 1 ⊔ gMinusOpen 1 = WOpen := by
  ext z; change _ ↔ z ∈ WSet; rw [mem_WSet_iff]
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inr (ne_of_gt h)
    · exact Or.inl h
    · exact Or.inr (ne_of_lt h)
    · exact Or.inl h
  · rintro (h0 | h1)
    · exact Or.inl (Or.inr h0)
    · exact (lt_or_gt_of_ne h1).elim (Or.inr ∘ Or.inl) (Or.inl ∘ Or.inl)
lemma gOpen1_inf : gPlusOpen 1 ⊓ gMinusOpen 1 = gPlusOpen 0 ⊔ gMinusOpen 0 := by
  ext z; constructor
  · rintro ⟨h1, h2⟩
    have h0 : coord 0 z ≠ 0 := by
      rcases h1 with hp | h0
      · rcases h2 with hn | h0
        · exact False.elim (lt_asymm hp hn)
        · exact h0
      · exact h0
    exact (lt_or_gt_of_ne h0).elim Or.inr Or.inl
  · rintro (hp | hn)
    · exact ⟨Or.inr (ne_of_gt hp), Or.inr (ne_of_gt hp)⟩
    · exact ⟨Or.inr (ne_of_lt hn), Or.inr (ne_of_lt hn)⟩
lemma gOpen0_inf : gPlusOpen 0 ⊓ gMinusOpen 0 = ⊥ := by
  ext z; exact ⟨fun ⟨(h1 : 0 < coord 0 z), (h2 : coord 0 z < 0)⟩ => lt_asymm h1 h2, False.elim⟩
lemma isPreconnected_WSet : _root_.IsPreconnected WSet := by
  have : WSet = (gPlusOpen 1 : Set E2) ∪ (gMinusOpen 1 : Set E2) :=
    congrArg (fun U : Opens X0 => (U : Set E2)) gOpen1_sup.symm
  rw [this]
  exact (pconn_star starShaped_gPlus1).union'
    ⟨eVec 0, Or.inr (by change coord 0 (eVec 0) ≠ 0; simp [coord_eVec]),
      Or.inr (by change coord 0 (eVec 0) ≠ 0; simp [coord_eVec])⟩
    (pconn_star starShaped_gMinus1)
lemma WOpen_homology (I : InjectiveResolution (constC X0)) :
    IsOneDim ((resC I WOpen).homology 1) ∧
      (∀ c : E2, c ∈ ZSet → ∀ r : ℝ, 0 < r →
        IsIso (HomologicalComplex.homologyMap
          (rcMap I (show puncOpen 2 c r ≤ WOpen from fun z hz =>
            ((Set.ext_iff.mp (box_inter_WSet c r) z).mpr hz).2)) 1)) := by
  have h1p : IsZero ((resC I (gPlusOpen 1)).homology 1) :=
    IsZero.of_iso (sheafH_starShaped_succ (gPlusOpen 1).2 starShaped_gPlus1 0)
      (resComplexIsoOpen I _ 1)
  have h1m : IsZero ((resC I (gMinusOpen 1)).homology 1) :=
    IsZero.of_iso (sheafH_starShaped_succ (gMinusOpen 1).2 starShaped_gMinus1 0)
      (resComplexIsoOpen I _ 1)
  obtain ⟨e1, _⟩ := mvH1OfDisjInter I gOpen1_inf gOpen0_inf
    (pconn_star starShaped_gPlus1)
    (pconn_star starShaped_gMinus1)
    (pconn_star starShaped_gPlus0)
    (pconn_star starShaped_gMinus0)
    ⟨eVec 0, starShaped_gPlus0.1⟩ ⟨-eVec 0, starShaped_gMinus0.1⟩ h1p h1m
  refine ⟨⟨HomologicalComplex.homologyMapIso (rcEqIso I gOpen1_sup.symm) 1 ≪≫ e1⟩,
    fun c hc r hr => ?_⟩
  have hcc : coord 0 c = 0 ∧ coord 1 c = 0 := (z0_eq_zero_iff c).mp hc
  have hc1 : ∀ j : Fin 4, j.1 ≤ (1 : Fin 4).1 → coord j c = 0 := fun j hj => by
    match j with
    | ⟨0, _⟩ => exact hcc.1
    | ⟨1, _⟩ => exact hcc.2
    | ⟨n + 2, _⟩ => exact False.elim (by change n + 2 ≤ 1 at hj; omega)
  have hc0 : ∀ j : Fin 4, j.1 ≤ (0 : Fin 4).1 → coord j c = 0 := fun j hj => hc1 j (by omega)
  have hiso := mvH1OfDisjInter_res_isIso I
    (show halfPlusOpen 1 c r ≤ gPlusOpen 1 from fun _ hz =>
      hz.2.elim Or.inl fun ⟨j, hj, hzj⟩ => Or.inr (by
        have : j = 0 := Fin.ext (by omega); subst this; exact hzj))
    (show halfMinusOpen 1 c r ≤ gMinusOpen 1 from fun _ hz =>
      hz.2.elim Or.inl fun ⟨j, hj, hzj⟩ => Or.inr (by
        have : j = 0 := Fin.ext (by omega); subst this; exact hzj))
    (show halfPlusOpen 0 c r ≤ gPlusOpen 0 from fun _ hz =>
      hz.2.elim id fun ⟨_, hj, _⟩ => False.elim (by omega))
    (show halfMinusOpen 0 c r ≤ gMinusOpen 0 from fun _ hz =>
      hz.2.elim id fun ⟨_, hj, _⟩ => False.elim (by omega))
    gOpen1_inf gOpen0_inf
    ((half_inf_eq_punc 1 c r).trans (half_sup_eq_punc 0 c r).symm) (half0_inf_eq_bot c r)
    (pconn_star starShaped_gPlus1)
    (pconn_star starShaped_gMinus1)
    (pconn_star starShaped_gPlus0)
    (pconn_star starShaped_gMinus0)
    (pconn_star (starShaped_halfPlus 1 c hr hc1))
    (pconn_star (starShaped_halfMinus 1 c hr hc1))
    (pconn_star (starShaped_halfPlus 0 c hr hc0))
    (pconn_star (starShaped_halfMinus 0 c hr hc0))
    ⟨_, (starShaped_halfPlus 0 c hr hc0).1⟩
    ⟨_, (starShaped_halfMinus 0 c hr hc0).1⟩
    h1p h1m (hstar_acyc I 1 c hr hc1 0).1 (hstar_acyc I 1 c hr hc1 0).2
  exact rcMap_iso I (half_sup_eq_punc 1 c r) gOpen1_sup _ _ rfl hiso
noncomputable abbrev zeroSh (Y : TopCat.{0}) : CSheaf Y := ⊥_ (CSheaf Y)
lemma isZero_zeroSh (Y : TopCat.{0}) : IsZero (zeroSh Y) :=
  (IsZero.iff_id_eq_zero _).mpr (initialIsInitial.hom_ext _ _)
lemma isZ_all {M : CMod} (h : ∀ g : M, g = 0) : IsZero M :=
  (IsZero.iff_id_eq_zero M).mpr (ModuleCat.hom_ext (LinearMap.ext h))
lemma eq_isZ {M : CMod} (hM : IsZero M) (a b : M) : a = b :=
  (ConcreteCategory.congr_hom (hM.eq_of_src (𝟙 M) 0) a).trans
    (ConcreteCategory.congr_hom (hM.eq_of_src (𝟙 M) 0) b).symm
lemma toCycles_exact {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
    (K : HomologicalComplex C c) (i j : ι) (hij : c.Rel i j) :
    (ShortComplex.mk (K.toCycles i j) (K.homologyπ j) (K.toCycles_comp_homologyπ i j)).Exact :=
  (ShortComplex.mk _ _ _).exact_of_g_is_cokernel (K.homologyIsCokernel i j (c.prev_eq' hij))
lemma isZero_iso {C : Type*} [Category* C] [Preadditive C] {A B : C}
    (hA : IsZero A) (hB : IsZero B) : Nonempty (A ≅ B) :=
  ⟨{ hom := 0, inv := 0, hom_inv_id := hA.eq_of_src _ _, inv_hom_id := hB.eq_of_src _ _ }⟩
lemma isIso_of_both_isZero {C : Type*} [Category* C] [Preadditive C] {A B : C}
    (f : A ⟶ B) (hA : IsZero A) (hB : IsZero B) : IsIso f :=
  ⟨0, hA.eq_of_src _ _, hB.eq_of_src _ _⟩
noncomputable def twoTermZ {C : Type*} [Category* C] [Abelian C] (A B : C) (d : A ⟶ B) :
    CochainComplex C ℤ where
  X k := if k = 0 then A else if k = 1 then B else ⊥_ C
  d p q :=
    if hp : p = 0 then
      if hq : q = 1 then
        eqToHom (if_pos hp) ≫ d ≫ eqToHom (by subst hq; rfl)
      else 0
    else 0
  shape p q hpq := by
    by_cases hp : p = 0
    · have hq : q ≠ 1 := fun h => hpq (by change p + 1 = q; omega)
      rw [dif_pos hp, dif_neg hq]
    · rw [dif_neg hp]
  d_comp_d' p q _ _ _ := by
    by_cases hp : p = 0
    · by_cases hq : q = 1
      · rw [dif_neg (show q ≠ 0 by omega), comp_zero]
      · rw [dif_pos hp, dif_neg hq, zero_comp]
    · rw [dif_neg hp, zero_comp]
lemma twoTermZ_d01 {C : Type*} [Category* C] [Abelian C] (A B : C) (d : A ⟶ B) :
    (twoTermZ A B d).d 0 1 = (show (twoTermZ A B d).X 0 ⟶ (twoTermZ A B d).X 1 from d) := by
  show (if hp : (0 : ℤ) = 0 then if hq : (1 : ℤ) = 1 then
      eqToHom (if_pos hp) ≫ d ≫ eqToHom rfl
      else 0 else 0) = d
  rw [dif_pos rfl, dif_pos rfl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
lemma twoTermZ_d_ne0 {C : Type*} [Category* C] [Abelian C] (A B : C) (d : A ⟶ B) {p q : ℤ}
    (hp : p ≠ 0) : (twoTermZ A B d).d p q = 0 :=
  show (if h0 : p = 0 then if h1 : q = 1 then
      eqToHom (if_pos h0) ≫ d ≫ eqToHom (by rw [if_neg (by omega), if_pos h1])
      else 0 else 0) = 0 from dif_neg hp
lemma twoTermZ_X_other {C : Type*} [Category* C] [Abelian C] (A B : C) (d : A ⟶ B) {k : ℤ}
    (h0 : k ≠ 0) (h1 : k ≠ 1) : IsZero ((twoTermZ A B d).X k) := by
  change IsZero (if k = 0 then A else if k = 1 then B else ⊥_ C)
  rw [if_neg h0, if_neg h1]
  exact Limits.initialIsInitial.isZero
lemma twoTermZ_bounded {Y : TopCat.{0}} (A B : CSheaf Y) (d : A ⟶ B) :
    IsBoundedComplex (twoTermZ A B d) :=
  ⟨0, 1, fun _ hk => twoTermZ_X_other A B d (by omega) (by omega)⟩
lemma isZero_homology_of_isZero_X {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℤ) (k : ℤ) (hz : IsZero (K.X k)) :
    IsZero (K.homology k) := by
  have hzc : IsZero (K.cycles k) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (K.iCycles k), zero_comp]
    exact hz.eq_of_tgt _ 0
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (K.homologyπ k), comp_zero]
  exact hzc.eq_of_src _ 0
lemma twoTermZ_homology_other {C : Type*} [Category* C] [Abelian C] (A B : C) (d : A ⟶ B) {k : ℤ}
    (h0 : k ≠ 0) (h1 : k ≠ 1) : IsZero ((twoTermZ A B d).homology k) :=
  isZero_homology_of_isZero_X _ k (twoTermZ_X_other A B d h0 h1)
noncomputable def twoTermZ_homology0_iso {C : Type*} [Category* C] [Abelian C]
    (A B : C) (d : A ⟶ B) : (twoTermZ A B d).homology 0 ≅ kernel d := by
  let K := twoTermZ A B d
  have hd_prev : K.d (-1) 0 = 0 := twoTermZ_d_ne0 A B d (by omega)
  have hd01 : K.d 0 1 = d := twoTermZ_d01 A B d
  have hrel_prev : (ComplexShape.up ℤ).Rel (-1) 0 := by change (-1 : ℤ) + 1 = 0; omega
  have hrel01 : (ComplexShape.up ℤ).Rel 0 1 := zero_add 1
  have hprev : (ComplexShape.up ℤ).prev 0 = -1 :=
    (ComplexShape.up ℤ).prev_eq' (show (-1 : ℤ) + 1 = 0 by omega)
  have hnext : (ComplexShape.up ℤ).next 0 = 1 :=
    (ComplexShape.up ℤ).next_eq' (zero_add (1 : ℤ))
  let eπ : K.cycles 0 ≅ K.homology 0 := K.isoHomologyπ (-1) 0 hprev hd_prev
  have hic : (show K.cycles 0 ⟶ A from K.iCycles 0) ≫ d = 0 := hd01 ▸ K.iCycles_d 0 1
  have hki : (show kernel d ⟶ K.X 0 from kernel.ι d) ≫ K.d 0 1 = 0 :=
    hd01.symm ▸ kernel.condition d
  let φ : K.cycles 0 ⟶ kernel d := kernel.lift d (K.iCycles 0) hic
  let ψ : kernel d ⟶ K.cycles 0 := K.liftCycles (kernel.ι d) 1 hnext hki
  exact eπ.symm ≪≫
    { hom := φ
      inv := ψ
      hom_inv_id := (cancel_mono (K.iCycles 0)).mp <|
        (Category.assoc φ ψ _).trans <|
          (congrArg (φ ≫ ·) (K.liftCycles_i _ 1 hnext hki)).trans <|
          (kernel.lift_ι d _ hic).trans (Category.id_comp _).symm
      inv_hom_id := (cancel_mono (kernel.ι d)).mp <|
        (Category.assoc ψ φ _).trans <|
          (congrArg (ψ ≫ ·) (kernel.lift_ι d _ hic)).trans <|
          (K.liftCycles_i _ 1 hnext hki).trans (Category.id_comp _).symm }
noncomputable def twoTermZ_homology1_iso {C : Type*} [Category* C] [Abelian C]
    (A B : C) (d : A ⟶ B) : (twoTermZ A B d).homology 1 ≅ cokernel d := by
  let K := twoTermZ A B d
  have hd_next : K.d 1 2 = 0 := twoTermZ_d_ne0 A B d one_ne_zero
  have hd01 : K.d 0 1 = d := twoTermZ_d01 A B d
  have hprev : (ComplexShape.up ℤ).prev 1 = 0 :=
    (ComplexShape.up ℤ).prev_eq' (zero_add (1 : ℤ))
  have hnext : (ComplexShape.up ℤ).next 1 = 2 :=
    (ComplexShape.up ℤ).next_eq' (one_add_one_eq_two)
  let eι : K.homology 1 ≅ K.opcycles 1 := K.isoHomologyι 1 2 hnext hd_next
  have hcp : K.d 0 1 ≫ (show K.X 1 ⟶ cokernel d from cokernel.π d) = 0 :=
    hd01.symm ▸ cokernel.condition d
  have hdp : d ≫ (show B ⟶ K.opcycles 1 from K.pOpcycles 1) = 0 :=
    hd01 ▸ K.d_pOpcycles 0 1
  let φ : K.opcycles 1 ⟶ cokernel d := K.descOpcycles (cokernel.π d) 0 hprev hcp
  let ψ : cokernel d ⟶ K.opcycles 1 := cokernel.desc d (K.pOpcycles 1) hdp
  exact eι ≪≫
    { hom := φ
      inv := ψ
      hom_inv_id := (cancel_epi (K.pOpcycles 1)).mp <|
        (Category.assoc (K.pOpcycles 1) φ ψ).symm.trans <|
          (congrArg (· ≫ ψ) (K.p_descOpcycles _ 0 hprev hcp)).trans <|
          (cokernel.π_desc d _ hdp).trans (Category.comp_id _).symm
      inv_hom_id := (cancel_epi (cokernel.π d)).mp <|
        (Category.assoc (cokernel.π d) ψ φ).symm.trans <|
          (congrArg (· ≫ φ) (cokernel.π_desc d _ hdp)).trans <|
          (K.p_descOpcycles _ 0 hprev hcp).trans (Category.comp_id _).symm }
def ptSet : Set E2 := {0}
lemma isClosed_ptSet : IsClosed ptSet := isClosed_singleton
noncomputable def jMap : TopCat.of WOpen ⟶ X0 := openInc WOpen
noncomputable def JW : InjectiveResolution (constC (TopCat.of WOpen)) :=
  stdRes (TopCat.of WOpen)
noncomputable abbrev PfW : CSheaf (TopCat.of WOpen) ⥤ CSheaf X0 :=
  TopCat.Sheaf.pushforward CMod jMap
noncomputable def F1X0 : CSheaf X0 := PfW.obj (JW.cocomplex.X 0)
noncomputable def F1X1 : CSheaf X0 := kernel (PfW.map (JW.cocomplex.d 1 2))
noncomputable def F1ι1 : F1X1 ⟶ PfW.obj (JW.cocomplex.X 1) :=
  kernel.ι (PfW.map (JW.cocomplex.d 1 2))
lemma F1_d01_comp : PfW.map (JW.cocomplex.d 0 1) ≫ PfW.map (JW.cocomplex.d 1 2) = 0 :=
  (PfW.map_comp _ _).symm.trans <|
    (congrArg PfW.map (JW.cocomplex.d_comp_d 0 1 2)).trans
      (ObjectProperty.hom_ext _ rfl)
noncomputable def F1d : F1X0 ⟶ F1X1 :=
  kernel.lift (PfW.map (JW.cocomplex.d 1 2)) (PfW.map (JW.cocomplex.d 0 1)) F1_d01_comp
lemma mono_F1ι1 : Mono F1ι1 := Limits.equalizer.ι_mono
lemma F1d_ι1 : F1d ≫ F1ι1 = PfW.map (JW.cocomplex.d 0 1) :=
  kernel.lift_ι _ _ _
noncomputable def F0Obj : CSheaf X0 := clPush ptSet
noncomputable def F1 : CochainComplex (CSheaf X0) ℤ := twoTermZ F1X0 F1X1 F1d
noncomputable def F0 : CochainComplex (CSheaf X0) ℤ := twoTermZ F0Obj (zeroSh X0) 0
noncomputable def F : CochainComplex (CSheaf X0) ℤ :=
  twoTermZ (F1X0 ⊞ F0Obj) (F1X1 ⊞ (zeroSh X0)) (biprod.map F1d 0)
lemma F_bounded : IsBoundedComplex F := twoTermZ_bounded _ _ _
lemma constToPfW_isIso :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction CMod jMap).homEquiv _ _
      (pbCIso jMap).hom) := by
  rw [pbC_adj jMap]
  suffices h : IsIso (lcPbMap jMap cOne) by
    have : IsIso (lcPbMap jMap cOne ≫
        PfW.map (cIsoLC (TopCat.of WOpen) cOne).inv) :=
      @IsIso.comp_isIso (CSheaf X0) _ _ _ _ _ _ h inferInstance
    exact @IsIso.comp_isIso (CSheaf X0) _ _ _ _ _ _ inferInstance this
  apply isIso_of_stalk_isIso; intro x
  let L1 : TopCat.Presheaf CMod X0 := (lcSh X0 cOne).obj
  let L2 : TopCat.Presheaf CMod X0 := (PfW.obj (lcSh (TopCat.of WOpen) cOne)).obj
  let α := lcPbMap jMap cOne
  have hpreim_conn : x ∉ WSet → ∀ r : ℝ, 0 < r →
      _root_.IsPreconnected (preimOpen WOpen (boxOpen x r) : Set (TopCat.of WOpen)) ∧
        (preimOpen WOpen (boxOpen x r) : Set (TopCat.of WOpen)).Nonempty := fun hx r hr => by
    have hcc : coord 0 x = 0 ∧ coord 1 x = 0 :=
      (z0_eq_zero_iff x).mp (Classical.not_not.mp hx)
    have hpc : _root_.IsPreconnected (puncSet 2 x r) :=
      pconn_punc 2 le_rfl (by norm_num) x hr fun j hj => by
        match j with
        | ⟨0, _⟩ => exact hcc.1
        | ⟨1, _⟩ => exact hcc.2
        | ⟨n + 2, _⟩ => exact False.elim (by change n + 2 < 2 at hj; omega)
    have : PreconnectedSpace (puncSet 2 x r) := Subtype.preconnectedSpace hpc
    let f : puncSet 2 x r → TopCat.of WOpen :=
      fun z => ⟨z.1, ((Set.ext_iff.mp (box_inter_WSet x r) z.1).mpr z.2).2⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    have him : Set.range f = (preimOpen WOpen (boxOpen x r) : Set (TopCat.of WOpen)) := by
      ext ⟨y, hy⟩; constructor
      · rintro ⟨z, hz⟩
        have he : z.1 = y := congrArg Subtype.val hz
        change y ∈ boxSet x r; rw [← he]; exact z.2.1
      · intro hyb
        exact ⟨⟨y, (Set.ext_iff.mp (box_inter_WSet x r) y).mp ⟨hyb, hy⟩⟩, rfl⟩
    refine ⟨him ▸ isPreconnected_range hf, ?_⟩
    let y := x + (r / 2) • eVec 0
    have hyw : y ∈ WSet := (mem_WSet_iff y).mpr <| Or.inl (by
      simp [y, map_add, map_smul, coord_eVec, hcc.1, ne_of_gt hr])
    exact ⟨⟨y, hyw⟩, shift_mem_boxSet x (by rw [abs_of_pos (half_pos hr)]; linarith) 0⟩
  have hbasis : ∀ U : Opens X0, x ∈ U →
      ∃ (V : Opens X0), V ≤ U ∧ x ∈ V ∧
        _root_.IsPreconnected (preimOpen WOpen V : Set (TopCat.of WOpen)) ∧
        (preimOpen WOpen V : Set (TopCat.of WOpen)).Nonempty := fun U hxU => by
    by_cases hx : x ∈ WSet
    · obtain ⟨r, hr, hsub⟩ := box_sub (U.2.inter isOpen_WSet) ⟨hxU, hx⟩
      refine ⟨boxOpen x r, fun y hy => (hsub hy).1, mem_box x hr, ?_,
        ⟨⟨x, hx⟩, mem_box x hr⟩⟩
      have : PreconnectedSpace (boxSet x r) :=
        Subtype.preconnectedSpace (conv_box x r).isPreconnected
      let f : boxSet x r → TopCat.of WOpen := fun z => ⟨z.1, (hsub z.2).2⟩
      have him : Set.range f = (preimOpen WOpen (boxOpen x r) : Set (TopCat.of WOpen)) := by
        ext ⟨y, hy⟩; exact ⟨fun ⟨z, hz⟩ => by
            have he : z.1 = y := congrArg Subtype.val hz
            change y ∈ boxSet x r; rw [← he]; exact z.2,
          fun hyb => ⟨⟨y, hyb⟩, rfl⟩⟩
      rw [← him]; exact isPreconnected_range (continuous_subtype_val.subtype_mk _)
    · obtain ⟨r, hr, hsub⟩ := box_sub U.2 hxU
      exact ⟨boxOpen x r, hsub, mem_box x hr, hpreim_conn hx r hr⟩
  have hmono : Mono ((stalkAt x).map α) := by
    rw [ModuleCat.mono_iff_injective]; intro g₁ g₂ h12
    have hz : (stalkAt x).map α (g₁ - g₂) = 0 := by rw [map_sub, h12, sub_self]
    suffices g₁ - g₂ = 0 by exact sub_eq_zero.mp this
    obtain ⟨U, hxU, s, hs⟩ := TopCat.Presheaf.exists_germ_eq L1 (g₁ - g₂)
    rw [← hs] at hz ⊢
    have hge : TopCat.Presheaf.germ L2 U x hxU (α.hom.app (op U) s) =
        TopCat.Presheaf.germ L2 U x hxU 0 :=
      ((ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ U x hxU α.hom)
        s).symm.trans hz).trans (map_zero _).symm
    obtain ⟨U₁, hxU₁, i₁, i₂, hfeq⟩ := TopCat.Presheaf.germ_eq L2 x hxU hxU _ _ hge
    have hi : i₁ = i₂ := Subsingleton.elim _ _; cases hi
    rw [map_zero] at hfeq
    obtain ⟨r, hr, hsub⟩ := box_sub U₁.2 hxU₁
    have hVU : boxOpen x r ≤ U := hsub.trans (leOfHom i₁)
    let sLC : LocallyConstant U cOne := s
    obtain ⟨W', hW'o, hxW', hsconst⟩ :=
      (IsLocallyConstant.iff_exists_open (sLC : U → cOne)).mp sLC.isLocallyConstant ⟨x, hxU⟩
    obtain ⟨r', hr', hsub'⟩ := box_sub
      ((isOpen_boxSet x r).inter (U.2.isOpenMap_subtype_val _ hW'o))
      ⟨mem_box x hr, ⟨x, hxU⟩, hxW', rfl⟩
    classical
    let y : E2 := if x ∈ WSet then x else x + (r' / 2) • eVec 0
    have hyb : y ∈ boxSet x r' := by
      dsimp [y]; split_ifs
      · exact mem_box x hr'
      · exact shift_mem_boxSet x (by rw [abs_of_pos (half_pos hr')]; linarith) 0
    have hyW : y ∈ WSet := by
      dsimp [y]; split_ifs with h
      · exact h
      · have hcc := (z0_eq_zero_iff x).mp (Classical.not_not.mp h)
        exact (mem_WSet_iff _).mpr (Or.inl (by
          simp [map_add, map_smul, coord_eVec, hcc.1, ne_of_gt hr']))
    have hyU₁ : (⟨y, hyW⟩ : TopCat.of WOpen) ∈ preimOpen WOpen U₁ := hsub (hsub' hyb).1
    have hsy0 : sLC ⟨y, hVU (hsub' hyb).1⟩ = 0 :=
      congrArg (fun f : LocallyConstant (preimOpen WOpen U₁) cOne => f ⟨⟨y, hyW⟩, hyU₁⟩)
        ((ConcreteCategory.congr_hom (α.hom.naturality i₁.op) s).trans hfeq)
    have hsx0 : sLC ⟨x, hxU⟩ = 0 := by
      rcases (hsub' hyb).2 with ⟨z, hzW', hzy⟩
      have hzeq : z = ⟨y, hVU (hsub' hyb).1⟩ := Subtype.ext hzy
      exact (hsconst z hzW').symm.trans ((congrArg sLC hzeq).trans hsy0)
    have hV0 : L1.map (homOfLE (show boxOpen x r' ≤ U from
        fun z hz => hVU (hsub' hz).1)).op s = 0 := by
      apply LocallyConstant.ext; intro ⟨z, hzb⟩
      rcases (hsub' hzb).2 with ⟨z', hzW', hzz'⟩
      have hzeq : z' = ⟨z, hVU (hsub' hzb).1⟩ := Subtype.ext hzz'
      exact ((congrArg sLC hzeq.symm).trans (hsconst z' hzW')).trans hsx0
    exact (TopCat.Presheaf.germ_res_apply L1 (homOfLE (fun z hz => hVU (hsub' hz).1))
      x (mem_box x hr') s).symm.trans
      ((congrArg _ hV0).trans (map_zero _))
  have hepi : Epi ((stalkAt x).map α) := by
    rw [ModuleCat.epi_iff_surjective]; intro g
    obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq L2 g
    obtain ⟨V, hVU, hxV, hconn, ⟨p₀, hp₀⟩⟩ := hbasis U hxU
    have : PreconnectedSpace (preimOpen WOpen V) := Subtype.preconnectedSpace hconn
    let sV : LocallyConstant (preimOpen WOpen V) cOne := L2.map (homOfLE hVU).op s
    let c : ℂ := sV ⟨p₀, hp₀⟩
    have hseq : α.hom.app (op V) (lcCt V c) = sV :=
      LocallyConstant.ext fun q =>
        (sV.isLocallyConstant.apply_eq_of_preconnectedSpace q ⟨p₀, hp₀⟩).symm
    refine ⟨TopCat.Presheaf.germ L1 V x hxV (lcCt V c), ?_⟩
    exact (ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ V x hxV α.hom)
      (lcCt V c)).trans
      ((congrArg _ hseq).trans (TopCat.Presheaf.germ_res_apply L2 (homOfLE hVU) x hxV s))
  exact @isIso_of_mono_of_epi CMod _ _ _ _ ((stalkAt x).map α) hmono hepi
noncomputable def constToPfWIso : constC X0 ≅ PfW.obj (constC (TopCat.of WOpen)) :=
  have := constToPfW_isIso
  asIso ((TopCat.Sheaf.pullbackPushforwardAdjunction CMod jMap).homEquiv _ _
    (pbCIso jMap).hom)
noncomputable def abKerIsoOfFork {C : Type*} [Category* C] [Abelian C]
    {P A B B' : C} {ι : P ⟶ A} {d : A ⟶ B} {j : B ⟶ B'} {d' : A ⟶ B'}
    (hj : Mono j) (hd : d ≫ j = d') (h0 : ι ≫ d' = 0)
    (lim : IsLimit (KernelFork.ofι ι h0)) : kernel d ≅ P := by
  have hc : ι ≫ d = 0 := (@cancel_mono _ _ _ _ _ _ hj).mp (by rw [Category.assoc, hd, h0, zero_comp])
  have hk : kernel.ι d ≫ d' = 0 := by rw [← hd, kernel.condition_assoc, zero_comp]
  obtain ⟨φ, hφ⟩ := KernelFork.IsLimit.lift' lim (kernel.ι d) hk
  let ψ : P ⟶ kernel d := kernel.lift d ι hc
  exact
    { hom := φ
      inv := ψ
      hom_inv_id := (cancel_mono (kernel.ι d)).mp
        ((Category.assoc φ ψ _).trans ((congrArg (φ ≫ ·) (kernel.lift_ι d ι hc)).trans
          (hφ.trans (Category.id_comp _).symm)))
      inv_hom_id := Fork.IsLimit.hom_ext lim
        ((Category.assoc ψ φ _).trans ((congrArg (ψ ≫ ·) hφ).trans
          ((kernel.lift_ι d ι hc).trans (Category.id_comp _).symm))) }
noncomputable def kernelF1dIso : kernel F1d ≅ constC X0 := by
  have : PreservesLimitsOfSize.{0, 0} PfW :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction CMod jMap).rightAdjoint_preservesLimits
  let lim0 := isLimitForkMapOfIsLimit PfW JW.ι_f_zero_comp_complex_d
    (InjectiveResolution.isLimitKernelFork JW)
  exact abKerIsoOfFork mono_F1ι1 F1d_ι1
    ((PfW.map_comp _ _).symm.trans
      ((congrArg PfW.map JW.ι_f_zero_comp_complex_d).trans (PfW.map_zero _ _)))
    lim0 ≪≫ constToPfWIso.symm
noncomputable def biprodKerZeroIso {C : Type*} [Category* C] [Abelian C] {A B D Z : C}
    (f : A ⟶ B) : kernel (biprod.map f (0 : D ⟶ Z)) ≅ kernel f ⊞ D :=
  let dm : A ⊞ D ⟶ B ⊞ Z := biprod.map f 0
  { hom := biprod.lift (kernel.lift f (kernel.ι dm ≫ biprod.fst) (by
        have h := congrArg (· ≫ biprod.fst) (kernel.condition dm)
        rw [Category.assoc, zero_comp] at h
        exact ((Category.assoc _ _ _).trans
          (congrArg (kernel.ι dm ≫ ·) (biprod.map_fst f (0 : D ⟶ Z)).symm)).trans h))
      (kernel.ι dm ≫ biprod.snd)
    inv := kernel.lift dm (biprod.map (kernel.ι f) (𝟙 D)) (by
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [dm])
    hom_inv_id := (cancel_mono (kernel.ι dm)).mp (by
      apply biprod.hom_ext <;> simp [Category.assoc])
    inv_hom_id := by
      apply biprod.hom_ext' <;> apply biprod.hom_ext
      · rw [← cancel_mono (kernel.ι f)]; simp [Category.assoc]
      · simp [Category.assoc]
      · rw [← cancel_mono (kernel.ι f)]; simp [Category.assoc]
      · simp [Category.assoc] }
noncomputable def F_homology0_iso : F.homology 0 ≅ constC X0 ⊞ F0Obj :=
  twoTermZ_homology0_iso _ _ (biprod.map F1d (0 : F0Obj ⟶ zeroSh X0)) ≪≫
    biprodKerZeroIso F1d ≪≫ biprod.mapIso kernelF1dIso (Iso.refl F0Obj)
lemma F_relOpen : IsRelativelyOpen (nonZeroStalkSet F) := by
  have huniv : nonZeroStalkSet F = Set.univ := by
    ext x; refine ⟨fun _ => trivial, fun _ => ⟨0, fun hz => (one_ne_zero : (1 : ℂ) ≠ 0) ?_⟩⟩
    let ec : (stalkAt x).obj (constC X0) ≅ cOne :=
      (stalkAt x).mapIso (cIsoLC X0 cOne) ≪≫ lcStIso X0 cOne x
    let inj : cOne ⟶ (stalkAt x).obj (F.homology 0) :=
      ec.inv ≫ (stalkAt x).map (biprod.inl ≫ F_homology0_iso.inv)
    let prj : (stalkAt x).obj (F.homology 0) ⟶ cOne :=
      (stalkAt x).map (F_homology0_iso.hom ≫ biprod.fst) ≫ ec.hom
    have hid : inj ≫ prj = 𝟙 cOne := by
      dsimp [inj, prj]
      have hmid : (stalkAt x).map (biprod.inl ≫ F_homology0_iso.inv) ≫
          (stalkAt x).map (F_homology0_iso.hom ≫ biprod.fst) = 𝟙 _ := by
        rw [← (stalkAt x).map_comp]
        have : (biprod.inl ≫ F_homology0_iso.inv) ≫ F_homology0_iso.hom ≫ biprod.fst =
            𝟙 (constC X0) := by simp [Category.assoc]
        rw [this]; exact (stalkAt x).map_id _
      exact (Category.assoc ec.inv _ _).trans <|
        (congrArg (ec.inv ≫ ·) ((Category.assoc _ _ ec.hom).symm.trans
          ((congrArg (· ≫ ec.hom) hmid).trans (Category.id_comp _)))).trans ec.inv_hom_id
    have h0 : inj ≫ prj = 0 := by
      have hi0 : inj = 0 := hz.eq_of_tgt inj 0
      rw [hi0, zero_comp]
    exact (ConcreteCategory.congr_hom (hid.symm.trans h0) (1 : ℂ))
  change IsOpen ((Subtype.val : closure (nonZeroStalkSet F) → E2) ⁻¹' nonZeroStalkSet F)
  rw [huniv]; exact isOpen_univ
noncomputable def jwResIso (U : Opens X0) (q : ℕ) :
    (resC JW (preimOpen WOpen U)).homology q ≅
      (resC (stdRes X0) (U ⊓ WOpen)).homology q := by
  let UW := preimOpen WOpen U
  let eTop : TopCat.of UW ≅ TopCat.of (U ⊓ WOpen : Opens X0) :=
    { hom := TopCat.ofHom ⟨fun p => ⟨p.1.1, p.2, p.1.2⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
      inv := TopCat.ofHom ⟨fun p => ⟨⟨p.1, p.2.2⟩, p.2.1⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let eH : sheafH (TopCat.of UW) q ≅ sheafH (TopCat.of (U ⊓ WOpen : Opens X0)) q :=
    { hom := sheafHMap eTop.inv q
      inv := sheafHMap eTop.hom q
      hom_inv_id := (sheafHMap_comp eTop.hom eTop.inv q).symm.trans
        ((congrArg (fun t => sheafHMap t q) eTop.hom_inv_id).trans (sheafHMap_id _ q))
      inv_hom_id := (sheafHMap_comp eTop.inv eTop.hom q).symm.trans
        ((congrArg (fun t => sheafHMap t q) eTop.inv_hom_id).trans (sheafHMap_id _ q)) }
  exact resComplexIsoOpen JW UW q ≪≫ eH ≪≫ (resComplexIsoOpen (stdRes X0) (U ⊓ WOpen) q).symm
lemma jwResIso_natural {U V : Opens X0} (h : U ≤ V) (q : ℕ) :
    HomologicalComplex.homologyMap
        (rcMap JW (show preimOpen WOpen U ≤ preimOpen WOpen V from fun _ hy => h hy)) q ≫
      (jwResIso U q).hom =
    (jwResIso V q).hom ≫
      HomologicalComplex.homologyMap
        (rcMap (stdRes X0) (inf_le_inf_right WOpen h)) q := by
  let hW : preimOpen WOpen U ≤ preimOpen WOpen V := fun _ hy => h hy
  let incW : TopCat.of (preimOpen WOpen U) ⟶ TopCat.of (preimOpen WOpen V) :=
    TopCat.ofHom ⟨Set.inclusion hW, continuous_inclusion hW⟩
  let incX : TopCat.of (U ⊓ WOpen : Opens X0) ⟶ TopCat.of (V ⊓ WOpen : Opens X0) :=
    TopCat.ofHom ⟨Set.inclusion (inf_le_inf_right WOpen h),
      continuous_inclusion (inf_le_inf_right WOpen h)⟩
  let invV : TopCat.of (V ⊓ WOpen : Opens X0) ⟶ TopCat.of (preimOpen WOpen V) :=
    TopCat.ofHom ⟨fun p => ⟨⟨p.1, p.2.2⟩, p.2.1⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let invU : TopCat.of (U ⊓ WOpen : Opens X0) ⟶ TopCat.of (preimOpen WOpen U) :=
    TopCat.ofHom ⟨fun p => ⟨⟨p.1, p.2.2⟩, p.2.1⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hsq : sheafHMap incW q ≫ sheafHMap invU q = sheafHMap invV q ≫ sheafHMap incX q :=
    (sheafHMap_comp invU incW q).symm.trans (sheafHMap_comp incX invV q)
  have hn1 := resComplexIsoOpen_natural JW hW q
  have hn2 := (resComplexIsoOpen_natural (stdRes X0) (inf_le_inf_right WOpen h) q).symm
  let rU := resComplexIsoOpen JW (preimOpen WOpen U) q
  let rV := resComplexIsoOpen JW (preimOpen WOpen V) q
  let sU := resComplexIsoOpen (stdRes X0) (U ⊓ WOpen) q
  let sV := resComplexIsoOpen (stdRes X0) (V ⊓ WOpen) q
  have hstep1 : HomologicalComplex.homologyMap (rcMap JW hW) q ≫
      (rU.hom ≫ sheafHMap invU q ≫ sU.inv) =
      rV.hom ≫ sheafHMap invV q ≫ (sheafHMap incX q ≫ sU.inv) := by
    calc HomologicalComplex.homologyMap (rcMap JW hW) q ≫
          (rU.hom ≫ sheafHMap invU q ≫ sU.inv)
        = (HomologicalComplex.homologyMap (rcMap JW hW) q ≫ rU.hom) ≫
            (sheafHMap invU q ≫ sU.inv) := (Category.assoc _ _ _).symm
      _ = (rV.hom ≫ sheafHMap incW q) ≫ (sheafHMap invU q ≫ sU.inv) :=
            congrArg (· ≫ (sheafHMap invU q ≫ sU.inv)) hn1
      _ = rV.hom ≫ (sheafHMap incW q ≫ sheafHMap invU q) ≫ sU.inv := by simp only [Category.assoc]
      _ = rV.hom ≫ (sheafHMap invV q ≫ sheafHMap incX q) ≫ sU.inv := by rw [hsq]
      _ = rV.hom ≫ sheafHMap invV q ≫ (sheafHMap incX q ≫ sU.inv) := by simp only [Category.assoc]
  have hstep2 : sheafHMap incX q ≫ sU.inv =
      sV.inv ≫ HomologicalComplex.homologyMap
        (rcMap (stdRes X0) (inf_le_inf_right WOpen h)) q :=
    (cancel_mono sU.hom).mp <| by
      rw [Category.assoc, sU.inv_hom_id, Category.comp_id, Category.assoc]
      exact ((congrArg (sV.inv ≫ ·) hn2.symm).trans (sV.inv_hom_id_assoc _)).symm
  show HomologicalComplex.homologyMap (rcMap JW hW) q ≫
      (rU.hom ≫ sheafHMap invU q ≫ sU.inv) =
      (rV.hom ≫ sheafHMap invV q ≫ sV.inv) ≫ _
  exact hstep1.trans ((congrArg (rV.hom ≫ ·) (congrArg (sheafHMap invV q ≫ ·) hstep2)).trans
    (by simp only [Category.assoc]))
lemma JW_top_oneDim : IsOneDim ((resC JW ⊤).homology 1) := by
  have heq : preimOpen WOpen ⊤ = ⊤ := rfl
  have hinf : (⊤ : Opens X0) ⊓ WOpen = WOpen := top_inf_eq WOpen
  exact isOneDim_of_iso
    (jwResIso ⊤ 1 ≪≫ HomologicalComplex.homologyMapIso (rcEqIso (stdRes X0) hinf) 1)
    (WOpen_homology (stdRes X0)).1
lemma JW_box_Z_isIso {c : E2} (hc : c ∈ ZSet) {r : ℝ} (hr : 0 < r) :
    IsIso (HomologicalComplex.homologyMap
      (rcMap JW (le_top : preimOpen WOpen (boxOpen c r) ≤ ⊤)) 1) := by
  have hnat := jwResIso_natural (le_top : boxOpen c r ≤ ⊤) 1
  have hb : boxOpen c r ⊓ WOpen = puncOpen 2 c r := Opens.ext (box_inter_WSet c r)
  have ht : (⊤ : Opens X0) ⊓ WOpen = WOpen := top_inf_eq WOpen
  have hisoX : IsIso (HomologicalComplex.homologyMap
      (rcMap (stdRes X0) (inf_le_inf_right WOpen (le_top : boxOpen c r ≤ ⊤))) 1) :=
    rcMap_iso (stdRes X0) hb.symm ht.symm _ _ rfl
      ((WOpen_homology (stdRes X0)).2 c hc r hr)
  have hr_iso : IsIso ((jwResIso ⊤ 1).hom ≫ HomologicalComplex.homologyMap
      (rcMap (stdRes X0) (inf_le_inf_right WOpen (le_top : boxOpen c r ≤ ⊤))) 1) :=
    @IsIso.comp_isIso CMod _ _ _ _ _ _ inferInstance hisoX
  have hl_iso : IsIso (HomologicalComplex.homologyMap
      (rcMap JW (show preimOpen WOpen (boxOpen c r) ≤ preimOpen WOpen ⊤ from
        fun _ _ => trivial)) 1 ≫ (jwResIso (boxOpen c r) 1).hom) :=
    hnat.symm ▸ hr_iso
  exact @IsIso.of_isIso_comp_right CMod _ _ _ _ _ (jwResIso (boxOpen c r) 1).hom inferInstance
    hl_iso
lemma JW_box_W_zero {c : E2} {r : ℝ} (hr : 0 < r) (hsub : boxSet c r ⊆ WSet) :
    IsZero ((resC JW (preimOpen WOpen (boxOpen c r))).homology 1) := by
  have hb : boxOpen c r ⊓ WOpen = boxOpen c r := Opens.ext (Set.inter_eq_left.mpr hsub)
  have hbox0 : IsZero ((resC (stdRes X0) (boxOpen c r)).homology 1) :=
    IsZero.of_iso
      (sheafH_starShaped_succ (isOpen_boxSet c r)
        (isStarShaped_of_convex (conv_box c r) (mem_box c hr)) 0)
      (resComplexIsoOpen (stdRes X0) (boxOpen c r) 1)
  exact IsZero.of_iso hbox0
    (jwResIso (boxOpen c r) 1 ≪≫
      HomologicalComplex.homologyMapIso (rcEqIso (stdRes X0) hb) 1)
noncomputable def F1X1SecEquiv (U : Opens X0) :
    (F1X1.obj.obj (op U)) ≅ (resC JW (preimOpen WOpen U)).cycles 1 := by
  have h1 : PreservesLimitsOfShape WalkingParallelPair (TopCat.Sheaf.forget CMod X0) :=
    inferInstance
  have h2 : PreservesLimitsOfShape WalkingParallelPair
      ((evaluation (Opens X0)ᵒᵖ CMod).obj (op U)) := inferInstance
  have : PreservesLimitsOfShape WalkingParallelPair (secFunctor X0 U) :=
    @Limits.comp_preservesLimitsOfShape _ _ _ _ _ _ _ _
      (TopCat.Sheaf.forget CMod X0) ((evaluation (Opens X0)ᵒᵖ CMod).obj (op U)) h1 h2
  let lim0 := isLimitForkMapOfIsLimit (secFunctor X0 U)
    (kernel.condition (PfW.map (JW.cocomplex.d 1 2)))
    (kernelIsKernel (PfW.map (JW.cocomplex.d 1 2)))
  let K := resC JW (preimOpen WOpen U)
  have hcond : F1ι1.hom.app (op U) ≫ K.d 1 2 = 0 :=
    congrArg (fun t : F1X1 ⟶ PfW.obj (JW.cocomplex.X 2) => t.hom.app (op U))
      (kernel.condition (PfW.map (JW.cocomplex.d 1 2)))
  let φ : F1X1.obj.obj (op U) ⟶ K.cycles 1 := K.liftCycles (F1ι1.hom.app (op U)) 2 ((ComplexShape.up ℕ).next_eq' (upRel 1)) hcond
  let ψ : K.cycles 1 ⟶ F1X1.obj.obj (op U) := Fork.IsLimit.lift lim0 (K.iCycles 1) (K.iCycles_d 1 2)
  have hψ : ψ ≫ F1ι1.hom.app (op U) = K.iCycles 1 := Fork.IsLimit.lift_ι lim0
  exact
    { hom := φ
      inv := ψ
      hom_inv_id := Fork.IsLimit.hom_ext lim0 <|
        (Category.assoc φ ψ _).trans <|
          (congrArg (φ ≫ ·) hψ).trans <|
          (K.liftCycles_i _ 2 ((ComplexShape.up ℕ).next_eq' (upRel 1)) hcond).trans (Category.id_comp _).symm
      inv_hom_id := (cancel_mono (K.iCycles 1)).mp <|
        (Category.assoc ψ φ _).trans <|
          (congrArg (ψ ≫ ·) (K.liftCycles_i _ 2 ((ComplexShape.up ℕ).next_eq' (upRel 1)) hcond)).trans <|
          hψ.trans (Category.id_comp _).symm }
noncomputable def F1X1ToH1 (U : Opens X0) :
    F1X1.obj.obj (op U) ⟶ (resC JW (preimOpen WOpen U)).homology 1 :=
  (F1X1SecEquiv U).hom ≫ (resC JW (preimOpen WOpen U)).homologyπ 1
lemma F1X1ToH1_surj (U : Opens X0) : Function.Surjective (F1X1ToH1 U) := by
  rw [← ModuleCat.epi_iff_surjective]; dsimp [F1X1ToH1]; exact epi_comp _ _
lemma F1X1ToH1_eq_zero_iff (U : Opens X0) (z : F1X1.obj.obj (op U)) :
    F1X1ToH1 U z = 0 ↔ ∃ u : F1X0.obj.obj (op U), F1d.hom.app (op U) u = z := by
  let K := resC JW (preimOpen WOpen U)
  have hex := toCycles_exact K 0 1 (upRel 0)
  have hiU : (F1X1SecEquiv U).hom ≫ K.iCycles 1 = F1ι1.hom.app (op U) := by
    unfold F1X1SecEquiv; dsimp
    exact K.liftCycles_i _ 2 ((ComplexShape.up ℕ).next_eq' (upRel 1)) _
  have htoC : K.toCycles 0 1 = F1d.hom.app (op U) ≫ (F1X1SecEquiv U).hom :=
    (cancel_mono (K.iCycles 1)).mp <|
      (K.toCycles_i 0 1).trans <|
        ((congrArg (fun t : F1X0 ⟶ _ => t.hom.app (op U)) F1d_ι1).symm.trans
          (congrArg (F1d.hom.app (op U) ≫ ·) hiU.symm)).trans
          (Category.assoc _ _ _).symm
  constructor
  · intro hz
    obtain ⟨u, hu⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex ((F1X1SecEquiv U).hom z) hz
    refine ⟨u, (ModuleCat.mono_iff_injective (F1X1SecEquiv U).hom).mp inferInstance ?_⟩
    exact (ConcreteCategory.congr_hom htoC u).symm.trans hu
  · rintro ⟨u, rfl⟩
    have : K.homologyπ 1 (K.toCycles 0 1 u) = 0 :=
      ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 0 1) u
    exact (congrArg (K.homologyπ 1) (ConcreteCategory.congr_hom htoC u)).symm.trans this
lemma F1X1ToH1_natural {U V : Opens X0} (h : U ≤ V) :
    F1X1.obj.map (homOfLE h).op ≫ F1X1ToH1 U =
      F1X1ToH1 V ≫ HomologicalComplex.homologyMap
        (rcMap JW (show preimOpen WOpen U ≤ preimOpen WOpen V from fun _ hy => h hy)) 1 := by
  let fm := rcMap JW (show preimOpen WOpen U ≤ preimOpen WOpen V from fun _ hy => h hy)
  have hiU : (F1X1SecEquiv U).hom ≫ (resC JW (preimOpen WOpen U)).iCycles 1 =
      F1ι1.hom.app (op U) := by
    unfold F1X1SecEquiv; dsimp
    exact (resC JW (preimOpen WOpen U)).liftCycles_i _ 2
      ((ComplexShape.up ℕ).next_eq' (upRel 1)) _
  have hiV : (F1X1SecEquiv V).hom ≫ (resC JW (preimOpen WOpen V)).iCycles 1 =
      F1ι1.hom.app (op V) := by
    unfold F1X1SecEquiv; dsimp
    exact (resC JW (preimOpen WOpen V)).liftCycles_i _ 2
      ((ComplexShape.up ℕ).next_eq' (upRel 1)) _
  have hcyc : F1X1.obj.map (homOfLE h).op ≫ (F1X1SecEquiv U).hom =
      (F1X1SecEquiv V).hom ≫ HomologicalComplex.cyclesMap fm 1 :=
    (cancel_mono ((resC JW (preimOpen WOpen U)).iCycles 1)).mp <|
      ((Category.assoc _ _ _).trans (congrArg _ hiU)).trans <|
        (F1ι1.hom.naturality (homOfLE h).op).trans <|
          ((congrArg (· ≫ fm.f 1) hiV.symm).trans (Category.assoc _ _ _)).trans <|
            (congrArg ((F1X1SecEquiv V).hom ≫ ·) (HomologicalComplex.cyclesMap_i fm 1).symm).trans
              (Category.assoc _ _ _).symm
  unfold F1X1ToH1
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hcyc)).trans
    ((Category.assoc _ _ _).trans (congrArg _ (HomologicalComplex.homologyπ_naturality fm 1).symm))
lemma cokerF1d_exact (x : X0) :
    ((ShortComplex.mk F1d (cokernel.π F1d) (cokernel.condition F1d)).map (stalkAt x)).Exact :=
  (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp
    ((ShortComplex.mk F1d (cokernel.π F1d) (cokernel.condition F1d)).exact_of_g_is_cokernel
      (cokernelIsCokernel F1d)) x
lemma cokerF1d_epi_stalk (x : X0) : Epi ((stalkAt x).map (cokernel.π F1d)) := by
  have : PreservesFiniteColimits (stalkAt x) := inferInstance
  exact inferInstance
lemma stalk_zero_of_sec_zero {Y : TopCat.{0}} (G : CSheaf Y) (x : Y)
    (h : ∀ (U : Opens Y), x ∈ U → ∀ (s : G.obj.obj (op U)),
      ∃ (V : Opens Y) (hV : V ≤ U), x ∈ V ∧ G.obj.map (homOfLE hV).op s = 0) :
    IsZero ((stalkAt x).obj G) := by
  apply isZ_all; intro g
  obtain ⟨U, hxU, s, hs⟩ := TopCat.Presheaf.exists_germ_eq G.obj g
  obtain ⟨V, hV, hxV, hs0⟩ := h U hxU s
  exact hs.symm.trans ((TopCat.Presheaf.germ_res_apply G.obj (homOfLE hV) x hxV s).symm.trans
    ((congrArg (TopCat.Presheaf.germ G.obj V x hxV) hs0).trans (map_zero _)))
lemma cokerF1d_stalk_zero_of_W {x : X0} (hx : x ∈ WSet) :
    IsZero ((stalkAt x).obj (cokernel F1d)) := by
  apply isZ_all; intro g
  obtain ⟨g₁, hg₁⟩ := (ModuleCat.epi_iff_surjective ((stalkAt x).map (cokernel.π F1d))).mp
    (cokerF1d_epi_stalk x) g
  obtain ⟨U, hxU, z, hz⟩ := TopCat.Presheaf.exists_germ_eq F1X1.obj g₁
  obtain ⟨r, hr, hsub⟩ := box_sub (U.2.inter isOpen_WSet) ⟨hxU, hx⟩
  have hVU : boxOpen x r ≤ U := fun y hy => (hsub hy).1
  have hz0 : F1X1ToH1 (boxOpen x r) (F1X1.obj.map (homOfLE hVU).op z) = 0 :=
    ConcreteCategory.congr_hom ((JW_box_W_zero hr fun y hy => (hsub hy).2).eq_of_tgt (𝟙 _) 0) _
  obtain ⟨u, hu⟩ := (F1X1ToH1_eq_zero_iff (boxOpen x r) _).mp hz0
  have hgm : (stalkAt x).map F1d
      (TopCat.Presheaf.germ F1X0.obj (boxOpen x r) x (mem_box x hr) u) =
      TopCat.Presheaf.germ F1X1.obj (boxOpen x r) x (mem_box x hr)
        (F1d.hom.app (op (boxOpen x r)) u) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply (boxOpen x r) x (mem_box x hr) F1d.hom u
  rw [← hg₁, ← hz,
    ← TopCat.Presheaf.germ_res_apply F1X1.obj (homOfLE hVU) x (mem_box x hr) z,
    ← hu, ← hgm]
  exact ConcreteCategory.congr_hom
    (show (stalkAt x).map F1d ≫ (stalkAt x).map (cokernel.π F1d) = 0 from
      ((stalkAt x).map_comp _ _).symm.trans
        ((congrArg (stalkAt x).map (cokernel.condition F1d)).trans ((stalkAt x).map_zero _ _))) _
noncomputable def chCl :
    { p : F1X1.obj.obj (op ⊤) × (resC JW ⊤).homology 1 //
      F1X1ToH1 ⊤ p.1 = p.2 ∧ p.2 ≠ 0 } := by
  let hω := exists_ne_zero_of_oneDim JW_top_oneDim
  let ω := Classical.choose hω
  have hω_ne : ω ≠ 0 := Classical.choose_spec hω
  let hη := F1X1ToH1_surj ⊤ ω
  exact ⟨(Classical.choose hη, ω), Classical.choose_spec hη, hω_ne⟩
noncomputable def s0Sec : (cokernel F1d).obj.obj (op ⊤) :=
  (cokernel.π F1d).hom.app (op ⊤) chCl.1.1
lemma closedPushZ_mkSec (U : Opens X0)
    (g : LocallyConstant ((Opens.map
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of ZSet ⟶ X0)).obj U) cOne) :
    ∃ s : (cokernel F1d).obj.obj (op U),
      ∀ (V : Opens X0) (hV : V ≤ U) (c : ℂ),
        (∀ (z : ZSet) (hz : z.1 ∈ V), g ⟨z, hV hz⟩ = c) →
          (cokernel F1d).obj.map (homOfLE hV).op s =
            c • (cokernel F1d).obj.map (homOfLE (le_top : V ≤ ⊤)).op s0Sec := by
  let iZ : TopCat.of ZSet ⟶ X0 := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let Q : CSheaf X0 := cokernel F1d
  let PQ : TopCat.Presheaf CMod X0 := Q.obj
  let UZ : Opens (TopCat.of ZSet) := (Opens.map iZ).obj U
  let Idx := Unit ⊕ UZ
  have hloc : ∀ p : UZ, ∃ (W : Opens X0) (hWU : W ≤ U), p.1.1 ∈ W ∧
      ∀ (z : ZSet) (hz : z.1 ∈ W), g ⟨z, hWU hz⟩ = g p := fun p => by
    obtain ⟨A, hAo, hpA, hconst⟩ :=
      (IsLocallyConstant.iff_exists_open (g : _ → cOne)).mp g.isLocallyConstant p
    obtain ⟨B, hBopen, hBA⟩ := isOpen_induced_iff.mp (UZ.2.isOpenMap_subtype_val _ hAo)
    refine ⟨⟨B, hBopen⟩ ⊓ U, inf_le_right,
      ⟨by have : p.1 ∈ Subtype.val ⁻¹' B := hBA.symm ▸ ⟨p, hpA, rfl⟩; exact this, p.2⟩,
      fun z hz => ?_⟩
    rcases (show z ∈ Subtype.val '' A from hBA ▸ hz.1) with ⟨q, hqA, hqz⟩
    have hqe : q = ⟨z, hz.2⟩ := Subtype.ext hqz
    exact hqe ▸ hconst q hqA
  let cov : Idx → Opens X0 := fun i =>
    match i with
    | Sum.inl _ => U ⊓ WOpen
    | Sum.inr p => Classical.choose (hloc p)
  have hle : ∀ i : Idx, cov i ≤ U := fun i =>
    match i with
    | Sum.inl _ => inf_le_left
    | Sum.inr p => (Classical.choose_spec (hloc p)).choose
  have hcover : U ≤ ⨆ i : Idx, cov i := fun y hy => by
    rw [Opens.mem_iSup]
    by_cases hyW : y ∈ WSet
    · exact ⟨Sum.inl (), hy, hyW⟩
    · let p : UZ := ⟨⟨y, Classical.not_not.mp hyW⟩, hy⟩
      exact ⟨Sum.inr p, (Classical.choose_spec (hloc p)).choose_spec.1⟩
  let sf : ∀ i : Idx, PQ.obj (op (cov i)) := fun i =>
    match i with
    | Sum.inl _ => 0
    | Sum.inr p => g p • PQ.map (homOfLE (le_top : cov (Sum.inr p) ≤ ⊤)).op s0Sec
  have hcompat : TopCat.Presheaf.IsCompatible PQ cov sf := fun i j => by
    apply TopCat.Presheaf.section_ext Q (cov i ⊓ cov j); intro y hy
    by_cases hyW : y ∈ WSet
    · exact eq_isZ (cokerF1d_stalk_zero_of_W hyW) _ _
    · have hyZ : y ∈ ZSet := Classical.not_not.mp hyW
      match i, j with
      | Sum.inl _, _ => exact False.elim (hy.1.2 hyZ)
      | _, Sum.inl _ => exact False.elim (hy.2.2 hyZ)
      | Sum.inr p₁, Sum.inr p₂ =>
        have h1 := ((Classical.choose_spec (hloc p₁)).choose_spec.2 ⟨y, hyZ⟩ hy.1).symm
        have h2 := (Classical.choose_spec (hloc p₂)).choose_spec.2 ⟨y, hyZ⟩ hy.2
        have hgp : g p₁ = g p₂ := h1.trans h2
        refine congrArg (TopCat.Presheaf.germ PQ (cov (Sum.inr p₁) ⊓ cov (Sum.inr p₂)) y hy) ?_
        change PQ.map _ (g p₁ • PQ.map _ s0Sec) = PQ.map _ (g p₂ • PQ.map _ s0Sec)
        rw [map_smul, map_smul, hgp,
          ← ConcreteCategory.comp_apply, ← PQ.map_comp,
          ← ConcreteCategory.comp_apply, ← PQ.map_comp]
        rfl
  let hgl := Q.existsUnique_gluing' cov U (fun i => homOfLE (hle i)) hcover sf hcompat
  refine ⟨Classical.choose hgl.exists, fun V hV c hc => ?_⟩
  have hspec : ∀ i : Idx, PQ.map (homOfLE (hle i)).op (Classical.choose hgl.exists) = sf i :=
    Classical.choose_spec hgl.exists
  apply TopCat.Presheaf.section_ext Q V; intro y hy
  by_cases hyW : y ∈ WSet
  · exact eq_isZ (cokerF1d_stalk_zero_of_W hyW) _ _
  · let p : UZ := ⟨⟨y, Classical.not_not.mp hyW⟩, hV hy⟩
    have hyc : y ∈ cov (Sum.inr p) := (Classical.choose_spec (hloc p)).choose_spec.1
    let W0 : Opens X0 := V ⊓ cov (Sum.inr p)
    have hy0 : y ∈ W0 := ⟨hy, hyc⟩
    have hgp : g p = c := hc ⟨y, Classical.not_not.mp hyW⟩ hy
    rw [← TopCat.Presheaf.germ_res_apply PQ (homOfLE (inf_le_left : W0 ≤ V)) y hy0,
      ← TopCat.Presheaf.germ_res_apply PQ (homOfLE (inf_le_left : W0 ≤ V)) y hy0]
    refine congrArg (TopCat.Presheaf.germ PQ W0 y hy0) ?_
    have hL : PQ.map (homOfLE (inf_le_left : W0 ≤ V)).op
        (PQ.map (homOfLE hV).op (Classical.choose hgl.exists)) =
        PQ.map (homOfLE (inf_le_right : W0 ≤ cov (Sum.inr p))).op (sf (Sum.inr p)) := by
      rw [← hspec (Sum.inr p), ← ConcreteCategory.comp_apply, ← PQ.map_comp,
        ← ConcreteCategory.comp_apply, ← PQ.map_comp]; rfl
    rw [hL]
    change PQ.map _ (g p • PQ.map _ s0Sec) = PQ.map _ (c • PQ.map _ s0Sec)
    rw [hgp, map_smul, map_smul, ← ConcreteCategory.comp_apply, ← PQ.map_comp,
      ← ConcreteCategory.comp_apply, ← PQ.map_comp]; rfl
noncomputable def clZToCok : clPush ZSet ⟶ cokernel F1d := by
  let iZ : TopCat.of ZSet ⟶ X0 := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let PfZ : CSheaf (TopCat.of ZSet) ⥤ CSheaf X0 := TopCat.Sheaf.pushforward CMod iZ
  let Q : CSheaf X0 := cokernel F1d
  let PQ : TopCat.Presheaf CMod X0 := Q.obj
  let mkSec : ∀ (U : Opens X0) (g : LocallyConstant ((Opens.map iZ).obj U) cOne),
      { s : PQ.obj (op U) // ∀ (V : Opens X0) (hV : V ≤ U) (c : ℂ),
        (∀ (z : ZSet) (hz : z.1 ∈ V), g ⟨z, hV hz⟩ = c) →
          PQ.map (homOfLE hV).op s = c • PQ.map (homOfLE (le_top : V ≤ ⊤)).op s0Sec } :=
    fun U g => ⟨Classical.choose (closedPushZ_mkSec U g),
      Classical.choose_spec (closedPushZ_mkSec U g)⟩
  have sec_eq : ∀ (U : Opens X0) (s₁ s₂ : PQ.obj (op U)),
      (∀ (z : ZSet) (hz : z.1 ∈ U), ∃ (V : Opens X0) (hV : V ≤ U), z.1 ∈ V ∧
        PQ.map (homOfLE hV).op s₁ = PQ.map (homOfLE hV).op s₂) → s₁ = s₂ := by
    intro U s₁ s₂ h
    apply TopCat.Presheaf.section_ext Q U; intro y hy
    by_cases hyW : y ∈ WSet
    · exact eq_isZ (cokerF1d_stalk_zero_of_W hyW) _ _
    · obtain ⟨V, hV, hyV, heq⟩ := h ⟨y, Classical.not_not.mp hyW⟩ hy
      rw [← TopCat.Presheaf.germ_res_apply PQ (homOfLE hV) y hyV,
        ← TopCat.Presheaf.germ_res_apply PQ (homOfLE hV) y hyV, heq]
  have const_nhd : ∀ (U : Opens X0) (g : LocallyConstant ((Opens.map iZ).obj U) cOne)
      (z : ZSet) (hz : z.1 ∈ U),
      ∃ (V : Opens X0) (hV : V ≤ U), z.1 ∈ V ∧
        ∀ (w : ZSet) (hw : w.1 ∈ V), g ⟨w, hV hw⟩ = g ⟨z, hz⟩ := by
    intro U g z hz
    let UZ : Opens (TopCat.of ZSet) := (Opens.map iZ).obj U
    obtain ⟨A, hAo, hpA, hc⟩ :=
      (IsLocallyConstant.iff_exists_open (g : _ → cOne)).mp g.isLocallyConstant ⟨z, hz⟩
    obtain ⟨B, hBo, hBA⟩ := isOpen_induced_iff.mp (UZ.2.isOpenMap_subtype_val _ hAo)
    refine ⟨⟨B, hBo⟩ ⊓ U, inf_le_right,
      ⟨by have : z ∈ Subtype.val ⁻¹' B := hBA.symm ▸ ⟨⟨z, hz⟩, hpA, rfl⟩; exact this, hz⟩,
      fun w hw => ?_⟩
    rcases (show w ∈ Subtype.val '' A from hBA ▸ hw.1) with ⟨q, hqA, hqw⟩
    exact (show q = ⟨w, hw.2⟩ from Subtype.ext hqw) ▸ hc q hqA
  let nt : PfZ.obj (lcSh (TopCat.of ZSet) cOne) ⟶ Q :=
    ObjectProperty.homMk
      { app := fun U => ModuleCat.ofHom
          { toFun := fun g => (mkSec U.unop g).1
            map_add' := fun (g₁ g₂ : LocallyConstant ((Opens.map iZ).obj U.unop) cOne) => sec_eq U.unop _ _ fun z hz => by
              obtain ⟨V₁, hV₁, hz₁, hc₁⟩ := const_nhd U.unop g₁ z hz
              obtain ⟨V₂, hV₂, hz₂, hc₂⟩ := const_nhd U.unop g₂ z hz
              let V := V₁ ⊓ V₂
              have hV : V ≤ U.unop := inf_le_left.trans hV₁
              refine ⟨V, hV, ⟨hz₁, hz₂⟩, ?_⟩
              rw [(mkSec U.unop (g₁ + g₂)).2 V hV (g₁ ⟨z, hz⟩ + g₂ ⟨z, hz⟩)
                  (fun w hw => congrArg₂ (· + ·) (hc₁ w hw.1) (hc₂ w hw.2)),
                map_add,
                (mkSec U.unop g₁).2 V hV (g₁ ⟨z, hz⟩) (fun w hw => hc₁ w hw.1),
                (mkSec U.unop g₂).2 V hV (g₂ ⟨z, hz⟩) (fun w hw => hc₂ w hw.2),
                add_smul]
            map_smul' := fun a (g : LocallyConstant ((Opens.map iZ).obj U.unop) cOne) => sec_eq U.unop _ _ fun z hz => by
              obtain ⟨V, hV, hzV, hc⟩ := const_nhd U.unop g z hz
              refine ⟨V, hV, hzV, ?_⟩
              exact ((mkSec U.unop (a • g)).2 V hV (a * g ⟨z, hz⟩)
                (fun w hw => congrArg (a * ·) (hc w hw))).trans
                ((mul_smul a (g ⟨z, hz⟩) _).trans
                  ((congrArg (a • ·) ((mkSec U.unop g).2 V hV (g ⟨z, hz⟩) hc).symm).trans
                    (map_smul _ a _).symm)) }
        naturality := fun U₁ U₂ f => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro (g : LocallyConstant ((Opens.map iZ).obj U₁.unop) cOne)
          have hle : U₂.unop ≤ U₁.unop := leOfHom f.unop
          have hf : f = (homOfLE hle).op := Subsingleton.elim _ _; subst hf
          exact sec_eq U₂.unop _ _ fun z hz => by
            obtain ⟨V, hV, hzV, hc⟩ := const_nhd U₁.unop g z (hle hz)
            let V' := V ⊓ U₂.unop
            refine ⟨V', inf_le_right, ⟨hzV, hz⟩, ?_⟩
            have hL : PQ.map (homOfLE (inf_le_right : V' ≤ U₂.unop)).op
                (PQ.map (homOfLE hle).op (mkSec U₁.unop g).1) =
                g ⟨z, hle hz⟩ • PQ.map (homOfLE (le_top : V' ≤ ⊤)).op s0Sec := by
              rw [← ConcreteCategory.comp_apply, ← PQ.map_comp]
              exact (mkSec U₁.unop g).2 V' (inf_le_right.trans hle) (g ⟨z, hle hz⟩)
                fun w hw => hc w hw.1
            have hleZ : (Opens.map iZ).obj U₂.unop ≤ (Opens.map iZ).obj U₁.unop :=
              fun _ hw => hle hw
            let g' : LocallyConstant ((Opens.map iZ).obj U₂.unop) cOne :=
              g.comap ⟨Set.inclusion hleZ, continuous_inclusion hleZ⟩
            exact ((mkSec U₂.unop g').2 V' inf_le_right (g ⟨z, hle hz⟩)
              fun w hw => hc w hw.1).trans hL.symm }
  exact PfZ.map (cIsoLC (TopCat.of ZSet) cOne).hom ≫ nt
lemma closedPushZToCoker_top_const (c : ℂ) :
    (let iZ : TopCat.of ZSet ⟶ X0 := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
     let cZ := cIsoLC (TopCat.of ZSet) cOne
     clZToCok.hom.app (op ⊤)
       (cZ.inv.hom.app (op ((Opens.map iZ).obj ⊤))
         ((@lcCt (TopCat.of ZSet) cOne ((Opens.map iZ).obj ⊤)) (c : cOne)))) =
       c • s0Sec := by
  let iZ : TopCat.of ZSet ⟶ X0 := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let cZ := cIsoLC (TopCat.of ZSet) cOne
  let g0 : LocallyConstant ((Opens.map iZ).obj ⊤) cOne :=
    (@lcCt (TopCat.of ZSet) cOne ((Opens.map iZ).obj ⊤)) (c : cOne)
  have hcan : cZ.hom.hom.app (op ((Opens.map iZ).obj ⊤))
      (cZ.inv.hom.app (op ((Opens.map iZ).obj ⊤)) g0) = g0 :=
    ConcreteCategory.congr_hom
      (congrArg (fun t : lcSh (TopCat.of ZSet) cOne ⟶ _ =>
        t.hom.app (op ((Opens.map iZ).obj ⊤))) cZ.inv_hom_id) g0
  have happ : clZToCok.hom.app (op ⊤)
      (cZ.inv.hom.app (op ((Opens.map iZ).obj ⊤)) g0) =
      Classical.choose (closedPushZ_mkSec ⊤
        (cZ.hom.hom.app (op ((Opens.map iZ).obj ⊤))
          (cZ.inv.hom.app (op ((Opens.map iZ).obj ⊤)) g0))) := rfl
  rw [happ, hcan]
  have hmap : ∀ s : (cokernel F1d).obj.obj (op ⊤),
      (cokernel F1d).obj.map (homOfLE (le_top : (⊤ : Opens X0) ≤ ⊤)).op s = s :=
    fun s => ConcreteCategory.congr_hom ((cokernel F1d).obj.map_id (op ⊤)) s
  have hsp := Classical.choose_spec (closedPushZ_mkSec ⊤ g0) ⊤ le_rfl c (fun _ _ => rfl)
  rwa [hmap, hmap] at hsp
lemma isPreconnected_ZSet_inter_box (x : ZSet) (r : ℝ) :
    _root_.IsPreconnected ((Subtype.val ⁻¹' boxSet x.1 r) : Set ZSet) := by
  have hconv : Convex ℝ (ZSet ∩ boxSet x.1 r) :=
    (show Convex ℝ ZSet from fun a (ha : a 0 = 0) b (hb : b 0 = 0) u v _ _ _ => by
      change u • a 0 + v • b 0 = 0; simp [ha, hb]).inter (conv_box x.1 r)
  have : PreconnectedSpace (ZSet ∩ boxSet x.1 r : Set E2) :=
    Subtype.preconnectedSpace hconv.isPreconnected
  let f : (ZSet ∩ boxSet x.1 r : Set E2) → ZSet := fun z => ⟨z.1, z.2.1⟩
  have him : Set.range f = (Subtype.val ⁻¹' boxSet x.1 r : Set ZSet) := by
    ext z; exact ⟨fun ⟨w, hw⟩ => by
        have he : w.1 = z.1 := congrArg Subtype.val hw
        change z.1 ∈ boxSet x.1 r; rw [← he]; exact w.2.2,
      fun hz => ⟨⟨z.1, z.2, hz⟩, rfl⟩⟩
  rw [← him]; exact isPreconnected_range (continuous_subtype_val.subtype_mk _)
lemma closedPush_stalk_zero_of_disj (S : Set X0) (O : Opens X0)
    (hSO : ∀ y ∈ S, y ∉ O) (x : X0) (hxO : x ∈ O) :
    IsZero ((stalkAt x).obj (clPush S)) :=
  stalk_zero_of_sec_zero (clPush S) x fun U hxU _ =>
    ⟨U ⊓ O, inf_le_left, ⟨hxU, hxO⟩,
      eq_isZ (closedPush_sections_isZero S (U ⊓ O) (fun y hy h => hSO y hy h.2)) _ 0⟩
lemma closedPushZ_stalk_zero_of_W {x : X0} (hxW : x ∈ WSet) :
    IsZero ((stalkAt x).obj (clPush ZSet)) :=
  closedPush_stalk_zero_of_disj ZSet WOpen (fun _ hy h => h hy) x hxW
lemma closedPushZToCoker_isIso : IsIso clZToCok := by
  apply isIso_of_stalk_isIso; intro (x : X0)
  by_cases hxW : x ∈ WSet
  · have hz1 := closedPushZ_stalk_zero_of_W hxW
    have hz2 := cokerF1d_stalk_zero_of_W hxW
    exact isIso_of_both_isZero _ hz1 hz2
  · have hxZ : x ∈ ZSet := Classical.not_not.mp hxW
    let iZ : TopCat.of ZSet ⟶ X0 := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let cZ := cIsoLC (TopCat.of ZSet) cOne
    let LZ : CSheaf X0 := (TopCat.Sheaf.pushforward CMod iZ).obj (lcSh (TopCat.of ZSet) cOne)
    let PL : TopCat.Presheaf CMod X0 := LZ.obj
    have hres_ne : ∀ r : ℝ, 0 < r →
        F1X1ToH1 (boxOpen x r)
          (F1X1.obj.map (homOfLE (le_top : boxOpen x r ≤ ⊤)).op chCl.1.1) ≠ 0 := by
      intro r hr h0
      have hnat : F1X1ToH1 (boxOpen x r)
          (F1X1.obj.map (homOfLE (le_top : boxOpen x r ≤ ⊤)).op chCl.1.1) =
          HomologicalComplex.homologyMap
            (rcMap JW (le_top : preimOpen WOpen (boxOpen x r) ≤ ⊤)) 1
            (F1X1ToH1 ⊤ chCl.1.1) :=
        ConcreteCategory.congr_hom (F1X1ToH1_natural (le_top : boxOpen x r ≤ ⊤)) chCl.1.1
      rw [h0, chCl.2.1] at hnat
      have := JW_box_Z_isIso hxZ hr
      exact chCl.2.2
        ((ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap
          (rcMap JW (le_top : preimOpen WOpen (boxOpen x r) ≤ ⊤)) 1)).mp
          inferInstance (hnat.symm.trans (map_zero _).symm))
    have hgerm_const : ∀ (U : Opens X0) (hxU : x ∈ U)
        (s : LocallyConstant ((Opens.map iZ).obj U) cOne),
        TopCat.Presheaf.germ PL U x hxU s =
          TopCat.Presheaf.germ PL ⊤ x trivial
            (lcCt ((Opens.map iZ).obj ⊤) (s ⟨⟨x, hxZ⟩, hxU⟩)) := fun U hxU s => by
      obtain ⟨r, hr, hsub⟩ := box_sub U.2 hxU
      have hleU : boxOpen x r ≤ U := hsub
      let WZ : Opens (TopCat.of ZSet) := (Opens.map iZ).obj (boxOpen x r)
      have : PreconnectedSpace WZ :=
        Subtype.preconnectedSpace (isPreconnected_ZSet_inter_box ⟨x, hxZ⟩ r)
      let sR : LocallyConstant WZ cOne := PL.map (homOfLE hleU).op s
      have hseq : PL.map (homOfLE hleU).op s =
          PL.map (homOfLE (le_top : boxOpen x r ≤ ⊤)).op
            (lcCt ((Opens.map iZ).obj ⊤) (s ⟨⟨x, hxZ⟩, hxU⟩)) :=
        LocallyConstant.ext fun q =>
          sR.isLocallyConstant.apply_eq_of_preconnectedSpace q ⟨⟨x, hxZ⟩, mem_box x hr⟩
      have hxB : x ∈ boxOpen x r := mem_box x hr
      exact (TopCat.Presheaf.germ_res_apply PL (homOfLE hleU) x hxB s).symm.trans
        ((congrArg (TopCat.Presheaf.germ PL (boxOpen x r) x hxB) hseq).trans
          (TopCat.Presheaf.germ_res_apply PL (homOfLE (le_top : boxOpen x r ≤ ⊤)) x hxB _))
    let secC : ℂ → (stalkAt x).obj (clPush ZSet) := fun c =>
      TopCat.Presheaf.germ (clPush ZSet).obj ⊤ x trivial
        (cZ.inv.hom.app (op ((Opens.map iZ).obj ⊤))
          (lcCt ((Opens.map iZ).obj ⊤) (c : cOne)))
    have hsurj_sec : Function.Surjective secC := fun g => by
      let eZ : clPush ZSet ≅ LZ := (TopCat.Sheaf.pushforward CMod iZ).mapIso cZ
      obtain ⟨U, hxU, s, hs⟩ := TopCat.Presheaf.exists_germ_eq PL ((stalkAt x).map eZ.hom g)
      let sL : LocallyConstant ((Opens.map iZ).obj U) cOne := s
      refine ⟨sL ⟨⟨x, hxZ⟩, hxU⟩,
        (ModuleCat.mono_iff_injective ((stalkAt x).map eZ.hom)).mp inferInstance ?_⟩
      dsimp only [secC]
      refine (ConcreteCategory.congr_hom
        (TopCat.Presheaf.stalkFunctor_map_germ ⊤ x trivial eZ.hom.hom) _).trans ?_
      have hcan : eZ.hom.hom.app (op ⊤) (cZ.inv.hom.app _
          (lcCt ((Opens.map iZ).obj ⊤) (sL ⟨⟨x, hxZ⟩, hxU⟩))) =
          lcCt ((Opens.map iZ).obj ⊤) (sL ⟨⟨x, hxZ⟩, hxU⟩) :=
        ConcreteCategory.congr_hom
          (congrArg (fun t : lcSh (TopCat.of ZSet) cOne ⟶ _ =>
            t.hom.app (op ((Opens.map iZ).obj ⊤))) cZ.inv_hom_id) _
      exact (congrArg (TopCat.Presheaf.germ PL ⊤ x trivial) hcan).trans
        ((hgerm_const U hxU sL).symm.trans hs)
    have hmap_sec : ∀ c : ℂ, (stalkAt x).map clZToCok (secC c) =
        c • TopCat.Presheaf.germ (cokernel F1d).obj ⊤ x trivial s0Sec := fun c =>
      (ConcreteCategory.congr_hom
        (TopCat.Presheaf.stalkFunctor_map_germ ⊤ x trivial clZToCok.hom) _).trans
        ((congrArg (TopCat.Presheaf.germ (cokernel F1d).obj ⊤ x trivial)
          (closedPushZToCoker_top_const c)).trans
          (map_smul (TopCat.Presheaf.germ (cokernel F1d).obj ⊤ x trivial).hom c s0Sec))
    have hmono : Mono ((stalkAt x).map clZToCok) := by
      rw [ModuleCat.mono_iff_injective]; intro g₁ g₂ h12
      obtain ⟨c, hc⟩ := hsurj_sec (g₁ - g₂)
      have hz : (stalkAt x).map clZToCok (secC c) = 0 := by
        rw [hc, map_sub, h12, sub_self]
      rw [hmap_sec] at hz
      have hc0 : c = 0 := by
        have hπ : (stalkAt x).map (cokernel.π F1d)
            (TopCat.Presheaf.germ F1X1.obj ⊤ x trivial (c • chCl.1.1)) = 0 :=
          (ConcreteCategory.congr_hom
            (TopCat.Presheaf.stalkFunctor_map_germ ⊤ x trivial (cokernel.π F1d).hom) _).trans
            ((congrArg _ (map_smul _ c chCl.1.1)).trans
              ((map_smul _ c s0Sec).trans hz))
        obtain ⟨g₀, hg₀⟩ := (ShortComplex.moduleCat_exact_iff _).mp (cokerF1d_exact x) _ hπ
        obtain ⟨U, hxU, u, rfl⟩ := TopCat.Presheaf.exists_germ_eq F1X0.obj g₀
        have hge : TopCat.Presheaf.germ F1X1.obj U x hxU (F1d.hom.app (op U) u) =
            TopCat.Presheaf.germ F1X1.obj U x hxU
              (F1X1.obj.map (homOfLE (le_top : U ≤ ⊤)).op (c • chCl.1.1)) :=
          ((ConcreteCategory.congr_hom
            (TopCat.Presheaf.stalkFunctor_map_germ U x hxU F1d.hom) u).symm.trans hg₀).trans
            (TopCat.Presheaf.germ_res_apply F1X1.obj (homOfLE (le_top : U ≤ ⊤)) x hxU _).symm
        obtain ⟨V, hxV, i₁, i₂, hfeq⟩ := TopCat.Presheaf.germ_eq F1X1.obj x hxU hxU _ _ hge
        have hi : i₁ = i₂ := Subsingleton.elim _ _; cases hi
        obtain ⟨r, hr, hsub⟩ := box_sub V.2 hxV
        have hsubV : boxOpen x r ≤ V := hsub
        have hB : boxOpen x r ≤ U := hsubV.trans (leOfHom i₁)
        have hdu : F1d.hom.app (op (boxOpen x r)) (F1X0.obj.map (homOfLE hB).op u) =
            c • F1X1.obj.map (homOfLE (le_top : boxOpen x r ≤ ⊤)).op chCl.1.1 := by
          have h1 : F1d.hom.app (op (boxOpen x r)) (F1X0.obj.map (homOfLE hB).op u) =
              F1X1.obj.map (homOfLE hB).op (F1d.hom.app (op U) u) :=
            ConcreteCategory.congr_hom (F1d.hom.naturality (homOfLE hB).op) u
          have hmF : ∀ {A₁ A₂ A₃ : Opens X0} (j₁ : A₁ ⟶ A₂) (j₂ : A₂ ⟶ A₃)
              (t : F1X1.obj.obj (op A₃)),
              F1X1.obj.map j₁.op (F1X1.obj.map j₂.op t) =
                F1X1.obj.map (homOfLE ((leOfHom j₁).trans (leOfHom j₂))).op t :=
            fun j₁ j₂ t => (ConcreteCategory.congr_hom (F1X1.obj.map_comp j₂.op j₁.op) t).symm
          exact h1.trans ((hmF (homOfLE hsubV) i₁ _).symm.trans
            ((congrArg (F1X1.obj.map (homOfLE hsubV).op) hfeq).trans
              ((hmF (homOfLE hsubV) i₁ _).trans
                ((hmF (homOfLE hB) (homOfLE (le_top : U ≤ ⊤)) _).trans
                  ((F1X1.obj.map (homOfLE (le_top : boxOpen x r ≤ ⊤)).op).hom.map_smul c _)))))
        have hcl0 : c • F1X1ToH1 (boxOpen x r)
            (F1X1.obj.map (homOfLE (le_top : boxOpen x r ≤ ⊤)).op chCl.1.1) = 0 := by
          rw [← map_smul]
          exact (F1X1ToH1_eq_zero_iff (boxOpen x r) _).mpr ⟨_, hdu⟩
        exact (smul_eq_zero.mp hcl0).resolve_right (hres_ne r hr)
      have hsec0 : secC 0 = 0 := by
        let f1 := (cZ.inv.hom.app (op ((Opens.map iZ).obj ⊤))).hom
        let f2 := (TopCat.Presheaf.germ (clPush ZSet).obj ⊤ x trivial).hom
        have hz1 : lcCt ((Opens.map iZ).obj ⊤) (0 : cOne) = 0 := rfl
        exact (congrArg f2 ((congrArg f1 hz1).trans f1.map_zero)).trans f2.map_zero
      exact sub_eq_zero.mp (hc.symm.trans (hc0 ▸ hsec0))
    have hepi : Epi ((stalkAt x).map clZToCok) := by
      rw [ModuleCat.epi_iff_surjective]; intro g
      obtain ⟨g₁, rfl⟩ := (ModuleCat.epi_iff_surjective ((stalkAt x).map (cokernel.π F1d))).mp
        (cokerF1d_epi_stalk x) g
      obtain ⟨U, hxU, z, rfl⟩ := TopCat.Presheaf.exists_germ_eq F1X1.obj g₁
      obtain ⟨r, hr, hsub⟩ := box_sub U.2 hxU
      have hsubU : boxOpen x r ≤ U := hsub
      have hxB : x ∈ boxOpen x r := mem_box x hr
      have := JW_box_Z_isIso hxZ hr
      rcases JW_top_oneDim with ⟨e1⟩
      let eB : (resC JW (preimOpen WOpen (boxOpen x r))).homology 1 ≅ cOne :=
        (asIso (HomologicalComplex.homologyMap
          (rcMap JW (le_top : preimOpen WOpen (boxOpen x r) ≤ ⊤)) 1)).symm ≪≫ e1
      let v0 := F1X1ToH1 (boxOpen x r)
        (F1X1.obj.map (homOfLE (le_top : boxOpen x r ≤ ⊤)).op chCl.1.1)
      let vz := F1X1ToH1 (boxOpen x r) (F1X1.obj.map (homOfLE hsubU).op z)
      have hv0 : eB.hom v0 ≠ 0 := fun h => hres_ne r hr
        ((ModuleCat.mono_iff_injective eB.hom).mp inferInstance (h.trans (map_zero _).symm))
      let c : ℂ := eB.hom vz * (eB.hom v0)⁻¹
      have hdiff : vz - c • v0 = 0 := by
        apply (ModuleCat.mono_iff_injective eB.hom).mp inferInstance
        rw [map_sub, map_smul, map_zero]
        change eB.hom vz - (eB.hom vz * (eB.hom v0)⁻¹) * eB.hom v0 = 0
        rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one, sub_self]
      rw [← map_smul, ← map_sub] at hdiff
      obtain ⟨u, hu⟩ := (F1X1ToH1_eq_zero_iff (boxOpen x r) _).mp hdiff
      refine ⟨secC c, ?_⟩
      rw [hmap_sec]
      have hπeq : (cokernel.π F1d).hom.app (op (boxOpen x r))
          (F1X1.obj.map (homOfLE hsubU).op z) =
          c • (cokernel F1d).obj.map (homOfLE (le_top : boxOpen x r ≤ ⊤)).op s0Sec := by
        apply sub_eq_zero.mp
        have h1 : (cokernel.π F1d).hom.app (op (boxOpen x r))
            (F1X1.obj.map (homOfLE hsubU).op z -
              c • F1X1.obj.map (homOfLE (le_top : boxOpen x r ≤ ⊤)).op chCl.1.1) = 0 := by
          rw [← hu]
          exact ConcreteCategory.congr_hom
            (congrArg (fun t : F1X0 ⟶ cokernel F1d => t.hom.app (op (boxOpen x r)))
              (cokernel.condition F1d)) u
        rw [map_sub, map_smul] at h1
        have hn : (cokernel.π F1d).hom.app (op (boxOpen x r))
            (F1X1.obj.map (homOfLE (le_top : boxOpen x r ≤ ⊤)).op chCl.1.1) =
            (cokernel F1d).obj.map (homOfLE (le_top : boxOpen x r ≤ ⊤)).op s0Sec :=
          ConcreteCategory.congr_hom
            ((cokernel.π F1d).hom.naturality (homOfLE (le_top : boxOpen x r ≤ ⊤)).op)
            chCl.1.1
        rwa [hn] at h1
      have hR : (stalkAt x).map (cokernel.π F1d) (TopCat.Presheaf.germ F1X1.obj U x hxU z) =
          TopCat.Presheaf.germ (cokernel F1d).obj (boxOpen x r) x hxB
            ((cokernel.π F1d).hom.app (op (boxOpen x r)) (F1X1.obj.map (homOfLE hsubU).op z)) :=
        (congrArg ((stalkAt x).map (cokernel.π F1d))
          (TopCat.Presheaf.germ_res_apply F1X1.obj (homOfLE hsubU) x hxB z).symm).trans
          (ConcreteCategory.congr_hom
            (TopCat.Presheaf.stalkFunctor_map_germ (boxOpen x r) x hxB (cokernel.π F1d).hom) _)
      exact (hR.trans ((congrArg (TopCat.Presheaf.germ (cokernel F1d).obj (boxOpen x r) x hxB)
        hπeq).trans ((map_smul (TopCat.Presheaf.germ (cokernel F1d).obj (boxOpen x r) x hxB).hom
          c _).trans (congrArg (c • ·)
            (TopCat.Presheaf.germ_res_apply (cokernel F1d).obj
              (homOfLE (le_top : boxOpen x r ≤ ⊤)) x hxB s0Sec))))).symm
    exact @isIso_of_mono_of_epi CMod _ _ _ _ _ hmono hepi
noncomputable def biprodCokZeroIso {C : Type*} [Category* C] [Abelian C] {A B D Z : C}
    (f : A ⟶ B) (hZ : IsZero Z) : cokernel (biprod.map f (0 : D ⟶ Z)) ≅ cokernel f :=
  let dm : A ⊞ D ⟶ B ⊞ Z := biprod.map f 0
  { hom := cokernel.desc dm (biprod.fst ≫ cokernel.π f) (by
      apply biprod.hom_ext' <;> simp [dm, cokernel.condition f])
    inv := cokernel.desc f (biprod.inl ≫ cokernel.π dm) (by
      have h := congrArg (biprod.inl ≫ ·) (cokernel.condition dm)
      rw [comp_zero] at h
      exact (biprod.inl_map_assoc f (0 : D ⟶ Z) (cokernel.π dm)).symm.trans h)
    hom_inv_id := (cancel_epi (cokernel.π dm)).mp (by
      apply biprod.hom_ext'
      · simp only [dm, Category.assoc, cokernel.π_desc, cokernel.π_desc_assoc,
          biprod.inl_fst_assoc, Category.comp_id]
      · exact hZ.eq_of_src _ _)
    inv_hom_id := (cancel_epi (cokernel.π f)).mp (by
      simp only [dm, Category.assoc, cokernel.π_desc, cokernel.π_desc_assoc,
        biprod.inl_fst_assoc, Category.comp_id]) }
noncomputable def F_homology1_iso : F.homology 1 ≅ clPush ZSet := by
  have := closedPushZToCoker_isIso
  exact twoTermZ_homology1_iso _ _ (biprod.map F1d (0 : F0Obj ⟶ zeroSh X0)) ≪≫
    biprodCokZeroIso F1d (isZero_zeroSh _) ≪≫ (asIso clZToCok).symm
lemma closure_WSet : closure WSet = Set.univ := by
  ext z; refine ⟨fun _ => trivial, fun _ => Metric.mem_closure_iff.mpr fun ε hε => ?_⟩
  by_cases hz : z ∈ WSet
  · exact ⟨z, hz, by simpa using hε⟩
  · have hc0 : coord 0 z = 0 := ((z0_eq_zero_iff z).mp (Classical.not_not.mp hz)).1
    refine ⟨z + (ε / 2) • eVec 0,
      (mem_WSet_iff _).mpr (Or.inl (by simp [map_add, map_smul, coord_eVec, hc0, ne_of_gt hε])),
      ?_⟩
    rw [dist_eq_norm, show z - (z + (ε / 2) • eVec 0) = -((ε / 2) • eVec 0) by abel,
      norm_neg, norm_smul, norm_eVec, mul_one, Real.norm_of_nonneg (le_of_lt (half_pos hε))]
    linarith
lemma closure_ZSet_diff : closure (ZSet \ ptSet) = ZSet := by
  apply Set.Subset.antisymm (closure_minimal Set.sdiff_subset isClosed_ZSet)
  intro z hz
  rw [Metric.mem_closure_iff]; intro ε hε
  by_cases h0 : z = 0
  · subst h0
    let w : E2 := (ε / 2) • eVec 2
    have hwZ : w ∈ ZSet := (z0_eq_zero_iff w).mpr
      ⟨by simp [w, map_smul, coord_eVec], by simp [w, map_smul, coord_eVec]⟩
    have hw0 : w ∉ ptSet := fun (hw : w = 0) => by
      have : coord 2 w = 0 := by rw [hw, map_zero]
      simp [w, map_smul, coord_eVec, ne_of_gt hε] at this
    refine ⟨w, ⟨hwZ, hw0⟩, ?_⟩
    rw [dist_zero_left, norm_smul, norm_eVec, mul_one,
      Real.norm_of_nonneg (le_of_lt (half_pos hε))]; linarith
  · exact ⟨z, ⟨hz, h0⟩, by simpa using hε⟩
lemma analytic_clm (L : E2 →L[ℂ] ℂ) :
    MDifferentiableOn (modelWithCornersSelf ℂ E2) (modelWithCornersSelf ℂ ℂ) L Set.univ :=
  fun _ _ => ⟨L.continuous.continuousWithinAt, L.differentiableAt.differentiableWithinAt⟩
lemma analytic_univ : IsClosedAnalyticSubset 2 X0 Set.univ :=
  ⟨isClosed_univ, fun x => ⟨Set.univ, 0, Fin.elim0, isOpen_univ, trivial,
    fun j => Fin.elim0 j, by ext y; simp⟩⟩
lemma analytic_empty : IsClosedAnalyticSubset 2 X0 ∅ :=
  ⟨isClosed_empty, fun x => ⟨Set.univ, 1, fun _ _ => (1 : ℂ), isOpen_univ, trivial,
    fun _ _ _ => ⟨continuous_const.continuousWithinAt,
      (differentiableAt_const (1 : ℂ)).differentiableWithinAt⟩,
    by ext y; simp⟩⟩
lemma analytic_ZSet : IsClosedAnalyticSubset 2 X0 ZSet :=
  ⟨isClosed_ZSet, fun _ => ⟨Set.univ, 1, fun _ => EuclideanSpace.proj (0 : Fin 2),
    isOpen_univ, trivial, fun _ => analytic_clm _, by ext y; simp [ZSet]⟩⟩
lemma analytic_ptSet : IsClosedAnalyticSubset 2 X0 ptSet :=
  ⟨isClosed_ptSet, fun _ => ⟨Set.univ, 2, fun j => EuclideanSpace.proj j,
    isOpen_univ, trivial, fun j => analytic_clm _, by
      ext y; simp only [Set.inter_univ, ptSet, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨trivial, fun j => by subst h; rfl⟩,
        fun ⟨_, h⟩ => by ext j; exact h j⟩⟩⟩
def strat (i : Fin 3) : Set X0 :=
  match i with
  | ⟨0, _⟩ => WSet
  | ⟨1, _⟩ => ZSet \ ptSet
  | ⟨2, _⟩ => ptSet
lemma strat_isAnalytic : IsComplexAnalyticStratification 2 X0 strat := by
  refine ⟨?_, ?_, locallyFinite_of_finite strat, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]; intro z hzi hzj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hzi hzj.1
    · exact hzi (by rw [show z = 0 from hzj]; rfl)
    · exact hzj hzi.1
    · exact hij rfl
    · exact hzi.2 hzj
    · exact hzj (by rw [show z = 0 from hzi]; rfl)
    · exact hzj.2 hzi
    · exact hij rfl
  · ext z; refine ⟨fun _ => trivial, fun _ => Set.mem_iUnion.mpr ?_⟩
    by_cases hz : z ∈ WSet
    · exact ⟨0, hz⟩
    · by_cases h0 : z ∈ ptSet
      · exact ⟨2, h0⟩
      · exact ⟨1, Classical.not_not.mp hz, h0⟩
  · intro i j ⟨z, hzi, hzj⟩
    fin_cases j
    · change strat i ⊆ closure WSet; rw [closure_WSet]; exact Set.subset_univ _
    · have hzj' : z ∈ ZSet := by
        change z ∈ closure (ZSet \ ptSet) at hzj; rwa [closure_ZSet_diff] at hzj
      change strat i ⊆ closure (ZSet \ ptSet); rw [closure_ZSet_diff]
      fin_cases i
      · exact False.elim (hzi hzj')
      · exact Set.sdiff_subset
      · intro y (hy : y = 0); subst hy; rfl
    · have hzj' : z ∈ ptSet := by
        change z ∈ closure ptSet at hzj; rwa [isClosed_ptSet.closure_eq] at hzj
      change strat i ⊆ closure ptSet; rw [isClosed_ptSet.closure_eq]
      have hzj := hzj'
      fin_cases i
      · exact False.elim (hzi (by rw [show z = 0 from hzj]; rfl))
      · exact False.elim (hzi.2 hzj)
      · exact le_rfl
  · intro i; fin_cases i
    · change IsLocallyClosed WSet ∧ IsClosedAnalyticSubset 2 X0 (closure WSet) ∧
        IsClosedAnalyticSubset 2 X0 (closure WSet \ WSet)
      rw [closure_WSet, show Set.univ \ WSet = ZSet from by
        ext z; exact ⟨fun ⟨_, h⟩ => Classical.not_not.mp h, fun h => ⟨trivial, fun hw => hw h⟩⟩]
      exact ⟨isOpen_WSet.isLocallyClosed, analytic_univ, analytic_ZSet⟩
    · change IsLocallyClosed (ZSet \ ptSet) ∧ IsClosedAnalyticSubset 2 X0 (closure (ZSet \ ptSet)) ∧
        IsClosedAnalyticSubset 2 X0 (closure (ZSet \ ptSet) \ (ZSet \ ptSet))
      rw [closure_ZSet_diff, show ZSet \ (ZSet \ ptSet) = ptSet from by
        ext z; constructor
        · rintro ⟨hz, h⟩; by_contra h0; exact h ⟨hz, h0⟩
        · intro (h : z = 0); subst h; exact ⟨rfl, fun h => h.2 rfl⟩]
      exact ⟨isClosed_ZSet.isLocallyClosed.inter isOpen_compl_singleton.isLocallyClosed,
        analytic_ZSet, analytic_ptSet⟩
    · change IsLocallyClosed ptSet ∧ IsClosedAnalyticSubset 2 X0 (closure ptSet) ∧
        IsClosedAnalyticSubset 2 X0 (closure ptSet \ ptSet)
      rw [isClosed_ptSet.closure_eq, Set.sdiff_self]
      exact ⟨isClosed_ptSet.isLocallyClosed, analytic_ptSet, analytic_empty⟩
noncomputable def constRankIso (Y : TopCat.{0}) (d : ℕ) :
    constantCSheaf Y (ModuleCat.of ℂ (Fin d → ℂ)) ≅
      lcSh Y (ModuleCat.of ℂ (Fin d → ℂ)) :=
  cIsoLC Y (ModuleCat.of ℂ (Fin d → ℂ))
lemma lcFinDim_of_isZero {G : CSheaf X0} (hG : IsZero G) (T : Set X0) :
    IsLocallyConstantFiniteDimOn G T := fun t => by
  refine ⟨⊤, 0, trivial, ⟨?_⟩⟩
  let V : TopCat.{0} := TopCat.of ((⊤ : Opens (TopCat.of T)) : Set (TopCat.of T))
  have hzL : IsZero (restrictCSheaf (restrictCSheaf G T) (⊤ : Opens (TopCat.of T))) := by
    have pbz : ∀ {Y₁ Y₂ : TopCat.{0}} (f : Y₁ ⟶ Y₂) (H : CSheaf Y₂),
        IsZero H → IsZero ((TopCat.Sheaf.pullback CMod f).obj H) := fun f H hH =>
      (IsZero.iff_id_eq_zero _).mpr <|
        ((TopCat.Sheaf.pullback CMod f).map_id _).symm.trans <|
          (congrArg _ (hH.eq_of_src (𝟙 _) 0)).trans ((TopCat.Sheaf.pullback CMod f).map_zero _ _)
    exact pbz _ _ (pbz _ _ hG)
  have hzR : IsZero (constantCSheaf V (ModuleCat.of ℂ (Fin 0 → ℂ))) := by
    refine IsZero.of_iso ?_ (constRankIso V 0)
    rw [IsZero.iff_id_eq_zero]
    exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
      ModuleCat.hom_ext (LinearMap.ext fun g =>
        LocallyConstant.ext fun _ => funext fun i => Fin.elim0 i)))
  exact { hom := 0, inv := 0, hom_inv_id := hzL.eq_of_src _ _, inv_hom_id := hzR.eq_of_src _ _ }
lemma lcFinDim_of_restrict_iso {G : CSheaf X0} {T : Set X0}
    (h : Nonempty (restrictCSheaf G T ≅ constC (TopCat.of T))) :
    IsLocallyConstantFiniteDimOn G T := fun t => by
  rcases h with ⟨e⟩
  let VSet : Set (TopCat.of T) := ((⊤ : Opens (TopCat.of T)) : Set (TopCat.of T))
  let incV : TopCat.of VSet ⟶ TopCat.of T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let e1 : restrictCSheaf (restrictCSheaf G T) VSet ≅ constC (TopCat.of VSet) :=
    (TopCat.Sheaf.pullback CMod incV).mapIso e ≪≫ pbCIso incV
  let lin : cOne ≃ₗ[ℂ] ModuleCat.of ℂ (Fin 1 → ℂ) :=
    { toFun := fun c _ => c
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => by fin_cases i; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨⊤, 1, trivial, ⟨e1 ≪≫
    (constantSheaf (Opens.grothendieckTopology (TopCat.of VSet)) CMod).mapIso
      lin.toModuleIso⟩⟩
lemma lcFinDim_of_restrict_two {G : CSheaf X0} {T : Set X0}
    (h : Nonempty (restrictCSheaf G T ≅ constC (TopCat.of T) ⊞ constC (TopCat.of T))) :
    IsLocallyConstantFiniteDimOn G T := fun t => by
  rcases h with ⟨e⟩
  let VSet : Set (TopCat.of T) := ((⊤ : Opens (TopCat.of T)) : Set (TopCat.of T))
  let incV : TopCat.of VSet ⟶ TopCat.of T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let Pb : CSheaf (TopCat.of T) ⥤ CSheaf (TopCat.of VSet) := TopCat.Sheaf.pullback CMod incV
  have := pullback_additive incV
  have : PreservesBinaryBiproducts Pb := preservesBinaryBiproducts_of_preservesBinaryProducts Pb
  let e1 : restrictCSheaf (restrictCSheaf G T) VSet ≅
      lcSh (TopCat.of VSet) cOne ⊞ lcSh (TopCat.of VSet) cOne :=
    Pb.mapIso e ≪≫ Pb.mapBiprod _ _ ≪≫
      biprod.mapIso (pbCIso incV ≪≫ cIsoLC _ cOne)
        (pbCIso incV ≪≫ cIsoLC _ cOne)
  let L1 := lcSh (TopCat.of VSet) cOne
  let L2 := lcSh (TopCat.of VSet) (ModuleCat.of ℂ (Fin 2 → ℂ))
  let pr0 : L2 ⟶ L1 := ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom
        { toFun := fun g => ⟨fun x => g x 0, g.isLocallyConstant.comp (fun f => f 0)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  let pr1 : L2 ⟶ L1 := ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom
        { toFun := fun g => ⟨fun x => g x 1, g.isLocallyConstant.comp (fun f => f 1)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  let in0 : L1 ⟶ L2 := ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom
        { toFun := fun g => ⟨fun x i => if i = 0 then g x else 0,
            g.isLocallyConstant.comp (fun c (i : Fin 2) => if i = 0 then c else 0)⟩
          map_add' := fun _ _ => LocallyConstant.ext fun _ => funext fun i => by
            fin_cases i <;> simp
          map_smul' := fun _ _ => LocallyConstant.ext fun _ => funext fun i => by
            fin_cases i <;> simp }
      naturality := fun _ _ _ => rfl }
  let in1 : L1 ⟶ L2 := ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom
        { toFun := fun g => ⟨fun x i => if i = 1 then g x else 0,
            g.isLocallyConstant.comp (fun c (i : Fin 2) => if i = 1 then c else 0)⟩
          map_add' := fun _ _ => LocallyConstant.ext fun _ => funext fun i => by
            fin_cases i <;> simp
          map_smul' := fun _ _ => LocallyConstant.ext fun _ => funext fun i => by
            fin_cases i <;> simp }
      naturality := fun _ _ _ => rfl }
  let eB : L1 ⊞ L1 ≅ L2 :=
    { hom := biprod.desc in0 in1
      inv := biprod.lift pr0 pr1
      hom_inv_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp only [Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
            biprod.lift_fst, biprod.lift_snd, Category.id_comp, biprod.inl_fst,
            biprod.inl_snd, biprod.inr_fst, biprod.inr_snd] <;>
          exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
            ModuleCat.hom_ext (LinearMap.ext fun _ => LocallyConstant.ext fun _ => rfl)))
      inv_hom_id := by
        rw [biprod.lift_desc]
        exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U =>
          ModuleCat.hom_ext (LinearMap.ext
            fun (g : LocallyConstant U.unop (ModuleCat.of ℂ (Fin 2 → ℂ))) =>
              LocallyConstant.ext fun x => funext fun i => by
                change (if i = 0 then g x 0 else 0) + (if i = 1 then g x 1 else 0) = g x i
                fin_cases i <;> simp))) }
  exact ⟨⊤, 2, trivial, ⟨e1 ≪≫ eB ≪≫ (constRankIso (TopCat.of VSet) 2).symm⟩⟩
lemma restrict_closedPush_isZero {S T : Set X0} (hS : IsClosed S) (hdisj : Disjoint T S) :
    IsZero (restrictCSheaf (clPush S) T) := by
  have hst : ∀ t : TopCat.of T, IsZero ((stalkAt t).obj (restrictCSheaf (clPush S) T)) := by
    intro t
    refine IsZero.of_iso ?_ ((pullbackStalkNatIso
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) t).app (clPush S))
    exact stalk_zero_of_sec_zero (clPush S) t.1 fun U htU s =>
      ⟨U ⊓ ⟨Sᶜ, hS.isOpen_compl⟩, inf_le_left, ⟨htU, Set.disjoint_left.mp hdisj t.2⟩,
        ConcreteCategory.congr_hom
          ((closedPush_sections_isZero S (U ⊓ ⟨Sᶜ, hS.isOpen_compl⟩)
            (fun _ hy h => h.2 hy)).eq_of_src (𝟙 _) 0) _⟩
  rw [IsZero.iff_id_eq_zero]
  exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun s =>
      TopCat.Presheaf.section_ext (restrictCSheaf (clPush S) T) U.unop _ _ fun t _ =>
        eq_isZ (hst t) _ _)))
noncomputable def restrict_closedPush_iso {S T : Set X0} (hS : IsClosed S) (hsub : T ⊆ S)
    (hbasis : ∀ x : S, ∀ W : Opens X0, x.1 ∈ W →
      ∃ W' : Opens X0, W' ≤ W ∧ x.1 ∈ W' ∧
        _root_.IsPreconnected ((Subtype.val ⁻¹' (W' : Set X0)) : Set S)) :
    restrictCSheaf (clPush S) T ≅ constC (TopCat.of T) := by
  let iT : TopCat.of T ⟶ X0 := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let φ : constC (TopCat.of T) ⟶ restrictCSheaf (clPush S) T :=
    (pbCIso iT).inv ≫ (TopCat.Sheaf.pullback CMod iT).map (toClPush S)
  have : IsIso φ := by
    apply isIso_of_stalk_isIso; intro t
    have hse := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp
      (closedOpen_shortExact S hS hbasis).exact t.1
    have hepi : Epi ((stalkAt t.1).map (toClPush S)) := by
      have := (closedOpen_shortExact S hS hbasis).epi_g
      have : PreservesFiniteColimits (stalkAt t.1) := inferInstance
      exact inferInstance
    have hz1 : IsZero ((stalkAt t.1).obj (freeOpen ⟨Sᶜ, hS.isOpen_compl⟩)) :=
      freeOpenStalk_isZero_of_notMem _ fun h => h (hsub t.2)
    have hmono : Mono ((stalkAt t.1).map (toClPush S)) :=
      hse.mono_g (hz1.eq_of_src _ 0)
    have hiso_g : IsIso ((stalkAt t.1).map (toClPush S)) :=
      @isIso_of_mono_of_epi CMod _ _ _ _ _ hmono hepi
    let pbIso := pullbackStalkNatIso iT t
    have hnat := pbIso.hom.naturality (toClPush S)
    have hiso_pb : IsIso ((stalkAt t).map ((TopCat.Sheaf.pullback CMod iT).map
        (toClPush S))) := by
      have hri : IsIso (pbIso.hom.app (constC X0) ≫ (stalkAt t.1).map (toClPush S)) :=
        @IsIso.comp_isIso CMod _ _ _ _ _ _ inferInstance hiso_g
      have hli : IsIso ((stalkAt t).map ((TopCat.Sheaf.pullback CMod iT).map
          (toClPush S)) ≫ pbIso.hom.app (clPush S)) := hnat.symm ▸ hri
      exact @IsIso.of_isIso_comp_right CMod _ _ _ _ _ (pbIso.hom.app (clPush S))
        inferInstance hli
    change IsIso ((stalkAt t).map ((pbCIso iT).inv ≫
      (TopCat.Sheaf.pullback CMod iT).map (toClPush S)))
    rw [(stalkAt t).map_comp]
    exact @IsIso.comp_isIso CMod _ _ _ _ _ _ inferInstance hiso_pb
  exact (asIso φ).symm
lemma ptSet_basis : ∀ x : ptSet, ∀ W : Opens X0, x.1 ∈ W →
    ∃ W' : Opens X0, W' ≤ W ∧ x.1 ∈ W' ∧
      _root_.IsPreconnected ((Subtype.val ⁻¹' (W' : Set X0)) : Set ptSet) :=
  fun _ W hxW => ⟨W, le_rfl, hxW,
    (show Set.Subsingleton ((Subtype.val ⁻¹' (W : Set X0)) : Set ptSet) from
      fun a _ b _ => Subtype.ext (a.2.trans b.2.symm)).isPreconnected⟩
lemma ZSet_basis : ∀ x : ZSet, ∀ W : Opens X0, x.1 ∈ W →
    ∃ W' : Opens X0, W' ≤ W ∧ x.1 ∈ W' ∧
      _root_.IsPreconnected ((Subtype.val ⁻¹' (W' : Set X0)) : Set ZSet) :=
  fun x W hxW => by
    obtain ⟨r, hr, hsub⟩ := box_sub W.2 hxW
    exact ⟨boxOpen x.1 r, hsub, mem_box x.1 hr, isPreconnected_ZSet_inter_box x r⟩
lemma F_constructible : HasConstructibleCohomology 2 F := by
  refine ⟨Fin 3, strat, strat_isAnalytic, fun k i => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    let iT : TopCat.of (strat i) ⟶ X0 := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let Pb : CSheaf X0 ⥤ CSheaf (TopCat.of (strat i)) := TopCat.Sheaf.pullback CMod iT
    have := pullback_additive iT
    have : PreservesBinaryBiproducts Pb := preservesBinaryBiproducts_of_preservesBinaryProducts Pb
    let e0 : restrictCSheaf (F.homology 0) (strat i) ≅
        constC (TopCat.of (strat i)) ⊞ restrictCSheaf F0Obj (strat i) :=
      Pb.mapIso F_homology0_iso ≪≫ Pb.mapBiprod _ _ ≪≫
        biprod.mapIso (pbCIso iT) (Iso.refl _)
    have biprod_zero_r : ∀ {A B : CSheaf (TopCat.of (strat i))}, IsZero B → (A ⊞ B ≅ A) :=
      fun hB =>
        { hom := biprod.fst
          inv := biprod.inl
          hom_inv_id := by
            apply biprod.hom_ext'
            · simp
            · exact hB.eq_of_src _ _
          inv_hom_id := biprod.inl_fst }
    fin_cases i
    · exact lcFinDim_of_restrict_iso ⟨e0 ≪≫ biprod_zero_r
        (restrict_closedPush_isZero isClosed_ptSet
          (Set.disjoint_left.mpr fun z hz (h0 : z = 0) => hz (by subst h0; rfl)))⟩
    · exact lcFinDim_of_restrict_iso ⟨e0 ≪≫ biprod_zero_r
        (restrict_closedPush_isZero isClosed_ptSet
          (Set.disjoint_left.mpr fun _ hz h0 => hz.2 h0))⟩
    · exact lcFinDim_of_restrict_two ⟨e0 ≪≫
        biprod.mapIso (Iso.refl _) (restrict_closedPush_iso isClosed_ptSet le_rfl ptSet_basis)⟩
  · by_cases hk1 : k = 1
    · subst hk1
      let iT : TopCat.of (strat i) ⟶ X0 := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      let e1 : restrictCSheaf (F.homology 1) (strat i) ≅
          restrictCSheaf (clPush ZSet) (strat i) :=
        (TopCat.Sheaf.pullback CMod iT).mapIso F_homology1_iso
      fin_cases i
      · refine fun t => ?_
        have hz : IsZero (restrictCSheaf (F.homology 1) (strat 0)) :=
          IsZero.of_iso
            (restrict_closedPush_isZero isClosed_ZSet
              (Set.disjoint_left.mpr fun _ hw hz => hw hz)) e1
        let VSet : Set (TopCat.of (strat 0)) :=
          ((⊤ : Opens (TopCat.of (strat 0))) : Set (TopCat.of (strat 0)))
        let V : TopCat.{0} := TopCat.of VSet
        let incV : V ⟶ TopCat.of (strat 0) := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
        have hzL : IsZero (restrictCSheaf (restrictCSheaf (F.homology 1) (strat 0)) VSet) :=
          (IsZero.iff_id_eq_zero _).mpr
            (((TopCat.Sheaf.pullback CMod incV).map_id _).symm.trans
              ((congrArg _ (hz.eq_of_src (𝟙 _) 0)).trans
                ((TopCat.Sheaf.pullback CMod incV).map_zero _ _)))
        have hzR : IsZero (constantCSheaf V (ModuleCat.of ℂ (Fin 0 → ℂ))) :=
          IsZero.of_iso ((IsZero.iff_id_eq_zero _).mpr (ObjectProperty.hom_ext _
            (NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ =>
              LocallyConstant.ext fun _ => funext fun j => Fin.elim0 j))))) (constRankIso V 0)
        exact ⟨⊤, 0, trivial, isZero_iso hzL hzR⟩
      · exact lcFinDim_of_restrict_iso
          ⟨e1 ≪≫ restrict_closedPush_iso isClosed_ZSet Set.sdiff_subset ZSet_basis⟩
      · exact lcFinDim_of_restrict_iso
          ⟨e1 ≪≫ restrict_closedPush_iso isClosed_ZSet
            (fun z (hz : z = 0) => by subst hz; rfl) ZSet_basis⟩
    · exact lcFinDim_of_isZero (twoTermZ_homology_other _ _ _ hk0 hk1) (strat i)
lemma d_eqToHom_eq {C : Type*} [Category* C] [Preadditive C] (K : CochainComplex C ℤ)
    {a a' b b' : ℤ} (ha : a = a') (hb : b = b') :
    K.d a b = eqToHom (congrArg K.X ha) ≫ K.d a' b' ≫ eqToHom (congrArg K.X hb.symm) := by
  subst ha; subst hb; rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
noncomputable def abShift4XIso {C : Type*} [Category* C] [Abelian C]
    (L : CochainComplex C ℕ) (q : ℕ) :
    ((L.extend ComplexShape.embeddingUpNat)⟦(2 : ℤ) * (2 : ℤ)⟧).X ((q : ℤ) - 4) ≅ L.X q :=
  CochainComplex.shiftFunctorObjXIso (L.extend ComplexShape.embeddingUpNat)
      ((2 : ℤ) * (2 : ℤ)) ((q : ℤ) - 4) (q : ℤ) (by omega) ≪≫
    L.extendXIso ComplexShape.embeddingUpNat rfl
lemma abShift4_d {C : Type*} [Category* C] [Abelian C] (L : CochainComplex C ℕ)
    (q : ℕ) {m m' : ℤ} (hm : m = (q : ℤ) - 4) (hm' : m' = ((q + 1 : ℕ) : ℤ) - 4) :
    let K := (L.extend ComplexShape.embeddingUpNat)⟦(2 : ℤ) * (2 : ℤ)⟧
    K.d m m' = eqToHom (congrArg K.X hm) ≫ (abShift4XIso L q).hom ≫ L.d q (q + 1) ≫
      (abShift4XIso L (q + 1)).inv ≫ eqToHom (congrArg K.X hm'.symm) := by
  subst hm; subst hm'; intro K
  let E : CochainComplex C ℤ := L.extend ComplexShape.embeddingUpNat
  have h1 : K.d ((q : ℤ) - 4) (((q + 1 : ℕ) : ℤ) - 4) =
      E.d ((q : ℤ) - 4 + (2 : ℤ) * (2 : ℤ)) (((q + 1 : ℕ) : ℤ) - 4 + (2 : ℤ) * (2 : ℤ)) :=
    one_smul ℤ _
  rw [h1, d_eqToHom_eq E (show (q : ℤ) - 4 + (2 : ℤ) * (2 : ℤ) = (q : ℤ) by omega)
        (show ((q + 1 : ℕ) : ℤ) - 4 + (2 : ℤ) * (2 : ℤ) = ((q + 1 : ℕ) : ℤ) by omega),
      L.extend_d_eq ComplexShape.embeddingUpNat (rfl : (q : ℤ) = q)
        (rfl : ((q + 1 : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ))]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
  exact (Category.assoc _ (L.extendXIso ComplexShape.embeddingUpNat rfl).hom _).symm
lemma abShift4_neg {C : Type*} [Category* C] [Abelian C] (L : CochainComplex C ℕ)
    {m : ℤ} (hm : m < -4) :
    IsZero (((L.extend ComplexShape.embeddingUpNat)⟦(2 : ℤ) * (2 : ℤ)⟧).X m) :=
  L.isZero_extend_X ComplexShape.embeddingUpNat (m + (2 : ℤ) * (2 : ℤ))
    fun i (hi : (i : ℤ) = _) => by omega
noncomputable def I0 : InjectiveResolution (constC X0) := stdRes X0
noncomputable abbrev K0 : CochainComplex (CSheaf X0) ℤ := dualizingComplex 2 I0
noncomputable def K0XIso (q : ℕ) : K0.X ((q : ℤ) - 4) ≅ I0.cocomplex.X q :=
  abShift4XIso I0.cocomplex q
lemma or_zero (U : Opens X0) (A B : CSheaf X0) :
    (openRes U).map (0 : A ⟶ B) = 0 := by have := or_add U; exact (openRes U).map_zero A B
lemma epi_of_comp_iso {C : Type*} [Category C] {X Y Z : C} (f : X ⟶ Y) (e : Y ≅ Z)
    (h : Epi (f ≫ e.hom)) : Epi f := by
  have := h; rw [show f = (f ≫ e.hom) ≫ e.inv by simp]; exact epi_comp (f ≫ e.hom) e.inv
lemma K0_d_eq (q : ℕ) {m m' : ℤ} (hm : m = (q : ℤ) - 4) (hm' : m' = ((q + 1 : ℕ) : ℤ) - 4) :
    K0.d m m' = eqToHom (congrArg K0.X hm) ≫ (K0XIso q).hom ≫ I0.cocomplex.d q (q + 1) ≫
      (K0XIso (q + 1)).inv ≫ eqToHom (congrArg K0.X hm'.symm) :=
  abShift4_d I0.cocomplex q hm hm'
lemma K0_neg_isZero {m : ℤ} (hm : m < -4) : IsZero (K0.X m) :=
  abShift4_neg I0.cocomplex hm
noncomputable def K0ResIso (U : Opens X0) (q : ℕ) :
    (openRes U).obj (K0.X ((q : ℤ) - 4)) ≅ (resIR I0 U).cocomplex.X q :=
  (openRes U).mapIso (K0XIso q)
lemma K0Res_d (U : Opens X0) (q : ℕ) {m m' : ℤ}
    (hm : m = (q : ℤ) - 4) (hm' : m' = ((q + 1 : ℕ) : ℤ) - 4) :
    (openRes U).map (K0.d m m') =
      eqToHom (congrArg ((openRes U).obj ∘ K0.X) hm) ≫ (K0ResIso U q).hom ≫
        (resIR I0 U).cocomplex.d q (q + 1) ≫ (K0ResIso U (q + 1)).inv ≫
        eqToHom (congrArg ((openRes U).obj ∘ K0.X) hm'.symm) := by
  subst hm; subst hm'
  have hd := K0_d_eq q rfl rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hd ⊢
  rw [hd, Functor.map_comp, Functor.map_comp]; rfl
noncomputable def dpMod (A B : CSheaf X0) (U : Opens X0) (m : ℤ) : CMod :=
  ModuleCat.of ℂ (((openRes U).obj A ⟶ (openRes U).obj (K0.X m)) ×
    ((openRes U).obj B ⟶ (openRes U).obj (K0.X (1 + m))))
noncomputable def dpD (A B : CSheaf X0) (d : A ⟶ B) (U : Opens X0) (m : ℤ) :
    dpMod A B U m ⟶ dpMod A B U (m + 1) :=
  let e1 : K0.X (1 + m) ⟶ K0.X (m + 1) := eqToHom (congrArg K0.X (add_comm 1 m))
  ModuleCat.ofHom
    { toFun := fun p =>
        (p.1 ≫ (openRes U).map (K0.d m (m + 1)) -
          (m.negOnePow : ℤ) • ((openRes U).map d ≫ p.2 ≫ (openRes U).map e1),
         p.2 ≫ (openRes U).map (K0.d (1 + m) (1 + (m + 1))))
      map_add' := fun a b => Prod.ext
        (by dsimp
            rw [Preadditive.add_comp, Preadditive.add_comp, Preadditive.comp_add, zsmul_add]
            abel)
        (Preadditive.add_comp _ _ _ a.2 b.2 _)
      map_smul' := fun c a => Prod.ext
        (by change (c • a.1) ≫ _ - (m.negOnePow : ℤ) • (_ ≫ (c • a.2) ≫ _) =
              c • (a.1 ≫ _ - (m.negOnePow : ℤ) • (_ ≫ a.2 ≫ _))
            rw [Linear.smul_comp, Linear.smul_comp, Linear.comp_smul,
              smul_comm (m.negOnePow : ℤ) c, ← smul_sub])
        (Linear.smul_comp _ _ _ c a.2 _) }
noncomputable def rHom {G₁ G₂ : CSheaf X0} {U V : Opens X0} (h : U ≤ V) :
    ((openRes V).obj G₁ ⟶ (openRes V).obj G₂) →ₗ[ℂ]
      ((openRes U).obj G₁ ⟶ (openRes U).obj G₂) :=
  (ihEquiv G₁ G₂ U).toLinearMap.comp
    ((ModuleCat.Hom.hom ((internalCSheafHom G₁ G₂).obj.map (homOfLE h).op)).comp
      (ihEquiv G₁ G₂ V).symm.toLinearMap)
noncomputable def dpRes (A B : CSheaf X0) {U V : Opens X0} (h : U ≤ V) (m : ℤ) :
    dpMod A B V m ⟶ dpMod A B U m :=
  ModuleCat.ofHom
    { toFun := fun p => (rHom h p.1, rHom h p.2)
      map_add' := fun a b => Prod.ext (map_add (rHom h) a.1 b.1) (map_add (rHom h) a.2 b.2)
      map_smul' := fun c a => Prod.ext (map_smul (rHom h) c a.1) (map_smul (rHom h) c a.2) }
lemma rHom_comp {G₁ G₂ G₃ : CSheaf X0} {U V : Opens X0} (h : U ≤ V)
    (φ : (openRes V).obj G₁ ⟶ (openRes V).obj G₂)
    (ψ : (openRes V).obj G₂ ⟶ (openRes V).obj G₃) :
    rHom h (φ ≫ ψ) = rHom h φ ≫ rHom h ψ := by
  let FU := (U.sheafEquivOver (A := CMod)).functor
  let FV := (V.sheafEquivOver (A := CMod)).functor
  let φ' : FV.obj (G₁.over V) ⟶ FV.obj (G₂.over V) := φ
  let ψ' : FV.obj (G₂.over V) ⟶ FV.obj (G₃.over V) := ψ
  have hcomp : FV.preimage (φ' ≫ ψ') = FV.preimage φ' ≫ FV.preimage ψ' := FV.preimage_comp φ' ψ'
  let α : G₁.over V ⟶ G₂.over V := FV.preimage φ'
  let β : G₂.over V ⟶ G₃.over V := FV.preimage ψ'
  let wα : G₁.over U ⟶ G₂.over U :=
    ObjectProperty.homMk (Functor.whiskerLeft (Over.map (homOfLE h)).op α.hom)
  let wβ : G₂.over U ⟶ G₃.over U :=
    ObjectProperty.homMk (Functor.whiskerLeft (Over.map (homOfLE h)).op β.hom)
  have hw : (ObjectProperty.homMk
      (Functor.whiskerLeft (Over.map (homOfLE h)).op (α ≫ β).hom) : G₁.over U ⟶ G₃.over U) =
      wα ≫ wβ := rfl
  change FU.map (ObjectProperty.homMk
    (Functor.whiskerLeft (Over.map (homOfLE h)).op (FV.preimage (φ' ≫ ψ')).hom) :
    G₁.over U ⟶ G₃.over U) = _
  rw [hcomp, hw]
  exact FU.map_comp _ _
lemma rHom_map {G₁ G₂ : CSheaf X0} {U V : Opens X0} (h : U ≤ V) (η : G₁ ⟶ G₂) :
    rHom h ((openRes V).map η) = (openRes U).map η := by
  let FU := (U.sheafEquivOver (A := CMod)).functor
  let FV := (V.sheafEquivOver (A := CMod)).functor
  let αV : G₁.over V ⟶ G₂.over V :=
    ObjectProperty.homMk (Functor.whiskerLeft (Over.forget V).op η.hom)
  let αU : G₁.over U ⟶ G₂.over U :=
    ObjectProperty.homMk (Functor.whiskerLeft (Over.forget U).op η.hom)
  let ηV : FV.obj (G₁.over V) ⟶ FV.obj (G₂.over V) := (openRes V).map η
  have hV : FV.preimage ηV = αV :=
    FV.map_injective ((FV.map_preimage ηV).trans
      (by apply ObjectProperty.hom_ext; apply NatTrans.ext; funext _; rfl))
  have hU : FU.map αU = (openRes U).map η := by
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext _; rfl
  have hw : (ObjectProperty.homMk
      (Functor.whiskerLeft (Over.map (homOfLE h)).op αV.hom) : G₁.over U ⟶ G₂.over U) = αU := rfl
  change FU.map (ObjectProperty.homMk
    (Functor.whiskerLeft (Over.map (homOfLE h)).op (FV.preimage ηV).hom) :
    G₁.over U ⟶ G₂.over U) = _
  rw [hV, hw]
  exact hU
noncomputable def dsPair (A B : CSheaf X0) (d : A ⟶ B) (U : Opens X0) (m : ℤ) :
    ((verdierDual 2 (twoTermZ A B d) I0).X m).obj.obj (op U) ⟶ dpMod A B U m :=
  let fam : ℤ → CSheaf X0 := fun p => internalCSheafHom ((twoTermZ A B d).X p) (K0.X (p + m))
  let π0 : ((verdierDual 2 (twoTermZ A B d) I0).X m).obj.obj (op U) ⟶ (fam 0).obj.obj (op U) :=
    (Limits.Pi.π fam 0).hom.app (op U)
  let π1 : ((verdierDual 2 (twoTermZ A B d) I0).X m).obj.obj (op U) ⟶ (fam 1).obj.obj (op U) :=
    (Limits.Pi.π fam 1).hom.app (op U)
  let h0 : (fam 0).obj.obj (op U) = (internalCSheafHom A (K0.X m)).obj.obj (op U) :=
    congrArg (fun k => (internalCSheafHom A (K0.X k)).obj.obj (op U)) (zero_add m)
  let e0' : (fam 0).obj.obj (op U) ≅
      ModuleCat.of ℂ ((openRes U).obj A ⟶ (openRes U).obj (K0.X m)) :=
    eqToIso h0 ≪≫ (ihEquiv A (K0.X m) U).toModuleIso
  let e1' : (fam 1).obj.obj (op U) ≅
      ModuleCat.of ℂ ((openRes U).obj B ⟶ (openRes U).obj (K0.X (1 + m))) :=
    (ihEquiv B (K0.X (1 + m)) U).toModuleIso
  ModuleCat.ofHom
    { toFun := fun s => (e0'.hom (π0 s), e1'.hom (π1 s))
      map_add' := fun a b => Prod.ext (by simp) (by simp)
      map_smul' := fun c a => Prod.ext (by simp) (by simp) }
lemma dualSecToPair_isIso (A B : CSheaf X0) (d : A ⟶ B) (U : Opens X0) (m : ℤ) :
    IsIso (dsPair A B d U m) := by
  let G := twoTermZ A B d
  let fam : ℤ → CSheaf X0 := fun p => internalCSheafHom (G.X p) (K0.X (p + m))
  have h1 : PreservesLimitsOfShape (Discrete ℤ) (TopCat.Sheaf.forget CMod X0) := inferInstance
  have h2 : PreservesLimitsOfShape (Discrete ℤ)
      ((evaluation (Opens X0)ᵒᵖ CMod).obj (op U)) := inferInstance
  have : PreservesLimitsOfShape (Discrete ℤ) (secFunctor X0 U) :=
    @Limits.comp_preservesLimitsOfShape _ _ _ _ _ _ _ _
      (TopCat.Sheaf.forget CMod X0) ((evaluation (Opens X0)ᵒᵖ CMod).obj (op U)) h1 h2
  let limU := Limits.isLimitOfPreserves (secFunctor X0 U) (Limits.productIsProduct fam)
  let h0 : (fam 0).obj.obj (op U) = (internalCSheafHom A (K0.X m)).obj.obj (op U) :=
    congrArg (fun k => (internalCSheafHom A (K0.X k)).obj.obj (op U)) (zero_add m)
  let e0' : (fam 0).obj.obj (op U) ≅
      ModuleCat.of ℂ ((openRes U).obj A ⟶ (openRes U).obj (K0.X m)) :=
    eqToIso h0 ≪≫ (ihEquiv A (K0.X m) U).toModuleIso
  let e1' : (fam 1).obj.obj (op U) ≅
      ModuleCat.of ℂ ((openRes U).obj B ⟶ (openRes U).obj (K0.X (1 + m))) :=
    (ihEquiv B (K0.X (1 + m)) U).toModuleIso
  let fstP : dpMod A B U m ⟶ (fam 0).obj.obj (op U) :=
    ModuleCat.ofHom (LinearMap.fst ℂ _ _) ≫ e0'.inv
  let sndP : dpMod A B U m ⟶ (fam 1).obj.obj (op U) :=
    ModuleCat.ofHom (LinearMap.snd ℂ _ _) ≫ e1'.inv
  let leg : ∀ p : ℤ, dpMod A B U m ⟶ (fam p).obj.obj (op U) := fun p =>
    if hp0 : p = 0 then fstP ≫ eqToHom (congrArg (fun q => (fam q).obj.obj (op U)) hp0.symm)
    else if hp1 : p = 1 then sndP ≫ eqToHom (congrArg (fun q => (fam q).obj.obj (op U)) hp1.symm)
    else 0
  let coneP : Cone (Discrete.functor fam ⋙ secFunctor X0 U) :=
    { pt := dpMod A B U m, π := Discrete.natTrans fun ⟨p⟩ => leg p }
  let fromP : dpMod A B U m ⟶ ((verdierDual 2 G I0).X m).obj.obj (op U) := limU.lift coneP
  have hleg0 : leg 0 = fstP := (dif_pos rfl).trans (Category.comp_id fstP)
  have hleg1 : leg 1 = sndP :=
    (dif_neg one_ne_zero).trans ((dif_pos rfl).trans (Category.comp_id sndP))
  have hπ0 : fromP ≫ (Limits.Pi.π fam 0).hom.app (op U) = fstP := (limU.fac coneP ⟨0⟩).trans hleg0
  have hπ1 : fromP ≫ (Limits.Pi.π fam 1).hom.app (op U) = sndP := (limU.fac coneP ⟨1⟩).trans hleg1
  refine ⟨fromP, limU.hom_ext fun ⟨p⟩ => ?_, ?_⟩
  · by_cases hp0 : p = 0
    · subst hp0
      refine (Category.assoc _ fromP _).trans ((congrArg _ hπ0).trans ?_)
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
      exact Iso.hom_inv_id_apply e0' (((Limits.Pi.π fam 0).hom.app (op U)) s)
    · by_cases hp1 : p = 1
      · subst hp1
        refine (Category.assoc _ fromP _).trans ((congrArg _ hπ1).trans ?_)
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact Iso.hom_inv_id_apply e1' (((Limits.Pi.π fam 1).hom.app (op U)) s)
      · have hzp : IsZero ((openRes U).obj (G.X p)) :=
          (IsZero.iff_id_eq_zero _).mpr
            (((openRes U).map_id _).symm.trans
              ((congrArg _ ((twoTermZ_X_other A B d hp0 hp1).eq_of_src (𝟙 _) 0)).trans
                (or_zero U _ _)))
        have hzf : IsZero ((fam p).obj.obj (op U)) :=
          isZ_all fun α =>
            (ihEquiv (G.X p) (K0.X (p + m)) U).injective
              ((hzp.eq_of_src _ 0).trans (map_zero _).symm)
        exact hzf.eq_of_tgt _ _
  · have h0' : fromP ≫ (Limits.Pi.π fam 0).hom.app (op U) ≫ e0'.hom =
        ModuleCat.ofHom (LinearMap.fst ℂ _ _) :=
      (Category.assoc fromP ((Limits.Pi.π fam 0).hom.app (op U)) e0'.hom).symm.trans
        ((congrArg (· ≫ e0'.hom) hπ0).trans
          ((Category.assoc _ e0'.inv e0'.hom).trans
            ((congrArg _ e0'.inv_hom_id).trans (Category.comp_id _))))
    have h1' : fromP ≫ (Limits.Pi.π fam 1).hom.app (op U) ≫ e1'.hom =
        ModuleCat.ofHom (LinearMap.snd ℂ _ _) :=
      (Category.assoc fromP ((Limits.Pi.π fam 1).hom.app (op U)) e1'.hom).symm.trans
        ((congrArg (· ≫ e1'.hom) hπ1).trans
          ((Category.assoc _ e1'.inv e1'.hom).trans
            ((congrArg _ e1'.inv_hom_id).trans (Category.comp_id _))))
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro q
    exact Prod.ext (ConcreteCategory.congr_hom h0' q) (ConcreteCategory.congr_hom h1' q)
noncomputable def dsEqv (A B : CSheaf X0) (d : A ⟶ B) (U : Opens X0) (m : ℤ) :
    ((verdierDual 2 (twoTermZ A B d) I0).X m).obj.obj (op U) ≅ dpMod A B U m :=
  @asIso _ _ _ _ (dsPair A B d U m) (dualSecToPair_isIso A B d U m)
lemma dualSecEquiv_res (A B : CSheaf X0) (d : A ⟶ B) {U V : Opens X0} (h : U ≤ V) (m : ℤ) :
    ((verdierDual 2 (twoTermZ A B d) I0).X m).obj.map (homOfLE h).op ≫
      (dsEqv A B d U m).hom =
    (dsEqv A B d V m).hom ≫ dpRes A B h m := by
  let G := twoTermZ A B d
  let fam : ℤ → CSheaf X0 := fun p => internalCSheafHom (G.X p) (K0.X (p + m))
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
  have hn0 := ConcreteCategory.congr_hom ((Limits.Pi.π fam 0).hom.naturality (homOfLE h).op) s
  have hn1 := ConcreteCategory.congr_hom ((Limits.Pi.π fam 1).hom.naturality (homOfLE h).op) s
  refine Prod.ext ?_ ?_
  · have hz : (0 : ℤ) + m = m := zero_add m
    have hcomm : ∀ (x : (internalCSheafHom A (K0.X (0 + m))).obj.obj (op V)),
        (eqToHom (by rw [hz]) : (internalCSheafHom A (K0.X (0 + m))).obj.obj (op U) ⟶ _)
          ((internalCSheafHom A (K0.X (0 + m))).obj.map (homOfLE h).op x) =
        (internalCSheafHom A (K0.X m)).obj.map (homOfLE h).op
          ((eqToHom (by rw [hz]) : (internalCSheafHom A (K0.X (0 + m))).obj.obj (op V) ⟶ _) x) := by
      revert hz
      generalize (0 : ℤ) + m = m0
      intro hz; subst hz; intro x; rfl
    have h0U : (fam 0).obj.obj (op U) = (internalCSheafHom A (K0.X m)).obj.obj (op U) :=
      congrArg (fun k => (internalCSheafHom A (K0.X k)).obj.obj (op U)) hz
    have h0V : (fam 0).obj.obj (op V) = (internalCSheafHom A (K0.X m)).obj.obj (op V) :=
      congrArg (fun k => (internalCSheafHom A (K0.X k)).obj.obj (op V)) hz
    have hlhs : ((Limits.Pi.π fam 0).hom.app (op U))
        (((verdierDual 2 G I0).X m).obj.map (homOfLE h).op s) =
        (fam 0).obj.map (homOfLE h).op (((Limits.Pi.π fam 0).hom.app (op V)) s) := hn0
    show (ihEquiv A (K0.X m) U)
        ((eqToHom h0U) (((Limits.Pi.π fam 0).hom.app (op U))
          (((verdierDual 2 G I0).X m).obj.map (homOfLE h).op s))) =
      (ihEquiv A (K0.X m) U)
        ((internalCSheafHom A (K0.X m)).obj.map (homOfLE h).op
          ((ihEquiv A (K0.X m) V).symm
            ((ihEquiv A (K0.X m) V)
              ((eqToHom h0V) (((Limits.Pi.π fam 0).hom.app (op V)) s)))))
    rw [(ihEquiv A (K0.X m) V).symm_apply_apply, hlhs]
    exact congrArg (ihEquiv A (K0.X m) U) (hcomm _)
  · have hlhs : ((Limits.Pi.π fam 1).hom.app (op U))
        (((verdierDual 2 G I0).X m).obj.map (homOfLE h).op s) =
        (fam 1).obj.map (homOfLE h).op (((Limits.Pi.π fam 1).hom.app (op V)) s) := hn1
    show (ihEquiv B (K0.X (1 + m)) U)
        (((Limits.Pi.π fam 1).hom.app (op U))
          (((verdierDual 2 G I0).X m).obj.map (homOfLE h).op s)) =
      (ihEquiv B (K0.X (1 + m)) U)
        ((internalCSheafHom B (K0.X (1 + m))).obj.map (homOfLE h).op
          ((ihEquiv B (K0.X (1 + m)) V).symm
            ((ihEquiv B (K0.X (1 + m)) V)
              (((Limits.Pi.π fam 1).hom.app (op V)) s))))
    exact congrArg (ihEquiv B (K0.X (1 + m)) U)
      (hlhs.trans (congrArg ((internalCSheafHom B (K0.X (1 + m))).obj.map (homOfLE h).op)
        ((ihEquiv B (K0.X (1 + m)) V).symm_apply_apply _).symm))
lemma eqToHom_internalHom_post {G : CSheaf X0} {a b : ℤ} (h : a = b) (U : Opens X0)
    (α : (internalCSheafHom G (K0.X a)).obj.obj (op U)) :
    ihEquiv G (K0.X b) U
      ((eqToHom (by rw [h]) : (internalCSheafHom G (K0.X a)).obj.obj (op U) ⟶ _) α) =
    ihEquiv G (K0.X a) U α ≫ (openRes U).map (eqToHom (congrArg K0.X h)) := by
  subst h; simp
lemma dualSecEquiv_d (A B : CSheaf X0) (d : A ⟶ B) (U : Opens X0) (m : ℤ) :
    ((verdierDual 2 (twoTermZ A B d) I0).d m (m + 1)).hom.app (op U) ≫
      (dsEqv A B d U (m + 1)).hom =
    (dsEqv A B d U m).hom ≫ dpD A B d U m := by
  let G := twoTermZ A B d
  have hof : (verdierDual 2 G I0).d m (m + 1) = internalHomNext G K0 m :=
    CochainComplex.of_d (internalHomObj G K0) (internalHomNext G K0) m
  let fam : ℤ → CSheaf X0 := fun p => internalCSheafHom (G.X p) (K0.X (p + m))
  let fam' : ℤ → CSheaf X0 := fun p => internalCSheafHom (G.X p) (K0.X (p + (m + 1)))
  have hπ0 : internalHomNext G K0 m ≫ Limits.Pi.π fam' 0 =
      Limits.Pi.π fam 0 ≫ internalCSheafHomMap (𝟙 (G.X 0)) (K0.d (0 + m) (0 + (m + 1))) -
        (m.negOnePow : ℤ) • (Limits.Pi.π fam (0 + 1) ≫
          internalCSheafHomMap (G.d 0 (0 + 1)) (eqToHom (congrArg K0.X ((add_assoc (0 : ℤ) 1 m).trans (congrArg ((0 : ℤ) + ·) (add_comm 1 m)))))) :=
    Limits.Pi.lift_π _ 0
  have hπ1 : internalHomNext G K0 m ≫ Limits.Pi.π fam' 1 =
      Limits.Pi.π fam 1 ≫ internalCSheafHomMap (𝟙 (G.X 1)) (K0.d (1 + m) (1 + (m + 1))) -
        (m.negOnePow : ℤ) • (Limits.Pi.π fam (1 + 1) ≫
          internalCSheafHomMap (G.d 1 (1 + 1)) (eqToHom (congrArg K0.X ((add_assoc (1 : ℤ) 1 m).trans (congrArg ((1 : ℤ) + ·) (add_comm 1 m)))))) :=
    Limits.Pi.lift_π _ 1
  have hd12 : G.d 1 (1 + 1) = 0 := twoTermZ_d_ne0 A B d one_ne_zero
  have hd01 : G.d 0 (0 + 1) = d := twoTermZ_d01 A B d
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
  have hc0 : ((Limits.Pi.π fam' 0).hom.app (op U))
      (((verdierDual 2 G I0).d m (m + 1)).hom.app (op U) s) =
      (internalCSheafHomMap (𝟙 (G.X 0)) (K0.d (0 + m) (0 + (m + 1)))).hom.app (op U)
          (((Limits.Pi.π fam 0).hom.app (op U)) s) -
        (m.negOnePow : ℤ) •
          (internalCSheafHomMap (G.d 0 (0 + 1)) (eqToHom (congrArg K0.X
            ((add_assoc (0 : ℤ) 1 m).trans (congrArg ((0 : ℤ) + ·) (add_comm 1 m)))))).hom.app
            (op U) (((Limits.Pi.π fam (0 + 1)).hom.app (op U)) s) :=
    ConcreteCategory.congr_hom
      (congrArg (fun t : internalHomObj G K0 m ⟶ fam' 0 => t.hom.app (op U))
        ((congrArg (· ≫ Limits.Pi.π fam' 0) hof).trans hπ0)) s
  have hc1 : ((Limits.Pi.π fam' 1).hom.app (op U))
      (((verdierDual 2 G I0).d m (m + 1)).hom.app (op U) s) =
      (internalCSheafHomMap (𝟙 (G.X 1)) (K0.d (1 + m) (1 + (m + 1)))).hom.app (op U)
          (((Limits.Pi.π fam 1).hom.app (op U)) s) -
        (m.negOnePow : ℤ) •
          (internalCSheafHomMap (G.d 1 (1 + 1)) (eqToHom (congrArg K0.X
            ((add_assoc (1 : ℤ) 1 m).trans (congrArg ((1 : ℤ) + ·) (add_comm 1 m)))))).hom.app
            (op U) (((Limits.Pi.π fam (1 + 1)).hom.app (op U)) s) :=
    ConcreteCategory.congr_hom
      (congrArg (fun t : internalHomObj G K0 m ⟶ fam' 1 => t.hom.app (op U))
        ((congrArg (· ≫ Limits.Pi.π fam' 1) hof).trans hπ1)) s
  have hmap_eq : ∀ {P P' Q Q' : CSheaf X0} (f : P ⟶ P') (g : Q ⟶ Q')
      (α : (internalCSheafHom P' Q).obj.obj (op U)),
      ihEquiv P Q' U ((internalCSheafHomMap f g).hom.app (op U) α) =
        (openRes U).map f ≫ ihEquiv P' Q U α ≫ (openRes U).map g :=
    fun _ _ _ => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => rfl))
  have h0U1 : (fam' 0).obj.obj (op U) = (internalCSheafHom A (K0.X (m + 1))).obj.obj (op U) :=
    congrArg (fun k => (internalCSheafHom A (K0.X k)).obj.obj (op U)) (zero_add (m + 1))
  refine Prod.ext ?_ ?_
  · let f0 := ihEquiv A (K0.X (m + 1)) U
    let q0 := (eqToHom h0U1).hom
    refine (congrArg (fun t => f0 (q0 t)) hc0).trans
      (((congrArg f0 (map_sub q0 _ _)).trans ((map_sub f0 _ _).trans
        (congrArg (_ - ·) ((congrArg f0 (map_zsmul q0 _ _)).trans (map_zsmul f0 _ _))))).trans ?_)
    have hkd : K0.d (0 + m) (0 + (m + 1)) ≫ eqToHom (congrArg K0.X (zero_add (m + 1))) =
        eqToHom (congrArg K0.X (zero_add m)) ≫ K0.d m (m + 1) := by
      rw [d_eqToHom_eq K0 (zero_add m) (zero_add (m + 1)), Category.assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
    let he01 := congrArg K0.X
      ((add_assoc (0 : ℤ) 1 m).trans (congrArg ((0 : ℤ) + ·) (add_comm 1 m)))
    refine congrArg₂ (· - ·) ?_ (congrArg ((m.negOnePow : ℤ) • ·) ?_)
    · exact (eqToHom_internalHom_post (G := A) (zero_add (m + 1)) U _).trans
        ((congrArg (· ≫ _) ((hmap_eq (𝟙 A) (K0.d (0 + m) (0 + (m + 1))) _).trans
          ((congrArg (· ≫ _) ((openRes U).map_id A)).trans (Category.id_comp _)))).trans
          ((Category.assoc _ _ _).trans
            ((congrArg _ (((openRes U).map_comp _ _).symm.trans
              ((congrArg (openRes U).map hkd).trans ((openRes U).map_comp _ _)))).trans
              ((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ _) (eqToHom_internalHom_post (G := A) (zero_add m) U _).symm)))))
    · exact (eqToHom_internalHom_post (G := A) (zero_add (m + 1)) U _).trans
        ((congrArg (· ≫ _) ((hmap_eq (G.d 0 (0 + 1)) (eqToHom he01) _).trans
          (congrArg (· ≫ _) (congrArg (openRes U).map hd01)))).trans
          ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
            (congrArg _ (((openRes U).map_comp _ _).symm.trans (congrArg (openRes U).map
              (eqToHom_trans he01 (congrArg K0.X (zero_add (m + 1)))))))))))
  · let f1 := ihEquiv B (K0.X (1 + (m + 1))) U
    refine (congrArg f1 hc1).trans
      (((map_sub f1 _ _).trans (congrArg (_ - ·) (map_zsmul f1 _ _))).trans ?_)
    have ht1 : f1 ((internalCSheafHomMap (𝟙 (G.X 1)) (K0.d (1 + m) (1 + (m + 1)))).hom.app
        (op U) (((Limits.Pi.π fam 1).hom.app (op U)) s)) =
        ihEquiv B (K0.X (1 + m)) U (((Limits.Pi.π fam 1).hom.app (op U)) s) ≫
          (openRes U).map (K0.d (1 + m) (1 + (m + 1))) :=
      (hmap_eq (𝟙 B) (K0.d (1 + m) (1 + (m + 1))) _).trans
        ((congrArg (· ≫ _) ((openRes U).map_id B)).trans (Category.id_comp _))
    have ht2 : f1 ((internalCSheafHomMap (G.d 1 (1 + 1)) (eqToHom (congrArg K0.X
        ((add_assoc (1 : ℤ) 1 m).trans (congrArg ((1 : ℤ) + ·) (add_comm 1 m)))))).hom.app
        (op U) (((Limits.Pi.π fam (1 + 1)).hom.app (op U)) s)) = 0 :=
      (hmap_eq (G.d 1 (1 + 1)) _ _).trans
        ((congrArg (· ≫ _) ((congrArg (openRes U).map hd12).trans
          (or_zero U B (G.X (1 + 1))))).trans zero_comp)
    exact (congrArg₂ (· - ·) ht1
      ((congrArg ((m.negOnePow : ℤ) • ·) ht2).trans (smul_zero _))).trans (sub_zero _)
lemma dual_stalk_not_isZero (A B : CSheaf X0) (d : A ⟶ B) (x : E2) (m : ℤ)
    (U₀ : Opens X0) (hx₀ : x ∈ U₀) (c₀ : dpMod A B U₀ m)
    (hcoc : dpD A B d U₀ m c₀ = 0)
    (hnob : ∀ (U : Opens X0) (hU : U ≤ U₀), x ∈ U →
      ∃ (V : Opens X0) (hV : V ≤ U), x ∈ V ∧
        ∀ b : dpMod A B V (m - 1),
          dpD A B d V (m - 1) b ≠
            (eqToHom (congrArg (dpMod A B V) (sub_add_cancel m 1).symm))
              (dpRes A B (hV.trans hU) m c₀)) :
    ¬ IsZero ((stalkAt x).obj ((verdierDual 2 (twoTermZ A B d) I0).homology m)) := by
  intro hz
  let D := verdierDual 2 (twoTermZ A B d) I0
  have hrel_p : (ComplexShape.up ℤ).Rel (m - 1) m := sub_add_cancel m 1
  have hrel_n : (ComplexShape.up ℤ).Rel m (m + 1) := rfl
  let s₀ : (D.X m).obj.obj (op U₀) := (dsEqv A B d U₀ m).inv c₀
  have hds₀ : (D.d m (m + 1)).hom.app (op U₀) s₀ = 0 := by
    apply (ModuleCat.mono_iff_injective (dsEqv A B d U₀ (m + 1)).hom).mp inferInstance
    rw [map_zero]
    exact (ConcreteCategory.congr_hom (dualSecEquiv_d A B d U₀ m) s₀).trans
      ((congrArg (dpD A B d U₀ m) (Iso.inv_hom_id_apply _ c₀)).trans hcoc)
  have h1 : PreservesLimitsOfShape WalkingParallelPair (TopCat.Sheaf.forget CMod X0) :=
    inferInstance
  have h2 : ∀ W : Opens X0, PreservesLimitsOfShape WalkingParallelPair
      ((evaluation (Opens X0)ᵒᵖ CMod).obj (op W)) := fun _ => inferInstance
  have : PreservesLimitsOfShape WalkingParallelPair (secFunctor X0 U₀) :=
    @Limits.comp_preservesLimitsOfShape _ _ _ _ _ _ _ _
      (TopCat.Sheaf.forget CMod X0) ((evaluation (Opens X0)ᵒᵖ CMod).obj (op U₀)) h1 (h2 U₀)
  let limC := isLimitForkMapOfIsLimit (secFunctor X0 U₀) (D.iCycles_d m (m + 1))
    (D.cyclesIsKernel m (m + 1) ((ComplexShape.up ℤ).next_eq' hrel_n))
  let s₀Hom : cOne ⟶ (D.X m).obj.obj (op U₀) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ s₀)
  have hs₀c : s₀Hom ≫ (D.d m (m + 1)).hom.app (op U₀) = 0 :=
    ModuleCat.hom_ext (LinearMap.ext_ring (by
      change (D.d m (m + 1)).hom.app (op U₀) ((1 : ℂ) • s₀) = 0
      rw [one_smul]; exact hds₀))
  let z₀ : (D.cycles m).obj.obj (op U₀) := (Fork.IsLimit.lift limC s₀Hom hs₀c) (1 : ℂ)
  have hz₀i : (D.iCycles m).hom.app (op U₀) z₀ = s₀ :=
    (ConcreteCategory.congr_hom
      (show Fork.IsLimit.lift limC s₀Hom hs₀c ≫ (D.iCycles m).hom.app (op U₀) = s₀Hom from
        Fork.IsLimit.lift_ι limC) (1 : ℂ)).trans (one_smul ℂ s₀)
  have hπz : (stalkAt x).map (D.homologyπ m)
      (TopCat.Presheaf.germ (D.cycles m).obj U₀ x hx₀ z₀) = 0 :=
    eq_isZ hz _ 0
  have hex := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp
    (toCycles_exact D (m - 1) m hrel_p) x
  obtain ⟨gb, hgb⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex _ hπz
  obtain ⟨U₁, hx₁, b₁, rfl⟩ := TopCat.Presheaf.exists_germ_eq (D.X (m - 1)).obj gb
  let U₂ : Opens X0 := U₁ ⊓ U₀
  have hx₂ : x ∈ U₂ := ⟨hx₁, hx₀⟩
  have hge : TopCat.Presheaf.germ (D.X m).obj U₂ x hx₂
      ((D.d (m - 1) m).hom.app (op U₂)
        ((D.X (m - 1)).obj.map (homOfLE (inf_le_left : U₂ ≤ U₁)).op b₁)) =
      TopCat.Presheaf.germ (D.X m).obj U₂ x hx₂
        ((D.X m).obj.map (homOfLE (inf_le_right : U₂ ≤ U₀)).op s₀) := by
    have hgi := congrArg ((stalkAt x).map (D.iCycles m)) hgb
    have hL : (stalkAt x).map (D.iCycles m)
        ((stalkAt x).map (D.toCycles (m - 1) m)
          (TopCat.Presheaf.germ (D.X (m - 1)).obj U₁ x hx₁ b₁)) =
        TopCat.Presheaf.germ (D.X m).obj U₂ x hx₂
          ((D.d (m - 1) m).hom.app (op U₂)
            ((D.X (m - 1)).obj.map (homOfLE (inf_le_left : U₂ ≤ U₁)).op b₁)) := by
      have hci : (stalkAt (x : X0)).map (D.toCycles (m - 1) m) ≫
          (stalkAt (x : X0)).map (D.iCycles m) = (stalkAt (x : X0)).map (D.d (m - 1) m) :=
        ((stalkAt (x : X0)).map_comp _ _).symm.trans (congrArg _ (D.toCycles_i (m - 1) m))
      refine (ConcreteCategory.congr_hom hci _).trans ?_
      rw [← TopCat.Presheaf.germ_res_apply (D.X (m - 1)).obj
        (homOfLE (inf_le_left : U₂ ≤ U₁)) x hx₂ b₁]
      exact ConcreteCategory.congr_hom
        (TopCat.Presheaf.stalkFunctor_map_germ U₂ x hx₂ (D.d (m - 1) m).hom) _
    have hR : (stalkAt x).map (D.iCycles m)
        (TopCat.Presheaf.germ (D.cycles m).obj U₀ x hx₀ z₀) =
        TopCat.Presheaf.germ (D.X m).obj U₂ x hx₂
          ((D.X m).obj.map (homOfLE (inf_le_right : U₂ ≤ U₀)).op s₀) :=
      (ConcreteCategory.congr_hom
        (TopCat.Presheaf.stalkFunctor_map_germ U₀ x hx₀ (D.iCycles m).hom) z₀).trans
        ((congrArg _ hz₀i).trans
          (TopCat.Presheaf.germ_res_apply (D.X m).obj
            (homOfLE (inf_le_right : U₂ ≤ U₀)) x hx₂ s₀).symm)
    exact hL.symm.trans (hgi.trans hR)
  obtain ⟨U, hxU, i₁, i₂, hfeq⟩ := TopCat.Presheaf.germ_eq (D.X m).obj x hx₂ hx₂ _ _ hge
  have hi : i₁ = i₂ := Subsingleton.elim _ _; cases hi
  have hUU₀ : U ≤ U₀ := (leOfHom i₁).trans inf_le_right
  obtain ⟨V, hV, hxV, hno⟩ := hnob U hUU₀ hxU
  let bV : (D.X (m - 1)).obj.obj (op V) :=
    (D.X (m - 1)).obj.map (homOfLE (hV.trans ((leOfHom i₁).trans inf_le_left))).op b₁
  have hdb : (D.d (m - 1) m).hom.app (op V) bV = (D.X m).obj.map (homOfLE (hV.trans hUU₀)).op s₀ := by
    let b₂ := (D.X (m - 1)).obj.map (homOfLE (inf_le_left : U₂ ≤ U₁)).op b₁
    have hbv : (D.X (m - 1)).obj.map (homOfLE (hV.trans (leOfHom i₁))).op b₂ = bV := by
      rw [← ConcreteCategory.comp_apply, ← (D.X (m - 1)).obj.map_comp]; rfl
    have h1 : (D.d (m - 1) m).hom.app (op V) bV =
        (D.X m).obj.map (homOfLE (hV.trans (leOfHom i₁))).op ((D.d (m - 1) m).hom.app (op U₂) b₂) :=
      hbv ▸ ConcreteCategory.congr_hom
        ((D.d (m - 1) m).hom.naturality (homOfLE (hV.trans (leOfHom i₁))).op) b₂
    have hmD : ∀ {A₁ A₂ A₃ : Opens X0} (j₁ : A₁ ⟶ A₂) (j₂ : A₂ ⟶ A₃)
        (t : (D.X m).obj.obj (op A₃)),
        (D.X m).obj.map j₁.op ((D.X m).obj.map j₂.op t) =
          (D.X m).obj.map (homOfLE ((leOfHom j₁).trans (leOfHom j₂))).op t :=
      fun j₁ j₂ t => (ConcreteCategory.congr_hom ((D.X m).obj.map_comp j₂.op j₁.op) t).symm
    exact h1.trans ((hmD (homOfLE hV) i₁ _).symm.trans
      ((congrArg ((D.X m).obj.map (homOfLE hV).op) hfeq).trans
        ((hmD (homOfLE hV) i₁ _).trans
          (hmD (homOfLE (hV.trans (leOfHom i₁))) (homOfLE (inf_le_right : U₂ ≤ U₀)) s₀))))
  refine hno ((dsEqv A B d V (m - 1)).hom bV) ?_
  have heq_m : (m - 1) + 1 = m := sub_add_cancel m 1
  have hdm : ∀ {k₁ k₂ : ℤ} (hk : k₁ + 1 = k₂) (t : (D.X k₁).obj.obj (op V)),
      dpD A B d V k₁ ((dsEqv A B d V k₁).hom t) =
        (eqToHom (congrArg (dpMod A B V) hk.symm))
          ((dsEqv A B d V k₂).hom ((D.d k₁ k₂).hom.app (op V) t)) := by
    rintro k _ rfl t
    exact (ConcreteCategory.congr_hom (dualSecEquiv_d A B d V k) t).symm
  rw [hdm heq_m bV, hdb]
  exact congrArg (eqToHom (congrArg (dpMod A B V) heq_m.symm))
    ((ConcreteCategory.congr_hom (dualSecEquiv_res A B d (hV.trans hUU₀) m) s₀).trans
      (congrArg (dpRes A B (hV.trans hUU₀) m) (Iso.inv_hom_id_apply _ c₀)))
lemma dual_stalk_isZero_of_cofinal (A B : CSheaf X0) (d : A ⟶ B) (x : X0) (m : ℤ)
    (hcof : ∀ (U : Opens X0), x ∈ U →
      ∃ (V : Opens X0), V ≤ U ∧ x ∈ V ∧
        ∀ c : dpMod A B V m, dpD A B d V m c = 0 →
          ∃ b : dpMod A B V (m - 1),
            dpD A B d V (m - 1) b =
              (eqToHom (by rw [sub_add_cancel]) : dpMod A B V m ⟶ _) c) :
    IsZero ((stalkAt x).obj ((verdierDual 2 (twoTermZ A B d) I0).homology m)) := by
  let D := verdierDual 2 (twoTermZ A B d) I0
  have hrel_p : (ComplexShape.up ℤ).Rel (m - 1) m := sub_add_cancel m 1
  apply isZ_all; intro g
  have : PreservesFiniteColimits (stalkAt x) := inferInstance
  have hepi : Epi ((stalkAt x).map (D.homologyπ m)) := inferInstance
  obtain ⟨gz, hgz⟩ := (ModuleCat.epi_iff_surjective ((stalkAt x).map (D.homologyπ m))).mp hepi g
  obtain ⟨U, hxU, z, hzg⟩ := TopCat.Presheaf.exists_germ_eq (D.cycles m).obj gz
  rw [← hgz, ← hzg]
  obtain ⟨V, hVU, hxV, hexact⟩ := hcof U hxU
  let zV := (D.cycles m).obj.map (homOfLE hVU).op z
  let sV := (D.iCycles m).hom.app (op V) zV
  let cV := (dsEqv A B d V m).hom sV
  have hcoc : dpD A B d V m cV = 0 := by
    refine (ConcreteCategory.congr_hom (dualSecEquiv_d A B d V m) sV).symm.trans ?_
    have : (D.d m (m + 1)).hom.app (op V) sV = 0 :=
      ConcreteCategory.congr_hom
        (congrArg (fun t : D.cycles m ⟶ D.X (m + 1) => t.hom.app (op V)) (D.iCycles_d m (m + 1)))
        zV
    change (dsEqv A B d V (m + 1)).hom ((D.d m (m + 1)).hom.app (op V) sV) = 0
    rw [this, map_zero]
  obtain ⟨b, hb⟩ := hexact cV hcoc
  let bS : (D.X (m - 1)).obj.obj (op V) := (dsEqv A B d V (m - 1)).inv b
  have hdbS : (D.d (m - 1) m).hom.app (op V) bS = sV := by
    have hd_eq : D.d (m - 1) (m - 1 + 1) =
        D.d (m - 1) m ≫ eqToHom (congrArg D.X (sub_add_cancel m 1).symm) :=
      (d_eqToHom_eq D rfl (sub_add_cancel m 1)).trans (Category.id_comp _)
    have hnat_eq : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂) (t : (D.X k₁).obj.obj (op V)),
        (dsEqv A B d V k₂).hom ((eqToHom (congrArg D.X hk)).hom.app (op V) t) =
        (eqToHom (congrArg (dpMod A B V) hk)) ((dsEqv A B d V k₁).hom t) := by
      rintro _ _ rfl _; rfl
    have h1 : (dsEqv A B d V (m - 1 + 1)).hom
        ((D.d (m - 1) (m - 1 + 1)).hom.app (op V) bS) =
        (eqToHom (congrArg (dpMod A B V) (sub_add_cancel m 1).symm))
          ((dsEqv A B d V m).hom sV) :=
      (ConcreteCategory.congr_hom (dualSecEquiv_d A B d V (m - 1)) bS).trans
        ((congrArg (dpD A B d V (m - 1)) (Iso.inv_hom_id_apply _ b)).trans hb)
    have h2 : (dsEqv A B d V (m - 1 + 1)).hom
        ((D.d (m - 1) (m - 1 + 1)).hom.app (op V) bS) =
        (eqToHom (congrArg (dpMod A B V) (sub_add_cancel m 1).symm))
          ((dsEqv A B d V m).hom ((D.d (m - 1) m).hom.app (op V) bS)) := by
      rw [hd_eq]; exact hnat_eq (sub_add_cancel m 1).symm ((D.d (m - 1) m).hom.app (op V) bS)
    have h3 := (ModuleCat.mono_iff_injective
      (eqToHom (congrArg (dpMod A B V) (sub_add_cancel m 1).symm))).mp inferInstance
      (h2.symm.trans h1)
    exact (ModuleCat.mono_iff_injective (dsEqv A B d V m).hom).mp inferInstance h3
  have htoC : (D.toCycles (m - 1) m).hom.app (op V) bS = zV := by
    have h1 : PreservesLimitsOfShape WalkingParallelPair (TopCat.Sheaf.forget CMod X0) :=
      inferInstance
    have h2 : PreservesLimitsOfShape WalkingParallelPair
        ((evaluation (Opens X0)ᵒᵖ CMod).obj (op V)) := inferInstance
    have : PreservesLimitsOfShape WalkingParallelPair (secFunctor X0 V) :=
      @Limits.comp_preservesLimitsOfShape _ _ _ _ _ _ _ _
        (TopCat.Sheaf.forget CMod X0) ((evaluation (Opens X0)ᵒᵖ CMod).obj (op V)) h1 h2
    let limV := isLimitForkMapOfIsLimit (secFunctor X0 V) (D.iCycles_d m (m + 1))
      (D.cyclesIsKernel m (m + 1) ((ComplexShape.up ℤ).next_eq' (rfl : m + 1 = m + 1)))
    have hmeq : ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _
          ((D.toCycles (m - 1) m).hom.app (op V) bS)) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ zV) :=
      Fork.IsLimit.hom_ext limV (ModuleCat.hom_ext (LinearMap.ext_ring (by
        change (D.iCycles m).hom.app (op V) ((1 : ℂ) • (D.toCycles (m - 1) m).hom.app (op V) bS) =
          (D.iCycles m).hom.app (op V) ((1 : ℂ) • zV)
        rw [one_smul, one_smul]
        exact (ConcreteCategory.congr_hom
          (congrArg (fun t : D.X (m - 1) ⟶ D.X m => t.hom.app (op V))
            (D.toCycles_i (m - 1) m)) bS).trans hdbS)))
    exact (one_smul ℂ ((D.toCycles (m - 1) m).hom.app (op V) bS)).symm.trans
      ((ConcreteCategory.congr_hom hmeq (1 : ℂ)).trans (one_smul ℂ zV))
  change (stalkAt x).map (D.homologyπ m) (TopCat.Presheaf.germ (D.cycles m).obj U x hxU z) = 0
  rw [← TopCat.Presheaf.germ_res_apply (D.cycles m).obj (homOfLE hVU) x hxV z]
  change (stalkAt x).map (D.homologyπ m) (TopCat.Presheaf.germ (D.cycles m).obj V x hxV zV) = 0
  have hsg : TopCat.Presheaf.germ (D.cycles m).obj V x hxV
      ((D.toCycles (m - 1) m).hom.app (op V) bS) =
      (stalkAt x).map (D.toCycles (m - 1) m)
        (TopCat.Presheaf.germ (D.X (m - 1)).obj V x hxV bS) :=
    (ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkFunctor_map_germ V x hxV (D.toCycles (m - 1) m).hom) bS).symm
  rw [← htoC, hsg]
  exact ConcreteCategory.congr_hom
    (show (stalkAt x).map (D.toCycles (m - 1) m) ≫ (stalkAt x).map (D.homologyπ m) = 0 from by
      rw [← (stalkAt x).map_comp, D.toCycles_comp_homologyπ, (stalkAt x).map_zero]) _
lemma pow_neg4 : ((-4 : ℤ).negOnePow : ℤ) = 1 := rfl
lemma pow_neg5 : ((-5 : ℤ).negOnePow : ℤ) = -1 := rfl
lemma pow_neg3 : ((-3 : ℤ).negOnePow : ℤ) = -1 := rfl
lemma pow_zero_eq : ((0 : ℤ).negOnePow : ℤ) = 1 := rfl
lemma abCaseACoc {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (R : C ⥤ D) [R.Additive] {P A₀ A₁ B₀ B₁ K₀ K₁ K₁' K₂ : C}
    (d : A₀ ⟶ B₀) (eK : kernel d ≅ P)
    (hm : Mono (R.map (kernel.ι d)))
    (hx : ((ShortComplex.mk (kernel.ι d) d (kernel.condition d)).map R).Exact)
    (hd : Epi (R.map d))
    (h0in : Injective (R.obj K₀)) (h1in : Injective (R.obj K₁'))
    (tgt : R.obj P ⟶ R.obj K₀) (d0 : K₀ ⟶ K₁) (e13 : K₁ ⟶ K₁') (e31 : K₁' ⟶ K₁)
    (d1 : K₁' ⟶ K₂) (he : e13 ≫ e31 = 𝟙 K₁)
    (htd0 : tgt ≫ R.map d0 = 0) (hdd0 : d0 ≫ e13 ≫ d1 = 0) :
    ∃ (c₁ : R.obj (A₀ ⊞ A₁) ⟶ R.obj K₀) (c₂ : R.obj (B₀ ⊞ B₁) ⟶ R.obj K₁'),
      c₁ ≫ R.map d0 - R.map (biprod.map d (0 : A₁ ⟶ B₁)) ≫ c₂ ≫ R.map e31 = 0 ∧
      c₂ ≫ R.map d1 = 0 ∧
      R.map (eK.inv ≫ kernel.ι d ≫ biprod.inl) ≫ c₁ = tgt := by
  have := h0in; have := h1in
  let α : R.obj P ⟶ R.obj A₀ := R.map (eK.inv ≫ kernel.ι d)
  have : Mono α := by dsimp [α]; rw [R.map_comp]; exact mono_comp _ _
  have hαd : α ≫ R.map d = 0 := by
    dsimp [α]; rw [← R.map_comp, Category.assoc, kernel.condition, comp_zero, R.map_zero]
  let S1 := (ShortComplex.mk (kernel.ι d) d (kernel.condition d)).map R
  let S2 := ShortComplex.mk α (R.map d) hαd
  have hex : S2.Exact := ShortComplex.exact_of_iso
    (ShortComplex.isoMk (S₁ := S1) (S₂ := S2) (R.mapIso eK) (Iso.refl _) (Iso.refl _)
      (by show R.map eK.hom ≫ α = R.map (kernel.ι d) ≫ 𝟙 _
          dsimp [α]; rw [← R.map_comp, eK.hom_inv_id_assoc, Category.comp_id])
      (by show 𝟙 _ ≫ R.map d = R.map d ≫ 𝟙 _; simp)) hx
  let u₀ : R.obj A₀ ⟶ R.obj K₀ := Injective.factorThru tgt α
  have hu₀ : α ≫ u₀ = tgt := Injective.comp_factorThru tgt α
  let g₁ : R.obj K₀ ⟶ R.obj K₁' := R.map d0 ≫ R.map e13
  have hker : α ≫ (u₀ ≫ g₁) = 0 := by
    dsimp [g₁]; rw [← Category.assoc, hu₀, ← Category.assoc, htd0, zero_comp]
  let u₁ : R.obj B₀ ⟶ R.obj K₁' := hex.descToInjective (u₀ ≫ g₁) hker
  have hu₁ : R.map d ≫ u₁ = u₀ ≫ g₁ := hex.comp_descToInjective (u₀ ≫ g₁) hker
  have hu₁d : u₁ ≫ R.map d1 = 0 := (@cancel_epi _ _ _ _ _ _ hd).mp (by
    rw [← Category.assoc, hu₁, comp_zero]
    dsimp [g₁]; rw [Category.assoc, Category.assoc, ← R.map_comp, ← R.map_comp, hdd0,
      R.map_zero, comp_zero])
  have hec : R.map e13 ≫ R.map e31 = 𝟙 _ := by rw [← R.map_comp, he, R.map_id]
  refine ⟨R.map biprod.fst ≫ u₀, R.map biprod.fst ≫ u₁, ?_, ?_, ?_⟩
  · have hmp : R.map (biprod.map d (0 : A₁ ⟶ B₁)) ≫ R.map biprod.fst =
        R.map biprod.fst ≫ R.map d := by rw [← R.map_comp, ← R.map_comp, biprod.map_fst]
    rw [← Category.assoc (R.map _), ← Category.assoc (R.map _), hmp,
      Category.assoc (R.map biprod.fst) (R.map d) u₁, hu₁]
    dsimp [g₁]; simp only [Category.assoc, hec, Category.comp_id, sub_self]
  · rw [Category.assoc, hu₁d, comp_zero]
  · rw [← Category.assoc, ← R.map_comp,
      show (eK.inv ≫ kernel.ι d ≫ biprod.inl) ≫ (biprod.fst : A₀ ⊞ A₁ ⟶ A₀) =
        eK.inv ≫ kernel.ι d by simp, hu₀]
lemma abCaseAKill {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (R : C ⥤ D) [R.Additive] {P A₀ A₁ B₀ B₁ P₀ P₁ K₀ : C}
    (d : A₀ ⟶ B₀) (u : P ⟶ A₀) (hud : u ≫ d = 0) (hP₀ : IsZero P₀)
    (b₁ : R.obj (A₀ ⊞ A₁) ⟶ R.obj P₀) (b₂ : R.obj (B₀ ⊞ B₁) ⟶ R.obj P₁)
    (dp : P₀ ⟶ K₀) (ep : P₁ ⟶ K₀) (c₁ : R.obj (A₀ ⊞ A₁) ⟶ R.obj K₀) (ε : ℤ)
    (hb : b₁ ≫ R.map dp - ε • (R.map (biprod.map d (0 : A₁ ⟶ B₁)) ≫ b₂ ≫ R.map ep) = c₁) :
    R.map (u ≫ biprod.inl) ≫ c₁ = 0 := by
  have hz : b₁ = 0 := ((IsZero.iff_id_eq_zero _).mpr
    (by rw [← R.map_id, hP₀.eq_of_src (𝟙 _) 0, R.map_zero])).eq_of_tgt b₁ 0
  have hd0 : R.map (u ≫ biprod.inl) ≫ R.map (biprod.map d (0 : A₁ ⟶ B₁)) = 0 := by
    rw [← R.map_comp, Category.assoc, biprod.inl_map, ← Category.assoc, hud, zero_comp, R.map_zero]
  rw [← hb, hz, zero_comp, zero_sub, Preadditive.comp_neg, Preadditive.comp_zsmul,
    ← Category.assoc (R.map _), hd0, zero_comp, smul_zero, neg_zero]
lemma caseA_mem {x : E2} (hx : x ∈ WSet) : x ∈ nonZeroStalkSet (verdierDual 2 F I0) := by
  refine ⟨-4, ?_⟩
  obtain ⟨r₀, hr₀, hsub⟩ := box_sub isOpen_WSet hx
  let U₀ : Opens X0 := boxOpen x r₀
  have := or_add U₀
  let IU := resIR I0 U₀
  have h0in : Injective ((openRes U₀).obj (K0.X (-4))) :=
    Injective.of_iso (K0ResIso U₀ 0).symm (IU.injective 0)
  have h1eq : (1 : ℤ) + (-4) = ((1 : ℕ) : ℤ) - 4 := by omega
  have h1in : Injective ((openRes U₀).obj (K0.X (1 + (-4)))) :=
    Injective.of_iso ((K0ResIso U₀ 1).symm ≪≫
      eqToIso (congrArg (fun k => (openRes U₀).obj (K0.X k)) h1eq.symm)) (IU.injective 1)
  have hepi_d : Epi ((openRes U₀).map F1d) := by
    apply epi_of_stalk_epi; intro y
    let eS := srStIso U₀ y
    have : Epi ((stalkAt y.1).map F1d) :=
      (cokerF1d_exact y.1).epi_f ((cokerF1d_stalk_zero_of_W (hsub y.2)).eq_of_tgt _ 0)
    exact epi_of_comp_iso _ (eS.app F1X1)
      ((eS.hom.naturality F1d).symm ▸ epi_comp (eS.hom.app F1X0) ((stalkAt y.1).map F1d))
  let f0 : constC X0 ⟶ K0.X (-4) := I0.ι.f 0 ≫ (K0XIso 0).inv
  let tgt : (openRes U₀).obj (constC X0) ⟶ (openRes U₀).obj (K0.X (-4)) :=
    (openRes U₀).map (I0.ι.f 0) ≫ (K0ResIso U₀ 0).inv
  have htd0 : tgt ≫ (openRes U₀).map (K0.d (-4) (-4 + 1)) = 0 := by
    have hkd := K0Res_d U₀ 0 (rfl : (-4 : ℤ) = ((0 : ℕ) : ℤ) - 4) (by omega)
    rw [eqToHom_refl, Category.id_comp] at hkd
    have hzd : (openRes U₀).map (I0.ι.f 0) ≫ IU.cocomplex.d 0 1 = 0 :=
      ((openRes U₀).map_comp _ _).symm.trans
        ((congrArg (openRes U₀).map I0.ι_f_zero_comp_complex_d).trans (or_zero U₀ _ _))
    exact (Category.assoc _ (K0ResIso U₀ 0).inv _).trans
      ((congrArg _ ((congrArg _ hkd).trans ((K0ResIso U₀ 0).inv_hom_id_assoc _))).trans
        ((Category.assoc _ (IU.cocomplex.d 0 1) _).symm.trans
          ((congrArg (· ≫ _) hzd).trans zero_comp)))
  let e13 : K0.X (-4 + 1) ⟶ K0.X (1 + (-4)) := eqToHom (congrArg K0.X (add_comm (-4) 1))
  let e31 : K0.X (1 + (-4)) ⟶ K0.X (-4 + 1) := eqToHom (congrArg K0.X (add_comm 1 (-4)))
  have hdd0 : K0.d (-4) (-4 + 1) ≫ e13 ≫ K0.d (1 + (-4)) (1 + (-4 + 1)) = 0 :=
    (congrArg (K0.d (-4) (-4 + 1) ≫ ·)
      ((d_eqToHom_eq K0 (add_comm (-4) 1) rfl).trans
        (congrArg (e13 ≫ ·) (Category.comp_id _))).symm).trans (K0.d_comp_d _ _ _)
  obtain ⟨c₁, c₂, hc1, hc2, hinl⟩ := abCaseACoc (openRes U₀) (A₁ := F0Obj) (B₁ := zeroSh X0)
    F1d kernelF1dIso (sr_mono U₀ (kernel.ι F1d))
    (sr_exact U₀ ((ShortComplex.mk _ _ _).exact_of_f_is_kernel (kernelIsKernel F1d)))
    hepi_d h0in h1in tgt (K0.d (-4) (-4 + 1)) e13 e31 (K0.d (1 + (-4)) (1 + (-4 + 1)))
    (by rw [eqToHom_trans, eqToHom_refl]) htd0 hdd0
  let c₀ : dpMod (F1X0 ⊞ F0Obj) (F1X1 ⊞ zeroSh X0) U₀ (-4) := (c₁, c₂)
  have hcoc : dpD (F1X0 ⊞ F0Obj) (F1X1 ⊞ zeroSh X0) (biprod.map F1d 0) U₀ (-4) c₀ = 0 :=
    Prod.ext (by change c₁ ≫ _ - ((-4 : ℤ).negOnePow : ℤ) • _ = 0; rwa [pow_neg4, one_smul]) hc2
  refine dual_stalk_not_isZero _ _ _ x (-4) U₀ (mem_box x hr₀) c₀ hcoc fun U hU hxU =>
    ⟨U, le_rfl, hxU, fun b hb => ?_⟩
  have := or_add U
  let j0 : constC X0 ⟶ F1X0 ⊞ F0Obj := kernelF1dIso.inv ≫ kernel.ι F1d ≫ biprod.inl
  have hinl_kill : (openRes U).map j0 ≫
      (dpRes (F1X0 ⊞ F0Obj) (F1X1 ⊞ zeroSh X0) hU (-4) c₀).1 = 0 :=
    abCaseAKill (openRes U) F1d (kernelF1dIso.inv ≫ kernel.ι F1d)
      (by rw [Category.assoc, kernel.condition, comp_zero])
      (K0_neg_isZero (by omega : (-4 - 1 : ℤ) < -4)) b.1 b.2 _ _ _ _
      (congrArg Prod.fst (hb.trans (by rw [eqToHom_refl]; rfl)))
  have hres_tgt : (openRes U).map (I0.ι.f 0) ≫ (K0ResIso U 0).inv = 0 :=
    (((openRes U).map_comp _ _).symm.trans (rHom_map hU f0).symm).trans
      ((congrArg (rHom hU) (((openRes U₀).map_comp _ _).trans hinl.symm)).trans
        ((rHom_comp hU ((openRes U₀).map j0) c₁).trans
          ((congrArg (· ≫ _) (rHom_map hU j0)).trans hinl_kill)))
  have hι0 : (openRes U).map (I0.ι.f 0) = 0 :=
    (cancel_mono (K0ResIso U 0).inv).mp (hres_tgt.trans zero_comp.symm)
  have : Mono ((openRes U).map (I0.ι.f 0)) := sr_mono U (I0.ι.f 0)
  have hid0 : 𝟙 ((openRes U).obj (constC X0)) = 0 :=
    (cancel_mono ((openRes U).map (I0.ι.f 0))).mp
      ((Category.id_comp _).trans (hι0.trans zero_comp.symm))
  let xU : TopCat.of U := ⟨x, hxU⟩
  let ec : (stalkAt xU).obj ((openRes U).obj (constC X0)) ≅ cOne :=
    (srStIso U xU).app (constC X0) ≪≫
      (stalkAt x).mapIso (cIsoLC X0 cOne) ≪≫ lcStIso X0 cOne x
  have : ec.inv ≫ (stalkAt xU).map (𝟙 _) ≫ ec.hom = 0 := by
    rw [hid0, (stalkAt xU).map_zero, zero_comp, comp_zero]
  rw [(stalkAt xU).map_id, Category.id_comp, ec.inv_hom_id] at this
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (ConcreteCategory.congr_hom this (1 : ℂ))
noncomputable def orClIso {S : Set X0} (U : Opens X0) :
    (openRes U).obj (clPush S) ≅
      clPush ({y : TopCat.of U | y.1 ∈ S}) := by
  let SU : Set (TopCat.of U) := {y : TopCat.of U | y.1 ∈ S}
  let iS : TopCat.of S ⟶ X0 := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iSU : TopCat.of SU ⟶ TopCat.of U := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let e1 : (openRes U).obj (clPush S) ≅
      (openRes U).obj ((TopCat.Sheaf.pushforward CMod iS).obj (lcSh (TopCat.of S) cOne)) :=
    (openRes U).mapIso ((TopCat.Sheaf.pushforward CMod iS).mapIso
      (cIsoLC (TopCat.of S) cOne))
  let e3 : (TopCat.Sheaf.pushforward CMod iSU).obj (lcSh (TopCat.of SU) cOne) ≅
      clPush SU :=
    (TopCat.Sheaf.pushforward CMod iSU).mapIso
      (cIsoLC (TopCat.of SU) cOne).symm
  let e2 : (openRes U).obj
        ((TopCat.Sheaf.pushforward CMod iS).obj (lcSh (TopCat.of S) cOne)) ≅
      (TopCat.Sheaf.pushforward CMod iSU).obj (lcSh (TopCat.of SU) cOne) :=
    { hom := ObjectProperty.homMk
        { app := fun W =>
            let WS : Opens (TopCat.of S) := (Opens.map iS).obj (imOpen U W.unop)
            let WSU : Opens (TopCat.of SU) := (Opens.map iSU).obj W.unop
            ModuleCat.ofHom
              { toFun := fun (g : LocallyConstant WS cOne) =>
                  lcComap (fun (p : WSU) => (⟨⟨p.1.1.1, p.1.2⟩, ⟨p.1.1, p.2, rfl⟩⟩ : WS))
                    (((continuous_subtype_val.comp
                      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk
                      _) g
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
          naturality := fun _ _ _ => rfl }
      inv := ObjectProperty.homMk
        { app := fun W =>
            let WS : Opens (TopCat.of S) := (Opens.map iS).obj (imOpen U W.unop)
            let WSU : Opens (TopCat.of SU) := (Opens.map iSU).obj W.unop
            ModuleCat.ofHom
              { toFun := fun (g : LocallyConstant WSU cOne) =>
                  have hmem : ∀ p : WS,
                      (⟨⟨p.1.1, imOpen_le U W.unop p.2⟩, p.1.2⟩ : SU) ∈ WSU := fun p => by
                    rcases p.2 with ⟨z, hz, he⟩
                    exact (show z = ⟨p.1.1, imOpen_le U W.unop p.2⟩ from Subtype.ext he) ▸ hz
                  have hcont : Continuous (fun p : WS =>
                      (⟨⟨⟨p.1.1, imOpen_le U W.unop p.2⟩, p.1.2⟩, hmem p⟩ : WSU)) :=
                    (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
                      (fun p : WS => imOpen_le U W.unop p.2)).subtype_mk
                      (fun p : WS => p.1.2)).subtype_mk hmem
                  lcComap _ hcont g
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
          naturality := fun _ _ _ => rfl }
      hom_inv_id := by
        apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W
        exact ModuleCat.hom_ext (LinearMap.ext fun _ => LocallyConstant.ext fun _ => rfl)
      inv_hom_id := by
        apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W
        exact ModuleCat.hom_ext (LinearMap.ext fun _ => LocallyConstant.ext fun _ => rfl) }
  exact e1 ≪≫ e2 ≪≫ e3
noncomputable def hcObjIso {Y : TopCat.{0}} {A B : CSheaf Y} (e : A ≅ B)
    (I : InjectiveResolution (constC Y)) : homC A I ≅ homC B I :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q =>
      { hom := ModuleCat.ofHom
          { toFun := fun φ => e.inv ≫ φ
            map_add' := fun a b => Preadditive.comp_add _ _ _ e.inv a b
            map_smul' := fun c a => Linear.comp_smul _ _ _ e.inv c a }
        inv := ModuleCat.ofHom
          { toFun := fun φ => e.hom ≫ φ
            map_add' := fun a b => Preadditive.comp_add _ _ _ e.hom a b
            map_smul' := fun c a => Linear.comp_smul _ _ _ e.hom c a }
        hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun φ => Iso.hom_inv_id_assoc e φ)
        inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun φ => Iso.inv_hom_id_assoc e φ) })
    (fun p q h => by
      subst h; apply ModuleCat.hom_ext; apply LinearMap.ext; intro (φ : A ⟶ I.cocomplex.X p)
      show (homC B I).d p (p + 1) (e.inv ≫ φ) = e.inv ≫ (homC A I).d p (p + 1) φ
      rw [hc_d B I p (e.inv ≫ φ), hc_d A I p φ, Category.assoc])
lemma abModExact (H : CochainComplex CMod ℕ) (q : ℕ) (hz : IsZero (H.homology (q + 1)))
    (φ : H.X (q + 1)) (hφ : H.d (q + 1) (q + 2) φ = 0) :
    ∃ ψ : H.X q, H.d q (q + 1) ψ = φ := by
  let φH : cOne ⟶ H.X (q + 1) := ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ φ)
  have hφH : φH ≫ H.d (q + 1) (q + 2) = 0 := ModuleCat.hom_ext (LinearMap.ext_ring (by
    change H.d (q + 1) (q + 2) ((1 : ℂ) • φ) = 0; rw [one_smul]; exact hφ))
  have hn := (ComplexShape.up ℕ).next_eq' (upRel (q + 1))
  let z : H.cycles (q + 1) := (H.liftCycles φH (q + 2) hn hφH) (1 : ℂ)
  obtain ⟨ψ, hψ⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (toCycles_exact H q (q + 1) (upRel q)) z (eq_isZ hz _ 0)
  exact ⟨ψ, (ConcreteCategory.congr_hom (H.toCycles_i q (q + 1)) ψ).symm.trans
    ((congrArg (H.iCycles (q + 1)) hψ).trans
      ((ConcreteCategory.congr_hom (H.liftCycles_i φH (q + 2) hn hφH) (1 : ℂ)).trans
        (one_smul ℂ φ)))⟩
lemma abModZero0 (H : CochainComplex CMod ℕ) (hz : IsZero (H.homology 0))
    (φ : H.X 0) (hφ : H.d 0 1 φ = 0) : φ = 0 := by
  let φH : cOne ⟶ H.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ φ)
  have hφH : φH ≫ H.d 0 1 = 0 := ModuleCat.hom_ext (LinearMap.ext_ring (by
    change H.d 0 1 ((1 : ℂ) • φ) = 0; rw [one_smul]; exact hφ))
  have hn := (ComplexShape.up ℕ).next_eq' (upRel 0)
  let z : H.cycles 0 := (H.liftCycles φH 1 hn hφH) (1 : ℂ)
  exact ((ConcreteCategory.congr_hom (H.liftCycles_i φH 1 hn hφH) (1 : ℂ)).trans
    (one_smul ℂ φ)).symm.trans
    ((congrArg (H.iCycles 0) (eq_isZ (IsZero.of_iso hz H.isoHomologyπ₀) z 0)).trans (map_zero _))
lemma hc_exact {Y : TopCat.{0}} (A : CSheaf Y)
    (I : InjectiveResolution (constC Y)) (q : ℕ)
    (hz : IsZero ((homC A I).homology (q + 1)))
    (φ : A ⟶ I.cocomplex.X (q + 1)) (hφ : φ ≫ I.cocomplex.d (q + 1) (q + 2) = 0) :
    ∃ ψ : A ⟶ I.cocomplex.X q, ψ ≫ I.cocomplex.d q (q + 1) = φ := by
  obtain ⟨ψ, hψ⟩ := abModExact (homC A I) q hz φ ((hc_d A I (q + 1) φ).trans hφ)
  exact ⟨ψ, (hc_d A I q ψ).symm.trans hψ⟩
lemma hc_zero0 {Y : TopCat.{0}} (A : CSheaf Y)
    (I : InjectiveResolution (constC Y))
    (hz : IsZero ((homC A I).homology 0))
    (φ : A ⟶ I.cocomplex.X 0) (hφ : φ ≫ I.cocomplex.d 0 1 = 0) : φ = 0 :=
  abModZero0 (homC A I) hz φ ((hc_d A I 0 φ).trans hφ)
noncomputable def resComplexRestrictIso (U : Opens X0) (O : Opens (TopCat.of U)) :
    resC (resIR I0 U) O ≅ resC I0 (imOpen U O) :=
  Iso.refl _
lemma box_rc_z (c : E2) {r : ℝ} (hr : 0 < r) (q : ℕ) :
    IsZero ((resC (resIR I0 (boxOpen c r)) ⊤).homology (q + 1)) := by
  have heq : imOpen (boxOpen c r) ⊤ = boxOpen c r := Opens.ext (by
    ext y; exact ⟨fun ⟨z, _, h⟩ => h ▸ z.2, fun hy => ⟨⟨y, hy⟩, trivial, rfl⟩⟩)
  exact IsZero.of_iso
    (sheafH_starShaped_succ (isOpen_boxSet c r)
      (isStarShaped_of_convex (conv_box c r) (mem_box c hr)) q)
    (HomologicalComplex.homologyMapIso (rcEqIso I0 heq) (q + 1) ≪≫
      resComplexIsoOpen I0 (boxOpen c r) (q + 1))
lemma eqToHom_dualPairMod {A B : CSheaf X0} {U : Opens X0} {k₁ k₂ : ℤ} (hk : k₁ = k₂)
    (p : dpMod A B U k₁) :
    (eqToHom (congrArg (dpMod A B U) hk)) p =
      (p.1 ≫ (openRes U).map (eqToHom (congrArg K0.X hk)),
       p.2 ≫ (openRes U).map (eqToHom (congrArg (fun t => K0.X (1 + t)) hk))) := by
  subst hk
  refine Prod.ext ?_ ?_
  · exact ((congrArg (p.1 ≫ ·) ((openRes U).map_id _)).trans (Category.comp_id p.1)).symm
  · exact ((congrArg (p.2 ≫ ·) ((openRes U).map_id _)).trans (Category.comp_id p.2)).symm
lemma or_isZ (U : Opens X0) {G : CSheaf X0} (hG : IsZero G) :
    IsZero ((openRes U).obj G) :=
  (IsZero.iff_id_eq_zero _).mpr
    (((openRes U).map_id G).symm.trans
      ((congrArg (openRes U).map (hG.eq_of_src (𝟙 G) 0)).trans (or_zero U G G)))
noncomputable def abMapKerIso {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (R : C ⥤ D) [R.Additive] {A B : C} (f : A ⟶ B)
    (hm : Mono (R.map (kernel.ι f)))
    (hx : ((ShortComplex.mk (kernel.ι f) f (kernel.condition f)).map R).Exact) :
    kernel (R.map f) ≅ R.obj (kernel f) := by
  let limK := @ShortComplex.Exact.fIsKernel _ _ _ _ _ hx hm
  have hc : R.map (kernel.ι f) ≫ R.map f = 0 := by
    rw [← R.map_comp, kernel.condition, R.map_zero]
  obtain ⟨φ, hφ⟩ := KernelFork.IsLimit.lift' limK (kernel.ι (R.map f))
    (kernel.condition (R.map f))
  let ψ : R.obj (kernel f) ⟶ kernel (R.map f) := kernel.lift (R.map f) (R.map (kernel.ι f)) hc
  exact
    { hom := φ
      inv := ψ
      hom_inv_id := (cancel_mono (kernel.ι (R.map f))).mp
        ((Category.assoc φ ψ _).trans ((congrArg (φ ≫ ·) (kernel.lift_ι _ _ hc)).trans
          (hφ.trans (Category.id_comp _).symm)))
      inv_hom_id := (@cancel_mono _ _ _ _ _ _ hm).mp
        ((Category.assoc ψ φ _).trans ((congrArg (ψ ≫ ·) hφ).trans
          ((kernel.lift_ι _ _ hc).trans (Category.id_comp _).symm))) }
noncomputable def abMapCokIso {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (R : C ⥤ D) [R.Additive] {A B : C} (f : A ⟶ B)
    (he : Epi (R.map (cokernel.π f)))
    (hx : ((ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).map R).Exact) :
    cokernel (R.map f) ≅ R.obj (cokernel f) := by
  let colimQ := @ShortComplex.Exact.gIsCokernel _ _ _ _ _ hx he
  have hc : R.map f ≫ R.map (cokernel.π f) = 0 := by
    rw [← R.map_comp, cokernel.condition, R.map_zero]
  let φ : cokernel (R.map f) ⟶ R.obj (cokernel f) :=
    cokernel.desc (R.map f) (R.map (cokernel.π f)) hc
  obtain ⟨ψ, hψ⟩ := CokernelCofork.IsColimit.desc' colimQ (cokernel.π (R.map f))
    (cokernel.condition (R.map f))
  exact
    { hom := φ
      inv := ψ
      hom_inv_id := (cancel_epi (cokernel.π (R.map f))).mp
        ((cokernel.π_desc_assoc _ _ hc ψ).trans (hψ.trans (Category.comp_id _).symm))
      inv_hom_id := (@cancel_epi _ _ _ _ _ _ he).mp
        ((Category.assoc _ ψ φ).symm.trans ((congrArg (· ≫ φ) hψ).trans
          ((cokernel.π_desc _ _ hc).trans (Category.comp_id _).symm))) }
lemma abInrKill {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (R : C ⥤ D) [R.Additive] {A₀ A₁ B₀ B₁ P₀ P₁ K₁ : C}
    (d : A₀ ⟶ B₀) (b₁ : R.obj (A₀ ⊞ A₁) ⟶ R.obj P₀) (b₂ : R.obj (B₀ ⊞ B₁) ⟶ R.obj P₁)
    (dp : P₀ ⟶ K₁) (e₁ : P₁ ⟶ K₁) (ε : ℤ) :
    R.map (biprod.inr : A₁ ⟶ A₀ ⊞ A₁) ≫
      (b₁ ≫ R.map dp - ε • (R.map (biprod.map d (0 : A₁ ⟶ B₁)) ≫ b₂ ≫ R.map e₁)) =
      (R.map biprod.inr ≫ b₁) ≫ R.map dp := by
  have h0 : R.map (biprod.inr : A₁ ⟶ A₀ ⊞ A₁) ≫ R.map (biprod.map d (0 : A₁ ⟶ B₁)) = 0 := by
    rw [← R.map_comp, biprod.inr_map, zero_comp, R.map_zero]
  rw [Preadditive.comp_sub, Preadditive.comp_zsmul, Category.assoc,
    ← Category.assoc (R.map biprod.inr) (R.map _), h0, zero_comp, smul_zero, sub_zero]
noncomputable def orKerIso (U : Opens X0) :
    kernel ((openRes U).map F1d) ≅ constC (TopCat.of U) :=
  have := or_add U
  abMapKerIso (openRes U) F1d (sr_mono U (kernel.ι F1d))
    (sr_exact U ((ShortComplex.mk _ _ _).exact_of_f_is_kernel (kernelIsKernel F1d))) ≪≫
    (openRes U).mapIso kernelF1dIso ≪≫ srCIso U
lemma dual_F0_retract_not_isZero (x : X0) (m : ℤ) (U₀ : Opens X0) (hx₀ : x ∈ U₀)
    (φ₀ : (openRes U₀).obj F0Obj ⟶ (openRes U₀).obj (K0.X m))
    (hcoc : φ₀ ≫ (openRes U₀).map (K0.d m (m + 1)) = 0)
    (hnob : ∀ (U : Opens X0) (hU : U ≤ U₀), x ∈ U →
      ∃ (V : Opens X0) (hV : V ≤ U), x ∈ V ∧
        ∀ ψ : (openRes V).obj F0Obj ⟶ (openRes V).obj (K0.X (m - 1)),
          ψ ≫ (openRes V).map (K0.d (m - 1) (m - 1 + 1)) ≠
            (dpRes F0Obj (zeroSh X0) (hV.trans hU) m (φ₀, 0)).1 ≫
              (openRes V).map (eqToHom (congrArg K0.X (sub_add_cancel m 1).symm))) :
    ¬ IsZero ((stalkAt x).obj ((verdierDual 2 F I0).homology m)) := by
  let cF : dpMod (F1X0 ⊞ F0Obj) (F1X1 ⊞ zeroSh X0) U₀ m :=
    ((openRes U₀).map (biprod.snd : F1X0 ⊞ F0Obj ⟶ F0Obj) ≫ φ₀, 0)
  have hcocF : dpD (F1X0 ⊞ F0Obj) (F1X1 ⊞ zeroSh X0) (biprod.map F1d 0) U₀ m cF = 0 :=
    Prod.ext
      (by show ((openRes U₀).map biprod.snd ≫ φ₀) ≫ (openRes U₀).map (K0.d m (m + 1)) -
            (m.negOnePow : ℤ) • (_ ≫ (0 : _) ≫ _) = 0
          rw [Category.assoc, hcoc, comp_zero, zero_comp, comp_zero, smul_zero, sub_self])
      zero_comp
  refine dual_stalk_not_isZero _ _ _ x m U₀ hx₀ cF hcocF fun U hU hxU => ?_
  obtain ⟨V, hV, hxV, hno⟩ := hnob U hU hxU
  refine ⟨V, hV, hxV, fun b hb => hno ((openRes V).map biprod.inr ≫ b.1) ?_⟩
  have := or_add V
  have hL := abInrKill (openRes V) (A₁ := F0Obj) (B₁ := zeroSh X0) F1d b.1 b.2
    (K0.d (m - 1) (m - 1 + 1)) (eqToHom (congrArg K0.X (add_comm 1 (m - 1))))
    ((m - 1).negOnePow : ℤ)
  have hres : (openRes V).map (biprod.inr : F0Obj ⟶ F1X0 ⊞ F0Obj) ≫
      (dpRes (F1X0 ⊞ F0Obj) (F1X1 ⊞ zeroSh X0) (hV.trans hU) m cF).1 =
      (dpRes F0Obj (zeroSh X0) (hV.trans hU) m (φ₀, 0)).1 := by
    change (openRes V).map biprod.inr ≫
      rHom (hV.trans hU) ((openRes U₀).map (biprod.snd : F1X0 ⊞ F0Obj ⟶ F0Obj) ≫ φ₀) =
      rHom (hV.trans hU) φ₀
    rw [rHom_comp, rHom_map, ← Category.assoc, ← (openRes V).map_comp, biprod.inr_snd,
      (openRes V).map_id, Category.id_comp]
  exact hL.symm.trans ((congrArg ((openRes V).map biprod.inr ≫ ·)
    ((congrArg Prod.fst hb).trans (congrArg Prod.fst
      (eqToHom_dualPairMod (sub_add_cancel m 1).symm _)))).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hres)))
lemma openRes_constToClosedPush (S : Set X0) (U : Opens X0) :
    toClPush ({y : TopCat.of U | y.1 ∈ S}) ≫ (orClIso U).inv =
      (srCIso U).inv ≫ (openRes U).map (toClPush S) := by
  let SU : Set (TopCat.of U) := {y : TopCat.of U | y.1 ∈ S}
  let iS : TopCat.of S ⟶ X0 := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iSU : TopCat.of SU ⟶ TopCat.of U := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  refine (cancel_mono (orClIso (S := S) U).hom).mp ?_
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hcS : toClPush S =
      (TopCat.Sheaf.pullbackPushforwardAdjunction CMod iS).homEquiv _ _
        (pbCIso iS).hom := rfl
  have hcSU : toClPush SU =
      (TopCat.Sheaf.pullbackPushforwardAdjunction CMod iSU).homEquiv _ _
        (pbCIso iSU).hom := rfl
  let a := (cIsoLC (TopCat.of U) cOne).hom
  let b := (srLCIso U cOne).inv
  let c1 := (openRes U).map (cIsoLC X0 cOne).inv
  let c2 := (openRes U).map (cIsoLC X0 cOne).hom
  let d := (openRes U).map (lcPbMap iS cOne)
  let g1 := (openRes U).map
    ((TopCat.Sheaf.pushforward CMod iS).map (cIsoLC (TopCat.of S) cOne).inv)
  let g2 := (openRes U).map
    ((TopCat.Sheaf.pushforward CMod iS).map (cIsoLC (TopCat.of S) cOne).hom)
  let e3 := (TopCat.Sheaf.pushforward CMod iSU).map (cIsoLC (TopCat.of SU) cOne).inv
  let e2h : (openRes U).obj ((TopCat.Sheaf.pushforward CMod iS).obj (lcSh (TopCat.of S) cOne)) ⟶
      (TopCat.Sheaf.pushforward CMod iSU).obj (lcSh (TopCat.of SU) cOne) :=
    ObjectProperty.homMk
      { app := fun W =>
          let WS : Opens (TopCat.of S) := (Opens.map iS).obj (imOpen U W.unop)
          let WSU : Opens (TopCat.of SU) := (Opens.map iSU).obj W.unop
          ModuleCat.ofHom
            { toFun := fun (g : LocallyConstant WS cOne) =>
                lcComap (fun (p : WSU) => (⟨⟨p.1.1.1, p.1.2⟩, ⟨p.1.1, p.2, rfl⟩⟩ : WS))
                  (((continuous_subtype_val.comp
                    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk
                    _) g
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
        naturality := fun _ _ _ => rfl }
  have hmapS : (openRes U).map (toClPush S) = c2 ≫ d ≫ g1 :=
    (congrArg (openRes U).map (hcS.trans (pbC_adj iS))).trans
      (((openRes U).map_comp (cIsoLC X0 cOne).hom _).trans
        (congrArg _ ((openRes U).map_comp (lcPbMap iS cOne) _)))
  have hsr : (srCIso U).inv = (a ≫ b) ≫ c1 := rfl
  have hor : (orClIso (S := S) U).hom = g2 ≫ e2h ≫ e3 := rfl
  have hcan1 : c1 ≫ c2 = 𝟙 _ :=
    ((openRes U).map_comp _ _).symm.trans
      ((congrArg (openRes U).map (Iso.inv_hom_id _)).trans ((openRes U).map_id _))
  have hcanS : g1 ≫ g2 = 𝟙 _ :=
    ((openRes U).map_comp _ _).symm.trans
      ((congrArg (openRes U).map
        (((TopCat.Sheaf.pushforward CMod iS).map_comp _ _).symm.trans
          ((congrArg (TopCat.Sheaf.pushforward CMod iS).map (Iso.inv_hom_id _)).trans
            ((TopCat.Sheaf.pushforward CMod iS).map_id _)))).trans
        ((openRes U).map_id _))
  have hmid : lcPbMap iSU cOne = b ≫ d ≫ e2h :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
      ModuleCat.hom_ext (LinearMap.ext fun _ => LocallyConstant.ext fun _ => rfl)))
  have halg : a ≫ lcPbMap iSU cOne ≫ e3 =
      (((a ≫ b) ≫ c1) ≫ (c2 ≫ d ≫ g1)) ≫ g2 ≫ e2h ≫ e3 := by
    rw [hmid]
    simp only [Category.assoc]
    rw [← Category.assoc c1 c2, hcan1, Category.id_comp,
      ← Category.assoc g1 g2, hcanS, Category.id_comp]
  exact ((hcSU.trans (pbC_adj iSU)).trans halg).trans
    (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) hsr.symm hmapS.symm) hor.symm)
lemma resMap_top_app {G₁ G₂ : CSheaf X0} {U₁ U₂ : Opens X0} (h : U₁ ≤ U₂)
    (ψ : (openRes U₂).obj G₁ ⟶ (openRes U₂).obj G₂) :
    let W' : Opens (TopCat.of U₂) :=
      ⟨Subtype.val ⁻¹' (imOpen U₁ ⊤ : Set X0), (imOpen U₁ ⊤).2.preimage continuous_subtype_val⟩
    let heq : imOpen U₂ W' = imOpen U₁ ⊤ := Opens.ext (Set.ext fun _ =>
      ⟨fun ⟨_, ⟨w, _, hw⟩, hz⟩ => hz ▸ hw ▸ ⟨w, trivial, rfl⟩,
       fun ⟨w, _, hw⟩ => hw ▸ ⟨⟨w.1, h w.2⟩, ⟨w, trivial, rfl⟩, rfl⟩⟩)
    (rHom h ψ).hom.app (op ⊤) =
    G₁.obj.map (homOfLE (le_of_eq heq)).op ≫ ψ.hom.app (op W') ≫
      G₂.obj.map (homOfLE (le_of_eq heq.symm)).op := by
  intro W' heq
  let FV := (U₂.sheafEquivOver (A := CMod)).functor
  let ψ' : FV.obj (G₁.over U₂) ⟶ FV.obj (G₂.over U₂) := ψ
  let α := FV.preimage ψ'
  let O₁ : Over U₂ := (Over.map (homOfLE h)).obj (U₁.overEquivalence.inverse.obj ⊤)
  let O₂ : Over U₂ := U₂.overEquivalence.inverse.obj W'
  let iO : O₂ ⟶ O₁ := Over.homMk (homOfLE (le_of_eq heq))
  have hnat : G₁.obj.map iO.left.op ≫ α.hom.app (op O₂) =
      α.hom.app (op O₁) ≫ G₂.obj.map iO.left.op := α.hom.naturality iO.op
  have happ : α.hom.app (op O₂) = ψ.hom.app (op W') :=
    congrArg (fun t : (openRes U₂).obj G₁ ⟶ (openRes U₂).obj G₂ => t.hom.app (op W'))
      (FV.map_preimage ψ')
  have hcan : G₂.obj.map (homOfLE (le_of_eq heq)).op ≫
      G₂.obj.map (homOfLE (le_of_eq heq.symm)).op = 𝟙 _ :=
    ((G₂.obj.map_comp _ _).symm.trans
      (congrArg G₂.obj.map (Subsingleton.elim _ _))).trans (G₂.obj.map_id _)
  exact (Category.comp_id (α.hom.app (op O₁))).symm.trans
    ((congrArg _ hcan.symm).trans
      ((Category.assoc (α.hom.app (op O₁)) _ _).symm.trans
        ((congrArg (· ≫ _) (hnat.symm.trans (congrArg _ happ))).trans
          (Category.assoc _ _ _))))
lemma closedPushRes_comm {U₁ U₂ : Opens X0} (hV1 : U₁ ≤ U₂) (S : Set X0) (J : CSheaf X0)
    (φ : clPush ({y : TopCat.of U₂ | y.1 ∈ S}) ⟶ (openRes U₂).obj J) :
    foEquiv ⊤ ((openRes U₁).obj J)
      ((foTopIso (TopCat.of U₁)).hom ≫
        toClPush ({y : TopCat.of U₁ | y.1 ∈ S}) ≫
        (orClIso U₁).inv ≫ rHom hV1 ((orClIso U₂).hom ≫ φ)) =
    J.obj.map (homOfLE (show imOpen U₁ ⊤ ≤ imOpen U₂ ⊤ from
        fun _ ⟨z, _, hz⟩ => hz ▸ ⟨⟨z.1, hV1 z.2⟩, trivial, rfl⟩)).op
      (foEquiv ⊤ ((openRes U₂).obj J)
        ((foTopIso (TopCat.of U₂)).hom ≫
          toClPush ({y : TopCat.of U₂ | y.1 ∈ S}) ≫ φ)) := by
  have hconst : ∀ W : Opens X0,
      (foTopIso (TopCat.of W)).hom ≫
        toClPush ({y : TopCat.of W | y.1 ∈ S}) ≫
        (orClIso W).inv =
      (foTopIso (TopCat.of W)).hom ≫
        (srCIso W).inv ≫
        (openRes W).map (toClPush S) := fun W =>
    congrArg ((foTopIso _).hom ≫ ·) (openRes_constToClosedPush S W)
  let e2 : (openRes U₂).obj (clPush S) ≅
      clPush ({y : TopCat.of U₂ | y.1 ∈ S}) := orClIso U₂
  rw [← Category.assoc (toClPush _),
    ← Category.assoc (foTopIso _).hom, hconst U₁, Category.assoc, Category.assoc]
  have hcomp := (rHom_comp hV1 ((openRes U₂).map (toClPush S)) (e2.hom ≫ φ)).trans
    (congrArg (· ≫ _) (rHom_map hV1 (toClPush S)))
  rw [← hcomp]
  have heq2 : (foTopIso (TopCat.of U₂)).hom ≫
      toClPush ({y : TopCat.of U₂ | y.1 ∈ S}) ≫ φ =
      (foTopIso _).hom ≫ (srCIso U₂).inv ≫
        (openRes U₂).map (toClPush S) ≫ e2.hom ≫ φ := by
    simpa only [e2, Category.assoc, Iso.inv_hom_id_assoc] using
      congrArg (· ≫ e2.hom ≫ φ) (hconst U₂)
  rw [heq2]
  let ψ2 := (openRes U₂).map (toClPush S) ≫ e2.hom ≫ φ
  let ψ1 := rHom hV1 ψ2
  let unitS : ∀ W : Opens X0, (constC X0).obj.obj (op (imOpen W ⊤)) :=
    fun _ => (cIsoLC X0 cOne).inv.hom.app _ (lcCt _ (1 : ℂ))
  have hfe : ∀ (W : Opens X0) (ψ : (openRes W).obj (constC X0) ⟶ (openRes W).obj J),
      foEquiv ⊤ ((openRes W).obj J)
        ((foTopIso (TopCat.of W)).hom ≫ (srCIso W).inv ≫ ψ) =
        ψ.hom.app (op ⊤) (unitS W) := fun W ψ => by
    have h2 : foEquiv ⊤ ((openRes W).obj J)
        ((foTopIso (TopCat.of W)).hom ≫ (srCIso W).inv ≫ ψ) =
        ψ.hom.app (op ⊤) ((srCIso W).inv.hom.app (op ⊤)
          (foEquiv ⊤ _ (foTopIso (TopCat.of W)).hom)) := rfl
    rw [h2]; refine congrArg (ψ.hom.app (op ⊤)) ?_
    have h3 : (cIsoLC (TopCat.of W) cOne).hom.hom.app (op ⊤)
        (foEquiv ⊤ (constC (TopCat.of W)) (foTopIso (TopCat.of W)).hom) =
        lcCt ⊤ (1 : ℂ) := by
      have hfr : foEquiv ⊤ (constC (TopCat.of W))
          (foTopIso (TopCat.of W)).hom =
          (cIsoLC (TopCat.of W) cOne).inv.hom.app (op ⊤)
            (lcCt ⊤ (1 : ℂ)) :=
        (foEquiv ⊤ (constC (TopCat.of W))).apply_symm_apply _
      rw [hfr]
      exact ConcreteCategory.congr_hom
        (congrArg (fun t : lcSh (TopCat.of W) cOne ⟶ _ => t.hom.app (op ⊤))
          (cIsoLC (TopCat.of W) cOne).inv_hom_id) _
    change (cIsoLC X0 cOne).inv.hom.app _
      ((srLCIso W cOne).inv.hom.app (op ⊤)
        ((cIsoLC (TopCat.of W) cOne).hom.hom.app (op ⊤) _)) = _
    rw [h3]; rfl
  rw [hfe U₁ ψ1, hfe U₂ ψ2]
  exact (ConcreteCategory.congr_hom (resMap_top_app hV1 ψ2) (unitS U₁)).trans (by
  let W' : Opens (TopCat.of U₂) :=
    ⟨Subtype.val ⁻¹' (imOpen U₁ ⊤ : Set X0), (imOpen U₁ ⊤).2.preimage continuous_subtype_val⟩
  have heqW : imOpen U₂ W' = imOpen U₁ ⊤ := Opens.ext (Set.ext fun _ =>
    ⟨fun ⟨_, ⟨w, _, hw⟩, hz⟩ => hz ▸ hw ▸ ⟨w, trivial, rfl⟩,
     fun ⟨w, _, hw⟩ => hw ▸ ⟨⟨w.1, hV1 w.2⟩, ⟨w, trivial, rfl⟩, rfl⟩⟩)
  have hleW' : W' ≤ ⊤ := le_top
  have himW' : imOpen U₂ W' ≤ imOpen U₂ ⊤ := fun _ ⟨z, _, hz⟩ => ⟨z, trivial, hz⟩
  have hnatψ : ψ2.hom.app (op W')
      (((openRes U₂).obj (constC X0)).obj.map (homOfLE hleW').op (unitS U₂)) =
      J.obj.map (homOfLE himW').op (ψ2.hom.app (op ⊤) (unitS U₂)) :=
    ConcreteCategory.congr_hom (ψ2.hom.naturality (homOfLE hleW').op) (unitS U₂)
  have hu1 : (constC X0).obj.map (homOfLE (le_of_eq heqW)).op (unitS U₁) =
      ((openRes U₂).obj (constC X0)).obj.map (homOfLE hleW').op (unitS U₂) :=
    ((ConcreteCategory.congr_hom
      ((cIsoLC X0 cOne).inv.hom.naturality (homOfLE (le_of_eq heqW)).op)
      (lcCt _ (1 : ℂ))).symm).trans
      (ConcreteCategory.congr_hom
        ((cIsoLC X0 cOne).inv.hom.naturality (homOfLE himW').op)
        (lcCt _ (1 : ℂ)))
  show J.obj.map (homOfLE (le_of_eq heqW.symm)).op
    (ψ2.hom.app (op W') ((constC X0).obj.map (homOfLE (le_of_eq heqW)).op (unitS U₁))) = _
  rw [hu1, hnatψ]
  exact (ConcreteCategory.congr_hom
    (J.obj.map_comp (homOfLE himW').op (homOfLE (le_of_eq heqW.symm)).op) _).symm.trans
    (ConcreteCategory.congr_hom (congrArg J.obj.map (Subsingleton.elim _ _)) _))
noncomputable def closedPushHomRes {U₁ U₂ : Opens X0} (hV1 : U₁ ≤ U₂) (S : Set X0) :
    homC (clPush ({y : TopCat.of U₂ | y.1 ∈ S})) (resIR I0 U₂) ⟶
      homC (clPush ({y : TopCat.of U₁ | y.1 ∈ S})) (resIR I0 U₁) where
  f q := ModuleCat.ofHom
    { toFun := fun φ => (orClIso U₁).inv ≫ rHom hV1 ((orClIso U₂).hom ≫ φ)
      map_add' := fun a₁ a₂ =>
        (congrArg (fun t => (orClIso U₁).inv ≫ rHom hV1 t)
          (Preadditive.comp_add _ _ _ (orClIso U₂).hom a₁ a₂)).trans
          ((congrArg ((orClIso U₁).inv ≫ ·) (map_add (rHom hV1) _ _)).trans
            (Preadditive.comp_add _ _ _ (orClIso U₁).inv _ _))
      map_smul' := fun c a =>
        (congrArg (fun t => (orClIso U₁).inv ≫ rHom hV1 t)
          (Linear.comp_smul _ _ _ (orClIso U₂).hom c a)).trans
          ((congrArg ((orClIso U₁).inv ≫ ·) (map_smul (rHom hV1) c _)).trans
            (Linear.comp_smul _ _ _ (orClIso U₁).inv c _)) }
  comm' p q h := by
    subst h; apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
    have hs := (rHom_comp hV1 ((orClIso U₂).hom ≫ φ)
        ((openRes U₂).map (I0.cocomplex.d p (p + 1)))).trans
      (congrArg (_ ≫ ·) (rHom_map hV1 (I0.cocomplex.d p (p + 1))))
    exact (hc_d _ _ p _).trans ((Category.assoc _ _ _).trans
      (congrArg ((orClIso U₁).inv ≫ ·) (hs.symm.trans (congrArg (rHom hV1)
        ((Category.assoc _ φ _).trans (congrArg ((orClIso U₂).hom ≫ ·) (hc_d _ _ p φ).symm))))))
noncomputable def closedPushExcMap {U₁ U₂ : Opens X0} (hV1 : U₁ ≤ U₂) {S : Set X0}
    (hS : IsClosed S) :
    excSC (resIR I0 U₂) {y : TopCat.of U₂ | y.1 ∈ S}
        (hS.preimage continuous_subtype_val) ⟶
      excSC (resIR I0 U₁) {y : TopCat.of U₁ | y.1 ∈ S}
        (hS.preimage continuous_subtype_val) where
  τ₁ := closedPushHomRes hV1 S
  τ₂ := rcMap I0 (fun _ ⟨z, _, hz⟩ => hz ▸ ⟨⟨z.1, hV1 z.2⟩, trivial, rfl⟩)
  τ₃ := rcMap I0 (fun _ ⟨z, hnz, hz⟩ => hz ▸ ⟨⟨z.1, hV1 z.2⟩, hnz, rfl⟩)
  comm₁₂ := HomologicalComplex.Hom.ext (funext fun q =>
    ModuleCat.hom_ext (LinearMap.ext fun φ => closedPushRes_comm hV1 S (I0.cocomplex.X q) φ))
  comm₂₃ := HomologicalComplex.Hom.ext (funext fun q =>
    ((I0.cocomplex.X q).obj.map_comp _ _).symm.trans
      ((congrArg _ (Subsingleton.elim _ _)).trans ((I0.cocomplex.X q).obj.map_comp _ _)))
lemma abCpZero {C : Type*} [Category* C] {F₁ P₁ K₃ K₄ I₃ I₄ : C}
    (eP : F₁ ≅ P₁) (e3 : K₃ ≅ I₃) (e4 : K₄ ≅ I₄)
    (b : F₁ ⟶ K₃) (dK : K₃ ⟶ K₄) (dI : I₃ ⟶ I₄) (rφ : F₁ ⟶ I₄) (e0 : K₄ ⟶ K₄)
    (he0 : e0 = 𝟙 K₄) (hd : dK = e3.hom ≫ dI ≫ e4.inv)
    (hb : b ≫ dK = (rφ ≫ e4.inv) ≫ e0) :
    (eP.inv ≫ b ≫ e3.hom) ≫ dI = eP.inv ≫ rφ := by
  rw [he0, Category.comp_id, hd, ← Category.assoc, ← Category.assoc, cancel_mono e4.inv] at hb
  rw [Category.assoc, Category.assoc, ← Category.assoc b, hb]
lemma closedPushHomRes_zero_class {U₁ U₂ : Opens X0} (hV1 : U₁ ≤ U₂)
    (z₁ : (homC (clPush ({y : TopCat.of U₂ | y.1 ∈ ptSet})) (resIR I0 U₂)).cycles 4)
    (b1 : (openRes U₁).obj F0Obj ⟶ (openRes U₁).obj (K0.X (0 - 1)))
    (hb1 : b1 ≫ (openRes U₁).map (K0.d (0 - 1) (0 - 1 + 1)) =
      (dpRes F0Obj (zeroSh X0) hV1 0
        ((orClIso U₂).hom ≫
          (homC (clPush ({y : TopCat.of U₂ | y.1 ∈ ptSet})) (resIR I0 U₂)).iCycles 4 z₁ ≫
          (K0ResIso U₂ 4).inv, 0)).1 ≫
      (openRes U₁).map (eqToHom (congrArg K0.X (sub_add_cancel (0 : ℤ) 1).symm))) :
    HomologicalComplex.homologyMap (closedPushHomRes hV1 ptSet) 4
      ((homC (clPush ({y : TopCat.of U₂ | y.1 ∈ ptSet})) (resIR I0 U₂)).homologyπ 4 z₁) = 0 := by
  let φ₁ := (homC (clPush ({y : TopCat.of U₂ | y.1 ∈ ptSet})) (resIR I0 U₂)).iCycles 4 z₁
  have hr : (dpRes F0Obj (zeroSh X0) hV1 0
      ((orClIso U₂).hom ≫ φ₁ ≫ (K0ResIso U₂ 4).inv, 0)).1 =
      rHom hV1 ((orClIso U₂).hom ≫ φ₁) ≫ (K0ResIso U₁ 4).inv :=
    (congrArg (rHom hV1) (Category.assoc _ φ₁ _).symm).trans
      ((rHom_comp hV1 ((orClIso U₂).hom ≫ φ₁) ((openRes U₂).map (K0XIso 4).inv)).trans
        (congrArg (_ ≫ ·) (rHom_map hV1 (K0XIso 4).inv)))
  have hkd : (openRes U₁).map (K0.d (0 - 1) (0 - 1 + 1)) =
      (K0ResIso U₁ 3).hom ≫ (resIR I0 U₁).cocomplex.d 3 4 ≫ (K0ResIso U₁ 4).inv := by
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
      K0Res_d U₁ 3 (rfl : (0 - 1 : ℤ) = ((3 : ℕ) : ℤ) - 4)
        (rfl : (0 - 1 + 1 : ℤ) = ((3 + 1 : ℕ) : ℤ) - 4)
  exact abCyclesCob (closedPushHomRes hV1 ptSet) z₁
    ((orClIso U₁).inv ≫ b1 ≫ (K0ResIso U₁ 3).hom)
    ((hc_d _ _ 3 _).trans (abCpZero (orClIso U₁) (K0ResIso U₁ 3) (K0ResIso U₁ 4) b1 _ _ _ _
      ((congrArg (openRes U₁).map (eqToHom_refl _ _)).trans ((openRes U₁).map_id _))
      hkd (hb1.trans (congrArg (· ≫ _) hr))))
lemma abPreKill {C : Type*} [Category* C] [Preadditive C] {A B D E G H : C}
    (a : A ⟶ B) (b : B ⟶ D) (e : E ≅ D) (c : D ⟶ G) (g : G ⟶ H) (k : E ⟶ H)
    (hk : k = e.hom ≫ c ≫ g) (h : b ≫ c = 0) : (a ≫ b ≫ e.inv) ≫ k = 0 := by
  rw [hk, Category.assoc, Category.assoc, e.inv_hom_id_assoc, ← Category.assoc b, h,
    zero_comp, comp_zero]
lemma caseB_mem : (0 : E2) ∈ nonZeroStalkSet (verdierDual 2 F I0) := by
  refine ⟨0, ?_⟩
  let ptB : ∀ r : ℝ, Set (TopCat.of (boxOpen 0 r)) :=
    fun r => {y : TopCat.of (boxOpen 0 r) | y.1 ∈ ptSet}
  have hclB : ∀ r : ℝ, IsClosed (ptB r) :=
    fun _ => isClosed_ptSet.preimage continuous_subtype_val
  have hbasB : ∀ (r : ℝ) (y : ptB r) (W : Opens (TopCat.of (boxOpen 0 r))),
      y.1 ∈ W → ∃ W' ≤ W, y.1 ∈ W' ∧
        _root_.IsPreconnected ((Subtype.val ⁻¹' (W' : Set (TopCat.of (boxOpen 0 r)))) :
          Set (ptB r)) :=
    fun r _ W hyW => ⟨W, le_rfl, hyW,
      (show Set.Subsingleton
          ((Subtype.val ⁻¹' (W : Set (TopCat.of (boxOpen 0 r)))) : Set (ptB r)) from
        fun a _ b _ =>
          Subtype.ext (Subtype.ext ((a.2 : a.1.1 = 0).trans (b.2 : b.1.1 = 0).symm))).isPreconnected⟩
  have hOeq : ∀ r : ℝ,
      imOpen (boxOpen 0 r) ⟨(ptB r)ᶜ, (hclB r).isOpen_compl⟩ = puncOpen 4 0 r := fun r => by
    ext z; constructor
    · rintro ⟨⟨z, hzb⟩, (hz0 : z ≠ 0), rfl⟩
      refine ⟨hzb, ?_⟩
      by_contra hall; push Not at hall
      apply hz0; ext i; fin_cases i
      · exact (z0_eq_zero_iff z).mpr ⟨hall 0 (by norm_num), hall 1 (by norm_num)⟩
      · exact Complex.ext (hall 2 (by norm_num)) (hall 3 (by norm_num))
    · rintro ⟨hzb, j, _, hzj⟩
      exact ⟨⟨z, hzb⟩, fun (h : z = 0) => hzj (by rw [h, map_zero]), rfl⟩
  let excR : ∀ r : ℝ, _ := fun r =>
    excSC (resIR I0 (boxOpen 0 r)) (ptB r) (hclB r)
  have hSER : ∀ r : ℝ, (excR r).ShortExact := fun r =>
    excSC_se (resIR I0 (boxOpen 0 r)) (ptB r) (hclB r) (hbasB r)
  let U1 : Opens X0 := boxOpen 0 1
  let H1 := homC (clPush (ptB 1)) (resIR I0 U1)
  have h1dim : IsOneDim (H1.homology 4) :=
    abSeDeltaDim (hSER 1) 2 (box_rc_z 0 zero_lt_one 2) (box_rc_z 0 zero_lt_one 3)
      (isOneDim_of_iso (HomologicalComplex.homologyMapIso (rcEqIso I0 (hOeq 1)) 3)
        (punc4_homology I0 zero_lt_one).1)
  obtain ⟨ω₁, hω₁⟩ := exists_ne_zero_of_oneDim h1dim
  obtain ⟨z₁, rfl⟩ := (ModuleCat.epi_iff_surjective (H1.homologyπ 4)).mp inferInstance ω₁
  let φ₁ : clPush (ptB 1) ⟶ (resIR I0 U1).cocomplex.X 4 := H1.iCycles 4 z₁
  have hφ₁d : φ₁ ≫ (resIR I0 U1).cocomplex.d 4 5 = 0 :=
    (hc_d _ _ 4 φ₁).symm.trans (ConcreteCategory.congr_hom (H1.iCycles_d 4 5) z₁)
  have hu₀d : ((orClIso U1).hom ≫ φ₁ ≫ (K0ResIso U1 4).inv) ≫
      (openRes U1).map (K0.d 0 (0 + 1)) = 0 := by
    have hkd := K0Res_d U1 4 (rfl : (0 : ℤ) = ((4 : ℕ) : ℤ) - 4)
      (rfl : (0 + 1 : ℤ) = ((4 + 1 : ℕ) : ℤ) - 4)
    rw [eqToHom_refl, Category.id_comp] at hkd
    exact abPreKill (orClIso U1).hom φ₁ (K0ResIso U1 4) _ _ _ hkd hφ₁d
  refine dual_F0_retract_not_isZero (0 : E2) 0 U1 (mem_box 0 zero_lt_one)
    ((orClIso U1).hom ≫ φ₁ ≫ (K0ResIso U1 4).inv) hu₀d fun U hU hxU => ?_
  obtain ⟨r₁, hr₁, hsub₁⟩ := box_sub U.2 hxU
  let r : ℝ := min r₁ 1
  have hr : 0 < r := lt_min hr₁ zero_lt_one
  have hVU : boxOpen 0 r ≤ U := fun y hy => hsub₁ fun i => lt_of_lt_of_le (hy i) (min_le_left _ _)
  have hV1 : boxOpen 0 r ≤ U1 := hVU.trans hU
  refine ⟨boxOpen 0 r, hVU, mem_box 0 hr, fun b1 hb1 => ?_⟩
  let excMap : excR 1 ⟶ excR r := closedPushExcMap hV1 isClosed_ptSet
  have hresH_iso : IsIso (HomologicalComplex.homologyMap (closedPushHomRes hV1 ptSet) 4) :=
    abDeltaNatIso excMap (hSER 1) (hSER r) 2
      (box_rc_z 0 zero_lt_one 2) (box_rc_z 0 zero_lt_one 3)
      (box_rc_z 0 hr 2) (box_rc_z 0 hr 3)
      (rcMap_iso I0 (hOeq r).symm (hOeq 1).symm _
        (fun _ ⟨z, hnz, hz⟩ => hz ▸ ⟨⟨z.1, hV1 z.2⟩, hnz, rfl⟩) rfl
        (punc4_res_isIso I0 zero_lt_one hr (min_le_right r₁ 1)))
  exact hω₁ ((ModuleCat.mono_iff_injective
    (HomologicalComplex.homologyMap (closedPushHomRes hV1 ptSet) 4)).mp inferInstance
    ((closedPushHomRes_zero_class hV1 z₁ b1 hb1).trans (map_zero _).symm))
noncomputable def orCokIso (U : Opens X0) :
    cokernel ((openRes U).map F1d) ≅ clPush ({y : TopCat.of U | y.1 ∈ ZSet}) := by
  have := closedPushZToCoker_isIso
  have hepi : Epi ((openRes U).map (cokernel.π F1d)) := by
    apply epi_of_stalk_epi; intro y
    have := cokerF1d_epi_stalk y.1
    exact epi_of_comp_iso _ ((srStIso U y).app (cokernel F1d))
      (((srStIso U y).hom.naturality (cokernel.π F1d)).symm ▸
        epi_comp ((srStIso U y).hom.app F1X1) ((stalkAt y.1).map (cokernel.π F1d)))
  have := or_add U
  exact abMapCokIso (openRes U) F1d hepi
    (sr_exact U ((ShortComplex.mk _ _ _).exact_of_g_is_cokernel (cokernelIsCokernel F1d))) ≪≫
    (openRes U).mapIso (asIso clZToCok).symm ≪≫ orClIso U
noncomputable def hcCIso {Y : TopCat.{0}} (I : InjectiveResolution (constC Y)) :
    homC (constC Y) I ≅ resC I ⊤ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => LinearEquiv.toModuleIso
      { toFun := fun φ => foEquiv ⊤ _ ((foTopIso Y).hom ≫ φ)
        invFun := fun s => (foTopIso Y).inv ≫ (foEquiv ⊤ _).symm s
        left_inv := fun φ => by
          dsimp only; rw [LinearEquiv.symm_apply_apply, Iso.inv_hom_id_assoc]
        right_inv := fun s =>
          (congrArg (foEquiv ⊤ (I.cocomplex.X q))
            ((foTopIso Y).hom_inv_id_assoc _)).trans
            ((foEquiv ⊤ (I.cocomplex.X q)).apply_symm_apply s)
        map_add' := fun a b => by
          rw [Preadditive.comp_add]; exact map_add (foEquiv ⊤ _) _ _
        map_smul' := fun c a => by
          rw [Linear.comp_smul]; exact map_smul (foEquiv ⊤ _) c _ })
    (fun p q h => by
      subst h; apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
      exact (congrArg (fun t => foEquiv ⊤ (I.cocomplex.X (p + 1))
        ((foTopIso Y).hom ≫ t)) (hc_d _ _ p φ)).symm)
lemma closedPush_hom_zero_of_inj {Y : TopCat.{0}} (S : Set Y) (hS : IsClosed S) {Q : CSheaf Y}
    (hinj : ∀ V : Opens Y,
      Function.Injective (Q.obj.map (homOfLE (inf_le_left : V ⊓ ⟨Sᶜ, hS.isOpen_compl⟩ ≤ V)).op))
    (η : clPush S ⟶ Q) : η = 0 := by
  let O : Opens Y := ⟨Sᶜ, hS.isOpen_compl⟩
  apply ObjectProperty.hom_ext; apply NatTrans.ext; funext V
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
  apply hinj V.unop
  have hnat : η.hom.app (op (V.unop ⊓ O))
      ((clPush S).obj.map (homOfLE (inf_le_left : V.unop ⊓ O ≤ V.unop)).op s) =
      Q.obj.map (homOfLE (inf_le_left : V.unop ⊓ O ≤ V.unop)).op (η.hom.app V s) :=
    ConcreteCategory.congr_hom
      (η.hom.naturality (homOfLE (inf_le_left : V.unop ⊓ O ≤ V.unop)).op) s
  have hs0 : (clPush S).obj.map (homOfLE (inf_le_left : V.unop ⊓ O ≤ V.unop)).op s = 0 :=
    eq_isZ (closedPush_sections_isZero S (V.unop ⊓ O) (fun _ hy h => h.2 hy)) _ 0
  exact hnat.symm.trans ((congrArg _ hs0).trans
    ((η.hom.app (op (V.unop ⊓ O))).hom.map_zero.trans
      (Q.obj.map (homOfLE (inf_le_left : V.unop ⊓ O ≤ V.unop)).op).hom.map_zero.symm))
lemma openRes_F1_killQ (U : Opens X0) (q : ℕ)
    (β : cokernel ((openRes U).map F1d) ⟶ (resIR I0 U).cocomplex.X q)
    (ψ : (resIR I0 U).cocomplex.X q ⟶ (openRes U).obj (PfW.obj (JW.cocomplex.X q))) :
    β ≫ ψ = 0 := by
  let ZU : Set (TopCat.of U) := {y : TopCat.of U | y.1 ∈ ZSet}
  have hZU : IsClosed ZU := isClosed_ZSet.preimage continuous_subtype_val
  rcases (⟨orCokIso U⟩ : Nonempty (cokernel ((openRes U).map F1d) ≅ clPush ZU)) with ⟨eQ⟩
  have hη : eQ.inv ≫ β ≫ ψ = 0 := closedPush_hom_zero_of_inj ZU hZU (fun V => by
    let VW : Opens (TopCat.of U) := V ⊓ ⟨ZUᶜ, hZU.isOpen_compl⟩
    have hpeq : preimOpen WOpen (imOpen U VW) = preimOpen WOpen (imOpen U V) := by
      ext ⟨y, hyW⟩
      exact ⟨fun ⟨z, hz, he⟩ => ⟨z, hz.1, he⟩,
        fun ⟨z, hz, he⟩ => ⟨z, ⟨hz, show z.1 ∈ WSet by rw [he]; exact hyW⟩, he⟩⟩
    let Qp : TopCat.Presheaf CMod (TopCat.of WOpen) := (JW.cocomplex.X q).obj
    have hca : ∀ t, Qp.map (homOfLE (le_of_eq hpeq.symm)).op
        (Qp.map (homOfLE (show preimOpen WOpen (imOpen U VW) ≤ preimOpen WOpen (imOpen U V) from
          fun _ ⟨z, hz, he⟩ => ⟨z, hz.1, he⟩)).op t) = t := fun t =>
      (ConcreteCategory.congr_hom (Qp.map_comp _ _) t).symm.trans
        (ConcreteCategory.congr_hom
          ((congrArg Qp.map (Subsingleton.elim _ (𝟙 _))).trans (Qp.map_id _)) t)
    exact fun a b hab => (hca a).symm.trans
      ((congrArg (Qp.map (homOfLE (le_of_eq hpeq.symm)).op) hab).trans (hca b))) (eQ.inv ≫ β ≫ ψ)
  exact (eQ.hom_inv_id_assoc (β ≫ ψ)).symm.trans ((congrArg (eQ.hom ≫ ·) hη).trans comp_zero)
lemma openRes_F1_homology (x : E2) (hx : x ∈ ZSet) {r : ℝ} (hr : 0 < r) :
    let U := boxOpen x r
    let IU := resIR I0 U
    let dU := (openRes U).map F1d
    IsOneDim ((homC (kernel dU) IU).homology 0) ∧
      (∀ q : ℕ, IsZero ((homC (kernel dU) IU).homology (q + 1))) ∧
      IsOneDim ((homC (cokernel dU) IU).homology 2) ∧
      (∀ q : ℕ, q ≠ 2 → IsZero ((homC (cokernel dU) IU).homology q)) ∧
      (∀ (q : ℕ) (β : cokernel dU ⟶ IU.cocomplex.X q)
         (ψ : IU.cocomplex.X q ⟶ (openRes U).obj (PfW.obj (JW.cocomplex.X q))),
         β ≫ ψ = 0) := by
  intro U IU dU
  let eK : kernel dU ≅ constC (TopCat.of U) := orKerIso U
  let eHomConst : homC (constC (TopCat.of U)) IU ≅ resC IU ⊤ := hcCIso IU
  let eHK : homC (kernel dU) IU ≅ resC IU ⊤ :=
    hcObjIso eK IU ≪≫ eHomConst
  have hK0 : IsOneDim ((homC (kernel dU) IU).homology 0) := by
    have hconn : _root_.IsPreconnected ((⊤ : Opens (TopCat.of U)) : Set (TopCat.of U)) := by
      have : PreconnectedSpace (TopCat.of U) :=
        Subtype.preconnectedSpace (conv_box x r).isPreconnected
      exact isPreconnected_univ
    exact ⟨HomologicalComplex.homologyMapIso eHK 0 ≪≫
      rcH0Iso IU ⊤ hconn ⟨⟨x, mem_box x hr⟩, trivial⟩⟩
  have hKsucc : ∀ q : ℕ, IsZero ((homC (kernel dU) IU).homology (q + 1)) := fun q =>
    IsZero.of_iso (box_rc_z x hr q) (HomologicalComplex.homologyMapIso eHK (q + 1))
  let ZU : Set (TopCat.of U) := {y : TopCat.of U | y.1 ∈ ZSet}
  have hZU : IsClosed ZU := isClosed_ZSet.preimage continuous_subtype_val
  have hbasZU : ∀ (y : ZU) (W : Opens (TopCat.of U)), y.1 ∈ W →
      ∃ W' ≤ W, y.1 ∈ W' ∧ _root_.IsPreconnected ((Subtype.val ⁻¹' (W' : Set _)) : Set ZU) := by
    intro y W hyW
    obtain ⟨ρ, hρ, hsub⟩ := box_sub (imOpen U W).2 ⟨y.1, hyW, rfl⟩
    let W' : Opens (TopCat.of U) := preimOpen U (boxOpen y.1.1 ρ)
    have hW'W : W' ≤ W := fun z hz => by
      rcases hsub hz with ⟨z', hz', he⟩; cases Subtype.ext he; exact hz'
    have hconv : Convex ℝ (ZSet ∩ boxSet x r ∩ boxSet y.1.1 ρ) :=
      ((show Convex ℝ ZSet from fun a (ha : a 0 = 0) b (hb : b 0 = 0) u v _ _ _ => by
        change u • a 0 + v • b 0 = 0; simp [ha, hb]).inter (conv_box x r)).inter
        (conv_box y.1.1 ρ)
    have : PreconnectedSpace (ZSet ∩ boxSet x r ∩ boxSet y.1.1 ρ : Set E2) :=
      Subtype.preconnectedSpace hconv.isPreconnected
    let f : (ZSet ∩ boxSet x r ∩ boxSet y.1.1 ρ : Set E2) → ZU :=
      fun z => ⟨⟨z.1, z.2.1.2⟩, z.2.1.1⟩
    have him : Set.range f = (Subtype.val ⁻¹' (W' : Set _) : Set ZU) := by
      ext z; exact ⟨fun ⟨w, hw⟩ => by have he : w.1 = z.1.1 := congrArg (fun q : ZU => q.1.1) hw; change z.1.1 ∈ boxSet y.1.1 ρ; rw [← he]; exact w.2.2,
        fun hz => ⟨⟨z.1.1, ⟨z.2, z.1.2⟩, hz⟩, rfl⟩⟩
    exact ⟨W', hW'W, mem_box y.1.1 hρ,
      him ▸ isPreconnected_range
        ((continuous_subtype_val.subtype_mk _).subtype_mk _)⟩
  let eQ : cokernel dU ≅ clPush ZU := orCokIso U
  let eHQ : homC (cokernel dU) IU ≅ homC (clPush ZU) IU :=
    hcObjIso eQ IU
  have hSE := excSC_se IU ZU hZU hbasZU
  let OU : Opens (TopCat.of U) := ⟨ZUᶜ, hZU.isOpen_compl⟩
  have hOU : imOpen U OU = puncOpen 2 x r := Opens.ext <|
    (Set.ext fun z : E2 =>
      (⟨fun ⟨y, hy, he⟩ => he ▸ ⟨y.2, hy⟩, fun ⟨hb, hw⟩ => ⟨⟨z, hb⟩, hw, rfl⟩⟩ :
        z ∈ (imOpen U OU : Set E2) ↔ z ∈ boxSet x r ∩ WSet)).trans
      (box_inter_WSet x r)
  have hcc : coord 0 x = 0 ∧ coord 1 x = 0 := (z0_eq_zero_iff x).mp hx
  obtain ⟨hp2_1, hp2_z⟩ := punc2_homology I0 x hr hcc
  have hOU_1 : IsOneDim ((resC IU OU).homology 1) :=
    isOneDim_of_iso (HomologicalComplex.homologyMapIso (rcEqIso I0 hOU) 1) hp2_1
  have hOU_z : ∀ q : ℕ, IsZero ((resC IU OU).homology (q + 2)) := fun q =>
    IsZero.of_iso (hp2_z q) (HomologicalComplex.homologyMapIso (rcEqIso I0 hOU) (q + 2))
  have hg0_iso : IsIso (HomologicalComplex.homologyMap
      (excSC IU ZU hZU).g 0) := by
    have hconnT : _root_.IsPreconnected ((⊤ : Opens (TopCat.of U)) : Set (TopCat.of U)) := by
      have : PreconnectedSpace (TopCat.of U) :=
        Subtype.preconnectedSpace (conv_box x r).isPreconnected
      exact isPreconnected_univ
    have hconnO : _root_.IsPreconnected (OU : Set (TopCat.of U)) := by
      have hpc := pconn_punc 2 le_rfl (by norm_num) x hr fun j hj => by
        match j with
        | ⟨0, _⟩ => exact hcc.1
        | ⟨1, _⟩ => exact hcc.2
        | ⟨n + 2, _⟩ => exact False.elim (by change n + 2 < 2 at hj; omega)
      have : PreconnectedSpace (puncSet 2 x r) := Subtype.preconnectedSpace hpc
      let f : puncSet 2 x r → TopCat.of U := fun z => ⟨z.1, z.2.1⟩
      have him : Set.range f = (OU : Set (TopCat.of U)) := by
        ext y; constructor
        · rintro ⟨z, hz⟩
          have he : z.1 = y.1 := congrArg Subtype.val hz
          have hw : z.1 ∈ WSet := ((Set.ext_iff.mp (box_inter_WSet x r) z.1).mpr z.2).2
          show y.1 ∈ WSet; rwa [← he]
        · intro hy
          have hp : y.1 ∈ puncSet 2 x r := (Set.ext_iff.mp (box_inter_WSet x r) y.1).mp ⟨y.2, hy⟩
          exact ⟨⟨y.1, hp⟩, rfl⟩
      rw [← him]; exact isPreconnected_range (continuous_subtype_val.subtype_mk _)
    let y₀ : E2 := x + (r / 2) • eVec 0
    have hy₀U : y₀ ∈ boxSet x r :=
      shift_mem_boxSet x (by rw [abs_of_pos (half_pos hr)]; linarith) 0
    have hy₀O : (⟨y₀, hy₀U⟩ : TopCat.of U) ∈ OU :=
      (mem_WSet_iff y₀).mpr (Or.inl (by simp [y₀, map_add, map_smul, coord_eVec, hcc.1, ne_of_gt hr]))
    have hres := rcH0_res IU (le_top : OU ≤ ⊤) hconnO hconnT ⟨⟨y₀, hy₀U⟩, hy₀O⟩
    let eT := rcH0Iso IU ⊤ hconnT ⟨⟨y₀, hy₀U⟩, trivial⟩
    let eO := rcH0Iso IU OU hconnO ⟨⟨y₀, hy₀U⟩, hy₀O⟩
    have heq : HomologicalComplex.homologyMap (rcMap IU (le_top : OU ≤ ⊤)) 0 =
        eT.hom ≫ eO.inv :=
      (cancel_epi eT.inv).mp ((cancel_mono eO.hom).mp
        (by simpa only [eT, eO, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
          Category.comp_id] using hres))
    show IsIso (HomologicalComplex.homologyMap (rcMap IU (le_top : OU ≤ ⊤)) 0)
    rw [heq]; exact IsIso.comp_isIso
  obtain ⟨hQ2', hQz'⟩ := abExcH2 hSE hg0_iso (box_rc_z x hr) hOU_1 hOU_z
  exact ⟨hK0, hKsucc,
    isOneDim_of_iso (HomologicalComplex.homologyMapIso eHQ 2) hQ2',
    fun q hq => IsZero.of_iso (hQz' q hq) (HomologicalComplex.homologyMapIso eHQ q),
    openRes_F1_killQ U⟩
lemma constC_end_eq_smul {Y : TopCat.{0}}
    (hconn : _root_.IsPreconnected ((⊤ : Opens Y) : Set Y)) (x₀ : (⊤ : Opens Y))
    (f₀ : constC Y ⟶ constC Y) : ∃ lam : ℂ, f₀ = lam • 𝟙 (constC Y) := by
  let cIso := cIsoLC Y cOne
  let g₀ : lcSh Y cOne ⟶ lcSh Y cOne := cIso.inv ≫ f₀ ≫ cIso.hom
  let s1 : LocallyConstant (⊤ : Opens Y) cOne := g₀.hom.app (op ⊤) (lcCt ⊤ (1 : ℂ))
  let lam : ℂ := s1 x₀
  have htop : g₀.hom.app (op ⊤) (lcCt ⊤ (1 : ℂ)) = lcCt ⊤ lam := by
    have : PreconnectedSpace (⊤ : Opens Y) := Subtype.preconnectedSpace hconn
    exact LocallyConstant.ext fun z => s1.isLocallyConstant.apply_eq_of_preconnectedSpace z x₀
  have hg₀_eq : g₀ = lam • 𝟙 _ := by
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (s : LocallyConstant W.unop cOne)
    apply LocallyConstant.ext; intro y
    obtain ⟨A, hAo, hyA, hsc⟩ :=
      (IsLocallyConstant.iff_exists_open (s : W.unop → cOne)).mp s.isLocallyConstant y
    let WA : Opens Y := ⟨Subtype.val '' A, W.unop.2.isOpenMap_subtype_val _ hAo⟩
    have hWA : WA ≤ W.unop := by rintro _ ⟨z, _, rfl⟩; exact z.2
    have hyWA : y.1 ∈ WA := ⟨y, hyA, rfl⟩
    have hsWA : (lcSh Y cOne).obj.map (homOfLE hWA).op s =
        s y • (lcSh Y cOne).obj.map (homOfLE (le_top : WA ≤ ⊤)).op
          (lcCt ⊤ (1 : ℂ)) := by
      apply LocallyConstant.ext; intro z
      rcases z.2 with ⟨w, hwA, hwz⟩
      have hwe : (⟨z.1, hWA z.2⟩ : W.unop) = w := Subtype.ext hwz.symm
      change s ⟨z.1, hWA z.2⟩ = s y * 1
      rw [mul_one, hwe]; exact hsc w hwA
    have hn1 : g₀.hom.app (op WA) ((lcSh Y cOne).obj.map (homOfLE hWA).op s) =
        (lcSh Y cOne).obj.map (homOfLE hWA).op (g₀.hom.app W s) :=
      ConcreteCategory.congr_hom (g₀.hom.naturality (homOfLE hWA).op) s
    have hn2 : g₀.hom.app (op WA)
        ((lcSh Y cOne).obj.map (homOfLE (le_top : WA ≤ ⊤)).op (lcCt ⊤ (1 : ℂ))) =
        (lcSh Y cOne).obj.map (homOfLE (le_top : WA ≤ ⊤)).op
          (g₀.hom.app (op ⊤) (lcCt ⊤ (1 : ℂ))) :=
      ConcreteCategory.congr_hom (g₀.hom.naturality (homOfLE (le_top : WA ≤ ⊤)).op)
        (lcCt ⊤ (1 : ℂ))
    have hev := congrArg (fun f : LocallyConstant WA cOne => f ⟨y.1, hyWA⟩)
      (hn1.symm.trans ((congrArg (g₀.hom.app (op WA)) hsWA).trans
        ((map_smul _ (s y) _).trans (congrArg (s y • ·) (hn2.trans
          (congrArg ((lcSh Y cOne).obj.map (homOfLE (le_top : WA ≤ ⊤)).op) htop))))))
    exact hev.trans (mul_comm (s y) lam)
  refine ⟨lam, ?_⟩
  have hc : cIso.hom ≫ g₀ ≫ cIso.inv = f₀ := by
    dsimp only [g₀]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← hc, hg₀_eq, Linear.smul_comp, Linear.comp_smul, Category.id_comp, cIso.hom_inv_id]
lemma killKernel_lift {C : Type*} [Category C] [Abelian C] {A B J : C} (hJ : Injective J)
    (f : A ⟶ B) (u : A ⟶ J) (hu : kernel.ι f ≫ u = 0) :
    ∃ v : B ⟶ J, f ≫ v = u := by
  let p : A ⟶ image f := factorThruImage f
  let i : image f ⟶ B := image.ι f
  have hpi : p ≫ i = f := image.fac f
  have hw : kernel.ι f ≫ p = 0 :=
    (cancel_mono i).mp ((Category.assoc _ p i).trans ((congrArg _ hpi).trans
      ((kernel.condition f).trans zero_comp.symm)))
  have hex : (ShortComplex.mk (kernel.ι f) p hw).Exact :=
    (ShortComplex.mk (kernel.ι f) p hw).exact_of_f_is_kernel
      (Fork.IsLimit.mk _
        (fun s => kernel.lift f s.ι
          ((congrArg (s.ι ≫ ·) hpi.symm).trans ((Category.assoc s.ι p i).symm.trans
            ((congrArg (· ≫ i) (s.condition.trans comp_zero)).trans zero_comp))))
        (fun _ => kernel.lift_ι f _ _)
        (fun _ _ hm => (cancel_mono (kernel.ι f)).mp (hm.trans (kernel.lift_ι f _ _).symm)))
  let α : image f ⟶ J := hex.desc u hu
  refine ⟨@Injective.factorThru _ _ _ _ _ hJ α i inferInstance, ?_⟩
  exact (congrArg (· ≫ _) hpi.symm).trans ((Category.assoc p i _).trans
    ((congrArg (p ≫ ·) (@Injective.comp_factorThru _ _ _ _ _ hJ α i inferInstance)).trans
      (hex.g_desc u hu)))
lemma abstract_neg4_kill {C : Type*} [Category C] [Abelian C] [Linear ℂ C]
    {X A B J1 J2 : C} (I : InjectiveResolution X) (d : A ⟶ B) (ι1 : B ⟶ J1) [Mono ι1]
    (dJ0 : A ⟶ J1) (dJ1 : J1 ⟶ J2) (hιd : ι1 ≫ dJ1 = 0)
    (hdJ0 : dJ0 = d ≫ ι1) (hdJ01 : dJ0 ≫ dJ1 = 0)
    (hex1 : (ShortComplex.mk ι1 dJ1 hιd).Exact)
    (hJ0 : Injective A) (hJ1 : Injective J1) (hJ2 : Injective J2)
    (eK : X ≅ kernel d) (hend : ∀ f₀ : X ⟶ X, ∃ lam : ℂ, f₀ = lam • 𝟙 X)
    (β : cokernel d ⟶ I.cocomplex.X 2) (hβd : β ≫ I.cocomplex.d 2 3 = 0)
    (hkillβ : ∀ ψ : I.cocomplex.X 2 ⟶ J2, β ≫ ψ = 0)
    (hβnb : ∀ γ : cokernel d ⟶ I.cocomplex.X 1, γ ≫ I.cocomplex.d 1 2 ≠ β)
    (u₀ : A ⟶ I.cocomplex.X 0) (u₁ : B ⟶ I.cocomplex.X 1)
    (hc0 : u₀ ≫ I.cocomplex.d 0 1 = d ≫ u₁)
    (hc1 : u₁ ≫ I.cocomplex.d 1 2 = 0) :
    kernel.ι d ≫ u₀ = 0 := by
  by_contra hne
  let ι0 : X ⟶ I.cocomplex.X 0 := I.ι.f 0
  have : Mono ι0 := show Mono (I.ι.f 0) from inferInstance
  let α₀ : X ⟶ A := eK.hom ≫ kernel.ι d
  have hαu_ne : α₀ ≫ u₀ ≠ 0 := fun h =>
    hne ((cancel_epi eK.hom).mp ((Category.assoc eK.hom (kernel.ι d) u₀).symm.trans
      (h.trans comp_zero.symm)))
  have hαud : (α₀ ≫ u₀) ≫ I.cocomplex.d 0 1 = 0 := by
    rw [Category.assoc α₀, hc0, Category.assoc eK.hom, ← Category.assoc (kernel.ι d),
      kernel.condition, zero_comp, comp_zero]
  obtain ⟨f₀', hf₀'⟩ :=
    KernelFork.IsLimit.lift' (InjectiveResolution.isLimitKernelFork I) (α₀ ≫ u₀) hαud
  let f₀ : X ⟶ X := f₀'
  have hf₀ : f₀ ≫ ι0 = α₀ ≫ u₀ := hf₀'
  obtain ⟨lam, hf_lam⟩ := hend f₀
  have hlam : lam ≠ 0 := fun h0 => by
    have hf00 : f₀ = 0 := hf_lam.trans (by rw [h0]; exact zero_smul ℂ (𝟙 X))
    exact hαu_ne (hf₀.symm.trans ((congrArg (· ≫ ι0) hf00).trans zero_comp))
  let φ₀ : A ⟶ I.cocomplex.X 0 := lam⁻¹ • u₀
  let φ₁ : B ⟶ I.cocomplex.X 1 := lam⁻¹ • u₁
  have hαφ : α₀ ≫ φ₀ = ι0 :=
    (Linear.comp_smul X A (I.cocomplex.X 0) α₀ lam⁻¹ u₀).trans
      ((congrArg (lam⁻¹ • ·) (hf₀.symm.trans ((congrArg (· ≫ ι0) hf_lam).trans
        ((Linear.smul_comp X X _ lam (𝟙 X) ι0).trans
          (congrArg (lam • ·) (Category.id_comp ι0)))))).trans
        ((smul_smul lam⁻¹ lam ι0).trans
          ((congrArg (· • ι0) (inv_mul_cancel₀ hlam)).trans (one_smul ℂ ι0))))
  have hφ01 : φ₀ ≫ I.cocomplex.d 0 1 = d ≫ φ₁ := by
    change (lam⁻¹ • u₀) ≫ _ = d ≫ (lam⁻¹ • u₁)
    rw [Linear.smul_comp, Linear.comp_smul, hc0]
  have : Injective (I.cocomplex.X 0) := I.injective 0
  have : Injective (I.cocomplex.X 1) := I.injective 1
  have : Injective (I.cocomplex.X 2) := I.injective 2
  let φ1t : J1 ⟶ I.cocomplex.X 1 := Injective.factorThru φ₁ ι1
  have hφ1t : ι1 ≫ φ1t = φ₁ := Injective.comp_factorThru φ₁ ι1
  have hφ01t : φ₀ ≫ I.cocomplex.d 0 1 = dJ0 ≫ φ1t := by
    rw [hdJ0, Category.assoc, hφ1t, hφ01]
  let φ2t : J2 ⟶ I.cocomplex.X 2 := hex1.descToInjective (φ1t ≫ I.cocomplex.d 1 2)
    (by rw [← Category.assoc, hφ1t]; change (lam⁻¹ • u₁) ≫ _ = 0
        rw [Linear.smul_comp, hc1, smul_zero])
  have hφ2t : dJ1 ≫ φ2t = φ1t ≫ I.cocomplex.d 1 2 := hex1.comp_descToInjective _ _
  let ψ₀ : I.cocomplex.X 0 ⟶ A := Injective.factorThru α₀ ι0
  have hψ₀ : ι0 ≫ ψ₀ = α₀ := Injective.comp_factorThru α₀ ι0
  have hexI0 := InjectiveResolution.exact₀ I
  have hexI1 := I.exact_succ 0
  have hexI2 := I.exact_succ 1
  let ψ₁ : I.cocomplex.X 1 ⟶ J1 := hexI0.descToInjective (ψ₀ ≫ dJ0)
    (by change ι0 ≫ ψ₀ ≫ dJ0 = 0
        rw [← Category.assoc, hψ₀, hdJ0, Category.assoc eK.hom, ← Category.assoc (kernel.ι d),
          kernel.condition, zero_comp, comp_zero])
  have hψ₁ : I.cocomplex.d 0 1 ≫ ψ₁ = ψ₀ ≫ dJ0 := hexI0.comp_descToInjective _ _
  let ψ₂ : I.cocomplex.X 2 ⟶ J2 := hexI1.descToInjective (ψ₁ ≫ dJ1)
    (by change I.cocomplex.d 0 1 ≫ ψ₁ ≫ dJ1 = 0
        rw [← Category.assoc, hψ₁, Category.assoc, hdJ01, comp_zero])
  have hψ₂ : I.cocomplex.d 1 2 ≫ ψ₂ = ψ₁ ≫ dJ1 := hexI1.comp_descToInjective _ _
  let s₁ : I.cocomplex.X 1 ⟶ I.cocomplex.X 0 := hexI0.descToInjective (𝟙 _ - ψ₀ ≫ φ₀)
    (by change ι0 ≫ (𝟙 _ - ψ₀ ≫ φ₀) = 0
        rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hψ₀, hαφ, sub_self])
  have hs₁ : I.cocomplex.d 0 1 ≫ s₁ = 𝟙 _ - ψ₀ ≫ φ₀ := hexI0.comp_descToInjective _ _
  let s₂ : I.cocomplex.X 2 ⟶ I.cocomplex.X 1 :=
    hexI1.descToInjective (𝟙 _ - ψ₁ ≫ φ1t - s₁ ≫ I.cocomplex.d 0 1)
      (by change I.cocomplex.d 0 1 ≫ _ = 0
          rw [Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id,
            ← Category.assoc _ s₁, hs₁, Preadditive.sub_comp, Category.id_comp,
            ← Category.assoc _ ψ₁, hψ₁, Category.assoc ψ₀ dJ0, ← hφ01t, Category.assoc]; abel)
  have hs₂ : I.cocomplex.d 1 2 ≫ s₂ = 𝟙 _ - ψ₁ ≫ φ1t - s₁ ≫ I.cocomplex.d 0 1 :=
    hexI1.comp_descToInjective _ _
  let s₃ : I.cocomplex.X 3 ⟶ I.cocomplex.X 2 :=
    hexI2.descToInjective (𝟙 _ - ψ₂ ≫ φ2t - s₂ ≫ I.cocomplex.d 1 2)
      (by change I.cocomplex.d 1 2 ≫ _ = 0
          rw [Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id,
            ← Category.assoc _ s₂, hs₂, Preadditive.sub_comp, Preadditive.sub_comp,
            Category.id_comp, ← Category.assoc _ ψ₂, hψ₂, Category.assoc ψ₁ dJ1, hφ2t,
            Category.assoc, Category.assoc, I.cocomplex.d_comp_d, comp_zero, sub_zero]; abel)
  have hs₃ : I.cocomplex.d 2 3 ≫ s₃ = 𝟙 _ - ψ₂ ≫ φ2t - s₂ ≫ I.cocomplex.d 1 2 :=
    hexI2.comp_descToInjective _ _
  refine hβnb (β ≫ s₂) ?_
  have h := congrArg (β ≫ ·) hs₃
  rw [← Category.assoc, hβd, zero_comp, Preadditive.comp_sub, Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc β ψ₂, hkillβ ψ₂, zero_comp, sub_zero,
    ← Category.assoc β s₂] at h
  exact (sub_eq_zero.mp h.symm).symm
lemma homComplex_oneDim_dep {Y : TopCat.{0}} (Q : CSheaf Y)
    (I : InjectiveResolution (constC Y)) (q : ℕ)
    (h1 : IsOneDim ((homC Q I).homology (q + 1)))
    (β β₀ : Q ⟶ I.cocomplex.X (q + 1))
    (hβ : β ≫ I.cocomplex.d (q + 1) (q + 2) = 0)
    (hβ₀ : β₀ ≫ I.cocomplex.d (q + 1) (q + 2) = 0)
    (hnb : ∀ γ : Q ⟶ I.cocomplex.X q, γ ≫ I.cocomplex.d q (q + 1) ≠ β₀) :
    ∃ (a : ℂ) (γ : Q ⟶ I.cocomplex.X q), γ ≫ I.cocomplex.d q (q + 1) = β - a • β₀ := by
  let HQ := homC Q I
  have hn : (ComplexShape.up ℕ).next (q + 1) = q + 2 := (ComplexShape.up ℕ).next_eq' (upRel (q + 1))
  let mkH : ∀ η : Q ⟶ I.cocomplex.X (q + 1), cOne ⟶ HQ.X (q + 1) :=
    fun η => ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ η)
  have hmkd : ∀ η : Q ⟶ I.cocomplex.X (q + 1), η ≫ I.cocomplex.d (q + 1) (q + 2) = 0 →
      mkH η ≫ HQ.d (q + 1) (q + 2) = 0 := fun η hη => ModuleCat.hom_ext (LinearMap.ext_ring (by
    change HQ.d (q + 1) (q + 2) ((1 : ℂ) • η) = 0
    rw [one_smul]; exact (hc_d _ _ (q + 1) η).trans hη))
  let mkZ : ∀ (η : Q ⟶ I.cocomplex.X (q + 1)),
      η ≫ I.cocomplex.d (q + 1) (q + 2) = 0 → HQ.cycles (q + 1) :=
    fun η hη => (HQ.liftCycles (mkH η) (q + 2) hn (hmkd η hη)) (1 : ℂ)
  have hmki : ∀ (η : Q ⟶ I.cocomplex.X (q + 1)) (hη : η ≫ I.cocomplex.d (q + 1) (q + 2) = 0),
      HQ.iCycles (q + 1) (mkZ η hη) = η := fun η hη =>
    (ConcreteCategory.congr_hom (HQ.liftCycles_i (mkH η) (q + 2) hn (hmkd η hη)) (1 : ℂ)).trans
      (one_smul ℂ η)
  have hcl0 : ∀ (η : Q ⟶ I.cocomplex.X (q + 1)) (hη : η ≫ I.cocomplex.d (q + 1) (q + 2) = 0),
      HQ.homologyπ (q + 1) (mkZ η hη) = 0 →
      ∃ γ : Q ⟶ I.cocomplex.X q, γ ≫ I.cocomplex.d q (q + 1) = η := fun η hη h0 => by
    obtain ⟨γ, hγ⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (toCycles_exact HQ q (q + 1) (upRel q)) _ h0
    exact ⟨γ, (hc_d _ _ q γ).symm.trans
      ((ConcreteCategory.congr_hom (HQ.toCycles_i q (q + 1)) γ).symm.trans
        ((congrArg (HQ.iCycles (q + 1)) hγ).trans (hmki η hη)))⟩
  rcases h1 with ⟨e1⟩
  have he0 : e1.hom (HQ.homologyπ (q + 1) (mkZ β₀ hβ₀)) ≠ 0 := fun h0 => by
    obtain ⟨γ, hγ⟩ := hcl0 β₀ hβ₀
      ((ModuleCat.mono_iff_injective e1.hom).mp inferInstance (h0.trans e1.hom.hom.map_zero.symm))
    exact hnb γ hγ
  let a : ℂ := e1.hom (HQ.homologyπ (q + 1) (mkZ β hβ)) *
    (e1.hom (HQ.homologyπ (q + 1) (mkZ β₀ hβ₀)))⁻¹
  have hdd : (β - a • β₀) ≫ I.cocomplex.d (q + 1) (q + 2) = 0 := by
    rw [Preadditive.sub_comp, Linear.smul_comp, hβ, hβ₀, smul_zero, sub_self]
  have hzeq : mkZ (β - a • β₀) hdd = mkZ β hβ - a • mkZ β₀ hβ₀ :=
    (ModuleCat.mono_iff_injective (HQ.iCycles (q + 1))).mp inferInstance
      ((hmki (β - a • β₀) hdd).trans
        (((HQ.iCycles (q + 1)).hom.map_sub _ _).trans
          (congrArg₂ Sub.sub (hmki β hβ)
            (((HQ.iCycles (q + 1)).hom.map_smul a _).trans
              (congrArg (a • ·) (hmki β₀ hβ₀))))).symm)
  obtain ⟨γ, hγ⟩ := hcl0 (β - a • β₀) hdd (by
    rw [hzeq, map_sub, map_smul]
    apply (ModuleCat.mono_iff_injective e1.hom).mp inferInstance
    rw [map_sub, map_smul, e1.hom.hom.map_zero]
    change e1.hom _ - (e1.hom _ * (e1.hom _)⁻¹) * e1.hom _ = 0
    rw [mul_assoc, inv_mul_cancel₀ he0, mul_one, sub_self])
  exact ⟨a, γ, hγ⟩
lemma f1_neg4_kill (x : E2) (hx : x ∈ ZSet) {r : ℝ} (hr : 0 < r)
    (u₀ : (openRes (boxOpen x r)).obj F1X0 ⟶ (resIR I0 (boxOpen x r)).cocomplex.X 0)
    (u₁ : (openRes (boxOpen x r)).obj F1X1 ⟶ (resIR I0 (boxOpen x r)).cocomplex.X 1)
    (hc0 : u₀ ≫ (resIR I0 (boxOpen x r)).cocomplex.d 0 1 =
      (openRes (boxOpen x r)).map F1d ≫ u₁)
    (hc1 : u₁ ≫ (resIR I0 (boxOpen x r)).cocomplex.d 1 2 = 0) :
    kernel.ι ((openRes (boxOpen x r)).map F1d) ≫ u₀ = 0 := by
  let U := boxOpen x r
  let IU := resIR I0 U
  let dU := (openRes U).map F1d
  obtain ⟨_, _, hQ2, _, hkillQ⟩ := openRes_F1_homology x hx hr
  let HQ := homC (cokernel dU) IU
  obtain ⟨ω, hω⟩ := exists_ne_zero_of_oneDim hQ2
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (HQ.homologyπ 2)).mp inferInstance ω
  let β : cokernel dU ⟶ IU.cocomplex.X 2 := HQ.iCycles 2 z
  have hβd : β ≫ IU.cocomplex.d 2 3 = 0 :=
    (hc_d _ _ 2 β).symm.trans (ConcreteCategory.congr_hom (HQ.iCycles_d 2 3) z)
  have hβnb : ∀ γ : cokernel dU ⟶ IU.cocomplex.X 1, γ ≫ IU.cocomplex.d 1 2 ≠ β := fun γ hγ =>
    hω ((show HQ.toCycles 1 2 γ = z from
      (ModuleCat.mono_iff_injective (HQ.iCycles 2)).mp inferInstance
        ((ConcreteCategory.congr_hom (HQ.toCycles_i 1 2) γ).trans
          ((hc_d _ _ 1 γ).trans hγ))) ▸
      ConcreteCategory.congr_hom (HQ.toCycles_comp_homologyπ 1 2) γ)
  have := pf_pInj jMap
  have := or_pInj U
  have := or_add U
  have hinjJ : ∀ q : ℕ, Injective ((openRes U).obj (PfW.obj (JW.cocomplex.X q))) := fun q => by
    have := Functor.injective_obj PfW (JW.cocomplex.X q)
    exact Functor.injective_obj (openRes U) (PfW.obj (JW.cocomplex.X q))
  have hmF1 : Mono F1ι1 := Limits.equalizer.ι_mono
  have : Mono ((openRes U).map F1ι1) := sr_mono U F1ι1
  have : PreconnectedSpace (TopCat.of U) :=
    Subtype.preconnectedSpace (conv_box x r).isPreconnected
  exact abstract_neg4_kill IU dU ((openRes U).map F1ι1)
    ((openRes U).map (PfW.map (JW.cocomplex.d 0 1)))
    ((openRes U).map (PfW.map (JW.cocomplex.d 1 2)))
    (((openRes U).map_comp _ _).symm.trans
      ((congrArg _ (kernel.condition _)).trans (or_zero U _ _)))
    ((congrArg _ F1d_ι1.symm).trans ((openRes U).map_comp F1d F1ι1))
    (((openRes U).map_comp _ _).symm.trans
      ((congrArg _ F1_d01_comp).trans (or_zero U _ _)))
    (sr_exact U
      ((ShortComplex.mk F1ι1 _ (kernel.condition _)).exact_of_f_is_kernel (kernelIsKernel _)))
    (hinjJ 0) (hinjJ 1) (hinjJ 2) (orKerIso U).symm
    (constC_end_eq_smul isPreconnected_univ ⟨⟨x, mem_box x hr⟩, trivial⟩)
    β hβd (hkillQ 2 β) hβnb u₀ u₁ hc0 hc1
lemma abstract_dual_step_mid {C : Type*} [Category C] [Abelian C]
    {X A B : C} (I : InjectiveResolution X) (d : A ⟶ B) (q : ℕ)
    (hqQ : ∀ β : cokernel d ⟶ I.cocomplex.X (q + 1),
      β ≫ I.cocomplex.d (q + 1) (q + 2) = 0 →
      ∃ γ : cokernel d ⟶ I.cocomplex.X q, γ ≫ I.cocomplex.d q (q + 1) = β)
    (u₀ : A ⟶ I.cocomplex.X q) (u₁ : B ⟶ I.cocomplex.X (q + 1))
    (ε : ℤ) (hε2 : ε * ε = 1) (hku : kernel.ι d ≫ u₀ = 0)
    (h01 : u₀ ≫ I.cocomplex.d q (q + 1) = ε • (d ≫ u₁))
    (h12 : u₁ ≫ I.cocomplex.d (q + 1) (q + 2) = 0) :
    ∃ v₁ : B ⟶ I.cocomplex.X q, ε • (d ≫ v₁) = u₀ ∧ v₁ ≫ I.cocomplex.d q (q + 1) = u₁ := by
  obtain ⟨v₁₀, hdv0⟩ := killKernel_lift (I.injective q) d (ε • u₀)
    (by rw [Preadditive.comp_zsmul, hku, smul_zero])
  have hdv₁₀ : ε • (d ≫ v₁₀) = u₀ := by rw [hdv0, smul_smul, hε2, one_smul]
  let u₁' : B ⟶ I.cocomplex.X (q + 1) := u₁ - v₁₀ ≫ I.cocomplex.d q (q + 1)
  have hdu₁' : d ≫ u₁' = 0 := by
    dsimp only [u₁']
    rw [Preadditive.comp_sub, ← Category.assoc, hdv0, Preadditive.zsmul_comp, h01,
      smul_smul, hε2, one_smul, sub_self]
  let β : cokernel d ⟶ I.cocomplex.X (q + 1) := cokernel.desc d u₁' hdu₁'
  have hβ : cokernel.π d ≫ β = u₁' := cokernel.π_desc d u₁' hdu₁'
  have hβd : β ≫ I.cocomplex.d (q + 1) (q + 2) = 0 := (cancel_epi (cokernel.π d)).mp (by
    rw [comp_zero, ← Category.assoc, hβ]; dsimp only [u₁']
    rw [Preadditive.sub_comp, h12, Category.assoc, I.cocomplex.d_comp_d, comp_zero, sub_self])
  obtain ⟨γ, hγ⟩ := hqQ β hβd
  refine ⟨v₁₀ + cokernel.π d ≫ γ, ?_, ?_⟩
  · rw [Preadditive.comp_add, ← Category.assoc, cokernel.condition, zero_comp, add_zero, hdv₁₀]
  · rw [Preadditive.add_comp, Category.assoc, hγ, hβ]; dsimp only [u₁']; abel
lemma abstract_dual_exact_m3 {C : Type*} [Category C] [Abelian C] [Linear ℂ C]
    {X A B : C} (I : InjectiveResolution X) (d : A ⟶ B) (hX : ¬ IsZero X) (eK : kernel d ≅ X)
    (hK1 : ∀ w : kernel d ⟶ I.cocomplex.X 1, w ≫ I.cocomplex.d 1 2 = 0 →
      ∃ w₀ : kernel d ⟶ I.cocomplex.X 0, w₀ ≫ I.cocomplex.d 0 1 = w)
    (hQ2 : ∀ β β₀ : cokernel d ⟶ I.cocomplex.X 2,
      β ≫ I.cocomplex.d 2 3 = 0 → β₀ ≫ I.cocomplex.d 2 3 = 0 →
      (∀ γ : cokernel d ⟶ I.cocomplex.X 1, γ ≫ I.cocomplex.d 1 2 ≠ β₀) →
      ∃ (a : ℂ) (γ : cokernel d ⟶ I.cocomplex.X 1), γ ≫ I.cocomplex.d 1 2 = β - a • β₀)
    (hkill : ∀ (g₀ : A ⟶ I.cocomplex.X 0) (g₁ : B ⟶ I.cocomplex.X 1),
      g₀ ≫ I.cocomplex.d 0 1 = d ≫ g₁ → g₁ ≫ I.cocomplex.d 1 2 = 0 → kernel.ι d ≫ g₀ = 0)
    (u₀ : A ⟶ I.cocomplex.X 1) (u₁ : B ⟶ I.cocomplex.X 2)
    (h01 : u₀ ≫ I.cocomplex.d 1 2 = -(d ≫ u₁))
    (h12 : u₁ ≫ I.cocomplex.d 2 3 = 0) :
    ∃ (v₀ : A ⟶ I.cocomplex.X 0) (v₁ : B ⟶ I.cocomplex.X 1),
      v₀ ≫ I.cocomplex.d 0 1 - d ≫ v₁ = u₀ ∧ v₁ ≫ I.cocomplex.d 1 2 = u₁ := by
  have : Injective (I.cocomplex.X 0) := I.injective 0
  let ι0 : X ⟶ I.cocomplex.X 0 := I.ι.f 0
  have : Mono ι0 := show Mono (I.ι.f 0) from inferInstance
  have hkud : (kernel.ι d ≫ u₀) ≫ I.cocomplex.d 1 2 = 0 := by
    rw [Category.assoc, h01, Preadditive.comp_neg, ← Category.assoc, kernel.condition,
      zero_comp, neg_zero]
  obtain ⟨w₀, hw₀⟩ := hK1 _ hkud
  let v₀ : A ⟶ I.cocomplex.X 0 := Injective.factorThru w₀ (kernel.ι d)
  have hv₀ : kernel.ι d ≫ v₀ = w₀ := Injective.comp_factorThru w₀ (kernel.ι d)
  let u₀' := u₀ - v₀ ≫ I.cocomplex.d 0 1
  have hku' : kernel.ι d ≫ u₀' = 0 := by
    dsimp only [u₀']; rw [Preadditive.comp_sub, ← Category.assoc, hv₀, hw₀, sub_self]
  obtain ⟨v₁₀, hdv₁₀⟩ := killKernel_lift (I.injective 1) d (-u₀')
    (by rw [Preadditive.comp_neg, hku', neg_zero])
  let u₁' := u₁ - v₁₀ ≫ I.cocomplex.d 1 2
  have hdu₁' : d ≫ u₁' = 0 := by
    dsimp only [u₁', u₀'] at hdv₁₀ ⊢
    rw [Preadditive.comp_sub, ← Category.assoc, hdv₁₀, Preadditive.neg_comp, Preadditive.sub_comp,
      Category.assoc, I.cocomplex.d_comp_d, comp_zero, sub_zero, h01, neg_neg, sub_self]
  let β : cokernel d ⟶ I.cocomplex.X 2 := cokernel.desc d u₁' hdu₁'
  have hβ : cokernel.π d ≫ β = u₁' := cokernel.π_desc d u₁' hdu₁'
  have hβd : β ≫ I.cocomplex.d 2 3 = 0 := (cancel_epi (cokernel.π d)).mp (by
    rw [comp_zero, ← Category.assoc, hβ]; dsimp only [u₁']
    rw [Preadditive.sub_comp, h12, Category.assoc, I.cocomplex.d_comp_d, comp_zero, sub_self])
  let f₀ : kernel d ⟶ I.cocomplex.X 0 := eK.hom ≫ ι0
  have hf₀_ne : f₀ ≠ 0 := fun hf0 => hX ((IsZero.iff_id_eq_zero X).mpr
    ((cancel_mono ι0).mp ((Category.id_comp ι0).trans
      (((eK.inv_hom_id_assoc ι0).symm.trans
        ((congrArg (eK.inv ≫ ·) hf0).trans comp_zero)).trans zero_comp.symm))))
  have hf₀d : f₀ ≫ I.cocomplex.d 0 1 = 0 :=
    (Category.assoc eK.hom ι0 _).trans
      ((congrArg _ I.ι_f_zero_comp_complex_d).trans comp_zero)
  let g₀ : A ⟶ I.cocomplex.X 0 := Injective.factorThru f₀ (kernel.ι d)
  have hg₀ : kernel.ι d ≫ g₀ = f₀ := Injective.comp_factorThru f₀ (kernel.ι d)
  obtain ⟨g₁, hdg₁⟩ := killKernel_lift (I.injective 1) d (g₀ ≫ I.cocomplex.d 0 1)
    (by rw [← Category.assoc, hg₀, hf₀d])
  let β₀ : cokernel d ⟶ I.cocomplex.X 2 := cokernel.desc d (g₁ ≫ I.cocomplex.d 1 2)
    (by rw [← Category.assoc, hdg₁, Category.assoc, I.cocomplex.d_comp_d, comp_zero])
  have hβ₀ : cokernel.π d ≫ β₀ = g₁ ≫ I.cocomplex.d 1 2 := cokernel.π_desc d _ _
  have hβ₀d : β₀ ≫ I.cocomplex.d 2 3 = 0 := (cancel_epi (cokernel.π d)).mp (by
    rw [comp_zero, ← Category.assoc, hβ₀, Category.assoc, I.cocomplex.d_comp_d, comp_zero])
  have hnb₀ : ∀ γ : cokernel d ⟶ I.cocomplex.X 1, γ ≫ I.cocomplex.d 1 2 ≠ β₀ := fun γ hγ =>
    hf₀_ne (hg₀.symm.trans (hkill g₀ (g₁ - cokernel.π d ≫ γ)
      (by rw [Preadditive.comp_sub, hdg₁, ← Category.assoc, cokernel.condition, zero_comp, sub_zero])
      (by rw [Preadditive.sub_comp, Category.assoc, hγ, hβ₀, sub_self])))
  obtain ⟨a, γ, hγ⟩ := hQ2 β β₀ hβd hβ₀d hnb₀
  refine ⟨v₀ + a • g₀, v₁₀ + a • g₁ + cokernel.π d ≫ γ, ?_, ?_⟩
  · simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      ← Category.assoc d (cokernel.π d), cokernel.condition, zero_comp, add_zero, hdg₁, hdv₁₀, u₀']
    abel
  · simp only [Preadditive.add_comp, Linear.smul_comp, Category.assoc, hγ, Preadditive.comp_sub,
      Linear.comp_smul, hβ, hβ₀, u₁']
    abel
lemma abstract_dual_step_ge {C : Type*} [Category C] [Abelian C]
    {X A B : C} (I : InjectiveResolution X) (d : A ⟶ B) (q : ℕ)
    (hKq : ∀ w : kernel d ⟶ I.cocomplex.X (q + 2), w ≫ I.cocomplex.d (q + 2) (q + 3) = 0 →
      ∃ w₀ : kernel d ⟶ I.cocomplex.X (q + 1), w₀ ≫ I.cocomplex.d (q + 1) (q + 2) = w)
    (hQq : ∀ β : cokernel d ⟶ I.cocomplex.X (q + 3), β ≫ I.cocomplex.d (q + 3) (q + 4) = 0 →
      ∃ γ : cokernel d ⟶ I.cocomplex.X (q + 2), γ ≫ I.cocomplex.d (q + 2) (q + 3) = β)
    (u₀ : A ⟶ I.cocomplex.X (q + 2)) (u₁ : B ⟶ I.cocomplex.X (q + 3))
    (ε : ℤ) (hε2 : ε * ε = 1)
    (h01 : u₀ ≫ I.cocomplex.d (q + 2) (q + 3) = ε • (d ≫ u₁))
    (h12 : u₁ ≫ I.cocomplex.d (q + 3) (q + 4) = 0) :
    ∃ (v₀ : A ⟶ I.cocomplex.X (q + 1)) (v₁ : B ⟶ I.cocomplex.X (q + 2)),
      v₀ ≫ I.cocomplex.d (q + 1) (q + 2) + ε • (d ≫ v₁) = u₀ ∧
        v₁ ≫ I.cocomplex.d (q + 2) (q + 3) = u₁ := by
  have : Injective (I.cocomplex.X (q + 1)) := I.injective (q + 1)
  have hkud : (kernel.ι d ≫ u₀) ≫ I.cocomplex.d (q + 2) (q + 3) = 0 := by
    rw [Category.assoc, h01, Preadditive.comp_zsmul, ← Category.assoc, kernel.condition,
      zero_comp, smul_zero]
  obtain ⟨w₀, hw₀⟩ := hKq _ hkud
  let v₀ : A ⟶ I.cocomplex.X (q + 1) := Injective.factorThru w₀ (kernel.ι d)
  have hv₀ : kernel.ι d ≫ v₀ = w₀ := Injective.comp_factorThru w₀ (kernel.ι d)
  let u₀' := u₀ - v₀ ≫ I.cocomplex.d (q + 1) (q + 2)
  have hku' : kernel.ι d ≫ u₀' = 0 := by
    dsimp only [u₀']; rw [Preadditive.comp_sub, ← Category.assoc, hv₀, hw₀, sub_self]
  have h01' : u₀' ≫ I.cocomplex.d (q + 2) (q + 3) = ε • (d ≫ u₁) := by
    dsimp only [u₀']; rw [Preadditive.sub_comp, Category.assoc, I.cocomplex.d_comp_d, comp_zero,
      sub_zero, h01]
  obtain ⟨v₁, hdv₁, hv₁d⟩ := abstract_dual_step_mid I d (q + 2) hQq u₀' u₁ ε hε2 hku' h01' h12
  exact ⟨v₀, v₁, by rw [hdv₁]; dsimp only [u₀']; abel, hv₁d⟩
lemma abstract_dual_exact_cat {C : Type*} [Category C] [Abelian C]
    {X A B : C} (I : InjectiveResolution X) (d : A ⟶ B)
    (KX : ℤ → C) (Kd : ∀ a b : ℤ, KX a ⟶ KX b)
    (hz : ∀ k : ℤ, k < -4 → IsZero (KX k))
    (eK : ∀ (k : ℤ) (q : ℕ), k = (q : ℤ) - 4 → (KX k ≅ I.cocomplex.X q))
    (heK_d : ∀ (k k' : ℤ) (q : ℕ) (hk : k = (q : ℤ) - 4) (hk' : k' = ((q + 1 : ℕ) : ℤ) - 4),
      Kd k k' = (eK k q hk).hom ≫ I.cocomplex.d q (q + 1) ≫ (eK k' (q + 1) hk').inv)
    (eSw : ∀ a b : ℤ, a = b → (KX a ⟶ KX b))
    (heSw : ∀ (k k' : ℤ) (q : ℕ) (hk : k = (q : ℤ) - 4) (hk' : k' = (q : ℤ) - 4),
      eSw k k' (hk.trans hk'.symm) ≫ (eK k' q hk').hom = (eK k q hk).hom)
    (hKsucc : ∀ (q : ℕ) (w : kernel d ⟶ I.cocomplex.X (q + 1)),
      w ≫ I.cocomplex.d (q + 1) (q + 2) = 0 →
      ∃ w₀ : kernel d ⟶ I.cocomplex.X q, w₀ ≫ I.cocomplex.d q (q + 1) = w)
    (hQ0 : ∀ β : cokernel d ⟶ I.cocomplex.X 0, β ≫ I.cocomplex.d 0 1 = 0 → β = 0)
    (hQsucc : ∀ (q : ℕ), q ≠ 1 → ∀ β : cokernel d ⟶ I.cocomplex.X (q + 1),
      β ≫ I.cocomplex.d (q + 1) (q + 2) = 0 →
      ∃ γ : cokernel d ⟶ I.cocomplex.X q, γ ≫ I.cocomplex.d q (q + 1) = β)
    (hkill : ∀ (u₀ : A ⟶ I.cocomplex.X 0) (u₁ : B ⟶ I.cocomplex.X 1),
      u₀ ≫ I.cocomplex.d 0 1 = d ≫ u₁ → u₁ ≫ I.cocomplex.d 1 2 = 0 → kernel.ι d ≫ u₀ = 0)
    (hm3 : ∀ (u₀ : A ⟶ I.cocomplex.X 1) (u₁ : B ⟶ I.cocomplex.X 2),
      u₀ ≫ I.cocomplex.d 1 2 = -(d ≫ u₁) → u₁ ≫ I.cocomplex.d 2 3 = 0 →
      ∃ (v₀ : A ⟶ I.cocomplex.X 0) (v₁ : B ⟶ I.cocomplex.X 1),
        v₀ ≫ I.cocomplex.d 0 1 - d ≫ v₁ = u₀ ∧ v₁ ≫ I.cocomplex.d 1 2 = u₁)
    (m : ℤ) (c₁ : A ⟶ KX m) (c₂ : B ⟶ KX (1 + m))
    (hc1 : c₁ ≫ Kd m (m + 1) = (m.negOnePow : ℤ) • (d ≫ c₂ ≫ eSw (1 + m) (m + 1) (add_comm 1 m)))
    (hc2 : c₂ ≫ Kd (1 + m) (1 + (m + 1)) = 0) :
    ∃ (b₀ : A ⟶ KX (m - 1)) (b₁ : B ⟶ KX (1 + (m - 1))),
      b₀ ≫ Kd (m - 1) m - ((m - 1).negOnePow : ℤ) •
        (d ≫ b₁ ≫ eSw (1 + (m - 1)) m (by omega)) = c₁ ∧
      b₁ ≫ Kd (1 + (m - 1)) (1 + m) = c₂ := by
  by_cases hm5 : m < -5
  · exact ⟨0, 0, by simp [(hz m (by omega)).eq_of_tgt c₁ 0],
      by simp [(hz (1 + m) (by omega)).eq_of_tgt c₂ 0]⟩
  by_cases hme5 : m = -5
  · subst hme5
    refine ⟨0, 0, by simp [(hz (-5) (by omega)).eq_of_tgt c₁ 0], ?_⟩
    rw [zero_comp]
    have hc1' : d ≫ c₂ ≫ eSw (1 + (-5)) (-5 + 1) (add_comm 1 (-5)) = 0 := by
      rw [(hz (-5) (by omega)).eq_of_tgt c₁ 0, zero_comp, pow_neg5, neg_one_smul] at hc1
      exact neg_eq_zero.mp hc1.symm
    let u₁ : B ⟶ I.cocomplex.X 0 := c₂ ≫ (eK (1 + (-5)) 0 (by omega)).hom
    have hdu₁ : d ≫ u₁ = 0 := by
      have h := congrArg (· ≫ (eK (-5 + 1) 0 (by omega)).hom) hc1'
      simp only [zero_comp, Category.assoc] at h
      rwa [heSw (1 + (-5)) (-5 + 1) 0 (by omega) (by omega)] at h
    have hu₁d : u₁ ≫ I.cocomplex.d 0 1 = 0 := by
      rw [heK_d (1 + (-5)) (1 + (-5 + 1)) 0 (by omega) (by omega)] at hc2
      exact (cancel_mono (eK (1 + (-5 + 1)) 1 (by omega)).inv).mp
        (by simpa only [u₁, Category.assoc, zero_comp] using hc2)
    have hβ0 : cokernel.desc d u₁ hdu₁ = 0 := hQ0 _ ((cancel_epi (cokernel.π d)).mp
      (by rw [comp_zero, ← Category.assoc, cokernel.π_desc, hu₁d]))
    have hu₁0 : u₁ = 0 :=
      (cokernel.π_desc d u₁ hdu₁).symm.trans ((congrArg _ hβ0).trans comp_zero)
    exact ((cancel_mono (eK (1 + (-5)) 0 (by omega)).hom).mp (hu₁0.trans zero_comp.symm)).symm
  by_cases hme4 : m = -4
  · subst hme4
    let u₀ : A ⟶ I.cocomplex.X 0 := c₁ ≫ (eK (-4) 0 (by omega)).hom
    let u₁ : B ⟶ I.cocomplex.X 1 := c₂ ≫ (eK (1 + (-4)) 1 (by omega)).hom
    have h01 : u₀ ≫ I.cocomplex.d 0 1 = d ≫ u₁ := by
      have h := congrArg (· ≫ (eK (-4 + 1) 1 (by omega)).hom) hc1
      rw [pow_neg4, one_smul, heK_d (-4) (-4 + 1) 0 (by omega) (by omega)] at h
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
      rw [heSw (1 + (-4)) (-4 + 1) 1 (by omega) (by omega)] at h
      exact (Category.assoc c₁ _ _).trans h
    have h12 : u₁ ≫ I.cocomplex.d 1 2 = 0 := by
      rw [heK_d (1 + (-4)) (1 + (-4 + 1)) 1 (by omega) (by omega)] at hc2
      exact (cancel_mono (eK (1 + (-4 + 1)) 2 (by omega)).inv).mp
        (by simpa only [u₁, Category.assoc, zero_comp] using hc2)
    obtain ⟨v₁, hdv₁, hv₁d⟩ := abstract_dual_step_mid I d 0 (hQsucc 0 (by omega)) u₀ u₁ 1
      (mul_one 1) (hkill u₀ u₁ h01 h12) (h01.trans (one_smul ℤ _).symm) h12
    rw [one_smul] at hdv₁
    refine ⟨0, v₁ ≫ (eK (1 + (-4 - 1)) 0 (by omega)).inv, ?_, ?_⟩
    · have hp : (((-4 : ℤ) - 1).negOnePow : ℤ) = -1 := rfl
      rw [zero_comp, zero_sub, hp, neg_one_smul, neg_neg,
        ← cancel_mono (eK (-4) 0 (by omega)).hom]
      simp only [Category.assoc]
      rw [heSw (1 + (-4 - 1)) (-4) 0 (by omega) (by omega), Iso.inv_hom_id, Category.comp_id, hdv₁]
    · rw [heK_d (1 + (-4 - 1)) (1 + (-4)) 0 (by omega) (by omega),
        ← cancel_mono (eK (1 + (-4)) 1 (by omega)).hom]
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using hv₁d
  by_cases hme3 : m = -3
  · subst hme3
    let u₀ : A ⟶ I.cocomplex.X 1 := c₁ ≫ (eK (-3) 1 (by omega)).hom
    let u₁ : B ⟶ I.cocomplex.X 2 := c₂ ≫ (eK (1 + (-3)) 2 (by omega)).hom
    have h01 : u₀ ≫ I.cocomplex.d 1 2 = -(d ≫ u₁) := by
      have h := congrArg (· ≫ (eK (-3 + 1) 2 (by omega)).hom) hc1
      rw [pow_neg3, neg_one_smul, heK_d (-3) (-3 + 1) 1 (by omega) (by omega)] at h
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Preadditive.neg_comp] at h
      rw [heSw (1 + (-3)) (-3 + 1) 2 (by omega) (by omega)] at h
      exact (Category.assoc c₁ _ _).trans h
    have h12 : u₁ ≫ I.cocomplex.d 2 3 = 0 := by
      rw [heK_d (1 + (-3)) (1 + (-3 + 1)) 2 (by omega) (by omega)] at hc2
      exact (cancel_mono (eK (1 + (-3 + 1)) 3 (by omega)).inv).mp
        (by simpa only [u₁, Category.assoc, zero_comp] using hc2)
    obtain ⟨v₀f, v₁f, hv01, hv12⟩ := hm3 u₀ u₁ h01 h12
    refine ⟨v₀f ≫ (eK (-3 - 1) 0 (by omega)).inv, v₁f ≫ (eK (1 + (-3 - 1)) 1 (by omega)).inv,
      ?_, ?_⟩
    · have hp : (((-3 : ℤ) - 1).negOnePow : ℤ) = 1 := rfl
      rw [hp, one_smul, heK_d (-3 - 1) (-3) 0 (by omega) (by omega),
        ← cancel_mono (eK (-3) 1 (by omega)).hom]
      simp only [Preadditive.sub_comp, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, Category.comp_id]
      rw [heSw (1 + (-3 - 1)) (-3) 1 (by omega) (by omega), Iso.inv_hom_id, Category.comp_id]
      exact hv01
    · rw [heK_d (1 + (-3 - 1)) (1 + (-3)) 1 (by omega) (by omega),
        ← cancel_mono (eK (1 + (-3)) 2 (by omega)).hom]
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using hv12
  · let q : ℕ := (m + 2).toNat
    have hmq : m = ((q + 2 : ℕ) : ℤ) - 4 := by omega
    let u₀ : A ⟶ I.cocomplex.X (q + 2) := c₁ ≫ (eK m (q + 2) hmq).hom
    let u₁ : B ⟶ I.cocomplex.X (q + 3) := c₂ ≫ (eK (1 + m) (q + 3) (by omega)).hom
    let ε : ℤ := (m.negOnePow : ℤ)
    have hε2 : ε * ε = 1 := by
      rcases Int.units_eq_one_or m.negOnePow with h | h <;> simp [ε, h]
    have h01 : u₀ ≫ I.cocomplex.d (q + 2) (q + 3) = ε • (d ≫ u₁) := by
      have h := congrArg (· ≫ (eK (m + 1) (q + 3) (by omega)).hom) hc1
      rw [heK_d m (m + 1) (q + 2) hmq (by omega)] at h
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Preadditive.zsmul_comp] at h
      rw [heSw (1 + m) (m + 1) (q + 3) (by omega) (by omega)] at h
      exact (Category.assoc c₁ _ _).trans h
    have h12 : u₁ ≫ I.cocomplex.d (q + 3) (q + 4) = 0 := by
      rw [heK_d (1 + m) (1 + (m + 1)) (q + 3) (by omega) (by omega)] at hc2
      exact (cancel_mono (eK (1 + (m + 1)) (q + 4) (by omega)).inv).mp
        (by simpa only [u₁, Category.assoc, zero_comp] using hc2)
    obtain ⟨v₀, v₁, hv01, hv1d⟩ := abstract_dual_step_ge I d q (hKsucc (q + 1))
      (hQsucc (q + 2) (by omega)) u₀ u₁ ε hε2 h01 h12
    have hε_prev : ((m - 1).negOnePow : ℤ) = -ε := by
      have hs := congrArg Units.val (Int.negOnePow_succ (m - 1))
      rw [sub_add_cancel, Units.val_neg] at hs; dsimp only [ε]; omega
    refine ⟨v₀ ≫ (eK (m - 1) (q + 1) (by omega)).inv,
      v₁ ≫ (eK (1 + (m - 1)) (q + 2) (by omega)).inv, ?_, ?_⟩
    · rw [hε_prev, neg_smul, sub_neg_eq_add,
        heK_d (m - 1) m (q + 1) (by omega) hmq, ← cancel_mono (eK m (q + 2) hmq).hom]
      simp only [Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc,
        Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      rw [heSw (1 + (m - 1)) m (q + 2) (by omega) hmq, Iso.inv_hom_id, Category.comp_id]
      exact hv01
    · rw [heK_d (1 + (m - 1)) (1 + m) (q + 2) (by omega) (by omega),
        ← cancel_mono (eK (1 + m) (q + 3) (by omega)).hom]
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using hv1d
lemma f1_dual_exact (x : E2) (hx : x ∈ ZSet) {r : ℝ} (hr : 0 < r) (m : ℤ)
    (c : dpMod F1X0 F1X1 (boxOpen x r) m)
    (hc : dpD F1X0 F1X1 F1d (boxOpen x r) m c = 0) :
    ∃ b : dpMod F1X0 F1X1 (boxOpen x r) (m - 1),
      dpD F1X0 F1X1 F1d (boxOpen x r) (m - 1) b =
        (eqToHom (by rw [sub_add_cancel]) : dpMod F1X0 F1X1 (boxOpen x r) m ⟶ _) c := by
  let U := boxOpen x r
  let IU := resIR I0 U
  let dU := (openRes U).map F1d
  obtain ⟨_, hKsucc, hQ2, hQz, _⟩ := openRes_F1_homology x hx hr
  have hnotZ : ¬ IsZero (constC (TopCat.of U)) := fun hz => by
    let xU : TopCat.of U := ⟨x, mem_box x hr⟩
    let ec : (stalkAt xU).obj (constC (TopCat.of U)) ≅ cOne :=
      (stalkAt xU).mapIso (cIsoLC _ cOne) ≪≫ lcStIso _ cOne xU
    have h0 : ec.inv ≫ (stalkAt xU).map (𝟙 _) ≫ ec.hom = 0 := by
      rw [hz.eq_of_src (𝟙 _) 0, (stalkAt xU).map_zero, zero_comp, comp_zero]
    rw [(stalkAt xU).map_id, Category.id_comp, ec.inv_hom_id] at h0
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (ConcreteCategory.congr_hom h0 (1 : ℂ))
  let eK (k : ℤ) (q : ℕ) (hk : k = (q : ℤ) - 4) : (openRes U).obj (K0.X k) ≅ IU.cocomplex.X q :=
    (openRes U).mapIso (eqToIso (congrArg K0.X hk)) ≪≫ K0ResIso U q
  obtain ⟨b₀, b₁, h1, h2⟩ := abstract_dual_exact_cat IU dU
    (fun k => (openRes U).obj (K0.X k)) (fun a b => (openRes U).map (K0.d a b))
    (fun _ hk => or_isZ U (K0_neg_isZero hk)) eK
    (fun k k' q hk hk' => by
      subst hk; subst hk'
      have hd := K0Res_d U q rfl rfl
      simpa only [eK, eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans,
        eqToHom_refl, Category.id_comp, Category.comp_id] using hd)
    (fun a b hab => (openRes U).map (eqToHom (congrArg K0.X hab)))
    (fun k k' q hk hk' => by
      cases hk.trans hk'.symm; rw [eqToHom_refl, (openRes U).map_id, Category.id_comp])
    (fun q => hc_exact _ IU q (hKsucc q))
    (hc_zero0 _ IU (hQz 0 (by omega)))
    (fun q hq => hc_exact _ IU q (hQz (q + 1) (by omega)))
    (f1_neg4_kill x hx hr)
    (abstract_dual_exact_m3 IU dU hnotZ (orKerIso U)
      (hc_exact _ IU 0 (hKsucc 0))
      (homComplex_oneDim_dep _ IU 1 hQ2) (f1_neg4_kill x hx hr))
    m c.1 c.2 (sub_eq_zero.mp (congrArg Prod.fst hc)) (congrArg Prod.snd hc)
  refine ⟨(b₀, b₁), ?_⟩
  rw [eqToHom_dualPairMod (sub_add_cancel m 1).symm c]
  have hd1 : ∀ {a b b' : ℤ} (hb : b = b'), K0.d a b ≫ eqToHom (congrArg K0.X hb) = K0.d a b' := by
    rintro _ _ _ rfl; exact Category.comp_id _
  have hd2 : ∀ {a b b' : ℤ} (hb : b = b'),
      K0.d a (1 + b) ≫ eqToHom (congrArg (fun t => K0.X (1 + t)) hb) = K0.d a (1 + b') := by
    rintro _ _ _ rfl; exact Category.comp_id _
  refine Prod.ext ?_ ?_
  · show b₀ ≫ (openRes U).map (K0.d (m - 1) (m - 1 + 1)) -
        ((m - 1).negOnePow : ℤ) • (dU ≫ b₁ ≫ (openRes U).map (eqToHom _)) =
      c.1 ≫ (openRes U).map (eqToHom (congrArg K0.X (sub_add_cancel m 1).symm))
    rw [← h1, Preadditive.sub_comp, Preadditive.zsmul_comp, Category.assoc, Category.assoc,
      Category.assoc, ← (openRes U).map_comp (K0.d (m - 1) m),
      hd1 (sub_add_cancel m 1).symm, ← (openRes U).map_comp (eqToHom _), eqToHom_trans]
  · show b₁ ≫ (openRes U).map (K0.d (1 + (m - 1)) (1 + (m - 1 + 1))) =
      c.2 ≫ (openRes U).map
        (eqToHom (congrArg (fun t => K0.X (1 + t)) (sub_add_cancel m 1).symm))
    rw [← h2, Category.assoc, ← (openRes U).map_comp, hd2 (sub_add_cancel m 1).symm]
lemma abCaseCRet {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (R : C ⥤ D) [R.Additive] {A₀ A₁ B₀ B₁ K₀ K₁ K₂ K₁' P₀ P₁ P₁' P₂ : C}
    (d : A₀ ⟶ B₀) (hA₁ : IsZero (R.obj A₁)) (hB₁ : IsZero (R.obj B₁))
    (dm : K₀ ⟶ K₁) (dm1 : K₁' ⟶ K₂) (em : K₁' ⟶ K₁)
    (dp : P₀ ⟶ P₁') (dp1 : P₁ ⟶ P₂) (ep : P₁ ⟶ P₁')
    (eq0 : K₀ ⟶ P₁') (eq1 : K₁' ⟶ P₂) (ε₁ ε₂ : ℤ)
    (c₁ : R.obj (A₀ ⊞ A₁) ⟶ R.obj K₀) (c₂ : R.obj (B₀ ⊞ B₁) ⟶ R.obj K₁')
    (hc1 : c₁ ≫ R.map dm - ε₁ • (R.map (biprod.map d (0 : A₁ ⟶ B₁)) ≫ c₂ ≫ R.map em) = 0)
    (hc2 : c₂ ≫ R.map dm1 = 0)
    (hlift : ∀ (u₁ : R.obj A₀ ⟶ R.obj K₀) (u₂ : R.obj B₀ ⟶ R.obj K₁'),
      u₁ ≫ R.map dm - ε₁ • (R.map d ≫ u₂ ≫ R.map em) = 0 → u₂ ≫ R.map dm1 = 0 →
      ∃ (v₁ : R.obj A₀ ⟶ R.obj P₀) (v₂ : R.obj B₀ ⟶ R.obj P₁),
        v₁ ≫ R.map dp - ε₂ • (R.map d ≫ v₂ ≫ R.map ep) = u₁ ≫ R.map eq0 ∧
        v₂ ≫ R.map dp1 = u₂ ≫ R.map eq1) :
    ∃ (w₁ : R.obj (A₀ ⊞ A₁) ⟶ R.obj P₀) (w₂ : R.obj (B₀ ⊞ B₁) ⟶ R.obj P₁),
      w₁ ≫ R.map dp - ε₂ • (R.map (biprod.map d (0 : A₁ ⟶ B₁)) ≫ w₂ ≫ R.map ep) =
        c₁ ≫ R.map eq0 ∧
      w₂ ≫ R.map dp1 = c₂ ≫ R.map eq1 := by
  have hf0 : R.map (biprod.fst : A₀ ⊞ A₁ ⟶ A₀) ≫ R.map biprod.inl = 𝟙 _ := by
    have ht : R.map (biprod.fst : A₀ ⊞ A₁ ⟶ A₀) ≫ R.map biprod.inl +
        R.map (biprod.snd : A₀ ⊞ A₁ ⟶ A₁) ≫ R.map biprod.inr = 𝟙 _ := by
      rw [← R.map_comp, ← R.map_comp, ← R.map_add, biprod.total, R.map_id]
    rwa [hA₁.eq_of_tgt (R.map biprod.snd) 0, zero_comp, add_zero] at ht
  have hf1 : R.map (biprod.fst : B₀ ⊞ B₁ ⟶ B₀) ≫ R.map biprod.inl = 𝟙 _ := by
    have ht : R.map (biprod.fst : B₀ ⊞ B₁ ⟶ B₀) ≫ R.map biprod.inl +
        R.map (biprod.snd : B₀ ⊞ B₁ ⟶ B₁) ≫ R.map biprod.inr = 𝟙 _ := by
      rw [← R.map_comp, ← R.map_comp, ← R.map_add, biprod.total, R.map_id]
    rwa [hB₁.eq_of_tgt (R.map biprod.snd) 0, zero_comp, add_zero] at ht
  have hid : R.map d ≫ R.map (biprod.inl : B₀ ⟶ B₀ ⊞ B₁) =
      R.map biprod.inl ≫ R.map (biprod.map d (0 : A₁ ⟶ B₁)) := by
    rw [← R.map_comp, ← R.map_comp, biprod.inl_map]
  have hfd : R.map (biprod.map d (0 : A₁ ⟶ B₁)) ≫ R.map biprod.fst =
      R.map biprod.fst ≫ R.map d := by
    rw [← R.map_comp, ← R.map_comp, biprod.map_fst]
  obtain ⟨v₁, v₂, hv1, hv2⟩ := hlift (R.map biprod.inl ≫ c₁) (R.map biprod.inl ≫ c₂)
    (by
      have h := congrArg (R.map (biprod.inl : A₀ ⟶ A₀ ⊞ A₁) ≫ ·) hc1
      simp only [Preadditive.comp_sub, Preadditive.comp_zsmul, comp_zero, ← Category.assoc,
        ← hid] at h
      simpa only [Category.assoc] using h)
    (by rw [Category.assoc, hc2, comp_zero])
  refine ⟨R.map biprod.fst ≫ v₁, R.map biprod.fst ≫ v₂, ?_, ?_⟩
  · have h := congrArg (R.map (biprod.fst : A₀ ⊞ A₁ ⟶ A₀) ≫ ·) hv1
    simp only [Preadditive.comp_sub, Preadditive.comp_zsmul, ← Category.assoc, hf0,
      Category.id_comp, ← hfd] at h
    simpa only [Category.assoc] using h
  · rw [Category.assoc, hv2, ← Category.assoc, ← Category.assoc, hf1, Category.id_comp]
lemma caseC_notMem {s : ℝ} (hs : 0 < s) :
    s • eVec 2 ∉ nonZeroStalkSet (verdierDual 2 F I0) := by
  let x : E2 := s • eVec 2
  have hxZ : x ∈ ZSet := (z0_eq_zero_iff x).mpr
    ⟨by simp [x, map_smul, coord_eVec], by simp [x, map_smul, coord_eVec]⟩
  intro ⟨m, hnz⟩; apply hnz
  refine dual_stalk_isZero_of_cofinal _ _ _ x m fun W hxW => ?_
  obtain ⟨r₀, hr₀, hsub⟩ := box_sub W.2 hxW
  let r : ℝ := min r₀ (s / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hs)
  let U : Opens X0 := boxOpen x r
  have h0not : (0 : E2) ∉ (U : Set E2) := fun h0 => by
    have h2 := h0 2
    rw [zero_sub, map_neg, abs_neg, show coord 2 x = s by simp [x, map_smul, coord_eVec],
      abs_of_pos hs] at h2
    linarith [min_le_right r₀ (s / 2)]
  have hzF0 : IsZero ((openRes U).obj F0Obj) :=
    (IsZero.iff_id_eq_zero _).mpr (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun V =>
      (closedPush_sections_isZero ptSet (imOpen U V.unop)
        (fun y (hy0 : y = 0) hy => h0not (hy0 ▸ imOpen_le U V.unop hy))).eq_of_src _ _)))
  refine ⟨U, fun _ hy => hsub fun i => lt_of_lt_of_le (hy i) (min_le_left _ _),
    mem_box x hr, fun c hc => ?_⟩
  have := or_add U
  obtain ⟨w₁, w₂, hw1, hw2⟩ := abCaseCRet (openRes U) (A₁ := F0Obj) (B₁ := zeroSh X0)
    F1d hzF0 (or_isZ U (isZero_zeroSh X0))
    (K0.d m (m + 1)) (K0.d (1 + m) (1 + (m + 1))) (eqToHom (congrArg K0.X (add_comm 1 m)))
    (K0.d (m - 1) (m - 1 + 1)) (K0.d (1 + (m - 1)) (1 + (m - 1 + 1)))
    (eqToHom (congrArg K0.X (add_comm 1 (m - 1))))
    (eqToHom (congrArg K0.X (sub_add_cancel m 1).symm))
    (eqToHom (congrArg (fun t => K0.X (1 + t)) (sub_add_cancel m 1).symm))
    (m.negOnePow : ℤ) ((m - 1).negOnePow : ℤ) c.1 c.2
    (congrArg Prod.fst hc) (congrArg Prod.snd hc)
    (fun u₁ u₂ hu1 hu2 => by
      obtain ⟨b', hb'⟩ := f1_dual_exact x hxZ hr m (u₁, u₂) (Prod.ext hu1 hu2)
      have hq := hb'.trans (eqToHom_dualPairMod (sub_add_cancel m 1).symm (u₁, u₂))
      exact ⟨b'.1, b'.2, congrArg Prod.fst hq, congrArg Prod.snd hq⟩)
  exact ⟨(w₁, w₂), (Prod.ext hw1 hw2).trans
    (eqToHom_dualPairMod (sub_add_cancel m 1).symm c).symm⟩
end MO277333
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277333.main) := by
  intro hmain
  have hrel : OMA.S_mo_277333.IsRelativelyOpen
      (OMA.S_mo_277333.nonZeroStalkSet
        (OMA.S_mo_277333.verdierDual 2 MO277333.F MO277333.I0)) :=
    hmain 2 MO277333.X0 MO277333.F MO277333.I0
      MO277333.F_bounded MO277333.F_constructible MO277333.F_relOpen
  let S : Set MO277333.E2 :=
    OMA.S_mo_277333.nonZeroStalkSet (OMA.S_mo_277333.verdierDual 2 MO277333.F MO277333.I0)
  have hWS : MO277333.WSet ⊆ S := fun _ hx => MO277333.caseA_mem hx
  have hcl : closure S = Set.univ :=
    Set.eq_univ_of_subset (closure_mono hWS) MO277333.closure_WSet
  obtain ⟨T, hTopen, hTeq⟩ := isOpen_induced_iff.mp hrel
  have hST : S = T := by
    ext z
    have hzc : z ∈ closure S := hcl.symm ▸ trivial
    exact (Set.ext_iff.mp hTeq ⟨z, hzc⟩).symm
  have hSopen : IsOpen S := hST.symm ▸ hTopen
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hSopen 0 MO277333.caseB_mem
  have hmem : (δ / 2) • MO277333.eVec 2 ∈ S := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, MO277333.norm_eVec, mul_one,
      Real.norm_of_nonneg (le_of_lt (half_pos hδ))]
    linarith
  exact MO277333.caseC_notMem (half_pos hδ) hmem
