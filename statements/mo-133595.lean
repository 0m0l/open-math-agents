import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.RingTheory.TensorProduct.Basic

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace OMA.S_mo_133595

/-- The triple `(W, p₁, p₂)` represents the fiber product `T ×_P U` of two morphisms from
`S`-schemes `t : T ⟶ P` and `φ : U ⟶ P` (identified via Yoneda with elements of `P(T)` and
`P(U)`). -/
def RepresentsFiberProduct {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ Type u)
    {T U : Over S} (t : P.obj (op T)) (φ : P.obj (op U))
    (W : Over S) (p₁ : W ⟶ T) (p₂ : W ⟶ U) : Prop :=
  P.map p₁.op t = P.map p₂.op φ ∧
    ∀ (V : Over S) (g₁ : V ⟶ T) (g₂ : V ⟶ U),
      P.map g₁.op t = P.map g₂.op φ →
        ∃! h : V ⟶ W, h ≫ p₁ = g₁ ∧ h ≫ p₂ = g₂

/-- A morphism `φ : U ⟶ P` from an `S`-scheme to a presheaf `P` is representable by schemes
and etale (Stacks Project, Tag 0262 and Tag 03YK). -/
def IsEtaleMap {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ Type u)
    (U : Over S) (φ : P.obj (op U)) : Prop :=
  ∀ (T : Over S) (t : P.obj (op T)),
    ∃ (W : Over S) (p₁ : W ⟶ T) (p₂ : W ⟶ U),
      RepresentsFiberProduct P t φ W p₁ p₂ ∧ Etale p₁.left

/-- A morphism `φ : U ⟶ P` from an `S`-scheme to a presheaf `P` is representable by schemes,
etale, and surjective (Stacks Project, Tag 025Y). -/
def IsEtaleSurjectiveMap {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ Type u)
    (U : Over S) (φ : P.obj (op U)) : Prop :=
  ∀ (T : Over S) (t : P.obj (op T)),
    ∃ (W : Over S) (p₁ : W ⟶ T) (p₂ : W ⟶ U),
      RepresentsFiberProduct P t φ W p₁ p₂ ∧ Etale p₁.left ∧ Surjective p₁.left

/-- An algebraic space over a base scheme `S` (Stacks Project, Tag 025Y): an fppf sheaf on
`Over S` with representable diagonal and a surjective etale morphism from an `S`-scheme. -/
structure AlgebraicSpace (S : Scheme.{u}) where
  presheaf : (Over S)ᵒᵖ ⥤ Type u
  isSheaf : Presieve.IsSheaf (Scheme.fppfTopology.over S) presheaf
  diagRepresentable :
    ∀ (T : Over S) (a b : presheaf.obj (op T)),
      ∃ (W : Over S) (p : W ⟶ T),
        presheaf.map p.op a = presheaf.map p.op b ∧
          ∀ (V : Over S) (g : V ⟶ T),
            presheaf.map g.op a = presheaf.map g.op b →
              ∃! h : V ⟶ W, h ≫ p = g
  exists_etale_surjective :
    ∃ (U : Over S) (φ : presheaf.obj (op U)),
      IsEtaleSurjectiveMap presheaf U φ

/-- Objects of the small etale site `X_etale` of an algebraic space `X` over `S`
(Stacks Project, Tag 03YC): `S`-schemes equipped with an etale morphism to `X`. -/
structure SmallEtale {S : Scheme.{u}} (X : AlgebraicSpace S) where
  obj : Over S
  map : X.presheaf.obj (op obj)
  isEtale : IsEtaleMap X.presheaf obj map

/-- Morphisms in `SmallEtale X`: morphisms of `S`-schemes over `X`. -/
structure SmallEtale.Hom {S : Scheme.{u}} {X : AlgebraicSpace S}
    (u v : SmallEtale X) where
  hom : u.obj ⟶ v.obj
  w : X.presheaf.map hom.op v.map = u.map

instance instCategorySmallEtale {S : Scheme.{u}} (X : AlgebraicSpace S) :
    Category.{u} (SmallEtale X) where
  Hom := SmallEtale.Hom
  id u := ⟨𝟙 u.obj, X.presheaf.map_id_apply _ u.map⟩
  comp f g := ⟨f.hom ≫ g.hom,
    (X.presheaf.map_comp_apply g.hom.op f.hom.op _).trans
      ((congrArg (X.presheaf.map f.hom.op) g.w).trans f.w)⟩
  id_comp f := (have ex : ∀ {Y : AlgebraicSpace S} {x y : SmallEtale Y}
        {a b : SmallEtale.Hom x y}, a.hom = b.hom → a = b
      | _, _, _, ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; ex) (Category.id_comp (SmallEtale.Hom.hom f))
  comp_id f := (have ex : ∀ {Y : AlgebraicSpace S} {x y : SmallEtale Y}
        {a b : SmallEtale.Hom x y}, a.hom = b.hom → a = b
      | _, _, _, ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; ex) (Category.comp_id (SmallEtale.Hom.hom f))
  assoc f g h := (have ex : ∀ {Y : AlgebraicSpace S} {x y : SmallEtale Y}
        {a b : SmallEtale.Hom x y}, a.hom = b.hom → a = b
      | _, _, _, ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; ex)
    (Category.assoc (SmallEtale.Hom.hom f) (SmallEtale.Hom.hom g) (SmallEtale.Hom.hom h))

/-- Forgetful functor from `SmallEtale X` to `Scheme.{u}`. -/
def SmallEtale.toScheme {S : Scheme.{u}} (X : AlgebraicSpace S) :
    SmallEtale X ⥤ Scheme.{u} where
  obj u := u.obj.left
  map f := (SmallEtale.Hom.hom f).left
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Grothendieck topology on the small etale site `SmallEtale X` induced from the etale
topology on `Scheme.{u}` (Stacks Project, Tag 03YC). -/
def smallEtaleTopology {S : Scheme.{u}} (X : AlgebraicSpace S) :
    GrothendieckTopology (SmallEtale X) :=
  (SmallEtale.toScheme X).inducedTopology Scheme.etaleTopology

instance instIsContinuousSmallEtaleToScheme {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (SmallEtale.toScheme X).IsContinuous (smallEtaleTopology X) Scheme.etaleTopology :=
  inferInstanceAs <|
    (SmallEtale.toScheme X).IsContinuous
      ((SmallEtale.toScheme X).inducedTopology Scheme.etaleTopology) Scheme.etaleTopology

/-- The global-sections presheaf `U ↦ Γ(U, ⊤)` on `Scheme.{u}` is represented by affine
`1`-space `Spec (MvPolynomial PUnit ℤ)`. -/
noncomputable def globalSectionsRepresentable :
    (Scheme.Γ ⋙ forget₂ CommRingCat RingCat ⋙ forget RingCat).RepresentableBy
      (Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ)))) where
  homEquiv {U} :=
    (AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1} (X := U)).trans
      (@Equiv.mk (PUnit.{u + 1} → Γ(U, ⊤)) Γ(U, ⊤)
      (fun f => f PUnit.unit) (fun a _ => a) (fun _ => rfl) (fun _ => rfl))
  homEquiv_comp _ _ := rfl

/-- The big etale structure sheaf `U ↦ Γ(U, ⊤)` on `Scheme.{u}`. -/
noncomputable def schemeEtaleRingSheaf : Sheaf Scheme.etaleTopology RingCat.{u} where
  obj := Scheme.Γ ⋙ forget₂ CommRingCat RingCat
  property R U S hS :=
    have hSub : Scheme.etaleTopology.{u}.Subcanonical :=
      GrothendieckTopology.Subcanonical.of_le
        (Scheme.etaleTopology_le_proetaleTopology.trans
          Scheme.proetaleTopology_le_fpqcTopology)
    have hType : Presieve.IsSheafFor
        (Scheme.Γ ⋙ forget₂ CommRingCat RingCat ⋙ forget RingCat) S.arrows :=
      @GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _ _ _ hSub _
        ⟨_, ⟨globalSectionsRepresentable⟩⟩ U S hS
    fun x hx =>
      let eltFam (r : R) : Presieve.FamilyOfElements
          (Scheme.Γ ⋙ forget₂ CommRingCat RingCat ⋙ forget RingCat) S.arrows :=
        fun _ g hg => (x g hg).hom r
      have heltComp (r : R) : (eltFam r).Compatible :=
        fun {_ _ _} g₁ g₂ _ _ hg₁ hg₂ heq =>
          congrFun (congrArg (fun k : R ⟶ _ => (k.hom : R → _)) (hx g₁ g₂ hg₁ hg₂ heq)) r
      let glue (r : R) : Γ(U, ⊤) := hType.amalgamate (eltFam r) (heltComp r)
      have hglue (r : R) {V : Scheme.{u}} (g : V ⟶ U) (hg : S.arrows g) :
          g.appTop.hom (glue r) = (x g hg).hom r :=
        hType.valid_glue (heltComp r) g hg
      have hsep {a b : Γ(U, ⊤)}
          (h : ∀ {V : Scheme.{u}} (g : V ⟶ U) (_ : S.arrows g),
            g.appTop.hom a = g.appTop.hom b) : a = b :=
        hType.isSeparatedFor.ext fun _ g hg => h g hg
      let φ : R ⟶ RingCat.of Γ(U, ⊤) := RingCat.ofHom
        { toFun := glue
          map_one' := hsep fun g hg =>
            (hglue 1 g hg).trans ((map_one (x g hg).hom).trans (map_one g.appTop.hom).symm)
          map_mul' := fun r₁ r₂ => hsep fun g hg =>
            (hglue (r₁ * r₂) g hg).trans ((map_mul (x g hg).hom r₁ r₂).trans
              ((congrArg₂ (· * ·) (hglue r₁ g hg).symm (hglue r₂ g hg).symm).trans
                (map_mul g.appTop.hom (glue r₁) (glue r₂)).symm))
          map_zero' := hsep fun g hg =>
            (hglue 0 g hg).trans ((map_zero (x g hg).hom).trans (map_zero g.appTop.hom).symm)
          map_add' := fun r₁ r₂ => hsep fun g hg =>
            (hglue (r₁ + r₂) g hg).trans ((map_add (x g hg).hom r₁ r₂).trans
              ((congrArg₂ (· + ·) (hglue r₁ g hg).symm (hglue r₂ g hg).symm).trans
                (map_add g.appTop.hom (glue r₁) (glue r₂)).symm)) }
      ⟨φ,
        fun _ g hg => RingCat.hom_ext (RingHom.ext fun r => hglue r g hg),
        fun _ hψ => RingCat.hom_ext (RingHom.ext fun r =>
          hsep fun g hg =>
            (congrFun (congrArg (fun k : R ⟶ _ => (k.hom : R → _)) (hψ g hg)) r).trans
              (hglue r g hg).symm)⟩

/-- The structure sheaf `O_X` of rings on `SmallEtale X`, assigning `Γ(U, ⊤)` to each
`U ∈ SmallEtale X` (Stacks Project, Tag 03YD). -/
noncomputable def structureSheaf {S : Scheme.{u}} (X : AlgebraicSpace S) :
    Sheaf (smallEtaleTopology X) RingCat.{u} :=
  ((SmallEtale.toScheme X).sheafPushforwardContinuous
    RingCat.{u} (smallEtaleTopology X) Scheme.etaleTopology).obj schemeEtaleRingSheaf

/-- The category `Mod(O_X)` of sheaves of `O_X`-modules on `SmallEtale X`. -/
abbrev Modules {S : Scheme.{u}} (X : AlgebraicSpace S) :=
  SheafOfModules.{u} (structureSheaf X)

/-- The ring of sections `O_X(u) = Γ(u, ⊤)` is commutative (extending its `RingCat` instance). -/
noncomputable instance instCommRingStructureObj {S : Scheme.{u}} (X : AlgebraicSpace S)
    (u : SmallEtale X) : CommRing ((structureSheaf X).obj.obj (op u)) :=
  { (inferInstance : Ring ((structureSheaf X).obj.obj (op u))) with
    mul_comm := (Γ(u.obj.left, ⊤)).commRing.mul_comm }

/-- Canonical base-change map `O_X(v) ⊗_{O_X(u)} F(u) ⟶ F(v)` associated to a morphism
`g : v ⟶ u` in `SmallEtale X` and an `O_X`-module `F` (sending `b ⊗ m ↦ b • F(g)(m)`). -/
noncomputable def affineBaseChange {S : Scheme.{u}} (X : AlgebraicSpace S)
    (F : Modules X) {u v : SmallEtale X} (g : v ⟶ u) :
    let _ : Module ((structureSheaf X).obj.obj (op u)) ((structureSheaf X).obj.obj (op v)) :=
      Module.compHom ((structureSheaf X).obj.obj (op v)) ((structureSheaf X).obj.map g.op).hom
    TensorProduct ((structureSheaf X).obj.obj (op u))
      ((structureSheaf X).obj.obj (op v)) (F.val.obj (op u)) →
      F.val.obj (op v) :=
  let φ : ((structureSheaf X).obj.obj (op u)) →+* ((structureSheaf X).obj.obj (op v)) :=
    ((structureSheaf X).obj.map g.op).hom
  let _ : Module ((structureSheaf X).obj.obj (op u)) ((structureSheaf X).obj.obj (op v)) :=
    Module.compHom ((structureSheaf X).obj.obj (op v)) φ
  let _ : Module ((structureSheaf X).obj.obj (op u)) (F.val.obj (op v)) :=
    Module.compHom (F.val.obj (op v)) φ
  let bilin : ((structureSheaf X).obj.obj (op v)) →ₗ[(structureSheaf X).obj.obj (op u)]
      (F.val.obj (op u) →ₗ[(structureSheaf X).obj.obj (op u)] F.val.obj (op v)) :=
    { toFun := fun b =>
        { toFun := fun m =>
            @HSMul.hSMul ((structureSheaf X).obj.obj (op v)) (F.val.obj (op v))
              (F.val.obj (op v)) instHSMul b ((F.val.map g.op).hom m)
          map_add' := fun m₁ m₂ =>
            (congrArg (fun z : F.val.obj (op v) =>
              @HSMul.hSMul ((structureSheaf X).obj.obj (op v)) _ _ instHSMul b z)
              (map_add (F.val.map g.op).hom m₁ m₂)).trans
              (smul_add b ((F.val.map g.op).hom m₁) ((F.val.map g.op).hom m₂))
          map_smul' := fun r m =>
            (congrArg (fun z : F.val.obj (op v) =>
              @HSMul.hSMul ((structureSheaf X).obj.obj (op v)) _ _ instHSMul b z)
              (F.val.map_smul g.op r m)).trans
              ((smul_smul b (φ r) ((F.val.map g.op).hom m)).trans
                ((congrArg (fun c : (structureSheaf X).obj.obj (op v) =>
                    @HSMul.hSMul ((structureSheaf X).obj.obj (op v)) _ _ instHSMul c
                      ((F.val.map g.op).hom m))
                  (mul_comm b (φ r))).trans
                  (smul_smul (φ r) b ((F.val.map g.op).hom m)).symm)) }
      map_add' := fun b₁ b₂ => LinearMap.ext fun m =>
        add_smul b₁ b₂ ((F.val.map g.op).hom m)
      map_smul' := fun r b => LinearMap.ext fun m =>
        (smul_smul (φ r) b ((F.val.map g.op).hom m)).symm }
  TensorProduct.lift bilin

/-- A sheaf of `O_X`-modules `F` on `SmallEtale X` is quasi-coherent (Stacks Project, Tag 03DL,
Tag 03M0, and Tag 03M1) if for every morphism `g : v ⟶ u` in `SmallEtale X` between affine
schemes, the canonical base-change map `Γ(v, ⊤) ⊗_{Γ(u, ⊤)} F(u) ⟶ F(v)` is bijective. -/
def isQuasiCoherentProp {S : Scheme.{u}} (X : AlgebraicSpace S) :
    ObjectProperty (Modules X) :=
  fun F =>
    ∀ {u v : SmallEtale X} [IsAffine u.obj.left] [IsAffine v.obj.left] (g : v ⟶ u),
      Function.Bijective (affineBaseChange X F g)

/-- An `O_X`-module `F` on `SmallEtale X` is of finite type (Stacks Project, Tag 03F0 and
Tag 04J2) if every `u ∈ SmallEtale X` admits an etale covering `{g_i : v_i ⟶ u}` such that on
each `v_i` there are finitely many sections `s : Fin n → F(v_i)` locally generating `F|_{v_i}`. -/
def IsFiniteTypeModule {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X) : Prop :=
  ∀ u : SmallEtale X,
    ∃ (ι : Type u) (v : ι → SmallEtale X) (g : ∀ i, v i ⟶ u),
      Sieve.ofArrows v g ∈ smallEtaleTopology X u ∧
        ∀ i : ι, ∃ (n : ℕ) (s : Fin n → F.val.obj (op (v i))),
          ∀ (w : SmallEtale X) (k : w ⟶ v i) (m : F.val.obj (op w)),
            ∃ (κ : Type u) (z : κ → SmallEtale X) (h : ∀ j, z j ⟶ w),
              Sieve.ofArrows z h ∈ smallEtaleTopology X w ∧
                ∀ j : κ, ∃ c : Fin n → (structureSheaf X).obj.obj (op (z j)),
                  F.val.map (h j).op m =
                    ∑ r : Fin n, c r • F.val.map (h j ≫ k).op (s r)

/-- The full subcategory `QCoh(O_X)` of quasi-coherent `O_X`-modules on `SmallEtale X`
(Stacks Project, Tag 03YE and Tag 03M1). -/
noncomputable abbrev QCoh {S : Scheme.{u}} (X : AlgebraicSpace S) :=
  (isQuasiCoherentProp X).FullSubcategory

/-- The canonical inclusion functor `QCoh(O_X) ⥤ Mod(O_X)`. -/
noncomputable abbrev qcohInclusion {S : Scheme.{u}} (X : AlgebraicSpace S) : QCoh X ⥤ Modules X :=
  (isQuasiCoherentProp X).ι

/-- The structure sheaf `O_X` viewed as an object of `Mod(O_X)`. -/
noncomputable abbrev structureModule {S : Scheme.{u}} (X : AlgebraicSpace S) : Modules X :=
  SheafOfModules.unit (structureSheaf X)

/-- The structure sheaf `O_X` is quasi-coherent, hence defines an object of `QCoh(O_X)`. -/
noncomputable def structureModuleQCoh {S : Scheme.{u}} (X : AlgebraicSpace S) : QCoh X :=
  ⟨structureModule X, fun {u v} _ _ g =>
    let φ : ((structureSheaf X).obj.obj (op u)) →+* ((structureSheaf X).obj.obj (op v)) :=
      ((structureSheaf X).obj.map g.op).hom
    let _ : Module ((structureSheaf X).obj.obj (op u)) ((structureSheaf X).obj.obj (op v)) :=
      Module.compHom ((structureSheaf X).obj.obj (op v)) φ
    let e := TensorProduct.rid
      ((structureSheaf X).obj.obj (op u))
      ((structureSheaf X).obj.obj (op v))
    have heq : ∀ z, affineBaseChange X (structureModule X) g z = e z := fun z =>
      TensorProduct.induction_on z rfl
        (fun b a => mul_comm b (φ a))
        (fun x₁ x₂ hx₁ hx₂ =>
          (map_add _ x₁ x₂).trans ((congrArg₂ (· + ·) hx₁ hx₂).trans (map_add e x₁ x₂).symm))
    ⟨fun x y hxy => e.injective ((heq x).symm.trans (hxy.trans (heq y))),
      fun b => ⟨e.symm b, (heq (e.symm b)).trans (e.apply_symm_apply b)⟩⟩⟩

/-- Scalar multiplication by a local section `a ∈ Γ(u, ⊤)` as an `O_X|_u`-linear endomorphism
of the restricted module `F|_u`. -/
noncomputable def scalarEnd {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X)
    (u : SmallEtale X) (a : (structureSheaf X).obj.obj (op u)) : F.over u ⟶ F.over u where
  val :=
    { app := fun w =>
        let r₀ : ((structureSheaf X).over u).obj.obj w :=
          ((structureSheaf X).obj.map w.unop.hom.op).hom a
        have hcomm : ∀ r : ((structureSheaf X).over u).obj.obj w, r₀ * r = r * r₀ :=
          fun r => (Γ(w.unop.left.obj.left, ⊤)).commRing.mul_comm r₀ r
        ModuleCat.ofHom (X := (F.over u).val.obj w) (Y := (F.over u).val.obj w)
          { toFun := fun m => r₀ • m
            map_add' := fun m₁ m₂ => smul_add r₀ m₁ m₂
            map_smul' := fun r m =>
              (smul_smul r₀ r m).trans
                ((congrArg (· • m) (hcomm r)).trans (smul_smul r r₀ m).symm) }
      naturality := fun {w₁ w₂} k => ModuleCat.hom_ext (LinearMap.ext fun m =>
        (((F.over u).val.map_smul k _ m).trans
          (congrArg (· • (F.over u).val.map k m)
            ((RingCat.comp_apply ((structureSheaf X).obj.map w₁.unop.hom.op)
                ((structureSheaf X).obj.map k.unop.left.op) a).symm.trans
              ((congrArg (fun h => h a)
                ((structureSheaf X).obj.map_comp w₁.unop.hom.op k.unop.left.op).symm).trans
                (congrArg (fun q : w₂.unop.left ⟶ u => ((structureSheaf X).obj.map q.op) a)
                  (Over.w k.unop)))))).symm) }

/-- Restriction of an endomorphism of `F|_u` along a morphism `g : v ⟶ u` in `SmallEtale X`. -/
noncomputable def restrictEnd {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X)
    {u v : SmallEtale X} (g : v ⟶ u) (η : F.over u ⟶ F.over u) : F.over v ⟶ F.over v :=
  (SheafOfModules.overMap (structureSheaf X) g).map η

/-- Characterization of the internal endomorphism `O_X`-module `E = End_{O_X}(F)` together with
its canonical scalar-action morphism `φ : O_X ⟶ End_{O_X}(F)`: sections of `E` over each
`u ∈ SmallEtale X` naturally identify `O_X(u)`-linearly with `End_{O_X|_u}(F|_u)`, and `φ` sends
each `a ∈ O_X(u)` to scalar multiplication by `a` on `F|_u`. -/
def IsSheafEnd {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X)
    (E : Modules X) (φ : structureModule X ⟶ E) : Prop :=
  ∃ e : ∀ u : SmallEtale X, E.val.obj (op u) ≃+ (F.over u ⟶ F.over u),
    (∀ (u : SmallEtale X) (a : (structureSheaf X).obj.obj (op u)) (x : E.val.obj (op u)),
      e u (a • x) = scalarEnd X F u a ≫ e u x) ∧
    (∀ {u v : SmallEtale X} (g : v ⟶ u) (x : E.val.obj (op u)),
      e v (E.val.map g.op x) = restrictEnd X F g (e u x)) ∧
    (∀ (u : SmallEtale X) (a : (structureSheaf X).obj.obj (op u)),
      e u (φ.val.app (op u) a) = scalarEnd X F u a)

/-- Given a morphism `φ : O_X ⟶ E` in `Mod(O_X)` and a coherator `Q : Mod(O_X) ⥤ QCoh(O_X)`
(right adjoint to the inclusion `qcohInclusion X : QCoh(O_X) ⥤ Mod(O_X)`, Stacks Project,
Tag 08D6 and Tag 077V), the induced morphism `O_X ⟶ Q(E)` viewed in `Mod(O_X)`. -/
noncomputable def coheratorHom {S : Scheme.{u}} (X : AlgebraicSpace S)
    {E : Modules X} (φ : structureModule X ⟶ E)
    (Q : Modules X ⥤ QCoh X) (adj : qcohInclusion X ⊣ Q) :
    structureModule X ⟶ (qcohInclusion X).obj (Q.obj E) :=
  (qcohInclusion X).map ((adj.homEquiv (structureModuleQCoh X) E) φ)

/-- The kernel ideal sheaf of a morphism `ψ : O_X ⟶ M` in `Mod(O_X)`, assigning to each
`u ∈ SmallEtale X` the ideal `ker(ψ_u) ≤ Γ(u, ⊤)`. -/
noncomputable def kernelIdeal {S : Scheme.{u}} (X : AlgebraicSpace S)
    {M : Modules X} (ψ : structureModule X ⟶ M) (u : SmallEtale X) :
    Ideal ((structureSheaf X).obj.obj (op u)) :=
  LinearMap.ker (ψ.val.app (op u)).hom

/-- A closed algebraic subspace `Z ⊆ X` of an algebraic space `X` over `S`
(Stacks Project, Tag 0260 and Tag 03M4): a subfunctor of `X` whose base change along every
morphism `T ⟶ X` from an `S`-scheme is represented by a closed immersion into `T`. -/
structure ClosedSubspace {S : Scheme.{u}} (X : AlgebraicSpace S) where
  contains : ∀ T : Over S, Set (X.presheaf.obj (op T))
  map_mem : ∀ {V T : Over S} (g : V ⟶ T) {t : X.presheaf.obj (op T)},
    t ∈ contains T → X.presheaf.map g.op t ∈ contains V
  pullback_closed :
    ∀ (T : Over S) (t : X.presheaf.obj (op T)),
      ∃ (W : Over S) (i : W ⟶ T),
        IsClosedImmersion i.left ∧
          X.presheaf.map i.op t ∈ contains W ∧
          ∀ (V : Over S) (g : V ⟶ T),
            X.presheaf.map g.op t ∈ contains V →
              ∃! h : V ⟶ W, h ≫ i = g

instance instPartialOrderClosedSubspace {S : Scheme.{u}} (X : AlgebraicSpace S) :
    PartialOrder (ClosedSubspace X) where
  le Z₁ Z₂ := ∀ T : Over S, Z₁.contains T ⊆ Z₂.contains T
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ T _ h := h₂ T (h₁ T h)
  le_antisymm _ _ h₁ h₂ :=
    (have ex : ∀ {Z₁ Z₂ : ClosedSubspace X},
        Z₁.contains = Z₂.contains → Z₁ = Z₂
      | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl; ex)
      (funext fun T => Set.Subset.antisymm (h₁ T) (h₂ T))

/-- The underlying presheaf of a closed subspace `Z ⊆ X`. -/
def ClosedSubspace.subpresheaf {S : Scheme.{u}} {X : AlgebraicSpace S}
    (Z : ClosedSubspace X) : (Over S)ᵒᵖ ⥤ Type u where
  obj T := {t : X.presheaf.obj T // t ∈ Z.contains T.unop}
  map f := TypeCat.ofHom fun t => ⟨X.presheaf.map f t.1, Z.map_mem f.unop t.2⟩
  map_id _ := ConcreteCategory.hom_ext _ _ (fun t =>
    Subtype.ext (X.presheaf.map_id_apply _ t.1))
  map_comp f g := ConcreteCategory.hom_ext _ _ (fun t =>
    Subtype.ext (X.presheaf.map_comp_apply f g t.1))

/-- Every closed subspace `Z ⊆ X` is itself an algebraic space over `S`. -/
noncomputable def ClosedSubspace.toAlgebraicSpace {S : Scheme.{u}} {X : AlgebraicSpace S}
    (Z : ClosedSubspace X) : AlgebraicSpace S where
  presheaf := Z.subpresheaf
  isSheaf T R hR x hx :=
    let xX : Presieve.FamilyOfElements X.presheaf R.arrows := fun _ g hg => (x g hg).1
    have hxX : xX.Compatible := fun {_ _ _} g₁ g₂ _ _ hg₁ hg₂ heq =>
      congrArg Subtype.val (hx g₁ g₂ hg₁ hg₂ heq)
    have hXR : Presieve.IsSheafFor X.presheaf R.arrows := X.isSheaf R hR
    let amX : X.presheaf.obj (op T) := hXR.amalgamate xX hxX
    have hamX : ∀ {V : Over S} (g : V ⟶ T) (hg : R.arrows g),
        X.presheaf.map g.op amX = (x g hg).1 :=
      fun g hg => hXR.valid_glue hxX g hg
    let hpull := Z.pullback_closed T amX
    let W : Over S := Classical.choose hpull
    let i : W ⟶ T := Classical.choose (Classical.choose_spec hpull)
    have hi : IsClosedImmersion i.left ∧ X.presheaf.map i.op amX ∈ Z.contains W ∧
        ∀ (V : Over S) (g : V ⟶ T), X.presheaf.map g.op amX ∈ Z.contains V →
          ∃! h : V ⟶ W, h ≫ i = g :=
      Classical.choose_spec (Classical.choose_spec hpull)
    have hex : ∀ {V : Over S} (g : V ⟶ T) (_ : R.arrows g), ∃ h : V ⟶ W, h ≫ i = g :=
      fun {V} g hg => (hi.2.2 V g ((hamX g hg).symm ▸ (x g hg).2)).exists
    let liftFam : Presieve.FamilyOfElements (yoneda.obj W) R.arrows :=
      fun _ g hg => Classical.choose (hex g hg)
    have hlift : ∀ {V : Over S} (g : V ⟶ T) (hg : R.arrows g), liftFam g hg ≫ i = g :=
      fun g hg => Classical.choose_spec (hex g hg)
    have hliftComp : liftFam.Compatible := fun {_ _ R'} f₁ f₂ g₁ g₂ hg₁ hg₂ heq =>
      have hmem₁ : X.presheaf.map (f₁ ≫ g₁).op amX ∈ Z.contains R' :=
        (X.presheaf.map_comp_apply g₁.op f₁.op amX).symm ▸
          Z.map_mem f₁ ((hamX g₁ hg₁).symm ▸ (x g₁ hg₁).2)
      (hi.2.2 R' (f₁ ≫ g₁) hmem₁).unique
        ((Category.assoc f₁ (liftFam g₁ hg₁) i).trans (congrArg (f₁ ≫ ·) (hlift g₁ hg₁)))
        ((Category.assoc f₂ (liftFam g₂ hg₂) i).trans
          ((congrArg (f₂ ≫ ·) (hlift g₂ hg₂)).trans heq.symm))
    have hYon : Presieve.IsSheafFor (yoneda.obj W) R.arrows :=
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj W) R hR
    have hYonT : Presieve.IsSheafFor (yoneda.obj T) R.arrows :=
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj T) R hR
    let s : T ⟶ W := hYon.amalgamate liftFam hliftComp
    have hs : s ≫ i = 𝟙 T :=
      hYonT.isSeparatedFor.ext fun _ g hg =>
        (Category.assoc g s i).symm.trans
          ((congrArg (· ≫ i) (hYon.valid_glue hliftComp g hg)).trans
            ((hlift g hg).trans (Category.comp_id g).symm))
    have hmem : amX ∈ Z.contains T :=
      have h1 : X.presheaf.map (s ≫ i).op amX ∈ Z.contains T :=
        (X.presheaf.map_comp_apply i.op s.op amX).symm ▸ Z.map_mem s hi.2.1
      have h2 : X.presheaf.map (s ≫ i).op amX = amX :=
        (congrArg (fun k : T ⟶ T => X.presheaf.map k.op amX) hs).trans
          (X.presheaf.map_id_apply _ amX)
      h2 ▸ h1
    ⟨⟨amX, hmem⟩,
      fun _ g hg => Subtype.ext (hamX g hg),
      fun _ hy => Subtype.ext (hXR.isSeparatedFor.ext
        fun _ g hg => (congrArg Subtype.val (hy g hg)).trans (hamX g hg).symm)⟩
  diagRepresentable T a b :=
    let ⟨W, p, hp, huniv⟩ := X.diagRepresentable T a.1 b.1
    ⟨W, p, Subtype.ext hp, fun V g hg => huniv V g (congrArg Subtype.val hg)⟩
  exists_etale_surjective :=
    let ⟨U, φ, hφ⟩ := X.exists_etale_surjective
    let ⟨UZ, i, _, hi_mem, hi_univ⟩ := Z.pullback_closed U φ
    ⟨UZ, ⟨X.presheaf.map i.op φ, hi_mem⟩, fun T t =>
      let ⟨W, p₁, p₂, ⟨hp_eq, hp_univ⟩, het, hsurj⟩ := hφ T t.1
      have hp₂_mem : X.presheaf.map p₂.op φ ∈ Z.contains W := hp_eq ▸ Z.map_mem p₁ t.2
      let ⟨q, hq, _⟩ := hi_univ W p₂ hp₂_mem
      have hcomm : X.presheaf.map p₁.op t.1 =
          X.presheaf.map q.op (X.presheaf.map i.op φ) :=
        hp_eq.trans
          ((congrArg (fun k : W ⟶ U => X.presheaf.map k.op φ) hq.symm).trans
            (X.presheaf.map_comp_apply i.op q.op φ))
      ⟨W, p₁, q,
        ⟨Subtype.ext hcomm,
          fun V g₁ g₂ hg =>
            let ⟨h, ⟨hh₁, hh₂⟩, huniq⟩ := hp_univ V g₁ (g₂ ≫ i)
              ((congrArg Subtype.val hg).trans
                (show X.presheaf.map g₂.op (X.presheaf.map i.op φ) =
                    X.presheaf.map (g₂ ≫ i).op φ from
                  (X.presheaf.map_comp_apply i.op g₂.op φ).symm))
            have hgi_mem : X.presheaf.map (g₂ ≫ i).op φ ∈ Z.contains V :=
              (X.presheaf.map_comp_apply i.op g₂.op φ).symm ▸
                Z.map_mem g₂ hi_mem
            have hq_eq : h ≫ q = g₂ :=
              (hi_univ V (g₂ ≫ i) hgi_mem).unique
                ((Category.assoc h q i).trans ((congrArg (h ≫ ·) hq).trans hh₂)) rfl
            ⟨h, ⟨hh₁, hq_eq⟩, fun h' ⟨hh'₁, hh'₂⟩ =>
              huniq h' ⟨hh'₁,
                (((congrArg (· ≫ i) hh'₂).symm.trans (Category.assoc h' q i)).trans
                  (congrArg (h' ≫ ·) hq)).symm⟩⟩⟩,
        het, hsurj⟩⟩

/-- Chosen scheme `u ×_X Z` representing the pullback of a closed subspace `Z ⊆ X` along
`u ∈ SmallEtale X`. -/
noncomputable def ClosedSubspace.pullbackObj {S : Scheme.{u}} {X : AlgebraicSpace S}
    (Z : ClosedSubspace X) (u : SmallEtale X) : Over S :=
  Classical.choose (Z.pullback_closed u.obj u.map)

/-- The canonical closed immersion `u ×_X Z ⟶ u` for `Z ⊆ X` and `u ∈ SmallEtale X`. -/
noncomputable def ClosedSubspace.pullbackHom {S : Scheme.{u}} {X : AlgebraicSpace S}
    (Z : ClosedSubspace X) (u : SmallEtale X) : Z.pullbackObj u ⟶ u.obj :=
  Classical.choose (Classical.choose_spec (Z.pullback_closed u.obj u.map))

/-- Unique morphism `u ×_X Z ⟶ v ×_X Z` induced by a morphism `f : u ⟶ v` in `SmallEtale X`,
bundled with its commutativity with `Z.pullbackHom`. -/
noncomputable def ClosedSubspace.pullbackLiftSub {S : Scheme.{u}} {X : AlgebraicSpace S}
    (Z : ClosedSubspace X) {u v : SmallEtale X} (f : u ⟶ v) :
    { h : Z.pullbackObj u ⟶ Z.pullbackObj v //
      h ≫ Z.pullbackHom v = Z.pullbackHom u ≫ SmallEtale.Hom.hom f } :=
  have hu := Classical.choose_spec (Classical.choose_spec (Z.pullback_closed u.obj u.map))
  have hv := Classical.choose_spec (Classical.choose_spec (Z.pullback_closed v.obj v.map))
  have hex : ∃ h : Z.pullbackObj u ⟶ Z.pullbackObj v,
      h ≫ Z.pullbackHom v = Z.pullbackHom u ≫ SmallEtale.Hom.hom f :=
    (hv.2.2 (Z.pullbackObj u) (Z.pullbackHom u ≫ SmallEtale.Hom.hom f)
      ((X.presheaf.map_comp_apply (SmallEtale.Hom.hom f).op
        (Z.pullbackHom u).op v.map).symm ▸
          (congrArg (X.presheaf.map (Z.pullbackHom u).op) (SmallEtale.Hom.w f)).symm ▸
            hu.2.1)).exists
  ⟨Classical.choose hex, Classical.choose_spec hex⟩

/-- Underlying morphism `u ×_X Z ⟶ v ×_X Z` induced by `f : u ⟶ v` in `SmallEtale X`. -/
noncomputable def ClosedSubspace.pullbackLift {S : Scheme.{u}} {X : AlgebraicSpace S}
    (Z : ClosedSubspace X) {u v : SmallEtale X} (f : u ⟶ v) :
    Z.pullbackObj u ⟶ Z.pullbackObj v :=
  (Z.pullbackLiftSub f).1

/-- Pullback functor `SmallEtale X ⥤ SmallEtale Z` sending `u` to `u ×_X Z`. -/
noncomputable def ClosedSubspace.restrictEtale {S : Scheme.{u}} {X : AlgebraicSpace S}
    (Z : ClosedSubspace X) : SmallEtale X ⥤ SmallEtale Z.toAlgebraicSpace where
  obj u :=
    { obj := Z.pullbackObj u
      map := ⟨X.presheaf.map (Z.pullbackHom u).op u.map, (Classical.choose_spec
        (Classical.choose_spec (Z.pullback_closed u.obj u.map))).2.1⟩
      isEtale := fun T t =>
        let ⟨W, p₁, p₂, ⟨hp_eq, hp_univ⟩, het⟩ := u.isEtale T t.1
        have hp₂_mem : X.presheaf.map p₂.op u.map ∈ Z.contains W := hp_eq ▸ Z.map_mem p₁ t.2
        let ⟨q, hq, _⟩ := (Classical.choose_spec (Classical.choose_spec (Z.pullback_closed u.obj
          u.map))).2.2 W p₂ hp₂_mem
        have hcomm : X.presheaf.map p₁.op t.1 =
            X.presheaf.map q.op (X.presheaf.map (Z.pullbackHom u).op u.map) :=
          hp_eq.trans
            ((congrArg (fun k : W ⟶ u.obj => X.presheaf.map k.op u.map) hq.symm).trans
              (X.presheaf.map_comp_apply (Z.pullbackHom u).op q.op u.map))
        ⟨W, p₁, q,
          ⟨Subtype.ext hcomm,
            fun V g₁ g₂ hg =>
              let ⟨h, ⟨hh₁, hh₂⟩, huniq⟩ := hp_univ V g₁ (g₂ ≫ Z.pullbackHom u)
                ((congrArg Subtype.val hg).trans
                  (show X.presheaf.map g₂.op (X.presheaf.map (Z.pullbackHom u).op u.map) =
                      X.presheaf.map (g₂ ≫ Z.pullbackHom u).op u.map from
                    (X.presheaf.map_comp_apply (Z.pullbackHom u).op g₂.op u.map).symm))
              have hgi_mem : X.presheaf.map (g₂ ≫ Z.pullbackHom u).op u.map ∈ Z.contains V :=
                (X.presheaf.map_comp_apply
                  (Z.pullbackHom u).op g₂.op u.map).symm ▸
                    Z.map_mem g₂ (Classical.choose_spec (Classical.choose_spec (Z.pullback_closed
                      u.obj u.map))).2.1
              have hq_eq : h ≫ q = g₂ :=
                ((Classical.choose_spec (Classical.choose_spec (Z.pullback_closed u.obj
                  u.map))).2.2 V (g₂ ≫ Z.pullbackHom u) hgi_mem).unique
                  ((Category.assoc h q _).trans ((congrArg (h ≫ ·) hq).trans hh₂)) rfl
              ⟨h, ⟨hh₁, hq_eq⟩, fun h' ⟨hh'₁, hh'₂⟩ =>
                huniq h' ⟨hh'₁,
                  (((congrArg (· ≫ Z.pullbackHom u) hh'₂).symm.trans
                    (Category.assoc h' q _)).trans (congrArg (h' ≫ ·) hq)).symm⟩⟩⟩,
          het⟩ }
  map {u v} f :=
    { hom := Z.pullbackLift f
      w := Subtype.ext
        ((X.presheaf.map_comp_apply (Z.pullbackHom v).op
            (Z.pullbackLift f).op v.map).symm.trans
          ((congrArg (fun k : Z.pullbackObj u ⟶ v.obj => X.presheaf.map k.op v.map)
              (Z.pullbackLiftSub f).2).trans
            ((X.presheaf.map_comp_apply (SmallEtale.Hom.hom f).op
                (Z.pullbackHom u).op v.map).trans
              (congrArg (X.presheaf.map (Z.pullbackHom u).op) (SmallEtale.Hom.w f))))) }
  map_id u := (have ex : ∀ {Y : AlgebraicSpace S} {x y : SmallEtale Y}
        {a b : SmallEtale.Hom x y}, a.hom = b.hom → a = b
      | _, _, _, ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; ex)
    (((Classical.choose_spec (Classical.choose_spec (Z.pullback_closed u.obj u.map))).2.2
      (Z.pullbackObj u) (Z.pullbackHom u ≫ 𝟙 u.obj)
      ((Category.comp_id (Z.pullbackHom u)).symm ▸ (Classical.choose_spec (Classical.choose_spec
        (Z.pullback_closed u.obj u.map))).2.1)).unique
      (Z.pullbackLiftSub (𝟙 u)).2
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  map_comp {u v w} f g := (have ex : ∀ {Y : AlgebraicSpace S} {x y : SmallEtale Y}
        {a b : SmallEtale.Hom x y}, a.hom = b.hom → a = b
      | _, _, _, ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; ex)
    (((Classical.choose_spec (Classical.choose_spec (Z.pullback_closed w.obj w.map))).2.2
      (Z.pullbackObj u)
      (Z.pullbackHom u ≫ SmallEtale.Hom.hom (f ≫ g))
      ((X.presheaf.map_comp_apply (SmallEtale.Hom.hom (f ≫ g)).op
        (Z.pullbackHom u).op w.map).symm ▸
          (congrArg (X.presheaf.map (Z.pullbackHom u).op)
            (SmallEtale.Hom.w (f ≫ g))).symm ▸ (Classical.choose_spec (Classical.choose_spec
              (Z.pullback_closed u.obj u.map))).2.1)).unique
      (Z.pullbackLiftSub (f ≫ g)).2
      ((Category.assoc _ _ (Z.pullbackHom w)).trans
        ((congrArg (_ ≫ ·) (Z.pullbackLiftSub g).2).trans
          ((Category.assoc _ (Z.pullbackHom v) (SmallEtale.Hom.hom g)).symm.trans
            ((congrArg (· ≫ SmallEtale.Hom.hom g) (Z.pullbackLiftSub f).2).trans
              (Category.assoc (Z.pullbackHom u)
                (SmallEtale.Hom.hom f) (SmallEtale.Hom.hom g)))))))

/-- Canonical structure-sheaf morphism `O_X ⟶ i_* O_Z` for a closed subspace `i : Z ↪ X`. -/
noncomputable def ClosedSubspace.structureHom {S : Scheme.{u}} {X : AlgebraicSpace S}
    (Z : ClosedSubspace X) :
    (structureSheaf X).obj ⟶ Z.restrictEtale.op ⋙ (structureSheaf Z.toAlgebraicSpace).obj where
  app u := (forget₂ CommRingCat RingCat).map (Scheme.Γ.map (Z.pullbackHom u.unop).left.op)
  naturality {u v} f :=
    ((Functor.map_comp (forget₂ CommRingCat RingCat) _ _).symm.trans
      ((congrArg (forget₂ CommRingCat RingCat).map
        ((Scheme.Γ.map_comp (SmallEtale.Hom.hom f.unop).left.op
            (Z.pullbackHom v.unop).left.op).symm.trans
          ((congrArg (fun q : Z.pullbackObj v.unop ⟶ u.unop.obj =>
              Scheme.Γ.map (Over.Hom.left q).op) (Z.pullbackLiftSub f.unop).2.symm).trans
            (Scheme.Γ.map_comp (Z.pullbackHom u.unop).left.op
              (Z.pullbackLift f.unop).left.op)))).trans
        (Functor.map_comp (forget₂ CommRingCat RingCat) _ _)))

/-- The vanishing ideal sheaf of a closed subspace `i : Z ↪ X`, sending each
`u ∈ SmallEtale X` to `ker(Γ(u, ⊤) → Γ(u ×_X Z, ⊤))` (Stacks Project, Tag 03MB). -/
noncomputable def vanishingIdeal {S : Scheme.{u}} (X : AlgebraicSpace S)
    (Z : ClosedSubspace X) (u : SmallEtale X) : Ideal ((structureSheaf X).obj.obj (op u)) :=
  RingHom.ker (Z.structureHom.app (op u)).hom

/-- Pushforward `i_* G` (as an `O_X`-module presheaf, automatically a sheaf) of an `O_Z`-module
`G` along a closed immersion `i : Z ↪ X` (Stacks Project, Tag 04CF). -/
noncomputable def closedPushforward {S : Scheme.{u}} (X : AlgebraicSpace S)
    (Z : ClosedSubspace X) (G : Modules Z.toAlgebraicSpace) :
    PresheafOfModules.{u} (structureSheaf X).obj :=
  (PresheafOfModules.pushforward Z.structureHom).obj G.val

/-- A closed subspace `Z ⊆ X` is the schematic (scheme-theoretic) support of a finite-type
quasi-coherent `O_X`-module `F` if it is the smallest closed subspace `i : Z' ↪ X` for which
there exists a quasi-coherent `O_{Z'}`-module `G` with `i_* G ≅ F` (Stacks Project, Tag 07U0
and Tag 07U1). -/
def IsSchematicSupport {S : Scheme.{u}} (X : AlgebraicSpace S)
    (F : Modules X) (Z : ClosedSubspace X) : Prop :=
  IsLeast
    {Z' : ClosedSubspace X |
      ∃ G : Modules Z'.toAlgebraicSpace,
        isQuasiCoherentProp Z'.toAlgebraicSpace G ∧
          Nonempty (closedPushforward X Z' G ≅ F.val)}
    Z

/-- For every scheme `S`, every algebraic space `X` over `S`, and every quasi-coherent
`O_X`-module `F` of finite type: the internal endomorphism sheaf `End_{O_X}(F)` with its
canonical morphism `O_X ⟶ End_{O_X}(F)` exists in `Mod(O_X)`, the coherator (right adjoint `Q`
to the inclusion `QCoh(O_X) ⥤ Mod(O_X)`) exists, and the kernel of the induced morphism
`O_X ⟶ Q(End_{O_X}(F))` is a quasi-coherent ideal sheaf defining a unique closed algebraic
subspace of `X`, which coincides with the schematic support of `F`. -/
theorem main :
    ∀ (S : Scheme.{u}) (X : AlgebraicSpace S)
      (F : Modules X), isQuasiCoherentProp X F → IsFiniteTypeModule X F →
    (∃ (E : Modules X) (φ : structureModule X ⟶ E), IsSheafEnd X F E φ) ∧
      (qcohInclusion X).IsLeftAdjoint ∧
      ∀ (E : Modules X) (φ : structureModule X ⟶ E),
        IsSheafEnd X F E φ →
          ∀ (Q : Modules X ⥤ QCoh X) (adj : qcohInclusion X ⊣ Q),
            isQuasiCoherentProp X (Limits.kernel (coheratorHom X φ Q adj)) ∧
              (∃! Z : ClosedSubspace X,
                vanishingIdeal X Z = kernelIdeal X (coheratorHom X φ Q adj)) ∧
              ∀ Z : ClosedSubspace X,
                vanishingIdeal X Z = kernelIdeal X (coheratorHom X φ Q adj) →
                  IsSchematicSupport X F Z := by
  sorry

end OMA.S_mo_133595
