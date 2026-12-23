import OMAStatements.S_mo_346832
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped ZeroObject

/-!
# Disproof of MathOverflow 346832 (Yoneda extension and splittings)

We take `k = ℂ`, `X = ℙ¹_ℂ = Proj ℂ[X₀, X₁]`, `F = 𝒪_{ℙ¹}`, `n = 2`, and the length-`2`
finite locally free resolution
`0 → 𝒪(-1) → 𝒪(0) ⊕ 𝒪(0) → 𝒪(1) ⊕ 𝒪(0) → 𝒪_{ℙ¹} → 0`
obtained by summing the twisted Euler short exact sequence
`0 → 𝒪(-1) → 𝒪(0) ⊕ 𝒪(0) → 𝒪(1) → 0` with `0 → 𝒪(0) = 𝒪_{ℙ¹} → 0`.
Via the Godement embedding into products of skyscraper sheaves, flasque `𝒪_X`-modules are
`Hom_{𝒪_X}(𝒪_X, -)`-acyclic, and the two-term flasque resolution of `𝒪(-1)` by constant
rational functions and principal parts yields `Ext^i_{𝒪_{ℙ¹}}(𝒪_{ℙ¹}, 𝒪(-1)) = 0` for all
`i ≥ 2` (indeed all `i ≥ 0`). Yet `Hom_{𝒪_{ℙ¹}}(𝒪(0) ⊕ 𝒪(0), 𝒪(-1)) = 0`, so
`f₂ : 𝒪(-1) → 𝒪(0) ⊕ 𝒪(0)` has no retraction `g₂` with `g₂ ∘ f₂ = id_{𝒪(-1)}`.
-/

noncomputable section

namespace P346832

local instance instHasZeroObjectModules (X : Scheme.{0}) : HasZeroObject X.Modules :=
  inferInstanceAs (HasZeroObject (SheafOfModules.{0} X.ringCatSheaf))

local instance instHasBinaryBiproductsModules (X : Scheme.{0}) : HasBinaryBiproducts X.Modules :=
  inferInstanceAs (HasBinaryBiproducts (SheafOfModules.{0} X.ringCatSheaf))

local instance instHasBinaryBiproductModules (X : Scheme.{0}) (M N : X.Modules) :
    HasBinaryBiproduct M N :=
  HasBinaryBiproducts.has_binary_biproduct M N

section FlasqueExt

variable (X : Scheme.{0})

/-- General sheaf criterion for an abelian presheaf on `X` via unique gluing on open covers. -/
lemma isSheaf_of_gluing (P : TopCat.Presheaf Ab X.toTopCat)
    (hglue : ∀ {ι : Type} (U : ι → Opens X) (s : ∀ i, P.obj (op (U i))),
      (∀ i j, P.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i) =
        P.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j)) →
      ∃! t : P.obj (op (⨆ i, U i)),
        ∀ i, P.map (homOfLE (le_iSup U i)).op t = s i) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) P := by
  change TopCat.Presheaf.IsSheaf (X := X.toTopCat) P
  rw [TopCat.Presheaf.isSheaf_iff_isSheafPairwiseIntersections]
  intro ι U
  have hcompat : ∀ (c : Cone ((Pairwise.diagram U).op ⋙ P)) (z : c.pt) (i j : ι),
      P.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op
          (c.π.app (op (Pairwise.single i)) z) =
        P.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op
          (c.π.app (op (Pairwise.single j)) z) := fun c z i j => by
    have hL := ConcreteCategory.congr_hom (c.π.naturality (op (Pairwise.Hom.left i j))) z
    have hR := ConcreteCategory.congr_hom (c.π.naturality (op (Pairwise.Hom.right i j))) z
    exact hL.symm.trans hR
  let gl (c : Cone ((Pairwise.diagram U).op ⋙ P)) (z : c.pt) : P.obj (op (⨆ i, U i)) :=
    (hglue U (fun i => c.π.app (op (Pairwise.single i)) z) (hcompat c z)).choose
  have hgl_spec : ∀ c z i, P.map (homOfLE (le_iSup U i)).op (gl c z) =
      c.π.app (op (Pairwise.single i)) z := fun c z i =>
    (hglue U _ (hcompat c z)).choose_spec.1 i
  have hgl_uniq : ∀ c z t,
      (∀ i, P.map (homOfLE (le_iSup U i)).op t =
        c.π.app (op (Pairwise.single i)) z) → t = gl c z := fun c z t ht =>
    (hglue U _ (hcompat c z)).choose_spec.2 t ht
  refine ⟨{
    lift := fun c => AddCommGrpCat.ofHom
      { toFun := gl c
        map_zero' := (hgl_uniq c 0 0 fun i => by
          rw [map_zero, map_zero]; rfl).symm
        map_add' := fun a b => (hgl_uniq c (a + b) (gl c a + gl c b) fun i => by
          rw [map_add, hgl_spec, hgl_spec, map_add]; rfl).symm }
    fac := fun c j => by
      rcases j with ⟨i | ⟨i, j⟩⟩
      · ext z; exact hgl_spec c z i
      · ext z
        have hL := ConcreteCategory.congr_hom (c.π.naturality (op (Pairwise.Hom.left i j))) z
        change P.map (homOfLE (inf_le_left.trans (le_iSup U i))).op (gl c z) = _
        have hcomp : (homOfLE (inf_le_left.trans (le_iSup U i)) : U i ⊓ U j ⟶ ⨆ k, U k).op =
            (homOfLE (le_iSup U i)).op ≫ (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op := rfl
        rw [hcomp, P.map_comp, ConcreteCategory.comp_apply, hgl_spec c z i]
        exact hL.symm
    uniq := fun c m hm => by
      ext z
      exact hgl_uniq c z (m z) fun i =>
        ConcreteCategory.congr_hom (hm (op (Pairwise.single i))) z }⟩

/-- Abelian presheaf `(PLift (x ∈ U) → A)` underlying the skyscraper `𝒪_X`-module at `x`. -/
def skyAbPresheaf (x : X) (A : ModuleCat.{0} (X.presheaf.stalk x)) :
    TopCat.Presheaf Ab X.toTopCat where
  obj U := AddCommGrpCat.of (PLift (x ∈ U.unop) → ↥A)
  map i := AddCommGrpCat.ofHom
    { toFun := fun f hx => f ⟨i.unop.le hx.down⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Scalar action of `Γ(X, U)` on `skyAbPresheaf`. -/
abbrev skyAbMod (x : X) (A : ModuleCat.{0} (X.presheaf.stalk x)) (U : (Opens X)ᵒᵖ) :
    Module ↥(X.ringCatSheaf.obj.obj U) (PLift (x ∈ U.unop) → ↥A) where
  smul r f hx := X.presheaf.germ U.unop x hx.down r • f hx
  one_smul f := funext fun hx =>
    (congrArg (· • f hx) (map_one (X.presheaf.germ U.unop x hx.down).hom)).trans (one_smul _ _)
  mul_smul r s f := funext fun hx =>
    (congrArg (· • f hx) (map_mul (X.presheaf.germ U.unop x hx.down).hom r s)).trans
      (mul_smul _ _ _)
  smul_zero _ := funext fun _ => smul_zero _
  smul_add _ _ _ := funext fun _ => smul_add _ _ _
  add_smul r s f := funext fun hx =>
    (congrArg (· • f hx) (map_add (X.presheaf.germ U.unop x hx.down).hom r s)).trans
      (add_smul _ _ _)
  zero_smul f := funext fun hx =>
    (congrArg (· • f hx) (map_zero (X.presheaf.germ U.unop x hx.down).hom)).trans
      (zero_smul _ (f hx))

/-- Presheaf of `𝒪_X`-modules underlying `skyMod`. -/
def skyPresheaf (x : X) (A : ModuleCat.{0} (X.presheaf.stalk x)) : X.PresheafOfModules :=
  letI (U : (Opens X)ᵒᵖ) :
      Module ↥(X.ringCatSheaf.obj.obj U) ↥((skyAbPresheaf X x A).obj U) := skyAbMod X x A U
  PresheafOfModules.ofPresheaf (R := X.ringCatSheaf.obj) (skyAbPresheaf X x A)
    fun {U V} i r f => funext fun hx => by
      exact (congrArg (· • f ⟨i.unop.le hx.down⟩)
        (X.presheaf.germ_res_apply i.unop x hx.down r)).symm

/-- Skyscraper `𝒪_X`-module at `x : X` associated to an `𝒪_{X,x}`-module `A`. -/
def skyMod (x : X) (A : ModuleCat.{0} (X.presheaf.stalk x)) : X.Modules where
  val := skyPresheaf X x A
  isSheaf := isSheaf_of_gluing X (skyAbPresheaf X x A) fun U s hs => by
    refine ⟨fun hx =>
      s (Opens.mem_iSup.mp hx.down).choose ⟨(Opens.mem_iSup.mp hx.down).choose_spec⟩, ?_, ?_⟩
    · intro i; funext hx
      have hx' : x ∈ ⨆ j, U j := Opens.mem_iSup.mpr ⟨i, hx.down⟩
      exact (congrFun (hs i (Opens.mem_iSup.mp hx').choose)
        ⟨hx.down, (Opens.mem_iSup.mp hx').choose_spec⟩).symm
    · intro m hm; funext hx
      exact congrFun (hm (Opens.mem_iSup.mp hx.down).choose)
        ⟨(Opens.mem_iSup.mp hx.down).choose_spec⟩

/-- Explicit `X.presheaf.stalk x`-module structure on `M.presheaf.stalk x`. -/
abbrev stalkModInst (M : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) ↥(TopCat.Presheaf.stalk M.presheaf x) :=
  letI (i : (OpenNhds x)ᵒᵖ) :
      Module (((OpenNhds.inclusion x).op ⋙ X.presheaf ⋙ forget₂ _ RingCat).obj i)
        (((OpenNhds.inclusion x).op ⋙ M.presheaf).obj i) :=
    (M.val.obj (op i.unop.1)).isModule
  Limits.IsColimit.module ((OpenNhds.inclusion x).op ⋙ X.presheaf ⋙ forget₂ _ RingCat)
    ((OpenNhds.inclusion x).op ⋙ M.presheaf)
    (fun f r m => M.val.map_smul ((OpenNhds.inclusion x).op.map f) r m)
    (Limits.isColimitOfPreserves (forget₂ CommRingCat RingCat)
      (Limits.colimit.isColimit ((OpenNhds.inclusion x).op ⋙ X.presheaf)))
    (Limits.colimit.isColimit ((OpenNhds.inclusion x).op ⋙ M.presheaf))

lemma germ_smul_eq (M : X.Modules) (x : X) (U : Opens X) (hx : x ∈ U)
    (r : ↥(X.ringCatSheaf.obj.obj (op U))) (m : ↥(M.val.obj (op U))) :
    letI := stalkModInst X M x
    M.presheaf.germ U x hx (r • m) = X.presheaf.germ U x hx r • M.presheaf.germ U x hx m :=
  letI (i : (OpenNhds x)ᵒᵖ) :
      Module (((OpenNhds.inclusion x).op ⋙ X.presheaf ⋙ forget₂ _ RingCat).obj i)
        (((OpenNhds.inclusion x).op ⋙ M.presheaf).obj i) :=
    (M.val.obj (op i.unop.1)).isModule
  Limits.IsColimit.ι_smul ((OpenNhds.inclusion x).op ⋙ X.presheaf ⋙ forget₂ _ RingCat)
    ((OpenNhds.inclusion x).op ⋙ M.presheaf)
    (fun f r m => M.val.map_smul ((OpenNhds.inclusion x).op.map f) r m)
    (Limits.isColimitOfPreserves (forget₂ CommRingCat RingCat)
      (Limits.colimit.isColimit ((OpenNhds.inclusion x).op ⋙ X.presheaf)))
    (Limits.colimit.isColimit ((OpenNhds.inclusion x).op ⋙ M.presheaf))
    (op (⟨U, hx⟩ : OpenNhds x)) r m

/-- Module-valued stalk of `M : X.Modules` at `x : X`. -/
def modStalk (M : X.Modules) (x : X) : ModuleCat.{0} (X.presheaf.stalk x) :=
  letI := stalkModInst X M x
  ModuleCat.of (X.presheaf.stalk x) ↥(TopCat.Presheaf.stalk M.presheaf x)

/-- Module-valued stalk map of `φ : M ⟶ N` at `x : X`. -/
def modStalkMap {M N : X.Modules} (φ : M ⟶ N) (x : X) :
    modStalk X M x ⟶ modStalk X N x :=
  letI := stalkModInst X M x
  letI := stalkModInst X N x
  let fn : ↥(TopCat.Presheaf.stalk M.presheaf x) →+ ↥(TopCat.Presheaf.stalk N.presheaf x) :=
    ((TopCat.Presheaf.stalkFunctor Ab x).map ((Scheme.Modules.toPresheaf X).map φ)).hom
  ModuleCat.ofHom
    (X := modStalk X M x) (Y := modStalk X N x)
    { toFun := fn
      map_add' := map_add fn
      map_smul' := fun r (m : ↥(TopCat.Presheaf.stalk M.presheaf x)) => by
        obtain ⟨U, hxU, r₀, rfl⟩ := X.presheaf.exists_germ_eq (x := x) r
        obtain ⟨V, hxV, m₀, rfl⟩ := M.presheaf.exists_germ_eq (x := x) m
        let W : Opens X := U ⊓ V
        have hxW : x ∈ W := ⟨hxU, hxV⟩
        rw [← X.presheaf.germ_res_apply (homOfLE (inf_le_left : W ≤ U)) x hxW r₀,
            ← M.presheaf.germ_res_apply (homOfLE (inf_le_right : W ≤ V)) x hxW m₀]
        set r₁ : ↥(X.ringCatSheaf.obj.obj (op W)) :=
          X.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op r₀
        set m₁ : ↥(M.val.obj (op W)) :=
          M.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op m₀
        have h1 := germ_smul_eq X M x W hxW r₁ m₁
        have h2 := germ_smul_eq X N x W hxW r₁ ((φ.val.app (op W)).hom m₁)
        have hf1 : fn (M.presheaf.germ W x hxW (r₁ • m₁)) =
            N.presheaf.germ W x hxW ((φ.val.app (op W)).hom (r₁ • m₁)) :=
          TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW
            ((Scheme.Modules.toPresheaf X).map φ) (r₁ • m₁)
        have hf2 : fn (M.presheaf.germ W x hxW m₁) =
            N.presheaf.germ W x hxW ((φ.val.app (op W)).hom m₁) :=
          TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW
            ((Scheme.Modules.toPresheaf X).map φ) m₁
        change fn (X.presheaf.germ W x hxW r₁ • M.presheaf.germ W x hxW m₁) =
          X.presheaf.germ W x hxW r₁ • fn (M.presheaf.germ W x hxW m₁)
        rw [← h1, hf1, hf2, ← h2]
        exact congrArg (N.presheaf.germ W x hxW).hom ((φ.val.app (op W)).hom.map_smul r₁ m₁) }

/-- Adjunction map `(modStalk X M x ⟶ A) → (M ⟶ skyMod X x A)`. -/
def toSky {M : X.Modules} {x : X} {A : ModuleCat.{0} (X.presheaf.stalk x)}
    (ψ : modStalk X M x ⟶ A) : M ⟶ skyMod X x A where
  val := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun (m : ↥(M.val.presheaf.obj U)) =>
            (fun hx => ψ.hom (M.presheaf.germ U.unop x hx.down m) :
              ↥((skyAbPresheaf X x A).obj U))
          map_zero' := funext fun hx =>
            (congrArg ψ.hom (map_zero (M.presheaf.germ U.unop x hx.down).hom)).trans
              (map_zero ψ.hom)
          map_add' := fun m₁ m₂ => funext fun hx =>
            (congrArg ψ.hom (map_add (M.presheaf.germ U.unop x hx.down).hom m₁ m₂)).trans
              (map_add ψ.hom _ _) }
      naturality := fun {U V} i => by
        ext m; funext hx
        exact congrArg ψ.hom (M.presheaf.germ_res_apply i.unop x hx.down m) }
    fun U r m => funext fun hx =>
      (congrArg ψ.hom (germ_smul_eq X M x U.unop hx.down r m)).trans (ψ.hom.map_smul _ _)

/-- Inverse adjunction map `(M ⟶ skyMod X x A) → (modStalk X M x ⟶ A)`. -/
def fromSky {M : X.Modules} {x : X} {A : ModuleCat.{0} (X.presheaf.stalk x)}
    (φ : M ⟶ skyMod X x A) : modStalk X M x ⟶ A :=
  letI := stalkModInst X M x
  let evalFn : ∀ (U : Opens X), ↥(M.val.obj (op U)) → PLift (x ∈ U) → ↥A :=
    fun U m => (φ.val.app (op U)).hom m
  let coc : Cocone ((OpenNhds.inclusion x).op ⋙ M.presheaf) :=
      { pt := AddCommGrpCat.of ↥A
        ι :=
          { app := fun U => AddCommGrpCat.ofHom
              { toFun := fun m => evalFn U.unop.1 m ⟨U.unop.2⟩
                map_zero' := congrFun (map_zero (φ.val.app (op U.unop.1)).hom) ⟨U.unop.2⟩
                map_add' := fun a b =>
                  congrFun (map_add (φ.val.app (op U.unop.1)).hom a b) ⟨U.unop.2⟩ }
            naturality := fun {U V} i => by
              apply AddCommGrpCat.ext; intro m
              let j : op U.unop.1 ⟶ op V.unop.1 := (homOfLE i.unop.le).op
              have hnat := ConcreteCategory.congr_hom
                (((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map φ.val).naturality j) m
              exact congrFun hnat ⟨V.unop.2⟩ } }
  let desc : TopCat.Presheaf.stalk M.presheaf x ⟶ AddCommGrpCat.of ↥A :=
    colimit.desc ((OpenNhds.inclusion x).op ⋙ M.presheaf) coc
  ModuleCat.ofHom (X := modStalk X M x) (Y := A)
    { toFun := desc.hom
      map_add' := map_add desc.hom
      map_smul' := fun r m => by
        obtain ⟨U, hxU, r₀, rfl⟩ := X.presheaf.exists_germ_eq (x := x) r
        obtain ⟨V, hxV, m₀, rfl⟩ := M.presheaf.exists_germ_eq (x := x) m
        let W : Opens X := U ⊓ V
        have hxW : x ∈ W := ⟨hxU, hxV⟩
        rw [← X.presheaf.germ_res_apply (homOfLE (inf_le_left : W ≤ U)) x hxW r₀,
            ← M.presheaf.germ_res_apply (homOfLE (inf_le_right : W ≤ V)) x hxW m₀]
        set r₁ : ↥(X.ringCatSheaf.obj.obj (op W)) :=
          X.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op r₀
        set m₁ : ↥(M.val.obj (op W)) :=
          M.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op m₀
        have hd : ∀ y : ↥(M.val.obj (op W)), desc.hom (M.presheaf.germ W x hxW y) =
            evalFn W y ⟨hxW⟩ := fun y =>
          ConcreteCategory.congr_hom (colimit.ι_desc coc (op (⟨W, hxW⟩ : OpenNhds x))) y
        have h1 := germ_smul_eq X M x W hxW r₁ m₁
        change desc.hom (X.presheaf.germ W x hxW r₁ • M.presheaf.germ W x hxW m₁) =
          X.presheaf.germ W x hxW r₁ • desc.hom (M.presheaf.germ W x hxW m₁)
        rw [← h1, hd, hd]
        exact congrFun ((φ.val.app (op W)).hom.map_smul r₁ m₁) ⟨hxW⟩ }

lemma toSky_fromSky {M : X.Modules} {x : X} {A : ModuleCat.{0} (X.presheaf.stalk x)}
    (φ : M ⟶ skyMod X x A) : toSky X (fromSky X φ) = φ := by
  apply SheafOfModules.hom_ext
  refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  funext hx
  exact ConcreteCategory.congr_hom
    (colimit.ι_desc (F := (OpenNhds.inclusion x).op ⋙ M.presheaf) _
      (op (⟨U.unop, hx.down⟩ : OpenNhds x))) m

lemma comp_toSky {M N : X.Modules} {x : X} {A : ModuleCat.{0} (X.presheaf.stalk x)}
    (α : M ⟶ N) (ψ : modStalk X N x ⟶ A) :
    α ≫ toSky X ψ = toSky X (modStalkMap X α x ≫ ψ) := by
  apply SheafOfModules.hom_ext
  ext U m : 3; funext hx
  exact congrArg ψ.hom
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U.unop x hx.down
      ((Scheme.Modules.toPresheaf X).map α) m).symm

lemma mono_modStalkMap {M N : X.Modules} (α : M ⟶ N) [Mono α] (x : X) :
    Mono (modStalkMap X α x) := by
  rw [ModuleCat.mono_iff_injective]
  intro m₁ m₂ h
  obtain ⟨U₁, hx₁, s₁, rfl⟩ := M.presheaf.exists_germ_eq (x := x) m₁
  obtain ⟨U₂, hx₂, s₂, rfl⟩ := M.presheaf.exists_germ_eq (x := x) m₂
  let U : Opens X := U₁ ⊓ U₂
  have hxU : x ∈ U := ⟨hx₁, hx₂⟩
  rw [← M.presheaf.germ_res_apply (homOfLE (inf_le_left : U ≤ U₁)) x hxU s₁,
      ← M.presheaf.germ_res_apply (homOfLE (inf_le_right : U ≤ U₂)) x hxU s₂] at h ⊢
  set t₁ := M.presheaf.map (homOfLE (inf_le_left : U ≤ U₁)).op s₁
  set t₂ := M.presheaf.map (homOfLE (inf_le_right : U ≤ U₂)).op s₂
  have h' : N.presheaf.germ U x hxU (α.app U t₁) = N.presheaf.germ U x hxU (α.app U t₂) := by
    have e₁ := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
      ((Scheme.Modules.toPresheaf X).map α) t₁
    have e₂ := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
      ((Scheme.Modules.toPresheaf X).map α) t₂
    exact e₁.symm.trans (h.trans e₂)
  obtain ⟨V, hxV, i₁, i₂, heq⟩ := N.presheaf.germ_eq x hxU hxU _ _ h'
  have hsub : i₁ = i₂ := Subsingleton.elim _ _
  subst hsub
  have hinj : Function.Injective (α.app V) := by
    have : Mono ((Scheme.Modules.toPresheaf X).map α) := inferInstance
    have : Mono (((evaluation (Opens X)ᵒᵖ Ab).obj (op V)).map
        ((Scheme.Modules.toPresheaf X).map α)) := inferInstance
    exact (AddCommGrpCat.mono_iff_injective _).mp this
  have hV : M.presheaf.map i₁.op t₁ = M.presheaf.map i₁.op t₂ := by
    apply hinj
    have n₁ := ConcreteCategory.congr_hom (α.val.naturality i₁.op) t₁
    have n₂ := ConcreteCategory.congr_hom (α.val.naturality i₁.op) t₂
    exact n₁.trans (heq.trans n₂.symm)
  rw [← M.presheaf.germ_res_apply i₁ x hxV t₁, ← M.presheaf.germ_res_apply i₁ x hxV t₂, hV]

lemma skyMod_injective (x : X) (A : ModuleCat.{0} (X.presheaf.stalk x)) [hA : Injective A] :
    Injective (skyMod X x A) where
  factors g f _ := by
    have hmf : Mono (modStalkMap X f x) := mono_modStalkMap X f x
    obtain ⟨h, hh⟩ := @Injective.factors _ _ A hA _ _ (fromSky X g) (modStalkMap X f x) hmf
    exact ⟨toSky X h, by rw [comp_toSky, hh, toSky_fromSky]⟩

lemma enoughInjectives_modules : EnoughInjectives X.Modules where
  presentation M := by
    let F : X → X.Modules := fun x => skyMod X x (Injective.under (modStalk X M x))
    have : ∀ x : X, Injective (F x) := fun x => skyMod_injective X x _
    let ι : M ⟶ ∏ᶜ F := Pi.lift fun x => toSky X (Injective.ι (modStalk X M x))
    have hmono : Mono ι := by
      constructor
      intro K g₁ g₂ hg
      ext U k
      apply TopCat.Presheaf.section_ext (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab X) U
      intro x hx
      have hx_eq : g₁ ≫ toSky X (Injective.ι (modStalk X M x)) =
          g₂ ≫ toSky X (Injective.ι (modStalk X M x)) := by
        simpa [ι] using (hg =≫ Pi.π F x)
      have hval : (Injective.ι (modStalk X M x)).hom (M.presheaf.germ U x hx (g₁.app U k)) =
          (Injective.ι (modStalk X M x)).hom (M.presheaf.germ U x hx (g₂.app U k)) :=
        congrFun (congrArg (fun h : K ⟶ F x =>
          ((h.val.app (op U)).hom k : PLift (x ∈ U) → _)) hx_eq) ⟨hx⟩
      exact ((ModuleCat.mono_iff_injective _).mp inferInstance) hval
    exact ⟨{ J := ∏ᶜ F, injective := inferInstance, f := ι, mono := hmono }⟩

/-- Abelian presheaf `PLift (W ≤ U) → Γ(X, W)` underlying extension-by-zero of `𝒪_U`. -/
def extZeroAb (U : Opens X) : TopCat.Presheaf Ab X.toTopCat where
  obj W := AddCommGrpCat.of (PLift (W.unop ≤ U) → ↥(X.ringCatSheaf.obj.obj W))
  map {W₁ W₂} i :=
    letI := Classical.propDecidable (W₁.unop ≤ U)
    AddCommGrpCat.ofHom
      { toFun := fun f _ =>
          if h₁ : W₁.unop ≤ U then (X.ringCatSheaf.obj.map i).hom (f ⟨h₁⟩) else 0
        map_zero' := funext fun _ => by split_ifs <;> simp
        map_add' := fun _ _ => funext fun _ => by split_ifs <;> simp }
  map_id W := by
    classical
    apply AddCommGrpCat.ext; intro f; funext h
    change (if h₁ : W.unop ≤ U then (X.ringCatSheaf.obj.map (𝟙 W)).hom (f ⟨h₁⟩) else 0) = f h
    rw [dif_pos h.down, X.ringCatSheaf.obj.map_id]; rfl
  map_comp {W₁ W₂ W₃} i j := by
    classical
    apply AddCommGrpCat.ext; intro f; funext _
    change (if h₁ : W₁.unop ≤ U then (X.ringCatSheaf.obj.map (i ≫ j)).hom (f ⟨h₁⟩) else 0) =
      (if h₂ : W₂.unop ≤ U then (X.ringCatSheaf.obj.map j).hom
        (if h₁ : W₁.unop ≤ U then (X.ringCatSheaf.obj.map i).hom (f ⟨h₁⟩) else 0) else 0)
    by_cases h₁ : W₁.unop ≤ U
    · rw [dif_pos h₁, dif_pos (le_trans i.unop.le h₁), dif_pos h₁, X.ringCatSheaf.obj.map_comp]
      rfl
    · rw [dif_neg h₁]; split_ifs <;> simp

/-- Extension-by-zero presheaf of `𝒪_X`-modules representing sections over `U`. -/
def extZeroPresheaf (U : Opens X) : X.PresheafOfModules :=
  letI (W : (Opens X)ᵒᵖ) : Module ↥(X.ringCatSheaf.obj.obj W) ↥((extZeroAb X U).obj W) :=
    Pi.module (PLift (W.unop ≤ U)) (fun _ => ↥(X.ringCatSheaf.obj.obj W)) _
  PresheafOfModules.ofPresheaf (R := X.ringCatSheaf.obj) (extZeroAb X U)
    fun {W₁ W₂} i r f => funext fun _ => by
      classical
      change (if h₁ : W₁.unop ≤ U then (X.ringCatSheaf.obj.map i).hom (r * f ⟨h₁⟩) else 0) =
        (X.ringCatSheaf.obj.map i).hom r *
          (if h₁ : W₁.unop ≤ U then (X.ringCatSheaf.obj.map i).hom (f ⟨h₁⟩) else 0)
      split_ifs with h₁
      · exact map_mul (X.ringCatSheaf.obj.map i).hom r _
      · exact (mul_zero _).symm

/-- Monomorphic inclusion `extZeroPresheaf X V ⟶ extZeroPresheaf X U` for `V ≤ U`. -/
def extZeroIncl {V U : Opens X} (hVU : V ≤ U) :
    extZeroPresheaf X V ⟶ extZeroPresheaf X U :=
  PresheafOfModules.homMk
    { app := fun W =>
        letI := Classical.propDecidable (W.unop ≤ V)
        AddCommGrpCat.ofHom
          { toFun := fun (f : PLift (W.unop ≤ V) → ↥(X.ringCatSheaf.obj.obj W)) =>
              (fun _ => if hV : W.unop ≤ V then f ⟨hV⟩ else 0 :
                PLift (W.unop ≤ U) → ↥(X.ringCatSheaf.obj.obj W))
            map_zero' := funext fun _ => by split_ifs <;> rfl
            map_add' := fun a b => funext fun _ => by
              split_ifs with hV
              · rfl
              · exact (add_zero 0).symm }
      naturality := fun {W₁ W₂} i => by
        classical
        apply AddCommGrpCat.ext; intro f; funext _
        change (if hV₂ : W₂.unop ≤ V then
            (if hV₁ : W₁.unop ≤ V then (X.ringCatSheaf.obj.map i).hom (f ⟨hV₁⟩) else 0) else 0) =
          (if hU₁ : W₁.unop ≤ U then (X.ringCatSheaf.obj.map i).hom
            (if hV₁ : W₁.unop ≤ V then f ⟨hV₁⟩ else 0) else 0)
        by_cases hV₁ : W₁.unop ≤ V
        · rw [dif_pos (le_trans i.unop.le hV₁), dif_pos hV₁,
              dif_pos (le_trans hV₁ hVU), dif_pos hV₁]
        · split_ifs <;> simp }
    fun W r f => funext fun _ => by
      classical
      change (if hV : W.unop ≤ V then r * f ⟨hV⟩ else 0) =
        r * (if hV : W.unop ≤ V then f ⟨hV⟩ else 0)
      split_ifs
      · rfl
      · exact (mul_zero _).symm

lemma mono_extZeroIncl {V U : Opens X} (hVU : V ≤ U) : Mono (extZeroIncl X hVU) := by
  classical
  constructor
  intro K g₁ g₂ hg
  refine PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun k => ?_)
  funext hV
  have heq : (((extZeroIncl X hVU).app W).hom ((g₁.app W).hom k) : PLift (W.unop ≤ U) → _)
      ⟨le_trans hV.down hVU⟩ =
    (((extZeroIncl X hVU).app W).hom ((g₂.app W).hom k) : PLift (W.unop ≤ U) → _)
      ⟨le_trans hV.down hVU⟩ :=
    congrFun (congrArg (fun t : K ⟶ extZeroPresheaf X U =>
      ((t.app W).hom k : PLift (W.unop ≤ U) → _)) hg) ⟨le_trans hV.down hVU⟩
  change (if h : W.unop ≤ V then ((g₁.app W).hom k : PLift _ → _) ⟨h⟩ else 0) =
    (if h : W.unop ≤ V then ((g₂.app W).hom k : PLift _ → _) ⟨h⟩ else 0) at heq
  rwa [dif_pos hV.down, dif_pos hV.down] at heq

/-- Underlying `X.Modules ⥤ TopCat.Sheaf Ab X` functor. -/
def modToAbSheaf : X.Modules ⥤ TopCat.Sheaf Ab X :=
  SheafOfModules.toSheaf X.ringCatSheaf

instance : (modToAbSheaf X).Additive :=
  inferInstanceAs (SheafOfModules.toSheaf X.ringCatSheaf).Additive

instance : (modToAbSheaf X).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive (modToAbSheaf X)

lemma isFlasque_of_injective (I : X.Modules) [hInj : Injective I] :
    TopCat.Presheaf.IsFlasque ((modToAbSheaf X).obj I).obj where
  epi {U V} i := by
    classical
    rw [AddCommGrpCat.epi_iff_surjective]
    intro (s : ↥(I.val.obj V))
    have hVU : V.unop ≤ U.unop := i.unop.le
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
    let shf := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
    let fgt := SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)
    have : Mono (extZeroIncl X hVU) := mono_extZeroIncl X hVU
    have hm : Mono (shf.map (extZeroIncl X hVU)) := inferInstance
    let resS (W : (Opens X)ᵒᵖ) (hW : W.unop ≤ V.unop) : ↥(I.val.obj W) :=
      (I.presheaf.map (homOfLE hW).op).hom s
    let φ₀ : extZeroPresheaf X V.unop ⟶ fgt.obj I := PresheafOfModules.homMk
      { app := fun W =>
          letI := Classical.propDecidable (W.unop ≤ V.unop)
          AddCommGrpCat.ofHom
            { toFun := fun (f : PLift (W.unop ≤ V.unop) → ↥(X.ringCatSheaf.obj.obj W)) =>
                if hW : W.unop ≤ V.unop then f ⟨hW⟩ • resS W hW else (0 : ↥(I.val.obj W))
              map_zero' :=
                if hW : W.unop ≤ V.unop then
                  (dif_pos hW).trans (zero_smul ↥(X.ringCatSheaf.obj.obj W) (resS W hW))
                else dif_neg hW
              map_add' := fun a b =>
                if hW : W.unop ≤ V.unop then
                  have ha : (if h : W.unop ≤ V.unop then a ⟨h⟩ • resS W h else 0) =
                      a ⟨hW⟩ • resS W hW := dif_pos hW
                  have hb : (if h : W.unop ≤ V.unop then b ⟨h⟩ • resS W h else 0) =
                      b ⟨hW⟩ • resS W hW := dif_pos hW
                  (dif_pos hW).trans ((add_smul (a ⟨hW⟩) (b ⟨hW⟩) (resS W hW)).trans
                    (congrArg₂ (· + ·) ha.symm hb.symm))
                else
                  have ha : (if h : W.unop ≤ V.unop then a ⟨h⟩ • resS W h else 0) = 0 :=
                    dif_neg hW
                  have hb : (if h : W.unop ≤ V.unop then b ⟨h⟩ • resS W h else 0) = 0 :=
                    dif_neg hW
                  (dif_neg hW).trans ((add_zero (0 : ↥(I.val.obj W))).symm.trans
                    (congrArg₂ (· + ·) ha.symm hb.symm)) }
        naturality := fun {W₁ W₂} j => by
          apply AddCommGrpCat.ext; intro f
          by_cases h₁ : W₁.unop ≤ V.unop
          · have h₂ : W₂.unop ≤ V.unop := le_trans j.unop.le h₁
            have hL : (((extZeroPresheaf X V.unop).map j).hom f : PLift _ → _) ⟨h₂⟩ =
                (X.ringCatSheaf.obj.map j).hom (f ⟨h₁⟩) := dif_pos h₁
            refine (dif_pos h₂).trans ((congrArg (· • resS W₂ h₂) hL).trans ?_)
            refine Eq.trans ?_ (congrArg (I.val.map j).hom (dif_pos h₁).symm)
            refine Eq.trans ?_ (I.val.map_smul j (f ⟨h₁⟩) (resS W₁ h₁)).symm
            refine congrArg ((X.ringCatSheaf.obj.map j).hom (f ⟨h₁⟩) • ·) ?_
            exact ConcreteCategory.congr_hom (I.presheaf.map_comp (homOfLE h₁).op j) s
          · have hrhs : (I.val.map j).hom
                (if h : W₁.unop ≤ V.unop then f ⟨h⟩ • resS W₁ h else (0 : ↥(I.val.obj W₁))) = 0 :=
              (congrArg (I.val.map j).hom (dif_neg h₁)).trans (map_zero (I.val.map j).hom)
            refine Eq.trans ?_ hrhs.symm
            by_cases h₂ : W₂.unop ≤ V.unop
            · have hL : (((extZeroPresheaf X V.unop).map j).hom f : PLift _ → _) ⟨h₂⟩ = 0 :=
                dif_neg h₁
              exact (dif_pos h₂).trans ((congrArg (· • resS W₂ h₂) hL).trans (zero_smul _ _))
            · exact dif_neg h₂ }
      fun W r f => by
        change (if hW : W.unop ≤ V.unop then (r * f ⟨hW⟩) • resS W hW else 0) =
          r • (if hW : W.unop ≤ V.unop then f ⟨hW⟩ • resS W hW else 0)
        split_ifs with hW
        · exact mul_smul r (f ⟨hW⟩) (resS W hW)
        · exact (smul_zero r).symm
    let φ : shf.obj (extZeroPresheaf X V.unop) ⟶ I := (adj.homEquiv _ I).symm φ₀
    obtain ⟨ψ, hψ⟩ := @Injective.factors _ _ I hInj _ _ φ (shf.map (extZeroIncl X hVU)) hm
    let ψ₀ : extZeroPresheaf X U.unop ⟶ fgt.obj I := (adj.homEquiv _ I) ψ
    have hcomm : extZeroIncl X hVU ≫ ψ₀ = φ₀ :=
      (adj.homEquiv_naturality_left (extZeroIncl X hVU) ψ).symm.trans
        (hψ.symm ▸ (adj.homEquiv _ I).apply_symm_apply φ₀)
    let oneU : ↥((extZeroPresheaf X U.unop).obj U) := fun _ => (1 : ↥(X.ringCatSheaf.obj.obj U))
    let oneV : ↥((extZeroPresheaf X V.unop).obj V) := fun _ => (1 : ↥(X.ringCatSheaf.obj.obj V))
    let t : ↥(I.val.obj U) := (ψ₀.app U).hom oneU
    refine ⟨t, ?_⟩
    have hnat := ConcreteCategory.congr_hom (ψ₀.naturality i) oneU
    have hone : ((extZeroPresheaf X U.unop).map i).hom oneU =
        ((extZeroIncl X hVU).app V).hom oneV := by
      funext _
      change (if h₁ : U.unop ≤ U.unop then (X.ringCatSheaf.obj.map i).hom 1 else 0) =
        (if hV : V.unop ≤ V.unop then (1 : ↥(X.ringCatSheaf.obj.obj V)) else 0)
      rw [dif_pos le_rfl, dif_pos le_rfl, map_one]
    have h1 : (I.val.map i).hom t = (ψ₀.app V).hom (((extZeroIncl X hVU).app V).hom oneV) := by
      rw [← hone]; exact hnat.symm
    have h2 : (ψ₀.app V).hom (((extZeroIncl X hVU).app V).hom oneV) = (φ₀.app V).hom oneV :=
      ConcreteCategory.congr_hom (congrArg (fun k => k.app V) hcomm) oneV
    change (I.val.map i).hom t = s
    rw [h1, h2]
    change (if hW : V.unop ≤ V.unop then
      (1 : ↥(X.ringCatSheaf.obj.obj V)) • resS V hW else 0) = s
    rw [dif_pos le_rfl, one_smul]
    exact ConcreteCategory.congr_hom (I.presheaf.map_id V) s

lemma preservesFiniteColimits_toSheaf :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{0} X.ringCatSheaf) where
  preservesFiniteColimits J _ _ :=
    { preservesColimit := fun {K} => ⟨fun {c} hc => ⟨by
        let F : SheafOfModules.{0} X.ringCatSheaf ⥤ Sheaf (Opens.grothendieckTopology X) Ab :=
          SheafOfModules.toSheaf.{0} X.ringCatSheaf
        let adj := PresheafOfModules.sheafificationAdjunction.{0} (𝟙 X.ringCatSheaf.obj)
        let G := PresheafOfModules.sheafification.{0} (𝟙 X.ringCatSheaf.obj)
        let fgt := SheafOfModules.forget.{0} X.ringCatSheaf ⋙
          PresheafOfModules.restrictScalars.{0} (𝟙 X.ringCatSheaf.obj)
        have : PreservesColimitsOfSize.{0, 0}
            (PresheafOfModules.toPresheaf.{0} X.ringCatSheaf.obj) := inferInstance
        have : PreservesFiniteColimits
            (PresheafOfModules.toPresheaf.{0} X.ringCatSheaf.obj) :=
          PreservesColimitsOfSize0.preservesFiniteColimits _
        have : PreservesColimitsOfSize.{1, 1}
            (presheafToSheaf (Opens.grothendieckTopology X) Ab) :=
          (sheafificationAdjunction (Opens.grothendieckTopology X) Ab).leftAdjoint_preservesColimits
        have : PreservesColimitsOfSize.{0, 0}
            (presheafToSheaf (Opens.grothendieckTopology X) Ab) :=
          preservesColimitsOfSize_shrink.{0, 1, 0, 1}
            (presheafToSheaf (Opens.grothendieckTopology X) Ab)
        have : PreservesFiniteColimits
            (presheafToSheaf (Opens.grothendieckTopology X) Ab) :=
          PreservesColimitsOfSize0.preservesFiniteColimits _
        have : PreservesFiniteColimits (G ⋙ F) :=
          comp_preservesFiniteColimits
            (PresheafOfModules.toPresheaf.{0} X.ringCatSheaf.obj)
            (presheafToSheaf (Opens.grothendieckTopology X) Ab)
        let e : (K ⋙ fgt) ⋙ G ≅ K :=
          Functor.associator K fgt G ≪≫
            Functor.isoWhiskerLeft K (asIso adj.counit) ≪≫ K.rightUnitor
        let d := colimit.cocone (K ⋙ fgt)
        have hGd : IsColimit ((Cocone.precompose e.inv).obj (G.mapCocone d)) :=
          (IsColimit.precomposeInvEquiv e (G.mapCocone d)).symm
            (isColimitOfPreserves G (colimit.isColimit (K ⋙ fgt)))
        have hFGd : IsColimit
            ((Cocone.precompose (Functor.isoWhiskerRight e F).inv).obj
              (F.mapCocone (G.mapCocone d))) :=
          (IsColimit.precomposeInvEquiv (Functor.isoWhiskerRight e F) _).symm
            (isColimitOfPreserves (G ⋙ F) (colimit.isColimit (K ⋙ fgt)))
        exact IsColimit.ofIsoColimit hFGd
          (Cocone.ext (F.mapIso (hGd.coconePointUniqueUpToIso hc)) fun j =>
            (Category.assoc _ _ _).trans ((F.map_comp _ _).symm.trans
              (congrArg (fun φ => F.map φ)
                ((Category.assoc _ _ _).symm.trans
                  (hGd.comp_coconePointUniqueUpToIso_hom hc j)))))⟩⟩ }

lemma toSheaf_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (S.map (modToAbSheaf X)).ShortExact := by
  let F : SheafOfModules.{0} X.ringCatSheaf ⥤ Sheaf (Opens.grothendieckTopology X) Ab :=
    SheafOfModules.toSheaf X.ringCatSheaf
  have : PreservesFiniteLimits (modToAbSheaf X) :=
    (inferInstance : PreservesFiniteLimits F)
  have : PreservesFiniteColimits (modToAbSheaf X) := preservesFiniteColimits_toSheaf X
  exact hS.map_of_exact (modToAbSheaf X)

lemma unit_hom_surjective_of_top_surj {M N : X.Modules} (g : M ⟶ N)
    (hsurj : Function.Surjective (g.app ⊤)) :
    Function.Surjective
      (fun f : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M => f ≫ g) := by
  let U₀ : X.Modules := SheafOfModules.unit X.ringCatSheaf
  intro (φ : U₀ ⟶ N)
  let oneTop : ↥(X.ringCatSheaf.obj.obj (op ⊤)) := 1
  obtain ⟨m, hm⟩ := hsurj ((φ.val.app (op ⊤)).hom oneTop)
  let resTop (U : (Opens X)ᵒᵖ) : ↥(M.val.obj U) :=
    (M.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom m
  let ψ : U₀ ⟶ M :=
    { val := PresheafOfModules.homMk (R := X.ringCatSheaf.obj)
        (M₁ := PresheafOfModules.unit X.ringCatSheaf.obj) (M₂ := M.val)
        { app := fun U => AddCommGrpCat.ofHom
            { toFun := fun (r : ↥(X.ringCatSheaf.obj.obj U)) => r • resTop U
              map_zero' := zero_smul ↥(X.ringCatSheaf.obj.obj U) (resTop U)
              map_add' := fun (a b : ↥(X.ringCatSheaf.obj.obj U)) => add_smul a b (resTop U) }
          naturality := fun {U V} i => by
            apply AddCommGrpCat.ext; intro r
            let r' : ↥(X.ringCatSheaf.obj.obj U) := r
            change (X.ringCatSheaf.obj.map i).hom r' • resTop V =
              (M.val.map i).hom (r' • resTop U)
            rw [M.val.map_smul]
            refine congrArg ((X.ringCatSheaf.obj.map i).hom r' • ·) ?_
            change (M.presheaf.map (homOfLE le_top).op).hom m =
              (M.presheaf.map i).hom ((M.presheaf.map (homOfLE le_top).op).hom m)
            exact ConcreteCategory.congr_hom
              (M.presheaf.map_comp (homOfLE (le_top : U.unop ≤ ⊤)).op i) m }
        fun U r s => by
          let r' : ↥(X.ringCatSheaf.obj.obj U) := r
          let s' : ↥(X.ringCatSheaf.obj.obj U) := s
          exact mul_smul r' s' (resTop U) }
  refine ⟨ψ, ?_⟩
  apply SheafOfModules.hom_ext
  refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
  let r' : ↥(X.ringCatSheaf.obj.obj U) := r
  change (g.val.app U).hom (r' • resTop U) = (φ.val.app U).hom r'
  let iTop : op (⊤ : Opens X) ⟶ U := (homOfLE (le_top : U.unop ≤ ⊤)).op
  have hg_nat : (g.val.app U).hom (resTop U) =
      (N.presheaf.map iTop).hom ((g.val.app (op ⊤)).hom m) :=
    ConcreteCategory.congr_hom
      (((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map g.val).naturality iTop) m
  have hφ_nat : (N.presheaf.map iTop).hom ((φ.val.app (op ⊤)).hom oneTop) =
      (φ.val.app U).hom ((X.ringCatSheaf.obj.map iTop).hom oneTop) :=
    (ConcreteCategory.congr_hom
      (((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map φ.val).naturality iTop) oneTop).symm
  have hm' : (g.val.app (op ⊤)).hom m = (φ.val.app (op ⊤)).hom oneTop := hm
  have hstep : (g.val.app U).hom (resTop U) =
      (φ.val.app U).hom ((X.ringCatSheaf.obj.map iTop).hom oneTop) :=
    hg_nat.trans ((congrArg (N.presheaf.map iTop).hom hm').trans hφ_nat)
  refine ((g.val.app U).hom.map_smul r' (resTop U)).trans
    ((congrArg (r' • ·) hstep).trans
      (((φ.val.app U).hom.map_smul r' ((X.ringCatSheaf.obj.map iTop).hom oneTop)).symm.trans ?_))
  refine congrArg (φ.val.app U).hom ?_
  change r' * (X.ringCatSheaf.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom 1 = r'
  rw [map_one, mul_one]

/-- Abstract degree-1 `Ext` vanishing from `U₀` into `M` via a short exact sequence into an
injective with surjective `Hom(U₀, -)` on `g`. -/
lemma ext_one_subsingleton_of_inj {𝒞 : Type 1} [Category.{0} 𝒞] [Abelian 𝒞]
    [HasExt.{1} 𝒞] [EnoughInjectives 𝒞] (U₀ : 𝒞) {S : ShortComplex 𝒞} (hS : S.ShortExact)
    [Injective S.X₂] (hsurj : Function.Surjective (fun φ : U₀ ⟶ S.X₂ => φ ≫ S.g)) :
    Subsingleton (Abelian.Ext U₀ S.X₁ 1) :=
  subsingleton_of_forall_eq 0 fun e => by
    have hzero : e.comp (Abelian.Ext.mk₀ S.f) (add_zero 1) = 0 :=
      (Abelian.Ext.subsingleton_of_injective U₀ S.X₂ 0).elim _ _
    obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ U₀ hS e hzero (zero_add 1)
    obtain ⟨x₂, hx₂⟩ := hsurj (Abelian.Ext.homEquiv₀ x₃)
    have hx₂' : (Abelian.Ext.mk₀ x₂).comp (Abelian.Ext.mk₀ S.g) (add_zero 0) = x₃ :=
      (Abelian.Ext.mk₀_comp_mk₀ x₂ S.g).trans
        ((congrArg Abelian.Ext.mk₀ hx₂).trans (Abelian.Ext.mk₀_homEquiv₀_apply x₃))
    rw [← hx₃, ← hx₂',
        Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ x₂) (Abelian.Ext.mk₀ S.g) hS.extClass
          (add_zero 0) (zero_add 1) (zero_add 1),
        hS.comp_extClass, Abelian.Ext.comp_zero]

/-- Abstract dimension-shifting `Ext` vanishing along any short exact sequence. -/
lemma ext_succ_subsingleton_of_ses {𝒞 : Type 1} [Category.{0} 𝒞] [Abelian 𝒞]
    [HasExt.{1} 𝒞] (U₀ : 𝒞) {S : ShortComplex 𝒞} (hS : S.ShortExact) (m : ℕ)
    (h₂ : Subsingleton (Abelian.Ext U₀ S.X₂ (m + 1)))
    (h₃ : Subsingleton (Abelian.Ext U₀ S.X₃ m)) :
    Subsingleton (Abelian.Ext U₀ S.X₁ (m + 1)) :=
  subsingleton_of_forall_eq 0 fun e => by
    have hzero : e.comp (Abelian.Ext.mk₀ S.f) (add_zero (m + 1)) = 0 := h₂.elim _ _
    obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ U₀ hS e hzero rfl
    rw [← hx₃, h₃.elim x₃ 0, Abelian.Ext.zero_comp]

/-- Abstract injective `Ext^{m+1} = 0`. -/
lemma ext_succ_subsingleton_of_inj {𝒞 : Type 1} [Category.{0} 𝒞] [Abelian 𝒞]
    [HasExt.{1} 𝒞] (U₀ I : 𝒞) [Injective I] (m : ℕ) :
    Subsingleton (Abelian.Ext U₀ I (m + 1)) :=
  Abelian.Ext.subsingleton_of_injective U₀ I m

/-- Abstract cokernel short exact sequence for a monomorphism `f : M ⟶ I`. -/
lemma cokernel_shortExact_of_mono {𝒞 : Type 1} [Category.{0} 𝒞] [Abelian 𝒞]
    {M I : 𝒞} (f : M ⟶ I) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
  { exact := ShortComplex.exact_cokernel f, mono_f := inferInstance, epi_g := inferInstance }

/-- Higher `Ext` from `𝒪_X` into any flasque `𝒪_X`-module vanishes in all degrees `i ≥ 1`. -/
lemma subsingleton_ext_unit_of_isFlasque [hExt : HasExt.{1} X.Modules] (k : ℕ) (M : X.Modules)
    (hM : TopCat.Presheaf.IsFlasque ((modToAbSheaf X).obj M).obj) :
    Subsingleton (@Abelian.Ext X.Modules _ _ hExt
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) M (k + 1)) := by
  have : EnoughInjectives X.Modules := enoughInjectives_modules X
  let U₀ : X.Modules := SheafOfModules.unit X.ringCatSheaf
  induction k generalizing M with
  | zero =>
    obtain ⟨⟨I, hI, f, hmf⟩⟩ := (enoughInjectives_modules X).presentation M
    let S : ShortComplex X.Modules := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hS : S.ShortExact := @cokernel_shortExact_of_mono _ _ _ _ _ f hmf
    have hS' : (S.map (modToAbSheaf X)).ShortExact := toSheaf_shortExact X hS
    have hepi : Epi ((S.map (modToAbSheaf X)).g.hom.app (op (⊤ : Opens X))) :=
      @TopCat.Sheaf.IsFlasque.epi_of_shortExact X.toTopCat ⊤ _ hS' hM
    exact @ext_one_subsingleton_of_inj _ _ _ _ _ U₀ S hS hI
      (unit_hom_surjective_of_top_surj X S.g ((AddCommGrpCat.epi_iff_surjective _).mp hepi))
  | succ k ih =>
    obtain ⟨⟨I, hI, f, hmf⟩⟩ := (enoughInjectives_modules X).presentation M
    let S : ShortComplex X.Modules := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hS : S.ShortExact := @cokernel_shortExact_of_mono _ _ _ _ _ f hmf
    have hIfl : TopCat.Presheaf.IsFlasque ((modToAbSheaf X).obj I).obj :=
      @isFlasque_of_injective X I hI
    have hS' : (S.map (modToAbSheaf X)).ShortExact := toSheaf_shortExact X hS
    have hQ : TopCat.Presheaf.IsFlasque ((modToAbSheaf X).obj (cokernel f)).obj :=
      @TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ X.toTopCat _ hS' hM hIfl
    exact ext_succ_subsingleton_of_ses U₀ hS (k + 1)
      (@ext_succ_subsingleton_of_inj _ _ _ _ U₀ I hI (k + 1)) (ih (cokernel f) hQ)

end FlasqueExt

/-! ### Section 2: The smooth projective line `ℙ¹_ℂ = Proj ℂ[X₀, X₁]` -/

local instance instGradedAlgebraGrad2 :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) :=
  MvPolynomial.gradedAlgebra

abbrev Poly2 : Type := MvPolynomial (Fin 2) ℂ

abbrev Grad2 : ℕ → Submodule ℂ Poly2 := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ

/-- The projective line `ℙ¹_ℂ = Proj ℂ[X₀, X₁]`. -/
abbrev P1 : Scheme.{0} := AlgebraicGeometry.Proj Grad2

lemma fin2_eq_zero_of_deg_zero {s : Fin 2 →₀ ℕ} (hs : (Finsupp.weight 1 s : ℕ) = 0) : s = 0 := by
  have h : s 0 + s 1 = 0 := by
    have : ∑ i : Fin 2, s i = 0 := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hs
    simpa [Fin.sum_univ_two] using this
  ext k; fin_cases k <;> simp <;> omega

/-- Degree-zero isomorphism `Grad2 0 ≃+* ℂ`. -/
def grad2ZeroEquiv : ↥(Grad2 0) ≃+* ℂ where
  toFun f := MvPolynomial.constantCoeff f.1
  invFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 2) c⟩
  left_inv f := by
    apply Subtype.ext
    change MvPolynomial.C (MvPolynomial.constantCoeff f.1) = f.1
    have hf := f.2
    rw [MvPolynomial.mem_homogeneousSubmodule] at hf
    ext s
    by_cases hs : s = 0
    · subst hs; simp [MvPolynomial.constantCoeff]
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hs)]
      by_contra hne
      exact hs (fin2_eq_zero_of_deg_zero (hf (Ne.symm hne)))
  right_inv c := MvPolynomial.constantCoeff_C (σ := Fin 2) c
  map_mul' f g := map_mul MvPolynomial.constantCoeff f.1 g.1
  map_add' f g := map_add MvPolynomial.constantCoeff f.1 g.1

instance grad2FiniteType : Algebra.FiniteType ↥(Grad2 0) Poly2 := by
  let S : Finset Poly2 := {MvPolynomial.X 0, MvPolynomial.X 1}
  refine ⟨⟨S, eq_top_iff.mpr ?_⟩⟩
  have hmem : ∀ f : Poly2, f ∈ Algebra.adjoin ↥(Grad2 0) (S : Set Poly2) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c =>
      exact Subalgebra.algebraMap_mem _
        (⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 2) c⟩ : ↥(Grad2 0))
    | add _ _ hp hq => exact Subalgebra.add_mem _ hp hq
    | mul_X _ k hp =>
      refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ?_)
      fin_cases k <;> simp [S]
  exact fun f _ => hmem f

/-- Structure morphism `π : ℙ¹_ℂ ⟶ Spec ℂ`. -/
def P1π : P1 ⟶ Spec (.of ℂ) :=
  Proj.toSpecZero Grad2 ≫ Spec.map grad2ZeroEquiv.symm.toCommRingCatIso.hom

instance : IsSeparated P1π :=
  MorphismProperty.comp_mem _ (Proj.toSpecZero Grad2)
    (Spec.map grad2ZeroEquiv.symm.toCommRingCatIso.hom) inferInstance inferInstance

instance : LocallyOfFiniteType P1π :=
  MorphismProperty.comp_mem _ (Proj.toSpecZero Grad2)
    (Spec.map grad2ZeroEquiv.symm.toCommRingCatIso.hom) inferInstance inferInstance

instance : QuasiCompact P1π :=
  MorphismProperty.comp_mem _ (Proj.toSpecZero Grad2)
    (Spec.map grad2ZeroEquiv.symm.toCommRingCatIso.hom) inferInstance inferInstance

def otherIdx (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

lemma otherIdx_ne (i : Fin 2) : otherIdx i ≠ i := by
  fin_cases i
  · exact Fin.zero_ne_one.symm
  · exact Fin.zero_ne_one

lemma hx_deg (i : Fin 2) : (MvPolynomial.X i : Poly2) ∈ Grad2 1 :=
  MvPolynomial.isHomogeneous_X ℂ i

abbrev chartOpen (i : Fin 2) : P1.Opens := Proj.basicOpen Grad2 (MvPolynomial.X i)

def dehom (i : Fin 2) : Poly2 →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun k : Fin 2 => if k = i then 1 else Polynomial.X)

lemma dehom_X_self (i : Fin 2) : dehom i (MvPolynomial.X i) = 1 := by simp [dehom]

lemma dehom_X_other (i : Fin 2) : dehom i (MvPolynomial.X (otherIdx i)) = Polynomial.X := by
  simp [dehom, otherIdx_ne i]

lemma dehom_C (i : Fin 2) (c : ℂ) : dehom i (MvPolynomial.C c) = Polynomial.C c := by
  simp [dehom]

def chartCoord (i : Fin 2) : HomogeneousLocalization.Away Grad2 (MvPolynomial.X i) :=
  HomogeneousLocalization.mk
    { deg := 1
      num := ⟨MvPolynomial.X (otherIdx i), hx_deg (otherIdx i)⟩
      den := ⟨MvPolynomial.X i, hx_deg i⟩
      den_mem := ⟨1, pow_one _⟩ }

lemma chartCoord_val (i : Fin 2) :
    (chartCoord i).val =
      Localization.mk (MvPolynomial.X (otherIdx i))
        (⟨MvPolynomial.X i, ⟨1, pow_one _⟩⟩ :
          Submonoid.powers (MvPolynomial.X i : Poly2)) :=
  HomogeneousLocalization.val_mk _

def awayValHom (f : Poly2) :
    HomogeneousLocalization.Away Grad2 f →+* Localization.Away f where
  toFun z := z.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' _ _ := HomogeneousLocalization.val_mul _ _
  map_zero' := HomogeneousLocalization.val_zero
  map_add' _ _ := HomogeneousLocalization.val_add _ _

def dehomLoc (i : Fin 2) : Localization.Away (MvPolynomial.X i : Poly2) →+* Polynomial ℂ :=
  IsLocalization.Away.lift (g := dehom i) (MvPolynomial.X i)
    (by rw [dehom_X_self]; exact isUnit_one)

lemma dehomLoc_mk (i : Fin 2) (g : Poly2) (s : Submonoid.powers (MvPolynomial.X i : Poly2)) :
    dehomLoc i (Localization.mk g s) = dehom i g := by
  obtain ⟨m, hm⟩ := s.2
  have hs : dehom i s.1 = 1 := by rw [← hm, map_pow, dehom_X_self, one_pow]
  have hmul : Localization.mk g s * algebraMap Poly2 _ s.1 = algebraMap Poly2 _ g := by
    rw [Localization.mk_eq_mk', IsLocalization.mk'_spec]
  have := congrArg (dehomLoc i) hmul
  rw [map_mul, dehomLoc, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, hs,
      mul_one] at this
  exact this

def awayToPoly (i : Fin 2) :
    HomogeneousLocalization.Away Grad2 (MvPolynomial.X i) →+* Polynomial ℂ :=
  (dehomLoc i).comp (awayValHom (MvPolynomial.X i))

def polyToAway (i : Fin 2) :
    Polynomial ℂ →+* HomogeneousLocalization.Away Grad2 (MvPolynomial.X i) :=
  Polynomial.eval₂RingHom
    ((HomogeneousLocalization.fromZeroRingHom Grad2 _).comp grad2ZeroEquiv.symm.toRingHom)
    (chartCoord i)

lemma fromZero_val (i : Fin 2) (c : ℂ) :
    ((HomogeneousLocalization.fromZeroRingHom Grad2
        (Submonoid.powers (MvPolynomial.X i : Poly2))) (grad2ZeroEquiv.symm c)).val =
      Localization.mk (MvPolynomial.C c) 1 :=
  HomogeneousLocalization.val_mk _

lemma awayToPoly_fromZero (i : Fin 2) (c : ℂ) :
    awayToPoly i (HomogeneousLocalization.fromZeroRingHom Grad2 _ (grad2ZeroEquiv.symm c)) =
      Polynomial.C c := by
  change dehomLoc i ((HomogeneousLocalization.fromZeroRingHom Grad2 _)
    (grad2ZeroEquiv.symm c)).val = Polynomial.C c
  rw [fromZero_val, dehomLoc_mk, dehom_C]

lemma polyToAway_C (i : Fin 2) (c : ℂ) :
    polyToAway i (Polynomial.C c) =
      HomogeneousLocalization.fromZeroRingHom Grad2 _ (grad2ZeroEquiv.symm c) :=
  Polynomial.eval₂_C _ _

lemma polyToAway_X (i : Fin 2) : polyToAway i Polynomial.X = chartCoord i :=
  Polynomial.eval₂_X _ _

lemma awayToPoly_comp_polyToAway (i : Fin 2) (p : Polynomial ℂ) :
    awayToPoly i (polyToAway i p) = p := by
  induction p using Polynomial.induction_on with
  | C c => rw [polyToAway_C, awayToPoly_fromZero]
  | add _ _ hp hq => rw [map_add, map_add, hp, hq]
  | monomial n _ _ =>
    rw [map_mul, map_pow, map_mul, map_pow, polyToAway_C, awayToPoly_fromZero, polyToAway_X]
    congr 1
    change (dehomLoc i (chartCoord i).val) ^ (n + 1) = Polynomial.X ^ (n + 1)
    rw [chartCoord_val, dehomLoc_mk, dehom_X_other]

lemma loc_mk_sum {α : Type} (i : Fin 2) (S : Finset α) (f : α → Poly2)
    (den : Submonoid.powers (MvPolynomial.X i : Poly2)) :
    (Localization.mk (∑ a ∈ S, f a) den : Localization.Away (MvPolynomial.X i : Poly2)) =
      ∑ a ∈ S, Localization.mk (f a) den := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Localization.mk_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← Localization.add_mk_self, ih]

lemma loc_mk_pow {R : Type} [CommRing R] {S : Submonoid R} (a : R) (b : S) (n : ℕ) :
    (Localization.mk a b : Localization S) ^ n = Localization.mk (a ^ n) (b ^ n) := by
  induction n with
  | zero => simp [Localization.mk_one]
  | succ n ih => rw [pow_succ, ih, Localization.mk_mul, pow_succ, pow_succ]

lemma polyToAway_dehom_homog (i : Fin 2) (m : ℕ) (g : Poly2) (hg : g ∈ Grad2 m) :
    (polyToAway i (dehom i g)).val =
      Localization.mk g (⟨MvPolynomial.X i ^ m, ⟨m, rfl⟩⟩ :
        Submonoid.powers (MvPolynomial.X i : Poly2)) := by
  let den : Submonoid.powers (MvPolynomial.X i : Poly2) := ⟨MvPolynomial.X i ^ m, ⟨m, rfl⟩⟩
  change (awayValHom (MvPolynomial.X i)) (polyToAway i (dehom i g)) = Localization.mk g den
  have hlhs : (awayValHom (MvPolynomial.X i)) (polyToAway i (dehom i g)) =
      ∑ s ∈ g.support, (awayValHom (MvPolynomial.X i))
        (polyToAway i (dehom i ((MvPolynomial.monomial s) (MvPolynomial.coeff s g)))) := by
    conv_lhs => rw [MvPolynomial.as_sum g]
    simp only [map_sum]
  have hrhs : (Localization.mk g den : Localization.Away (MvPolynomial.X i : Poly2)) =
      ∑ s ∈ g.support,
        Localization.mk ((MvPolynomial.monomial s) (MvPolynomial.coeff s g)) den := by
    conv_lhs => rw [MvPolynomial.as_sum g]
    exact loc_mk_sum i g.support _ den
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : s 0 + s 1 = m := by
    have := hg (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have hdeg' : s i + s (otherIdx i) = m := by
    fin_cases i <;> simp [otherIdx] at hdeg ⊢ <;> omega
  have hmon : (MvPolynomial.monomial s) (MvPolynomial.coeff s g) =
      MvPolynomial.C (MvPolynomial.coeff s g) *
        MvPolynomial.X i ^ s i * MvPolynomial.X (otherIdx i) ^ s (otherIdx i) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    fin_cases i <;> simp [otherIdx] <;> ring
  have hdehom : dehom i ((MvPolynomial.monomial s) (MvPolynomial.coeff s g)) =
      Polynomial.C (MvPolynomial.coeff s g) * Polynomial.X ^ s (otherIdx i) := by
    rw [hmon, map_mul, map_mul, map_pow, map_pow, dehom_X_self, dehom_X_other, dehom_C]
    ring
  rw [hdehom, map_mul, map_pow, map_mul, map_pow, polyToAway_C, polyToAway_X]
  change ((HomogeneousLocalization.fromZeroRingHom Grad2 _)
      (grad2ZeroEquiv.symm (MvPolynomial.coeff s g))).val *
    (chartCoord i).val ^ s (otherIdx i) = _
  have hring : MvPolynomial.X i ^ m *
      (MvPolynomial.C (MvPolynomial.coeff s g) *
        MvPolynomial.X (otherIdx i) ^ s (otherIdx i)) =
    MvPolynomial.X i ^ s (otherIdx i) *
      (MvPolynomial.C (MvPolynomial.coeff s g) * MvPolynomial.X i ^ s i *
        MvPolynomial.X (otherIdx i) ^ s (otherIdx i)) := by
    rw [← hdeg', pow_add]; ring
  rw [fromZero_val, chartCoord_val, loc_mk_pow, Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  change MvPolynomial.X i ^ m * _ = (1 * MvPolynomial.X i ^ s (otherIdx i)) * _
  dsimp only; rw [one_mul, hmon]; exact hring

lemma polyToAway_comp_awayToPoly (i : Fin 2)
    (z : HomogeneousLocalization.Away Grad2 (MvPolynomial.X i)) :
    polyToAway i (awayToPoly i z) = z := by
  obtain ⟨⟨d, ⟨g, hg⟩, ⟨b, hb⟩, hpow⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
  have hto : awayToPoly i (HomogeneousLocalization.mk ⟨d, ⟨g, hg⟩, ⟨b, hb⟩, hpow⟩) =
      dehom i g := dehomLoc_mk i g ⟨b, hpow⟩
  obtain ⟨m, hm⟩ := hpow
  have hbm : b = (MvPolynomial.X i : Poly2) ^ m := hm.symm
  have hmd : m = d := by
    have hp : (MvPolynomial.X i : Poly2) ^ m ∈ Grad2 m := by simpa using (hx_deg i).pow m
    rw [← hbm] at hp
    exact DirectSum.degree_eq_of_mem_mem Grad2 hp hb
      (hbm ▸ pow_ne_zero m (MvPolynomial.X_ne_zero i))
  subst hmd; subst hbm
  rw [hto]
  exact HomogeneousLocalization.val_injective _ (polyToAway_dehom_homog i m g hg)

def awayEquivPoly (i : Fin 2) :
    HomogeneousLocalization.Away Grad2 (MvPolynomial.X i) ≃+* Polynomial ℂ where
  toFun := awayToPoly i
  invFun := polyToAway i
  left_inv := polyToAway_comp_awayToPoly i
  right_inv := awayToPoly_comp_polyToAway i
  map_mul' := map_mul (awayToPoly i)
  map_add' := map_add (awayToPoly i)

def chartι (i : Fin 2) : Spec (.of (Polynomial ℂ)) ⟶ P1 :=
  Spec.map (awayEquivPoly i).toCommRingCatIso.hom ≫
    Proj.awayι Grad2 (MvPolynomial.X i) (hx_deg i) zero_lt_one

instance (i : Fin 2) : IsOpenImmersion (chartι i) := by unfold chartι; infer_instance

lemma chartι_opensRange (i : Fin 2) : (chartι i).opensRange = chartOpen i := by
  simp only [chartι, Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

lemma proj_zero_eq_zero_iff (f : Poly2) :
    GradedRing.proj Grad2 0 f = 0 ↔ MvPolynomial.coeff 0 f = 0 := by
  have hdecomp : GradedRing.proj Grad2 0 f = MvPolynomial.homogeneousComponent 0 f := by
    induction f using MvPolynomial.induction_on' with
    | monomial s c =>
      change ((DirectSum.decompose Grad2 (MvPolynomial.monomial s c)) 0 : Poly2) = _
      by_cases hs : s = 0
      · subst hs
        have hmem : (MvPolynomial.monomial 0 c : Poly2) ∈ Grad2 0 := by
          rw [MvPolynomial.mem_homogeneousSubmodule]; intro t ht
          rw [MvPolynomial.coeff_monomial] at ht
          split_ifs at ht with h
          · subst h; simp
          · exact absurd rfl ht
        rw [DirectSum.decompose_of_mem_same Grad2 hmem]
        ext t
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
        by_cases ht : t = 0
        · subst ht; simp
        · rw [if_neg (Ne.symm ht), if_neg (fun hdeg => ht (fin2_eq_zero_of_deg_zero
            (by rwa [Finsupp.degree_eq_weight_one] at hdeg)))]
      · have hd : (Finsupp.weight 1 s : ℕ) ≠ 0 := fun h0 => hs (fin2_eq_zero_of_deg_zero h0)
        have hmem : (MvPolynomial.monomial s c : Poly2) ∈ Grad2 (Finsupp.weight 1 s) := by
          rw [MvPolynomial.mem_homogeneousSubmodule]; intro t ht
          rw [MvPolynomial.coeff_monomial] at ht
          split_ifs at ht with h
          · subst h; rfl
          · exact absurd rfl ht
        rw [DirectSum.decompose_of_mem_ne Grad2 hmem hd]
        ext t
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_homogeneousComponent,
            MvPolynomial.coeff_monomial]
        split_ifs with h1 h2
        · subst h2; exact False.elim (hd (by rw [Finsupp.degree_eq_weight_one] at h1; exact h1))
        · rfl
        · rfl
    | add p q hp hq =>
      rw [map_add, map_add, hp, hq]
  rw [hdecomp]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := congrArg (MvPolynomial.coeff 0) h
    rwa [MvPolynomial.coeff_zero, MvPolynomial.coeff_homogeneousComponent,
      if_pos (by simp)] at h0
  · ext s
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hs
    · have hs0 : s = 0 := fin2_eq_zero_of_deg_zero
        (by rw [Finsupp.degree_eq_weight_one] at hs; exact hs)
      rwa [hs0]
    · rfl

lemma chartOpen_sup : chartOpen 0 ⊔ chartOpen 1 = ⊤ := by
  ext z
  simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
  by_contra h
  rw [not_or] at h
  have h0 : (MvPolynomial.X 0 : Poly2) ∈ z.asHomogeneousIdeal.toIdeal := by
    by_contra hc; exact h.1 hc
  have h1 : (MvPolynomial.X 1 : Poly2) ∈ z.asHomogeneousIdeal.toIdeal := by
    by_contra hc; exact h.2 hc
  refine z.not_irrelevant_le fun f hf => ?_
  rw [HomogeneousIdeal.mem_irrelevant_iff, proj_zero_eq_zero_iff] at hf
  rw [MvPolynomial.as_sum f]
  refine z.asHomogeneousIdeal.toIdeal.sum_mem fun s hs => ?_
  have hsne : s ≠ 0 := by rintro rfl; exact MvPolynomial.mem_support_iff.mp hs hf
  have hpos : 0 < s 0 ∨ 0 < s 1 := by
    by_contra hc; rw [not_or] at hc
    apply hsne; ext k; fin_cases k <;> simp <;> omega
  have hmon : (MvPolynomial.monomial s) (MvPolynomial.coeff s f) =
      MvPolynomial.C (MvPolynomial.coeff s f) * MvPolynomial.X 0 ^ s 0 *
        MvPolynomial.X 1 ^ s 1 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    ring
  rw [hmon]
  rcases hpos with hs0 | hs1
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hs0)
    rw [hk, pow_succ]
    convert z.asHomogeneousIdeal.toIdeal.mul_mem_left
      (MvPolynomial.C (MvPolynomial.coeff s f) * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ s 1)
      h0 using 1
    ring
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hs1)
    rw [hk, pow_succ]
    convert z.asHomogeneousIdeal.toIdeal.mul_mem_left
      (MvPolynomial.C (MvPolynomial.coeff s f) * MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ k)
      h1 using 1
    ring

lemma mem_chartOpen_or (z : P1) : z ∈ chartOpen 0 ∨ z ∈ chartOpen 1 := by
  have : z ∈ (⊤ : P1.Opens) := trivial
  rwa [← chartOpen_sup] at this

lemma chartι_comp_π (i : Fin 2) :
    chartι i ≫ P1π = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))) := by
  simp only [chartι, P1π, Category.assoc]
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext; ext c : 1
  exact awayToPoly_fromZero i c

instance : Smooth P1π := by
  have hsmooth_i : ∀ i : Fin 2, Smooth (chartι i ≫ P1π) := fun i => by
    rw [chartι_comp_π, HasRingHomProperty.Spec_iff (P := @Smooth)]
    change RingHom.Smooth (algebraMap ℂ (Polynomial ℂ))
    rw [RingHom.smooth_algebraMap]
    exact { formallySmooth := inferInstance, finitePresentation := inferInstance }
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  refine top_le_iff.mp fun z _ => ?_
  have hmem : ∀ (i : Fin 2) (y : Spec (.of (Polynomial ℂ))),
      (chartι i).base y ∈ P1π.smoothLocus := fun i y => by
    have := hsmooth_i i
    have hy : y ∈ (chartι i ≫ P1π).smoothLocus := by
      rw [Scheme.Hom.smoothLocus_eq_top]; trivial
    rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.stalkMap_comp] at hy
    rw [Scheme.Hom.mem_smoothLocus]
    exact (RingHom.FormallySmooth.respectsIso.cancel_right_isIso
      (P1π.stalkMap ((chartι i).base y)) ((chartι i).stalkMap y)).mp hy
  rcases mem_chartOpen_or z with hz0 | hz1
  · rw [← chartι_opensRange 0] at hz0; obtain ⟨y, rfl⟩ := hz0; exact hmem 0 y
  · rw [← chartι_opensRange 1] at hz1; obtain ⟨y, rfl⟩ := hz1; exact hmem 1 y

/-- The generic point `η = (0)` of `ℙ¹_ℂ`. -/
def genPt : P1 :=
  { asHomogeneousIdeal := ⊥
    isPrime := Ideal.isPrime_bot
    not_irrelevant_le := fun h => by
      have hx : (MvPolynomial.X 0 : Poly2) ∈ HomogeneousIdeal.irrelevant Grad2 := by
        rw [HomogeneousIdeal.mem_irrelevant_iff, proj_zero_eq_zero_iff]
        simp [MvPolynomial.coeff_X]
      exact MvPolynomial.X_ne_zero (0 : Fin 2) (h hx) }

lemma genPt_mem_chart (i : Fin 2) : genPt ∈ chartOpen i := MvPolynomial.X_ne_zero i

def chartSchemeIso (i : Fin 2) : (chartOpen i).toScheme ≅ Spec (.of (Polynomial ℂ)) :=
  Proj.basicOpenIsoSpec Grad2 (MvPolynomial.X i) (hx_deg i) zero_lt_one ≪≫
    Scheme.Spec.mapIso (awayEquivPoly i).symm.toCommRingCatIso.op

instance : IsIntegral P1 := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  have hchart_irr : ∀ i : Fin 2, IrreducibleSpace (chartOpen i).toScheme := fun i =>
    (Scheme.Hom.homeomorph (chartSchemeIso i).inv).surjective.irreducibleSpace
      (Scheme.Hom.homeomorph (chartSchemeIso i).inv).continuous
  have hchart_red : ∀ i : Fin 2, IsReduced (chartOpen i).toScheme := fun i =>
    isReduced_of_isOpenImmersion (chartSchemeIso i).hom
  refine ⟨?_, ⟨fun U => ⟨fun r ⟨n, hn⟩ => ?_⟩⟩⟩
  · have hpre : ∀ i : Fin 2, IsPreirreducible (chartOpen i : Set P1) := fun i => by
      have := hchart_irr i
      have himg : (chartOpen i : Set P1) = (chartOpen i).ι.base '' Set.univ := by
        rw [Set.image_univ]; simp
      rw [himg]
      exact (IrreducibleSpace.isIrreducible_univ (chartOpen i).toScheme).isPreirreducible.image
        (chartOpen i).ι.base (chartOpen i).ι.continuous.continuousOn
    refine { isPreirreducible_univ := ?_, toNonempty := ⟨genPt⟩ }
    intro u v hu hv ⟨a, _, hau⟩ ⟨b, _, hbv⟩
    have hmeet : ∀ {w : Set P1}, IsOpen w → w.Nonempty → (↑(chartOpen 1) ∩ w).Nonempty := by
      intro w hw ⟨z, hzw⟩
      rcases mem_chartOpen_or z with hz0 | hz1
      · obtain ⟨y, _, hyw, hy1⟩ := hpre 0 w (chartOpen 1) hw (chartOpen 1).isOpen
          ⟨z, hz0, hzw⟩ ⟨genPt, genPt_mem_chart 0, genPt_mem_chart 1⟩
        exact ⟨y, hy1, hyw⟩
      · exact ⟨z, hz1, hzw⟩
    obtain ⟨y, _, hyu, hyv⟩ := hpre 1 u v hu hv (hmeet hu ⟨a, hau⟩) (hmeet hv ⟨b, hbv⟩)
    exact ⟨y, Set.mem_univ y, hyu, hyv⟩
  · apply TopCat.Presheaf.section_ext P1.sheaf U r 0
    intro z hz
    have hvan : ∀ (i : Fin 2) (hzi : z ∈ chartOpen i), P1.presheaf.germ U z hz r = 0 :=
      fun i hzi => by
        have := hchart_red i
        let W : (chartOpen i).toScheme.Opens := (chartOpen i).ι ⁻¹ᵁ U
        have hredW : _root_.IsReduced ↥Γ((chartOpen i).toScheme, W) :=
          IsReduced.component_reduced W
        let rW : ↥Γ((chartOpen i).toScheme, W) := ((chartOpen i).ι.app U).hom r
        have hnil : IsNilpotent rW :=
          ⟨n, by change ((chartOpen i).ι.app U).hom r ^ n = 0; rw [← map_pow, hn, map_zero]⟩
        have hrW0 : rW = 0 := hnil.eq_zero
        have hgerm := ConcreteCategory.congr_hom
          (Scheme.Hom.germ_stalkMap (chartOpen i).ι U (⟨z, hzi⟩ : (chartOpen i).toScheme) hz) r
        change (Scheme.Hom.stalkMap (chartOpen i).ι ⟨z, hzi⟩).hom (P1.presheaf.germ U z hz r) =
          (chartOpen i).toScheme.presheaf.germ W ⟨z, hzi⟩ hz rW at hgerm
        rw [hrW0, map_zero] at hgerm
        let qz : (chartOpen i).toScheme := ⟨z, hzi⟩
        have hinv := ConcreteCategory.congr_hom
          ((chartOpen i).stalkIso qz).inv_hom_id (P1.presheaf.germ U z hz r)
        have hinv0 : ((chartOpen i).stalkIso qz).hom.hom
            (((chartOpen i).stalkIso qz).inv.hom (P1.presheaf.germ U z hz r)) = 0 :=
          (congrArg ((chartOpen i).stalkIso qz).hom.hom
            (show (((chartOpen i).stalkIso qz).inv).hom (P1.presheaf.germ U z hz r) = 0 from
              (chartOpen i).stalkIso_inv qz ▸ hgerm)).trans (map_zero _)
        exact hinv.symm.trans hinv0
    rw [map_zero]
    rcases mem_chartOpen_or z with hz0 | hz1
    · exact hvan 0 hz0
    · exact hvan 1 hz1
lemma genPt_specializes (z : P1) : genPt ⤳ z := by
  rw [specializes_iff_forall_open]
  intro U hU hz
  let UO : P1.Opens := ⟨U, hU⟩
  obtain ⟨_, ⟨f, rfl⟩, hzf, hfU⟩ :=
    (ProjectiveSpectrum.isTopologicalBasis_basic_opens Grad2).exists_subset_of_mem_open hz hU
  apply hfU
  change f ∉ (⊥ : Ideal Poly2)
  intro hf0
  rw [Ideal.mem_bot] at hf0
  exact hzf (hf0 ▸ z.asHomogeneousIdeal.toIdeal.zero_mem)

lemma genPt_mem_of_nonempty {W : P1.Opens} (hW : (W : Set P1).Nonempty) : genPt ∈ W := by
  obtain ⟨z, hz⟩ := hW
  exact (genPt_specializes z).mem_open W.isOpen hz

lemma isCompact_opens (W : P1.Opens) : IsCompact (W : Set P1) := by
  have hnoeth_i : ∀ i : Fin 2, TopologicalSpace.NoetherianSpace (chartOpen i).toScheme := fun i =>
    (TopologicalSpace.noetherianSpace_iff_of_homeomorph
      (Scheme.Hom.homeomorph (chartSchemeIso i).hom)).mpr inferInstance
  have hcomp_i : ∀ i : Fin 2, IsCompact ((W : Set P1) ∩ (chartOpen i : Set P1)) := fun i => by
    have := hnoeth_i i
    have hc : IsCompact ((chartOpen i).ι.base ⁻¹' (W : Set P1)) :=
      TopologicalSpace.NoetherianSpace.isCompact _
    have himg : (chartOpen i).ι.base '' ((chartOpen i).ι.base ⁻¹' (W : Set P1)) =
        (W : Set P1) ∩ (chartOpen i : Set P1) := by
      rw [Set.image_preimage_eq_inter_range]; simp
    rw [← himg]
    exact hc.image (chartOpen i).ι.continuous
  have hunion : (W : Set P1) =
      ((W : Set P1) ∩ (chartOpen 0 : Set P1)) ∪ ((W : Set P1) ∩ (chartOpen 1 : Set P1)) := by
    ext z; simp only [Set.mem_union, Set.mem_inter_iff]
    exact ⟨fun hz => (mem_chartOpen_or z).imp (fun h0 => ⟨hz, h0⟩) (fun h1 => ⟨hz, h1⟩),
      fun h => h.elim And.left And.left⟩
  rw [hunion]
  exact (hcomp_i 0).union (hcomp_i 1)

/-! ### Section 3: Function field `K`, twisting sheaves `𝒪(d)`, and twisted Euler resolution -/

/-- The function field `K = 𝒪_{ℙ¹_ℂ, η}` at the generic point `η = genPt`. -/
abbrev FuncField : Type := ↥(P1.presheaf.stalk genPt)

/-- Stalk-of-chart isomorphism `K ≃+* (Spec ℂ[T]).presheaf.stalk p` on chart `i`. -/
def genPtSpec (i : Fin 2) : Spec (.of (Polynomial ℂ)) :=
  (chartSchemeIso i).hom.base ⟨genPt, genPt_mem_chart i⟩

def isoStalkIso {X Y : Scheme.{0}} (e : X ≅ Y) (x : X) :
    Y.presheaf.stalk (e.hom.base x) ≅ X.presheaf.stalk x :=
  asIso (e.hom.stalkMap x)

def stalkToChartSpecIso (i : Fin 2) :
    P1.presheaf.stalk genPt ≅ (Spec (.of (Polynomial ℂ))).presheaf.stalk (genPtSpec i) :=
  ((chartOpen i).stalkIso ⟨genPt, genPt_mem_chart i⟩).symm ≪≫
    (isoStalkIso (chartSchemeIso i) ⟨genPt, genPt_mem_chart i⟩).symm

/-- Canonical ring map `ℂ[T] →+* Γ(ℙ¹_ℂ, chartOpen i)`. -/
def polyToChart (i : Fin 2) : Polynomial ℂ →+* ↥Γ(P1, chartOpen i) :=
  (Proj.awayToSection Grad2 (MvPolynomial.X i)).hom.comp (polyToAway i)

/-- Canonical ring embedding `ℂ[T] →+* K` from chart `i`. -/
def polyToK (i : Fin 2) : Polynomial ℂ →+* FuncField :=
  (P1.presheaf.germ (chartOpen i) genPt (genPt_mem_chart i)).hom.comp (polyToChart i)

/-- Evaluation of `(U.toSpecΓ ≫ Spec.map f).appTop` after `(ΓSpecIso R).inv` on `r : R`. -/
lemma opens_toSpecΓ_appTop_apply {X : Scheme.{0}} (U : X.Opens) {R : CommRingCat.{0}}
    (f : R ⟶ Γ(X, U)) {φ : U.toScheme ⟶ Spec R} (hφ : φ = U.toSpecΓ ≫ Spec.map f) (r : R) :
    (φ.app ⊤).hom ((Scheme.ΓSpecIso R).inv.hom r) = U.topIso.inv.hom (f.hom r) := by
  have hto : (Scheme.ΓSpecIso Γ(X, U)).inv ≫ U.toSpecΓ.appTop = U.topIso.inv := by
    rw [Scheme.Opens.toSpecΓ_appTop, Iso.inv_hom_id_assoc]
  have hcomp : (Scheme.ΓSpecIso R).inv ≫ φ.appTop = f ≫ U.topIso.inv := by
    rw [hφ, Scheme.Hom.comp_appTop, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality f, Category.assoc, hto]
  exact ConcreteCategory.congr_hom hcomp r

lemma opens_stalkIso_germ_topIso_inv {X : Scheme.{0}} (U : X.Opens) (q : U.toScheme)
    (r : Γ(X, U)) :
    (U.stalkIso q).hom.hom (U.toScheme.presheaf.germ ⊤ q trivial (U.topIso.inv.hom r)) =
      X.presheaf.germ U q.1 q.2 r := by
  have h : U.topIso.inv ≫ U.toScheme.presheaf.germ ⊤ q trivial ≫ (U.stalkIso q).hom =
      X.presheaf.germ U q.1 q.2 := by
    rw [U.germ_stalkIso_hom (V := ⊤) q trivial, U.topIso_inv]
    exact X.presheaf.germ_res (eqToHom U.ι_image_top) q.1 ⟨q, trivial, rfl⟩
  exact ConcreteCategory.congr_hom h r

lemma chartSchemeIso_appTop_apply (i : Fin 2) (p : Polynomial ℂ) :
    ((chartSchemeIso i).hom.app ⊤).hom ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom p) =
      (chartOpen i).topIso.inv.hom (polyToChart i p) := by
  let Ai := HomogeneousLocalization.Away Grad2 (MvPolynomial.X i)
  let f1 : CommRingCat.of (Polynomial ℂ) ⟶ CommRingCat.of Ai :=
    CommRingCat.ofHom (polyToAway i)
  let f2 : CommRingCat.of Ai ⟶ Γ(P1, chartOpen i) :=
    Proj.awayToSection Grad2 (MvPolynomial.X i)
  have hf12 : (chartSchemeIso i).hom = (chartOpen i).toSpecΓ ≫ Spec.map (f1 ≫ f2) := by
    change ((chartOpen i).toSpecΓ ≫ Spec.map f2) ≫ Spec.map f1 = _
    rw [Category.assoc, ← Spec.map_comp]
  have heq : (f1 ≫ f2).hom p = polyToChart i p := rfl
  exact (opens_toSpecΓ_appTop_apply (chartOpen i) (f1 ≫ f2) hf12 p).trans
    (congrArg (chartOpen i).topIso.inv.hom heq)

/-- The image of `p : ℂ[T]` in `K` via `polyToK i` equals the image of `p` in `stalk (genPtSpec i)`
under `stalkToChartSpecIso i`. -/
lemma stalkToChartSpec_polyToK (i : Fin 2) (p : Polynomial ℂ) :
    (stalkToChartSpecIso i).hom.hom (polyToK i p) =
      ((Spec (.of (Polynomial ℂ))).presheaf.germ ⊤ (genPtSpec i) trivial).hom
        ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom p) := by
  let S := Spec (.of (Polynomial ℂ))
  let q : (chartOpen i).toScheme := ⟨genPt, genPt_mem_chart i⟩
  have happ : ((chartSchemeIso i).hom.app ⊤).hom
      ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom p) =
      (chartOpen i).topIso.inv.hom (polyToChart i p) := by
    let Ai := HomogeneousLocalization.Away Grad2 (MvPolynomial.X i)
    let f1 : CommRingCat.of (Polynomial ℂ) ⟶ CommRingCat.of Ai :=
      CommRingCat.ofHom (polyToAway i)
    let f2 : CommRingCat.of Ai ⟶ Γ(P1, chartOpen i) :=
      Proj.awayToSection Grad2 (MvPolynomial.X i)
    have hf12 : (chartSchemeIso i).hom = (chartOpen i).toSpecΓ ≫ Spec.map (f1 ≫ f2) := by
      change ((chartOpen i).toSpecΓ ≫ Spec.map f2) ≫ Spec.map f1 = _
      rw [Category.assoc, ← Spec.map_comp]
    have heq : (f1 ≫ f2).hom p = polyToChart i p := rfl
    exact (opens_toSpecΓ_appTop_apply (chartOpen i) (f1 ≫ f2) hf12 p).trans
      (congrArg (chartOpen i).topIso.inv.hom heq)
  have hgerm := Scheme.Hom.germ_stalkMap (chartSchemeIso i).hom ⊤ q trivial
  have h1 := ConcreteCategory.congr_hom hgerm ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom p)
  change (Scheme.Hom.stalkMap (chartSchemeIso i).hom q).hom
      (S.presheaf.germ ⊤ (genPtSpec i) trivial
        ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom p)) =
    (chartOpen i).toScheme.presheaf.germ ⊤ q trivial
      (((chartSchemeIso i).hom.app ⊤).hom
        ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom p)) at h1
  rw [happ] at h1
  have h2 : ((chartOpen i).stalkIso q).hom.hom
      ((chartOpen i).toScheme.presheaf.germ ⊤ q trivial
        ((chartOpen i).topIso.inv.hom (polyToChart i p))) = polyToK i p := by
    exact opens_stalkIso_germ_topIso_inv (chartOpen i) q (polyToChart i p)
  apply (isoStalkIso (chartSchemeIso i) q).commRingCatIsoToRingEquiv.injective
  apply ((chartOpen i).stalkIso q).commRingCatIsoToRingEquiv.injective
  change ((chartOpen i).stalkIso q).hom.hom
      ((Scheme.Hom.stalkMap (chartSchemeIso i).hom q).hom
        ((stalkToChartSpecIso i).hom.hom (polyToK i p))) =
    ((chartOpen i).stalkIso q).hom.hom
      ((Scheme.Hom.stalkMap (chartSchemeIso i).hom q).hom
        (S.presheaf.germ ⊤ (genPtSpec i) trivial
          ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom p)))
  have hlhs : ((chartOpen i).stalkIso q).hom.hom
      ((isoStalkIso (chartSchemeIso i) q).hom.hom
        ((stalkToChartSpecIso i).hom.hom (polyToK i p))) = polyToK i p :=
    ConcreteCategory.congr_hom
      ((stalkToChartSpecIso i).hom_inv_id) (polyToK i p)
  change ((chartOpen i).stalkIso q).hom.hom
      ((isoStalkIso (chartSchemeIso i) q).hom.hom
        ((stalkToChartSpecIso i).hom.hom (polyToK i p))) = _
  rw [hlhs, h1, h2]

lemma genPtSpec_asIdeal (i : Fin 2) : (genPtSpec i).asIdeal = ⊥ := by
  refine le_bot_iff.mp fun p hp => ?_
  by_contra hp0
  let U0 : (Spec (.of (Polynomial ℂ))).Opens := PrimeSpectrum.basicOpen p
  let q0 : Spec (.of (Polynomial ℂ)) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial ℂ))
  have hne : (U0 : Set (Spec (.of (Polynomial ℂ)))).Nonempty :=
    ⟨q0, show p ∉ (⊥ : Ideal (Polynomial ℂ)) from hp0⟩
  let V : (chartOpen i).toScheme.Opens := (chartSchemeIso i).hom ⁻¹ᵁ U0
  have hVne : (V : Set (chartOpen i).toScheme).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨(chartSchemeIso i).inv.base y, by
      change ((chartSchemeIso i).inv ≫ (chartSchemeIso i).hom).base y ∈ U0
      simpa using hy⟩
  let W : P1.Opens := (chartOpen i).ι ''ᵁ V
  have hWne : (W : Set P1).Nonempty := by
    obtain ⟨q, hq⟩ := hVne; exact ⟨q.1, q, hq, rfl⟩
  have hgenW : genPt ∈ W := genPt_mem_of_nonempty hWne
  obtain ⟨⟨z, hz⟩, hzV, hzeq⟩ := hgenW
  dsimp at hzeq; subst hzeq
  exact hzV hp

lemma isUnit_polyToK (i : Fin 2) {p : Polynomial ℂ} (hp : p ≠ 0) : IsUnit (polyToK i p) := by
  let pt : PrimeSpectrum (Polynomial ℂ) := genPtSpec i
  have hmem : p ∈ pt.asIdeal.primeCompl := by
    change p ∉ pt.asIdeal; rw [genPtSpec_asIdeal i]; exact hp
  have hu : IsUnit (algebraMap (Polynomial ℂ)
      ↥((Spec.structureSheaf (Polynomial ℂ)).presheaf.stalk pt) p) :=
    IsLocalization.map_units ↥((Spec.structureSheaf (Polynomial ℂ)).presheaf.stalk pt) ⟨p, hmem⟩
  have heq : (stalkToChartSpecIso i).hom.hom (polyToK i p) =
      algebraMap (Polynomial ℂ) ↥((Spec.structureSheaf (Polynomial ℂ)).presheaf.stalk pt) p := by
    rw [stalkToChartSpec_polyToK]; rfl
  have hu' : IsUnit ((stalkToChartSpecIso i).inv.hom
      ((stalkToChartSpecIso i).hom.hom (polyToK i p))) :=
    (heq.symm ▸ hu).map (stalkToChartSpecIso i).inv.hom
  have hid : (stalkToChartSpecIso i).inv.hom ((stalkToChartSpecIso i).hom.hom (polyToK i p)) =
      polyToK i p :=
    ConcreteCategory.congr_hom (stalkToChartSpecIso i).hom_inv_id (polyToK i p)
  rwa [hid] at hu'

lemma polyToK_injective (i : Fin 2) : Function.Injective (polyToK i) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  by_contra hp0
  have hu : IsUnit (polyToK i p) := isUnit_polyToK i hp0
  let pt : PrimeSpectrum (Polynomial ℂ) := genPtSpec i
  have : Nontrivial ↥((Spec (.of (Polynomial ℂ))).presheaf.stalk pt) := by
    have : Nontrivial (Localization.AtPrime pt.asIdeal) :=
      letI := pt.isPrime
      IsLocalization.AtPrime.nontrivial (Localization.AtPrime pt.asIdeal) pt.asIdeal
    exact (Spec.stalkIso (.of (Polynomial ℂ)) pt).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have : Nontrivial FuncField :=
    (stalkToChartSpecIso i).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact hu.ne_zero hp

lemma exists_frac_polyToK (i : Fin 2) (r : FuncField) :
    ∃ (a b : Polynomial ℂ), b ≠ 0 ∧ r * polyToK i b = polyToK i a := by
  let pt : PrimeSpectrum (Polynomial ℂ) := genPtSpec i
  let r' : ↥((Spec.structureSheaf (Polynomial ℂ)).presheaf.stalk pt) :=
    (stalkToChartSpecIso i).hom.hom r
  have hloc := StructureSheaf.IsLocalization.to_stalk (Polynomial ℂ) pt
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := @IsLocalization.surj _ _ pt.asIdeal.primeCompl _ _ _ hloc r'
  have hb0 : b ≠ 0 := by
    change b ∉ pt.asIdeal at hb; rwa [genPtSpec_asIdeal i] at hb
  refine ⟨a, b, hb0, ?_⟩
  apply (stalkToChartSpecIso i).commRingCatIsoToRingEquiv.injective
  change (stalkToChartSpecIso i).hom.hom (r * polyToK i b) =
    (stalkToChartSpecIso i).hom.hom (polyToK i a)
  rw [map_mul, stalkToChartSpec_polyToK, stalkToChartSpec_polyToK]
  change r' *
      algebraMap (Polynomial ℂ) ↥((Spec.structureSheaf (Polynomial ℂ)).presheaf.stalk pt) b =
    algebraMap (Polynomial ℂ) ↥((Spec.structureSheaf (Polynomial ℂ)).presheaf.stalk pt) a
  exact hab

instance funcFieldIsField : Field FuncField :=
  let pt : PrimeSpectrum (Polynomial ℂ) := genPtSpec 0
  have : Nontrivial ↥((Spec (.of (Polynomial ℂ))).presheaf.stalk pt) := by
    have : Nontrivial (Localization.AtPrime pt.asIdeal) :=
      letI := pt.isPrime
      IsLocalization.AtPrime.nontrivial (Localization.AtPrime pt.asIdeal) pt.asIdeal
    exact (Spec.stalkIso (.of (Polynomial ℂ)) pt).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  letI : Nontrivial FuncField :=
    (stalkToChartSpecIso 0).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  (IsField.toField
    { exists_pair_ne := exists_pair_ne FuncField
      mul_comm := mul_comm
      mul_inv_cancel := fun {r} hr => by
        obtain ⟨a, b, hb0, hab⟩ := exists_frac_polyToK 0 r
        have ha0 : a ≠ 0 := by
          rintro rfl; rw [map_zero] at hab
          exact (mul_ne_zero hr (isUnit_polyToK 0 hb0).ne_zero) hab
        obtain ⟨ua, hua⟩ := isUnit_polyToK 0 ha0
        refine ⟨polyToK 0 b * ↑ua⁻¹, ?_⟩
        rw [← mul_assoc, hab, ← hua, Units.mul_inv] })

/-- Distinguished coordinate `t = X₁ / X₀ ∈ Kˣ`. -/
def tK : FuncField := polyToK 0 Polynomial.X

lemma tK_ne_zero : tK ≠ 0 :=
  (isUnit_polyToK 0 Polynomial.X_ne_zero).ne_zero

lemma stalkIso_germ_away (i : Fin 2)
    (z : HomogeneousLocalization.Away Grad2 (MvPolynomial.X i)) :
    (Proj.stalkIso' Grad2 genPt)
      (P1.presheaf.germ (chartOpen i) genPt (genPt_mem_chart i)
        ((Proj.awayToSection Grad2 (MvPolynomial.X i)).hom z)) =
    HomogeneousLocalization.mapId Grad2
      (Submonoid.powers_le.mpr (genPt_mem_chart i)) z := by
  have h := ConcreteCategory.congr_hom
    (ProjectiveSpectrum.Proj.awayToSection_germ Grad2 (MvPolynomial.X i) genPt
      (genPt_mem_chart i)) z
  have h' : (Proj.stalkIso' Grad2 genPt).symm
      (HomogeneousLocalization.mapId Grad2 (Submonoid.powers_le.mpr (genPt_mem_chart i)) z) =
    P1.presheaf.germ (chartOpen i) genPt (genPt_mem_chart i)
      ((Proj.awayToSection Grad2 (MvPolynomial.X i)).hom z) := h.symm
  exact (congrArg (Proj.stalkIso' Grad2 genPt) h').symm.trans
    ((Proj.stalkIso' Grad2 genPt).apply_symm_apply _)

lemma tK_mul_chart1_X : tK * polyToK 1 Polynomial.X = 1 := by
  apply (Proj.stalkIso' Grad2 genPt).injective
  refine ((Proj.stalkIso' Grad2 genPt).map_mul tK (polyToK 1 Polynomial.X)).trans ?_
  refine Eq.trans ?_ (Proj.stalkIso' Grad2 genPt).map_one.symm
  have e0 : (Proj.stalkIso' Grad2 genPt) tK =
      HomogeneousLocalization.mapId Grad2
        (Submonoid.powers_le.mpr (genPt_mem_chart 0)) (chartCoord 0) := by
    change (Proj.stalkIso' Grad2 genPt)
      (P1.presheaf.germ (chartOpen 0) genPt (genPt_mem_chart 0)
        ((Proj.awayToSection Grad2 (MvPolynomial.X 0)).hom (polyToAway 0 Polynomial.X))) = _
    exact (congrArg (fun u => (Proj.stalkIso' Grad2 genPt)
      (P1.presheaf.germ (chartOpen 0) genPt (genPt_mem_chart 0)
        ((Proj.awayToSection Grad2 (MvPolynomial.X 0)).hom u))) (polyToAway_X 0)).trans
      (stalkIso_germ_away 0 (chartCoord 0))
  have e1 : (Proj.stalkIso' Grad2 genPt) (polyToK 1 Polynomial.X) =
      HomogeneousLocalization.mapId Grad2
        (Submonoid.powers_le.mpr (genPt_mem_chart 1)) (chartCoord 1) := by
    change (Proj.stalkIso' Grad2 genPt)
      (P1.presheaf.germ (chartOpen 1) genPt (genPt_mem_chart 1)
        ((Proj.awayToSection Grad2 (MvPolynomial.X 1)).hom (polyToAway 1 Polynomial.X))) = _
    exact (congrArg (fun u => (Proj.stalkIso' Grad2 genPt)
      (P1.presheaf.germ (chartOpen 1) genPt (genPt_mem_chart 1)
        ((Proj.awayToSection Grad2 (MvPolynomial.X 1)).hom u))) (polyToAway_X 1)).trans
      (stalkIso_germ_away 1 (chartCoord 1))
  rw [e0, e1]
  have : genPt.asHomogeneousIdeal.toIdeal.IsPrime := genPt.isPrime
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
  let s0 : genPt.asHomogeneousIdeal.toIdeal.primeCompl := ⟨MvPolynomial.X 0, genPt_mem_chart 0⟩
  let s1 : genPt.asHomogeneousIdeal.toIdeal.primeCompl := ⟨MvPolynomial.X 1, genPt_mem_chart 1⟩
  have hv0 : (HomogeneousLocalization.mapId Grad2
      (Submonoid.powers_le.mpr (genPt_mem_chart 0)) (chartCoord 0)).val =
      Localization.mk (MvPolynomial.X 1 : Poly2) s0 := rfl
  have hv1 : (HomogeneousLocalization.mapId Grad2
      (Submonoid.powers_le.mpr (genPt_mem_chart 1)) (chartCoord 1)).val =
      Localization.mk (MvPolynomial.X 0 : Poly2) s1 := rfl
  rw [hv0, hv1, Localization.mk_mul, ← Localization.mk_one]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  dsimp only [s0, s1, Submonoid.coe_mul, OneMemClass.coe_one]
  ring

lemma polyToK_one_X : polyToK 1 Polynomial.X = tK⁻¹ :=
  mul_left_cancel₀ tK_ne_zero (tK_mul_chart1_X.trans (mul_inv_cancel₀ tK_ne_zero).symm)

lemma polyToK_C_eq (i : Fin 2) (c : ℂ) :
    polyToK i (Polynomial.C c) = polyToK 0 (Polynomial.C c) := by
  fin_cases i
  · rfl
  · apply (Proj.stalkIso' Grad2 genPt).injective
    let fc : ↥(Grad2 0) := grad2ZeroEquiv.symm c
    have ei : ∀ j : Fin 2,
        (Proj.stalkIso' Grad2 genPt) (polyToK j (Polynomial.C c)) =
          HomogeneousLocalization.mapId Grad2
            (Submonoid.powers_le.mpr (genPt_mem_chart j))
            (HomogeneousLocalization.fromZeroRingHom Grad2 _ fc) := fun j => by
      change (Proj.stalkIso' Grad2 genPt)
        (P1.presheaf.germ (chartOpen j) genPt (genPt_mem_chart j)
          ((Proj.awayToSection Grad2 (MvPolynomial.X j)).hom (polyToAway j (Polynomial.C c)))) = _
      exact (congrArg (fun u => (Proj.stalkIso' Grad2 genPt)
        (P1.presheaf.germ (chartOpen j) genPt (genPt_mem_chart j)
          ((Proj.awayToSection Grad2 (MvPolynomial.X j)).hom u))) (polyToAway_C j c)).trans
        (stalkIso_germ_away j _)
    exact (ei 1).trans ((HomogeneousLocalization.val_injective _ rfl).trans (ei 0).symm)

/-- On every integral scheme, `stalkSpecializes` from the generic point and `germ` at `genPt`
are injective. -/
lemma germ_genPt_injective (W : P1.Opens) (hW : genPt ∈ W) :
    Function.Injective (P1.presheaf.germ W genPt hW).hom := by
  refine (injective_iff_map_eq_zero _).mpr fun s hs => ?_
  obtain ⟨V, hgenV, iV, _, hV0⟩ := P1.presheaf.germ_eq genPt hW hW s 0
    (hs.trans (map_zero _).symm)
  rw [map_zero] at hV0
  have hneV : Nonempty V := ⟨⟨genPt, hgenV⟩⟩
  exact @map_injective_of_isIntegral P1 _ _ _ iV hneV _ _ (hV0.trans (map_zero _).symm)

lemma germ_stalkSpec_eq (W : P1.Opens) {z : P1} (hz : z ∈ W) (h : genPt ⤳ z) (s : ↥Γ(P1, W)) :
    (P1.presheaf.stalkSpecializes h).hom (P1.presheaf.germ W z hz s) =
      P1.presheaf.germ W genPt (h.mem_open W.isOpen hz) s :=
  ConcreteCategory.congr_hom (P1.presheaf.germ_stalkSpecializes hz h) s

lemma stalkSpecializes_genPt_injective (z : P1) :
    Function.Injective (P1.presheaf.stalkSpecializes (genPt_specializes z)).hom := by
  refine (injective_iff_map_eq_zero _).mpr fun r hr => ?_
  obtain ⟨W, hzW, s, rfl⟩ := P1.presheaf.exists_germ_eq (x := z) r
  have hgenW : genPt ∈ W := (genPt_specializes z).mem_open W.isOpen hzW
  have hsp : (P1.presheaf.stalkSpecializes (genPt_specializes z)).hom
      (P1.presheaf.germ W z hzW s) = P1.presheaf.germ W genPt hgenW s :=
    ConcreteCategory.congr_hom
      (P1.presheaf.germ_stalkSpecializes hzW (genPt_specializes z)) s
  have : P1.presheaf.germ W genPt hgenW s = 0 := hsp.symm.trans hr
  have hs0 : s = 0 := germ_genPt_injective W hgenW (this.trans (map_zero _).symm)
  rw [hs0, map_zero]

/-- Subring of `K` consisting of regular functions on an open `W ⊆ ℙ¹_ℂ`. -/
def inReg (W : P1.Opens) (r : FuncField) : Prop :=
  ∀ hW : genPt ∈ W, r ∈ Set.range (P1.presheaf.germ W genPt hW).hom

lemma inReg_zero (W : P1.Opens) : inReg W 0 := fun _ => ⟨0, map_zero _⟩
lemma inReg_one (W : P1.Opens) : inReg W 1 := fun _ => ⟨1, map_one _⟩

lemma inReg_add {W : P1.Opens} {a b : FuncField} (ha : inReg W a) (hb : inReg W b) :
    inReg W (a + b) := fun hW => by
  obtain ⟨sa, rfl⟩ := ha hW; obtain ⟨sb, rfl⟩ := hb hW
  exact ⟨sa + sb, map_add _ sa sb⟩

lemma inReg_neg {W : P1.Opens} {a : FuncField} (ha : inReg W a) : inReg W (-a) := fun hW => by
  obtain ⟨sa, rfl⟩ := ha hW; exact ⟨-sa, map_neg _ sa⟩

lemma inReg_sub {W : P1.Opens} {a b : FuncField} (ha : inReg W a) (hb : inReg W b) :
    inReg W (a - b) := fun hW => by
  obtain ⟨sa, rfl⟩ := ha hW; obtain ⟨sb, rfl⟩ := hb hW
  exact ⟨sa - sb, map_sub _ sa sb⟩

lemma inReg_mul {W : P1.Opens} {a b : FuncField} (ha : inReg W a) (hb : inReg W b) :
    inReg W (a * b) := fun hW => by
  obtain ⟨sa, rfl⟩ := ha hW; obtain ⟨sb, rfl⟩ := hb hW
  exact ⟨sa * sb, map_mul _ sa sb⟩

lemma inReg_mono {W₁ W₂ : P1.Opens} (hle : W₁ ≤ W₂) {r : FuncField} (hr : inReg W₂ r) :
    inReg W₁ r := fun h₁ => by
  obtain ⟨s, rfl⟩ := hr (hle h₁)
  exact ⟨P1.presheaf.map (homOfLE hle).op s, P1.presheaf.germ_res_apply (homOfLE hle) genPt h₁ s⟩

lemma inReg_germ (W : P1.Opens) (s : ↥Γ(P1, W)) (hW : genPt ∈ W) :
    inReg W (P1.presheaf.germ W genPt hW s) := fun _ => ⟨s, rfl⟩

lemma inReg_tK : inReg (chartOpen 0) tK := fun _ => ⟨polyToChart 0 Polynomial.X, rfl⟩

lemma inReg_tK_inv : inReg (chartOpen 1) tK⁻¹ := fun _ =>
  ⟨polyToChart 1 Polynomial.X, polyToK_one_X⟩

lemma inReg_tK_zpow (d : ℤ) : inReg (chartOpen 0 ⊓ chartOpen 1) (tK ^ d) := by
  have ht : inReg (chartOpen 0 ⊓ chartOpen 1) tK := inReg_mono inf_le_left inReg_tK
  have hti : inReg (chartOpen 0 ⊓ chartOpen 1) tK⁻¹ := inReg_mono inf_le_right inReg_tK_inv
  have hnpow : ∀ {a : FuncField}, inReg (chartOpen 0 ⊓ chartOpen 1) a →
      ∀ n : ℕ, inReg (chartOpen 0 ⊓ chartOpen 1) (a ^ n) := fun ha n => by
    induction n with
    | zero => simpa using inReg_one _
    | succ n ih => rw [pow_succ]; exact inReg_mul ih ha
  cases d with
  | ofNat n => simpa using hnpow ht n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact hnpow hti (n + 1)

lemma subsingleton_of_not_genPt {W : P1.Opens} (hW : genPt ∉ W) : Subsingleton ↥Γ(P1, W) := by
  have hbot : W = ⊥ := by
    ext z; simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    exact fun hz => hW (genPt_mem_of_nonempty ⟨z, hz⟩)
  subst hbot
  exact ⟨fun a b => TopCat.Presheaf.section_ext P1.sheaf ⊥ a b fun _ hz => False.elim hz⟩

lemma inReg_iSup {ι : Type} (U : ι → P1.Opens) (r : FuncField)
    (h : ∀ α, inReg (U α) r) : inReg (⨆ α, U α) r := fun hsup => by
  classical
  let s : ∀ α, ↥Γ(P1, U α) := fun α =>
    if hα : genPt ∈ U α then (h α hα).choose else 0
  have hs_germ : ∀ α (hα : genPt ∈ U α), P1.presheaf.germ (U α) genPt hα (s α) = r :=
    fun α hα => by simp only [s, dif_pos hα]; exact (h α hα).choose_spec
  have hcompat : ∀ α β,
      P1.presheaf.map (homOfLE (inf_le_left : U α ⊓ U β ≤ U α)).op (s α) =
        P1.presheaf.map (homOfLE (inf_le_right : U α ⊓ U β ≤ U β)).op (s β) := fun α β => by
    by_cases hαβ : genPt ∈ U α ⊓ U β
    · apply germ_genPt_injective (U α ⊓ U β) hαβ
      rw [P1.presheaf.germ_res_apply, P1.presheaf.germ_res_apply,
          hs_germ α hαβ.1, hs_germ β hαβ.2]
    · exact (subsingleton_of_not_genPt hαβ).elim _ _
  obtain ⟨t, ht, _⟩ := P1.sheaf.existsUnique_gluing U s (fun α β => hcompat α β)
  refine ⟨t, ?_⟩
  obtain ⟨α₀, hα₀⟩ := Opens.mem_iSup.mp hsup
  have ht0 : P1.presheaf.map (homOfLE (le_iSup U α₀)).op t = s α₀ := ht α₀
  rw [← P1.presheaf.germ_res_apply (homOfLE (le_iSup U α₀)) genPt hα₀ t, ht0, hs_germ α₀ hα₀]

/-- Predicate cutting out `Γ(𝒪(d), W)` inside `(genPt ∈ W) → K`. -/
def isLineSec (d : ℤ) (W : P1.Opens) (f : PLift (genPt ∈ W) → FuncField) : Prop :=
  (∀ h : genPt ∈ W, inReg (W ⊓ chartOpen 0) (f ⟨h⟩)) ∧
    (∀ h : genPt ∈ W, inReg (W ⊓ chartOpen 1) (tK ^ (-d) * f ⟨h⟩))

lemma isLineSec_zero (d : ℤ) (W : P1.Opens) : isLineSec d W (fun _ => 0) :=
  ⟨fun _ => inReg_zero _, fun _ => by rw [mul_zero]; exact inReg_zero _⟩

lemma isLineSec_add (d : ℤ) (W : P1.Opens) {f g : PLift (genPt ∈ W) → FuncField}
    (hf : isLineSec d W f) (hg : isLineSec d W g) :
    isLineSec d W (fun h => f h + g h) :=
  ⟨fun h => inReg_add (hf.1 h) (hg.1 h),
   fun h => by rw [mul_add]; exact inReg_add (hf.2 h) (hg.2 h)⟩

lemma isLineSec_neg (d : ℤ) (W : P1.Opens) {f : PLift (genPt ∈ W) → FuncField}
    (hf : isLineSec d W f) : isLineSec d W (fun h => -f h) :=
  ⟨fun h => inReg_neg (hf.1 h), fun h => by rw [mul_neg]; exact inReg_neg (hf.2 h)⟩

lemma isLineSec_smul (d : ℤ) (W : P1.Opens) (r : ↥Γ(P1, W)) {f : PLift (genPt ∈ W) → FuncField}
    (hf : isLineSec d W f) :
    isLineSec d W (fun h => P1.presheaf.germ W genPt h.down r * f h) :=
  ⟨fun h => inReg_mul (inReg_mono inf_le_left (inReg_germ W r h)) (hf.1 h),
   fun h => by
     rw [mul_left_comm]
     exact inReg_mul (inReg_mono inf_le_left (inReg_germ W r h)) (hf.2 h)⟩

lemma isLineSec_res (d : ℤ) {W₁ W₂ : P1.Opens} (hle : W₂ ≤ W₁)
    {f : PLift (genPt ∈ W₁) → FuncField}
    (hf : isLineSec d W₁ f) : isLineSec d W₂ (fun h => f ⟨hle h.down⟩) :=
  ⟨fun h => inReg_mono (inf_le_inf_right _ hle) (hf.1 (hle h)),
   fun h => inReg_mono (inf_le_inf_right _ hle) (hf.2 (hle h))⟩

/-- Subgroup of `PLift (genPt ∈ W) → K` forming `Γ(𝒪(d), W)`. -/
def lineAddSubgroup (d : ℤ) (W : P1.Opens) : AddSubgroup (PLift (genPt ∈ W) → FuncField) where
  carrier := { f | isLineSec d W f }
  zero_mem' := isLineSec_zero d W
  add_mem' := isLineSec_add d W
  neg_mem' := isLineSec_neg d W

/-- Abelian presheaf of `𝒪(d)` on `ℙ¹_ℂ`. -/
def lineAb (d : ℤ) : TopCat.Presheaf Ab P1.toTopCat where
  obj U := AddCommGrpCat.of ↥(lineAddSubgroup d U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun := fun f => ⟨fun h => f.1 ⟨i.unop.le h.down⟩, isLineSec_res d i.unop.le f.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev lineAbMod (d : ℤ) (U : (Opens P1)ᵒᵖ) :
    Module ↥(P1.ringCatSheaf.obj.obj U) ↥((lineAb d).obj U) where
  smul r f := ⟨fun h => P1.presheaf.germ U.unop genPt h.down r *
      (f : ↥(lineAddSubgroup d U.unop)).1 h,
    isLineSec_smul d U.unop r (f : ↥(lineAddSubgroup d U.unop)).2⟩
  one_smul _ := Subtype.ext (funext fun h => by
    change (P1.presheaf.germ U.unop genPt h.down).hom 1 * _ = _; rw [map_one, one_mul])
  mul_smul r s f := Subtype.ext (funext fun h =>
    (congrArg (· * (f : ↥(lineAddSubgroup d U.unop)).1 h)
      (map_mul (P1.presheaf.germ U.unop genPt h.down).hom r s)).trans (mul_assoc _ _ _))
  smul_zero _ := Subtype.ext (funext fun _ => mul_zero _)
  smul_add _ _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  add_smul r s f := Subtype.ext (funext fun h =>
    (congrArg (· * (f : ↥(lineAddSubgroup d U.unop)).1 h)
      (map_add (P1.presheaf.germ U.unop genPt h.down).hom r s)).trans (add_mul _ _ _))
  zero_smul _ := Subtype.ext (funext fun h => by
    change (P1.presheaf.germ U.unop genPt h.down).hom 0 * _ = 0; rw [map_zero, zero_mul])

/-- The Serre twisting sheaf `𝒪_{ℙ¹_ℂ}(d)` for `d : ℤ`. -/
def lineMod (d : ℤ) : P1.Modules where
  val :=
    letI (U : (Opens P1)ᵒᵖ) := lineAbMod d U
    PresheafOfModules.ofPresheaf (R := P1.ringCatSheaf.obj) (lineAb d)
      fun {U V} i r f => Subtype.ext (funext fun h =>
        (congrArg (· * (f : ↥(lineAddSubgroup d U.unop)).1 ⟨i.unop.le h.down⟩)
          (P1.presheaf.germ_res_apply i.unop genPt h.down r)).symm)
  isSheaf := isSheaf_of_gluing P1 (lineAb d) fun U s hs => by
    let fn : PLift (genPt ∈ ⨆ α, U α) → FuncField := fun h =>
      (s (Opens.mem_iSup.mp h.down).choose : ↥(lineAddSubgroup d _)).1
        ⟨(Opens.mem_iSup.mp h.down).choose_spec⟩
    have hfn_eq : ∀ α (hα : genPt ∈ U α),
        fn ⟨Opens.mem_iSup.mpr ⟨α, hα⟩⟩ = (s α : ↥(lineAddSubgroup d _)).1 ⟨hα⟩ := fun α hα => by
      have h' : genPt ∈ ⨆ β, U β := Opens.mem_iSup.mpr ⟨α, hα⟩
      exact (congrFun (congrArg Subtype.val (hs α (Opens.mem_iSup.mp h').choose))
        ⟨hα, (Opens.mem_iSup.mp h').choose_spec⟩).symm
    have hmem : isLineSec d (⨆ α, U α) fn := by
      have heq : ∀ i : Fin 2, (⨆ α, U α) ⊓ chartOpen i = ⨆ α, (U α ⊓ chartOpen i) := fun i =>
        le_antisymm (fun z ⟨hz, hi⟩ => let ⟨α, hα⟩ := Opens.mem_iSup.mp hz;
            Opens.mem_iSup.mpr ⟨α, hα, hi⟩)
          (iSup_le fun α => inf_le_inf_right _ (le_iSup U α))
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [heq 0]; refine inReg_iSup _ (fn ⟨h⟩) fun α hα => ?_
        rw [show fn ⟨h⟩ = fn ⟨Opens.mem_iSup.mpr ⟨α, hα.1⟩⟩ from rfl, hfn_eq α hα.1]
        exact (s α : ↥(lineAddSubgroup d _)).2.1 hα.1 hα
      · rw [heq 1]; refine inReg_iSup _ (tK ^ (-d) * fn ⟨h⟩) fun α hα => ?_
        rw [show fn ⟨h⟩ = fn ⟨Opens.mem_iSup.mpr ⟨α, hα.1⟩⟩ from rfl, hfn_eq α hα.1]
        exact (s α : ↥(lineAddSubgroup d _)).2.2 hα.1 hα
    refine ⟨(⟨fn, hmem⟩ : ↥(lineAddSubgroup d (⨆ α, U α))), ?_, ?_⟩
    · intro α; apply Subtype.ext; funext hα; exact hfn_eq α hα.down
    · intro m hm; apply Subtype.ext; funext h
      exact congrFun (congrArg Subtype.val (hm (Opens.mem_iSup.mp h.down).choose))
        ⟨(Opens.mem_iSup.mp h.down).choose_spec⟩

/-- Canonical isomorphism `𝒪_{ℙ¹_ℂ} ≅ lineMod 0`. -/
def unitIsoLineZero :
    (SheafOfModules.unit P1.ringCatSheaf : P1.Modules) ≅ (lineMod 0 : P1.Modules) := by
  let U0 : P1.Modules := SheafOfModules.unit P1.ringCatSheaf
  let L0 : P1.Modules := lineMod 0
  let hom : (SheafOfModules.unit P1.ringCatSheaf : P1.Modules) ⟶ lineMod 0 :=
    { val := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom
            { toFun := fun (r : ↥(P1.ringCatSheaf.obj.obj U)) =>
                (⟨fun h => P1.presheaf.germ U.unop genPt h.down r,
                  ⟨fun h => inReg_mono inf_le_left (inReg_germ U.unop r h),
                   fun h => by
                     simp only [neg_zero, zpow_zero, one_mul]
                     exact inReg_mono inf_le_left (inReg_germ U.unop r h)⟩⟩ :
                  ↥(lineAddSubgroup 0 U.unop))
              map_zero' := Subtype.ext (funext fun _ => map_zero _)
              map_add' := fun a b => Subtype.ext (funext fun _ => map_add _ a b) }
          naturality := fun {U V} i => by
            apply AddCommGrpCat.ext; intro r; apply Subtype.ext; funext h
            exact P1.presheaf.germ_res_apply i.unop genPt h.down r }
        fun U (r s : ↥(P1.ringCatSheaf.obj.obj U)) => Subtype.ext (funext fun h =>
          map_mul (P1.presheaf.germ U.unop genPt h.down).hom r s) }
  have hbij : ∀ U : (Opens P1)ᵒᵖ, Function.Bijective (hom.val.app U).hom := fun U => by
    refine ⟨fun a b hab => ?_, fun f => ?_⟩
    · by_cases h : genPt ∈ U.unop
      · exact germ_genPt_injective U.unop h (congrFun (congrArg Subtype.val hab) ⟨h⟩)
      · exact (subsingleton_of_not_genPt h).elim a b
    · have hf := (f : ↥(lineAddSubgroup 0 U.unop)).2
      by_cases h : genPt ∈ U.unop
      · have hsup : (U.unop ⊓ chartOpen 0) ⊔ (U.unop ⊓ chartOpen 1) = U.unop := by
          rw [← inf_sup_left, chartOpen_sup, inf_top_eq]
        have hreg : inReg U.unop ((f : ↥(lineAddSubgroup 0 U.unop)).1 ⟨h⟩) := by
          let cov : Fin 2 → P1.Opens := fun i => U.unop ⊓ chartOpen i
          have hcov : ⨆ i : Fin 2, cov i = U.unop := by
            refine le_antisymm (iSup_le fun i => inf_le_left) ?_
            rw [← hsup]; exact sup_le (le_iSup cov 0) (le_iSup cov 1)
          intro hU
          have hsup' : inReg (⨆ i : Fin 2, cov i) ((f : ↥(lineAddSubgroup 0 U.unop)).1 ⟨h⟩) := by
            refine inReg_iSup cov _ fun i => ?_
            fin_cases i
            · exact hf.1 h
            · simpa using hf.2 h
          rw [hcov] at hsup'
          exact hsup' hU
        obtain ⟨r, hr⟩ := hreg h
        exact ⟨r, Subtype.ext (funext fun _ => hr)⟩
      · exact ⟨0, Subtype.ext (funext fun h' => absurd h'.down h)⟩
  have : ∀ U : (Opens P1)ᵒᵖ, IsIso (hom.val.app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective (hom.val.app U)).mpr (hbij U)
  have : IsIso hom.val := by
    have : ∀ U, IsIso ((PresheafOfModules.toPresheaf P1.ringCatSheaf.obj).map hom.val |>.app U) :=
      fun U => (ConcreteCategory.isIso_iff_bijective _).mpr (hbij U)
    have : IsIso ((PresheafOfModules.toPresheaf P1.ringCatSheaf.obj).map hom.val) :=
      NatIso.isIso_of_isIso_app _
    exact isIso_of_reflects_iso hom.val (PresheafOfModules.toPresheaf P1.ringCatSheaf.obj)
  have : IsIso ((SheafOfModules.forget P1.ringCatSheaf).map hom) := ‹IsIso hom.val›
  have hiso : @IsIso P1.Modules _ U0 L0 hom :=
    isIso_of_reflects_iso (F := SheafOfModules.forget P1.ringCatSheaf) hom
  exact @asIso P1.Modules _ U0 L0 hom hiso

/-- Trivialization `(unit).over (chartOpen i) ≅ (lineMod d).over (chartOpen i)` for all `d : ℤ`. -/
def lineOverIso (d : ℤ) (i : Fin 2) :
    SheafOfModules.unit (P1.ringCatSheaf.over (chartOpen i)) ≅
      (lineMod d).over (chartOpen i) := by
  let factor : FuncField := if i = 0 then 1 else tK ^ d
  have hfac_ne : factor ≠ 0 := by
    dsimp [factor]; split_ifs
    · exact one_ne_zero
    · exact zpow_ne_zero d tK_ne_zero
  have hsec : ∀ (W : P1.Opens) (hle : W ≤ chartOpen i) (r : ↥Γ(P1, W)),
      isLineSec d W (fun h => factor * P1.presheaf.germ W genPt h.down r) := fun W hle r => by
    fin_cases i
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · change inReg _ ((if (0 : Fin 2) = 0 then 1 else tK ^ d) * _)
        rw [if_pos rfl, one_mul]; exact inReg_mono inf_le_left (inReg_germ W r h)
      · change inReg _ (tK ^ (-d) * ((if (0 : Fin 2) = 0 then 1 else tK ^ d) * _))
        rw [if_pos rfl, one_mul]
        have hsub : W ⊓ chartOpen 1 ≤ chartOpen 0 ⊓ chartOpen 1 := inf_le_inf_right _ hle
        exact inReg_mul (inReg_mono hsub (inReg_tK_zpow (-d)))
          (inReg_mono inf_le_left (inReg_germ W r h))
    · have hf1 : factor = tK ^ d := if_neg one_ne_zero
      rw [hf1]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hsub : W ⊓ chartOpen 0 ≤ chartOpen 0 ⊓ chartOpen 1 :=
          fun z hz => ⟨hz.2, hle hz.1⟩
        exact inReg_mul (inReg_mono hsub (inReg_tK_zpow d))
          (inReg_mono inf_le_left (inReg_germ W r h))
      · rw [← mul_assoc, ← zpow_add₀ tK_ne_zero, neg_add_cancel, zpow_zero, one_mul]
        exact inReg_mono inf_le_left (inReg_germ W r h)
  let R' := P1.ringCatSheaf.over (chartOpen i)
  let hom : SheafOfModules.unit R' ⟶ (lineMod d).over (chartOpen i) :=
    { val := PresheafOfModules.homMk
        { app := fun V => AddCommGrpCat.ofHom
            { toFun := fun (r : ↥(R'.obj.obj V)) =>
                (⟨fun h => factor * P1.presheaf.germ V.unop.left genPt h.down r,
                  hsec V.unop.left V.unop.hom.le r⟩ :
                  ↥(lineAddSubgroup d V.unop.left))
              map_zero' := Subtype.ext (funext fun h => by
                change factor * (P1.presheaf.germ V.unop.left genPt h.down).hom 0 = 0
                rw [map_zero, mul_zero])
              map_add' := fun (a b : ↥(R'.obj.obj V)) => Subtype.ext (funext fun h => by
                let a' : ↥Γ(P1, V.unop.left) := a
                let b' : ↥Γ(P1, V.unop.left) := b
                exact (congrArg (factor * ·)
                  (map_add (P1.presheaf.germ V.unop.left genPt h.down).hom a' b')).trans
                  (mul_add _ _ _)) }
          naturality := fun {V₁ V₂} j => by
            apply AddCommGrpCat.ext; intro r
            let r' : ↥Γ(P1, V₁.unop.left) := r
            apply Subtype.ext; funext h
            exact congrArg (factor * ·)
              (P1.presheaf.germ_res_apply j.unop.left genPt h.down r') }
        fun V (r s : ↥(R'.obj.obj V)) => Subtype.ext (funext fun h => by
          let r' : ↥Γ(P1, V.unop.left) := r
          let s' : ↥Γ(P1, V.unop.left) := s
          change factor * (P1.presheaf.germ V.unop.left genPt h.down).hom (r' * s') =
            (P1.presheaf.germ V.unop.left genPt h.down).hom r' *
              (factor * (P1.presheaf.germ V.unop.left genPt h.down).hom s')
          rw [map_mul]; ring) }
  have hbij : ∀ V, Function.Bijective (hom.val.app V).hom := fun V => by
    have hle : V.unop.left ≤ chartOpen i := V.unop.hom.le
    refine ⟨fun a b hab => ?_, fun f => ?_⟩
    · by_cases h : genPt ∈ V.unop.left
      · have heq := congrFun (congrArg Subtype.val hab) ⟨h⟩
        exact germ_genPt_injective V.unop.left h (mul_left_cancel₀ hfac_ne heq)
      · exact (subsingleton_of_not_genPt h).elim a b
    · have hf := (f : ↥(lineAddSubgroup d V.unop.left)).2
      by_cases h : genPt ∈ V.unop.left
      · fin_cases i
        · have heq : V.unop.left ⊓ chartOpen 0 = V.unop.left := inf_eq_left.mpr hle
          have hreg : inReg (V.unop.left ⊓ chartOpen 0)
              ((f : ↥(lineAddSubgroup d V.unop.left)).1 ⟨h⟩) := hf.1 h
          rw [heq] at hreg
          obtain ⟨r, hr⟩ := hreg h
          refine ⟨r, Subtype.ext (funext fun _ => ?_)⟩
          change (if (0 : Fin 2) = 0 then 1 else tK ^ d) * _ = _
          rw [if_pos rfl, one_mul, hr]
        · have heq : V.unop.left ⊓ chartOpen 1 = V.unop.left := inf_eq_left.mpr hle
          have hreg : inReg (V.unop.left ⊓ chartOpen 1)
              (tK ^ (-d) * (f : ↥(lineAddSubgroup d V.unop.left)).1 ⟨h⟩) := hf.2 h
          rw [heq] at hreg
          obtain ⟨r, hr⟩ := hreg h
          refine ⟨r, Subtype.ext (funext fun _ => ?_)⟩
          change (if (1 : Fin 2) = 0 then 1 else tK ^ d) * _ = _
          rw [if_neg one_ne_zero, hr, ← mul_assoc, ← zpow_add₀ tK_ne_zero,
              add_neg_cancel, zpow_zero, one_mul]
      · exact ⟨0, Subtype.ext (funext fun h' => absurd h'.down h)⟩
  have : ∀ V, IsIso (((PresheafOfModules.toPresheaf R'.obj).map hom.val).app V) :=
    fun V => (ConcreteCategory.isIso_iff_bijective _).mpr (hbij V)
  have : IsIso ((PresheafOfModules.toPresheaf R'.obj).map hom.val) :=
    NatIso.isIso_of_isIso_app _
  have : IsIso hom.val :=
    isIso_of_reflects_iso hom.val (PresheafOfModules.toPresheaf R'.obj)
  have : IsIso ((SheafOfModules.forget R').map hom) := ‹IsIso hom.val›
  have : IsIso hom := isIso_of_reflects_iso hom (SheafOfModules.forget R')
  exact asIso hom

lemma p1_coversTop : (Opens.grothendieckTopology P1).CoversTop chartOpen := by
  intro W
  have hle : W ≤ ⨆ i : Fin 2, W ⊓ chartOpen i := fun z hz =>
    Opens.mem_iSup.mpr ((mem_chartOpen_or z).elim
      (fun h0 => ⟨0, hz, h0⟩) (fun h1 => ⟨1, hz, h1⟩))
  intro z hz
  rcases mem_chartOpen_or z with h0 | h1
  · exact ⟨W ⊓ chartOpen 0, homOfLE inf_le_left,
      ⟨0, ⟨homOfLE inf_le_right⟩⟩, hz, h0⟩
  · exact ⟨W ⊓ chartOpen 1, homOfLE inf_le_left,
      ⟨1, ⟨homOfLE inf_le_right⟩⟩, hz, h1⟩

/-- Every finite family of local free isomorphisms yields `IsLocallyFree` and `IsFiniteType`. -/
lemma isLocallyFree_and_finiteType_of_overIso (M : P1.Modules) (I : Type) [Finite I]
    (e : ∀ i : Fin 2, SheafOfModules.free (R := P1.ringCatSheaf.over (chartOpen i)) I ≅
      M.over (chartOpen i)) :
    SheafOfModules.IsLocallyFree.{0, 0} M ∧ SheafOfModules.IsFiniteType.{0, 0} M := by
  let gen (i : Fin 2) : (M.over (chartOpen i)).GeneratingSections :=
    (SheafOfModules.free.generatingSections
      (R := P1.ringCatSheaf.over (chartOpen i)) I).ofEpi (e i).hom
  let q : SheafOfModules.LocalGeneratorsData.{0} M :=
    { I := Fin 2
      X := chartOpen
      coversTop := p1_coversTop
      generators := gen }
  have hfree : q.IsLocallyFreeData :=
    { isIso := fun i => by
        change IsIso ((gen i).π)
        have h1 : (gen i).π =
            (SheafOfModules.free.generatingSections
              (R := P1.ringCatSheaf.over (chartOpen i)) I).π ≫ (e i).hom :=
          SheafOfModules.GeneratingSections.ofEpi_π _ (e i).hom
        have hpi : (SheafOfModules.free.generatingSections
            (R := P1.ringCatSheaf.over (chartOpen i)) I).π =
            𝟙 (SheafOfModules.free (R := P1.ringCatSheaf.over (chartOpen i)) I) :=
          ((SheafOfModules.free (R := P1.ringCatSheaf.over (chartOpen i)) I).freeHomEquiv).injective
            (Equiv.apply_symm_apply _ _)
        have h2 : (gen i).π = (e i).hom :=
          h1.trans ((congrArg (· ≫ (e i).hom) hpi).trans (Category.id_comp (e i).hom))
        rw [h2]
        exact inferInstanceAs (IsIso (e i).hom) }
  have hfin : q.IsFiniteType :=
    { isFiniteType := fun i => { finite := ‹Finite I› } }
  exact ⟨⟨q, hfree⟩, ⟨q, hfin⟩⟩

/-- Canonical isomorphism `free PUnit ≅ unit`. -/
def freePUnitIsoUnit {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{0}) [HasWeakSheafify J AddCommGrpCat.{0}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{0}] :
    SheafOfModules.free (R := R) PUnit.{1} ≅ SheafOfModules.unit R :=
  let s : PUnit.{1} → (SheafOfModules.unit R).sections :=
    fun _ => SheafOfModules.unitHomEquiv (SheafOfModules.unit R) (𝟙 _)
  have hι : SheafOfModules.ιFree (R := R) PUnit.unit ≫
      (SheafOfModules.unit R).freeHomEquiv.symm s = 𝟙 (SheafOfModules.unit R) := by
    apply (SheafOfModules.unitHomEquiv (SheafOfModules.unit R)).injective
    exact congrFun ((SheafOfModules.unit R).freeHomEquiv.apply_symm_apply s) PUnit.unit
  { hom := (SheafOfModules.unit R).freeHomEquiv.symm s
    inv := SheafOfModules.ιFree PUnit.unit
    hom_inv_id := (SheafOfModules.isColimitFreeCofan (R := R) PUnit.{1}).hom_ext fun ⟨⟨⟩⟩ => by
      change (SheafOfModules.ιFree PUnit.unit ≫ (SheafOfModules.unit R).freeHomEquiv.symm s) ≫
          SheafOfModules.ιFree PUnit.unit = 𝟙 _ ≫ SheafOfModules.ιFree PUnit.unit
      rw [hι]
    inv_hom_id := hι }

lemma lineMod_locallyFree_finite (d : ℤ) :
    SheafOfModules.IsLocallyFree.{0, 0} (lineMod d) ∧
      SheafOfModules.IsFiniteType.{0, 0} (lineMod d) :=
  isLocallyFree_and_finiteType_of_overIso (lineMod d) PUnit.{1} fun i =>
    freePUnitIsoUnit _ ≪≫ lineOverIso d i

abbrev p1Line (d : ℤ) : P1.Modules := lineMod d

lemma biprod_lineMod_locallyFree_finite (d₁ d₂ : ℤ) :
    SheafOfModules.IsLocallyFree.{0, 0} (p1Line d₁ ⊞ p1Line d₂ : P1.Modules) ∧
      SheafOfModules.IsFiniteType.{0, 0} (p1Line d₁ ⊞ p1Line d₂ : P1.Modules) :=
  isLocallyFree_and_finiteType_of_overIso (p1Line d₁ ⊞ p1Line d₂ : P1.Modules)
    (PUnit.{1} ⊕ PUnit.{1}) fun i => by
      let R' := P1.ringCatSheaf.over (chartOpen i)
      let M₁ : P1.Modules := p1Line d₁
      let M₂ : P1.Modules := p1Line d₂
      let e1 : SheafOfModules.free (R := R') PUnit.{1} ≅ M₁.over (chartOpen i) :=
        freePUnitIsoUnit R' ≪≫ lineOverIso d₁ i
      let e2 : SheafOfModules.free (R := R') PUnit.{1} ≅ M₂.over (chartOpen i) :=
        freePUnitIsoUnit R' ≪≫ lineOverIso d₂ i
      let F : P1.Modules ⥤ SheafOfModules.{0} R' :=
        SheafOfModules.overFunctor.{0} P1.ringCatSheaf (chartOpen i)
      let N₁ : SheafOfModules.{0} R' := F.obj M₁
      let N₂ : SheafOfModules.{0} R' := F.obj M₂
      let inlM : M₁ ⟶ M₁ ⊞ M₂ := biprod.inl
      let inrM : M₂ ⟶ M₁ ⊞ M₂ := biprod.inr
      let fstM : M₁ ⊞ M₂ ⟶ M₁ := biprod.fst
      let sndM : M₁ ⊞ M₂ ⟶ M₂ := biprod.snd
      let ebip : N₁ ⊞ N₂ ≅ F.obj (M₁ ⊞ M₂) :=
        { hom := biprod.desc (F.map inlM) (F.map inrM)
          inv := biprod.lift (F.map fstM) (F.map sndM)
          hom_inv_id := by
            have h00 : F.map inlM ≫ F.map fstM = 𝟙 N₁ :=
              (F.map_comp inlM fstM).symm.trans
                ((congrArg F.map (biprod.inl_fst : inlM ≫ fstM = 𝟙 M₁)).trans (F.map_id M₁))
            have h01 : F.map inlM ≫ F.map sndM = 0 :=
              (F.map_comp inlM sndM).symm.trans
                ((congrArg F.map (biprod.inl_snd : inlM ≫ sndM = 0)).trans (by
                  apply SheafOfModules.hom_ext
                  exact PresheafOfModules.hom_ext fun _ =>
                    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
            have h10 : F.map inrM ≫ F.map fstM = 0 :=
              (F.map_comp inrM fstM).symm.trans
                ((congrArg F.map (biprod.inr_fst : inrM ≫ fstM = 0)).trans (by
                  apply SheafOfModules.hom_ext
                  exact PresheafOfModules.hom_ext fun _ =>
                    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
            have h11 : F.map inrM ≫ F.map sndM = 𝟙 N₂ :=
              (F.map_comp inrM sndM).symm.trans
                ((congrArg F.map (biprod.inr_snd : inrM ≫ sndM = 𝟙 M₂)).trans (F.map_id M₂))
            apply biprod.hom_ext' <;> apply biprod.hom_ext
            · simpa using h00
            · simpa using h01
            · simpa using h10
            · simpa using h11
          inv_hom_id := by
            refine biprod.lift_desc.trans ?_
            rw [← F.map_comp fstM inlM, ← F.map_comp sndM inrM]
            apply SheafOfModules.hom_ext
            refine PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
            exact congrArg (fun φ : M₁ ⊞ M₂ ⟶ M₁ ⊞ M₂ =>
              (φ.val.app (op V.unop.left)).hom x) (biprod.total (X := M₁) (Y := M₂)) }
      let c : BinaryCofan (SheafOfModules.free (R := R') PUnit.{1})
          (SheafOfModules.free (R := R') PUnit.{1}) :=
        BinaryCofan.mk (SheafOfModules.freeMap Sum.inl) (SheafOfModules.freeMap Sum.inr)
      let FP : SheafOfModules.{0} R' := SheafOfModules.free (R := R') PUnit.{1}
      let esum : SheafOfModules.free (R := R') (PUnit.{1} ⊕ PUnit.{1}) ≅ FP ⊞ FP :=
        { hom := (FP ⊞ FP).freeHomEquiv.symm
              (Sum.elim (fun u => SheafOfModules.unitHomEquiv _
                  (SheafOfModules.ιFree u ≫ biprod.inl))
                (fun u => SheafOfModules.unitHomEquiv _
                  (SheafOfModules.ιFree u ≫ biprod.inr)))
          inv := biprod.desc (SheafOfModules.freeMap Sum.inl) (SheafOfModules.freeMap Sum.inr)
          hom_inv_id := by
            let B : SheafOfModules.{0} R' := FP ⊞ FP
            let sec : PUnit.{1} ⊕ PUnit.{1} → B.sections :=
              Sum.elim
                (fun u => SheafOfModules.unitHomEquiv B (SheafOfModules.ιFree u ≫ biprod.inl))
                (fun u => SheafOfModules.unitHomEquiv B (SheafOfModules.ιFree u ≫ biprod.inr))
            refine (SheafOfModules.isColimitFreeCofan (R := R')
              (PUnit.{1} ⊕ PUnit.{1})).hom_ext fun ⟨s⟩ => ?_
            rcases s with u | u
            · have h : SheafOfModules.ιFree (Sum.inl u) ≫ B.freeHomEquiv.symm sec =
                  SheafOfModules.ιFree u ≫ biprod.inl :=
                (SheafOfModules.unitHomEquiv B).injective
                  (congrFun (B.freeHomEquiv.apply_symm_apply sec) (Sum.inl u))
              change (SheafOfModules.ιFree (Sum.inl u) ≫ B.freeHomEquiv.symm sec) ≫ _ =
                𝟙 _ ≫ SheafOfModules.ιFree (Sum.inl u)
              rw [h, Category.assoc, biprod.inl_desc, SheafOfModules.ιFree_freeMap,
                  Category.id_comp]
            · have h : SheafOfModules.ιFree (Sum.inr u) ≫ B.freeHomEquiv.symm sec =
                  SheafOfModules.ιFree u ≫ biprod.inr :=
                (SheafOfModules.unitHomEquiv B).injective
                  (congrFun (B.freeHomEquiv.apply_symm_apply sec) (Sum.inr u))
              change (SheafOfModules.ιFree (Sum.inr u) ≫ B.freeHomEquiv.symm sec) ≫ _ =
                𝟙 _ ≫ SheafOfModules.ιFree (Sum.inr u)
              rw [h, Category.assoc, biprod.inr_desc, SheafOfModules.ιFree_freeMap,
                  Category.id_comp]
          inv_hom_id := by
            let B : SheafOfModules.{0} R' := FP ⊞ FP
            let sec : PUnit.{1} ⊕ PUnit.{1} → B.sections :=
              Sum.elim
                (fun u => SheafOfModules.unitHomEquiv B (SheafOfModules.ιFree u ≫ biprod.inl))
                (fun u => SheafOfModules.unitHomEquiv B (SheafOfModules.ιFree u ≫ biprod.inr))
            apply biprod.hom_ext'
            · refine (SheafOfModules.isColimitFreeCofan (R := R') PUnit.{1}).hom_ext fun ⟨u⟩ => ?_
              have h : SheafOfModules.ιFree (Sum.inl u) ≫ B.freeHomEquiv.symm sec =
                  SheafOfModules.ιFree u ≫ biprod.inl :=
                (SheafOfModules.unitHomEquiv B).injective
                  (congrFun (B.freeHomEquiv.apply_symm_apply sec) (Sum.inl u))
              change SheafOfModules.ιFree u ≫ (biprod.inl ≫ biprod.desc _ _) ≫
                  B.freeHomEquiv.symm sec = SheafOfModules.ιFree u ≫ biprod.inl ≫ 𝟙 B
              rw [biprod.inl_desc, ← Category.assoc, SheafOfModules.ιFree_freeMap, h,
                  Category.comp_id]
            · refine (SheafOfModules.isColimitFreeCofan (R := R') PUnit.{1}).hom_ext fun ⟨u⟩ => ?_
              have h : SheafOfModules.ιFree (Sum.inr u) ≫ B.freeHomEquiv.symm sec =
                  SheafOfModules.ιFree u ≫ biprod.inr :=
                (SheafOfModules.unitHomEquiv B).injective
                  (congrFun (B.freeHomEquiv.apply_symm_apply sec) (Sum.inr u))
              change SheafOfModules.ιFree u ≫ (biprod.inr ≫ biprod.desc _ _) ≫
                  B.freeHomEquiv.symm sec = SheafOfModules.ιFree u ≫ biprod.inr ≫ 𝟙 B
              rw [biprod.inr_desc, ← Category.assoc, SheafOfModules.ιFree_freeMap, h,
                  Category.comp_id] }
      exact esum ≪≫ biprod.mapIso e1 e2 ≪≫ ebip

instance unit_isQuasicoherent :
    SheafOfModules.IsQuasicoherent (SheafOfModules.unit P1.ringCatSheaf : P1.Modules) := by
  have : SheafOfModules.IsLocallyFree.{0, 0}
      (SheafOfModules.unit P1.ringCatSheaf : P1.Modules) :=
    (isLocallyFree_and_finiteType_of_overIso _ PUnit.{1} fun _ =>
      freePUnitIsoUnit _).1
  infer_instance

instance unit_isFiniteType :
    SheafOfModules.IsFiniteType.{0, 0} (SheafOfModules.unit P1.ringCatSheaf : P1.Modules) :=
  (isLocallyFree_and_finiteType_of_overIso _ PUnit.{1} fun _ => freePUnitIsoUnit _).2

/-- Morphism `ι₀ : lineMod (-1) ⟶ lineMod 0` given by `f ↦ f`. -/
def eulerIn₀ : lineMod (-1) ⟶ lineMod 0 where
  val := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun (f : ↥(lineAddSubgroup (-1) U.unop)) =>
            (⟨f.1, ⟨f.2.1, fun h => by
              simp only [neg_zero, zpow_zero, one_mul]
              have h1 : inReg (U.unop ⊓ chartOpen 1) (tK * f.1 ⟨h⟩) := by
                simpa using f.2.2 h
              have heq : f.1 ⟨h⟩ = tK⁻¹ * (tK * f.1 ⟨h⟩) := by
                rw [← mul_assoc, inv_mul_cancel₀ tK_ne_zero, one_mul]
              rw [heq]
              exact inReg_mul (inReg_mono inf_le_right inReg_tK_inv) h1⟩⟩ :
              ↥(lineAddSubgroup 0 U.unop))
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      naturality := fun {_ _} _ => by apply AddCommGrpCat.ext; intro _; rfl }
    fun _ _ _ => rfl

/-- Morphism `ι₁ : lineMod (-1) ⟶ lineMod 0` given by `f ↦ tK * f`. -/
def eulerIn₁ : lineMod (-1) ⟶ lineMod 0 where
  val := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun (f : ↥(lineAddSubgroup (-1) U.unop)) =>
            (⟨fun h => tK * f.1 h,
              ⟨fun h => inReg_mul (inReg_mono inf_le_right inReg_tK) (f.2.1 h),
               fun h => by simpa using f.2.2 h⟩⟩ :
              ↥(lineAddSubgroup 0 U.unop))
          map_zero' := Subtype.ext (funext fun _ => mul_zero tK)
          map_add' := fun a b => Subtype.ext (funext fun h => mul_add tK (a.1 h) (b.1 h)) }
      naturality := fun {_ _} _ => by apply AddCommGrpCat.ext; intro _; rfl }
    fun U r f => Subtype.ext (funext fun h => mul_left_comm tK _ (f.1 h))

/-- Morphism `p₀ : lineMod 0 ⟶ lineMod 1` given by `a ↦ -tK * a`. -/
def eulerOut₀ : lineMod 0 ⟶ lineMod 1 where
  val := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun (a : ↥(lineAddSubgroup 0 U.unop)) =>
            (⟨fun h => -(tK * a.1 h),
              ⟨fun h => inReg_neg (inReg_mul (inReg_mono inf_le_right inReg_tK) (a.2.1 h)),
               fun h => by
                 have heq : tK ^ (-(1 : ℤ)) * -(tK * a.1 ⟨h⟩) = -a.1 ⟨h⟩ := by
                   rw [zpow_neg_one, mul_neg, ← mul_assoc, inv_mul_cancel₀ tK_ne_zero, one_mul]
                 rw [heq]
                 exact inReg_neg (by simpa using a.2.2 h)⟩⟩ :
              ↥(lineAddSubgroup 1 U.unop))
          map_zero' := Subtype.ext (funext fun _ => by
            change -(tK * 0) = 0; rw [mul_zero, neg_zero])
          map_add' := fun a b => Subtype.ext (funext fun h => by
            change -(tK * (a.1 h + b.1 h)) = -(tK * a.1 h) + -(tK * b.1 h); ring) }
      naturality := fun {_ _} _ => by apply AddCommGrpCat.ext; intro _; rfl }
    fun U r a => Subtype.ext (funext fun h => by
      change -(tK * (P1.presheaf.germ U.unop genPt h.down r * a.1 h)) =
        P1.presheaf.germ U.unop genPt h.down r * -(tK * a.1 h); ring)

/-- Morphism `p₁ : lineMod 0 ⟶ lineMod 1` given by `b ↦ b`. -/
def eulerOut₁ : lineMod 0 ⟶ lineMod 1 where
  val := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun (b : ↥(lineAddSubgroup 0 U.unop)) =>
            (⟨b.1, ⟨b.2.1, fun h => by
              rw [zpow_neg_one]
              exact inReg_mul (inReg_mono inf_le_right inReg_tK_inv)
                (by simpa using b.2.2 h)⟩⟩ :
              ↥(lineAddSubgroup 1 U.unop))
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      naturality := fun {_ _} _ => by apply AddCommGrpCat.ext; intro _; rfl }
    fun _ _ _ => rfl

/-- `f₂ : lineMod (-1) ⟶ p1Mod 0 ⊞ p1Mod 0`. -/
abbrev p1Mod (d : ℤ) : P1.Modules := lineMod d
abbrev p1Unit : P1.Modules := SheafOfModules.unit P1.ringCatSheaf

def resD2 : p1Mod (-1) ⟶ p1Mod 0 ⊞ p1Mod 0 :=
  biprod.lift eulerIn₀ eulerIn₁

/-- `e₁ : p1Mod 0 ⊞ p1Mod 0 ⟶ lineMod 1`. -/
def eulerEpi : p1Mod 0 ⊞ p1Mod 0 ⟶ p1Mod 1 :=
  biprod.desc eulerOut₀ eulerOut₁

/-- `f₁ : p1Mod 0 ⊞ p1Mod 0 ⟶ p1Mod 1 ⊞ p1Mod 0`. -/
def resD1 : p1Mod 0 ⊞ p1Mod 0 ⟶ p1Mod 1 ⊞ p1Mod 0 :=
  eulerEpi ≫ biprod.inl

/-- Augmentation `ε : p1Mod 1 ⊞ p1Mod 0 ⟶ unit`. -/
def resAug : p1Mod 1 ⊞ p1Mod 0 ⟶ p1Unit :=
  biprod.snd ≫ unitIsoLineZero.inv

lemma resD2_comp_eulerEpi : resD2 ≫ eulerEpi = 0 := by
  simp only [resD2, eulerEpi, biprod.lift_desc]
  apply SheafOfModules.hom_ext
  refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  apply Subtype.ext; funext h
  change -(tK * (f : ↥(lineAddSubgroup (-1) U.unop)).1 h) +
    tK * (f : ↥(lineAddSubgroup (-1) U.unop)).1 h = 0
  ring

lemma resD2_comp_resD1 : resD2 ≫ resD1 = 0 := by
  rw [resD1, ← Category.assoc, resD2_comp_eulerEpi, zero_comp]

lemma resD1_comp_resAug : resD1 ≫ resAug = 0 := by
  let inl1 : p1Mod 1 ⟶ p1Mod 1 ⊞ p1Mod 0 := biprod.inl
  let snd1 : p1Mod 1 ⊞ p1Mod 0 ⟶ p1Mod 0 := biprod.snd
  let uinv : p1Mod 0 ⟶ p1Unit := unitIsoLineZero.inv
  have h1 : inl1 ≫ snd1 = 0 := biprod.inl_snd
  have h2 : inl1 ≫ (snd1 ≫ uinv) = 0 :=
    (Category.assoc inl1 snd1 uinv).symm.trans ((h1 =≫ uinv).trans zero_comp)
  exact (Category.assoc eulerEpi inl1 (snd1 ≫ uinv)).trans ((eulerEpi ≫= h2).trans comp_zero)

lemma mono_resD2 : Mono resD2 := by
  have : Mono (resD2 ≫ biprod.fst) := by
    rw [resD2, biprod.lift_fst]
    constructor
    intro K g₁ g₂ hg
    apply SheafOfModules.hom_ext
    refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun k => ?_)
    apply Subtype.ext; funext h
    exact congrFun (congrArg Subtype.val
      (congrArg (fun φ : K ⟶ lineMod 0 => (φ.val.app U).hom k) hg)) h
  exact mono_of_mono resD2 biprod.fst

/-- Exactness criterion in `P1.Modules` via stalkwise exactness in `Ab`. -/
lemma exact_of_stalk_exact {S : ShortComplex P1.Modules}
    (h : ∀ (z : P1) (y : ↥(S.X₂.presheaf.stalk z)),
      ((TopCat.Presheaf.stalkFunctor Ab z).map
        ((Scheme.Modules.toPresheaf P1).map S.g)).hom y = 0 →
      ∃ x : ↥(S.X₁.presheaf.stalk z),
        ((TopCat.Presheaf.stalkFunctor Ab z).map
          ((Scheme.Modules.toPresheaf P1).map S.f)).hom x = y) :
    S.Exact := by
  let F : P1.Modules ⥤ Sheaf (Opens.grothendieckTopology P1) Ab :=
    SheafOfModules.toSheaf P1.ringCatSheaf
  have : F.PreservesZeroMorphisms :=
    { map_zero := fun _ _ => rfl }
  have : PreservesFiniteLimits F :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf.{0} P1.ringCatSheaf))
  have : PreservesFiniteColimits F := preservesFiniteColimits_toSheaf P1
  have : F.Faithful :=
    { map_injective := fun {M N} f₁ f₂ h => by
        apply SheafOfModules.hom_ext
        refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        exact ConcreteCategory.congr_hom
          (congrArg (fun g : F.obj M ⟶ F.obj N => g.hom.app U) h) x }
  have hex : (S.map F).Exact :=
    (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (S.map (modToAbSheaf P1))).mpr fun z =>
      (ShortComplex.ab_exact_iff _).mpr (h z)
  let hd := ShortComplex.LeftHomologyData.canonical S
  have hzero : Limits.IsZero (F.obj hd.H) := (hd.exact_map_iff F).mp hex
  have hid : 𝟙 hd.H = 0 := F.map_injective
    ((F.map_id hd.H).symm.trans ((hzero.eq_of_src _ _).trans (F.map_zero hd.H hd.H).symm))
  exact hd.exact_iff.mpr ((Limits.IsZero.iff_id_eq_zero hd.H).mpr hid)

lemma epi_of_stalk_surj {M N : P1.Modules} (g : M ⟶ N)
    (h : ∀ (z : P1) (y : ↥(N.presheaf.stalk z)),
      ∃ x : ↥(M.presheaf.stalk z),
        ((TopCat.Presheaf.stalkFunctor Ab z).map
          ((Scheme.Modules.toPresheaf P1).map g)).hom x = y) :
    Epi g := by
  have h0 : Limits.IsZero (0 : P1.Modules) := Limits.isZero_zero P1.Modules
  exact (exact_of_stalk_exact
    (S := ShortComplex.mk g (0 : N ⟶ (0 : P1.Modules)) (h0.eq_of_tgt _ _))
    fun z y _ => h z y).epi_f rfl

lemma epi_eulerEpi : Epi eulerEpi := by
  refine epi_of_stalk_surj eulerEpi fun z y => ?_
  obtain ⟨W, hzW, c, rfl⟩ := (lineMod 1).presheaf.exists_germ_eq (x := z) y
  rcases mem_chartOpen_or z with hz0 | hz1
  · let V : P1.Opens := W ⊓ chartOpen 0
    have hzV : z ∈ V := ⟨hzW, hz0⟩
    have hc0 : isLineSec 0 V (fun h => (c : ↥(lineAddSubgroup 1 W)).1 ⟨h.down.1⟩) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hle : V ⊓ chartOpen 0 ≤ W ⊓ chartOpen 0 := inf_le_inf_right _ inf_le_left
        exact inReg_mono hle ((c : ↥(lineAddSubgroup 1 W)).2.1 h.1)
      · simp only [neg_zero, zpow_zero, one_mul]
        have hle : V ⊓ chartOpen 1 ≤ W ⊓ chartOpen 0 := fun w hw => ⟨hw.1.1, hw.1.2⟩
        exact inReg_mono hle ((c : ↥(lineAddSubgroup 1 W)).2.1 h.1)
    let b : ↥((lineMod 0).val.obj (op V)) :=
      (⟨fun h => (c : ↥(lineAddSubgroup 1 W)).1 ⟨h.down.1⟩, hc0⟩ : ↥(lineAddSubgroup 0 V))
    let x := ((p1Mod 0 ⊞ p1Mod 0).presheaf.germ V z hzV)
      (((biprod.inr : p1Mod 0 ⟶ p1Mod 0 ⊞ p1Mod 0).val.app (op V)).hom b)
    refine ⟨x, ?_⟩
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply V z hzV
      ((Scheme.Modules.toPresheaf P1).map eulerEpi) _).trans ?_
    have hcomp : ((biprod.inr ≫ eulerEpi).val.app (op V)).hom b =
        (lineMod 1).presheaf.map (homOfLE (inf_le_left : V ≤ W)).op c := by
      rw [eulerEpi, biprod.inr_desc]; rfl
    change (lineMod 1).presheaf.germ V z hzV (((biprod.inr ≫ eulerEpi).val.app (op V)).hom b) = _
    rw [hcomp, (lineMod 1).presheaf.germ_res_apply]
  · let V : P1.Opens := W ⊓ chartOpen 1
    have hzV : z ∈ V := ⟨hzW, hz1⟩
    have ha0 : isLineSec 0 V
        (fun h => -(tK⁻¹ * (c : ↥(lineAddSubgroup 1 W)).1 ⟨h.down.1⟩)) := by
      have hc1 : ∀ h : genPt ∈ V,
          inReg (W ⊓ chartOpen 1) (tK⁻¹ * (c : ↥(lineAddSubgroup 1 W)).1 ⟨h.1⟩) :=
        fun h => by simpa [zpow_neg_one] using (c : ↥(lineAddSubgroup 1 W)).2.2 h.1
      have hle01 : V ⊓ chartOpen 0 ≤ W ⊓ chartOpen 1 := fun _ hw => ⟨hw.1.1, hw.1.2⟩
      refine ⟨fun h => inReg_neg (inReg_mono hle01 (hc1 h)),
              fun h => ?_⟩
      simp only [neg_zero, zpow_zero, one_mul]
      exact inReg_neg (inReg_mono (inf_le_inf_right _ inf_le_left) (hc1 h))
    let a : ↥((lineMod 0).val.obj (op V)) :=
      (⟨fun h => -(tK⁻¹ * (c : ↥(lineAddSubgroup 1 W)).1 ⟨h.down.1⟩), ha0⟩ : ↥(lineAddSubgroup 0 V))
    let x := ((p1Mod 0 ⊞ p1Mod 0).presheaf.germ V z hzV)
      (((biprod.inl : p1Mod 0 ⟶ p1Mod 0 ⊞ p1Mod 0).val.app (op V)).hom a)
    refine ⟨x, ?_⟩
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply V z hzV
      ((Scheme.Modules.toPresheaf P1).map eulerEpi) _).trans ?_
    have hcomp : ((biprod.inl ≫ eulerEpi).val.app (op V)).hom a =
        (lineMod 1).presheaf.map (homOfLE (inf_le_left : V ≤ W)).op c := by
      rw [eulerEpi, biprod.inl_desc]
      apply Subtype.ext; funext h
      change -(tK * -(tK⁻¹ * (c : ↥(lineAddSubgroup 1 W)).1 ⟨h.down.1⟩)) =
        (c : ↥(lineAddSubgroup 1 W)).1 ⟨h.down.1⟩
      rw [mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ tK_ne_zero, one_mul]
    change (lineMod 1).presheaf.germ V z hzV (((biprod.inl ≫ eulerEpi).val.app (op V)).hom a) = _
    rw [hcomp, (lineMod 1).presheaf.germ_res_apply]

lemma exact_at_1 : (ShortComplex.mk resD2 resD1 resD2_comp_resD1).Exact := by
  have heuler : (ShortComplex.mk resD2 eulerEpi resD2_comp_eulerEpi).Exact := by
    refine exact_of_stalk_exact fun z y hy => ?_
    obtain ⟨W, hzW, m, rfl⟩ := (p1Mod 0 ⊞ p1Mod 0).presheaf.exists_germ_eq (x := z) y
    have hy' : (lineMod 1).presheaf.germ W z hzW (eulerEpi.app W m) = 0 :=
      (TopCat.Presheaf.stalkFunctor_map_germ_apply W z hzW
        ((Scheme.Modules.toPresheaf P1).map eulerEpi) m).symm.trans hy
    clear hy; rename' hy' => hy
    obtain ⟨V, hzV, iV, _, hV⟩ := (lineMod 1).presheaf.germ_eq z hzW hzW _ 0
      (hy.trans (map_zero _).symm)
    have hnatE : (lineMod 1).presheaf.map iV.op (eulerEpi.app W m) =
        eulerEpi.app V ((p1Mod 0 ⊞ p1Mod 0).presheaf.map iV.op m) :=
      (ConcreteCategory.congr_hom
        (((PresheafOfModules.toPresheaf P1.ringCatSheaf.obj).map eulerEpi.val).naturality iV.op)
        m).symm
    rw [map_zero, hnatE] at hV
    set mV := (p1Mod 0 ⊞ p1Mod 0).presheaf.map iV.op m
    let a : ↥(lineAddSubgroup 0 V) :=
      ((biprod.fst : p1Mod 0 ⊞ p1Mod 0 ⟶ p1Mod 0).val.app (op V)).hom mV
    let b : ↥(lineAddSubgroup 0 V) :=
      ((biprod.snd : p1Mod 0 ⊞ p1Mod 0 ⟶ p1Mod 0).val.app (op V)).hom mV
    have hmV : mV = ((biprod.inl : p1Mod 0 ⟶ p1Mod 0 ⊞ p1Mod 0).val.app (op V)).hom a +
        ((biprod.inr : p1Mod 0 ⟶ p1Mod 0 ⊞ p1Mod 0).val.app (op V)).hom b := by
      have hid : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr =
          𝟙 (p1Mod 0 ⊞ p1Mod 0) := biprod.total
      exact (congrArg (fun φ : p1Mod 0 ⊞ p1Mod 0 ⟶ _ => (φ.val.app (op V)).hom mV) hid).symm
    have hrel : ∀ h : genPt ∈ V, b.1 ⟨h⟩ = tK * a.1 ⟨h⟩ := fun h => by
      have h0 : ((eulerEpi.val.app (op V)).hom mV : ↥(lineAddSubgroup 1 V)).1 ⟨h⟩ = 0 :=
        congrFun (congrArg Subtype.val hV) ⟨h⟩
      rw [hmV, map_add] at h0
      have ha : ((eulerEpi.val.app (op V)).hom
          (((biprod.inl : p1Mod 0 ⟶ p1Mod 0 ⊞ p1Mod 0).val.app (op V)).hom a) :
          ↥(lineAddSubgroup 1 V)).1 ⟨h⟩ = -(tK * a.1 ⟨h⟩) := by
        change (((biprod.inl ≫ eulerEpi).val.app (op V)).hom a : ↥(lineAddSubgroup 1 V)).1 ⟨h⟩ = _
        rw [eulerEpi, biprod.inl_desc]; rfl
      have hb : ((eulerEpi.val.app (op V)).hom
          (((biprod.inr : p1Mod 0 ⟶ p1Mod 0 ⊞ p1Mod 0).val.app (op V)).hom b) :
          ↥(lineAddSubgroup 1 V)).1 ⟨h⟩ = b.1 ⟨h⟩ := by
        change (((biprod.inr ≫ eulerEpi).val.app (op V)).hom b : ↥(lineAddSubgroup 1 V)).1 ⟨h⟩ = _
        rw [eulerEpi, biprod.inr_desc]; rfl
      change (((eulerEpi.val.app (op V)).hom
          (((biprod.inl : p1Mod 0 ⟶ p1Mod 0 ⊞ p1Mod 0).val.app (op V)).hom a) :
          ↥(lineAddSubgroup 1 V)).1 ⟨h⟩) +
        (((eulerEpi.val.app (op V)).hom
          (((biprod.inr : p1Mod 0 ⟶ p1Mod 0 ⊞ p1Mod 0).val.app (op V)).hom b) :
          ↥(lineAddSubgroup 1 V)).1 ⟨h⟩) = 0 at h0
      rw [ha, hb] at h0; linear_combination h0
    have hf_mem : isLineSec (-1) V a.1 :=
      ⟨a.2.1, fun h => by
        simp only [neg_neg, zpow_one, ← hrel h]
        simpa using b.2.2 h⟩
    let f : ↥((lineMod (-1)).val.obj (op V)) := ⟨a.1, hf_mem⟩
    have hres : (resD2.val.app (op V)).hom f = mV := by
      have hfst : ((biprod.fst : p1Mod 0 ⊞ p1Mod 0 ⟶ p1Mod 0).val.app (op V)).hom
          ((resD2.val.app (op V)).hom f) = a := by
        change (((resD2 ≫ biprod.fst).val.app (op V)).hom f) = a
        rw [resD2, biprod.lift_fst]; rfl
      have hsnd : ((biprod.snd : p1Mod 0 ⊞ p1Mod 0 ⟶ p1Mod 0).val.app (op V)).hom
          ((resD2.val.app (op V)).hom f) = b := by
        change (((resD2 ≫ biprod.snd).val.app (op V)).hom f) = b
        rw [resD2, biprod.lift_snd]
        apply Subtype.ext; funext h; exact (hrel h.down).symm
      have hid := biprod.total (X := lineMod 0) (Y := lineMod 0)
      have htot : (resD2.val.app (op V)).hom f =
          ((biprod.inl : p1Mod 0 ⟶ p1Mod 0 ⊞ p1Mod 0).val.app (op V)).hom
            (((biprod.fst : p1Mod 0 ⊞ p1Mod 0 ⟶ p1Mod 0).val.app (op V)).hom
              ((resD2.val.app (op V)).hom f)) +
          ((biprod.inr : p1Mod 0 ⟶ p1Mod 0 ⊞ p1Mod 0).val.app (op V)).hom
            (((biprod.snd : p1Mod 0 ⊞ p1Mod 0 ⟶ p1Mod 0).val.app (op V)).hom
              ((resD2.val.app (op V)).hom f)) :=
        (congrArg (fun φ : p1Mod 0 ⊞ p1Mod 0 ⟶ p1Mod 0 ⊞ p1Mod 0 =>
          (φ.val.app (op V)).hom ((resD2.val.app (op V)).hom f)) hid).symm
      exact htot.trans ((congrArg₂ (· + ·)
        (congrArg ((biprod.inl : p1Mod 0 ⟶ p1Mod 0 ⊞ p1Mod 0).val.app (op V)).hom hfst)
        (congrArg ((biprod.inr : p1Mod 0 ⟶ p1Mod 0 ⊞ p1Mod 0).val.app (op V)).hom hsnd)).trans
        hmV.symm)
    refine ⟨(lineMod (-1)).presheaf.germ V z hzV f, ?_⟩
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply V z hzV
      ((Scheme.Modules.toPresheaf P1).map resD2) f).trans ?_
    exact (congrArg ((p1Mod 0 ⊞ p1Mod 0).presheaf.germ V z hzV) hres).trans
      ((p1Mod 0 ⊞ p1Mod 0).presheaf.germ_res_apply iV z hzV m)
  have : Mono (resD2 : lineMod (-1) ⟶ p1Mod 0 ⊞ p1Mod 0) := mono_resD2
  let hk := heuler.fIsKernel
  refine ShortComplex.exact_of_f_is_kernel _
    (KernelFork.IsLimit.ofι _ _
      (fun k hk0 => hk.lift (KernelFork.ofι k (by
        have := hk0 =≫ (biprod.fst : p1Mod 1 ⊞ p1Mod 0 ⟶ p1Mod 1)
        simpa [resD1] using this)))
      (fun k hk0 => hk.fac (KernelFork.ofι k (by
        have := hk0 =≫ (biprod.fst : p1Mod 1 ⊞ p1Mod 0 ⟶ p1Mod 1)
        simpa [resD1] using this)) Limits.WalkingParallelPair.zero)
      (fun k hk0 m hm => Fork.IsLimit.hom_ext hk (hm.trans
        (hk.fac (KernelFork.ofι k (by
          have := hk0 =≫ (biprod.fst : p1Mod 1 ⊞ p1Mod 0 ⟶ p1Mod 1)
          simpa [resD1] using this)) Limits.WalkingParallelPair.zero).symm)))

lemma exact_aug : (ShortComplex.mk resD1 resAug resD1_comp_resAug).Exact := by
  let inl1 : p1Mod 1 ⟶ p1Mod 1 ⊞ p1Mod 0 := biprod.inl
  let snd1 : p1Mod 1 ⊞ p1Mod 0 ⟶ p1Mod 0 := biprod.snd
  let uinv : p1Mod 0 ⟶ p1Unit := unitIsoLineZero.inv
  let uhom : p1Unit ⟶ p1Mod 0 := unitIsoLineZero.hom
  have hz1 : inl1 ≫ resAug = 0 :=
    (Category.assoc inl1 snd1 uinv).symm.trans
      (((biprod.inl_snd : inl1 ≫ snd1 = 0) =≫ uinv).trans zero_comp)
  have h1 : (ShortComplex.mk (biprod.inl : p1Mod 1 ⟶ p1Mod 1 ⊞ p1Mod 0) resAug hz1).Exact :=
    ShortComplex.exact_of_f_is_kernel _
      (KernelFork.IsLimit.ofι _ _
        (fun k _ => k ≫ (biprod.fst : p1Mod 1 ⊞ p1Mod 0 ⟶ p1Mod 1))
        (fun k hk0 => by
          have hs : k ≫ snd1 = 0 := by
            have h' : (k ≫ snd1 ≫ uinv) ≫ uhom = 0 := (hk0 =≫ uhom).trans zero_comp
            have hiu : uinv ≫ uhom = 𝟙 (p1Mod 0) := unitIsoLineZero.inv_hom_id
            rwa [← Category.assoc k snd1 uinv, Category.assoc (k ≫ snd1) uinv uhom,
                 hiu, Category.comp_id] at h'
          calc (k ≫ biprod.fst) ≫ (biprod.inl : p1Mod 1 ⟶ p1Mod 1 ⊞ p1Mod 0)
              = k ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
                rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hs, zero_comp,
                    add_zero]
            _ = k := by rw [biprod.total, Category.comp_id])
        (fun k _ m hm => by
          simpa using (hm =≫ (biprod.fst : p1Mod 1 ⊞ p1Mod 0 ⟶ p1Mod 1))))
  have : Epi eulerEpi := epi_eulerEpi
  let φ : ShortComplex.mk resD1 resAug resD1_comp_resAug ⟶
      ShortComplex.mk (biprod.inl : p1Mod 1 ⟶ p1Mod 1 ⊞ p1Mod 0) resAug hz1 :=
    { τ₁ := eulerEpi, τ₂ := 𝟙 _, τ₃ := 𝟙 _,
      comm₁₂ := by simp [resD1], comm₂₃ := by simp }
  have : Epi φ.τ₁ := ‹Epi eulerEpi›
  have : IsIso φ.τ₂ := by change IsIso (𝟙 _); infer_instance
  have : Mono φ.τ₃ := by change Mono (𝟙 _); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr h1

lemma epi_resAug : Epi resAug := by
  let uinv : p1Mod 0 ⟶ p1Unit := unitIsoLineZero.inv
  let uhom : p1Unit ⟶ p1Mod 0 := unitIsoLineZero.hom
  have hiu : uhom ≫ uinv = 𝟙 p1Unit := unitIsoLineZero.hom_inv_id
  have heu : Epi uinv :=
    ⟨fun g₁ g₂ h => by
      have h' : uhom ≫ uinv ≫ g₁ = uhom ≫ uinv ≫ g₂ := uhom ≫= h
      rwa [← Category.assoc uhom uinv g₁, ← Category.assoc uhom uinv g₂, hiu,
           Category.id_comp, Category.id_comp] at h'⟩
  exact @epi_comp _ _ _ _ _ (biprod.snd : p1Mod 1 ⊞ p1Mod 0 ⟶ p1Mod 0) inferInstance uinv heu

/-- Reversed polynomial `∑_{j ≤ D} q_j T^{D - j}` has `natDegree ≤ D`. -/
lemma poly_mul_inv_eq (q : Polynomial ℂ) :
    (polyToK 0 Polynomial.X) ^ q.natDegree * polyToK 1 q =
      polyToK 0 (∑ j ∈ Finset.range (q.natDegree + 1),
        Polynomial.C (q.coeff j) * Polynomial.X ^ (q.natDegree - j)) := by
  have hq : q = ∑ j ∈ Finset.range (q.natDegree + 1),
      Polynomial.C (q.coeff j) * Polynomial.X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow q
  have hmlhs : polyToK 1 q = polyToK 1 (∑ j ∈ Finset.range (q.natDegree + 1),
      Polynomial.C (q.coeff j) * Polynomial.X ^ j) := congrArg (polyToK 1) hq
  rw [hmlhs]
  simp only [map_sum, Finset.mul_sum, map_mul, map_pow, polyToK_one_X, polyToK_C_eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit : q.natDegree = (q.natDegree - j) + j := (Nat.sub_add_cancel hjle).symm
  have hpow : tK ^ q.natDegree * (tK⁻¹) ^ j = tK ^ (q.natDegree - j) := by
    conv_lhs => rw [hsplit, pow_add]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ tK_ne_zero, one_pow, mul_one]
  change tK ^ q.natDegree * (polyToK 0 (Polynomial.C (q.coeff j)) * (tK⁻¹) ^ j) =
    polyToK 0 (Polynomial.C (q.coeff j)) * tK ^ (q.natDegree - j)
  rw [← hpow]; ring

/-- `Hom(𝒪(0), 𝒪(-1)) = 0` on `ℙ¹_ℂ`. -/
lemma hom_lineZero_lineNegOne_eq_zero (φ : lineMod 0 ⟶ lineMod (-1)) : φ = 0 := by
  let oneTop : ↥((lineMod 0).val.obj (op ⊤)) :=
    (unitIsoLineZero.hom.val.app (op ⊤)).hom (1 : ↥(P1.ringCatSheaf.obj.obj (op ⊤)))
  let e : ↥(lineAddSubgroup (-1) ⊤) := (φ.val.app (op ⊤)).hom oneTop
  have he0 : inReg (chartOpen 0) (e.1 ⟨trivial⟩) := by
    have := e.2.1 trivial; rwa [top_inf_eq] at this
  have he1 : inReg (chartOpen 1) (tK * e.1 ⟨trivial⟩) := by
    have := e.2.2 trivial; rw [top_inf_eq] at this; simpa using this
  obtain ⟨s0, hs0⟩ := he0 (genPt_mem_chart 0)
  obtain ⟨s1, hs1⟩ := he1 (genPt_mem_chart 1)
  have hsurj : ∀ i : Fin 2, Function.Surjective (polyToChart i) := fun i =>
    ((Proj.basicOpenIsoAway Grad2 (MvPolynomial.X i) (hx_deg i)
      zero_lt_one).commRingCatIsoToRingEquiv.surjective).comp (awayEquivPoly i).symm.surjective
  obtain ⟨p, rfl⟩ := hsurj 0 s0
  obtain ⟨q, rfl⟩ := hsurj 1 s1
  change polyToK 0 p = e.1 ⟨trivial⟩ at hs0
  change polyToK 1 q = tK * e.1 ⟨trivial⟩ at hs1
  have hpoly : Polynomial.X ^ (q.natDegree + 1) * p =
      ∑ j ∈ Finset.range (q.natDegree + 1),
        Polynomial.C (q.coeff j) * Polynomial.X ^ (q.natDegree - j) := by
    apply polyToK_injective 0
    rw [← poly_mul_inv_eq q, map_mul, map_pow, hs1, ← hs0]
    change tK ^ (q.natDegree + 1) * polyToK 0 p = tK ^ q.natDegree * (tK * polyToK 0 p)
    rw [pow_succ]; ring
  have hp0 : p = 0 := by
    by_contra hp
    have hdegL : (Polynomial.X ^ (q.natDegree + 1) * p).natDegree =
        q.natDegree + 1 + p.natDegree := by
      rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hp,
          Polynomial.natDegree_X_pow]
    have hdegR : (∑ j ∈ Finset.range (q.natDegree + 1),
        Polynomial.C (q.coeff j) * Polynomial.X ^ (q.natDegree - j)).natDegree ≤ q.natDegree := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le (q.coeff j) (q.natDegree - j)).trans
        (Nat.sub_le _ _)
    rw [hpoly] at hdegL
    omega
  have he_zero : e = 0 := Subtype.ext (funext fun _ => by
    change e.1 ⟨trivial⟩ = 0; rw [← hs0, hp0, map_zero])
  let ψ : p1Unit ⟶ p1Mod (-1) := unitIsoLineZero.hom ≫ φ
  have hψ : ψ = 0 := by
    apply SheafOfModules.hom_ext
    refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    let r' : ↥(P1.ringCatSheaf.obj.obj U) := r
    let res1 : ↥(P1.ringCatSheaf.obj.obj U) :=
      (P1.ringCatSheaf.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom 1
    have h1 : r' = r' * res1 := by dsimp [res1]; rw [map_one, mul_one]
    have hnat : (ψ.val.app U).hom res1 =
        ((lineMod (-1)).val.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom e :=
      ConcreteCategory.congr_hom
        (((PresheafOfModules.toPresheaf P1.ringCatSheaf.obj).map
          ψ.val).naturality (homOfLE (le_top : U.unop ≤ ⊤)).op)
        (1 : ↥(P1.ringCatSheaf.obj.obj (op ⊤)))
    calc (ψ.val.app U).hom r'
        = r' • (ψ.val.app U).hom res1 := by
          conv_lhs => rw [h1]
          exact (ψ.val.app U).hom.map_smul r' res1
      _ = 0 := by
          have he0' : ((lineMod (-1)).val.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom e = 0 :=
            (congrArg ((lineMod (-1)).val.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom he_zero).trans
              (map_zero _)
          exact (congrArg (r' • ·) (hnat.trans he0')).trans
            (smul_zero (A := ↥((lineMod (-1)).val.obj U)) r')
  let uinv : p1Mod 0 ⟶ p1Unit := unitIsoLineZero.inv
  let uhom : p1Unit ⟶ p1Mod 0 := unitIsoLineZero.hom
  have hiu : uinv ≫ uhom = 𝟙 (p1Mod 0) := unitIsoLineZero.inv_hom_id
  have h' : uinv ≫ uhom ≫ φ = uinv ≫ (0 : p1Unit ⟶ p1Mod (-1)) := uinv ≫= hψ
  rwa [← Category.assoc uinv uhom φ, hiu, Category.id_comp, comp_zero] at h'

/-- No retraction `g : p1Mod 0 ⊞ p1Mod 0 ⟶ lineMod (-1)` satisfies `resD2 ≫ g = 𝟙`. -/
lemma no_retraction_resD2 :
    ¬ ∃ g : p1Mod 0 ⊞ p1Mod 0 ⟶ p1Mod (-1), resD2 ≫ g = 𝟙 (p1Mod (-1)) := by
  rintro ⟨g, hg⟩
  have hg0 : g = 0 := by
    apply biprod.hom_ext'
    · simpa using hom_lineZero_lineNegOne_eq_zero (biprod.inl ≫ g)
    · simpa using hom_lineZero_lineNegOne_eq_zero (biprod.inr ≫ g)
  rw [hg0, comp_zero] at hg
  let one1 : ↥Γ(P1, chartOpen 1) := 1
  let s : ↥((lineMod (-1)).val.obj (op (chartOpen 1))) :=
    ((lineOverIso (-1) 1).hom.val.app (op (Over.mk (𝟙 (chartOpen 1))))).hom one1
  have hs := congrFun (congrArg Subtype.val
    (congrArg (fun φ : lineMod (-1) ⟶ lineMod (-1) =>
      (φ.val.app (op (chartOpen 1))).hom s) hg)) ⟨genPt_mem_chart 1⟩
  have hsval : (s : ↥(lineAddSubgroup (-1) (chartOpen 1))).1 ⟨genPt_mem_chart 1⟩ = tK⁻¹ := by
    have hdef : (s : ↥(lineAddSubgroup (-1) (chartOpen 1))).1 ⟨genPt_mem_chart 1⟩ =
        (if (1 : Fin 2) = 0 then 1 else tK ^ (-(1 : ℤ))) *
          (P1.presheaf.germ (chartOpen 1) genPt (genPt_mem_chart 1)).hom one1 := rfl
    rw [hdef, if_neg one_ne_zero, map_one, mul_one, zpow_neg_one]
  have h0val : (((0 : p1Mod (-1) ⟶ p1Mod (-1)).val.app (op (chartOpen 1))).hom s :
      ↥(lineAddSubgroup (-1) (chartOpen 1))).1 ⟨genPt_mem_chart 1⟩ = 0 := rfl
  have h1val : (((𝟙 (p1Mod (-1))).val.app (op (chartOpen 1))).hom s :
      ↥(lineAddSubgroup (-1) (chartOpen 1))).1 ⟨genPt_mem_chart 1⟩ =
      (s : ↥(lineAddSubgroup (-1) (chartOpen 1))).1 ⟨genPt_mem_chart 1⟩ := rfl
  have hs' : (0 : FuncField) = tK⁻¹ := h0val.symm.trans (hs.trans (h1val.trans hsval))
  exact inv_ne_zero tK_ne_zero hs'.symm

/-! ### Section 4: Two-term flasque resolution of `lineMod (-1)` -/

/-- Canonical embedding of `P1.presheaf.stalk z` into the function field `K`. -/
def stalkToK (z : P1) : ↥(P1.presheaf.stalk z) →+* FuncField :=
  (P1.presheaf.stalkSpecializes (genPt_specializes z)).hom

/-- `K` viewed as a module over `P1.presheaf.stalk z` via `stalkToK z`. -/
abbrev kStalkModule (z : P1) : Module ↥(P1.presheaf.stalk z) FuncField :=
  Module.compHom FuncField (stalkToK z)

/-- Local submodule `𝒪(-1)_z ⊆ K` for each `z : P1`. -/
def localSub (z : P1) :
    letI := kStalkModule z
    Submodule ↥(P1.presheaf.stalk z) FuncField :=
  letI := kStalkModule z
  letI := Classical.propDecidable (z ∈ chartOpen 0)
  if z ∈ chartOpen 0 then
    Submodule.span ↥(P1.presheaf.stalk z) {(1 : FuncField)}
  else
    Submodule.span ↥(P1.presheaf.stalk z) {tK⁻¹}

lemma mem_localSub_of_chart0 {z : P1} (hz : z ∈ chartOpen 0) (r : FuncField) :
    r ∈ localSub z ↔ r ∈ Set.range (stalkToK z) := by
  let _ := kStalkModule z
  dsimp [localSub]; rw [if_pos hz, Submodule.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, (mul_one (stalkToK z a)).symm.trans ha⟩,
    fun ⟨a, ha⟩ => ⟨a, (mul_one (stalkToK z a)).trans ha⟩⟩

lemma mem_localSub_of_chart1 {z : P1} (hz : z ∈ chartOpen 1) (r : FuncField) :
    r ∈ localSub z ↔ tK * r ∈ Set.range (stalkToK z) := by
  let _ := kStalkModule z
  dsimp [localSub]
  by_cases hz0 : z ∈ chartOpen 0
  · rw [if_pos hz0, Submodule.mem_span_singleton]
    have ht : tK ∈ Set.range (stalkToK z) :=
      ⟨P1.presheaf.germ (chartOpen 0) z hz0 (polyToChart 0 Polynomial.X),
       germ_stalkSpec_eq (chartOpen 0) hz0 (genPt_specializes z) _⟩
    have hti : tK⁻¹ ∈ Set.range (stalkToK z) :=
      ⟨P1.presheaf.germ (chartOpen 1) z hz (polyToChart 1 Polynomial.X),
       (germ_stalkSpec_eq (chartOpen 1) hz (genPt_specializes z) _).trans polyToK_one_X⟩
    refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨b, hb⟩ => ?_⟩
    · obtain ⟨u, hu⟩ := ht
      refine ⟨u * a, ?_⟩
      have ha' : stalkToK z a = r := (mul_one (stalkToK z a)).symm.trans ha
      exact (map_mul (stalkToK z) u a).trans (congrArg₂ (· * ·) hu ha')
    · obtain ⟨v, hv⟩ := hti
      refine ⟨v * b, ?_⟩
      change stalkToK z (v * b) * 1 = r
      rw [mul_one, map_mul, hv, hb, ← mul_assoc, inv_mul_cancel₀ tK_ne_zero, one_mul]
  · rw [if_neg hz0, Submodule.mem_span_singleton]
    refine ⟨fun ⟨a, ha⟩ => ⟨a, ?_⟩, fun ⟨b, hb⟩ => ⟨b, ?_⟩⟩
    · change stalkToK z a * tK⁻¹ = r at ha
      rw [← ha, ← mul_assoc, mul_comm tK, mul_assoc, mul_inv_cancel₀ tK_ne_zero, mul_one]
    · change stalkToK z b * tK⁻¹ = r
      rw [hb, mul_comm, ← mul_assoc, inv_mul_cancel₀ tK_ne_zero, one_mul]

/-- Local-to-global regularity: `r ∈ inReg W` iff `r ∈ range (stalkToK z)` for all `z ∈ W`. -/
lemma inReg_iff_forall_stalk (W : P1.Opens) (r : FuncField) :
    inReg W r ↔ ∀ z ∈ W, r ∈ Set.range (stalkToK z) := by
  refine ⟨fun hr z hz => ?_, fun h => ?_⟩
  · obtain ⟨s, rfl⟩ := hr (genPt_mem_of_nonempty ⟨z, hz⟩)
    exact ⟨P1.presheaf.germ W z hz s,
      germ_stalkSpec_eq W hz (genPt_specializes z) _⟩
  · have hlocal : ∀ z : W, ∃ V : P1.Opens, z.1 ∈ V ∧ V ≤ W ∧ inReg V r := fun ⟨z, hz⟩ => by
      obtain ⟨a, rfl⟩ := h z hz
      obtain ⟨U, hzU, s, rfl⟩ := P1.presheaf.exists_germ_eq (x := z) a
      let VU : P1.Opens := W ⊓ U
      have hzVU : z ∈ VU := ⟨hz, hzU⟩
      have hVU1 : VU ≤ W := inf_le_left
      have hVU2 : VU ≤ U := inf_le_right
      refine ⟨VU, hzVU, hVU1, fun _ => ?_⟩
      refine ⟨(P1.presheaf.map (homOfLE hVU2).op).hom s, ?_⟩
      rw [P1.presheaf.germ_res_apply]
      exact (germ_stalkSpec_eq U hzU (genPt_specializes z) _).symm
    let V : W → P1.Opens := fun z => (hlocal z).choose
    have hsup : ⨆ z : W, V z = W :=
      le_antisymm (iSup_le fun z => (hlocal z).choose_spec.2.1)
        fun z hz => Opens.mem_iSup.mpr ⟨⟨z, hz⟩, (hlocal ⟨z, hz⟩).choose_spec.1⟩
    rw [← hsup]
    exact inReg_iSup V r fun z => (hlocal z).choose_spec.2.2

lemma isLineSec_neg1_iff (W : P1.Opens) (r : FuncField) :
    isLineSec (-1) W (fun _ => r) ↔ ∀ z ∈ W, z ≠ genPt → r ∈ localSub z := by
  refine ⟨fun hr z hz _ => ?_, fun h => ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · rcases mem_chartOpen_or z with hz0 | hz1
    · rw [mem_localSub_of_chart0 hz0]
      exact (inReg_iff_forall_stalk _ r).mp
        (hr.1 (genPt_mem_of_nonempty ⟨z, hz⟩)) z ⟨hz, hz0⟩
    · rw [mem_localSub_of_chart1 hz1]
      have hr2 : inReg (W ⊓ chartOpen 1) (tK * r) := by
        simpa using hr.2 (genPt_mem_of_nonempty ⟨z, hz⟩)
      exact (inReg_iff_forall_stalk (W ⊓ chartOpen 1) (tK * r)).mp hr2 z
        (show z ∈ W ⊓ chartOpen 1 from ⟨hz, hz1⟩)
  · rw [inReg_iff_forall_stalk]
    intro z hz
    by_cases hzg : z = genPt
    · subst hzg; exact ⟨r, by simp [stalkToK]⟩
    · exact (mem_localSub_of_chart0 hz.2 r).mp (h z hz.1 hzg)
  · simp only [neg_neg, zpow_one]
    rw [inReg_iff_forall_stalk]
    intro z hz
    by_cases hzg : z = genPt
    · subst hzg; exact ⟨tK * r, by simp [stalkToK]⟩
    · exact (mem_localSub_of_chart1 hz.2 r).mp (h z hz.1 hzg)

/-- Corresponding prime in `Spec ℂ[T]` for `z ∈ chartOpen i`. -/
def toChartPrime (i : Fin 2) (z : P1) (hz : z ∈ chartOpen i) : Spec (.of (Polynomial ℂ)) :=
  (chartSchemeIso i).hom.base ⟨z, hz⟩

lemma toChartPrime_injective (i : Fin 2) {z₁ z₂ : P1}
    (h₁ : z₁ ∈ chartOpen i) (h₂ : z₂ ∈ chartOpen i)
    (heq : toChartPrime i z₁ h₁ = toChartPrime i z₂ h₂) : z₁ = z₂ :=
  congrArg Subtype.val ((Scheme.Hom.homeomorph (chartSchemeIso i).hom).injective heq)

lemma toChartPrime_ne_bot (i : Fin 2) {z : P1} (hz : z ∈ chartOpen i) (hne : z ≠ genPt) :
    (toChartPrime i z hz).asIdeal ≠ ⊥ := by
  intro hbot
  apply hne
  apply toChartPrime_injective i hz (genPt_mem_chart i)
  exact PrimeSpectrum.ext (hbot.trans (genPtSpec_asIdeal i).symm)

/-- Every non-generic point of `ℙ¹_ℂ` is closed. -/
lemma isClosed_singleton_of_ne_genPt {z : P1} (hne : z ≠ genPt) :
    IsClosed ({z} : Set P1) := by
  have hchart_closed : ∀ i : Fin 2,
      IsClosed ((chartOpen i).ι.base ⁻¹' ({z} : Set P1)) := fun i => by
    by_cases hzi : z ∈ chartOpen i
    · have hmax : (toChartPrime i z hzi).asIdeal.IsMaximal := by
        obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (toChartPrime i z hzi).asIdeal).principal
        have hg0 : g ≠ 0 := by rintro rfl; apply toChartPrime_ne_bot i hzi hne; simp [hg]
        have hg' : (toChartPrime i z hzi).asIdeal = Ideal.span {g} := hg
        have hgp : Prime g := (Ideal.span_singleton_prime hg0).mp
          (by rw [← hg']; exact (toChartPrime i z hzi).isPrime)
        rw [hg]
        exact PrincipalIdealRing.isMaximal_of_irreducible hgp.irreducible
      have hcl : IsClosed ({toChartPrime i z hzi} : Set (Spec (.of (Polynomial ℂ)))) :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hmax
      have heqset : (chartOpen i).ι.base ⁻¹' ({z} : Set P1) =
          (chartSchemeIso i).hom.base ⁻¹' ({toChartPrime i z hzi} : Set _) := by
        ext q
        change q.1 = z ↔ (chartSchemeIso i).hom.base q = toChartPrime i z hzi
        exact ⟨fun h => by cases q; dsimp at h; subst h; rfl,
          fun h => congrArg Subtype.val
            ((Scheme.Hom.homeomorph (chartSchemeIso i).hom).injective h)⟩
      rw [heqset]
      exact hcl.preimage (chartSchemeIso i).hom.continuous
    · have hpre : (chartOpen i).ι.base ⁻¹' ({z} : Set P1) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun q (hq : q.1 = z) => hzi (hq ▸ q.2)
      rw [hpre]; exact isClosed_empty
  rw [← isOpen_compl_iff]
  have hunion : ({z} : Set P1)ᶜ =
      ((chartOpen 0).ι.base '' ((chartOpen 0).ι.base ⁻¹' ({z} : Set P1))ᶜ) ∪
      ((chartOpen 1).ι.base '' ((chartOpen 1).ι.base ⁻¹' ({z} : Set P1))ᶜ) := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_image,
      Set.mem_preimage]
    refine ⟨fun hw => ?_, fun h => ?_⟩
    · rcases mem_chartOpen_or w with h0 | h1
      · exact Or.inl ⟨⟨w, h0⟩, hw, rfl⟩
      · exact Or.inr ⟨⟨w, h1⟩, hw, rfl⟩
    · rcases h with ⟨⟨_, _⟩, hw, rfl⟩ | ⟨⟨_, _⟩, hw, rfl⟩ <;> exact hw
  rw [hunion]
  exact ((chartOpen 0).ι.isOpenEmbedding.isOpenMap _ (hchart_closed 0).isOpen_compl).union
    ((chartOpen 1).ι.isOpenEmbedding.isOpenMap _ (hchart_closed 1).isOpen_compl)

/-- There is only finitely many (indeed one) point outside `chartOpen 0`. -/
lemma finite_not_mem_chart0 : { z : P1 | z ∉ chartOpen 0 }.Finite := by
  have hsub : ∀ z₁ z₂ : P1, z₁ ∉ chartOpen 0 → z₂ ∉ chartOpen 0 → z₁ = z₂ := by
    intro z₁ z₂ h₁ h₂
    have hx₁ : (MvPolynomial.X 0 : Poly2) ∈ z₁.asHomogeneousIdeal.toIdeal :=
      Classical.not_not.mp h₁
    have hx₂ : (MvPolynomial.X 0 : Poly2) ∈ z₂.asHomogeneousIdeal.toIdeal :=
      Classical.not_not.mp h₂
    have heq : ∀ z : P1, (MvPolynomial.X 0 : Poly2) ∈ z.asHomogeneousIdeal.toIdeal →
        z.asHomogeneousIdeal.toIdeal = Ideal.span {MvPolynomial.X 0} := fun z hx => by
      have hz1 : z ∈ chartOpen 1 := (mem_chartOpen_or z).resolve_left (fun hc => hc hx)
      refine le_antisymm (fun f hf => ?_) (Ideal.span_singleton_le_iff_mem _ |>.mpr hx)
      -- Simpler: use homogeneous decomposition of `z.asHomogeneousIdeal`!
      rw [Ideal.mem_span_singleton]
      have hhom := z.asHomogeneousIdeal.isHomogeneous
      rw [← DirectSum.sum_support_decompose Grad2 f]
      refine Finset.dvd_sum fun d _ => ?_
      have hfd : ((DirectSum.decompose Grad2 f d) : Poly2) ∈ z.asHomogeneousIdeal.toIdeal :=
        hhom d hf
      have hdeg := (DirectSum.decompose Grad2 f d).2
      set g : Poly2 := (DirectSum.decompose Grad2 f d).1
      -- Write `g = X 0 * q + C c * X 1 ^ d`.
      have hsplit : ∃ (q : Poly2) (c : ℂ),
          g = MvPolynomial.X 0 * q + MvPolynomial.C c * MvPolynomial.X 1 ^ d := by
        rw [MvPolynomial.as_sum g]
        have hterm : ∀ s ∈ g.support, ∃ (qs : Poly2) (cs : ℂ),
            (MvPolynomial.monomial s) (MvPolynomial.coeff s g) =
              MvPolynomial.X 0 * qs + MvPolynomial.C cs * MvPolynomial.X 1 ^ d := fun s hs => by
          have hd : s 0 + s 1 = d := by
            have := hdeg (MvPolynomial.mem_support_iff.mp hs)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
          have hm : (MvPolynomial.monomial s) (MvPolynomial.coeff s g) =
              MvPolynomial.C (MvPolynomial.coeff s g) * MvPolynomial.X 0 ^ s 0 *
                MvPolynomial.X 1 ^ s 1 := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_two, mul_assoc]
          by_cases h0s : s 0 = 0
          · have h1s : s 1 = d := by omega
            refine ⟨0, MvPolynomial.coeff s g, ?_⟩
            rw [hm, h0s, h1s, pow_zero, mul_one, mul_zero, zero_add]
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0s
            refine ⟨MvPolynomial.C (MvPolynomial.coeff s g) * MvPolynomial.X 0 ^ k *
              MvPolynomial.X 1 ^ s 1, 0, ?_⟩
            rw [hm, hk, map_zero, zero_mul, add_zero, pow_succ]; ring
        have hterm' : ∀ s : g.support, ∃ (qs : Poly2) (cs : ℂ),
            (MvPolynomial.monomial s.1) (MvPolynomial.coeff s.1 g) =
              MvPolynomial.X 0 * qs + MvPolynomial.C cs * MvPolynomial.X 1 ^ d :=
          fun s => hterm s.1 s.2
        choose qs cs hqcs using hterm'
        refine ⟨∑ s : g.support, qs s, ∑ s : g.support, cs s, ?_⟩
        rw [Finset.mul_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
            ← Finset.sum_attach g.support]
        exact Finset.sum_congr rfl fun s _ => hqcs s
      obtain ⟨q, c, hqc⟩ := hsplit
      have hcmem : MvPolynomial.C c * MvPolynomial.X 1 ^ d ∈ z.asHomogeneousIdeal.toIdeal := by
        have := z.asHomogeneousIdeal.toIdeal.sub_mem hfd
          (z.asHomogeneousIdeal.toIdeal.mul_mem_right q hx)
        rwa [hqc, add_sub_cancel_left] at this
      have hc0 : c = 0 := by
        by_contra hc
        rcases z.isPrime.mem_or_mem hcmem with hC | hX1
        · have hu : IsUnit (MvPolynomial.C c : Poly2) := (IsUnit.mk0 c hc).map MvPolynomial.C
          exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hC hu)
        · exact hz1 (z.isPrime.mem_of_pow_mem d hX1)
      rw [hqc, hc0, map_zero, zero_mul, add_zero]
      exact dvd_mul_right _ _
    refine ProjectiveSpectrum.ext (HomogeneousIdeal.ext (Ideal.ext fun f => ?_))
    rw [heq z₁ hx₁, heq z₂ hx₂]
  exact Set.Subsingleton.finite fun z₁ h₁ z₂ h₂ => hsub z₁ z₂ h₁ h₂

/-- Every `r ∈ K` fails to lie in `localSub z` for only finitely many `z ≠ genPt`. -/
lemma finite_poles (r : FuncField) : { z : P1 | z ≠ genPt ∧ r ∉ localSub z }.Finite := by
  obtain ⟨a, b, hb0, hab⟩ := exists_frac_polyToK 0 r
  have hsub : { z : P1 | z ≠ genPt ∧ r ∉ localSub z } ⊆
      { z : P1 | z ∉ chartOpen 0 } ∪
        { z : P1 | ∃ hz : z ∈ chartOpen 0, z ≠ genPt ∧ b ∈ (toChartPrime 0 z hz).asIdeal } := by
    intro z ⟨hne, hr⟩
    by_cases hz0 : z ∈ chartOpen 0
    · refine Or.inr ⟨hz0, hne, ?_⟩
      by_contra hbn
      apply hr
      rw [mem_localSub_of_chart0 hz0]
      let W : P1.Opens := (chartOpen 0).ι ''ᵁ
        ((chartSchemeIso 0).hom ⁻¹ᵁ PrimeSpectrum.basicOpen b)
      have hzW : z ∈ W := ⟨⟨z, hz0⟩, hbn, rfl⟩
      let ptz : PrimeSpectrum (Polynomial ℂ) := toChartPrime 0 z hz0
      have hu_spec : IsUnit ((Spec (.of (Polynomial ℂ))).presheaf.germ ⊤
          (toChartPrime 0 z hz0) trivial
          ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom b)) :=
        IsLocalization.map_units
          (↥((Spec.structureSheaf (Polynomial ℂ)).presheaf.stalk ptz))
          (⟨b, hbn⟩ : ptz.asIdeal.primeCompl)
      let q : (chartOpen 0).toScheme := ⟨z, hz0⟩
      have happ : ((chartSchemeIso 0).hom.app ⊤).hom
          ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom b) =
          (chartOpen 0).topIso.inv.hom (polyToChart 0 b) := by
        exact chartSchemeIso_appTop_apply 0 b
      have h1 := ConcreteCategory.congr_hom
        (Scheme.Hom.germ_stalkMap (chartSchemeIso 0).hom ⊤ q trivial)
        ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom b)
      have hu_z : IsUnit (P1.presheaf.germ (chartOpen 0) z hz0 (polyToChart 0 b)) := by
        have hu1 : IsUnit ((chartOpen 0).toScheme.presheaf.germ ⊤ q trivial
            ((chartOpen 0).topIso.inv.hom (polyToChart 0 b))) := by
          rw [← happ]; exact h1 ▸ hu_spec.map (Scheme.Hom.stalkMap (chartSchemeIso 0).hom q).hom
        have h2 : ((chartOpen 0).stalkIso q).hom.hom
            ((chartOpen 0).toScheme.presheaf.germ ⊤ q trivial
              ((chartOpen 0).topIso.inv.hom (polyToChart 0 b))) =
            P1.presheaf.germ (chartOpen 0) z hz0 (polyToChart 0 b) := by
          exact opens_stalkIso_germ_topIso_inv (chartOpen 0) q (polyToChart 0 b)
        exact h2 ▸ hu1.map ((chartOpen 0).stalkIso q).hom.hom
      obtain ⟨ub, hub⟩ := hu_z
      refine ⟨P1.presheaf.germ (chartOpen 0) z hz0 (polyToChart 0 a) * ↑ub⁻¹, ?_⟩
      have hga : stalkToK z (P1.presheaf.germ (chartOpen 0) z hz0 (polyToChart 0 a)) =
          polyToK 0 a :=
        germ_stalkSpec_eq (chartOpen 0) hz0 (genPt_specializes z) _
      have hgb : stalkToK z ↑ub = polyToK 0 b := by
        rw [hub]
        exact germ_stalkSpec_eq (chartOpen 0) hz0 (genPt_specializes z) _
      have hinv : stalkToK z ↑ub * stalkToK z ↑ub⁻¹ = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [map_mul, hga, ← hab, mul_assoc]
      rw [hgb] at hinv
      rw [hinv, mul_one]
    · exact Or.inl hz0
  refine Set.Finite.subset (finite_not_mem_chart0.union ?_) hsub
  -- Map each such `z` injectively to a root `c ∈ b.roots.toFinset`!
  let S := { z : P1 | ∃ hz : z ∈ chartOpen 0, z ≠ genPt ∧ b ∈ (toChartPrime 0 z hz).asIdeal }
  have hroot : ∀ z : S, ∃ c : ℂ, c ∈ b.roots ∧
      (toChartPrime 0 z.1 z.2.choose).asIdeal =
        Ideal.span {Polynomial.X - Polynomial.C c} := fun ⟨z, hz, hne, hb⟩ => by
    set I := (toChartPrime 0 z hz).asIdeal
    have hpr : I.IsPrime := (toChartPrime 0 z hz).isPrime
    obtain ⟨g, hgI⟩ := (IsPrincipalIdealRing.principal I).principal
    have hgI' : I = Ideal.span {g} := hgI
    have hg0 : g ≠ 0 := by
      rintro rfl; exact toChartPrime_ne_bot 0 hz hne (hgI'.trans Ideal.span_singleton_zero)
    have hgp : Prime g := (Ideal.span_singleton_prime hg0).mp (by rwa [← hgI'])
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ g
      (Polynomial.degree_pos_of_irreducible hgp.irreducible).ne'
    have hdvd : Polynomial.X - Polynomial.C c ∣ g :=
      Polynomial.dvd_iff_isRoot.mpr (by simpa using hc)
    have hirr : Irreducible (Polynomial.X - Polynomial.C c) := Polynomial.irreducible_X_sub_C c
    have hassoc : Associated (Polynomial.X - Polynomial.C c) g :=
      hirr.associated_of_dvd hgp.irreducible hdvd
    have hIeq : I = Ideal.span {Polynomial.X - Polynomial.C c} := by
      rw [hgI', Ideal.span_singleton_eq_span_singleton.mpr hassoc.symm]
    have hbdvd : Polynomial.X - Polynomial.C c ∣ b := by
      rwa [hIeq, Ideal.mem_span_singleton] at hb
    refine ⟨c, (Polynomial.mem_roots hb0).mpr (Polynomial.dvd_iff_isRoot.mp hbdvd), hIeq⟩
  classical
  refine Set.Finite.of_finite_image (f := fun z : P1 =>
    if hz : z ∈ S then (hroot ⟨z, hz⟩).choose else 0) ?_ ?_
  · refine Set.Finite.subset (b.roots.toFinset.finite_toSet) fun c ⟨z, hzS, hcz⟩ => ?_
    dsimp at hcz; rw [dif_pos hzS] at hcz; subst hcz
    exact Multiset.mem_toFinset.mpr (hroot ⟨z, hzS⟩).choose_spec.1
  · intro z₁ hz₁ z₂ hz₂ heq
    dsimp at heq; rw [dif_pos hz₁, dif_pos hz₂] at heq
    have hI₁ := (hroot ⟨z₁, hz₁⟩).choose_spec.2
    have hI₂ := (hroot ⟨z₂, hz₂⟩).choose_spec.2
    rw [heq, ← hI₂] at hI₁
    exact toChartPrime_injective 0 hz₁.choose hz₂.choose (PrimeSpectrum.ext hI₁)

/-- Fibre quotient `K ⧸ localSub z` at `z : P1`. -/
def poleQuot (z : P1) : Type :=
  letI := kStalkModule z
  FuncField ⧸ localSub z

instance poleQuotAddCommGroup (z : P1) : AddCommGroup (poleQuot z) :=
  letI := kStalkModule z
  Submodule.Quotient.addCommGroup (localSub z)

abbrev poleQuotModule (z : P1) : Module ↥(P1.presheaf.stalk z) (poleQuot z) :=
  letI := kStalkModule z
  Submodule.Quotient.module (localSub z)

def poleMkQ (z : P1) (r : FuncField) : poleQuot z :=
  letI := kStalkModule z
  Submodule.Quotient.mk (p := localSub z) r

lemma poleMkQ_eq_zero_iff (z : P1) (r : FuncField) : poleMkQ z r = 0 ↔ r ∈ localSub z :=
  let _ := kStalkModule z
  Submodule.Quotient.mk_eq_zero (localSub z)

lemma exists_poleMkQ (z : P1) (q : poleQuot z) : ∃ r : FuncField, poleMkQ z r = q :=
  let _ := kStalkModule z
  Quotient.exists_rep q

/-- Finitely supported principal-part sections on `W : P1.Opens`. -/
def prinSubgroup (W : P1.Opens) :
    AddSubgroup (∀ z : P1, PLift (z ∈ W ∧ z ≠ genPt) → poleQuot z) where
  carrier := { g | { z : P1 | ∃ h : PLift (z ∈ W ∧ z ≠ genPt), g z h ≠ 0 }.Finite }
  zero_mem' := Set.finite_empty.subset fun _ ⟨_, hne⟩ => hne rfl
  add_mem' := fun {g₁ g₂} h₁ h₂ => (h₁.union h₂).subset fun z ⟨h, hne⟩ => by
    by_contra hc; rw [Set.mem_union, not_or] at hc
    have e1 : g₁ z h = 0 := by by_contra h0; exact hc.1 ⟨h, h0⟩
    have e2 : g₂ z h = 0 := by by_contra h0; exact hc.2 ⟨h, h0⟩
    exact hne (by change g₁ z h + g₂ z h = 0; rw [e1, e2, add_zero])
  neg_mem' := fun {g} hg => hg.subset fun z ⟨h, hne⟩ =>
    ⟨h, fun h0 => hne (by change -(g z h) = 0; rw [h0, neg_zero])⟩

/-- Abelian presheaf of principal parts `⨁_{z ≠ η} (i_z)_* (K ⧸ 𝒪(-1)_z)`. -/
def prinAb : TopCat.Presheaf Ab P1.toTopCat where
  obj U := AddCommGrpCat.of ↥(prinSubgroup U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun := fun g =>
        ⟨fun z h => g.1 z ⟨i.unop.le h.down.1, h.down.2⟩,
         g.2.subset fun _ ⟨h, hne⟩ => ⟨⟨⟨i.unop.le h.down.1, h.down.2⟩⟩, hne⟩⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev prinAbMod (U : (Opens P1)ᵒᵖ) :
    Module ↥(P1.ringCatSheaf.obj.obj U) ↥(prinAb.obj U) where
  smul r g :=
    ⟨fun z h =>
      letI := poleQuotModule z
      P1.presheaf.germ U.unop z h.down.1 r • (g : ↥(prinSubgroup U.unop)).1 z h,
     (g : ↥(prinSubgroup U.unop)).2.subset fun z ⟨h, hne⟩ =>
      ⟨h, fun h0 => hne (by
        let _ := poleQuotModule z
        dsimp only; rw [h0, smul_zero])⟩⟩
  one_smul g := Subtype.ext (funext fun z => funext fun h => by
    let _ := poleQuotModule z
    change P1.presheaf.germ U.unop z h.down.1 1 • _ = _; rw [map_one, one_smul])
  mul_smul r s g := Subtype.ext (funext fun z => funext fun h => by
    let _ := poleQuotModule z
    exact (congrArg (· • (g : ↥(prinSubgroup U.unop)).1 z h)
      (map_mul (P1.presheaf.germ U.unop z h.down.1).hom r s)).trans (mul_smul _ _ _))
  smul_zero _ := Subtype.ext (funext fun z => funext fun _ => by
    let _ := poleQuotModule z; exact smul_zero _)
  smul_add _ _ _ := Subtype.ext (funext fun z => funext fun _ => by
    let _ := poleQuotModule z; exact smul_add _ _ _)
  add_smul r s g := Subtype.ext (funext fun z => funext fun h => by
    let _ := poleQuotModule z
    exact (congrArg (· • (g : ↥(prinSubgroup U.unop)).1 z h)
      (map_add (P1.presheaf.germ U.unop z h.down.1).hom r s)).trans (add_smul _ _ _))
  zero_smul g := Subtype.ext (funext fun z => funext fun h => by
    let _ := poleQuotModule z
    change P1.presheaf.germ U.unop z h.down.1 0 • _ = 0
    rw [map_zero, zero_smul])

/-- The flasque principal-parts `𝒪_{ℙ¹_ℂ}`-module. -/
def prinMod : P1.Modules where
  val :=
    letI (U : (Opens P1)ᵒᵖ) := prinAbMod U
    PresheafOfModules.ofPresheaf (R := P1.ringCatSheaf.obj) prinAb
      fun {U V} i r g => Subtype.ext (funext fun z => funext fun h => by
        let _ := poleQuotModule z
        exact congrArg (· • (g : ↥(prinSubgroup U.unop)).1 z ⟨i.unop.le h.down.1, h.down.2⟩)
          (P1.presheaf.germ_res_apply i.unop z h.down.1 r).symm)
  isSheaf := isSheaf_of_gluing P1 prinAb fun {ι} U s hs => by
    let fn : ∀ z : P1, PLift (z ∈ (⨆ α, U α) ∧ z ≠ genPt) → poleQuot z := fun z h =>
      (s (Opens.mem_iSup.mp h.down.1).choose : ↥(prinSubgroup _)).1 z
        ⟨(Opens.mem_iSup.mp h.down.1).choose_spec, h.down.2⟩
    have hfn_eq : ∀ α z (h : z ∈ U α ∧ z ≠ genPt),
        fn z ⟨Opens.mem_iSup.mpr ⟨α, h.1⟩, h.2⟩ = (s α : ↥(prinSubgroup _)).1 z ⟨h⟩ :=
      fun α z h => by
        have h' : z ∈ ⨆ β, U β := Opens.mem_iSup.mpr ⟨α, h.1⟩
        set β := (Opens.mem_iSup.mp h').choose
        have hβ : z ∈ U β := (Opens.mem_iSup.mp h').choose_spec
        exact (congrFun (congrFun (congrArg Subtype.val (hs α β)) z) ⟨⟨h.1, hβ⟩, h.2⟩).symm
    have hfin : { z : P1 | ∃ h : PLift (z ∈ (⨆ α, U α) ∧ z ≠ genPt), fn z h ≠ 0 }.Finite := by
      obtain ⟨F, hF⟩ := (isCompact_opens (⨆ α, U α)).elim_finite_subcover
        (fun α => (U α : Set P1)) (fun α => (U α).isOpen)
        (fun z hz => Set.mem_iUnion.mpr (Opens.mem_iSup.mp hz))
      refine (F.finite_toSet.biUnion fun α _ => (s α : ↥(prinSubgroup _)).2).subset ?_
      intro z ⟨h, hne⟩
      obtain ⟨α, hαF, hzα⟩ := Set.mem_iUnion₂.mp (hF h.down.1)
      refine Set.mem_biUnion hαF ⟨⟨⟨hzα, h.down.2⟩⟩, ?_⟩
      rwa [← hfn_eq α z ⟨hzα, h.down.2⟩]
    refine ⟨(⟨fn, hfin⟩ : ↥(prinSubgroup (⨆ α, U α))), ?_, ?_⟩
    · intro α; apply Subtype.ext; funext z; funext h; exact hfn_eq α z h.down
    · intro m hm; apply Subtype.ext; funext z; funext h
      exact congrFun (congrFun (congrArg Subtype.val (hm (Opens.mem_iSup.mp h.down.1).choose)) z)
        ⟨(Opens.mem_iSup.mp h.down.1).choose_spec, h.down.2⟩

/-- The constant function-field module `𝒦 = (i_η)_* K`. -/
abbrev ratMod : P1.Modules :=
  skyMod P1 genPt (ModuleCat.of (P1.presheaf.stalk genPt) FuncField)

lemma ratMod_isFlasque :
    TopCat.Presheaf.IsFlasque ((SheafOfModules.toSheaf P1.ringCatSheaf).obj ratMod).obj where
  epi {U V} i := by
    classical
    rw [AddCommGrpCat.epi_iff_surjective]
    intro (s : ↥(ratMod.val.obj V))
    refine ⟨(fun _ => if hV : genPt ∈ V.unop then
        (s : PLift (genPt ∈ V.unop) → FuncField) ⟨hV⟩ else 0 :
      PLift (genPt ∈ U.unop) → FuncField), ?_⟩
    funext hV
    change (if h : genPt ∈ V.unop then (s : PLift (genPt ∈ V.unop) → FuncField) ⟨h⟩ else 0) = _
    rw [dif_pos hV.down]

lemma prinMod_isFlasque :
    TopCat.Presheaf.IsFlasque ((SheafOfModules.toSheaf P1.ringCatSheaf).obj prinMod).obj where
  epi {U V} i := by
    classical
    rw [AddCommGrpCat.epi_iff_surjective]
    intro (s : ↥(prinSubgroup V.unop))
    let t : ∀ z : P1, PLift (z ∈ U.unop ∧ z ≠ genPt) → poleQuot z := fun z h =>
      if hV : z ∈ V.unop then s.1 z ⟨hV, h.down.2⟩ else 0
    have ht : { z : P1 | ∃ h : PLift (z ∈ U.unop ∧ z ≠ genPt), t z h ≠ 0 }.Finite :=
      s.2.subset fun z ⟨h, hne⟩ => by
        dsimp [t] at hne
        by_cases hV : z ∈ V.unop
        · rw [dif_pos hV] at hne; exact ⟨⟨⟨hV, h.down.2⟩⟩, hne⟩
        · rw [dif_neg hV] at hne; exact absurd rfl hne
    refine ⟨(⟨t, ht⟩ : ↥(prinSubgroup U.unop)), Subtype.ext (funext fun z => funext fun h => ?_)⟩
    change t z ⟨i.unop.le h.down.1, h.down.2⟩ = s.1 z h
    dsimp [t]; rw [dif_pos h.down.1]

/-- Inclusion `α : lineMod (-1) ⟶ ratMod`. -/
def flasqueIn : lineMod (-1) ⟶ ratMod where
  val := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun (f : ↥(lineAddSubgroup (-1) U.unop)) =>
            (f.1 : PLift (genPt ∈ U.unop) → FuncField)
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      naturality := fun {_ _} _ => by apply AddCommGrpCat.ext; intro _; rfl }
    fun _ _ _ => rfl

/-- Projection `β : ratMod ⟶ prinMod`. -/
def flasqueOut : ratMod ⟶ prinMod where
  val := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun (f : ↥((skyAbPresheaf P1 genPt _).obj U)) =>
            (⟨fun z h => poleMkQ z ((f : PLift (genPt ∈ U.unop) → FuncField)
                ⟨genPt_mem_of_nonempty ⟨z, h.down.1⟩⟩),
              by
                by_cases hU : genPt ∈ U.unop
                · refine (finite_poles ((f : PLift (genPt ∈ U.unop) → FuncField) ⟨hU⟩)).subset
                    fun z ⟨h, hne⟩ => ⟨h.down.2, fun hm => hne ((poleMkQ_eq_zero_iff z _).mpr hm)⟩
                · exact Set.finite_empty.subset fun z ⟨h, _⟩ =>
                    hU (genPt_mem_of_nonempty ⟨z, h.down.1⟩)⟩ :
              ↥(prinSubgroup U.unop))
          map_zero' := Subtype.ext (funext fun z => funext fun _ =>
            (poleMkQ_eq_zero_iff z 0).mpr (Submodule.zero_mem _))
          map_add' := fun a b => Subtype.ext (funext fun z => funext fun _ => rfl) }
      naturality := fun {_ _} _ => by apply AddCommGrpCat.ext; intro _; rfl }
    fun U r f => Subtype.ext (funext fun z => funext fun h => by
      let _ := kStalkModule z
      let _ := poleQuotModule z
      change poleMkQ z (P1.presheaf.germ U.unop genPt _ r *
          (f : PLift (genPt ∈ U.unop) → FuncField) _) =
        P1.presheaf.germ U.unop z h.down.1 r •
          poleMkQ z ((f : PLift (genPt ∈ U.unop) → FuncField) _)
      have hsp : stalkToK z (P1.presheaf.germ U.unop z h.down.1 r) =
          P1.presheaf.germ U.unop genPt (genPt_mem_of_nonempty ⟨z, h.down.1⟩) r :=
        germ_stalkSpec_eq U.unop h.down.1 (genPt_specializes z) _
      rw [← hsp]; rfl)

lemma flasqueIn_comp_out : flasqueIn ≫ flasqueOut = 0 := by
  apply SheafOfModules.hom_ext
  refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  apply Subtype.ext; funext z; funext h
  have hgen : genPt ∈ U.unop := genPt_mem_of_nonempty ⟨z, h.down.1⟩
  have hconst : isLineSec (-1) U.unop
      (fun _ => (f : ↥(lineAddSubgroup (-1) U.unop)).1 ⟨hgen⟩) :=
    (f : ↥(lineAddSubgroup (-1) U.unop)).2
  exact (poleMkQ_eq_zero_iff z _).mpr
    ((isLineSec_neg1_iff U.unop _).mp hconst z h.down.1 h.down.2)

lemma flasque_shortExact :
    (ShortComplex.mk flasqueIn flasqueOut flasqueIn_comp_out).ShortExact where
  mono_f := by
    constructor
    intro K g₁ g₂ hg
    apply SheafOfModules.hom_ext
    refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun k => ?_)
    apply Subtype.ext
    exact congrArg
      (fun φ : K ⟶ ratMod => ((φ.val.app U).hom k : PLift (genPt ∈ U.unop) → FuncField)) hg
  epi_g := by
    refine epi_of_stalk_surj flasqueOut fun y q => ?_
    obtain ⟨W, hyW, g, rfl⟩ := prinMod.presheaf.exists_germ_eq (x := y) q
    set gS : ↥(prinSubgroup W) := g
    by_cases hyg : y = genPt
    · subst hyg
      have hcl : IsClosed { z : P1 | ∃ h : PLift (z ∈ W ∧ z ≠ genPt), gS.1 z h ≠ 0 } :=
        gS.2.isClosed_biUnion (s := { z | ∃ h, gS.1 z h ≠ 0 })
          (fun z hz => isClosed_singleton_of_ne_genPt hz.choose.down.2) |> fun h => by
            convert h; ext z; simp
      let V : P1.Opens := W ⊓ ⟨_, hcl.isOpen_compl⟩
      have hyV : genPt ∈ V := ⟨hyW, fun ⟨h, _⟩ => h.down.2 rfl⟩
      have hres : prinMod.presheaf.map (homOfLE (inf_le_left : V ≤ W)).op g = 0 := by
        apply Subtype.ext; funext z; funext h
        by_contra hne
        exact h.down.1.2 ⟨⟨⟨h.down.1.1, h.down.2⟩⟩, hne⟩
      refine ⟨0, (map_zero _).trans ?_⟩
      rw [← prinMod.presheaf.germ_res_apply (homOfLE (inf_le_left : V ≤ W))
        genPt hyV g, hres, map_zero]; rfl
    · obtain ⟨r, hr⟩ := exists_poleMkQ y (gS.1 y ⟨hyW, hyg⟩)
      let bad : Set P1 :=
        ({ z : P1 | ∃ h : PLift (z ∈ W ∧ z ≠ genPt), gS.1 z h ≠ 0 } ∪
         { z : P1 | z ≠ genPt ∧ r ∉ localSub z }) \ {y}
      have hbad_fin : bad.Finite := (gS.2.union (finite_poles r)).sdiff
      have hbad_cl : IsClosed bad := by
        have : bad = ⋃ z ∈ bad, ({z} : Set P1) := by ext z; simp
        rw [this]
        exact hbad_fin.isClosed_biUnion fun z hz => by
          rcases hz.1 with ⟨h, _⟩ | ⟨hne, _⟩
          · exact isClosed_singleton_of_ne_genPt h.down.2
          · exact isClosed_singleton_of_ne_genPt hne
      let V : P1.Opens := W ⊓ ⟨badᶜ, hbad_cl.isOpen_compl⟩
      have hyV : y ∈ V := ⟨hyW, fun h => h.2 rfl⟩
      let fV : ↥(ratMod.val.obj (op V)) := (fun _ => r : PLift (genPt ∈ V) → FuncField)
      refine ⟨ratMod.presheaf.germ V y hyV fV,
        (TopCat.Presheaf.stalkFunctor_map_germ_apply V y hyV
          ((Scheme.Modules.toPresheaf P1).map flasqueOut) fV).trans ?_⟩
      rw [← prinMod.presheaf.germ_res_apply (homOfLE (inf_le_left : V ≤ W)) y hyV g]
      apply congrArg (prinMod.presheaf.germ V y hyV).hom
      apply Subtype.ext; funext z; funext h
      by_cases hzy : z = y
      · subst hzy; exact hr
      · have hnotbad : z ∉ bad := h.down.1.2
        have hrg : r ∈ localSub z := by
          by_contra hnr; exact hnotbad ⟨Or.inr ⟨h.down.2, hnr⟩, hzy⟩
        have hgz : gS.1 z ⟨h.down.1.1, h.down.2⟩ = 0 := by
          by_contra hng; exact hnotbad ⟨Or.inl ⟨⟨⟨h.down.1.1, h.down.2⟩⟩, hng⟩, hzy⟩
        change poleMkQ z r = gS.1 z ⟨h.down.1.1, h.down.2⟩
        rw [hgz, (poleMkQ_eq_zero_iff z r).mpr hrg]
  exact := by
    refine exact_of_stalk_exact fun y q hq => ?_
    obtain ⟨W, hyW, f, rfl⟩ := ratMod.presheaf.exists_germ_eq (x := y) q
    have hq' : prinMod.presheaf.germ W y hyW (flasqueOut.app W f) = 0 :=
      (TopCat.Presheaf.stalkFunctor_map_germ_apply W y hyW
        ((Scheme.Modules.toPresheaf P1).map flasqueOut) f).symm.trans hq
    clear hq; rename' hq' => hq
    obtain ⟨V, hyV, iV, _, hV⟩ := prinMod.presheaf.germ_eq y hyW hyW _ 0
      (hq.trans (map_zero _).symm)
    rw [map_zero] at hV
    have hgenW : genPt ∈ W := genPt_mem_of_nonempty ⟨y, hyW⟩
    set r : FuncField := (f : PLift (genPt ∈ W) → FuncField) ⟨hgenW⟩
    have hmem : isLineSec (-1) V (fun _ => r) := by
      rw [isLineSec_neg1_iff]
      intro z hz hne
      have h0 := congrFun (congrFun (congrArg Subtype.val hV) z) ⟨hz, hne⟩
      exact (poleMkQ_eq_zero_iff z r).mp h0
    let xV : ↥((lineMod (-1)).val.obj (op V)) :=
      (⟨fun _ => r, hmem⟩ : ↥(lineAddSubgroup (-1) V))
    refine ⟨(lineMod (-1)).presheaf.germ V y hyV xV,
      (TopCat.Presheaf.stalkFunctor_map_germ_apply V y hyV
        ((Scheme.Modules.toPresheaf P1).map flasqueIn) xV).trans ?_⟩
    rw [← ratMod.presheaf.germ_res_apply iV y hyV f]
    rfl


/-! ### Section 5: Assembling the chain complex, `Ext^i` vanishing, and final disproof -/

/-- Chain-complex objects for `0 → 𝒪(-1) → 𝒪(0)⊕𝒪(0) → 𝒪(1)⊕𝒪(0)`. -/
def resObj : ℕ → P1.Modules
  | 0 => p1Mod 1 ⊞ p1Mod 0
  | 1 => p1Mod 0 ⊞ p1Mod 0
  | 2 => p1Mod (-1)
  | _ + 3 => 0

/-- Chain-complex differentials for `resComplex`. -/
def resDiff : (i j : ℕ) → resObj i ⟶ resObj j
  | 2, 1 => resD2
  | 1, 0 => resD1
  | 0, j => (0 : resObj 0 ⟶ resObj j)
  | 1, j + 1 => (0 : resObj 1 ⟶ resObj (j + 1))
  | 2, 0 => (0 : resObj 2 ⟶ resObj 0)
  | 2, j + 2 => (0 : resObj 2 ⟶ resObj (j + 2))
  | i + 3, j => (0 : resObj (i + 3) ⟶ resObj j)

/-- The length-2 locally free resolution complex on `ℙ¹_ℂ`. -/
def resComplex : ChainComplex P1.Modules ℕ where
  X := resObj
  d := resDiff
  shape i j hij := by
    match i, j with
    | 2, 1 => exact absurd rfl hij
    | 1, 0 => exact absurd rfl hij
    | 0, _ => rfl
    | 1, _ + 1 => rfl
    | 2, 0 => rfl
    | 2, _ + 2 => rfl
    | _ + 3, _ => rfl
  d_comp_d' i j k _ _ := by
    match i, j, k with
    | 2, 1, 0 => exact resD2_comp_resD1
    | 2, 1, _ + 1 => exact comp_zero
    | 2, 0, _ => exact zero_comp
    | 2, _ + 2, _ => exact zero_comp
    | 1, 0, _ => exact comp_zero
    | 1, _ + 1, _ => exact zero_comp
    | 0, _, _ => exact zero_comp
    | _ + 3, _, _ => exact zero_comp

lemma resComplex_exactAt (j : ℕ) : resComplex.ExactAt (j + 1) := by
  rw [resComplex.exactAt_iff' (j + 2) (j + 1) j (by simp) (by simp)]
  match j with
  | 0 => exact exact_at_1
  | 1 =>
    have : Mono (resD2 : p1Mod (-1) ⟶ p1Mod 0 ⊞ p1Mod 0) := mono_resD2
    exact ShortComplex.exact_of_f_is_kernel _
      (KernelFork.IsLimit.ofι _ _ (fun _ _ => 0)
        (fun k hk => (zero_comp).trans ((cancel_mono resD2).mp (hk.trans zero_comp.symm)).symm)
        (fun _ _ m _ => (Limits.isZero_zero P1.Modules).eq_of_tgt m 0))
  | m + 2 =>
    exact ShortComplex.exact_of_isZero_X₂ _
      (show Limits.IsZero (0 : P1.Modules) from Limits.isZero_zero P1.Modules)

lemma resComplex_ext_vanish_aux [hExt : HasExt.{1} P1.Modules] (i : ℕ) (hi : 2 ≤ i) :
    Subsingleton (@Abelian.Ext P1.Modules _ _ hExt p1Unit (p1Mod (-1)) i) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 2 := ⟨i - 2, (Nat.sub_add_cancel hi).symm⟩
  exact ext_succ_subsingleton_of_ses p1Unit flasque_shortExact (k + 1)
    (subsingleton_ext_unit_of_isFlasque P1 (k + 1) ratMod ratMod_isFlasque)
    (subsingleton_ext_unit_of_isFlasque P1 k prinMod prinMod_isFlasque)

lemma resComplex_ext_vanish (i : ℕ) (hi : 2 ≤ i) :
    Subsingleton (@Abelian.Ext P1.Modules _ _ (HasExt.standard P1.Modules)
      p1Unit (p1Mod (-1)) i) :=
  @resComplex_ext_vanish_aux (HasExt.standard P1.Modules) i hi

end P346832

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346832.main) := by
  intro hmain
  obtain ⟨g, hg⟩ := hmain ℂ P346832.P1 P346832.P1π P346832.p1Unit 2 (by omega)
    P346832.resComplex P346832.resAug
    (fun j hj => by
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
      change Limits.IsZero (0 : P346832.P1.Modules)
      exact Limits.isZero_zero P346832.P1.Modules)
    (fun j hj => by
      match j with
      | 0 => exact (P346832.biprod_lineMod_locallyFree_finite 1 0).1
      | 1 => exact (P346832.biprod_lineMod_locallyFree_finite 0 0).1
      | 2 => exact (P346832.lineMod_locallyFree_finite (-1)).1
      | _ + 3 => omega)
    (fun j hj => by
      match j with
      | 0 => exact (P346832.biprod_lineMod_locallyFree_finite 1 0).2
      | 1 => exact (P346832.biprod_lineMod_locallyFree_finite 0 0).2
      | 2 => exact (P346832.lineMod_locallyFree_finite (-1)).2
      | _ + 3 => omega)
    P346832.resComplex_exactAt
    P346832.resD1_comp_resAug
    P346832.exact_aug
    P346832.epi_resAug
    P346832.resComplex_ext_vanish
  exact P346832.no_retraction_resD2 ⟨g, hg⟩
