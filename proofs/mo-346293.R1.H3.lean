-- Credit: @longvvy
import OMAReductions.R_mo_346293_R1
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.Over
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.PUnit
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.UnitInterval

open CategoryTheory TopologicalSpace Opposite Limits
open scoped Manifold ContDiff

namespace OMA.Mo346293H3

/-- Shorthand for the category of abelian sheaves on a topological space `X : TopCat.{0}`. -/
abbrev AbSh (X : TopCat.{0}) :=
  CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}

/-- Helper to view an `Opens X` as a `TopCat.{0}`. -/
def opensTop {X : TopCat.{0}} (U : Opens X) : TopCat.{0} := TopCat.of ↥U

/-! ### Section 0: Helper utilities for `Ext`, `freeSheaf`, `H'`, `H` -/

lemma subsingleton_ext_of_isZero_left {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    {P F : C} (hP : IsZero P) (n : ℕ) : Subsingleton (Abelian.Ext P F n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h1 : x = (Abelian.Ext.mk₀ (𝟙 P)).comp x (zero_add n) := by simp
  rw [h1, hP.eq_of_src (𝟙 P) 0, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]

lemma subsingleton_ext_of_injective {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    (P F : C) [Injective F] (n : ℕ) : Subsingleton (Abelian.Ext P F (n + 1)) :=
  subsingleton_of_forall_eq 0 fun x => Abelian.Ext.eq_zero_of_injective x

/-- Free abelian sheaf represented by an open `U`. -/
noncomputable abbrev freeSheaf {X : TopCat.{0}} (U : Opens X) : AbSh X :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)

/-- Constant sheaf `ℤ` (using `ULift ℤ` to match `Sheaf.H`). -/
noncomputable abbrev constZ (X : TopCat.{0}) : AbSh X :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
    (AddCommGrpCat.of (ULift.{0} ℤ))

/-- Adjunction equivalence `Hom(freeSheaf U, F) ≃ F(U)`. -/
noncomputable def freeSheafHomEquiv {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) : (freeSheaf U ⟶ F) ≃ F.obj.obj (op U) :=
  let e1 := (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homEquiv
    (yoneda.obj U ⋙ AddCommGrpCat.free) F
  let e2 : ((yoneda.obj U ⋙ AddCommGrpCat.free) ⟶ F.obj) ≃
      (yoneda.obj U ⟶ F.obj ⋙ forget AddCommGrpCat.{0}) :=
    (AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ).homEquiv _ _
  let e3 := yonedaEquiv (F := F.obj ⋙ forget AddCommGrpCat.{0}) (X := U)
  e1.trans (e2.trans e3)

lemma freeSheafHomEquiv_apply {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) (f : freeSheaf U ⟶ F) :
    freeSheafHomEquiv U F f =
      (((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homEquiv
        _ F f).app (op U)) (FreeAbelianGroup.of (𝟙 U)) := by
  dsimp [freeSheafHomEquiv, yonedaEquiv]
  rfl

lemma freeSheafHomEquiv_add {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) (f g : freeSheaf U ⟶ F) :
    freeSheafHomEquiv U F (f + g) = freeSheafHomEquiv U F f + freeSheafHomEquiv U F g := by
  simp only [freeSheafHomEquiv_apply]
  have h := ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homAddEquiv
    (yoneda.obj U ⋙ AddCommGrpCat.free) F).map_add f g
  exact congrArg (fun k => (k.app (op U)) (FreeAbelianGroup.of (𝟙 U))) h

/-- Additive equivalence `Hom(freeSheaf U, F) ≃+ F(U)`. -/
noncomputable def freeSheafHomAddEquiv {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) : (freeSheaf U ⟶ F) ≃+ F.obj.obj (op U) :=
  AddEquiv.mk' (freeSheafHomEquiv U F) (freeSheafHomEquiv_add U F)

lemma freeSheafHomAddEquiv_naturality {X : TopCat.{0}} (U : Opens X)
    {F G : AbSh X} (φ : F ⟶ G) (f : freeSheaf U ⟶ F) :
    freeSheafHomAddEquiv U G (f ≫ φ) = φ.hom.app (op U) (freeSheafHomAddEquiv U F f) := by
  change freeSheafHomEquiv U G (f ≫ φ) = _
  simp only [freeSheafHomEquiv_apply]
  rw [Adjunction.homEquiv_naturality_right]
  rfl

lemma freeSheafHomAddEquiv_map {X : TopCat.{0}} {V U : Opens X} (h : V ⟶ U)
    (F : AbSh X) (f : freeSheaf U ⟶ F) :
    freeSheafHomAddEquiv V F
      ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
        (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free) ≫ f) =
      F.obj.map h.op (freeSheafHomAddEquiv U F f) := by
  change freeSheafHomEquiv V F _ = _
  simp only [freeSheafHomEquiv_apply]
  rw [Adjunction.homEquiv_naturality_left]
  set α := (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homEquiv
    (yoneda.obj U ⋙ AddCommGrpCat.free) F f
  have h1 := congrArg (fun k => k (FreeAbelianGroup.of (𝟙 U))) (α.naturality h.op)
  dsimp [NatTrans.comp_app, AddCommGrpCat.free_map_coe] at h1 ⊢
  change (α.app (op V)) (FreeAbelianGroup.map (fun g : U ⟶ U => h ≫ g) (FreeAbelianGroup.of (𝟙 U))) =
    (F.obj.map h.op) ((α.app (op U)) (FreeAbelianGroup.of (𝟙 U))) at h1
  have h2 : FreeAbelianGroup.map (fun g : V ⟶ V => g ≫ h) (FreeAbelianGroup.of (𝟙 V)) =
      FreeAbelianGroup.of h := by simp [FreeAbelianGroup.map_of_apply]
  have h3 : FreeAbelianGroup.map (fun g : U ⟶ U => h ≫ g) (FreeAbelianGroup.of (𝟙 U)) =
      FreeAbelianGroup.of h := by simp [FreeAbelianGroup.map_of_apply]
  rw [h3] at h1
  exact h1

/-- `Ext^0` additive equivalence `F.H' 0 U ≃+ F(U)`. -/
noncomputable def H'_zero_equiv {X : TopCat.{0}} (F : AbSh X) (U : Opens X) :
    Abelian.Ext (freeSheaf U) F 0 ≃+ F.obj.obj (op U) :=
  Abelian.Ext.addEquiv₀.trans (freeSheafHomAddEquiv U F)

lemma H'_zero_equiv_naturality {X : TopCat.{0}} {F G : AbSh X}
    (φ : F ⟶ G) (U : Opens X) (x : Abelian.Ext (freeSheaf U) F 0) :
    H'_zero_equiv G U (x.comp (Abelian.Ext.mk₀ φ) (zero_add 0)) =
      φ.hom.app (op U) (H'_zero_equiv F U x) := by
  dsimp [H'_zero_equiv]
  have h : Abelian.Ext.addEquiv₀ (x.comp (Abelian.Ext.mk₀ φ) (zero_add 0)) =
      Abelian.Ext.addEquiv₀ x ≫ φ := by
    apply (Abelian.Ext.mk₀_bijective (freeSheaf U) G).injective
    change Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ (x.comp (Abelian.Ext.mk₀ φ) (zero_add 0))) =
      Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ x ≫ φ)
    rw [Abelian.Ext.mk₀_homEquiv₀_apply, ← Abelian.Ext.mk₀_comp_mk₀,
      Abelian.Ext.mk₀_homEquiv₀_apply]
  rw [h, freeSheafHomAddEquiv_naturality]

/-- `H` in degree 0 is equivalent to global sections. -/
noncomputable def H_zero_equiv {X : TopCat.{0}} (F : AbSh X) :
    Abelian.Ext (constZ X) F 0 ≃+ F.obj.obj (op (⊤ : Opens X)) :=
  CategoryTheory.Sheaf.H.equiv₀ F (isTerminalTop : IsTerminal (⊤ : Opens X))

lemma H_zero_equiv_naturality {X : TopCat.{0}} {F G : AbSh X}
    (φ : F ⟶ G) (x : Abelian.Ext (constZ X) F 0) :
    H_zero_equiv G (x.comp (Abelian.Ext.mk₀ φ) (zero_add 0)) =
      φ.hom.app (op (⊤ : Opens X)) (H_zero_equiv F x) := by
  have h := CategoryTheory.Sheaf.H.equiv₀_naturality (F := F) (G := G)
    (isTerminalTop : IsTerminal (⊤ : Opens X)) φ x
  rw [CategoryTheory.Sheaf.H.map_apply] at h
  exact h.symm

/-- Subsingleton transfer across an isomorphism of sheaves for `H`. -/
lemma subsingleton_H_of_iso {X : TopCat.{0}} {F G : AbSh X}
    (e : F ≅ G) (n : ℕ) (h : Subsingleton (G.H n)) : Subsingleton (F.H n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : x.comp (Abelian.Ext.mk₀ e.hom) (add_zero n) = 0 := h.elim _ 0
  have := congrArg (fun y : G.H n => y.comp (Abelian.Ext.mk₀ e.inv) (add_zero n)) hx
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
    e.hom_inv_id] at this
  simpa using this

/-! ### Section 1: Empty case -/

theorem empty_case {X : TopCat.{0}} (F : AbSh X)
    (U : Opens X) (hU : IsEmpty ↥U) (n : ℕ) : Subsingleton (F.H' n U) := by
  have hbot : U = ⊥ := by
    ext x
    exact ⟨fun hx => (hU.false ⟨x, hx⟩).elim, False.elim⟩
  subst hbot
  have hzero : IsZero (freeSheaf (⊥ : Opens X)) := by
    rw [IsZero.iff_id_eq_zero]
    apply (freeSheafHomEquiv (⊥ : Opens X) (freeSheaf ⊥)).injective
    have hterm : IsTerminal ((freeSheaf (⊥ : Opens X)).obj.obj (op (⊥ : Opens X))) :=
      TopCat.Sheaf.isTerminalOfEmpty (X := X) (freeSheaf ⊥)
    have hsub : Subsingleton ((freeSheaf (⊥ : Opens X)).obj.obj (op (⊥ : Opens X))) :=
      ⟨fun a b => by
        have h := hterm.hom_ext
          (AddCommGrpCat.ofHom (zmultiplesHom _ a))
          (AddCommGrpCat.ofHom (zmultiplesHom _ b))
        simpa using congrArg (fun f => f (1 : ℤ)) h⟩
    exact hsub.elim _ _
  exact subsingleton_ext_of_isZero_left hzero n

/-! ### Section 2: `Injective → IsFlasque`, `IsFlasque` acyclicity, and restriction reduction -/

/-- `FreeAbelianGroup.map` is injective whenever the underlying map is injective. -/
lemma freeAbelianGroup_map_injective {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (FreeAbelianGroup.map f) := by
  classical
  intro a b hab
  by_cases hα : Nonempty α
  · let : Nonempty α := hα
    let g : β → FreeAbelianGroup α := fun y =>
      if h : ∃ x, f x = y then FreeAbelianGroup.of h.choose else 0
    have hgf : ∀ x : α, FreeAbelianGroup.lift g (FreeAbelianGroup.map f (FreeAbelianGroup.of x)) =
        FreeAbelianGroup.of x := by
      intro x
      simp only [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of, g]
      have hx : ∃ x', f x' = f x := ⟨x, rfl⟩
      rw [dif_pos hx, hf hx.choose_spec]
    have hcomp : FreeAbelianGroup.lift g ∘ FreeAbelianGroup.map f = id := by
      ext x
      have : (FreeAbelianGroup.lift g).comp (FreeAbelianGroup.map f) = AddMonoidHom.id _ :=
        FreeAbelianGroup.lift_ext _ _ hgf
      exact DFunLike.congr_fun this x
    calc a = FreeAbelianGroup.lift g (FreeAbelianGroup.map f a) := (congrFun hcomp a).symm
      _ = FreeAbelianGroup.lift g (FreeAbelianGroup.map f b) := congrArg _ hab
      _ = b := congrFun hcomp b
  · have : IsEmpty α := not_nonempty_iff.mp hα
    exact Subsingleton.elim a b

/-- For `V ⟶ U` in `Opens X`, the induced morphism `freeSheaf V ⟶ freeSheaf U` is mono. -/
lemma mono_freeSheaf_map {X : TopCat.{0}} {V U : Opens X} (h : V ⟶ U) :
    Mono ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
      (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free)) := by
  have hmono_pre : Mono (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free) := by
    have : ∀ W, Mono ((Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free).app W) := fun W => by
      rw [AddCommGrpCat.mono_iff_injective]
      have hinj : Function.Injective ((yoneda.map h).app W) := fun f g _ => by
        exact Subsingleton.elim (α := W.unop ⟶ V) f g
      exact freeAbelianGroup_map_injective hinj
    exact NatTrans.mono_of_mono_app _
  exact (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map_mono _

/-- Every injective abelian sheaf on a topological space is flasque. -/
instance isFlasque_of_injective {X : TopCat.{0}} (I : AbSh X)
    [Injective I] : TopCat.Presheaf.IsFlasque (X := X) I.obj where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    let h := i.unop
    let m := (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
      (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free)
    have : Mono m := mono_freeSheaf_map h
    let g : freeSheaf V.unop ⟶ I := (freeSheafHomAddEquiv V.unop I).symm s
    let f : freeSheaf U.unop ⟶ I := Injective.factorThru g m
    refine ⟨freeSheafHomAddEquiv U.unop I f, ?_⟩
    change I.obj.map h.op (freeSheafHomAddEquiv U.unop I f) = s
    rw [← freeSheafHomAddEquiv_map h I f, Injective.comp_factorThru]
    exact (freeSheafHomAddEquiv V.unop I).apply_symm_apply s

/-- Helper: `Ext` exactness for `S : ShortComplex` at `Ext P S.X₁ (k+1)` when `Ext P S.X₂ (k+1) = 0`. -/
lemma subsingleton_ext_X₁_of_ext_X₂_X₃ {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    (P : C) {S : ShortComplex C} (hS : S.ShortExact) (k : ℕ)
    (h₂ : Subsingleton (Abelian.Ext P S.X₂ (k + 1)))
    (h₃ : Subsingleton (Abelian.Ext P S.X₃ k)) :
    Subsingleton (Abelian.Ext P S.X₁ (k + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ P hS x (h₂.elim _ 0) (n₀ := k) rfl
  rw [h₃.elim y 0] at hy
  simpa using hy.symm

/-- Every flasque abelian sheaf has vanishing higher cohomology `H (k + 1)`. -/
theorem subsingleton_H_of_isFlasque {X : TopCat.{0}} :
    ∀ (k : ℕ) (F : AbSh X) [TopCat.Presheaf.IsFlasque (X := X) F.obj],
      Subsingleton (F.H (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro F hF
    let I : AbSh X := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    let S : ShortComplex (AbSh X) :=
      ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have : TopCat.Presheaf.IsFlasque (X := X) I.obj := inferInstance
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ (constZ X) hS x
      (Abelian.Ext.eq_zero_of_injective _) (n₀ := 0) rfl
    have hsurj : Function.Surjective (S.g.hom.app (op (⊤ : Opens X))) :=
      (AddCommGrpCat.epi_iff_surjective _).mp
        (TopCat.Sheaf.IsFlasque.epi_of_shortExact (X := X) (U := ⊤) (S := S) hS)
    obtain ⟨t, ht⟩ := hsurj (H_zero_equiv S.X₃ y)
    let y' : Abelian.Ext (constZ X) S.X₂ 0 := (H_zero_equiv S.X₂).symm t
    have hy' : y'.comp (Abelian.Ext.mk₀ S.g) (zero_add 0) = y := by
      apply (H_zero_equiv S.X₃).injective
      rw [H_zero_equiv_naturality S.g y']
      simp [y', ht]
    rw [← hy, ← hy', Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass]
    simp
  | succ k ih =>
    intro F hF
    let I : AbSh X := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    let S : ShortComplex (AbSh X) :=
      ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have : TopCat.Presheaf.IsFlasque (X := X) I.obj := inferInstance
    have : TopCat.Presheaf.IsFlasque (X := X) S.X₃.obj :=
      TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (X := X) (S := S) hS
    exact subsingleton_ext_X₁_of_ext_X₂_X₃ (constZ X) hS (k + 1)
      (subsingleton_ext_of_injective _ _ _) (ih S.X₃)

/-- `sheafRestrict` preserves flasqueness. -/
instance isFlasque_sheafRestrict {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) [TopCat.Presheaf.IsFlasque (X := X) F.obj] :
    TopCat.Presheaf.IsFlasque (X := TopCat.of ↥U) (U.sheafRestrict.obj F).obj where
  epi {_ _} i := by
    change Epi (F.obj.map _)
    infer_instance

/-- Helper: inclusion `U ↪ X` as a morphism in `TopCat.{0}`. -/
def opensIncl {X : TopCat.{0}} (U : Opens X) : TopCat.of ↥U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Forward image functor `Opens ↥U ⥤ Opens X`. -/
def opensImg {X : TopCat.{0}} (U : Opens X) : Opens (TopCat.of ↥U) ⥤ Opens X :=
  U.isOpenEmbedding.isOpenMap.functor

/-- Preimage of an open set in `X` under `U ↪ X`. -/
def opensPre {X : TopCat.{0}} (U : Opens X) (W : Opens X) : Opens (TopCat.of ↥U) :=
  ⟨Subtype.val ⁻¹' W.1, continuous_subtype_val.isOpen_preimage _ W.isOpen⟩

/-- Forward image inclusion `(opensImg U).obj (opensPre U W) ⟶ W`. -/
def opensImg_pre_le {X : TopCat.{0}} (U : Opens X) (W : Opens X) :
    (opensImg U).obj (opensPre U W) ⟶ W :=
  homOfLE fun z hz => by rcases hz with ⟨w, hw, rfl⟩; exact hw

lemma opensPre_img_eq {X : TopCat.{0}} (U : Opens X) (V : Opens (TopCat.of ↥U)) :
    V = opensPre U ((opensImg U).obj V) := by
  ext z
  constructor
  · intro hz; exact ⟨z, hz, rfl⟩
  · rintro ⟨w, hw, hwz⟩; exact (Subtype.ext hwz) ▸ hw

/-- Helper: presheaf underlying an abelian sheaf `F`. -/
abbrev shPre {X : TopCat.{0}} (F : AbSh X) : TopCat.Presheaf AddCommGrpCat.{0} X := F.obj

/-- Descend a compatible family of morphisms out of `F(V)` (for `y ∈ V`) to `F.stalk y`. -/
noncomputable def stalkDesc {X : TopCat.{0}} (F : TopCat.Presheaf AddCommGrpCat.{0} X) (y : X)
    {A : AddCommGrpCat.{0}}
    (f : ∀ (V : Opens X), y ∈ V → (F.obj (op V) ⟶ A))
    (hf : ∀ {V W : Opens X} (i : V ⟶ W) (hV : y ∈ V), F.map i.op ≫ f V hV = f W (i.le hV)) :
    F.stalk y ⟶ A :=
  colimit.desc ((OpenNhds.inclusion y).op ⋙ F)
    { pt := A
      ι :=
        { app := fun V => f V.unop.1 V.unop.2
          naturality := fun V W i => by
            have h := hf (homOfLE i.unop.down.down) W.unop.2
            change F.map (homOfLE i.unop.down.down).op ≫ f W.unop.1 W.unop.2 =
              f V.unop.1 V.unop.2 ≫ 𝟙 A
            rw [Category.comp_id]
            exact h } }

@[simp]
lemma germ_stalkDesc {X : TopCat.{0}} (F : TopCat.Presheaf AddCommGrpCat.{0} X) (y : X)
    {A : AddCommGrpCat.{0}}
    (f : ∀ (V : Opens X), y ∈ V → (F.obj (op V) ⟶ A))
    (hf : ∀ {V W : Opens X} (i : V ⟶ W) (hV : y ∈ V), F.map i.op ≫ f V hV = f W (i.le hV))
    (V : Opens X) (hV : y ∈ V) :
    F.germ V y hV ≫ stalkDesc F y f hf = f V hV :=
  colimit.ι_desc (F := (OpenNhds.inclusion y).op ⋙ F)
    (c := { pt := A
            ι := { app := fun W => f W.unop.1 W.unop.2
                   naturality := fun W₁ W₂ i => by
                     have h := hf (homOfLE i.unop.down.down) W₂.unop.2
                     change F.map (homOfLE i.unop.down.down).op ≫ f W₂.unop.1 W₂.unop.2 =
                       f W₁.unop.1 W₁.unop.2 ≫ 𝟙 A
                     rw [Category.comp_id]
                     exact h } })
    (op (⟨V, hV⟩ : OpenNhds y))

/-- Helper: presheaf restriction of `F` to `TopCat.of ↥U`. -/
abbrev restrictPre {X : TopCat.{0}} (U : Opens X) (F : AbSh X) :
    TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of ↥U) :=
  (U.sheafRestrict.obj F).obj

/-- Forward map on stalks from `restrictPre U F` at `y` to `F` at `y.val`. -/
noncomputable def stalkRestrictHom {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U) :
    (restrictPre U F).stalk y ⟶ (shPre F).stalk y.val :=
  stalkDesc (restrictPre U F) y
    (fun V hV => (shPre F).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩)
    (fun i hV => (shPre F).germ_res ((opensImg U).map i) y.val ⟨y, hV, rfl⟩)

@[simp]
lemma stalkRestrictHom_germ {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U)
    (V : Opens (TopCat.of ↥U)) (hV : y ∈ V) :
    (restrictPre U F).germ V y hV ≫ stalkRestrictHom U F y =
      (shPre F).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
  germ_stalkDesc (restrictPre U F) y
    (fun W hW => (shPre F).germ ((opensImg U).obj W) y.val ⟨y, hW, rfl⟩)
    (fun i hW => (shPre F).germ_res ((opensImg U).map i) y.val ⟨y, hW, rfl⟩) V hV

private lemma stalkRestrictInv_compat {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U)
    {V W : Opens X} (i : V ⟶ W) (hV : y.val ∈ V) :
    (shPre F).map i.op ≫
      ((shPre F).map (opensImg_pre_le U V).op ≫
        (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV)) =
      (shPre F).map (opensImg_pre_le U W).op ≫
        (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from i.le hV) := by
  let hle : opensPre U V ⟶ opensPre U W := homOfLE fun z hz => i.le hz
  have hcomm : (opensImg_pre_le U V) ≫ i = (opensImg U).map hle ≫ opensImg_pre_le U W :=
    Subsingleton.elim _ _
  have hm : (shPre F).map i.op ≫ (shPre F).map (opensImg_pre_le U V).op =
      (shPre F).map (opensImg_pre_le U W).op ≫ (shPre F).map ((opensImg U).map hle).op := by
    rw [← (shPre F).map_comp, ← (shPre F).map_comp, ← op_comp, ← op_comp, hcomm]
  have h1 : (shPre F).map ((opensImg U).map hle).op ≫
      (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV) =
      (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from i.le hV) :=
    TopCat.Presheaf.germ_res (restrictPre U F) hle y (show y ∈ opensPre U V from hV)
  calc (shPre F).map i.op ≫
          ((shPre F).map (opensImg_pre_le U V).op ≫
            (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV))
      = ((shPre F).map i.op ≫ (shPre F).map (opensImg_pre_le U V).op) ≫
          (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV) :=
          (Category.assoc _ _ _).symm
    _ = ((shPre F).map (opensImg_pre_le U W).op ≫ (shPre F).map ((opensImg U).map hle).op) ≫
          (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV) :=
          CategoryTheory.eq_whisker hm _
    _ = (shPre F).map (opensImg_pre_le U W).op ≫
          ((shPre F).map ((opensImg U).map hle).op ≫
            (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV)) :=
          Category.assoc _ _ _
    _ = (shPre F).map (opensImg_pre_le U W).op ≫
          (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from i.le hV) :=
          CategoryTheory.whisker_eq _ h1

/-- Inverse map on stalks from `F` at `y.val` to `restrictPre U F` at `y`. -/
noncomputable def stalkRestrictInv {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U) :
    (shPre F).stalk y.val ⟶ (restrictPre U F).stalk y :=
  stalkDesc (shPre F) y.val
    (fun W hW => (shPre F).map (opensImg_pre_le U W).op ≫
      (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from hW))
    (fun i hV => stalkRestrictInv_compat U F y i hV)

@[simp]
lemma stalkRestrictInv_germ {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U)
    (W : Opens X) (hW : y.val ∈ W) :
    (shPre F).germ W y.val hW ≫ stalkRestrictInv U F y =
      (shPre F).map (opensImg_pre_le U W).op ≫
        (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from hW) :=
  germ_stalkDesc (shPre F) y.val
    (fun W' hW' => (shPre F).map (opensImg_pre_le U W').op ≫
      (restrictPre U F).germ (opensPre U W') y (show y ∈ opensPre U W' from hW'))
    (fun i hV => stalkRestrictInv_compat U F y i hV) W hW

/-- Stalk of `U.sheafRestrict.obj F` at `y : U` is naturally isomorphic to stalk of `F` at `y.val`. -/
noncomputable def stalkRestrictIso {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) (y : ↥U) :
    (restrictPre U F).stalk y ≅ (shPre F).stalk y.val where
  hom := stalkRestrictHom U F y
  inv := stalkRestrictInv U F y
  hom_inv_id := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro V hV
    rw [Category.comp_id, ← Category.assoc, stalkRestrictHom_germ]
    refine (stalkRestrictInv_germ U F y ((opensImg U).obj V) ⟨y, hV, rfl⟩).trans ?_
    have hVeq : V = opensPre U ((opensImg U).obj V) := opensPre_img_eq U V
    have hmap : (shPre F).map (opensImg_pre_le U ((opensImg U).obj V)).op =
        (restrictPre U F).map (eqToHom hVeq.symm).op := by
      change (shPre F).map _ = (shPre F).map ((opensImg U).map (eqToHom hVeq.symm)).op
      congr 2
    rw [hmap]
    exact TopCat.Presheaf.germ_res (restrictPre U F) (eqToHom hVeq.symm) y
      (show y ∈ opensPre U ((opensImg U).obj V) from hVeq ▸ hV)
  inv_hom_id := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro W hW
    rw [Category.comp_id, ← Category.assoc]
    have h1 := stalkRestrictInv_germ U F y W hW
    have h2 := stalkRestrictHom_germ U F y (opensPre U W) (show y ∈ opensPre U W from hW)
    calc ((shPre F).germ W y.val hW ≫ stalkRestrictInv U F y) ≫ stalkRestrictHom U F y
        = ((shPre F).map (opensImg_pre_le U W).op ≫
            (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from hW)) ≫
            stalkRestrictHom U F y := CategoryTheory.eq_whisker h1 _
      _ = (shPre F).map (opensImg_pre_le U W).op ≫
            ((restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from hW) ≫
              stalkRestrictHom U F y) := Category.assoc _ _ _
      _ = (shPre F).map (opensImg_pre_le U W).op ≫
            (shPre F).germ ((opensImg U).obj (opensPre U W)) y.val ⟨y, hW, rfl⟩ :=
            CategoryTheory.whisker_eq _ h2
      _ = (shPre F).germ W y.val hW :=
            TopCat.Presheaf.germ_res (shPre F) (opensImg_pre_le U W) y.val ⟨y, hW, rfl⟩

lemma stalkRestrictIso_hom_naturality {X : TopCat.{0}} (U : Opens X)
    {F G : AbSh X} (φ : F ⟶ G) (y : ↥U) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
        ((U.sheafRestrict.map φ).hom : restrictPre U F ⟶ restrictPre U G) ≫
        (stalkRestrictIso U G y).hom =
      (stalkRestrictIso U F y).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map (φ.hom : shPre F ⟶ shPre G) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro V hV
  have h1 : (restrictPre U F).germ V y hV ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
        ((U.sheafRestrict.map φ).hom : restrictPre U F ⟶ restrictPre U G) =
      ((U.sheafRestrict.map φ).hom : restrictPre U F ⟶ restrictPre U G).app (op V) ≫
        (restrictPre U G).germ V y hV :=
    TopCat.Presheaf.stalkFunctor_map_germ V y hV
      ((U.sheafRestrict.map φ).hom : restrictPre U F ⟶ restrictPre U G)
  have h2 : (shPre F).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map (φ.hom : shPre F ⟶ shPre G) =
      (φ.hom : shPre F ⟶ shPre G).app (op ((opensImg U).obj V)) ≫
        (shPre G).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
    TopCat.Presheaf.stalkFunctor_map_germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩
      (φ.hom : shPre F ⟶ shPre G)
  have hgG : (restrictPre U G).germ V y hV ≫ (stalkRestrictIso U G y).hom =
      (shPre G).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
    stalkRestrictHom_germ U G y V hV
  have hgF : (restrictPre U F).germ V y hV ≫ (stalkRestrictIso U F y).hom =
      (shPre F).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
    stalkRestrictHom_germ U F y V hV
  have hleft : (restrictPre U F).germ V y hV ≫
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
        ((U.sheafRestrict.map φ).hom : restrictPre U F ⟶ restrictPre U G) ≫
        (stalkRestrictIso U G y).hom) =
      φ.hom.app (op ((opensImg U).obj V)) ≫
        (shPre G).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
    (Category.assoc _ _ _).symm.trans <|
      (CategoryTheory.eq_whisker h1 _).trans <|
        (Category.assoc _ _ _).trans (CategoryTheory.whisker_eq _ hgG)
  have hright : (restrictPre U F).germ V y hV ≫
      ((stalkRestrictIso U F y).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map
          (φ.hom : shPre F ⟶ shPre G)) =
      φ.hom.app (op ((opensImg U).obj V)) ≫
        (shPre G).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
    (Category.assoc _ _ _).symm.trans <| (CategoryTheory.eq_whisker hgF _).trans h2
  exact hleft.trans hright.symm

/-- `U.sheafRestrict` preserves zero morphisms. -/
instance sheafRestrict_preservesZero {X : TopCat.{0}} (U : Opens X) :
    (U.sheafRestrict (C := AddCommGrpCat.{0})).PreservesZeroMorphisms where
  map_zero _ _ := by ext V; rfl

/-- `TopCat.Sheaf.forget ⋙ stalkFunctor` preserves zero morphisms on `AbSh X`. -/
instance stalkFunctorComp_preservesZero {X : TopCat.{0}} (x : X) :
    (TopCat.Sheaf.forget AddCommGrpCat.{0} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).PreservesZeroMorphisms where
  map_zero F G := by
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      ((TopCat.Sheaf.forget AddCommGrpCat.{0} X).map (0 : F ⟶ G)) = 0
    have hz : (TopCat.Sheaf.forget AddCommGrpCat.{0} X).map (0 : F ⟶ G) = 0 := rfl
    rw [hz]
    exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map_zero F.obj G.obj

/-- Exactness of a short complex of abelian sheaves is equivalent to exactness on stalks. -/
lemma exact_iff_stalks {X : TopCat.{0}} (S : ShortComplex (AbSh X)) :
    S.Exact ↔ ∀ x : X,
      (ShortComplex.mk
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map S.f.hom)
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map S.g.hom)
        (by
          rw [← Functor.map_comp]
          have hz : S.f.hom ≫ S.g.hom = 0 := congrArg (fun k : S.X₁ ⟶ S.X₃ => k.hom) S.zero
          rw [hz]
          exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map_zero S.X₁.obj S.X₃.obj)).Exact := by
  exact TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X))

/-- `U.sheafRestrict` preserves `ShortExact` sequences of abelian sheaves. -/
lemma sheafRestrict_shortExact {X : TopCat.{0}} (U : Opens X)
    {S : ShortComplex (AbSh X)} (hS : S.ShortExact) :
    (S.map (U.sheafRestrict (C := AddCommGrpCat.{0}))).ShortExact := by
  have : Mono S.f := hS.mono_f
  have hmono : Mono ((S.map U.sheafRestrict).f) := by
    have hpre : Mono (U.sheafRestrict.map S.f).hom := by
      have hfm : Mono S.f.hom :=
        (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map_mono S.f
      have : ∀ W, Mono ((U.sheafRestrict.map S.f).hom.app W) := fun W => by
        change Mono (S.f.hom.app _)
        infer_instance
      exact NatTrans.mono_of_mono_app _
    exact (sheafToPresheaf (Opens.grothendieckTopology ↥U) AddCommGrpCat.{0}).mono_of_mono_map hpre
  have hexact : (S.map (U.sheafRestrict (C := AddCommGrpCat.{0}))).Exact := by
    apply (exact_iff_stalks (X := TopCat.of ↥U) (S.map (U.sheafRestrict (C := AddCommGrpCat.{0})))).mpr
    intro y
    have hX := (exact_iff_stalks S).mp hS.exact y.val
    let eS : ShortComplex.mk
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
          ((U.sheafRestrict.map S.f).hom : restrictPre U S.X₁ ⟶ restrictPre U S.X₂))
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
          ((U.sheafRestrict.map S.g).hom : restrictPre U S.X₂ ⟶ restrictPre U S.X₃))
        (by
          rw [← Functor.map_comp]
          have hz : (U.sheafRestrict.map S.f).hom ≫ (U.sheafRestrict.map S.g).hom = 0 :=
            congrArg (fun k : U.sheafRestrict.obj S.X₁ ⟶ U.sheafRestrict.obj S.X₃ => k.hom)
              (S.map U.sheafRestrict).zero
          rw [hz]
          exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_zero _ _) ≅
      ShortComplex.mk
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map S.f.hom)
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map S.g.hom)
        (by
          rw [← Functor.map_comp]
          have hz : S.f.hom ≫ S.g.hom = 0 := congrArg (fun k : S.X₁ ⟶ S.X₃ => k.hom) S.zero
          rw [hz]
          exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map_zero _ _) :=
      ShortComplex.isoMk (stalkRestrictIso U S.X₁ y)
        (stalkRestrictIso U S.X₂ y) (stalkRestrictIso U S.X₃ y)
        (stalkRestrictIso_hom_naturality U S.f y).symm
        (stalkRestrictIso_hom_naturality U S.g y).symm
    exact ShortComplex.exact_of_iso eS.symm hX
  have hepi : Epi ((S.map (U.sheafRestrict (C := AddCommGrpCat.{0}))).g) := by
    have hloc : TopCat.Presheaf.IsLocallySurjective (X := TopCat.of ↥U)
        ((U.sheafRestrict.map S.g).hom : restrictPre U S.X₂ ⟶ restrictPre U S.X₃) := by
      rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
      intro y
      have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
        ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := X) S.g).mpr hS.epi_g) y.val
      intro z
      obtain ⟨w, hw⟩ := hsurj ((stalkRestrictIso U S.X₃ y).hom z)
      refine ⟨(stalkRestrictIso U S.X₂ y).inv w, ?_⟩
      apply (stalkRestrictIso U S.X₃ y).addCommGroupIsoToAddEquiv.injective
      have hnat := ConcreteCategory.congr_hom (stalkRestrictIso_hom_naturality U S.g y)
        ((stalkRestrictIso U S.X₂ y).inv w)
      have h1 : (stalkRestrictIso U S.X₃ y).hom
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
            ((U.sheafRestrict.map S.g).hom : restrictPre U S.X₂ ⟶ restrictPre U S.X₃)
            ((stalkRestrictIso U S.X₂ y).inv w)) =
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map S.g.hom
            ((stalkRestrictIso U S.X₂ y).hom ((stalkRestrictIso U S.X₂ y).inv w)) := hnat
      rw [show (stalkRestrictIso U S.X₃ y).addCommGroupIsoToAddEquiv
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
              ((U.sheafRestrict.map S.g).hom : restrictPre U S.X₂ ⟶ restrictPre U S.X₃)
              ((stalkRestrictIso U S.X₂ y).inv w)) =
            (stalkRestrictIso U S.X₃ y).hom _ from rfl,
        show (stalkRestrictIso U S.X₃ y).addCommGroupIsoToAddEquiv z =
            (stalkRestrictIso U S.X₃ y).hom z from rfl, h1]
      rw [show (stalkRestrictIso U S.X₂ y).hom ((stalkRestrictIso U S.X₂ y).inv w) = w from
        ConcreteCategory.congr_hom (stalkRestrictIso U S.X₂ y).inv_hom_id w]
      exact hw
    exact (TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of ↥U)
      ((S.map (U.sheafRestrict (C := AddCommGrpCat.{0}))).g :
        (U.sheafRestrict.obj S.X₂ : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of ↥U)) ⟶
        (U.sheafRestrict.obj S.X₃ : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of ↥U)))).mp hloc
  exact { exact := hexact, mono_f := hmono, epi_g := hepi }

/-- Reduction: to prove `Subsingleton (F.H' (k+1) U)`, it suffices to prove
    `Subsingleton ((U.sheafRestrict.obj F).H (k+1))`. -/
theorem subsingleton_H'_of_subsingleton_H_restrict {X : TopCat.{0}} (U : Opens X) :
    ∀ (k : ℕ) (F : AbSh X),
      Subsingleton ((U.sheafRestrict.obj F).H (k + 1)) →
      Subsingleton (F.H' (k + 1) U) := by
  intro k
  induction k with
  | zero =>
    intro F hsub
    let I : AbSh X := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    let S : ShortComplex (AbSh X) :=
      ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have hSU : (S.map U.sheafRestrict).ShortExact := sheafRestrict_shortExact U hS
    have : TopCat.Presheaf.IsFlasque (X := X) I.obj := inferInstance
    have : TopCat.Presheaf.IsFlasque (X := TopCat.of ↥U) (U.sheafRestrict.obj I).obj := inferInstance
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ (freeSheaf U) hS x
      (Abelian.Ext.eq_zero_of_injective _) (n₀ := 0) rfl
    let q : S.X₃.obj.obj (op U) := H'_zero_equiv S.X₃ U y
    have heqTop : U.isOpenEmbedding.isOpenMap.functor.obj (⊤ : Opens ↥U) = U := by
      ext z
      constructor
      · rintro ⟨w, _, rfl⟩; exact w.2
      · intro hz; exact ⟨⟨z, hz⟩, trivial, rfl⟩
    let eTop : (U.isOpenEmbedding.isOpenMap.functor.obj (⊤ : Opens ↥U)) = U := heqTop
    let qU : (U.sheafRestrict.obj S.X₃).obj.obj (op (⊤ : Opens ↥U)) :=
      S.X₃.obj.map (eqToHom eTop).op q
    let q₀ : Abelian.Ext (constZ (TopCat.of ↥U)) (U.sheafRestrict.obj S.X₃) 0 :=
      (H_zero_equiv (X := TopCat.of ↥U) (U.sheafRestrict.obj S.X₃)).symm qU
    obtain ⟨t₀, ht₀⟩ := Abelian.Ext.covariant_sequence_exact₃ (constZ (TopCat.of ↥U)) hSU q₀
      (n₁ := 1) rfl (hsub.elim _ 0)
    let tU : (U.sheafRestrict.obj S.X₂).obj.obj (op (⊤ : Opens ↥U)) :=
      H_zero_equiv (X := TopCat.of ↥U) (U.sheafRestrict.obj S.X₂) t₀
    let t : S.X₂.obj.obj (op U) := S.X₂.obj.map (eqToHom eTop.symm).op tU
    let z : Abelian.Ext (freeSheaf U) S.X₂ 0 := (H'_zero_equiv S.X₂ U).symm t
    have hz : z.comp (Abelian.Ext.mk₀ S.g) (zero_add 0) = y := by
      apply (H'_zero_equiv S.X₃ U).injective
      rw [H'_zero_equiv_naturality S.g U z]
      have hnat : (U.sheafRestrict.map S.g).hom.app (op (⊤ : Opens ↥U)) tU = qU := by
        have htU : tU = H_zero_equiv (X := TopCat.of ↥U) (U.sheafRestrict.obj S.X₂) t₀ := rfl
        rw [htU, ← H_zero_equiv_naturality (X := TopCat.of ↥U) (U.sheafRestrict.map S.g) t₀]
        exact (congrArg (H_zero_equiv (X := TopCat.of ↥U) (U.sheafRestrict.obj S.X₃)) ht₀).trans
          (by simp [q₀])
      simp only [z, AddEquiv.apply_symm_apply, t]
      have hsnat := ConcreteCategory.congr_hom (S.g.hom.naturality (eqToHom eTop.symm).op) tU
      dsimp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at hsnat
      calc S.g.hom.app (op U) (S.X₂.obj.map (eqToHom eTop.symm).op tU)
          = S.X₃.obj.map (eqToHom eTop.symm).op ((U.sheafRestrict.map S.g).hom.app (op ⊤) tU) := hsnat
        _ = S.X₃.obj.map (eqToHom eTop.symm).op qU := congrArg _ hnat
        _ = q := by
            change (S.X₃.obj.map (eqToHom eTop).op ≫ S.X₃.obj.map (eqToHom eTop.symm).op) q = q
            rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
              S.X₃.obj.map_id]
            rfl
    rw [← hy, ← hz, Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass]
    exact Abelian.Ext.comp_zero _ _ _ _ _
  | succ k ih =>
    intro F hsub
    let I : AbSh X := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    let S : ShortComplex (AbSh X) :=
      ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have hSU : (S.map U.sheafRestrict).ShortExact := sheafRestrict_shortExact U hS
    have : TopCat.Presheaf.IsFlasque (X := X) I.obj := inferInstance
    have : TopCat.Presheaf.IsFlasque (X := TopCat.of ↥U) (U.sheafRestrict.obj I).obj := inferInstance
    have hQsub : Subsingleton ((U.sheafRestrict.obj S.X₃).H (k + 1)) := by
      refine subsingleton_of_forall_eq 0 fun y => ?_
      obtain ⟨t, ht⟩ := Abelian.Ext.covariant_sequence_exact₃ (constZ (TopCat.of ↥U)) hSU y
        (n₁ := k + 2) rfl (hsub.elim _ 0)
      have hIsub := subsingleton_H_of_isFlasque (X := TopCat.of ↥U) k (U.sheafRestrict.obj I)
      have ht0 : t = 0 := hIsub.elim t 0
      rw [ht0, Abelian.Ext.zero_comp] at ht
      exact ht.symm
    exact subsingleton_ext_X₁_of_ext_X₂_X₃ (freeSheaf U) hS (k + 1)
      (subsingleton_ext_of_injective _ _ _) (ih S.X₃ hQsub)

/-! ### Section 2c: Constant sheaf commutes with open restriction -/

/-- The stalk of a constant presheaf at any point is isomorphic to the constant object. -/
noncomputable def constStalkIso {X : TopCat.{0}} (A : AddCommGrpCat.{0}) (x : X) :
    TopCat.Presheaf.stalk ((Functor.const (Opens X)ᵒᵖ).obj A) x ≅ A where
  hom := stalkDesc ((Functor.const (Opens X)ᵒᵖ).obj A) x
    (fun _ _ => 𝟙 A) (fun _ _ => Category.id_comp _)
  inv := TopCat.Presheaf.germ ((Functor.const (Opens X)ᵒᵖ).obj A) ⊤ x (Set.mem_univ x)
  hom_inv_id := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro V hV
    rw [Category.comp_id, ← Category.assoc, germ_stalkDesc]
    exact (Category.id_comp _).trans
      (TopCat.Presheaf.germ_res ((Functor.const (Opens X)ᵒᵖ).obj A) (homOfLE le_top : V ⟶ ⊤) x hV).symm
  inv_hom_id := by
    exact germ_stalkDesc ((Functor.const (Opens X)ᵒᵖ).obj A) x
      (fun _ _ => 𝟙 A) (fun _ _ => Category.id_comp _) ⊤ (Set.mem_univ x)

lemma isIso_of_stalk_isIso {X : TopCat.{0}} {F G : AbSh X} (β : F ⟶ G)
    (hst : ∀ y : X, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map β.hom)) :
    IsIso β :=
  (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso
    (F := (F : TopCat.Sheaf AddCommGrpCat.{0} X))
    (G := (G : TopCat.Sheaf AddCommGrpCat.{0} X)) β).mpr hst

/-- `constZ (TopCat.of ↥U) ≅ U.sheafRestrict.obj (constZ X)`. -/
noncomputable def constZ_restrict_iso {X : TopCat.{0}} (U : Opens X) :
    constZ (TopCat.of ↥U) ≅ U.sheafRestrict.obj (constZ X) := by
  let A : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)
  let cU : TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of ↥U) := (Functor.const _).obj A
  let cX : TopCat.Presheaf AddCommGrpCat.{0} X := (Functor.const _).obj A
  let ηX : cX ⟶ (constZ X).obj :=
    CategoryTheory.toSheafify (Opens.grothendieckTopology X) cX
  let ηU : cU ⟶ (constZ (TopCat.of ↥U)).obj :=
    CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of ↥U)) cU
  let α : cU ⟶ restrictPre U (constZ X) :=
    { app := fun V => ηX.app (op ((opensImg U).obj V.unop))
      naturality := fun V W i => ηX.naturality ((opensImg U).map i.unop).op }
  let adj := sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of ↥U)) AddCommGrpCat.{0}
  let β : constZ (TopCat.of ↥U) ⟶ U.sheafRestrict.obj (constZ X) :=
    (adj.homEquiv cU (U.sheafRestrict.obj (constZ X))).symm α
  have hβ_comp : ηU ≫ β.hom = α := by
    exact (adj.homEquiv cU (U.sheafRestrict.obj (constZ X))).apply_symm_apply α
  have hst : ∀ y : TopCat.of ↥U,
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map β.hom) := by
    intro y
    have hηU : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map ηU) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{0} cU
    have hηX : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map ηX) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y.val AddCommGrpCat.{0} cX
    let stU := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y
    let stX := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val
    let eR : stU.obj (restrictPre U (constZ X)) ≅ stX.obj (constZ X).obj :=
      stalkRestrictIso U (constZ X) y
    have hcomp : stU.map ηU ≫ (stU.map β.hom ≫ eR.hom) =
        (constStalkIso A y).hom ≫ (constStalkIso A y.val).inv ≫ stX.map ηX := by
      have h1 : stU.map ηU ≫ (stU.map β.hom ≫ eR.hom) = stU.map α ≫ eR.hom := by
        rw [← Category.assoc, ← stU.map_comp, hβ_comp]
      rw [h1]
      apply TopCat.Presheaf.stalk_hom_ext
      intro V hV
      have hg1 : cU.germ V y hV ≫ stU.map α =
          α.app (op V) ≫ (restrictPre U (constZ X)).germ V y hV :=
        TopCat.Presheaf.stalkFunctor_map_germ V y hV α
      have hres1 : (restrictPre U (constZ X)).germ V y hV ≫ eR.hom =
          (shPre (constZ X)).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
        stalkRestrictHom_germ U (constZ X) y V hV
      have hres2 : cU.germ V y hV ≫ (constStalkIso A y).hom = 𝟙 A :=
        germ_stalkDesc cU y (fun _ _ => 𝟙 A) (fun _ _ => Category.id_comp _) V hV
      have h3 := ηX.naturality (homOfLE le_top : (opensImg U).obj V ⟶ ⊤).op
      have h4 := TopCat.Presheaf.germ_res (shPre (constZ X)) (homOfLE le_top : (opensImg U).obj V ⟶ ⊤)
        y.val ⟨y, hV, rfl⟩
      have h3' : ηX.app (op ((opensImg U).obj V)) =
          ηX.app (op ⊤) ≫ (shPre (constZ X)).map (homOfLE le_top : (opensImg U).obj V ⟶ ⊤).op := by
        simpa [cX] using h3
      have hL1 : cU.germ V y hV ≫ (stU.map α ≫ eR.hom) =
          ηX.app (op ⊤) ≫ (shPre (constZ X)).germ ⊤ y.val (Set.mem_univ y.val) :=
        (Category.assoc _ _ _).symm.trans <|
          (CategoryTheory.eq_whisker hg1 _).trans <|
            (Category.assoc _ _ _).trans <|
              (CategoryTheory.whisker_eq _ hres1).trans <|
                (CategoryTheory.eq_whisker h3' _).trans <|
                  (Category.assoc _ _ _).trans (CategoryTheory.whisker_eq _ h4)
      have hR1 : cU.germ V y hV ≫
          ((constStalkIso A y).hom ≫ (constStalkIso A y.val).inv ≫ stX.map ηX) =
          ηX.app (op ⊤) ≫ (shPre (constZ X)).germ ⊤ y.val (Set.mem_univ y.val) :=
        (Category.assoc _ _ _).symm.trans <|
          (CategoryTheory.eq_whisker hres2 _).trans <|
            (Category.id_comp _).trans <|
              TopCat.Presheaf.stalkFunctor_map_germ ⊤ y.val (Set.mem_univ y.val) ηX
      exact hL1.trans hR1.symm
    have hR : IsIso ((constStalkIso A y).hom ≫ (constStalkIso A y.val).inv ≫ stX.map ηX) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
        (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hηX)
    have hL : IsIso (stU.map ηU ≫ (stU.map β.hom ≫ eR.hom)) :=
      hcomp ▸ hR
    have hMid : IsIso (stU.map β.hom ≫ eR.hom) :=
      @IsIso.of_isIso_comp_left _ _ _ _ _ (stU.map ηU) _ hηU hL
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (stU.map β.hom) eR.hom eR.isIso_hom hMid
  have : IsIso β := isIso_of_stalk_isIso β hst
  exact asIso β

/-! ### Section 3: Normalized Alexander–Spanier cochain sheaf and exactness -/

/-- Utility: two sections of an abelian sheaf agreeing on all stalks are equal. -/
lemma section_eq_of_germ_eq {X : TopCat.{0}} (F : AbSh X) {V : Opens X}
    {s t : F.obj.obj (op V)}
    (h : ∀ x : X, ∀ hx : x ∈ V, (shPre F).germ V x hx s = (shPre F).germ V x hx t) :
    s = t := by
  have hloc : ∀ x : X, ∀ hx : x ∈ V, ∃ (W : Opens X) (_ : x ∈ W) (hWV : W ≤ V),
      (shPre F).map (homOfLE hWV).op s = (shPre F).map (homOfLE hWV).op t := by
    intro x hx
    obtain ⟨W, hWx, i1, i2, heq⟩ := TopCat.Presheaf.germ_eq (shPre F) x hx hx s t (h x hx)
    exact ⟨W, hWx, i1.le, heq⟩
  choose W hWx hWV hWeq using hloc
  let cov : ↥V → Opens X := fun z => W z.1 z.2
  have hsup : iSup cov = V := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := Opens.mem_iSup.mp hx
      exact hWV z.1 z.2 hz
    · intro hx
      exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hWx x hx⟩
  refine TopCat.Sheaf.eq_of_locally_eq' (X := X) F cov V (fun z => homOfLE (hWV z.1 z.2))
    (le_of_eq hsup.symm) s t fun z => hWeq z.1 z.2

/-- A morphism of abelian sheaves inducing injective maps on all stalks is a monomorphism. -/
lemma mono_of_stalk_injective {X : TopCat.{0}} {F G : AbSh X} (φ : F ⟶ G)
    (hinj : ∀ x : X, Function.Injective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map φ.hom)) :
    Mono φ := by
  have hpre : Mono φ.hom := by
    have : ∀ V : (Opens X)ᵒᵖ, Mono (φ.hom.app V) := fun V => by
      rw [AddCommGrpCat.mono_iff_injective]
      intro a b hab
      apply section_eq_of_germ_eq F
      intro x hx
      apply hinj x
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
        TopCat.Presheaf.stalkFunctor_map_germ_apply, hab]
    exact NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).mono_of_mono_map hpre

/-- A cochain `f : (Fin (q+1) → α) → ℤ` vanishes on adjacent repeats. -/
def Degenerate {α : Type} {q : ℕ} (f : (Fin (q + 1) → α) → ℤ) : Prop :=
  ∀ (x : Fin (q + 1) → α) (i : Fin q), x i.castSucc = x i.succ → f x = 0

/-- Group of normalized Alexander–Spanier `q`-cochains on `α`. -/
def ASGroup (α : Type) (q : ℕ) : AddSubgroup ((Fin (q + 1) → α) → ℤ) where
  carrier := { f | Degenerate f }
  zero_mem' _ _ _ := rfl
  add_mem' hf hg x i hx := by simp [hf x i hx, hg x i hx]
  neg_mem' hf x i hx := by simp [hf x i hx]

/-- Alexander–Spanier coboundary operator. -/
def coboundary {α : Type} {q : ℕ} (f : (Fin (q + 1) → α) → ℤ) (x : Fin (q + 2) → α) : ℤ :=
  ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val * f (x ∘ i.succAbove)

lemma coboundary_add {α : Type} {q : ℕ} (f g : (Fin (q + 1) → α) → ℤ) :
    coboundary (f + g) = coboundary f + coboundary g := by
  ext x; simp [coboundary, mul_add, Finset.sum_add_distrib]

lemma coboundary_zero {α : Type} {q : ℕ} :
    coboundary (0 : (Fin (q + 1) → α) → ℤ) = 0 := by
  ext x; simp [coboundary]

lemma coboundary_sub {α : Type} {q : ℕ} (f g : (Fin (q + 1) → α) → ℤ) :
    coboundary (f - g) = coboundary f - coboundary g := by
  ext x; simp [coboundary, mul_sub, Finset.sum_sub_distrib]

lemma succAbove_eq_of_adj_eq {α : Type} {q : ℕ} {x : Fin (q + 2) → α} {j : Fin (q + 1)}
    (hx : x j.castSucc = x j.succ) :
    x ∘ j.castSucc.succAbove = x ∘ j.succ.succAbove := by
  funext k
  change x (j.castSucc.succAbove k) = x (j.succ.succAbove k)
  by_cases h1 : k.castSucc < j.castSucc
  · have h2 : k.castSucc < j.succ := lt_trans h1 Fin.castSucc_lt_succ
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
  · by_cases h2 : k.castSucc = j.castSucc
    · have hk : k = j := Fin.castSucc_inj.mp h2
      subst hk
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
        Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
      exact hx.symm
    · have hgt : j.castSucc < k.castSucc := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
      have hge : j.succ ≤ k.castSucc := by
        change j.val + 1 ≤ k.val; have : j.val < k.val := hgt; omega
      rw [Fin.succAbove_of_le_castSucc _ _ (le_of_lt hgt), Fin.succAbove_of_le_castSucc _ _ hge]

lemma coboundary_degenerate {α : Type} {q : ℕ} {f : (Fin (q + 1) → α) → ℤ}
    (hf : Degenerate f) : Degenerate (coboundary f) := by
  intro x j hx
  cases q with
  | zero =>
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    have hsum : coboundary f x =
        (-1 : ℤ) ^ (0 : Fin 2).val * f (x ∘ (0 : Fin 2).succAbove) +
        (-1 : ℤ) ^ (1 : Fin 2).val * f (x ∘ (1 : Fin 2).succAbove) :=
      Fin.sum_univ_two _
    rw [hsum]
    have h0 : x ∘ (0 : Fin 2).succAbove = x ∘ (1 : Fin 2).succAbove :=
      succAbove_eq_of_adj_eq (j := 0) hx
    rw [h0]; norm_num
  | succ q' =>
    dsimp [coboundary]
    have hpair : (-1 : ℤ) ^ j.castSucc.val * f (x ∘ j.castSucc.succAbove) +
        (-1 : ℤ) ^ j.succ.val * f (x ∘ j.succ.succAbove) = 0 := by
      rw [succAbove_eq_of_adj_eq hx, Fin.val_castSucc, Fin.val_succ, pow_succ]; ring
    have hother : ∀ i : Fin (q' + 3), i ≠ j.castSucc → i ≠ j.succ →
        f (x ∘ i.succAbove) = 0 := by
      intro i hi1 hi2
      have hne1 : i.val ≠ j.val := fun h => hi1 (Fin.ext h)
      have hne2 : i.val ≠ j.val + 1 := fun h => hi2 (Fin.ext h)
      by_cases hlt : i.val < j.val
      · let k : Fin (q' + 1) := ⟨j.val - 1, by omega⟩
        apply hf (x ∘ i.succAbove) k
        change x (i.succAbove k.castSucc) = x (i.succAbove k.succ)
        have hc1 : i ≤ k.castSucc.castSucc := by change i.val ≤ j.val - 1; omega
        have hc2 : i ≤ k.succ.castSucc := by change i.val ≤ j.val - 1 + 1; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hc1, Fin.succAbove_of_le_castSucc _ _ hc2]
        have he1 : k.castSucc.succ = j.castSucc := Fin.ext (by dsimp [k]; omega)
        have he2 : k.succ.succ = j.succ := Fin.ext (by dsimp [k]; omega)
        rw [he1, he2]; exact hx
      · have hgt : j.val + 1 < i.val := by omega
        let k : Fin (q' + 1) := ⟨j.val, by omega⟩
        apply hf (x ∘ i.succAbove) k
        change x (i.succAbove k.castSucc) = x (i.succAbove k.succ)
        have hc1 : k.castSucc.castSucc < i := by change j.val < i.val; omega
        have hc2 : k.succ.castSucc < i := by change j.val + 1 < i.val; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hc1, Fin.succAbove_of_castSucc_lt _ _ hc2]
        exact hx
    have hsum : ∑ i : Fin (q' + 3), (-1 : ℤ) ^ i.val * f (x ∘ i.succAbove) =
        ∑ i ∈ ({j.castSucc, j.succ} : Finset (Fin (q' + 3))),
          (-1 : ℤ) ^ i.val * f (x ∘ i.succAbove) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hother i hi.1 hi.2, mul_zero]
    rw [hsum, Finset.sum_pair Fin.castSucc_lt_succ.ne]
    exact hpair

lemma coboundary_coboundary {α : Type} {q : ℕ} (f : (Fin (q + 1) → α) → ℤ) :
    coboundary (coboundary f) = 0 := by
  ext x
  dsimp [coboundary]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type']
  let S : Finset (Fin (q + 3) × Fin (q + 2)) :=
    Finset.univ.filter fun p => p.2.castSucc < p.1
  let T : Finset (Fin (q + 3) × Fin (q + 2)) :=
    Finset.univ.filter fun p => p.1 ≤ p.2.castSucc
  have hpart : (Finset.univ : Finset (Fin (q + 3) × Fin (q + 2))) = S ∪ T := by
    ext p; simp [S, T, lt_or_ge]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact not_lt_of_ge hp2 hp1
  rw [hpart, Finset.sum_union hdisj]
  have hbij : ∑ p ∈ S, (-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val * f (x ∘ p.1.succAbove ∘ p.2.succAbove) =
      - ∑ p ∈ T, (-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val * f (x ∘ p.1.succAbove ∘ p.2.succAbove) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp => (p.2.castSucc, ⟨p.1.val - 1, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have : p.2.val < p.1.val := hp; omega⟩))
      (fun p hp => by
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        change p.2.val ≤ p.1.val - 1
        have : p.2.val < p.1.val := hp; omega)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        ext
        · have h1 : p₁.2.val < p₁.1.val := hp₁
          have h2 : p₂.2.val < p₂.1.val := hp₂
          omega
        · exact congrArg Fin.val (Fin.castSucc_inj.mp heq.1))
      (fun p hp => by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hle : p.1.val ≤ p.2.val := hp
        refine ⟨(p.2.succ, ⟨p.1.val, by omega⟩), ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          change p.1.val < p.2.val + 1; omega
        · ext <;> simp)
      (fun p hp => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hlt : p.2.val < p.1.val := hp
        have hsign : (-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val =
            -((-1 : ℤ) ^ p.2.castSucc.val * (-1 : ℤ) ^ (p.1.val - 1)) := by
          have : p.1.val = (p.1.val - 1) + 1 := by omega
          rw [Fin.val_castSucc]; conv_lhs => rw [this, pow_succ]
          ring
        have hcomp : p.1.succAbove ∘ p.2.succAbove =
            p.2.castSucc.succAbove ∘ (⟨p.1.val - 1, by omega⟩ : Fin (q + 2)).succAbove := by
          funext k
          change p.1.succAbove (p.2.succAbove k) =
            p.2.castSucc.succAbove ((⟨p.1.val - 1, by omega⟩ : Fin (q + 2)).succAbove k)
          by_cases hk1 : k.val < p.2.val
          · have ha : k.castSucc < p.2 := hk1
            have hb : k.castSucc < (⟨p.1.val - 1, by omega⟩ : Fin (q + 2)) := by
              change k.val < p.1.val - 1; omega
            rw [Fin.succAbove_of_castSucc_lt _ _ ha, Fin.succAbove_of_castSucc_lt _ _ hb,
              Fin.succAbove_of_castSucc_lt _ _ (by change k.val < p.1.val; omega),
              Fin.succAbove_of_castSucc_lt _ _ (by change k.val < p.2.val; omega)]
          · by_cases hk2 : k.val < p.1.val - 1
            · have ha : p.2 ≤ k.castSucc := le_of_not_gt hk1
              have hb : k.castSucc < (⟨p.1.val - 1, by omega⟩ : Fin (q + 2)) := hk2
              rw [Fin.succAbove_of_le_castSucc _ _ ha, Fin.succAbove_of_castSucc_lt _ _ hb,
                Fin.succAbove_of_castSucc_lt _ _ (by change k.val + 1 < p.1.val; omega),
                Fin.succAbove_of_le_castSucc _ _ (by change p.2.val ≤ k.val; omega)]
              rfl
            · have ha : p.2 ≤ k.castSucc := by change p.2.val ≤ k.val; omega
              have hb : (⟨p.1.val - 1, by omega⟩ : Fin (q + 2)) ≤ k.castSucc := le_of_not_gt hk2
              rw [Fin.succAbove_of_le_castSucc _ _ ha, Fin.succAbove_of_le_castSucc _ _ hb,
                Fin.succAbove_of_le_castSucc _ _ (by change p.1.val ≤ k.val + 1; omega),
                Fin.succAbove_of_le_castSucc _ _ (by change p.2.val ≤ k.val + 1; omega)]
        rw [hsign, hcomp]; ring)
  simp_rw [Function.comp_assoc] at *
  rw [hbij, neg_add_cancel]

/-- Cone contraction operator for exactness of Alexander–Spanier stalks. -/
def coneHom {α : Type} {p : ℕ} (y : α) (f : (Fin (p + 2) → α) → ℤ) (x : Fin (p + 1) → α) : ℤ :=
  f (Fin.cons y x)

lemma coneHom_degenerate {α : Type} {p : ℕ} (y : α) {f : (Fin (p + 2) → α) → ℤ}
    (hf : Degenerate f) : Degenerate (coneHom y f) := fun x i hx =>
  hf (Fin.cons y x) i.succ (by simpa [Fin.cons_succ] using hx)

lemma coboundary_coneHom_add {α : Type} {p : ℕ} (y : α) (f : (Fin (p + 2) → α) → ℤ)
    (x : Fin (p + 2) → α) :
    coboundary (coneHom y f) x + coneHom y (coboundary f) x = f x := by
  dsimp [coneHom, coboundary]
  rw [add_comm, Fin.sum_univ_succ]
  have h0 : (-1 : ℤ) ^ (0 : Fin (p + 3)).val * f (Fin.cons y x ∘ (0 : Fin (p + 3)).succAbove) =
      f x := by
    simp only [Fin.val_zero, pow_zero, one_mul]
    congr 1
  have hs : ∀ j : Fin (p + 2),
      (-1 : ℤ) ^ j.succ.val * f (Fin.cons y x ∘ j.succ.succAbove) =
      -((-1 : ℤ) ^ j.val * f (Fin.cons y (x ∘ j.succAbove))) := by
    intro j
    have hc : Fin.cons y x ∘ j.succ.succAbove = Fin.cons y (x ∘ j.succAbove) := by
      funext k
      refine Fin.cases ?_ ?_ k
      · simp [Fin.succAbove_of_castSucc_lt _ (0 : Fin (p + 2)) (Fin.succ_pos j)]
      · intro k'; simp [Function.comp, Fin.succ_succAbove_succ]
    rw [hc, Fin.val_succ, pow_succ]; ring
  have hsum : (∑ j : Fin (p + 2), (-1 : ℤ) ^ j.succ.val * f (Fin.cons y x ∘ j.succ.succAbove)) =
      - ∑ j : Fin (p + 2), (-1 : ℤ) ^ j.val * f (Fin.cons y (x ∘ j.succAbove)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => hs j
  rw [h0, hsum]; ring

lemma coboundary_zero_const {α : Type} {f : (Fin 1 → α) → ℤ} (hf : coboundary f = 0)
    (y : α) (x : Fin 1 → α) : f x = f (fun _ => y) := by
  have h := congrFun hf ![y, x 0]
  dsimp [coboundary] at h
  rw [Fin.sum_univ_two] at h
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul] at h
  have hx : x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have h0 : (![y, x 0] ∘ (0 : Fin 2).succAbove) = fun _ => x 0 := funext fun i => by
    rw [Subsingleton.elim i 0]; rfl
  have h1 : (![y, x 0] ∘ (1 : Fin 2).succAbove) = fun _ => y := funext fun i => by
    rw [Subsingleton.elim i 0]; rfl
  rw [h0, h1] at h; rw [hx]; linarith

/-- Presheaf of normalized Alexander–Spanier `q`-cochains on `Y`. -/
def ASPresheaf (Y : TopCat.{0}) (q : ℕ) : TopCat.Presheaf AddCommGrpCat.{0} Y where
  obj V := AddCommGrpCat.of (ASGroup (↥V.unop) q)
  map {V W} i := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun f => ⟨fun x => f.1 (fun a => ⟨(x a).val, i.unop.le (x a).2⟩),
      fun x j hx => f.2 _ j (by ext; simpa using congrArg Subtype.val hx)⟩)
    (fun _ _ => rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Sheaf of normalized Alexander–Spanier `q`-cochains on `Y`. -/
noncomputable def ASSheaf (Y : TopCat.{0}) (q : ℕ) : AbSh Y :=
  (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).obj (ASPresheaf Y q)

/-- Presheaf coboundary `ASPresheaf Y q ⟶ ASPresheaf Y (q + 1)`. -/
def asPreDiff (Y : TopCat.{0}) (q : ℕ) : ASPresheaf Y q ⟶ ASPresheaf Y (q + 1) where
  app _ := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun f => ⟨coboundary f.1, coboundary_degenerate f.2⟩)
    (fun f g => Subtype.ext (coboundary_add f.1 g.1))
  naturality _ _ _ := by ext f; rfl

/-- Sheaf coboundary `ASSheaf Y q ⟶ ASSheaf Y (q + 1)`. -/
noncomputable def asShDiff (Y : TopCat.{0}) (q : ℕ) : ASSheaf Y q ⟶ ASSheaf Y (q + 1) :=
  (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).map (asPreDiff Y q)

/-- Presheaf augmentation `const (ULift ℤ) ⟶ ASPresheaf Y 0`. -/
def asPreAug (Y : TopCat.{0}) :
    (Functor.const (Opens Y)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶ ASPresheaf Y 0 where
  app _ := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun c => ⟨fun _ => c.down, fun _ i => i.elim0⟩)
    (fun _ _ => rfl)
  naturality _ _ _ := rfl

/-- Sheaf augmentation `constZ Y ⟶ ASSheaf Y 0`. -/
noncomputable def asShAug (Y : TopCat.{0}) : constZ Y ⟶ ASSheaf Y 0 :=
  (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).map (asPreAug Y)

lemma asPreAug_comp_diff (Y : TopCat.{0}) : asPreAug Y ≫ asPreDiff Y 0 = 0 := by
  ext V c
  apply Subtype.ext; funext x
  change coboundary (fun _ => c.down) x = 0
  dsimp [coboundary]
  rw [Fin.sum_univ_two]
  norm_num

lemma asShAug_comp_diff (Y : TopCat.{0}) : asShAug Y ≫ asShDiff Y 0 = 0 := by
  change (presheafToSheaf _ _).map (asPreAug Y) ≫ (presheafToSheaf _ _).map (asPreDiff Y 0) = 0
  rw [← Functor.map_comp, asPreAug_comp_diff, Functor.map_zero]

lemma asPreDiff_comp_diff (Y : TopCat.{0}) (q : ℕ) :
    asPreDiff Y q ≫ asPreDiff Y (q + 1) = 0 := by
  ext V f
  apply Subtype.ext; funext x
  exact congrFun (coboundary_coboundary f.1) x

lemma asShDiff_comp_diff (Y : TopCat.{0}) (q : ℕ) :
    asShDiff Y q ≫ asShDiff Y (q + 1) = 0 := by
  change (presheafToSheaf _ _).map (asPreDiff Y q) ≫ (presheafToSheaf _ _).map (asPreDiff Y (q + 1)) = 0
  rw [← Functor.map_comp, asPreDiff_comp_diff, Functor.map_zero]

/-- The augmentation `constZ Y ⟶ ASSheaf Y 0` is a monomorphism. -/
instance asShAug_mono (Y : TopCat.{0}) : Mono (asShAug Y) := by
  apply mono_of_stalk_injective
  intro y
  let cY : TopCat.Presheaf AddCommGrpCat.{0} Y :=
    (Functor.const (Opens Y)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ))
  have : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) cY)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{0} cY
  have : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y 0))) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{0} _
  have hpre : Function.Injective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (asPreAug Y)) := by
    intro a b hab
    obtain ⟨V, hV, ca, rfl⟩ := TopCat.Presheaf.exists_germ_eq cY a
    obtain ⟨W, hW, cb, rfl⟩ := TopCat.Presheaf.exists_germ_eq cY b
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply] at hab
    obtain ⟨Z, hZ, iZV, iZW, heq⟩ := TopCat.Presheaf.germ_eq (ASPresheaf Y 0) y hV hW _ _ hab
    have hval := congrFun (congrArg Subtype.val heq) (fun _ => ⟨y, hZ⟩)
    have hcab : ca = cb := ULift.ext _ _ hval
    subst hcab
    have h1 := TopCat.Presheaf.germ_res_apply cY iZV y hZ ca
    have h2 := TopCat.Presheaf.germ_res_apply cY iZW y hZ ca
    exact h1.symm.trans h2
  have hnat : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) cY) ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (asShAug Y).hom =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (asPreAug Y) ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y 0)) := by
    let st := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := Y) y
    have hunit : asPreAug Y ≫ CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y 0) =
        CategoryTheory.toSheafify (Opens.grothendieckTopology Y) cY ≫ (asShAug Y).hom :=
      (sheafificationAdjunction _ _).unit.naturality (asPreAug Y)
    exact (st.map_comp _ _).symm.trans <|
      (congrArg st.map hunit.symm).trans (st.map_comp _ _)
  intro a b hab
  let u1 := asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
    (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) cY))
  let u2 := asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
    (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y 0)))
  apply u1.symm.addCommGroupIsoToAddEquiv.injective
  apply hpre
  apply u2.addCommGroupIsoToAddEquiv.injective
  have hc1 := ConcreteCategory.congr_hom hnat (u1.inv a)
  have hc2 := ConcreteCategory.congr_hom hnat (u1.inv b)
  change (u2.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (asPreAug Y) (u1.inv a))) =
    (u2.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (asPreAug Y) (u1.inv b)))
  rw [show u2.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (asPreAug Y) (u1.inv a)) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (asShAug Y).hom (u1.hom (u1.inv a)) from hc1.symm,
    show u2.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (asPreAug Y) (u1.inv b)) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (asShAug Y).hom (u1.hom (u1.inv b)) from hc2.symm]
  have ha : u1.hom (u1.inv a) = a := ConcreteCategory.congr_hom u1.inv_hom_id a
  have hb : u1.hom (u1.inv b) = b := ConcreteCategory.congr_hom u1.inv_hom_id b
  rw [ha, hb]; exact hab

lemma asSh_exact_zero (Y : TopCat.{0}) :
    (ShortComplex.mk (asShAug Y) (asShDiff Y 0) (asShAug_comp_diff Y)).Exact := by
  rw [exact_iff_stalks]
  intro y
  have h0 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
        ((Functor.const (Opens Y)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ))))) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{0} _
  have h1 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y 0))) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{0} _
  have h2 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y 1))) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{0} _
  have hpre : (ShortComplex.mk
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (asPreAug Y))
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (asPreDiff Y 0))
      (by rw [← Functor.map_comp, asPreAug_comp_diff, Functor.map_zero])).Exact := by
    rw [ShortComplex.ab_exact_iff]
    intro g hg
    obtain ⟨V, hV, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq (ASPresheaf Y 0) g
    have hg0 : (ASPresheaf Y 1).germ V y hV ((asPreDiff Y 0).app (op V) f) = 0 := by
      have := TopCat.Presheaf.stalkFunctor_map_germ_apply V y hV (asPreDiff Y 0) f
      rw [this] at hg; exact hg
    obtain ⟨W, hW, iWV, _, heq⟩ := TopCat.Presheaf.germ_eq (ASPresheaf Y 1) y hV hV
      ((asPreDiff Y 0).app (op V) f) 0 (by rw [map_zero]; exact hg0)
    have hconst : ∀ x : Fin 1 → ↥W, f.1 (fun a => ⟨(x a).val, iWV.le (x a).2⟩) =
        f.1 (fun _ => ⟨y, iWV.le hW⟩) := fun x =>
      coboundary_zero_const (f := fun z : Fin 1 → ↥W => f.1 (fun a => ⟨(z a).val, iWV.le (z a).2⟩))
        (by ext z; exact congrFun (congrArg Subtype.val heq) z) ⟨y, hW⟩ x
    refine ⟨TopCat.Presheaf.germ ((Functor.const (Opens Y)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ))) W y hW
      ⟨f.1 (fun _ => ⟨y, iWV.le hW⟩)⟩, ?_⟩
    dsimp only [ShortComplex.mk]
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    rw [← TopCat.Presheaf.germ_res_apply (ASPresheaf Y 0) iWV y hW f]
    congr 1; apply Subtype.ext; funext x; exact (hconst x).symm
  refine ShortComplex.exact_of_iso ?_ hpre
  exact ShortComplex.isoMk
    (@asIso _ _ _ _ _ h0)
    (@asIso _ _ _ _ _ h1)
    (@asIso _ _ _ _ _ h2)
    (by
      let st := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := Y) y
      have hunit : asPreAug Y ≫ CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y 0) =
          CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
            ((Functor.const (Opens Y)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ))) ≫ (asShAug Y).hom :=
        (sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).unit.naturality (asPreAug Y)
      exact (st.map_comp _ _).symm.trans <| (congrArg st.map hunit.symm).trans (st.map_comp _ _))
    (by
      let st := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := Y) y
      have hunit : asPreDiff Y 0 ≫ CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y 1) =
          CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y 0) ≫ (asShDiff Y 0).hom :=
        (sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).unit.naturality (asPreDiff Y 0)
      exact (st.map_comp _ _).symm.trans <| (congrArg st.map hunit.symm).trans (st.map_comp _ _))

lemma asSh_exact_succ (Y : TopCat.{0}) (q : ℕ) :
    (ShortComplex.mk (asShDiff Y q) (asShDiff Y (q + 1)) (asShDiff_comp_diff Y q)).Exact := by
  rw [exact_iff_stalks]
  intro y
  have h0 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y q))) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{0} _
  have h1 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y (q + 1)))) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{0} _
  have h2 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y (q + 2)))) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{0} _
  have hpre : (ShortComplex.mk
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (asPreDiff Y q))
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (asPreDiff Y (q + 1)))
      (by rw [← Functor.map_comp, asPreDiff_comp_diff, Functor.map_zero])).Exact := by
    rw [ShortComplex.ab_exact_iff]
    intro g hg
    obtain ⟨V, hV, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq (ASPresheaf Y (q + 1)) g
    have hg0 : (ASPresheaf Y (q + 2)).germ V y hV ((asPreDiff Y (q + 1)).app (op V) f) = 0 := by
      have := TopCat.Presheaf.stalkFunctor_map_germ_apply V y hV (asPreDiff Y (q + 1)) f
      rw [this] at hg; exact hg
    obtain ⟨W, hW, iWV, _, heq⟩ := TopCat.Presheaf.germ_eq (ASPresheaf Y (q + 2)) y hV hV
      ((asPreDiff Y (q + 1)).app (op V) f) 0 (by rw [map_zero]; exact hg0)
    let fW : (Fin (q + 2) → ↥W) → ℤ := fun x => f.1 (fun a => ⟨(x a).val, iWV.le (x a).2⟩)
    have hfW_deg : Degenerate fW := fun x j hx => f.2 _ j (by ext; simpa using congrArg Subtype.val hx)
    have hdfW : coboundary fW = 0 := by ext z; exact congrFun (congrArg Subtype.val heq) z
    let h : (ASPresheaf Y q).obj (op W) :=
      ⟨coneHom ⟨y, hW⟩ fW, fun x j hx => coneHom_degenerate ⟨y, hW⟩ hfW_deg x j hx⟩
    refine ⟨(ASPresheaf Y q).germ W y hW h, ?_⟩
    dsimp only [ShortComplex.mk]
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    rw [← TopCat.Presheaf.germ_res_apply (ASPresheaf Y (q + 1)) iWV y hW f]
    congr 1; apply Subtype.ext; funext x
    have hid := coboundary_coneHom_add ⟨y, hW⟩ fW x
    rw [hdfW] at hid
    change coboundary (coneHom ⟨y, hW⟩ fW) x = fW x
    dsimp [coneHom] at hid
    linarith
  refine ShortComplex.exact_of_iso ?_ hpre
  exact ShortComplex.isoMk
    (@asIso _ _ _ _ _ h0)
    (@asIso _ _ _ _ _ h1)
    (@asIso _ _ _ _ _ h2)
    (by
      let st := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := Y) y
      have hunit : asPreDiff Y q ≫ CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y (q + 1)) =
          CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y q) ≫ (asShDiff Y q).hom :=
        (sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).unit.naturality (asPreDiff Y q)
      exact (st.map_comp _ _).symm.trans <| (congrArg st.map hunit.symm).trans (st.map_comp _ _))
    (by
      let st := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := Y) y
      have hunit : asPreDiff Y (q + 1) ≫ CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y (q + 2)) =
          CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y (q + 1)) ≫ (asShDiff Y (q + 1)).hom :=
        (sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).unit.naturality (asPreDiff Y (q + 1))
      exact (st.map_comp _ _).symm.trans <| (congrArg st.map hunit.symm).trans (st.map_comp _ _))

/-! ### Section 4: Indicator-action sheaves, Godement resolution, and acyclicity -/

/-- A sheaf of abelian groups equipped with compatible endomorphisms by indicator functions. -/
class HasIndicatorAction {Y : TopCat.{0}} (F : AbSh Y) where
  act : Set Y → (F ⟶ F)
  act_univ : act Set.univ = 𝟙 F
  act_empty : act ∅ = 0
  act_add : ∀ S T : Set Y, Disjoint S T → act (S ∪ T) = act S + act T
  act_congr : ∀ (S T : Set Y) (V : Opens Y), (∀ y ∈ V, y ∈ S ↔ y ∈ T) →
    ∀ s : F.obj.obj (op V), (act S).hom.app (op V) s = (act T).hom.app (op V) s

lemma act_sum_finset {Y : TopCat.{0}} (F : AbSh Y) [HasIndicatorAction F]
    {ι : Type} (I : Finset ι) (S : ι → Set Y) (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (V : Opens Y) (s : F.obj.obj (op V)) :
    ∑ i ∈ I, (HasIndicatorAction.act (F := F) (S i)).hom.app (op V) s =
      (HasIndicatorAction.act (F := F) (⋃ i ∈ I, S i)).hom.app (op V) s := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp [HasIndicatorAction.act_empty (F := F)]
  | insert a I ha ih =>
    rw [Finset.sum_insert ha, ih]
    have hD : Disjoint (S a) (⋃ i ∈ I, S i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (fun h => ha (h ▸ hi))
    have hU : (⋃ i ∈ insert a I, S i) = S a ∪ ⋃ i ∈ I, S i := by
      ext y; simp
    rw [hU, HasIndicatorAction.act_add (F := F) _ _ hD]
    rfl

open scoped Classical in
/-- Presheaf indicator action on `ASPresheaf Y q`. -/
noncomputable def asPreAct (Y : TopCat.{0}) (q : ℕ) (S : Set Y) :
    ASPresheaf Y q ⟶ ASPresheaf Y q where
  app _ := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun f => ⟨fun x => if (x 0).val ∈ S then f.1 x else 0,
      fun x j hx => by simp [f.2 x j hx]⟩)
    (fun f g => by apply Subtype.ext; funext x; by_cases h : (x 0).val ∈ S <;> simp [h])
  naturality _ _ _ := by
    ext f; rfl

open scoped Classical in
@[simp] lemma asPreAct_apply (Y : TopCat.{0}) (q : ℕ) (S : Set Y) (V : (Opens Y)ᵒᵖ)
    (f : (ASPresheaf Y q).obj V) (x : Fin (q + 1) → ↥V.unop) :
    ((asPreAct Y q S).app V f).1 x = if (x 0).val ∈ S then f.1 x else 0 := rfl

/-- `ASSheaf Y q` has an indicator action. -/
noncomputable instance instHasIndicatorActionAS (Y : TopCat.{0}) (q : ℕ) :
    HasIndicatorAction (ASSheaf Y q) where
  act S := (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).map (asPreAct Y q S)
  act_univ := by
    have : asPreAct Y q Set.univ = 𝟙 _ := by
      ext V f; apply Subtype.ext; funext x
      rw [asPreAct_apply]; simp; rfl
    rw [this]; exact (presheafToSheaf _ _).map_id _
  act_empty := by
    have : asPreAct Y q ∅ = 0 := by
      ext V f; apply Subtype.ext; funext x
      rw [asPreAct_apply]; simp; rfl
    rw [this]; exact (presheafToSheaf _ _).map_zero _ _
  act_add S T hdisj := by
    have : asPreAct Y q (S ∪ T) = asPreAct Y q S + asPreAct Y q T := by
      ext V f; apply Subtype.ext; funext x
      rw [asPreAct_apply]
      have hadd : ((asPreAct Y q S + asPreAct Y q T).app (op V) f).1 x =
          ((asPreAct Y q S).app (op V) f).1 x + ((asPreAct Y q T).app (op V) f).1 x := rfl
      rw [hadd, asPreAct_apply, asPreAct_apply]
      by_cases hS : (x 0).val ∈ S
      · have hT : (x 0).val ∉ T := Set.disjoint_left.mp hdisj hS
        simp [hS, hT]
      · by_cases hT : (x 0).val ∈ T <;> simp [hS, hT]
    rw [this]
    exact (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).map_add
      (f := asPreAct Y q S) (g := asPreAct Y q T)
  act_congr S T V hST s := by
    apply section_eq_of_germ_eq
    intro y hy
    let η := CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y q)
    have : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map η) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{0} _
    have hsurj : Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map η) :=
      (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map η)).addCommGroupIsoToAddEquiv.surjective
    obtain ⟨g, hg⟩ := hsurj ((shPre (ASSheaf Y q)).germ V y hy s)
    obtain ⟨W, hWy, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq (ASPresheaf Y q) g
    let actMap : Set Y → (ASSheaf Y q ⟶ ASSheaf Y q) := fun R =>
      (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).map (asPreAct Y q R)
    have hnat : ∀ R : Set Y,
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (actMap R).hom
          ((shPre (ASSheaf Y q)).germ V y hy s) =
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map η
          ((ASPresheaf Y q).germ W y hWy ((asPreAct Y q R).app (op W) f)) := by
      intro R
      rw [← hg]
      have hn := (sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).unit.naturality (asPreAct Y q R)
      have hst := ConcreteCategory.congr_hom
        (congrArg ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map) hn)
        ((ASPresheaf Y q).germ W y hWy f)
      rw [Functor.map_comp, Functor.map_comp] at hst
      have hg1 := TopCat.Presheaf.stalkFunctor_map_germ_apply W y hWy (asPreAct Y q R) f
      exact hst.symm.trans (congrArg ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map η) hg1)
    have hgl : ∀ (φ : ASSheaf Y q ⟶ ASSheaf Y q),
        (shPre (ASSheaf Y q)).germ V y hy (φ.hom.app (op V) s) =
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map φ.hom
          ((shPre (ASSheaf Y q)).germ V y hy s) := fun φ =>
      (TopCat.Presheaf.stalkFunctor_map_germ_apply V y hy φ.hom s).symm
    change (shPre (ASSheaf Y q)).germ V y hy ((actMap S).hom.app (op V) s) =
      (shPre (ASSheaf Y q)).germ V y hy ((actMap T).hom.app (op V) s)
    rw [hgl (actMap S), hgl (actMap T), hnat S, hnat T]
    congr 1
    let Z : Opens Y := W ⊓ V
    have hZy : y ∈ Z := ⟨hWy, hy⟩
    rw [← TopCat.Presheaf.germ_res_apply (ASPresheaf Y q) (homOfLE inf_le_left : Z ⟶ W) y hZy,
      ← TopCat.Presheaf.germ_res_apply (ASPresheaf Y q) (homOfLE inf_le_left : Z ⟶ W) y hZy]
    congr 1; apply Subtype.ext; funext x
    classical
    have hxV : (x 0).val ∈ V := (x 0).2.2
    change ((asPreAct Y q S).app (op W) f).1 (fun a => ⟨(x a).val, (x a).2.1⟩) =
      ((asPreAct Y q T).app (op W) f).1 (fun a => ⟨(x a).val, (x a).2.1⟩)
    rw [asPreAct_apply, asPreAct_apply]
    simp [hST (x 0).val hxV]

/-- Godement presheaf `V ↦ ∏_{y ∈ V} F_y`. -/
noncomputable def godementPre {Y : TopCat.{0}} (F : AbSh Y) :
    TopCat.Presheaf AddCommGrpCat.{0} Y where
  obj V := AddCommGrpCat.of ((y : ↥V.unop) → (shPre F).stalk y.val)
  map {_ _} i := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun s y => s ⟨y.val, i.unop.le y.2⟩) (fun _ _ => rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Godement sheaf `G^0(F)`. -/
noncomputable def godementSheaf {Y : TopCat.{0}} (F : AbSh Y) : AbSh Y :=
  ⟨godementPre F, (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (godementPre F)).mpr
    fun {ι} U sf hcompat => by
      have hex : ∀ y : ↥(iSup U), ∃ i : ι, y.val ∈ U i := fun y =>
        Opens.mem_iSup.mp y.2
      choose idx hidx using hex
      refine ⟨fun y => sf (idx y) ⟨y.val, hidx y⟩, ?_, ?_⟩
      · intro i
        funext z
        let y : ↥(iSup U) := ⟨z.val, Opens.mem_iSup.mpr ⟨i, z.2⟩⟩
        have hc := congrFun (hcompat (idx y) i) ⟨z.val, hidx y, z.2⟩
        exact hc
      · intro t ht
        funext y
        exact congrFun (ht (idx y)) ⟨y.val, hidx y⟩⟩

/-- Godement sheaf is flasque. -/
instance isFlasque_godementSheaf {Y : TopCat.{0}} (F : AbSh Y) :
    TopCat.Presheaf.IsFlasque (X := Y) (godementSheaf F).obj where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    classical
    refine ⟨fun y => if h : y.val ∈ V.unop then s ⟨y.val, h⟩ else 0, ?_⟩
    funext y
    change (if h : y.val ∈ V.unop then s ⟨y.val, h⟩ else 0) = s y
    rw [dif_pos y.2]

/-- Canonical inclusion `F ⟶ godementSheaf F`. -/
noncomputable def godementIncl {Y : TopCat.{0}} (F : AbSh Y) : F ⟶ godementSheaf F where
  hom :=
    { app := fun V => AddCommGrpCat.ofHom <| AddMonoidHom.mk'
        (fun s y => (shPre F).germ V.unop y.val y.2 s)
        (fun s t => funext fun y => map_add _ s t)
      naturality := fun V W i => by
        ext s; funext y
        exact TopCat.Presheaf.germ_res_apply (shPre F) i.unop y.val y.2 s }

instance godementIncl_mono {Y : TopCat.{0}} (F : AbSh Y) : Mono (godementIncl F) := by
  have : ∀ V, Mono ((godementIncl F).hom.app V) := fun V => by
    rw [AddCommGrpCat.mono_iff_injective]
    intro s t hst
    exact section_eq_of_germ_eq F fun x hx => congrFun hst ⟨x, hx⟩
  have hpre : Mono (godementIncl F).hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).mono_of_mono_map hpre

/-- `godementSheaf F` inherits `HasIndicatorAction` from `F`. -/
noncomputable instance instHasIndicatorActionGodement {Y : TopCat.{0}} (F : AbSh Y)
    [HasIndicatorAction F] : HasIndicatorAction (godementSheaf F) where
  act S :=
    { hom :=
        { app := fun V => AddCommGrpCat.ofHom <| AddMonoidHom.mk'
            (fun s y => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
              (HasIndicatorAction.act (F := F) S).hom (s y))
            (fun s t => funext fun y => map_add _ (s y) (t y))
          naturality := fun _ _ _ => rfl } }
  act_univ := by
    apply CategoryTheory.Sheaf.hom_ext
    ext V s; funext y
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
      (HasIndicatorAction.act (F := F) Set.univ).hom (s y) = s y
    rw [HasIndicatorAction.act_univ (F := F)]
    exact ConcreteCategory.congr_hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map_id _) (s y)
  act_empty := by
    apply CategoryTheory.Sheaf.hom_ext
    ext V s; funext y
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
      (HasIndicatorAction.act (F := F) ∅).hom (s y) = 0
    rw [HasIndicatorAction.act_empty (F := F)]
    exact ConcreteCategory.congr_hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map_zero _ _) (s y)
  act_add S T hdisj := by
    apply CategoryTheory.Sheaf.hom_ext
    ext V s; funext y
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
      (HasIndicatorAction.act (F := F) (S ∪ T)).hom (s y) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
        (HasIndicatorAction.act (F := F) S).hom (s y) +
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
        (HasIndicatorAction.act (F := F) T).hom (s y)
    rw [HasIndicatorAction.act_add (F := F) S T hdisj]
    exact ConcreteCategory.congr_hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map_add
        (f := (HasIndicatorAction.act (F := F) S).hom)
        (g := (HasIndicatorAction.act (F := F) T).hom)) (s y)
  act_congr S T V hST s := by
    funext y
    obtain ⟨W, hWy, t, ht⟩ := TopCat.Presheaf.exists_germ_eq (shPre F) (s y)
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
        (HasIndicatorAction.act (F := F) S).hom (s y) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
        (HasIndicatorAction.act (F := F) T).hom (s y)
    rw [← ht, TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply]
    let Z : Opens Y := W ⊓ V
    have hZy : y.val ∈ Z := ⟨hWy, y.2⟩
    rw [← TopCat.Presheaf.germ_res_apply (shPre F) (homOfLE inf_le_left : Z ⟶ W) y.val hZy,
      ← TopCat.Presheaf.germ_res_apply (shPre F) (homOfLE inf_le_left : Z ⟶ W) y.val hZy]
    congr 1
    have hnatS := ConcreteCategory.congr_hom
      ((HasIndicatorAction.act (F := F) S).hom.naturality (homOfLE inf_le_left : Z ⟶ W).op) t
    have hnatT := ConcreteCategory.congr_hom
      ((HasIndicatorAction.act (F := F) T).hom.naturality (homOfLE inf_le_left : Z ⟶ W).op) t
    calc (shPre F).map (homOfLE inf_le_left : Z ⟶ W).op ((HasIndicatorAction.act (F := F) S).hom.app (op W) t)
        = (HasIndicatorAction.act (F := F) S).hom.app (op Z) ((shPre F).map (homOfLE inf_le_left : Z ⟶ W).op t) := hnatS.symm
      _ = (HasIndicatorAction.act (F := F) T).hom.app (op Z) ((shPre F).map (homOfLE inf_le_left : Z ⟶ W).op t) :=
          HasIndicatorAction.act_congr S T Z (fun z hz => hST z hz.2) _
      _ = (shPre F).map (homOfLE inf_le_left : Z ⟶ W).op ((HasIndicatorAction.act (F := F) T).hom.app (op W) t) := hnatT

lemma godementIncl_act {Y : TopCat.{0}} (F : AbSh Y) [HasIndicatorAction F] (S : Set Y) :
    HasIndicatorAction.act (F := F) S ≫ godementIncl F =
      godementIncl F ≫ HasIndicatorAction.act (F := godementSheaf F) S := by
  apply CategoryTheory.Sheaf.hom_ext
  ext V s; funext y
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply V.unop y.val y.2
    (HasIndicatorAction.act (F := F) S).hom s).symm

/-- Cokernel of `godementIncl F` inherits `HasIndicatorAction`. -/
noncomputable instance instHasIndicatorActionGodementCoker {Y : TopCat.{0}} (F : AbSh Y)
    [HasIndicatorAction F] : HasIndicatorAction (cokernel (godementIncl F)) where
  act S := cokernel.desc (godementIncl F)
    (HasIndicatorAction.act (F := godementSheaf F) S ≫ cokernel.π (godementIncl F))
    (by
      rw [← Category.assoc, ← godementIncl_act F S, Category.assoc,
        cokernel.condition, Limits.comp_zero])
  act_univ := by
    apply coequalizer.hom_ext
    rw [cokernel.π_desc, HasIndicatorAction.act_univ (F := godementSheaf F), Category.id_comp,
      Category.comp_id]
  act_empty := by
    apply coequalizer.hom_ext
    rw [cokernel.π_desc, HasIndicatorAction.act_empty (F := godementSheaf F),
      Limits.zero_comp, Limits.comp_zero]
  act_add S T hdisj := by
    apply coequalizer.hom_ext
    rw [cokernel.π_desc, HasIndicatorAction.act_add (F := godementSheaf F) S T hdisj,
      Preadditive.add_comp, Preadditive.comp_add, cokernel.π_desc, cokernel.π_desc]
  act_congr S T V hST s := by
    apply section_eq_of_germ_eq
    intro y hy
    have hsurj : Function.Surjective
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (cokernel.π (godementIncl F)).hom) :=
      (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
        ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := Y) (cokernel.π (godementIncl F))).mpr
          (inferInstance : Epi (cokernel.π (godementIncl F)))) y
    obtain ⟨w, hw⟩ := hsurj ((shPre (cokernel (godementIncl F))).germ V y hy s)
    obtain ⟨W, hWy, t, ht⟩ := TopCat.Presheaf.exists_germ_eq (godementSheaf F).obj w
    have hnat : ∀ R : Set Y,
        (shPre (cokernel (godementIncl F))).germ V y hy
          ((cokernel.desc (godementIncl F)
            (HasIndicatorAction.act (F := godementSheaf F) R ≫ cokernel.π (godementIncl F))
            (by rw [← Category.assoc, ← godementIncl_act F R, Category.assoc,
                  cokernel.condition, Limits.comp_zero])).hom.app (op V) s) =
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (cokernel.π (godementIncl F)).hom
          (TopCat.Presheaf.germ (godementSheaf F).obj W y hWy
            ((HasIndicatorAction.act (F := godementSheaf F) R).hom.app (op W) t)) := by
      intro R
      rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply, ← hw, ← ht]
      have hπd : cokernel.π (godementIncl F) ≫
          cokernel.desc (godementIncl F)
            (HasIndicatorAction.act (F := godementSheaf F) R ≫ cokernel.π (godementIncl F))
            (by rw [← Category.assoc, ← godementIncl_act F R, Category.assoc,
                  cokernel.condition, Limits.comp_zero]) =
          HasIndicatorAction.act (F := godementSheaf F) R ≫ cokernel.π (godementIncl F) :=
        cokernel.π_desc _ _ _
      have hcomm : (cokernel.π (godementIncl F)).hom ≫
          (cokernel.desc (godementIncl F)
            (HasIndicatorAction.act (F := godementSheaf F) R ≫ cokernel.π (godementIncl F))
            (by rw [← Category.assoc, ← godementIncl_act F R, Category.assoc,
                  cokernel.condition, Limits.comp_zero])).hom =
          (HasIndicatorAction.act (F := godementSheaf F) R).hom ≫
          (cokernel.π (godementIncl F)).hom :=
        congrArg (fun k : godementSheaf F ⟶ cokernel (godementIncl F) => k.hom) hπd
      have hst := ConcreteCategory.congr_hom
        (congrArg ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map) hcomm)
        (TopCat.Presheaf.germ (godementSheaf F).obj W y hWy t)
      rw [Functor.map_comp, Functor.map_comp] at hst
      have hg1 := TopCat.Presheaf.stalkFunctor_map_germ_apply W y hWy
        (HasIndicatorAction.act (F := godementSheaf F) R).hom t
      exact hst.trans (congrArg
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (cokernel.π (godementIncl F)).hom) hg1)
    rw [hnat S, hnat T]
    congr 1
    let Z : Opens Y := W ⊓ V
    have hZy : y ∈ Z := ⟨hWy, hy⟩
    rw [← TopCat.Presheaf.germ_res_apply (godementSheaf F).obj (homOfLE inf_le_left : Z ⟶ W) y hZy,
      ← TopCat.Presheaf.germ_res_apply (godementSheaf F).obj (homOfLE inf_le_left : Z ⟶ W) y hZy]
    congr 1
    have hnatS := ConcreteCategory.congr_hom
      ((HasIndicatorAction.act (F := godementSheaf F) S).hom.naturality (homOfLE inf_le_left : Z ⟶ W).op) t
    have hnatT := ConcreteCategory.congr_hom
      ((HasIndicatorAction.act (F := godementSheaf F) T).hom.naturality (homOfLE inf_le_left : Z ⟶ W).op) t
    calc (godementSheaf F).obj.map (homOfLE inf_le_left : Z ⟶ W).op
            ((HasIndicatorAction.act (F := godementSheaf F) S).hom.app (op W) t)
        = (HasIndicatorAction.act (F := godementSheaf F) S).hom.app (op Z)
            ((godementSheaf F).obj.map (homOfLE inf_le_left : Z ⟶ W).op t) := hnatS.symm
      _ = (HasIndicatorAction.act (F := godementSheaf F) T).hom.app (op Z)
            ((godementSheaf F).obj.map (homOfLE inf_le_left : Z ⟶ W).op t) :=
          HasIndicatorAction.act_congr S T Z (fun z hz => hST z hz.2) _
      _ = (godementSheaf F).obj.map (homOfLE inf_le_left : Z ⟶ W).op
            ((HasIndicatorAction.act (F := godementSheaf F) T).hom.app (op W) t) := hnatT

/-- Helper: given an open cover `{U i}` of a paracompact normal space `Y`, obtain a
    locally finite open cover `{W i}` with `closure (W i) ⊆ U i` and a pairwise disjoint
    partition `{S i}` with `S i ⊆ W i`. -/
lemma exists_lf_disjoint_partition {Y : Type} [TopologicalSpace Y] [NormalSpace Y]
    [ParacompactSpace Y] {ι : Type} (U : ι → Set Y) (hUo : ∀ i, IsOpen (U i))
    (hUcov : ⋃ i, U i = Set.univ) :
    ∃ (W S : ι → Set Y),
      (∀ i, IsOpen (W i)) ∧
      LocallyFinite W ∧
      (∀ i, closure (W i) ⊆ U i) ∧
      (⋃ i, W i = Set.univ) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, S i ⊆ W i) ∧
      (⋃ i, S i = Set.univ) ∧
      (∀ (I : Finset ι) (y : Y), (∀ i, y ∈ W i → i ∈ I) → y ∈ ⋃ i ∈ I, S i) := by
  obtain ⟨ρ, hρsub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hUo (hUcov ▸ le_rfl)
  let W : ι → Set Y := fun i => { y | 0 < ρ i y }
  have hWo : ∀ i, IsOpen (W i) := fun i => isOpen_lt continuous_const (ρ i).continuous
  have hWsupp : ∀ i, W i = Function.support (ρ i) := fun i => by
    ext y; simp [W, Function.mem_support, lt_iff_le_and_ne, ρ.nonneg i y, ne_comm]
  have hWcl : ∀ i, closure (W i) ⊆ U i := fun i => by
    rw [hWsupp i]; exact hρsub i
  have hWlf : LocallyFinite W := ρ.locallyFinite_tsupport.subset fun i => by
    rw [hWsupp i]; exact subset_closure
  have hWcov : ⋃ i, W i = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, W, Set.mem_ofPred_eq]
    by_contra h
    push Not at h
    have h0 : ∀ i, ρ i y = 0 := fun i => le_antisymm (h i) (ρ.nonneg i y)
    have h1 := ρ.sum_eq_one (Set.mem_univ y)
    simp [h0] at h1
  let r : ι → ι → Prop := WellOrderingRel
  let S : ι → Set Y := fun i => W i \ ⋃ (j : ι) (_ : r j i), W j
  have hSsub : ∀ i, S i ⊆ W i := fun _ _ h => h.1
  have hSdisj : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    rcases trichotomous_of r i j with hlt | heq | hgt
    · exact hyj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hyi.1⟩)
    · exact hij heq
    · exact hyi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hyj.1⟩)
  have hScov_fin : ∀ (I : Finset ι) (y : Y), (∀ i, y ∈ W i → i ∈ I) → y ∈ ⋃ i ∈ I, S i := by
    intro I y hI
    have hne : { i | y ∈ W i }.Nonempty := by
      have : y ∈ ⋃ i, W i := hWcov ▸ Set.mem_univ y
      exact Set.mem_iUnion.mp this
    let wf : WellFounded r := IsWellFounded.wf
    let i₀ := wf.min { i | y ∈ W i } hne
    have hi₀W : y ∈ W i₀ := wf.min_mem { i | y ∈ W i } hne
    have hi₀S : y ∈ S i₀ := ⟨hi₀W, fun h => by
      obtain ⟨j, hji, hjW⟩ := Set.mem_iUnion₂.mp h
      exact wf.not_lt_min { i | y ∈ W i } hjW hji⟩
    exact Set.mem_iUnion₂.mpr ⟨i₀, hI i₀ hi₀W, hi₀S⟩
  have hScov : ⋃ i, S i = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hne : { i | y ∈ W i }.Nonempty := Set.mem_iUnion.mp (hWcov ▸ Set.mem_univ y)
    let wf : WellFounded r := IsWellFounded.wf
    let i₀ := wf.min { i | y ∈ W i } hne
    exact ⟨i₀, wf.min_mem { i | y ∈ W i } hne, fun h => by
      obtain ⟨j, hji, hjW⟩ := Set.mem_iUnion₂.mp h
      exact wf.not_lt_min { i | y ∈ W i } hjW hji⟩
  exact ⟨W, S, hWo, hWlf, hWcl, hWcov, hSdisj, hSsub, hScov, hScov_fin⟩

/-- On a paracompact normal space, `godementSheaf F(⊤) → cokernel (godementIncl F)(⊤)` is surjective. -/
lemma epi_godement_cokernel {Y : TopCat.{0}} [NormalSpace Y] [ParacompactSpace Y]
    (F : AbSh Y) [HasIndicatorAction F] :
    Function.Surjective ((cokernel.π (godementIncl F)).hom.app (op (⊤ : Opens Y))) := by
  intro s
  let π := cokernel.π (godementIncl F)
  have hloc : ∀ y : Y, ∃ (U : Opens Y), y ∈ U ∧ ∃ t : (godementSheaf F).obj.obj (op U),
      π.hom.app (op U) t = (shPre (cokernel (godementIncl F))).map (homOfLE le_top).op s := by
    intro y
    have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
      ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := Y) π).mpr
        (inferInstance : Epi (cokernel.π (godementIncl F)))) y
    obtain ⟨w, hw⟩ := hsurj ((shPre (cokernel (godementIncl F))).germ ⊤ y (Set.mem_univ y) s)
    obtain ⟨U₀, hU₀y, t₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq (godementSheaf F).obj w
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hw
    obtain ⟨U, hUy, iU₀, _, heq⟩ := TopCat.Presheaf.germ_eq (shPre (cokernel (godementIncl F)))
      y hU₀y (Set.mem_univ y) (π.hom.app (op U₀) t₀) s hw
    refine ⟨U, hUy, (godementSheaf F).obj.map iU₀.op t₀, ?_⟩
    have hnat := ConcreteCategory.congr_hom (π.hom.naturality iU₀.op) t₀
    exact hnat.trans heq
  choose U hUy t₀ ht₀ using hloc
  obtain ⟨W, S, hWo, hWlf, hWcl, hWcov, hSdisj, hSsub, _, hScov_fin⟩ :=
    exists_lf_disjoint_partition (fun y => (U y).1) (fun y => (U y).isOpen)
      (by ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨y, hUy y⟩)
  classical
  have hcl_lf : LocallyFinite (fun i => closure (W i)) := fun z => by
    obtain ⟨u, hu, hufin⟩ := hWlf z
    obtain ⟨v, hvsub, hvopen, hvz⟩ := mem_nhds_iff.mp hu
    refine ⟨v, hvopen.mem_nhds hvz, hufin.subset fun i hi => ?_⟩
    obtain ⟨w, hwcl, hwv⟩ := hi
    obtain ⟨w', hw'v, hw'W⟩ := mem_closure_iff.mp hwcl v hvopen hwv
    exact ⟨w', hw'W, hvsub hw'v⟩
  let t : (godementSheaf F).obj.obj (op (⊤ : Opens Y)) := fun z =>
    ∑ i ∈ (hcl_lf.point_finite z.val).toFinset,
      if hz : z.val ∈ U i then
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
          (HasIndicatorAction.act (F := F) (S i)).hom (t₀ i ⟨z.val, hz⟩)
      else 0
  refine ⟨t, ?_⟩
  apply section_eq_of_germ_eq
  intro y _
  obtain ⟨t₀_nhds, ht₀_mem, ht₀_fin⟩ := hcl_lf y
  obtain ⟨V₀, hV₀sub, hV₀open, hV₀y⟩ := mem_nhds_iff.mp ht₀_mem
  have hV₀fin : { i | (closure (W i) ∩ V₀).Nonempty }.Finite :=
    ht₀_fin.subset fun i hi => hi.mono (Set.inter_subset_inter_right _ hV₀sub)
  let I : Finset Y := hV₀fin.toFinset.filter fun i => y ∈ closure (W i)
  have hI_mem : ∀ i, i ∈ I ↔ y ∈ closure (W i) ∧ (closure (W i) ∩ V₀).Nonempty := by
    intro i; simp [I, Set.Finite.mem_toFinset, and_comm]
  let Vset : Set Y := V₀ ∩ (⋂ i ∈ I, (U i).1) ∩
    (⋂ i ∈ hV₀fin.toFinset \ I, (closure (W i))ᶜ)
  have hVopen : IsOpen Vset :=
    (hV₀open.inter (isOpen_biInter_finset fun i _ => (U i).isOpen)).inter
      (isOpen_biInter_finset fun i _ => isClosed_closure.isOpen_compl)
  have hVy : y ∈ Vset := by
    refine ⟨⟨hV₀y, Set.mem_iInter₂.mpr fun i hi => hWcl i ((hI_mem i).mp hi).1⟩,
      Set.mem_iInter₂.mpr fun i hi => ?_⟩
    simp only [Finset.mem_sdiff, Set.Finite.mem_toFinset, I, Finset.mem_filter, not_and] at hi
    exact hi.2 hi.1
  let V : Opens Y := ⟨Vset, hVopen⟩
  have hV_sub_U : ∀ i ∈ I, V ≤ U i := fun i hi z hz =>
    Set.mem_iInter₂.mp hz.1.2 i hi
  have hV_cl : ∀ z ∈ V, ∀ i, z ∈ closure (W i) → i ∈ I := by
    intro z hz i hicl
    have hiF : i ∈ hV₀fin.toFinset := hV₀fin.mem_toFinset.mpr ⟨z, hicl, hz.1.1⟩
    by_contra hni
    exact Set.mem_iInter₂.mp hz.2 i (Finset.mem_sdiff.mpr ⟨hiF, hni⟩) hicl
  have hV_cov : ∀ z ∈ V, z ∈ ⋃ i ∈ I, S i := fun z hz =>
    hScov_fin I z fun i hiW => hV_cl z hz i (subset_closure hiW)
  have hact_zero_of_not_mem_cl : ∀ (z : Y) (i : Y), z ∉ closure (W i) →
      ∀ w : (shPre F).stalk z,
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map
          (HasIndicatorAction.act (F := F) (S i)).hom w = 0 := by
    intro z i hz w
    obtain ⟨O, hOz, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq (shPre F) w
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    let Z : Opens Y := O ⊓ ⟨(closure (W i))ᶜ, isClosed_closure.isOpen_compl⟩
    have hZz : z ∈ Z := ⟨hOz, hz⟩
    rw [← TopCat.Presheaf.germ_res_apply (shPre F) (homOfLE inf_le_left : Z ⟶ O) z hZz]
    have hn := ConcreteCategory.congr_hom
      ((HasIndicatorAction.act (F := F) (S i)).hom.naturality (homOfLE inf_le_left : Z ⟶ O).op) a
    have hcongr : (HasIndicatorAction.act (F := F) (S i)).hom.app (op Z)
        ((shPre F).map (homOfLE inf_le_left : Z ⟶ O).op a) = 0 := by
      have h := HasIndicatorAction.act_congr (F := F) (S i) ∅ Z
        (fun x hx => ⟨fun hxS => absurd (subset_closure (hSsub i hxS)) hx.2, False.elim⟩)
        ((shPre F).map (homOfLE inf_le_left : Z ⟶ O).op a)
      exact h.trans (ConcreteCategory.congr_hom
        (congrArg (fun k : F ⟶ F => k.hom.app (op Z)) (HasIndicatorAction.act_empty (F := F))) _)
    exact (congrArg ((shPre F).germ Z z hZz) (hn.symm.trans hcongr)).trans (map_zero _)
  have hres : (shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op
      (π.hom.app (op ⊤) t) =
      (shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op s := by
    have hpi_nat := ConcreteCategory.congr_hom (π.hom.naturality (homOfLE le_top : V ⟶ ⊤).op) t
    rw [show (shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op
        (π.hom.app (op ⊤) t) =
        π.hom.app (op V) ((godementSheaf F).obj.map (homOfLE le_top : V ⟶ ⊤).op t) from hpi_nat.symm]
    have ht' : (godementSheaf F).obj.map (homOfLE le_top : V ⟶ ⊤).op t =
      ∑ i ∈ I.attach, (HasIndicatorAction.act (F := godementSheaf F) (S i.1)).hom.app (op V)
        ((godementSheaf F).obj.map (homOfLE (hV_sub_U i.1 i.2) : V ⟶ U i.1).op (t₀ i.1)) := by
      funext z
      have hsum_eval : ∀ (J : Finset I) (g : I → (godementSheaf F).obj.obj (op V)),
          (∑ i ∈ J, g i) z = ∑ i ∈ J, g i z := by
        intro J g
        induction J using Finset.induction_on with
        | empty => rfl
        | insert a J ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg (_ + ·) ih
      have hsub : (hcl_lf.point_finite z.val).toFinset ⊆ I := fun i hi =>
        hV_cl z.val z.2 i ((hcl_lf.point_finite z.val).mem_toFinset.mp hi)
      refine Eq.trans ?_ (hsum_eval I.attach _).symm
      have hs1 : ∑ i ∈ (hcl_lf.point_finite z.val).toFinset,
            (if hz : z.val ∈ U i then
              (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
                (HasIndicatorAction.act (F := F) (S i)).hom (t₀ i ⟨z.val, hz⟩)
            else 0) =
          ∑ i ∈ I,
            (if hz : z.val ∈ U i then
              (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
                (HasIndicatorAction.act (F := F) (S i)).hom (t₀ i ⟨z.val, hz⟩)
            else 0) :=
        Finset.sum_subset hsub fun i _ hi => by
          split_ifs with hz
          · exact hact_zero_of_not_mem_cl z.val i
              (fun h => hi ((hcl_lf.point_finite z.val).mem_toFinset.mpr h)) _
          · rfl
      have hs2 : ∑ i ∈ I,
            (if hz : z.val ∈ U i then
              (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
                (HasIndicatorAction.act (F := F) (S i)).hom (t₀ i ⟨z.val, hz⟩)
            else 0) =
          ∑ i ∈ I.attach,
            (if hz : z.val ∈ U i.1 then
              (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
                (HasIndicatorAction.act (F := F) (S i.1)).hom (t₀ i.1 ⟨z.val, hz⟩)
            else 0) :=
        (Finset.sum_attach I (fun i =>
          if hz : z.val ∈ U i then
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
              (HasIndicatorAction.act (F := F) (S i)).hom (t₀ i ⟨z.val, hz⟩)
          else 0)).symm
      have hs3 : ∑ i ∈ I.attach,
            (if hz : z.val ∈ U i.1 then
              (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
                (HasIndicatorAction.act (F := F) (S i.1)).hom (t₀ i.1 ⟨z.val, hz⟩)
            else 0) =
          ∑ i ∈ I.attach,
            ((HasIndicatorAction.act (F := godementSheaf F) (S i.1)).hom.app (op V)
              ((godementSheaf F).obj.map (homOfLE (hV_sub_U i.1 i.2) : V ⟶ U i.1).op (t₀ i.1))) z :=
        Finset.sum_congr rfl fun i _ => by rw [dif_pos (hV_sub_U i.1 i.2 z.2)]; rfl
      exact hs1.trans (hs2.trans hs3)
    calc π.hom.app (op V) ((godementSheaf F).obj.map (homOfLE le_top : V ⟶ ⊤).op t)
        = ∑ i ∈ I.attach, π.hom.app (op V)
            ((HasIndicatorAction.act (F := godementSheaf F) (S i.1)).hom.app (op V)
              ((godementSheaf F).obj.map (homOfLE (hV_sub_U i.1 i.2) : V ⟶ U i.1).op (t₀ i.1))) := by
            rw [ht', map_sum]
      _ = ∑ i ∈ I.attach, (HasIndicatorAction.act (F := cokernel (godementIncl F)) (S i.1)).hom.app (op V)
            (π.hom.app (op V) ((godementSheaf F).obj.map (homOfLE (hV_sub_U i.1 i.2) : V ⟶ U i.1).op (t₀ i.1))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hπd : cokernel.π (godementIncl F) ≫
                HasIndicatorAction.act (F := cokernel (godementIncl F)) (S i.1) =
                HasIndicatorAction.act (F := godementSheaf F) (S i.1) ≫
                  cokernel.π (godementIncl F) :=
              cokernel.π_desc _ _ _
            exact (ConcreteCategory.congr_hom
              (congrArg (fun k : godementSheaf F ⟶ cokernel (godementIncl F) => k.hom.app (op V)) hπd) _).symm
      _ = ∑ i ∈ I.attach, (HasIndicatorAction.act (F := cokernel (godementIncl F)) (S i.1)).hom.app (op V)
            ((shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op s) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            have hn := ConcreteCategory.congr_hom (π.hom.naturality (homOfLE (hV_sub_U i.1 i.2) : V ⟶ U i.1).op) (t₀ i.1)
            exact hn.trans <| (congrArg _ (ht₀ i.1)).trans <| by
              change ((shPre _).map (homOfLE le_top : U i.1 ⟶ ⊤).op ≫ (shPre _).map (homOfLE (hV_sub_U i.1 i.2) : V ⟶ U i.1).op) s = _
              rw [← (shPre _).map_comp]; rfl
      _ = ∑ i ∈ I, (HasIndicatorAction.act (F := cokernel (godementIncl F)) (S i)).hom.app (op V)
            ((shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op s) :=
            Finset.sum_attach I (fun i =>
              (HasIndicatorAction.act (F := cokernel (godementIncl F)) (S i)).hom.app (op V)
                ((shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op s))
      _ = (HasIndicatorAction.act (F := cokernel (godementIncl F)) (⋃ i ∈ I, S i)).hom.app (op V)
            ((shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op s) :=
            act_sum_finset _ I S hSdisj V _
      _ = (HasIndicatorAction.act (F := cokernel (godementIncl F)) Set.univ).hom.app (op V)
            ((shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op s) :=
            HasIndicatorAction.act_congr _ _ V (fun z hz => by simp [hV_cov z hz]) _
      _ = (shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op s := by
            rw [HasIndicatorAction.act_univ]; rfl
  rw [← TopCat.Presheaf.germ_res_apply (shPre (cokernel (godementIncl F))) (homOfLE le_top : V ⟶ ⊤) y hVy,
    ← TopCat.Presheaf.germ_res_apply (shPre (cokernel (godementIncl F))) (homOfLE le_top : V ⟶ ⊤) y hVy]
  exact congrArg _ hres

/-- Every sheaf with `HasIndicatorAction` on a paracompact normal space is acyclic. -/
theorem subsingleton_H_of_indicatorAction {Y : TopCat.{0}} [NormalSpace Y] [ParacompactSpace Y] :
    ∀ (k : ℕ) (F : AbSh Y) [HasIndicatorAction F], Subsingleton (F.H (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro F hF
    let ι := godementIncl F
    let S : ShortComplex (AbSh Y) :=
      ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have : TopCat.Presheaf.IsFlasque (X := Y) (godementSheaf F).obj := inferInstance
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ (constZ Y) hS x
      ((subsingleton_H_of_isFlasque (X := Y) 0 (godementSheaf F)).elim _ 0) (n₀ := 0) rfl
    obtain ⟨t, ht⟩ := epi_godement_cokernel F (H_zero_equiv S.X₃ y)
    let y' : Abelian.Ext (constZ Y) S.X₂ 0 := (H_zero_equiv S.X₂).symm t
    have hy' : y'.comp (Abelian.Ext.mk₀ S.g) (zero_add 0) = y := by
      apply (H_zero_equiv S.X₃).injective
      rw [H_zero_equiv_naturality S.g y']
      dsimp only [y']
      rw [AddEquiv.apply_symm_apply]
      exact ht
    rw [← hy, ← hy', Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass]
    exact Abelian.Ext.comp_zero _ _ _ _ _
  | succ k ih =>
    intro F hF
    let ι := godementIncl F
    let S : ShortComplex (AbSh Y) :=
      ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have : TopCat.Presheaf.IsFlasque (X := Y) (godementSheaf F).obj := inferInstance
    exact subsingleton_ext_X₁_of_ext_X₂_X₃ (constZ Y) hS (k + 1)
      (subsingleton_H_of_isFlasque (X := Y) (k + 1) (godementSheaf F)) (ih (cokernel ι))

/-! ### Section 5: Global sections of `ASSheaf` and acyclic resolution dimension shifting -/

/-- A cochain `f` on `Y` is locally zero if every point has a neighborhood on which `f` vanishes. -/
def LocallyZero (Y : TopCat.{0}) (q : ℕ) (f : ASGroup ↥Y q) : Prop :=
  ∀ y : Y, ∃ (W : Opens Y), y ∈ W ∧ ∀ x : Fin (q + 1) → ↥W, f.1 (fun a => (x a).val) = 0

/-- Global cochain lifted to `⊤ : Opens Y`. -/
def toTopAS {Y : TopCat.{0}} {q : ℕ} (f : ASGroup ↥Y q) : ASGroup ↥(⊤ : Opens Y) q :=
  ⟨fun x => f.1 (fun a => (x a).val), fun _ j hx => f.2 _ j (congrArg Subtype.val hx)⟩

/-- Global sections of `ASSheaf Y q` are surjective from `ASGroup ↥Y q` with kernel `LocallyZero`. -/
lemma globalSections_as_ker {Y : TopCat.{0}} (q : ℕ) (f : ASGroup ↥Y q) :
    ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y q)).app (op ⊤))
      (toTopAS f) = 0 ↔ LocallyZero Y q f := by
  let η := CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y q)
  constructor
  · intro hf y
    have : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map η) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{0} _
    have h0 : (ASPresheaf Y q).germ ⊤ y (Set.mem_univ y) (toTopAS f) = 0 := by
      let e := (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map η)).addCommGroupIsoToAddEquiv
      apply e.injective
      have h1 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map η
          ((ASPresheaf Y q).germ ⊤ y (Set.mem_univ y) (toTopAS f)) = 0 :=
        (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ y (Set.mem_univ y) η (toTopAS f)).trans
          ((congrArg (fun x => ((shPre (ASSheaf Y q)).germ ⊤ y (Set.mem_univ y)) x) hf).trans
            (map_zero (AddCommGrpCat.Hom.hom ((shPre (ASSheaf Y q)).germ ⊤ y (Set.mem_univ y)))))
      exact h1.trans (map_zero e).symm
    obtain ⟨W, hWy, _, _, heq⟩ := TopCat.Presheaf.germ_eq (ASPresheaf Y q) y (Set.mem_univ y) (Set.mem_univ y)
      (toTopAS f) (0 : (ASPresheaf Y q).obj (op ⊤)) (h0.trans (map_zero _).symm)
    exact ⟨W, hWy, fun x => congrFun (congrArg Subtype.val heq) x⟩
  · intro hloc
    apply section_eq_of_germ_eq
    intro y _
    obtain ⟨W, hWy, hW0⟩ := hloc y
    have hres0 : (ASPresheaf Y q).map (homOfLE le_top : W ⟶ ⊤).op (toTopAS f) = 0 :=
      Subtype.ext (funext hW0)
    have hnat := ConcreteCategory.congr_hom (η.naturality (homOfLE le_top : W ⟶ ⊤).op) (toTopAS f)
    have hm : (shPre (ASSheaf Y q)).map (homOfLE le_top : W ⟶ ⊤).op (η.app (op ⊤) (toTopAS f)) = 0 := by
      exact hnat.symm.trans ((congrArg (η.app (op W)) hres0).trans (map_zero _))
    calc (shPre (ASSheaf Y q)).germ ⊤ y (Set.mem_univ y) (η.app (op ⊤) (toTopAS f))
        = (shPre (ASSheaf Y q)).germ W y hWy
            ((shPre (ASSheaf Y q)).map (homOfLE le_top : W ⟶ ⊤).op (η.app (op ⊤) (toTopAS f))) :=
          (TopCat.Presheaf.germ_res_apply (shPre (ASSheaf Y q)) (homOfLE le_top : W ⟶ ⊤) y hWy _).symm
      _ = 0 := (congrArg _ hm).trans (map_zero _)
      _ = (shPre (ASSheaf Y q)).germ ⊤ y (Set.mem_univ y) 0 := (map_zero _).symm

lemma globalSections_as_surj {Y : TopCat.{0}} [NormalSpace Y] [ParacompactSpace Y]
    (q : ℕ) (s : (ASSheaf Y q).obj.obj (op ⊤)) :
    ∃ f : ASGroup ↥Y q,
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y q)).app (op ⊤))
        (toTopAS f) = s := by
  let η := CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y q)
  have hloc : ∀ y : Y, ∃ (U : Opens Y), y ∈ U ∧ ∃ f : (ASPresheaf Y q).obj (op U),
      η.app (op U) f = (shPre (ASSheaf Y q)).map (homOfLE le_top).op s := by
    intro y
    have : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map η) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{0} _
    have hsurj := (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map η)).addCommGroupIsoToAddEquiv.surjective
    obtain ⟨g, hg⟩ := hsurj ((shPre (ASSheaf Y q)).germ ⊤ y (Set.mem_univ y) s)
    obtain ⟨U₀, hU₀y, f₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq (ASPresheaf Y q) g
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map η
        ((ASPresheaf Y q).germ U₀ y hU₀y f₀) =
      (shPre (ASSheaf Y q)).germ ⊤ y (Set.mem_univ y) s at hg
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hg
    obtain ⟨U, hUy, iU₀, _, heq⟩ := TopCat.Presheaf.germ_eq (shPre (ASSheaf Y q))
      y hU₀y (Set.mem_univ y) (η.app (op U₀) f₀) s hg
    refine ⟨U, hUy, (ASPresheaf Y q).map iU₀.op f₀, ?_⟩
    exact (ConcreteCategory.congr_hom (η.naturality iU₀.op) f₀).trans heq
  choose U hUy f₀ hf₀ using hloc
  obtain ⟨W, S, hWo, hWlf, hWcl, _, _, hSsub, _, hScov_fin⟩ :=
    exists_lf_disjoint_partition (fun y => (U y).1) (fun y => (U y).isOpen)
      (by ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨y, hUy y⟩)
  classical
  let f : (Fin (q + 1) → ↥Y) → ℤ := fun x =>
    if h : ∃ i, x 0 ∈ S i then
      let i := h.choose
      if hmem : ∀ a, x a ∈ U i then (f₀ i).1 (fun a => ⟨x a, hmem a⟩) else 0
    else 0
  have hfdeg : Degenerate f := by
    intro x j hx
    dsimp [f]
    split_ifs with h hmem
    · exact (f₀ h.choose).2 _ j (Subtype.ext hx)
    · rfl
    · rfl
  refine ⟨⟨f, hfdeg⟩, ?_⟩
  apply section_eq_of_germ_eq
  intro y _
  obtain ⟨t₀_nhds, ht₀_mem, ht₀_fin⟩ := hWlf y
  obtain ⟨V₀, hV₀sub, hV₀open, hV₀y⟩ := mem_nhds_iff.mp ht₀_mem
  have hV₀fin : { i | (W i ∩ V₀).Nonempty }.Finite :=
    ht₀_fin.subset fun i hi => hi.mono (Set.inter_subset_inter_right _ hV₀sub)
  let I : Finset Y := hV₀fin.toFinset.filter fun i => y ∈ closure (W i)
  have hI_mem : ∀ i, i ∈ I ↔ y ∈ closure (W i) ∧ (W i ∩ V₀).Nonempty := by
    intro i; simp [I, Set.Finite.mem_toFinset, and_comm]
  have hI_ne : I.Nonempty := by
    have hcov := hScov_fin hV₀fin.toFinset y (fun i hiW => hV₀fin.mem_toFinset.mpr ⟨y, hiW, hV₀y⟩)
    obtain ⟨i, _, hiS⟩ := Set.mem_iUnion₂.mp hcov
    have hiW : y ∈ W i := hSsub i hiS
    exact ⟨i, (hI_mem i).mpr ⟨subset_closure hiW, ⟨y, hiW, hV₀y⟩⟩⟩
  let i₀ : Y := hI_ne.choose
  have hi₀I : i₀ ∈ I := hI_ne.choose_spec
  have hy_Ui : ∀ i ∈ I, y ∈ U i := fun i hi => hWcl i ((hI_mem i).mp hi).1
  have hpair : ∀ i ∈ I, ∃ (O : Opens Y) (_ : y ∈ O) (hOi : O ≤ U i) (hOi₀ : O ≤ U i₀),
      ∀ x : Fin (q + 1) → ↥O,
        (f₀ i).1 (fun a => ⟨(x a).val, hOi (x a).2⟩) =
        (f₀ i₀).1 (fun a => ⟨(x a).val, hOi₀ (x a).2⟩) := by
    intro i hi
    have : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map η) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{0} _
    have hge : (shPre (ASSheaf Y q)).germ (U i) y (hy_Ui i hi) (η.app (op (U i)) (f₀ i)) =
        (shPre (ASSheaf Y q)).germ (U i₀) y (hy_Ui i₀ hi₀I) (η.app (op (U i₀)) (f₀ i₀)) := by
      rw [hf₀ i, hf₀ i₀]
      rw [TopCat.Presheaf.germ_res_apply (shPre (ASSheaf Y q)) (homOfLE le_top : U i ⟶ ⊤) y (hy_Ui i hi) s,
        TopCat.Presheaf.germ_res_apply (shPre (ASSheaf Y q)) (homOfLE le_top : U i₀ ⟶ ⊤) y (hy_Ui i₀ hi₀I) s]
    have hpre_eq : (ASPresheaf Y q).germ (U i) y (hy_Ui i hi) (f₀ i) =
        (ASPresheaf Y q).germ (U i₀) y (hy_Ui i₀ hi₀I) (f₀ i₀) := by
      apply (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map η)).addCommGroupIsoToAddEquiv.injective
      have hn1 := TopCat.Presheaf.stalkFunctor_map_germ_apply (U i) y (hy_Ui i hi) η (f₀ i)
      have hn2 := TopCat.Presheaf.stalkFunctor_map_germ_apply (U i₀) y (hy_Ui i₀ hi₀I) η (f₀ i₀)
      exact hn1.trans (hge.trans hn2.symm)
    obtain ⟨O, hOy, hOi, hOi₀, heq⟩ := TopCat.Presheaf.germ_eq (ASPresheaf Y q) y
      (hy_Ui i hi) (hy_Ui i₀ hi₀I) (f₀ i) (f₀ i₀) hpre_eq
    exact ⟨O, hOy, hOi.le, hOi₀.le, fun x => congrFun (congrArg Subtype.val heq) x⟩
  choose O hOy hOUi hOUi₀ hOeq using hpair
  let Vset : Set Y := V₀ ∩ (⋂ i ∈ I, (U i).1) ∩
    (⋂ i ∈ hV₀fin.toFinset \ I, (closure (W i))ᶜ) ∩
    (⋂ i ∈ I.attach, (O i.1 i.2).1)
  have hVopen : IsOpen Vset :=
    ((hV₀open.inter (isOpen_biInter_finset fun i _ => (U i).isOpen)).inter
      (isOpen_biInter_finset fun i _ => isClosed_closure.isOpen_compl)).inter
      (isOpen_biInter_finset fun i _ => (O i.1 i.2).isOpen)
  have hVy : y ∈ Vset := by
    refine ⟨⟨⟨hV₀y, Set.mem_iInter₂.mpr hy_Ui⟩, Set.mem_iInter₂.mpr fun i hi => ?_⟩,
      Set.mem_iInter₂.mpr fun i _ => hOy i.1 i.2⟩
    simp only [Finset.mem_sdiff, Set.Finite.mem_toFinset, I, Finset.mem_filter, not_and] at hi
    exact hi.2 hi.1
  let V : Opens Y := ⟨Vset, hVopen⟩
  have hV_Ui₀ : V ≤ U i₀ := fun z hz => Set.mem_iInter₂.mp hz.1.1.2 i₀ hi₀I
  have hres : (ASPresheaf Y q).map (homOfLE le_top : V ⟶ ⊤).op (toTopAS (⟨f, hfdeg⟩ : ASGroup ↥Y q)) =
      (ASPresheaf Y q).map (homOfLE hV_Ui₀ : V ⟶ U i₀).op (f₀ i₀) := by
    apply Subtype.ext; funext x
    have hx0V : (x 0).val ∈ Vset := (x 0).2
    have hcov0 := hScov_fin I (x 0).val fun i hiW => by
      have hiF : i ∈ hV₀fin.toFinset := hV₀fin.mem_toFinset.mpr ⟨(x 0).val, hiW, hx0V.1.1.1⟩
      by_contra hni
      exact Set.mem_iInter₂.mp hx0V.1.2 i (Finset.mem_sdiff.mpr ⟨hiF, hni⟩) (subset_closure hiW)
    obtain ⟨j, hjI, hjS⟩ := Set.mem_iUnion₂.mp hcov0
    have hex : ∃ i, (x 0).val ∈ S i := ⟨j, hjS⟩
    have hj_in_I : hex.choose ∈ I := by
      have hiW : (x 0).val ∈ W hex.choose := hSsub _ hex.choose_spec
      have hiF : hex.choose ∈ hV₀fin.toFinset :=
        hV₀fin.mem_toFinset.mpr ⟨(x 0).val, hiW, hx0V.1.1.1⟩
      by_contra hni
      exact Set.mem_iInter₂.mp hx0V.1.2 hex.choose
        (Finset.mem_sdiff.mpr ⟨hiF, hni⟩) (subset_closure hiW)
    have hmem_all : ∀ a, (x a).val ∈ U hex.choose := fun a =>
      Set.mem_iInter₂.mp (x a).2.1.1.2 hex.choose hj_in_I
    change f (fun a => (x a).val) = (f₀ i₀).1 (fun a => ⟨(x a).val, hV_Ui₀ (x a).2⟩)
    dsimp [f]
    rw [dif_pos hex, dif_pos hmem_all]
    exact hOeq hex.choose hj_in_I (fun a => ⟨(x a).val,
      Set.mem_iInter₂.mp (x a).2.2 ⟨hex.choose, hj_in_I⟩ (Finset.mem_attach _ _)⟩)
  let fG : ASGroup ↥Y q := ⟨f, hfdeg⟩
  calc (shPre (ASSheaf Y q)).germ ⊤ y (Set.mem_univ y) (η.app (op ⊤) (toTopAS fG))
      = (shPre (ASSheaf Y q)).germ V y hVy
          ((shPre (ASSheaf Y q)).map (homOfLE le_top : V ⟶ ⊤).op (η.app (op ⊤) (toTopAS fG))) :=
        (TopCat.Presheaf.germ_res_apply (shPre (ASSheaf Y q)) (homOfLE le_top : V ⟶ ⊤) y hVy _).symm
    _ = (shPre (ASSheaf Y q)).germ V y hVy
          (η.app (op V) ((ASPresheaf Y q).map (homOfLE le_top : V ⟶ ⊤).op (toTopAS fG))) :=
        congrArg _ (ConcreteCategory.congr_hom (η.naturality (homOfLE le_top : V ⟶ ⊤).op) (toTopAS fG)).symm
    _ = (shPre (ASSheaf Y q)).germ V y hVy
          (η.app (op V) ((ASPresheaf Y q).map (homOfLE hV_Ui₀ : V ⟶ U i₀).op (f₀ i₀))) :=
        congrArg _ (congrArg _ hres)
    _ = (shPre (ASSheaf Y q)).germ V y hVy
          ((shPre (ASSheaf Y q)).map (homOfLE hV_Ui₀ : V ⟶ U i₀).op (η.app (op (U i₀)) (f₀ i₀))) :=
        congrArg _ (ConcreteCategory.congr_hom (η.naturality (homOfLE hV_Ui₀ : V ⟶ U i₀).op) (f₀ i₀))
    _ = (shPre (ASSheaf Y q)).germ V y hVy
          ((shPre (ASSheaf Y q)).map (homOfLE hV_Ui₀ : V ⟶ U i₀).op
            ((shPre (ASSheaf Y q)).map (homOfLE le_top : U i₀ ⟶ ⊤).op s)) :=
        congrArg _ (congrArg _ (hf₀ i₀))
    _ = (shPre (ASSheaf Y q)).germ V y hVy
          ((shPre (ASSheaf Y q)).map (homOfLE le_top : V ⟶ ⊤).op s) := by
        congr 1; rw [← ConcreteCategory.comp_apply, ← (shPre (ASSheaf Y q)).map_comp]; rfl
    _ = (shPre (ASSheaf Y q)).germ ⊤ y (Set.mem_univ y) s :=
        TopCat.Presheaf.germ_res_apply (shPre (ASSheaf Y q)) (homOfLE le_top : V ⟶ ⊤) y hVy s

/-- Dimension shifting: given an acyclic resolution `0 → F → A 0 → A 1 → ...`, vanishing
    of global cohomology in degree `k + 1` implies `Subsingleton (F.H (k + 1))`. -/
theorem subsingleton_H_of_acyclic_res {Y : TopCat.{0}} :
    ∀ (k : ℕ) (A : ℕ → AbSh Y) (d : ∀ q, A q ⟶ A (q + 1))
      (hd : ∀ q, d q ≫ d (q + 1) = 0),
      (∀ q, (ShortComplex.mk (d q) (d (q + 1)) (hd q)).Exact) →
      (∀ q m, Subsingleton ((A q).H (m + 1))) →
      ∀ (F : AbSh Y) (aug : F ⟶ A 0) [Mono aug]
        (haugd : aug ≫ d 0 = 0),
        (ShortComplex.mk aug (d 0) haugd).Exact →
      (∀ s : (A (k + 1)).obj.obj (op ⊤), (d (k + 1)).hom.app (op ⊤) s = 0 →
        ∃ t : (A k).obj.obj (op ⊤), (d k).hom.app (op ⊤) t = s) →
      Subsingleton (F.H (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro A d hd hex hacyc F aug hmono haugd hex0 hglob
    let S : ShortComplex (AbSh Y) := ShortComplex.mk aug (cokernel.π aug) (cokernel.condition aug)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel aug)
        mono_f := hmono
        epi_g := inferInstance }
    let j : cokernel aug ⟶ A 1 := cokernel.desc aug (d 0) haugd
    have hj_mono : Mono j := by
      apply mono_of_stalk_injective
      intro y
      have hst := (exact_iff_stalks _).mp hex0 y
      rw [ShortComplex.ab_exact_iff] at hst
      have hsurj : Function.Surjective
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (cokernel.π aug).hom) :=
        (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
          ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := Y) (cokernel.π aug)).mpr hS.epi_g) y
      rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
      intro z hz
      obtain ⟨a, rfl⟩ := hsurj z
      have hda : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (d 0).hom a = 0 := by
        have hπd : (cokernel.π aug).hom ≫ j.hom = (d 0).hom :=
          congrArg (fun k : A 0 ⟶ A 1 => k.hom) (cokernel.π_desc aug (d 0) haugd)
        have hcomp := ConcreteCategory.congr_hom
          (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map hπd) a
        rw [(TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_comp, ConcreteCategory.comp_apply] at hcomp
        exact hcomp.symm.trans hz
      obtain ⟨b, hb⟩ := hst a hda
      rw [← hb]
      have hzero : aug.hom ≫ (cokernel.π aug).hom = 0 :=
        congrArg (fun k : F ⟶ cokernel aug => k.hom) (cokernel.condition aug)
      have hcomp := ConcreteCategory.congr_hom
        (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map hzero) b
      rw [(TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_comp, ConcreteCategory.comp_apply,
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_zero] at hcomp
      exact hcomp
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ (constZ Y) hS x
      ((hacyc 0 0).elim _ 0) (n₀ := 0) rfl
    let z : (cokernel aug).obj.obj (op ⊤) := H_zero_equiv (cokernel aug) y
    let s : (A 1).obj.obj (op ⊤) := j.hom.app (op ⊤) z
    have hs0 : (d 1).hom.app (op ⊤) s = 0 := by
      have hj1 : j ≫ d 1 = 0 := by
        apply coequalizer.hom_ext
        rw [← Category.assoc, cokernel.π_desc, hd 0, Limits.comp_zero]
      exact ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app (op ⊤)) hj1) z
    obtain ⟨t, ht⟩ := hglob s hs0
    have ht_z : (cokernel.π aug).hom.app (op ⊤) t = z := by
      have hjm : Mono (j.hom.app (op ⊤)) := by
        have : Mono j.hom := (sheafToPresheaf _ _).map_mono j
        infer_instance
      apply ((AddCommGrpCat.mono_iff_injective _).mp hjm)
      have hcomp := ConcreteCategory.congr_hom
        (congrArg (fun k => k.hom.app (op ⊤)) (cokernel.π_desc aug (d 0) haugd)) t
      exact hcomp.trans ht
    let y' : Abelian.Ext (constZ Y) (A 0) 0 := (H_zero_equiv (A 0)).symm t
    have hy' : y'.comp (Abelian.Ext.mk₀ S.g) (zero_add 0) = y := by
      apply (H_zero_equiv (cokernel aug)).injective
      rw [H_zero_equiv_naturality S.g y']
      dsimp only [y']
      rw [AddEquiv.apply_symm_apply]
      exact ht_z
    rw [← hy, ← hy', Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass]
    exact Abelian.Ext.comp_zero _ _ _ _ _
  | succ k ih =>
    intro A d hd hex hacyc F aug hmono haugd hex0 hglob
    let S : ShortComplex (AbSh Y) := ShortComplex.mk aug (cokernel.π aug) (cokernel.condition aug)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel aug)
        mono_f := hmono
        epi_g := inferInstance }
    let j : cokernel aug ⟶ A 1 := cokernel.desc aug (d 0) haugd
    have hj_mono : Mono j := by
      apply mono_of_stalk_injective
      intro y
      have hst := (exact_iff_stalks _).mp hex0 y
      rw [ShortComplex.ab_exact_iff] at hst
      have hsurj : Function.Surjective
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (cokernel.π aug).hom) :=
        (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
          ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := Y) (cokernel.π aug)).mpr hS.epi_g) y
      rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
      intro z hz
      obtain ⟨a, rfl⟩ := hsurj z
      have hda : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (d 0).hom a = 0 := by
        have hπd : (cokernel.π aug).hom ≫ j.hom = (d 0).hom :=
          congrArg (fun k : A 0 ⟶ A 1 => k.hom) (cokernel.π_desc aug (d 0) haugd)
        have hcomp := ConcreteCategory.congr_hom
          (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map hπd) a
        rw [(TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_comp, ConcreteCategory.comp_apply] at hcomp
        exact hcomp.symm.trans hz
      obtain ⟨b, hb⟩ := hst a hda
      rw [← hb]
      have hzero : aug.hom ≫ (cokernel.π aug).hom = 0 :=
        congrArg (fun k : F ⟶ cokernel aug => k.hom) (cokernel.condition aug)
      have hcomp := ConcreteCategory.congr_hom
        (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map hzero) b
      rw [(TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_comp, ConcreteCategory.comp_apply,
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_zero] at hcomp
      exact hcomp
    have hjd : j ≫ d 1 = 0 := by
      apply coequalizer.hom_ext
      rw [← Category.assoc, cokernel.π_desc, hd 0, Limits.comp_zero]
    have hex1 : (ShortComplex.mk j (d 1) hjd).Exact := by
      rw [exact_iff_stalks]
      intro y
      have hst := (exact_iff_stalks _).mp (hex 0) y
      rw [ShortComplex.ab_exact_iff] at hst ⊢
      intro a ha
      obtain ⟨b, hb⟩ := hst a ha
      refine ⟨(TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (cokernel.π aug).hom b, ?_⟩
      have hπd : (cokernel.π aug).hom ≫ j.hom = (d 0).hom :=
        congrArg (fun k : A 0 ⟶ A 1 => k.hom) (cokernel.π_desc aug (d 0) haugd)
      have hcomp := ConcreteCategory.congr_hom
        (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map hπd) b
      rw [(TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_comp, ConcreteCategory.comp_apply] at hcomp
      exact hcomp.trans hb
    have hQsub : Subsingleton ((cokernel aug).H (k + 1)) := by
      exact ih (fun q => A (q + 1)) (fun q => d (q + 1))
        (fun q => hd (q + 1)) (fun q => hex (q + 1))
        (fun q m => hacyc (q + 1) m)
        (cokernel aug) j hjd hex1 hglob
    exact subsingleton_ext_X₁_of_ext_X₂_X₃ (constZ Y) hS (k + 1)
      (hacyc 0 (k + 1)) hQsub

/-! ### Section 6: Homotopy invariance of Alexander–Spanier cohomology and main theorem -/

/-- The prism tuple `(φ(x₀), x₀), ..., (φ(x_r), x_r), (ψ(x_r), x_r), ..., (ψ(x_q), x_q)`. -/
def prismTuple {Y : Type} {q : ℕ} (φ ψ : Y → unitInterval) (x : Fin (q + 1) → Y)
    (r : Fin (q + 1)) (j : Fin (q + 2)) : unitInterval × Y :=
  if h : j.val ≤ r.val then
    let k : Fin (q + 1) := ⟨j.val, by omega⟩
    (φ (x k), x k)
  else
    let k : Fin (q + 1) := ⟨j.val - 1, by omega⟩
    (ψ (x k), x k)

/-- The Alexander–Spanier prism operator `P_{φ,ψ} : AS^{q+1}(I × Y) → AS^q(Y)`. -/
def prismOp {Y : Type} {q : ℕ} (φ ψ : Y → unitInterval)
    (f : (Fin (q + 2) → unitInterval × Y) → ℤ) (x : Fin (q + 1) → Y) : ℤ :=
  ∑ r : Fin (q + 1), (-1 : ℤ) ^ r.val * f (prismTuple φ ψ x r)

lemma prismOp_degenerate {Y : Type} {q : ℕ} (φ ψ : Y → unitInterval)
    {f : (Fin (q + 2) → unitInterval × Y) → ℤ} (hf : Degenerate f) :
    Degenerate (prismOp φ ψ f) := by
  intro x j hx
  dsimp [prismOp]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hzero : f (prismTuple φ ψ x r) = 0 := by
    by_cases h1 : j.val < r.val
    · apply hf _ ⟨j.val, by omega⟩
      dsimp [prismTuple]
      have ha : j.val ≤ r.val := le_of_lt h1
      have hb : j.val + 1 ≤ r.val := h1
      rw [dif_pos ha, dif_pos hb]
      exact Prod.ext (congrArg φ hx) hx
    · by_cases h2 : j.val = r.val
      · apply hf _ ⟨j.val + 1, by omega⟩
        dsimp [prismTuple]
        have ha : ¬ (j.val + 1 ≤ r.val) := by omega
        have hb : ¬ (j.val + 2 ≤ r.val) := by omega
        rw [dif_neg ha, dif_neg hb]
        exact Prod.ext (congrArg ψ hx) hx
      · apply hf _ ⟨j.val + 1, by omega⟩
        dsimp [prismTuple]
        have ha : ¬ (j.val + 1 ≤ r.val) := by omega
        have hb : ¬ (j.val + 2 ≤ r.val) := by omega
        rw [dif_neg ha, dif_neg hb]
        exact Prod.ext (congrArg ψ hx) hx
  rw [hzero, mul_zero]

lemma prismOp_eq_zero_of_eq {Y : Type} {q : ℕ} (φ ψ : Y → unitInterval)
    {f : (Fin (q + 2) → unitInterval × Y) → ℤ} (hf : Degenerate f)
    {x : Fin (q + 1) → Y} (heq : ∀ a, φ (x a) = ψ (x a)) :
    prismOp φ ψ f x = 0 := by
  dsimp [prismOp]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hz : f (prismTuple φ ψ x r) = 0 := by
    apply hf _ r
    dsimp [prismTuple]
    rw [dif_pos (le_refl r.val), dif_neg (by simp)]
    exact Prod.ext (heq r) rfl
  rw [hz, mul_zero]

/-- Intermediate tuple in the telescoping sum for the prism identity. -/
def stepTuple {Y : Type} {q : ℕ} (φ ψ : Y → unitInterval) (x : Fin (q + 2) → Y)
    (m : ℕ) (j : Fin (q + 2)) : unitInterval × Y :=
  if j.val < m then (φ (x j), x j) else (ψ (x j), x j)

lemma prismTuple_succAbove_eq_step_left {Y : Type} {q : ℕ} (φ ψ : Y → unitInterval)
    (x : Fin (q + 2) → Y) (r : Fin (q + 2)) :
    prismTuple φ ψ x r ∘ r.castSucc.succAbove = stepTuple φ ψ x r.val := by
  funext j
  change prismTuple φ ψ x r (r.castSucc.succAbove j) = stepTuple φ ψ x r.val j
  dsimp [prismTuple, stepTuple]
  by_cases h : j.val < r.val
  · have h1 : j.castSucc < r.castSucc := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, if_pos h]
    exact dif_pos (le_of_lt h)
  · have h1 : r.castSucc ≤ j.castSucc := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ h1, dif_neg (by simp; omega), if_neg h]
    rfl

lemma prismTuple_succAbove_eq_step_right {Y : Type} {q : ℕ} (φ ψ : Y → unitInterval)
    (x : Fin (q + 2) → Y) (r : Fin (q + 2)) :
    prismTuple φ ψ x r ∘ r.succ.succAbove = stepTuple φ ψ x (r.val + 1) := by
  funext j
  change prismTuple φ ψ x r (r.succ.succAbove j) = stepTuple φ ψ x (r.val + 1) j
  dsimp [prismTuple, stepTuple]
  by_cases h : j.val < r.val + 1
  · have h1 : j.castSucc < r.succ := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, dif_pos (by change j.val ≤ r.val; omega), if_pos h]
    rfl
  · have h1 : r.succ ≤ j.castSucc := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ h1, dif_neg (by simp; omega), if_neg h]
    rfl

lemma prismTuple_succAbove_of_lt {Y : Type} {q : ℕ} (φ ψ : Y → unitInterval)
    (x : Fin (q + 2) → Y) (r : Fin (q + 2)) (i : Fin (q + 3)) (hi : i.val < r.val) :
    prismTuple φ ψ x r ∘ i.succAbove =
      prismTuple φ ψ (x ∘ (⟨i.val, by omega⟩ : Fin (q + 2)).succAbove)
        (⟨r.val - 1, by omega⟩ : Fin (q + 1)) := by
  funext j
  change prismTuple φ ψ x r (i.succAbove j) = _
  dsimp [prismTuple]
  by_cases hj : j.val ≤ r.val - 1
  · rw [dif_pos hj]
    by_cases hji : j.val < i.val
    · have h1 : j.castSucc < i := hji
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, dif_pos (by change j.val ≤ r.val; omega)]
      have h2 : (⟨j.val, by omega⟩ : Fin (q + 1)).castSucc < (⟨i.val, by omega⟩ : Fin (q + 2)) := hji
      have heq : (⟨i.val, by omega⟩ : Fin (q + 2)).succAbove ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ :=
        Fin.succAbove_of_castSucc_lt _ _ h2
      simp [heq]
    · have h1 : i ≤ j.castSucc := le_of_not_gt hji
      rw [Fin.succAbove_of_le_castSucc _ _ h1, dif_pos (by change j.val + 1 ≤ r.val; omega)]
      have h2 : (⟨i.val, by omega⟩ : Fin (q + 2)) ≤ (⟨j.val, by omega⟩ : Fin (q + 1)).castSucc := h1
      have heq : (⟨i.val, by omega⟩ : Fin (q + 2)).succAbove ⟨j.val, by omega⟩ = ⟨j.val + 1, by omega⟩ :=
        Fin.succAbove_of_le_castSucc _ _ h2
      simp [heq]
  · rw [dif_neg hj]
    have h1 : i ≤ j.castSucc := by change i.val ≤ j.val; omega
    rw [Fin.succAbove_of_le_castSucc _ _ h1, dif_neg (by change ¬ (j.val + 1 ≤ r.val); omega)]
    have h2 : (⟨i.val, by omega⟩ : Fin (q + 2)) ≤ (⟨j.val - 1, by omega⟩ : Fin (q + 1)).castSucc := by
      change i.val ≤ j.val - 1; omega
    have heq : (⟨i.val, by omega⟩ : Fin (q + 2)).succAbove ⟨j.val - 1, by omega⟩ = ⟨j.val, by omega⟩ := by
      rw [Fin.succAbove_of_le_castSucc _ _ h2]; exact Fin.ext (by dsimp; omega)
    simp [heq]

lemma prismTuple_succAbove_of_gt {Y : Type} {q : ℕ} (φ ψ : Y → unitInterval)
    (x : Fin (q + 2) → Y) (r : Fin (q + 2)) (i : Fin (q + 3)) (hi : r.val + 1 < i.val) :
    prismTuple φ ψ x r ∘ i.succAbove =
      prismTuple φ ψ (x ∘ (⟨i.val - 1, by omega⟩ : Fin (q + 2)).succAbove)
        (⟨r.val, by omega⟩ : Fin (q + 1)) := by
  funext j
  change prismTuple φ ψ x r (i.succAbove j) = _
  dsimp [prismTuple]
  by_cases hj : j.val ≤ r.val
  · rw [dif_pos hj]
    have h1 : j.castSucc < i := by change j.val < i.val; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, dif_pos (by change j.val ≤ r.val; omega)]
    have h2 : (⟨j.val, by omega⟩ : Fin (q + 1)).castSucc < (⟨i.val - 1, by omega⟩ : Fin (q + 2)) := by
      change j.val < i.val - 1; omega
    have heq : (⟨i.val - 1, by omega⟩ : Fin (q + 2)).succAbove ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ :=
      Fin.succAbove_of_castSucc_lt _ _ h2
    simp [heq]
  · rw [dif_neg hj]
    by_cases hji : j.val < i.val
    · have h1 : j.castSucc < i := hji
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, dif_neg (by change ¬ (j.val ≤ r.val); omega)]
      have h2 : (⟨j.val - 1, by omega⟩ : Fin (q + 1)).castSucc < (⟨i.val - 1, by omega⟩ : Fin (q + 2)) := by
        change j.val - 1 < i.val - 1; omega
      have heq : (⟨i.val - 1, by omega⟩ : Fin (q + 2)).succAbove ⟨j.val - 1, by omega⟩ = ⟨j.val - 1, by omega⟩ :=
        Fin.succAbove_of_castSucc_lt _ _ h2
      simp [heq]
    · have h1 : i ≤ j.castSucc := le_of_not_gt hji
      rw [Fin.succAbove_of_le_castSucc _ _ h1, dif_neg (by change ¬ (j.val + 1 ≤ r.val); omega)]
      have h2 : (⟨i.val - 1, by omega⟩ : Fin (q + 2)) ≤ (⟨j.val - 1, by omega⟩ : Fin (q + 1)).castSucc := by
        change i.val - 1 ≤ j.val - 1; omega
      have heq : (⟨i.val - 1, by omega⟩ : Fin (q + 2)).succAbove ⟨j.val - 1, by omega⟩ = ⟨j.val, by omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc _ _ h2]; exact Fin.ext (by dsimp; omega)
      simp [heq]

/-- Algebraic homotopy identity for the Alexander–Spanier prism operator. -/
lemma coboundary_prismOp_add {Y : Type} {q : ℕ} (φ ψ : Y → unitInterval)
    (f : (Fin (q + 2) → unitInterval × Y) → ℤ) (x : Fin (q + 2) → Y) :
    coboundary (prismOp φ ψ f) x + prismOp φ ψ (coboundary f) x =
      f (fun a => (ψ (x a), x a)) - f (fun a => (φ (x a), x a)) := by
  dsimp [coboundary, prismOp]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let termR : Fin (q + 2) × Fin (q + 3) → ℤ := fun p =>
    (-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val * f (prismTuple φ ψ x p.1 ∘ p.2.succAbove)
  let termL : Fin (q + 2) × Fin (q + 1) → ℤ := fun p =>
    (-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val * f (prismTuple φ ψ (x ∘ p.1.succAbove) p.2)
  change ∑ p, termL p + ∑ p, termR p = _
  let A : Finset (Fin (q + 2) × Fin (q + 3)) := Finset.univ.filter fun p => p.2.val < p.1.val
  let B : Finset (Fin (q + 2) × Fin (q + 3)) := Finset.univ.filter fun p => p.1.val + 1 < p.2.val
  let C1 : Finset (Fin (q + 2) × Fin (q + 3)) := Finset.univ.filter fun p => p.2.val = p.1.val
  let C2 : Finset (Fin (q + 2) × Fin (q + 3)) := Finset.univ.filter fun p => p.2.val = p.1.val + 1
  have hpart : (Finset.univ : Finset (Fin (q + 2) × Fin (q + 3))) = (A ∪ B) ∪ (C1 ∪ C2) := by
    ext p; simp only [A, B, C1, C2, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hdAB : Disjoint A B := by rw [Finset.disjoint_left]; intro p hp1 hp2; simp [A, B] at hp1 hp2; omega
  have hdC : Disjoint C1 C2 := by rw [Finset.disjoint_left]; intro p hp1 hp2; simp [C1, C2] at hp1 hp2; omega
  have hdABC : Disjoint (A ∪ B) (C1 ∪ C2) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [A, B, C1, C2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    omega
  rw [hpart, Finset.sum_union hdABC, Finset.sum_union hdAB, Finset.sum_union hdC]
  let LA : Finset (Fin (q + 2) × Fin (q + 1)) := Finset.univ.filter fun p => p.1.val ≤ p.2.val
  let LB : Finset (Fin (q + 2) × Fin (q + 1)) := Finset.univ.filter fun p => p.2.val < p.1.val
  have hLpart : (Finset.univ : Finset (Fin (q + 2) × Fin (q + 1))) = LA ∪ LB := by
    ext p; simp [LA, LB, le_or_gt]
  have hLdisj : Disjoint LA LB := by rw [Finset.disjoint_left]; intro p hp1 hp2; simp [LA, LB] at hp1 hp2; omega
  rw [hLpart, Finset.sum_union hLdisj]
  have hA : ∑ p ∈ A, termR p = - ∑ p ∈ LA, termL p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp => (⟨p.2.val, by simp [A] at hp; omega⟩, ⟨p.1.val - 1, by simp [A] at hp; omega⟩))
      (fun p hp => by simp [A, LA] at hp ⊢; omega)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        ext <;> omega)
      (fun p hp => by
        simp only [LA, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(p.2.succ, p.1.castSucc), by simp [A]; omega, by ext <;> simp⟩)
      (fun p hp => by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        dsimp [termR, termL]
        rw [prismTuple_succAbove_of_lt φ ψ x p.1 p.2 hp]
        have hs : (-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val =
            -((-1 : ℤ) ^ p.2.val * (-1 : ℤ) ^ (p.1.val - 1)) := by
          have : p.1.val = (p.1.val - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        rw [hs]; ring)
  have hB : ∑ p ∈ B, termR p = - ∑ p ∈ LB, termL p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp => (⟨p.2.val - 1, by simp [B] at hp; omega⟩, ⟨p.1.val, by simp [B] at hp; omega⟩))
      (fun p hp => by simp [B, LB] at hp ⊢; omega)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        ext <;> omega)
      (fun p hp => by
        simp only [LB, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(⟨p.2.val, by omega⟩, p.1.succ), by simp [B]; omega, by ext <;> simp⟩)
      (fun p hp => by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        dsimp [termR, termL]
        rw [prismTuple_succAbove_of_gt φ ψ x p.1 p.2 hp]
        have hs : (-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val =
            -((-1 : ℤ) ^ (p.2.val - 1) * (-1 : ℤ) ^ p.1.val) := by
          have : p.2.val = (p.2.val - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        rw [hs]; ring)
  have hC1 : ∑ p ∈ C1, termR p = ∑ r : Fin (q + 2), f (stepTuple φ ψ x r.val) := by
    refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext heq (Fin.ext (by rw [hp₁, hp₂, heq])))
      (fun r _ => ⟨(r, r.castSucc), by simp [C1], rfl⟩)
      (fun p hp => by
        simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hp2 : p.2 = p.1.castSucc := Fin.ext hp
        dsimp [termR]; rw [hp2, prismTuple_succAbove_eq_step_left]
        have hs : (-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.1.castSucc.val = 1 := by
          rw [Fin.val_castSucc, ← mul_pow]; norm_num
        rw [hs, one_mul])
  have hC2 : ∑ p ∈ C2, termR p = - ∑ r : Fin (q + 2), f (stepTuple φ ψ x (r.val + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        simp only [C2, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext heq (Fin.ext (by rw [hp₁, hp₂, heq])))
      (fun r _ => ⟨(r, r.succ), by simp [C2], rfl⟩)
      (fun p hp => by
        simp only [C2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hp2 : p.2 = p.1.succ := Fin.ext hp
        dsimp [termR]; rw [hp2, prismTuple_succAbove_eq_step_right]
        have hs : (-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.1.succ.val = -1 := by
          rw [Fin.val_succ, pow_succ, ← mul_assoc, ← mul_pow]; norm_num
        rw [hs, neg_one_mul])
  have htele : (∑ r : Fin (q + 2), f (stepTuple φ ψ x r.val)) -
      (∑ r : Fin (q + 2), f (stepTuple φ ψ x (r.val + 1))) =
      f (stepTuple φ ψ x 0) - f (stepTuple φ ψ x (q + 2)) := by
    rw [← Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun m => f (stepTuple φ ψ x m) - f (stepTuple φ ψ x (m + 1)))]
    exact Finset.sum_range_sub' (fun m => f (stepTuple φ ψ x m)) (q + 2)
  rw [hA, hB, hC1, hC2]
  have h0 : stepTuple φ ψ x 0 = fun a => (ψ (x a), x a) := by
    funext a; simp [stepTuple]
  have htop : stepTuple φ ψ x (q + 2) = fun a => (φ (x a), x a) := by
    funext a; simp [stepTuple, a.isLt]
  linarith [htele, congrArg f h0, congrArg f htop]

/-- On a paracompact normal contractible space, every normalized Alexander–Spanier cocycle
    in degree `k + 1` is a coboundary modulo locally zero cochains. -/
theorem as_cohomology_vanishes (Y : TopCat.{0}) [NormalSpace Y] [ParacompactSpace Y]
    [ContractibleSpace Y] (k : ℕ) (f : ASGroup ↥Y (k + 1))
    (hdf : LocallyZero Y (k + 2) ⟨coboundary f.1, coboundary_degenerate f.2⟩) :
    ∃ g : ASGroup ↥Y k, LocallyZero Y (k + 1) (f - ⟨coboundary g.1, coboundary_degenerate g.2⟩) := by
  obtain ⟨y₀, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic ↥Y).mp inferInstance
  -- H : Homotopy (ContinuousMap.id Y) (ContinuousMap.const Y y₀), so H(0, y) = y, H(1, y) = y₀
  let F : (Fin (k + 2) → unitInterval × ↥Y) → ℤ := fun p => f.1 (fun a => H (p a))
  have hFdeg : Degenerate F := fun p j hp => f.2 _ j (congrArg H hp)
  -- Open cover of Y on which d f = 0
  choose W hWy hW0 using hdf
  -- For each y ∈ Y, by compactness of unitInterval, find open V_y ∋ y and η_y > 0
  have htube : ∀ y : Y, ∃ (V : Set Y) (η : ℝ), IsOpen V ∧ y ∈ V ∧ 0 < η ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ w : Y,
        ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1), s ∈ Set.Icc t (t + η) → ∀ z ∈ V, H (⟨s, hs⟩, z) ∈ W w := by
    intro y
    have hpt : ∀ t : unitInterval, ∃ (J : Set unitInterval) (V : Set Y) (w : Y),
        IsOpen J ∧ t ∈ J ∧ IsOpen V ∧ y ∈ V ∧ ∀ (s : unitInterval) (z : Y), s ∈ J → z ∈ V → H (s, z) ∈ W w := by
      intro t
      let w : Y := H (t, y)
      have hopen : IsOpen (H ⁻¹' (W w).1) := (W w).isOpen.preimage H.continuous
      have hmem : (t, y) ∈ H ⁻¹' (W w).1 := hWy w
      rw [isOpen_prod_iff] at hopen
      obtain ⟨J, V, hJo, hVo, htJ, hyV, hsub⟩ := hopen t y hmem
      exact ⟨J, V, w, hJo, htJ, hVo, hyV, fun s z hs hz => hsub ⟨hs, hz⟩⟩
    choose J V w hJo htJ hVo hyV hJV using hpt
    obtain ⟨ε, hεpos, hleb⟩ := lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ
      (c := fun t : unitInterval => J t) (fun t => hJo t) (fun t _ => Set.mem_iUnion.mpr ⟨t, htJ t⟩)
    -- Collect a finite subcover of unitInterval to intersect the V t
    obtain ⟨T, hTcov⟩ := isCompact_univ.elim_finite_subcover J hJo
      (fun t _ => Set.mem_iUnion.mpr ⟨t, htJ t⟩)
    -- Better: use a Lebesgue number on the finite subcover of J t
    have hsub_fin : ∀ t : unitInterval, ∃ u ∈ T, t ∈ J u := fun t => by
      have := hTcov (Set.mem_univ t); simpa [Set.mem_iUnion] using this
    let Vset : Set Y := ⋂ u ∈ T, V u
    have hVopen : IsOpen Vset := isOpen_biInter_finset fun u _ => hVo u
    have hVy : y ∈ Vset := Set.mem_iInter₂.mpr fun u _ => hyV u
    -- Use ε / 2 so any interval [t, t + ε/2] lies in a metric ball of radius ε around t
    obtain ⟨ε', hε'pos, hleb'⟩ := lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ
      (c := fun u : T => J u.1) (fun u => hJo u.1)
      (fun t _ => by obtain ⟨u, huT, htu⟩ := hsub_fin t; exact Set.mem_iUnion.mpr ⟨⟨u, huT⟩, htu⟩)
    refine ⟨Vset, ε' / 2, hVopen, hVy, by linarith, ?_⟩
    intro t ht
    obtain ⟨u, hu⟩ := hleb' ⟨t, ht⟩ (Set.mem_univ _)
    refine ⟨w u.1, ?_⟩
    intro s hs hst z hz
    have hball : (⟨s, hs⟩ : unitInterval) ∈ Metric.ball ⟨t, ht⟩ ε' := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> linarith [hst.1, hst.2]
    exact hJV u.1 ⟨s, hs⟩ z (hu hball) (Set.mem_iInter₂.mp hz u.1 u.2)
  choose V η hVo hVy hηpos hVη using htube
  obtain ⟨ρ, hρsub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hVo
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hVy y⟩)
  let δ : Y → ℝ := fun y => (1 / 3 : ℝ) * ∑ᶠ i : Y, ρ i y * min (η i) 1
  have hδcont : Continuous δ := by
    refine continuous_const.mul (continuous_finsum (fun i => (ρ i).continuous.mul continuous_const) ?_)
    exact ρ.locallyFinite_tsupport.subset fun i z hz => by
      have : ρ i z ≠ 0 := fun h0 => hz (by simp [h0])
      exact subset_closure this
  have hδpos : ∀ y : Y, 0 < δ y := by
    intro y
    have hfin := ρ.locallyFinite.point_finite y
    dsimp only [δ]
    rw [finsum_eq_sum_of_support_subset _ (fun i hi => hfin.mem_toFinset.mpr (by
      intro h0; exact hi (by simp [h0])))]
    refine mul_pos (by norm_num) ?_
    have hsum1 : ∑ i ∈ hfin.toFinset, ρ i y = 1 := by
      have := ρ.sum_eq_one (Set.mem_univ y)
      rwa [finsum_eq_sum_of_support_subset _ (fun i hi => hfin.mem_toFinset.mpr hi)] at this
    have hne : ∃ i ∈ hfin.toFinset, 0 < ρ i y := by
      by_contra h; push Not at h
      have h0 : ∑ i ∈ hfin.toFinset, ρ i y = 0 :=
        Finset.sum_eq_zero fun i hi => le_antisymm (h i hi) (ρ.nonneg i y)
      linarith
    obtain ⟨i₀, hi₀, hρpos⟩ := hne
    exact Finset.sum_pos' (fun i _ => mul_nonneg (ρ.nonneg i y) (le_min (le_of_lt (hηpos i)) zero_le_one))
      ⟨i₀, hi₀, mul_pos hρpos (lt_min (hηpos i₀) zero_lt_one)⟩
  have hδbound : ∀ y : Y, ∃ i : Y, y ∈ V i ∧ δ y < η i / 2 := by
    intro y
    have hfin := ρ.locallyFinite.point_finite y
    have hsum1 : ∑ i ∈ hfin.toFinset, ρ i y = 1 := by
      have := ρ.sum_eq_one (Set.mem_univ y)
      rwa [finsum_eq_sum_of_support_subset _ (fun i hi => hfin.mem_toFinset.mpr hi)] at this
    have hδeq : δ y = (1 / 3 : ℝ) * ∑ i ∈ hfin.toFinset, ρ i y * min (η i) 1 := by
      dsimp [δ]; congr 1
      exact finsum_eq_sum_of_support_subset _ (fun i hi => hfin.mem_toFinset.mpr (by
        intro h0; exact hi (by simp [h0])))
    have hex : ∃ i ∈ hfin.toFinset, 0 < ρ i y ∧ 3 * δ y ≤ min (η i) 1 := by
      by_contra h; push Not at h
      have hstrict : ∑ i ∈ hfin.toFinset, ρ i y * min (η i) 1 <
          ∑ i ∈ hfin.toFinset, ρ i y * (3 * δ y) := by
        refine Finset.sum_lt_sum (fun i hi => ?_) ?_
        · by_cases hpos : 0 < ρ i y
          · exact mul_le_mul_of_nonneg_left (le_of_lt (h i hi hpos)) (ρ.nonneg i y)
          · have h0 : ρ i y = 0 := le_antisymm (le_of_not_gt hpos) (ρ.nonneg i y)
            simp [h0]
        · have hne : ∃ i ∈ hfin.toFinset, 0 < ρ i y := by
            by_contra hc; push Not at hc
            have h0 : ∑ i ∈ hfin.toFinset, ρ i y = 0 :=
              Finset.sum_eq_zero fun i hi => le_antisymm (hc i hi) (ρ.nonneg i y)
            linarith
          obtain ⟨i₀, hi₀, hρpos⟩ := hne
          exact ⟨i₀, hi₀, mul_lt_mul_of_pos_left (h i₀ hi₀ hρpos) hρpos⟩
      rw [← Finset.sum_mul, hsum1, one_mul] at hstrict
      linarith [hδeq]
    obtain ⟨i, _, hρpos, hle⟩ := hex
    have hyV : y ∈ V i := hρsub i (subset_closure (Function.mem_support.mpr hρpos.ne'))
    have hlt : δ y < η i / 2 := by
      have h1 : 3 * δ y ≤ η i := le_trans hle (min_le_left _ _)
      linarith [hδpos y]
    exact ⟨i, hyV, hlt⟩
  let φ : ℕ → Y → unitInterval := fun n y =>
    ⟨min 1 ((n : ℝ) * δ y),
      ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) (le_of_lt (hδpos y))), min_le_left _ _⟩⟩
  have hφ0 : ∀ y, φ 0 y = 0 := fun y => Subtype.ext (by simp [φ])
  have hφcont : ∀ n, Continuous (φ n) := fun n =>
    Continuous.subtype_mk (continuous_const.min (continuous_const.mul hδcont)) _
  -- Locally eventually equal to 1
  have hevent1 : ∀ y : Y, ∃ (O : Set Y) (N : ℕ), IsOpen O ∧ y ∈ O ∧
      ∀ n ≥ N, ∀ z ∈ O, φ n z = 1 := by
    intro y
    let O : Set Y := { z | δ y / 2 < δ z }
    have hOo : IsOpen O := isOpen_lt continuous_const hδcont
    have hOy : y ∈ O := by change δ y / 2 < δ y; linarith [hδpos y]
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ y)
    refine ⟨O, N, hOo, hOy, fun n hn z hz => Subtype.ext ?_⟩
    change min 1 ((n : ℝ) * δ z) = 1
    apply min_eq_left
    have h1 : 2 < (N : ℝ) * δ y := (div_lt_iff₀ (hδpos y)).mp hN
    have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h3 : 1 ≤ (N : ℝ) * (δ y / 2) := by linarith
    have h4 : (N : ℝ) * (δ y / 2) ≤ (n : ℝ) * δ z :=
      mul_le_mul h2 (le_of_lt hz) (le_of_lt (half_pos (hδpos y))) (Nat.cast_nonneg n)
    linarith
  -- Construct g by locally finite sum of prism operators
  let gfun : (Fin (k + 1) → ↥Y) → ℤ := fun x =>
    ∑' n : ℕ, prismOp (φ n) (φ (n + 1)) F x
  have hgdeg : Degenerate gfun := by
    intro x j hx
    dsimp [gfun]
    have h0 : ∀ n : ℕ, prismOp (φ n) (φ (n + 1)) F x = 0 := fun n =>
      prismOp_degenerate (φ n) (φ (n + 1)) hFdeg x j hx
    simp [h0]
  refine ⟨-⟨gfun, hgdeg⟩, ?_⟩
  intro y
  obtain ⟨O, N, hOo, hOy, hO1⟩ := hevent1 y
  -- For each n < N, find an open neighborhood O_n of y on which prismOp (φ n) (φ (n+1)) (coboundary F) = 0
  have hstep : ∀ n : ℕ, ∃ (On : Set Y), IsOpen On ∧ y ∈ On ∧
      ∀ x : Fin (k + 2) → ↥Y, (∀ a, x a ∈ On) →
        prismOp (φ n) (φ (n + 1)) (coboundary F) x = 0 := by
    intro n
    obtain ⟨i, hyVi, hδlt⟩ := hδbound y
    let t0 : ℝ := max 0 ((φ n y).val - η i / 4)
    have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [(φ n y).2.2, hηpos i])⟩
    obtain ⟨w, hw⟩ := hVη i t0 ht0
    let On : Set Y := V i ∩ { z | (φ n y).val - η i / 4 < (φ n z).val } ∩
      { z | (φ n z).val < (φ n y).val + η i / 4 } ∩ { z | δ z < η i / 2 }
    have hOno : IsOpen On :=
      (((hVo i).inter (isOpen_lt continuous_const (continuous_subtype_val.comp (hφcont n)))).inter
        (isOpen_lt (continuous_subtype_val.comp (hφcont n)) continuous_const)).inter
        (isOpen_lt hδcont continuous_const)
    have hOny : y ∈ On := ⟨⟨⟨hyVi, by show (φ n y).val - η i / 4 < (φ n y).val; linarith [hηpos i]⟩,
      by show (φ n y).val < (φ n y).val + η i / 4; linarith [hηpos i]⟩, hδlt⟩
    refine ⟨On, hOno, hOny, fun x hx => ?_⟩
    dsimp [prismOp]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hz : coboundary F (prismTuple (φ n) (φ (n + 1)) x r) = 0 := by
      have hmemW : ∀ j : Fin (k + 3), H (prismTuple (φ n) (φ (n + 1)) x r j) ∈ W w := by
        intro j
        dsimp [prismTuple]
        split_ifs with h
        · let a : Fin (k + 2) := ⟨j.val, by omega⟩
          have ha := hx a
          have ha_low : (φ n y).val - η i / 4 < (φ n (x a)).val := ha.1.1.2
          have ha_hi : (φ n (x a)).val < (φ n y).val + η i / 4 := ha.1.2
          have hst : (φ n (x a)).val ∈ Set.Icc t0 (t0 + η i) := by
            constructor
            · exact max_le (φ n (x a)).2.1 (le_of_lt ha_low)
            · have : (φ n y).val - η i / 4 ≤ t0 := le_max_right _ _
              linarith [ha_hi, hηpos i]
          exact hw (φ n (x a)).val (φ n (x a)).2 hst (x a) ha.1.1.1
        · let a : Fin (k + 2) := ⟨j.val - 1, by omega⟩
          have ha := hx a
          have ha_low : (φ n y).val - η i / 4 < (φ n (x a)).val := ha.1.1.2
          have ha_hi : (φ n (x a)).val < (φ n y).val + η i / 4 := ha.1.2
          have ha_δ : δ (x a) < η i / 2 := ha.2
          have hle_next : (φ (n + 1) (x a)).val ≤ (φ n (x a)).val + δ (x a) := by
            dsimp [φ]
            have hadd : ((n + 1 : ℕ) : ℝ) * δ (x a) = (n : ℝ) * δ (x a) + δ (x a) := by
              push_cast; ring
            rw [hadd]
            by_cases h1' : 1 ≤ (n : ℝ) * δ (x a)
            · rw [min_eq_left h1', min_eq_left (by linarith [hδpos (x a)])]
              linarith [hδpos (x a)]
            · rw [min_eq_right (le_of_not_ge h1')]
              exact min_le_right _ _
          have hge_next : (φ n (x a)).val ≤ (φ (n + 1) (x a)).val := by
            dsimp [φ]
            exact min_le_min_left 1 (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n)
              (le_of_lt (hδpos (x a))))
          have hst : (φ (n + 1) (x a)).val ∈ Set.Icc t0 (t0 + η i) := by
            constructor
            · exact max_le (φ (n + 1) (x a)).2.1 (by linarith [ha_low, hge_next])
            · have : (φ n y).val - η i / 4 ≤ t0 := le_max_right _ _
              linarith [ha_hi, ha_δ, hle_next, hηpos i]
          exact hw (φ (n + 1) (x a)).val (φ (n + 1) (x a)).2 hst (x a) ha.1.1.1
      change ∑ m : Fin (k + 3), (-1 : ℤ) ^ m.val *
        f.1 (fun a => H (prismTuple (φ n) (φ (n + 1)) x r (m.succAbove a))) = 0
      exact hW0 w (fun a => ⟨H (prismTuple (φ n) (φ (n + 1)) x r a), hmemW a⟩)
    rw [hz, mul_zero]
  choose On hOno hOny hOn0 using hstep
  let Gset : Set Y := O ∩ ⋂ n ∈ Finset.range N, On n
  have hGo : IsOpen Gset := hOo.inter (isOpen_biInter_finset fun n _ => hOno n)
  have hGy : y ∈ Gset := ⟨hOy, Set.mem_iInter₂.mpr fun n _ => hOny n⟩
  refine ⟨⟨Gset, hGo⟩, hGy, ?_⟩
  intro x
  have hfg : ∀ x' : Fin (k + 1) → ↥Y, (∀ a, x' a ∈ Gset) →
      gfun x' = ∑ n ∈ Finset.range N, prismOp (φ n) (φ (n + 1)) F x' := by
    intro x' hx'
    dsimp [gfun]
    refine tsum_eq_sum fun n hn => ?_
    have hge : N ≤ n := by simpa [Finset.mem_range] using hn
    exact prismOp_eq_zero_of_eq (φ n) (φ (n + 1)) hFdeg fun a => by
      rw [hO1 n hge (x' a) (hx' a).1, hO1 (n + 1) (by omega) (x' a) (hx' a).1]
  have hdg : coboundary gfun (fun a => (x a).val) =
      ∑ n ∈ Finset.range N, coboundary (prismOp (φ n) (φ (n + 1)) F) (fun a => (x a).val) := by
    dsimp [coboundary]
    have hface : ∀ i : Fin (k + 2),
        gfun ((fun a => (x a).val) ∘ i.succAbove) =
        ∑ n ∈ Finset.range N, prismOp (φ n) (φ (n + 1)) F ((fun a => (x a).val) ∘ i.succAbove) :=
      fun i => hfg _ fun a => (x (i.succAbove a)).2
    simp_rw [hface, Finset.mul_sum]
    exact Finset.sum_comm
  change f.1 (fun a => (x a).val) - coboundary (-gfun) (fun a => (x a).val) = 0
  have hneg : coboundary (-gfun) (fun a => (x a).val) = -coboundary gfun (fun a => (x a).val) := by
    dsimp [coboundary]; simp [Finset.sum_neg_distrib]
  rw [hneg, sub_neg_eq_add, hdg]
  have hstep_sum : ∀ n ∈ Finset.range N,
      coboundary (prismOp (φ n) (φ (n + 1)) F) (fun a => (x a).val) =
      F (fun a => (φ (n + 1) (x a).val, (x a).val)) - F (fun a => (φ n (x a).val, (x a).val)) := by
    intro n hn
    have hid := coboundary_prismOp_add (φ n) (φ (n + 1)) F (fun a => (x a).val)
    have hp0 := hOn0 n (fun a => (x a).val) fun a =>
      Set.mem_iInter₂.mp (x a).2.2 n hn
    linarith
  rw [Finset.sum_congr rfl hstep_sum, Finset.sum_range_sub (fun n => F (fun a => (φ n (x a).val, (x a).val))) N]
  have htop : F (fun a => (φ N (x a).val, (x a).val)) =
      f.1 (fun _ => y₀) := by
    dsimp [F]; apply congrArg f.1; funext a
    rw [hO1 N le_rfl (x a).val (x a).2.1]
    exact H.apply_one (x a).val
  have hbot : F (fun a => (φ 0 (x a).val, (x a).val)) =
      f.1 (fun a => (x a).val) := by
    dsimp [F]; apply congrArg f.1; funext a
    rw [hφ0 (x a).val]
    exact H.apply_zero (x a).val
  have hconst0 : f.1 (fun _ => y₀) = 0 :=
    f.2 (fun _ => y₀) ⟨0, by omega⟩ rfl
  rw [htop, hbot, hconst0]
  ring

end OMA.Mo346293H3

open OMA.Mo346293H3 in
open scoped CategoryTheory in
/-- Main theorem: `OMA.R_mo_346293_R1.H3`. -/
theorem OMA.solution : OMA.R_mo_346293_R1.H3 := by
  intro d X _ _ _ _ _ U hU k
  rcases hU with hEmpty | hContr
  · exact empty_case (X := TopCat.of X) _ U hEmpty (k + 1)
  · apply subsingleton_H'_of_subsingleton_H_restrict (X := TopCat.of X) U k
    let Y : TopCat.{0} := TopCat.of ↥U
    have : LocallyCompactSpace (Fin d → ℂ) := inferInstance
    have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Fin d → ℂ) X
    have : LocallyCompactSpace ↥U := U.isOpen.locallyCompactSpace
    have : T2Space ↥U := inferInstance
    have : SecondCountableTopology ↥U := inferInstance
    have : SigmaCompactSpace ↥U := inferInstance
    have : RegularSpace ↥U := inferInstance
    have : ParacompactSpace ↥U := inferInstance
    have : NormalSpace ↥U := inferInstance
    have : ContractibleSpace ↥U := hContr
    have hsub_constZ : Subsingleton ((constZ Y).H (k + 1)) := by
      have : Mono (asShAug Y) := asShAug_mono Y
      refine subsingleton_H_of_acyclic_res (Y := Y) k (ASSheaf Y) (asShDiff Y)
        (asShDiff_comp_diff Y) (asSh_exact_succ Y)
        (fun q m => subsingleton_H_of_indicatorAction (Y := Y) m (ASSheaf Y q))
        (constZ Y) (asShAug Y) (asShAug_comp_diff Y) (asSh_exact_zero Y) ?_
      intro s hs
      obtain ⟨f, rfl⟩ := globalSections_as_surj (Y := Y) (k + 1) s
      have hdf : LocallyZero Y (k + 2) ⟨coboundary f.1, coboundary_degenerate f.2⟩ := by
        rw [← globalSections_as_ker (Y := Y) (k + 2)]
        have hn := (sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).unit.naturality
          (asPreDiff Y (k + 1))
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hn (Opposite.op ⊤)) (toTopAS f)).trans hs
      obtain ⟨g, hg⟩ := as_cohomology_vanishes Y k f hdf
      refine ⟨(CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y k)).app (Opposite.op ⊤)
        (toTopAS g), ?_⟩
      have hdiff0 : (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (ASPresheaf Y (k + 1))).app (Opposite.op ⊤)
          (toTopAS (f - ⟨coboundary g.1, coboundary_degenerate g.2⟩)) = 0 :=
        (globalSections_as_ker (Y := Y) (k + 1) _).mpr hg
      have hn := (sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).unit.naturality
        (asPreDiff Y k)
      have hnatg := ConcreteCategory.congr_hom (NatTrans.congr_app hn (Opposite.op ⊤)) (toTopAS g)
      have hsub := map_sub
        (AddCommGrpCat.Hom.hom ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          (ASPresheaf Y (k + 1))).app (Opposite.op ⊤)))
        (toTopAS f) (toTopAS ⟨coboundary g.1, coboundary_degenerate g.2⟩)
      exact hnatg.symm.trans (sub_eq_zero.mp (hsub.symm.trans hdiff0)).symm
    -- Transfer from `constZ Y` to `U.sheafRestrict.obj ((constantSheaf X).obj ℤ)`
    let e1 : U.sheafRestrict.obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of ℤ)) ≅
      U.sheafRestrict.obj (constZ (TopCat.of X)) :=
      U.sheafRestrict.mapIso ((constantSheaf (Opens.grothendieckTopology (TopCat.of X))
        AddCommGrpCat.{0}).mapIso ((AddEquiv.ulift.{0} : ULift.{0} ℤ ≃+ ℤ).symm.toAddCommGrpIso))
    exact subsingleton_H_of_iso (e1.trans (constZ_restrict_iso (X := TopCat.of X) U).symm)
      (k + 1) hsub_constZ
