import Mathlib

/-!
# Restriction of Ext sheaves on closed subschemes

Source https://mathoverflow.net/questions/320728, asked by user61586.

The question asks whether ordinary pullback to the scheme-theoretic fiber commutes with
degree-one sheaf Ext from a coherent sheaf flat over the base into the structure sheaf.
The conclusion asks for existence of an isomorphism of modules on the fiber.

The opening sentence's smooth curve is taken over an arbitrary field, smooth of pure
dimension one, with the finite type and separated conventions for curves over a field.
The phrase inclusion of the fiber uses the fiber over the residue field at the point.
The title specifies closed subschemes, and the asker clarifies in the comments that
the fiber inclusion is not flat. We take t to be a closed point, so the fiber
inclusion is a closed immersion. For the question's coherent sheaf,
the definition checks finite generation of the module and of the kernels of maps
from finite free modules on each affine open. For flat over the curve, the test
uses pairs of affine opens, with the source open mapping into the target open.
Sheaf Ext in degree one is presented using an embedding of the second argument into
an injective module and the cokernel of the induced sheaf Hom map.

The controls compare the two Ext modules at the origin for the projection
of affine three-space with coordinates s, x, y to the s-line and the ideal (s,x,y).
The ideal is flat over the s-line since its module over the principal ideal domain
k[s] is a submodule of a free module. The Koszul resolution gives zero upstairs.
At s = 0 the restricted ideal is the
direct sum of (x,y) and the residue field, and degree-one Ext is the residue field.
Numerical ranks of the Koszul differentials over the field with two elements
in internal degrees -3 through 3 give zero Ext upstairs in each degree and
dimension one on the fiber in degree -2 only.
-/

namespace OMA.S_mo_320728

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

noncomputable section

abbrev Sections {X : Scheme.{u}} (F : X.Modules) (U : X.Opens) :=
  Γ(F, U)

def IsCoherent {X : Scheme.{u}} (F : X.Modules) : Prop :=
  SheafOfModules.IsQuasicoherent F ∧
    ∀ U : X.Opens, IsAffineOpen U →
      Module.Finite Γ(X, U) (Sections F U) ∧
        ∀ (n : ℕ) (g : (Fin n → Γ(X, U)) →ₗ[Γ(X, U)] Sections F U),
          Module.Finite Γ(X, U) g.ker

def IsRelativelyFlat {X C : Scheme.{u}} (f : X ⟶ C) (F : X.Modules) : Prop :=
  ∀ (U : X.Opens) (V : C.Opens), IsAffineOpen U → IsAffineOpen V →
    ∀ h : U ≤ f ⁻¹ᵁ V,
      letI := Module.compHom (Sections F U) (f.appLE V U h).hom
      Module.Flat Γ(C, V) (Sections F U)

abbrev Subopen {X : Scheme.{u}} (U : X.Opens) := {V : X.Opens // V ≤ U}

abbrev restrictRing {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

abbrev restrictSection {X : Scheme.{u}} (F : X.Modules) {U V : X.Opens}
    (h : V ≤ U) := F.presheaf.map (homOfLE h).op

abbrev LinearMaps {X : Scheme.{u}} (F G : X.Modules) (V : X.Opens) :=
  Sections F V →ₗ[Γ(X, V)] Sections G V

instance {X : Scheme.{u}} (F G : X.Modules) (U : X.Opens) (V : Subopen U) :
    Module Γ(X, U) (LinearMaps F G V.val) :=
  Module.compHom _ (restrictRing V.property)

/-- Sections of sheaf Hom over U are compatible linear maps on the subopens of U. -/
def compatibleMaps {X : Scheme.{u}} (F G : X.Modules) (U : X.Opens) :
    Submodule Γ(X, U) (∀ V : Subopen U, LinearMaps F G V.val) where
  carrier := { a | ∀ (V W : Subopen U) (h : W.val ≤ V.val) (x : Sections F V.val),
    restrictSection G h (a V x) = a W (restrictSection F h x) }
  zero_mem' := by
    intro V W h x
    change restrictSection G h 0 = 0
    exact (restrictSection G h).hom.map_zero
  add_mem' := by
    intro a b ha hb V W h x
    change restrictSection G h (a V x + b V x) =
      a W (restrictSection F h x) + b W (restrictSection F h x)
    exact ((restrictSection G h).hom.map_add _ _).trans
      (congrArg₂ (· + ·) (ha V W h x) (hb V W h x))
  smul_mem' := by
    intro r a ha V W h x
    change restrictSection G h (restrictRing V.property r • a V x) =
      restrictRing W.property r • a W (restrictSection F h x)
    rw [Scheme.Modules.map_smul, ha V W h x]
    have hr := congrArg (fun k : Γ(X, U) ⟶ Γ(X, W.val) => k r)
      (X.presheaf.map_comp (homOfLE V.property).op (homOfLE h).op)
    rw [CommRingCat.comp_apply] at hr
    exact congrArg (fun b : Γ(X, W.val) => b • a W (restrictSection F h x)) hr.symm

def restrictCompatible {X : Scheme.{u}} {F G : X.Modules} {U V : X.Opens}
    (h : V ≤ U) (a : compatibleMaps F G U) : compatibleMaps F G V :=
  ⟨fun W => a.val ⟨W.val, W.property.trans h⟩,
    fun W T hWT x => a.property ⟨W.val, W.property.trans h⟩ ⟨T.val, T.property.trans h⟩ hWT x⟩

def homPresheaf {X : Scheme.{u}} (F G : X.Modules) : X.PresheafOfModules where
  obj U := ModuleCat.of Γ(X, U.unop) (compatibleMaps F G U.unop)
  map {U V} i := ConcreteCategory.ofHom (C := ModuleCat Γ(X, U.unop))
    (X := ModuleCat.of Γ(X, U.unop) (compatibleMaps F G U.unop))
    (Y := (ModuleCat.restrictScalars (X.presheaf.map i).hom).obj
      (ModuleCat.of Γ(X, V.unop) (compatibleMaps F G V.unop))) {
    toFun := restrictCompatible (leOfHom i.unop)
    map_add' := by intros; rfl
    map_smul' := by
      intro r a
      apply Subtype.ext
      funext W
      let aW := a.val ⟨W.val, W.property.trans (leOfHom i.unop)⟩
      change restrictRing (W.property.trans (leOfHom i.unop)) r • aW =
        restrictRing W.property (X.presheaf.map i r) • aW
      have hr := congrArg (fun k : Γ(X, U.unop) ⟶ Γ(X, W.val) => k r)
        (X.presheaf.map_comp i (homOfLE W.property).op)
      rw [CommRingCat.comp_apply] at hr
      exact congrArg (fun b : Γ(X, W.val) => b • aW) hr
    }
  map_id := by
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl
  map_comp := by
    intro U V W i j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl

abbrev sectionMap {X : Scheme.{u}} {G H : X.Modules} (p : G ⟶ H) (V : X.Opens) :
    LinearMaps G H V :=
  (p.val.app (op V)).hom

def homPresheafMap {X : Scheme.{u}} (F : X.Modules) {G H : X.Modules} (p : G ⟶ H) :
    homPresheaf F G ⟶ homPresheaf F H where
  app U := ModuleCat.ofHom {
    toFun := fun a => ⟨fun V => (sectionMap p V.val).comp (a.val V), by
      intro V W h x
      change restrictSection H h (p.val.app (op V.val) (a.val V x)) =
        p.val.app (op W.val) (a.val W (restrictSection F h x))
      rw [← a.property V W h x]
      exact (PresheafOfModules.naturality_apply p.val (homOfLE h).op (a.val V x)).symm⟩
    map_add' := by
      intro a b
      apply Subtype.ext
      funext V
      apply LinearMap.ext
      intro x
      exact (sectionMap p V.val).map_add (a.val V x) (b.val V x)
    map_smul' := by
      intro r a
      apply Subtype.ext
      funext V
      apply LinearMap.ext
      intro x
      exact (sectionMap p V.val).map_smul (restrictRing V.property r) (a.val V x)
    }
  naturality := by
    intro U V i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl

abbrev structureSheaf (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- For a monomorphism into an injective, this cokernel computes degree-one sheaf Ext. -/
def extOneFromEmbedding {X : Scheme.{u}} (F : X.Modules) {I : X.Modules}
    (j : structureSheaf X ⟶ I) : X.Modules :=
  cokernel ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (homPresheafMap F (cokernel.π j)))

/-- Sheafification preserves exact filtered colimits and transports a family of generators. -/
instance grothendieckModules (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} X.ringCatSheaf) where
  ab5OfSize := by
    refine ⟨fun J _ _ => ?_⟩
    let : HasExactColimitsOfShape J X.PresheafOfModules :=
      HasExactColimitsOfShape.domain_of_functor J (PresheafOfModules.toPresheaf X.ringCatSheaf.obj)
    exact (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).hasExactColimitsOfShape J
  hasSeparator := by
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
    let family := fun U : X.Opens =>
      (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
        ((PresheafOfModules.free X.ringCatSheaf.obj).obj (yoneda.obj U))
    refine ⟨⟨∐ family, isSeparator_sigma family |>.mpr ?_⟩⟩
    intro M N f g h
    apply (SheafOfModules.forget X.ringCatSheaf).map_injective
    apply PresheafOfModules.freeYoneda.isSeparating _
    rintro _ ⟨U⟩ a
    let e := adj.homEquiv ((PresheafOfModules.free X.ringCatSheaf.obj).obj (yoneda.obj U)) M
    have ha : e (e.symm a) = a := e.apply_symm_apply a
    have hfg := congrArg (adj.homEquiv _ N) (h (family U) ⟨U⟩ (e.symm a))
    rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right] at hfg
    change e (e.symm a) ≫ _ = e (e.symm a) ≫ _ at hfg
    rw [ha] at hfg
    exact hfg

def extOne {X : Scheme.{u}} (F : X.Modules) : X.Modules :=
  letI : EnoughInjectives X.Modules :=
    inferInstanceAs (EnoughInjectives (SheafOfModules.{u} X.ringCatSheaf))
  extOneFromEmbedding F (Injective.ι (structureSheaf X))

theorem main :
    ∀ (k : Type u) [Field k] (X C : Scheme.{u})
      (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [QuasiCompact c] [IsSeparated c]
      (f : X ⟶ C) (t : C) (F : X.Modules), IsClosed ({t} : Set C) →
      IsCoherent F → IsRelativelyFlat f F →
    Nonempty ((Scheme.Modules.pullback (f.fiberι t)).obj (extOne F) ≅
      extOne ((Scheme.Modules.pullback (f.fiberι t)).obj F)) := by
  sorry

end

end OMA.S_mo_320728
