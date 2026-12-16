import OMAStatements.S_mo_145821
import Mathlib

-- Problem: mo-145821
-- Upstream: https://mathoverflow.net/questions/145821
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open AlgebraicGeometry CategoryTheory

namespace P145821

universe u

lemma covP (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    {X : Scheme.{u}} {R : Sieve X} (hR : R ∈ Scheme.grothendieckTopology P X) (x : X) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ X) (_ : P g) (y : Y), R g ∧ g y = x := by
  rw [Scheme.mem_grothendieckTopology_iff] at hR
  obtain ⟨𝒰, hle⟩ := hR
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
  exact ⟨𝒰.X i, 𝒰.f i, 𝒰.map_prop i, y, hle _ _ ⟨i⟩, hy⟩

lemma cov {X : Scheme.{u}} {R : Sieve X} (hR : R ∈ Scheme.etaleTopology X) (x : X) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ X) (_ : Etale g) (y : Y), R g ∧ g y = x :=
  covP @Etale hR x

lemma et_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (hf : Etale f) (hg : Etale g) :
    Etale (f ≫ g) := inferInstance

lemma covP' (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    {X : Scheme.{u}} {R : Sieve X}
    (h : ∀ x : X, ∃ (Y : Scheme.{u}) (g : Y ⟶ X) (_ : P g) (y : Y), R g ∧ g y = x) :
    R ∈ Scheme.grothendieckTopology P X := by
  choose V f hf v hv hx using h
  rw [Scheme.mem_grothendieckTopology_iff]
  refine ⟨Scheme.Cover.mkOfCovers X V f (fun x => ⟨x, v x, hx x⟩) hf, ?_⟩
  rintro _ _ ⟨x⟩
  exact hv x

lemma cov' {X : Scheme.{u}} {R : Sieve X}
    (h : ∀ x : X, ∃ (Y : Scheme.{u}) (g : Y ⟶ X) (_ : Etale g) (y : Y), R g ∧ g y = x) :
    R ∈ Scheme.etaleTopology X :=
  covP' @Etale h

section
variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

abbrev Nb := (Scheme.pointSmallEtale s).fiber.Elements

noncomputable abbrev p : Nb s ⥤ Scheme.{u} :=
  CategoryOfElements.π _ ⋙ Scheme.Etale.forget S ⋙ CategoryTheory.Over.forget S

/-- constructor for neighbourhoods -/
noncomputable def mkNb {V : Scheme.{u}} (f : V ⟶ S) (hf : Etale f) (l : Spec (.of Ω) ⟶ V)
    (h : l ≫ f = s) : Nb s :=
  ⟨MorphismProperty.Over.mk ⊤ f hf, CategoryTheory.Over.homMk l h⟩

lemma small_nb : InitiallySmall.{u+1} (Nb s) := by
  haveI : EssentiallySmall.{u+1} (Nb s) := by
    rw [essentiallySmall_iff]
    exact ⟨inferInstance, ⟨fun X Y => inferInstance⟩⟩
  exact initiallySmall_of_essentiallySmall.{u+1} (Nb s)

lemma lift_cov ⦃X : Scheme.{u}⦄ (R : Sieve X) (hR : R ∈ Scheme.etaleTopology X) ⦃U : Nb s⦄
    (f : (p s).obj U ⟶ X) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ X) (_ : R g) (V : Nb s) (q : V ⟶ U) (a : (p s).obj V ⟶ Y),
      a ≫ g = (p s).map q ≫ f := by
  have h := Scheme.etaleTopology.pullback_stable f hR
  let t : Spec (.of Ω) ⟶ (p s).obj U := U.2.left
  have ht : t ≫ U.1.hom = s := CategoryTheory.Over.w U.2
  obtain ⟨Y, g, hg, y, hR', hy⟩ := cov h (t default)
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed g t y hy
  have hU : Etale U.1.hom := U.1.prop
  refine ⟨Y, g ≫ f, hR',
    mkNb s (g ≫ U.1.hom) (et_comp _ _ hg hU) l
      ((Category.assoc l g U.1.hom).symm.trans ((congrArg (fun z => z ≫ U.1.hom) hl).trans ht)),
    ⟨MorphismProperty.Over.homMk g rfl trivial, ?_⟩, 𝟙 _, ?_⟩
  · apply CategoryTheory.Over.OverMorphism.ext
    exact hl
  · exact Category.id_comp _

noncomputable def bigPt : Scheme.etaleTopology.{u}.Point :=
  haveI : InitiallySmall.{u+1} (Nb s) := small_nb s
  GrothendieckTopology.Point.ofIsCofiltered.{u+1} (p s) (lift_cov s)

open GrothendieckTopology.Point.ofIsCofiltered in
lemma exists_nb (T : Sieve S)
    (h : ∀ x : (bigPt s).fiber.obj S, ∃ (Y : Scheme.{u}) (g : Y ⟶ S) (_ : T g)
      (y : (bigPt s).fiber.obj Y), (bigPt s).fiber.map g y = x) :
    ∃ (V : Scheme.{u}) (f : V ⟶ S) (_ : Etale f) (v : V), T f ∧ f v = s default := by
  haveI : InitiallySmall.{u+1} (Nb s) := small_nb s
  let T0 : Nb s := mkNb s (𝟙 S) inferInstance s (Category.comp_id _)
  obtain ⟨Y, g, hg, y, hy⟩ := h (fiberMk.{u+1} (p := p s) (U := T0) (𝟙 S))
  obtain ⟨V, a, rfl⟩ := fiberMk_jointly_surjective.{u+1} (p := p s) y
  let q : V ⟶ T0 := ⟨MorphismProperty.Over.homMk V.1.hom (Category.comp_id _) trivial, by
    apply CategoryTheory.Over.OverMorphism.ext
    exact CategoryTheory.Over.w V.2⟩
  have h1 : fiberMk.{u+1} (p := p s) (a ≫ g) = fiberMk.{u+1} (p := p s) ((p s).map q ≫ 𝟙 S) :=
    ((fiber_map_fiberMk.{u+1} (p s) a g).symm.trans hy).trans
      (fiberMk_map_comp.{u+1} (p s) q (𝟙 S)).symm
  obtain ⟨W, k, hk⟩ := exists_of_fiberMk_eq_fiberMk.{u+1} h1
  have h2 : (p s).map k ≫ (p s).map q ≫ 𝟙 S = W.1.hom :=
    (congrArg (fun z => (p s).map k ≫ z) (Category.comp_id ((p s).map q))).trans
      (CategoryTheory.Over.w ((Scheme.Etale.forget S).map k.1))
  have e : W.1.hom = ((p s).map k ≫ a) ≫ g :=
    h2.symm.trans (hk.symm.trans (Category.assoc _ _ _).symm)
  have h3 : T W.1.hom :=
    (congrArg (fun z : (p s).obj W ⟶ S => T.arrows z) e).mpr (T.downward_closed hg _)
  let w : Spec (.of Ω) ⟶ (p s).obj W := W.2.left
  have h4 : w ≫ W.1.hom = s := CategoryTheory.Over.w W.2
  exact ⟨(p s).obj W, W.1.hom, W.1.prop, w default, h3,
    congrArg (fun z : Spec (.of Ω) ⟶ S => z default) h4⟩

end

noncomputable def gpt (S : Scheme.{u}) (x : S) :
    Spec (.of (SeparableClosure (S.residueField x))) ⟶ S :=
  (Scheme.SpecToEquivOfField (SeparableClosure (S.residueField x)) _).2
    ⟨x, CommRingCat.ofHom (algebraMap (S.residueField x) _)⟩

lemma gpt_default (S : Scheme.{u}) (x : S) : gpt S x default = x := by
  simp [gpt, Scheme.SpecToEquivOfField]

lemma enough : Scheme.etaleTopology.{u}.HasEnoughPoints.{u+1} := by
  have hs : HasSheafify Scheme.etaleTopology.{u} (Type (u+1)) := inferInstance
  refine ⟨ObjectProperty.ofObj (fun i : (Σ S : Scheme.{u}, S) => bigPt (gpt i.1 i.2)), ?_, ?_⟩
  · infer_instance
  · apply ObjectProperty.IsConservativeFamilyOfPoints.mk'.{u+1}
    intro X T hT
    apply cov'
    intro x
    obtain ⟨V, f, hf, v, hv, hx⟩ := exists_nb (gpt X x) T
      (hT ⟨bigPt (gpt X x), ObjectProperty.ofObj_apply _ (⟨X, x⟩ : Σ S : Scheme.{u}, S)⟩)
    exact ⟨V, f, hf, v, hv, hx.trans (gpt_default X x)⟩

lemma part1 (X : Scheme.{u}) : (Scheme.etaleTopology.over X).HasEnoughPoints.{u + 1} := by
  have h2 : HasSheafify Scheme.etaleTopology.{u} (Type (u+1)) := inferInstance
  have h3 : HasSheafify (Scheme.etaleTopology.{u}.over X) (Type (u+1)) := inferInstance
  have h4 : Scheme.etaleTopology.{u}.WEqualsLocallyBijective (Type (u+1)) := inferInstance
  obtain ⟨P, _, hP⟩ := enough.{u}
  exact ⟨_, inferInstance, ObjectProperty.IsConservativeFamilyOfPoints.over.{u+1} hP X⟩

def badSieve : Sieve (Bool : Type) where
  arrows _ f := ∀ y, f y = true
  downward_closed := by
    intro Y Z f hf g y
    exact hf (g y)

end P145821

theorem OMA.solution : type_of% @OMA.S_mo_145821.main := by
  refine ⟨P145821.part1, ?_, ?_⟩
  · intro C _ J _ U S
    constructor
    · intro h A x
      obtain ⟨Y, f, hf, y, hy⟩ := A.jointly_surjective S h x
      exact ⟨Y, f, hf, y, hy⟩
    · intro h
      obtain ⟨P, _, hP⟩ := GrothendieckTopology.HasEnoughPoints.exists_objectProperty J
      obtain ⟨ι, Z, g, rfl⟩ := S.exists_eq_ofArrows
      rw [hP.jointly_reflect_ofArrows_mem_of_small]
      intro Φ x
      obtain ⟨V, f, ⟨_, b, _, ⟨i⟩, hb⟩, y, hy⟩ := h Φ.obj x
      refine ⟨i, Φ.obj.fiber.map b y, ?_⟩
      rw [← hy, ← hb, Φ.obj.fiber.map_comp]
      rfl
  · refine ⟨Type, inferInstance, ⊥, Bool, P145821.badSieve,
      ⟨_, inferInstance, GrothendieckTopology.isConservative_pointsBot _⟩, ?_, ?_⟩
    · rw [GrothendieckTopology.bot_covering]
      intro h
      have h2 := (Sieve.id_mem_iff_eq_top (S := P145821.badSieve)).2 h
      have h3 : false = true := h2 false
      exact Bool.false_ne_true h3
    · rintro A ⟨x⟩
      let c : (Bool : Type) ⟶ Bool := ↾(fun _ => true)
      exact ⟨Bool, c, fun _ => rfl, ⟨x⟩⟩
