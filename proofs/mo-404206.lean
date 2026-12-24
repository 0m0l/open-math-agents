import OMAStatements.S_mo_404206
import Mathlib

-- Problem: mo-404206
-- Upstream: https://mathoverflow.net/questions/404206
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_404206
open CategoryTheory Opposite PresheafOfModules OMA.S_mo_404206
universe u v w m
variable {C : Type v} [Category.{w} C] (J : GrothendieckTopology C)

lemma descend (P : Cᵒᵖ ⥤ Ab.{m})
    (h : ∀ X, Presheaf.IsSheaf (J.over X) ((Over.forget X).op ⋙ P)) :
    Presheaf.IsSheaf J P := by
  intro E X S hs t ht
  let A := Over.mk (𝟙 X)
  let T := (Sieve.overEquiv A).symm S
  let s : Presieve.FamilyOfElements (((Over.forget X).op ⋙ P) ⋙ coyoneda.obj (op E))
      T.arrows := fun _ f hf => t f.left hf
  have hc : s.Compatible := by
    intro Y Z W a b f g hf hg e
    exact ht a.left b.left (f₁ := f.left) (f₂ := g.left) hf hg
      (congrArg (fun k : W ⟶ A => k.left) e)
  obtain ⟨z,hz,hu⟩ := h X E T (J.overEquiv_symm_mem_over A S hs) s hc
  refine ⟨z, ?_, fun y hy => hu y (fun _ f hf => hy f.left hf)⟩
  intro Y f hf
  exact hz (Over.homMk (U := Over.mk f) (V := A) f (Category.comp_id f)) hf

def diagF : C ⥤ Arrow C where
  obj X := Arrow.mk (𝟙 X)
  map f := Arrow.homMk' f f (by simp)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

def inc : Arrow.leftFunc (C := C) ⋙ diagF ⟶ 𝟭 _ where
  app a := Arrow.homMk' (𝟙 a.left) a.hom rfl
  naturality a b f := by
    ext
    · change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
      simp
    · exact Arrow.w f

variable (R : Cᵒᵖ ⥤ RingCat.{u})
abbrev L := pushforward₀.{m} Arrow.leftFunc R
abbrev D := pushforward₀.{m} diagF (Arrow.leftFunc.op ⋙ R)

def forward : Modules.{u,v,w,m} J R ⥤ CartesianFamilies J R where
  obj M := ⟨(L R).obj M.obj, fun x =>
    (Over.forget x).op_comp_isSheaf_of_isSheaf (J.over x) J _ M.property,
    fun _ _ f hf => by
      change IsIso (M.obj.presheaf.map f.left.op)
      infer_instance⟩
  map f := ⟨(L R).map f.hom⟩

noncomputable def cmp (M : CartesianFamilies.{u,v,w,m} J R) :
    M.obj ⟶ (L R).obj ((D R).obj M.obj) :=
  homMk (Functor.whiskerRight (NatTrans.op (inc (C := C))) M.obj.presheaf) (by
    intro X r z
    refine (M.obj.map_smul (inc.app X.unop).op r z).trans ?_
    have e : (Arrow.leftFunc.op ⋙ R).map (inc.app X.unop).op = 𝟙 (R.obj (op X.unop.left)) :=
      R.map_id _
    rw [CategoryTheory.congr_fun e r]
    rfl)

instance cmpIso (M : CartesianFamilies.{u,v,w,m} J R) : IsIso (cmp J R M) := by
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (toPresheaf _) ?_ _
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro X
  exact M.property.2 (inc.app X.unop) (inferInstanceAs (IsIso (𝟙 X.unop.left)))

def back : CartesianFamilies.{u,v,w,m} J R ⥤ Modules J R where
  obj M := ⟨(D R).obj M.obj, by
    apply descend
    intro x
    exact (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft (slice x).op
      ((toPresheaf _).mapIso (@asIso _ _ _ _ (cmp J R M) (cmpIso J R M))))).mp (M.property.1 x)⟩
  map f := ⟨(D R).map f.hom⟩

noncomputable def comparison : 𝟭 (CartesianFamilies.{u,v,w,m} J R) ≅ back J R ⋙ forward J R :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (@asIso _ _ _ _ (cmp J R M) (cmpIso J R M))) (by
    intro M N f
    ext X z
    exact (naturality_apply f.hom (inc.app X.unop).op z).symm)

end OMA.Aux_mo_404206

open OMA.Aux_mo_404206 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_404206.main := by
  intro C c S p hp h
  exact ⟨CategoryTheory.Equivalence.mk (forward _ _) (back _ _) (Iso.refl _) (comparison _ _).symm⟩
