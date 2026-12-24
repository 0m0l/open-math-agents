import OMAStatements.S_mo_261706
import Mathlib

-- Problem: mo-261706
-- Upstream: https://mathoverflow.net/questions/261706
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits


namespace OMA.Aux_mo_261706
open OMA.S_mo_261706
universe u
variable {U R : Type u} [CommRing R] {α : CechCocycle2 U R}

lemma extHom {M N : CocycleTwistedMod U R α} {f g : CocycleTwistedModHom M N}
    (h : ∀ i, f.app i = g.app i) : f = g := by
  cases f
  cases g
  congr
  exact funext h

lemma conservative : (untwistEval U R α).ReflectsIsomorphisms where
  reflects {M N} f _ := by
    have H (i : U) : IsIso (f.app i) :=
      (Pi.eval (fun _ : U => ModuleCat.{u} R) i).map_isIso ((untwistEval U R α).map f)
    let g : N ⟶ M := {
      app := fun i => inv (f.app i)
      comm := by
        intro i j
        apply (cancel_epi (f.app i)).mp
        rw [IsIso.hom_inv_id_assoc, ← Category.assoc, f.comm, Category.assoc,
          IsIso.hom_inv_id, Category.comp_id] }
    exact ⟨g, extHom (fun i => IsIso.hom_inv_id (f.app i)),
      extHom (fun i => IsIso.inv_hom_id (f.app i))⟩

abbrev ev (α : CechCocycle2 U R) (i : U) :=
  untwistEval U R α ⋙ Pi.eval (fun _ : U => ModuleCat.{u} R) i

variable {I : Type u} (K : Discrete I ⥤ CocycleTwistedMod U R α)

noncomputable def tr (i j : U) : colimit (K ⋙ ev α i) ≅ colimit (K ⋙ ev α j) :=
  colim.mapIso (Discrete.natIso (F := K ⋙ ev α i) (G := K ⋙ ev α j)
    fun a => (K.obj a).trans i j)

lemma inj_tr (i j : U) (a : Discrete I) :
    colimit.ι (K ⋙ ev α i) a ≫ (tr K i j).hom =
      ((K.obj a).trans i j).hom ≫ colimit.ι (K ⋙ ev α j) a :=
  colimit.ι_map (Discrete.natIso (F := K ⋙ ev α i) (G := K ⋙ ev α j)
    fun b => (K.obj b).trans i j).hom a

noncomputable def total : CocycleTwistedMod U R α where
  fiber i := colimit (K ⋙ ev α i)
  trans := tr K
  trans_refl i := by
    apply Iso.ext
    apply colimit.hom_ext
    intro a
    erw [inj_tr, (K.obj a).trans_refl, Iso.refl_hom, Iso.refl_hom,
      Category.id_comp]
  trans_cocycle i j k := by
    apply colimit.hom_ext
    intro a
    erw [← Category.assoc, inj_tr, Category.assoc, inj_tr, ← Category.assoc,
      (K.obj a).trans_cocycle, Linear.smul_comp, Linear.comp_smul, inj_tr]
    rfl

noncomputable def cone : Cocone K where
  pt := total K
  ι := Discrete.natTrans fun a => {
    app := fun i => colimit.ι (K ⋙ ev α i) a
    comm := fun i j => inj_tr K i j a }


variable {K}

noncomputable def assemble (c : Cocone K)
    (h : ∀ i, IsColimit ((ev α i).mapCocone c)) : IsColimit c := by
  let d (s : Cocone K) (i : U) : c.pt.fiber i ⟶ s.pt.fiber i :=
    (h i).desc ((ev α i).mapCocone s)
  have fac (s : Cocone K) (i : U) (a : Discrete I) :
      (c.ι.app a).app i ≫ d s i = (s.ι.app a).app i :=
    (h i).fac ((ev α i).mapCocone s) a
  refine IsColimit.mk (fun s => { app := d s, comm := ?_ }) ?_ ?_
  · intro i j
    apply (h i).hom_ext
    intro a
    change (c.ι.app a).app i ≫ _ = (c.ι.app a).app i ≫ _
    erw [← Category.assoc, fac, (s.ι.app a).comm, ← Category.assoc,
      (c.ι.app a).comm, Category.assoc, fac]
  · intro s a
    exact extHom (fun i => fac s i a)
  · intro s m hm
    apply extHom
    intro i
    apply (h i).hom_ext
    intro a
    change (c.ι.app a).app i ≫ m.app i = (c.ι.app a).app i ≫ d s i
    rw [fac]
    exact congrArg (fun f : K.obj a ⟶ s.pt => f.app i) (hm a)

variable (K)

noncomputable def fiberColim (i : U) : IsColimit ((ev α i).mapCocone (cone K)) :=
  colimit.isColimit (K ⋙ ev α i)

noncomputable def coverColim : IsColimit ((untwistEval U R α).mapCocone (cone K)) := by
  let E := fun i => Pi.eval (fun _ : U => ModuleCat.{u} R) i
  refine IsColimit.mk (fun s i => (fiberColim K i).desc ((E i).mapCocone s)) ?_ ?_
  · intro s a
    funext i
    exact (fiberColim K i).fac ((E i).mapCocone s) a
  · intro s m hm
    funext i
    exact (fiberColim K i).uniq ((E i).mapCocone s) (m i) (fun a => congrFun (hm a) i)

end OMA.Aux_mo_261706
open OMA.Aux_mo_261706 OMA.S_mo_261706

theorem OMA.solution : type_of% @OMA.S_mo_261706.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y A B _ _ _ _ I _ _ F G P Q _ _ _ _ h
    obtain ⟨e⟩ := h
    have hr : ReflectsColimitsOfShape (Discrete I) P :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    have hp : PreservesColimitsOfShape (Discrete I) (F ⋙ P) :=
      preservesColimitsOfShape_of_natIso e.symm
    have hf : PreservesColimitsOfShape (Discrete I) F :=
      preservesColimitsOfShape_of_reflects_of_preserves F P
    refine ⟨hr, hf, fun D => ?_⟩
    change IsIso (sigmaComparison F D)
    infer_instance
  · intro R S A B _ _ _ _ φ r s ψ I h
    exact ⟨inferInstance, inferInstance,
      ⟨(ModuleCat.restrictScalarsComp r ψ).symm ≪≫
        ModuleCat.restrictScalarsComp' φ s _ h⟩, inferInstance⟩
  · intro U R S _ _ ρ α I
    refine ⟨conservative, ⟨⟨fun K => HasColimit.mk
      ⟨cone K, assemble _ (fiberColim K)⟩⟩⟩, ⟨fun {K} => ?_⟩, ⟨Iso.refl _⟩, ⟨fun {K} => ?_⟩⟩
    · exact preservesColimit_of_preserves_colimit_cocone
        (assemble _ (fiberColim K)) (coverColim K)
    · apply preservesColimit_of_preserves_colimit_cocone (assemble _ (fiberColim K))
      apply assemble
      intro i
      exact isColimitOfPreserves (ModuleCat.restrictScalars ρ) (fiberColim K i)
