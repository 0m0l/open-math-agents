import OMAStatements.S_mo_464815

open CategoryTheory AlgebraicGeometry Limits
open OMA.S_mo_464815

namespace OMA.P_mo_464815

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

private theorem finiteType_of_iso {R : Sheaf J RingCat.{u}}
    {M N : SheafOfModules.{u} R} (e : M ≅ N) (h : M.IsFiniteType) :
    N.IsFiniteType := by
  let _ := h
  obtain ⟨d, hd⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  let d' : N.LocalGeneratorsData :=
    { I := d.I
      X := d.X
      coversTop := d.coversTop
      generators i := (d.generators i).ofEpi
        (((SheafOfModules.overFunctor R (d.X i)).mapIso e).hom) }
  have hd' : d'.IsFiniteType := by
    obtain ⟨hgen⟩ := hd
    constructor
    intro i
    let _ : (d.generators i).IsFiniteType := hgen i
    dsimp only [d']
    infer_instance
  exact { exists_localGeneratorsData := ⟨d', hd'⟩ }

private theorem coherent_of_iso {V : Scheme.{u}}
    {M N : SheafOfModules.{u} V.ringCatSheaf}
    (e : M ≅ N) (h : CoherentOnScheme M) : CoherentOnScheme N := by
  refine ⟨finiteType_of_iso e h.1, ?_⟩
  intro U n g
  let eU := (SheafOfModules.overFunctor V.ringCatSheaf U).mapIso e
  exact finiteType_of_iso (kernelCompMono g eU.inv) (h.2 U n (g ≫ eU.inv))

variable {R : Sheaf J RingCat.{u}} {S : Sheaf K RingCat.{u}}
  (f : C ⥤ D) [f.IsContinuous J K]

/-- The candidate inverse image is already a sheaf before sheafification. Its
comparison on the chart is induced by the counit and composition of restriction. -/
noncomputable def comparison {V : Scheme.{u}} (v : Chart R V)
    (φ : R ≅ (f.sheafPushforwardContinuous RingCat J K).obj S) :
    pullback f φ ⋙ restrict v ≅ restrict (compositeChart f v φ) := by
  let c := asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit
  let e := Functor.isoWhiskerLeft (SheafOfModules.pushforward.{u} φ.hom) c
  exact Functor.isoWhiskerRight e (restrict v) ≪≫
    SheafOfModules.pushforwardComp v.rings.hom φ.hom

theorem chart_pullback {V : Scheme.{u}} (v : Chart R V)
    (φ : R ≅ (f.sheafPushforwardContinuous RingCat J K).obj S)
    (F : SheafOfModules.{u} S)
    (hF : CoherentOnScheme ((restrict (compositeChart f v φ)).obj F)) :
    Nonempty ((restrict v).obj ((pullback f φ).obj F) ≅
      (restrict (compositeChart f v φ)).obj F) ∧
    CoherentOnScheme ((restrict v).obj ((pullback f φ).obj F)) := by
  let e := (comparison f v φ).app F
  exact ⟨⟨e⟩, coherent_of_iso e.symm hF⟩

end OMA.P_mo_464815

theorem OMA.solution : type_of% @OMA.S_mo_464815.main := by
  intros
  exact OMA.P_mo_464815.chart_pullback _ _ _ _ (by assumption)
