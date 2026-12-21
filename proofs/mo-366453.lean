import OMAStatements.S_mo_366453

open OMA.S_mo_366453
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex CochainComplex
open scoped ZeroObject

namespace OMA.P_mo_366453

abbrev R.{u} := ULift.{u} ℤ
abbrev F.{v} := ULift.{v} ℤ
abbrev T.{v} := ULift.{v} (ZMod 2)
abbrev M.{u,v} := ModuleCat.{v} R.{u}
abbrev K.{u,v} := CochainComplex M.{u,v} ℤ

noncomputable def castMap.{u,v} : F.{v} →ₗ[R.{u}] T.{v} where
  toFun x := ⟨(x.down : ZMod 2)⟩
  map_add' x y := congrArg ULift.up (Int.cast_add x.down y.down)
  map_smul' r x := congrArg ULift.up
    ((Int.castRingHom (ZMod 2)).toAddMonoidHom.map_zsmul r.down x.down)

lemma surjCast.{u,v} : Function.Surjective castMap.{u,v} := by
  intro x
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective x.down
  exact ⟨⟨a⟩, ULift.ext _ _ ha⟩

noncomputable def S.{u,v} : ShortComplex K.{u,v} :=
  castMap.{u,v}.shortComplexKer.map (single M.{u,v} (ComplexShape.up ℤ) 0)

lemma shortS.{u,v} : S.{u,v}.ShortExact :=
  (LinearMap.shortExact_shortComplexKer (f := castMap.{u,v})
    (show Function.Surjective castMap.{u,v} from surjCast.{u,v})).map_of_exact _

lemma zeroHom.{u,v} (m : ModuleCat.of R.{u} T.{v} ⟶ ModuleCat.of R.{u} F.{v}) : m = 0 := by
  ext x
  have hx : (2 : R.{u}) • x = 0 := by
    obtain ⟨a⟩ := x
    apply ULift.ext
    change (2 : ℤ) • a = 0
    fin_cases a <;> decide
  have hm := congrArg m.hom hx
  simp only [map_smul, map_zero] at hm
  have hd := congrArg ULift.down hm
  change (2 : ℤ) * (m.hom x).down = 0 at hd
  change (m.hom x).down = 0
  omega

lemma noMap.{u,v} (m : S.{u,v}.X₃ ⟶ mappingCone S.{u,v}.f) : m = 0 := by
  change (single M.{u,v} (ComplexShape.up ℤ) 0).obj (ModuleCat.of R.{u} T.{v}) ⟶ _ at m
  apply from_single_hom_ext
  change m.f 0 = 0
  apply mappingCone.ext_to S.{u,v}.f 0 1 (by norm_num)
  · apply (isZero_single_obj_X (ComplexShape.up ℤ) 0
      (ModuleCat.of R.{u} (LinearMap.ker castMap.{u,v})) 1 (by norm_num)).eq_of_tgt
  · simp only [zero_comp]
    let e := singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (ModuleCat.of R.{u} T.{v})
    let e' := singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (ModuleCat.of R.{u} F.{v})
    have hh := zeroHom.{u,v} (e.inv ≫ m.f 0 ≫ (mappingCone.snd S.{u,v}.f).v 0 0 (add_zero 0) ≫ e'.hom)
    apply (cancel_mono e'.hom).mp
    apply (cancel_epi e.inv).mp
    erw [Category.assoc, zero_comp, comp_zero]
    exact hh

lemma notQuasi.{u,v} (m : S.{u,v}.X₃ ⟶ mappingCone S.{u,v}.f) : ¬ QuasiIso m := by
  intro hm
  have := hm
  have h : IsIso (homologyMap m (0 : ℤ)) := inferInstance
  rw [noMap.{u,v} m, homologyMap_zero] at h
  have hz : IsZero (S.{u,v}.X₃.homology 0) := by
    exact IsZero.of_mono_zero (S.{u,v}.X₃.homology 0) ((mappingCone S.{u,v}.f).homology 0)
  have hf : IsZero (ModuleCat.of R.{u} T.{v}) :=
    hz.of_iso (singleObjHomologySelfIso (ComplexShape.up ℤ) 0
      (ModuleCat.of R.{u} T.{v})).symm
  have he := hf.eq_of_src (𝟙 (ModuleCat.of R.{u} T.{v})) 0
  have he' := congrArg (fun t : ModuleCat.of R.{u} T.{v} ⟶ _ => t (1 : T.{v})) he
  change (1 : T.{v}) = 0 at he'
  exact one_ne_zero he'

noncomputable def zeroS.{u,v} (X : K.{u,v}) : ShortComplex K.{u,v} :=
  ShortComplex.mk (0 : (0 : K.{u,v}) ⟶ X) (𝟙 X) (by simp)

lemma shortZero.{u,v} (X : K.{u,v}) : (zeroS.{u,v} X).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((zeroS.{u,v} X).exact_iff_mono rfl |>.mpr ?_) ?_ ?_
  · change Mono (𝟙 X)
    infer_instance
  · change Mono (0 : (0 : K.{u,v}) ⟶ X)
    infer_instance
  · change Epi (𝟙 X)
    infer_instance

noncomputable def fromCone.{u,v} (X : K.{u,v}) : mappingCone (0 : (0 : K.{u,v}) ⟶ X) ⟶ X :=
  mappingCone.descShortComplex (zeroS.{u,v} X)

lemma fromConeQuasi.{u,v} (X : K.{u,v}) : QuasiIso (fromCone.{u,v} X) :=
  mappingCone.quasiIso_descShortComplex (shortZero.{u,v} X)

lemma inrQuasi.{u,v} (X : K.{u,v}) : QuasiIso (mappingCone.inr (0 : (0 : K.{u,v}) ⟶ X)) := by
  have := fromConeQuasi.{u,v} X
  apply (quasiIso_iff_comp_right _ (fromCone.{u,v} X)).mp
  have hh : mappingCone.inr (0 : (0 : K.{u,v}) ⟶ X) ≫ fromCone.{u,v} X = 𝟙 X :=
    mappingCone.inr_descShortComplex (zeroS.{u,v} X)
  rw [hh]
  infer_instance

set_option maxHeartbeats 1000000 in
lemma counter.{u,v} : ¬ (type_of% @OMA.S_mo_366453.main.{u,v}) := by
  intro hh
  letI := HasDerivedCategory.standard (ModuleCat.{v} R.{u})
  let Q := localize.{u,v} R.{u}
  let B : CochainComplex (ModuleCat.{v} R.{u}) ℤ := S.{u,v}.X₃
  let C : CochainComplex (ModuleCat.{v} R.{u}) ℤ := mappingCone S.{u,v}.f
  let p : C ⟶ B := mappingCone.descShortComplex S.{u,v}
  have : QuasiIso p := mappingCone.quasiIso_descShortComplex shortS.{u,v}
  have : IsIso (Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso M.{u,v} p).mpr inferInstance
  have hz : IsZero (Q.obj (0 : K.{u,v})) := Q.map_isZero (isZero_zero K.{u,v})
  let t := inv (Q.map p)
  have ht : Triangle.mk (0 : Q.obj (0 : K.{u,v}) ⟶ Q.obj B) t 0 ∈ distTriang (DerivedCategory M.{u,v}) := by
    apply (Triangle.distinguished_iff_of_isZero₁ _ hz).mpr
    change IsIso t
    infer_instance
  have ht0 : Triangle.mk (0 : Q.obj (0 : K.{u,v}) ⟶ Q.obj (0 : K.{u,v})) (0 : Q.obj (0 : K.{u,v}) ⟶ Q.obj (0 : K.{u,v})) 0 ∈ distTriang (DerivedCategory M.{u,v}) := by
    apply (Triangle.distinguished_iff_of_isZero₁ _ hz).mpr
    change IsIso (0 : Q.obj (0 : K.{u,v}) ⟶ Q.obj (0 : K.{u,v}))
    rw [← hz.eq_of_src (𝟙 _) 0]
    infer_instance
  obtain ⟨k, hk⟩ := hh R.{u} 0 0 0 0 B C 0 0 0 0 t 0 (𝟙 _) 0 0 ht0 ht
    (by simp) (by simp) (by simp) (by infer_instance)
  have := hk
  have := inrQuasi.{u,v} B
  have := fromConeQuasi.{u,v} C
  exact notQuasi.{u,v} (mappingCone.inr (0 : (0 : K.{u,v}) ⟶ B) ≫ k ≫ fromCone.{u,v} C) inferInstance

end OMA.P_mo_366453

open OMA.P_mo_366453

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366453.main) := counter
