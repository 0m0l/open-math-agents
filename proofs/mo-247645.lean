import OMAStatements.S_mo_247645

open OMA.S_mo_247645
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex CategoryTheory.Pretriangulated

namespace OMA.P_mo_247645

set_option maxHeartbeats 4000000 in
lemma cone_quasi {C : Type*} [Category C] [Abelian C]
    {A B D E : CochainComplex C ℤ} (f : A ⟶ B) (g : D ⟶ E)
    (a : A ⟶ D) (b : B ⟶ E) (h : f ≫ b = a ≫ g)
    [QuasiIso a] [QuasiIso b] : QuasiIso (mappingCone.map f g a b h) := by
  letI := HasDerivedCategory.standard C
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  let m := DerivedCategory.Q.mapTriangle.map (mappingCone.triangleMap f g a b h)
  exact isIso₃_of_isIso₁₂ m
    (DerivedCategory.mappingCone_triangle_distinguished f)
    (DerivedCategory.mappingCone_triangle_distinguished g)
    (by change IsIso (DerivedCategory.Q.map a); infer_instance)
    (by change IsIso (DerivedCategory.Q.map b); infer_instance)

lemma cone_short {C : Type*} [Category C] [Abelian C]
    {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    (mappingCone.triangleRotateShortComplex f).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  exact (mappingCone.triangleRotateShortComplexSplitting f i).shortExact

end OMA.P_mo_247645

open OMA.P_mo_247645

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_247645.main := by
  intro R _ Q M q hq hk hp
  have hs := cone_short (attach q)
  have hm : Mono (endpoint q) := hs.mono_f
  let e : cokernel (endpoint q) ≅ Q⟦(1 : ℤ)⟧ :=
    (colimit.isColimit (parallelPair (endpoint q) 0)).coconePointUniqueUpToIso hs.gIsCokernel
  have he : endpoint q ≫ collapse q = biprod.desc (𝟙 M) (𝟙 M) := by
    have hh : endpoint q ≫ adjustment q = homotopyCofiber.inr (biprod.lift (𝟙 M) (-𝟙 M)) := by
      unfold endpoint adjustment
      change mappingCone.inr (attach q) ≫ mappingCone.map (attach q) (attach (𝟙 M)) q (𝟙 _) _ = mappingCone.inr (attach (𝟙 M))
      simp [mappingCone.map]
    unfold collapse
    rw [← Category.assoc, hh]
    apply biprod.hom_ext'
    · simpa only [← Category.assoc, cylinder.ι₀, biprod.inl_desc] using cylinder.ι₀_π M
    · simpa only [← Category.assoc, cylinder.ι₁, biprod.inr_desc] using cylinder.ι₁_π M
  refine ⟨hm, ⟨e, ?_, ?_⟩, he, ?_, ?_⟩
  · exact isKProjective_of_iso e.symm
  · intro n
    exact Projective.of_iso (((HomologicalComplex.eval _ _ n).mapIso e) ≪≫ Q.shiftFunctorObjXIso 1 n (n + 1) rfl).symm (hp (n + 1))
  · refine epi_of_epi_fac (f := biprod.inl ≫ endpoint q) (g := collapse q) (h := 𝟙 M) ?_
    simp [Category.assoc, he]
  · have ha : QuasiIso (adjustment q) := by
      unfold adjustment
      apply cone_quasi
    have hb : QuasiIso (cylinder.π M) :=
      (cylinder.homotopyEquiv M (fun j => ⟨j - 1, by change j - 1 + 1 = j; omega⟩)).quasiIso_hom
    unfold collapse
    infer_instance
