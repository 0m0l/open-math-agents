import OMAStatements.S_mo_408354

namespace OMA.S_mo_408354

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

variable {R G : Type} [CommRing R] [Group G]

private abbrev underlying : Rep R G ⥤ ModuleCat R := forget₂ _ _

private def coindRetraction (A : Rep R G) : underlying.obj (Coind A) ⟶ underlying.obj A :=
  ModuleCat.ofHom
    { toFun := fun x ↦ x.val 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma coindι_retraction (A : Rep R G) :
    underlying.map (coindι A) ≫ coindRetraction A = 𝟙 (underlying.obj A) := by
  apply ModuleCat.hom_ext
  ext x
  change A.ρ 1 x = x
  simp

private lemma coeffSeq_exact (A : Rep R G) : (coeffSeq A).ShortExact := by
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) ?_ inferInstance
  apply (Rep.mono_iff_injective _).2
  intro x y h
  have h' := congrArg (fun z : Coind A ↦ z.val 1) h
  change A.ρ 1 x = A.ρ 1 y at h'
  simpa using h'

private def coeffSeq_split (A : Rep R G) : ((coeffSeq A).map underlying).Splitting :=
  let h := (coeffSeq_exact A).map_of_exact (underlying (R := R) (G := G))
  ShortComplex.Splitting.ofExactOfRetraction _ h.exact (coindRetraction A) (coindι_retraction A) h.epi_g

private lemma tensor_split_exact (X : Rep R G) {S : ShortComplex (Rep R G)}
    (h : (S.map underlying).Splitting) : (S.map (tensorLeft X)).ShortExact := by
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful underlying
  exact (h.map (tensorLeft (underlying.obj X))).shortExact

private lemma coind_acyclic (A : Rep R G) (n : ℕ) : IsZero (groupCohomology (Coind A) (n + 1)) :=
  (isZero_groupCohomology_succ_of_subsingleton _ n).of_iso
    (groupCohomology.coindIso (Rep.trivial R (⊥ : Subgroup G) A) (n + 1))

local instance (M : GComplex R G) : (tensorCoeffs M).Additive := tensorCoeffsAdditive M
local instance : (bicomplexTotal R).Additive := bicomplexTotalAdditive

private lemma sigma_shortExact {I : Type} (S : I → ShortComplex (ModuleCat R))
    (hs : ∀ i, (S i).ShortExact) :
    (ShortComplex.mk (Limits.Sigma.map (fun i ↦ (S i).f)) (Limits.Sigma.map (fun i ↦ (S i).g))
      (by
        rw [Limits.Sigma.map_comp_map]
        apply Limits.Sigma.hom_ext
        intro i
        rw [Limits.Sigma.ι_map, (S i).zero, zero_comp, comp_zero])).ShortExact := by
  let X₁ := Discrete.functor (fun i : I ↦ (S i).X₁)
  let X₂ := Discrete.functor (fun i : I ↦ (S i).X₂)
  let X₃ := Discrete.functor (fun i : I ↦ (S i).X₃)
  let f : X₁ ⟶ X₂ := Discrete.natTrans (fun i ↦ (S i.as).f)
  let g : X₂ ⟶ X₃ := Discrete.natTrans (fun i ↦ (S i.as).g)
  let D : ShortComplex (Discrete I ⥤ ModuleCat R) := ShortComplex.mk f g (by
    apply NatTrans.ext
    funext i
    exact (S i.as).zero)
  have hD : D.ShortExact := by
    refine .mk' ?_ ((NatTrans.mono_iff_mono_app D.f).mpr (fun i ↦ (hs i.as).mono_f))
      ((NatTrans.epi_iff_epi_app D.g).mpr (fun i ↦ (hs i.as).epi_g))
    refine D.exact_iff_isZero_homology.mpr (Functor.isZero _ fun i ↦ ?_)
    exact (ShortComplex.mapHomologyIso D ((evaluation _ _).obj i)).isZero_iff.mp
      ((S i.as).exact_iff_isZero_homology.mp (hs i.as).exact)
  exact hD.map_of_exact colim

private lemma bicomplexTotal_shortExact (S : ShortComplex (HomologicalComplex₂ (ModuleCat R) upZ upZ))
    (hS : S.ShortExact) : (S.map (bicomplexTotal R)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let p := ComplexShape.π upZ upZ upZ
  let I := p ⁻¹' ({n} : Set ℤ)
  let E (i : I) : HomologicalComplex₂ (ModuleCat R) upZ upZ ⥤ ModuleCat R :=
    HomologicalComplex.eval _ upZ i.val.1 ⋙ HomologicalComplex.eval _ upZ i.val.2
  let F (i : I) := S.map (E i)
  have hF (i : I) : (F i).ShortExact := hS.map_of_exact (E i)
  exact sigma_shortExact F hF

private lemma totalSequence_exact [Fintype G] (M : GComplex R G) (A : Rep R G) :
    (totalSequence M A).ShortExact := by
  have h₁ : ((coeffSeq A).map (tensorCoeffs M)).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦
      tensor_split_exact (M.X i) (coeffSeq_split A)
  have h₂ := h₁.map_of_exact ((tateComplexFunctor R G).mapHomologicalComplex upZ)
  exact bicomplexTotal_shortExact _ h₂

private lemma invariantHom_map {A B : Rep R G} (f : A ⟶ B) (x : A.ρ.invariants) :
    invariantHom ((Rep.invariantsFunctor R G).map f x) = invariantHom x ≫ f := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro z
  change (z : R) • f.hom x.val = f.hom ((z : R) • x.val)
  exact (map_smul f.hom z x.val).symm

private lemma invariantHom_add {A : Rep R G} (x y : A.ρ.invariants) :
    invariantHom (x + y) = invariantHom x + invariantHom y := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro z
  exact smul_add z x.val y.val

private lemma insertInvariant_map (M : GComplex R G) {A B : Rep R G} (f : A ⟶ B)
    (x : A.ρ.invariants) :
    insertInvariant M ((Rep.invariantsFunctor R G).map f x) =
      insertInvariant M x ≫ (tensorCoeffs M).map f := by
  ext i : 1
  change (ρ_ (M.X i)).inv ≫ M.X i ◁ invariantHom ((Rep.invariantsFunctor R G).map f x) =
    ((ρ_ (M.X i)).inv ≫ M.X i ◁ invariantHom x) ≫ M.X i ◁ f
  rw [invariantHom_map, whiskerLeft_comp, Category.assoc]

private lemma insertInvariant_add (M : GComplex R G) {A : Rep R G} (x y : A.ρ.invariants) :
    insertInvariant M (x + y) = insertInvariant M x + insertInvariant M y := by
  ext i : 1
  change (ρ_ (M.X i)).inv ≫ M.X i ◁ invariantHom (x + y) =
    ((ρ_ (M.X i)).inv ≫ M.X i ◁ invariantHom x) + ((ρ_ (M.X i)).inv ≫ M.X i ◁ invariantHom y)
  rw [invariantHom_add, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]

private lemma cupFromLift_add [Fintype G] (M : GComplex R G) {A : Rep R G}
    (hA : (totalSequence M A).ShortExact) (hQ : (totalSequence M (coindQuotient A)).ShortExact) (n : ℤ)
    (x y : groupCohomology (coindQuotient (coindQuotient A)) 0) :
    cupFromLift M hA hQ n (x + y) = cupFromLift M hA hQ n x + cupFromLift M hA hQ n y := by
  unfold cupFromLift
  rw [map_add, insertInvariant_add, Functor.map_add, HomologicalComplex.homologyMap_add,
    Preadditive.add_comp]

private lemma cupFromLift_zero_of_image [Fintype G] (M : GComplex R G) {A : Rep R G}
    (hA : (totalSequence M A).ShortExact) (hQ : (totalSequence M (coindQuotient A)).ShortExact) (n : ℤ)
    (x : groupCohomology (Coind (coindQuotient A)) 0) :
    cupFromLift M hA hQ n ((groupCohomology.functor R G 0).map (coeffSeq (coindQuotient A)).g x) = 0 := by
  have hNat : (groupCohomology.functor R G 0).map (coeffSeq (coindQuotient A)).g ≫
      (groupCohomology.H0Iso (coindQuotient (coindQuotient A))).hom =
      (groupCohomology.H0Iso (Coind (coindQuotient A))).hom ≫ (Rep.invariantsFunctor R G).map (coeffSeq (coindQuotient A)).g := by
    rw [groupCohomology.functor_map]
    exact groupCohomology.map_id_comp_H0Iso_hom _
  have h := congrArg (fun f => f x) hNat
  change (groupCohomology.H0Iso (coindQuotient (coindQuotient A))).hom
    ((groupCohomology.functor R G 0).map (coeffSeq (coindQuotient A)).g x) =
    (Rep.invariantsFunctor R G).map (coeffSeq (coindQuotient A)).g ((groupCohomology.H0Iso (Coind (coindQuotient A))).hom x) at h
  unfold cupFromLift
  rw [h, insertInvariant_map, (tateTotal (R := R) (G := G)).map_comp,
    HomologicalComplex.homologyMap_comp, Category.assoc]
  let pre : tateHyper M n ⟶ (totalSequence M (coindQuotient A)).X₂.homology n :=
    HomologicalComplex.homologyMap
      (tateTotal.map (insertInvariant M ((groupCohomology.H0Iso (Coind (coindQuotient A))).hom x))) n
  have hn : upZ.Rel n (n + 1) := rfl
  have hm : upZ.Rel (n + 1) (n + 2) := by simp [add_assoc]
  let last : (totalSequence M (coindQuotient A)).X₁.homology (n + 1) ⟶
      (totalSequence M A).X₁.homology (n + 2) := hA.δ (n + 1) (n + 2) hm
  change pre ≫ HomologicalComplex.homologyMap (totalSequence M (coindQuotient A)).g n ≫
    hQ.δ n (n + 1) hn ≫ last = 0
  rw [hQ.comp_δ_assoc, zero_comp, comp_zero]

private lemma additiveFactor {X Y Z : Type} [AddGroup X] [AddGroup Y] [AddGroup Z]
    (f : X →+ Y) (g : X →+ Z) (hf : Function.Surjective f) (hg : ∀ x, f x = 0 → g x = 0) :
    ∃ h : Y →+ Z, ∀ x, h (f x) = g x := by
  choose r hr using hf
  have agree (x y : X) (eq : f x = f y) : g x = g y := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hg
    rw [map_sub, eq, sub_self]
  have lift (x : X) : g (r (f x)) = g x := agree _ _ (hr _)
  refine ⟨{ toFun := fun y ↦ g (r y), map_zero' := ?_, map_add' := ?_ }, lift⟩
  · exact hg _ (hr 0)
  · rintro _ _
    rename_i a b
    rw [← hr a, ← hr b, ← map_add f, lift, map_add g, lift, lift]

private lemma existsCup [Fintype G] (M : GComplex R G) (A : Rep R G) (n : ℤ) :
    ∃ (hA : (coeffSeq A).ShortExact) (hQ : (coeffSeq (coindQuotient A)).ShortExact)
      (hMA : (totalSequence M A).ShortExact) (hMQ : (totalSequence M (coindQuotient A)).ShortExact),
      Function.Surjective (coefficientClass hA hQ) ∧
        ∃ cup : groupCohomology A 2 →+ (tateHyper M n ⟶ tateHyper (tensorTermwise M A) (n + 2)),
          ∀ x, cup (coefficientClass hA hQ x) = cupFromLift M hMA hMQ n x := by
  let hA := coeffSeq_exact A
  let hQ := coeffSeq_exact (coindQuotient A)
  let hMA := totalSequence_exact M A
  let hMQ := totalSequence_exact M (coindQuotient A)
  let d₀ := groupCohomology.δ hQ 0 1 rfl
  let d₁ := groupCohomology.δ hA 1 2 rfl
  have : Epi d₀ := groupCohomology.epi_δ_of_isZero hQ 0 (coind_acyclic (coindQuotient A) 0)
  have : IsIso d₁ := groupCohomology.isIso_δ_of_isZero hA 1 (coind_acyclic A 0) (coind_acyclic A 1)
  have d₁_inj : Function.Injective d₁ := (ModuleCat.mono_iff_injective _).mp inferInstance
  have class_sur : Function.Surjective (coefficientClass hA hQ) :=
    ((ModuleCat.epi_iff_surjective d₁).mp inferInstance).comp ((ModuleCat.epi_iff_surjective d₀).mp inferInstance)
  let lift := cupFromLift M hMA hMQ n
  have lift_add := cupFromLift_add M hMA hMQ n
  let liftAdd : groupCohomology (coindQuotient (coindQuotient A)) 0 →+ (tateHyper M n ⟶ tateHyper (tensorTermwise M A) (n + 2)) :=
    AddMonoidHom.mk' lift lift_add
  refine ⟨hA, hQ, hMA, hMQ, class_sur, additiveFactor (coefficientClass hA hQ).hom.toAddMonoidHom
    liftAdd class_sur ?_⟩
  intro x hx
  have hd₀ : d₀ x = 0 := d₁_inj (by
    rw [map_zero]
    exact hx)
  let S := groupCohomology.mapShortComplex₃ hQ (i := 0) (j := 1) rfl
  have hExact : S.Exact := groupCohomology.mapShortComplex₃_exact hQ rfl
  have hx' : x ∈ LinearMap.ker S.g.hom := hd₀
  rw [← hExact.moduleCat_range_eq_ker] at hx'
  obtain ⟨y, hy⟩ := hx'
  change (groupCohomology.functor R G 0).map (coeffSeq (coindQuotient A)).g y = x at hy
  rw [← hy]
  exact cupFromLift_zero_of_image M hMA hMQ n y

end
end OMA.S_mo_408354

open OMA.S_mo_408354 in
theorem OMA.solution : type_of% @OMA.S_mo_408354.main := by
  intro G _ _ M _ C n
  exact existsCup M C n
