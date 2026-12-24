import OMAStatements.S_mo_481366

open OMA.S_mo_481366 CategoryTheory Opposite

namespace OMA.P_mo_481366

universe u

variable {R : Type (u+1)} [Ring R]

abbrev star : CompHaus.{u} := CompHaus.of PUnit.{u+1}

abbrev atPoint (S : CompHaus.{u}) (s : S) : star ⟶ S :=
  CompHausLike.const star s

abbrev restrict (M : CondensedMod.{u} R) (S : CompHaus.{u}) (s : S) :=
  M.obj.map (atPoint S s).op

lemma restrict_natural {M N : CondensedMod.{u} R} (f : M ⟶ N)
    (S : CompHaus.{u}) (s : S) (y : M.obj.obj (op S)) :
    restrict N S s (f.hom.app (op S) y) =
      f.hom.app (op star) (restrict M S s y) := by
  exact ConcreteCategory.congr_hom (f.hom.naturality (atPoint S s).op).symm y

lemma app_inj {M N : CondensedMod.{u} R} (f : M ⟶ N) [Mono f]
    (S : CompHaus.{u}) : Function.Injective (f.hom.app (op S)) := by
  apply (ModuleCat.mono_iff_injective _).mp
  exact ((NatTrans.mono_iff_mono_app f.hom).mp
    ((Sheaf.Hom.mono_iff_presheaf_mono _ _ _).mp inferInstance)) _

lemma points_iso (M : CondensedMod.{u} R) :
    IsIso ((points R).map (counit M)) :=
  inferInstanceAs (IsIso ((points R).map
    ((CondensedMod.LocallyConstant.adjunction R).counit.app M)))

lemma counit_mono (M : CondensedMod.{u} R) : Mono (counit M) := by
  letI := points_iso M
  have hi := (ModuleCat.mono_iff_injective ((points R).map (counit M))).mp inferInstance
  apply (Sheaf.Hom.mono_iff_presheaf_mono _ _ _).mpr
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro S
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  change (a : LocallyConstant S.unop ((points R).obj M)) = b
  apply LocallyConstant.ext
  intro s
  have he := congrArg (fun y => restrict M S.unop s y) h
  change restrict M S.unop s ((counit M).hom.app (op S.unop) a) =
    restrict M S.unop s ((counit M).hom.app (op S.unop) b) at he
  rw [restrict_natural, restrict_natural] at he
  have hh := hi he
  exact congrArg (fun z : LocallyConstant star ((points R).obj M) => z PUnit.unit) hh

lemma sub_iso (A : ModuleCat.{u+1} R) (M : CondensedMod.{u} R)
    (f : M ⟶ (embed R).obj A) [Mono f] : IsIso (counit M) := by
  classical
  letI := counit_mono M
  letI := points_iso M
  have hinj := app_inj f star
  have hsurj := (ModuleCat.epi_iff_surjective ((points R).map (counit M))).mp inferInstance
  let r := Function.invFun (f.hom.app (op star))
  let t := Function.invFun ((points R).map (counit M))
  have hr := Function.leftInverse_invFun hinj
  have ht := Function.rightInverse_invFun hsurj
  haveI : Epi (counit M) := by
    apply (CondensedMod.epi_iff_surjective_on_stonean R _).mpr
    intro S y
    let z : LocallyConstant S.compHaus A := f.hom.app (op S.compHaus) y
    let a (v : A) : LocallyConstant star ((points R).obj M) :=
      t (r (LocallyConstant.const star v))
    let q := LocallyConstant.map (fun v => a v PUnit.unit) z
    have ha (s : S.compHaus) : r (LocallyConstant.const star (z s)) = restrict M S.compHaus s y := by
      change r (restrict ((embed R).obj A) S.compHaus s (f.hom.app (op S.compHaus) y)) = _
      rw [restrict_natural]
      exact hr _
    have hq (s : S.compHaus) : restrict ((embed R).obj ((points R).obj M)) S.compHaus s q =
        a (z s) := by
      apply LocallyConstant.ext
      intro p
      cases p
      rfl
    refine ⟨q, app_inj f S.compHaus ?_⟩
    apply LocallyConstant.ext
    intro s
    have h := restrict_natural f S.compHaus s ((counit M).hom.app (op S.compHaus) q)
    rw [restrict_natural (M := (embed R).obj ((points R).obj M)) (N := M)
      (counit M) S.compHaus s q, hq] at h
    have hh : (counit M).hom.app (op star) (a (z s)) = restrict M S.compHaus s y :=
      (ht _).trans (ha s)
    rw [hh, ← restrict_natural f] at h
    exact congrArg (fun v : LocallyConstant star A => v PUnit.unit) h
  exact isIso_of_mono_of_epi _

lemma quotient_data (A : ModuleCat.{u+1} R) (M : CondensedMod.{u} R)
    (f : (embed R).obj A ⟶ M) [Epi f] :
    IsIso (counit M) ∧
      ∃! g : A ⟶ (points R).obj M, Epi g ∧ (embed R).map g ≫ counit M = f := by
  let adj := CondensedMod.LocallyConstant.adjunction R
  let g := adj.homEquiv A M f
  have hg : (embed R).map g ≫ counit M = f := by
    exact (adj.homEquiv_counit (g := g)).symm.trans ((adj.homEquiv A M).symm_apply_apply f)
  letI := counit_mono M
  haveI : Epi (counit M) := epi_of_epi_fac hg
  have hi := isIso_of_mono_of_epi (counit M)
  haveI : Epi ((embed R).map g) :=
    (epi_comp_iff_of_isIso _ _).mp (by rw [hg]; infer_instance)
  refine ⟨hi, g, ⟨(embed R).epi_of_epi_map inferInstance, hg⟩, ?_⟩
  intro k hk
  apply (adj.homEquiv A M).symm.injective
  rw [adj.homEquiv_counit, adj.homEquiv_counit, hk.2, hg]

end OMA.P_mo_481366

open OMA.P_mo_481366

theorem OMA.solution : type_of% @OMA.S_mo_481366.main := by
  intro R _
  let adj := CondensedMod.LocallyConstant.adjunction R
  letI : (embed R).IsLeftAdjoint := ⟨_, ⟨adj⟩⟩
  refine ⟨counit_mono, ?_, fun A M f hf => quotient_data A M f, ?_, ?_⟩
  · intro A M f hf
    letI := counit_mono M
    haveI := sub_iso A M f
    let g := (embed R).preimage (counit M ≫ f)
    have hg : (embed R).map g = counit M ≫ f := (embed R).map_preimage _
    refine ⟨inferInstance, g, ⟨(embed R).mono_of_mono_map (by rw [hg]; infer_instance), hg⟩, ?_⟩
    intro k hk
    exact (embed R).map_injective (hk.2.trans hg.symm)
  · intro M
    constructor
    · rintro ⟨n, f, hf⟩
      obtain ⟨hi, g, ⟨he, _⟩, _⟩ := quotient_data _ M f
      exact ⟨hi, Module.Finite.of_surjective g.hom ((ModuleCat.epi_iff_surjective g).mp he)⟩
    · rintro ⟨hi, hfin⟩
      obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R ((points R).obj M)
      haveI : Epi (ModuleCat.ofHom g) := (ModuleCat.epi_iff_surjective _).mpr hg
      exact ⟨n, (embed R).map (ModuleCat.ofHom g) ≫ counit M, inferInstance⟩
  · intro A B
    exact (CondensedMod.LocallyConstant.fullyFaithfulFunctor R).isoEquiv.nonempty_congr
