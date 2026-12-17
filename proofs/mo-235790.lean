import OMAStatements.S_mo_235790

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module Opposite TopologicalSpace
  OMA.S_mo_235790
open scoped TensorProduct OMA.S_mo_235790

local instance faithfulPolynomialAlgebra (T : Type) [Field T] [CharZero T] :
    FaithfulSMul ZLine (Polynomial T) :=
  (faithfulSMul_iff_algebraMap_injective ZLine (Polynomial T)).mpr
    (Polynomial.map_injective (Int.castRingHom T) Int.cast_injective)

private theorem rank_le_generators (R M : Type) [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.finrank R M ≤ generators R M := by
  obtain ⟨s, hcard, hspan⟩ := (Module.Finite.fg_top (R := R) (M := M)).exists_span_finset_card_eq_spanFinrank
  have h := finrank_le_of_span_eq_top (R := R) (v := fun i : s => (i : M)) (by simpa using hspan)
  simpa [generators, hcard] using h

private theorem free_iff_rank_generators (R M : Type) [CommRing R] [Nontrivial R] [OrzechProperty R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Free R M ↔ generators R M = Module.finrank R M := by
  constructor
  · intro hfree
    let b := Module.finBasis R M
    have h := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_range b)
    rw [b.span_eq, Set.ncard_range_of_injective b.injective, Nat.card_fin] at h
    exact le_antisymm h (rank_le_generators R M)
  · intro hrank
    obtain ⟨s, hcard, hspan⟩ := (Module.Finite.fg_top (R := R) (M := M)).exists_span_finset_card_eq_spanFinrank
    have hc : s.card = Module.finrank R M := hcard.trans hrank
    have hb := basisOfTopLeSpanOfCardEqFinrank (R := R) (fun i : s => (i : M))
      (by simp [hspan]) (by simpa using hc)
    exact Module.Free.of_basis hb

private theorem degree_eq_rank (R S : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [FaithfulSMul R S] : degree R S = Module.finrank R S := by
  let := FractionRing.liftAlgebra (R := R) (K := FractionRing S)
  exact IsFractionRing.finrank_eq R (FractionRing R) S (FractionRing S)

private def directImageIsoOfHom {R S : CommRingCat.{0}} (φ : R ⟶ S) :
    (Scheme.Modules.pushforward (Spec.map φ)).obj (SheafOfModules.unit (Spec S).ringCatSheaf) ≅
      tilde ((ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of S S)) := by
  let U : (Spec S).Modules := SheafOfModules.unit _
  let D := (Scheme.Modules.pushforward (Spec.map φ)).obj U
  haveI : IsIso D.fromTildeΓ := isIso_fromTildeΓ_pushforward φ U
  let i := (pushforwardCompModulesSpecToSheafIso φ).app U
  let iTop : (moduleSpecΓFunctor (R := R)).obj D ≅
      (ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := S)).obj U) :=
    ((TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (.op ⊤))).mapIso i
  let j : ModuleCat.of S S ≅ (moduleSpecΓFunctor (R := S)).obj U :=
    tilde.isoTop _ ≪≫ (moduleSpecΓFunctor (R := S)).mapIso tildeSelf
  exact (asIso D.fromTildeΓ).symm ≪≫ (tilde.functor R).mapIso
    (iTop ≪≫ (ModuleCat.restrictScalars φ.hom).mapIso j.symm)

set_option maxHeartbeats 1000000 in
private def directImageIso (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    directImage R S ≅ tilde (R := CommRingCat.of R) (ModuleCat.of R S) := by
  let φ := CommRingCat.ofHom (algebraMap R S)
  let M : ModuleCat R := (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of S S)
  let N : ModuleCat R := ModuleCat.of R S
  let e : M ≅ N :=
    { hom := ConcreteCategory.ofHom (X := M) (Y := N)
        { toFun := id, map_add' := fun _ _ => rfl
          map_smul' := fun r x => (Algebra.smul_def r (show S from x)).symm }
      inv := ConcreteCategory.ofHom (X := N) (Y := M)
        { toFun := id, map_add' := fun _ _ => rfl
          map_smul' := fun r x => Algebra.smul_def r (show S from x) }
      hom_inv_id := by ext; rfl
      inv_hom_id := by ext; rfl }
  exact directImageIsoOfHom φ ≪≫ (tilde.functor (CommRingCat.of R)).mapIso e

private theorem tildeFinsupp_inclusion {R : CommRingCat.{0}} {I : Type} (i : I) :
    (tilde.functor R).map (ModuleCat.ofHom (Finsupp.lsingle i (R := R) (M := R))) ≫
        (tildeFinsupp (R := R) I).hom =
      (tildeSelf (R := R)).hom ≫ SheafOfModules.ιFree i := by
  let c := (tilde.functor R).mapCocone (ModuleCat.finsuppCocone R R I)
  let H : IsColimit c := isColimitOfPreserves (tilde.functor R) (ModuleCat.finsuppCoconeIsColimit R R I)
  let e : (Discrete.functor fun (_ : I) => ModuleCat.of R R) ⋙ tilde.functor R ≅
      Discrete.functor (fun _ => SheafOfModules.unit (Spec R).ringCatSheaf) :=
    Discrete.natIso fun _ => tildeSelf
  exact IsColimit.comp_coconePointUniqueUpToIso_hom ((IsColimit.precomposeHomEquiv e.symm c).symm H)
    (coproductIsCoproduct _) (Discrete.mk i)

private theorem affine_epi_iff {R : CommRingCat.{0}} {F G : (Spec R).Modules}
    [IsIso F.fromTildeΓ] [IsIso G.fromTildeΓ] (p : F ⟶ G) :
    Epi p ↔ Epi ((moduleSpecΓFunctor (R := R)).map p) := by
  have h := (Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality p
  change (tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map p) ≫ G.fromTildeΓ =
    F.fromTildeΓ ≫ p at h
  calc
    Epi p ↔ Epi (F.fromTildeΓ ≫ p) := (epi_comp_iff_of_epi _ _).symm
    _ ↔ Epi ((tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map p) ≫ G.fromTildeΓ) := by
      exact h.symm ▸ Iff.rfl
    _ ↔ Epi ((tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map p)) :=
      epi_comp_iff_of_isIso _ G.fromTildeΓ
    _ ↔ _ := Functor.epi_map_iff_epi _ _

private theorem map_three {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {X Y Z W : C} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) :
    G.map a ≫ G.map b ≫ G.map c = G.map ((a ≫ b) ≫ c) := by
  rw [G.map_comp, G.map_comp, Category.assoc]

set_option maxHeartbeats 1000000 in
private theorem sectionFamily_iff {R : CommRingCat.{0}} {M : (Spec R).Modules}
    [IsIso M.fromTildeΓ] {I : Type} (s : I → M.sections) :
    Epi (M.freeHomEquiv.symm s) ↔ Submodule.span R (Set.range fun i => globalValue (s i)) = ⊤ := by
  classical
  let Γ := moduleSpecΓFunctor (R := R)
  let P := ModuleCat.of R (I →₀ R)
  let F : (Spec R).Modules := SheafOfModules.free I
  let p : F ⟶ M := M.freeHomEquiv.symm s
  let e := tildeFinsupp (R := R) I
  have : IsIso F.fromTildeΓ := isIso_fromTildeΓ_iff.mpr ⟨P, ⟨e⟩⟩
  let g : P ⟶ Γ.obj M := (tilde.isoTop P).hom ≫ Γ.map e.hom ≫ Γ.map p
  have hEpi : Epi p ↔ Epi g := by
    exact (affine_epi_iff p).trans
      ((epi_comp_iff_of_epi (Γ.mapIso e).hom (Γ.map p)).symm.trans
        (epi_comp_iff_of_epi (tilde.isoTop P).hom _).symm)
  have hvalue (i : I) : g (Finsupp.single i 1) = globalValue (s i) := by
    let j := ModuleCat.ofHom (Finsupp.lsingle i (R := R) (M := R))
    let u := (tilde.isoTop (ModuleCat.of R R)).hom
    let a := (tilde.functor R).map j
    let b := (tildeSelf (R := R)).hom
    let k : SheafOfModules.unit (Spec R).ringCatSheaf ⟶ F := SheafOfModules.ιFree i
    have hnat := (tilde.toTildeΓNatIso (R := R)).hom.naturality j
    change j ≫ (tilde.isoTop P).hom = u ≫ Γ.map a at hnat
    have hj : a ≫ e.hom = b ≫ k := tildeFinsupp_inclusion i
    have hf : j ≫ g = (u ≫ Γ.map b) ≫ Γ.map (k ≫ p) := calc
      j ≫ g = (j ≫ (tilde.isoTop P).hom) ≫ (Γ.map e.hom ≫ Γ.map p) :=
        (Category.assoc _ _ _).symm
      _ = (u ≫ Γ.map a) ≫ (Γ.map e.hom ≫ Γ.map p) :=
        congrArg (fun q => q ≫ (Γ.map e.hom ≫ Γ.map p)) hnat
      _ = u ≫ (Γ.map a ≫ Γ.map e.hom ≫ Γ.map p) := Category.assoc _ _ _
      _ = u ≫ Γ.map ((a ≫ e.hom) ≫ p) := congrArg (u ≫ ·) (map_three Γ a e.hom p)
      _ = u ≫ Γ.map ((b ≫ k) ≫ p) := congrArg (fun q => u ≫ Γ.map (q ≫ p)) hj
      _ = u ≫ Γ.map (b ≫ (k ≫ p)) := congrArg (fun q => u ≫ Γ.map q) (Category.assoc b k p)
      _ = u ≫ (Γ.map b ≫ Γ.map (k ≫ p)) := congrArg (u ≫ ·) (Γ.map_comp b (k ≫ p))
      _ = (u ≫ Γ.map b) ≫ Γ.map (k ≫ p) := (Category.assoc _ _ _).symm
    have hone : (u ≫ Γ.map b) 1 =
        (1 : (Spec R).ringCatSheaf.obj.obj (.op ⊤)) := by
      change StructureSheaf.toOpenₗ R R ⊤ 1 = 1
      simp [StructureSheaf.toOpenₗ_eq_const]
    have hs : M.unitHomEquiv (k ≫ p) = s i :=
      congrFun (M.freeHomEquiv.apply_symm_apply s) i
    calc
      g (Finsupp.single i 1) = (j ≫ g) 1 := rfl
      _ = ((u ≫ Γ.map b) ≫ Γ.map (k ≫ p)) 1 := congrArg (fun q => q (1 : R)) hf
      _ = Γ.map (k ≫ p) (1 : (Spec R).ringCatSheaf.obj.obj (.op ⊤)) :=
        congrArg (Γ.map (k ≫ p)) hone
      _ = globalValue (s i) := congrArg (globalValue (R := R) (M := M)) hs
  have hg : g.hom = Finsupp.linearCombination R (fun i => globalValue (s i)) := by
    apply Finsupp.lhom_ext
    intro i r
    change g (Finsupp.single i r) = _
    have hsingle : Finsupp.single i r = r • Finsupp.single i (1 : R) := by
      simp [Finsupp.smul_single]
    rw [hsingle, map_smul, map_smul, hvalue, Finsupp.linearCombination_single, one_smul]
  change Epi p ↔ _
  refine hEpi.trans ((ModuleCat.epi_iff_surjective g).trans ?_)
  change Function.Surjective g.hom ↔ _
  rw [hg]
  exact (span_range_eq_top_iff_surjective_finsuppLinearCombination R
    (v := fun i => globalValue (s i))).symm

private theorem globalValue_surjective {R : CommRingCat.{0}} (M : (Spec R).Modules) :
    Function.Surjective (globalValue (M := M)) := by
  intro x
  let h := initialOpOfTerminal (isTerminalTop : IsTerminal (⊤ : (Spec R).Opens))
  let x₀ : M.val.obj (.op ⊤) := x
  refine ⟨M.val.sectionsMk (fun U => M.val.map (h.to U) x₀) ?_, ?_⟩
  · intro U V f
    exact (M.val.map_comp_apply (h.to U) f x₀).symm.trans
      (M.val.congr_map_apply (h.hom_ext (h.to U ≫ f) (h.to V)) x₀)
  · change M.val.map (h.to _) x₀ = x₀
    rw [h.hom_ext (h.to _) (𝟙 _), M.val.map_id]
    rfl

private theorem span_equiv {R M N I : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (v : I → M) :
    Submodule.span R (Set.range fun i => e (v i)) = ⊤ ↔ Submodule.span R (Set.range v) = ⊤ := by
  have h := Submodule.map_span (e : M →ₗ[R] N) (Set.range v)
  change _ = Submodule.span R (e '' Set.range v) at h
  rw [Set.range_comp', ← h]
  exact Submodule.map_eq_top_iff (e := e)

set_option maxHeartbeats 1000000 in
private theorem minimumSections {R : CommRingCat.{0}} (F : (Spec R).Modules)
    [IsIso F.fromTildeΓ] (S : Type) [AddCommGroup S] [Module R S] [Module.Finite R S]
    (e : S ≃ₗ[R] (moduleSpecΓFunctor (R := R)).obj F) :
    IsLeast (sectionCounts F) (generators R S) := by
  classical
  constructor
  · obtain ⟨t, hcard, hspan⟩ := (Module.Finite.fg_top (R := R) (M := S)).exists_span_finset_card_eq_spanFinrank
    let q := (t.equivFinOfCardEq (show t.card = generators R S from hcard)).symm
    let v : Fin (generators R S) → S := fun i => (q i : S)
    have hv : Set.range v = (↑t : Set S) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (q i).property
      · intro hx
        exact ⟨q.symm ⟨x, hx⟩, congrArg Subtype.val (q.apply_symm_apply ⟨x, hx⟩)⟩
    let s (i : Fin (generators R S)) : F.sections := (globalValue_surjective F (e (v i))).choose
    have hs (i : Fin (generators R S)) : globalValue (s i) = e (v i) :=
      (globalValue_surjective F (e (v i))).choose_spec
    refine ⟨s, (sectionFamily_iff (R := R) (M := F) s).2 ?_⟩
    have hvspan : Submodule.span R (Set.range v) = ⊤ := by rw [hv, hspan]
    rw [show (fun i => globalValue (s i)) = (fun i => e (v i)) from funext hs]
    exact (span_equiv e v).2 hvspan
  · intro n hn
    obtain ⟨s, hepi⟩ := hn
    let v : Fin n → S := fun i => e.symm (globalValue (s i))
    have hv : Submodule.span R (Set.range v) = ⊤ :=
      (span_equiv e.symm (fun i => globalValue (s i))).2
        ((sectionFamily_iff (R := R) (M := F) s).1 hepi)
    have h := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_range v)
    rw [hv] at h
    refine h.trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite (Set.univ : Set (Fin n)))).trans_eq (by simp)

private theorem sectionCounts_eq_freeRanks {R : CommRingCat.{0}} (M : (Spec R).Modules) :
    sectionCounts M = freeRanks M := by
  ext n
  change (∃ s : Fin n → M.sections, Epi (M.freeHomEquiv.symm s)) ↔
    ∃ p : SheafOfModules.free (Fin n) ⟶ M, Epi p
  exact ⟨fun ⟨s, hs⟩ => ⟨_, hs⟩, fun ⟨p, hp⟩ => ⟨M.freeHomEquiv p, by simpa using hp⟩⟩

private theorem affine_generationDescription {R : CommRingCat.{0}} (F : (Spec R).Modules)
    [IsIso F.fromTildeΓ] (S : Type) [AddCommGroup S] [Module R S] [Module.Finite R S]
    (eΓ : S ≃ₗ[R] (moduleSpecΓFunctor (R := R)).obj F) :
    GenerationDescription R F (generators R S) := by
  have h := minimumSections F S eΓ
  have heq := sectionCounts_eq_freeRanks (R := R) F
  exact ⟨fun _ s => sectionFamily_iff (R := R) (M := F) s, h,
    (congrArg (fun n => IsLeast n (generators R S)) heq).mp h⟩

private theorem generationDescription_of_iso {R : CommRingCat.{0}} {F : (Spec R).Modules}
    (S : Type) [AddCommGroup S] [Module R S] [Module.Finite R S]
    (e : F ≅ tilde (R := R) (ModuleCat.of R S)) :
    GenerationDescription R F (generators R S) := by
  have : IsIso F.fromTildeΓ := isIso_fromTildeΓ_iff.mpr ⟨ModuleCat.of R S, ⟨e.symm⟩⟩
  let Γ := moduleSpecΓFunctor (R := R)
  let eΓ := (tilde.isoTop (ModuleCat.of R S) ≪≫ Γ.mapIso e.symm).toLinearEquiv
  exact affine_generationDescription F S eΓ

private theorem trivialImage_iff (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [StrongRankCondition R] [Module.Finite R S] (d : ℕ) (hd : Module.finrank R S = d) :
    TrivialImage R S d ↔ Module.Free R S := by
  subst d
  constructor
  · rintro ⟨e⟩
    let i := (directImageIso R S).symm ≪≫ e ≪≫ (tildeFinsupp (Fin (Module.finrank R S))).symm
    let j := tilde.isoTop (ModuleCat.of R S) ≪≫
      (moduleSpecΓFunctor (R := CommRingCat.of R)).mapIso i ≪≫ (tilde.isoTop _).symm
    exact Module.Free.of_equiv j.toLinearEquiv.symm
  · intro h
    exact ⟨directImageIso R S ≪≫ (tilde.functor (CommRingCat.of R)).mapIso
      (Module.finBasis R S).repr.toModuleIso ≪≫ tildeFinsupp _⟩

private theorem baseChangeRank (R T B : Type) [CommRing R] [CommRing T] [IsDomain R] [IsDomain T]
    [Algebra R T] [FaithfulSMul R T] [CommRing B] [Algebra R B] :
    Module.finrank T (T ⊗[R] B) = Module.finrank R B := by
  exact (TensorProduct.isBaseChange (R := R) (S := T) (M := B)).finrank_eq

private instance : Module.Finite ZLine VerticalPoint := by
  apply Module.Finite.of_surjective (Algebra.linearMap ZLine VerticalPoint)
  intro x
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective x
  exact ⟨Polynomial.C a, by simpa [Algebra.linearMap, RingHom.algebraMap_toAlgebra] using ha⟩

private theorem verticalTwo : algebraMap ZLine VerticalPoint 2 = 0 := by
  rw [map_ofNat]
  decide

private theorem verticalNotFree : ¬ Module.Free ZLine VerticalModel := by
  intro h
  let : IsTorsionFree ZLine VerticalModel := inferInstance
  have hs : (2 : ZLine) • ((0, 1) : VerticalModel) = 0 := by
    ext <;> simp [Algebra.smul_def, verticalTwo]
  have hz := (smul_eq_zero.mp hs).resolve_left (show (2 : ZLine) ≠ 0 by norm_num)
  exact one_ne_zero (congrArg Prod.snd hz)

private noncomputable def removeVerticalPoint (T : Type) [Field T] [CharZero T] :
    (Polynomial T ⊗[ZLine] VerticalModel) ≃ₐ[Polynomial T] Polynomial T := by
  let D := Polynomial T ⊗[ZLine] VerticalPoint
  have hzero : (2 : D) = 0 := by
    have h := congrArg (Algebra.TensorProduct.includeRight (R := ZLine) (A := Polynomial T)) verticalTwo
    simpa only [map_ofNat, map_zero] using h
  have hunit : IsUnit (2 : Polynomial T) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (2 : T) ≠ 0 by norm_num)).map Polynomial.C
  have hd := hunit.map (algebraMap (Polynomial T) D)
  rw [map_ofNat, hzero, isUnit_zero_iff] at hd
  letI : Subsingleton D := subsingleton_of_zero_eq_one hd
  letI : Unique D := uniqueOfSubsingleton 0
  exact (Algebra.TensorProduct.prodRight ZLine (Polynomial T) (Polynomial T) ZLine VerticalPoint).trans
    (AlgEquiv.prodUnique.trans (Algebra.TensorProduct.rid _ _ _))

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_235790.main := by
  constructor
  · intro B _ _ _ _ _ _ _
    let : Module.Finite QLine (QModel B) := Module.Finite.base_change ZLine QLine B
    let : Module.Finite CLine (CModel B) := Module.Finite.base_change ZLine CLine B
    have eqQ := (free_iff_rank_generators QLine (QModel B)).mp inferInstance
    have rankQ := baseChangeRank ZLine QLine B
    have rankC := baseChangeRank ZLine CLine B
    have hdegree := degree_eq_rank CLine (CModel B)
    refine ⟨eqQ, ?_, ?_, eqQ.trans (rankQ.trans (rankC.symm.trans hdegree.symm)), ?_⟩
    · rw [eqQ, rankQ, trivialImage_iff _ _ _ rfl, free_iff_rank_generators]
      have := rank_le_generators ZLine B
      omega
    · exact (trivialImage_iff _ _ _ hdegree.symm).mpr inferInstance
    · exact generationDescription_of_iso (R := CommRingCat.of ZLine) (F := directImage ZLine B) B
        (directImageIso ZLine B)
  · have hvertical : Module.finrank ZLine VerticalModel = 1 := by
      rw [← baseChangeRank ZLine QLine VerticalModel,
        (removeVerticalPoint ℚ).toLinearEquiv.finrank_eq, Module.finrank_self]
    refine ⟨?_, ?_, ⟨(removeVerticalPoint ℚ).trans (Algebra.TensorProduct.rid _ _ _).symm⟩,
      ⟨(removeVerticalPoint ℂ).trans (Algebra.TensorProduct.rid _ _ _).symm⟩⟩
    · simpa using (free_iff_rank_generators ZLine ZLine).mp inferInstance
    · have h := rank_le_generators ZLine VerticalModel
      have hn := mt (free_iff_rank_generators ZLine VerticalModel).mpr verticalNotFree
      omega
