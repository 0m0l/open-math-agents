import OMAStatements.S_mo_381140

namespace OMA.P_mo_381140

open CategoryTheory Limits OMA.S_mo_381140
open scoped ZeroObject

private lemma rep_hom_ext {k G : Type} [CommRing k] [Group G]
    {A B : Rep.{0} k G} {f g : A ⟶ B} (h : ∀ x : A.V, f.hom x = g.hom x) : f = g := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  exact h

private lemma rep_hom_comm {k G : Type} [CommRing k] [Group G]
    {A B : Rep.{0} k G} (f : A ⟶ B) (g : G) (a : A.V) :
    f.hom (A.ρ g a) = B.ρ g (f.hom a) :=
  congr_arg (fun φ => φ a) (f.hom.isIntertwining' g)

private def repFstHom {k G : Type} [CommRing k] [Group G]
    {W : Rep.{0} k G} {σ : Representation k G (k × k)} {τ : Representation k G k}
    (f : W.ρ.IntertwiningMap σ)
    (hf : ∀ (g : G) (w : W.V), (f (W.ρ g w)).1 = τ g (f w).1) :
    W ⟶ Rep.of τ :=
  Rep.ofHom ⟨(LinearMap.fst k k k).comp f.toLinearMap, fun g => LinearMap.ext fun w => hf g w⟩

private lemma repSphereHomeo_action
    {G : Type} [Group G]
    {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) :
    (∀ g : G, repSphereHomeo ρ g OnePoint.infty = OnePoint.infty) ∧
    (∀ x : OnePoint V, repSphereHomeo ρ 1 x = x) ∧
    (∀ g h : G, ∀ x : OnePoint V,
      repSphereHomeo ρ (g * h) x = repSphereHomeo ρ g (repSphereHomeo ρ h x)) := by
  refine ⟨fun _ => rfl, fun x => ?_, fun g h x => ?_⟩
  · cases x with
    | infty => rfl
    | coe v =>
      change (ρ 1 v : OnePoint V) = (v : OnePoint V)
      rw [map_one]
      rfl
  · cases x with
    | infty => rfl
    | coe v =>
      change (ρ (g * h) v : OnePoint V) = (ρ g (ρ h v) : OnePoint V)
      rw [map_mul]
      rfl

private lemma derived_single_identification
    {G : Type} [Group G] [HasDerivedCategory (Rep.{0} ℤ G)]
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V)
    (C : CochainComplex (Rep.{0} ℤ G) ℤ)
    (hzero : ∀ i : ℤ, i ≠ -(Module.finrank ℝ V : ℤ) → IsZero (C.homology i))
    (hiso : Nonempty (C.homology (-(Module.finrank ℝ V : ℤ)) ≅ orientationRep ρ)) :
    Nonempty (DerivedCategory.Q.obj C ≅
      (DerivedCategory.singleFunctor (Rep.{0} ℤ G) (-(Module.finrank ℝ V : ℤ))).obj
        (orientationRep ρ)) ∧
    (∀ M : Rep.{0} ℤ G,
      Nonempty ((DerivedCategory.singleFunctor (Rep.{0} ℤ G)
        (-(Module.finrank ℝ V : ℤ))).obj M ≅ DerivedCategory.Q.obj C) →
      Nonempty (M ≅ orientationRep ρ)) := by
  rcases hiso with ⟨eH⟩
  set n : ℤ := -(Module.finrank ℝ V : ℤ)
  have hGE : (DerivedCategory.Q.obj C).IsGE n := by
    rw [DerivedCategory.isGE_Q_obj_iff, CochainComplex.isGE_iff]
    intro i hi
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hzero i (ne_of_lt hi)
  have hLE : (DerivedCategory.Q.obj C).IsLE n := by
    rw [DerivedCategory.isLE_Q_obj_iff, CochainComplex.isLE_iff]
    intro i hi
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hzero i (ne_of_gt hi)
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (DerivedCategory.Q.obj C) n
  have eY : Y ≅ orientationRep ρ :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (Rep.{0} ℤ G) n).app Y).symm ≪≫
    (DerivedCategory.homologyFunctor (Rep.{0} ℤ G) n).mapIso e.symm ≪≫
    (DerivedCategory.homologyFunctorFactors (Rep.{0} ℤ G) n).app C ≪≫
    eH
  refine ⟨⟨e ≪≫ (DerivedCategory.singleFunctor (Rep.{0} ℤ G) n).mapIso eY⟩, ?_⟩
  intro M ⟨eM⟩
  exact ⟨((DerivedCategory.singleFunctorCompHomologyFunctorIso (Rep.{0} ℤ G) n).app M).symm ≪≫
    (DerivedCategory.homologyFunctor (Rep.{0} ℤ G) n).mapIso eM ≪≫
    (DerivedCategory.homologyFunctorFactors (Rep.{0} ℤ G) n).app C ≪≫
    eH⟩

private noncomputable def cellKernelIncl {G : Type} [Group G] {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) : orientationRep ρ ⟶ cell1Rep ρ :=
  Rep.ofHom
    ⟨{ toFun := fun n : ℤ => (n, -n)
       map_add' := fun a b => by
         apply Prod.ext
         · rfl
         · dsimp; omega
       map_smul' := fun r a => by
         apply Prod.ext
         · rfl
         · dsimp; ring }, fun g => by
      apply LinearMap.ext
      intro n
      have hg := Int.units_eq_one_or (orientationChar ρ g)
      rcases hg with hg | hg
      · simp [hg]
      · simp [hg]⟩

private lemma cellKernelIncl_comp_diff {G : Type} [Group G] {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) :
    cellKernelIncl ρ ≫ cellDiff1D ρ = 0 := by
  apply rep_hom_ext
  intro n
  exact add_neg_cancel (n : ℤ)

private lemma cellDiff1D_epi {G : Type} [Group G] {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) :
    Epi (cellDiff1D ρ) := by
  constructor
  intro Z f g hfg
  apply rep_hom_ext
  intro n
  have h := congr_arg (fun φ : cell1Rep ρ ⟶ Z => φ.hom (n, (0 : ℤ))) hfg
  change f.hom ((cellDiff1D ρ).hom (n, (0 : ℤ))) = g.hom ((cellDiff1D ρ).hom (n, (0 : ℤ))) at h
  have h0 : (cellDiff1D ρ).hom (n, (0 : ℤ)) = n := add_zero (n : ℤ)
  rwa [h0] at h

private noncomputable def cellKernelIsLimit {G : Type} [Group G] {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) :
    IsLimit (KernelFork.ofι (cellKernelIncl ρ) (cellKernelIncl_comp_diff ρ)) :=
  KernelFork.IsLimit.ofι _ _
    (fun {W} k hk =>
      repFstHom k.hom (fun g w => by
        have hkw0 : (k.hom w).1 + (k.hom w).2 = 0 :=
          congr_arg (fun φ : W ⟶ Rep.trivial ℤ G ℤ => φ.hom w) hk
        have heq1 : (k.hom (W.ρ g w)).1 = ((cell1Rep ρ).ρ g (k.hom w)).1 :=
          congr_arg Prod.fst (rep_hom_comm k g w)
        trans ((cell1Rep ρ).ρ g (k.hom w)).1
        · exact heq1
        · have hg := Int.units_eq_one_or (orientationChar ρ g)
          rcases hg with hg | hg
          · change ((if orientationChar ρ g = 1 then (LinearMap.id : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ)
                else ⟨⟨fun p : ℤ × ℤ => (p.2, p.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩)
                (k.hom w)).1 = (orientationChar ρ g : ℤ) • (k.hom w).1
            rw [if_pos hg, hg]
            simp only [Units.val_one, one_smul]; rfl
          · change ((if orientationChar ρ g = 1 then (LinearMap.id : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ)
                else ⟨⟨fun p : ℤ × ℤ => (p.2, p.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩)
                (k.hom w)).1 = (orientationChar ρ g : ℤ) • (k.hom w).1
            rw [if_neg (by rw [hg]; decide), hg]
            change (k.hom w).2 = (-1 : ℤ) * (k.hom w).1
            omega))
    (fun {W} k hk => by
      apply rep_hom_ext
      intro w
      have hkw : (k.hom w).1 + (k.hom w).2 = 0 :=
        congr_arg (fun φ : W ⟶ Rep.trivial ℤ G ℤ => φ.hom w) hk
      apply Prod.ext
      · rfl
      · change -(k.hom w).1 = (k.hom w).2
        omega)
    (fun {W} k _ m hm => by
      apply rep_hom_ext
      intro w
      have h := congr_arg (fun φ : W ⟶ cell1Rep ρ => (φ.hom w).1) hm
      exact h)

private lemma cellComplex1D_homology_zero
    {G : Type} [Group G] {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) (i : ℤ) (hi : i ≠ -1) :
    IsZero ((cellComplex1D ρ).homology i) := by
  by_cases h0 : i = 0
  · subst h0
    rw [← HomologicalComplex.exactAt_iff_isZero_homology]
    have hsc : ((cellComplex1D ρ).sc' (-1) 0 1).Exact := by
      rw [ShortComplex.exact_iff_epi]
      · have hd : ((cellComplex1D ρ).sc' (-1) 0 1).f = cellDiff1D ρ := by
          change 𝟙 (cell1Rep ρ) ≫ cellDiff1D ρ ≫ 𝟙 (Rep.trivial ℤ G ℤ) = cellDiff1D ρ
          rw [Category.id_comp, Category.comp_id]
        rw [hd]
        exact cellDiff1D_epi ρ
      · rfl
    exact (HomologicalComplex.exactAt_iff' (cellComplex1D ρ) (-1) 0 1 (by simp) (by simp)).mpr hsc
  · have hX : IsZero ((cellComplex1D ρ).X i) := by
      dsimp [cellComplex1D]
      rw [if_neg hi, if_neg h0]
      exact isZero_zero _
    rw [← HomologicalComplex.exactAt_iff_isZero_homology]
    exact ((cellComplex1D ρ).sc i).exact_of_isZero_X₂ hX

private lemma cellComplex1D_homology_neg_one
    {G : Type} [Group G] {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) :
    Nonempty ((cellComplex1D ρ).homology (-1) ≅ orientationRep ρ) := by
  set S := (cellComplex1D ρ).sc' (-2) (-1) 0
  have hf : S.f = 0 := rfl
  have : IsIso S.homologyπ := S.isIso_homologyπ hf
  have hg : S.g = cellDiff1D ρ := by
    change 𝟙 (cell1Rep ρ) ≫ cellDiff1D ρ ≫ 𝟙 (Rep.trivial ℤ G ℤ) = cellDiff1D ρ
    rw [Category.id_comp, Category.comp_id]
  have hK : kernel S.g ≅ orientationRep ρ := by
    rw [hg]
    exact Limits.IsLimit.conePointUniqueUpToIso (limit.isLimit _) (cellKernelIsLimit ρ)
  exact ⟨(cellComplex1D ρ).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
    (asIso S.homologyπ).symm ≪≫ S.cyclesIsoKernel ≪≫ hK⟩

private theorem main_proof :
    ∀ {G : Type} [Group G] [HasDerivedCategory (Rep.{0} ℤ G)]
      {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
      (ρ : Representation ℝ G V),
      ((∀ g : G, repSphereHomeo ρ g OnePoint.infty = OnePoint.infty) ∧
       (∀ x : OnePoint V, repSphereHomeo ρ 1 x = x) ∧
       (∀ g h : G, ∀ x : OnePoint V,
         repSphereHomeo ρ (g * h) x = repSphereHomeo ρ g (repSphereHomeo ρ h x))) ∧
      (∀ (C : CochainComplex (Rep.{0} ℤ G) ℤ),
        (∀ i : ℤ, i ≠ -(Module.finrank ℝ V : ℤ) → IsZero (C.homology i)) →
        Nonempty (C.homology (-(Module.finrank ℝ V : ℤ)) ≅ orientationRep ρ) →
        Nonempty (DerivedCategory.Q.obj C ≅
          (DerivedCategory.singleFunctor (Rep.{0} ℤ G) (-(Module.finrank ℝ V : ℤ))).obj
            (orientationRep ρ)) ∧
        (∀ M : Rep.{0} ℤ G,
          Nonempty ((DerivedCategory.singleFunctor (Rep.{0} ℤ G)
            (-(Module.finrank ℝ V : ℤ))).obj M ≅ DerivedCategory.Q.obj C) →
          Nonempty (M ≅ orientationRep ρ))) ∧
      (Module.finrank ℝ V = 1 →
        Nonempty (DerivedCategory.Q.obj (cellComplex1D ρ) ≅
          (DerivedCategory.singleFunctor (Rep.{0} ℤ G) (-(Module.finrank ℝ V : ℤ))).obj
            (orientationRep ρ))) := by
  intro G _ _ V _ _ _ _ _ _ _ ρ
  refine ⟨repSphereHomeo_action ρ,
    fun C hzero hiso => derived_single_identification ρ C hzero hiso, ?_⟩
  intro hdim
  have h1 := (derived_single_identification ρ (cellComplex1D ρ)
    (fun i hi => cellComplex1D_homology_zero ρ i (by simpa [hdim] using hi))
    (by simpa [hdim] using cellComplex1D_homology_neg_one ρ)).1
  exact h1

end OMA.P_mo_381140

theorem OMA.solution : type_of% @OMA.S_mo_381140.main :=
  @OMA.P_mo_381140.main_proof
