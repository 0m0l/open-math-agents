import OMAStatements.S_mo_264118

namespace OMA_mo_264118_proof

open CategoryTheory Limits Topology MonoidalCategory CartesianMonoidalCategory Simplicial
open OMA.S_mo_264118

/-! ### Section 1: Cartesian closedness of CGTop and colimit preservation of tensor products -/

private instance instLocallyCompactCompHausFamily (K : CompHaus.{0}) :
    LocallyCompactSpace (CompHausFamily K) :=
  @WeaklyLocallyCompactSpace.locallyCompactSpace K _
    (@T2Space.r1Space K _ K.is_hausdorff)
    { exists_compact_mem_nhds := fun _ ↦ ⟨Set.univ, K.is_compact.isCompact_univ, Filter.univ_mem⟩ }

private instance instIsGeneratedByProdCompHausFamily (K₁ K₂ : CompHaus.{0}) :
    IsGeneratedBy CompHausFamily (CompHausFamily K₁ × CompHausFamily K₂) :=
  inferInstanceAs (IsGeneratedBy CompHausFamily
    (CompHausFamily (CompHaus.of (K₁ × K₂))))

private abbrev CGB : Type 1 := ContinuousGeneratedByCat.{0} CompHausFamily

private def cgbProdFunctor (A : CGB) : CGB ⥤ CGB where
  obj B := ContinuousGeneratedByCat.of (A × B)
  map f :=
    ContinuousGeneratedByCat.homMk (Prod.map id f) fun _ p ↦
      (continuous_fst.comp p.continuous).prodMk
        (f.hom.prop (ContinuousMap.snd.comp p))
  map_id _ := rfl
  map_comp _ _ := rfl

private def cgbHomFunctor (A : CGB) : CGB ⥤ CGB where
  obj T := ContinuousGeneratedByCat.of (ContinuousMapGeneratedBy CompHausFamily A T)
  map g :=
    ContinuousGeneratedByCat.homMk
      (ContinuousMapGeneratedBy.postcomp g.hom)
      (ContinuousMapGeneratedBy.postcomp g.hom).prop
  map_id _ := rfl
  map_comp _ _ := rfl

private def cgbProdAdj (A : CGB) : cgbProdFunctor A ⊣ cgbHomFunctor A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦
            ContinuousGeneratedByCat.homMk
              (ContinuousMapGeneratedBy.curryEquiv f.hom)
              (ContinuousMapGeneratedBy.curryEquiv f.hom).prop
          invFun := fun g ↦
            ContinuousGeneratedByCat.homMk
              (ContinuousMapGeneratedBy.curryEquiv.symm g.hom)
              (ContinuousMapGeneratedBy.curryEquiv.symm g.hom).prop
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

private instance instPreservesColimitsCgbProdFunctor (A : CGB) :
    PreservesColimits (cgbProdFunctor A) :=
  (cgbProdAdj A).leftAdjoint_preservesColimits

private def cgbBinaryFan (A B : CGB) : BinaryFan A B :=
  BinaryFan.mk (P := ContinuousGeneratedByCat.of (A × B))
    (ContinuousGeneratedByCat.homMk Prod.fst continuous_fst.continuousGeneratedBy)
    (ContinuousGeneratedByCat.homMk Prod.snd continuous_snd.continuousGeneratedBy)

private def cgbBinaryFanIsLimit (A B : CGB) : IsLimit (cgbBinaryFan A B) :=
  BinaryFan.IsLimit.mk _
    (fun {W} f g ↦
      ContinuousGeneratedByCat.homMk (fun w ↦ (f w, g w)) fun _ p ↦
        (f.hom.prop p).prodMk (g.hom.prop p))
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun {W} f g m h₁ h₂ ↦ by
      ext w
      refine Prod.ext ?_ ?_
      · exact ConcreteCategory.congr_hom h₁ w
      · exact ConcreteCategory.congr_hom h₂ w)

private noncomputable def tensorLeftCompEquivIsoApp (A B : CGTop) :
    ContinuousGeneratedByCat.fromGeneratedByTopCat.obj (A ⊗ B) ≅
      (cgbProdFunctor (ContinuousGeneratedByCat.fromGeneratedByTopCat.obj A)).obj
        (ContinuousGeneratedByCat.fromGeneratedByTopCat.obj B) :=
  (isLimitCartesianMonoidalCategoryOfPreservesLimits
      (ContinuousGeneratedByCat.fromGeneratedByTopCat (X := CompHausFamily)) A B).conePointUniqueUpToIso
    (cgbBinaryFanIsLimit _ _)

private noncomputable def tensorLeftCompEquivIso (A : CGTop) :
    MonoidalCategory.tensorLeft A ⋙ ContinuousGeneratedByCat.fromGeneratedByTopCat ≅
      ContinuousGeneratedByCat.fromGeneratedByTopCat ⋙
        cgbProdFunctor (ContinuousGeneratedByCat.fromGeneratedByTopCat.obj A) :=
  NatIso.ofComponents (fun B ↦ tensorLeftCompEquivIsoApp A B) (fun {B B'} f ↦ by
    let eF := ContinuousGeneratedByCat.fromGeneratedByTopCat (X := CompHausFamily)
    apply (cgbBinaryFanIsLimit (eF.obj A) (eF.obj B')).hom_ext
    rintro ⟨_ | _⟩
    · have h1 : (tensorLeftCompEquivIsoApp A B').hom ≫
            (cgbBinaryFan (eF.obj A) (eF.obj B')).π.app ⟨WalkingPair.left⟩ =
          eF.map (fst A B') :=
        IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk WalkingPair.left)
      have h2 : (tensorLeftCompEquivIsoApp A B).hom ≫
            (cgbBinaryFan (eF.obj A) (eF.obj B)).π.app ⟨WalkingPair.left⟩ =
          eF.map (fst A B) :=
        IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk WalkingPair.left)
      have h3 : (cgbProdFunctor (eF.obj A)).map (eF.map f) ≫
            (cgbBinaryFan (eF.obj A) (eF.obj B')).π.app ⟨WalkingPair.left⟩ =
          (cgbBinaryFan (eF.obj A) (eF.obj B)).π.app ⟨WalkingPair.left⟩ := rfl
      ext x
      have h1x := ConcreteCategory.congr_hom h1 (eF.map (A ◁ f) x)
      have h2x := ConcreteCategory.congr_hom h2 x
      have h3x := ConcreteCategory.congr_hom h3 ((tensorLeftCompEquivIsoApp A B).hom x)
      have h4 : eF.map (A ◁ f) ≫ eF.map (fst A B') = eF.map (fst A B) := by
        rw [← eF.map_comp, whiskerLeft_fst]
      have h4x := ConcreteCategory.congr_hom h4 x
      exact h1x.trans (h4x.trans (h2x.symm.trans h3x.symm))
    · have h1 : (tensorLeftCompEquivIsoApp A B').hom ≫
            (cgbBinaryFan (eF.obj A) (eF.obj B')).π.app ⟨WalkingPair.right⟩ =
          eF.map (snd A B') :=
        IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk WalkingPair.right)
      have h2 : (tensorLeftCompEquivIsoApp A B).hom ≫
            (cgbBinaryFan (eF.obj A) (eF.obj B)).π.app ⟨WalkingPair.right⟩ =
          eF.map (snd A B) :=
        IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk WalkingPair.right)
      have h3 : (cgbProdFunctor (eF.obj A)).map (eF.map f) ≫
            (cgbBinaryFan (eF.obj A) (eF.obj B')).π.app ⟨WalkingPair.right⟩ =
          (cgbBinaryFan (eF.obj A) (eF.obj B)).π.app ⟨WalkingPair.right⟩ ≫ eF.map f := rfl
      ext x
      have h1x := ConcreteCategory.congr_hom h1 (eF.map (A ◁ f) x)
      have h2x := congrArg (eF.map f) (ConcreteCategory.congr_hom h2 x)
      have h3x := ConcreteCategory.congr_hom h3 ((tensorLeftCompEquivIsoApp A B).hom x)
      have h4 : eF.map (A ◁ f) ≫ eF.map (snd A B') = eF.map (snd A B) ≫ eF.map f := by
        rw [← eF.map_comp, whiskerLeft_snd, eF.map_comp]
      have h4x := ConcreteCategory.congr_hom h4 x
      exact h1x.trans (h4x.trans (h2x.symm.trans h3x.symm)))

private noncomputable def tensorLeftIsoCGTop (A : CGTop) :
    MonoidalCategory.tensorLeft A ≅
      ContinuousGeneratedByCat.fromGeneratedByTopCat ⋙
        cgbProdFunctor (ContinuousGeneratedByCat.fromGeneratedByTopCat.obj A) ⋙
          ContinuousGeneratedByCat.toGeneratedByTopCat :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ ContinuousGeneratedByCat.equivalence.unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (tensorLeftCompEquivIso A) _ ≪≫
    Functor.associator _ _ _

private instance instPreservesColimitsTensorLeftCGTop (A : CGTop) :
    PreservesColimits (MonoidalCategory.tensorLeft A) :=
  preservesColimits_of_natIso (tensorLeftIsoCGTop A).symm

private noncomputable def tensorRightIsoTensorLeftCGTop (A : CGTop) :
    MonoidalCategory.tensorRight A ≅ MonoidalCategory.tensorLeft A :=
  letI : BraidedCategory CGTop := BraidedCategory.ofCartesianMonoidalCategory
  NatIso.ofComponents (fun B ↦ β_ B A) (fun f ↦ by simp)

private instance instPreservesColimitsTensorRightCGTop (A : CGTop) :
    PreservesColimits (MonoidalCategory.tensorRight A) :=
  preservesColimits_of_natIso (tensorRightIsoTensorLeftCGTop A).symm

private noncomputable def tensorRightIsoTensorLeftSSet (A : SSet.{0}) :
    MonoidalCategory.tensorRight A ≅ MonoidalCategory.tensorLeft A :=
  NatIso.ofComponents (fun B ↦ β_ B A) (fun f ↦ by simp)

private instance instPreservesColimitsTensorLeftSSet (A : SSet.{0}) :
    PreservesColimits (MonoidalCategory.tensorLeft A) :=
  (ihom.adjunction A).leftAdjoint_preservesColimits

private instance instPreservesColimitsTensorRightSSet (A : SSet.{0}) :
    PreservesColimits (MonoidalCategory.tensorRight A) :=
  preservesColimits_of_natIso (tensorRightIsoTensorLeftSSet A).symm

/-! ### Section 2: General reduction from arbitrary presheaves to representables -/

private lemma isIso_app_of_isIso_representables {F G : SSet.{0} ⥤ CGTop}
    [PreservesColimits F] [PreservesColimits G]
    (α : F ⟶ G) (h : ∀ n : SimplexCategory, IsIso (α.app (uliftYoneda.{0}.obj n)))
    (X : SSet.{0}) : IsIso (α.app X) := by
  let D := Presheaf.functorToRepresentables X
  let c := Presheaf.coconeOfRepresentable X
  let hc : IsColimit c := Presheaf.colimitOfRepresentable X
  let hcF : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
  let hcG : IsColimit (G.mapCocone c) := isColimitOfPreserves G hc
  have : ∀ j, IsIso ((Functor.whiskerLeft D α).app j) := fun j ↦ h j.unop.1.unop
  have : IsIso (Functor.whiskerLeft D α) := NatIso.isIso_of_isIso_app _
  let e : F.obj X ≅ G.obj X :=
    IsColimit.coconePointsIsoOfNatIso hcF hcG (asIso (Functor.whiskerLeft D α))
  have heq : α.app X = e.hom := by
    apply hcF.hom_ext
    intro j
    have h1 : (F.mapCocone c).ι.app j ≫ e.hom =
        (asIso (Functor.whiskerLeft D α)).hom.app j ≫ (G.mapCocone c).ι.app j :=
      IsColimit.ι_map hcF (G.mapCocone c) (asIso (Functor.whiskerLeft D α)).hom j
    dsimp [D, c] at h1 ⊢
    rw [h1, ← α.naturality]
    rfl
  rw [heq]
  infer_instance

/-! ### Section 3: Terminal object preservation -/

private noncomputable def toCGTopSimplex :
    uliftYoneda.{0} ⋙ sSetToCGTop ≅ simplexToCGTop :=
  Presheaf.isExtensionAlongULiftYoneda simplexToCGTop

private lemma isIso_terminalComparison_sSetToCGTop :
    IsIso (CartesianMonoidalCategory.terminalComparison sSetToCGTop) := by
  have e0 : 𝟙_ SSet.{0} ≅ uliftYoneda.{0}.obj ⦋0⦌ :=
    isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  have e1 : sSetToCGTop.obj (𝟙_ SSet.{0}) ≅ simplexToCGTop.obj ⦋0⦌ :=
    sSetToCGTop.mapIso e0 ≪≫ toCGTopSimplex.app ⦋0⦌
  have hPUnit : IsTerminal (GeneratedByTopCat.of (X := CompHausFamily) PUnit.{1}) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ ObjectProperty.homMk (TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩))
      (fun _ _ ↦ by ext)
  have e2 : 𝟙_ CGTop ≅ GeneratedByTopCat.of (X := CompHausFamily) PUnit.{1} :=
    isTerminalTensorUnit.uniqueUpToIso hPUnit
  let : Unique (simplexToCGTop.obj ⦋0⦌ : Type 0) :=
    inferInstanceAs (Unique (stdSimplex ℝ (Fin 1)))
  have hhomeo : (simplexToCGTop.obj ⦋0⦌ : Type 0) ≃ₜ PUnit.{1} :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ default
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  have e3 : simplexToCGTop.obj ⦋0⦌ ≅ GeneratedByTopCat.of (X := CompHausFamily) PUnit.{1} :=
    (GeneratedByTopCat.fullyFaithfulToTopCat CompHausFamily).preimageIso
      (TopCat.isoOfHomeo hhomeo)
  have e : sSetToCGTop.obj (𝟙_ SSet.{0}) ≅ 𝟙_ CGTop := e1 ≪≫ e3 ≪≫ e2.symm
  have hEq : CartesianMonoidalCategory.terminalComparison sSetToCGTop = e.hom := toUnit_unique _ _
  rw [hEq]
  infer_instance

private instance instPreservesTerminalSSetToCGTop :
    PreservesLimit (Functor.empty.{0} SSet.{0}) sSetToCGTop :=
  have := isIso_terminalComparison_sSetToCGTop
  preservesLimit_empty_of_isIso_terminalComparison sSetToCGTop

/-! ### Section 4: Geometric realization of Δ[p] ⊗ Δ[q] via prefix sums -/

private noncomputable def cellMap (K : SSet.{0}) {n : SimplexCategory} (τ : K.obj (.op n)) :
    stdSimplex ℝ (Fin (n.len + 1)) → (sSetToCGTop.obj K).obj :=
  (GeneratedByTopCat.toTopCat.map
    (toCGTopSimplex.inv.app n ≫ sSetToCGTop.map (uliftYonedaEquiv.symm τ))).hom

private lemma continuous_cellMap (K : SSet.{0}) {n : SimplexCategory} (τ : K.obj (.op n)) :
    Continuous (cellMap K τ) :=
  (GeneratedByTopCat.toTopCat.map
    (toCGTopSimplex.inv.app n ≫ sSetToCGTop.map (uliftYonedaEquiv.symm τ))).hom.continuous

private lemma cellMap_map (K : SSet.{0}) {m n : SimplexCategory} (f : m ⟶ n)
    (τ : K.obj (.op n)) (t : stdSimplex ℝ (Fin (m.len + 1))) :
    cellMap K (K.map f.op τ) t = cellMap K τ (stdSimplex.map f.toOrderHom t) := by
  have h1 : uliftYonedaEquiv.symm (K.map f.op τ) =
      uliftYoneda.{0}.map f ≫ uliftYonedaEquiv.symm τ := by
    rw [uliftYonedaEquiv_symm_map]
    rfl
  have h2 : toCGTopSimplex.inv.app m ≫ sSetToCGTop.map (uliftYoneda.{0}.map f) =
      simplexToCGTop.map f ≫ toCGTopSimplex.inv.app n :=
    (toCGTopSimplex.inv.naturality f).symm
  have h3 : toCGTopSimplex.inv.app m ≫ sSetToCGTop.map (uliftYonedaEquiv.symm (K.map f.op τ)) =
      simplexToCGTop.map f ≫
        (toCGTopSimplex.inv.app n ≫ sSetToCGTop.map (uliftYonedaEquiv.symm τ)) := by
    rw [h1, Functor.map_comp, ← Category.assoc, h2, Category.assoc]
  exact ConcreteCategory.congr_hom (GeneratedByTopCat.toTopCat.congr_map h3) t

private lemma cellMap_jointly_surjective (K : SSet.{0}) (x : (sSetToCGTop.obj K).obj) :
    ∃ (n : SimplexCategory) (τ : K.obj (.op n)) (t : stdSimplex ℝ (Fin (n.len + 1))),
      cellMap K τ t = x := by
  have : sSetToCGTop.IsLeftKanExtension (uliftYoneda.{0}.leftKanExtensionUnit simplexToCGTop) :=
    inferInstanceAs ((uliftYoneda.{0}.leftKanExtension simplexToCGTop).IsLeftKanExtension _)
  let hc : IsColimit _ :=
    Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension sSetToCGTop
      (uliftYoneda.{0}.leftKanExtensionUnit simplexToCGTop) K
  let hcTop := isColimitOfPreserves (GeneratedByTopCat.toTopCat (X := CompHausFamily)) hc
  let hcType := isColimitOfPreserves (forget TopCat) hcTop
  obtain ⟨j, t, ht⟩ := Types.jointly_surjective_of_isColimit hcType x
  refine ⟨j.left, uliftYonedaEquiv j.hom, t, ?_⟩
  have heq : uliftYonedaEquiv.symm (uliftYonedaEquiv j.hom) = j.hom :=
    Equiv.symm_apply_apply _ _
  change (GeneratedByTopCat.toTopCat.map
      ((uliftYoneda.{0}.leftKanExtensionUnit simplexToCGTop).app j.left ≫
        sSetToCGTop.map (uliftYonedaEquiv.symm (uliftYonedaEquiv j.hom)))).hom t = x
  rw [heq]
  exact ht

private lemma compactSpace_realization_of_hasDimensionLE_finite (K : SSet.{0}) (d : ℕ)
    [K.HasDimensionLE d] [K.Finite] :
    CompactSpace (sSetToCGTop.obj K).obj := by
  let Dom := Σ (n : Fin (d + 1)), Σ (_ : K.obj (.op ⦋n.1⦌)), stdSimplex ℝ (Fin (n.1 + 1))
  let Φ : Dom → (sSetToCGTop.obj K).obj := fun ⟨n, τ, t⟩ ↦ cellMap K τ t
  have hcont : Continuous Φ := by
    refine continuous_sigma fun n ↦ continuous_sigma fun τ ↦ continuous_cellMap K τ
  have hsurj : Function.Surjective Φ := by
    intro x
    obtain ⟨n, τ, t, rfl⟩ := cellMap_jointly_surjective K x
    obtain ⟨m, f, _, ⟨τ₀, hτ₀⟩, rfl⟩ := K.exists_nonDegenerate τ
    have hm : m < d + 1 := by
      by_contra hlt
      push Not at hlt
      have hdeg : τ₀ ∈ K.degenerate m := by
        rw [SSet.HasDimensionLT.degenerate_eq_top (X := K) (d := d + 1) m hlt]
        trivial
      exact (SSet.mem_nonDegenerate_iff_notMem_degenerate K τ₀).1 hτ₀ hdeg
    refine ⟨⟨⟨m, hm⟩, τ₀, stdSimplex.map f.toOrderHom t⟩, ?_⟩
    exact (cellMap_map K f τ₀ t).symm
  have : ∀ n : Fin (d + 1), CompactSpace (Σ (_ : K.obj (.op ⦋n.1⦌)),
      stdSimplex ℝ (Fin (n.1 + 1))) := fun n ↦ by
    have : Finite (K.obj (.op ⦋n.1⦌)) := inferInstance
    infer_instance
  have : CompactSpace Dom := inferInstance
  rw [← isCompact_univ_iff, ← Set.range_eq_univ.2 hsurj]
  exact isCompact_range hcont

/-! #### Prefix-sum telescoping helpers and canonical section -/

private lemma fin_sum_le_last {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin (p + 1) ↦ r ≤ Fin.last p), u r = 1 := by
  rw [Finset.filter_true_of_mem (fun r _ ↦ Fin.le_last r)]
  exact stdSimplex.sum_eq_one u

private lemma fin_sum_sub_prev {m : ℕ} (c : Fin (m + 1) → ℝ) :
    ∑ k : Fin (m + 1), (c k - if h : k.1 = 0 then 0 else c ⟨k.1 - 1, by omega⟩) =
      c (Fin.last m) := by
  induction m with
  | zero =>
    simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev :
        ∑ k : Fin (m + 1),
            (c k.castSucc -
              if h : k.castSucc.1 = 0 then 0 else c ⟨k.castSucc.1 - 1, by omega⟩) =
          c (Fin.last m).castSucc := by
      simpa using ih (fun k : Fin (m + 1) ↦ c k.castSucc)
    rw [hprev]
    have hlast : (Fin.last (m + 1)).1 ≠ 0 := by simp
    simp only [hlast, ↓reduceDIte]
    have hidx : (⟨(Fin.last (m + 1)).1 - 1, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc := by
      ext
      simp
    rw [hidx]
    ring

private lemma fin_sum_interval_sub_prev {m : ℕ} (c : Fin (m + 1) → ℝ) (lo hi : ℝ)
    (hc_strict : StrictMono c) (hlo_nonneg : 0 ≤ lo) (hlo_le : lo ≤ hi)
    (hlo_mem : lo = 0 ∨ ∃ r, c r = lo) (hhi_mem : hi = 0 ∨ ∃ s, c s = hi)
    (hc_pos : ∀ k, 0 < c k) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ lo < c k ∧ c k ≤ hi),
        (c k - if h : k.1 = 0 then 0 else c ⟨k.1 - 1, by omega⟩) =
      hi - lo := by
  by_cases hEq : lo = hi
  · subst hEq
    have hempty : Finset.univ.filter (fun k : Fin (m + 1) ↦ lo < c k ∧ c k ≤ lo) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and, not_le]
      exact fun h ↦ h
    rw [hempty, Finset.sum_empty, sub_self]
  · have hlt : lo < hi := lt_of_le_of_ne hlo_le hEq
    have hhi_pos : 0 < hi := lt_of_le_of_lt hlo_nonneg hlt
    obtain ⟨s, hs⟩ : ∃ s, c s = hi := by
      rcases hhi_mem with h0 | h1
      · linarith
      · exact h1
    let P : Fin (m + 1) → ℝ := fun k ↦ if h : k.1 = 0 then 0 else c ⟨k.1 - 1, by omega⟩
    have hprefix : ∀ j : Fin (m + 1),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k ≤ j), (c k - P k) = c j := by
      intro j
      obtain ⟨jval, hjlt⟩ := j
      induction jval with
      | zero =>
        have hfilt : Finset.univ.filter (fun k : Fin (m + 1) ↦ k ≤ ⟨0, hjlt⟩) = {⟨0, hjlt⟩} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.le_def]
          omega
        rw [hfilt, Finset.sum_singleton]
        simp [P]
      | succ jv ih =>
        have hsplit : Finset.univ.filter (fun k : Fin (m + 1) ↦ k ≤ ⟨jv + 1, hjlt⟩) =
            insert ⟨jv + 1, hjlt⟩
              (Finset.univ.filter (fun k : Fin (m + 1) ↦ k ≤ ⟨jv, by omega⟩)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, Fin.le_def]
          omega
        have hnotmem : ⟨jv + 1, hjlt⟩ ∉
            Finset.univ.filter (fun k : Fin (m + 1) ↦ k ≤ ⟨jv, by omega⟩) := by
          simp [Fin.le_def]
        rw [hsplit, Finset.sum_insert hnotmem, ih (by omega)]
        simp only [P, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel]
        ring
    rcases hlo_mem with rfl | ⟨r, hr⟩
    · have hfilt : Finset.univ.filter (fun k : Fin (m + 1) ↦ 0 < c k ∧ c k ≤ hi) =
          Finset.univ.filter (fun k : Fin (m + 1) ↦ k ≤ s) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc_pos k, true_and, ← hs,
          hc_strict.le_iff_le]
      rw [hfilt, hprefix s, hs, sub_zero]
    · have hrs : r < s := hc_strict.lt_iff_lt.1 (by rw [hr, hs]; exact hlt)
      have hdisj : Disjoint
          (Finset.univ.filter (fun k : Fin (m + 1) ↦ k ≤ r))
          (Finset.univ.filter (fun k : Fin (m + 1) ↦ lo < c k ∧ c k ≤ hi)) := by
        rw [Finset.disjoint_filter]
        intro k _ hkr hlo
        have h1 : c k ≤ c r := hc_strict.monotone hkr
        linarith
      have hunion :
          Finset.univ.filter (fun k : Fin (m + 1) ↦ k ≤ r) ∪
            Finset.univ.filter (fun k : Fin (m + 1) ↦ lo < c k ∧ c k ≤ hi) =
          Finset.univ.filter (fun k : Fin (m + 1) ↦ k ≤ s) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          ← hr, ← hs, hc_strict.lt_iff_lt, hc_strict.le_iff_le]
        constructor
        · rintro (h | ⟨_, h⟩)
          · exact le_trans h (le_of_lt hrs)
          · exact h
        · intro h
          by_cases hkr : k ≤ r
          · exact Or.inl hkr
          · exact Or.inr ⟨lt_of_not_ge hkr, h⟩
      have hsum := Finset.sum_union hdisj (f := fun k : Fin (m + 1) ↦ c k - P k)
      rw [hunion, hprefix s, hprefix r, hs, hr] at hsum
      linarith

private lemma stdSimplex_map_apply {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (s : stdSimplex ℝ X) (y : Y) :
    stdSimplex.map f s y = ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), s x := by
  classical
  change (FunOnFinite.linearMap ℝ ℝ f s) y = _
  rw [FunOnFinite.linearMap_apply_apply]

private def prefixSum {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) (i : Fin (p + 1)) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin (p + 1) ↦ r ≤ i), u r

private lemma prefixSum_mono {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) :
    Monotone (prefixSum u) := fun _ _ hi ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hr ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      le_trans (Finset.mem_filter.1 hr).2 hi⟩)
    (fun r _ _ ↦ stdSimplex.zero_le u r)

private lemma prefixSum_last {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) :
    prefixSum u (Fin.last p) = 1 :=
  fin_sum_le_last u

private lemma prefixSum_nonneg {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) (i : Fin (p + 1)) :
    0 ≤ prefixSum u i :=
  Finset.sum_nonneg fun r _ ↦ stdSimplex.zero_le u r

private lemma prefixSum_le_one {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) (i : Fin (p + 1)) :
    prefixSum u i ≤ 1 := by
  rw [← stdSimplex.sum_eq_one u]
  exact Finset.sum_le_univ_sum_of_nonneg fun r ↦ stdSimplex.zero_le u r

private lemma prefixSum_sub_prev {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) (i : Fin (p + 1)) :
    prefixSum u i - (if h : i.1 = 0 then 0 else prefixSum u ⟨i.1 - 1, by omega⟩) = u i := by
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceDIte, sub_zero, prefixSum]
    have hfilt : Finset.univ.filter (fun r : Fin (p + 1) ↦ r ≤ i) = {i} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.le_def]
      omega
    rw [hfilt, Finset.sum_singleton]
  · simp only [hi, ↓reduceDIte, prefixSum]
    have hsplit : Finset.univ.filter (fun r : Fin (p + 1) ↦ r ≤ i) =
        insert i (Finset.univ.filter (fun r : Fin (p + 1) ↦ r ≤ ⟨i.1 - 1, by omega⟩)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.le_def]
      omega
    have hnotmem : i ∉ Finset.univ.filter (fun r : Fin (p + 1) ↦ r ≤ ⟨i.1 - 1, by omega⟩) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      omega
    rw [hsplit, Finset.sum_insert hnotmem]
    ring

private noncomputable def minIndex {p : ℕ} (a : Fin (p + 1) → ℝ) (ha_last : a (Fin.last p) = 1)
    {m : ℕ} (c : Fin (m + 1) →o ℝ) (hc_le : ∀ k, c k ≤ 1) :
    Fin (m + 1) →o Fin (p + 1) := by
  classical
  have hne : ∀ k, (Finset.univ.filter (fun i : Fin (p + 1) ↦ c k ≤ a i)).Nonempty := fun k ↦
    ⟨Fin.last p, by simp [ha_last, hc_le k]⟩
  exact
    { toFun := fun k ↦ (Finset.univ.filter (fun i : Fin (p + 1) ↦ c k ≤ a i)).min' (hne k)
      monotone' := fun k₁ k₂ hk ↦ by
        dsimp only
        apply Finset.min'_le
        have h2 : c k₂ ≤ a ((Finset.univ.filter (fun i : Fin (p + 1) ↦ c k₂ ≤ a i)).min' (hne k₂)) :=
          (Finset.mem_filter.1 (Finset.min'_mem _ (hne k₂))).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_trans (c.monotone hk) h2⟩ }

private lemma minIndex_le_iff {p m : ℕ} (a : Fin (p + 1) → ℝ) (ha_mono : Monotone a)
    (ha_last : a (Fin.last p) = 1) (c : Fin (m + 1) →o ℝ) (hc_le : ∀ k, c k ≤ 1)
    (k : Fin (m + 1)) (i : Fin (p + 1)) :
    minIndex a ha_last c hc_le k ≤ i ↔ c k ≤ a i := by
  classical
  have hne : (Finset.univ.filter (fun r : Fin (p + 1) ↦ c k ≤ a r)).Nonempty :=
    ⟨Fin.last p, by simp [ha_last, hc_le k]⟩
  constructor
  · intro hle
    have hmem : c k ≤ a (minIndex a ha_last c hc_le k) :=
      (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    exact le_trans hmem (ha_mono hle)
  · intro hca
    exact Finset.min'_le (Finset.univ.filter (fun r : Fin (p + 1) ↦ c k ≤ a r)) i
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hca⟩)

private lemma minIndex_eq_iff {p m : ℕ} (a : Fin (p + 1) → ℝ) (ha_mono : Monotone a)
    (ha_last : a (Fin.last p) = 1) (c : Fin (m + 1) →o ℝ) (hc_pos : ∀ k, 0 < c k)
    (hc_le : ∀ k, c k ≤ 1) (k : Fin (m + 1)) (i : Fin (p + 1)) :
    minIndex a ha_last c hc_le k = i ↔
      (if h : i.1 = 0 then 0 else a ⟨i.1 - 1, by omega⟩) < c k ∧ c k ≤ a i := by
  constructor
  · intro heq
    have hle : c k ≤ a i := (minIndex_le_iff a ha_mono ha_last c hc_le k i).1 (le_of_eq heq)
    refine ⟨?_, hle⟩
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceDIte]
      exact hc_pos k
    · simp only [hi, ↓reduceDIte]
      by_contra hnot
      push Not at hnot
      have hle' : minIndex a ha_last c hc_le k ≤ ⟨i.1 - 1, by omega⟩ :=
        (minIndex_le_iff a ha_mono ha_last c hc_le k _).2 hnot
      rw [heq] at hle'
      change i.1 ≤ i.1 - 1 at hle'
      omega
  · rintro ⟨hlo, hhi⟩
    apply le_antisymm
    · exact (minIndex_le_iff a ha_mono ha_last c hc_le k i).2 hhi
    · by_contra hlt
      push Not at hlt
      have hi0 : i.1 ≠ 0 := by
        have : (minIndex a ha_last c hc_le k).1 < i.1 := hlt
        omega
      have hle' : minIndex a ha_last c hc_le k ≤ ⟨i.1 - 1, by omega⟩ := by
        change (minIndex a ha_last c hc_le k).1 ≤ i.1 - 1
        have : (minIndex a ha_last c hc_le k).1 < i.1 := hlt
        omega
      have h1 : c k ≤ a ⟨i.1 - 1, by omega⟩ :=
        (minIndex_le_iff a ha_mono ha_last c hc_le k _).1 hle'
      simp only [hi0, ↓reduceDIte] at hlo
      linarith

private structure CanonData {p q : ℕ}
    (u : stdSimplex ℝ (Fin (p + 1))) (v : stdSimplex ℝ (Fin (q + 1))) where
  m : ℕ
  c : Fin (m + 1) ↪o ℝ
  hc_pos : ∀ k, 0 < c k
  hc_le_one : ∀ k, c k ≤ 1
  hc_last : c (Fin.last m) = 1
  hc_mem : ∀ k, (∃ i, prefixSum u i = c k) ∨ (∃ j, prefixSum v j = c k)
  ha_mem : ∀ i, prefixSum u i = 0 ∨ ∃ k, c k = prefixSum u i
  hb_mem : ∀ j, prefixSum v j = 0 ∨ ∃ k, c k = prefixSum v j

private noncomputable def mkCanonData {p q : ℕ}
    (u : stdSimplex ℝ (Fin (p + 1))) (v : stdSimplex ℝ (Fin (q + 1))) : CanonData u v := by
  classical
  let a := prefixSum u
  let b := prefixSum v
  let S : Finset ℝ := (Finset.univ.image a ∪ Finset.univ.image b).erase 0
  have h1S : (1 : ℝ) ∈ S := Finset.mem_erase.2 ⟨one_ne_zero, Finset.mem_union_left _
    (Finset.mem_image.2 ⟨Fin.last p, Finset.mem_univ _, prefixSum_last u⟩)⟩
  let m : ℕ := S.card - 1
  have hm : S.card = m + 1 := by have := Finset.card_pos.2 ⟨1, h1S⟩; omega
  let c : Fin (m + 1) ↪o ℝ := S.orderEmbOfFin hm
  have hc_memS : ∀ k, c k ∈ S := fun k ↦ Finset.orderEmbOfFin_mem S hm k
  have hc_mem : ∀ k, (∃ i, a i = c k) ∨ (∃ j, b j = c k) := fun k ↦ by
    rcases Finset.mem_union.1 (Finset.mem_erase.1 (hc_memS k)).2 with ha | hb
    · left; obtain ⟨i, _, hi⟩ := Finset.mem_image.1 ha; exact ⟨i, hi⟩
    · right; obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hb; exact ⟨j, hj⟩
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by
    have hne : c k ≠ 0 := (Finset.mem_erase.1 (hc_memS k)).1
    have hnn : 0 ≤ c k := by
      rcases hc_mem k with ⟨i, hi⟩ | ⟨j, hj⟩
      · rw [← hi]; exact prefixSum_nonneg u i
      · rw [← hj]; exact prefixSum_nonneg v j
    exact lt_of_le_of_ne hnn hne.symm
  have hc_le_one : ∀ k, c k ≤ 1 := fun k ↦ by
    rcases hc_mem k with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [← hi]; exact prefixSum_le_one u i
    · rw [← hj]; exact prefixSum_le_one v j
  have hc_last : c (Fin.last m) = 1 := by
    apply le_antisymm (hc_le_one _)
    obtain ⟨k, hk⟩ : ∃ k, c k = 1 := by
      have : (1 : ℝ) ∈ Set.range c := by rw [Finset.range_orderEmbOfFin]; exact h1S
      exact this
    rw [← hk]; exact c.monotone (Fin.le_last k)
  have ha_mem : ∀ i, a i = 0 ∨ ∃ k, c k = a i := fun i ↦ by
    by_cases h0 : a i = 0
    · exact Or.inl h0
    · right
      have hS : a i ∈ S := Finset.mem_erase.2 ⟨h0, Finset.mem_union_left _
        (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)⟩
      have : a i ∈ Set.range c := by rw [Finset.range_orderEmbOfFin]; exact hS
      exact this
  have hb_mem : ∀ j, b j = 0 ∨ ∃ k, c k = b j := fun j ↦ by
    by_cases h0 : b j = 0
    · exact Or.inl h0
    · right
      have hS : b j ∈ S := Finset.mem_erase.2 ⟨h0, Finset.mem_union_right _
        (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)⟩
      have : b j ∈ Set.range c := by rw [Finset.range_orderEmbOfFin]; exact hS
      exact this
  exact ⟨m, c, hc_pos, hc_le_one, hc_last, hc_mem, ha_mem, hb_mem⟩

private noncomputable def canonWeights {p q : ℕ}
    {u : stdSimplex ℝ (Fin (p + 1))} {v : stdSimplex ℝ (Fin (q + 1))}
    (d : CanonData u v) : stdSimplex ℝ (Fin (d.m + 1)) :=
  ⟨fun k ↦ d.c k - if h : k.1 = 0 then 0 else d.c ⟨k.1 - 1, by omega⟩,
    ⟨fun k ↦ by
      by_cases hk : k.1 = 0
      · simp only [hk, ↓reduceDIte, sub_zero]; exact le_of_lt (d.hc_pos k)
      · simp only [hk, ↓reduceDIte]
        linarith [d.c.strictMono (show (⟨k.1 - 1, by omega⟩ : Fin (d.m + 1)) < k by
          change k.1 - 1 < k.1; omega)],
     by rw [fin_sum_sub_prev d.c, d.hc_last]⟩⟩

private noncomputable def canonAlpha {p q : ℕ}
    {u : stdSimplex ℝ (Fin (p + 1))} {v : stdSimplex ℝ (Fin (q + 1))}
    (d : CanonData u v) : Fin (d.m + 1) →o Fin (p + 1) :=
  minIndex (prefixSum u) (prefixSum_last u) d.c.toOrderHom d.hc_le_one

private noncomputable def canonBeta {p q : ℕ}
    {u : stdSimplex ℝ (Fin (p + 1))} {v : stdSimplex ℝ (Fin (q + 1))}
    (d : CanonData u v) : Fin (d.m + 1) →o Fin (q + 1) :=
  minIndex (prefixSum v) (prefixSum_last v) d.c.toOrderHom d.hc_le_one

private noncomputable def canonSection (p q : ℕ)
    (uv : stdSimplex ℝ (Fin (p + 1)) × stdSimplex ℝ (Fin (q + 1))) :
    (sSetToCGTop.obj (uliftYoneda.{0}.obj ⦋p⦌ ⊗ uliftYoneda.{0}.obj ⦋q⦌)).obj :=
  let d := mkCanonData uv.1 uv.2
  let σ : (uliftYoneda.{0}.obj ⦋p⦌ ⊗ uliftYoneda.{0}.obj ⦋q⦌ : SSet.{0}).obj (.op ⦋d.m⦌) :=
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (canonAlpha d)),
     SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (canonBeta d)))
  cellMap _ σ (canonWeights d)

private lemma map_canonAlpha_canonWeights {p q : ℕ}
    (u : stdSimplex ℝ (Fin (p + 1))) (v : stdSimplex ℝ (Fin (q + 1))) (d : CanonData u v) :
    stdSimplex.map (canonAlpha d) (canonWeights d) = u := by
  classical
  ext i
  rw [stdSimplex_map_apply]
  let lo : ℝ := if h : i.1 = 0 then 0 else prefixSum u ⟨i.1 - 1, by omega⟩
  have hlo_nonneg : 0 ≤ lo := by
    by_cases hi : i.1 = 0
    · simp [lo, hi]
    · simp only [lo, hi, ↓reduceDIte]; exact prefixSum_nonneg u _
  have hlo_le : lo ≤ prefixSum u i := by
    by_cases hi : i.1 = 0
    · simp only [lo, hi, ↓reduceDIte]; exact prefixSum_nonneg u i
    · simp only [lo, hi, ↓reduceDIte]
      exact prefixSum_mono u (by change i.1 - 1 ≤ i.1; omega)
  have hlo_mem : lo = 0 ∨ ∃ r, d.c r = lo := by
    by_cases hi : i.1 = 0
    · exact Or.inl (by simp [lo, hi])
    · simp only [lo, hi, ↓reduceDIte]; exact d.ha_mem _
  have hfilt : Finset.univ.filter (fun k : Fin (d.m + 1) ↦ canonAlpha d k = i) =
      Finset.univ.filter (fun k : Fin (d.m + 1) ↦ lo < d.c k ∧ d.c k ≤ prefixSum u i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact minIndex_eq_iff (prefixSum u) (prefixSum_mono u) (prefixSum_last u)
      d.c.toOrderHom d.hc_pos d.hc_le_one k i
  rw [hfilt]
  change ∑ k ∈ _, (d.c k - if h : k.1 = 0 then 0 else d.c ⟨k.1 - 1, by omega⟩) = u i
  rw [fin_sum_interval_sub_prev d.c lo (prefixSum u i) d.c.strictMono hlo_nonneg hlo_le
    hlo_mem (d.ha_mem i) d.hc_pos]
  exact prefixSum_sub_prev u i

private lemma map_canonBeta_canonWeights {p q : ℕ}
    (u : stdSimplex ℝ (Fin (p + 1))) (v : stdSimplex ℝ (Fin (q + 1))) (d : CanonData u v) :
    stdSimplex.map (canonBeta d) (canonWeights d) = v := by
  classical
  ext j
  rw [stdSimplex_map_apply]
  let lo : ℝ := if h : j.1 = 0 then 0 else prefixSum v ⟨j.1 - 1, by omega⟩
  have hlo_nonneg : 0 ≤ lo := by
    by_cases hj : j.1 = 0
    · simp [lo, hj]
    · simp only [lo, hj, ↓reduceDIte]; exact prefixSum_nonneg v _
  have hlo_le : lo ≤ prefixSum v j := by
    by_cases hj : j.1 = 0
    · simp only [lo, hj, ↓reduceDIte]; exact prefixSum_nonneg v j
    · simp only [lo, hj, ↓reduceDIte]
      exact prefixSum_mono v (by change j.1 - 1 ≤ j.1; omega)
  have hlo_mem : lo = 0 ∨ ∃ r, d.c r = lo := by
    by_cases hj : j.1 = 0
    · exact Or.inl (by simp [lo, hj])
    · simp only [lo, hj, ↓reduceDIte]; exact d.hb_mem _
  have hfilt : Finset.univ.filter (fun k : Fin (d.m + 1) ↦ canonBeta d k = j) =
      Finset.univ.filter (fun k : Fin (d.m + 1) ↦ lo < d.c k ∧ d.c k ≤ prefixSum v j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact minIndex_eq_iff (prefixSum v) (prefixSum_mono v) (prefixSum_last v)
      d.c.toOrderHom d.hc_pos d.hc_le_one k j
  rw [hfilt]
  change ∑ k ∈ _, (d.c k - if h : k.1 = 0 then 0 else d.c ⟨k.1 - 1, by omega⟩) = v j
  rw [fin_sum_interval_sub_prev d.c lo (prefixSum v j) d.c.strictMono hlo_nonneg hlo_le
    hlo_mem (d.hb_mem j) d.hc_pos]
  exact prefixSum_sub_prev v j

private lemma prefixSum_map_eq {n p : ℕ} (φ : Fin (n + 1) →o Fin (p + 1))
    (t : stdSimplex ℝ (Fin (n + 1))) (i : Fin (p + 1)) :
    prefixSum (stdSimplex.map φ t) i = ∑ l ∈ Finset.univ.filter (fun l ↦ φ l ≤ i), t l := by
  classical
  simp only [prefixSum]
  have h1 : ∀ r, stdSimplex.map φ t r = ∑ l ∈ Finset.univ.filter (fun l ↦ φ l = r), t l :=
    fun r ↦ stdSimplex_map_apply φ t r
  simp_rw [h1]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨r, hri, hlr⟩ ↦ hlr ▸ hri, fun h ↦ ⟨φ l, h, rfl⟩⟩
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro l _ h1 h2
    exact hne (h1.symm.trans h2)

private lemma prefixSum_map_in_prefixSum {n p : ℕ} (φ : Fin (n + 1) →o Fin (p + 1))
    (t : stdSimplex ℝ (Fin (n + 1))) (i : Fin (p + 1)) :
    prefixSum (stdSimplex.map φ t) i = 0 ∨ ∃ l, prefixSum t l = prefixSum (stdSimplex.map φ t) i := by
  classical
  rw [prefixSum_map_eq]
  by_cases hne : (Finset.univ.filter (fun l ↦ φ l ≤ i)).Nonempty
  · right
    let lmax := (Finset.univ.filter (fun l ↦ φ l ≤ i)).max' hne
    refine ⟨lmax, ?_⟩
    dsimp only [prefixSum]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hr
      have hlmax := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
      exact le_trans (φ.monotone hr) hlmax
    · intro hr
      exact Finset.le_max' _ r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩)
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty]

private lemma factor_through_canon {p q n : ℕ}
    (φ : Fin (n + 1) →o Fin (p + 1)) (ψ : Fin (n + 1) →o Fin (q + 1))
    (t : stdSimplex ℝ (Fin (n + 1))) (ht_pos : ∀ l, 0 < t l)
    (d : CanonData (stdSimplex.map φ t) (stdSimplex.map ψ t)) :
    ∃ ρ : Fin (n + 1) →o Fin (d.m + 1),
      (canonAlpha d).comp ρ = φ ∧ (canonBeta d).comp ρ = ψ ∧
        stdSimplex.map ρ t = canonWeights d := by
  classical
  let u := stdSimplex.map φ t
  let v := stdSimplex.map ψ t
  let T : Fin (n + 1) →o ℝ := ⟨prefixSum t, prefixSum_mono t⟩
  have hT_strict : StrictMono T := by
    intro l₁ l₂ hl
    have hsub : Finset.univ.filter (fun r : Fin (n + 1) ↦ r ≤ l₁) ⊂
        Finset.univ.filter (fun r : Fin (n + 1) ↦ r ≤ l₂) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun r hr ↦
        Finset.mem_filter.2 ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.1 hr).2 (le_of_lt hl)⟩,
        fun heq ↦ ?_⟩
      have hmem : l₂ ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ r ≤ l₁) := by
        rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _⟩
      exact not_le_of_gt hl (Finset.mem_filter.1 hmem).2
    have hne : (Finset.univ.filter (fun r : Fin (n + 1) ↦ r ≤ l₂) \
        Finset.univ.filter (fun r : Fin (n + 1) ↦ r ≤ l₁)).Nonempty :=
      Finset.sdiff_nonempty.2 (fun h ↦ hsub.not_subset h)
    have hpos : 0 < ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ r ≤ l₂) \
        Finset.univ.filter (fun r : Fin (n + 1) ↦ r ≤ l₁), t r :=
      Finset.sum_pos (fun r _ ↦ ht_pos r) hne
    have hadd := Finset.sum_sdiff hsub.subset (f := fun r ↦ t r)
    change prefixSum t l₁ < prefixSum t l₂
    dsimp only [prefixSum]
    linarith
  have hT_pos : ∀ l, 0 < T l := fun l ↦
    show 0 < ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ r ≤ l), t r from
      Finset.sum_pos (fun r _ ↦ ht_pos r) ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _⟩⟩
  have hT_le_one : ∀ l, T l ≤ 1 := fun l ↦ prefixSum_le_one t l
  have hc_in_T : ∀ k, ∃ l, T l = d.c k := fun k ↦ by
    have hne0 : d.c k ≠ 0 := ne_of_gt (d.hc_pos k)
    rcases d.hc_mem k with ⟨i, hi⟩ | ⟨j, hj⟩
    · rcases prefixSum_map_in_prefixSum φ t i with h0 | ⟨l, hl⟩
      · exact absurd (hi.symm.trans h0) hne0
      · exact ⟨l, hl.trans hi⟩
    · rcases prefixSum_map_in_prefixSum ψ t j with h0 | ⟨l, hl⟩
      · exact absurd (hj.symm.trans h0) hne0
      · exact ⟨l, hl.trans hj⟩
  let ρ : Fin (n + 1) →o Fin (d.m + 1) := minIndex d.c d.hc_last T hT_le_one
  refine ⟨ρ, ?_, ?_, ?_⟩
  · apply OrderHom.ext
    funext l
    change canonAlpha d (ρ l) = φ l
    have hTl_le_a : T l ≤ prefixSum u (φ l) := by
      change prefixSum t l ≤ prefixSum u (φ l)
      rw [prefixSum_map_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
          φ.monotone (Finset.mem_filter.1 hr).2⟩)
        (fun r _ _ ↦ stdSimplex.zero_le t r)
    have ha_pos : prefixSum u (φ l) ≠ 0 := ne_of_gt (lt_of_lt_of_le (hT_pos l) hTl_le_a)
    obtain ⟨ka, hka⟩ : ∃ ka, d.c ka = prefixSum u (φ l) := by
      rcases d.ha_mem (φ l) with h0 | h1
      · exact absurd h0 ha_pos
      · exact h1
    have hρ_le_ka : ρ l ≤ ka :=
      (minIndex_le_iff d.c d.c.monotone d.hc_last T hT_le_one l ka).2 (by rw [hka]; exact hTl_le_a)
    have hcρ_le_a : d.c (ρ l) ≤ prefixSum u (φ l) := by
      rw [← hka]; exact d.c.monotone hρ_le_ka
    have hTl_le_cρ : T l ≤ d.c (ρ l) :=
      (minIndex_le_iff d.c d.c.monotone d.hc_last T hT_le_one l (ρ l)).1 (le_refl _)
    apply le_antisymm
    · exact (minIndex_le_iff (prefixSum u) (prefixSum_mono u) (prefixSum_last u)
        d.c.toOrderHom d.hc_le_one (ρ l) (φ l)).2 hcρ_le_a
    · by_contra hlt
      push Not at hlt
      set i := canonAlpha d (ρ l)
      have hi_mem : d.c (ρ l) ≤ prefixSum u i :=
        (minIndex_le_iff (prefixSum u) (prefixSum_mono u) (prefixSum_last u)
          d.c.toOrderHom d.hc_le_one (ρ l) i).1 (le_refl _)
      have hsub : Finset.univ.filter (fun r : Fin (n + 1) ↦ φ r ≤ i) ⊆
          Finset.univ.filter (fun r : Fin (n + 1) ↦ r < l) := by
        intro r hr
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        push Not at hge
        exact not_lt_of_ge (le_trans (φ.monotone hge) (Finset.mem_filter.1 hr).2) hlt
      have hai_le : prefixSum u i ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ r < l), t r := by
        rw [prefixSum_map_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ ↦ stdSimplex.zero_le t r)
      have hsplit : Finset.univ.filter (fun r : Fin (n + 1) ↦ r ≤ l) =
          insert l (Finset.univ.filter (fun r : Fin (n + 1) ↦ r < l)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          le_iff_eq_or_lt, eq_comm]
      have hnotmem : l ∉ Finset.univ.filter (fun r : Fin (n + 1) ↦ r < l) := by simp
      have hT_split : T l = t l + ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ r < l), t r := by
        change prefixSum t l = _
        dsimp only [prefixSum]
        rw [hsplit, Finset.sum_insert hnotmem]
      linarith [ht_pos l]
  · apply OrderHom.ext
    funext l
    change canonBeta d (ρ l) = ψ l
    have hTl_le_b : T l ≤ prefixSum v (ψ l) := by
      change prefixSum t l ≤ prefixSum v (ψ l)
      rw [prefixSum_map_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ψ.monotone (Finset.mem_filter.1 hr).2⟩)
        (fun r _ _ ↦ stdSimplex.zero_le t r)
    have hb_pos : prefixSum v (ψ l) ≠ 0 := ne_of_gt (lt_of_lt_of_le (hT_pos l) hTl_le_b)
    obtain ⟨kb, hkb⟩ : ∃ kb, d.c kb = prefixSum v (ψ l) := by
      rcases d.hb_mem (ψ l) with h0 | h1
      · exact absurd h0 hb_pos
      · exact h1
    have hρ_le_kb : ρ l ≤ kb :=
      (minIndex_le_iff d.c d.c.monotone d.hc_last T hT_le_one l kb).2 (by rw [hkb]; exact hTl_le_b)
    have hcρ_le_b : d.c (ρ l) ≤ prefixSum v (ψ l) := by
      rw [← hkb]; exact d.c.monotone hρ_le_kb
    have hTl_le_cρ : T l ≤ d.c (ρ l) :=
      (minIndex_le_iff d.c d.c.monotone d.hc_last T hT_le_one l (ρ l)).1 (le_refl _)
    apply le_antisymm
    · exact (minIndex_le_iff (prefixSum v) (prefixSum_mono v) (prefixSum_last v)
        d.c.toOrderHom d.hc_le_one (ρ l) (ψ l)).2 hcρ_le_b
    · by_contra hlt
      push Not at hlt
      set j := canonBeta d (ρ l)
      have hj_mem : d.c (ρ l) ≤ prefixSum v j :=
        (minIndex_le_iff (prefixSum v) (prefixSum_mono v) (prefixSum_last v)
          d.c.toOrderHom d.hc_le_one (ρ l) j).1 (le_refl _)
      have hsub : Finset.univ.filter (fun r : Fin (n + 1) ↦ ψ r ≤ j) ⊆
          Finset.univ.filter (fun r : Fin (n + 1) ↦ r < l) := by
        intro r hr
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        push Not at hge
        exact not_lt_of_ge (le_trans (ψ.monotone hge) (Finset.mem_filter.1 hr).2) hlt
      have hbj_le : prefixSum v j ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ r < l), t r := by
        rw [prefixSum_map_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ ↦ stdSimplex.zero_le t r)
      have hsplit : Finset.univ.filter (fun r : Fin (n + 1) ↦ r ≤ l) =
          insert l (Finset.univ.filter (fun r : Fin (n + 1) ↦ r < l)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          le_iff_eq_or_lt, eq_comm]
      have hnotmem : l ∉ Finset.univ.filter (fun r : Fin (n + 1) ↦ r < l) := by simp
      have hT_split : T l = t l + ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ r < l), t r := by
        change prefixSum t l = _
        dsimp only [prefixSum]
        rw [hsplit, Finset.sum_insert hnotmem]
      linarith [ht_pos l]
  · ext k
    rw [stdSimplex_map_apply]
    let lo : ℝ := if h : k.1 = 0 then 0 else d.c ⟨k.1 - 1, by omega⟩
    have hlo_nonneg : 0 ≤ lo := by
      by_cases hk : k.1 = 0
      · simp [lo, hk]
      · simp only [lo, hk, ↓reduceDIte]; exact le_of_lt (d.hc_pos _)
    have hlo_le : lo ≤ d.c k := by
      by_cases hk : k.1 = 0
      · simp only [lo, hk, ↓reduceDIte]; exact le_of_lt (d.hc_pos k)
      · simp only [lo, hk, ↓reduceDIte]
        exact d.c.monotone (by change k.1 - 1 ≤ k.1; omega)
    have hlo_mem : lo = 0 ∨ ∃ r, T r = lo := by
      by_cases hk : k.1 = 0
      · exact Or.inl (by simp [lo, hk])
      · simp only [lo, hk, ↓reduceDIte]; exact Or.inr (hc_in_T _)
    have hhi_mem : d.c k = 0 ∨ ∃ s, T s = d.c k := Or.inr (hc_in_T k)
    have hfilt : Finset.univ.filter (fun l : Fin (n + 1) ↦ ρ l = k) =
        Finset.univ.filter (fun l : Fin (n + 1) ↦ lo < T l ∧ T l ≤ d.c k) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact minIndex_eq_iff d.c d.c.monotone d.hc_last T hT_pos hT_le_one l k
    rw [hfilt]
    calc ∑ l ∈ Finset.univ.filter (fun l : Fin (n + 1) ↦ lo < T l ∧ T l ≤ d.c k), t l
        = ∑ l ∈ Finset.univ.filter (fun l : Fin (n + 1) ↦ lo < T l ∧ T l ≤ d.c k),
            (T l - if h : l.1 = 0 then 0 else T ⟨l.1 - 1, by omega⟩) :=
          Finset.sum_congr rfl fun l _ ↦ (prefixSum_sub_prev t l).symm
      _ = d.c k - lo :=
          fin_sum_interval_sub_prev T lo (d.c k) hT_strict hlo_nonneg hlo_le hlo_mem hhi_mem hT_pos

private lemma prodStdSimplex_realization_bijective (p q : ℕ) :
    let K : SSet.{0} := uliftYoneda.{0}.obj ⦋p⦌ ⊗ uliftYoneda.{0}.obj ⦋q⦌
    let f : (sSetToCGTop.obj K).obj →
        stdSimplex ℝ (Fin (p + 1)) × stdSimplex ℝ (Fin (q + 1)) :=
      fun x ↦
        (GeneratedByTopCat.toTopCat.map
            (sSetToCGTop.map (fst _ _) ≫ toCGTopSimplex.hom.app ⦋p⦌) x,
         GeneratedByTopCat.toTopCat.map
            (sSetToCGTop.map (snd _ _) ≫ toCGTopSimplex.hom.app ⦋q⦌) x)
    Function.Bijective f := by
  classical
  intro K f
  have hf_cell : ∀ {n : SimplexCategory} (τ : K.obj (.op n))
      (t : stdSimplex ℝ (Fin (n.len + 1))),
      f (cellMap K τ t) =
        (stdSimplex.map (SSet.stdSimplex.objEquiv τ.1).toOrderHom t,
         stdSimplex.map (SSet.stdSimplex.objEquiv τ.2).toOrderHom t) := by
    intro n τ t
    have hfst_map : uliftYonedaEquiv.symm τ ≫ fst (uliftYoneda.{0}.obj ⦋p⦌) (uliftYoneda.{0}.obj ⦋q⦌) =
        uliftYoneda.{0}.map (SSet.stdSimplex.objEquiv τ.1) := by
      apply uliftYonedaEquiv.injective
      change (fst (uliftYoneda.{0}.obj ⦋p⦌) (uliftYoneda.{0}.obj ⦋q⦌)).app (.op n)
        ((uliftYonedaEquiv.symm τ).app (.op n) (ULift.up (𝟙 n))) = _
      have h1 : (uliftYonedaEquiv.symm τ).app (.op n) (ULift.up (𝟙 n)) = τ :=
        Equiv.apply_symm_apply uliftYonedaEquiv τ
      rw [h1]
      exact ULift.ext _ _ (Category.id_comp _).symm
    have hsnd_map : uliftYonedaEquiv.symm τ ≫ snd (uliftYoneda.{0}.obj ⦋p⦌) (uliftYoneda.{0}.obj ⦋q⦌) =
        uliftYoneda.{0}.map (SSet.stdSimplex.objEquiv τ.2) := by
      apply uliftYonedaEquiv.injective
      change (snd (uliftYoneda.{0}.obj ⦋p⦌) (uliftYoneda.{0}.obj ⦋q⦌)).app (.op n)
        ((uliftYonedaEquiv.symm τ).app (.op n) (ULift.up (𝟙 n))) = _
      have h1 : (uliftYonedaEquiv.symm τ).app (.op n) (ULift.up (𝟙 n)) = τ :=
        Equiv.apply_symm_apply uliftYonedaEquiv τ
      rw [h1]
      exact ULift.ext _ _ (Category.id_comp _).symm
    have hnat1 : toCGTopSimplex.inv.app n ≫ sSetToCGTop.map (uliftYoneda.{0}.map (SSet.stdSimplex.objEquiv τ.1)) =
        simplexToCGTop.map (SSet.stdSimplex.objEquiv τ.1) ≫ toCGTopSimplex.inv.app ⦋p⦌ :=
      (toCGTopSimplex.inv.naturality (SSet.stdSimplex.objEquiv τ.1)).symm
    have hnat2 : toCGTopSimplex.inv.app n ≫ sSetToCGTop.map (uliftYoneda.{0}.map (SSet.stdSimplex.objEquiv τ.2)) =
        simplexToCGTop.map (SSet.stdSimplex.objEquiv τ.2) ≫ toCGTopSimplex.inv.app ⦋q⦌ :=
      (toCGTopSimplex.inv.naturality (SSet.stdSimplex.objEquiv τ.2)).symm
    have hcomp1 :
        (toCGTopSimplex.inv.app n ≫ sSetToCGTop.map (uliftYonedaEquiv.symm τ)) ≫
          (sSetToCGTop.map (fst _ _) ≫ toCGTopSimplex.hom.app ⦋p⦌) =
        simplexToCGTop.map (SSet.stdSimplex.objEquiv τ.1) := by
      rw [Category.assoc, ← Functor.map_comp_assoc, hfst_map, ← Category.assoc,
        hnat1, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    have hcomp2 :
        (toCGTopSimplex.inv.app n ≫ sSetToCGTop.map (uliftYonedaEquiv.symm τ)) ≫
          (sSetToCGTop.map (snd _ _) ≫ toCGTopSimplex.hom.app ⦋q⦌) =
        simplexToCGTop.map (SSet.stdSimplex.objEquiv τ.2) := by
      rw [Category.assoc, ← Functor.map_comp_assoc, hsnd_map, ← Category.assoc,
        hnat2, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (GeneratedByTopCat.toTopCat.congr_map hcomp1) t
    · exact ConcreteCategory.congr_hom (GeneratedByTopCat.toTopCat.congr_map hcomp2) t
  have hfg : ∀ uv, f (canonSection p q uv) = uv := by
    rintro ⟨u, v⟩
    let d := mkCanonData u v
    let σ : K.obj (.op ⦋d.m⦌) :=
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (canonAlpha d)),
       SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (canonBeta d)))
    change f (cellMap K σ (canonWeights d)) = (u, v)
    rw [hf_cell]
    simp only [σ, Equiv.apply_symm_apply]
    exact Prod.ext
      (map_canonAlpha_canonWeights u v d)
      (map_canonBeta_canonWeights u v d)
  have hgf : ∀ x, canonSection p q (f x) = x := by
    intro x
    obtain ⟨n, τ, t, rfl⟩ := cellMap_jointly_surjective K x
    let supp : Finset (Fin (n.len + 1)) := Finset.univ.filter (fun l ↦ 0 < t l)
    have hsupp_ne : supp.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : ∀ l, t l = 0 := fun l ↦ by
        have hnot : l ∉ supp := hempty ▸ Finset.notMem_empty l
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (stdSimplex.zero_le t l)
      have h1 : (1 : ℝ) = 0 := by
        rw [← stdSimplex.sum_eq_one t]
        exact Finset.sum_eq_zero fun l _ ↦ hzero l
      exact one_ne_zero h1
    let n' : ℕ := supp.card - 1
    have hn' : supp.card = n' + 1 := by have := Finset.card_pos.2 hsupp_ne; omega
    let emb : Fin (n' + 1) ↪o Fin (n.len + 1) := supp.orderEmbOfFin hn'
    let t' : stdSimplex ℝ (Fin (n' + 1)) :=
      ⟨fun l ↦ t (emb l),
        ⟨fun l ↦ stdSimplex.zero_le t (emb l), by
          rw [← stdSimplex.sum_eq_one t]
          have hsum_emb : ∑ l : Fin (n' + 1), t (emb l) = ∑ l ∈ supp, t l := by
            rw [← Finset.sum_image (f := t) (g := emb) (fun a _ b _ h ↦ emb.injective h)]
            congr 1
            ext y
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨a, rfl⟩
              exact Finset.orderEmbOfFin_mem supp hn' a
            · intro hy
              have : y ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hy
              exact this
          rw [hsum_emb]
          refine Finset.sum_subset (Finset.subset_univ supp) fun l _ hl ↦ ?_
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl
          exact le_antisymm hl (stdSimplex.zero_le t l)⟩⟩
    have ht'_pos : ∀ l, 0 < t' l := fun l ↦
      (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem supp hn' l)).2
    have hmap_t' : stdSimplex.map emb.toOrderHom t' = t := by
      ext y
      rw [stdSimplex_map_apply]
      change ∑ x ∈ Finset.univ.filter (fun a : Fin (n' + 1) ↦ emb a = y), t' x = t y
      by_cases hy : y ∈ supp
      · obtain ⟨l, hl⟩ : ∃ l, emb l = y := by
          have : y ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hy
          exact this
        have hfilt : Finset.univ.filter (fun a : Fin (n' + 1) ↦ emb a = y) = {l} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ emb.injective (h.trans hl.symm), fun h ↦ h ▸ hl⟩
        rw [hfilt, Finset.sum_singleton]
        exact congrArg t hl
      · have hfilt : Finset.univ.filter (fun a : Fin (n' + 1) ↦ emb a = y) = ∅ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h
          exact hy (h ▸ Finset.orderEmbOfFin_mem supp hn' a)
        rw [hfilt, Finset.sum_empty]
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
        exact (le_antisymm hy (stdSimplex.zero_le t y)).symm
    let embHom : ⦋n'⦌ ⟶ n := SimplexCategory.Hom.mk emb.toOrderHom
    have hcell_eq : cellMap K τ t = cellMap K (K.map embHom.op τ) t' := by
      rw [cellMap_map, ← hmap_t']
      rfl
    rw [hcell_eq]
    set τ' : K.obj (.op ⦋n'⦌) := K.map embHom.op τ
    let φ : Fin (n' + 1) →o Fin (p + 1) := (SSet.stdSimplex.objEquiv τ'.1).toOrderHom
    let ψ : Fin (n' + 1) →o Fin (q + 1) := (SSet.stdSimplex.objEquiv τ'.2).toOrderHom
    rw [hf_cell]
    let d := mkCanonData (stdSimplex.map φ t') (stdSimplex.map ψ t')
    obtain ⟨ρ, hαρ, hβρ, hmap_ρ⟩ := factor_through_canon φ ψ t' ht'_pos d
    let ρHom : ⦋n'⦌ ⟶ ⦋d.m⦌ := SimplexCategory.Hom.mk ρ
    let σ : K.obj (.op ⦋d.m⦌) :=
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (canonAlpha d)),
       SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (canonBeta d)))
    have hKmap : K.map ρHom.op σ = τ' := by
      refine Prod.ext ?_ ?_
      · apply SSet.stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        exact hαρ
      · apply SSet.stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        exact hβρ
    change cellMap K σ (canonWeights d) = cellMap K τ' t'
    rw [← hKmap, cellMap_map]
    change cellMap K σ (canonWeights d) = cellMap K σ (stdSimplex.map ρ t')
    rw [hmap_ρ]
  exact Function.bijective_iff_has_inverse.2 ⟨canonSection p q, hgf, hfg⟩

private lemma isIso_prodComparison_representables (p q : SimplexCategory) :
    IsIso (CartesianMonoidalCategory.prodComparison sSetToCGTop
      (uliftYoneda.{0}.obj p) (uliftYoneda.{0}.obj q)) := by
  induction p using SimplexCategory.rec with | _ p
  induction q using SimplexCategory.rec with | _ q
  let K : SSet.{0} := uliftYoneda.{0}.obj ⦋p⦌ ⊗ uliftYoneda.{0}.obj ⦋q⦌
  have : IsGeneratedBy CompHausFamily
      (stdSimplex ℝ (Fin (p + 1)) × stdSimplex ℝ (Fin (q + 1))) :=
    inferInstanceAs (IsGeneratedBy CompHausFamily
      (CompHausFamily (CompHaus.of (stdSimplex ℝ (Fin (p + 1)) × stdSimplex ℝ (Fin (q + 1))))))
  let P : CGTop := GeneratedByTopCat.of (X := CompHausFamily)
    (stdSimplex ℝ (Fin (p + 1)) × stdSimplex ℝ (Fin (q + 1)))
  let fanP : BinaryFan (simplexToCGTop.obj ⦋p⦌) (simplexToCGTop.obj ⦋q⦌) :=
    BinaryFan.mk (P := P)
      (ObjectProperty.homMk (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩))
      (ObjectProperty.homMk (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩))
  let hfanP : IsLimit fanP :=
    BinaryFan.IsLimit.mk _
      (fun {W} f g ↦ ObjectProperty.homMk
        (TopCat.ofHom ⟨fun w ↦ (f.hom.hom w, g.hom.hom w),
          f.hom.hom.continuous.prodMk g.hom.hom.continuous⟩))
      (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
      (fun {W} f g m h₁ h₂ ↦ by
        ext w
        refine Prod.ext ?_ ?_
        · exact ConcreteCategory.congr_hom (GeneratedByTopCat.toTopCat.congr_map h₁) w
        · exact ConcreteCategory.congr_hom (GeneratedByTopCat.toTopCat.congr_map h₂) w)
  let eP : simplexToCGTop.obj ⦋p⦌ ⊗ simplexToCGTop.obj ⦋q⦌ ≅ P :=
    (tensorProductIsBinaryProduct _ _).conePointUniqueUpToIso hfanP
  let φ : sSetToCGTop.obj K ⟶ P :=
    CartesianMonoidalCategory.prodComparison sSetToCGTop
      (uliftYoneda.{0}.obj ⦋p⦌) (uliftYoneda.{0}.obj ⦋q⦌) ≫
      (toCGTopSimplex.hom.app ⦋p⦌ ⊗ₘ toCGTopSimplex.hom.app ⦋q⦌) ≫ eP.hom
  have hφ_eq : ∀ x : (sSetToCGTop.obj K).obj,
      (GeneratedByTopCat.toTopCat.map φ) x =
        (GeneratedByTopCat.toTopCat.map
            (sSetToCGTop.map (fst _ _) ≫ toCGTopSimplex.hom.app ⦋p⦌) x,
         GeneratedByTopCat.toTopCat.map
            (sSetToCGTop.map (snd _ _) ≫ toCGTopSimplex.hom.app ⦋q⦌) x) := by
    intro x
    have h1 : φ ≫ fanP.fst = sSetToCGTop.map (fst _ _) ≫ toCGTopSimplex.hom.app ⦋p⦌ := by
      dsimp only [φ, eP]
      rw [Category.assoc, Category.assoc, IsLimit.conePointUniqueUpToIso_hom_comp]
      dsimp [BinaryFan.fst]
      rw [tensorHom_fst, CartesianMonoidalCategory.prodComparison_fst_assoc]
    have h2 : φ ≫ fanP.snd = sSetToCGTop.map (snd _ _) ≫ toCGTopSimplex.hom.app ⦋q⦌ := by
      dsimp only [φ, eP]
      rw [Category.assoc, Category.assoc, IsLimit.conePointUniqueUpToIso_hom_comp]
      dsimp [BinaryFan.snd]
      rw [tensorHom_snd, CartesianMonoidalCategory.prodComparison_snd_assoc]
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (GeneratedByTopCat.toTopCat.congr_map h1) x
    · exact ConcreteCategory.congr_hom (GeneratedByTopCat.toTopCat.congr_map h2) x
  have hbij : Function.Bijective (GeneratedByTopCat.toTopCat.map φ).hom := by
    have h := prodStdSimplex_realization_bijective p q
    convert h using 1
    ext x
    exact hφ_eq x
  have : K.HasDimensionLE (p + q) :=
    inferInstanceAs ((Δ[p] ⊗ Δ[q] : SSet.{0}).HasDimensionLE (p + q))
  have : K.Finite :=
    inferInstanceAs ((Δ[p] ⊗ Δ[q] : SSet.{0}).Finite)
  have : CompactSpace (sSetToCGTop.obj K).obj :=
    compactSpace_realization_of_hasDimensionLE_finite K (p + q)
  let hHomeo : (sSetToCGTop.obj K).obj ≃ₜ P.obj :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
      (GeneratedByTopCat.toTopCat.map φ).hom.continuous
  have hIsoTop : IsIso (GeneratedByTopCat.toTopCat.map φ) := by
    have hEq : GeneratedByTopCat.toTopCat.map φ = (TopCat.isoOfHomeo hHomeo).hom := by
      ext x
      rfl
    rw [hEq]
    infer_instance
  have : IsIso φ :=
    (GeneratedByTopCat.fullyFaithfulToTopCat CompHausFamily).isIso_of_isIso_map φ
  have hEqProd : CartesianMonoidalCategory.prodComparison sSetToCGTop
      (uliftYoneda.{0}.obj ⦋p⦌) (uliftYoneda.{0}.obj ⦋q⦌) =
      φ ≫ eP.inv ≫ (toCGTopSimplex.inv.app ⦋p⦌ ⊗ₘ toCGTopSimplex.inv.app ⦋q⦌) := by
    dsimp only [φ]
    simp
  rw [hEqProd]
  infer_instance

/-! ### Section 5: Geometric realization and singular complex preserve finite products -/

private instance instPreservesColimitsSSetToCGTop : PreservesColimits sSetToCGTop :=
  sSetCGTopAdj.leftAdjoint_preservesColimits

private lemma isIso_prodComparison_left_rep (p : SimplexCategory) (Y : SSet.{0}) :
    IsIso (CartesianMonoidalCategory.prodComparison sSetToCGTop (uliftYoneda.{0}.obj p) Y) :=
  isIso_app_of_isIso_representables
    (CartesianMonoidalCategory.prodComparisonNatTrans sSetToCGTop (uliftYoneda.{0}.obj p))
    (fun q ↦ isIso_prodComparison_representables p q) Y

private noncomputable def prodComparisonRightNatTrans (Y : SSet.{0}) :
    MonoidalCategory.tensorRight Y ⋙ sSetToCGTop ⟶
      sSetToCGTop ⋙ MonoidalCategory.tensorRight (sSetToCGTop.obj Y) where
  app X := CartesianMonoidalCategory.prodComparison sSetToCGTop X Y
  naturality _ _ f := prodComparison_natural_whiskerRight sSetToCGTop f

private lemma isIso_prodComparison_all (X Y : SSet.{0}) :
    IsIso (CartesianMonoidalCategory.prodComparison sSetToCGTop X Y) :=
  isIso_app_of_isIso_representables
    (prodComparisonRightNatTrans Y)
    (fun p ↦ isIso_prodComparison_left_rep p Y) X

private instance instPreservesBinaryProductsSSetToCGTop :
    PreservesLimitsOfShape (Discrete WalkingPair) sSetToCGTop :=
  have : ∀ X Y, IsIso (CartesianMonoidalCategory.prodComparison sSetToCGTop X Y) :=
    isIso_prodComparison_all
  preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison sSetToCGTop

private instance instPreservesEmptySSetToCGTop :
    PreservesLimitsOfShape (Discrete PEmpty.{1}) sSetToCGTop :=
  preservesLimitsOfShape_pempty_of_preservesTerminal sSetToCGTop

private instance instPreservesFiniteProductsSSetToCGTop :
    PreservesFiniteProducts sSetToCGTop :=
  Limits.PreservesFiniteProducts.of_preserves_binary_and_terminal sSetToCGTop

private instance instPreservesLimitsCGTopToSSet :
    PreservesLimits cgTopToSSet :=
  sSetCGTopAdj.rightAdjoint_preservesLimits

private instance instPreservesFiniteProductsCGTopToSSet :
    PreservesFiniteProducts cgTopToSSet :=
  inferInstance

/-! ### Section 6: Natural transformations between monoidal functors preserve group structure -/

lemma isMonHom_of_natTrans {C D : Type*} [Category C] [Category D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (α : F ⟶ G) (X : C) [MonObj X] :
    let : MonObj (F.obj X) := Functor.monObjObj (F := F) X
    let : MonObj (G.obj X) := Functor.monObjObj (F := G) X
    IsMonHom (α.app X) := by
  let : MonObj (F.obj X) := Functor.monObjObj (F := F) X
  let : MonObj (G.obj X) := Functor.monObjObj (F := G) X
  have hε : Functor.LaxMonoidal.ε F ≫ α.app (𝟙_ C) = Functor.LaxMonoidal.ε G := by
    rw [← cancel_mono (Functor.OplaxMonoidal.η G)]
    simp
  have hμ : Functor.LaxMonoidal.μ F X X ≫ α.app (X ⊗ X) =
      (α.app X ⊗ₘ α.app X) ≫ Functor.LaxMonoidal.μ G X X := by
    rw [← cancel_mono (Functor.OplaxMonoidal.δ G X X)]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, Functor.OplaxMonoidal.δ_fst, ← α.naturality,
        Functor.Monoidal.μ_fst_assoc, Functor.Monoidal.μ_δ, Category.comp_id, tensorHom_fst]
    · simp only [Category.assoc, Functor.OplaxMonoidal.δ_snd, ← α.naturality,
        Functor.Monoidal.μ_snd_assoc, Functor.Monoidal.μ_δ, Category.comp_id, tensorHom_snd]
  refine ⟨?_, ?_⟩
  · change (Functor.LaxMonoidal.ε F ≫ F.map MonObj.one) ≫ α.app X =
      Functor.LaxMonoidal.ε G ≫ G.map MonObj.one
    rw [Category.assoc, α.naturality, ← Category.assoc, hε]
  · change (Functor.LaxMonoidal.μ F X X ≫ F.map MonObj.mul) ≫ α.app X =
      (α.app X ⊗ₘ α.app X) ≫ (Functor.LaxMonoidal.μ G X X ≫ G.map MonObj.mul)
    rw [Category.assoc, α.naturality, ← Category.assoc, hμ, Category.assoc]

end OMA_mo_264118_proof

theorem OMA.solution : type_of% @OMA.S_mo_264118.main := by
  open CategoryTheory MonoidalCategory CartesianMonoidalCategory OMA.S_mo_264118 in
  refine ⟨⟨Functor.Monoidal.ofChosenFiniteProducts sSetToCGTop⟩,
    ⟨Functor.Monoidal.ofChosenFiniteProducts cgTopToSSet⟩, ?_⟩
  intro _ _
  refine ⟨?_, ?_⟩
  · intro G _
    let : GrpObj (sSetToCGTop.obj G) := Functor.grpObjObj
    let : GrpObj (cgTopToSSet.obj (sSetToCGTop.obj G)) := Functor.grpObjObj
    let u : G ⟶ cgTopToSSet.obj (sSetToCGTop.obj G) := sSetCGTopAdj.unit.app G
    have hmon : IsMonHom u := by
      have h := OMA_mo_264118_proof.isMonHom_of_natTrans
        (F := 𝟭 SSet.{0}) (G := sSetToCGTop ⋙ cgTopToSSet) sSetCGTopAdj.unit G
      refine ⟨?_, ?_⟩
      · have h1 := h.one_hom
        change (𝟙 _ ≫ MonObj.one) ≫ u =
          Functor.LaxMonoidal.ε (sSetToCGTop ⋙ cgTopToSSet) ≫
            cgTopToSSet.map (sSetToCGTop.map MonObj.one) at h1
        rw [Category.id_comp, Functor.LaxMonoidal.comp_ε, Category.assoc, ← Functor.map_comp] at h1
        exact h1
      · have h2 := h.mul_hom
        change (𝟙 _ ≫ MonObj.mul) ≫ u =
          (u ⊗ₘ u) ≫ Functor.LaxMonoidal.μ (sSetToCGTop ⋙ cgTopToSSet) G G ≫
            cgTopToSSet.map (sSetToCGTop.map MonObj.mul) at h2
        rw [Category.id_comp, Functor.LaxMonoidal.comp_μ, Category.assoc, ← Functor.map_comp] at h2
        exact h2
    exact ⟨hmon, @GrpObj.inv_hom _ _ _ _ _ _ _ _ hmon⟩
  · intro H _
    let : GrpObj (cgTopToSSet.obj H) := Functor.grpObjObj
    let : GrpObj (sSetToCGTop.obj (cgTopToSSet.obj H)) := Functor.grpObjObj
    let c : sSetToCGTop.obj (cgTopToSSet.obj H) ⟶ H := sSetCGTopAdj.counit.app H
    have hmon : IsMonHom c := by
      have h := OMA_mo_264118_proof.isMonHom_of_natTrans
        (F := cgTopToSSet ⋙ sSetToCGTop) (G := 𝟭 CGTop) sSetCGTopAdj.counit H
      refine ⟨?_, ?_⟩
      · have h1 := h.one_hom
        change (Functor.LaxMonoidal.ε (cgTopToSSet ⋙ sSetToCGTop) ≫
            sSetToCGTop.map (cgTopToSSet.map MonObj.one)) ≫ c =
          𝟙 _ ≫ MonObj.one at h1
        rw [Category.id_comp, Functor.LaxMonoidal.comp_ε, Category.assoc, Category.assoc,
          ← Functor.map_comp_assoc] at h1
        exact h1
      · have h2 := h.mul_hom
        change (Functor.LaxMonoidal.μ (cgTopToSSet ⋙ sSetToCGTop) H H ≫
            sSetToCGTop.map (cgTopToSSet.map MonObj.mul)) ≫ c =
          (c ⊗ₘ c) ≫ 𝟙 _ ≫ MonObj.mul at h2
        rw [Category.id_comp, Functor.LaxMonoidal.comp_μ, Category.assoc, Category.assoc,
          ← Functor.map_comp_assoc] at h2
        exact h2
    exact ⟨hmon, @GrpObj.inv_hom _ _ _ _ _ _ _ _ hmon⟩
