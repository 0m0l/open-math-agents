import OMAReductions.R_mo_108830_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_108830_R1.H2 := by
  classical
  intro E D F B A _ _ _ _ _ _ _ _ _ _ _ _ s hs _ k
  let IE := modelWithCornersSelf ℝ E
  let ID := modelWithCornersSelf ℝ D
  let IEF := modelWithCornersSelf ℝ (E × F)
  let IM := modelWithCornersSelf ℝ (E × (Fin (k + 1) → F))
  let n : WithTop ℕ∞ := (⊤ : ℕ∞)
  have hwritten (a : A) {x : A} (hx : x ∈ (hs a).domChart.source) :
      (hs a).codChart (s x) = ((hs a).equiv ((hs a).domChart x)).1 := by
    have hx' : x ∈ ((hs a).domChart.extend ID).source := by simpa [ID] using hx
    have hy : ((hs a).domChart.extend ID) x ∈ ((hs a).domChart.extend ID).target :=
      ((hs a).domChart.extend ID).mapsTo hx'
    have h := (hs a).writtenInCharts hy
    rw [Function.comp_apply, Function.comp_apply, ((hs a).domChart.extend ID).left_inv hx'] at h
    simpa [ID, IE] using h
  let aligned (a : A) (ψ₀ : OpenPartialHomeomorph B E) : OpenPartialHomeomorph A (E × F) :=
    ((hs a).domChart.trans (hs a).equiv.toHomeomorph.toOpenPartialHomeomorph).trans
      (((hs a).codChart.symm.trans ψ₀).prod (OpenPartialHomeomorph.refl F))
  have h_mem_aligned (a : A) (ψ₀ : OpenPartialHomeomorph B E) (ha₀ : s a ∈ ψ₀.source) :
      a ∈ (aligned a ψ₀).source := by
    have hdom : a ∈ (hs a).domChart.source := (hs a).mem_domChart_source
    have hcod : s a ∈ (hs a).codChart.source := (hs a).mem_codChart_source
    have hw : ((hs a).equiv ((hs a).domChart a)).1 = (hs a).codChart (s a) := (hwritten a hdom).symm
    simp only [aligned, ContinuousLinearEquiv.coe_toHomeomorph, mfld_simps]
    refine ⟨hdom, ?_, ?_⟩
    · rw [hw]
      exact (hs a).codChart.mapsTo hcod
    · rw [hw, (hs a).codChart.left_inv hcod]
      exact ha₀
  have h_aligned_fst (a : A) (ψ₀ : OpenPartialHomeomorph B E) {x : A}
      (hx : x ∈ (aligned a ψ₀).source) :
      s x ∈ ψ₀.source ∧ (aligned a ψ₀ x).1 = ψ₀ (s x) := by
    have hx' := hx
    simp only [aligned, ContinuousLinearEquiv.coe_toHomeomorph, mfld_simps] at hx'
    rcases hx' with ⟨hdom, _, hψ₀x⟩
    have hcod : s x ∈ (hs a).codChart.source := (hs a).source_subset_preimage_source hdom
    have hw : ((hs a).equiv ((hs a).domChart x)).1 = (hs a).codChart (s x) := (hwritten a hdom).symm
    rw [hw, (hs a).codChart.left_inv hcod] at hψ₀x
    refine ⟨hψ₀x, ?_⟩
    simp only [aligned, ContinuousLinearEquiv.coe_toHomeomorph, mfld_simps]
    rw [hw, (hs a).codChart.left_inv hcod]
  have h_aligned_symm_fst (a : A) (ψ₀ : OpenPartialHomeomorph B E) {p : E × F}
      (hp : p ∈ (aligned a ψ₀).target) :
      s ((aligned a ψ₀).symm p) ∈ ψ₀.source ∧ ψ₀ (s ((aligned a ψ₀).symm p)) = p.1 := by
    have hx : (aligned a ψ₀).symm p ∈ (aligned a ψ₀).source := (aligned a ψ₀).map_target hp
    obtain ⟨hsx, hfst⟩ := h_aligned_fst a ψ₀ hx
    rw [(aligned a ψ₀).right_inv hp] at hfst
    exact ⟨hsx, hfst.symm⟩
  have h_aligned_smooth (a : A) (ψ₀ : OpenPartialHomeomorph B E)
      (hψ₀ : ψ₀ ∈ IsManifold.maximalAtlas IE n B) :
      ContMDiffOn ID IEF n (aligned a ψ₀) (aligned a ψ₀).source := by
    let φ := (hs a).domChart
    let ψ := (hs a).codChart
    let e := (hs a).equiv
    let τ := ψ.symm.trans ψ₀
    have hτ : τ ∈ contDiffGroupoid n IE :=
      IsManifold.compatible_of_mem_maximalAtlas (hs a).codChart_mem_maximalAtlas hψ₀
    have hτ_smooth : ContMDiffOn IE IE n τ τ.source := contMDiffOn_of_mem_contDiffGroupoid hτ
    have hφ_smooth : ContMDiffOn ID ID n φ φ.source :=
      contMDiffOn_of_mem_maximalAtlas (hs a).domChart_mem_maximalAtlas
    have heφ : ContMDiffOn ID IEF n (fun x => e (φ x)) (aligned a ψ₀).source :=
      e.toContinuousLinearMap.contMDiff.comp_contMDiffOn
        (hφ_smooth.mono fun x hx => by
          simp only [aligned, mfld_simps] at hx
          exact hx.1)
    have h1 : ContMDiffOn ID IE n (fun x => τ (e (φ x)).1) (aligned a ψ₀).source :=
      hτ_smooth.comp ((ContinuousLinearMap.fst ℝ E F).contMDiff.comp_contMDiffOn heφ) fun x hx => by
        simp only [aligned, τ, ψ, ContinuousLinearEquiv.coe_toHomeomorph, mfld_simps] at hx ⊢
        exact ⟨hx.2.1, hx.2.2⟩
    have h2 : ContMDiffOn ID (modelWithCornersSelf ℝ F) n (fun x => (e (φ x)).2)
        (aligned a ψ₀).source :=
      (ContinuousLinearMap.snd ℝ E F).contMDiff.comp_contMDiffOn heφ
    exact (h1.prodMk_space h2).congr fun x _ => rfl
  have h_aligned_symm_smooth (a : A) (ψ₀ : OpenPartialHomeomorph B E)
      (hψ₀ : ψ₀ ∈ IsManifold.maximalAtlas IE n B) :
      ContMDiffOn IEF ID n (aligned a ψ₀).symm (aligned a ψ₀).target := by
    let φ := (hs a).domChart
    let ψ := (hs a).codChart
    let e := (hs a).equiv
    let τ := ψ.symm.trans ψ₀
    have hτ_symm : τ.symm ∈ contDiffGroupoid n IE :=
      StructureGroupoid.symm _
        (IsManifold.compatible_of_mem_maximalAtlas (hs a).codChart_mem_maximalAtlas hψ₀)
    have hτ_symm_diff : ContDiffOn ℝ n τ.symm τ.target :=
      (contMDiffOn_of_mem_contDiffGroupoid hτ_symm).contDiffOn
    have hφ_symm : ContMDiffOn ID ID n φ.symm φ.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (hs a).domChart_mem_maximalAtlas
    have h1 : ContDiffOn ℝ n (fun p : E × F => τ.symm p.1) (aligned a ψ₀).target :=
      hτ_symm_diff.comp contDiff_fst.contDiffOn fun p hp => by
        simp only [aligned, τ, ψ, mfld_simps] at hp ⊢
        exact ⟨hp.1.1, hp.1.2⟩
    have h2 : ContMDiffOn IEF ID n (fun p : E × F => e.symm (τ.symm p.1, p.2))
        (aligned a ψ₀).target :=
      (e.symm.toContinuousLinearMap.contDiff.comp_contDiffOn
        (h1.prodMk contDiff_snd.contDiffOn)).contMDiffOn
    exact (hφ_symm.comp h2 fun p hp => by
      simp only [aligned, τ, ψ, mfld_simps] at hp ⊢
      exact hp.2).congr fun p _ => rfl
  let X := {g : Fin (k + 1) → A | ∀ i, s (g i) = s (g 0)}
  let ψbase (g₀ : X) : OpenPartialHomeomorph B E := chartAt E (s (g₀.1 0))
  let Φ (g₀ : X) (i : Fin (k + 1)) : OpenPartialHomeomorph A (E × F) :=
    aligned (g₀.1 i) (ψbase g₀)
  let tgt (g₀ : X) : Set (E × (Fin (k + 1) → F)) :=
    {p | ∀ i : Fin (k + 1), (p.1, p.2 i) ∈ (Φ g₀ i).target}
  have htgt_mem (g₀ : X) {p : E × (Fin (k + 1) → F)} (hp : p ∈ tgt g₀) :
      ∀ i, s ((Φ g₀ i).symm (p.1, p.2 i)) = s ((Φ g₀ 0).symm (p.1, p.2 0)) := by
    intro i
    obtain ⟨hsi, hi⟩ := h_aligned_symm_fst (g₀.1 i) (ψbase g₀) (hp i)
    obtain ⟨hs0, h0⟩ := h_aligned_symm_fst (g₀.1 0) (ψbase g₀) (hp 0)
    exact (ψbase g₀).injOn hsi hs0 (hi.trans h0.symm)
  have hpair (g₀ g : X) (hg : ∀ i, g.1 i ∈ (Φ g₀ i).source) (i : Fin (k + 1)) :
      ((Φ g₀ 0 (g.1 0)).1, (Φ g₀ i (g.1 i)).2) = Φ g₀ i (g.1 i) := by
    rw [(h_aligned_fst (g₀.1 0) (ψbase g₀) (hg 0)).2, ← g.2 i,
      ← (h_aligned_fst (g₀.1 i) (ψbase g₀) (hg i)).2, Prod.mk.eta]
  let χ (g₀ : X) : OpenPartialHomeomorph X (E × (Fin (k + 1) → F)) :=
    { toFun := fun g => ((Φ g₀ 0 (g.1 0)).1, fun i => (Φ g₀ i (g.1 i)).2)
      invFun := fun p =>
        if hp : p ∈ tgt g₀ then ⟨fun i => (Φ g₀ i).symm (p.1, p.2 i), htgt_mem g₀ hp⟩ else g₀
      source := {g : X | ∀ i : Fin (k + 1), g.1 i ∈ (Φ g₀ i).source}
      target := tgt g₀
      map_source' := fun g hg i => by
        dsimp only
        rw [hpair g₀ g hg i]
        exact (Φ g₀ i).mapsTo (hg i)
      map_target' := by
        intro p hp
        rw [dif_pos hp]
        intro i
        exact (Φ g₀ i).map_target (hp i)
      left_inv' := by
        intro g hg
        have hmem : ((Φ g₀ 0 (g.1 0)).1, fun i => (Φ g₀ i (g.1 i)).2) ∈ tgt g₀ := fun i => by
          dsimp only
          rw [hpair g₀ g hg i]
          exact (Φ g₀ i).mapsTo (hg i)
        dsimp only
        rw [dif_pos hmem]
        apply Subtype.ext
        funext i
        dsimp only
        rw [hpair g₀ g hg i]
        exact (Φ g₀ i).left_inv (hg i)
      right_inv' := by
        intro p hp
        rw [dif_pos hp]
        apply Prod.ext
        · dsimp only
          rw [(Φ g₀ 0).right_inv (hp 0)]
        · funext i
          dsimp only
          rw [(Φ g₀ i).right_inv (hp i)]
      open_source := by
        have hset : {g : X | ∀ i : Fin (k + 1), g.1 i ∈ (Φ g₀ i).source} =
            ⋂ i : Fin (k + 1), (fun g : X => g.1 i) ⁻¹' (Φ g₀ i).source := by
          ext g
          simp
        rw [hset]
        exact isOpen_iInter_of_finite fun i =>
          (Φ g₀ i).open_source.preimage ((continuous_apply i).comp continuous_subtype_val)
      open_target := by
        have hset : tgt g₀ =
            ⋂ i : Fin (k + 1),
              (fun p : E × (Fin (k + 1) → F) => (p.1, p.2 i)) ⁻¹' (Φ g₀ i).target := by
          ext p
          simp [tgt]
        rw [hset]
        exact isOpen_iInter_of_finite fun i =>
          (Φ g₀ i).open_target.preimage
            (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
      continuousOn_toFun := by
        have hc : ∀ i : Fin (k + 1),
            ContinuousOn (fun g : X => Φ g₀ i (g.1 i))
              {g : X | ∀ i : Fin (k + 1), g.1 i ∈ (Φ g₀ i).source} := fun i =>
          (Φ g₀ i).continuousOn.comp
            ((continuous_apply i).comp continuous_subtype_val).continuousOn
            fun g hg => hg i
        exact (continuous_fst.comp_continuousOn (hc 0)).prodMk
          (continuousOn_pi.mpr fun i => continuous_snd.comp_continuousOn (hc i))
      continuousOn_invFun := by
        have hraw : ContinuousOn
            (fun p : E × (Fin (k + 1) → F) => fun i : Fin (k + 1) => (Φ g₀ i).symm (p.1, p.2 i))
            (tgt g₀) :=
          continuousOn_pi.mpr fun i =>
            (Φ g₀ i).continuousOn_symm.comp
              (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)).continuousOn
              fun p hp => hp i
        rw [continuousOn_iff_continuous_domRestrict] at hraw ⊢
        have heq : (tgt g₀).domRestrict
            (fun p => if hp : p ∈ tgt g₀ then
              (⟨fun i => (Φ g₀ i).symm (p.1, p.2 i), htgt_mem g₀ hp⟩ : X) else g₀) =
            fun q : tgt g₀ => ⟨(tgt g₀).domRestrict
              (fun p i => (Φ g₀ i).symm (p.1, p.2 i)) q, htgt_mem g₀ q.2⟩ := by
          funext q
          exact dif_pos q.2
        rw [heq]
        exact hraw.subtype_mk _ }
  let cs : ChartedSpace (E × (Fin (k + 1) → F)) X :=
    { atlas := Set.range χ
      chartAt := χ
      mem_chart_source := fun g₀ i => by
        apply h_mem_aligned
        rw [g₀.2 i]
        exact mem_chart_source E (s (g₀.1 0))
      chart_mem_atlas := fun g₀ => ⟨g₀, rfl⟩ }
  refine ⟨cs, @isManifold_of_contDiffOn ℝ _ (E × (Fin (k + 1) → F)) _ _
    (E × (Fin (k + 1) → F)) _ IM n X _ cs ?_⟩
  intro e e' he he'
  rcases he with ⟨g₀, rfl⟩
  rcases he' with ⟨g₁, rfl⟩
  let S := ((χ g₀).symm.trans (χ g₁)).source
  suffices hS : ContDiffOn ℝ n ((χ g₀).symm.trans (χ g₁)) S by
    simpa [IM, S] using hS
  have hψ₀ : ψbase g₀ ∈ IsManifold.maximalAtlas IE n B :=
    IsManifold.chart_mem_maximalAtlas (s (g₀.1 0))
  have hψ₁ : ψbase g₁ ∈ IsManifold.maximalAtlas IE n B :=
    IsManifold.chart_mem_maximalAtlas (s (g₁.1 0))
  let q (i : Fin (k + 1)) (p : E × (Fin (k + 1) → F)) : E × F := (p.1, p.2 i)
  have hq (i : Fin (k + 1)) : ContMDiff IM IEF n (q i) :=
    (contDiff_fst.prodMk
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => F) i).contDiff.comp
        contDiff_snd)).contMDiff
  have hh (i : Fin (k + 1)) :
      ContDiffOn ℝ n (fun p => Φ g₁ i ((Φ g₀ i).symm (q i p))) S := by
    have h1 : ContMDiffOn IM ID n (fun p => (Φ g₀ i).symm (q i p)) S :=
      (h_aligned_symm_smooth (g₀.1 i) (ψbase g₀) hψ₀).comp (hq i).contMDiffOn fun p hp => hp.1 i
    have h2 : ContMDiffOn IM IEF n (fun p => Φ g₁ i ((Φ g₀ i).symm (q i p))) S :=
      (h_aligned_smooth (g₁.1 i) (ψbase g₁) hψ₁).comp h1 fun p hp => by
        have hmem : (χ g₀).symm p ∈ (χ g₁).source := hp.2
        have hmem_i : ((χ g₀).symm p).1 i ∈ (Φ g₁ i).source := hmem i
        have hp1 : p ∈ tgt g₀ := hp.1
        have hsymm : (χ g₀).symm p = ⟨fun j => (Φ g₀ j).symm (p.1, p.2 j), htgt_mem g₀ hp1⟩ :=
          dif_pos hp1
        rw [hsymm] at hmem_i
        exact hmem_i
    exact h2.contDiffOn
  refine ((contDiff_fst.comp_contDiffOn (hh 0)).prodMk
    (contDiffOn_pi.mpr fun i => contDiff_snd.comp_contDiffOn (hh i))).congr ?_
  intro p hp
  have hp1 : p ∈ tgt g₀ := hp.1
  have hsymm : (χ g₀).symm p = ⟨fun j => (Φ g₀ j).symm (p.1, p.2 j), htgt_mem g₀ hp1⟩ :=
    dif_pos hp1
  change (χ g₁) ((χ g₀).symm p) = _
  rw [hsymm]
  rfl
