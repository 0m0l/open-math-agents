import OMAStatements.S_mo_229334

open OMA.S_mo_229334 MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise

namespace OMA.P_mo_229334

private lemma measurable_indicator_of_continuousOn {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] [Zero β] {s : Set α} (hs : IsOpen s) {f : α → β} (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  refine measurable_of_isOpen fun U hU => ?_
  by_cases h0 : (0 : β) ∈ U
  · have hpre : s.indicator f ⁻¹' U = (s ∩ f ⁻¹' U) ∪ sᶜ := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx, h0]
    rw [hpre]
    exact (hf.isOpen_inter_preimage hs hU).measurableSet.union hs.measurableSet.compl
  · have hpre : s.indicator f ⁻¹' U = s ∩ f ⁻¹' U := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx, h0]
    rw [hpre]
    exact (hf.isOpen_inter_preimage hs hU).measurableSet

private lemma exists_partition {Γ X : Type} [Group Γ] [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    [ProperlyDiscontinuousSMul Γ X]
    (hcov : ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : Γ, g • x ∈ K) :
    ∃ ψ : X → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
      ∀ x, ∑' g : Γ, ENNReal.ofReal (ψ (g • x)) = 1 := by
  obtain ⟨K, hK, hKcov⟩ := hcov
  obtain ⟨φ, hφ1, -, hφcs, hφIcc⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x => (hφIcc x).1
  have hφ_supp : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport hx
  have hfin : ∀ U : Set X, IsCompact U →
      {g : Γ | ((fun y => g • y) '' U ∩ tsupport φ).Nonempty}.Finite := fun U hU =>
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hU hφcs.isCompact
  let Φ : X → ℝ := fun x => ∑' g : Γ, φ (g • x)
  have hΦ_eq : ∀ (U : Set X) (hU : IsCompact U) (x : X), x ∈ U →
      Φ x = ∑ g ∈ (hfin U hU).toFinset, φ (g • x) := by
    intro U hU x hx
    refine tsum_eq_sum fun g hg => ?_
    apply hφ_supp
    intro hmem
    apply hg
    rw [Set.Finite.mem_toFinset]
    exact ⟨g • x, ⟨x, hx, rfl⟩, hmem⟩
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨U, hUc, hUmem⟩ := exists_compact_mem_nhds x
    have hsum_cont : Continuous (fun y => ∑ g ∈ (hfin U hUc).toFinset, φ (g • y)) :=
      continuous_finset_sum _ fun g _ => φ.continuous.comp (continuous_const_smul g)
    refine hsum_cont.continuousAt.congr ?_
    exact Filter.eventually_of_mem hUmem fun y hy => (hΦ_eq U hUc y hy).symm
  have hΦ_pos : ∀ x, 0 < Φ x := by
    intro x
    obtain ⟨g₀, hg₀⟩ := hKcov x
    have hsum := hΦ_eq {x} isCompact_singleton x (mem_singleton x)
    rw [hsum]
    have hg₀_mem : g₀ ∈ (hfin {x} isCompact_singleton).toFinset := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨g₀ • x, ⟨x, mem_singleton x, rfl⟩, subset_tsupport φ ?_⟩
      simp [hφ1 hg₀]
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = φ (g₀ • x) := (hφ1 hg₀).symm
      _ ≤ ∑ g ∈ (hfin {x} isCompact_singleton).toFinset, φ (g • x) :=
        Finset.single_le_sum (fun g _ => hφ_nn (g • x)) hg₀_mem
  have hφ_le_Φ : ∀ x, φ x ≤ Φ x := by
    intro x
    rw [hΦ_eq {x} isCompact_singleton x (mem_singleton x)]
    by_cases hx : x ∈ tsupport φ
    · have h1_mem : (1 : Γ) ∈ (hfin {x} isCompact_singleton).toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨x, ⟨x, mem_singleton x, one_smul Γ x⟩, hx⟩
      simpa [one_smul] using
        Finset.single_le_sum (fun g _ => hφ_nn (g • x)) h1_mem
    · rw [hφ_supp x hx]
      exact Finset.sum_nonneg fun g _ => hφ_nn (g • x)
  have hΦ_inv : ∀ (g : Γ) (x : X), Φ (g • x) = Φ x := by
    intro g x
    change ∑' h : Γ, φ (h • (g • x)) = ∑' h : Γ, φ (h • x)
    have : (fun h : Γ => φ (h • (g • x))) = fun h => φ ((Equiv.mulRight g h) • x) := by
      ext h
      simp [mul_smul]
    rw [this]
    exact (Equiv.mulRight g).tsum_eq (fun h => φ (h • x))
  let ψ : X → ℝ := fun x => φ x / Φ x
  refine ⟨ψ, φ.continuous.div hΦ_cont (fun x => (hΦ_pos x).ne'), ?_, ?_, ?_, ?_⟩
  · exact hφcs.mono (fun x hx => by
      simp only [ψ, Function.mem_support, div_ne_zero_iff] at hx ⊢
      exact hx.1)
  · intro x
    exact div_nonneg (hφ_nn x) (hΦ_pos x).le
  · intro x
    exact (div_le_one (hΦ_pos x)).mpr (hφ_le_Φ x)
  · intro x
    let S := (hfin {x} isCompact_singleton).toFinset
    have hzero : ∀ g : Γ, g ∉ S → ENNReal.ofReal (ψ (g • x)) = 0 := by
      intro g hg
      have : φ (g • x) = 0 := by
        apply hφ_supp
        intro hmem
        apply hg
        rw [Set.Finite.mem_toFinset]
        exact ⟨g • x, ⟨x, mem_singleton x, rfl⟩, hmem⟩
      simp [ψ, this]
    rw [tsum_eq_sum hzero]
    have hsum_eq : ∑ g ∈ S, ENNReal.ofReal (ψ (g • x)) =
        ENNReal.ofReal (∑ g ∈ S, ψ (g • x)) :=
      (ENNReal.ofReal_sum_of_nonneg fun g _ => div_nonneg (hφ_nn _) (hΦ_pos _).le).symm
    rw [hsum_eq]
    have hreal : ∑ g ∈ S, ψ (g • x) = 1 := by
      have : ∀ g ∈ S, ψ (g • x) = φ (g • x) / Φ x := fun g _ => by
        simp [ψ, hΦ_inv g x]
      rw [Finset.sum_congr rfl this, ← Finset.sum_div, ← hΦ_eq {x} isCompact_singleton x (mem_singleton x)]
      exact div_self (hΦ_pos x).ne'
    simp [hreal]

end OMA.P_mo_229334

open OMA.P_mo_229334

theorem OMA.solution : type_of% @OMA.S_mo_229334.main := by
  intro Γ X G A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P L _ _ hL μ _ hμ
  by_cases hA : Nonempty A
  · obtain ⟨a₀⟩ := hA
    obtain ⟨ψ, hψ_cont, hψ_cs, hψ_nn, hψ_le1, hψ_sum⟩ := exists_partition P.cocompact
    let K' : Set X := tsupport ψ
    have hK' : IsCompact K' := hψ_cs.isCompact
    obtain ⟨B, hB_comp, hB_sub, hB_off⟩ := P.incidence K' hK'
    let K₁ : Set G := Prod.fst '' B
    let K₂ : Set G := Prod.snd '' B
    have hK₁ : IsCompact K₁ := hB_comp.image continuous_fst
    have hK₂ : IsCompact K₂ := hB_comp.image continuous_snd
    let w : G × G → ℝ := P.C.indicator (fun p => ψ (P.meet p))
    let w_enn : G × G → ℝ≥0∞ := fun p => ENNReal.ofReal (w p)
    have hw_contOn : ContinuousOn (fun p => ψ (P.meet p)) P.C := hψ_cont.comp_continuousOn P.cont
    have hw_meas : Measurable w := measurable_indicator_of_continuousOn P.opened hw_contOn
    have hw_enn_meas : Measurable w_enn := ENNReal.measurable_ofReal.comp hw_meas
    have hw_nn : ∀ p, 0 ≤ w p := fun p => indicator_nonneg (fun q _ => hψ_nn _) p
    have hw_le1 : ∀ p, w p ≤ 1 := fun p => by
      by_cases hp : p ∈ P.C
      · simpa [w, hp] using hψ_le1 (P.meet p)
      · simp [w, hp]
    have hw_supp_B : ∀ p, p ∉ B → w p = 0 := by
      intro p hp
      by_cases hpC : p ∈ P.C
      · simp only [w, indicator_of_mem hpC]
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        exact hp (hB_sub p hpC hmem)
      · simp [w, hpC]
    have hw_supp_K₁ : ∀ x y, x ∉ K₁ → w (x, y) = 0 := fun x y hx =>
      hw_supp_B (x, y) fun h => hx ⟨(x, y), h, rfl⟩
    have hw_supp_K₂ : ∀ x y, y ∉ K₂ → w (x, y) = 0 := fun x y hy =>
      hw_supp_B (x, y) fun h => hy ⟨(x, y), h, rfl⟩
    have hw_enn_le : ∀ p, w_enn p ≤ K₁.indicator 1 p.1 * K₂.indicator 1 p.2 := by
      intro ⟨x, y⟩
      by_cases hx : x ∈ K₁
      · by_cases hy : y ∈ K₂
        · simp only [indicator_of_mem hx, indicator_of_mem hy, Pi.one_apply, mul_one, w_enn]
          calc ENNReal.ofReal (w (x, y)) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (hw_le1 _)
            _ = 1 := ENNReal.ofReal_one
        · simp [w_enn, hw_supp_K₂ x y hy]
      · simp [w_enn, hw_supp_K₁ x y hx]
    let f : G → ℝ := fun y => ∫ x, w (x, y) ∂L
    have hf_cont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro y
      have hdom_int : Integrable (K₁.indicator (fun _ => (1 : ℝ))) L :=
        (integrableOn_const hK₁.measure_lt_top.ne).integrable_indicator hK₁.isClosed.measurableSet
      refine tendsto_integral_filter_of_dominated_convergence (K₁.indicator (fun _ => (1 : ℝ)))
        ?_ ?_ hdom_int ?_
      · exact Eventually.of_forall fun y' =>
          (hw_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      · refine Eventually.of_forall fun y' => Eventually.of_forall fun x => ?_
        rw [Real.norm_of_nonneg (hw_nn (x, y'))]
        by_cases hx : x ∈ K₁
        · simpa [hx] using hw_le1 (x, y')
        · simp [hx, hw_supp_K₁ x y' hx]
      · have hne : ∀ᵐ x ∂L, x ≠ y := by
          rw [ae_iff]
          simpa using measure_singleton (μ := L) y
        filter_upwards [hne] with x hx
        by_cases hC : (x, y) ∈ P.C
        · have hmem : P.C ∈ 𝓝 (x, y) := P.opened.mem_nhds hC
          have hpair : Tendsto (fun y' => (x, y')) (𝓝 y) (𝓝 (x, y)) :=
            tendsto_const_nhds.prodMk_nhds tendsto_id
          have hev : ∀ᶠ y' in 𝓝 y, (x, y') ∈ P.C := hpair.eventually hmem
          have ht : Tendsto (fun y' => ψ (P.meet (x, y'))) (𝓝 y) (𝓝 (ψ (P.meet (x, y)))) :=
            ((hw_contOn.continuousAt hmem).tendsto).comp hpair
          have ht' : Tendsto (fun y' => w (x, y')) (𝓝 y) (𝓝 (ψ (P.meet (x, y)))) :=
            ht.congr' (hev.mono fun y' hy' => by simp [w, hy'])
          simpa [w, hC] using ht'
        · have hnotB : (x, y) ∉ B := fun hB => hC (hB_off (x, y) hB hx)
          have hmem : Bᶜ ∈ 𝓝 (x, y) := hB_comp.isClosed.isOpen_compl.mem_nhds hnotB
          have hpair : Tendsto (fun y' => (x, y')) (𝓝 y) (𝓝 (x, y)) :=
            tendsto_const_nhds.prodMk_nhds tendsto_id
          have hev : ∀ᶠ y' in 𝓝 y, (x, y') ∉ B := hpair.eventually hmem
          have ht : Tendsto (fun y' => w (x, y')) (𝓝 y) (𝓝 0) :=
            tendsto_const_nhds.congr' (hev.mono fun y' hy' => (hw_supp_B (x, y') hy').symm)
          simpa [w, hC] using ht
    have hf_cs : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact hK₂ fun y hy => ?_
      by_contra hyK
      apply hy
      simp [f, hw_supp_K₂ _ y hyK]
    let F : CompactlySupportedContinuousMap G ℝ := ⟨⟨f, hf_cont⟩, hf_cs⟩
    have hf_eq_toReal : ∀ y, f y = (∫⁻ x, w_enn (x, y) ∂L).toReal := fun y =>
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hw_nn (x, y))
        (hw_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have hf_enn_meas : Measurable (fun y => ∫⁻ x, w_enn (x, y) ∂L) :=
      hw_enn_meas.lintegral_prod_left'
    have hf_enn_le : ∀ y, ∫⁻ x, w_enn (x, y) ∂L ≤ K₂.indicator (fun _ => L K₁) y := by
      intro y
      by_cases hy : y ∈ K₂
      · simp only [indicator_of_mem hy]
        calc ∫⁻ x, w_enn (x, y) ∂L
            ≤ ∫⁻ x, K₁.indicator 1 x ∂L := lintegral_mono fun x => by
              simpa [hy] using hw_enn_le (x, y)
          _ = L K₁ := lintegral_indicator_one hK₁.isClosed.measurableSet
      · simp [hy, w_enn, hw_supp_K₂ _ y hy]
    have hsmul_meas : ∀ g : Γ, Measurable (fun p : G × G => g • p) := fun g =>
      (hL g).measurable.prodMap (hμ a₀ g).measurable
    let smulEquiv : Γ → G × G ≃ᵐ G × G := fun g =>
      { toFun := fun p => g • p
        invFun := fun p => g⁻¹ • p
        left_inv := fun p => inv_smul_smul g p
        right_inv := fun p => smul_inv_smul g p
        measurable_toFun := hsmul_meas g
        measurable_invFun := hsmul_meas g⁻¹ }
    have hsmul_D_meas : ∀ g : Γ, MeasurableSet (g • P.D) := by
      intro g
      have : g • P.D = (fun p : G × G => g⁻¹ • p) ⁻¹' P.D := by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          simpa [inv_smul_smul] using hq
        · intro hp
          exact ⟨g⁻¹ • p, hp, smul_inv_smul g p⟩
      rw [this]
      exact (hsmul_meas g⁻¹) P.measurable
    have hdisj : Pairwise (Function.onFun Disjoint fun g : Γ => g • P.D) := by
      intro g₁ g₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro p ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hp⟩
      have hpC : g₁ • q₁ ∈ P.C := (P.stable g₁ q₁).mpr (P.sub hq₁)
      obtain ⟨_, _, huniq⟩ := P.tile (g₁ • q₁) hpC
      have h1 : g₁⁻¹ • (g₁ • q₁) ∈ P.D := by simpa [inv_smul_smul] using hq₁
      have h2 : g₂⁻¹ • (g₁ • q₁) ∈ P.D := by
        dsimp only at hp
        rw [← hp]
        simpa [inv_smul_smul] using hq₂
      have heq : g₁⁻¹ = g₂⁻¹ := (huniq g₁⁻¹ h1).trans (huniq g₂⁻¹ h2).symm
      exact hne (inv_injective heq)
    have hunion : ⋃ g : Γ, g • P.D = P.C := by
      ext p
      constructor
      · rintro ⟨_, ⟨g, rfl⟩, q, hq, rfl⟩
        exact (P.stable g q).mpr (P.sub hq)
      · intro hpC
        obtain ⟨g, hg, -⟩ := P.tile p hpC
        exact mem_iUnion.mpr ⟨g⁻¹, g • p, hg, inv_smul_smul g p⟩
    have hkey : ∀ a : A, (L.prod (μ a)).real P.D = ∫ y, F y ∂μ a := by
      intro a
      let ν : Measure (G × G) := L.prod (μ a)
      have hmp : ∀ g : Γ, MeasurePreserving (smulEquiv g) ν ν := fun g =>
        (hL g).prod (hμ a g)
      have hmass : ν P.D = ∫⁻ y, (∫⁻ x, w_enn (x, y) ∂L) ∂μ a := by
        calc ν P.D
            = ∫⁻ _ in P.D, (1 : ℝ≥0∞) ∂ν := (setLIntegral_one P.D).symm
          _ = ∫⁻ p in P.D, (∑' g : Γ, w_enn (g • p)) ∂ν := by
              refine setLIntegral_congr_fun P.measurable fun p hp => ?_
              have hpC : p ∈ P.C := P.sub hp
              have hterms : ∀ g : Γ, w_enn (g • p) = ENNReal.ofReal (ψ (g • P.meet p)) := fun g => by
                have hgpC : g • p ∈ P.C := (P.stable g p).mpr hpC
                simp [w_enn, w, hgpC, P.equiv g p hpC]
              simp_rw [hterms]
              exact (hψ_sum (P.meet p)).symm
          _ = ∑' g : Γ, ∫⁻ p in P.D, w_enn (g • p) ∂ν :=
              lintegral_tsum fun g => (hw_enn_meas.comp (hsmul_meas g)).aemeasurable
          _ = ∑' g : Γ, ∫⁻ q in g • P.D, w_enn q ∂ν := by
              congr 1; ext g
              have hpre : (smulEquiv g) ⁻¹' (g • P.D) = P.D := by
                ext p
                constructor
                · rintro ⟨q, hq, h⟩
                  have : q = p := (smulEquiv g).injective h
                  exact this ▸ hq
                · intro hp
                  exact ⟨p, hp, rfl⟩
              have h := (hmp g).setLIntegral_comp_preimage_emb
                (smulEquiv g).measurableEmbedding w_enn (g • P.D)
              rw [hpre] at h
              exact h
          _ = ∫⁻ q in ⋃ g : Γ, g • P.D, w_enn q ∂ν :=
              (lintegral_iUnion hsmul_D_meas hdisj w_enn).symm
          _ = ∫⁻ q in P.C, w_enn q ∂ν := by rw [hunion]
          _ = ∫⁻ q, w_enn q ∂ν := by
              rw [← lintegral_indicator P.opened.measurableSet]
              exact lintegral_congr fun q => by by_cases hq : q ∈ P.C <;> simp [hq, w_enn, w]
          _ = ∫⁻ y, (∫⁻ x, w_enn (x, y) ∂L) ∂μ a := lintegral_prod_symm' w_enn hw_enn_meas
      have hfin_int : ∫⁻ y, (∫⁻ x, w_enn (x, y) ∂L) ∂μ a ≠ ∞ := by
        have hle : ∫⁻ y, (∫⁻ x, w_enn (x, y) ∂L) ∂μ a ≤ L K₁ * μ a K₂ := by
          calc ∫⁻ y, (∫⁻ x, w_enn (x, y) ∂L) ∂μ a
              ≤ ∫⁻ y, K₂.indicator (fun _ => L K₁) y ∂μ a := lintegral_mono hf_enn_le
            _ = L K₁ * μ a K₂ := by
                rw [lintegral_indicator hK₂.isClosed.measurableSet, setLIntegral_const]
        exact (hle.trans_lt (ENNReal.mul_lt_top hK₁.measure_lt_top hK₂.measure_lt_top)).ne
      have hf_nn : ∀ y, 0 ≤ F y := fun y => by
        change 0 ≤ f y
        rw [hf_eq_toReal y]
        exact ENNReal.toReal_nonneg
      have htoReal : (∫⁻ y, (∫⁻ x, w_enn (x, y) ∂L) ∂μ a).toReal = ∫ y, F y ∂μ a := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn)
          F.continuous.aestronglyMeasurable]
        congr 1
        refine lintegral_congr fun y => ?_
        change (∫⁻ x, w_enn (x, y) ∂L) = ENNReal.ofReal (f y)
        rw [hf_eq_toReal y]
        have hy_lt : ∫⁻ x, w_enn (x, y) ∂L < ∞ := by
          refine (hf_enn_le y).trans_lt ?_
          by_cases hy : y ∈ K₂
          · simpa [hy] using hK₁.measure_lt_top
          · simp [hy]
        exact (ENNReal.ofReal_toReal hy_lt.ne).symm
      rw [Measure.real, hmass, htoReal]
    have heq : (fun a => (L.prod (μ a)).real P.D) =
        (fun H => H F) ∘ (fun a (g : CompactlySupportedContinuousMap G ℝ) => ∫ x, g x ∂μ a) := by
      ext a
      exact hkey a
    rw [heq]
    letI : UniformSpace A := Bonahon.weakStar μ
    exact (Pi.uniformContinuous_proj (fun _ : CompactlySupportedContinuousMap G ℝ => ℝ) F).comp
      (uniformContinuous_comap (f := fun a (g : CompactlySupportedContinuousMap G ℝ) => ∫ x, g x ∂μ a))
  · rw [not_nonempty_iff] at hA
    intro s _
    rw [Filter.mem_map]
    convert Filter.univ_mem using 1
    ext p
    exact isEmptyElim p.1
