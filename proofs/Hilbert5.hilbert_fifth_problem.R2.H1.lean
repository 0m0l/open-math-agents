import OMAReductions.R_Hilbert5_hilbert_fifth_problem_R2

/-!
Step `Hilbert5.hilbert_fifth_problem.R2.H1`: Brouwer (1909) classification of connected
Hausdorff 1-dimensional locally Euclidean topological groups as `Multiplicative ℝ` or `Circle`.
Credit: @walterreade
-/

namespace OMA.P_Hilbert5_R2_H1

open Set Topology Filter TopologicalSpace
open scoped Classical

noncomputable section

-- ============================================================================
-- Section 1: Real-valued Open Chart Around 1 and Small Symmetric Intervals
-- ============================================================================

lemma exists_real_chart_one (H : Type) [Group H] [TopologicalSpace H]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) H] :
    ∃ (e : OpenPartialHomeomorph H ℝ) (R : ℝ),
      0 < R ∧ (1 : H) ∈ e.source ∧ e 1 = 0 ∧ Set.Ioo (-R) R ⊆ e.target := by
  let c0 : OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin 1)) :=
    chartAt (EuclideanSpace ℝ (Fin 1)) (1 : H)
  let toR : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  let shift : ℝ ≃ₜ ℝ := Homeomorph.subRight (toR (c0 1))
  let e : OpenPartialHomeomorph H ℝ := c0.transHomeomorph (toR.toHomeomorph.trans shift)
  have h1_src : (1 : H) ∈ e.source := by
    change (1 : H) ∈ c0.source
    exact mem_chart_source (EuclideanSpace ℝ (Fin 1)) (1 : H)
  have he1 : e 1 = 0 := by
    change toR (c0 1) - toR (c0 1) = 0
    exact sub_self _
  have h0_tgt : (0 : ℝ) ∈ e.target := he1 ▸ e.map_source h1_src
  obtain ⟨R, hR_pos, hball⟩ := Metric.isOpen_iff.mp e.open_target 0 h0_tgt
  refine ⟨e, R, hR_pos, h1_src, he1, ?_⟩
  intro t ht
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ht

lemma symm_image_Ioo_eq_inter {H : Type} [TopologicalSpace H]
    (e : OpenPartialHomeomorph H ℝ) {a b : ℝ} (hsub : Set.Ioo a b ⊆ e.target) :
    e.symm '' Set.Ioo a b = e.source ∩ e ⁻¹' Set.Ioo a b := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨e.map_target (hsub ht), ?_⟩
    rw [Set.mem_preimage, e.right_inv (hsub ht)]
    exact ht
  · rintro ⟨hx_src, hx_pre⟩
    exact ⟨e x, hx_pre, e.left_inv hx_src⟩

lemma isOpen_symm_image_Ioo {H : Type} [TopologicalSpace H]
    (e : OpenPartialHomeomorph H ℝ) {a b : ℝ} (hsub : Set.Ioo a b ⊆ e.target) :
    IsOpen (e.symm '' Set.Ioo a b) := by
  rw [symm_image_Ioo_eq_inter e hsub]
  exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source isOpen_Ioo

lemma exists_small_nbhd_radius {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : OpenPartialHomeomorph H ℝ) {R : ℝ} (hR : 0 < R)
    (h1_src : (1 : H) ∈ e.source) (he1 : e 1 = 0) (htgt : Set.Ioo (-R) R ⊆ e.target) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      (∀ x ∈ e.symm '' Set.Icc (-r) r, ∀ y ∈ e.symm '' Set.Icc (-r) r,
        x * y ∈ e.symm '' Set.Ioo (-R) R) ∧
      (∀ x ∈ e.symm '' Set.Icc (-r) r, x⁻¹ ∈ e.symm '' Set.Ioo (-R) R) := by
  have he_symm0 : e.symm 0 = 1 := by rw [← he1, e.left_inv h1_src]
  let U : Set H := e.symm '' Set.Ioo (-R) R
  have hU_open : IsOpen U := isOpen_symm_image_Ioo e htgt
  have h1U : (1 : H) ∈ U := ⟨0, ⟨by linarith, hR⟩, he_symm0⟩
  have hmul_nhds : (fun p : H × H => p.1 * p.2) ⁻¹' U ∈ 𝓝 ((1 : H), (1 : H)) :=
    (continuous_mul.isOpen_preimage U hU_open).mem_nhds (by simpa using h1U)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmul_nhds
  obtain ⟨W₁, hW₁, W₂, hW₂, hW12⟩ := hmul_nhds
  have hinv_nhds : (fun x : H => x⁻¹) ⁻¹' U ∈ 𝓝 (1 : H) :=
    (continuous_inv.isOpen_preimage U hU_open).mem_nhds (by simpa using h1U)
  let W : Set H := W₁ ∩ W₂ ∩ ((fun x : H => x⁻¹) ⁻¹' U) ∩ U
  have hW_nhds : W ∈ 𝓝 (1 : H) :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hW₁ hW₂) hinv_nhds) (hU_open.mem_nhds h1U)
  have h0_tgt : (0 : ℝ) ∈ e.target := htgt ⟨by linarith, hR⟩
  have hsymm_cont : ContinuousAt e.symm 0 := e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds h0_tgt)
  have hpre_nhds : e.symm ⁻¹' W ∈ 𝓝 (0 : ℝ) := hsymm_cont (by simpa [he_symm0] using hW_nhds)
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  let r : ℝ := min (r₁ / 2) (R / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hR)
  have hr_lt_r1 : r < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁_pos)
  have hr_lt_R : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hK_sub_W : e.symm '' Set.Icc (-r) r ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    apply hr₁_ball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨r, hr_pos, hr_lt_R, ?_, ?_⟩
  · intro x hx y hy
    have hxW := hK_sub_W hx
    have hyW := hK_sub_W hy
    exact hW12 (Set.mk_mem_prod hxW.1.1.1 hyW.1.1.2)
  · intro x hx
    exact (hK_sub_W hx).1.2

-- ============================================================================
-- Section 2: Local Strict Monotonicity of Multiplication, Inversion, Squaring
-- ============================================================================

lemma local_order_props {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : OpenPartialHomeomorph H ℝ) {R ε δ : ℝ}
    (hδ_pos : 0 < δ) (hδε : δ < ε) (hεR : ε < R)
    (h1_src : (1 : H) ∈ e.source) (he1 : e 1 = 0) (htgt : Set.Ioo (-R) R ⊆ e.target)
    (hmul_ε : ∀ x ∈ e.symm '' Set.Icc (-ε) ε, ∀ y ∈ e.symm '' Set.Icc (-ε) ε,
      x * y ∈ e.symm '' Set.Ioo (-R) R)
    (hinv_ε : ∀ x ∈ e.symm '' Set.Icc (-ε) ε, x⁻¹ ∈ e.symm '' Set.Ioo (-R) R)
    (hinv_δ : ∀ x ∈ e.symm '' Set.Icc (-δ) δ, x⁻¹ ∈ e.symm '' Set.Ioo (-ε) ε) :
    (∀ g ∈ e.symm '' Set.Ioo (-ε) ε,
      StrictMonoOn (fun t => e (g * e.symm t)) (Set.Ioo (-ε) ε)) ∧
    (∀ g ∈ e.symm '' Set.Ioo (-ε) ε,
      StrictMonoOn (fun t => e (e.symm t * g)) (Set.Ioo (-ε) ε)) ∧
    StrictAntiOn (fun t => e ((e.symm t)⁻¹)) (Set.Ioo (-ε) ε) ∧
    StrictMonoOn (fun t => e (e.symm t * e.symm t)) (Set.Ioo (-ε) ε) ∧
    (∀ t ∈ Set.Ioc 0 δ, t < e (e.symm t * e.symm t)) := by
  have hε_pos : 0 < ε := hδ_pos.trans hδε
  have he_symm0 : e.symm 0 = 1 := by rw [← he1, e.left_inv h1_src]
  have hIoo_sub_Icc : ∀ r : ℝ, Set.Ioo (-r) r ⊆ Set.Icc (-r) r := fun _ _ ht => ⟨ht.1.le, ht.2.le⟩
  have hIcc_ε_sub_tgt : Set.Icc (-ε) ε ⊆ e.target := fun t ht => htgt ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIoo_ε_sub_tgt : Set.Ioo (-ε) ε ⊆ e.target := fun t ht => hIcc_ε_sub_tgt (hIoo_sub_Icc ε ht)
  have hUR_sub_src : e.symm '' Set.Ioo (-R) R ⊆ e.source := by
    rintro _ ⟨t, ht, rfl⟩; exact e.map_target (htgt ht)
  have hsymm_cont_ε : ContinuousOn e.symm (Set.Ioo (-ε) ε) :=
    e.continuousOn_invFun.mono hIoo_ε_sub_tgt
  have hsymm_cont_Icc_ε : ContinuousOn e.symm (Set.Icc (-ε) ε) :=
    e.continuousOn_invFun.mono hIcc_ε_sub_tgt
  -- Helper: any nonvanishing continuous function on Ioo (-ε) ε positive at 0 is positive everywhere
  have hpos_on_Ioo : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ioo (-ε) ε) →
      (∀ u ∈ Set.Ioo (-ε) ε, f u ≠ 0) → 0 < f 0 → ∀ u ∈ Set.Ioo (-ε) ε, 0 < f u := by
    intro f hf_cont hne hf0 u hu
    by_contra hle
    push Not at hle
    have hlt : f u < 0 := lt_of_le_of_ne hle (hne u hu)
    rcases le_total 0 u with h0u | hu0
    · have hsub : Set.Icc 0 u ⊆ Set.Ioo (-ε) ε := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2, hu.2]⟩
      obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc' h0u (hf_cont.mono hsub) ⟨hlt.le, hf0.le⟩
      exact hne v (hsub hv) hv0
    · have hsub : Set.Icc u 0 ⊆ Set.Ioo (-ε) ε := fun v hv => ⟨by linarith [hv.1, hu.1], by linarith [hv.2]⟩
      obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hu0 (hf_cont.mono hsub) ⟨hlt.le, hf0.le⟩
      exact hne v (hsub hv) hv0
  -- 1. Left multiplication strictly increasing on Ioo (-ε) ε
  have hleft_mono : ∀ g ∈ e.symm '' Set.Ioo (-ε) ε,
      StrictMonoOn (fun t => e (g * e.symm t)) (Set.Ioo (-ε) ε) := by
    rintro g ⟨u, hu, rfl⟩
    have hg_K : e.symm u ∈ e.symm '' Set.Icc (-ε) ε := ⟨u, hIoo_sub_Icc ε hu, rfl⟩
    have hf_cont : ContinuousOn (fun t => e (e.symm u * e.symm t)) (Set.Ioo (-ε) ε) := by
      refine e.continuousOn_toFun.comp (continuousOn_const.mul hsymm_cont_ε) ?_
      intro t ht
      exact hUR_sub_src (hmul_ε _ hg_K _ ⟨t, hIoo_sub_Icc ε ht, rfl⟩)
    have hf_inj : Set.InjOn (fun t => e (e.symm u * e.symm t)) (Set.Ioo (-ε) ε) := by
      intro s hs t ht heq
      have hs_src : e.symm u * e.symm s ∈ e.source :=
        hUR_sub_src (hmul_ε _ hg_K _ ⟨s, hIoo_sub_Icc ε hs, rfl⟩)
      have ht_src : e.symm u * e.symm t ∈ e.source :=
        hUR_sub_src (hmul_ε _ hg_K _ ⟨t, hIoo_sub_Icc ε ht, rfl⟩)
      have hmul_eq : e.symm u * e.symm s = e.symm u * e.symm t := e.injOn hs_src ht_src heq
      have hsym_eq : e.symm s = e.symm t := mul_left_cancel hmul_eq
      rw [← e.right_inv (hIoo_ε_sub_tgt hs), ← e.right_inv (hIoo_ε_sub_tgt ht), hsym_eq]
    have hcases := hf_cont.strictMonoOn_of_injOn_Ioo (by linarith : -ε < ε) hf_inj
    have hdiff_pos : 0 < e (e.symm u * e.symm (ε / 2)) - e (e.symm u * e.symm 0) := by
      let d : ℝ → ℝ := fun v => e (e.symm v * e.symm (ε / 2)) - e (e.symm v * e.symm 0)
      have hε2_K : e.symm (ε / 2) ∈ e.symm '' Set.Icc (-ε) ε := ⟨ε / 2, ⟨by linarith, by linarith⟩, rfl⟩
      have h0_K : e.symm 0 ∈ e.symm '' Set.Icc (-ε) ε := ⟨0, ⟨by linarith, hε_pos.le⟩, rfl⟩
      have hd_cont : ContinuousOn d (Set.Ioo (-ε) ε) := by
        refine (e.continuousOn_toFun.comp (hsymm_cont_ε.mul continuousOn_const) ?_).sub
          (e.continuousOn_toFun.comp (hsymm_cont_ε.mul continuousOn_const) ?_)
        · intro v hv; exact hUR_sub_src (hmul_ε _ ⟨v, hIoo_sub_Icc ε hv, rfl⟩ _ hε2_K)
        · intro v hv; exact hUR_sub_src (hmul_ε _ ⟨v, hIoo_sub_Icc ε hv, rfl⟩ _ h0_K)
      have hd_ne : ∀ v ∈ Set.Ioo (-ε) ε, d v ≠ 0 := by
        intro v hv hd0
        have heq : e (e.symm v * e.symm (ε / 2)) = e (e.symm v * e.symm 0) := sub_eq_zero.mp hd0
        have h1 : e.symm v * e.symm (ε / 2) ∈ e.source :=
          hUR_sub_src (hmul_ε _ ⟨v, hIoo_sub_Icc ε hv, rfl⟩ _ hε2_K)
        have h2 : e.symm v * e.symm 0 ∈ e.source :=
          hUR_sub_src (hmul_ε _ ⟨v, hIoo_sub_Icc ε hv, rfl⟩ _ h0_K)
        have hsym : e.symm (ε / 2) = e.symm 0 := mul_left_cancel (e.injOn h1 h2 heq)
        have hval : ε / 2 = 0 := by
          have hε2_in : ε / 2 ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
          have h0_in : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε_pos⟩
          rw [← e.right_inv (hIoo_ε_sub_tgt hε2_in), ← e.right_inv (hIoo_ε_sub_tgt h0_in), hsym]
        linarith
      have hd0_pos : 0 < d 0 := by
        dsimp only [d]
        have hε2_in : ε / 2 ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
        rw [he_symm0, one_mul, one_mul, he1, sub_zero, e.right_inv (hIoo_ε_sub_tgt hε2_in)]
        exact half_pos hε_pos
      exact hpos_on_Ioo d hd_cont hd_ne hd0_pos u hu
    rcases hcases with hmono | hanti
    · exact hmono
    · exfalso
      have hlt := hanti ⟨by linarith, hε_pos⟩ ⟨by linarith, by linarith⟩ (half_pos hε_pos)
      linarith
  -- 2. Right multiplication strictly increasing on Ioo (-ε) ε
  have hright_mono : ∀ g ∈ e.symm '' Set.Ioo (-ε) ε,
      StrictMonoOn (fun t => e (e.symm t * g)) (Set.Ioo (-ε) ε) := by
    rintro g ⟨u, hu, rfl⟩
    have hg_K : e.symm u ∈ e.symm '' Set.Icc (-ε) ε := ⟨u, hIoo_sub_Icc ε hu, rfl⟩
    have hf_cont : ContinuousOn (fun t => e (e.symm t * e.symm u)) (Set.Ioo (-ε) ε) := by
      refine e.continuousOn_toFun.comp (hsymm_cont_ε.mul continuousOn_const) ?_
      intro t ht
      exact hUR_sub_src (hmul_ε _ ⟨t, hIoo_sub_Icc ε ht, rfl⟩ _ hg_K)
    have hf_inj : Set.InjOn (fun t => e (e.symm t * e.symm u)) (Set.Ioo (-ε) ε) := by
      intro s hs t ht heq
      have hs_src : e.symm s * e.symm u ∈ e.source :=
        hUR_sub_src (hmul_ε _ ⟨s, hIoo_sub_Icc ε hs, rfl⟩ _ hg_K)
      have ht_src : e.symm t * e.symm u ∈ e.source :=
        hUR_sub_src (hmul_ε _ ⟨t, hIoo_sub_Icc ε ht, rfl⟩ _ hg_K)
      have hsym_eq : e.symm s = e.symm t := mul_right_cancel (e.injOn hs_src ht_src heq)
      rw [← e.right_inv (hIoo_ε_sub_tgt hs), ← e.right_inv (hIoo_ε_sub_tgt ht), hsym_eq]
    have hcases := hf_cont.strictMonoOn_of_injOn_Ioo (by linarith : -ε < ε) hf_inj
    have hdiff_pos : 0 < e (e.symm (ε / 2) * e.symm u) - e (e.symm 0 * e.symm u) := by
      let d : ℝ → ℝ := fun v => e (e.symm (ε / 2) * e.symm v) - e (e.symm 0 * e.symm v)
      have hε2_K : e.symm (ε / 2) ∈ e.symm '' Set.Icc (-ε) ε := ⟨ε / 2, ⟨by linarith, by linarith⟩, rfl⟩
      have h0_K : e.symm 0 ∈ e.symm '' Set.Icc (-ε) ε := ⟨0, ⟨by linarith, hε_pos.le⟩, rfl⟩
      have hd_cont : ContinuousOn d (Set.Ioo (-ε) ε) := by
        refine (e.continuousOn_toFun.comp (continuousOn_const.mul hsymm_cont_ε) ?_).sub
          (e.continuousOn_toFun.comp (continuousOn_const.mul hsymm_cont_ε) ?_)
        · intro v hv; exact hUR_sub_src (hmul_ε _ hε2_K _ ⟨v, hIoo_sub_Icc ε hv, rfl⟩)
        · intro v hv; exact hUR_sub_src (hmul_ε _ h0_K _ ⟨v, hIoo_sub_Icc ε hv, rfl⟩)
      have hd_ne : ∀ v ∈ Set.Ioo (-ε) ε, d v ≠ 0 := by
        intro v hv hd0
        have heq : e (e.symm (ε / 2) * e.symm v) = e (e.symm 0 * e.symm v) := sub_eq_zero.mp hd0
        have h1 : e.symm (ε / 2) * e.symm v ∈ e.source :=
          hUR_sub_src (hmul_ε _ hε2_K _ ⟨v, hIoo_sub_Icc ε hv, rfl⟩)
        have h2 : e.symm 0 * e.symm v ∈ e.source :=
          hUR_sub_src (hmul_ε _ h0_K _ ⟨v, hIoo_sub_Icc ε hv, rfl⟩)
        have hsym : e.symm (ε / 2) = e.symm 0 := mul_right_cancel (e.injOn h1 h2 heq)
        have hval : ε / 2 = 0 := by
          have hε2_in : ε / 2 ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
          have h0_in : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε_pos⟩
          rw [← e.right_inv (hIoo_ε_sub_tgt hε2_in), ← e.right_inv (hIoo_ε_sub_tgt h0_in), hsym]
        linarith
      have hd0_pos : 0 < d 0 := by
        dsimp only [d]
        have hε2_in : ε / 2 ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
        rw [he_symm0, mul_one, mul_one, he1, sub_zero, e.right_inv (hIoo_ε_sub_tgt hε2_in)]
        exact half_pos hε_pos
      exact hpos_on_Ioo d hd_cont hd_ne hd0_pos u hu
    rcases hcases with hmono | hanti
    · exact hmono
    · exfalso
      have hlt := hanti ⟨by linarith, hε_pos⟩ ⟨by linarith, by linarith⟩ (half_pos hε_pos)
      linarith
  -- 3. Inversion strictly decreasing on Ioo (-ε) ε
  have hinv_anti : StrictAntiOn (fun t => e ((e.symm t)⁻¹)) (Set.Ioo (-ε) ε) := by
    have hf_cont : ContinuousOn (fun t => e ((e.symm t)⁻¹)) (Set.Ioo (-ε) ε) := by
      refine e.continuousOn_toFun.comp hsymm_cont_ε.inv ?_
      intro t ht
      exact hUR_sub_src (hinv_ε _ ⟨t, hIoo_sub_Icc ε ht, rfl⟩)
    have hf_inj : Set.InjOn (fun t => e ((e.symm t)⁻¹)) (Set.Ioo (-ε) ε) := by
      intro s hs t ht heq
      have hs_src : (e.symm s)⁻¹ ∈ e.source := hUR_sub_src (hinv_ε _ ⟨s, hIoo_sub_Icc ε hs, rfl⟩)
      have ht_src : (e.symm t)⁻¹ ∈ e.source := hUR_sub_src (hinv_ε _ ⟨t, hIoo_sub_Icc ε ht, rfl⟩)
      have hsym_eq : e.symm s = e.symm t := inv_injective (e.injOn hs_src ht_src heq)
      rw [← e.right_inv (hIoo_ε_sub_tgt hs), ← e.right_inv (hIoo_ε_sub_tgt ht), hsym_eq]
    rcases hf_cont.strictMonoOn_of_injOn_Ioo (by linarith : -ε < ε) hf_inj with hmono | hanti
    · exfalso
      have ht_mem : δ / 2 ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
      have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε_pos⟩
      have hlt : e ((e.symm 0)⁻¹) < e ((e.symm (δ / 2))⁻¹) := hmono h0_mem ht_mem (half_pos hδ_pos)
      rw [he_symm0, inv_one, he1] at hlt
      obtain ⟨s, hs_Ioo, hs_eq⟩ := hinv_δ (e.symm (δ / 2)) ⟨δ / 2, ⟨by linarith, by linarith⟩, rfl⟩
      have hs_val : e ((e.symm (δ / 2))⁻¹) = s := by
        rw [← hs_eq, e.right_inv (hIoo_ε_sub_tgt hs_Ioo)]
      rw [hs_val] at hlt
      have hmul_lt := hleft_mono (e.symm (δ / 2)) ⟨δ / 2, ht_mem, rfl⟩ h0_mem hs_Ioo hlt
      dsimp only at hmul_lt
      rw [he_symm0, mul_one, hs_eq, mul_inv_cancel, he1,
        e.right_inv (hIoo_ε_sub_tgt ht_mem)] at hmul_lt
      linarith
    · exact hanti
  -- 4. Squaring strictly increasing on Ioo (-ε) ε
  have hsq_mono : StrictMonoOn (fun t => e (e.symm t * e.symm t)) (Set.Ioo (-ε) ε) := by
    intro s hs t ht hst
    have h1 : e (e.symm s * e.symm s) < e (e.symm s * e.symm t) :=
      hleft_mono (e.symm s) ⟨s, hs, rfl⟩ hs ht hst
    have h2 : e (e.symm s * e.symm t) < e (e.symm t * e.symm t) :=
      hright_mono (e.symm t) ⟨t, ht, rfl⟩ hs ht hst
    exact h1.trans h2
  -- 5. For t ∈ (0, δ], t < sq(t)
  have hsq_gt : ∀ t ∈ Set.Ioc 0 δ, t < e (e.symm t * e.symm t) := by
    intro t ht
    have ht_Ioo : t ∈ Set.Ioo (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε_pos⟩
    have hlt := hleft_mono (e.symm t) ⟨t, ht_Ioo, rfl⟩ h0_Ioo ht_Ioo ht.1
    dsimp only at hlt
    rw [he_symm0, mul_one, e.right_inv (hIoo_ε_sub_tgt ht_Ioo)] at hlt
    exact hlt
  exact ⟨hleft_mono, hright_mono, hinv_anti, hsq_mono, hsq_gt⟩

-- ============================================================================
-- Section 3: Dyadic Square Roots and Dyadic Monotonicity inside K c
-- ============================================================================

lemma exists_dyadic_roots {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : OpenPartialHomeomorph H ℝ) {R ε δ : ℝ}
    (hδ_pos : 0 < δ) (hδε : δ < ε) (hεR : ε < R)
    (h1_src : (1 : H) ∈ e.source) (he1 : e 1 = 0) (htgt : Set.Ioo (-R) R ⊆ e.target)
    (hmul_ε : ∀ x ∈ e.symm '' Set.Icc (-ε) ε, ∀ y ∈ e.symm '' Set.Icc (-ε) ε,
      x * y ∈ e.symm '' Set.Ioo (-R) R)
    (hmul_δ : ∀ x ∈ e.symm '' Set.Icc (-δ) δ, ∀ y ∈ e.symm '' Set.Icc (-δ) δ,
      x * y ∈ e.symm '' Set.Ioo (-ε) ε)
    (hleft_mono : ∀ g ∈ e.symm '' Set.Ioo (-ε) ε,
      StrictMonoOn (fun t => e (g * e.symm t)) (Set.Ioo (-ε) ε))
    (hsq_gt : ∀ t ∈ Set.Ioc 0 δ, t < e (e.symm t * e.symm t)) :
    let c : ℝ := δ / 2
    ∃ (tSeq : ℕ → ℝ) (g : ℕ → H),
      (∀ k, g k = e.symm (tSeq k)) ∧
      tSeq 0 = c ∧
      (∀ k, 0 < tSeq k ∧ tSeq k ≤ c) ∧
      (∀ k, tSeq (k + 1) < tSeq k) ∧
      (∀ k, g (k + 1) * g (k + 1) = g k) ∧
      Filter.Tendsto tSeq Filter.atTop (𝓝 0) ∧
      Filter.Tendsto g Filter.atTop (𝓝 1) ∧
      (∀ k m, m ≤ 2 ^ k → (g k) ^ m ∈ e.symm '' Set.Icc 0 c) ∧
      (∀ k m₁ m₂, m₁ < m₂ → m₂ ≤ 2 ^ k → e ((g k) ^ m₁) < e ((g k) ^ m₂)) := by
  intro c
  have hc_pos : 0 < c := half_pos hδ_pos
  have hc_lt_δ : c < δ := half_lt_self hδ_pos
  have hε_pos : 0 < ε := hδ_pos.trans hδε
  have he_symm0 : e.symm 0 = 1 := by rw [← he1, e.left_inv h1_src]
  have hIcc_c_sub_tgt : Set.Icc 0 c ⊆ e.target := fun t ht => htgt ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hUR_sub_src : e.symm '' Set.Ioo (-R) R ⊆ e.source := by
    rintro _ ⟨t, ht, rfl⟩; exact e.map_target (htgt ht)
  let sq : ℝ → ℝ := fun t => e (e.symm t * e.symm t)
  have hsq_cont : ContinuousOn sq (Set.Icc 0 c) := by
    refine e.continuousOn_toFun.comp
      ((e.continuousOn_invFun.mono hIcc_c_sub_tgt).mul (e.continuousOn_invFun.mono hIcc_c_sub_tgt)) ?_
    intro t ht
    have hK : e.symm t ∈ e.symm '' Set.Icc (-ε) ε := ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    exact hUR_sub_src (hmul_ε _ hK _ hK)
  have hsq0 : sq 0 = 0 := by simp [sq, he_symm0, he1]
  have hsq_c_gt : c < sq c := hsq_gt c ⟨hc_pos, hc_lt_δ.le⟩
  have hex_root : ∀ y ∈ Set.Ioc 0 c, ∃ s ∈ Set.Ioc 0 c, s < y ∧ e.symm s * e.symm s = e.symm y := by
    intro y hy
    have hy_in : y ∈ Set.Icc (sq 0) (sq c) := ⟨by rw [hsq0]; exact hy.1.le, hy.2.trans hsq_c_gt.le⟩
    obtain ⟨s, hs_Icc, hsq_s⟩ := intermediate_value_Icc hc_pos.le hsq_cont hy_in
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le hs_Icc.1 with rfl | hpos
      · exfalso; rw [hsq0] at hsq_s; linarith [hy.1]
      · exact hpos
    have hs_lt_y : s < y := by
      rw [← hsq_s]; exact hsq_gt s ⟨hs_pos, hs_Icc.2.trans hc_lt_δ.le⟩
    have hprod_src : e.symm s * e.symm s ∈ e.source :=
      hUR_sub_src (hmul_ε _ ⟨s, ⟨by linarith [hs_Icc.1], by linarith [hs_Icc.2]⟩, rfl⟩
        _ ⟨s, ⟨by linarith [hs_Icc.1], by linarith [hs_Icc.2]⟩, rfl⟩)
    have hy_src : e.symm y ∈ e.source := e.map_target (hIcc_c_sub_tgt ⟨hy.1.le, hy.2⟩)
    have hmul_eq : e.symm s * e.symm s = e.symm y :=
      e.injOn hprod_src hy_src (by rw [e.right_inv (hIcc_c_sub_tgt ⟨hy.1.le, hy.2⟩)]; exact hsq_s)
    exact ⟨s, ⟨hs_pos, hs_Icc.2⟩, hs_lt_y, hmul_eq⟩
  let nextCoord : {y : ℝ // y ∈ Set.Ioc 0 c} → {y : ℝ // y ∈ Set.Ioc 0 c} :=
    fun y => ⟨(hex_root y.1 y.2).choose, (hex_root y.1 y.2).choose_spec.1⟩
  let seqSub : ℕ → {y : ℝ // y ∈ Set.Ioc 0 c} :=
    Nat.rec ⟨c, ⟨hc_pos, le_rfl⟩⟩ (fun _ prev => nextCoord prev)
  let tSeq : ℕ → ℝ := fun k => (seqSub k).1
  let g : ℕ → H := fun k => e.symm (tSeq k)
  have ht0 : tSeq 0 = c := rfl
  have ht_mem : ∀ k, 0 < tSeq k ∧ tSeq k ≤ c := fun k => (seqSub k).2
  have ht_dec : ∀ k, tSeq (k + 1) < tSeq k := fun k =>
    (hex_root (seqSub k).1 (seqSub k).2).choose_spec.2.1
  have hg_sq : ∀ k, g (k + 1) * g (k + 1) = g k := fun k =>
    (hex_root (seqSub k).1 (seqSub k).2).choose_spec.2.2
  -- Convergence tSeq k → 0 and g k → 1
  have ht_anti : Antitone tSeq := antitone_nat_of_succ_le (fun k => (ht_dec k).le)
  have ht_bdd : BddBelow (Set.range tSeq) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (ht_mem k).1.le⟩
  have hlim_L : Filter.Tendsto tSeq Filter.atTop (𝓝 (⨅ k, tSeq k)) :=
    tendsto_atTop_ciInf ht_anti ht_bdd
  let L : ℝ := ⨅ k, tSeq k
  have hL_nonneg : 0 ≤ L := le_ciInf (fun k => (ht_mem k).1.le)
  have hL_le_c : L ≤ c := (ciInf_le ht_bdd 0).trans (ht_mem 0).2
  have hL_eq0 : L = 0 := by
    by_contra hL0
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
    have hsq_cont_L : ContinuousAt sq L := by
      refine (e.continuousOn_toFun.continuousAt (e.open_source.mem_nhds ?_)).comp ?_
      · exact hUR_sub_src (hmul_ε _ ⟨L, ⟨by linarith, by linarith⟩, rfl⟩
          _ ⟨L, ⟨by linarith, by linarith⟩, rfl⟩)
      · have hsL : ContinuousAt e.symm L :=
          e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds (hIcc_c_sub_tgt ⟨hL_nonneg, hL_le_c⟩))
        exact hsL.mul hsL
    have h1 : Filter.Tendsto (fun k => sq (tSeq (k + 1))) Filter.atTop (𝓝 (sq L)) :=
      hsq_cont_L.tendsto.comp (hlim_L.comp (Filter.tendsto_add_atTop_nat 1))
    have h2 : Filter.Tendsto (fun k => sq (tSeq (k + 1))) Filter.atTop (𝓝 L) := by
      have heq : (fun k => sq (tSeq (k + 1))) = tSeq := by
        funext k
        change e (g (k + 1) * g (k + 1)) = tSeq k
        rw [hg_sq k, e.right_inv (hIcc_c_sub_tgt ⟨(ht_mem k).1.le, (ht_mem k).2⟩)]
      rw [heq]; exact hlim_L
    have hsqL : sq L = L := tendsto_nhds_unique h1 h2
    have hlt := hsq_gt L ⟨hL_pos, hL_le_c.trans hc_lt_δ.le⟩
    linarith
  have ht_tendsto : Filter.Tendsto tSeq Filter.atTop (𝓝 0) := hL_eq0 ▸ hlim_L
  have hg_tendsto : Filter.Tendsto g Filter.atTop (𝓝 1) := by
    have hsymm0 : ContinuousAt e.symm 0 :=
      e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds (htgt ⟨by linarith, by linarith⟩))
    rw [← he_symm0]
    exact hsymm0.tendsto.comp ht_tendsto
  -- Induction on k: dyadic powers stay in e.symm '' Icc 0 c and are strictly increasing in e-coord!
  have hdyad : ∀ k, (∀ m, m ≤ 2 ^ k → (g k) ^ m ∈ e.symm '' Set.Icc 0 c) ∧
      (∀ m, m < 2 ^ k → e ((g k) ^ m) < e ((g k) ^ (m + 1))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · have h01 : m = 0 ∨ m = 1 := by simp at hm; omega
        rcases h01 with rfl | rfl
        · exact ⟨0, ⟨le_rfl, hc_pos.le⟩, by simp [he_symm0]⟩
        · exact ⟨c, ⟨hc_pos.le, le_rfl⟩, by simp [g, ht0]⟩
      · have hm0 : m = 0 := by simp at hm; omega
        subst hm0
        simp only [pow_zero, zero_add, pow_one, he1, g, ht0]
        rw [e.right_inv (hIcc_c_sub_tgt ⟨hc_pos.le, le_rfl⟩)]
        exact hc_pos
    | succ k ih =>
      obtain ⟨ih_mem, ih_inc⟩ := ih
      have hpow_even : ∀ j : ℕ, (g (k + 1)) ^ (2 * j) = (g k) ^ j := by
        intro j
        rw [pow_mul, pow_two, hg_sq k]
      have hpow_odd : ∀ j : ℕ, (g (k + 1)) ^ (2 * j + 1) = (g k) ^ j * g (k + 1) := by
        intro j
        rw [pow_succ, hpow_even j]
      have hodd_step : ∀ j, j < 2 ^ k →
          e ((g k) ^ j) < e ((g (k + 1)) ^ (2 * j + 1)) ∧
          e ((g (k + 1)) ^ (2 * j + 1)) < e ((g k) ^ (j + 1)) ∧
          (g (k + 1)) ^ (2 * j + 1) ∈ e.symm '' Set.Icc 0 c := by
        intro j hj
        obtain ⟨u, hu_Icc, hu_eq⟩ := ih_mem j hj.le
        obtain ⟨v, hv_Icc, hv_eq⟩ := ih_mem (j + 1) hj
        have hgj_Ioo : (g k) ^ j ∈ e.symm '' Set.Ioo (-ε) ε :=
          ⟨u, ⟨by linarith [hu_Icc.1], by linarith [hu_Icc.2]⟩, hu_eq⟩
        have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε_pos⟩
        have h1_Ioo : tSeq (k + 1) ∈ Set.Ioo (-ε) ε :=
          ⟨by linarith [(ht_mem (k + 1)).1], by linarith [(ht_mem (k + 1)).2]⟩
        have h2_Ioo : tSeq k ∈ Set.Ioo (-ε) ε :=
          ⟨by linarith [(ht_mem k).1], by linarith [(ht_mem k).2]⟩
        have hlt1 : e ((g k) ^ j * e.symm 0) < e ((g k) ^ j * g (k + 1)) :=
          hleft_mono _ hgj_Ioo h0_Ioo h1_Ioo (ht_mem (k + 1)).1
        have hlt2 : e ((g k) ^ j * g (k + 1)) < e ((g k) ^ j * g k) :=
          hleft_mono _ hgj_Ioo h1_Ioo h2_Ioo (ht_dec k)
        rw [he_symm0, mul_one] at hlt1
        rw [← pow_succ] at hlt2
        rw [← hpow_odd j] at hlt1 hlt2
        have hprod_Iε : (g (k + 1)) ^ (2 * j + 1) ∈ e.symm '' Set.Ioo (-ε) ε := by
          rw [hpow_odd j]
          exact hmul_δ _ ⟨u, ⟨by linarith [hu_Icc.1], by linarith [hu_Icc.2]⟩, hu_eq⟩
            _ ⟨tSeq (k + 1), ⟨by linarith [(ht_mem (k + 1)).1], by linarith [(ht_mem (k + 1)).2]⟩, rfl⟩
        obtain ⟨w, hw_Ioo, hw_eq⟩ := hprod_Iε
        have hw_val : e ((g (k + 1)) ^ (2 * j + 1)) = w := by
          rw [← hw_eq, e.right_inv (htgt ⟨by linarith [hw_Ioo.1], by linarith [hw_Ioo.2]⟩)]
        have hu_val : e ((g k) ^ j) = u := by rw [← hu_eq, e.right_inv (hIcc_c_sub_tgt hu_Icc)]
        have hv_val : e ((g k) ^ (j + 1)) = v := by rw [← hv_eq, e.right_inv (hIcc_c_sub_tgt hv_Icc)]
        refine ⟨hlt1, hlt2, w, ⟨by linarith [hu_Icc.1], by linarith [hv_Icc.2]⟩, hw_eq⟩
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
        · rw [hpow_even j]; exact ih_mem j (by rw [pow_succ'] at hm; omega)
        · exact (hodd_step j (by rw [pow_succ'] at hm; omega)).2.2
      · rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
        · rw [hpow_even j]
          exact (hodd_step j (by rw [pow_succ'] at hm; omega)).1
        · have h2 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
          rw [h2, hpow_even (j + 1)]
          exact (hodd_step j (by rw [pow_succ'] at hm; omega)).2.1
  have hdyad_strict : ∀ k m₁ m₂, m₁ < m₂ → m₂ ≤ 2 ^ k → e ((g k) ^ m₁) < e ((g k) ^ m₂) := by
    intro k m₁ m₂ hlt hle
    induction m₂ with
    | zero => omega
    | succ m₂ ih =>
      by_cases h : m₁ < m₂
      · exact (ih h (by omega)).trans ((hdyad k).2 m₂ (by omega))
      · have heq : m₁ = m₂ := by omega
        subst heq
        exact (hdyad k).2 m₁ (by omega)
  exact ⟨tSeq, g, fun _ => rfl, ht0, ht_mem, ht_dec, hg_sq, ht_tendsto, hg_tendsto,
    fun k => (hdyad k).1, hdyad_strict⟩

-- ============================================================================
-- Section 4: Extension to Continuous Open Surjective Homomorphism ℝ → H
-- ============================================================================

lemma exists_unit_param {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [ConnectedSpace H]
    (e : OpenPartialHomeomorph H ℝ) {R ε δ : ℝ}
    (hδ_pos : 0 < δ) (hδε : δ < ε) (hεR : ε < R)
    (h1_src : (1 : H) ∈ e.source) (he1 : e 1 = 0) (htgt : Set.Ioo (-R) R ⊆ e.target)
    (hmul_ε : ∀ x ∈ e.symm '' Set.Icc (-ε) ε, ∀ y ∈ e.symm '' Set.Icc (-ε) ε,
      x * y ∈ e.symm '' Set.Ioo (-R) R)
    (hinv_ε : ∀ x ∈ e.symm '' Set.Icc (-ε) ε, x⁻¹ ∈ e.symm '' Set.Ioo (-R) R)
    (hmul_δ : ∀ x ∈ e.symm '' Set.Icc (-δ) δ, ∀ y ∈ e.symm '' Set.Icc (-δ) δ,
      x * y ∈ e.symm '' Set.Ioo (-ε) ε)
    (hinv_δ : ∀ x ∈ e.symm '' Set.Icc (-δ) δ, x⁻¹ ∈ e.symm '' Set.Ioo (-ε) ε) :
    ∃ (F : ℝ → ℝ) (Φ₀ : ℝ → H) (g0 : H),
      (∀ t, Φ₀ t = e.symm (F t)) ∧
      (∀ t ∈ Set.Icc 0 1, F t ∈ Set.Icc 0 (δ / 2)) ∧
      F 0 = 0 ∧
      F 1 = δ / 2 ∧
      Φ₀ 0 = 1 ∧
      Φ₀ 1 = g0 ∧
      StrictMonoOn F (Set.Icc 0 1) ∧
      ContinuousOn F (Set.Icc 0 1) ∧
      ContinuousOn Φ₀ (Set.Icc 0 1) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → Φ₀ (s + t) = Φ₀ s * Φ₀ t) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, g0 * Φ₀ u = Φ₀ u * g0) := by
  have hε_pos : 0 < ε := hδ_pos.trans hδε
  have he_symm0 : e.symm 0 = 1 := by rw [← he1, e.left_inv h1_src]
  obtain ⟨hleft_mono, hright_mono, hinv_anti, _, hsq_gt⟩ :=
    local_order_props e hδ_pos hδε hεR h1_src he1 htgt hmul_ε hinv_ε hinv_δ
  let c : ℝ := δ / 2
  have hc_pos : 0 < c := half_pos hδ_pos
  have hc_lt_δ : c < δ := half_lt_self hδ_pos
  have hIcc_c_sub_tgt : Set.Icc 0 c ⊆ e.target := fun t ht => htgt ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIoo_ε_sub_tgt : Set.Ioo (-ε) ε ⊆ e.target := fun t ht => htgt ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hUR_sub_src : e.symm '' Set.Ioo (-R) R ⊆ e.source := by
    rintro _ ⟨t, ht, rfl⟩; exact e.map_target (htgt ht)
  obtain ⟨tSeq, g, hg_def, ht0, ht_mem, ht_dec, hg_sq, ht_tendsto, hg_tendsto, hdyad_mem, hdyad_strict⟩ :=
    exists_dyadic_roots e hδ_pos hδε hεR h1_src he1 htgt hmul_ε hmul_δ hleft_mono hsq_gt
  -- Dyadic refinement identity: (g (k + d)) ^ (m * 2^d) = (g k) ^ m
  have hg_refine : ∀ k d m : ℕ, (g (k + d)) ^ (m * 2 ^ d) = (g k) ^ m := by
    intro k d
    induction d with
    | zero => intro m; simp
    | succ d ih =>
      intro m
      have h1 : m * 2 ^ (d + 1) = 2 * (m * 2 ^ d) := by ring
      rw [h1, pow_mul, sq, show k + (d + 1) = (k + d) + 1 by omega, hg_sq (k + d), ih m]
  have hdyad_coord_mem : ∀ k m, m ≤ 2 ^ k → e ((g k) ^ m) ∈ Set.Icc 0 c := by
    intro k m hm
    obtain ⟨u, hu, hu_eq⟩ := hdyad_mem k m hm
    rw [← hu_eq, e.right_inv (hIcc_c_sub_tgt hu)]
    exact hu
  have hdyad_left_inv : ∀ k m, m ≤ 2 ^ k → e.symm (e ((g k) ^ m)) = (g k) ^ m := by
    intro k m hm
    obtain ⟨u, hu, hu_eq⟩ := hdyad_mem k m hm
    rw [← hu_eq, e.right_inv (hIcc_c_sub_tgt hu)]
  -- Dyadic comparison across levels
  have hdyad_le : ∀ k₁ m₁ k₂ m₂ : ℕ, m₁ ≤ 2 ^ k₁ → m₂ ≤ 2 ^ k₂ →
      (m₁ : ℝ) / (2 : ℝ) ^ k₁ ≤ (m₂ : ℝ) / (2 : ℝ) ^ k₂ →
      e ((g k₁) ^ m₁) ≤ e ((g k₂) ^ m₂) := by
    intro k₁ m₁ k₂ m₂ hm₁ hm₂ hle
    let K := max k₁ k₂
    have hk₁ : k₁ ≤ K := le_max_left k₁ k₂
    have hk₂ : k₂ ≤ K := le_max_right k₁ k₂
    have hpow1 : (g K) ^ (m₁ * 2 ^ (K - k₁)) = (g k₁) ^ m₁ := by
      have h := hg_refine k₁ (K - k₁) m₁
      rwa [Nat.add_sub_of_le hk₁] at h
    have hpow2 : (g K) ^ (m₂ * 2 ^ (K - k₂)) = (g k₂) ^ m₂ := by
      have h := hg_refine k₂ (K - k₂) m₂
      rwa [Nat.add_sub_of_le hk₂] at h
    rw [← hpow1, ← hpow2]
    have hnat_le : m₁ * 2 ^ (K - k₁) ≤ m₂ * 2 ^ (K - k₂) := by
      have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hmul := mul_le_mul_of_nonneg_right hle h2K.le
      have hL : (m₁ : ℝ) / (2 : ℝ) ^ k₁ * (2 : ℝ) ^ K = ((m₁ * 2 ^ (K - k₁) : ℕ) : ℝ) := by
        push_cast
        have hK1 : (2 : ℝ) ^ K = (2 : ℝ) ^ k₁ * (2 : ℝ) ^ (K - k₁) := by
          rw [← pow_add, Nat.add_sub_of_le hk₁]
        rw [hK1, div_mul_eq_mul_div, mul_comm ((2 : ℝ) ^ k₁), ← mul_assoc,
          mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ k₁ ≠ 0)]
      have hR : (m₂ : ℝ) / (2 : ℝ) ^ k₂ * (2 : ℝ) ^ K = ((m₂ * 2 ^ (K - k₂) : ℕ) : ℝ) := by
        push_cast
        have hK2 : (2 : ℝ) ^ K = (2 : ℝ) ^ k₂ * (2 : ℝ) ^ (K - k₂) := by
          rw [← pow_add, Nat.add_sub_of_le hk₂]
        rw [hK2, div_mul_eq_mul_div, mul_comm ((2 : ℝ) ^ k₂), ← mul_assoc,
          mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ k₂ ≠ 0)]
      rw [hL, hR] at hmul
      exact_mod_cast hmul
    have hbound2 : m₂ * 2 ^ (K - k₂) ≤ 2 ^ K := by
      calc m₂ * 2 ^ (K - k₂) ≤ 2 ^ k₂ * 2 ^ (K - k₂) := Nat.mul_le_mul_right _ hm₂
        _ = 2 ^ K := by rw [← pow_add, Nat.add_sub_of_le hk₂]
    rcases eq_or_lt_of_le hnat_le with heq | hlt
    · rw [heq]
    · exact (hdyad_strict K _ _ hlt hbound2).le
  -- Define F : ℝ → ℝ via sSup of dyadic values below t
  let dyadSet (t : ℝ) : Set ℝ :=
    {y | ∃ (k m : ℕ), m ≤ 2 ^ k ∧ (m : ℝ) / (2 : ℝ) ^ k ≤ t ∧ y = e ((g k) ^ m)}
  have hdyadSet_ne : ∀ t : ℝ, 0 ≤ t → (dyadSet t).Nonempty := fun t ht =>
    ⟨0, 0, 0, by norm_num, by simpa using ht, by simp [he1]⟩
  have hdyadSet_bdd : ∀ t : ℝ, BddAbove (dyadSet t) := fun t =>
    ⟨c, by rintro y ⟨k, m, hm, _, rfl⟩; exact (hdyad_coord_mem k m hm).2⟩
  let F : ℝ → ℝ := fun t => sSup (dyadSet t)
  let Φ₀ : ℝ → H := fun t => e.symm (F t)
  have hF_dyad : ∀ k m : ℕ, m ≤ 2 ^ k → F ((m : ℝ) / (2 : ℝ) ^ k) = e ((g k) ^ m) := by
    intro k m hm
    apply le_antisymm
    · refine csSup_le (hdyadSet_ne _ (by positivity)) ?_
      rintro y ⟨k', m', hm', hle, rfl⟩
      exact hdyad_le k' m' k m hm' hm hle
    · exact le_csSup (hdyadSet_bdd _) ⟨k, m, hm, le_rfl, rfl⟩
  have hΦ₀_dyad : ∀ k m : ℕ, m ≤ 2 ^ k → Φ₀ ((m : ℝ) / (2 : ℝ) ^ k) = (g k) ^ m := by
    intro k m hm
    dsimp only [Φ₀]
    rw [hF_dyad k m hm, hdyad_left_inv k m hm]
  have hF_mono : MonotoneOn F (Set.Icc 0 1) := by
    intro s hs t ht hst
    refine csSup_le_csSup (hdyadSet_bdd t) (hdyadSet_ne s hs.1) ?_
    rintro y ⟨k, m, hm, hle, rfl⟩
    exact ⟨k, m, hm, hle.trans hst, rfl⟩
  have hF_Icc : ∀ t ∈ Set.Icc 0 1, F t ∈ Set.Icc 0 c := by
    intro t ht
    refine ⟨?_, csSup_le (hdyadSet_ne t ht.1) (by rintro y ⟨k, m, hm, _, rfl⟩; exact (hdyad_coord_mem k m hm).2)⟩
    have h0 : F 0 = 0 := by simpa [he1] using hF_dyad 0 0 (by norm_num)
    rw [← h0]; exact hF_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
  have hF0 : F 0 = 0 := by simpa [he1] using hF_dyad 0 0 (by norm_num)
  have hF1 : F 1 = c := by
    have h := hF_dyad 0 1 (by norm_num)
    simp only [Nat.cast_one, pow_zero, div_one, pow_one] at h
    rw [h, hg_def 0, ht0, e.right_inv (hIcc_c_sub_tgt ⟨hc_pos.le, le_rfl⟩)]
  have hΦ₀_0 : Φ₀ 0 = 1 := by simp [Φ₀, hF0, he_symm0]
  have hΦ₀_1 : Φ₀ 1 = g 0 := by dsimp only [Φ₀]; rw [hF1, hg_def 0, ht0]
  -- Strict monotonicity of F on [0, 1]
  have hF_strict : StrictMonoOn F (Set.Icc 0 1) := by
    intro s hs t ht hst
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (t - s) / 2 by linarith) (by norm_num : (1 / 2 : ℝ) < 1)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hstep_lt : 2 / (2 : ℝ) ^ k < t - s := by
      have h1 : (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by rw [one_div, inv_pow, one_div]
      rw [h1] at hk
      have h2 : 2 / (2 : ℝ) ^ k = 2 * (1 / (2 : ℝ) ^ k) := by ring
      linarith
    let m : ℕ := ⌊s * (2 : ℝ) ^ k⌋₊ + 1
    have hs_lt_m : s < (m : ℝ) / (2 : ℝ) ^ k := by
      rw [lt_div_iff₀ h2k_pos]
      have := Nat.lt_floor_add_one (s * (2 : ℝ) ^ k)
      simpa [m] using this
    have hm_le_s : (m : ℝ) / (2 : ℝ) ^ k ≤ s + 1 / (2 : ℝ) ^ k := by
      have hfl : (⌊s * (2 : ℝ) ^ k⌋₊ : ℝ) ≤ s * (2 : ℝ) ^ k := Nat.floor_le (mul_nonneg hs.1 h2k_pos.le)
      have hfl_div : (⌊s * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k ≤ s := (div_le_iff₀ h2k_pos).mpr hfl
      have hm_cast : (m : ℝ) / (2 : ℝ) ^ k = (⌊s * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k := by
        push_cast [m]; rw [add_div]
      linarith
    have hm1_lt_t : ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k < t := by
      have h1 : ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k = (m : ℝ) / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k := by
        push_cast; ring
      have h2 : 2 / (2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k := by ring
      linarith
    have hm1_le : m + 1 ≤ 2 ^ k := by
      have hlt1 : ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k < 1 := hm1_lt_t.trans_le ht.2
      rw [div_lt_one h2k_pos] at hlt1
      have : (m + 1 : ℕ) < 2 ^ k := by exact_mod_cast hlt1
      omega
    have hm_le1 : (m : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
      rw [div_le_one h2k_pos]; exact_mod_cast (show m ≤ 2 ^ k by omega)
    have h1 : F s ≤ F ((m : ℝ) / (2 : ℝ) ^ k) :=
      hF_mono hs ⟨by positivity, hm_le1⟩ hs_lt_m.le
    have h2 : F ((m : ℝ) / (2 : ℝ) ^ k) < F (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
      rw [hF_dyad k m (by omega), hF_dyad k (m + 1) hm1_le]
      exact hdyad_strict k m (m + 1) (Nat.lt_succ_self m) hm1_le
    have h3 : F (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) ≤ F t :=
      hF_mono ⟨by positivity, hm1_lt_t.le.trans ht.2⟩ ht hm1_lt_t.le
    exact h1.trans_lt (h2.trans_le h3)
  -- Continuity of F on [0, 1] using right-monotonicity and g k → 1!
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro t ht η hη
    let x : H := Φ₀ t
    have hx_Icc : F t ∈ Set.Icc 0 c := hF_Icc t ht
    have hx_Kδ : x ∈ e.symm '' Set.Icc (-δ) δ := ⟨F t, ⟨by linarith [hx_Icc.1], by linarith [hx_Icc.2]⟩, rfl⟩
    have hx_Kε : x ∈ e.symm '' Set.Icc (-ε) ε := ⟨F t, ⟨by linarith [hx_Icc.1], by linarith [hx_Icc.2]⟩, rfl⟩
    have hx_Ioo : F t ∈ Set.Ioo (-ε) ε := ⟨by linarith [hx_Icc.1], by linarith [hx_Icc.2]⟩
    have hx_src : x ∈ e.source := e.map_target (hIcc_c_sub_tgt hx_Icc)
    have hex : e x = F t := e.right_inv (hIcc_c_sub_tgt hx_Icc)
    -- Right limit: e (x * g k) → F t, pick k₁ so e (x * g k₁) < F t + η
    have hmul_lim_r : Filter.Tendsto (fun k => e (x * g k)) Filter.atTop (𝓝 (F t)) := by
      have he_cont : ContinuousAt e x := e.continuousOn_toFun.continuousAt (e.open_source.mem_nhds hx_src)
      have hxm : Filter.Tendsto (fun k => x * g k) Filter.atTop (𝓝 (x * 1)) :=
        tendsto_const_nhds.mul hg_tendsto
      rw [mul_one] at hxm
      have hcomp : Filter.Tendsto (fun k => e (x * g k)) Filter.atTop (𝓝 (e x)) :=
        he_cont.tendsto.comp hxm
      rwa [hex] at hcomp
    obtain ⟨k₁, hk₁⟩ := ((tendsto_order.mp hmul_lim_r).2 (F t + η) (by linarith)).exists
    -- Left limit: e (x * (g k)⁻¹) → F t, pick k₂ so F t - η < e (x * (g k₂)⁻¹)
    have hmul_lim_l : Filter.Tendsto (fun k => e (x * (g k)⁻¹)) Filter.atTop (𝓝 (F t)) := by
      have he_cont : ContinuousAt e x := e.continuousOn_toFun.continuousAt (e.open_source.mem_nhds hx_src)
      have hxm : Filter.Tendsto (fun k => x * (g k)⁻¹) Filter.atTop (𝓝 (x * 1⁻¹)) :=
        tendsto_const_nhds.mul hg_tendsto.inv
      rw [inv_one, mul_one] at hxm
      have hcomp : Filter.Tendsto (fun k => e (x * (g k)⁻¹)) Filter.atTop (𝓝 (e x)) :=
        he_cont.tendsto.comp hxm
      rwa [hex] at hcomp
    obtain ⟨k₂, hk₂⟩ := ((tendsto_order.mp hmul_lim_l).1 (F t - η) (by linarith)).exists
    let k : ℕ := max k₁ k₂
    have hk1_le : k₁ ≤ k := le_max_left k₁ k₂
    have hk2_le : k₂ ≤ k := le_max_right k₁ k₂
    have hgk_le_gk1 : tSeq k ≤ tSeq k₁ := antitone_nat_of_succ_le (fun j => (ht_dec j).le) hk1_le
    have hgk_le_gk2 : tSeq k ≤ tSeq k₂ := antitone_nat_of_succ_le (fun j => (ht_dec j).le) hk2_le
    have hbound_r : e (x * g k) < F t + η := by
      have h1 : e (x * g k) ≤ e (x * g k₁) := by
        rw [hg_def k, hg_def k₁]
        rcases eq_or_lt_of_le hgk_le_gk1 with heq | hlt
        · rw [heq]
        · exact (hleft_mono x ⟨F t, hx_Ioo, rfl⟩
            ⟨by linarith [(ht_mem k).1], by linarith [(ht_mem k).2]⟩
            ⟨by linarith [(ht_mem k₁).1], by linarith [(ht_mem k₁).2]⟩ hlt).le
      exact h1.trans_lt hk₁
    have hbound_l : F t - η < e (x * (g k)⁻¹) := by
      have h1 : e (x * (g k₂)⁻¹) ≤ e (x * (g k)⁻¹) := by
        obtain ⟨u₂, hu₂, hu₂_eq⟩ := hinv_δ (g k₂) ⟨tSeq k₂, ⟨by linarith [(ht_mem k₂).1], by linarith [(ht_mem k₂).2]⟩, (hg_def k₂).symm⟩
        obtain ⟨uk, huk, huk_eq⟩ := hinv_δ (g k) ⟨tSeq k, ⟨by linarith [(ht_mem k).1], by linarith [(ht_mem k).2]⟩, (hg_def k).symm⟩
        have hu₂_val : e ((g k₂)⁻¹) = u₂ := by rw [← hu₂_eq, e.right_inv (hIoo_ε_sub_tgt hu₂)]
        have huk_val : e ((g k)⁻¹) = uk := by rw [← huk_eq, e.right_inv (hIoo_ε_sub_tgt huk)]
        have hule : u₂ ≤ uk := by
          rw [← hu₂_val, ← huk_val, hg_def k₂, hg_def k]
          rcases eq_or_lt_of_le hgk_le_gk2 with heq | hlt
          · rw [heq]
          · exact (hinv_anti ⟨by linarith [(ht_mem k).1], by linarith [(ht_mem k).2]⟩
              ⟨by linarith [(ht_mem k₂).1], by linarith [(ht_mem k₂).2]⟩ hlt).le
        rw [← hu₂_eq, ← huk_eq]
        rcases eq_or_lt_of_le hule with heq | hlt
        · rw [heq]
        · exact (hleft_mono x ⟨F t, hx_Ioo, rfl⟩ hu₂ huk hlt).le
      exact hk₂.trans_le h1
    -- Take radius r = 1 / 2^(k + 1)
    let rad : ℝ := 1 / (2 : ℝ) ^ (k + 1)
    have hrad_pos : 0 < rad := by positivity
    refine ⟨rad, hrad_pos, fun s hs hdist => ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2k1_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have h2k1_eq : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
    constructor
    · -- Lower bound: -η < F s - F t, i.e., F t - η < F s
      rcases le_total t s with hts | hst
      · have := hF_mono ht hs hts; linarith
      · -- s ≤ t, t - s < 1 / 2^(k+1)
        let m : ℕ := ⌈t * (2 : ℝ) ^ (k + 1)⌉₊
        have hm_le_pow : m ≤ 2 ^ (k + 1) := by
          have : t * (2 : ℝ) ^ (k + 1) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
            push_cast; nlinarith [ht.2]
          exact Nat.ceil_le.mpr this
        have ht_le_q : t ≤ (m : ℝ) / (2 : ℝ) ^ (k + 1) := by
          rw [le_div_iff₀ h2k1_pos]; exact Nat.le_ceil _
        have hq_lt : (m : ℝ) / (2 : ℝ) ^ (k + 1) < t + rad := by
          by_cases ht0' : t = 0
          · subst ht0'; simp [m, rad]
          · have hpos : 0 < t * (2 : ℝ) ^ (k + 1) := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0')) h2k1_pos
            have hlt_c := Nat.ceil_lt_add_one hpos.le
            rw [div_lt_iff₀ h2k1_pos]
            have hmul_rad : rad * (2 : ℝ) ^ (k + 1) = 1 := by simp [rad, h2k1_pos.ne']
            linarith
        have hgk_inv_Ioo : (g k)⁻¹ ∈ e.symm '' Set.Ioo (-ε) ε :=
          hinv_δ (g k) ⟨tSeq k, ⟨by linarith [(ht_mem k).1], by linarith [(ht_mem k).2]⟩, (hg_def k).symm⟩
        by_cases hm2 : m < 2
        · -- Then q ≤ 1 / 2^k, so x ≤ Φ₀ q ≤ g k, hence e (x * (g k)⁻¹) ≤ 0 ≤ F s
          have hq_le_inv : (m : ℝ) / (2 : ℝ) ^ (k + 1) ≤ 1 / (2 : ℝ) ^ k := by
            rw [h2k1_eq]; have : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
            rw [div_le_div_iff₀ (by positivity) h2k_pos]; nlinarith [h2k_pos]
          have hx_le_gk : F t ≤ tSeq k := by
            have h1 := hF_mono ht ⟨by positivity, by
              rw [div_le_one h2k1_pos]; exact_mod_cast hm_le_pow⟩ ht_le_q
            have h2 := hF_mono ⟨by positivity, by rw [div_le_one h2k1_pos]; exact_mod_cast hm_le_pow⟩
              ⟨by positivity, by rw [div_le_one h2k_pos]; exact_mod_cast (Nat.one_le_pow k 2 (by omega))⟩ hq_le_inv
            have h3 := hF_dyad k 1 (Nat.one_le_pow k 2 (by omega))
            simp only [Nat.cast_one, pow_one] at h3
            rw [h3, hg_def k, e.right_inv (hIcc_c_sub_tgt ⟨(ht_mem k).1.le, (ht_mem k).2⟩)] at h2
            exact h1.trans h2
          have hle0 : e (x * (g k)⁻¹) ≤ 0 := by
            have h0_eq : e (g k * (g k)⁻¹) = 0 := by rw [mul_inv_cancel, he1]
            rw [← h0_eq]
            rcases eq_or_lt_of_le hx_le_gk with heq | hlt
            · rw [show x = g k by dsimp only [x, Φ₀]; rw [heq, hg_def k]]
            · have h := (hright_mono _ hgk_inv_Ioo hx_Ioo
                ⟨by linarith [(ht_mem k).1], by linarith [(ht_mem k).2]⟩ hlt).le
              dsimp only at h
              rwa [← hg_def k] at h
          have hFs0 : 0 ≤ F s := (hF_Icc s hs).1
          linarith
        · -- m ≥ 2: let m' = m - 2, so m'/2^(k+1) = m/2^(k+1) - 1/2^k < s
          have hm_ge2 : 2 ≤ m := by omega
          have hq'_lt_s : ((m - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) < s := by
            have hsub : ((m - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) = (m : ℝ) / (2 : ℝ) ^ (k + 1) - 2 * rad := by
              rw [Nat.cast_sub hm_ge2]; simp only [Nat.cast_ofNat, rad]; ring
            linarith [hdist.1]
          have hq'_mem : ((m - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) ∈ Set.Icc 0 1 :=
            ⟨by positivity, hq'_lt_s.le.trans hs.2⟩
          have hmul_eq : (g (k + 1)) ^ (m - 2) * g k = (g (k + 1)) ^ m := by
            rw [← hg_sq k, ← sq, ← pow_add, Nat.sub_add_cancel hm_ge2]
          have hdiv_eq : (g (k + 1)) ^ (m - 2) = (g (k + 1)) ^ m * (g k)⁻¹ := by
            rw [← hmul_eq, mul_inv_cancel_right]
          have hFt_le_Fm : F t ≤ e ((g (k + 1)) ^ m) := by
            rw [← hF_dyad (k + 1) m hm_le_pow]
            exact hF_mono ht ⟨by positivity, by rw [div_le_one h2k1_pos]; exact_mod_cast hm_le_pow⟩ ht_le_q
          have hFm_Ioo : e ((g (k + 1)) ^ m) ∈ Set.Ioo (-ε) ε :=
            ⟨by linarith [(hdyad_coord_mem (k + 1) m hm_le_pow).1],
             by linarith [(hdyad_coord_mem (k + 1) m hm_le_pow).2]⟩
          have hstep_le : e (x * (g k)⁻¹) ≤ F (((m - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) := by
            rw [hF_dyad (k + 1) (m - 2) (by omega), hdiv_eq]
            rcases eq_or_lt_of_le hFt_le_Fm with heq | hlt
            · rw [show x = (g (k + 1)) ^ m by dsimp only [x, Φ₀]; rw [heq, hdyad_left_inv (k + 1) m hm_le_pow]]
            · have h := (hright_mono _ hgk_inv_Ioo hx_Ioo hFm_Ioo hlt).le
              dsimp only at h
              rwa [hdyad_left_inv (k + 1) m hm_le_pow] at h
          have hle_Fs : F (((m - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) ≤ F s :=
            hF_mono hq'_mem hs hq'_lt_s.le
          linarith
    · -- Upper bound: F s - F t < η, i.e., F s < F t + η
      rcases le_total s t with hst | hts
      · have := hF_mono hs ht hst; linarith
      · -- t ≤ s, s - t < 1 / 2^(k+1)
        let m : ℕ := ⌊t * (2 : ℝ) ^ (k + 1)⌋₊
        have hm_le_pow : m ≤ 2 ^ (k + 1) := by
          have : t * (2 : ℝ) ^ (k + 1) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
            push_cast; nlinarith [ht.2]
          exact Nat.floor_le_of_le this
        have hq_le_t : (m : ℝ) / (2 : ℝ) ^ (k + 1) ≤ t := by
          rw [div_le_iff₀ h2k1_pos]; exact Nat.floor_le (mul_nonneg ht.1 h2k1_pos.le)
        have ht_lt_q1 : t < (m : ℝ) / (2 : ℝ) ^ (k + 1) + rad := by
          have hfl := Nat.lt_floor_add_one (t * (2 : ℝ) ^ (k + 1))
          have hmul_rad : rad * (2 : ℝ) ^ (k + 1) = 1 := by simp [rad, h2k1_pos.ne']
          have : t * (2 : ℝ) ^ (k + 1) < ((m : ℝ) / (2 : ℝ) ^ (k + 1) + rad) * (2 : ℝ) ^ (k + 1) := by
            rw [add_mul, div_mul_cancel₀ _ h2k1_pos.ne', hmul_rad]; exact hfl
          exact lt_of_mul_lt_mul_right this h2k1_pos.le
        have hs_lt_q2 : s < ((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
          have hadd : ((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) = (m : ℝ) / (2 : ℝ) ^ (k + 1) + 2 * rad := by
            push_cast; simp only [rad]; ring
          linarith [hdist.2]
        have hFm_le_Ft : e ((g (k + 1)) ^ m) ≤ F t := by
          rw [← hF_dyad (k + 1) m hm_le_pow]
          exact hF_mono ⟨by positivity, hq_le_t.trans ht.2⟩ ht hq_le_t
        have hFm_Ioo : e ((g (k + 1)) ^ m) ∈ Set.Ioo (-ε) ε :=
          ⟨by linarith [(hdyad_coord_mem (k + 1) m hm_le_pow).1],
           by linarith [(hdyad_coord_mem (k + 1) m hm_le_pow).2]⟩
        have hgk_Ioo : g k ∈ e.symm '' Set.Ioo (-ε) ε :=
          ⟨tSeq k, ⟨by linarith [(ht_mem k).1], by linarith [(ht_mem k).2]⟩, (hg_def k).symm⟩
        have hprod_le : e ((g (k + 1)) ^ m * g k) ≤ e (x * g k) := by
          rcases eq_or_lt_of_le hFm_le_Ft with heq | hlt
          · rw [show x = (g (k + 1)) ^ m by dsimp only [x, Φ₀]; rw [← heq, hdyad_left_inv (k + 1) m hm_le_pow]]
          · have h := (hright_mono _ hgk_Ioo hFm_Ioo hx_Ioo hlt).le
            dsimp only at h
            rwa [hdyad_left_inv (k + 1) m hm_le_pow] at h
        by_cases hm2 : m + 2 ≤ 2 ^ (k + 1)
        · have hFs_le : F s ≤ F (((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) :=
            hF_mono hs ⟨by positivity, by rw [div_le_one h2k1_pos]; exact_mod_cast hm2⟩ hs_lt_q2.le
          rw [hF_dyad (k + 1) (m + 2) hm2, pow_add, pow_two, hg_sq k] at hFs_le
          linarith
        · -- m + 2 > 2^(k+1), so 2^(k+1) - m ≤ 2, hence (g (k+1))^(2^(k+1) - m) ≤ g k
          have hrem_le : 2 ^ (k + 1) - m ≤ 2 := by omega
          have hF1_le : F 1 ≤ e ((g (k + 1)) ^ m * g k) := by
            have h1_eq : g 0 = (g (k + 1)) ^ m * (g (k + 1)) ^ (2 ^ (k + 1) - m) := by
              rw [← pow_add, Nat.add_sub_of_le hm_le_pow]
              have hr := hg_refine 0 (k + 1) 1
              simpa using hr.symm
            have hrem_coord_le : e ((g (k + 1)) ^ (2 ^ (k + 1) - m)) ≤ tSeq k := by
              have h2_eq : (g (k + 1)) ^ 2 = g k := by rw [pow_two, hg_sq k]
              have h2le : 2 ≤ 2 ^ (k + 1) := by
                have := Nat.one_le_pow k 2 (by omega); rw [pow_succ']; omega
              have hle_e : e ((g (k + 1)) ^ (2 ^ (k + 1) - m)) ≤ e ((g (k + 1)) ^ 2) := by
                rcases eq_or_lt_of_le hrem_le with heq | hlt
                · rw [heq]
                · exact (hdyad_strict (k + 1) _ 2 hlt h2le).le
              rw [h2_eq, hg_def k, e.right_inv (hIcc_c_sub_tgt ⟨(ht_mem k).1.le, (ht_mem k).2⟩)] at hle_e
              exact hle_e
            have hrem_Ioo : e ((g (k + 1)) ^ (2 ^ (k + 1) - m)) ∈ Set.Ioo (-ε) ε :=
              ⟨by linarith [(hdyad_coord_mem (k + 1) (2 ^ (k + 1) - m) (by omega)).1],
               by linarith [(hdyad_coord_mem (k + 1) (2 ^ (k + 1) - m) (by omega)).2]⟩
            have hgm_Ioo : (g (k + 1)) ^ m ∈ e.symm '' Set.Ioo (-ε) ε :=
              ⟨e ((g (k + 1)) ^ m), hFm_Ioo, hdyad_left_inv (k + 1) m hm_le_pow⟩
            have hF1_val : F 1 = e (g 0) := by
              rw [hF1, hg_def 0, ht0, e.right_inv (hIcc_c_sub_tgt ⟨hc_pos.le, le_rfl⟩)]
            rw [hF1_val, h1_eq]
            rcases eq_or_lt_of_le hrem_coord_le with heq | hlt
            · rw [show (g (k + 1)) ^ (2 ^ (k + 1) - m) = g k by
                rw [← hdyad_left_inv (k + 1) (2 ^ (k + 1) - m) (by omega), heq, ← hg_def k]]
            · have h := (hleft_mono _ hgm_Ioo hrem_Ioo
                ⟨by linarith [(ht_mem k).1], by linarith [(ht_mem k).2]⟩ hlt).le
              dsimp only at h
              rwa [hdyad_left_inv (k + 1) (2 ^ (k + 1) - m) (by omega), ← hg_def k] at h
          have hFs_le_F1 : F s ≤ F 1 := hF_mono hs ⟨zero_le_one, le_rfl⟩ hs.2
          linarith
  have hΦ₀_cont : ContinuousOn Φ₀ (Set.Icc 0 1) :=
    (e.continuousOn_invFun.mono hIcc_c_sub_tgt).comp hF_cont (fun t ht => hF_Icc t ht)
  -- Dyadic approximation helper for limits on [0, 1]
  have hdyad_approx : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun k : ℕ => ((⌊s * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ k) Filter.atTop (𝓝 s) := by
    intro s hs
    have hlo : ∀ k : ℕ, s - 1 / (2 : ℝ) ^ k ≤ ((⌊s * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ k := by
      intro k
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hlt := Nat.lt_floor_add_one (s * (2 : ℝ) ^ k)
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2k]
      linarith
    have hhi : ∀ k : ℕ, ((⌊s * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ s := by
      intro k
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [div_le_iff₀ h2k]
      exact Nat.floor_le (mul_nonneg hs.1 h2k.le)
    have hzero : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ k) Filter.atTop (𝓝 0) := by
      simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlo hhi
    simpa using tendsto_const_nhds.sub hzero
  -- Multiplicativity of Φ₀ on {s ≥ 0, t ≥ 0, s + t ≤ 1}
  have hΦ₀_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → Φ₀ (s + t) = Φ₀ s * Φ₀ t := by
    intro s t hs ht hst
    have hs_Icc : s ∈ Set.Icc 0 1 := ⟨hs, by linarith⟩
    have ht_Icc : t ∈ Set.Icc 0 1 := ⟨ht, by linarith⟩
    have hst_Icc : s + t ∈ Set.Icc 0 1 := ⟨by linarith, hst⟩
    let a (k : ℕ) : ℕ := ⌊s * (2 : ℝ) ^ k⌋₊
    let b (k : ℕ) : ℕ := ⌊t * (2 : ℝ) ^ k⌋₊
    have ha_le : ∀ k, a k ≤ 2 ^ k := fun k => by
      have : s * (2 : ℝ) ^ k ≤ ((2 ^ k : ℕ) : ℝ) := by
        push_cast; nlinarith [hs_Icc.2, show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
      exact Nat.floor_le_of_le this
    have hb_le : ∀ k, b k ≤ 2 ^ k := fun k => by
      have : t * (2 : ℝ) ^ k ≤ ((2 ^ k : ℕ) : ℝ) := by
        push_cast; nlinarith [ht_Icc.2, show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
      exact Nat.floor_le_of_le this
    have hab_le : ∀ k, a k + b k ≤ 2 ^ k := fun k => by
      have h1 : (a k : ℝ) ≤ s * (2 : ℝ) ^ k := Nat.floor_le (mul_nonneg hs (by positivity))
      have h2 : (b k : ℝ) ≤ t * (2 : ℝ) ^ k := Nat.floor_le (mul_nonneg ht (by positivity))
      have h3 : ((a k + b k : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        push_cast; nlinarith [hst, show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
      exact_mod_cast h3
    have ha_lim : Filter.Tendsto (fun k => Φ₀ ((a k : ℝ) / (2 : ℝ) ^ k)) Filter.atTop (𝓝 (Φ₀ s)) :=
      (hΦ₀_cont s hs_Icc).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hdyad_approx s hs_Icc) (Filter.Eventually.of_forall fun k =>
          ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast ha_le k⟩))
    have hb_lim : Filter.Tendsto (fun k => Φ₀ ((b k : ℝ) / (2 : ℝ) ^ k)) Filter.atTop (𝓝 (Φ₀ t)) :=
      (hΦ₀_cont t ht_Icc).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hdyad_approx t ht_Icc) (Filter.Eventually.of_forall fun k =>
          ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast hb_le k⟩))
    have hab_real_lim : Filter.Tendsto (fun k => (((a k + b k : ℕ) : ℝ)) / (2 : ℝ) ^ k) Filter.atTop (𝓝 (s + t)) := by
      have heq : (fun k => (((a k + b k : ℕ) : ℝ)) / (2 : ℝ) ^ k) =
          fun k => (a k : ℝ) / (2 : ℝ) ^ k + (b k : ℝ) / (2 : ℝ) ^ k := by
        funext k; push_cast; ring
      rw [heq]; exact (hdyad_approx s hs_Icc).add (hdyad_approx t ht_Icc)
    have hab_lim : Filter.Tendsto (fun k => Φ₀ ((((a k + b k : ℕ) : ℝ)) / (2 : ℝ) ^ k)) Filter.atTop (𝓝 (Φ₀ (s + t))) :=
      (hΦ₀_cont (s + t) hst_Icc).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hab_real_lim (Filter.Eventually.of_forall fun k =>
          ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast hab_le k⟩))
    have hprod_eq : (fun k => Φ₀ ((((a k + b k : ℕ) : ℝ)) / (2 : ℝ) ^ k)) =
        fun k => Φ₀ ((a k : ℝ) / (2 : ℝ) ^ k) * Φ₀ ((b k : ℝ) / (2 : ℝ) ^ k) := by
      funext k
      rw [hΦ₀_dyad k (a k + b k) (hab_le k), hΦ₀_dyad k (a k) (ha_le k),
        hΦ₀_dyad k (b k) (hb_le k), pow_add]
    rw [hprod_eq] at hab_lim
    exact tendsto_nhds_unique hab_lim (ha_lim.mul hb_lim)
  -- Commutativity of g 0 with every Φ₀ u (u ∈ [0, 1])
  have hg0_comm : ∀ u ∈ Set.Icc (0 : ℝ) 1, g 0 * Φ₀ u = Φ₀ u * g 0 := by
    intro u hu
    have h1 : g 0 * Φ₀ u = Φ₀ u * Φ₀ (1 - u) * Φ₀ u := by
      rw [← hΦ₀_add u (1 - u) hu.1 (by linarith [hu.2]) (by linarith), add_sub_cancel, hΦ₀_1]
    have h2 : Φ₀ u * g 0 = Φ₀ u * (Φ₀ (1 - u) * Φ₀ u) := by
      rw [← hΦ₀_add (1 - u) u (by linarith [hu.2]) hu.1 (by linarith), sub_add_cancel, hΦ₀_1]
    rw [h1, h2, mul_assoc]
  exact ⟨F, Φ₀, g 0, fun _ => rfl, hF_Icc, hF0, hF1, hΦ₀_0, hΦ₀_1, hF_strict, hF_cont,
    hΦ₀_cont, hΦ₀_add, hg0_comm⟩

lemma exists_real_param {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [ConnectedSpace H]
    (e : OpenPartialHomeomorph H ℝ) {R ε δ : ℝ}
    (hδ_pos : 0 < δ) (hδε : δ < ε) (hεR : ε < R)
    (h1_src : (1 : H) ∈ e.source) (he1 : e 1 = 0) (htgt : Set.Ioo (-R) R ⊆ e.target)
    (hmul_ε : ∀ x ∈ e.symm '' Set.Icc (-ε) ε, ∀ y ∈ e.symm '' Set.Icc (-ε) ε,
      x * y ∈ e.symm '' Set.Ioo (-R) R)
    (hinv_ε : ∀ x ∈ e.symm '' Set.Icc (-ε) ε, x⁻¹ ∈ e.symm '' Set.Ioo (-R) R)
    (hmul_δ : ∀ x ∈ e.symm '' Set.Icc (-δ) δ, ∀ y ∈ e.symm '' Set.Icc (-δ) δ,
      x * y ∈ e.symm '' Set.Ioo (-ε) ε)
    (hinv_δ : ∀ x ∈ e.symm '' Set.Icc (-δ) δ, x⁻¹ ∈ e.symm '' Set.Ioo (-ε) ε) :
    ∃ φ : ℝ → H,
      φ 0 = 1 ∧
      (∀ s t : ℝ, φ (s + t) = φ s * φ t) ∧
      Continuous φ ∧
      IsOpenMap φ ∧
      Function.Surjective φ ∧
      Set.InjOn φ (Set.Ioo (-1) 1) := by
  have hε_pos : 0 < ε := hδ_pos.trans hδε
  have he_symm0 : e.symm 0 = 1 := by rw [← he1, e.left_inv h1_src]
  obtain ⟨_, _, hinv_anti, _, _⟩ :=
    local_order_props e hδ_pos hδε hεR h1_src he1 htgt hmul_ε hinv_ε hinv_δ
  let c : ℝ := δ / 2
  have hc_lt_δ : c < δ := half_lt_self hδ_pos
  have hIcc_c_sub_tgt : Set.Icc 0 c ⊆ e.target := fun t ht => htgt ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIoo_ε_sub_tgt : Set.Ioo (-ε) ε ⊆ e.target := fun t ht => htgt ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hUR_sub_src : e.symm '' Set.Ioo (-R) R ⊆ e.source := by
    rintro _ ⟨t, ht, rfl⟩; exact e.map_target (htgt ht)
  obtain ⟨F, Φ₀, g0, hΦ₀_def, hF_Icc, hF0, hF1, hΦ₀_0, hΦ₀_1, hF_strict, hF_cont,
    hΦ₀_cont, hΦ₀_add, hg0_comm⟩ :=
    exists_unit_param e hδ_pos hδε hεR h1_src he1 htgt hmul_ε hinv_ε hmul_δ hinv_δ
  have hg0_zpow_comm : ∀ (n : ℤ) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 → g0 ^ n * Φ₀ u = Φ₀ u * g0 ^ n := by
    intro n u hu
    exact Commute.zpow_left (hg0_comm u hu) n
  -- Global homomorphism φ : ℝ → H
  let φ : ℝ → H := fun t => g0 ^ ⌊t⌋ * Φ₀ (Int.fract t)
  have hφ0 : φ 0 = 1 := by simp [φ, hΦ₀_0]
  have hφ_Ico : ∀ t : ℝ, 0 ≤ t → t < 1 → φ t = Φ₀ t := by
    intro t ht0 ht1
    dsimp only [φ]
    have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using ht0, by simpa using ht1⟩
    rw [hfl, zpow_zero, one_mul, Int.fract, hfl, Int.cast_zero, sub_zero]
  have hφ_add : ∀ s t : ℝ, φ (s + t) = φ s * φ t := by
    intro s t
    have hfs := Int.fract_nonneg s
    have hfs1 := Int.fract_lt_one s
    have hft := Int.fract_nonneg t
    have hft1 := Int.fract_lt_one t
    have hs_eq : s = (⌊s⌋ : ℝ) + Int.fract s := (Int.floor_add_fract s).symm
    have ht_eq : t = (⌊t⌋ : ℝ) + Int.fract t := (Int.floor_add_fract t).symm
    by_cases hsum1 : Int.fract s + Int.fract t < 1
    · have hfl : ⌊s + t⌋ = ⌊s⌋ + ⌊t⌋ := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hfr : Int.fract (s + t) = Int.fract s + Int.fract t := by
        rw [Int.fract, hfl]; push_cast; linarith
      dsimp only [φ]
      rw [hfl, hfr, hΦ₀_add _ _ hfs hft hsum1.le, zpow_add]
      calc g0 ^ ⌊s⌋ * g0 ^ ⌊t⌋ * (Φ₀ (Int.fract s) * Φ₀ (Int.fract t))
          = g0 ^ ⌊s⌋ * (g0 ^ ⌊t⌋ * Φ₀ (Int.fract s)) * Φ₀ (Int.fract t) := by group
        _ = g0 ^ ⌊s⌋ * (Φ₀ (Int.fract s) * g0 ^ ⌊t⌋) * Φ₀ (Int.fract t) := by
            rw [hg0_zpow_comm ⌊t⌋ _ ⟨hfs, hfs1.le⟩]
        _ = g0 ^ ⌊s⌋ * Φ₀ (Int.fract s) * (g0 ^ ⌊t⌋ * Φ₀ (Int.fract t)) := by group
    · push Not at hsum1
      have hfl : ⌊s + t⌋ = ⌊s⌋ + ⌊t⌋ + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hfr : Int.fract (s + t) = Int.fract s + Int.fract t - 1 := by
        rw [Int.fract, hfl]; push_cast; linarith
      have hu0 : 0 ≤ Int.fract s + Int.fract t - 1 := by linarith
      have h1ms : 0 ≤ 1 - Int.fract s := by linarith
      have hsplit : Φ₀ (Int.fract s) * Φ₀ (Int.fract t) = g0 * Φ₀ (Int.fract s + Int.fract t - 1) := by
        have ht_de : Int.fract t = (1 - Int.fract s) + (Int.fract s + Int.fract t - 1) := by ring
        conv_lhs => rw [ht_de]
        rw [hΦ₀_add _ _ h1ms hu0 (by linarith [hft1]), ← mul_assoc,
          ← hΦ₀_add _ _ hfs h1ms (by linarith), add_sub_cancel, hΦ₀_1]
      dsimp only [φ]
      rw [hfl, hfr, zpow_add, zpow_add, zpow_one]
      calc g0 ^ ⌊s⌋ * g0 ^ ⌊t⌋ * g0 * Φ₀ (Int.fract s + Int.fract t - 1)
          = g0 ^ ⌊s⌋ * g0 ^ ⌊t⌋ * (g0 * Φ₀ (Int.fract s + Int.fract t - 1)) := by group
        _ = g0 ^ ⌊s⌋ * (g0 ^ ⌊t⌋ * Φ₀ (Int.fract s)) * Φ₀ (Int.fract t) := by rw [← hsplit]; group
        _ = g0 ^ ⌊s⌋ * (Φ₀ (Int.fract s) * g0 ^ ⌊t⌋) * Φ₀ (Int.fract t) := by
            rw [hg0_zpow_comm ⌊t⌋ _ ⟨hfs, hfs1.le⟩]
        _ = g0 ^ ⌊s⌋ * Φ₀ (Int.fract s) * (g0 ^ ⌊t⌋ * Φ₀ (Int.fract t)) := by group
  have hφ_neg : ∀ t : ℝ, φ (-t) = (φ t)⁻¹ := by
    intro t
    have h := hφ_add (-t) t
    rw [neg_add_cancel, hφ0] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  -- Continuity of φ: first on [-1/2, 1/2], hence at 0, then everywhere via translation!
  have hφ_cont : Continuous φ := by
    have hcont0 : ContinuousAt φ 0 := by
      have hright : ContinuousOn φ (Set.Icc 0 (1 / 2)) := by
        refine (hΦ₀_cont.mono (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)).congr ?_
        intro t ht
        exact hφ_Ico t ht.1 (by linarith [ht.2])
      have hleft : ContinuousOn φ (Set.Icc (-1 / 2) 0) := by
        have hcomp : ContinuousOn (fun t : ℝ => (Φ₀ (-t))⁻¹) (Set.Icc (-1 / 2) 0) :=
          (hΦ₀_cont.comp continuousOn_neg (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)).inv
        refine hcomp.congr ?_
        intro t ht
        have h := hφ_neg (-t)
        rw [neg_neg, hφ_Ico (-t) (by linarith [ht.2]) (by linarith [ht.1])] at h
        exact h
      have hunion : Set.Icc (-1 / 2 : ℝ) 0 ∪ Set.Icc 0 (1 / 2) = Set.Icc (-1 / 2) (1 / 2) :=
        Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
      have hmid : ContinuousOn φ (Set.Icc (-1 / 2) (1 / 2)) := by
        rw [← hunion]
        exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
      exact hmid.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    rw [continuous_iff_continuousAt]
    intro t₀
    have hfun : φ = fun t => φ t₀ * φ (t - t₀) := by
      funext t; rw [← hφ_add, add_sub_cancel]
    rw [hfun]
    have hsub : ContinuousAt (fun t : ℝ => t - t₀) t₀ := continuousAt_id.sub continuousAt_const
    have h0' : ContinuousAt φ (t₀ - t₀) := by rwa [sub_self]
    exact continuousAt_const.mul (ContinuousAt.comp (f := fun t : ℝ => t - t₀) h0' hsub)
  -- Image of (-r, r) for 0 < r < 1 is open in H, and φ is injective on (-1, 1)
  have hφ_image_Ioo : ∀ r : ℝ, 0 < r → r < 1 →
      φ '' Set.Ioo (-r) r = e.symm '' Set.Ioo (e ((Φ₀ r)⁻¹)) (F r) ∧
      Set.Ioo (e ((Φ₀ r)⁻¹)) (F r) ⊆ e.target := by
    intro r hr0 hr1
    have hr_Icc : r ∈ Set.Icc 0 1 := ⟨hr0.le, hr1.le⟩
    have hFr_pos : 0 < F r := by rw [← hF0]; exact hF_strict ⟨le_rfl, zero_le_one⟩ hr_Icc hr0
    have hFr_le_c : F r ≤ c := (hF_Icc r hr_Icc).2
    have hinv_r_Ioo : (Φ₀ r)⁻¹ ∈ e.symm '' Set.Ioo (-ε) ε :=
      hinv_δ (Φ₀ r) ⟨F r, ⟨by linarith, by linarith⟩, (hΦ₀_def r).symm⟩
    obtain ⟨ar, har_Ioo, har_eq⟩ := hinv_r_Ioo
    have har_val : e ((Φ₀ r)⁻¹) = ar := by rw [← har_eq, e.right_inv (hIoo_ε_sub_tgt har_Ioo)]
    have har_neg : e ((Φ₀ r)⁻¹) < 0 := by
      have h := hinv_anti ⟨by linarith, hε_pos⟩ ⟨by linarith, by linarith⟩ hFr_pos
      simpa [he_symm0, inv_one, he1, hΦ₀_def] using h
    have hsub_tgt : Set.Ioo (e ((Φ₀ r)⁻¹)) (F r) ⊆ e.target := fun u hu =>
      hIoo_ε_sub_tgt ⟨by linarith [hu.1, har_Ioo.1], by linarith [hu.2]⟩
    refine ⟨?_, hsub_tgt⟩
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · have hnt : 0 < -t := by linarith
        have hnt_r : -t < r := by linarith [ht.1]
        have hnt_Icc : -t ∈ Set.Icc 0 1 := ⟨hnt.le, hnt_r.le.trans hr1.le⟩
        have hφt : φ t = (Φ₀ (-t))⁻¹ := by
          have := hφ_neg (-t); rw [neg_neg, hφ_Ico (-t) hnt.le (hnt_r.trans hr1)] at this; exact this
        rw [hφt]
        obtain ⟨u, hu_Ioo, hu_eq⟩ := hinv_δ (Φ₀ (-t)) ⟨F (-t), ⟨by linarith [(hF_Icc (-t) hnt_Icc).1],
          by linarith [(hF_Icc (-t) hnt_Icc).2]⟩, (hΦ₀_def (-t)).symm⟩
        have hu_val : e ((Φ₀ (-t))⁻¹) = u := by rw [← hu_eq, e.right_inv (hIoo_ε_sub_tgt hu_Ioo)]
        have hlt1 : e ((Φ₀ r)⁻¹) < u := by
          rw [← hu_val, hΦ₀_def r, hΦ₀_def (-t)]
          have hFlt := hF_strict hnt_Icc hr_Icc hnt_r
          exact hinv_anti ⟨by linarith [(hF_Icc (-t) hnt_Icc).1], by linarith [(hF_Icc (-t) hnt_Icc).2]⟩
            ⟨by linarith, by linarith⟩ hFlt
        have hlt2 : u < 0 := by
          rw [← hu_val]
          have hFpos : 0 < F (-t) := by rw [← hF0]; exact hF_strict ⟨le_rfl, zero_le_one⟩ hnt_Icc hnt
          simpa [he_symm0, inv_one, he1, hΦ₀_def] using hinv_anti ⟨by linarith, hε_pos⟩
            ⟨by linarith [(hF_Icc (-t) hnt_Icc).1], by linarith [(hF_Icc (-t) hnt_Icc).2]⟩ hFpos
        exact ⟨u, ⟨hlt1, hlt2.trans hFr_pos⟩, hu_eq⟩
      · exact ⟨0, ⟨har_neg, hFr_pos⟩, by rw [hφ0, he_symm0]⟩
      · have ht_Icc : t ∈ Set.Icc 0 1 := ⟨ht_pos.le, ht.2.le.trans hr1.le⟩
        rw [hφ_Ico t ht_pos.le (ht.2.trans hr1)]
        have hFpos : 0 < F t := by rw [← hF0]; exact hF_strict ⟨le_rfl, zero_le_one⟩ ht_Icc ht_pos
        have hFlt : F t < F r := hF_strict ht_Icc hr_Icc ht.2
        exact ⟨F t, ⟨har_neg.trans hFpos, hFlt⟩, (hΦ₀_def t).symm⟩
    · rintro ⟨u, hu, rfl⟩
      rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
      · -- u ∈ (e ((Φ₀ r)⁻¹), 0), invert using IVT on t ↦ e ((Φ₀ t)⁻¹) on [0, r]
        let invF : ℝ → ℝ := fun t => e ((Φ₀ t)⁻¹)
        have hinvF_cont : ContinuousOn invF (Set.Icc 0 r) := by
          refine e.continuousOn_toFun.comp ((hΦ₀_cont.mono (fun t ht => ⟨ht.1, ht.2.trans hr1.le⟩)).inv) ?_
          intro t ht
          have ht1 : t ∈ Set.Icc 0 1 := ⟨ht.1, ht.2.trans hr1.le⟩
          exact hUR_sub_src (hinv_ε _ ⟨F t, ⟨by linarith [(hF_Icc t ht1).1], by linarith [(hF_Icc t ht1).2]⟩, (hΦ₀_def t).symm⟩)
        have hinvF0 : invF 0 = 0 := by simp [invF, hΦ₀_0, he1]
        obtain ⟨t, ht_Icc, hinvF_t⟩ := intermediate_value_Icc' hr0.le hinvF_cont ⟨hu.1.le, by rw [hinvF0]; exact hu_neg.le⟩
        have ht_pos : 0 < t := by
          rcases eq_or_lt_of_le ht_Icc.1 with rfl | hp; · exfalso; rw [hinvF0] at hinvF_t; linarith
          · exact hp
        have ht_lt_r : t < r := by
          rcases eq_or_lt_of_le ht_Icc.2 with rfl | hlt; · exfalso; linarith [hu.1]
          · exact hlt
        refine ⟨-t, ⟨by linarith, by linarith⟩, ?_⟩
        have hφnt : φ (-t) = (Φ₀ t)⁻¹ := by
          rw [hφ_neg, hφ_Ico t ht_pos.le (ht_lt_r.trans hr1)]
        rw [hφnt]
        have h1_src' : (Φ₀ t)⁻¹ ∈ e.source :=
          hUR_sub_src (hinv_ε _ ⟨F t, ⟨by linarith [(hF_Icc t ⟨ht_Icc.1, ht_Icc.2.trans hr1.le⟩).1],
            by linarith [(hF_Icc t ⟨ht_Icc.1, ht_Icc.2.trans hr1.le⟩).2]⟩, (hΦ₀_def t).symm⟩)
        exact e.injOn h1_src' (e.map_target (hsub_tgt hu)) (by rw [e.right_inv (hsub_tgt hu)]; exact hinvF_t)
      · exact ⟨0, ⟨by linarith, hr0⟩, by rw [hφ0, he_symm0]⟩
      · obtain ⟨t, ht_Icc, hFt⟩ := intermediate_value_Icc hr0.le
          (hF_cont.mono (fun t ht => ⟨ht.1, ht.2.trans hr1.le⟩)) ⟨by rw [hF0]; exact hu_pos.le, hu.2.le⟩
        have ht_pos : 0 < t := by
          rcases eq_or_lt_of_le ht_Icc.1 with rfl | hp; · exfalso; rw [hF0] at hFt; linarith
          · exact hp
        have ht_lt_r : t < r := by
          rcases eq_or_lt_of_le ht_Icc.2 with rfl | hlt; · exfalso; linarith [hu.2]
          · exact hlt
        exact ⟨t, ⟨by linarith, ht_lt_r⟩, by rw [hφ_Ico t ht_pos.le (ht_lt_r.trans hr1), hΦ₀_def t, hFt]⟩
  have hφ_open : IsOpenMap φ := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨t₀, ht₀U, rfl⟩
    obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀U
    let r : ℝ := min (r₁ / 2) (1 / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (by norm_num)
    have hr_lt1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hI_sub : Set.Ioo (t₀ - r) (t₀ + r) ⊆ U := by
      intro t ht; apply hr₁_ball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hle : r ≤ r₁ / 2 := min_le_left _ _
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨himg_eq, hsub_tgt⟩ := hφ_image_Ioo r hr_pos hr_lt1
    have hW_open : IsOpen (φ '' Set.Ioo (-r) r) := by
      rw [himg_eq]; exact isOpen_symm_image_Ioo e hsub_tgt
    have htrans_open : IsOpen ((fun x => φ t₀ * x) '' (φ '' Set.Ioo (-r) r)) :=
      (Homeomorph.mulLeft (φ t₀)).isOpenMap _ hW_open
    have hmem : φ t₀ ∈ (fun x => φ t₀ * x) '' (φ '' Set.Ioo (-r) r) :=
      ⟨1, ⟨0, ⟨by linarith, hr_pos⟩, hφ0⟩, mul_one _⟩
    refine Filter.mem_of_superset (htrans_open.mem_nhds hmem) ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨t₀ + s, hI_sub ⟨by linarith [hs.1], by linarith [hs.2]⟩, hφ_add t₀ s⟩
  -- Surjectivity of φ from openness of range subgroup + ConnectedSpace H!
  have hφ_surj : Function.Surjective φ := by
    let Φ : Multiplicative ℝ →* H :=
      { toFun := fun t => φ (Multiplicative.toAdd t)
        map_one' := hφ0
        map_mul' := fun s t => hφ_add (Multiplicative.toAdd s) (Multiplicative.toAdd t) }
    have hrange_eq : (Φ.range : Set H) = Set.range φ := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨Multiplicative.toAdd x, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨Multiplicative.ofAdd t, rfl⟩
    have hrange_open : IsOpen (Φ.range : Set H) := by
      rw [hrange_eq, ← Set.image_univ]; exact hφ_open Set.univ isOpen_univ
    have hrange_closed : IsClosed (Φ.range : Set H) :=
      Subgroup.isClosed_of_isOpen Φ.range hrange_open
    have hrange_univ : (Φ.range : Set H) = Set.univ :=
      IsClopen.eq_univ ⟨hrange_closed, hrange_open⟩ ⟨1, Φ.range.one_mem⟩
    intro y
    have hy : y ∈ Set.range φ := by rw [← hrange_eq, hrange_univ]; trivial
    exact hy
  -- Injectivity of φ on (-1, 1)
  have hφ_inj : Set.InjOn φ (Set.Ioo (-1) 1) := by
    intro s hs t ht heq
    have hφ_e : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
        φ u ∈ e.source ∧
        (0 < u → 0 < e (φ u)) ∧
        (u < 0 → e (φ u) < 0) ∧
        (u = 0 → e (φ u) = 0) := by
      intro u hu
      rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
      · have hnu : -u ∈ Set.Icc 0 1 := ⟨by linarith, by linarith [hu.1]⟩
        have hφu : φ u = (Φ₀ (-u))⁻¹ := by
          have := hφ_neg (-u); rw [neg_neg, hφ_Ico (-u) hnu.1 (by linarith [hu.1])] at this; exact this
        rw [hφu]
        have hsrc : (Φ₀ (-u))⁻¹ ∈ e.source :=
          hUR_sub_src (hinv_ε _ ⟨F (-u), ⟨by linarith [(hF_Icc (-u) hnu).1], by linarith [(hF_Icc (-u) hnu).2]⟩, (hΦ₀_def (-u)).symm⟩)
        have hlt0 : e ((Φ₀ (-u))⁻¹) < 0 := by
          have hFpos : 0 < F (-u) := by rw [← hF0]; exact hF_strict ⟨le_rfl, zero_le_one⟩ hnu (by linarith)
          simpa [he_symm0, inv_one, he1, hΦ₀_def] using hinv_anti ⟨by linarith, hε_pos⟩
            ⟨by linarith [(hF_Icc (-u) hnu).1], by linarith [(hF_Icc (-u) hnu).2]⟩ hFpos
        exact ⟨hsrc, fun h => absurd h (not_lt.mpr hu_neg.le), fun _ => hlt0, fun h => absurd h hu_neg.ne⟩
      · exact ⟨hφ0 ▸ h1_src, fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), fun _ => by rw [hφ0, he1]⟩
      · have hu_Icc : u ∈ Set.Icc 0 1 := ⟨hu_pos.le, hu.2.le⟩
        rw [hφ_Ico u hu_pos.le hu.2]
        have hsrc : Φ₀ u ∈ e.source := by rw [hΦ₀_def u]; exact e.map_target (hIcc_c_sub_tgt (hF_Icc u hu_Icc))
        have hgt0 : 0 < e (Φ₀ u) := by
          rw [hΦ₀_def u, e.right_inv (hIcc_c_sub_tgt (hF_Icc u hu_Icc)), ← hF0]
          exact hF_strict ⟨le_rfl, zero_le_one⟩ hu_Icc hu_pos
        exact ⟨hsrc, fun _ => hgt0, fun h => absurd h (not_lt.mpr hu_pos.le), fun h => absurd h hu_pos.ne'⟩
    have hes : e (φ s) = e (φ t) := congr_arg e heq
    rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos <;>
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · -- both < 0
      have hns : -s ∈ Set.Icc 0 1 := ⟨by linarith, by linarith [hs.1]⟩
      have hnt : -t ∈ Set.Icc 0 1 := ⟨by linarith, by linarith [ht.1]⟩
      have hinv_eq : Φ₀ (-s) = Φ₀ (-t) := by
        have h1 : φ (-s) = φ (-t) := by rw [hφ_neg, hφ_neg, heq]
        rwa [hφ_Ico (-s) hns.1 (by linarith [hs.1]), hφ_Ico (-t) hnt.1 (by linarith [ht.1])] at h1
      have hFeq : F (-s) = F (-t) := by
        have := congr_arg e hinv_eq
        rwa [hΦ₀_def (-s), hΦ₀_def (-t),
          e.right_inv (hIcc_c_sub_tgt (hF_Icc (-s) hns)), e.right_inv (hIcc_c_sub_tgt (hF_Icc (-t) hnt))] at this
      have hneg_eq : -s = -t := hF_strict.injOn hns hnt hFeq
      linarith
    · exfalso; have := (hφ_e s hs).2.2.1 hs_neg; have := (hφ_e 0 ht).2.2.2 rfl; linarith
    · exfalso; have := (hφ_e s hs).2.2.1 hs_neg; have := (hφ_e t ht).2.1 ht_pos; linarith
    · exfalso; have := (hφ_e 0 hs).2.2.2 rfl; have := (hφ_e t ht).2.2.1 ht_neg; linarith
    · rfl
    · exfalso; have := (hφ_e 0 hs).2.2.2 rfl; have := (hφ_e t ht).2.1 ht_pos; linarith
    · exfalso; have := (hφ_e s hs).2.1 hs_pos; have := (hφ_e t ht).2.2.1 ht_neg; linarith
    · exfalso; have := (hφ_e s hs).2.1 hs_pos; have := (hφ_e 0 ht).2.2.2 rfl; linarith
    · -- both > 0
      have hs_Icc : s ∈ Set.Icc 0 1 := ⟨hs_pos.le, hs.2.le⟩
      have ht_Icc : t ∈ Set.Icc 0 1 := ⟨ht_pos.le, ht.2.le⟩
      rw [hφ_Ico s hs_pos.le hs.2, hφ_Ico t ht_pos.le ht.2] at heq
      have hFeq : F s = F t := by
        have := congr_arg e heq
        rwa [hΦ₀_def s, hΦ₀_def t,
          e.right_inv (hIcc_c_sub_tgt (hF_Icc s hs_Icc)), e.right_inv (hIcc_c_sub_tgt (hF_Icc t ht_Icc))] at this
      exact hF_strict.injOn hs_Icc ht_Icc hFeq
  exact ⟨φ, hφ0, hφ_add, hφ_cont, hφ_open, hφ_surj, hφ_inj⟩

-- ============================================================================
-- Section 5: Kernel Classification (Multiplicative ℝ or Circle)
-- ============================================================================

lemma classify_of_real_param {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H]
    (φ : ℝ → H) (hφ0 : φ 0 = 1) (hφ_add : ∀ s t : ℝ, φ (s + t) = φ s * φ t)
    (hφ_cont : Continuous φ) (hφ_open : IsOpenMap φ)
    (hφ_surj : Function.Surjective φ) (hφ_inj : Set.InjOn φ (Set.Ioo (-1) 1)) :
    Nonempty (H ≃ₜ* Multiplicative ℝ) ∨ Nonempty (H ≃ₜ* Circle) := by
  have hφ_neg : ∀ t : ℝ, φ (-t) = (φ t)⁻¹ := fun t =>
    eq_inv_of_mul_eq_one_left (by rw [← hφ_add, neg_add_cancel, hφ0])
  have hφ_sub : ∀ s t : ℝ, φ (s - t) = φ s * (φ t)⁻¹ := fun s t => by
    rw [sub_eq_add_neg, hφ_add, hφ_neg]
  have hφ_zmul : ∀ (m : ℤ) (a : ℝ), φ ((m : ℝ) * a) = φ a ^ m := by
    intro m a
    induction m with
    | zero => simp [hφ0]
    | succ m ih =>
      push_cast at ih ⊢; rw [add_mul, one_mul, hφ_add, ih, zpow_add_one]
    | pred m ih =>
      push_cast at ih ⊢; rw [sub_mul, one_mul, hφ_sub, ih, zpow_sub_one]
  let K : Set ℝ := {t : ℝ | φ t = 1}
  have hK_closed : IsClosed K := isClosed_singleton.preimage hφ_cont
  have hK_small : ∀ t ∈ K, -1 < t → t < 1 → t = 0 := fun t ht h1 h2 =>
    hφ_inj ⟨h1, h2⟩ ⟨by norm_num, by norm_num⟩ (ht.trans hφ0.symm)
  by_cases hK_triv : ∀ t ∈ K, t = 0
  · -- Case 1: ker φ = {0}, so Multiplicative ℝ ≃ₜ* H
    left
    have hinj : Function.Injective φ := by
      intro s t hst
      have hsub_K : s - t ∈ K := by
        change φ (s - t) = 1
        rw [hφ_sub, hst, mul_inv_cancel]
      exact sub_eq_zero.mp (hK_triv _ hsub_K)
    let eHom : Multiplicative ℝ →* H :=
      { toFun := fun t => φ (Multiplicative.toAdd t)
        map_one' := hφ0
        map_mul' := fun s t => hφ_add _ _ }
    let eEq : Multiplicative ℝ ≃* H :=
      MulEquiv.ofBijective eHom
        ⟨fun a b h => Multiplicative.toAdd.injective (hinj h),
         fun y => by obtain ⟨t, rfl⟩ := hφ_surj y; exact ⟨Multiplicative.ofAdd t, rfl⟩⟩
    have hcont_to : Continuous eEq := hφ_cont.comp continuous_toAdd
    have hopen_to : IsOpenMap eEq := hφ_open.comp (Homeomorph.isOpenMap
      { toEquiv := Multiplicative.toAdd
        continuous_toFun := continuous_toAdd
        continuous_invFun := continuous_ofAdd })
    have hcont_inv : Continuous eEq.symm := by
      rw [continuous_def]
      intro U hU
      have heq : eEq.symm ⁻¹' U = eEq '' U := by
        ext y; simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hy => ⟨eEq.symm y, hy, eEq.apply_symm_apply y⟩,
          fun ⟨x, hx, hxy⟩ => by rw [← hxy, eEq.symm_apply_apply]; exact hx⟩
      rw [heq]; exact hopen_to U hU
    let eTop : Multiplicative ℝ ≃ₜ* H :=
      { toMulEquiv := eEq
        continuous_toFun := hcont_to
        continuous_invFun := hcont_inv }
    exact ⟨eTop.symm⟩
  · -- Case 2: ker φ = ℤ * a for a = sInf {t > 0 | φ t = 1} ≥ 1, so Circle ≃ₜ* H
    right
    push Not at hK_triv
    obtain ⟨t₀, ht₀K, ht₀_ne⟩ := hK_triv
    let Spos : Set ℝ := {t : ℝ | 0 < t ∧ φ t = 1}
    have hSpos_ne : Spos.Nonempty := by
      rcases lt_or_gt_of_ne ht₀_ne with hlt | hgt
      · exact ⟨-t₀, by linarith, by rw [hφ_neg, ht₀K, inv_one]⟩
      · exact ⟨t₀, hgt, ht₀K⟩
    have hSpos_lb : ∀ t ∈ Spos, (1 : ℝ) ≤ t := by
      intro t ht
      by_contra hlt; push Not at hlt
      exact absurd (hK_small t ht.2 (by linarith [ht.1]) hlt) ht.1.ne'
    have hSpos_bdd : BddBelow Spos := ⟨1, hSpos_lb⟩
    let a : ℝ := sInf Spos
    have ha_ge1 : 1 ≤ a := le_csInf hSpos_ne hSpos_lb
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge1
    have ha_mem_K : a ∈ K := by
      have ha_clos : a ∈ closure Spos := csInf_mem_closure hSpos_ne hSpos_bdd
      exact hK_closed.closure_subset (closure_mono (fun t ht => ht.2) ha_clos)
    have hK_eq_Za : ∀ t : ℝ, φ t = 1 ↔ ∃ m : ℤ, t = (m : ℝ) * a := by
      intro t
      constructor
      · intro ht1
        let m : ℤ := ⌊t / a⌋
        let r : ℝ := t - (m : ℝ) * a
        have hr_nonneg : 0 ≤ r := by
          have := Int.floor_le (t / a)
          have hmul := mul_le_mul_of_nonneg_right this ha_pos.le
          rw [div_mul_cancel₀ _ ha_pos.ne'] at hmul
          linarith
        have hr_lt_a : r < a := by
          have := Int.lt_floor_add_one (t / a)
          have hmul := mul_lt_mul_of_pos_right this ha_pos
          rw [div_mul_cancel₀ _ ha_pos.ne', add_mul, one_mul] at hmul
          linarith
        have hr_K : φ r = 1 := by
          dsimp only [r]
          rw [hφ_sub, ht1, hφ_zmul, ha_mem_K, one_zpow, inv_one, mul_one]
        have hr0 : r = 0 := by
          by_contra hr_ne
          have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
          have := csInf_le hSpos_bdd ⟨hr_pos, hr_K⟩
          linarith
        exact ⟨m, by linarith⟩
      · rintro ⟨m, rfl⟩
        rw [hφ_zmul, ha_mem_K, one_zpow]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    let ψ : Circle → H := fun z => φ (a * (Complex.arg z) / (2 * Real.pi))
    have hψ_exp : ∀ t : ℝ, ψ (Circle.exp t) = φ (a * t / (2 * Real.pi)) := by
      intro t
      have hexp_eq : Circle.exp (Complex.arg (Circle.exp t)) = Circle.exp t := Circle.exp_arg _
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp_eq
      dsimp only [ψ]
      have harg_eq : a * (Complex.arg (Circle.exp t)) / (2 * Real.pi) =
          a * t / (2 * Real.pi) + (m : ℝ) * a := by
        rw [hm]; field_simp [h2pi_pos.ne']
      rw [harg_eq, hφ_add, hφ_zmul, ha_mem_K, one_zpow, mul_one]
    have hψ_cont : Continuous ψ := by
      have hq : IsQuotientMap Circle.exp :=
        Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
      rw [hq.continuous_iff]
      have hfun : ψ ∘ Circle.exp = fun t => φ (a * t / (2 * Real.pi)) := funext hψ_exp
      rw [hfun]
      exact hφ_cont.comp ((continuous_const.mul continuous_id).div_const _)
    have hψ_mul : ∀ z₁ z₂ : Circle, ψ (z₁ * z₂) = ψ z₁ * ψ z₂ := by
      intro z₁ z₂
      obtain ⟨t₁, rfl⟩ := Circle.exp_surjective z₁
      obtain ⟨t₂, rfl⟩ := Circle.exp_surjective z₂
      rw [← Circle.exp_add, hψ_exp, hψ_exp, hψ_exp, ← hφ_add]
      congr 1; ring
    have hψ_one : ψ 1 = 1 := by
      rw [← Circle.exp_zero, hψ_exp]; simp [hφ0]
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro z₁ z₂ heq
        obtain ⟨t₁, rfl⟩ := Circle.exp_surjective z₁
        obtain ⟨t₂, rfl⟩ := Circle.exp_surjective z₂
        rw [hψ_exp, hψ_exp] at heq
        have hdiff1 : φ (a * (t₁ - t₂) / (2 * Real.pi)) = 1 := by
          have : a * (t₁ - t₂) / (2 * Real.pi) = a * t₁ / (2 * Real.pi) - a * t₂ / (2 * Real.pi) := by ring
          rw [this, hφ_sub, heq, mul_inv_cancel]
        obtain ⟨m, hm⟩ := (hK_eq_Za _).mp hdiff1
        have ht_eq : t₁ = t₂ + (m : ℝ) * (2 * Real.pi) := by
          have h1 : a * (t₁ - t₂) = (m : ℝ) * a * (2 * Real.pi) := by
            have := congr_arg (· * (2 * Real.pi)) hm
            rwa [div_mul_cancel₀ _ h2pi_pos.ne'] at this
          have h2 : t₁ - t₂ = (m : ℝ) * (2 * Real.pi) :=
            mul_left_cancel₀ ha_pos.ne' (by linarith)
          linarith
        exact Circle.exp_eq_exp.mpr ⟨m, ht_eq⟩
      · intro y
        obtain ⟨s, rfl⟩ := hφ_surj y
        refine ⟨Circle.exp (2 * Real.pi * s / a), ?_⟩
        rw [hψ_exp]
        congr 1; field_simp [ha_pos.ne', h2pi_pos.ne']
    let eHom : Circle →* H :=
      { toFun := ψ
        map_one' := hψ_one
        map_mul' := hψ_mul }
    let eMul : Circle ≃* H :=
      MulEquiv.ofBijective eHom hψ_bij
    let eHomeo : Circle ≃ₜ H := hψ_cont.homeoOfEquivCompactToT2 (f := eMul.toEquiv)
    let eTop : Circle ≃ₜ* H :=
      { toMulEquiv := eMul
        continuous_toFun := eHomeo.continuous_toFun
        continuous_invFun := eHomeo.continuous_invFun }
    exact ⟨eTop.symm⟩

end

end OMA.P_Hilbert5_R2_H1

theorem OMA.solution : OMA.R_Hilbert5_hilbert_fifth_problem_R2.H1 := by
  intro H _ _ _ _ _ _
  open OMA.P_Hilbert5_R2_H1 in
  obtain ⟨e, R, hR, h1_src, he1, htgt⟩ := exists_real_chart_one H
  obtain ⟨ε, hε_pos, hεR, hmul_ε, hinv_ε⟩ := exists_small_nbhd_radius e hR h1_src he1 htgt
  have htgt_ε : Set.Ioo (-ε) ε ⊆ e.target := fun t ht => htgt ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨δ, hδ_pos, hδε, hmul_δ, hinv_δ⟩ := exists_small_nbhd_radius e hε_pos h1_src he1 htgt_ε
  obtain ⟨φ, hφ0, hφ_add, hφ_cont, hφ_open, hφ_surj, hφ_inj⟩ :=
    exists_real_param e hδ_pos hδε hεR h1_src he1 htgt hmul_ε hinv_ε hmul_δ hinv_δ
  exact classify_of_real_param φ hφ0 hφ_add hφ_cont hφ_open hφ_surj hφ_inj
