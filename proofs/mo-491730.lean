import OMAStatements.S_mo_491730

open OMA.S_mo_491730
open scoped Manifold Topology

namespace OMA.P_mo_491730

/-! ### 1. Conformal factor and Riemannian metric on `ℝ × ℝ` -/

noncomputable def confF (u : ℝ) : ℝ := 19 + Real.exp (20 * (1 - u))

noncomputable def confF' (u : ℝ) : ℝ := -20 * Real.exp (20 * (1 - u))

noncomputable def confF'' (u : ℝ) : ℝ := 400 * Real.exp (20 * (1 - u))

lemma confF_ge (u : ℝ) : 19 ≤ confF u := by
  unfold confF
  linarith [Real.exp_pos (20 * (1 - u))]

lemma confF_pos (u : ℝ) : 0 < confF u := by
  linarith [confF_ge u]

lemma confF_one : confF 1 = 20 := by
  unfold confF
  norm_num

lemma confF'_one : confF' 1 = -20 := by
  unfold confF'
  norm_num

lemma confF''_one : confF'' 1 = 400 := by
  unfold confF''
  norm_num

lemma hasDerivAt_confF (u : ℝ) : HasDerivAt confF (confF' u) u := by
  unfold confF confF'
  have h1 : HasDerivAt (fun x : ℝ => 20 * (1 - x)) (-20) u :=
    (((hasDerivAt_id' u).const_sub (1 : ℝ)).const_mul (20 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (20 * (1 - x)))
      (Real.exp (20 * (1 - u)) * (-20)) u := h1.exp
  have h3 := (hasDerivAt_const u (19 : ℝ)).add h2
  exact h3.congr_deriv (by ring)

lemma hasDerivAt_confF' (u : ℝ) : HasDerivAt confF' (confF'' u) u := by
  unfold confF' confF''
  have h1 : HasDerivAt (fun x : ℝ => 20 * (1 - x)) (-20) u :=
    (((hasDerivAt_id' u).const_sub (1 : ℝ)).const_mul (20 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (20 * (1 - x)))
      (Real.exp (20 * (1 - u)) * (-20)) u := h1.exp
  have h3 := h2.const_mul (-20 : ℝ)
  exact h3.congr_deriv (by ring)

lemma contDiff_confF : ContDiff ℝ ⊤ confF := by
  unfold confF
  fun_prop

lemma confF_anti {u v : ℝ} (h : u ≤ v) : confF v ≤ confF u := by
  unfold confF
  gcongr

lemma confF_quarter_gt : (32768 : ℝ) < confF (1 / 4) := by
  unfold confF
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hexp15 : (32768 : ℝ) ≤ Real.exp 15 := by
    have hpow : ((2 : ℝ) ^ (15 : ℕ)) ≤ (Real.exp 1) ^ (15 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hexp1 15
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    exact hpow
  have harg : (20 : ℝ) * (1 - 1 / 4) = 15 := by norm_num
  rw [harg]
  linarith

noncomputable def euclBilin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => u.1 * v.1 + u.2 * v.2)
    (fun u₁ u₂ v => by dsimp; ring)
    (fun c u v => by dsimp; ring)
    (fun u v₁ v₂ => by dsimp; ring)
    (fun c u v => by dsimp; ring)

lemma contMDiffOn_prod_iff {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {s : Set (E × F)} :
    ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ⊤ f s ↔ ContDiffOn ℝ ⊤ f s := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contMDiffOn_iff_contDiffOn

lemma contMDiff_prod_iff {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ⊤ f ↔ ContDiff ℝ ⊤ f := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contMDiff_iff_contDiff

noncomputable def metricG : RiemannianMetric (ℝ × ℝ) (ℝ × ℝ) where
  g x := confF (x.1 ^ 2 + x.2 ^ 2) • euclBilin
  symm x u v := by
    change confF (x.1 ^ 2 + x.2 ^ 2) * (u.1 * v.1 + u.2 * v.2) =
      confF (x.1 ^ 2 + x.2 ^ 2) * (v.1 * u.1 + v.2 * u.2)
    ring
  pos x v hv := by
    change 0 < confF (x.1 ^ 2 + x.2 ^ 2) * (v.1 * v.1 + v.2 * v.2)
    have hf : 0 < confF (x.1 ^ 2 + x.2 ^ 2) := confF_pos _
    have hv' : 0 < v.1 * v.1 + v.2 * v.2 := by
      rcases v with ⟨v1, v2⟩
      by_contra hle
      push Not at hle
      have h1 : v1 = 0 := by nlinarith
      have h2 : v2 = 0 := by nlinarith
      exact hv (Prod.ext h1 h2)
    exact mul_pos hf hv'
  smooth := by
    let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
      confF (p.1.1 ^ 2 + p.1.2 ^ 2) * (p.2.1 * p.2.1 + p.2.2 * p.2.2)
    have hF_diff : ContDiff ℝ ⊤ F := by
      dsimp [F]
      have h1 : ContDiff ℝ ⊤ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 ^ 2 + p.1.2 ^ 2) := by
        fun_prop
      have h2 : ContDiff ℝ ⊤ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1 * p.2.1 + p.2.2 * p.2.2) := by
        fun_prop
      exact (contDiff_confF.comp h1).mul h2
    have htb : Continuous (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ) :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) → ModelProd (ℝ × ℝ) (ℝ × ℝ)) :=
      Homeomorph.continuous _
    have hcont : Continuous (fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) =>
        (confF (p.proj.1 ^ 2 + p.proj.2 ^ 2) • euclBilin) p.2 p.2) :=
      hF_diff.continuous.comp htb
    rw [contMDiff_iff]
    refine ⟨hcont, fun x y => ?_⟩
    refine hF_diff.contDiffOn.congr fun p _ => ?_
    simp only [Function.comp_def, mfld_simps, LinearMap.smul_apply, smul_eq_mul, euclBilin,
      LinearMap.mk₂_apply, F]
    rfl

lemma metricG_apply (x u v : ℝ × ℝ) :
    metricG.g x u v = confF (x.1 ^ 2 + x.2 ^ 2) * (u.1 * v.1 + u.2 * v.2) := rfl

lemma curveVelocityWithin_eq_derivWithin (γ : ℝ → ℝ × ℝ) (s : Set ℝ) (t : ℝ) :
    curveVelocityWithin (E := ℝ × ℝ) (M := ℝ × ℝ) γ s t = derivWithin γ s t := by
  unfold curveVelocityWithin
  rw [mfderivWithin_eq_fderivWithin]
  rfl

lemma curveLength_eq (γ : ℝ → ℝ × ℝ) (a b : ℝ) :
    curveLength (ℝ × ℝ) (ℝ × ℝ) metricG γ a b =
      ∫ t in a..b, Real.sqrt
        (confF ((γ t).1 ^ 2 + (γ t).2 ^ 2) *
          ((derivWithin γ (Set.uIcc a b) t).1 ^ 2 + (derivWithin γ (Set.uIcc a b) t).2 ^ 2)) := by
  unfold curveLength
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [curveVelocityWithin_eq_derivWithin, metricG_apply]
  congr 1
  ring

lemma curveEnergy_eq (γ : ℝ → ℝ × ℝ) (a b : ℝ) :
    curveEnergy (ℝ × ℝ) (ℝ × ℝ) metricG γ a b =
      (1 / 2 : ℝ) * ∫ t in a..b,
        confF ((γ t).1 ^ 2 + (γ t).2 ^ 2) *
          ((derivWithin γ (Set.uIcc a b) t).1 ^ 2 + (derivWithin γ (Set.uIcc a b) t).2 ^ 2) := by
  unfold curveEnergy
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [curveVelocityWithin_eq_derivWithin, metricG_apply]
  ring

/-! ### 2. Completeness of `metricG` -/

lemma curveLength_ge_four_dist (γ : ℝ → ℝ × ℝ)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ⊤ γ (Set.Icc 0 1)) :
    4 * dist (γ 0) (γ 1) ≤ curveLength (ℝ × ℝ) (ℝ × ℝ) metricG γ 0 1 := by
  rw [contMDiffOn_iff_contDiffOn] at hγ
  rw [curveLength_eq]
  have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le (by norm_num)
  rw [hu]
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (derivWithin γ (Set.Icc 0 1) t) (Set.Icc 0 1) t := by
    intro t ht
    exact (hγ.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hcont_d : ContinuousOn (derivWithin γ (Set.Icc 0 1)) (Set.Icc 0 1) := by
    have hf := hγ.fderivWithin (m := ⊤) (uniqueDiffOn_Icc (by norm_num)) (by simp)
    have h1 : ContinuousOn (fun t => fderivWithin ℝ γ (Set.Icc 0 1) t 1) (Set.Icc 0 1) :=
      hf.continuousOn.clm_apply continuousOn_const
    exact h1.congr fun t _ => rfl
  have hcont_int : ContinuousOn (fun t => Real.sqrt
      (confF ((γ t).1 ^ 2 + (γ t).2 ^ 2) *
        ((derivWithin γ (Set.Icc 0 1) t).1 ^ 2 + (derivWithin γ (Set.Icc 0 1) t).2 ^ 2)))
      (Set.Icc 0 1) := by
    refine Real.continuous_sqrt.comp_continuousOn ?_
    refine (contDiff_confF.continuous.comp_continuousOn ?_).mul ?_
    · exact ((continuous_fst.comp_continuousOn hγ.continuousOn).pow 2).add
        ((continuous_snd.comp_continuousOn hγ.continuousOn).pow 2)
    · exact ((continuous_fst.comp_continuousOn hcont_d).pow 2).add
        ((continuous_snd.comp_continuousOn hcont_d).pow 2)
  have h_comp : ∀ (π : ℝ × ℝ →L[ℝ] ℝ)
      (hπ : ∀ v : ℝ × ℝ, |π v| ≤ Real.sqrt (v.1 ^ 2 + v.2 ^ 2)),
      4 * |π (γ 1) - π (γ 0)| ≤
        ∫ t in (0 : ℝ)..1, Real.sqrt
          (confF ((γ t).1 ^ 2 + (γ t).2 ^ 2) *
            ((derivWithin γ (Set.Icc 0 1) t).1 ^ 2 + (derivWithin γ (Set.Icc 0 1) t).2 ^ 2)) := by
    intro π hπ
    have hftc : ∫ t in (0 : ℝ)..1, π (derivWithin γ (Set.Icc 0 1) t) = π (γ 1) - π (γ 0) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
        (π.continuous.comp_continuousOn hγ.continuousOn) ?_
        ((π.continuous.comp_continuousOn hcont_d).intervalIntegrable_of_Icc (by norm_num))
      intro t ht
      have hdt := (hdiff t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
      exact π.hasFDerivAt.comp_hasDerivAt t hdt
    have habs : |π (γ 1) - π (γ 0)| ≤ ∫ t in (0 : ℝ)..1, |π (derivWithin γ (Set.Icc 0 1) t)| := by
      rw [← hftc]
      exact intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    have hmul : 4 * ∫ t in (0 : ℝ)..1, |π (derivWithin γ (Set.Icc 0 1) t)| =
        ∫ t in (0 : ℝ)..1, 4 * |π (derivWithin γ (Set.Icc 0 1) t)| := by
      rw [← intervalIntegral.integral_const_mul]
    have hmono : ∫ t in (0 : ℝ)..1, 4 * |π (derivWithin γ (Set.Icc 0 1) t)| ≤
        ∫ t in (0 : ℝ)..1, Real.sqrt
          (confF ((γ t).1 ^ 2 + (γ t).2 ^ 2) *
            ((derivWithin γ (Set.Icc 0 1) t).1 ^ 2 + (derivWithin γ (Set.Icc 0 1) t).2 ^ 2)) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((continuousOn_const.mul (continuous_abs.comp_continuousOn
          (π.continuous.comp_continuousOn hcont_d))).intervalIntegrable_of_Icc (by norm_num))
        (hcont_int.intervalIntegrable_of_Icc (by norm_num)) ?_
      intro t _
      have h1 : 4 * |π (derivWithin γ (Set.Icc 0 1) t)| ≤
          4 * Real.sqrt ((derivWithin γ (Set.Icc 0 1) t).1 ^ 2 +
            (derivWithin γ (Set.Icc 0 1) t).2 ^ 2) := by
        gcongr
        exact hπ _
      have h2 : (4 : ℝ) ≤ Real.sqrt (confF ((γ t).1 ^ 2 + (γ t).2 ^ 2)) := by
        rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
        exact Real.sqrt_le_sqrt (by linarith [confF_ge ((γ t).1 ^ 2 + (γ t).2 ^ 2)])
      calc 4 * |π (derivWithin γ (Set.Icc 0 1) t)|
          ≤ 4 * Real.sqrt ((derivWithin γ (Set.Icc 0 1) t).1 ^ 2 +
              (derivWithin γ (Set.Icc 0 1) t).2 ^ 2) := h1
        _ ≤ Real.sqrt (confF ((γ t).1 ^ 2 + (γ t).2 ^ 2)) *
              Real.sqrt ((derivWithin γ (Set.Icc 0 1) t).1 ^ 2 +
                (derivWithin γ (Set.Icc 0 1) t).2 ^ 2) := by
            gcongr
        _ = Real.sqrt (confF ((γ t).1 ^ 2 + (γ t).2 ^ 2) *
              ((derivWithin γ (Set.Icc 0 1) t).1 ^ 2 +
                (derivWithin γ (Set.Icc 0 1) t).2 ^ 2)) := by
            rw [← Real.sqrt_mul (le_of_lt (confF_pos _))]
    linarith
  have hfst := h_comp (ContinuousLinearMap.fst ℝ ℝ ℝ) (fun v => by
    simp only [ContinuousLinearMap.coe_fst']
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith))
  have hsnd := h_comp (ContinuousLinearMap.snd ℝ ℝ ℝ) (fun v => by
    simp only [ContinuousLinearMap.coe_snd']
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith))
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rw [abs_sub_comm (γ 0).1 (γ 1).1, abs_sub_comm (γ 0).2 (γ 1).2]
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hfst hsnd
  rw [mul_max_of_nonneg _ _ (by norm_num)]
  exact max_le hfst hsnd

lemma riemannianDist_ge_four_dist (x y : ℝ × ℝ) :
    4 * dist x y ≤ riemannianDist (ℝ × ℝ) (ℝ × ℝ) metricG x y := by
  unfold riemannianDist
  refine le_csInf ?_ ?_
  · refine ⟨curveLength (ℝ × ℝ) (ℝ × ℝ) metricG (fun t => (1 - t) • x + t • y) 0 1,
      fun t => (1 - t) • x + t • y, ?_, ?_, ?_, rfl⟩
    · rw [contMDiffOn_iff_contDiffOn]
      exact (ContDiff.add ((contDiff_const.sub contDiff_id).smul contDiff_const)
        (contDiff_id.smul contDiff_const)).contDiffOn
    · simp
    · simp
  · rintro L ⟨γ, hγ, h0, h1, rfl⟩
    rw [← h0, ← h1]
    exact curveLength_ge_four_dist γ hγ

lemma metricG_complete : IsCompleteRiemannian (ℝ × ℝ) (ℝ × ℝ) metricG := by
  intro seq hcauchy
  have hseq : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (4 * ε) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := riemannianDist_ge_four_dist (seq m) (seq n)
    have h2 := hN m hm n hn
    linarith
  exact cauchySeq_tendsto_of_complete hseq

/-! ### 3. Smooth calculus on a compact rectangle -/

noncomputable def rectS (a b c d : ℝ) (H : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  fderivWithin ℝ H (Set.Icc a b ×ˢ Set.Icc c d) p (1, 0)

noncomputable def rectT (a b c d : ℝ) (H : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  fderivWithin ℝ H (Set.Icc a b ×ˢ Set.Icc c d) p (0, 1)

lemma uniqueDiffOn_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    UniqueDiffOn ℝ (Set.Icc a b ×ˢ Set.Icc c d) :=
  (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hcd)

lemma contDiffOn_rectS {a b c d : ℝ} (hab : a < b) (hcd : c < d) {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContDiffOn ℝ ⊤ (rectS a b c d H) (Set.Icc a b ×ˢ Set.Icc c d) := by
  have hf := hH.fderivWithin (m := ⊤) (uniqueDiffOn_rect hab hcd) (by simp)
  exact hf.clm_apply contDiffOn_const

lemma contDiffOn_rectT {a b c d : ℝ} (hab : a < b) (hcd : c < d) {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContDiffOn ℝ ⊤ (rectT a b c d H) (Set.Icc a b ×ˢ Set.Icc c d) := by
  have hf := hH.fderivWithin (m := ⊤) (uniqueDiffOn_rect hab hcd) (by simp)
  exact hf.clm_apply contDiffOn_const

lemma rect_hasDerivWithinAt_s {a b c d : ℝ} {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc a b ×ˢ Set.Icc c d))
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc c d) :
    HasDerivWithinAt (fun u => H (u, t)) (rectS a b c d H (s, t)) (Set.Icc a b) s := by
  have h1 : HasFDerivWithinAt H (fderivWithin ℝ H (Set.Icc a b ×ˢ Set.Icc c d) (s, t))
      (Set.Icc a b ×ˢ Set.Icc c d) (s, t) :=
    (hH.differentiableOn (by simp) (s, t) ⟨hs, ht⟩).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun u : ℝ => (u, t)) (1, 0) (Set.Icc a b) s :=
    (hasDerivWithinAt_id s (Set.Icc a b)).prodMk (hasDerivWithinAt_const s (Set.Icc a b) t)
  have hmaps : Set.MapsTo (fun u : ℝ => (u, t)) (Set.Icc a b) (Set.Icc a b ×ˢ Set.Icc c d) :=
    fun u hu => ⟨hu, ht⟩
  exact h1.comp_hasDerivWithinAt s h2 hmaps

lemma rect_hasDerivAt_s {a b c d : ℝ} {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc a b ×ˢ Set.Icc c d))
    {s t : ℝ} (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Icc c d) :
    HasDerivAt (fun u => H (u, t)) (rectS a b c d H (s, t)) s :=
  (rect_hasDerivWithinAt_s hH (Set.Ioo_subset_Icc_self hs) ht).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)

lemma rect_hasDerivWithinAt_t {a b c d : ℝ} {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc a b ×ˢ Set.Icc c d))
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc c d) :
    HasDerivWithinAt (fun u => H (s, u)) (rectT a b c d H (s, t)) (Set.Icc c d) t := by
  have h1 : HasFDerivWithinAt H (fderivWithin ℝ H (Set.Icc a b ×ˢ Set.Icc c d) (s, t))
      (Set.Icc a b ×ˢ Set.Icc c d) (s, t) :=
    (hH.differentiableOn (by simp) (s, t) ⟨hs, ht⟩).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun u : ℝ => (s, u)) (0, 1) (Set.Icc c d) t :=
    (hasDerivWithinAt_const t (Set.Icc c d) s).prodMk (hasDerivWithinAt_id t (Set.Icc c d))
  have hmaps : Set.MapsTo (fun u : ℝ => (s, u)) (Set.Icc c d) (Set.Icc a b ×ˢ Set.Icc c d) :=
    fun u hu => ⟨hs, hu⟩
  exact h1.comp_hasDerivWithinAt t h2 hmaps

lemma rect_hasDerivAt_t {a b c d : ℝ} {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc a b ×ˢ Set.Icc c d))
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Ioo c d) :
    HasDerivAt (fun u => H (s, u)) (rectT a b c d H (s, t)) t :=
  (rect_hasDerivWithinAt_t hH hs (Set.Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

lemma rect_derivWithin_t_eq {a b c d : ℝ} (hcd : c < d) {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc a b ×ˢ Set.Icc c d))
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc c d) :
    derivWithin (fun u => H (s, u)) (Set.Icc c d) t = rectT a b c d H (s, t) :=
  (rect_hasDerivWithinAt_t hH hs ht).derivWithin (uniqueDiffOn_Icc hcd t ht)

lemma rect_fderivWithin_eq_fderiv_interior {a b c d : ℝ} {H : ℝ × ℝ → ℝ × ℝ}
    {s t : ℝ} (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo c d) :
    fderivWithin ℝ H (Set.Icc a b ×ˢ Set.Icc c d) (s, t) = fderiv ℝ H (s, t) := by
  have hmem : Set.Icc a b ×ˢ Set.Icc c d ∈ 𝓝 (s, t) :=
    prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) (Icc_mem_nhds ht.1 ht.2)
  exact fderivWithin_of_mem_nhds hmem

lemma rect_symm_mixed {a b c d : ℝ} {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc a b ×ˢ Set.Icc c d))
    {s t : ℝ} (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo c d) :
    rectS a b c d (rectT a b c d H) (s, t) = rectT a b c d (rectS a b c d H) (s, t) := by
  have hmem : Set.Icc a b ×ˢ Set.Icc c d ∈ 𝓝 (s, t) :=
    prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) (Icc_mem_nhds ht.1 ht.2)
  have hHat : ContDiffAt ℝ ⊤ H (s, t) := hH.contDiffAt hmem
  have hsymm := hHat.isSymmSndFDerivAt (n := (⊤ : WithTop ℕ∞)) (by simp) (1, 0) (0, 1)
  have heqS : rectS a b c d H =ᶠ[𝓝 (s, t)] fun p => fderiv ℝ H p (1, 0) := by
    filter_upwards [eventually_nhds_iff.mpr
      ⟨Set.Ioo a b ×ˢ Set.Ioo c d,
        fun p hp => rect_fderivWithin_eq_fderiv_interior (H := H) hp.1 hp.2,
        isOpen_Ioo.prod isOpen_Ioo, ⟨hs, ht⟩⟩] with p hp
    dsimp only [rectS]
    rw [hp]
  have heqT : rectT a b c d H =ᶠ[𝓝 (s, t)] fun p => fderiv ℝ H p (0, 1) := by
    filter_upwards [eventually_nhds_iff.mpr
      ⟨Set.Ioo a b ×ˢ Set.Ioo c d,
        fun p hp => rect_fderivWithin_eq_fderiv_interior (H := H) hp.1 hp.2,
        isOpen_Ioo.prod isOpen_Ioo, ⟨hs, ht⟩⟩] with p hp
    dsimp only [rectT]
    rw [hp]
  have hfS : fderivWithin ℝ (rectT a b c d H) (Set.Icc a b ×ˢ Set.Icc c d) (s, t) =
      fderiv ℝ (fun p => fderiv ℝ H p (0, 1)) (s, t) := by
    rw [rect_fderivWithin_eq_fderiv_interior hs ht, heqT.fderiv_eq]
  have hfT : fderivWithin ℝ (rectS a b c d H) (Set.Icc a b ×ˢ Set.Icc c d) (s, t) =
      fderiv ℝ (fun p => fderiv ℝ H p (1, 0)) (s, t) := by
    rw [rect_fderivWithin_eq_fderiv_interior hs ht, heqS.fderiv_eq]
  have hfd : DifferentiableAt ℝ (fderiv ℝ H) (s, t) :=
    (hHat.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h1 : fderiv ℝ (fun p => fderiv ℝ H p (0, 1)) (s, t) (1, 0) =
      fderiv ℝ (fderiv ℝ H) (s, t) (1, 0) (0, 1) := by
    have := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) (s, t))).fderiv
    rw [this]
    simp
  have h2 : fderiv ℝ (fun p => fderiv ℝ H p (1, 0)) (s, t) (0, 1) =
      fderiv ℝ (fderiv ℝ H) (s, t) (0, 1) (1, 0) := by
    have := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) (s, t))).fderiv
    rw [this]
    simp
  change fderivWithin ℝ (rectT a b c d H) (Set.Icc a b ×ˢ Set.Icc c d) (s, t) (1, 0) =
    fderivWithin ℝ (rectS a b c d H) (Set.Icc a b ×ˢ Set.Icc c d) (s, t) (0, 1)
  rw [hfS, hfT, h1, h2]
  exact hsymm

lemma rectS_eq_zero_of_const {a b c d : ℝ} {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc a b ×ˢ Set.Icc c d))
    {t : ℝ} (ht : t ∈ Set.Icc c d) {p₀ : ℝ × ℝ}
    (hconst : ∀ s ∈ Set.Icc a b, H (s, t) = p₀)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    rectS a b c d H (s, t) = 0 := by
  have hd1 := rect_hasDerivAt_s hH hs ht
  have hd2 : HasDerivAt (fun u => H (u, t)) 0 s := by
    have hcongr : (fun u => H (u, t)) =ᶠ[𝓝 s] fun _ => p₀ := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
      exact hconst u hu
    exact (hasDerivAt_const s p₀).congr_of_eventuallyEq hcongr
  exact hd1.unique hd2

lemma rectSS_eq_zero_of_const {a b c d : ℝ} (hab : a < b) (hcd : c < d) {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc a b ×ˢ Set.Icc c d))
    {t : ℝ} (ht : t ∈ Set.Icc c d) {p₀ : ℝ × ℝ}
    (hconst : ∀ s ∈ Set.Icc a b, H (s, t) = p₀)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    rectS a b c d (rectS a b c d H) (s, t) = 0 := by
  have hS := contDiffOn_rectS hab hcd hH
  have hd1 := rect_hasDerivAt_s hS hs ht
  have hd2 : HasDerivAt (fun u => rectS a b c d H (u, t)) 0 s := by
    have hcongr : (fun u => rectS a b c d H (u, t)) =ᶠ[𝓝 s] fun _ => (0 : ℝ × ℝ) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      exact rectS_eq_zero_of_const hH ht hconst hu
    exact (hasDerivAt_const s (0 : ℝ × ℝ)).congr_of_eventuallyEq hcongr
  exact hd1.unique hd2

lemma continuousOn_slice {a b c d : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d))
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    ContinuousOn (fun t => F (s, t)) (Set.Icc c d) :=
  hF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hs, ht⟩)

lemma exists_bound_on_rect {a b c d : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    ∃ C : ℝ, ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, ‖F (s, t)‖ ≤ C := by
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF
  exact ⟨C, fun s hs t ht => hC (s, t) ⟨hs, ht⟩⟩

lemma continuousOn_integral_rect {a b c d : ℝ} (hcd_le : c ≤ d) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun s => ∫ t in c..d, F (s, t)) (Set.Icc a b) := by
  intro s₀ hs₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases hcd : c = d
  · subst hcd
    exact ⟨1, zero_lt_one, fun s _ _ => by simp [hε]⟩
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  have hlen : 0 < |d - c| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hcd))
  obtain ⟨δ, hδ, hδ_spec⟩ := huc (ε / (2 * |d - c|)) (by positivity)
  refine ⟨δ, hδ, fun s hs hdist => ?_⟩
  have hint1 : IntervalIntegrable (fun t => F (s, t)) MeasureTheory.volume c d :=
    (hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨hs, ht⟩)).intervalIntegrable_of_Icc hcd_le
  have hint2 : IntervalIntegrable (fun t => F (s₀, t)) MeasureTheory.volume c d :=
    (hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨hs₀, ht⟩)).intervalIntegrable_of_Icc hcd_le
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint1 hint2]
  have hbound : ‖∫ t in c..d, (F (s, t) - F (s₀, t))‖ ≤ (ε / (2 * |d - c|)) * |d - c| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    have ht' : t ∈ Set.Icc c d := by
      rw [Set.uIoc_of_le hcd_le] at ht
      exact Set.Ioc_subset_Icc_self ht
    have hdp : dist (s, t) (s₀, t) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hdist
    have hlt := hδ_spec (s, t) ⟨hs, ht'⟩ (s₀, t) ⟨hs₀, ht'⟩ hdp
    rw [Real.dist_eq] at hlt
    exact le_of_lt hlt
  have hval : (ε / (2 * |d - c|)) * |d - c| = ε / 2 := by
    field_simp
  rw [Real.norm_eq_abs] at hbound
  linarith

/-! ### 4. Semicircular geodesics -/

noncomputable def semiGamma (σ : ℝ) (t : ℝ) : ℝ × ℝ :=
  (Real.cos (Real.pi * t), σ * Real.sin (Real.pi * t))

lemma hasDerivAt_semiGamma (σ t : ℝ) :
    HasDerivAt (semiGamma σ) (-Real.pi * Real.sin (Real.pi * t), σ * Real.pi * Real.cos (Real.pi * t)) t := by
  unfold semiGamma
  have hmul : HasDerivAt (fun u => Real.pi * u) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have h1 : HasDerivAt (fun u => Real.cos (Real.pi * u)) (-Real.sin (Real.pi * t) * Real.pi) t :=
    hmul.cos
  have h2 : HasDerivAt (fun u => σ * Real.sin (Real.pi * u)) (σ * (Real.cos (Real.pi * t) * Real.pi)) t :=
    (hmul.sin).const_mul σ
  exact (h1.prodMk h2).congr_deriv (Prod.ext (by ring) (by ring))

lemma contDiff_semiGamma (σ : ℝ) : ContDiff ℝ ⊤ (semiGamma σ) := by
  unfold semiGamma
  fun_prop

lemma semiGamma_norm_sq {σ : ℝ} (hσ : σ ^ 2 = 1) (t : ℝ) :
    (semiGamma σ t).1 ^ 2 + (semiGamma σ t).2 ^ 2 = 1 := by
  unfold semiGamma
  calc Real.cos (Real.pi * t) ^ 2 + (σ * Real.sin (Real.pi * t)) ^ 2
      = Real.cos (Real.pi * t) ^ 2 + σ ^ 2 * Real.sin (Real.pi * t) ^ 2 := by ring
    _ = Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2 := by rw [hσ, one_mul]
    _ = 1 := Real.cos_sq_add_sin_sq _

lemma derivWithin_semiGamma {σ : ℝ} {a b : ℝ} (hab : a < b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    derivWithin (semiGamma σ) (Set.Icc a b) t =
      (-Real.pi * Real.sin (Real.pi * t), σ * Real.pi * Real.cos (Real.pi * t)) :=
  (hasDerivAt_semiGamma σ t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)

lemma semiGamma_speed_sq {σ : ℝ} (hσ : σ ^ 2 = 1) (t : ℝ) :
    (-Real.pi * Real.sin (Real.pi * t)) ^ 2 + (σ * Real.pi * Real.cos (Real.pi * t)) ^ 2 =
      Real.pi ^ 2 := by
  calc (-Real.pi * Real.sin (Real.pi * t)) ^ 2 + (σ * Real.pi * Real.cos (Real.pi * t)) ^ 2
      = Real.pi ^ 2 * (Real.sin (Real.pi * t) ^ 2 + σ ^ 2 * Real.cos (Real.pi * t) ^ 2) := by ring
    _ = Real.pi ^ 2 * (Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) := by rw [hσ, one_mul]
    _ = Real.pi ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

lemma curveLength_semiGamma {σ : ℝ} (hσ : σ ^ 2 = 1) :
    curveLength (ℝ × ℝ) (ℝ × ℝ) metricG (semiGamma σ) 0 1 = Real.sqrt 20 * Real.pi := by
  rw [curveLength_eq, Set.uIcc_of_le (by norm_num)]
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      Real.sqrt (confF ((semiGamma σ t).1 ^ 2 + (semiGamma σ t).2 ^ 2) *
        ((derivWithin (semiGamma σ) (Set.Icc 0 1) t).1 ^ 2 +
          (derivWithin (semiGamma σ) (Set.Icc 0 1) t).2 ^ 2)) =
      Real.sqrt 20 * Real.pi := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [semiGamma_norm_sq hσ t, confF_one, derivWithin_semiGamma (by norm_num) ht,
      semiGamma_speed_sq hσ t, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (le_of_lt Real.pi_pos)]
  rw [intervalIntegral.integral_congr hcongr]
  simp

lemma curveEnergy_semiGamma {σ : ℝ} (hσ : σ ^ 2 = 1) :
    curveEnergy (ℝ × ℝ) (ℝ × ℝ) metricG (semiGamma σ) 0 1 = 10 * Real.pi ^ 2 := by
  rw [curveEnergy_eq, Set.uIcc_of_le (by norm_num)]
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      confF ((semiGamma σ t).1 ^ 2 + (semiGamma σ t).2 ^ 2) *
        ((derivWithin (semiGamma σ) (Set.Icc 0 1) t).1 ^ 2 +
          (derivWithin (semiGamma σ) (Set.Icc 0 1) t).2 ^ 2) =
      20 * Real.pi ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [semiGamma_norm_sq hσ t, confF_one, derivWithin_semiGamma (by norm_num) ht,
      semiGamma_speed_sq hσ t]
  rw [intervalIntegral.integral_congr hcongr]
  simp
  ring

/-! ### 5. First and second variation of energy along `semiGamma σ` -/

noncomputable def energyIntegrand (t₀ : ℝ) (H : ℝ × ℝ → ℝ × ℝ) (s t : ℝ) : ℝ :=
  confF ((H (s, t)).1 ^ 2 + (H (s, t)).2 ^ 2) *
    ((rectT (-1) 1 0 t₀ H (s, t)).1 ^ 2 + (rectT (-1) 1 0 t₀ H (s, t)).2 ^ 2)

noncomputable def energyIntegrandS (t₀ : ℝ) (H : ℝ × ℝ → ℝ × ℝ) (s t : ℝ) : ℝ :=
  let p := H (s, t)
  let ps := rectS (-1) 1 0 t₀ H (s, t)
  let pt := rectT (-1) 1 0 t₀ H (s, t)
  let pts := rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (s, t)
  confF' (p.1 ^ 2 + p.2 ^ 2) * (2 * (p.1 * ps.1 + p.2 * ps.2)) * (pt.1 ^ 2 + pt.2 ^ 2) +
    confF (p.1 ^ 2 + p.2 ^ 2) * (2 * (pt.1 * pts.1 + pt.2 * pts.2))

noncomputable def energyIntegrandSS (t₀ : ℝ) (H : ℝ × ℝ → ℝ × ℝ) (s t : ℝ) : ℝ :=
  let p := H (s, t)
  let ps := rectS (-1) 1 0 t₀ H (s, t)
  let pt := rectT (-1) 1 0 t₀ H (s, t)
  let pss := rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) (s, t)
  let pts := rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (s, t)
  let ptss := rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H)) (s, t)
  let u := p.1 ^ 2 + p.2 ^ 2
  let us := 2 * (p.1 * ps.1 + p.2 * ps.2)
  let uss := 2 * (ps.1 ^ 2 + ps.2 ^ 2 + p.1 * pss.1 + p.2 * pss.2)
  let v := pt.1 ^ 2 + pt.2 ^ 2
  let vs := 2 * (pt.1 * pts.1 + pt.2 * pts.2)
  let vss := 2 * (pts.1 ^ 2 + pts.2 ^ 2 + pt.1 * ptss.1 + pt.2 * ptss.2)
  (confF'' u * us * us + confF' u * uss) * v + 2 * confF' u * us * vs + confF u * vss

lemma curveEnergy_eq_energyIntegrand {t₀ : ℝ} (ht₀ : 0 < t₀) {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀))
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    curveEnergy (ℝ × ℝ) (ℝ × ℝ) metricG (fun t => H (s, t)) 0 t₀ =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t₀, energyIntegrand t₀ H s t := by
  rw [curveEnergy_eq, Set.uIcc_of_le (le_of_lt ht₀)]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (le_of_lt ht₀)] at ht
  rw [rect_derivWithin_t_eq ht₀ hH hs ht]
  rfl

lemma hasDerivAt_energyIntegrand {t₀ : ℝ} (ht₀ : 0 < t₀) {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀))
    {s t : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) (ht : t ∈ Set.Icc 0 t₀) :
    HasDerivAt (fun u => energyIntegrand t₀ H u t) (energyIntegrandS t₀ H s t) s := by
  have hT := contDiffOn_rectT (by norm_num) ht₀ hH
  have hdH := rect_hasDerivAt_s hH hs ht
  have hdT := rect_hasDerivAt_s hT hs ht
  have hdH1 : HasDerivAt (fun u => (H (u, t)).1) (rectS (-1) 1 0 t₀ H (s, t)).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hdH
  have hdH2 : HasDerivAt (fun u => (H (u, t)).2) (rectS (-1) 1 0 t₀ H (s, t)).2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hdH
  have hdT1 : HasDerivAt (fun u => (rectT (-1) 1 0 t₀ H (u, t)).1)
      (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (s, t)).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hdT
  have hdT2 : HasDerivAt (fun u => (rectT (-1) 1 0 t₀ H (u, t)).2)
      (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (s, t)).2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hdT
  have hdu : HasDerivAt (fun u => (H (u, t)).1 ^ 2 + (H (u, t)).2 ^ 2)
      (2 * ((H (s, t)).1 * (rectS (-1) 1 0 t₀ H (s, t)).1 +
        (H (s, t)).2 * (rectS (-1) 1 0 t₀ H (s, t)).2)) s :=
    ((hdH1.pow 2).add (hdH2.pow 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have hdv : HasDerivAt (fun u => (rectT (-1) 1 0 t₀ H (u, t)).1 ^ 2 +
      (rectT (-1) 1 0 t₀ H (u, t)).2 ^ 2)
      (2 * ((rectT (-1) 1 0 t₀ H (s, t)).1 * (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (s, t)).1 +
        (rectT (-1) 1 0 t₀ H (s, t)).2 * (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (s, t)).2)) s :=
    ((hdT1.pow 2).add (hdT2.pow 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have hdf : HasDerivAt (fun u => confF ((H (u, t)).1 ^ 2 + (H (u, t)).2 ^ 2))
      (confF' ((H (s, t)).1 ^ 2 + (H (s, t)).2 ^ 2) *
        (2 * ((H (s, t)).1 * (rectS (-1) 1 0 t₀ H (s, t)).1 +
          (H (s, t)).2 * (rectS (-1) 1 0 t₀ H (s, t)).2))) s :=
    (hasDerivAt_confF _).comp s hdu
  exact (hdf.mul hdv).congr_deriv (by unfold energyIntegrandS; rfl)

lemma hasDerivAt_energyIntegrandS {t₀ : ℝ} (ht₀ : 0 < t₀) {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀))
    {s t : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) (ht : t ∈ Set.Icc 0 t₀) :
    HasDerivAt (fun u => energyIntegrandS t₀ H u t) (energyIntegrandSS t₀ H s t) s := by
  have hS := contDiffOn_rectS (by norm_num) ht₀ hH
  have hT := contDiffOn_rectT (by norm_num) ht₀ hH
  have hTS := contDiffOn_rectS (by norm_num) ht₀ hT
  have hdH := rect_hasDerivAt_s hH hs ht
  have hdS := rect_hasDerivAt_s hS hs ht
  have hdT := rect_hasDerivAt_s hT hs ht
  have hdTS := rect_hasDerivAt_s hTS hs ht
  have hdH1 : HasDerivAt (fun u => (H (u, t)).1) (rectS (-1) 1 0 t₀ H (s, t)).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hdH
  have hdH2 : HasDerivAt (fun u => (H (u, t)).2) (rectS (-1) 1 0 t₀ H (s, t)).2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hdH
  have hdS1 : HasDerivAt (fun u => (rectS (-1) 1 0 t₀ H (u, t)).1)
      (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) (s, t)).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hdS
  have hdS2 : HasDerivAt (fun u => (rectS (-1) 1 0 t₀ H (u, t)).2)
      (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) (s, t)).2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hdS
  have hdT1 : HasDerivAt (fun u => (rectT (-1) 1 0 t₀ H (u, t)).1)
      (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (s, t)).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hdT
  have hdT2 : HasDerivAt (fun u => (rectT (-1) 1 0 t₀ H (u, t)).2)
      (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (s, t)).2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hdT
  have hdTS1 : HasDerivAt (fun u => (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (u, t)).1)
      (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H)) (s, t)).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hdTS
  have hdTS2 : HasDerivAt (fun u => (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (u, t)).2)
      (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H)) (s, t)).2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hdTS
  have hdu : HasDerivAt (fun u => (H (u, t)).1 ^ 2 + (H (u, t)).2 ^ 2)
      (2 * ((H (s, t)).1 * (rectS (-1) 1 0 t₀ H (s, t)).1 +
        (H (s, t)).2 * (rectS (-1) 1 0 t₀ H (s, t)).2)) s :=
    ((hdH1.pow 2).add (hdH2.pow 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have hdus : HasDerivAt (fun u => 2 * ((H (u, t)).1 * (rectS (-1) 1 0 t₀ H (u, t)).1 +
      (H (u, t)).2 * (rectS (-1) 1 0 t₀ H (u, t)).2))
      (2 * ((rectS (-1) 1 0 t₀ H (s, t)).1 ^ 2 + (rectS (-1) 1 0 t₀ H (s, t)).2 ^ 2 +
        (H (s, t)).1 * (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) (s, t)).1 +
        (H (s, t)).2 * (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) (s, t)).2)) s :=
    (((hdH1.mul hdS1).add (hdH2.mul hdS2)).const_mul 2).congr_deriv (by ring)
  have hdv : HasDerivAt (fun u => (rectT (-1) 1 0 t₀ H (u, t)).1 ^ 2 +
      (rectT (-1) 1 0 t₀ H (u, t)).2 ^ 2)
      (2 * ((rectT (-1) 1 0 t₀ H (s, t)).1 * (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (s, t)).1 +
        (rectT (-1) 1 0 t₀ H (s, t)).2 * (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (s, t)).2)) s :=
    ((hdT1.pow 2).add (hdT2.pow 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have hdvs : HasDerivAt (fun u => 2 * ((rectT (-1) 1 0 t₀ H (u, t)).1 *
      (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (u, t)).1 +
      (rectT (-1) 1 0 t₀ H (u, t)).2 *
      (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (u, t)).2))
      (2 * ((rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (s, t)).1 ^ 2 +
        (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (s, t)).2 ^ 2 +
        (rectT (-1) 1 0 t₀ H (s, t)).1 *
          (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H)) (s, t)).1 +
        (rectT (-1) 1 0 t₀ H (s, t)).2 *
          (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H)) (s, t)).2)) s :=
    (((hdT1.mul hdTS1).add (hdT2.mul hdTS2)).const_mul 2).congr_deriv (by ring)
  have hdf : HasDerivAt (fun u => confF ((H (u, t)).1 ^ 2 + (H (u, t)).2 ^ 2))
      (confF' ((H (s, t)).1 ^ 2 + (H (s, t)).2 ^ 2) *
        (2 * ((H (s, t)).1 * (rectS (-1) 1 0 t₀ H (s, t)).1 +
          (H (s, t)).2 * (rectS (-1) 1 0 t₀ H (s, t)).2))) s :=
    (hasDerivAt_confF _).comp s hdu
  have hdf' : HasDerivAt (fun u => confF' ((H (u, t)).1 ^ 2 + (H (u, t)).2 ^ 2))
      (confF'' ((H (s, t)).1 ^ 2 + (H (s, t)).2 ^ 2) *
        (2 * ((H (s, t)).1 * (rectS (-1) 1 0 t₀ H (s, t)).1 +
          (H (s, t)).2 * (rectS (-1) 1 0 t₀ H (s, t)).2))) s :=
    (hasDerivAt_confF' _).comp s hdu
  exact (((hdf'.mul hdus).mul hdv).add (hdf.mul hdvs)).congr_deriv
    (by unfold energyIntegrandSS; simp only [Pi.mul_apply]; ring)

lemma continuousOn_energyIntegrand {t₀ : ℝ} (ht₀ : 0 < t₀) {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀)) :
    ContinuousOn (fun p : ℝ × ℝ => energyIntegrand t₀ H p.1 p.2)
      (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) := by
  have hT := (contDiffOn_rectT (by norm_num) ht₀ hH).continuousOn
  unfold energyIntegrand
  refine (contDiff_confF.continuous.comp_continuousOn ?_).mul ?_
  · exact ((continuous_fst.comp_continuousOn hH.continuousOn).pow 2).add
      ((continuous_snd.comp_continuousOn hH.continuousOn).pow 2)
  · exact ((continuous_fst.comp_continuousOn hT).pow 2).add
      ((continuous_snd.comp_continuousOn hT).pow 2)

lemma continuousOn_energyIntegrandS {t₀ : ℝ} (ht₀ : 0 < t₀) {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀)) :
    ContinuousOn (fun p : ℝ × ℝ => energyIntegrandS t₀ H p.1 p.2)
      (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) := by
  have hS := (contDiffOn_rectS (by norm_num) ht₀ hH).continuousOn
  have hT := contDiffOn_rectT (by norm_num) ht₀ hH
  have hTS := (contDiffOn_rectS (by norm_num) ht₀ hT).continuousOn
  have hcF : Continuous confF := contDiff_confF.continuous
  have hcF' : Continuous confF' := by unfold confF'; fun_prop
  unfold energyIntegrandS
  have hu : ContinuousOn (fun p : ℝ × ℝ => (H p).1 ^ 2 + (H p).2 ^ 2)
      (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) :=
    ((continuous_fst.comp_continuousOn hH.continuousOn).pow 2).add
      ((continuous_snd.comp_continuousOn hH.continuousOn).pow 2)
  have hus : ContinuousOn (fun p : ℝ × ℝ =>
      2 * ((H p).1 * (rectS (-1) 1 0 t₀ H p).1 + (H p).2 * (rectS (-1) 1 0 t₀ H p).2))
      (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) :=
    continuousOn_const.mul
      (((continuous_fst.comp_continuousOn hH.continuousOn).mul
          (continuous_fst.comp_continuousOn hS)).add
        ((continuous_snd.comp_continuousOn hH.continuousOn).mul
          (continuous_snd.comp_continuousOn hS)))
  have hv : ContinuousOn (fun p : ℝ × ℝ =>
      (rectT (-1) 1 0 t₀ H p).1 ^ 2 + (rectT (-1) 1 0 t₀ H p).2 ^ 2)
      (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) :=
    ((continuous_fst.comp_continuousOn hT.continuousOn).pow 2).add
      ((continuous_snd.comp_continuousOn hT.continuousOn).pow 2)
  have hvs : ContinuousOn (fun p : ℝ × ℝ =>
      2 * ((rectT (-1) 1 0 t₀ H p).1 * (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) p).1 +
        (rectT (-1) 1 0 t₀ H p).2 * (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) p).2))
      (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) :=
    continuousOn_const.mul
      (((continuous_fst.comp_continuousOn hT.continuousOn).mul
          (continuous_fst.comp_continuousOn hTS)).add
        ((continuous_snd.comp_continuousOn hT.continuousOn).mul
          (continuous_snd.comp_continuousOn hTS)))
  exact (((hcF'.comp_continuousOn hu).mul hus).mul hv).add ((hcF.comp_continuousOn hu).mul hvs)

lemma continuousOn_energyIntegrandSS {t₀ : ℝ} (ht₀ : 0 < t₀) {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀)) :
    ContinuousOn (fun p : ℝ × ℝ => energyIntegrandSS t₀ H p.1 p.2)
      (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) := by
  have hS := contDiffOn_rectS (by norm_num) ht₀ hH
  have hSS := (contDiffOn_rectS (by norm_num) ht₀ hS).continuousOn
  have hT := contDiffOn_rectT (by norm_num) ht₀ hH
  have hTS := contDiffOn_rectS (by norm_num) ht₀ hT
  have hTSS := (contDiffOn_rectS (by norm_num) ht₀ hTS).continuousOn
  have hcF : Continuous confF := contDiff_confF.continuous
  have hcF' : Continuous confF' := by unfold confF'; fun_prop
  have hcF'' : Continuous confF'' := by unfold confF''; fun_prop
  unfold energyIntegrandSS
  have hu : ContinuousOn (fun p : ℝ × ℝ => (H p).1 ^ 2 + (H p).2 ^ 2)
      (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) :=
    ((continuous_fst.comp_continuousOn hH.continuousOn).pow 2).add
      ((continuous_snd.comp_continuousOn hH.continuousOn).pow 2)
  have hus : ContinuousOn (fun p : ℝ × ℝ =>
      2 * ((H p).1 * (rectS (-1) 1 0 t₀ H p).1 + (H p).2 * (rectS (-1) 1 0 t₀ H p).2))
      (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) :=
    continuousOn_const.mul
      (((continuous_fst.comp_continuousOn hH.continuousOn).mul
          (continuous_fst.comp_continuousOn hS.continuousOn)).add
        ((continuous_snd.comp_continuousOn hH.continuousOn).mul
          (continuous_snd.comp_continuousOn hS.continuousOn)))
  have huss : ContinuousOn (fun p : ℝ × ℝ =>
      2 * ((rectS (-1) 1 0 t₀ H p).1 ^ 2 + (rectS (-1) 1 0 t₀ H p).2 ^ 2 +
        (H p).1 * (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) p).1 +
        (H p).2 * (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) p).2))
      (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) :=
    continuousOn_const.mul
      (((((continuous_fst.comp_continuousOn hS.continuousOn).pow 2).add
          ((continuous_snd.comp_continuousOn hS.continuousOn).pow 2)).add
        ((continuous_fst.comp_continuousOn hH.continuousOn).mul
          (continuous_fst.comp_continuousOn hSS))).add
        ((continuous_snd.comp_continuousOn hH.continuousOn).mul
          (continuous_snd.comp_continuousOn hSS)))
  have hv : ContinuousOn (fun p : ℝ × ℝ =>
      (rectT (-1) 1 0 t₀ H p).1 ^ 2 + (rectT (-1) 1 0 t₀ H p).2 ^ 2)
      (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) :=
    ((continuous_fst.comp_continuousOn hT.continuousOn).pow 2).add
      ((continuous_snd.comp_continuousOn hT.continuousOn).pow 2)
  have hvs : ContinuousOn (fun p : ℝ × ℝ =>
      2 * ((rectT (-1) 1 0 t₀ H p).1 * (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) p).1 +
        (rectT (-1) 1 0 t₀ H p).2 * (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) p).2))
      (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) :=
    continuousOn_const.mul
      (((continuous_fst.comp_continuousOn hT.continuousOn).mul
          (continuous_fst.comp_continuousOn hTS.continuousOn)).add
        ((continuous_snd.comp_continuousOn hT.continuousOn).mul
          (continuous_snd.comp_continuousOn hTS.continuousOn)))
  have hvss : ContinuousOn (fun p : ℝ × ℝ =>
      2 * ((rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) p).1 ^ 2 +
        (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) p).2 ^ 2 +
        (rectT (-1) 1 0 t₀ H p).1 *
          (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H)) p).1 +
        (rectT (-1) 1 0 t₀ H p).2 *
          (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H)) p).2))
      (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) :=
    continuousOn_const.mul
      (((((continuous_fst.comp_continuousOn hTS.continuousOn).pow 2).add
          ((continuous_snd.comp_continuousOn hTS.continuousOn).pow 2)).add
        ((continuous_fst.comp_continuousOn hT.continuousOn).mul
          (continuous_fst.comp_continuousOn hTSS))).add
        ((continuous_snd.comp_continuousOn hT.continuousOn).mul
          (continuous_snd.comp_continuousOn hTSS)))
  exact ((((((hcF''.comp_continuousOn hu).mul hus).mul hus).add
      ((hcF'.comp_continuousOn hu).mul huss)).mul hv).add
    (((continuousOn_const.mul (hcF'.comp_continuousOn hu)).mul hus).mul hvs)).add
      ((hcF.comp_continuousOn hu).mul hvss)

lemma hasDerivAt_energy_integral {t₀ : ℝ} (ht₀ : 0 < t₀) {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀))
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun u => ∫ t in (0 : ℝ)..t₀, energyIntegrand t₀ H u t)
      (∫ t in (0 : ℝ)..t₀, energyIntegrandS t₀ H s t) s := by
  have hcontE := continuousOn_energyIntegrand ht₀ hH
  have hcontES := continuousOn_energyIntegrandS ht₀ hH
  obtain ⟨C, hC⟩ := exists_bound_on_rect hcontES
  have hF_meas : ∀ᶠ u in 𝓝 s,
      MeasureTheory.AEStronglyMeasurable (fun t => energyIntegrand t₀ H u t)
        (MeasureTheory.volume.restrict (Set.uIoc 0 t₀)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    have hc : ContinuousOn (fun t => energyIntegrand t₀ H u t) (Set.Icc 0 t₀) :=
      continuousOn_slice hcontE (Set.Ioo_subset_Icc_self hu)
    exact (hc.mono (by rw [Set.uIoc_of_le (le_of_lt ht₀)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hF_int : IntervalIntegrable (fun t => energyIntegrand t₀ H s t) MeasureTheory.volume 0 t₀ :=
    (continuousOn_slice hcontE (Set.Ioo_subset_Icc_self hs)).intervalIntegrable_of_Icc (le_of_lt ht₀)
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (fun t => energyIntegrandS t₀ H s t)
      (MeasureTheory.volume.restrict (Set.uIoc 0 t₀)) := by
    have hc : ContinuousOn (fun t => energyIntegrandS t₀ H s t) (Set.Icc 0 t₀) :=
      continuousOn_slice hcontES (Set.Ioo_subset_Icc_self hs)
    exact (hc.mono (by rw [Set.uIoc_of_le (le_of_lt ht₀)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have h_bound : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc 0 t₀ →
      ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ‖energyIntegrandS t₀ H u t‖ ≤ C :=
    Filter.Eventually.of_forall fun t ht u hu =>
      hC u (Set.Ioo_subset_Icc_self hu) t
        (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (le_of_lt ht₀)] at ht))
  have h_diff : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc 0 t₀ →
      ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
        HasDerivAt (fun x => energyIntegrand t₀ H x t) (energyIntegrandS t₀ H u t) u :=
    Filter.Eventually.of_forall fun t ht u hu =>
      hasDerivAt_energyIntegrand ht₀ hH hu
        (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (le_of_lt ht₀)] at ht))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds hs.1 hs.2) hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2

lemma hasDerivAt_curveEnergy_variation {t₀ : ℝ} (ht₀ : 0 < t₀) {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀))
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun u => curveEnergy (ℝ × ℝ) (ℝ × ℝ) metricG (fun t => H (u, t)) 0 t₀)
      ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t₀, energyIntegrandS t₀ H s t) s := by
  have hd : HasDerivAt (fun u => (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t₀, energyIntegrand t₀ H u t)
      ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t₀, energyIntegrandS t₀ H s t) s :=
    (hasDerivAt_energy_integral ht₀ hH hs).const_mul (1 / 2 : ℝ)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
  exact curveEnergy_eq_energyIntegrand ht₀ hH hu

lemma hasDerivAt_energyS_integral {t₀ : ℝ} (ht₀ : 0 < t₀) {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀)) :
    HasDerivAt (fun u => ∫ t in (0 : ℝ)..t₀, energyIntegrandS t₀ H u t)
      (∫ t in (0 : ℝ)..t₀, energyIntegrandSS t₀ H 0 t) 0 := by
  have hcontES := continuousOn_energyIntegrandS ht₀ hH
  have hcontESS := continuousOn_energyIntegrandSS ht₀ hH
  obtain ⟨C, hC⟩ := exists_bound_on_rect hcontESS
  have hF_meas : ∀ᶠ u in 𝓝 (0 : ℝ),
      MeasureTheory.AEStronglyMeasurable (fun t => energyIntegrandS t₀ H u t)
        (MeasureTheory.volume.restrict (Set.uIoc 0 t₀)) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with u hu
    have hc : ContinuousOn (fun t => energyIntegrandS t₀ H u t) (Set.Icc 0 t₀) :=
      continuousOn_slice hcontES (Set.Ioo_subset_Icc_self hu)
    exact (hc.mono (by rw [Set.uIoc_of_le (le_of_lt ht₀)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hF_int : IntervalIntegrable (fun t => energyIntegrandS t₀ H 0 t) MeasureTheory.volume 0 t₀ :=
    (continuousOn_slice hcontES (by norm_num)).intervalIntegrable_of_Icc (le_of_lt ht₀)
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (fun t => energyIntegrandSS t₀ H 0 t)
      (MeasureTheory.volume.restrict (Set.uIoc 0 t₀)) := by
    have hc : ContinuousOn (fun t => energyIntegrandSS t₀ H 0 t) (Set.Icc 0 t₀) :=
      continuousOn_slice hcontESS (by norm_num)
    exact (hc.mono (by rw [Set.uIoc_of_le (le_of_lt ht₀)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have h_bound : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc 0 t₀ →
      ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ‖energyIntegrandSS t₀ H u t‖ ≤ C :=
    Filter.Eventually.of_forall fun t ht u hu =>
      hC u (Set.Ioo_subset_Icc_self hu) t
        (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (le_of_lt ht₀)] at ht))
  have h_diff : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc 0 t₀ →
      ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
        HasDerivAt (fun x => energyIntegrandS t₀ H x t) (energyIntegrandSS t₀ H u t) u :=
    Filter.Eventually.of_forall fun t ht u hu =>
      hasDerivAt_energyIntegrandS ht₀ hH hu
        (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (le_of_lt ht₀)] at ht))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num) (by norm_num)) hF_meas hF_int hF'_meas h_bound
    intervalIntegrable_const h_diff).2

lemma hasDerivAt_second_curveEnergy_variation {t₀ : ℝ} (ht₀ : 0 < t₀) {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀)) :
    HasDerivAt (fun u => (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t₀, energyIntegrandS t₀ H u t)
      ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t₀, energyIntegrandSS t₀ H 0 t) 0 :=
  (hasDerivAt_energyS_integral ht₀ hH).const_mul (1 / 2 : ℝ)

lemma isGeodesicOn01_semiGamma {σ : ℝ} (hσ : σ ^ 2 = 1) :
    IsGeodesicOn01 (ℝ × ℝ) (ℝ × ℝ) metricG (semiGamma σ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [contMDiffOn_iff_contDiffOn]
    exact (contDiff_semiGamma σ).contDiffOn
  · refine ⟨20 * Real.pi ^ 2, fun t ht => ?_⟩
    rw [curveVelocityWithin_eq_derivWithin, metricG_apply,
      semiGamma_norm_sq hσ t, confF_one, derivWithin_semiGamma (by norm_num) ht]
    have hs := semiGamma_speed_sq hσ t
    nlinarith
  · intro H hH hH0 hHend
    rw [contMDiffOn_prod_iff] at hH
    have hd := hasDerivAt_curveEnergy_variation (by norm_num : (0 : ℝ) < 1) hH
      (show (0 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num)
    suffices hzero : ∫ t in (0 : ℝ)..1, energyIntegrandS 1 H 0 t = 0 by
      simpa [hzero] using hd
    have hS := contDiffOn_rectS (by norm_num : (-1 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hH
    let Φ : ℝ → ℝ := fun t =>
      40 * ((-Real.pi * Real.sin (Real.pi * t)) * (rectS (-1) 1 0 1 H (0, t)).1 +
        (σ * Real.pi * Real.cos (Real.pi * t)) * (rectS (-1) 1 0 1 H (0, t)).2)
    have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) := by
      have hS0 : ContinuousOn (fun t => rectS (-1) 1 0 1 H (0, t)) (Set.Icc 0 1) :=
        hS.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨by norm_num, ht⟩)
      dsimp [Φ]
      refine continuousOn_const.mul ?_
      refine ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn
          (continuousOn_const.mul continuousOn_id))).mul
          (continuous_fst.comp_continuousOn hS0)).add ?_
      exact ((continuousOn_const.mul (Real.continuous_cos.comp_continuousOn
          (continuousOn_const.mul continuousOn_id))).mul
          (continuous_snd.comp_continuousOn hS0))
    have hΦ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Φ (energyIntegrandS 1 H 0 t) t := by
      intro t ht
      have htsym := rect_symm_mixed hH (show (0 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num) ht
      have hdSt := rect_hasDerivAt_t hS (s := 0) (by norm_num) ht
      have hdS1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdSt
      have hdS2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdSt
      have hmul : HasDerivAt (fun u => Real.pi * u) Real.pi t := by
        simpa using (hasDerivAt_id t).const_mul Real.pi
      have hc1 : HasDerivAt (fun u => -Real.pi * Real.sin (Real.pi * u))
          (-Real.pi * (Real.cos (Real.pi * t) * Real.pi)) t := (hmul.sin).const_mul (-Real.pi)
      have hc2 : HasDerivAt (fun u => σ * Real.pi * Real.cos (Real.pi * u))
          (σ * Real.pi * (-Real.sin (Real.pi * t) * Real.pi)) t := (hmul.cos).const_mul (σ * Real.pi)
      have hΦd : HasDerivAt Φ
          (40 * (((-Real.pi * (Real.cos (Real.pi * t) * Real.pi)) * (rectS (-1) 1 0 1 H (0, t)).1 +
            (-Real.pi * Real.sin (Real.pi * t)) * (rectT (-1) 1 0 1 (rectS (-1) 1 0 1 H) (0, t)).1) +
            ((σ * Real.pi * (-Real.sin (Real.pi * t) * Real.pi)) * (rectS (-1) 1 0 1 H (0, t)).2 +
            (σ * Real.pi * Real.cos (Real.pi * t)) * (rectT (-1) 1 0 1 (rectS (-1) 1 0 1 H) (0, t)).2))) t :=
        ((hc1.mul hdS1).add (hc2.mul hdS2)).const_mul 40
      have hT0 : rectT (-1) 1 0 1 H (0, t) =
          (-Real.pi * Real.sin (Real.pi * t), σ * Real.pi * Real.cos (Real.pi * t)) := by
        rw [← rect_derivWithin_t_eq (by norm_num : (0 : ℝ) < 1) hH (by norm_num) (Set.Ioo_subset_Icc_self ht)]
        have heq : Set.EqOn (fun u => H (0, u)) (semiGamma σ) (Set.Icc 0 1) :=
          fun u hu => hH0 u hu
        rw [derivWithin_congr heq (hH0 t (Set.Ioo_subset_Icc_self ht)),
          derivWithin_semiGamma (by norm_num) (Set.Ioo_subset_Icc_self ht)]
      have h0t : H (0, t) = semiGamma σ t := hH0 t (Set.Ioo_subset_Icc_self ht)
      refine hΦd.congr_deriv ?_
      symm
      unfold energyIntegrandS
      dsimp only
      rw [h0t, semiGamma_norm_sq hσ t, confF_one, confF'_one, hT0, htsym]
      have hsp := semiGamma_speed_sq hσ t
      rw [hsp]
      unfold semiGamma
      ring
    have hint : IntervalIntegrable (fun t => energyIntegrandS 1 H 0 t) MeasureTheory.volume 0 1 :=
      ((continuousOn_energyIntegrandS (by norm_num) hH).comp
        (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨by norm_num, ht⟩)).intervalIntegrable_of_Icc (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hΦ_cont hΦ_deriv hint]
    have hS0 : rectS (-1) 1 0 1 H (0, 0) = 0 :=
      rectS_eq_zero_of_const hH (by norm_num) (fun s hs => (hHend s hs).1) (by norm_num)
    have hS1 : rectS (-1) 1 0 1 H (0, 1) = 0 :=
      rectS_eq_zero_of_const hH (by norm_num) (fun s hs => (hHend s hs).2) (by norm_num)
    simp [Φ, hS0, hS1]

/-! ### 6. No conjugate points on `(0, 1)` -/

lemma nonneg_continuousOn_integral_le_zero' {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Icc a b)) (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ F t)
    (hle : ∫ t in a..b, F t ≤ 0) :
    ∀ t ∈ Set.Icc a b, F t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < F t := lt_of_le_of_ne (hnn t ht) (Ne.symm hne)
  have hc := Metric.continuousWithinAt_iff.mp (hcont t ht) (F t / 2) (by positivity)
  obtain ⟨δ, hδ, hδ_spec⟩ := hc
  let u := max a (t - δ / 2)
  let v := min b (t + δ / 2)
  have huv : u < v := by
    dsimp [u, v]
    have h1 : a < t + δ / 2 := by linarith [ht.1]
    have h2 : t - δ / 2 < b := by linarith [ht.2]
    have h3 : t - δ / 2 < t + δ / 2 := by linarith
    exact max_lt (lt_min hab h1) (lt_min h2 h3)
  have hau : a ≤ u := le_max_left _ _
  have hvb : v ≤ b := min_le_left _ _
  have hint_all : IntervalIntegrable F MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc (le_of_lt hab)
  have hint_au : IntervalIntegrable F MeasureTheory.volume a u :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl (le_trans (le_of_lt huv) hvb))).intervalIntegrable_of_Icc hau
  have hint_uv : IntervalIntegrable F MeasureTheory.volume u v :=
    (hcont.mono (Set.Icc_subset_Icc hau hvb)).intervalIntegrable_of_Icc (le_of_lt huv)
  have hint_vb : IntervalIntegrable F MeasureTheory.volume v b :=
    (hcont.mono (Set.Icc_subset_Icc (le_trans hau (le_of_lt huv)) le_rfl)).intervalIntegrable_of_Icc hvb
  have hsplit : ∫ x in a..b, F x = (∫ x in a..u, F x) + (∫ x in u..v, F x) + (∫ x in v..b, F x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_au hint_uv,
      intervalIntegral.integral_add_adjacent_intervals (hint_au.trans hint_uv) hint_vb]
  have h1 : 0 ≤ ∫ x in a..u, F x :=
    intervalIntegral.integral_nonneg hau (fun x hx => hnn x ⟨hx.1, le_trans hx.2 (le_trans (le_of_lt huv) hvb)⟩)
  have h3 : 0 ≤ ∫ x in v..b, F x :=
    intervalIntegral.integral_nonneg hvb (fun x hx => hnn x ⟨le_trans (le_trans hau (le_of_lt huv)) hx.1, hx.2⟩)
  have h2 : (v - u) * (F t / 2) ≤ ∫ x in u..v, F x := by
    have hconst : ∫ _ in u..v, (F t / 2) = (v - u) * (F t / 2) := by simp; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (le_of_lt huv) intervalIntegrable_const hint_uv ?_
    intro x hx
    have hxIcc : x ∈ Set.Icc a b := ⟨le_trans hau hx.1, le_trans hx.2 hvb⟩
    have hdist : dist x t < δ := by
      rw [Real.dist_eq, abs_lt]
      have hlo : t - δ / 2 ≤ x := le_trans (le_max_right _ _) hx.1
      have hhi : x ≤ t + δ / 2 := le_trans hx.2 (min_le_right _ _)
      constructor <;> linarith
    have hfx := hδ_spec hxIcc hdist
    rw [Real.dist_eq, abs_lt] at hfx
    linarith
  have hpos_int : 0 < (v - u) * (F t / 2) := mul_pos (sub_pos.mpr huv) (by positivity)
  linarith

set_option maxHeartbeats 800000 in
lemma not_hasConjugatePointOn_semiGamma {σ : ℝ} (hσ : σ ^ 2 = 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ HasConjugatePointOn (ℝ × ℝ) (ℝ × ℝ) metricG (semiGamma σ) t₀ := by
  rintro ⟨H, hH, hH0, hHend, ⟨t₁, ht₁, hne⟩, hle⟩
  rw [contMDiffOn_prod_iff] at hH
  have ht₀_pos : 0 < t₀ := ht₀.1
  have hd1_eq : (fun s => deriv (fun u => curveEnergy (ℝ × ℝ) (ℝ × ℝ) metricG
      (fun t => H (u, t)) 0 t₀) s) =ᶠ[𝓝 (0 : ℝ)]
      fun s => (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t₀, energyIntegrandS t₀ H s t := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with s hs
    exact (hasDerivAt_curveEnergy_variation ht₀_pos hH hs).deriv
  have hd2 : deriv (deriv (fun s => curveEnergy (ℝ × ℝ) (ℝ × ℝ) metricG
      (fun t => H (s, t)) 0 t₀)) 0 =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t₀, energyIntegrandSS t₀ H 0 t := by
    rw [hd1_eq.deriv_eq]
    exact (hasDerivAt_second_curveEnergy_variation ht₀_pos hH).deriv
  rw [hd2] at hle
  have hS := contDiffOn_rectS (by norm_num : (-1 : ℝ) < 1) ht₀_pos hH
  have hSS := contDiffOn_rectS (by norm_num : (-1 : ℝ) < 1) ht₀_pos hS
  have hT := contDiffOn_rectT (by norm_num : (-1 : ℝ) < 1) ht₀_pos hH
  -- Radial and tangential components of V(t) = rectS (0, t)
  let V : ℝ → ℝ × ℝ := fun t => rectS (-1) 1 0 t₀ H (0, t)
  let V' : ℝ → ℝ × ℝ := fun t => rectT (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) (0, t)
  let u : ℝ → ℝ := fun t => Real.cos (Real.pi * t) * (V t).1 + (σ * Real.sin (Real.pi * t)) * (V t).2
  let w : ℝ → ℝ := fun t => (-Real.sin (Real.pi * t)) * (V t).1 + (σ * Real.cos (Real.pi * t)) * (V t).2
  let u' : ℝ → ℝ := fun t =>
    (-Real.pi * Real.sin (Real.pi * t)) * (V t).1 + Real.cos (Real.pi * t) * (V' t).1 +
    (σ * Real.pi * Real.cos (Real.pi * t)) * (V t).2 + (σ * Real.sin (Real.pi * t)) * (V' t).2
  let w' : ℝ → ℝ := fun t =>
    (-Real.pi * Real.cos (Real.pi * t)) * (V t).1 + (-Real.sin (Real.pi * t)) * (V' t).1 +
    (-σ * Real.pi * Real.sin (Real.pi * t)) * (V t).2 + (σ * Real.cos (Real.pi * t)) * (V' t).2
  let Q : ℝ → ℝ := fun t => 20 * (u' t ^ 2 + w' t ^ 2) + 720 * Real.pi ^ 2 * u t ^ 2
  let Ψ : ℝ → ℝ := fun t =>
    20 * ((-Real.pi * Real.sin (Real.pi * t)) * (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) (0, t)).1 +
      (σ * Real.pi * Real.cos (Real.pi * t)) * (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) (0, t)).2 -
      2 * Real.pi * u t * w t)
  have hV_cont : ContinuousOn V (Set.Icc 0 t₀) :=
    hS.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩)
  have hV'_cont : ContinuousOn V' (Set.Icc 0 t₀) :=
    (contDiffOn_rectT (by norm_num : (-1 : ℝ) < 1) ht₀_pos hS).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩)
  have hSS_cont : ContinuousOn (fun t => rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) (0, t)) (Set.Icc 0 t₀) :=
    hSS.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩)
  have hu_cont : ContinuousOn u (Set.Icc 0 t₀) := by
    dsimp [u]
    exact ((Real.continuous_cos.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
      (continuous_fst.comp_continuousOn hV_cont)).add
      ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn
        (continuousOn_const.mul continuousOn_id))).mul (continuous_snd.comp_continuousOn hV_cont))
  have hw_cont : ContinuousOn w (Set.Icc 0 t₀) := by
    dsimp [w]
    exact (((Real.continuous_sin.comp_continuousOn (continuousOn_const.mul continuousOn_id)).neg).mul
      (continuous_fst.comp_continuousOn hV_cont)).add
      ((continuousOn_const.mul (Real.continuous_cos.comp_continuousOn
        (continuousOn_const.mul continuousOn_id))).mul (continuous_snd.comp_continuousOn hV_cont))
  have hu'_cont : ContinuousOn u' (Set.Icc 0 t₀) := by
    dsimp [u']
    exact ((((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn
      (continuousOn_const.mul continuousOn_id))).mul (continuous_fst.comp_continuousOn hV_cont)).add
      ((Real.continuous_cos.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
      (continuous_fst.comp_continuousOn hV'_cont))).add
      ((continuousOn_const.mul (Real.continuous_cos.comp_continuousOn
      (continuousOn_const.mul continuousOn_id))).mul (continuous_snd.comp_continuousOn hV_cont))).add
      ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn
      (continuousOn_const.mul continuousOn_id))).mul (continuous_snd.comp_continuousOn hV'_cont))
  have hw'_cont : ContinuousOn w' (Set.Icc 0 t₀) := by
    dsimp [w']
    exact ((((continuousOn_const.mul (Real.continuous_cos.comp_continuousOn
      (continuousOn_const.mul continuousOn_id))).mul (continuous_fst.comp_continuousOn hV_cont)).add
      (((Real.continuous_sin.comp_continuousOn (continuousOn_const.mul continuousOn_id)).neg).mul
      (continuous_fst.comp_continuousOn hV'_cont))).add
      ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn
      (continuousOn_const.mul continuousOn_id))).mul (continuous_snd.comp_continuousOn hV_cont))).add
      ((continuousOn_const.mul (Real.continuous_cos.comp_continuousOn
      (continuousOn_const.mul continuousOn_id))).mul (continuous_snd.comp_continuousOn hV'_cont))
  have hQ_cont : ContinuousOn Q (Set.Icc 0 t₀) := by
    dsimp [Q]
    exact (continuousOn_const.mul ((hu'_cont.pow 2).add (hw'_cont.pow 2))).add
      (continuousOn_const.mul (hu_cont.pow 2))
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 t₀) := by
    dsimp [Ψ]
    refine continuousOn_const.mul ?_
    refine (((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn
      (continuousOn_const.mul continuousOn_id))).mul (continuous_fst.comp_continuousOn hSS_cont)).add
      ((continuousOn_const.mul (Real.continuous_cos.comp_continuousOn
      (continuousOn_const.mul continuousOn_id))).mul (continuous_snd.comp_continuousOn hSS_cont))).sub ?_
    exact (continuousOn_const.mul hu_cont).mul hw_cont
  have hdu : ∀ t ∈ Set.Ioo (0 : ℝ) t₀, HasDerivAt u (u' t) t := by
    intro t ht
    have hdV := rect_hasDerivAt_t hS (s := 0) (by norm_num) ht
    have hdV1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdV
    have hdV2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdV
    have hmul : HasDerivAt (fun x => Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h1 := (hmul.cos).mul hdV1
    have h2 := ((hmul.sin).const_mul σ).mul hdV2
    have h12 : HasDerivAt u _ t := h1.add h2
    refine h12.congr_deriv ?_
    dsimp only [u', V, V', Function.comp_def, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
    ring
  have hdw : ∀ t ∈ Set.Ioo (0 : ℝ) t₀, HasDerivAt w (w' t) t := by
    intro t ht
    have hdV := rect_hasDerivAt_t hS (s := 0) (by norm_num) ht
    have hdV1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdV
    have hdV2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdV
    have hmul : HasDerivAt (fun x => Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h1 := (hmul.sin.neg).mul hdV1
    have h2 := ((hmul.cos).const_mul σ).mul hdV2
    have h12 : HasDerivAt w _ t := h1.add h2
    refine h12.congr_deriv ?_
    dsimp only [w', V, V', Function.comp_def, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.neg_apply]
    ring
  have hΨ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
      HasDerivAt Ψ ((1 / 2 : ℝ) * energyIntegrandSS t₀ H 0 t - Q t) t := by
    intro t ht
    have hdSS := rect_hasDerivAt_t hSS (s := 0) (by norm_num) ht
    have hdSS1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdSS
    have hdSS2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdSS
    have hmul : HasDerivAt (fun x => Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have hc1 : HasDerivAt (fun x => -Real.pi * Real.sin (Real.pi * x))
        (-Real.pi * (Real.cos (Real.pi * t) * Real.pi)) t := (hmul.sin).const_mul (-Real.pi)
    have hc2 : HasDerivAt (fun x => σ * Real.pi * Real.cos (Real.pi * x))
        (σ * Real.pi * (-Real.sin (Real.pi * t) * Real.pi)) t := (hmul.cos).const_mul (σ * Real.pi)
    have hduw : HasDerivAt (fun x => 2 * Real.pi * u x * w x)
        (2 * Real.pi * u' t * w t + 2 * Real.pi * u t * w' t) t := by
      have h : HasDerivAt (fun x => 2 * Real.pi * u x * w x) _ t :=
        ((hdu t ht).const_mul (2 * Real.pi)).mul (hdw t ht)
      exact h.congr_deriv (by ring)
    have hΨd := (((hc1.mul hdSS1).add (hc2.mul hdSS2)).sub hduw).const_mul 20
    -- Symmetry of mixed derivatives at (0, t)
    have htsym : rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) (0, t) = V' t :=
      rect_symm_mixed hH (by norm_num) ht
    have htsym2 : rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H)) (0, t) =
        rectT (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H)) (0, t) := by
      have h1 : rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H) =ᶠ[𝓝 (0, t)]
          rectT (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) := by
        filter_upwards [eventually_nhds_iff.mpr
          ⟨Set.Ioo (-1) 1 ×ˢ Set.Ioo 0 t₀,
            fun p hp => rect_symm_mixed hH hp.1 hp.2,
            isOpen_Ioo.prod isOpen_Ioo, ⟨by norm_num, ht⟩⟩] with p hp
        exact hp
      have h2 : rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H)) (0, t) =
          rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H)) (0, t) := by
        change fderivWithin ℝ (rectS (-1) 1 0 t₀ (rectT (-1) 1 0 t₀ H))
            (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) (0, t) (1, 0) =
          fderivWithin ℝ (rectT (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H))
            (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) (0, t) (1, 0)
        rw [rect_fderivWithin_eq_fderiv_interior (by norm_num) ht,
          rect_fderivWithin_eq_fderiv_interior (by norm_num) ht, h1.fderiv_eq]
      rw [h2]
      exact rect_symm_mixed hS (by norm_num) ht
    have hT0 : rectT (-1) 1 0 t₀ H (0, t) =
        (-Real.pi * Real.sin (Real.pi * t), σ * Real.pi * Real.cos (Real.pi * t)) := by
      rw [← rect_derivWithin_t_eq ht₀_pos hH (by norm_num) (Set.Ioo_subset_Icc_self ht)]
      have heq : Set.EqOn (fun x => H (0, x)) (semiGamma σ) (Set.Icc 0 t₀) :=
        fun x hx => hH0 x hx
      rw [derivWithin_congr heq (hH0 t (Set.Ioo_subset_Icc_self ht)),
        derivWithin_semiGamma ht₀_pos (Set.Ioo_subset_Icc_self ht)]
    have h0t : H (0, t) = semiGamma σ t := hH0 t (Set.Ioo_subset_Icc_self ht)
    have hΨd' : HasDerivAt Ψ _ t := hΨd
    refine hΨd'.congr_deriv ?_
    symm
    dsimp only [Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    unfold energyIntegrandSS
    dsimp only
    rw [h0t, semiGamma_norm_sq hσ t, confF_one, confF'_one, confF''_one, hT0, htsym, htsym2]
    have hsp := semiGamma_speed_sq hσ t
    have hcs := Real.cos_sq_add_sin_sq (Real.pi * t)
    dsimp [Q, u, w, u', w', V, V', semiGamma]
    set C := Real.cos (Real.pi * t)
    set S := Real.sin (Real.pi * t)
    set v1 := (rectS (-1) 1 0 t₀ H (0, t)).1
    set v2 := (rectS (-1) 1 0 t₀ H (0, t)).2
    set vp1 := (rectT (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) (0, t)).1
    set vp2 := (rectT (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) (0, t)).2
    set a1 := (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) (0, t)).1
    set a2 := (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) (0, t)).2
    set ap1 := (rectT (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H)) (0, t)).1
    set ap2 := (rectT (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H)) (0, t)).2
    have hcs' : C ^ 2 + S ^ 2 = 1 := hcs
    have h1 : (C * v1 + σ * S * v2) ^ 2 + (-S * v1 + σ * C * v2) ^ 2 = v1 ^ 2 + v2 ^ 2 := by
      calc (C * v1 + σ * S * v2) ^ 2 + (-S * v1 + σ * C * v2) ^ 2
          = (C ^ 2 + S ^ 2) * v1 ^ 2 + σ ^ 2 * (C ^ 2 + S ^ 2) * v2 ^ 2 := by ring
        _ = v1 ^ 2 + v2 ^ 2 := by rw [hcs', hσ]; ring
    have h2 : (C * vp1 + σ * S * vp2) ^ 2 + (-S * vp1 + σ * C * vp2) ^ 2 = vp1 ^ 2 + vp2 ^ 2 := by
      calc (C * vp1 + σ * S * vp2) ^ 2 + (-S * vp1 + σ * C * vp2) ^ 2
          = (C ^ 2 + S ^ 2) * vp1 ^ 2 + σ ^ 2 * (C ^ 2 + S ^ 2) * vp2 ^ 2 := by ring
        _ = vp1 ^ 2 + vp2 ^ 2 := by rw [hcs', hσ]; ring
    have h3 : (-Real.pi * S) ^ 2 + (σ * Real.pi * C) ^ 2 = Real.pi ^ 2 := by
      calc (-Real.pi * S) ^ 2 + (σ * Real.pi * C) ^ 2
          = Real.pi ^ 2 * (S ^ 2 + σ ^ 2 * C ^ 2) := by ring
        _ = Real.pi ^ 2 := by rw [hσ]; nlinarith
    rw [h3]
    linear_combination 20 * Real.pi ^ 2 * h1 - 20 * h2
  have hint_diff : IntervalIntegrable (fun t => (1 / 2 : ℝ) * energyIntegrandSS t₀ H 0 t - Q t)
      MeasureTheory.volume 0 t₀ := by
    have h1 : IntervalIntegrable (fun t => (1 / 2 : ℝ) * energyIntegrandSS t₀ H 0 t)
        MeasureTheory.volume 0 t₀ :=
      ((continuousOn_const.mul ((continuousOn_energyIntegrandSS ht₀_pos hH).comp
        (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨by norm_num, ht⟩))).intervalIntegrable_of_Icc (le_of_lt ht₀_pos))
    exact h1.sub (hQ_cont.intervalIntegrable_of_Icc (le_of_lt ht₀_pos))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt ht₀_pos)
    hΨ_cont hΨ_deriv hint_diff
  have hS0 : rectS (-1) 1 0 t₀ H (0, 0) = 0 :=
    rectS_eq_zero_of_const hH ⟨le_rfl, le_of_lt ht₀_pos⟩ (fun s hs => (hHend s hs).1) (by norm_num)
  have hSt0 : rectS (-1) 1 0 t₀ H (0, t₀) = 0 :=
    rectS_eq_zero_of_const hH ⟨le_of_lt ht₀_pos, le_rfl⟩ (fun s hs => (hHend s hs).2) (by norm_num)
  have hSS0 : rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) (0, 0) = 0 :=
    rectSS_eq_zero_of_const (by norm_num) ht₀_pos hH ⟨le_rfl, le_of_lt ht₀_pos⟩
      (fun s hs => (hHend s hs).1) (by norm_num)
  have hSSt0 : rectS (-1) 1 0 t₀ (rectS (-1) 1 0 t₀ H) (0, t₀) = 0 :=
    rectSS_eq_zero_of_const (by norm_num) ht₀_pos hH ⟨le_of_lt ht₀_pos, le_rfl⟩
      (fun s hs => (hHend s hs).2) (by norm_num)
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, u, w, V, hS0, hSS0]
  have hΨt0 : Ψ t₀ = 0 := by simp [Ψ, u, w, V, hSt0, hSSt0]
  have hint_Q : IntervalIntegrable Q MeasureTheory.volume 0 t₀ :=
    hQ_cont.intervalIntegrable_of_Icc (le_of_lt ht₀_pos)
  have hint_E : IntervalIntegrable (fun t => (1 / 2 : ℝ) * energyIntegrandSS t₀ H 0 t)
      MeasureTheory.volume 0 t₀ :=
    ((continuousOn_const.mul ((continuousOn_energyIntegrandSS ht₀_pos hH).comp
      (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨by norm_num, ht⟩))).intervalIntegrable_of_Icc (le_of_lt ht₀_pos))
  rw [intervalIntegral.integral_sub hint_E hint_Q, intervalIntegral.integral_const_mul,
    hΨt0, hΨ0, sub_self] at hftc
  have hQ_le : ∫ t in (0 : ℝ)..t₀, Q t ≤ 0 := by linarith
  have hQ_zero : ∀ t ∈ Set.Icc (0 : ℝ) t₀, Q t = 0 :=
    nonneg_continuousOn_integral_le_zero' ht₀_pos hQ_cont (fun t _ => by dsimp [Q]; positivity) hQ_le
  have hu_zero : ∀ t ∈ Set.Icc (0 : ℝ) t₀, u t = 0 := by
    intro t ht
    have hQt := hQ_zero t ht
    dsimp [Q] at hQt
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hu2 : u t ^ 2 = 0 := by
      nlinarith [sq_nonneg (u' t), sq_nonneg (w' t), sq_nonneg (u t)]
    exact sq_eq_zero_iff.mp hu2
  have hw'_zero : ∀ t ∈ Set.Icc (0 : ℝ) t₀, w' t = 0 := by
    intro t ht
    have hQt := hQ_zero t ht
    dsimp [Q] at hQt
    have hw2 : w' t ^ 2 = 0 := by
      nlinarith [sq_nonneg (u' t), sq_nonneg (w' t),
        mul_nonneg (sq_nonneg Real.pi) (sq_nonneg (u t))]
    exact sq_eq_zero_iff.mp hw2
  have hw_t1 : w t₁ = 0 := by
    have hftc_w := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt ht₁.1)
      (hw_cont.mono (Set.Icc_subset_Icc le_rfl (le_of_lt ht₁.2)))
      (fun t ht => hdw t ⟨ht.1, lt_trans ht.2 ht₁.2⟩)
      ((hw'_cont.mono (Set.Icc_subset_Icc le_rfl (le_of_lt ht₁.2))).intervalIntegrable_of_Icc
        (le_of_lt ht₁.1))
    have hz : ∫ t in (0 : ℝ)..t₁, w' t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
        rw [Set.uIcc_of_le (le_of_lt ht₁.1)] at ht
        exact hw'_zero t ⟨ht.1, le_trans ht.2 (le_of_lt ht₁.2)⟩]
      simp
    have hw0 : w 0 = 0 := by simp [w, V, hS0]
    linarith
  have hu_t1 : u t₁ = 0 := hu_zero t₁ (Set.Ioo_subset_Icc_self ht₁)
  have hV_t1 : V t₁ = 0 := by
    have hsum : (V t₁).1 ^ 2 + (V t₁).2 ^ 2 = 0 := by
      have hcs := Real.cos_sq_add_sin_sq (Real.pi * t₁)
      have h1 : u t₁ ^ 2 + w t₁ ^ 2 = (V t₁).1 ^ 2 + (V t₁).2 ^ 2 := by
        dsimp [u, w]
        calc (Real.cos (Real.pi * t₁) * (V t₁).1 + σ * Real.sin (Real.pi * t₁) * (V t₁).2) ^ 2 +
              (-Real.sin (Real.pi * t₁) * (V t₁).1 + σ * Real.cos (Real.pi * t₁) * (V t₁).2) ^ 2
            = (Real.cos (Real.pi * t₁) ^ 2 + Real.sin (Real.pi * t₁) ^ 2) * (V t₁).1 ^ 2 +
              σ ^ 2 * (Real.cos (Real.pi * t₁) ^ 2 + Real.sin (Real.pi * t₁) ^ 2) * (V t₁).2 ^ 2 := by ring
          _ = (V t₁).1 ^ 2 + (V t₁).2 ^ 2 := by rw [hcs, hσ]; ring
      rw [← h1, hu_t1, hw_t1]
      norm_num
    exact Prod.ext
      (by change (V t₁).1 = 0; nlinarith [sq_nonneg (V t₁).1, sq_nonneg (V t₁).2])
      (by change (V t₁).2 = 0; nlinarith [sq_nonneg (V t₁).1, sq_nonneg (V t₁).2])
  apply hne
  rw [mfderiv_eq_fderiv]
  have hd := rect_hasDerivAt_s hH (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)
    (Set.Ioo_subset_Icc_self ht₁)
  have hfd : fderiv ℝ (fun s => H (s, t₁)) 0 1 = V t₁ := hd.deriv
  exact hfd.trans hV_t1

/-! ### 7. No geodesic variation between `semiGamma 1` and `semiGamma (-1)` -/

lemma geodesicVariation_energy_const {Γ : ℝ × ℝ → ℝ × ℝ}
    (hΓ : IsGeodesicVariation (ℝ × ℝ) (ℝ × ℝ) metricG (semiGamma 1) (semiGamma (-1)) Γ) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      curveEnergy (ℝ × ℝ) (ℝ × ℝ) metricG (fun t => Γ (s, t)) 0 1 = 10 * Real.pi ^ 2 := by
  rcases hΓ with ⟨hΓ_smooth, hΓ_geo, hΓ_end, hΓ_init⟩
  rw [contMDiffOn_prod_iff] at hΓ_smooth
  let E : ℝ → ℝ := fun s => curveEnergy (ℝ × ℝ) (ℝ × ℝ) metricG (fun t => Γ (s, t)) 0 1
  have hE_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      E s = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        confF ((Γ (s, t)).1 ^ 2 + (Γ (s, t)).2 ^ 2) *
          ((rectT 0 1 0 1 Γ (s, t)).1 ^ 2 + (rectT 0 1 0 1 Γ (s, t)).2 ^ 2) := by
    intro s hs
    dsimp [E]
    rw [curveEnergy_eq, Set.uIcc_of_le (by norm_num)]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [rect_derivWithin_t_eq (by norm_num) hΓ_smooth hs ht]
  have hE_cont : ContinuousOn E (Set.Icc 0 1) := by
    have hT := (contDiffOn_rectT (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
      hΓ_smooth).continuousOn
    have hF : ContinuousOn (fun p : ℝ × ℝ =>
        confF ((Γ p).1 ^ 2 + (Γ p).2 ^ 2) *
          ((rectT 0 1 0 1 Γ p).1 ^ 2 + (rectT 0 1 0 1 Γ p).2 ^ 2))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
      refine (contDiff_confF.continuous.comp_continuousOn ?_).mul ?_
      · exact ((continuous_fst.comp_continuousOn hΓ_smooth.continuousOn).pow 2).add
          ((continuous_snd.comp_continuousOn hΓ_smooth.continuousOn).pow 2)
      · exact ((continuous_fst.comp_continuousOn hT).pow 2).add
          ((continuous_snd.comp_continuousOn hT).pow 2)
    have hc : ContinuousOn (fun s => (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        confF ((Γ (s, t)).1 ^ 2 + (Γ (s, t)).2 ^ 2) *
          ((rectT 0 1 0 1 Γ (s, t)).1 ^ 2 + (rectT 0 1 0 1 Γ (s, t)).2 ^ 2)) (Set.Icc 0 1) :=
      continuousOn_const.mul (continuousOn_integral_rect (by norm_num) hF)
    exact hc.congr fun s hs => hE_eq s hs
  have hE_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt E 0 s := by
    intro s₀ hs₀
    let δ : ℝ := min s₀ (1 - s₀)
    have hδ : 0 < δ := lt_min hs₀.1 (sub_pos.mpr hs₀.2)
    let H : ℝ × ℝ → ℝ × ℝ := fun p => Γ (s₀ + δ * p.1, p.2)
    have hH_maps : Set.MapsTo (fun p : ℝ × ℝ => (s₀ + δ * p.1, p.2))
        (Set.Icc (-1) 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
      rintro ⟨u, t⟩ ⟨hu, ht⟩
      refine ⟨⟨?_, ?_⟩, ht⟩
      · have h1 : δ ≤ s₀ := min_le_left _ _
        nlinarith [hu.1]
      · have h2 : δ ≤ 1 - s₀ := min_le_right _ _
        nlinarith [hu.2]
    have hH_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ⊤ H
        (Set.Icc (-1) 1 ×ˢ Set.Icc 0 1) := by
      rw [contMDiffOn_prod_iff]
      have haff : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => (s₀ + δ * p.1, p.2))
          (Set.Icc (-1) 1 ×ˢ Set.Icc 0 1) := by
        have : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (s₀ + δ * p.1, p.2)) := by fun_prop
        exact this.contDiffOn
      exact hΓ_smooth.comp haff hH_maps
    have hgeo := (hΓ_geo s₀ (Set.Ioo_subset_Icc_self hs₀)).2.2 H hH_smooth
      (fun t _ => by simp [H])
      (fun u hu => by
        have hu' : s₀ + δ * u ∈ Set.Icc 0 1 := (hH_maps (x := (u, 0)) ⟨hu, by norm_num⟩).1
        exact ⟨by simp [H, (hΓ_end _ hu').1, (hΓ_end _ (Set.Ioo_subset_Icc_self hs₀)).1],
          by simp [H, (hΓ_end _ hu').2, (hΓ_end _ (Set.Ioo_subset_Icc_self hs₀)).2]⟩)
    have hlin : HasDerivAt (fun x : ℝ => (x - s₀) / δ) (1 / δ) s₀ := by
      simpa using ((hasDerivAt_id s₀).sub_const s₀).div_const δ
    have hgeo' : HasDerivAt (fun s => curveEnergy (ℝ × ℝ) (ℝ × ℝ) metricG
        (fun t => H (s, t)) 0 1) 0 ((s₀ - s₀) / δ) := by
      simpa using hgeo
    have hcomp := hgeo'.comp s₀ hlin
    have heq : (fun x => curveEnergy (ℝ × ℝ) (ℝ × ℝ) metricG
        (fun t => H ((x - s₀) / δ, t)) 0 1) = E := by
      ext x
      dsimp [H, E]
      have hne : δ ≠ 0 := ne_of_gt hδ
      have : s₀ + δ * ((x - s₀) / δ) = x := by field_simp; ring
      simp [this]
    change HasDerivAt (fun x => curveEnergy (ℝ × ℝ) (ℝ × ℝ) metricG
        (fun t => H ((x - s₀) / δ, t)) 0 1) (0 * (1 / δ)) s₀ at hcomp
    rw [heq, zero_mul] at hcomp
    exact hcomp
  have hE0 : E 0 = 10 * Real.pi ^ 2 := by
    dsimp [E]
    rw [curveEnergy_eq, Set.uIcc_of_le (by norm_num)]
    have heq : Set.EqOn (fun t => Γ (0, t)) (semiGamma 1) (Set.Icc 0 1) :=
      fun t ht => (hΓ_init t ht).1
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        confF ((Γ (0, t)).1 ^ 2 + (Γ (0, t)).2 ^ 2) *
          ((derivWithin (fun u => Γ (0, u)) (Set.Icc 0 1) t).1 ^ 2 +
            (derivWithin (fun u => Γ (0, u)) (Set.Icc 0 1) t).2 ^ 2) =
        confF ((semiGamma 1 t).1 ^ 2 + (semiGamma 1 t).2 ^ 2) *
          ((derivWithin (semiGamma 1) (Set.Icc 0 1) t).1 ^ 2 +
            (derivWithin (semiGamma 1) (Set.Icc 0 1) t).2 ^ 2) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [(hΓ_init t ht).1, derivWithin_congr heq ((hΓ_init t ht).1)]
    rw [intervalIntegral.integral_congr hcongr, ← Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← curveEnergy_eq, curveEnergy_semiGamma (by norm_num)]
  intro s hs
  by_cases hs0 : s = 0
  · rw [hs0]; exact hE0
  have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hs_pos)
    (hE_cont.mono (Set.Icc_subset_Icc le_rfl hs.2))
    (fun u hu => hE_deriv u ⟨hu.1, lt_of_lt_of_le hu.2 hs.2⟩)
    intervalIntegrable_const
  simp at hftc
  linarith

lemma exists_origin_in_homotopy {Γ : ℝ × ℝ → ℝ × ℝ}
    (hΓ_smooth : ContDiffOn ℝ ⊤ Γ (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hΓ_end : ∀ s ∈ Set.Icc (0 : ℝ) 1, Γ (s, 0) = semiGamma 1 0 ∧ Γ (s, 1) = semiGamma 1 1)
    (hΓ_init : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ (0, t) = semiGamma 1 t ∧ Γ (1, t) = semiGamma (-1) t) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, Γ (s, t) = (0, 0) := by
  by_contra hno
  push Not at hno
  have hdenom_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < (Γ (s, t)).1 ^ 2 + (Γ (s, t)).2 ^ 2 := by
    intro s hs t ht
    have hne := hno s hs t ht
    by_contra hle
    push Not at hle
    exact hne (Prod.ext (by nlinarith) (by nlinarith))
  have hS := contDiffOn_rectS (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hΓ_smooth
  have hT := contDiffOn_rectT (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hΓ_smooth
  have hTS := contDiffOn_rectS (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hT
  let ωT : ℝ × ℝ → ℝ := fun p =>
    ((Γ p).1 * (rectT 0 1 0 1 Γ p).2 - (Γ p).2 * (rectT 0 1 0 1 Γ p).1) /
      ((Γ p).1 ^ 2 + (Γ p).2 ^ 2)
  let ωS : ℝ × ℝ → ℝ := fun p =>
    ((Γ p).1 * (rectS 0 1 0 1 Γ p).2 - (Γ p).2 * (rectS 0 1 0 1 Γ p).1) /
      ((Γ p).1 ^ 2 + (Γ p).2 ^ 2)
  let ωTS : ℝ × ℝ → ℝ := fun p =>
    let x := (Γ p).1; let y := (Γ p).2
    let xs := (rectS 0 1 0 1 Γ p).1; let ys := (rectS 0 1 0 1 Γ p).2
    let xt := (rectT 0 1 0 1 Γ p).1; let yt := (rectT 0 1 0 1 Γ p).2
    let xts := (rectS 0 1 0 1 (rectT 0 1 0 1 Γ) p).1
    let yts := (rectS 0 1 0 1 (rectT 0 1 0 1 Γ) p).2
    ((xs * yt + x * yts - ys * xt - y * xts) * (x ^ 2 + y ^ 2) -
      (x * yt - y * xt) * (2 * (x * xs + y * ys))) / (x ^ 2 + y ^ 2) ^ 2
  have hdenom_cont : ContinuousOn (fun p : ℝ × ℝ => (Γ p).1 ^ 2 + (Γ p).2 ^ 2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    ((continuous_fst.comp_continuousOn hΓ_smooth.continuousOn).pow 2).add
      ((continuous_snd.comp_continuousOn hΓ_smooth.continuousOn).pow 2)
  have hωT_cont : ContinuousOn ωT (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    refine ContinuousOn.div ?_ hdenom_cont (fun p hp => ne_of_gt (hdenom_pos p.1 hp.1 p.2 hp.2))
    exact ((continuous_fst.comp_continuousOn hΓ_smooth.continuousOn).mul
        (continuous_snd.comp_continuousOn hT.continuousOn)).sub
      ((continuous_snd.comp_continuousOn hΓ_smooth.continuousOn).mul
        (continuous_fst.comp_continuousOn hT.continuousOn))
  have hωS_cont : ContinuousOn ωS (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    refine ContinuousOn.div ?_ hdenom_cont (fun p hp => ne_of_gt (hdenom_pos p.1 hp.1 p.2 hp.2))
    exact ((continuous_fst.comp_continuousOn hΓ_smooth.continuousOn).mul
        (continuous_snd.comp_continuousOn hS.continuousOn)).sub
      ((continuous_snd.comp_continuousOn hΓ_smooth.continuousOn).mul
        (continuous_fst.comp_continuousOn hS.continuousOn))
  have hωTS_cont : ContinuousOn ωTS (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    refine ContinuousOn.div ?_ (hdenom_cont.pow 2)
      (fun p hp => pow_ne_zero 2 (ne_of_gt (hdenom_pos p.1 hp.1 p.2 hp.2)))
    have hnum1 : ContinuousOn (fun p : ℝ × ℝ =>
        (rectS 0 1 0 1 Γ p).1 * (rectT 0 1 0 1 Γ p).2 +
        (Γ p).1 * (rectS 0 1 0 1 (rectT 0 1 0 1 Γ) p).2 -
        (rectS 0 1 0 1 Γ p).2 * (rectT 0 1 0 1 Γ p).1 -
        (Γ p).2 * (rectS 0 1 0 1 (rectT 0 1 0 1 Γ) p).1)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      ((((continuous_fst.comp_continuousOn hS.continuousOn).mul
          (continuous_snd.comp_continuousOn hT.continuousOn)).add
        ((continuous_fst.comp_continuousOn hΓ_smooth.continuousOn).mul
          (continuous_snd.comp_continuousOn hTS.continuousOn))).sub
        ((continuous_snd.comp_continuousOn hS.continuousOn).mul
          (continuous_fst.comp_continuousOn hT.continuousOn))).sub
        ((continuous_snd.comp_continuousOn hΓ_smooth.continuousOn).mul
          (continuous_fst.comp_continuousOn hTS.continuousOn))
    have hnum2 : ContinuousOn (fun p : ℝ × ℝ =>
        ((Γ p).1 * (rectT 0 1 0 1 Γ p).2 - (Γ p).2 * (rectT 0 1 0 1 Γ p).1) *
        (2 * ((Γ p).1 * (rectS 0 1 0 1 Γ p).1 + (Γ p).2 * (rectS 0 1 0 1 Γ p).2)))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      (((continuous_fst.comp_continuousOn hΓ_smooth.continuousOn).mul
          (continuous_snd.comp_continuousOn hT.continuousOn)).sub
        ((continuous_snd.comp_continuousOn hΓ_smooth.continuousOn).mul
          (continuous_fst.comp_continuousOn hT.continuousOn))).mul
        (continuousOn_const.mul
          (((continuous_fst.comp_continuousOn hΓ_smooth.continuousOn).mul
              (continuous_fst.comp_continuousOn hS.continuousOn)).add
            ((continuous_snd.comp_continuousOn hΓ_smooth.continuousOn).mul
              (continuous_snd.comp_continuousOn hS.continuousOn))))
    exact (hnum1.mul hdenom_cont).sub hnum2
  let W : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1, ωT (s, t)
  have hW_cont : ContinuousOn W (Set.Icc 0 1) := continuousOn_integral_rect (by norm_num) hωT_cont
  have hW_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt W 0 s := by
    intro s hs
    obtain ⟨C, hC⟩ := exists_bound_on_rect hωTS_cont
    have hdiff_s : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun x => ωT (x, t)) (ωTS (u, t)) u := by
      intro t ht u hu
      have hdΓ := rect_hasDerivAt_s hΓ_smooth hu ht
      have hdT := rect_hasDerivAt_s hT hu ht
      have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hdΓ
      have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hdΓ
      have hdt1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hdT
      have hdt2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hdT
      have hnum := (hd1.mul hdt2).sub (hd2.mul hdt1)
      have hden := (hd1.pow 2).add (hd2.pow 2)
      have hdiv : HasDerivAt (fun x => ωT (x, t)) _ u :=
        hnum.div hden (ne_of_gt (hdenom_pos u (Set.Ioo_subset_Icc_self hu) t ht))
      refine hdiv.congr_deriv ?_
      dsimp only [ωTS, Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      ring
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u t => ωT (u, t))
      (F' := fun u t => ωTS (u, t))
      (bound := fun _ => C)
      (s := Set.Ioo (0 : ℝ) 1) (x₀ := s) (a := 0) (b := 1) (μ := MeasureTheory.volume)
      (Ioo_mem_nhds hs.1 hs.2)
      (by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
        have hc : ContinuousOn (fun t => ωT (u, t)) (Set.Icc 0 1) :=
          hωT_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun t ht => ⟨Set.Ioo_subset_Icc_self hu, ht⟩)
        exact (hc.mono (by rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc)
      ((hωT_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨Set.Ioo_subset_Icc_self hs, ht⟩)).intervalIntegrable_of_Icc (by norm_num))
      (by
        have hc : ContinuousOn (fun t => ωTS (s, t)) (Set.Icc 0 1) :=
          hωTS_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun t ht => ⟨Set.Ioo_subset_Icc_self hs, ht⟩)
        exact (hc.mono (by rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc)
      (Filter.Eventually.of_forall fun t ht u hu =>
        hC u (Set.Ioo_subset_Icc_self hu) t
          (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (by norm_num)] at ht)))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun t ht u hu =>
        hdiff_s t (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (by norm_num)] at ht)) u hu)
    -- Now show ∫ t in 0..1, ωTS (s, t) = 0 by FTC using t ↦ ωS (s, t)
    have hzero : ∫ t in (0 : ℝ)..1, ωTS (s, t) = 0 := by
      have hωS_t_cont : ContinuousOn (fun t => ωS (s, t)) (Set.Icc 0 1) :=
        hωS_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨Set.Ioo_subset_Icc_self hs, ht⟩)
      have hωS_t_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun x => ωS (s, x)) (ωTS (s, t)) t := by
        intro t ht
        have hdΓ := rect_hasDerivAt_t hΓ_smooth (Set.Ioo_subset_Icc_self hs) ht
        have hdS := rect_hasDerivAt_t hS (Set.Ioo_subset_Icc_self hs) ht
        have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdΓ
        have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdΓ
        have hds1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdS
        have hds2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdS
        have hnum := (hd1.mul hds2).sub (hd2.mul hds1)
        have hden := (hd1.pow 2).add (hd2.pow 2)
        have hdiv : HasDerivAt (fun x => ωS (s, x)) _ t :=
          hnum.div hden
            (ne_of_gt (hdenom_pos s (Set.Ioo_subset_Icc_self hs) t (Set.Ioo_subset_Icc_self ht)))
        have hsym := rect_symm_mixed hΓ_smooth hs ht
        refine hdiv.congr_deriv ?_
        dsimp only [ωTS, Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
        rw [hsym]
        ring
      have hint : IntervalIntegrable (fun t => ωTS (s, t)) MeasureTheory.volume 0 1 :=
        (hωTS_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨Set.Ioo_subset_Icc_self hs, ht⟩)).intervalIntegrable_of_Icc (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
        hωS_t_cont hωS_t_deriv hint]
      have hS0 : rectS 0 1 0 1 Γ (s, 0) = 0 :=
        rectS_eq_zero_of_const hΓ_smooth (by norm_num) (fun u hu => (hΓ_end u hu).1) hs
      have hS1 : rectS 0 1 0 1 Γ (s, 1) = 0 :=
        rectS_eq_zero_of_const hΓ_smooth (by norm_num) (fun u hu => (hΓ_end u hu).2) hs
      simp [ωS, hS0, hS1]
    simpa [W, hzero] using hmain.2
  have hW_eq : W 1 = W 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      hW_cont hW_deriv intervalIntegrable_const
    simp at hftc
    linarith
  have hW0 : W 0 = Real.pi := by
    dsimp [W]
    have heq : Set.EqOn (fun t => Γ (0, t)) (semiGamma 1) (Set.Icc 0 1) :=
      fun t ht => (hΓ_init t ht).1
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ωT (0, t) = Real.pi := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have hT0 : rectT 0 1 0 1 Γ (0, t) =
          (-Real.pi * Real.sin (Real.pi * t), 1 * Real.pi * Real.cos (Real.pi * t)) := by
        rw [← rect_derivWithin_t_eq (by norm_num) hΓ_smooth (by norm_num) ht,
          derivWithin_congr heq (heq ht), derivWithin_semiGamma (by norm_num) ht]
      dsimp [ωT]
      rw [(hΓ_init t ht).1, hT0, semiGamma_norm_sq (by norm_num) t]
      unfold semiGamma
      have hcs := Real.cos_sq_add_sin_sq (Real.pi * t)
      calc (Real.cos (Real.pi * t) * (1 * Real.pi * Real.cos (Real.pi * t)) -
            1 * Real.sin (Real.pi * t) * (-Real.pi * Real.sin (Real.pi * t))) / 1
          = Real.pi * (Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2) := by ring
        _ = Real.pi := by rw [hcs, mul_one]
    rw [intervalIntegral.integral_congr hcongr]
    simp
  have hW1 : W 1 = -Real.pi := by
    dsimp [W]
    have heq : Set.EqOn (fun t => Γ (1, t)) (semiGamma (-1)) (Set.Icc 0 1) :=
      fun t ht => (hΓ_init t ht).2
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ωT (1, t) = -Real.pi := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have hT1 : rectT 0 1 0 1 Γ (1, t) =
          (-Real.pi * Real.sin (Real.pi * t), (-1) * Real.pi * Real.cos (Real.pi * t)) := by
        rw [← rect_derivWithin_t_eq (by norm_num) hΓ_smooth (by norm_num) ht,
          derivWithin_congr heq (heq ht), derivWithin_semiGamma (by norm_num) ht]
      dsimp [ωT]
      rw [(hΓ_init t ht).2, hT1, semiGamma_norm_sq (by norm_num) t]
      unfold semiGamma
      have hcs := Real.cos_sq_add_sin_sq (Real.pi * t)
      calc (Real.cos (Real.pi * t) * (-1 * Real.pi * Real.cos (Real.pi * t)) -
            -1 * Real.sin (Real.pi * t) * (-Real.pi * Real.sin (Real.pi * t))) / 1
          = -Real.pi * (Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2) := by ring
        _ = -Real.pi := by rw [hcs, mul_one]
    rw [intervalIntegral.integral_congr hcongr]
    simp
  linarith [Real.pi_pos]

lemma energy_gt_of_hits_origin {γ : ℝ → ℝ × ℝ}
    (hγ : ContDiffOn ℝ ⊤ γ (Set.Icc 0 1))
    (hγ0 : γ 0 = (1, 0))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (hγt₀ : γ t₀ = (0, 0)) :
    10 * Real.pi ^ 2 < curveEnergy (ℝ × ℝ) (ℝ × ℝ) metricG γ 0 1 := by
  let r2 : ℝ → ℝ := fun t => (γ t).1 ^ 2 + (γ t).2 ^ 2
  have hr2_cont : ContinuousOn r2 (Set.Icc 0 1) :=
    ((continuous_fst.comp_continuousOn hγ.continuousOn).pow 2).add
      ((continuous_snd.comp_continuousOn hγ.continuousOn).pow 2)
  have hr2_0 : r2 0 = 1 := by simp [r2, hγ0]
  have hr2_t0 : r2 t₀ = 0 := by simp [r2, hγt₀]
  let S : Set ℝ := {t ∈ Set.Icc 0 t₀ | (1 / 4 : ℝ) ≤ r2 t}
  have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_rfl, ht₀.1⟩, by linarith [hr2_0]⟩⟩
  have hS_bdd : BddAbove S := ⟨t₀, fun t ht => ht.1.2⟩
  have hS_closed : IsClosed S := by
    have h1 : S = Set.Icc 0 t₀ ∩ r2 ⁻¹' Set.Ici (1 / 4 : ℝ) := rfl
    rw [h1]
    exact (hr2_cont.mono (Set.Icc_subset_Icc le_rfl ht₀.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let t₁ : ℝ := sSup S
  have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₁_lt : t₁ < t₀ := by
    by_contra hge
    have heq : t₁ = t₀ := le_antisymm ht₁_mem.1.2 (not_lt.mp hge)
    have hle := ht₁_mem.2
    rw [heq, hr2_t0] at hle
    norm_num at hle
  have hr2_t1 : r2 t₁ = 1 / 4 := by
    apply le_antisymm _ ht₁_mem.2
    by_contra hgt
    push Not at hgt
    have hc := Metric.continuousWithinAt_iff.mp
      (hr2_cont t₁ ⟨ht₁_mem.1.1, le_trans ht₁_mem.1.2 ht₀.2⟩)
      (r2 t₁ - 1 / 4) (sub_pos.mpr hgt)
    obtain ⟨δ, hδ, hδ_spec⟩ := hc
    let t₂ := min t₀ (t₁ + δ / 2)
    have ht₂_gt : t₁ < t₂ := lt_min ht₁_lt (by linarith)
    have ht₂_Icc : t₂ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans ht₁_mem.1.1 (le_of_lt ht₂_gt), le_trans (min_le_left _ _) ht₀.2⟩
    have hdist : dist t₂ t₁ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂_gt)]
      have : t₂ ≤ t₁ + δ / 2 := min_le_right _ _
      linarith
    have hr2_t2 := hδ_spec ht₂_Icc hdist
    rw [Real.dist_eq, abs_lt] at hr2_t2
    have ht₂_mem : t₂ ∈ S := ⟨⟨le_trans ht₁_mem.1.1 (le_of_lt ht₂_gt), min_le_left _ _⟩,
      by linarith⟩
    have := le_csSup hS_bdd ht₂_mem
    linarith
  have hr2_le : ∀ t ∈ Set.Icc t₁ t₀, r2 t ≤ 1 / 4 := by
    intro t ht
    by_cases ht_eq : t = t₁
    · rw [ht_eq, hr2_t1]
    have ht_gt : t₁ < t := lt_of_le_of_ne ht.1 (Ne.symm ht_eq)
    by_contra hgt
    push Not at hgt
    have hmem : t ∈ S := ⟨⟨le_trans ht₁_mem.1.1 (le_of_lt ht_gt), ht.2⟩, le_of_lt hgt⟩
    have := le_csSup hS_bdd hmem
    linarith
  -- Bound the energy on [0, 1] by the energy on [t₁, t₀]
  rw [curveEnergy_eq, Set.uIcc_of_le (by norm_num)]
  have hcont_d : ContinuousOn (derivWithin γ (Set.Icc 0 1)) (Set.Icc 0 1) := by
    have hf := hγ.fderivWithin (m := ⊤) (uniqueDiffOn_Icc (by norm_num)) (by simp)
    have h1 : ContinuousOn (fun t => fderivWithin ℝ γ (Set.Icc 0 1) t 1) (Set.Icc 0 1) :=
      hf.continuousOn.clm_apply continuousOn_const
    exact h1.congr fun t _ => rfl
  let g_int : ℝ → ℝ := fun t =>
    confF (r2 t) * ((derivWithin γ (Set.Icc 0 1) t).1 ^ 2 + (derivWithin γ (Set.Icc 0 1) t).2 ^ 2)
  have hg_cont : ContinuousOn g_int (Set.Icc 0 1) :=
    (contDiff_confF.continuous.comp_continuousOn hr2_cont).mul
      (((continuous_fst.comp_continuousOn hcont_d).pow 2).add
        ((continuous_snd.comp_continuousOn hcont_d).pow 2))
  have hint_01 : IntervalIntegrable g_int MeasureTheory.volume 0 1 :=
    hg_cont.intervalIntegrable_of_Icc (by norm_num)
  have ht1_0 : 0 ≤ t₁ := ht₁_mem.1.1
  have ht0_1 : t₀ ≤ 1 := ht₀.2
  have hint_0t1 : IntervalIntegrable g_int MeasureTheory.volume 0 t₁ :=
    (hg_cont.mono (Set.Icc_subset_Icc le_rfl (le_trans (le_of_lt ht₁_lt) ht0_1))).intervalIntegrable_of_Icc ht1_0
  have hint_t1t0 : IntervalIntegrable g_int MeasureTheory.volume t₁ t₀ :=
    (hg_cont.mono (Set.Icc_subset_Icc ht1_0 ht0_1)).intervalIntegrable_of_Icc (le_of_lt ht₁_lt)
  have hint_t01 : IntervalIntegrable g_int MeasureTheory.volume t₀ 1 :=
    (hg_cont.mono (Set.Icc_subset_Icc (le_trans ht1_0 (le_of_lt ht₁_lt)) le_rfl)).intervalIntegrable_of_Icc ht0_1
  have hsplit : ∫ t in (0 : ℝ)..1, g_int t =
      (∫ t in (0 : ℝ)..t₁, g_int t) + (∫ t in t₁..t₀, g_int t) + (∫ t in t₀..1, g_int t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_0t1 hint_t1t0,
      intervalIntegral.integral_add_adjacent_intervals (hint_0t1.trans hint_t1t0) hint_t01]
  have hg_nn : ∀ t, 0 ≤ g_int t := fun t => mul_nonneg (le_of_lt (confF_pos _)) (by positivity)
  have hpart1 : 0 ≤ ∫ t in (0 : ℝ)..t₁, g_int t :=
    intervalIntegral.integral_nonneg ht1_0 (fun t _ => hg_nn t)
  have hpart3 : 0 ≤ ∫ t in t₀..1, g_int t :=
    intervalIntegral.integral_nonneg ht0_1 (fun t _ => hg_nn t)
  have hge_sub : ∫ t in t₁..t₀, g_int t ≤ ∫ t in (0 : ℝ)..1, g_int t := by linarith
  -- On [t₁, t₀], confF (r2 t) ≥ confF (1/4)
  have hvel_cont : ContinuousOn (fun t =>
      (derivWithin γ (Set.Icc 0 1) t).1 ^ 2 + (derivWithin γ (Set.Icc 0 1) t).2 ^ 2)
      (Set.Icc t₁ t₀) :=
    (((continuous_fst.comp_continuousOn hcont_d).pow 2).add
      ((continuous_snd.comp_continuousOn hcont_d).pow 2)).mono (Set.Icc_subset_Icc ht1_0 ht0_1)
  have hge_f : confF (1 / 4) * ∫ t in t₁..t₀,
      ((derivWithin γ (Set.Icc 0 1) t).1 ^ 2 + (derivWithin γ (Set.Icc 0 1) t).2 ^ 2) ≤
      ∫ t in t₁..t₀, g_int t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (le_of_lt ht₁_lt)
      ((continuousOn_const.mul hvel_cont).intervalIntegrable_of_Icc (le_of_lt ht₁_lt))
      hint_t1t0 ?_
    intro t ht
    dsimp [g_int]
    gcongr
    exact confF_anti (hr2_le t ht)
  -- Cauchy-Schwarz: (∫_{t₁}^{t₀} x')^2 ≤ (t₀ - t₁) * ∫_{t₁}^{t₀} x'^2 ≤ ∫_{t₁}^{t₀} x'^2
  have hcs_comp : ∀ (π : ℝ × ℝ →L[ℝ] ℝ),
      (π (γ t₀) - π (γ t₁)) ^ 2 ≤ ∫ t in t₁..t₀, (π (derivWithin γ (Set.Icc 0 1) t)) ^ 2 := by
    intro π
    have hftc : ∫ t in t₁..t₀, π (derivWithin γ (Set.Icc 0 1) t) = π (γ t₀) - π (γ t₁) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt ht₁_lt)
        ((π.continuous.comp_continuousOn hγ.continuousOn).mono (Set.Icc_subset_Icc ht1_0 ht0_1))
        ?_
        (((π.continuous.comp_continuousOn hcont_d).mono (Set.Icc_subset_Icc ht1_0 ht0_1)).intervalIntegrable_of_Icc
          (le_of_lt ht₁_lt))
      intro t ht
      have ht_in : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ht1_0 ht.1, lt_of_lt_of_le ht.2 ht0_1⟩
      have hd := ((hγ.differentiableOn (by simp) t (Set.Ioo_subset_Icc_self ht_in)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht_in.1 ht_in.2)
      exact π.hasFDerivAt.comp_hasDerivAt t hd
    rw [← hftc]
    let c := (∫ t in t₁..t₀, π (derivWithin γ (Set.Icc 0 1) t)) / (t₀ - t₁)
    have hlen : 0 < t₀ - t₁ := sub_pos.mpr ht₁_lt
    have hlen_le : t₀ - t₁ ≤ 1 := by linarith
    have hint1 : IntervalIntegrable (fun t => π (derivWithin γ (Set.Icc 0 1) t))
        MeasureTheory.volume t₁ t₀ :=
      ((π.continuous.comp_continuousOn hcont_d).mono (Set.Icc_subset_Icc ht1_0 ht0_1)).intervalIntegrable_of_Icc
        (le_of_lt ht₁_lt)
    have hint2 : IntervalIntegrable (fun t => (π (derivWithin γ (Set.Icc 0 1) t)) ^ 2)
        MeasureTheory.volume t₁ t₀ :=
      (((π.continuous.comp_continuousOn hcont_d).pow 2).mono (Set.Icc_subset_Icc ht1_0 ht0_1)).intervalIntegrable_of_Icc
        (le_of_lt ht₁_lt)
    have hsq_nn : 0 ≤ ∫ t in t₁..t₀, (π (derivWithin γ (Set.Icc 0 1) t) - c) ^ 2 :=
      intervalIntegral.integral_nonneg (le_of_lt ht₁_lt) (fun t _ => sq_nonneg _)
    have hexpand : ∫ t in t₁..t₀, (π (derivWithin γ (Set.Icc 0 1) t) - c) ^ 2 =
        (∫ t in t₁..t₀, (π (derivWithin γ (Set.Icc 0 1) t)) ^ 2) -
        2 * c * (∫ t in t₁..t₀, π (derivWithin γ (Set.Icc 0 1) t)) + (t₀ - t₁) * c ^ 2 := by
      have h1 : ∀ t, (π (derivWithin γ (Set.Icc 0 1) t) - c) ^ 2 =
          (π (derivWithin γ (Set.Icc 0 1) t)) ^ 2 - 2 * c * π (derivWithin γ (Set.Icc 0 1) t) + c ^ 2 := by
        intro t; ring
      simp_rw [h1]
      rw [intervalIntegral.integral_add (hint2.sub (hint1.const_mul (2 * c))) intervalIntegrable_const,
        intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * c)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp [smul_eq_mul]
    rw [hexpand] at hsq_nn
    have hc_mul : (t₀ - t₁) * c = ∫ t in t₁..t₀, π (derivWithin γ (Set.Icc 0 1) t) := by
      dsimp [c]; field_simp
    have hcs1 : (∫ t in t₁..t₀, π (derivWithin γ (Set.Icc 0 1) t)) ^ 2 ≤
        (t₀ - t₁) * ∫ t in t₁..t₀, (π (derivWithin γ (Set.Icc 0 1) t)) ^ 2 := by
      nlinarith [sq_nonneg c]
    have hnn_int : 0 ≤ ∫ t in t₁..t₀, (π (derivWithin γ (Set.Icc 0 1) t)) ^ 2 :=
      intervalIntegral.integral_nonneg (le_of_lt ht₁_lt) (fun t _ => sq_nonneg _)
    nlinarith
  have hcs1 := hcs_comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hcs2 := hcs_comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hcs1 hcs2
  have hint_x2 : IntervalIntegrable (fun t => (derivWithin γ (Set.Icc 0 1) t).1 ^ 2)
      MeasureTheory.volume t₁ t₀ :=
    (((continuous_fst.comp_continuousOn hcont_d).pow 2).mono (Set.Icc_subset_Icc ht1_0 ht0_1)).intervalIntegrable_of_Icc
      (le_of_lt ht₁_lt)
  have hint_y2 : IntervalIntegrable (fun t => (derivWithin γ (Set.Icc 0 1) t).2 ^ 2)
      MeasureTheory.volume t₁ t₀ :=
    (((continuous_snd.comp_continuousOn hcont_d).pow 2).mono (Set.Icc_subset_Icc ht1_0 ht0_1)).intervalIntegrable_of_Icc
      (le_of_lt ht₁_lt)
  have hvel_ge : (1 / 4 : ℝ) ≤ ∫ t in t₁..t₀,
      ((derivWithin γ (Set.Icc 0 1) t).1 ^ 2 + (derivWithin γ (Set.Icc 0 1) t).2 ^ 2) := by
    rw [intervalIntegral.integral_add hint_x2 hint_y2]
    have hsum : ((γ t₀).1 - (γ t₁).1) ^ 2 + ((γ t₀).2 - (γ t₁).2) ^ 2 = 1 / 4 := by
      rw [hγt₀]
      simpa [r2] using hr2_t1
    linarith
  have hE_gt : (4096 : ℝ) < (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, g_int t := by
    have hf_gt := confF_quarter_gt
    have hf_pos := confF_pos (1 / 4)
    have h1 : (1 / 4 : ℝ) * confF (1 / 4) ≤ ∫ t in t₁..t₀, g_int t := by
      nlinarith
    nlinarith
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_sq : 10 * Real.pi ^ 2 < 100 := by
    have hp : 0 < Real.pi := Real.pi_pos
    nlinarith
  change 10 * Real.pi ^ 2 < (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, g_int t
  linarith

lemma not_exists_geodesicVariation :
    ¬ ∃ Γ : ℝ × ℝ → ℝ × ℝ,
      IsGeodesicVariation (ℝ × ℝ) (ℝ × ℝ) metricG (semiGamma 1) (semiGamma (-1)) Γ := by
  rintro ⟨Γ, hΓ⟩
  have hconst := geodesicVariation_energy_const hΓ
  rcases hΓ with ⟨hΓ_smooth, _, hΓ_end, hΓ_init⟩
  rw [contMDiffOn_prod_iff] at hΓ_smooth
  obtain ⟨s₀, hs₀, t₀, ht₀, hzero⟩ := exists_origin_in_homotopy hΓ_smooth hΓ_end hΓ_init
  have hγ_smooth : ContDiffOn ℝ ⊤ (fun t => Γ (s₀, t)) (Set.Icc 0 1) :=
    hΓ_smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun t ht => ⟨hs₀, ht⟩)
  have hγ0 : Γ (s₀, 0) = (1, 0) := by
    rw [(hΓ_end s₀ hs₀).1]
    simp [semiGamma]
  have hgt := energy_gt_of_hits_origin hγ_smooth hγ0 ht₀ hzero
  have heq := hconst s₀ hs₀
  linarith

end OMA.P_mo_491730

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491730.main) := by
  intro hmain
  have h1 := OMA.P_mo_491730.isGeodesicOn01_semiGamma (σ := 1) (by norm_num)
  have h2 := OMA.P_mo_491730.isGeodesicOn01_semiGamma (σ := -1) (by norm_num)
  have h0 : OMA.P_mo_491730.semiGamma 1 0 = OMA.P_mo_491730.semiGamma (-1) 0 := by
    simp [OMA.P_mo_491730.semiGamma]
  have h1' : OMA.P_mo_491730.semiGamma 1 1 = OMA.P_mo_491730.semiGamma (-1) 1 := by
    simp [OMA.P_mo_491730.semiGamma]
  have hlen :
      curveLength (ℝ × ℝ) (ℝ × ℝ) OMA.P_mo_491730.metricG (OMA.P_mo_491730.semiGamma 1) 0 1 =
      curveLength (ℝ × ℝ) (ℝ × ℝ) OMA.P_mo_491730.metricG (OMA.P_mo_491730.semiGamma (-1)) 0 1 := by
    rw [OMA.P_mo_491730.curveLength_semiGamma (by norm_num),
      OMA.P_mo_491730.curveLength_semiGamma (by norm_num)]
  have hnc1 : ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      ¬ HasConjugatePointOn (ℝ × ℝ) (ℝ × ℝ) OMA.P_mo_491730.metricG (OMA.P_mo_491730.semiGamma 1) t₀ :=
    fun _ ht₀ => OMA.P_mo_491730.not_hasConjugatePointOn_semiGamma (by norm_num) ht₀
  have hnc2 : ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      ¬ HasConjugatePointOn (ℝ × ℝ) (ℝ × ℝ) OMA.P_mo_491730.metricG (OMA.P_mo_491730.semiGamma (-1)) t₀ :=
    fun _ ht₀ => OMA.P_mo_491730.not_hasConjugatePointOn_semiGamma (by norm_num) ht₀
  have hex := hmain (ℝ × ℝ) (ℝ × ℝ) OMA.P_mo_491730.metricG OMA.P_mo_491730.metricG_complete
    (OMA.P_mo_491730.semiGamma 1) (OMA.P_mo_491730.semiGamma (-1))
    h1 h2 h0 h1' hlen hnc1 hnc2
  exact OMA.P_mo_491730.not_exists_geodesicVariation hex
