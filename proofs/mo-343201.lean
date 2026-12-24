import OMAStatements.S_mo_343201

open scoped unitInterval Topology RealInnerProductSpace NNReal
open MeasureTheory Metric Set

noncomputable section

namespace BrouwerMod

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private lemma smooth_retraction_of_nullhomotopy (n : ℕ)
    (H : C(I × Metric.sphere (0 : Euc n) 1, Metric.sphere (0 : Euc n) 1))
    (c0 : Metric.sphere (0 : Euc n) 1)
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) = c0) :
    ∃ g : Euc n → Euc n, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x, ‖g x‖ = 1) ∧ (∀ x, ‖x‖ = 1 → g x = x) := by
  let tParam : Euc n → I := fun x => Set.projIcc 0 1 zero_le_one (2 - 4 * ‖x‖)
  let r : Euc n → Euc n := fun x =>
    if hx : x = 0 then (c0 : Euc n)
    else (H (tParam x, ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩) : Euc n)
  have hr_ball : ∀ x ∈ Metric.ball (0 : Euc n) (1 / 4 : ℝ), r x = (c0 : Euc n) := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    by_cases hx0 : x = 0
    · simp [r, hx0]
    · simp only [r, dif_neg hx0]
      have ht : tParam x = 1 :=
        Set.projIcc_of_right_le zero_le_one (by linarith)
      rw [ht, h1]
  have hr_cont : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : ‖x‖ < 1 / 4
    · have hev : r =ᶠ[𝓝 x] fun _ => (c0 : Euc n) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx))
          (fun y hy => hr_ball y hy)
      exact continuousAt_const.congr hev.symm
    · have hx0 : x ≠ 0 := by
        intro h
        rw [h, norm_zero] at hx
        norm_num at hx
      have hopen : IsOpen ({(0 : Euc n)}ᶜ) := isOpen_compl_singleton
      let uMap : Euc n → Euc n := fun y => ‖y‖⁻¹ • y
      have hu_cont : ContinuousAt uMap x :=
        (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx0)).smul continuousAt_id
      have ht_cont : Continuous tParam :=
        continuous_projIcc.comp (continuous_const.sub (continuous_const.mul continuous_norm))
      have hsub : ContinuousAt (fun y : Euc n =>
          if hy : y = 0 then c0
          else (⟨uMap y, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩ : Metric.sphere (0 : Euc n) 1)) x := by
        rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
        refine hu_cont.congr ?_
        filter_upwards [hopen.mem_nhds hx0] with y hy
        rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
        simp [dif_neg hy]
      have hcomp : ContinuousAt (fun y =>
          (H (tParam y, if hy : y = 0 then c0 else ⟨uMap y, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩) : Euc n)) x :=
        continuous_subtype_val.continuousAt.comp
          (H.continuous.continuousAt.comp (ht_cont.continuousAt.prodMk hsub))
      refine hcomp.congr ?_
      filter_upwards [hopen.mem_nhds hx0] with y hy
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
      simp [r, uMap, hy]
  have hr_norm : ∀ x, ‖r x‖ = 1 := by
    intro x
    by_cases hx0 : x = 0
    · simp [r, hx0, mem_sphere_zero_iff_norm.mp c0.2]
    · simp [r, dif_neg hx0, mem_sphere_zero_iff_norm.mp (H _).2]
  have hr_outer : ∀ x, (1 / 2 : ℝ) ≤ ‖x‖ → r x = ‖x‖⁻¹ • x := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h; rw [h, norm_zero] at hx; norm_num at hx
    simp only [r, dif_neg hx0]
    have ht : tParam x = 0 :=
      Set.projIcc_of_le_left zero_le_one (by linarith)
    rw [ht, h0]
  -- Stone-Weierstrass smooth approximation on closedBall 0 1
  let A : Subalgebra ℝ C(Euc n, ℝ) :=
    { carrier := {f : C(Euc n, ℝ) | ContDiff ℝ (⊤ : ℕ∞) f}
      mul_mem' := fun {a b} ha hb => show ContDiff ℝ (⊤ : ℕ∞) (fun x => a x * b x) from
        ContDiff.mul ha hb
      one_mem' := show ContDiff ℝ (⊤ : ℕ∞) (fun _ => (1 : ℝ)) from contDiff_const
      add_mem' := fun {a b} ha hb => show ContDiff ℝ (⊤ : ℕ∞) (fun x => a x + b x) from
        ContDiff.add ha hb
      zero_mem' := show ContDiff ℝ (⊤ : ℕ∞) (fun _ => (0 : ℝ)) from contDiff_const
      algebraMap_mem' := fun c => show ContDiff ℝ (⊤ : ℕ∞) (fun _ => c) from contDiff_const }
  have hA_sep : A.SeparatesPoints := by
    intro x y hxy
    have hne : ∃ i : Fin (n + 1), x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (by ext i; exact hall i)
    obtain ⟨i, hi⟩ := hne
    let fi : C(Euc n, ℝ) := ⟨fun z => z i, (EuclideanSpace.proj i).continuous⟩
    refine ⟨fi, ⟨fi, ?_, rfl⟩, hi⟩
    show ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ)
    exact (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).contDiff
  have hε_pos : (0 : ℝ) < 1 / (4 * ((n + 1 : ℕ) : ℝ)) := by positivity
  have happrox : ∀ i : Fin (n + 1), ∃ fi ∈ A,
      ∀ x ∈ Metric.closedBall (0 : Euc n) 1, ‖fi x - r x i‖ < 1 / (4 * ((n + 1 : ℕ) : ℝ)) := by
    intro i
    let ri : C(Euc n, ℝ) := ⟨fun x => r x i, (EuclideanSpace.proj i).continuous.comp hr_cont⟩
    exact ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hA_sep ri (isCompact_closedBall (0 : Euc n) 1) hε_pos
  choose pCoord hpCoord_mem hpCoord_near using happrox
  let p : Euc n → Euc n := fun x =>
    ∑ i : Fin (n + 1), (pCoord i x) • EuclideanSpace.single i (1 : ℝ)
  have hp_smooth : ContDiff ℝ (⊤ : ℕ∞) p := by
    refine ContDiff.sum fun i _ => ?_
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (pCoord i) := hpCoord_mem i
    exact hcd.smul contDiff_const
  have hp_near : ∀ x ∈ Metric.closedBall (0 : Euc n) 1, ‖p x - r x‖ < 1 / 4 := by
    intro x hx
    have hrx : r x = ∑ i : Fin (n + 1), (r x i) • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    have hdiff : p x - r x =
        ∑ i : Fin (n + 1), (pCoord i x - r x i) • EuclideanSpace.single i (1 : ℝ) := by
      calc p x - r x =
            (∑ i : Fin (n + 1), (pCoord i x) • EuclideanSpace.single i (1 : ℝ)) -
              ∑ i : Fin (n + 1), (r x i) • EuclideanSpace.single i (1 : ℝ) := by rw [← hrx]
        _ = ∑ i : Fin (n + 1), ((pCoord i x) • EuclideanSpace.single i (1 : ℝ) -
              (r x i) • EuclideanSpace.single i (1 : ℝ)) := by rw [← Finset.sum_sub_distrib]
        _ = ∑ i : Fin (n + 1), (pCoord i x - r x i) • EuclideanSpace.single i (1 : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
    rw [hdiff]
    calc ‖∑ i : Fin (n + 1), (pCoord i x - r x i) • EuclideanSpace.single i (1 : ℝ)‖
        ≤ ∑ i : Fin (n + 1), ‖(pCoord i x - r x i) • EuclideanSpace.single i (1 : ℝ)‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin (n + 1), ‖pCoord i x - r x i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
      _ < ∑ _i : Fin (n + 1), (1 / (4 * ((n + 1 : ℕ) : ℝ))) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hpCoord_near i x hx
      _ = 1 / 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hpos]
  -- Smooth radial cutoff χ(‖x‖²)
  let bump : ContDiffBump (0 : ℝ) := ⟨1 / 3, 1 / 2, by norm_num, by norm_num⟩
  let χ : Euc n → ℝ := fun x => bump (‖x‖ ^ 2)
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ := bump.contDiff.comp (contDiff_norm_sq ℝ)
  let q : Euc n → Euc n := fun x => χ x • p x + (1 - χ x) • (‖x‖⁻¹ • x)
  have hχ_one : ∀ x, ‖x‖ < 1 / 2 → χ x = 1 := by
    intro x hx
    apply bump.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (sq_nonneg _)]
    change ‖x‖ ^ 2 ≤ (1 / 3 : ℝ)
    nlinarith [norm_nonneg x]
  have hχ_zero : ∀ x, (3 / 4 : ℝ) ≤ ‖x‖ → χ x = 0 := by
    intro x hx
    apply bump.zero_of_le_dist
    rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
    change (1 / 2 : ℝ) ≤ ‖x‖ ^ 2
    nlinarith
  have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) q := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < 1 / 2
    · have hev : q =ᶠ[𝓝 x] p := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
        have h1 : χ y = 1 := hχ_one y (mem_ball_zero_iff.mp hy)
        simp [q, h1]
      exact hp_smooth.contDiffAt.congr_of_eventuallyEq hev
    · have hx0 : x ≠ 0 := by
        intro h; rw [h, norm_zero] at hx; norm_num at hx
      have hnorm_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Euc n => ‖y‖) x :=
        contDiffAt_norm ℝ hx0
      have hrad_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Euc n => ‖y‖⁻¹ • y) x :=
        (hnorm_cd.inv (norm_ne_zero_iff.mpr hx0)).smul contDiffAt_id
      exact (hχ_smooth.contDiffAt.smul hp_smooth.contDiffAt).add
        ((contDiffAt_const.sub hχ_smooth.contDiffAt).smul hrad_cd)
  have hq_ne : ∀ x, q x ≠ 0 := by
    intro x
    by_cases hx : ‖x‖ ≤ 1
    · have hdist : ‖q x - r x‖ < 1 / 4 := by
        by_cases hx2 : ‖x‖ < 1 / 2
        · have h1 : χ x = 1 := hχ_one x hx2
          simpa [q, h1] using hp_near x (mem_closedBall_zero_iff.mpr hx)
        · have hge : (1 / 2 : ℝ) ≤ ‖x‖ := le_of_not_gt hx2
          have hrx : r x = ‖x‖⁻¹ • x := hr_outer x hge
          have hsub : q x - r x = χ x • (p x - r x) := by
            simp only [q, ← hrx]
            module
          rw [hsub, norm_smul, Real.norm_of_nonneg (bump.nonneg' _)]
          calc χ x * ‖p x - r x‖ ≤ 1 * ‖p x - r x‖ :=
                mul_le_mul_of_nonneg_right bump.le_one (norm_nonneg _)
            _ = ‖p x - r x‖ := one_mul _
            _ < 1 / 4 := hp_near x (mem_closedBall_zero_iff.mpr hx)
      intro hq0
      rw [hq0, zero_sub, norm_neg, hr_norm] at hdist
      norm_num at hdist
    · have hge : (3 / 4 : ℝ) ≤ ‖x‖ := by linarith
      have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hge; norm_num at hge
      have h0 : χ x = 0 := hχ_zero x hge
      have hqx : q x = ‖x‖⁻¹ • x := by simp [q, h0]
      rw [hqx]
      exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx0)) hx0
  let g : Euc n → Euc n := fun x => ‖q x‖⁻¹ • q x
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    have hnq : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ‖q y‖) x :=
      (contDiffAt_norm ℝ (hq_ne x)).comp x hq_smooth.contDiffAt
    exact (hnq.inv (norm_ne_zero_iff.mpr (hq_ne x))).smul hq_smooth.contDiffAt
  · intro x
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hq_ne x))]
  · intro x hx
    have h0 : χ x = 0 := hχ_zero x (by linarith)
    have hqx : q x = x := by simp [q, h0, hx]
    simp [g, hqx, hx]

private lemma det_id_add_pos_of_norm_lt_one {n : ℕ} (B : Euc n →L[ℝ] Euc n) (hB : ‖B‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ (Euc n) + B).det := by
  let f : ℝ → ℝ := fun s => (ContinuousLinearMap.id ℝ (Euc n) + s • B).det
  have hf_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≠ 0 := by
    intro s hs hdet
    have hker : LinearMap.ker (ContinuousLinearMap.id ℝ (Euc n) + s • B).toLinearMap ≠ ⊥ :=
      LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hv0 : v + s • B v = 0 := hv_mem
    have hveq : v = -(s • B v) := eq_neg_of_add_eq_zero_left hv0
    have hnorm : ‖v‖ ≤ s * ‖B‖ * ‖v‖ := by
      calc ‖v‖ = ‖-(s • B v)‖ := congrArg norm hveq
        _ = |s| * ‖B v‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ = s * ‖B v‖ := by rw [abs_of_nonneg hs.1]
        _ ≤ s * (‖B‖ * ‖v‖) := mul_le_mul_of_nonneg_left (B.le_opNorm v) hs.1
        _ = s * ‖B‖ * ‖v‖ := by ring
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hsB : s * ‖B‖ < 1 := by
      calc s * ‖B‖ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg B)
        _ = ‖B‖ := one_mul _
        _ < 1 := hB
    nlinarith
  have hf_cont : Continuous f := by
    let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
    have heq : f = fun s => Matrix.det (LinearMap.toMatrix b b
        (ContinuousLinearMap.id ℝ (Euc n) + s • B).toLinearMap) := by
      ext s
      exact (LinearMap.det_toMatrix b _).symm
    rw [heq]
    simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine continuous_finsetSum _ fun τ _ => continuous_const.mul <|
      continuous_finsetProd _ fun i _ => ?_
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.toLinearMap_add,
      LinearMap.add_apply, map_add, Finsupp.coe_add, Pi.add_apply]
    have hsmul : (fun s : ℝ => (b.repr ((s • B).toLinearMap (b i))) (τ i)) =
        fun s : ℝ => s * (b.repr (B (b i))) (τ i) := by
      ext s
      simp
    exact continuous_const.add
      ((continuous_id.mul continuous_const).congr fun s => (congrFun hsmul s).symm)
  by_contra hle
  push Not at hle
  have hlt : f 1 < 0 := lt_of_le_of_ne (by simpa [f] using hle) (hf_ne 1 ⟨zero_le_one, le_rfl⟩)
  have hf0 : f 0 = 1 := by
    simp [f, ContinuousLinearMap.det]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hlt.le, by linarith⟩
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hf_cont.continuousOn h0_mem
  exact hf_ne s hs hfs

private lemma det_fderiv_eq_zero_of_norm_eq_one {n : ℕ} {g : Euc n → Euc n}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hnorm : ∀ x, ‖g x‖ = 1) (x : Euc n) :
    (fderiv ℝ g x).det = 0 := by
  have hd : HasFDerivAt g (fderiv ℝ g x) x :=
    (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hinner : HasFDerivAt (fun y => ⟪g y, g y⟫)
      (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Euc n)).deriv (g x, g x)).comp
        ((fderiv ℝ g x).prod (fderiv ℝ g x))) x := by
    change HasFDerivAt ((fun p : Euc n × Euc n => ⟪p.1, p.2⟫) ∘ fun y => (g y, g y)) _ x
    exact ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Euc n)).hasFDerivAt (g x, g x)).comp x
      (hd.prodMk hd)
  have hconst : (fun y => ⟪g y, g y⟫) = fun _ => (1 : ℝ) := by
    ext y
    rw [real_inner_self_eq_norm_sq, hnorm y, one_pow]
  have hzero : HasFDerivAt (fun y : Euc n => ⟪g y, g y⟫) (0 : Euc n →L[ℝ] ℝ) x := by
    rw [hconst]
    exact hasFDerivAt_const (1 : ℝ) x
  have hfeq : ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Euc n)).deriv (g x, g x)).comp
      ((fderiv ℝ g x).prod (fderiv ℝ g x)) = 0 :=
    hinner.unique hzero
  have horth : ∀ v : Euc n, ⟪g x, fderiv ℝ g x v⟫ = 0 := by
    intro v
    have hv := congrArg (fun L : Euc n →L[ℝ] ℝ => L v) hfeq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply, zero_apply] at hv
    rw [real_inner_comm (fderiv ℝ g x v) (g x)] at hv
    rw [real_inner_comm]
    linarith
  by_contra hdet
  have hker : LinearMap.ker (fderiv ℝ g x).toLinearMap = ⊥ := by
    by_contra hk
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)
  have hsurj : Function.Surjective (fderiv ℝ g x).toLinearMap :=
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
  obtain ⟨v, hv⟩ := hsurj (g x)
  have hv' : fderiv ℝ g x v = g x := hv
  have h0 : ⟪g x, g x⟫ = 0 := by
    have := horth v
    rwa [hv'] at this
  rw [real_inner_self_eq_norm_sq, hnorm x, one_pow] at h0
  norm_num at h0

private lemma integral_det_is_polynomial {n : ℕ} {u : Euc n → Euc n}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ∃ P : Polynomial ℝ, ∀ t : ℝ,
      ∫ x in Metric.ball (0 : Euc n) 1,
        (ContinuousLinearMap.id ℝ (Euc n) + t • fderiv ℝ u x).det = P.eval t := by
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let B : Euc n → Fin (n + 1) → Fin (n + 1) → ℝ := fun x i j =>
    LinearMap.toMatrix b b (fderiv ℝ u x).toLinearMap i j
  have hB_cont : ∀ i j, Continuous (fun x => B x i j) := by
    intro i j
    have hfderiv_cont : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
    have hev : Continuous (fun x => fderiv ℝ u x (b j)) :=
      (ContinuousLinearMap.apply ℝ (Euc n) (b j)).continuous.comp hfderiv_cont
    have : (fun x => B x i j) = fun x => (fderiv ℝ u x (b j)) i := by
      ext x
      simp [B, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis]
    rw [this]
    exact (EuclideanSpace.proj i).continuous.comp hev
  let δ : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => if i = j then 1 else 0
  let Ccoeff : Equiv.Perm (Fin (n + 1)) → Finset (Fin (n + 1)) → Euc n → ℝ :=
    fun τ S x => ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      (∏ i ∈ Finset.univ \ S, δ (τ i) i) * (∏ i ∈ S, B x (τ i) i)
  have hC_int : ∀ τ S, IntegrableOn (Ccoeff τ S) (Metric.ball (0 : Euc n) 1) := by
    intro τ S
    have hcont : Continuous (Ccoeff τ S) := by
      refine continuous_const.mul (continuous_finsetProd _ fun i _ => hB_cont (τ i) i)
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  let P : Polynomial ℝ :=
    ∑ τ : Equiv.Perm (Fin (n + 1)), ∑ S : Finset (Fin (n + 1)),
      Polynomial.C (∫ x in Metric.ball (0 : Euc n) 1, Ccoeff τ S x) * Polynomial.X ^ S.card
  refine ⟨P, fun t => ?_⟩
  have hdet_eq : ∀ x : Euc n,
      (ContinuousLinearMap.id ℝ (Euc n) + t • fderiv ℝ u x).det =
      ∑ τ : Equiv.Perm (Fin (n + 1)), ∑ S : Finset (Fin (n + 1)),
        t ^ S.card * Ccoeff τ S x := by
    intro x
    rw [show (ContinuousLinearMap.id ℝ (Euc n) + t • fderiv ℝ u x).det =
        Matrix.det (LinearMap.toMatrix b b
          (ContinuousLinearMap.id ℝ (Euc n) + t • fderiv ℝ u x).toLinearMap) from
        (LinearMap.det_toMatrix b _).symm,
      Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hentry : ∀ i : Fin (n + 1),
        LinearMap.toMatrix b b
          (ContinuousLinearMap.id ℝ (Euc n) + t • fderiv ℝ u x).toLinearMap (τ i) i =
        t * B x (τ i) i + δ (τ i) i := by
      intro i
      rw [LinearMap.toMatrix_apply, ContinuousLinearMap.toLinearMap_add, LinearMap.add_apply,
        map_add, Finsupp.coe_add, Pi.add_apply]
      have h0 : (b.repr ((ContinuousLinearMap.id ℝ (Euc n)).toLinearMap (b i))) (τ i) =
          if i = τ i then (1 : ℝ) else 0 := by
        change (b.repr (b i)) (τ i) = _
        rw [Module.Basis.repr_self, Finsupp.single_apply]
      have h1 : (b.repr ((t • fderiv ℝ u x).toLinearMap (b i))) (τ i) = t * B x (τ i) i := by
        change (b.repr (t • fderiv ℝ u x (b i))) (τ i) = _
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        dsimp only [B]
        rw [LinearMap.toMatrix_apply]
        rfl
      rw [h0, h1]
      have hδ : (if i = τ i then (1 : ℝ) else 0) = δ (τ i) i := by
        dsimp only [δ]
        by_cases h : i = τ i
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
      rw [hδ]
      exact add_comm _ _
    simp_rw [hentry, Finset.prod_add, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    simp only [Ccoeff]
    ring
  simp_rw [hdet_eq]
  rw [MeasureTheory.integral_finsetSum _ fun τ _ =>
      MeasureTheory.integrable_finsetSum _ fun S _ => (hC_int τ S).const_mul _]
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun S _ => (hC_int τ S).const_mul _]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [MeasureTheory.integral_const_mul, mul_comm]

theorem sphere_not_nullhomotopic (n : ℕ) :
    ¬ ∃ (H : C(I × Metric.sphere (0 : Euc n) 1, Metric.sphere (0 : Euc n) 1))
        (c0 : Metric.sphere (0 : Euc n) 1),
      (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = c0) := by
  rintro ⟨H, c0, h0, h1⟩
  obtain ⟨g, hg_smooth, hg_norm, hg_sphere⟩ :=
    smooth_retraction_of_nullhomotopy n H c0 h0 h1
  let u : Euc n → Euc n := fun x => g x - x
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u := hg_smooth.sub contDiff_id
  have hA_cont : Continuous (fun x => ‖fderiv ℝ u x‖) :=
    continuous_norm.comp (hu_smooth.continuous_fderiv (by simp))
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Euc n) 1).exists_bound_of_continuousOn
    hA_cont.continuousOn
  let M : ℝ≥0 := ⟨max M0 0, le_max_right _ _⟩
  have hA_le : ∀ x ∈ Metric.closedBall (0 : Euc n) 1, ‖fderiv ℝ u x‖ ≤ (M : ℝ) := by
    intro x hx
    have h1 := hM0 x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact le_trans h1 (le_max_left _ _)
  have hu_lip : LipschitzOnWith M u (Metric.closedBall (0 : Euc n) 1) := by
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (hu_smooth.differentiable (by simp)).differentiableAt) ?_
      (convex_closedBall (0 : Euc n) 1)
    intro x hx
    exact NNReal.coe_le_coe.mp (hA_le x hx)
  let uExt : Euc n → Euc n := fun x => if ‖x‖ ≤ 1 then u x else 0
  have huExt_zero : ∀ x, 1 ≤ ‖x‖ → uExt x = 0 := by
    intro x hx
    by_cases h1 : ‖x‖ ≤ 1
    · have heq : ‖x‖ = 1 := le_antisymm h1 hx
      simp [uExt, h1, u, hg_sphere x heq]
    · simp [uExt, h1]
  have huExt_lip_aux : ∀ x y : Euc n, ‖x‖ ≤ 1 → 1 < ‖y‖ →
      ‖uExt x - uExt y‖ ≤ (M : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    let φ : ℝ → ℝ := fun s => ‖x + s • (y - x)‖
    have hφ_cont : Continuous φ :=
      continuous_norm.comp (continuous_const.add (continuous_id.smul continuous_const))
    have h1_mem : (1 : ℝ) ∈ Set.Icc (φ 0) (φ 1) := by
      simp [φ, hx, hy.le]
    obtain ⟨s, hs, hφs⟩ := intermediate_value_Icc (zero_le_one' ℝ) hφ_cont.continuousOn h1_mem
    let z : Euc n := x + s • (y - x)
    have hz_norm : ‖z‖ = 1 := hφs
    have huz : u z = 0 := by simp [u, hg_sphere z hz_norm]
    have hux : uExt x = u x := if_pos hx
    have huy : uExt y = 0 := if_neg (not_le.mpr hy)
    rw [hux, huy, sub_zero, ← sub_zero (u x), ← huz]
    have hlip := hu_lip.norm_sub_le (mem_closedBall_zero_iff.mpr hx)
      (mem_closedBall_zero_iff.mpr hz_norm.le)
    calc ‖u x - u z‖ ≤ (M : ℝ) * ‖x - z‖ := hlip
      _ = (M : ℝ) * (s * ‖x - y‖) := by
          have hxz : x - z = (-s) • (y - x) := by simp [z, neg_smul]
          rw [hxz, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs.1, norm_sub_rev]
      _ ≤ (M : ℝ) * (1 * ‖x - y‖) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)) M.2
      _ = (M : ℝ) * ‖x - y‖ := by rw [one_mul]
  have huExt_lip : LipschitzWith M uExt := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    by_cases hx : ‖x‖ ≤ 1 <;> by_cases hy : ‖y‖ ≤ 1
    · simp only [uExt, if_pos hx, if_pos hy]
      exact hu_lip.norm_sub_le (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)
    · exact huExt_lip_aux x y hx (lt_of_not_ge hy)
    · rw [norm_sub_rev (uExt x), norm_sub_rev x]
      exact huExt_lip_aux y x hy (lt_of_not_ge hx)
    · simp only [uExt, if_neg hx, if_neg hy, sub_self, norm_zero]
      positivity
  let ε : ℝ := 1 / (2 * ((M : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  have hV_const : ∀ t ∈ Set.Ioo (0 : ℝ) ε,
      ∫ x in Metric.ball (0 : Euc n) 1,
        (ContinuousLinearMap.id ℝ (Euc n) + t • fderiv ℝ u x).det =
      volume.real (Metric.ball (0 : Euc n) 1) := by
    intro t ht
    have htM : t * (M : ℝ) < 1 / 2 := by
      have h1 : t * ((M : ℝ) + 1) < 1 / 2 := by
        have hpos : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
        have hlt := ht.2
        rw [show ε = 1 / (2 * ((M : ℝ) + 1)) from rfl, lt_div_iff₀ hpos] at hlt
        linarith
      nlinarith [ht.1]
    let h : Euc n → Euc n := fun x => x + t • uExt x
    have hh_inj : Function.Injective h := by
      intro x y hxy
      have hsub : x - y = -(t • (uExt x - uExt y)) := by
        have : (x + t • uExt x) - (y + t • uExt y) = 0 := sub_eq_zero.mpr hxy
        calc x - y = (x + t • uExt x) - (y + t • uExt y) - t • (uExt x - uExt y) := by
              rw [smul_sub]; abel
          _ = -(t • (uExt x - uExt y)) := by rw [this, zero_sub]
      have hnorm : ‖x - y‖ ≤ (t * (M : ℝ)) * ‖x - y‖ := by
        calc ‖x - y‖ = ‖-(t • (uExt x - uExt y))‖ := congrArg norm hsub
          _ = t * ‖uExt x - uExt y‖ := by
              rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.1.le]
          _ ≤ t * ((M : ℝ) * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using huExt_lip.dist_le_mul x y)
                ht.1.le
          _ = (t * (M : ℝ)) * ‖x - y‖ := by ring
      have h0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hh_surj : Function.Surjective h := by
      intro y
      let F : Euc n → Euc n := fun x => y - t • uExt x
      have hF_contr : ContractingWith (1 / 2 : ℝ≥0) F := by
        refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : F a - F b = -(t • (uExt a - uExt b)) := by
          simp only [F]; rw [smul_sub]; abel
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht.1.le]
        calc t * ‖uExt a - uExt b‖ ≤ t * ((M : ℝ) * ‖a - b‖) :=
              mul_le_mul_of_nonneg_left
                (by simpa [dist_eq_norm] using huExt_lip.dist_le_mul a b) ht.1.le
          _ = (t * (M : ℝ)) * ‖a - b‖ := by ring
          _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖a - b‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              norm_num; exact htM.le
      obtain ⟨x, hx_fix, _, _⟩ := hF_contr.exists_fixedPoint (0 : Euc n) (edist_ne_top _ _)
      refine ⟨x, ?_⟩
      change y - t • uExt x = x at hx_fix
      calc h x = x + t • uExt x := rfl
        _ = (y - t • uExt x) + t • uExt x := by rw [hx_fix]
        _ = y := sub_add_cancel y _
    have hh_fix : ∀ x, x ∉ Metric.ball (0 : Euc n) 1 → h x = x := by
      intro x hx
      rw [mem_ball_zero_iff, not_lt] at hx
      simp [h, huExt_zero x hx]
    have hh_img : h '' Metric.ball (0 : Euc n) 1 = Metric.ball (0 : Euc n) 1 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_contra hnot
        have hfx : h (h x) = h x := hh_fix (h x) hnot
        have heq : h x = x := hh_inj hfx
        exact hnot (heq.symm ▸ hx)
      · intro hy
        obtain ⟨x, rfl⟩ := hh_surj y
        refine ⟨x, ?_, rfl⟩
        by_contra hnot
        rw [hh_fix x hnot] at hy
        exact hnot hy
    have hh_deriv : ∀ x ∈ Metric.ball (0 : Euc n) 1,
        HasFDerivWithinAt h (ContinuousLinearMap.id ℝ (Euc n) + t • fderiv ℝ u x)
          (Metric.ball (0 : Euc n) 1) x := by
      intro x hx
      have hev : h =ᶠ[𝓝 x] fun z => z + t • u z := by
        filter_upwards [isOpen_ball.mem_nhds hx] with z hz
        simp [h, uExt, (mem_ball_zero_iff.mp hz).le]
      have hd : HasFDerivAt (fun z => z + t • u z)
          (ContinuousLinearMap.id ℝ (Euc n) + t • fderiv ℝ u x) x :=
        (hasFDerivAt_id x).add
          (((hu_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt).const_smul t)
      exact (hd.congr_of_eventuallyEq hev).hasFDerivWithinAt
    have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_ball hh_deriv hh_inj.injOn (fun _ : Euc n => (1 : ℝ))
    rw [hh_img] at hchg
    have hlhs : ∫ _x in Metric.ball (0 : Euc n) 1, (1 : ℝ) =
        volume.real (Metric.ball (0 : Euc n) 1) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [hlhs] at hchg
    rw [hchg]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have hnormB : ‖t • fderiv ℝ u x‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      calc t * ‖fderiv ℝ u x‖ ≤ t * (M : ℝ) :=
            mul_le_mul_of_nonneg_left (hA_le x (ball_subset_closedBall hx)) ht.1.le
        _ < 1 / 2 := htM
        _ < 1 := by norm_num
    have hpos := det_id_add_pos_of_norm_lt_one (t • fderiv ℝ u x) hnormB
    simp [abs_of_pos hpos]
  obtain ⟨P, hP⟩ := integral_det_is_polynomial hu_smooth
  let c := volume.real (Metric.ball (0 : Euc n) 1)
  have hQ_zero : P - Polynomial.C c = 0 := by
    by_contra hne
    have hfin : {t : ℝ | (P - Polynomial.C c).IsRoot t}.Finite :=
      Polynomial.finite_setOfPred_isRoot hne
    have hsub : Set.Ioo (0 : ℝ) ε ⊆ {t : ℝ | (P - Polynomial.C c).IsRoot t} := by
      intro t ht
      change (P - Polynomial.C c).eval t = 0
      rw [Polynomial.eval_sub, Polynomial.eval_C, ← hP t, hV_const t ht, sub_self]
    exact (Set.Ioo_infinite hε_pos).not_finite (hfin.subset hsub)
  have hP1 : P.eval 1 = c := by
    have := congrArg (Polynomial.eval 1) hQ_zero
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, sub_eq_zero] at this
    exact this
  have hV1 : ∫ x in Metric.ball (0 : Euc n) 1,
      (ContinuousLinearMap.id ℝ (Euc n) + (1 : ℝ) • fderiv ℝ u x).det = 0 := by
    have hfg : ∀ x, ContinuousLinearMap.id ℝ (Euc n) + (1 : ℝ) • fderiv ℝ u x = fderiv ℝ g x := by
      intro x
      have hgu : (fun y => y + u y) = g := by ext y; simp [u]
      have hd : HasFDerivAt (fun y => y + u y)
          (ContinuousLinearMap.id ℝ (Euc n) + fderiv ℝ u x) x :=
        (hasFDerivAt_id x).add (hu_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
      rw [hgu] at hd
      rw [one_smul]
      exact hd.fderiv.symm
    simp_rw [hfg, det_fderiv_eq_zero_of_norm_eq_one hg_smooth hg_norm]
    simp
  have hc_pos : 0 < c := by
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne'
      (MeasureTheory.measure_ball_lt_top).ne
  have hc_zero : c = 0 := by
    rw [← hP1, ← hP 1, hV1]
  linarith

end BrouwerMod


namespace OMA.P_mo_343201

open OMA.S_mo_343201 Metric Set

/-! ### Module A: Discrete CW complexes, `T_prod`, and Compactness on `Z ∧ ⋁_j S⁰` -/

/-- The pointed `0`-sphere `S⁰ = Bool` with discrete topology and basepoint `false`. -/
abbrev S0 : PTop where
  carrier := Bool
  top := inferInstance
  pt := false

/-- Every discrete topological space is a `0`-dimensional CW complex. -/
private lemma cwComplex_of_discrete (X : Type) [TopologicalSpace X] [DiscreteTopology X] :
    Nonempty (Topology.CWComplex (Set.univ : Set X)) := by
  refine ⟨{
    cell := fun n => match n with
      | 0 => X
      | _ + 1 => PEmpty
    map := fun n => match n with
      | 0 => fun i =>
        { toFun := fun _ => i
          invFun := fun _ => 0
          source := Metric.ball (0 : Fin 0 → ℝ) 1
          target := {i}
          map_source' := fun _ _ => Set.mem_singleton i
          map_target' := fun _ _ => Metric.mem_ball_self zero_lt_one
          left_inv' := fun x _ => Subsingleton.elim 0 x
          right_inv' := fun y hy => (Set.mem_singleton_iff.mp hy).symm }
      | _ + 1 => fun i => i.elim
    source_eq := fun n => match n with
      | 0 => fun _ => rfl
      | _ + 1 => fun i => i.elim
    continuousOn := fun n => match n with
      | 0 => fun _ => continuousOn_const
      | _ + 1 => fun i => i.elim
    continuousOn_symm := fun n => match n with
      | 0 => fun _ => continuousOn_const
      | _ + 1 => fun i => i.elim
    pairwiseDisjoint' := by
      rintro ⟨n1, i1⟩ - ⟨n2, i2⟩ - hne
      cases n1 with
      | zero =>
        cases n2 with
        | zero =>
          have hij : i1 ≠ i2 := fun h => hne (by subst h; rfl)
          simp only [Function.onFun, Set.disjoint_iff]
          rintro x ⟨⟨_, _, rfl⟩, ⟨_, _, h2⟩⟩
          exact hij h2.symm
        | succ _ => exact i2.elim
      | succ _ => exact i1.elim
    mapsTo' := fun n => match n with
      | 0 => fun _ => ⟨fun _ => ∅, by
          intro x hx
          exfalso
          have hx0 : x = (0 : Fin 0 → ℝ) := Subsingleton.elim x 0
          rw [hx0, mem_sphere_zero_iff_norm, norm_zero] at hx
          exact zero_ne_one hx⟩
      | _ + 1 => fun i => i.elim
    closed' := fun A _ _ => isClosed_discrete A
    union' := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      refine ⟨0, x, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  }⟩

/-- Constant family `j ↦ S⁰`. -/
abbrev S0Fam : ℕ → PTop := fun _ => S0

/-- Countable wedge of `0`-spheres `X_wedge = ⋁_{j : ℕ} S⁰`. -/
abbrev XWedge : PTop := wedge S0Fam

/-- The `j`-th non-basepoint element of `XWedge = ⋁_{j : ℕ} S⁰`. -/
def xWedgePt (j : ℕ) : XWedge.carrier :=
  Quotient.mk (wedgeSetoid S0Fam) ⟨j, true⟩

private lemma discreteTopology_xWedge : DiscreteTopology XWedge.carrier := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro q
  exact (isQuotientMap_quotient_mk' (s := wedgeSetoid S0Fam)).isOpen_preimage.mp (isOpen_discrete _)

private lemma cwComplex_S0 : Nonempty (Topology.CWComplex (Set.univ : Set S0.carrier)) :=
  cwComplex_of_discrete Bool

private lemma cwComplex_xWedge : Nonempty (Topology.CWComplex (Set.univ : Set XWedge.carrier)) := by
  let _ : DiscreteTopology XWedge.carrier := discreteTopology_xWedge
  exact cwComplex_of_discrete XWedge.carrier

private lemma wedgeProj_xWedgePt_self (j : ℕ) :
    (wedgeProj S0Fam j).toFun (xWedgePt j) = true := by
  change wedgeProjRaw S0Fam j ⟨j, true⟩ = true
  simp [wedgeProjRaw]

private lemma wedgeProj_xWedgePt_ne {i j : ℕ} (h : i ≠ j) :
    (wedgeProj S0Fam j).toFun (xWedgePt i) = false := by
  change wedgeProjRaw S0Fam j ⟨i, true⟩ = false
  simp [wedgeProjRaw, h]

private lemma xWedgePt_ne_pt (j : ℕ) : xWedgePt j ≠ XWedge.pt := by
  intro h
  have := congrArg (wedgeProj S0Fam j).toFun h
  rw [wedgeProj_xWedgePt_self, (wedgeProj S0Fam j).map_pt] at this
  exact Bool.noConfusion this

private lemma xWedgePt_injective : Function.Injective xWedgePt := by
  intro i j h
  by_contra hij
  have := congrArg (wedgeProj S0Fam j).toFun h
  rw [wedgeProj_xWedgePt_ne hij, wedgeProj_xWedgePt_self] at this
  exact Bool.noConfusion this

private lemma xWedge_eq_pt_or_exists (w : XWedge.carrier) :
    w = XWedge.pt ∨ ∃ j : ℕ, w = xWedgePt j := by
  refine Quotient.inductionOn w fun p => ?_
  rcases p with ⟨j, b⟩
  cases b with
  | false =>
    left
    exact Quotient.sound (s := wedgeSetoid S0Fam) (Relation.EqvGen.rel _ _ (wedgeRel.base j))
  | true =>
    right
    exact ⟨j, rfl⟩

/-- Characterize the smash product equivalence relation explicitly. -/
private lemma smashSetoid_iff {X Y : PTop} (p q : X.carrier × Y.carrier) :
    (smashSetoid X Y).r p q ↔
      p = q ∨ ((p.1 = X.pt ∨ p.2 = Y.pt) ∧ (q.1 = X.pt ∨ q.2 = Y.pt)) := by
  constructor
  · intro h
    refine Relation.EqvGen.rec ?_ (fun _ => Or.inl rfl)
      (fun _ _ _ ih => ih.elim (fun he => Or.inl he.symm) fun h2 => Or.inr ⟨h2.2, h2.1⟩)
      (fun _ _ _ _ _ ih1 ih2 => by
        rcases ih1 with rfl | ⟨h1, _⟩
        · exact ih2
        · rcases ih2 with rfl | ⟨_, h2⟩
          · exact Or.inr ⟨h1, by assumption⟩
          · exact Or.inr ⟨h1, h2⟩) h
    rintro _ _ (⟨x⟩ | ⟨y⟩)
    · exact Or.inr ⟨Or.inr rfl, Or.inr rfl⟩
    · exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
  · rintro (rfl | ⟨hp, hq⟩)
    · exact Relation.EqvGen.refl _
    · have hp_pt : (smashSetoid X Y).r p (X.pt, Y.pt) := by
        rcases hp with h1 | h2
        · rw [show p = (X.pt, p.2) from Prod.ext h1 rfl]
          exact Relation.EqvGen.rel _ _ (smashRel.right p.2)
        · rw [show p = (p.1, Y.pt) from Prod.ext rfl h2]
          exact Relation.EqvGen.rel _ _ (smashRel.left p.1)
      have hq_pt : (smashSetoid X Y).r q (X.pt, Y.pt) := by
        rcases hq with h1 | h2
        · rw [show q = (X.pt, q.2) from Prod.ext h1 rfl]
          exact Relation.EqvGen.rel _ _ (smashRel.right q.2)
        · rw [show q = (q.1, Y.pt) from Prod.ext rfl h2]
          exact Relation.EqvGen.rel _ _ (smashRel.left q.1)
      exact Relation.EqvGen.trans _ _ _ hp_pt (Relation.EqvGen.symm _ _ hq_pt)

private lemma smashMk_eq_pt_iff {X Y : PTop} (x : X.carrier) (y : Y.carrier) :
    smashMk X Y x y = (smash X Y).pt ↔ x = X.pt ∨ y = Y.pt := by
  change Quotient.mk (smashSetoid X Y) (x, y) = Quotient.mk (smashSetoid X Y) (X.pt, Y.pt) ↔ _
  rw [Quotient.eq, smashSetoid_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact Or.inl (congrArg Prod.fst h)
    · exact h
  · intro h
    exact Or.inr ⟨h, Or.inl rfl⟩

private lemma smashMk_eq_iff {X Y : PTop} {x x' : X.carrier} {y y' : Y.carrier}
    (hx : x ≠ X.pt) (hy : y ≠ Y.pt) :
    smashMk X Y x y = smashMk X Y x' y' ↔ x = x' ∧ y = y' := by
  change Quotient.mk (smashSetoid X Y) (x, y) = Quotient.mk (smashSetoid X Y) (x', y') ↔ _
  rw [Quotient.eq, smashSetoid_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · rcases h with h1 | h2
      · exact absurd h1 hx
      · exact absurd h2 hy
  · rintro ⟨rfl, rfl⟩
    exact Or.inl rfl

private lemma t1Space_smash (X Y : PTop) [T1Space X.carrier] [T1Space Y.carrier] :
    T1Space (smash X Y).carrier := by
  refine ⟨fun q => ?_⟩
  refine Quotient.inductionOn q fun p => ?_
  refine (isQuotientMap_quotient_mk' (s := smashSetoid X Y)).isClosed_preimage.mp ?_
  change IsClosed ((Quotient.mk (smashSetoid X Y)) ⁻¹' {Quotient.mk (smashSetoid X Y) p})
  by_cases hp : p.1 = X.pt ∨ p.2 = Y.pt
  · have hpre : (Quotient.mk (smashSetoid X Y)) ⁻¹' {Quotient.mk (smashSetoid X Y) p} =
        ({X.pt} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {Y.pt}) := by
      ext r
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_prod,
        Set.mem_univ, and_true, true_and, Quotient.eq, smashSetoid_iff]
      constructor
      · rintro (rfl | ⟨hr, _⟩)
        · exact hp
        · exact hr
      · intro hr
        exact Or.inr ⟨hr, hp⟩
    rw [hpre]
    exact (isClosed_singleton.prod isClosed_univ).union (isClosed_univ.prod isClosed_singleton)
  · push Not at hp
    have hpre : (Quotient.mk (smashSetoid X Y)) ⁻¹' {Quotient.mk (smashSetoid X Y) p} = {p} := by
      ext r
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Quotient.eq, smashSetoid_iff]
      constructor
      · rintro (rfl | ⟨_, hr⟩)
        · rfl
        · rcases hr with h1 | h2
          · exact absurd h1 hp.1
          · exact absurd h2 hp.2
      · rintro rfl
        exact Or.inl rfl
    rw [hpre]
    exact isClosed_singleton

/-- Compactness lemma: any continuous map from a compact space into `Z ∧ ⋁_j S⁰`
(with `Z` T1) misses all summands `j ≥ N` for some `N : ℕ`. -/
private lemma compact_smash_xWedge_bounded {Z : PTop} [T1Space Z.carrier]
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : K → (smash Z XWedge).carrier) (hf : Continuous f) :
    ∃ N : ℕ, ∀ (x : K) (j : ℕ), N ≤ j →
      (smashMap (PMap.id Z) (wedgeProj S0Fam j)).toFun (f x) = (smash Z S0).pt := by
  let _ : DiscreteTopology XWedge.carrier := discreteTopology_xWedge
  by_contra hnot
  push Not at hnot
  have hstep : ∀ B : ℕ, ∃ (x : K) (j : ℕ) (z : Z.carrier),
      B ≤ j ∧ z ≠ Z.pt ∧ f x = smashMk Z XWedge z (xWedgePt j) := by
    intro B
    obtain ⟨x, j, hj, hne⟩ := hnot B
    obtain ⟨p, hp⟩ := Quotient.exists_rep (f x)
    rcases p with ⟨z, w⟩
    have hfx : f x = smashMk Z XWedge z w := hp.symm
    rw [hfx] at hne
    rcases xWedge_eq_pt_or_exists w with rfl | ⟨i, rfl⟩
    · exfalso
      apply hne
      change smashMk Z S0 z ((wedgeProj S0Fam j).toFun XWedge.pt) = (smash Z S0).pt
      rw [(wedgeProj S0Fam j).map_pt]
      exact (smashMk_eq_pt_iff z S0.pt).mpr (Or.inr rfl)
    · have hij : i = j := by
        by_contra hne_ij
        apply hne
        change smashMk Z S0 z ((wedgeProj S0Fam j).toFun (xWedgePt i)) = (smash Z S0).pt
        rw [wedgeProj_xWedgePt_ne hne_ij]
        exact (smashMk_eq_pt_iff z S0.pt).mpr (Or.inr rfl)
      subst hij
      have hz : z ≠ Z.pt := by
        intro hz0
        apply hne
        change smashMk Z S0 z ((wedgeProj S0Fam i).toFun (xWedgePt i)) = (smash Z S0).pt
        exact (smashMk_eq_pt_iff z _).mpr (Or.inl hz0)
      exact ⟨x, i, z, hj, hz, hfx⟩
  -- Build a strictly increasing sequence of indices jSeq r
  let T := { t : K × ℕ × Z.carrier //
    t.2.2 ≠ Z.pt ∧ f t.1 = smashMk Z XWedge t.2.2 (xWedgePt t.2.1) }
  let build : ℕ → T := fun n => Nat.rec (motive := fun _ => T)
    (let h := hstep 0;
      ⟨(h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose),
        h.choose_spec.choose_spec.choose_spec.2⟩)
    (fun _ prev =>
      let h := hstep (prev.1.2.1 + 1);
      ⟨(h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose),
        h.choose_spec.choose_spec.choose_spec.2⟩) n
  let xSeq : ℕ → K := fun r => (build r).1.1
  let jSeq : ℕ → ℕ := fun r => (build r).1.2.1
  let zSeq : ℕ → Z.carrier := fun r => (build r).1.2.2
  have hz_ne : ∀ r, zSeq r ≠ Z.pt := fun r => (build r).2.1
  have hfx_eq : ∀ r, f (xSeq r) = smashMk Z XWedge (zSeq r) (xWedgePt (jSeq r)) :=
    fun r => (build r).2.2
  have hj_lt : ∀ r, jSeq r < jSeq (r + 1) := fun r =>
    Nat.lt_of_succ_le (hstep ((build r).1.2.1 + 1)).choose_spec.choose_spec.choose_spec.1
  have hj_strict : StrictMono jSeq := strictMono_nat_of_lt_succ hj_lt
  have hj_inj : Function.Injective jSeq := hj_strict.injective
  let S : ℕ → Set (smash Z XWedge).carrier := fun k =>
    {q | ∃ r ≥ k, q = smashMk Z XWedge (zSeq r) (xWedgePt (jSeq r))}
  have hS_closed : ∀ k, IsClosed (S k) := by
    intro k
    refine (isQuotientMap_quotient_mk' (s := smashSetoid Z XWedge)).isClosed_preimage.mp ?_
    change IsClosed ((Quotient.mk (smashSetoid Z XWedge)) ⁻¹' S k)
    have hpre : (Quotient.mk (smashSetoid Z XWedge)) ⁻¹' S k =
        {p : Z.carrier × XWedge.carrier | ∃ r ≥ k, p = (zSeq r, xWedgePt (jSeq r))} := by
      ext ⟨z, w⟩
      simp only [Set.mem_ofPred_eq, S]
      constructor
      · rintro ⟨r, hr, heq⟩
        have hpair := (smashMk_eq_iff (hz_ne r) (xWedgePt_ne_pt (jSeq r))).mp heq.symm
        exact ⟨r, hr, Prod.ext hpair.1.symm hpair.2.symm⟩
      · rintro ⟨r, hr, hpair⟩
        exact ⟨r, hr, congrArg (Quotient.mk (smashSetoid Z XWedge)) hpair⟩
    rw [hpre, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨z, w⟩ hzw
    have hslice : IsOpen ((Set.univ : Set Z.carrier) ×ˢ ({w} : Set XWedge.carrier)) :=
      isOpen_univ.prod (isOpen_discrete _)
    by_cases hw : ∃ r ≥ k, w = xWedgePt (jSeq r)
    · rcases hw with ⟨r0, hr0, rfl⟩
      have hz0 : z ≠ zSeq r0 := by
        intro h
        apply hzw
        exact ⟨r0, hr0, Prod.ext h rfl⟩
      have hopen_nbhd :
          IsOpen (({zSeq r0}ᶜ : Set Z.carrier) ×ˢ ({xWedgePt (jSeq r0)} : Set XWedge.carrier)) :=
        isOpen_compl_singleton.prod (isOpen_discrete _)
      refine Filter.mem_of_superset (hopen_nbhd.mem_nhds ⟨hz0, rfl⟩) ?_
      rintro ⟨z', w'⟩ ⟨hz', hw'⟩ ⟨r, hr, hpair⟩
      have hw_eq : w' = xWedgePt (jSeq r0) := hw'
      have hpr2 : xWedgePt (jSeq r0) = xWedgePt (jSeq r) :=
        hw_eq.symm.trans (congrArg Prod.snd hpair)
      have hr_eq : r0 = r := hj_inj (xWedgePt_injective hpr2)
      subst hr_eq
      exact hz' (congrArg Prod.fst hpair)
    · refine Filter.mem_of_superset (hslice.mem_nhds ⟨trivial, rfl⟩) ?_
      rintro ⟨z', w'⟩ ⟨_, hw'⟩ ⟨r, hr, hpair⟩
      have hw_eq : w' = w := hw'
      exact hw ⟨r, hr, hw_eq.symm.trans (congrArg Prod.snd hpair)⟩
  let U : ℕ → Set K := fun k => f ⁻¹' (S k)ᶜ
  have hU_open : ∀ k, IsOpen (U k) := fun k => (hS_closed k).isOpen_compl.preimage hf
  have hU_cover : (Set.univ : Set K) ⊆ ⋃ k, U k := by
    intro x _
    by_cases hx : ∃ r, f x = smashMk Z XWedge (zSeq r) (xWedgePt (jSeq r))
    · rcases hx with ⟨r0, hr0⟩
      refine Set.mem_iUnion.mpr ⟨r0 + 1, ?_⟩
      rintro ⟨r, hr, hfxr⟩
      have hpair := (smashMk_eq_iff (hz_ne r0) (xWedgePt_ne_pt (jSeq r0))).mp (hr0.symm.trans hfxr)
      have heq : r0 = r := hj_inj (xWedgePt_injective hpair.2)
      omega
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      rintro ⟨r, _, hfxr⟩
      exact hx ⟨r, hfxr⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  let M : ℕ := t.sup id + 1
  have hxM : xSeq M ∈ ⋃ k ∈ t, U k := ht (Set.mem_univ _)
  simp only [Set.mem_iUnion, exists_prop] at hxM
  obtain ⟨k, hkt, hxk⟩ := hxM
  have hkM : k ≤ M := le_trans (Finset.le_sup (f := id) hkt) (Nat.le_succ _)
  exact hxk ⟨M, hkM, hfx_eq M⟩

/-- The countable product functor `T_prod(Y) = ∏_{m : ℕ} Y`. -/
def TProd : ContinuousFunctor where
  obj Y :=
    { carrier := ℕ → Y.carrier
      top := Pi.topologicalSpace
      pt := fun _ => Y.pt }
  map f :=
    { toFun := fun z m => f.toFun (z m)
      continuous_toFun := continuous_pi fun m => f.continuous_toFun.comp (continuous_apply m)
      map_pt := funext fun _ => f.map_pt }
  map_id _ := rfl
  map_comp _ _ := rfl
  map_constPt _ _ := rfl
  continuous_param H hH :=
    continuous_pi fun m =>
      hH.comp (continuous_fst.prodMk ((continuous_apply m).comp continuous_snd))
  continuous_map X Y _ := by
    rw [continuous_induced_rng, ContinuousMap.continuous_compactOpen]
    intro K hK U hU
    rw [isOpen_iff_mem_nhds]
    intro f hf
    change MapsTo (fun (z : ℕ → X.carrier) m => f.toFun (z m)) K U at hf
    have hbox : ∀ z ∈ K, ∃ (J : Finset ℕ) (V : ℕ → Set Y.carrier),
        (∀ m ∈ J, IsOpen (V m) ∧ f.toFun (z m) ∈ V m) ∧
        {w : ℕ → Y.carrier | ∀ m ∈ J, w m ∈ V m} ⊆ U := by
      intro z hz
      obtain ⟨J, V, hV, hsub⟩ := isOpen_pi_iff.mp hU _ (hf hz)
      refine ⟨J, V, hV, ?_⟩
      intro w hw
      exact hsub hw
    choose J V hV hVsub using fun z : K => hbox z.1 z.2
    let W : K → Set (ℕ → X.carrier) := fun z =>
      {z' | ∀ m ∈ J z, f.toFun (z' m) ∈ V z m}
    have hW_open : ∀ z : K, IsOpen (W z) := by
      intro z
      have : W z = ⋂ m ∈ J z, (fun z' : ℕ → X.carrier => f.toFun (z' m)) ⁻¹' (V z m) := by
        ext z'; simp [W]
      rw [this]
      exact isOpen_biInter_finset fun m hm =>
        (hV z m hm).1.preimage (f.continuous_toFun.comp (continuous_apply m))
    have hW_cover : K ⊆ ⋃ z : K, W z := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, fun m hm => (hV ⟨z, hz⟩ m hm).2⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover W hW_open hW_cover
    -- Shrink the finite open cover on the compact Hausdorff (hence normal) space K
    have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let u : t → Set K := fun i => Subtype.val ⁻¹' W i.1
    have hu_open : ∀ i : t, IsOpen (u i) := fun i => (hW_open i.1).preimage continuous_subtype_val
    have hu_union : ⋃ i : t, u i = Set.univ := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hz := ht z.2
      simp only [Set.mem_iUnion, exists_prop] at hz
      obtain ⟨i, hit, hzi⟩ := hz
      exact ⟨⟨i, hit⟩, hzi⟩
    obtain ⟨v, hv_union, hv_closed, hv_sub⟩ :=
      exists_iUnion_eq_closed_subset hu_open (fun _ => Set.toFinite _) hu_union
    let Km : t → ℕ → Set X.carrier := fun i m => (fun z : K => z.1 m) '' v i
    have hKm_compact : ∀ i m, IsCompact (Km i m) := fun i m =>
      (hv_closed i).isCompact.image ((continuous_apply m).comp continuous_subtype_val)
    let Nset : Set (PMap X Y) :=
      ⋂ (i : t), ⋂ m ∈ J i.1, {g : PMap X Y | MapsTo g.toFun (Km i m) (V i.1 m)}
    have hN_open : IsOpen Nset := by
      refine isOpen_iInter_of_finite fun i => isOpen_biInter_finset fun m hm => ?_
      change IsOpen (PMap.toContinuousMap ⁻¹'
        {g : C(X.carrier, Y.carrier) | MapsTo g (Km i m) (V i.1 m)})
      exact (ContinuousMap.isOpen_setOfPred_mapsTo (hKm_compact i m) (hV i.1 m hm).1).preimage
        continuous_induced_dom
    have hf_mem : f ∈ Nset := by
      simp only [Nset, Set.mem_iInter, Set.mem_ofPred_eq]
      rintro i m hm _ ⟨z, hz, rfl⟩
      exact hv_sub i hz m hm
    refine Filter.mem_of_superset (hN_open.mem_nhds hf_mem) ?_
    intro g hg z hz
    have hzu : (⟨z, hz⟩ : K) ∈ ⋃ i : t, v i := by rw [hv_union]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzu
    apply hVsub i.1
    intro m hm
    simp only [Nset, Set.mem_iInter, Set.mem_ofPred_eq] at hg
    exact hg i m hm ⟨⟨z, hz⟩, hi, rfl⟩

/-! ### Module B: Sphere spectrum, algebraic smash `Sⁿ ∧ S¹ → Sⁿ⁺¹`, and `Iⁿ/∂Iⁿ ≃ₜ Sⁿ` -/

/-- Recursive spaces of the sphere spectrum: `E_0 = S⁰`, `E_{n+1} = E_n ∧ S¹`. -/
def sphereSpace : ℕ → PTop
  | 0 => S0
  | n + 1 => smash (sphereSpace n) S1

/-- The sphere spectrum with identity structure maps. -/
abbrev sphereSpectrum : Spectrum where
  space := sphereSpace
  structMap n := PMap.id (smash (sphereSpace n) S1)

private lemma t1Space_sphereSpace : ∀ n : ℕ, T1Space (sphereSpace n).carrier
  | 0 => inferInstanceAs (T1Space Bool)
  | n + 1 => by
    have _ : T1Space (sphereSpace n).carrier := t1Space_sphereSpace n
    have _ : T1Space S1.carrier := inferInstanceAs (T1Space Circle)
    exact t1Space_smash (sphereSpace n) S1

/-- The canonical fundamental loop `ι_n : Ωⁿ(Sⁿ)`. -/
def iotaLoop : ∀ n : ℕ, GenLoop (Fin n) (sphereSpace n).carrier (sphereSpace n).pt
  | 0 => ⟨ContinuousMap.const _ true, fun _ ⟨i, _⟩ => Fin.elim0 i⟩
  | n + 1 => stabLoop sphereSpectrum n n (iotaLoop n)

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev ESphere (n : ℕ) := Metric.sphere (0 : Euc n) 1

def e0 (n : ℕ) : ESphere n :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

private lemma esphere_sum_sq {n : ℕ} (x : ESphere n) :
    ∑ i : Fin (n + 1), ((x : Euc n) i) ^ 2 = 1 := by
  have h1 : ‖(x : Euc n)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have h2 : ‖(x : Euc n)‖ ^ 2 = ∑ i : Fin (n + 1), ((x : Euc n) i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  linarith [h2, show ‖(x : Euc n)‖ ^ 2 = 1 by rw [h1, one_pow]]

private lemma esphere_tail_sum_sq {n : ℕ} (x : ESphere n) :
    ∑ j : Fin n, ((x : Euc n) j.succ) ^ 2 = 1 - ((x : Euc n) 0) ^ 2 := by
  have h := esphere_sum_sq x
  rw [Fin.sum_univ_succ] at h
  linarith

private lemma esphere_coord0_le_one {n : ℕ} (x : ESphere n) : (x : Euc n) 0 ≤ 1 := by
  have h := esphere_tail_sum_sq x
  have hnn : 0 ≤ ∑ j : Fin n, ((x : Euc n) j.succ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

private lemma esphere_neg_one_le_coord0 {n : ℕ} (x : ESphere n) : -1 ≤ (x : Euc n) 0 := by
  have h := esphere_tail_sum_sq x
  have hnn : 0 ≤ ∑ j : Fin n, ((x : Euc n) j.succ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

private lemma esphere_eq_e0_iff {n : ℕ} (x : ESphere n) :
    x = e0 n ↔ (x : Euc n) 0 = 1 := by
  constructor
  · rintro rfl
    simp [e0]
  · intro hx0
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ ?_ i
    · simpa [e0] using hx0
    · intro j
      have htail := esphere_tail_sum_sq x
      rw [hx0, one_pow, sub_self] at htail
      have hj0 : ((x : Euc n) j.succ) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp htail j (Finset.mem_univ j)
      simpa [e0] using sq_eq_zero_iff.mp hj0

private lemma esphere_ne_e0_iff {n : ℕ} (x : ESphere n) :
    x ≠ e0 n ↔ (x : Euc n) 0 < 1 := by
  rw [ne_eq, esphere_eq_e0_iff]
  exact ⟨fun h => lt_of_le_of_ne (esphere_coord0_le_one x) h, ne_of_lt⟩

private lemma esphere_norm_sub_e0_sq {n : ℕ} (x : ESphere n) :
    ‖(x : Euc n) - (e0 n : Euc n)‖ ^ 2 = 2 * (1 - (x : Euc n) 0) := by
  have h1 : ‖(x : Euc n) - (e0 n : Euc n)‖ ^ 2 =
      ∑ i : Fin (n + 1), (((x : Euc n) - (e0 n : Euc n)) i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [h1, Fin.sum_univ_succ]
  have h0 : ((x : Euc n) - (e0 n : Euc n)) 0 = (x : Euc n) 0 - 1 := by
    simp [e0]
  have hsucc : ∀ j : Fin n, ((x : Euc n) - (e0 n : Euc n)) j.succ = (x : Euc n) j.succ := by
    intro j
    simp [e0]
  simp_rw [h0, hsucc, esphere_tail_sum_sq]
  ring

private lemma circle_re_sq_add_im_sq (y : Circle) :
    (y : ℂ).re ^ 2 + (y : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe y
  rw [Complex.normSq_apply] at h
  linarith [sq (y : ℂ).re, sq (y : ℂ).im]

private lemma circle_re_le_one (y : Circle) : (y : ℂ).re ≤ 1 := by
  have h := circle_re_sq_add_im_sq y
  nlinarith [sq_nonneg (y : ℂ).im]

private lemma circle_neg_one_le_re (y : Circle) : -1 ≤ (y : ℂ).re := by
  have h := circle_re_sq_add_im_sq y
  nlinarith [sq_nonneg (y : ℂ).im]

private lemma circle_eq_one_iff (y : Circle) : y = 1 ↔ (y : ℂ).re = 1 := by
  constructor
  · rintro rfl; simp
  · intro hre
    have him : (y : ℂ).im = 0 := by
      have h := circle_re_sq_add_im_sq y
      rw [hre, one_pow] at h
      nlinarith
    apply Circle.ext
    apply Complex.ext
    · simpa using hre
    · simpa using him

private lemma circle_ne_one_iff (y : Circle) : y ≠ 1 ↔ (y : ℂ).re < 1 := by
  rw [ne_eq, circle_eq_one_iff]
  exact ⟨fun h => lt_of_le_of_ne (circle_re_le_one y) h, ne_of_lt⟩

/-- Zero-singularity algebraic smash map `Sⁿ × S¹ → Sⁿ⁺¹` sending `(Sⁿ × {1}) ∪ ({e₀} × S¹)`
to `e₀`. -/
def algSmashRaw (n : ℕ) (p : ESphere n × Circle) : Euc (n + 1) :=
  letI := Classical.dec (p.1 = e0 n ∨ p.2 = 1)
  if p.1 = e0 n ∨ p.2 = 1 then (e0 (n + 1) : Euc (n + 1))
  else
    let x0 := (p.1 : Euc n) 0
    let c := (p.2 : ℂ).re
    let s := (p.2 : ℂ).im
    let A := (1 - x0) * (1 - c)
    let B := (1 + x0) * (1 - c) + (1 - x0) * (1 + c)
    let D := A + B
    WithLp.toLp 2 <| Fin.cases ((B - A) / D) (Fin.lastCases
      (2 * (1 - x0) * s / D)
      (fun j : Fin n => 2 * (1 - c) * (p.1 : Euc n) j.succ / D))

private lemma algSmashRaw_of_or (n : ℕ) {p : ESphere n × Circle} (h : p.1 = e0 n ∨ p.2 = 1) :
    algSmashRaw n p = (e0 (n + 1) : Euc (n + 1)) := by
  unfold algSmashRaw
  split_ifs
  rfl

private lemma algSmashRaw_of_ne (n : ℕ) {p : ESphere n × Circle} (h1 : p.1 ≠ e0 n) (h2 : p.2 ≠ 1) :
    algSmashRaw n p =
      let x0 := (p.1 : Euc n) 0
      let c := (p.2 : ℂ).re
      let s := (p.2 : ℂ).im
      let A := (1 - x0) * (1 - c)
      let B := (1 + x0) * (1 - c) + (1 - x0) * (1 + c)
      let D := A + B
      WithLp.toLp 2 <| Fin.cases ((B - A) / D) (Fin.lastCases
        (2 * (1 - x0) * s / D)
        (fun j : Fin n => 2 * (1 - c) * (p.1 : Euc n) j.succ / D)) := by
  unfold algSmashRaw
  split_ifs
  · exact absurd ‹_› (not_or.mpr ⟨h1, h2⟩)
  · rfl

private lemma algSmashRaw_mem_sphere (n : ℕ) (p : ESphere n × Circle) :
    algSmashRaw n p ∈ ESphere (n + 1) := by
  rw [mem_sphere_zero_iff_norm]
  by_cases h : p.1 = e0 n ∨ p.2 = 1
  · rw [algSmashRaw_of_or n h]
    exact mem_sphere_zero_iff_norm.mp (e0 (n + 1)).2
  · push Not at h
    have hx0_lt : (p.1 : Euc n) 0 < 1 := (esphere_ne_e0_iff p.1).mp h.1
    have hc_lt : (p.2 : ℂ).re < 1 := (circle_ne_one_iff p.2).mp h.2
    have hx0_ge : -1 ≤ (p.1 : Euc n) 0 := esphere_neg_one_le_coord0 p.1
    have hc_ge : -1 ≤ (p.2 : ℂ).re := circle_neg_one_le_re p.2
    let x0 := (p.1 : Euc n) 0
    let c := (p.2 : ℂ).re
    let s := (p.2 : ℂ).im
    let A := (1 - x0) * (1 - c)
    let B := (1 + x0) * (1 - c) + (1 - x0) * (1 + c)
    let D := A + B
    have hA_pos : 0 < A := mul_pos (sub_pos.mpr hx0_lt) (sub_pos.mpr hc_lt)
    have hB_nn : 0 ≤ B := add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))
    have hD_pos : 0 < D := add_pos_of_pos_of_nonneg hA_pos hB_nn
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hsum : ∑ i : Fin (n + 2), (algSmashRaw n p i) ^ 2 = 1 := by
      rw [algSmashRaw_of_ne n h.1 h.2, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.cases_zero, Fin.cases_succ, Fin.lastCases_last, Fin.lastCases_castSucc]
      have htail : ∑ j : Fin n, (2 * (1 - c) * (p.1 : Euc n) j.succ / D) ^ 2 =
          (2 * (1 - c)) ^ 2 / D ^ 2 * (1 - x0 ^ 2) := by
        rw [← esphere_tail_sum_sq p.1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [htail]
      have hs2 : s ^ 2 = 1 - c ^ 2 := by
        have := circle_re_sq_add_im_sq p.2; linarith
      change ((B - A) / D) ^ 2 +
        ((2 * (1 - c)) ^ 2 / D ^ 2 * (1 - x0 ^ 2) + (2 * (1 - x0) * s / D) ^ 2) = 1
      have hcalc : (2 * (1 - x0) * s / D) ^ 2 = (2 * (1 - x0)) ^ 2 * (1 - c ^ 2) / D ^ 2 := by
        rw [← hs2]; ring
      rw [hcalc]
      field_simp [hD_ne]
      dsimp only [D, A, B]
      ring
    rw [EuclideanSpace.norm_eq]
    have : ∑ i : Fin (n + 2), ‖algSmashRaw n p i‖ ^ 2 = 1 := by
      simpa only [Real.norm_eq_abs, sq_abs] using hsum
    rw [this, Real.sqrt_one]

def algSmash (n : ℕ) (p : ESphere n × Circle) : ESphere (n + 1) :=
  ⟨algSmashRaw n p, algSmashRaw_mem_sphere n p⟩

private lemma algSmash_coord0_bound_left (n : ℕ) (p : ESphere n × Circle) :
    1 - (algSmash n p : Euc (n + 1)) 0 ≤ 1 - (p.1 : Euc n) 0 := by
  by_cases h : p.1 = e0 n ∨ p.2 = 1
  · have h0 : (algSmash n p : Euc (n + 1)) 0 = 1 := by
      change (algSmashRaw n p) 0 = 1
      rw [algSmashRaw_of_or n h]
      simp [e0]
    linarith [esphere_coord0_le_one p.1]
  · push Not at h
    have hx0_lt : (p.1 : Euc n) 0 < 1 := (esphere_ne_e0_iff p.1).mp h.1
    have hc_lt : (p.2 : ℂ).re < 1 := (circle_ne_one_iff p.2).mp h.2
    have hx0_ge : -1 ≤ (p.1 : Euc n) 0 := esphere_neg_one_le_coord0 p.1
    have hc_ge : -1 ≤ (p.2 : ℂ).re := circle_neg_one_le_re p.2
    change 1 - (algSmashRaw n p) 0 ≤ 1 - (p.1 : Euc n) 0
    rw [algSmashRaw_of_ne n h.1 h.2]
    simp only [Fin.cases_zero]
    set x0 := (p.1 : Euc n) 0
    set c := (p.2 : ℂ).re
    set A := (1 - x0) * (1 - c)
    set B := (1 + x0) * (1 - c) + (1 - x0) * (1 + c)
    have hD_pos : 0 < A + B := by
      have hA : 0 < A := mul_pos (sub_pos.mpr hx0_lt) (sub_pos.mpr hc_lt)
      have hB : 0 ≤ B := add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (by linarith))
      linarith
    rw [show 1 - (B - A) / (A + B) = 2 * A / (A + B) by field_simp [hD_pos.ne']; ring]
    rw [div_le_iff₀ hD_pos]
    have hdiff : (1 - x0) * (A + B) - 2 * A = (1 - x0) ^ 2 * (1 + c) := by
      dsimp only [A, B]; ring
    have hnn : 0 ≤ (1 - x0) ^ 2 * (1 + c) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith

private lemma algSmash_coord0_bound_right (n : ℕ) (p : ESphere n × Circle) :
    1 - (algSmash n p : Euc (n + 1)) 0 ≤ 1 - (p.2 : ℂ).re := by
  by_cases h : p.1 = e0 n ∨ p.2 = 1
  · have h0 : (algSmash n p : Euc (n + 1)) 0 = 1 := by
      change (algSmashRaw n p) 0 = 1
      rw [algSmashRaw_of_or n h]
      simp [e0]
    linarith [circle_re_le_one p.2]
  · push Not at h
    have hx0_lt : (p.1 : Euc n) 0 < 1 := (esphere_ne_e0_iff p.1).mp h.1
    have hc_lt : (p.2 : ℂ).re < 1 := (circle_ne_one_iff p.2).mp h.2
    have hx0_ge : -1 ≤ (p.1 : Euc n) 0 := esphere_neg_one_le_coord0 p.1
    have hc_ge : -1 ≤ (p.2 : ℂ).re := circle_neg_one_le_re p.2
    change 1 - (algSmashRaw n p) 0 ≤ 1 - (p.2 : ℂ).re
    rw [algSmashRaw_of_ne n h.1 h.2]
    simp only [Fin.cases_zero]
    set x0 := (p.1 : Euc n) 0
    set c := (p.2 : ℂ).re
    set A := (1 - x0) * (1 - c)
    set B := (1 + x0) * (1 - c) + (1 - x0) * (1 + c)
    have hD_pos : 0 < A + B := by
      have hA : 0 < A := mul_pos (sub_pos.mpr hx0_lt) (sub_pos.mpr hc_lt)
      have hB : 0 ≤ B := add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (by linarith))
      linarith
    rw [show 1 - (B - A) / (A + B) = 2 * A / (A + B) by field_simp [hD_pos.ne']; ring]
    rw [div_le_iff₀ hD_pos]
    have hdiff : (1 - c) * (A + B) - 2 * A = (1 - c) ^ 2 * (1 + x0) := by
      dsimp only [A, B]; ring
    have hnn : 0 ≤ (1 - c) ^ 2 * (1 + x0) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith

private lemma continuous_algSmash (n : ℕ) : Continuous (algSmash n) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  by_cases h : p.1 = e0 n ∨ p.2 = 1
  · have hp_eq : (algSmash n p : Euc (n + 1)) = (e0 (n + 1) : Euc (n + 1)) :=
      algSmashRaw_of_or n h
    rw [Metric.continuousAt_iff]
    intro ε hε
    simp only [Function.comp_apply, hp_eq]
    rcases h with h1 | h2
    · have hcont : Continuous (fun q : ESphere n × Circle => 2 * (1 - (q.1 : Euc n) 0)) :=
        continuous_const.mul (continuous_const.sub
          ((EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp continuous_fst)))
      have hval : 2 * (1 - (p.1 : Euc n) 0) = 0 := by
        rw [(esphere_eq_e0_iff p.1).mp h1]; ring
      obtain ⟨δ, hδ, hδ_spec⟩ :=
        Metric.continuousAt_iff.mp (hcont.continuousAt (x := p)) (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨δ, hδ, fun q hq => ?_⟩
      have hlt : |2 * (1 - (q.1 : Euc n) 0) - 0| < ε ^ 2 := by
        simpa [Real.dist_eq, hval] using hδ_spec hq
      have hsq : ‖(algSmash n q : Euc (n + 1)) - (e0 (n + 1) : Euc (n + 1))‖ ^ 2 < ε ^ 2 := by
        rw [esphere_norm_sub_e0_sq]
        have hle := algSmash_coord0_bound_left n q
        have hnn : 0 ≤ 2 * (1 - (q.1 : Euc n) 0) := by linarith [esphere_coord0_le_one q.1]
        rw [sub_zero, abs_of_nonneg hnn] at hlt
        linarith
      rw [dist_eq_norm]
      nlinarith [norm_nonneg ((algSmash n q : Euc (n + 1)) - (e0 (n + 1) : Euc (n + 1)))]
    · have hcont : Continuous (fun q : ESphere n × Circle => 2 * (1 - (q.2 : ℂ).re)) :=
        continuous_const.mul (continuous_const.sub
          (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)))
      have hval : 2 * (1 - (p.2 : ℂ).re) = 0 := by
        rw [(circle_eq_one_iff p.2).mp h2]; ring
      obtain ⟨δ, hδ, hδ_spec⟩ :=
        Metric.continuousAt_iff.mp (hcont.continuousAt (x := p)) (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨δ, hδ, fun q hq => ?_⟩
      have hlt : |2 * (1 - (q.2 : ℂ).re) - 0| < ε ^ 2 := by
        simpa [Real.dist_eq, hval] using hδ_spec hq
      have hsq : ‖(algSmash n q : Euc (n + 1)) - (e0 (n + 1) : Euc (n + 1))‖ ^ 2 < ε ^ 2 := by
        rw [esphere_norm_sub_e0_sq]
        have hle := algSmash_coord0_bound_right n q
        have hnn : 0 ≤ 2 * (1 - (q.2 : ℂ).re) := by linarith [circle_re_le_one q.2]
        rw [sub_zero, abs_of_nonneg hnn] at hlt
        linarith
      rw [dist_eq_norm]
      nlinarith [norm_nonneg ((algSmash n q : Euc (n + 1)) - (e0 (n + 1) : Euc (n + 1)))]
  · push Not at h
    let U : Set (ESphere n × Circle) := {q | q.1 ≠ e0 n ∧ q.2 ≠ 1}
    have hU_open : IsOpen U :=
      (isOpen_compl_singleton.preimage continuous_fst).inter
        (isOpen_compl_singleton.preimage continuous_snd)
    let x0f : ESphere n × Circle → ℝ := fun q => (q.1 : Euc n) 0
    let cf : ESphere n × Circle → ℝ := fun q => (q.2 : ℂ).re
    let sf : ESphere n × Circle → ℝ := fun q => (q.2 : ℂ).im
    let Af : ESphere n × Circle → ℝ := fun q => (1 - x0f q) * (1 - cf q)
    let Bf : ESphere n × Circle → ℝ := fun q =>
      (1 + x0f q) * (1 - cf q) + (1 - x0f q) * (1 + cf q)
    let Df : ESphere n × Circle → ℝ := fun q => Af q + Bf q
    have hx0_c : Continuous x0f :=
      (EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp continuous_fst)
    have hc_c : Continuous cf :=
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
    have hs_c : Continuous sf :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
    have hA_c : Continuous Af := (continuous_const.sub hx0_c).mul (continuous_const.sub hc_c)
    have hB_c : Continuous Bf :=
      ((continuous_const.add hx0_c).mul (continuous_const.sub hc_c)).add
        ((continuous_const.sub hx0_c).mul (continuous_const.add hc_c))
    have hD_c : Continuous Df := hA_c.add hB_c
    have hDp_ne : Df p ≠ 0 := by
      have hx0_lt : x0f p < 1 := (esphere_ne_e0_iff p.1).mp h.1
      have hc_lt : cf p < 1 := (circle_ne_one_iff p.2).mp h.2
      have hx0_ge : -1 ≤ x0f p := esphere_neg_one_le_coord0 p.1
      have hc_ge : -1 ≤ cf p := circle_neg_one_le_re p.2
      have hA : 0 < Af p := mul_pos (sub_pos.mpr hx0_lt) (sub_pos.mpr hc_lt)
      have hB : 0 ≤ Bf p := add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (by linarith))
      linarith
    let smoothF : ESphere n × Circle → Euc (n + 1) := fun q =>
      WithLp.toLp 2 <| Fin.cases ((Bf q - Af q) / Df q) (Fin.lastCases
        (2 * (1 - x0f q) * sf q / Df q)
        (fun j : Fin n => 2 * (1 - cf q) * (q.1 : Euc n) j.succ / Df q))
    have hsmooth_cont : ContinuousAt smoothF p := by
      have hpi : ContinuousAt (fun q => WithLp.ofLp (smoothF q)) p := by
        rw [continuousAt_pi]
        intro k
        refine Fin.cases ?_ (Fin.lastCases ?_ ?_) k
        · exact (hB_c.sub hA_c).continuousAt.div hD_c.continuousAt hDp_ne
        · have heq : (fun y => (smoothF y).ofLp (Fin.last n).succ) =
              fun q => 2 * (1 - x0f q) * sf q / Df q := by
            ext q
            dsimp only [smoothF]
            rw [WithLp.ofLp_toLp, Fin.cases_succ, Fin.lastCases_last]
          rw [heq]
          exact (((continuous_const.mul (continuous_const.sub hx0_c)).mul hs_c).continuousAt).div
            hD_c.continuousAt hDp_ne
        · intro j
          have heq : (fun y => (smoothF y).ofLp j.castSucc.succ) =
              fun q => 2 * (1 - cf q) * (q.1 : Euc n) j.succ / Df q := by
            ext q; simp [smoothF]
          rw [heq]
          have hj_c : Continuous (fun q : ESphere n × Circle => (q.1 : Euc n) j.succ) :=
            (EuclideanSpace.proj j.succ).continuous.comp
              (continuous_subtype_val.comp continuous_fst)
          exact (((continuous_const.mul (continuous_const.sub hc_c)).mul hj_c).continuousAt).div
            hD_c.continuousAt hDp_ne
      exact (PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) => ℝ)).continuousAt.comp hpi
    refine hsmooth_cont.congr ?_
    filter_upwards [hU_open.mem_nhds h] with q hq
    exact (algSmashRaw_of_ne n hq.1 hq.2).symm

/-- Stereographic projection `Sⁿ \ {e₀} → ℝⁿ`. -/
def stereo (n : ℕ) (x : ESphere n) : Fin n → ℝ :=
  fun j => (x : Euc n) j.succ / (1 - (x : Euc n) 0)

/-- Inverse stereographic projection `ℝⁿ → Sⁿ \ {e₀}`. -/
def stereoInv (n : ℕ) (v : Fin n → ℝ) : ESphere n :=
  let R := ∑ j : Fin n, (v j) ^ 2
  ⟨WithLp.toLp 2 <| Fin.cases ((R - 1) / (R + 1)) (fun j => 2 * v j / (R + 1)), by
    have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hR1 : R + 1 ≠ 0 := by linarith
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin (n + 1), ‖(WithLp.toLp 2 <|
        Fin.cases ((R - 1) / (R + 1)) (fun j => 2 * v j / (R + 1)) : Euc n) i‖ ^ 2 = 1 := by
      simp_rw [Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      have htail : ∑ j : Fin n, (2 * v j / (R + 1)) ^ 2 = 4 * R / (R + 1) ^ 2 := by
        dsimp only [R]
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [hR1]
        ring
      rw [htail]
      field_simp [hR1]
      ring
    rw [hsum, Real.sqrt_one]⟩

private lemma stereoInv_ne_e0 (n : ℕ) (v : Fin n → ℝ) : stereoInv n v ≠ e0 n := by
  rw [esphere_ne_e0_iff]
  simp only [stereoInv, WithLp.ofLp_toLp, Fin.cases_zero]
  set R := ∑ j : Fin n, (v j) ^ 2
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [div_lt_one (by linarith)]
  linarith

private lemma stereo_stereoInv (n : ℕ) (v : Fin n → ℝ) : stereo n (stereoInv n v) = v := by
  ext j
  simp only [stereo, stereoInv, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ]
  set R := ∑ i : Fin n, (v i) ^ 2
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR1 : R + 1 ≠ 0 := by linarith
  field_simp [hR1]
  ring

private lemma stereoInv_stereo (n : ℕ) {x : ESphere n} (hx : x ≠ e0 n) :
    stereoInv n (stereo n x) = x := by
  have hx0_lt : (x : Euc n) 0 < 1 := (esphere_ne_e0_iff x).mp hx
  have h1x : 1 - (x : Euc n) 0 ≠ 0 := sub_ne_zero.mpr hx0_lt.ne'
  set x0 := (x : Euc n) 0
  have hR : ∑ j : Fin n, (stereo n x j) ^ 2 = (1 + x0) / (1 - x0) := by
    have : ∑ j : Fin n, ((x : Euc n) j.succ / (1 - x0)) ^ 2 =
        (∑ j : Fin n, ((x : Euc n) j.succ) ^ 2) / (1 - x0) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow]
    rw [show (∑ j : Fin n, (stereo n x j) ^ 2) =
        ∑ j : Fin n, ((x : Euc n) j.succ / (1 - x0)) ^ 2 from rfl,
      this, esphere_tail_sum_sq]
    field_simp [h1x]
    ring
  apply Subtype.ext
  ext i
  refine Fin.cases ?_ ?_ i
  · simp only [stereoInv, WithLp.ofLp_toLp, Fin.cases_zero, hR]
    field_simp [h1x]
    ring
  · intro j
    simp only [stereoInv, Fin.cases_succ]
    change 2 * stereo n x j / (∑ i : Fin n, stereo n x i ^ 2 + 1) = (x : Euc n) j.succ
    rw [hR]
    dsimp only [stereo]
    change 2 * ((x : Euc n) j.succ / (1 - x0)) / ((1 + x0) / (1 - x0) + 1) = (x : Euc n) j.succ
    field_simp [h1x]
    ring

private lemma stereo_algSmash (n : ℕ) {x : ESphere n} {y : Circle}
    (hx : x ≠ e0 n) (hy : y ≠ 1) :
    algSmash n (x, y) ≠ e0 (n + 1) ∧
    stereo (n + 1) (algSmash n (x, y)) =
      Fin.snoc (stereo n x) ((y : ℂ).im / (1 - (y : ℂ).re)) := by
  have hx0_lt : (x : Euc n) 0 < 1 := (esphere_ne_e0_iff x).mp hx
  have hc_lt : (y : ℂ).re < 1 := (circle_ne_one_iff y).mp hy
  have hx0_ge : -1 ≤ (x : Euc n) 0 := esphere_neg_one_le_coord0 x
  have hc_ge : -1 ≤ (y : ℂ).re := circle_neg_one_le_re y
  set x0 := (x : Euc n) 0
  set c := (y : ℂ).re
  set s := (y : ℂ).im
  set A := (1 - x0) * (1 - c)
  set B := (1 + x0) * (1 - c) + (1 - x0) * (1 + c)
  have hA_pos : 0 < A := mul_pos (sub_pos.mpr hx0_lt) (sub_pos.mpr hc_lt)
  have hB_nn : 0 ≤ B := add_nonneg (mul_nonneg (by linarith) (by linarith))
    (mul_nonneg (by linarith) (by linarith))
  have hD_pos : 0 < A + B := by linarith
  have hD_ne : A + B ≠ 0 := hD_pos.ne'
  have h1x : 1 - x0 ≠ 0 := (sub_pos.mpr hx0_lt).ne'
  have h1c : 1 - c ≠ 0 := (sub_pos.mpr hc_lt).ne'
  have hz_eq := algSmashRaw_of_ne n (p := (x, y)) hx hy
  have hz0 : (algSmash n (x, y) : Euc (n + 1)) 0 = (B - A) / (A + B) := by
    change (algSmashRaw n (x, y)) 0 = _
    rw [hz_eq]
    rfl
  have hne : algSmash n (x, y) ≠ e0 (n + 1) := by
    rw [esphere_ne_e0_iff, hz0, div_lt_one hD_pos]
    linarith
  refine ⟨hne, ?_⟩
  ext k
  refine Fin.lastCases ?_ ?_ k
  · simp only [stereo, Fin.snoc_last, hz0]
    have hzl : (algSmash n (x, y) : Euc (n + 1)) (Fin.last n).succ =
        2 * (1 - x0) * s / (A + B) := by
      change (algSmashRaw n (x, y)) (Fin.last n).succ = _
      rw [hz_eq]
      dsimp only
      rw [WithLp.ofLp_toLp, Fin.cases_succ, Fin.lastCases_last]
    rw [hzl]
    rw [show 1 - (B - A) / (A + B) = 2 * A / (A + B) by field_simp [hD_ne]; ring]
    have hA_ne : A ≠ 0 := hA_pos.ne'
    calc 2 * (1 - x0) * s / (A + B) / (2 * A / (A + B))
        = (2 * (1 - x0) * s) / (2 * A) := by field_simp [hD_ne, hA_ne]
      _ = s / (1 - c) := by dsimp only [A]; field_simp [h1x, h1c]
  · intro j
    simp only [stereo, Fin.snoc_castSucc, hz0]
    have hzj : (algSmash n (x, y) : Euc (n + 1)) j.castSucc.succ =
        2 * (1 - c) * (x : Euc n) j.succ / (A + B) := by
      change (algSmashRaw n (x, y)) j.castSucc.succ = _
      rw [hz_eq]
      dsimp only
      rw [WithLp.ofLp_toLp, Fin.cases_succ, Fin.lastCases_castSucc]
    rw [hzj]
    rw [show 1 - (B - A) / (A + B) = 2 * A / (A + B) by field_simp [hD_ne]; ring]
    have hA_ne : A ≠ 0 := hA_pos.ne'
    calc 2 * (1 - c) * (x : Euc n) j.succ / (A + B) / (2 * A / (A + B))
        = (2 * (1 - c) * (x : Euc n) j.succ) / (2 * A) := by field_simp [hD_ne, hA_ne]
      _ = (x : Euc n) j.succ / (1 - (x : Euc n) 0) := by
          change (2 * (1 - c) * (x : Euc n) j.succ) / (2 * ((1 - x0) * (1 - c))) =
            (x : Euc n) j.succ / (1 - x0)
          field_simp [h1x, h1c]

/-- Circle stereographic coordinate `t ↦ sin(2πt)/(1 - cos(2πt)) = cot(πt)` on `(0, 1)`. -/
private lemma circle_exp_stereo_bijection :
    (∀ t : I, t ≠ 0 → t ≠ 1 → Circle.exp (2 * Real.pi * (t : ℝ)) ≠ 1) ∧
    Set.BijOn (fun t : I =>
        ((Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ).im) /
          (1 - (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ).re))
      {t : I | t ≠ 0 ∧ t ≠ 1} Set.univ := by
  have ht_Ioo : ∀ t : I, t ≠ 0 → t ≠ 1 → 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
    intro t h0 h1
    refine ⟨lt_of_le_of_ne t.2.1 (fun h => h0 (Subtype.ext h.symm)),
      lt_of_le_of_ne t.2.2 (fun h => h1 (Subtype.ext h))⟩
  have hne1 : ∀ t : I, t ≠ 0 → t ≠ 1 → Circle.exp (2 * Real.pi * (t : ℝ)) ≠ 1 := by
    intro t h0 h1 heq
    obtain ⟨ht0, ht1⟩ := ht_Ioo t h0 h1
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp heq
    have htk : (t : ℝ) = (k : ℝ) :=
      mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (htk ▸ ht0)
    have hk1 : k < 1 := by exact_mod_cast (htk ▸ ht1)
    omega
  have hformula : ∀ t : I, t ≠ 0 → t ≠ 1 →
      ((Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ).im) /
        (1 - (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ).re) =
      Real.tan (Real.pi / 2 - Real.pi * (t : ℝ)) := by
    intro t h0 h1
    obtain ⟨ht0, ht1⟩ := ht_Ioo t h0 h1
    have hexp : (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) =
        ↑(Real.cos (2 * Real.pi * (t : ℝ))) + ↑(Real.sin (2 * Real.pi * (t : ℝ))) * Complex.I := by
      rw [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hre : (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ).re = Real.cos (2 * Real.pi * (t : ℝ)) := by
      rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him : (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ).im = Real.sin (2 * Real.pi * (t : ℝ)) := by
      rw [hexp, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre, him, show 2 * Real.pi * (t : ℝ) = 2 * (Real.pi * (t : ℝ)) by ring,
      Real.sin_two_mul, Real.cos_two_mul']
    have hsin_pos : 0 < Real.sin (Real.pi * (t : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0) (by nlinarith [Real.pi_pos])
    have hsin_ne : Real.sin (Real.pi * (t : ℝ)) ≠ 0 := hsin_pos.ne'
    have hdenom : 1 - (Real.cos (Real.pi * (t : ℝ)) ^ 2 - Real.sin (Real.pi * (t : ℝ)) ^ 2) =
        2 * Real.sin (Real.pi * (t : ℝ)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * (t : ℝ))]
    rw [hdenom, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    field_simp [hsin_ne]
  refine ⟨hne1, ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩⟩
  · intro t1 ht1 t2 ht2 heq
    dsimp only at heq
    rw [hformula t1 ht1.1 ht1.2, hformula t2 ht2.1 ht2.2] at heq
    obtain ⟨h1a, h1b⟩ := ht_Ioo t1 ht1.1 ht1.2
    obtain ⟨h2a, h2b⟩ := ht_Ioo t2 ht2.1 ht2.2
    have hm1 : Real.pi / 2 - Real.pi * (t1 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hm2 : Real.pi / 2 - Real.pi * (t2 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have harc := congrArg Real.arctan heq
    rw [Real.arctan_tan hm1.1 hm1.2, Real.arctan_tan hm2.1 hm2.2] at harc
    apply Subtype.ext
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  · intro r _
    let tVal : ℝ := 1 / 2 - Real.arctan r / Real.pi
    have hlt1 : -(Real.pi / 2) < Real.arctan r := Real.neg_pi_div_two_lt_arctan r
    have hlt2 : Real.arctan r < Real.pi / 2 := Real.arctan_lt_pi_div_two r
    have ht0 : 0 < tVal := by
      dsimp only [tVal]
      have : Real.arctan r / Real.pi < 1 / 2 := by
        rw [div_lt_iff₀ Real.pi_pos]; linarith
      linarith
    have ht1 : tVal < 1 := by
      dsimp only [tVal]
      have : -(1 / 2 : ℝ) < Real.arctan r / Real.pi := by
        rw [lt_div_iff₀ Real.pi_pos]; linarith
      linarith
    let t : I := ⟨tVal, ht0.le, ht1.le⟩
    have ht_ne0 : t ≠ 0 := fun h => ht0.ne' (congrArg Subtype.val h)
    have ht_ne1 : t ≠ 1 := fun h => ht1.ne (congrArg Subtype.val h)
    refine ⟨t, ⟨ht_ne0, ht_ne1⟩, ?_⟩
    dsimp only
    rw [hformula t ht_ne0 ht_ne1]
    have harg : Real.pi / 2 - Real.pi * (t : ℝ) = Real.arctan r := by
      change Real.pi / 2 - Real.pi * (1 / 2 - Real.arctan r / Real.pi) = Real.arctan r
      field_simp [Real.pi_ne_zero]
      ring
    rw [harg, Real.tan_arctan]

/-- Pointed Euclidean sphere `Sⁿ` as a `PTop`. -/
def ESpherePTop (n : ℕ) : PTop where
  carrier := ESphere n
  top := inferInstance
  pt := e0 n

/-- Continuous pointed map `ψ_n : sphereSpace n → Sⁿ`. -/
def psiMap : ∀ n : ℕ, PMap (sphereSpace n) (ESpherePTop n)
  | 0 =>
    { toFun := fun (b : Bool) => if b then ⟨-EuclideanSpace.single 0 (1 : ℝ), by
        rw [mem_sphere_zero_iff_norm, norm_neg, PiLp.norm_single, norm_one]⟩ else e0 0
      continuous_toFun := by
        change Continuous (fun b : Bool => _)
        exact continuous_of_discreteTopology
      map_pt := rfl }
  | n + 1 =>
    let raw : (sphereSpace n).carrier × S1.carrier → ESphere (n + 1) :=
      fun p => algSmash n ((psiMap n).toFun p.1, p.2)
    have hraw : ∀ a b, (smashSetoid (sphereSpace n) S1).r a b → raw a = raw b := by
      intro a b h
      rw [smashSetoid_iff] at h
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · have h1 : raw a = e0 (n + 1) := by
          apply Subtype.ext
          refine algSmashRaw_of_or n ?_
          rcases ha with ha1 | ha2
          · left; rw [ha1]; exact (psiMap n).map_pt
          · right; exact ha2
        have h2 : raw b = e0 (n + 1) := by
          apply Subtype.ext
          refine algSmashRaw_of_or n ?_
          rcases hb with hb1 | hb2
          · left; rw [hb1]; exact (psiMap n).map_pt
          · right; exact hb2
        exact h1.trans h2.symm
    { toFun := Quotient.lift raw hraw
      continuous_toFun := Continuous.quotient_lift
        ((continuous_algSmash n).comp
          (((psiMap n).continuous_toFun.comp continuous_fst).prodMk continuous_snd))
        hraw
      map_pt := by
        apply Subtype.ext
        exact algSmashRaw_of_or n (Or.inr rfl) }

/-- Composed map `φ_n = ψ_n ∘ ι_n : Iⁿ → Sⁿ`. -/
def phiCube (n : ℕ) (x : Fin n → I) : ESphere n :=
  (psiMap n).toFun (iotaLoop n x)

private lemma phiCube_eq_e0_iff_and_bijOn : ∀ n : ℕ,
    (∀ x : Fin n → I, phiCube n x = e0 n ↔ x ∈ Cube.boundary (Fin n)) ∧
    Set.BijOn (phiCube n) (Cube.boundary (Fin n))ᶜ {y : ESphere n | y ≠ e0 n}
  | 0 => by
    have hval0 : ∀ x : Fin 0 → I, (phiCube 0 x : Euc 0) 0 = -1 := by
      intro x
      change (if true then (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : Euc 0)
        else (e0 0 : Euc 0)) 0 = -1
      simp
    constructor
    · intro x
      have hne : phiCube 0 x ≠ e0 0 := by
        intro h
        have h0 := congrArg (fun z : ESphere 0 => (z : Euc 0) 0) h
        rw [hval0 x] at h0
        simp [e0] at h0
        norm_num at h0
      have hnb : x ∉ Cube.boundary (Fin 0) := by rintro ⟨i, _⟩; exact Fin.elim0 i
      exact ⟨fun h => absurd h hne, fun h => absurd h hnb⟩
    · refine ⟨fun x _ => ?_, fun x _ y _ _ => Subsingleton.elim x y, fun y hy => ?_⟩
      · intro h
        have h0 := congrArg (fun z : ESphere 0 => (z : Euc 0) 0) h
        rw [hval0 x] at h0
        simp [e0] at h0
        norm_num at h0
      · refine ⟨0, by rintro ⟨i, _⟩; exact Fin.elim0 i, ?_⟩
        apply Subtype.ext
        ext i
        rw [Fin.eq_zero i, hval0 0]
        have hsq : ((y : Euc 0) 0) ^ 2 = 1 := by simpa using esphere_sum_sq y
        have hne1 : (y : Euc 0) 0 ≠ 1 := fun h => hy ((esphere_eq_e0_iff y).mpr h)
        rcases sq_eq_one_iff.mp hsq with h | h
        · exact absurd h hne1
        · exact h.symm
  | n + 1 => by
    obtain ⟨ih_iff, ih_bij⟩ := phiCube_eq_e0_iff_and_bijOn n
    obtain ⟨hcirc_ne, hcirc_bij⟩ := circle_exp_stereo_bijection
    have hphi_step : ∀ x : Fin (n + 1) → I,
        phiCube (n + 1) x =
          algSmash n (phiCube n (Fin.init x),
            Circle.exp (2 * Real.pi * (x (Fin.last n) : ℝ))) := fun _ => rfl
    have hbdry : ∀ x : Fin (n + 1) → I,
        x ∉ Cube.boundary (Fin (n + 1)) ↔
          Fin.init x ∉ Cube.boundary (Fin n) ∧
            x (Fin.last n) ≠ 0 ∧ x (Fin.last n) ≠ 1 := by
      intro x
      constructor
      · intro hx
        refine ⟨fun ⟨j, hj⟩ => hx ⟨j.castSucc, hj⟩,
          fun h0 => hx ⟨Fin.last n, Or.inl h0⟩,
          fun h1 => hx ⟨Fin.last n, Or.inr h1⟩⟩
      · rintro ⟨hinit, h0, h1⟩ ⟨i, hi⟩
        refine Fin.lastCases ?_ ?_ i hi
        · rintro (h | h)
          · exact h0 h
          · exact h1 h
        · intro j hj
          exact hinit ⟨j, hj⟩
    have hiff : ∀ x : Fin (n + 1) → I,
        phiCube (n + 1) x = e0 (n + 1) ↔ x ∈ Cube.boundary (Fin (n + 1)) := by
      intro x
      constructor
      · intro h
        by_contra hnb
        obtain ⟨hinit, h0, h1⟩ := (hbdry x).mp hnb
        have hp1 : phiCube n (Fin.init x) ≠ e0 n := fun he => hinit ((ih_iff _).mp he)
        have hp2 : Circle.exp (2 * Real.pi * (x (Fin.last n) : ℝ)) ≠ 1 :=
          hcirc_ne (x (Fin.last n)) h0 h1
        have hne := (stereo_algSmash n hp1 hp2).1
        rw [← hphi_step x] at hne
        exact hne h
      · intro hx
        rw [hphi_step x]
        apply Subtype.ext
        refine algSmashRaw_of_or n ?_
        by_cases hlast : x (Fin.last n) = 0 ∨ x (Fin.last n) = 1
        · right
          rcases hlast with h0 | h1
          · simp [h0]
          · simp [h1]
        · push Not at hlast
          left
          have hinit : Fin.init x ∈ Cube.boundary (Fin n) := by
            by_contra hni
            exact ((hbdry x).mpr ⟨hni, hlast.1, hlast.2⟩) hx
          exact (ih_iff _).mpr hinit
    refine ⟨hiff, ⟨fun x hx => fun h => hx ((hiff x).mp h), ?_, ?_⟩⟩
    · intro x1 hx1 x2 hx2 heq
      obtain ⟨hi1, h01, h11⟩ := (hbdry x1).mp hx1
      obtain ⟨hi2, h02, h12⟩ := (hbdry x2).mp hx2
      have hp1 : phiCube n (Fin.init x1) ≠ e0 n := fun h => hi1 ((ih_iff _).mp h)
      have hp2 : phiCube n (Fin.init x2) ≠ e0 n := fun h => hi2 ((ih_iff _).mp h)
      have hc1 := hcirc_ne (x1 (Fin.last n)) h01 h11
      have hc2 := hcirc_ne (x2 (Fin.last n)) h02 h12
      have hst := congrArg (stereo (n + 1)) heq
      rw [hphi_step x1, hphi_step x2, (stereo_algSmash n hp1 hc1).2,
        (stereo_algSmash n hp2 hc2).2] at hst
      have hst_init : stereo n (phiCube n (Fin.init x1)) = stereo n (phiCube n (Fin.init x2)) := by
        ext j
        have := congrFun hst j.castSucc
        simpa using this
      have hst_last :
          ((Circle.exp (2 * Real.pi * (x1 (Fin.last n) : ℝ)) : ℂ).im) /
            (1 - (Circle.exp (2 * Real.pi * (x1 (Fin.last n) : ℝ)) : ℂ).re) =
          ((Circle.exp (2 * Real.pi * (x2 (Fin.last n) : ℝ)) : ℂ).im) /
            (1 - (Circle.exp (2 * Real.pi * (x2 (Fin.last n) : ℝ)) : ℂ).re) := by
        have := congrFun hst (Fin.last n)
        simpa using this
      have hphi_eq : phiCube n (Fin.init x1) = phiCube n (Fin.init x2) := by
        rw [← stereoInv_stereo n hp1, ← stereoInv_stereo n hp2, hst_init]
      have hinit_eq : Fin.init x1 = Fin.init x2 := ih_bij.injOn hi1 hi2 hphi_eq
      have hlast_eq : x1 (Fin.last n) = x2 (Fin.last n) :=
        hcirc_bij.injOn ⟨h01, h11⟩ ⟨h02, h12⟩ hst_last
      funext k
      exact Fin.lastCases hlast_eq (fun j => congrFun hinit_eq j) k
    · intro y hy
      let v : Fin (n + 1) → ℝ := stereo (n + 1) y
      let y0 : ESphere n := stereoInv n (Fin.init v)
      have hy0 : y0 ≠ e0 n := stereoInv_ne_e0 n (Fin.init v)
      obtain ⟨xInit, hxInit, hphiInit⟩ := ih_bij.surjOn hy0
      obtain ⟨t, ht, hcot⟩ := hcirc_bij.surjOn (Set.mem_univ (v (Fin.last n)))
      let x : Fin (n + 1) → I := Fin.snoc xInit t
      have hx_init : Fin.init x = xInit := by funext j; simp [x, Fin.init]
      have hx_last : x (Fin.last n) = t := by simp [x]
      have hx_nb : x ∉ Cube.boundary (Fin (n + 1)) :=
        (hbdry x).mpr ⟨hx_init.symm ▸ hxInit, hx_last.symm ▸ ht.1, hx_last.symm ▸ ht.2⟩
      refine ⟨x, hx_nb, ?_⟩
      have hphi_ne : phiCube (n + 1) x ≠ e0 (n + 1) := fun h => hx_nb ((hiff x).mp h)
      rw [← stereoInv_stereo (n + 1) hphi_ne, ← stereoInv_stereo (n + 1) hy]
      congr 1
      rw [hphi_step x, hx_init, hx_last, hphiInit]
      have hc := hcirc_ne t ht.1 ht.2
      dsimp only at hcot
      rw [(stereo_algSmash n hy0 hc).2, stereo_stereoInv n (Fin.init v), hcot]
      funext k
      refine Fin.lastCases (by simp [v]) (fun j => by simp [v, Fin.init]) k

/-- Cube boundary identification relation on `Iⁿ` for `n ≥ 1`. -/
inductive cubeBdryRel (n : ℕ) : (Fin n → I) → (Fin n → I) → Prop
  | bdry (x : Fin n → I) (hx : x ∈ Cube.boundary (Fin n)) :
      cubeBdryRel n x (fun _ => 0)

def cubeBdrySetoid (n : ℕ) : Setoid (Fin n → I) :=
  Relation.EqvGen.setoid (cubeBdryRel n)

private lemma iota_not_homotopic_const_of_brouwer
    (hbrouwer : ∀ n : ℕ,
      ¬ ∃ (H : C(I × ESphere n, ESphere n)) (c0 : ESphere n),
        (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = c0))
    (n : ℕ) (hn : 1 ≤ n) :
    ¬ GenLoop.Homotopic (iotaLoop n) GenLoop.const := by
  intro hhom
  obtain ⟨H⟩ := hhom
  obtain ⟨hiff, hbij⟩ := phiCube_eq_e0_iff_and_bijOn n
  have hzero_bdry : (fun _ : Fin n => (0 : I)) ∈ Cube.boundary (Fin n) :=
    ⟨⟨0, hn⟩, Or.inl rfl⟩
  have hphi_rel : ∀ a b, (cubeBdrySetoid n).r a b → phiCube n a = phiCube n b := by
    intro a b h
    refine Relation.EqvGen.rec (r := cubeBdryRel n) ?_ (fun _ => rfl) (fun _ _ _ ih => ih.symm)
      (fun _ _ _ _ _ ih1 ih2 => ih1.trans ih2) h
    intro x _ hr
    refine cubeBdryRel.rec (motive := fun y _ => phiCube n x = phiCube n y) (fun hx => ?_) hr
    rw [(hiff x).mpr hx, (hiff _).mpr hzero_bdry]
  let phiBar : Quotient (cubeBdrySetoid n) → ESphere n := Quotient.lift (phiCube n) hphi_rel
  have hphiBar_cont : Continuous phiBar :=
    Continuous.quotient_lift ((psiMap n).continuous_toFun.comp (iotaLoop n).1.continuous) hphi_rel
  have hphiBar_bij : Function.Bijective phiBar := by
    constructor
    · intro q1 q2 heq
      refine Quotient.inductionOn₂ q1 q2 (fun x1 x2 heq => ?_) heq
      change phiCube n x1 = phiCube n x2 at heq
      by_cases h1 : x1 ∈ Cube.boundary (Fin n)
      · have h2 : x2 ∈ Cube.boundary (Fin n) := by
          rw [← hiff, ← heq, (hiff x1).mpr h1]
        exact Quotient.sound (s := cubeBdrySetoid n)
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (cubeBdryRel.bdry x1 h1))
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (cubeBdryRel.bdry x2 h2))))
      · have h2 : x2 ∉ Cube.boundary (Fin n) := fun h2 =>
          h1 ((hiff x1).mp (heq.trans ((hiff x2).mpr h2)))
        have hx : x1 = x2 := hbij.injOn h1 h2 heq
        rw [hx]
    · intro y
      by_cases hy : y = e0 n
      · exact ⟨Quotient.mk (cubeBdrySetoid n) (fun _ => 0),
          ((hiff _).mpr hzero_bdry).trans hy.symm⟩
      · obtain ⟨x, _, rfl⟩ := hbij.surjOn hy
        exact ⟨Quotient.mk (cubeBdrySetoid n) x, rfl⟩
  let e : Quotient (cubeBdrySetoid n) ≃ₜ ESphere n :=
    hphiBar_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective phiBar hphiBar_bij)
  let H' : I × (Fin n → I) → ESphere n := fun p => (psiMap n).toFun (H p)
  have hH'_bdry : ∀ (t : I) (x : Fin n → I), x ∈ Cube.boundary (Fin n) → H' (t, x) = e0 n := by
    intro t x hx
    change (psiMap n).toFun (H (t, x)) = e0 n
    rw [H.eq_fst t hx]
    exact (hiff x).mpr hx
  let HBar : I × Quotient (cubeBdrySetoid n) → ESphere n := fun p =>
    Quotient.lift (fun x => H' (p.1, x)) (fun a b h => by
      refine Relation.EqvGen.rec (r := cubeBdryRel n) ?_ (fun _ => rfl) (fun _ _ _ ih => ih.symm)
        (fun _ _ _ _ _ ih1 ih2 => ih1.trans ih2) h
      intro x _ hr
      refine cubeBdryRel.rec (motive := fun y _ => H' (p.1, x) = H' (p.1, y)) (fun hx => ?_) hr
      rw [hH'_bdry p.1 x hx, hH'_bdry p.1 _ hzero_bdry]) p.2
  have hHBar_cont : Continuous HBar :=
    Topology.IsQuotientMap.continuous_lift_prod_right
      (isQuotientMap_quotient_mk' (s := cubeBdrySetoid n))
      (g := HBar)
      ((psiMap n).continuous_toFun.comp H.toContinuousMap.continuous)
  let HS : C(I × ESphere n, ESphere n) :=
    ⟨fun p => HBar (p.1, e.symm p.2),
      hHBar_cont.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))⟩
  apply hbrouwer n
  refine ⟨HS, e0 n, ?_, ?_⟩
  · intro y
    obtain ⟨q, rfl⟩ := e.surjective y
    refine Quotient.inductionOn q fun x => ?_
    change HBar (0, e.symm (e (Quotient.mk (cubeBdrySetoid n) x))) =
      e (Quotient.mk (cubeBdrySetoid n) x)
    rw [e.symm_apply_apply]
    change (psiMap n).toFun (H (0, x)) = phiCube n x
    rw [H.apply_zero x]
    rfl
  · intro y
    obtain ⟨q, rfl⟩ := e.surjective y
    refine Quotient.inductionOn q fun x => ?_
    change HBar (1, e.symm (e (Quotient.mk (cubeBdrySetoid n) x))) = e0 n
    rw [e.symm_apply_apply]
    change (psiMap n).toFun (H (1, x)) = e0 n
    rw [H.apply_one x]
    exact (psiMap n).map_pt

/-! ### Module D: Colimit criterion, diagonal class `δ`, and refutations of `Q1` and `Q2` -/

private lemma pmap_ext {X Y : PTop} {f g : PMap X Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [PMap.mk.injEq]
  exact funext h

/-- Iterated diagonal stabilization `π_n(E_n) → π_N(E_N)` for `n ≤ N`, with zero index casts. -/
def stabTo (E : Spectrum) {n N : ℕ} (h : n ≤ N) :
    HomotopyGroup (Fin n) (E.space n).carrier (E.space n).pt →
    HomotopyGroup (Fin N) (E.space N).carrier (E.space N).pt :=
  Nat.leRec (motive := fun k _ =>
      HomotopyGroup (Fin n) (E.space n).carrier (E.space n).pt →
      HomotopyGroup (Fin k) (E.space k).carrier (E.space k).pt)
    _root_.id
    (fun {k} _ ih c => stabMap E k k (ih c))
    h

private lemma stabTo_self (E : Spectrum) (n : ℕ) (h : n ≤ n)
    (c : HomotopyGroup (Fin n) (E.space n).carrier (E.space n).pt) :
    stabTo E h c = c := by
  have heq : h = le_refl n := Subsingleton.elim _ _
  rw [heq]
  simp [stabTo, Nat.leRec_self]

private lemma stabTo_succ (E : Spectrum) {n N : ℕ} (h : n ≤ N) (h' : n ≤ N + 1)
    (c : HomotopyGroup (Fin n) (E.space n).carrier (E.space n).pt) :
    stabTo E h' c = stabMap E N N (stabTo E h c) := by
  have heq : h' = Nat.le.step h := Subsingleton.elim _ _
  rw [heq]
  exact congrFun (Nat.leRec_succ (motive := fun k _ =>
      HomotopyGroup (Fin n) (E.space n).carrier (E.space n).pt →
      HomotopyGroup (Fin k) (E.space k).carrier (E.space k).pt)
    _root_.id (fun {k} _ ih c => stabMap E k k (ih c)) h) c

private lemma stabTo_trans (E : Spectrum) {n M N : ℕ} (h1 : n ≤ M) (h2 : M ≤ N)
    (c : HomotopyGroup (Fin n) (E.space n).carrier (E.space n).pt) :
    stabTo E h2 (stabTo E h1 c) = stabTo E (le_trans h1 h2) c := by
  induction h2 with
  | refl => rw [stabTo_self]
  | step h ih =>
    rw [stabTo_succ E h (Nat.le.step h), ih, stabTo_succ E (le_trans h1 h) _]

private lemma stabLoop_const (E : Spectrum) (n m : ℕ) :
    stabLoop E n m GenLoop.const = GenLoop.const := by
  ext x
  change (E.structMap n).toFun
    (smashMk (E.space n) S1 (E.space n).pt
      (Circle.exp (2 * Real.pi * (x (Fin.last m) : ℝ)))) = (E.space (n + 1)).pt
  have hpt : smashMk (E.space n) S1 (E.space n).pt
      (Circle.exp (2 * Real.pi * (x (Fin.last m) : ℝ))) = (smash (E.space n) S1).pt :=
    (smashMk_eq_pt_iff (E.space n).pt _).mpr (Or.inl rfl)
  rw [hpt, (E.structMap n).map_pt]

/-- Helper to form a `HomotopyGroup` class with its exact nominal return type. -/
def mkPi {X : PTop} {m : ℕ} (f : GenLoop (Fin m) X.carrier X.pt) :
    HomotopyGroup (Fin m) X.carrier X.pt :=
  Quotient.mk (GenLoop.Homotopic.setoid (Fin m) X.pt) f

private lemma stabTo_const (E : Spectrum) {n N : ℕ} (h : n ≤ N) :
    stabTo E h (mkPi (X := E.space n) (m := n) GenLoop.const) =
      mkPi (X := E.space N) (m := N) GenLoop.const := by
  induction h with
  | refl => exact stabTo_self E n (le_refl n) _
  | step h ih =>
    rw [stabTo_succ E h (Nat.le.step h), ih]
    change mkPi (stabLoop E _ _ GenLoop.const) = _
    rw [stabLoop_const]

/-- Extract the diagonal class from `r : PiRep E 0`. -/
def piRepZeroToDiag {E : Spectrum} (r : PiRep E 0) :
    HomotopyGroup (Fin r.n) (E.space r.n).carrier (E.space r.n).pt :=
  (Int.ofNat.inj (r.hnm.trans (add_zero _))) ▸ r.cls

/-- Explicit directed-colimit equivalence on `PiRep E 0`. -/
def DiagEqv (E : Spectrum) (r1 r2 : PiRep E 0) : Prop :=
  ∃ (N : ℕ) (h1 : r1.n ≤ N) (h2 : r2.n ≤ N),
    stabTo E h1 (piRepZeroToDiag r1) = stabTo E h2 (piRepZeroToDiag r2)

private lemma diagEqv_of_eq {E : Spectrum} {r1 r2 : PiRep E 0}
    (h : Quotient.mk (stablePiSetoid E 0) r1 = Quotient.mk (stablePiSetoid E 0) r2) :
    DiagEqv E r1 r2 := by
  have heqv : (stablePiSetoid E 0).r r1 r2 := Quotient.exact h
  refine Relation.EqvGen.rec (r := stablePiRel E 0) ?_ ?_ ?_ ?_ heqv
  · intro r _ hr
    refine stablePiRel.rec (motive := fun b _ => DiagEqv E r b) (fun h' => ?_) hr
    refine ⟨r.n + 1, Nat.le_succ r.n, le_refl _, ?_⟩
    rcases r with ⟨rn, rm, rhnm, rcls⟩
    have hm : rm = rn := Int.ofNat.inj (rhnm.trans (add_zero _))
    subst rm
    rw [stabTo_succ E (le_refl rn) (Nat.le_succ rn), stabTo_self E rn (le_refl rn),
      stabTo_self E (rn + 1) (le_refl (rn + 1))]
    rfl
  · intro r
    exact ⟨r.n, le_refl _, le_refl _, rfl⟩
  · rintro r1 r2 _ ⟨N, h1, h2, hEq⟩
    exact ⟨N, h2, h1, hEq.symm⟩
  · rintro r1 r2 r3 _ _ ⟨N1, h1, h2a, hEq1⟩ ⟨N2, h2b, h3, hEq2⟩
    let N := max N1 N2
    have hN1 : N1 ≤ N := le_max_left N1 N2
    have hN2 : N2 ≤ N := le_max_right N1 N2
    refine ⟨N, le_trans h1 hN1, le_trans h3 hN2, ?_⟩
    rw [← stabTo_trans E h1 hN1, hEq1, stabTo_trans E h2a hN1,
      ← stabTo_trans E h2b hN2, hEq2, stabTo_trans E h3 hN2]

/-- Coordinate projection spectrum morphism `T_prod(E) → E` at index `m : ℕ`. -/
def projSpecMap (E : Spectrum) (m : ℕ) : SpectrumMap (applyFunctor TProd E) E where
  level _ :=
    { toFun := fun z => z m
      continuous_toFun := continuous_apply m
      map_pt := rfl }
  comm _ := pmap_ext fun q => Quotient.inductionOn q fun _ => rfl

/-- Canonical collapse `E ∧ S⁰ → E` (sending `(e, true) ↦ e` and `(e, false) ↦ pt`). -/
def smashS0CollapseLevel (A : PTop) : PMap (smash A S0) A :=
  let raw : A.carrier × Bool → A.carrier := fun p => if p.2 then p.1 else A.pt
  have hraw : ∀ a b, (smashSetoid A S0).r a b → raw a = raw b := by
    intro a b h
    rw [smashSetoid_iff] at h
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · have h1 : raw a = A.pt := by
        rcases ha with h1 | h2
        · simp [raw, h1]
        · simp [raw, h2]
      have h2 : raw b = A.pt := by
        rcases hb with h1 | h2
        · simp [raw, h1]
        · simp [raw, h2]
      exact h1.trans h2.symm
  { toFun := Quotient.lift raw hraw
    continuous_toFun := Continuous.quotient_lift
      (by
        rw [continuous_iff_continuousAt]
        rintro ⟨a, b⟩
        cases b with
        | false =>
          have hopen : IsOpen ((Set.univ : Set A.carrier) ×ˢ ({false} : Set Bool)) :=
            isOpen_univ.prod (isOpen_discrete _)
          exact (continuousAt_const (y := A.pt)).congr
            (Filter.eventually_of_mem (hopen.mem_nhds ⟨trivial, rfl⟩)
              fun ⟨_, b'⟩ ⟨_, hb'⟩ => by
                have hb : b' = false := hb'
                simp [raw, hb])
        | true =>
          have hopen : IsOpen ((Set.univ : Set A.carrier) ×ˢ ({true} : Set Bool)) :=
            isOpen_univ.prod (isOpen_discrete _)
          exact continuous_fst.continuousAt.congr
            (Filter.eventually_of_mem (hopen.mem_nhds ⟨trivial, rfl⟩)
              fun ⟨_, b'⟩ ⟨_, hb'⟩ => by
                have hb : b' = true := hb'
                simp [raw, hb]))
      hraw
    map_pt := rfl }

/-- Spectrum morphism `E ∧ S⁰ → E`. -/
def smashS0Collapse (E : Spectrum) : SpectrumMap (smashSpace E S0) E where
  level n := smashS0CollapseLevel (E.space n)
  comm n := pmap_ext fun q => Quotient.inductionOn q fun p => by
    rcases p with ⟨q1, t⟩
    refine Quotient.inductionOn q1 fun ab => ?_
    rcases ab with ⟨a, b⟩
    cases b with
    | false =>
      change (E.space (n + 1)).pt = (E.structMap n).toFun (smashMk (E.space n) S1 (E.space n).pt t)
      have hpt : smashMk (E.space n) S1 (E.space n).pt t = (smash (E.space n) S1).pt :=
        (smashMk_eq_pt_iff (E.space n).pt t).mpr (Or.inl rfl)
      rw [hpt, (E.structMap n).map_pt]
    | true => rfl

/-- Composition of spectrum morphisms. -/
def specMapComp {E F G : Spectrum} (ψ : SpectrumMap F G) (φ : SpectrumMap E F) :
    SpectrumMap E G where
  level n := (ψ.level n).comp (φ.level n)
  comm n := pmap_ext fun q => by
    have h1 := congrFun (congrArg PMap.toFun (φ.comm n)) q
    have h2 := congrFun (congrArg PMap.toFun (ψ.comm n))
      ((smashMap (φ.level n) (PMap.id S1)).toFun q)
    refine Quotient.inductionOn q fun p => ?_
    change (ψ.level (n + 1)).toFun (((φ.level (n + 1)).comp (E.structMap n)).toFun
      (smashMk (E.space n) S1 p.1 p.2)) = _
    have h1' : ((φ.level (n + 1)).comp (E.structMap n)).toFun (smashMk (E.space n) S1 p.1 p.2) =
        ((F.structMap n).comp (smashMap (φ.level n) (PMap.id S1))).toFun
          (smashMk (E.space n) S1 p.1 p.2) :=
      congrFun (congrArg PMap.toFun (φ.comm n)) (smashMk (E.space n) S1 p.1 p.2)
    rw [h1']
    exact congrFun (congrArg PMap.toFun (ψ.comm n))
      (smashMk (F.space n) S1 ((φ.level n).toFun p.1) p.2)

private lemma stablePiMap_comp {E F G : Spectrum} (ψ : SpectrumMap F G) (φ : SpectrumMap E F)
    (k : ℤ) (z : stablePi E k) :
    stablePiMap (specMapComp ψ φ) k z = stablePiMap ψ k (stablePiMap φ k z) := by
  refine Quotient.inductionOn z fun r => ?_
  apply congrArg (Quotient.mk (stablePiSetoid G k))
  rcases r with ⟨rn, rm, rhnm, rcls⟩
  congr 1
  refine Quotient.inductionOn rcls fun f => ?_
  rfl

private lemma stablePiMap_zero {E F : Spectrum} (φ : SpectrumMap E F) (k : ℤ) :
    stablePiMap φ k (stablePiZero E k) = stablePiZero F k := by
  apply congrArg (Quotient.mk (stablePiSetoid F k))
  congr 1
  apply congrArg (Quotient.mk _)
  ext x
  exact (φ.level (-k).toNat).map_pt

/-- The diagonal class `δ ∈ π_0(T_prod(S ∧ ⋁_j S⁰))` given at level `0` by
`m ↦ ⟦(true, xWedgePt m)⟧`. -/
def diagLoop0 : GenLoop (Fin 0)
    ((applyFunctor TProd (smashSpace sphereSpectrum XWedge)).space 0).carrier
    ((applyFunctor TProd (smashSpace sphereSpectrum XWedge)).space 0).pt :=
  ⟨ContinuousMap.const _ (fun m : ℕ => smashMk S0 XWedge true (xWedgePt m)),
    fun _ ⟨i, _⟩ => Fin.elim0 i⟩

def diagClass : stablePi (applyFunctor TProd (smashSpace sphereSpectrum XWedge)) 0 :=
  Quotient.mk (stablePiSetoid _ 0)
    ⟨0, 0, rfl, Quotient.mk (GenLoop.Homotopic.setoid (Fin 0) _) diagLoop0⟩

/-- Projection `T_prod(S ∧ ⋁_j S⁰) → S` extracting the `m`-th product coordinate and
collapsing the `m`-th wedge summand. -/
def extractSpec (m : ℕ) :
    SpectrumMap (applyFunctor TProd (smashSpace sphereSpectrum XWedge)) sphereSpectrum :=
  specMapComp (smashS0Collapse sphereSpectrum)
    (specMapComp (projSpecMap (smashSpace sphereSpectrum S0) m)
      (applyFunctorMap TProd (smashSpaceMap sphereSpectrum (wedgeProj S0Fam m))))

private lemma extractSpec_diagClass (m : ℕ) :
    stablePiMap (extractSpec m) 0 diagClass =
      Quotient.mk (stablePiSetoid sphereSpectrum 0)
        ⟨0, 0, rfl, Quotient.mk (GenLoop.Homotopic.setoid (Fin 0) _) (iotaLoop 0)⟩ := by
  apply congrArg (Quotient.mk (stablePiSetoid sphereSpectrum 0))
  congr 1
  apply congrArg (Quotient.mk _)
  ext x
  change (smashS0CollapseLevel S0).toFun
    (smashMk S0 S0 true ((wedgeProj S0Fam m).toFun (xWedgePt m))) = true
  rw [wedgeProj_xWedgePt_self]
  rfl

private lemma stabTo_iota0 (N : ℕ) :
    stabTo sphereSpectrum (Nat.zero_le N) (mkPi (X := sphereSpace 0) (m := 0) (iotaLoop 0)) =
      mkPi (X := sphereSpace N) (m := N) (iotaLoop N) := by
  induction N with
  | zero => exact stabTo_self sphereSpectrum 0 (Nat.zero_le 0) _
  | succ N ih =>
    rw [stabTo_succ sphereSpectrum (Nat.zero_le N) (Nat.zero_le (N + 1)), ih]
    rfl

private lemma iota0_class_ne_zero
    (hbrouwer : ∀ n : ℕ,
      ¬ ∃ (H : C(I × ESphere n, ESphere n)) (c0 : ESphere n),
        (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = c0)) :
    Quotient.mk (stablePiSetoid sphereSpectrum 0)
      ⟨0, 0, rfl, mkPi (X := sphereSpace 0) (m := 0) (iotaLoop 0)⟩ ≠
      stablePiZero sphereSpectrum 0 := by
  intro heq
  obtain ⟨N, h1, h2, hdiag⟩ := diagEqv_of_eq heq
  change stabTo sphereSpectrum h1 (mkPi (X := sphereSpace 0) (m := 0) (iotaLoop 0)) =
      stabTo sphereSpectrum h2 (mkPi (X := sphereSpace 0) (m := 0) GenLoop.const) at hdiag
  rw [stabTo_iota0 N, stabTo_const sphereSpectrum h2] at hdiag
  have hstab := congrArg (stabMap sphereSpectrum N N) hdiag
  change mkPi (X := sphereSpace (N + 1)) (m := N + 1) (iotaLoop (N + 1)) =
    mkPi (X := sphereSpace (N + 1)) (m := N + 1)
      (stabLoop sphereSpectrum N N GenLoop.const) at hstab
  rw [stabLoop_const] at hstab
  exact iota_not_homotopic_const_of_brouwer hbrouwer (N + 1) (Nat.succ_le_succ (Nat.zero_le _))
    (Quotient.exact hstab)

private lemma diagClass_not_in_range_assembly
    (hbrouwer : ∀ n : ℕ,
      ¬ ∃ (H : C(I × ESphere n, ESphere n)) (c0 : ESphere n),
        (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = c0)) :
    ∀ w : stablePi (smashSpace (applyFunctor TProd sphereSpectrum) XWedge) 0,
      stablePiMap (assemblyMap TProd sphereSpectrum XWedge) 0 w ≠ diagClass := by
  intro w hw
  refine Quotient.inductionOn w (fun r hw => ?_) hw
  rcases r with ⟨rn, rm, rhnm, rcls⟩
  refine Quotient.inductionOn rcls (fun f hw => ?_) hw
  have _ : T1Space (sphereSpace rn).carrier := t1Space_sphereSpace rn
  have _ : T1Space ((applyFunctor TProd sphereSpectrum).space rn).carrier :=
    inferInstanceAs (T1Space (ℕ → (sphereSpace rn).carrier))
  obtain ⟨N, hN⟩ := compact_smash_xWedge_bounded (fun x => f x) f.1.continuous
  let w0 : stablePi (smashSpace (applyFunctor TProd sphereSpectrum) XWedge) 0 :=
    Quotient.mk (stablePiSetoid _ 0)
      ⟨rn, rm, rhnm, Quotient.mk (GenLoop.Homotopic.setoid (Fin rm) _) f⟩
  have hw0 : stablePiMap (assemblyMap TProd sphereSpectrum XWedge) 0 w0 = diagClass := hw
  have hboth := congrArg (stablePiMap (extractSpec N) 0) hw0
  rw [extractSpec_diagClass N, ← stablePiMap_comp] at hboth
  -- Show the composition sends `f` to `GenLoop.const`
  have hcomp_const :
      genLoopMap ((specMapComp (extractSpec N)
        (assemblyMap TProd sphereSpectrum XWedge)).level rn) rm f = GenLoop.const := by
    ext x
    have hfx := hN x N le_rfl
    obtain ⟨p, hp⟩ := Quotient.exists_rep (f x)
    rcases p with ⟨z, wx⟩
    have hfx' : f x = smashMk _ XWedge z wx := hp.symm
    rw [hfx'] at hfx
    change ((specMapComp (extractSpec N)
      (assemblyMap TProd sphereSpectrum XWedge)).level rn).toFun (f x) = (sphereSpace rn).pt
    rw [hfx']
    change (smashS0CollapseLevel (sphereSpace rn)).toFun
      (smashMk (sphereSpace rn) S0 (z N) ((wedgeProj S0Fam N).toFun wx)) = (sphereSpace rn).pt
    have hpt : z = ((applyFunctor TProd sphereSpectrum).space rn).pt ∨
        (wedgeProj S0Fam N).toFun wx = false :=
      (smashMk_eq_pt_iff z ((wedgeProj S0Fam N).toFun wx)).mp hfx
    rcases hpt with rfl | hfalse
    · change (if (wedgeProj S0Fam N).toFun wx then (sphereSpace rn).pt else (sphereSpace rn).pt) = _
      simp
    · rw [hfalse]
      rfl
  have hzero_eq :
      stablePiMap (specMapComp (extractSpec N) (assemblyMap TProd sphereSpectrum XWedge)) 0 w0 =
      stablePiZero sphereSpectrum 0 := by
    change Quotient.mk (stablePiSetoid sphereSpectrum 0)
      ⟨rn, rm, rhnm, Quotient.mk (GenLoop.Homotopic.setoid (Fin rm) _) (genLoopMap _ rm f)⟩ =
      stablePiZero sphereSpectrum 0
    rw [hcomp_const]
    have hmn : rm = rn := Int.ofNat.inj (rhnm.trans (add_zero _))
    subst rm
    have hsteps : ∀ k : ℕ,
        Quotient.mk (stablePiSetoid sphereSpectrum 0)
          ⟨0, 0, rfl, Quotient.mk (GenLoop.Homotopic.setoid (Fin 0) _) GenLoop.const⟩ =
        Quotient.mk (stablePiSetoid sphereSpectrum 0)
          ⟨k, k, (add_zero (k : ℤ)).symm,
            Quotient.mk (GenLoop.Homotopic.setoid (Fin k) _) GenLoop.const⟩ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        refine ih.trans ?_
        have hstep := Quotient.sound (s := stablePiSetoid sphereSpectrum 0)
          (Relation.EqvGen.rel _ _ (stablePiRel.step
            ⟨k, k, (add_zero (k : ℤ)).symm,
              Quotient.mk (GenLoop.Homotopic.setoid (Fin k) _) GenLoop.const⟩
            (add_zero ((k + 1 : ℕ) : ℤ)).symm))
        refine hstep.trans ?_
        apply congrArg (fun c => Quotient.mk (stablePiSetoid sphereSpectrum 0)
          ⟨k + 1, k + 1, (add_zero ((k + 1 : ℕ) : ℤ)).symm, c⟩)
        change Quotient.mk (GenLoop.Homotopic.setoid (Fin (k + 1)) _)
          (stabLoop sphereSpectrum k k GenLoop.const) = _
        rw [stabLoop_const]
    exact (hsteps rn).symm
  rw [hzero_eq] at hboth
  exact iota0_class_ne_zero hbrouwer hboth.symm

private lemma not_main_of_brouwer
    (hbrouwer : ∀ n : ℕ,
      ¬ ∃ (H : C(I × ESphere n, ESphere n)) (c0 : ESphere n),
        (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = c0)) :
    ¬ ((∀ (T : ContinuousFunctor) (E : Spectrum) (X : PTop),
        Nonempty (Topology.CWComplex (Set.univ : Set X.carrier)) →
        IsStableEquiv (assemblyMap T E X)) ∨
      (∀ (T : ContinuousFunctor) (E : Spectrum), SatisfiesWedgeAxiom T E)) := by
  refine not_or.mpr ⟨?_, ?_⟩
  · intro hQ1
    have hbij := hQ1 TProd sphereSpectrum XWedge cwComplex_xWedge 0
    obtain ⟨w, hw⟩ := hbij.2 diagClass
    exact diagClass_not_in_range_assembly hbrouwer w hw
  · intro hQ2
    have hfin := hQ2 TProd sphereSpectrum S0Fam (fun _ => cwComplex_S0) 0 diagClass
    have hall : Set.univ ⊆
        {j : ℕ |
          stablePiMap
              (applyFunctorMap TProd (smashSpaceMap sphereSpectrum (wedgeProj S0Fam j)))
              0 diagClass ≠
            stablePiZero (applyFunctor TProd (smashSpace sphereSpectrum (S0Fam j))) 0} := by
      intro m _ heq
      have hboth := congrArg
        (stablePiMap (specMapComp (smashS0Collapse sphereSpectrum)
          (projSpecMap (smashSpace sphereSpectrum S0) m)) 0) heq
      rw [stablePiMap_zero, ← stablePiMap_comp] at hboth
      have hsame : stablePiMap
          (specMapComp (specMapComp (smashS0Collapse sphereSpectrum)
            (projSpecMap (smashSpace sphereSpectrum S0) m))
            (applyFunctorMap TProd (smashSpaceMap sphereSpectrum (wedgeProj S0Fam m))))
          0 diagClass =
          stablePiMap (extractSpec m) 0 diagClass := by
        rw [stablePiMap_comp, stablePiMap_comp, extractSpec, stablePiMap_comp, stablePiMap_comp]
      rw [hsame, extractSpec_diagClass m] at hboth
      exact iota0_class_ne_zero hbrouwer hboth
    exact Set.infinite_univ (hfin.subset hall)

end OMA.P_mo_343201

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343201.main) :=
  OMA.P_mo_343201.not_main_of_brouwer BrouwerMod.sphere_not_nullhomotopic
