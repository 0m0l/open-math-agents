import OMAStatements.S_mo_429053
open MeasureTheory Set Filter Metric
open scoped Topology InnerProductSpace ENNReal
open scoped NNReal
noncomputable section
namespace OMA.S_mo_429053

variable {k : ℕ}

private theorem firstDeriv {u : ℝ → Domain k} {v : Domain k} {t : ℝ}
    (h : HasDerivAt u v t) : HasDerivAt (fun s => (u s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ (Normal k)).hasFDerivAt.comp_hasDerivAt t h

private theorem secondDeriv {u : ℝ → Domain k} {v : Domain k} {t : ℝ}
    (h : HasDerivAt u v t) : HasDerivAt (fun s => (u s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ (Normal k)).hasFDerivAt.comp_hasDerivAt t h

private theorem lineDeriv (z h : Domain k) :
    HasDerivAt (fun t : ℝ => z + t • h) h 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z

private theorem gradientProof : GradientIdentity := by
  intro k a z h
  have hx := (firstDeriv (lineDeriv z h)).fun_pow 2
  have hy := (secondDeriv (lineDeriv z h)).norm_sq
  have hd := ((hx.fun_mul hy).neg.div_const 2).sub
    (((hy.fun_pow 2).const_mul a).div_const 4)
  simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
  have he : (fun t : ℝ => potential a (z + t • h)) =
      (fun t : ℝ => -((z + t • h).1 ^ 2 * ‖(z + t • h).2‖ ^ 2) / 2 -
        a * (‖(z + t • h).2‖ ^ 2) ^ 2 / 4) := by
    funext t
    unfold potential
    ring
  rw [he]
  apply hd.congr_deriv
  simp only [grad, real_inner_smul_left]
  ring

private theorem hessianProof : NormalHessian := by
  intro k a x h
  let z : Domain k := (x, 0)
  have hx := firstDeriv (lineDeriv z h)
  have hn := secondDeriv (lineDeriv z h)
  have hy := hn.norm_sq
  have h₁ := hx.neg.fun_mul hy
  have h₂ := (((hx.fun_pow 2).add (hy.const_mul a)).neg).fun_smul hn
  simpa [grad, z] using h₁.prodMk h₂

private theorem gradSmooth (a : ℝ) : ContDiff ℝ 1 (@grad k a) := by
  unfold grad
  have h₁ : ContDiff ℝ 1 (fun z : Domain k => z.1) := contDiff_fst
  have h₂ : ContDiff ℝ 1 (fun z : Domain k => z.2) := contDiff_snd
  have h : ContDiff ℝ 1 (fun z : Domain k => ‖z.2‖ ^ 2) := ContDiff.norm_sq ℝ h₂
  exact (h₁.neg.mul h).prodMk (((h₁.pow 2).add (contDiff_const.mul h)).neg.smul h₂)

private theorem analyticProof : AnalyticPotentials := by
  intro k a
  have h₁ : AnalyticOnNhd ℝ (fun z : Domain k => z.1) univ :=
    (ContinuousLinearMap.fst ℝ ℝ (Normal k)).analyticOnNhd univ
  have h₂ : AnalyticOnNhd ℝ (fun z : Domain k => ‖z.2‖ ^ 2) univ := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    apply Finset.analyticOnNhd_fun_sum
    intro i hi
    exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ (Normal k))).analyticOnNhd univ).pow 2
  have ha : AnalyticOnNhd ℝ (fun _ : Domain k => a) univ := analyticOnNhd_const
  have h' : AnalyticOnNhd ℝ
      (fun z : Domain k => -(z.1 ^ 2 * ‖z.2‖ ^ 2) / 2 - a * (‖z.2‖ ^ 2) ^ 2 / 4) univ :=
    (((h₁.pow 2).mul h₂).neg.div_const (c := 2)).sub
      ((ha.mul (h₂.pow 2)).div_const (c := 4))
  apply (analyticOnNhd_congr isOpen_univ ?_).mp h'
  intro z hz
  unfold potential
  ring

private theorem criticalProof : CriticalLocus := by
  intro k a ha z
  constructor
  · intro h
    have hh := congrArg Prod.snd h
    change (-(z.1 ^ 2 + a * ‖z.2‖ ^ 2)) • z.2 = 0 at hh
    by_contra hn
    have hpos : 0 < ‖z.2‖ := norm_pos_iff.mpr hn
    have hmul : 0 < a * ‖z.2‖ ^ 2 := mul_pos ha (by positivity)
    exact (smul_eq_zero.mp hh).elim (fun h => by nlinarith [sq_nonneg z.1]) hn
  · intro h
    simp [grad, h]

private theorem antiFromDeriv {f f' : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hn : ∀ t, 0 ≤ t → f' t ≤ 0) : AntitoneOn f (Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hf.continuousOn
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hn t (interior_subset ht))

private theorem constantFromDeriv {f : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f 0 t) {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  apply le_antisymm
  · exact antiFromDeriv hf hd (fun _ _ => le_rfl) (by simp) ht ht
  · exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ)) hf.continuousOn
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
      (fun _ _ => le_rfl) (by simp) ht ht

private def xSq (u : ℝ → Domain k) (t : ℝ) : ℝ := (u t).1 ^ 2
private def ySq (u : ℝ → Domain k) (t : ℝ) : ℝ := ‖(u t).2‖ ^ 2

private theorem xSqDeriv {u : ℝ → Domain k} {a b t : ℝ}
    (hd : HasDerivAt u (b • grad a (u t)) t) :
    HasDerivAt (xSq u) (-2 * b * xSq u t * ySq u t) t := by
  apply ((firstDeriv hd).fun_pow 2).congr_deriv
  simp [xSq, ySq, grad, smul_eq_mul]
  ring

private theorem ySqDeriv {u : ℝ → Domain k} {a b t : ℝ}
    (hd : HasDerivAt u (b • grad a (u t)) t) :
    HasDerivAt (ySq u) (-2 * b * (xSq u t + a * ySq u t) * ySq u t) t := by
  apply (secondDeriv hd).norm_sq.congr_deriv
  simp [xSq, ySq, grad, real_inner_smul_right]
  ring

private theorem odeAgree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {g h : ℝ → E} {K : ℝ≥0} {s : Set E} {t : ℝ}
    (hl : LipschitzOnWith K f s) (hg : Continuous g) (hh : Continuous h)
    (hdg : ∀ r ∈ Icc 0 t, HasDerivAt g (f (g r)) r)
    (hdh : ∀ r ∈ Icc 0 t, HasDerivAt h (f (h r)) r)
    (hmg : MapsTo g (Icc 0 t) s) (hmh : MapsTo h (Icc 0 t) s)
    (h₀ : g 0 = h 0) (ht : 0 ≤ t) : g t = h t := by
  have hb := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ => f) (s := fun _ => s) (a := 0) (b := t) (δ := 0)
    (fun _ _ => hl) hg.continuousOn
    (fun r hr => (hdg r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr => hmg (Ico_subset_Icc_self hr)) hh.continuousOn
    (fun r hr => (hdh r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr => hmh (Ico_subset_Icc_self hr)) (by simp [h₀]) t ⟨ht, le_rfl⟩
  exact dist_le_zero.mp (by simpa using hb)

private theorem uniquenessProof : ForwardUniqueness := by
  intro k u v a hu hv hz t ht
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := u) (s := Icc 0 t) hu.1.continuousOn
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := v) (s := Icc 0 t) hv.1.continuousOn
  let R := max C D
  obtain ⟨K, hK⟩ := (gradSmooth (k := k) a).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0 : Domain k) R) (isCompact_closedBall _ _)
  apply odeAgree hK hu.1 hv.1 (fun r hr => hu.2 r hr.1) (fun r hr => hv.2 r hr.1) _ _ hz ht
  · intro r hr
    rw [mem_closedBall_zero_iff]
    exact (hC r hr).trans (le_max_left _ _)
  · intro r hr
    rw [mem_closedBall_zero_iff]
    exact (hD r hr).trans (le_max_right _ _)

private theorem boundedFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {K L : ℝ≥0} (hl : LipschitzWith K f)
    (hb : ∀ x, ‖f x‖ ≤ L) (z : E) :
    ∃ u : ℝ → E, u 0 = z ∧ ∀ t, HasDerivAt u (f (u t)) t := by
  have hex (n : ℕ) : ∃ v : ℝ → E, Continuous v ∧ v 0 = z ∧
      ∀ t ∈ Ioo (-(n + 1 : ℝ)) (n + 1), HasDerivAt v (f (v t)) t := by
    let T : ℝ≥0 := (n : ℝ≥0) + 1
    have hT : (0 : ℝ) < T := by change 0 < (n : ℝ) + 1; positivity
    let t₀ : Icc (-(T : ℝ)) (T : ℝ) := ⟨0, by constructor <;> linarith⟩
    have hp : IsPicardLindelof (fun _ => f) t₀ z (L * T) 0 L K :=
      IsPicardLindelof.of_time_independent (fun x _ => hb x) hl.lipschitzOnWith (by simp [t₀])
    have hz : z ∈ closedBall z ((0 : ℝ≥0) : ℝ) := by simp
    obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hp hz
    have hfix (t : ℝ) (ht : t ∈ Icc (-(T : ℝ)) (T : ℝ)) :
        α.compProj t = ODE.picard (fun _ => f) 0 z α.compProj t := by
      rw [ODE.FunSpace.compProj_of_mem ht]
      conv_lhs => rw [← hα.eq]
      exact ODE.FunSpace.next_apply hp hz α
    refine ⟨α.compProj, α.continuous_compProj, ?_, ?_⟩
    · simpa using hfix 0 t₀.property
    intro t ht
    have ht' : t ∈ Ioo (-(T : ℝ)) (T : ℝ) := by simpa [T] using ht
    have hd := ODE.hasDerivWithinAt_picard_Icc
      (u := univ) t₀.property (f := fun _ => f) (α := α.compProj)
      (hl.continuous.comp continuous_snd).continuousOn α.continuous_compProj.continuousOn
      (fun _ _ => mem_univ _) z (Ioo_subset_Icc_self ht')
    exact (hd.congr hfix (hfix t (Ioo_subset_Icc_self ht'))).hasDerivAt
      (Icc_mem_nhds ht'.1 ht'.2)
  choose v hvc hvz hvd using hex
  have hag (n m : ℕ) (t : ℝ)
      (hn : t ∈ Ioo (-(n + 1 : ℝ)) (n + 1))
      (hm : t ∈ Ioo (-(m + 1 : ℝ)) (m + 1)) : v n t = v m t := by
    by_cases ht : 0 ≤ t
    · apply odeAgree (s := univ) hl.lipschitzOnWith (hvc n) (hvc m)
        _ _ (mapsTo_univ _ _) (mapsTo_univ _ _) ((hvz n).trans (hvz m).symm) ht
      · intro r hr
        exact hvd n r ⟨by linarith [hr.1], hr.2.trans_lt hn.2⟩
      · intro r hr
        exact hvd m r ⟨by linarith [hr.1], hr.2.trans_lt hm.2⟩
    · have hrev (j : ℕ) (hj : t ∈ Ioo (-(j + 1 : ℝ)) (j + 1)) :
          ∀ r ∈ Icc 0 (-t), HasDerivAt (fun q => v j (-q)) ((-f) (v j (-r))) r := by
        intro r hr
        have hmem : -r ∈ Ioo (-(j + 1 : ℝ)) (j + 1) :=
          ⟨by linarith [hj.1, hr.2], by linarith [hr.1]⟩
        simpa [Function.comp_def] using (hvd j (-r) hmem).scomp r (hasDerivAt_id r).neg
      have hh := odeAgree (s := univ) hl.neg.lipschitzOnWith
        ((hvc n).comp continuous_neg) ((hvc m).comp continuous_neg)
        (hrev n hn) (hrev m hm) (mapsTo_univ _ _) (mapsTo_univ _ _)
        (by simpa using (hvz n).trans (hvz m).symm) (show 0 ≤ -t by linarith)
      simpa using hh
  have hN (t : ℝ) : ∃ n : ℕ, t ∈ Ioo (-(n + 1 : ℝ)) (n + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    exact ⟨n, by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  let u := fun t => v (hN t).choose t
  refine ⟨u, hvz _, fun t => ?_⟩
  obtain ⟨n, hn⟩ := hN t
  have he : u =ᶠ[𝓝 t] v n := by
    filter_upwards [isOpen_Ioo.mem_nhds hn] with r hr
    exact hag _ _ _ (hN r).choose_spec hr
  rw [he.eq_of_nhds]
  exact (hvd n t hn).congr_of_eventuallyEq he

private theorem existenceProof : ForwardExistence := by
  intro k a ha z
  let R : ℝ := (z.1 ^ 2 + ‖z.2‖ ^ 2) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let b : ContDiffBump (0 : Domain k) :=
    ⟨R, R + 1, hR, by linarith⟩
  let f : Domain k → Domain k := fun x => b x • grad a x
  have hs : HasCompactSupport f := b.hasCompactSupport.smul_right
  have hd : ContDiff ℝ 1 f := b.contDiff.smul (gradSmooth a)
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hd one_ne_zero
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hd.continuous
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  obtain ⟨u, hu0, hu⟩ := boundedFlow hK (L := L)
    (fun x => (hC x).trans (le_max_left _ _)) z
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hx t := xSqDeriv (hu t)
  have hy t := ySqDeriv (hu t)
  have hX (t : ℝ) : 0 ≤ xSq u t := sq_nonneg _
  have hY (t : ℝ) : 0 ≤ ySq u t := sq_nonneg _
  have hxanti : AntitoneOn (xSq u) (Ici 0) :=
    antiFromDeriv (by unfold xSq; fun_prop) (fun t _ => hx t) (fun t _ => by
      have hb : 0 ≤ b (u t) := b.nonneg
      nlinarith only [mul_nonneg (mul_nonneg hb (hX t)) (hY t)])
  have hyanti : AntitoneOn (ySq u) (Ici 0) :=
    antiFromDeriv (by unfold ySq; fun_prop) (fun t _ => hy t) (fun t _ => by
      have hb : 0 ≤ b (u t) := b.nonneg
      have hp := add_nonneg (hX t) (mul_nonneg ha (hY t))
      nlinarith only [mul_nonneg (mul_nonneg hb hp) (hY t)])
  refine ⟨u, hu0, hc, fun t ht => ?_⟩
  have hxle := hxanti (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  have hyle := hyanti (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  have hball : u t ∈ closedBall (0 : Domain k) b.rIn := by
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    simp only [xSq, hu0] at hxle
    simp only [ySq, hu0] at hyle
    change |(u t).1| ≤ R ∧ ‖(u t).2‖ ≤ R
    rw [← sq_le_sq₀ (abs_nonneg _) hR.le, ← sq_le_sq₀ (norm_nonneg _) hR.le, sq_abs]
    have hT : 0 ≤ z.1 ^ 2 + ‖z.2‖ ^ 2 := by positivity
    have hRR : z.1 ^ 2 + ‖z.2‖ ^ 2 ≤ R ^ 2 := by dsimp [R]; nlinarith [sq_nonneg (z.1 ^ 2 + ‖z.2‖ ^ 2)]
    exact ⟨hxle.trans (by linarith [sq_nonneg ‖z.2‖]),
      hyle.trans (by linarith [sq_nonneg z.1])⟩
  have hb := b.one_of_mem_closedBall hball
  simpa [f, hb] using hu t

private theorem sqLimits {u : ℝ → Domain k} :
    Tendsto u atTop (𝓝 0) ↔ Tendsto (xSq u) atTop (𝓝 0) ∧ Tendsto (ySq u) atTop (𝓝 0) := by
  constructor
  · intro h
    have hc₁ : Continuous (fun z : Domain k => z.1 ^ 2) := by fun_prop
    have hc₂ : Continuous (fun z : Domain k => ‖z.2‖ ^ 2) := by fun_prop
    exact ⟨(hc₁.tendsto' 0 0 (by simp)).comp h, (hc₂.tendsto' 0 0 (by simp)).comp h⟩
  · rintro ⟨hx, hy⟩
    have hs := Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero
    have h₁ : Tendsto (fun t => ‖(u t).1‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, xSq, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hs.comp hx
    have h₂ : Tendsto (fun t => ‖(u t).2‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ySq, Real.sqrt_sq (norm_nonneg _)] using hs.comp hy
    exact (tendsto_zero_iff_norm_tendsto_zero.mpr h₁).prodMk_nhds
      (tendsto_zero_iff_norm_tendsto_zero.mpr h₂)

private theorem decayOfDiff {Y Y' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hcont : Continuous Y) (hn : ∀ t, 0 ≤ Y t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt Y (Y' t) t)
    (hdle : ∀ t, 0 ≤ t → Y' t ≤ -c * (Y t)^2) : Tendsto Y atTop (𝓝 0) := by
  have hm := antiFromDeriv hcont hd (fun t ht =>
    (hdle t ht).trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! h
  have hl (t : ℝ) (ht : 0 ≤ t) : ε ≤ Y t := by
    obtain ⟨s, hs, hys⟩ := h t
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn s)] at hys
    exact hys.trans (hm ht (ht.trans hs) hs)
  let d := c * ε ^ 2
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hanti : AntitoneOn (fun t => Y t + d * t) (Ici 0) :=
    antiFromDeriv (by fun_prop)
      (fun t ht => by
        have hadd : HasDerivAt (fun s => Y s + d * s) (Y' t + d * 1) t :=
          (hd t ht).add ((hasDerivAt_id t).const_mul d)
        simpa only [mul_one] using hadd)
      (fun t ht => by
        have hsq := (sq_le_sq₀ hε.le (hn t)).mpr (hl t ht)
        have hmul := mul_le_mul_of_nonneg_left hsq hc.le
        dsimp [d]
        nlinarith only [hdle t ht, hmul])
  let T := Y 0 / d + 1
  have hT : 0 ≤ T := by
    exact add_nonneg (div_nonneg (hn 0) hdpos.le) zero_le_one
  have hbound := hanti (show (0 : ℝ) ∈ Ici 0 by simp) hT hT
  have he : d * T = Y 0 + d := by dsimp [T]; field_simp
  simp only [mul_zero, add_zero] at hbound
  linarith [hn T]

private theorem clockGrows {X Q : ℝ → ℝ} (hX : Tendsto X atTop (𝓝 0))
    (h₀ : 0 < X 0) (hn : ∀ t, 0 ≤ X t)
    (he : ∀ t, 0 ≤ t → X t * Real.exp (Q t) = X 0) : Tendsto Q atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hX (X 0 / Real.exp B) (by positivity)
  refine ⟨max N 0, fun t ht => ?_⟩
  have hsmall := hN t ((le_max_left _ _).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn t), lt_div_iff₀ (Real.exp_pos B)] at hsmall
  have ht₀ := (le_max_right N (0 : ℝ)).trans ht
  by_contra! h
  have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h.le) (hn t)
  linarith [he t ht₀]

private theorem growthContradiction {Q : ℝ → ℝ} {c B : ℝ} (hq : Tendsto Q atTop atTop)
    (hc : 0 < c) (hb : ∀ t, 0 ≤ t → c * Q t ≤ B) : False := by
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hq (B / c + 1)
  have h := mul_le_mul_of_nonneg_left (hN (max N 0) (le_max_left _ _)) hc.le
  have he : c * (B / c + 1) = B + c := by field_simp
  rw [he] at h
  linarith [hb (max N 0) (le_max_right _ _)]

private theorem trajectoryLimit {a : ℝ} (ha : 0 ≤ a) {u : ℝ → Domain k}
    (hu : Trajectory a u) :
    Tendsto u atTop (𝓝 0) ↔
      if a = 0 then xSq u 0 = ySq u 0
      else if a < 1 then xSq u 0 ≤ (1 - a) * ySq u 0
      else (u 0).1 = 0 := by
  let X := xSq u
  let Y := ySq u
  let D := fun t => X t - (1 - a) * Y t
  have hx : Continuous X := by unfold X xSq; have := hu.1; fun_prop
  have hy : Continuous Y := by unfold Y ySq; have := hu.1; fun_prop
  have hnX (t : ℝ) : 0 ≤ X t := sq_nonneg _
  have hnY (t : ℝ) : 0 ≤ Y t := sq_nonneg _
  have hxd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt X (-2 * X t * Y t) t := by
    simpa [X, Y] using xSqDeriv (b := 1) (by simpa using hu.2 t ht)
  have hyd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt Y (-2 * (X t + a * Y t) * Y t) t := by
    simpa [X, Y] using ySqDeriv (b := 1) (by simpa using hu.2 t ht)
  let Q : ℝ → ℝ := fun t => ∫ s in 0..t, 2 * Y s
  have hq₀ : Q 0 = 0 := by simp [Q]
  have hqf : Continuous (fun t => 2 * Y t) := by fun_prop
  have hqd (t : ℝ) : HasDerivAt Q (2 * Y t) t :=
    intervalIntegral.integral_hasDerivAt_right (hqf.intervalIntegrable _ _)
      hqf.stronglyMeasurable.stronglyMeasurableAtFilter hqf.continuousAt
  have hq : Continuous Q := continuous_iff_continuousAt.mpr fun t => (hqd t).continuousAt
  have hXi (t : ℝ) (ht : 0 ≤ t) : X t * Real.exp (Q t) = X 0 := by
    have h := constantFromDeriv (f := fun s => X s * Real.exp (Q s)) (by fun_prop)
      (fun s hs => by
        apply ((hxd s hs).fun_mul (hqd s).exp).congr_deriv
        ring) ht
    simpa [hq₀] using h
  have hDi (t : ℝ) (ht : 0 ≤ t) : D t * Real.exp (a * Q t) = D 0 := by
    have h := constantFromDeriv (f := fun s => D s * Real.exp (a * Q s))
      (by dsimp [D]; fun_prop)
      (fun s hs => by
        apply (((hxd s hs).sub ((hyd s hs).const_mul (1 - a))).fun_mul
          ((hqd s).const_mul a).exp).congr_deriv
        dsimp [D]
        ring) ht
    simpa [hq₀] using h
  have hdecay (hpos : 0 < a) : Tendsto Y atTop (𝓝 0) :=
    decayOfDiff (show 0 < 2 * a by positivity) hy hnY hyd (fun t _ => by
      nlinarith only [mul_nonneg (hnX t) (hnY t)])
  rw [sqLimits]
  change (Tendsto X atTop (𝓝 0) ∧ Tendsto Y atTop (𝓝 0)) ↔
    if a = 0 then X 0 = Y 0 else if a < 1 then X 0 ≤ (1 - a) * Y 0 else (u 0).1 = 0
  by_cases ha₀ : a = 0
  · subst a
    simp only [if_true]
    have hconst (t : ℝ) (ht : 0 ≤ t) : X t - Y t = X 0 - Y 0 := by
      simpa [D] using hDi t ht
    constructor
    · rintro ⟨hxl, hyl⟩
      have hh : Tendsto (fun t => X t - Y t) atTop (𝓝 (X 0 - Y 0)) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact (hconst t ht).symm)
      have hz := tendsto_nhds_unique hh (hxl.sub hyl)
      linarith
    · intro he
      have hxy (t : ℝ) (ht : 0 ≤ t) : X t = Y t := by linarith [hconst t ht]
      have hyl : Tendsto Y atTop (𝓝 0) :=
        decayOfDiff (c := 2) (by norm_num) hy hnY hyd (fun t ht => by
          rw [hxy t ht]
          ring_nf
          exact le_rfl)
      refine ⟨hyl.congr' ?_, hyl⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hxy t ht).symm
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha₀)
  rw [if_neg ha₀]
  by_cases ha₁ : a < 1
  · rw [if_pos ha₁]
    constructor
    · rintro ⟨hxl, hyl⟩
      by_contra! hbad
      have hdpos : 0 < D 0 := by dsimp [D]; linarith
      have hxpos : 0 < X 0 := lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr ha₁.le) (hnY 0)) hbad
      have hqtop := clockGrows hxl hxpos hnX hXi
      apply growthContradiction (B := X 0) hqtop
        (mul_pos hdpos (sub_pos.mpr ha₁))
      intro t ht
      have he : D 0 * Real.exp ((1 - a) * Q t) = D t * Real.exp (Q t) := by
        rw [← hDi t ht, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      have hdx : D t ≤ X t := sub_le_self _ (mul_nonneg (by linarith) (hnY t))
      have hh := mul_le_mul_of_nonneg_right hdx (Real.exp_pos (Q t)).le
      rw [← he, hXi t ht] at hh
      have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((1 - a) * Q t)) hdpos.le
      nlinarith only [hm, hh, hdpos.le]
    · intro hle
      have hyl := hdecay hapos
      refine ⟨?_, hyl⟩
      have hupper : Tendsto (fun t => (1 - a) * Y t) atTop (𝓝 0) := by
        simpa using hyl.const_mul (1 - a)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      · exact Eventually.of_forall hnX
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hprod : D t * Real.exp (a * Q t) ≤ 0 := by rw [hDi t ht]; dsimp [D]; linarith
      have hdle := nonpos_of_mul_nonpos_left hprod (Real.exp_pos _)
      dsimp [D] at hdle
      linarith
  rw [if_neg ha₁]
  constructor
  · rintro ⟨hxl, hyl⟩
    by_contra hn
    have hxpos : 0 < X 0 := by unfold X xSq; exact sq_pos_of_ne_zero hn
    have hqtop := clockGrows hxl hxpos hnX hXi
    by_cases heq : a = 1
    · subst a
      have he (t : ℝ) (ht : 0 ≤ t) : Y t * Real.exp (Q t) + X 0 * Q t = Y 0 := by
        have hh := constantFromDeriv
          (f := fun s => Y s * Real.exp (Q s) + X 0 * Q s) (by fun_prop)
          (fun s hs => by
            apply (((hyd s hs).fun_mul (hqd s).exp).add ((hqd s).const_mul (X 0))).congr_deriv
            rw [← hXi s hs]
            ring) ht
        simpa [hq₀] using hh
      apply growthContradiction hqtop hxpos (B := Y 0)
      intro t ht
      linarith [he t ht, mul_nonneg (hnY t) (Real.exp_pos (Q t)).le]
    · have hpos : 0 < a - 1 := by
        rcases lt_or_eq_of_le (le_of_not_gt ha₁) with h | h
        · linarith
        · exact (heq h.symm).elim
      apply growthContradiction (B := D 0) hqtop (mul_pos hxpos hpos)
      intro t ht
      have he : X 0 * Real.exp ((a - 1) * Q t) = X t * Real.exp (a * Q t) := by
        rw [← hXi t ht, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      have hdx : X t ≤ D t := by
        dsimp [D]
        nlinarith only [mul_nonneg hpos.le (hnY t)]
      have hh := mul_le_mul_of_nonneg_right hdx (Real.exp_pos (a * Q t)).le
      rw [← he, hDi t ht] at hh
      have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((a - 1) * Q t)) hxpos.le
      nlinarith only [hm, hh, hxpos.le]
  · intro he
    have hz : X 0 = 0 := by simp [X, xSq, he]
    refine ⟨tendsto_const_nhds.congr' ?_, hdecay hapos⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ((mul_eq_zero.mp ((hXi t ht).trans hz)).resolve_right (Real.exp_ne_zero _)).symm

private theorem stableProof : CompleteStableSets := by
  intro k a ha
  ext z
  constructor
  · rintro ⟨u, rfl, hu, hl⟩
    have h := (trajectoryLimit ha hu).mp hl
    by_cases h₀ : a = 0 <;> by_cases h₁ : a < 1 <;> simpa [h₀, h₁, xSq, ySq] using h
  · intro hz
    obtain ⟨u, rfl, hu⟩ := existenceProof a ha z
    refine ⟨u, rfl, hu, (trajectoryLimit ha hu).mpr ?_⟩
    by_cases h₀ : a = 0 <;> by_cases h₁ : a < 1 <;> simpa [h₀, h₁, xSq, ySq] using hz

private theorem graphDim {g : Normal k → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) :
    dimH (range (fun y : Normal k => (g y, y))) = (k : ℝ≥0∞) := by
  let G := fun y : Normal k => (g y, y)
  have hp : Prod.snd '' range G = (univ : Set (Normal k)) := by
    ext y
    constructor
    · simp
    · intro _
      exact ⟨G y, ⟨y, rfl⟩, rfl⟩
  have hd : dimH (univ : Set (Normal k)) = (k : ℝ≥0∞) := by
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
  change dimH (range G) = _
  apply le_antisymm
  · rw [← hd]
    exact (hg.prodMk LipschitzWith.id).dimH_range_le
  · rw [← hd, ← hp]
    exact LipschitzWith.prod_snd.dimH_image_le (range G)

private theorem dimProof : StableDimensions := by
  intro k hk a ha
  rw [stableProof a ha]
  by_cases ha₀ : a = 0
  · have hset : {z : Domain k | z.1 ^ 2 = ‖z.2‖ ^ 2} =
        range (fun y : Normal k => (‖y‖, y)) ∪
        range (fun y : Normal k => (-‖y‖, y)) := by
      ext z
      constructor
      · intro hz
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h | h
        · exact Or.inl ⟨z.2, Prod.ext h.symm rfl⟩
        · exact Or.inr ⟨z.2, Prod.ext h.symm rfl⟩
      · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
        · rfl
        · simp
    rw [if_pos ha₀, hset, dimH_union, graphDim lipschitzWith_one_norm,
      graphDim (g := fun y : Normal k => -‖y‖) lipschitzWith_one_norm.neg]
    simp [ha₀]
  rw [if_neg ha₀]
  by_cases ha₁ : a < 1
  · rw [if_pos ha₁, if_pos ⟨lt_of_le_of_ne ha (Ne.symm ha₀), ha₁⟩]
    let y : Normal k := EuclideanSpace.single ⟨0, hk⟩ 1
    have hy : ‖y‖ = 1 := by simp [y, PiLp.norm_single]
    have h₁ : Continuous (fun z : Domain k => z.1 ^ 2) := by fun_prop
    have h₂ : Continuous (fun z : Domain k => (1 - a) * ‖z.2‖ ^ 2) := by fun_prop
    have hs : {z : Domain k | z.1 ^ 2 < (1 - a) * ‖z.2‖ ^ 2} ∈ 𝓝 ((0, y) : Domain k) :=
      (isOpen_lt h₁ h₂).mem_nhds (by simpa [hy] using sub_pos.mpr ha₁)
    have hw : {z : Domain k | z.1 ^ 2 ≤ (1 - a) * ‖z.2‖ ^ 2} ∈ 𝓝 ((0, y) : Domain k) :=
      mem_of_superset hs (by
        intro z hz
        change z.1 ^ 2 ≤ (1 - a) * ‖z.2‖ ^ 2
        exact le_of_lt hz)
    rw [Real.dimH_of_mem_nhds hw, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin, add_comm 1 k]
  · have hset : {z : Domain k | z.1 = 0} =
        range (fun y : Normal k => ((0 : ℝ), y)) := by
      ext z
      constructor
      · intro hz
        exact ⟨z.2, Prod.ext hz.symm rfl⟩
      · rintro ⟨y, rfl⟩
        rfl
    rw [if_neg ha₁, hset, graphDim (LipschitzWith.const (0 : ℝ))]
    simp [ha₁]

private theorem generalProof : GeneralStableSetStructure := by
  intro E _ F p hc
  let r : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  let C : ℕ → ℕ → Set E := fun j N =>
    ⋂ t : Ici (N : ℝ), F t ⁻¹' closedBall p (r j)
  refine ⟨C, fun j N => isClosed_iInter fun t => isClosed_closedBall.preimage (hc t), ?_, ?_⟩
  · intro j N M hNM x hx
    apply mem_iInter.mpr
    intro t
    have hN : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
    exact mem_iInter.mp hx ⟨t, hN.trans t.property⟩
  · ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    rw [Metric.tendsto_atTop]
    constructor
    · intro hx j
      obtain ⟨T, hT⟩ := hx (r j) (hr j)
      obtain ⟨N, hN⟩ := exists_nat_gt T
      refine ⟨N, mem_iInter.mpr ?_⟩
      intro t
      exact mem_closedBall.mpr (hT t (hN.le.trans t.property)).le
    · intro hx ε hε
      obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
      have hd : 1 / ε < (j : ℝ) + 1 := by linarith
      have hR : r j < ε := by
        dsimp [r]
        apply (div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mpr
        have h := (div_lt_iff₀ hε).mp hd
        linarith
      obtain ⟨N, hN⟩ := hx j
      refine ⟨N, fun t ht => ?_⟩
      have hmem : F t x ∈ closedBall p (r j) := mem_iInter.mp hN ⟨t, ht⟩
      exact (mem_closedBall.mp hmem).trans_lt hR

end OMA.S_mo_429053

theorem OMA.solution : type_of% @OMA.S_mo_429053.main := by
  open OMA.S_mo_429053 in
  exact ⟨existenceProof, gradientProof, hessianProof, analyticProof, criticalProof,
    stableProof, dimProof, generalProof, uniquenessProof⟩
