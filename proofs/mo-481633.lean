import OMAStatements.S_mo_481633

open OMA.S_mo_481633
open MeasureTheory Filter Topology

namespace OMA.P_mo_481633

/-! ### Section 1: Fixed smooth 2D angular function `G2` -/

noncomputable def angBump (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 16 * t ^ 2)

noncomputable def B0 (t : ℝ) : ℝ :=
  t * angBump t

noncomputable def H0 (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 then B0 (Real.arctan (p.2 / p.1)) else 0

noncomputable def eta (s : ℝ) : ℝ :=
  Real.smoothTransition (4 * s - 1)

noncomputable def G2 (p : ℝ × ℝ) : ℝ :=
  eta (p.1 ^ 2 + p.2 ^ 2) * H0 p

lemma angBump_eq_one {t : ℝ} (ht : |t| ≤ 1 / 4) : angBump t = 1 := by
  unfold angBump
  apply Real.smoothTransition.one_of_one_le
  have h1 : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg t]
  linarith

lemma angBump_eq_zero {t : ℝ} (ht : 1 / 2 ≤ |t|) : angBump t = 0 := by
  unfold angBump
  apply Real.smoothTransition.zero_of_nonpos
  have h1 : (1 / 2 : ℝ) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t]
  linarith

lemma contDiff_B0 : ContDiff ℝ (⊤ : ℕ∞) B0 := by
  unfold B0 angBump
  fun_prop

lemma contDiff_eta : ContDiff ℝ (⊤ : ℕ∞) eta := by
  unfold eta
  fun_prop

lemma half_lt_arctan_one : (1 / 2 : ℝ) < Real.arctan 1 := by
  rw [Real.arctan_one]
  linarith [Real.pi_gt_three]

lemma abs_arctan (t : ℝ) : |Real.arctan t| = Real.arctan |t| := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr h)]
  · have hle : Real.arctan t ≤ 0 := by have := Real.arctan_mono h; rwa [Real.arctan_zero] at this
    rw [abs_of_nonpos h, Real.arctan_neg, abs_of_nonpos hle]

lemma arctan_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · have := exists_hasDerivAt_eq_slope (fun x => Real.arctan x - x)
      (fun x => 1 / (1 + x ^ 2) - 1) hpos
      (fun x _ => ((Real.continuous_arctan.sub continuous_id).continuousAt).continuousWithinAt)
      (fun x _ => (Real.hasDerivAt_arctan x).sub (hasDerivAt_id x))
    obtain ⟨ξ, _, hξ⟩ := this
    have hle : 1 / (1 + ξ ^ 2) - 1 ≤ 0 := by
      have h1 : 1 ≤ 1 + ξ ^ 2 := by nlinarith [sq_nonneg ξ]
      have h2 : 1 / (1 + ξ ^ 2) ≤ 1 := div_le_one_of_le₀ h1 (by linarith)
      linarith
    rw [hξ, Real.arctan_zero, sub_zero, sub_zero, sub_zero, div_le_iff₀ hpos] at hle
    linarith

lemma H0_eq_zero_of_le_abs {p : ℝ × ℝ} (hp : p.1 ≤ |p.2|) : H0 p = 0 := by
  unfold H0
  split_ifs with hpos
  · unfold B0
    have hge : 1 ≤ |p.2 / p.1| := by
      rw [abs_div, abs_of_pos hpos, one_le_div hpos]
      exact hp
    have harc : (1 / 2 : ℝ) ≤ |Real.arctan (p.2 / p.1)| := by
      rw [abs_arctan]
      exact le_trans half_lt_arctan_one.le (Real.arctan_mono hge)
    rw [angBump_eq_zero harc, mul_zero]
  · rfl

lemma contDiffAt_G2 (p : ℝ × ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) G2 p := by
  by_cases hs : p.1 ^ 2 + p.2 ^ 2 < 1 / 4
  · have hU : {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1 / 4} ∈ 𝓝 p :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hs
    have heq : G2 =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [hU] with q hq
      unfold G2 eta
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · push Not at hs
    by_cases h1 : 0 < p.1
    · have hU : {q : ℝ × ℝ | 0 < q.1} ∈ 𝓝 p :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds h1
      have heq : G2 =ᶠ[𝓝 p] fun q => eta (q.1 ^ 2 + q.2 ^ 2) * B0 (Real.arctan (q.2 / q.1)) := by
        filter_upwards [hU] with q hq
        simp only [G2, H0, if_pos hq]
      refine ContDiffAt.congr_of_eventuallyEq ?_ heq
      have hdiv : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => q.2 / q.1) p :=
        contDiffAt_snd.div contDiffAt_fst h1.ne'
      have harc : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Real.arctan (q.2 / q.1)) p :=
        (Real.contDiff_arctan.contDiffAt).comp p hdiv
      have hB : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => B0 (Real.arctan (q.2 / q.1))) p :=
        contDiff_B0.contDiffAt.comp p harc
      have heta : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => eta (q.1 ^ 2 + q.2 ^ 2)) p :=
        contDiff_eta.contDiffAt.comp p ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2))
      exact heta.mul hB
    · push Not at h1
      have hlt : p.1 < |p.2| := by
        by_contra hge
        push Not at hge
        have h2 : p.2 = 0 := by
          have : |p.2| ≤ 0 := le_trans hge h1
          exact abs_nonpos_iff.mp this
        have h1' : p.1 = 0 := le_antisymm h1 (by rw [h2, abs_zero] at hge; exact hge)
        rw [h1', h2] at hs
        norm_num at hs
      have hU : {q : ℝ × ℝ | q.1 < |q.2|} ∈ 𝓝 p :=
        (isOpen_lt continuous_fst (continuous_abs.comp continuous_snd)).mem_nhds hlt
      have heq : G2 =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [hU] with q hq
        unfold G2
        rw [H0_eq_zero_of_le_abs hq.le, mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq heq

lemma contDiff_G2 : ContDiff ℝ (⊤ : ℕ∞) G2 :=
  contDiff_iff_contDiffAt.mpr contDiffAt_G2

lemma G2_homog_on_large {p : ℝ × ℝ} (hs : 3 / 4 ≤ p.1 ^ 2 + p.2 ^ 2) :
    ∀ᶠ t in 𝓝 (1 : ℝ), G2 (t • p) = G2 p := by
  have hU : {t : ℝ | 1 / 2 < t ∧ 1 / 2 < t ^ 2 * (p.1 ^ 2 + p.2 ^ 2)} ∈ 𝓝 (1 : ℝ) := by
    apply IsOpen.mem_nhds
    · exact (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const ((continuous_pow 2).mul continuous_const))
    · constructor <;> linarith
  filter_upwards [hU] with t ⟨htpos, hts⟩
  have ht0 : 0 < t := by linarith
  have h1 : (t • p).1 ^ 2 + (t • p).2 ^ 2 = t ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  unfold G2 eta
  rw [h1, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), one_mul, one_mul]
  unfold H0
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hiff : 0 < t * p.1 ↔ 0 < p.1 := mul_pos_iff_of_pos_left ht0
  simp only [hiff]
  split_ifs
  · rw [mul_div_mul_left _ _ ht0.ne']
  · rfl

lemma fderiv_G2_apply_self_eq_zero {p : ℝ × ℝ} (hs : 3 / 4 ≤ p.1 ^ 2 + p.2 ^ 2) :
    fderiv ℝ G2 p p = 0 := by
  have hcomp : HasDerivAt (fun t : ℝ => G2 (t • p)) (fderiv ℝ G2 ((1 : ℝ) • p) p) 1 := by
    have hf : HasFDerivAt G2 (fderiv ℝ G2 ((1 : ℝ) • p)) ((1 : ℝ) • p) :=
      (contDiff_G2.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hsm : HasDerivAt (fun t : ℝ => t • p) p 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
    exact hf.comp_hasDerivAt 1 hsm
  have hconst : HasDerivAt (fun t : ℝ => G2 (t • p)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (G2 p)).congr_of_eventuallyEq (G2_homog_on_large hs)
  have heq := hcomp.unique hconst
  simpa using heq

lemma G2_compact_bounds :
    ∃ M : ℝ, 0 < M ∧
      (∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 →
        ‖fderiv ℝ G2 p‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 G2 p‖ ≤ M) := by
  let K : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hcont1 : Continuous (fun p : ℝ × ℝ => ‖fderiv ℝ G2 p‖) :=
    (contDiff_G2.continuous_fderiv (by simp)).norm
  have hcont2 : Continuous (fun p : ℝ × ℝ => ‖iteratedFDeriv ℝ 2 G2 p‖) :=
    (contDiff_G2.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hcont1.continuousOn
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn hcont2.continuousOn
  refine ⟨max (max M1 M2) 1, by positivity, fun p hp => ?_⟩
  have hpK : p ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have h1 : |p.1| ≤ 1 := by nlinarith [sq_abs p.1, sq_nonneg p.2]
    have h2 : |p.2| ≤ 1 := by nlinarith [sq_abs p.2, sq_nonneg p.1]
    exact max_le h1 h2
  have hb1 : ‖fderiv ℝ G2 p‖ ≤ M1 := by simpa using hM1 p hpK
  have hb2 : ‖iteratedFDeriv ℝ 2 G2 p‖ ≤ M2 := by simpa using hM2 p hpK
  exact ⟨le_trans hb1 (le_trans (le_max_left _ _) (le_max_left _ _)),
         le_trans hb2 (le_trans (le_max_right _ _) (le_max_left _ _))⟩

lemma G2_eq_arctan_on_sector {p : ℝ × ℝ}
    (hs : 1 / 2 < p.1 ^ 2 + p.2 ^ 2) (hp1 : 0 < p.1) (hp2 : |p.2| < p.1 / 4) :
    G2 =ᶠ[𝓝 p] fun q => Real.arctan (q.2 / q.1) := by
  have hU : {q : ℝ × ℝ | 1 / 2 < q.1 ^ 2 + q.2 ^ 2 ∧ 0 < q.1 ∧ |q.2| < q.1 / 4} ∈ 𝓝 p := by
    apply IsOpen.mem_nhds
    · exact (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt (continuous_abs.comp continuous_snd) (continuous_fst.div_const 4)))
    · exact ⟨hs, hp1, hp2⟩
  filter_upwards [hU] with q ⟨hqs, hq1, hq2⟩
  unfold G2 eta H0 B0
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul, if_pos hq1]
  have hdiv : |q.2 / q.1| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hq1, div_le_iff₀ hq1]
    linarith
  have harc : |Real.arctan (q.2 / q.1)| ≤ 1 / 4 := by
    rw [abs_arctan]
    exact le_trans (arctan_le_self_of_nonneg (abs_nonneg _)) hdiv
  rw [angBump_eq_one harc, mul_one]

lemma fderiv_G2_on_sector {p : ℝ × ℝ}
    (hs : 1 / 2 < p.1 ^ 2 + p.2 ^ 2) (hp1 : 0 < p.1) (hp2 : |p.2| < p.1 / 4) (w : ℝ × ℝ) :
    fderiv ℝ G2 p w = (-p.2 * w.1 + p.1 * w.2) / (p.1 ^ 2 + p.2 ^ 2) := by
  have heq := G2_eq_arctan_on_sector hs hp1 hp2
  have hinv := (hasDerivAt_inv hp1.ne').comp_hasFDerivAt p
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have hmul := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).mul hinv
  have hdiv := hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q : ℝ × ℝ => div_eq_mul_inv q.2 q.1)
  have harc := (Real.hasDerivAt_arctan (p.2 / p.1)).comp_hasFDerivAt p hdiv
  have hG : HasFDerivAt G2 _ p := harc.congr_of_eventuallyEq heq
  rw [hG.fderiv]
  simp [smul_eq_mul]
  have hne : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by linarith
  have hp1ne : p.1 ≠ 0 := hp1.ne'
  field_simp [hne, hp1ne]

/-! ### Section 2: Asymptotics as `r → 0⁺` -/

noncomputable def s0 (r : ℝ) : ℝ := (Real.cos (r / 3)) ^ 2

noncomputable def k0 (r : ℝ) : ℝ := r * (Real.cos r / Real.sin r) / s0 r

noncomputable def cParam (r : ℝ) : ℝ :=
  r * Real.sqrt (s0 r - (Real.cos r) ^ 2) / Real.sin r

noncomputable def psiC (c r : ℝ) : ℝ :=
  (Real.cos r) ^ 2 + c ^ 2 * (Real.sin r) ^ 2 / r ^ 2

noncomputable def psiCDeriv (c r : ℝ) : ℝ :=
  -2 * Real.cos r * Real.sin r + 2 * c ^ 2 * Real.sin r * (r * Real.cos r - Real.sin r) / r ^ 3

lemma hasDerivAt_psiC (c : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (psiC c) (psiCDeriv c r) r := by
  have h1 := (Real.hasDerivAt_cos r).pow 2
  have h2 := (Real.hasDerivAt_sin r).pow 2
  have h3 := hasDerivAt_pow 2 r
  have h4 := (h2.const_mul (c ^ 2)).div h3 (pow_ne_zero 2 hr)
  have h5 : HasDerivAt (psiC c) _ r := h1.add h4
  exact h5.congr_deriv (by unfold psiCDeriv; simp only [Pi.pow_apply]; field_simp [hr]; ring)

lemma sin_sub_self_div_cube_tendsto :
    Tendsto (fun r : ℝ => (Real.sin r - r) / r ^ 3) (𝓝[>] 0) (𝓝 (-1 / 6)) := by
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |(Real.sin r - r) / r ^ 3 - (-1 / 6)| ≤ r ^ 2 / 100 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r ⟨hr0, hr1⟩
    have h := Real.sin_bound (show |r| ≤ 1 by rw [abs_of_pos hr0]; exact hr1.le)
    rw [abs_of_pos hr0] at h
    have hr3 : 0 < r ^ 3 := pow_pos hr0 3
    have heq : (Real.sin r - r) / r ^ 3 - (-1 / 6) = (Real.sin r - (r - r ^ 3 / 6)) / r ^ 3 := by
      field_simp [hr3.ne']
      ring
    rw [heq, abs_div, abs_of_pos hr3, div_le_iff₀ hr3]
    calc |Real.sin r - (r - r ^ 3 / 6)| ≤ r ^ 5 / 100 := h
      _ = r ^ 2 / 100 * r ^ 3 := by ring
  have h0 : Tendsto (fun r : ℝ => r ^ 2 / 100) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => r ^ 2 / 100) (𝓝 0) (𝓝 (0 ^ 2 / 100)) :=
      ((continuous_pow 2).div_const 100).continuousAt.tendsto
    simpa using this.mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun r : ℝ => (Real.sin r - r) / r ^ 3 - (-1 / 6)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' hbound h0
  have hadd := hsq.add_const (-1 / 6)
  rw [zero_add] at hadd
  exact hadd.congr (fun r => by ring)

lemma cos_sub_one_div_sq_tendsto :
    Tendsto (fun r : ℝ => (Real.cos r - 1) / r ^ 2) (𝓝[>] 0) (𝓝 (-1 / 2)) := by
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |(Real.cos r - 1) / r ^ 2 - (-1 / 2)| ≤ r ^ 2 * (5 / 96) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r ⟨hr0, hr1⟩
    have h := Real.cos_bound (show |r| ≤ 1 by rw [abs_of_pos hr0]; exact hr1.le)
    rw [abs_of_pos hr0] at h
    have hr2 : 0 < r ^ 2 := pow_pos hr0 2
    have heq : (Real.cos r - 1) / r ^ 2 - (-1 / 2) = (Real.cos r - (1 - r ^ 2 / 2)) / r ^ 2 := by
      field_simp [hr2.ne']
      ring
    rw [heq, abs_div, abs_of_pos hr2, div_le_iff₀ hr2]
    calc |Real.cos r - (1 - r ^ 2 / 2)| ≤ r ^ 4 * (5 / 96) := h
      _ = r ^ 2 * (5 / 96) * r ^ 2 := by ring
  have h0 : Tendsto (fun r : ℝ => r ^ 2 * (5 / 96)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => r ^ 2 * (5 / 96)) (𝓝 0) (𝓝 (0 ^ 2 * (5 / 96))) :=
      ((continuous_pow 2).mul_const (5 / 96)).continuousAt.tendsto
    simpa using this.mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun r : ℝ => (Real.cos r - 1) / r ^ 2 - (-1 / 2)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' hbound h0
  have hadd := hsq.add_const (-1 / 2)
  rw [zero_add] at hadd
  exact hadd.congr (fun r => by ring)

lemma sin_div_self_tendsto :
    Tendsto (fun r : ℝ => Real.sin r / r) (𝓝[>] 0) (𝓝 1) := by
  have h := Real.hasDerivAt_sin 0
  rw [hasDerivAt_iff_tendsto_slope_zero, Real.cos_zero] at h
  have h1 := h.mono_left (nhdsWithin_mono 0 (fun x (hx : 0 < x) => hx.ne'))
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [Real.sin_zero, div_eq_inv_mul]

lemma one_sub_r_cot_div_sq_tendsto :
    Tendsto (fun r : ℝ => (1 - r * (Real.cos r / Real.sin r)) / r ^ 2) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have h1 := sin_sub_self_div_cube_tendsto
  have h2 := cos_sub_one_div_sq_tendsto
  have h3 := sin_div_self_tendsto
  have hcomb : Tendsto (fun r : ℝ => ((Real.sin r - r) / r ^ 3 - (Real.cos r - 1) / r ^ 2) / (Real.sin r / r))
      (𝓝[>] 0) (𝓝 (((-1 / 6) - (-1 / 2)) / 1)) :=
    (h1.sub h2).div h3 one_ne_zero
  rw [show (((-1 / 6 : ℝ) - (-1 / 2)) / 1) = 1 / 3 by norm_num] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r ⟨hr0, hr1⟩
  have hsin : Real.sin r ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_gt_three])).ne'
  field_simp [hr0.ne', hsin]
  ring

lemma one_sub_s0_div_sq_tendsto :
    Tendsto (fun r : ℝ => (1 - s0 r) / r ^ 2) (𝓝[>] 0) (𝓝 (1 / 9)) := by
  have hdiv3 : Tendsto (fun r : ℝ => r / 3) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun r : ℝ => r / 3) (𝓝 0) (𝓝 (0 / 3)) :=
        (continuous_id.div_const 3).continuousAt.tendsto
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_pos (Set.mem_Ioi.mp hr) (by norm_num)
  have hsin3 := sin_div_self_tendsto.comp hdiv3
  have hsq : Tendsto (fun r : ℝ => (Real.sin (r / 3) / (r / 3)) ^ 2 / 9) (𝓝[>] 0) (𝓝 (1 ^ 2 / 9)) :=
    (hsin3.pow 2).div_const 9
  rw [show (1 : ℝ) ^ 2 / 9 = 1 / 9 by norm_num] at hsq
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : (0 : ℝ) < r := Set.mem_Ioi.mp hr
  unfold s0
  have hcs : 1 - (Real.cos (r / 3)) ^ 2 = (Real.sin (r / 3)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (r / 3)]
  rw [hcs]
  field_simp [hr0.ne']
  ring

lemma s0_tendsto : Tendsto s0 (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto s0 (𝓝 0) (𝓝 ((Real.cos (0 / 3)) ^ 2)) :=
    ((Real.continuous_cos.comp (continuous_id.div_const 3)).pow 2).continuousAt.tendsto
  simpa using h.mono_left nhdsWithin_le_nhds

lemma k0_tendsto : Tendsto k0 (𝓝[>] 0) (𝓝 1) := by
  have hcos : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_cos.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hrcot : Tendsto (fun r => r * (Real.cos r / Real.sin r)) (𝓝[>] 0) (𝓝 1) := by
    have h := hcos.div sin_div_self_tendsto one_ne_zero
    simp only [div_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (0 : ℝ) < r := Set.mem_Ioi.mp hr
    simp only [Pi.div_apply]
    field_simp [hr0.ne']
  have h := hrcot.div s0_tendsto one_ne_zero
  rw [div_one] at h
  exact h.congr (fun r => rfl)

lemma one_sub_k0_div_sq_tendsto :
    Tendsto (fun r : ℝ => (1 - k0 r) / r ^ 2) (𝓝[>] 0) (𝓝 (2 / 9)) := by
  have h := (one_sub_r_cot_div_sq_tendsto.sub one_sub_s0_div_sq_tendsto).div s0_tendsto one_ne_zero
  rw [show ((1 / 3 : ℝ) - 1 / 9) / 1 = 2 / 9 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r ⟨hr0, hr1⟩
  have hs0 : s0 r ≠ 0 := by
    unfold s0
    have hlt : r / 3 < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hgt : -(Real.pi / 2) < r / 3 := by linarith [Real.pi_gt_three]
    exact pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo ⟨hgt, hlt⟩).ne'
  unfold k0
  simp only [Pi.div_apply]
  field_simp [hr0.ne', hs0]
  ring

lemma cParam_tendsto : Tendsto cParam (𝓝[>] 0) (𝓝 0) := by
  have hdiff : Tendsto (fun r : ℝ => s0 r - (Real.cos r) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hcos : Tendsto (fun r : ℝ => (Real.cos r) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun r : ℝ => (Real.cos r) ^ 2) (𝓝 0) (𝓝 ((Real.cos 0) ^ 2)) :=
        (Real.continuous_cos.pow 2).continuousAt.tendsto
      simpa using this.mono_left nhdsWithin_le_nhds
    simpa using s0_tendsto.sub hcos
  have hsqrt : Tendsto (fun r : ℝ => Real.sqrt (s0 r - (Real.cos r) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hdiff
    simp only [Real.sqrt_zero] at h
    exact h
  have h := hsqrt.div sin_div_self_tendsto one_ne_zero
  simp only [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : (0 : ℝ) < r := Set.mem_Ioi.mp hr
  unfold cParam
  simp only [Pi.div_apply]
  field_simp [hr0.ne']

lemma psiCDeriv_div_r_tendsto :
    Tendsto (fun r : ℝ => psiCDeriv (cParam r) r / r) (𝓝[>] 0) (𝓝 (-2)) := by
  have h1 : Tendsto (fun r : ℝ => -2 * Real.cos r * (Real.sin r / r)) (𝓝[>] 0) (𝓝 (-2)) := by
    have hcos : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
      simpa using (Real.continuous_cos.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have h := ((tendsto_const_nhds (x := (-2 : ℝ))).mul hcos).mul sin_div_self_tendsto
    simpa using h
  have hrcos : Tendsto (fun r : ℝ => (r * Real.cos r - Real.sin r) / r ^ 3) (𝓝[>] 0) (𝓝 (-1 / 3)) := by
    have h := cos_sub_one_div_sq_tendsto.sub sin_sub_self_div_cube_tendsto
    rw [show (-1 / 2 : ℝ) - (-1 / 6) = -1 / 3 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (0 : ℝ) < r := Set.mem_Ioi.mp hr
    field_simp [hr0.ne']
    ring
  have h2 : Tendsto (fun r : ℝ => 2 * (cParam r) ^ 2 * (Real.sin r / r) * ((r * Real.cos r - Real.sin r) / r ^ 3))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (2 : ℝ))).mul (cParam_tendsto.pow 2)).mul sin_div_self_tendsto).mul hrcos
    simpa using h
  have htot := h1.add h2
  simp only [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : (0 : ℝ) < r := Set.mem_Ioi.mp hr
  unfold psiCDeriv
  field_simp [hr0.ne']

lemma rcot_deriv_div_r_tendsto :
    Tendsto (fun r : ℝ => (Real.cos r / Real.sin r - r / (Real.sin r) ^ 2) / r) (𝓝[>] 0) (𝓝 (-2 / 3)) := by
  have hnum : Tendsto (fun r : ℝ => (Real.cos r * Real.sin r - r) / r ^ 3) (𝓝[>] 0) (𝓝 (-2 / 3)) := by
    have h2 : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun r : ℝ => 2 * r) (𝓝 0) (𝓝 (2 * 0)) :=
          (continuous_const.mul continuous_id).continuousAt.tendsto
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hr0 : (0 : ℝ) < r := Set.mem_Ioi.mp hr
        show (0 : ℝ) < 2 * r
        linarith
    have hs2 := (sin_sub_self_div_cube_tendsto.comp h2).const_mul 4
    rw [show (4 : ℝ) * (-1 / 6) = -2 / 3 by norm_num] at hs2
    refine hs2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (0 : ℝ) < r := Set.mem_Ioi.mp hr
    have hsin2 : Real.sin (2 * r) = 2 * Real.sin r * Real.cos r := Real.sin_two_mul r
    simp only [Function.comp_apply]
    rw [hsin2]
    field_simp [hr0.ne']
    ring
  have h := hnum.div (sin_div_self_tendsto.pow 2) (by norm_num)
  simp only [one_pow, div_one] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r ⟨hr0, hr1⟩
  have hsin : Real.sin r ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_gt_three])).ne'
  simp only [Pi.div_apply, Pi.pow_apply]
  field_simp [hr0.ne', hsin]

lemma exists_good_r0 (M : ℝ) (hM : 0 < M) :
    ∃ r0 : ℝ, 0 < r0 ∧ r0 < 1 / 2 ∧
      3 / 4 < s0 r0 ∧ s0 r0 < 1 ∧
      1 / 2 < k0 r0 ∧ k0 r0 < 1 ∧
      (Real.cos r0) ^ 2 < s0 r0 ∧
      0 < cParam r0 ∧ cParam r0 * M < 1 / 8 ∧
      psiCDeriv (cParam r0) r0 < 0 ∧
      let q' := ((Real.cos r0 / Real.sin r0 - r0 / (Real.sin r0) ^ 2) / psiCDeriv (cParam r0) r0 - k0 r0) / (2 * s0 r0)
      q' < -1 / 6 ∧ -2 < 4 * s0 r0 * q' ∧
      1 < (9 / 10 : ℝ) * ((1 - r0 * (Real.cos r0 / Real.sin r0)) / (1 - s0 r0)) + k0 r0 + 4 * s0 r0 * q' := by
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < 1 / 2 :=
    Ioo_mem_nhdsGT (by norm_num)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 3 / 4 < s0 r :=
    s0_tendsto.eventually (Ioi_mem_nhds (by norm_num))
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 / 2 < k0 r :=
    k0_tendsto.eventually (Ioi_mem_nhds (by norm_num))
  have h4 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < (1 - k0 r) / r ^ 2 :=
    one_sub_k0_div_sq_tendsto.eventually (Ioi_mem_nhds (by norm_num))
  have h5 : ∀ᶠ r in 𝓝[>] (0 : ℝ), cParam r < 1 / (8 * M) :=
    cParam_tendsto.eventually (Iio_mem_nhds (by positivity))
  have h6 : ∀ᶠ r in 𝓝[>] (0 : ℝ), psiCDeriv (cParam r) r / r < -1 :=
    psiCDeriv_div_r_tendsto.eventually (Iio_mem_nhds (by norm_num))
  have hq'_tend : Tendsto (fun r =>
      ((Real.cos r / Real.sin r - r / (Real.sin r) ^ 2) / psiCDeriv (cParam r) r - k0 r) / (2 * s0 r))
      (𝓝[>] 0) (𝓝 (-1 / 3)) := by
    have hratio : Tendsto (fun r => (Real.cos r / Real.sin r - r / (Real.sin r) ^ 2) / psiCDeriv (cParam r) r)
        (𝓝[>] 0) (𝓝 (1 / 3)) := by
      have h := rcot_deriv_div_r_tendsto.div psiCDeriv_div_r_tendsto (by norm_num)
      rw [show (-2 / 3 : ℝ) / (-2) = 1 / 3 by norm_num] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : (0 : ℝ) < r := Set.mem_Ioi.mp hr
      simp only [Pi.div_apply]
      field_simp [hr0.ne']
    have h := (hratio.sub k0_tendsto).div (s0_tendsto.const_mul 2) (by norm_num)
    rw [show ((1 / 3 : ℝ) - 1) / (2 * 1) = -1 / 3 by norm_num] at h
    exact h
  have h7 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      let q' := ((Real.cos r / Real.sin r - r / (Real.sin r) ^ 2) / psiCDeriv (cParam r) r - k0 r) / (2 * s0 r)
      q' < -1 / 6 :=
    hq'_tend.eventually (Iio_mem_nhds (by norm_num))
  have h8 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      let q' := ((Real.cos r / Real.sin r - r / (Real.sin r) ^ 2) / psiCDeriv (cParam r) r - k0 r) / (2 * s0 r);
      -2 < 4 * s0 r * q' := by
    have ht : Tendsto (fun r => 4 * s0 r *
        (((Real.cos r / Real.sin r - r / (Real.sin r) ^ 2) / psiCDeriv (cParam r) r - k0 r) / (2 * s0 r)))
        (𝓝[>] 0) (𝓝 (-4 / 3)) := by
      have h := (s0_tendsto.const_mul 4).mul hq'_tend
      rw [show (4 : ℝ) * 1 * (-1 / 3) = -4 / 3 by norm_num] at h
      exact h
    exact ht.eventually (Ioi_mem_nhds (by norm_num))
  have h9 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      let q' := ((Real.cos r / Real.sin r - r / (Real.sin r) ^ 2) / psiCDeriv (cParam r) r - k0 r) / (2 * s0 r)
      1 < (9 / 10 : ℝ) * ((1 - r * (Real.cos r / Real.sin r)) / (1 - s0 r)) + k0 r + 4 * s0 r * q' := by
    have hrat : Tendsto (fun r => (1 - r * (Real.cos r / Real.sin r)) / (1 - s0 r)) (𝓝[>] 0) (𝓝 3) := by
      have h := one_sub_r_cot_div_sq_tendsto.div one_sub_s0_div_sq_tendsto (by norm_num)
      rw [show (1 / 3 : ℝ) / (1 / 9) = 3 by norm_num] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : (0 : ℝ) < r := Set.mem_Ioi.mp hr
      simp only [Pi.div_apply]
      field_simp [hr0.ne']
    have ht : Tendsto (fun r => (9 / 10 : ℝ) * ((1 - r * (Real.cos r / Real.sin r)) / (1 - s0 r)) + k0 r +
        4 * s0 r * (((Real.cos r / Real.sin r - r / (Real.sin r) ^ 2) / psiCDeriv (cParam r) r - k0 r) / (2 * s0 r)))
        (𝓝[>] 0) (𝓝 (9 / 10 * 3 + 1 + 4 * 1 * (-1 / 3))) :=
      ((hrat.const_mul (9 / 10)).add k0_tendsto).add ((s0_tendsto.const_mul 4).mul hq'_tend)
    exact ht.eventually (Ioi_mem_nhds (by norm_num))
  have hall := ((((((((h1.and h2).and h3).and h4).and h5).and h6).and h7).and h8).and h9)
  obtain ⟨r0, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr0, hr1⟩, hs0gt⟩, hk0gt⟩, h1k0⟩, hcM⟩, hpsi⟩, hq1⟩, hq2⟩, hq3⟩⟩ := hall.exists
  have hr2 : 0 < r0 ^ 2 := pow_pos hr0 2
  have hk0lt : k0 r0 < 1 := by
    have : 0 < 1 - k0 r0 := by nlinarith [(div_pos_iff_of_pos_right hr2).mp h1k0]
    linarith
  have hs0lt : s0 r0 < 1 := by
    unfold s0
    have hsinpos : 0 < Real.sin (r0 / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
    nlinarith [Real.sin_sq_add_cos_sq (r0 / 3)]
  have hcos_lt : (Real.cos r0) ^ 2 < s0 r0 := by
    unfold s0
    have hlt : Real.cos r0 < Real.cos (r0 / 3) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith, by linarith [Real.pi_gt_three]⟩ (by linarith)
    have hpos : 0 < Real.cos r0 :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    nlinarith
  have hcpos : 0 < cParam r0 := by
    unfold cParam
    have hsin : 0 < Real.sin r0 :=
      Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_gt_three])
    have hsq : 0 < Real.sqrt (s0 r0 - (Real.cos r0) ^ 2) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hcM' : cParam r0 * M < 1 / 8 := by
    have := mul_lt_mul_of_pos_right hcM hM
    rw [div_mul_eq_mul_div, one_mul, mul_comm 8 M, div_mul_eq_div_div, div_self hM.ne'] at this
    exact this
  have hpsi' : psiCDeriv (cParam r0) r0 < 0 := by
    have := mul_lt_mul_of_pos_right hpsi hr0
    rw [div_mul_cancel₀ _ hr0.ne'] at this
    linarith
  exact ⟨r0, hr0, hr1, hs0gt, hs0lt, hk0gt, hk0lt, hcos_lt, hcpos, hcM', hpsi', hq1, hq2, hq3⟩

/-! ### Section 3: Local inverse `R` and radial function `Atilde` -/

lemma contDiff_integral_of_contDiff {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => ∫ t in (0 : ℝ)..s, u t) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, u t) (u s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hu.continuous.intervalIntegrable 0 s)
      (hu.continuous.stronglyMeasurableAtFilter _ _) hu.continuous.continuousAt
  refine contDiff_all_iff_nat.mpr (fun n => ?_) _
  cases n with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt)
  | succ m =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl]
    refine contDiff_succ_iff_deriv.mpr ⟨fun s => (hderiv s).differentiableAt, by simp, ?_⟩
    have heq : deriv (fun x => ∫ t in (0 : ℝ)..x, u t) = u := funext fun s => (hderiv s).deriv
    rw [heq]
    exact hu.of_le (WithTop.coe_le_coe.mpr le_top)

/-! ### Section 4: Projection and calculus helpers on `EuclideanSpace ℝ (Fin d)` -/

noncomputable def proj2 (d : ℕ) (hd : 3 ≤ d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (⟨0, by omega⟩ : Fin d)).prod (EuclideanSpace.proj (⟨1, by omega⟩ : Fin d))

lemma proj2_apply (d : ℕ) (hd : 3 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    proj2 d hd x = (x ⟨0, by omega⟩, x ⟨1, by omega⟩) := rfl

lemma norm_proj2_le (d : ℕ) (hd : 3 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖proj2 d hd x‖ ^ 2 ≤ x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 := by
  rw [proj2_apply, Prod.norm_def]
  rcases max_cases ‖x ⟨0, by omega⟩‖ ‖x ⟨1, by omega⟩‖ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (x ⟨1, by omega⟩)]
  · rw [h, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (x ⟨0, by omega⟩)]

lemma proj2_sq_le_norm_sq (d : ℕ) (hd : 3 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : Fin d => ‖x i‖ ^ 2) hsub (fun i _ _ => by positivity)
  rw [Finset.sum_pair hne] at hle
  simpa [Real.norm_eq_abs, sq_abs] using hle

lemma cauchy_schwarz_sphere (d : ℕ) (hd : 3 ≤ d) {x v : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) (hxv : inner ℝ x v = 0) :
    (x ⟨0, by omega⟩ * v ⟨0, by omega⟩ + x ⟨1, by omega⟩ * v ⟨1, by omega⟩) ^ 2 ≤
      (1 - (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2)) *
        (‖v‖ ^ 2 - (v ⟨0, by omega⟩ ^ 2 + v ⟨1, by omega⟩ ^ 2)) := by
  let S2 : Finset (Fin d) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  let T : Finset (Fin d) := Finset.univ \ S2
  have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hpart : ∀ f : Fin d → ℝ,
      ∑ i : Fin d, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ i ∈ T, f i := by
    intro f
    have h1 := (Finset.sum_sdiff (Finset.subset_univ S2) (f := f)).symm
    rw [Finset.sum_pair hne] at h1
    linarith
  have hinner : ∑ i : Fin d, x i * v i = 0 := by
    have := hxv
    rw [PiLp.inner_apply] at this
    simpa [mul_comm] using this
  have hsum_eq : x ⟨0, by omega⟩ * v ⟨0, by omega⟩ + x ⟨1, by omega⟩ * v ⟨1, by omega⟩ =
      -(∑ i ∈ T, x i * v i) := by
    have := hpart (fun i => x i * v i)
    linarith
  have hx_sum : ∑ i ∈ T, x i ^ 2 = 1 - (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) := by
    have h1 : ∑ i : Fin d, x i ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq x
      rw [hx, one_pow] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have h2 := hpart (fun i => x i ^ 2)
    linarith
  have hv_sum : ∑ i ∈ T, v i ^ 2 = ‖v‖ ^ 2 - (v ⟨0, by omega⟩ ^ 2 + v ⟨1, by omega⟩ ^ 2) := by
    have h1 : ∑ i : Fin d, v i ^ 2 = ‖v‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq v).symm
    have h2 := hpart (fun i => v i ^ 2)
    linarith
  rw [hsum_eq, neg_sq, ← hx_sum, ← hv_sum]
  exact Finset.sum_mul_sq_le_sq_mul_sq T (fun i => x i) (fun i => v i)

lemma eucGrad_comp_proj2_apply (d : ℕ) (hd : 3 ≤ d) {F : ℝ × ℝ → ℝ}
    (hF : Differentiable ℝ F) (x v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (eucGrad d (F ∘ proj2 d hd) x) v = fderiv ℝ F (proj2 d hd x) (proj2 d hd v) := by
  unfold eucGrad
  rw [InnerProductSpace.toDual_symm_apply]
  have hf : HasFDerivAt (F ∘ proj2 d hd) ((fderiv ℝ F (proj2 d hd x)).comp (proj2 d hd)) x :=
    (hF (proj2 d hd x)).hasFDerivAt.comp x (proj2 d hd).hasFDerivAt
  rw [hf.fderiv]
  rfl

lemma iteratedFDeriv_two_comp_proj2 (d : ℕ) (hd : 3 ≤ d) {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x v : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 2 (F ∘ proj2 d hd) x ![v, v] =
      iteratedFDeriv ℝ 2 F (proj2 d hd x) ![proj2 d hd v, proj2 d hd v] := by
  rw [(proj2 d hd).iteratedFDeriv_comp_right hF x (WithTop.coe_le_coe.mpr le_top)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma radial_fderiv (A : ℝ → ℝ) (hA : ContDiff ℝ (⊤ : ℕ∞) A) (p w : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => A (q.1 ^ 2 + q.2 ^ 2)) p w =
      deriv A (p.1 ^ 2 + p.2 ^ 2) * (2 * p.1 * w.1 + 2 * p.2 * w.2) := by
  have hs : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) _ p :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2)
  have hAd : HasDerivAt A (deriv A (p.1 ^ 2 + p.2 ^ 2)) (p.1 ^ 2 + p.2 ^ 2) :=
    (hA.differentiable (by simp) (p.1 ^ 2 + p.2 ^ 2)).hasDerivAt
  have hcomp : HasFDerivAt (fun q : ℝ × ℝ => A (q.1 ^ 2 + q.2 ^ 2)) _ p := hAd.comp_hasFDerivAt p hs
  rw [hcomp.fderiv]
  simp [smul_eq_mul]
  ring

lemma radial_hessian (A : ℝ → ℝ) (hA : ContDiff ℝ (⊤ : ℕ∞) A) (p w : ℝ × ℝ) :
    iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ => A (q.1 ^ 2 + q.2 ^ 2)) p ![w, w] =
      2 * deriv A (p.1 ^ 2 + p.2 ^ 2) * (w.1 ^ 2 + w.2 ^ 2) +
        4 * deriv (deriv A) (p.1 ^ 2 + p.2 ^ 2) * (p.1 * w.1 + p.2 * w.2) ^ 2 := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have h_apply : fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => A (q.1 ^ 2 + q.2 ^ 2))) p w w =
      fderiv ℝ (fun q => fderiv ℝ (fun r : ℝ × ℝ => A (r.1 ^ 2 + r.2 ^ 2)) q w) p w := by
    have hd : DifferentiableAt ℝ (fderiv ℝ (fun q : ℝ × ℝ => A (q.1 ^ 2 + q.2 ^ 2))) p := by
      have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => A (q.1 ^ 2 + q.2 ^ 2)) :=
        hA.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
      exact (hcomp.fderiv_right (m := (1 : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).differentiable
        (by simp) p
    have hcomp2 : HasFDerivAt (fun q => fderiv ℝ (fun r : ℝ × ℝ => A (r.1 ^ 2 + r.2 ^ 2)) q w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => A (q.1 ^ 2 + q.2 ^ 2))) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p hd.hasFDerivAt
    rw [hcomp2.fderiv]
    rfl
  rw [h_apply]
  have hfun2 : (fun q : ℝ × ℝ => fderiv ℝ (fun r : ℝ × ℝ => A (r.1 ^ 2 + r.2 ^ 2)) q w) =
      fun q => deriv A (q.1 ^ 2 + q.2 ^ 2) * (2 * q.1 * w.1 + 2 * q.2 * w.2) :=
    funext fun q => radial_fderiv A hA q w
  rw [hfun2]
  have hA' : ContDiff ℝ (⊤ : ℕ∞) (deriv A) := by
    have := (contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp hA
    exact this.2.2
  have hs : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) _ p :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2)
  have hA'd : HasDerivAt (deriv A) (deriv (deriv A) (p.1 ^ 2 + p.2 ^ 2)) (p.1 ^ 2 + p.2 ^ 2) :=
    (hA'.differentiable (by simp) (p.1 ^ 2 + p.2 ^ 2)).hasDerivAt
  have hD1 := hA'd.comp_hasFDerivAt p hs
  have hD2 : HasFDerivAt (fun q : ℝ × ℝ => 2 * q.1 * w.1 + 2 * q.2 * w.2)
      (w.1 • (2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul 2).mul_const w.1).add
      (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul 2).mul_const w.2)
  have hmul : HasFDerivAt (fun q : ℝ × ℝ => deriv A (q.1 ^ 2 + q.2 ^ 2) * (2 * q.1 * w.1 + 2 * q.2 * w.2)) _ p :=
    hD1.mul hD2
  rw [hmul.fderiv]
  simp [smul_eq_mul]
  ring

/-! ### Section 5: Hausdorff measure lemmas -/

lemma hausdorffMeasure_circle_eq_zero (d : ℕ) (hd : 3 ≤ d) :
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t =>
      WithLp.equiv 2 (Fin d → ℝ) |>.symm fun i =>
        if i = ⟨0, by omega⟩ then Real.cos t else if i = ⟨1, by omega⟩ then Real.sin t else 0
    Measure.hausdorffMeasure (d - 1 : ℝ) (γ '' Set.Icc 0 (2 * Real.pi)) = 0 := by
  intro γ
  have hlip : LipschitzWith 1 γ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro t1 t2
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
    have hsq : ‖γ t1 - γ t2‖ ^ 2 ≤ |t1 - t2| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hsum : ∑ i : Fin d, ‖(γ t1 - γ t2) i‖ ^ 2 =
          (Real.cos t1 - Real.cos t2) ^ 2 + (Real.sin t1 - Real.sin t2) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
        have hzero : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
            ‖(γ t1 - γ t2) i‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hi1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [γ, hi0, hi1]
        rw [hzero, add_zero]
        simp [γ, hne.symm, Real.norm_eq_abs, sq_abs]
      rw [hsum]
      have htrig : (Real.cos t1 - Real.cos t2) ^ 2 + (Real.sin t1 - Real.sin t2) ^ 2 =
          4 * (Real.sin ((t1 - t2) / 2)) ^ 2 := by
        have h1 : Real.cos t1 - Real.cos t2 = -2 * Real.sin ((t1 + t2) / 2) * Real.sin ((t1 - t2) / 2) :=
          Real.cos_sub_cos t1 t2
        have h2 : Real.sin t1 - Real.sin t2 = 2 * Real.sin ((t1 - t2) / 2) * Real.cos ((t1 + t2) / 2) :=
          Real.sin_sub_sin t1 t2
        rw [h1, h2]
        nlinarith [Real.sin_sq_add_cos_sq ((t1 + t2) / 2)]
      rw [htrig]
      have hsin : |Real.sin ((t1 - t2) / 2)| ≤ |(t1 - t2) / 2| := Real.abs_sin_le_abs
      have hsq2 : (Real.sin ((t1 - t2) / 2)) ^ 2 ≤ ((t1 - t2) / 2) ^ 2 := by
        rw [← sq_abs, ← sq_abs ((t1 - t2) / 2)]
        nlinarith [abs_nonneg (Real.sin ((t1 - t2) / 2)), abs_nonneg ((t1 - t2) / 2)]
      rw [sq_abs]
      linarith
    have h0 : 0 ≤ ‖γ t1 - γ t2‖ := norm_nonneg _
    have h1 : 0 ≤ |t1 - t2| := abs_nonneg _
    nlinarith
  have hd0 : (0 : ℝ) ≤ (d - 1 : ℝ) := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1 : (1 : ℝ) < (d - 1 : ℝ) := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hle := hlip.hausdorffMeasure_image_le hd0 (Set.Icc 0 (2 * Real.pi))
  have hIcc_zero : Measure.hausdorffMeasure (d - 1 : ℝ) (Set.Icc (0 : ℝ) (2 * Real.pi)) = 0 := by
    rcases Measure.hausdorffMeasure_zero_or_top hd1 (Set.Icc (0 : ℝ) (2 * Real.pi)) with h0 | htop
    · exact h0
    · exfalso
      rw [MeasureTheory.hausdorffMeasure_real, Real.volume_Icc] at htop
      exact ENNReal.ofReal_ne_top htop
  rw [hIcc_zero, mul_zero] at hle
  exact le_antisymm hle bot_le

lemma hausdorffMeasure_pos_of_proj_ball (d : ℕ) (hd : 3 ≤ d)
    (S : Set (EuclideanSpace ℝ (Fin d)))
    (y0 : Fin (d - 1) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hsub : Metric.ball y0 ε ⊆ (fun x : EuclideanSpace ℝ (Fin d) =>
      fun i : Fin (d - 1) => x ⟨i.val, by omega⟩) '' S) :
    0 < Measure.hausdorffMeasure (d - 1 : ℝ) S := by
  let π : EuclideanSpace ℝ (Fin d) → (Fin (d - 1) → ℝ) :=
    fun x i => x ⟨i.val, by omega⟩
  have hlip : LipschitzWith 1 π := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    exact PiLp.norm_apply_le (x - y) ⟨i.val, by omega⟩
  have hd0 : (0 : ℝ) ≤ (d - 1 : ℝ) := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hle := hlip.hausdorffMeasure_image_le hd0 S
  simp only [NNReal.coe_one, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
  have hpos : 0 < Measure.hausdorffMeasure (d - 1 : ℝ) (Metric.ball y0 ε) := by
    have hcard : ((Fintype.card (Fin (d - 1)) : ℕ) : ℝ) = (d - 1 : ℝ) := by
      simp only [Fintype.card_fin]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hcard, MeasureTheory.hausdorffMeasure_pi_real]
    exact Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hε)
  exact lt_of_lt_of_le (lt_of_lt_of_le hpos (measure_mono hsub)) hle

/-! ### Section 6: Putting it all together -/

lemma convex_comb_gt {t a b c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : c < a) (hb : c < b) :
    c < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · linarith
  · nlinarith

set_option maxHeartbeats 800000 in
lemma main_proof (d : ℕ) (hd : 3 ≤ d) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (S : Set (EuclideanSpace ℝ (Fin d))),
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∀ v : EuclideanSpace ℝ (Fin d), inner ℝ x v = 0 → v ≠ 0 →
          0 < onePlusHessianQuad d f x v) ∧
      S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      0 < Measure.hausdorffMeasure (d - 1 : ℝ) S ∧
      Measure.hausdorffMeasure (d - 1 : ℝ) (transportMap d f '' S) = 0 := by
  obtain ⟨M, hM, hMbound⟩ := G2_compact_bounds
  obtain ⟨r0, hr0, hr0_half, hs0_gt, hs0_lt, hk0_gt, hk0_lt, hcos_lt, hc_pos, hcM, hpsi_neg,
    hq'_lt, hq'_gt, hq'_main⟩ := exists_good_r0 (4 * M) (by positivity)
  set c := cParam r0
  set s0v := s0 r0
  set k0v := k0 r0
  have hpsi_cd : ContDiffAt ℝ (⊤ : ℕ∞) (psiC c) r0 := by
    unfold psiC
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => (Real.cos r) ^ 2) r0 :=
      (Real.contDiff_cos.pow 2).contDiffAt
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => c ^ 2 * (Real.sin r) ^ 2 / r ^ 2) r0 :=
      (contDiffAt_const.mul (Real.contDiff_sin.pow 2).contDiffAt).div
        (contDiffAt_id.pow 2) (pow_ne_zero 2 hr0.ne')
    exact h1.add h2
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (psiCDeriv c r0) hpsi_neg.ne)
  have hpsi_fd : HasFDerivAt (psiC c) (f' : ℝ →L[ℝ] ℝ) r0 := by
    have hfeq : (f' : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (psiCDeriv c r0) := by
      ext x
      simp [f']
    rw [hfeq]
    exact (hasDerivAt_psiC c hr0.ne').hasFDerivAt
  let R : ℝ → ℝ := hpsi_cd.localInverse hpsi_fd (by simp)
  have hpsi_r0 : psiC c r0 = s0v := by
    unfold psiC c cParam s0v
    have hsin : Real.sin r0 ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_gt_three])).ne'
    have hnn : 0 ≤ s0 r0 - (Real.cos r0) ^ 2 := by linarith
    rw [div_pow, mul_pow, Real.sq_sqrt hnn]
    field_simp [hr0.ne', hsin]
    ring
  have hR_s0 : R s0v = r0 := by
    rw [← hpsi_r0]
    exact hpsi_cd.localInverse_apply_image hpsi_fd (by simp)
  have hR_cd : ContDiffAt ℝ (⊤ : ℕ∞) R s0v := by
    rw [← hpsi_r0]
    exact hpsi_cd.to_localInverse hpsi_fd (by simp)
  have hR_right_inv : ∀ᶠ s in 𝓝 s0v, psiC c (R s) = s := by
    have h := (hpsi_cd.hasStrictFDerivAt' hpsi_fd (by simp)).eventually_right_inverse
    rwa [hpsi_r0] at h
  have hR_deriv : HasDerivAt R (1 / psiCDeriv c r0) s0v := by
    have h := (hpsi_cd.hasStrictFDerivAt' hpsi_fd (by simp)).to_localInverse.hasFDerivAt
    rw [hpsi_r0] at h
    rw [hasDerivAt_iff_hasFDerivAt]
    have hfeq : ContinuousLinearMap.toSpanSingleton ℝ (1 / psiCDeriv c r0) = (f'.symm : ℝ →L[ℝ] ℝ) := by
      ext x
      simp [f', ContinuousLinearEquiv.unitsEquivAut, div_eq_inv_mul]
    rw [hfeq]
    exact h
  let q : ℝ → ℝ := fun s => R s * (Real.cos (R s) / Real.sin (R s)) / (2 * s)
  have hq_cd : ContDiffAt ℝ (⊤ : ℕ∞) q s0v := by
    have hsin0 : Real.sin (R s0v) ≠ 0 := by
      rw [hR_s0]
      exact (Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_gt_three])).ne'
    have hcos : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => Real.cos (R s)) s0v :=
      Real.contDiff_cos.contDiffAt.comp s0v hR_cd
    have hsin : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => Real.sin (R s)) s0v :=
      Real.contDiff_sin.contDiffAt.comp s0v hR_cd
    exact (hR_cd.mul (hcos.div hsin hsin0)).div (contDiffAt_const.mul contDiffAt_id) (show 2 * s0v ≠ 0 by linarith only [hs0_gt])
  have hq_s0 : q s0v = k0v / 2 := by
    simp only [q, hR_s0, k0v, k0, s0v]
    ring
  have hq_deriv_val : deriv q s0v =
      ((Real.cos r0 / Real.sin r0 - r0 / (Real.sin r0) ^ 2) / psiCDeriv c r0 - k0v) / (2 * s0v) := by
    have hsin0 : Real.sin r0 ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_gt_three])).ne'
    have hcot : HasDerivAt (fun r => r * (Real.cos r / Real.sin r))
        (Real.cos r0 / Real.sin r0 - r0 / (Real.sin r0) ^ 2) r0 := by
      have h1 : HasDerivAt (fun r => Real.cos r / Real.sin r)
          ((-Real.sin r0 * Real.sin r0 - Real.cos r0 * Real.cos r0) / (Real.sin r0) ^ 2) r0 :=
        (Real.hasDerivAt_cos r0).div (Real.hasDerivAt_sin r0) hsin0
      have h2 := (hasDerivAt_id r0).mul h1
      exact h2.congr_deriv (by
        have hsc : Real.sin r0 ^ 2 = 1 - Real.cos r0 ^ 2 := by
          linarith only [Real.sin_sq_add_cos_sq r0]
        simp only [id_eq]
        field_simp [hsin0]
        rw [hsc]
        ring)
    have hnum : HasDerivAt (fun s => R s * (Real.cos (R s) / Real.sin (R s)))
        ((Real.cos r0 / Real.sin r0 - r0 / (Real.sin r0) ^ 2) * (1 / psiCDeriv c r0)) s0v := by
      have hcot' : HasDerivAt (fun r => r * (Real.cos r / Real.sin r))
          (Real.cos r0 / Real.sin r0 - r0 / (Real.sin r0) ^ 2) (R s0v) := by
        rwa [hR_s0]
      exact hcot'.comp s0v hR_deriv
    have hden : HasDerivAt (fun s => 2 * s) 2 s0v := by
      simpa using (hasDerivAt_id s0v).const_mul 2
    have hq_hd : HasDerivAt q
        (((Real.cos r0 / Real.sin r0 - r0 / (Real.sin r0) ^ 2) * (1 / psiCDeriv c r0) * (2 * s0v) -
          R s0v * (Real.cos (R s0v) / Real.sin (R s0v)) * 2) / (2 * s0v) ^ 2) s0v :=
      hnum.div hden (show 2 * s0v ≠ 0 by linarith only [hs0_gt])
    rw [hq_hd.deriv]
    simp only [hR_s0, k0v, k0, s0v]
    have hs0ne : s0 r0 ≠ 0 := by linarith
    field_simp [hs0ne, hpsi_neg.ne]
  -- Find small δ > 0 so all local properties hold on [s0v - 2*δ, s0v + 2*δ]
  have hev_all : ∀ᶠ s in 𝓝 s0v,
      3 / 4 < s ∧ s < 1 ∧
      ContDiffAt ℝ (⊤ : ℕ∞) q s ∧
      0 < R s ∧ R s < Real.pi / 2 ∧
      psiC c (R s) = s ∧
      deriv q s < 0 ∧
      -2 < 4 * s * deriv q s ∧
      0 < 1 - 2 * s * q s ∧
      0 < 1 - 2 * s * (k0v / 2) ∧
      1 < (9 / 10 : ℝ) * ((1 - 2 * s * q s) / (1 - s)) + 2 * q s + 4 * s * deriv q s ∧
      1 < (9 / 10 : ℝ) * ((1 - 2 * s * (k0v / 2)) / (1 - s)) + 2 * (k0v / 2) + 4 * s * deriv q s ∧
      1 / 2 < (9 / 10 : ℝ) * (1 - 2 * s * q s) + 2 * q s ∧
      1 / 2 < (9 / 10 : ℝ) * (1 - 2 * s * (k0v / 2)) + 2 * (k0v / 2) := by
    have ha : ∀ᶠ s in 𝓝 s0v, 3 / 4 < s ∧ s < 1 :=
      (Ioo_mem_nhds hs0_gt hs0_lt)
    have hc : ∀ᶠ s in 𝓝 s0v, 0 < R s ∧ R s < Real.pi / 2 := by
      have hR_cont : ContinuousAt R s0v := hR_cd.continuousAt
      exact hR_cont.eventually (Ioo_mem_nhds (by rw [hR_s0]; exact hr0)
        (by rw [hR_s0]; linarith [Real.pi_gt_three]))
    have hb : ∀ᶠ s in 𝓝 s0v, ContDiffAt ℝ (⊤ : ℕ∞) q s := by
      let e := hpsi_cd.toOpenPartialHomeomorph (psiC c) hpsi_fd (by simp)
      have he_mem : ∀ᶠ s in 𝓝 s0v, s ∈ e.target :=
        e.open_target.mem_nhds (by rw [← hpsi_r0]; exact hpsi_cd.image_mem_toOpenPartialHomeomorph_target hpsi_fd (by simp))
      have hpsi_neg_ev : ∀ᶠ s in 𝓝 s0v, psiCDeriv c (R s) < 0 := by
        have hct1 : ContinuousAt (psiCDeriv c) r0 := by
          unfold psiCDeriv
          have h1 : ContinuousAt (fun x => -2 * Real.cos x * Real.sin x) r0 := by fun_prop
          have h2 : ContinuousAt (fun x => 2 * c ^ 2 * Real.sin x * (x * Real.cos x - Real.sin x) / x ^ 3) r0 :=
            ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 3 hr0.ne')
          exact h1.add h2
        rw [← hR_s0] at hct1
        exact (hct1.comp hR_cd.continuousAt).eventually (Iio_mem_nhds (by rw [Function.comp_apply, hR_s0]; exact hpsi_neg))
      filter_upwards [ha, hc, he_mem, hpsi_neg_ev] with s ⟨hs1, _⟩ ⟨hRs0, hRs1⟩ hs_tgt hderiv_neg
      have hRs_cd : ContDiffAt ℝ (⊤ : ℕ∞) R s := by
        let fs' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (psiCDeriv c (R s)) hderiv_neg.ne)
        have he_symm_fn : (e.symm : ℝ → ℝ) = R := by
          simp only [e, R, ContDiffAt.localInverse, ContDiffAt.toOpenPartialHomeomorph,
            HasStrictFDerivAt.localInverse_def]
        have hfd : HasFDerivAt e (fs' : ℝ →L[ℝ] ℝ) (e.symm s) := by
          rw [he_symm_fn]
          change HasFDerivAt (psiC c) (fs' : ℝ →L[ℝ] ℝ) (R s)
          have hfeq : (fs' : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (psiCDeriv c (R s)) := by
            ext z; simp [fs']
          rw [hfeq]
          exact (hasDerivAt_psiC c hRs0.ne').hasFDerivAt
        have hcd : ContDiffAt ℝ (⊤ : ℕ∞) e (e.symm s) := by
          rw [he_symm_fn]
          change ContDiffAt ℝ (⊤ : ℕ∞) (psiC c) (R s)
          unfold psiC
          have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => (Real.cos r) ^ 2) (R s) :=
            (Real.contDiff_cos.pow 2).contDiffAt
          have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => c ^ 2 * (Real.sin r) ^ 2 / r ^ 2) (R s) :=
            (contDiffAt_const.mul (Real.contDiff_sin.pow 2).contDiffAt).div
              (contDiffAt_id.pow 2) (pow_ne_zero 2 hRs0.ne')
          exact h1.add h2
        rw [← he_symm_fn]
        exact e.contDiffAt_symm hs_tgt hfd hcd
      have hsin_ne : Real.sin (R s) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hRs0 (by linarith [Real.pi_gt_three])).ne'
      have hcos : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => Real.cos (R t)) s :=
        Real.contDiff_cos.contDiffAt.comp s hRs_cd
      have hsin : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => Real.sin (R t)) s :=
        Real.contDiff_sin.contDiffAt.comp s hRs_cd
      exact (hRs_cd.mul (hcos.div hsin hsin_ne)).div (contDiffAt_const.mul contDiffAt_id) (show 2 * s ≠ 0 by linarith only [hs1])
    have hd_cd : ContinuousAt (deriv q) s0v := by
      have hfd : ContinuousAt (fderiv ℝ q) s0v := hq_cd.continuousAt_fderiv (by simp)
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt).comp hfd
    have hq_cont : ContinuousAt q s0v := hq_cd.continuousAt
    have he : ∀ᶠ s in 𝓝 s0v, deriv q s < 0 :=
      hd_cd.eventually (Iio_mem_nhds (by rw [hq_deriv_val]; linarith))
    have hf : ∀ᶠ s in 𝓝 s0v, -2 < 4 * s * deriv q s := by
      have hct : ContinuousAt (fun s => 4 * s * deriv q s) s0v :=
        (continuousAt_const.mul continuousAt_id).mul hd_cd
      exact hct.eventually (Ioi_mem_nhds (by dsimp only; rw [hq_deriv_val]; exact hq'_gt))
    have h1r0 : 0 < 1 - r0 * (Real.cos r0 / Real.sin r0) := by
      have : r0 * (Real.cos r0 / Real.sin r0) = k0v * s0v := by
        unfold k0v k0 s0v
        field_simp [(by linarith : s0 r0 ≠ 0)]
      nlinarith
    have hg : ∀ᶠ s in 𝓝 s0v, 0 < 1 - 2 * s * q s := by
      have hct : ContinuousAt (fun s => 1 - 2 * s * q s) s0v :=
        continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul hq_cont)
      refine hct.eventually (Ioi_mem_nhds ?_)
      dsimp only
      rw [hq_s0]
      nlinarith only [hs0_lt, hk0_lt, hk0_gt, hs0_gt]
    have hh : ∀ᶠ s in 𝓝 s0v, 0 < 1 - 2 * s * (k0v / 2) := by
      have hct : ContinuousAt (fun s => 1 - 2 * s * (k0v / 2)) s0v := by fun_prop
      exact hct.eventually (Ioi_mem_nhds (by dsimp only; nlinarith only [hs0_lt, hk0_lt, hk0_gt, hs0_gt]))
    have hi : ∀ᶠ s in 𝓝 s0v,
        1 < (9 / 10 : ℝ) * ((1 - 2 * s * q s) / (1 - s)) + 2 * q s + 4 * s * deriv q s := by
      have hct : ContinuousAt (fun s =>
          (9 / 10 : ℝ) * ((1 - 2 * s * q s) / (1 - s)) + 2 * q s + 4 * s * deriv q s) s0v := by
        refine ((continuousAt_const.mul ((continuousAt_const.sub
          ((continuousAt_const.mul continuousAt_id).mul hq_cont)).div
          (continuousAt_const.sub continuousAt_id) (show 1 - s0v ≠ 0 by linarith only [hs0_lt]))).add
          (continuousAt_const.mul hq_cont)).add ((continuousAt_const.mul continuousAt_id).mul hd_cd)
      refine hct.eventually (Ioi_mem_nhds ?_)
      dsimp only
      rw [hq_s0, hq_deriv_val]
      have heq : 2 * s0v * (k0v / 2) = r0 * (Real.cos r0 / Real.sin r0) := by
        unfold k0v k0 s0v
        field_simp [(by linarith : s0 r0 ≠ 0)]
      rw [heq, show 2 * (k0v / 2) = k0v by ring]
      exact hq'_main
    have hj : ∀ᶠ s in 𝓝 s0v,
        1 < (9 / 10 : ℝ) * ((1 - 2 * s * (k0v / 2)) / (1 - s)) + 2 * (k0v / 2) + 4 * s * deriv q s := by
      have hct : ContinuousAt (fun s =>
          (9 / 10 : ℝ) * ((1 - 2 * s * (k0v / 2)) / (1 - s)) + 2 * (k0v / 2) + 4 * s * deriv q s) s0v := by
        refine ((continuousAt_const.mul ((continuousAt_const.sub
          ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)).div
          (continuousAt_const.sub continuousAt_id) (show 1 - s0v ≠ 0 by linarith only [hs0_lt]))).add
          continuousAt_const).add ((continuousAt_const.mul continuousAt_id).mul hd_cd)
      refine hct.eventually (Ioi_mem_nhds ?_)
      dsimp only
      rw [hq_deriv_val]
      have heq : 2 * s0v * (k0v / 2) = r0 * (Real.cos r0 / Real.sin r0) := by
        unfold k0v k0 s0v
        field_simp [(by linarith : s0 r0 ≠ 0)]
      rw [heq, show 2 * (k0v / 2) = k0v by ring]
      exact hq'_main
    have hk : ∀ᶠ s in 𝓝 s0v, 1 / 2 < (9 / 10 : ℝ) * (1 - 2 * s * q s) + 2 * q s := by
      have hct : ContinuousAt (fun s => (9 / 10 : ℝ) * (1 - 2 * s * q s) + 2 * q s) s0v :=
        (continuousAt_const.mul (continuousAt_const.sub
          ((continuousAt_const.mul continuousAt_id).mul hq_cont))).add (continuousAt_const.mul hq_cont)
      refine hct.eventually (Ioi_mem_nhds ?_)
      dsimp only
      rw [hq_s0]
      nlinarith only [hs0_lt, hk0_lt, hk0_gt, hs0_gt]
    have hl : ∀ᶠ s in 𝓝 s0v, 1 / 2 < (9 / 10 : ℝ) * (1 - 2 * s * (k0v / 2)) + 2 * (k0v / 2) := by
      have hct : ContinuousAt (fun s => (9 / 10 : ℝ) * (1 - 2 * s * (k0v / 2)) + 2 * (k0v / 2)) s0v := by
        fun_prop
      exact hct.eventually (Ioi_mem_nhds (by dsimp only; nlinarith only [hs0_lt, hk0_lt, hk0_gt, hs0_gt]))
    filter_upwards [ha, hb, hc, hR_right_inv, he, hf, hg, hh, hi, hj, hk, hl] with s
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨h1.1, h1.2, h2, h3.1, h3.2, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hev_all
  set δ := δ0 / 2
  have hδ_def : δ = δ0 / 2 := rfl
  have hδ_pos : 0 < δ := by positivity
  -- Define smooth cutoff χ_δ and glued u(s)
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (2 - (s - s0v) ^ 2 / δ ^ 2)
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := by
    unfold χ
    fun_prop
  have hχ_one : ∀ s, |s - s0v| ≤ δ → χ s = 1 := by
    intro s hs
    unfold χ
    apply Real.smoothTransition.one_of_one_le
    have h1 : (s - s0v) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs (s - s0v)]
      nlinarith only [hs, hδ_pos, abs_nonneg (s - s0v)]
    have h2 : (s - s0v) ^ 2 / δ ^ 2 ≤ 1 := (div_le_one (pow_pos hδ_pos 2)).mpr h1
    linarith
  have hχ_zero : ∀ s, 3 / 2 * δ ≤ |s - s0v| → χ s = 0 := by
    intro s hs
    unfold χ
    apply Real.smoothTransition.zero_of_nonpos
    have h1 : (3 / 2 * δ) ^ 2 ≤ (s - s0v) ^ 2 := by
      rw [← sq_abs (s - s0v)]
      nlinarith only [hs, hδ_pos, abs_nonneg (s - s0v)]
    have h2 : 2 ≤ (s - s0v) ^ 2 / δ ^ 2 := by
      rw [le_div_iff₀ (pow_pos hδ_pos 2)]
      nlinarith
    linarith
  let u : ℝ → ℝ := fun s => k0v / 2 + χ s * (q s - k0v / 2)
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : |s - s0v| < 7 / 4 * δ
    · have hdist : dist s s0v < δ0 := by
        rw [Real.dist_eq]
        linarith
      have hq_s := (hδ0 hdist).2.2.1
      exact contDiffAt_const.add (hχ_cd.contDiffAt.mul (hq_s.sub contDiffAt_const))
    · push Not at hs
      have hU : {t : ℝ | 3 / 2 * δ < |t - s0v|} ∈ 𝓝 s :=
        (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))).mem_nhds
          (show 3 / 2 * δ < |s - s0v| by linarith only [hs, hδ_pos])
      have heq : u =ᶠ[𝓝 s] fun _ => k0v / 2 := by
        filter_upwards [hU] with t ht
        simp only [u, hχ_zero t ht.le, zero_mul, add_zero]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  let Atilde : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, u t
  have hA_cd : ContDiff ℝ (⊤ : ℕ∞) Atilde := contDiff_integral_of_contDiff hu_cd
  have hA_deriv : ∀ s, deriv Atilde s = u s := fun s =>
    (intervalIntegral.integral_hasDerivAt_right (hu_cd.continuous.intervalIntegrable 0 s)
      (hu_cd.continuous.stronglyMeasurableAtFilter _ _) hu_cd.continuous.continuousAt).deriv
  have hA_deriv2 : ∀ s, deriv (deriv Atilde) s = deriv u s := fun s => by
    rw [funext hA_deriv]
  let F2 : ℝ × ℝ → ℝ := fun p => Atilde (p.1 ^ 2 + p.2 ^ 2) + c * G2 p
  have hF2_cd : ContDiff ℝ (⊤ : ℕ∞) F2 :=
    (hA_cd.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).add (contDiff_const.mul contDiff_G2)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := F2 ∘ proj2 d hd
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := hF2_cd.comp (proj2 d hd).contDiff
  -- Define S
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      |x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 - s0v| < δ ∧
      0 < x ⟨0, by omega⟩ ∧
      |x ⟨1, by omega⟩| < x ⟨0, by omega⟩ / 4}
  refine ⟨f, S, hf_cd, ?_, fun x hx => hx.1, ?_, ?_⟩
  · -- Part 1: Strict convexity 0 < onePlusHessianQuad d f x v
    intro x hx v hxv hv
    rw [Metric.mem_sphere, dist_zero_right] at hx
    set p := proj2 d hd x
    set w := proj2 d hd v
    set s := p.1 ^ 2 + p.2 ^ 2
    have hs_le : s ≤ 1 := by
      have := proj2_sq_le_norm_sq d hd x
      rw [hx, one_pow] at this
      exact this
    have hs_nn : 0 ≤ s := by positivity
    have hv_sq : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
    have hgrad_split : inner ℝ (eucGrad d f x) x =
        2 * s * u s + c * fderiv ℝ G2 p p := by
      rw [eucGrad_comp_proj2_apply d hd (hF2_cd.differentiable (by simp)) x x]
      have hfdA : HasFDerivAt (fun q : ℝ × ℝ => Atilde (q.1 ^ 2 + q.2 ^ 2))
          (fderiv ℝ (fun q : ℝ × ℝ => Atilde (q.1 ^ 2 + q.2 ^ 2)) p) p :=
        ((hA_cd.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).differentiable (by simp) p).hasFDerivAt
      have hfdG : HasFDerivAt (fun q => c * G2 q) (c • fderiv ℝ G2 p) p :=
        ((contDiff_G2.differentiable (by simp) p).hasFDerivAt).const_mul c
      have hfdF2 : HasFDerivAt F2
          (fderiv ℝ (fun q : ℝ × ℝ => Atilde (q.1 ^ 2 + q.2 ^ 2)) p + c • fderiv ℝ G2 p) p :=
        hfdA.add hfdG
      rw [show proj2 d hd x = p from rfl, hfdF2.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [radial_fderiv Atilde hA_cd p p, hA_deriv s]
      ring
    have hhess_split : iteratedFDeriv ℝ 2 f x ![v, v] =
        2 * u s * (w.1 ^ 2 + w.2 ^ 2) + 4 * deriv u s * (p.1 * w.1 + p.2 * w.2) ^ 2 +
          c * iteratedFDeriv ℝ 2 G2 p ![w, w] := by
      rw [iteratedFDeriv_two_comp_proj2 d hd hF2_cd x v]
      change iteratedFDeriv ℝ 2
        ((fun q : ℝ × ℝ => Atilde (q.1 ^ 2 + q.2 ^ 2)) + (fun q : ℝ × ℝ => c * G2 q)) p ![w, w] = _
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Atilde (q.1 ^ 2 + q.2 ^ 2)) :=
        hA_cd.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => c * G2 q) :=
        contDiff_const.mul contDiff_G2
      have h1' : ContDiffAt ℝ (2 : ℕ∞) (fun q : ℝ × ℝ => Atilde (q.1 ^ 2 + q.2 ^ 2)) p :=
        h1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      have h2' : ContDiffAt ℝ (2 : ℕ∞) (fun q : ℝ × ℝ => c * G2 q) p :=
        h2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      rw [iteratedFDeriv_add_apply h1' h2']
      simp only [ContinuousMultilinearMap.add_apply]
      rw [radial_hessian Atilde hA_cd p w, hA_deriv s, hA_deriv2 s]
      have hsm : iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ => c * G2 q) p ![w, w] =
          c * iteratedFDeriv ℝ 2 G2 p ![w, w] := by
        change iteratedFDeriv ℝ 2 (c • G2) p ![w, w] = _
        have hG2 : ContDiffAt ℝ (2 : ℕ∞) G2 p := contDiff_G2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
        rw [iteratedFDeriv_const_smul_apply (i := 2) hG2]
        rfl
      rw [hsm]
    have hQ_eq : onePlusHessianQuad d f x v =
        (1 - 2 * s * u s) * ‖v‖ ^ 2 + 2 * u s * (w.1 ^ 2 + w.2 ^ 2) +
          4 * deriv u s * (p.1 * w.1 + p.2 * w.2) ^ 2 +
          c * (iteratedFDeriv ℝ 2 G2 p ![w, w] - fderiv ℝ G2 p p * ‖v‖ ^ 2) := by
      unfold onePlusHessianQuad
      rw [hgrad_split, hhess_split]
      ring
    rw [hQ_eq]
    have hG_hess : |iteratedFDeriv ℝ 2 G2 p ![w, w]| ≤ M * (w.1 ^ 2 + w.2 ^ 2) := by
      have h1 := (iteratedFDeriv ℝ 2 G2 p).le_opNorm ![w, w]
      have hprod : (∏ i : Fin 2, ‖(![w, w] : Fin 2 → ℝ × ℝ) i‖) = ‖w‖ ^ 2 := by
        simp [Fin.prod_univ_two, sq]
      rw [hprod, Real.norm_eq_abs] at h1
      calc |iteratedFDeriv ℝ 2 G2 p ![w, w]|
          ≤ ‖iteratedFDeriv ℝ 2 G2 p‖ * ‖w‖ ^ 2 := h1
        _ ≤ M * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right (hMbound p hs_le).2 (sq_nonneg _)
        _ ≤ M * (w.1 ^ 2 + w.2 ^ 2) := mul_le_mul_of_nonneg_left (norm_proj2_le d hd v) hM.le
    by_cases hs_small : s < 3 / 4
    · -- Case 1: s < 3/4, so u(s) = k0v/2 and u'(s) = 0
      have hfar : 3 / 2 * δ < |s - s0v| := by
        have h1 : s0v - δ0 ≥ 3 / 4 := by
          by_contra hlt
          push Not at hlt
          have hmem : dist (3 / 4 : ℝ) s0v < δ0 := by
            rw [Real.dist_eq, abs_of_neg (by linarith)]
            linarith
          exact lt_irrefl (3 / 4 : ℝ) (hδ0 hmem).1
        rw [abs_of_neg (by linarith)]
        linarith
      have hu_eq : u =ᶠ[𝓝 s] fun _ => k0v / 2 := by
        have hU : {t : ℝ | 3 / 2 * δ < |t - s0v|} ∈ 𝓝 s :=
          (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))).mem_nhds hfar
        filter_upwards [hU] with t ht
        simp only [u, hχ_zero t ht.le, zero_mul, add_zero]
      have hus : u s = k0v / 2 := hu_eq.self_of_nhds
      have hud : deriv u s = 0 := by
        rw [hu_eq.deriv_eq, deriv_const]
      rw [hus, hud, mul_zero, zero_mul, add_zero]
      have hG_grad : |fderiv ℝ G2 p p| ≤ M := by
        have h1 := (fderiv ℝ G2 p).le_opNorm p
        rw [Real.norm_eq_abs] at h1
        have hpnorm : ‖p‖ ≤ 1 := by
          rw [Prod.norm_def]
          have h1' : |p.1| ≤ 1 := by nlinarith only [hs_le, sq_abs p.1, sq_nonneg p.2]
          have h2' : |p.2| ≤ 1 := by nlinarith only [hs_le, sq_abs p.2, sq_nonneg p.1]
          exact max_le h1' h2'
        calc |fderiv ℝ G2 p p| ≤ ‖fderiv ℝ G2 p‖ * ‖p‖ := h1
          _ ≤ M * 1 := mul_le_mul (hMbound p hs_le).1 hpnorm (norm_nonneg _) hM.le
          _ = M := mul_one M
      have hw_le : w.1 ^ 2 + w.2 ^ 2 ≤ ‖v‖ ^ 2 := proj2_sq_le_norm_sq d hd v
      have hG_tot : |iteratedFDeriv ℝ 2 G2 p ![w, w] - fderiv ℝ G2 p p * ‖v‖ ^ 2| ≤ 2 * M * ‖v‖ ^ 2 := by
        calc |iteratedFDeriv ℝ 2 G2 p ![w, w] - fderiv ℝ G2 p p * ‖v‖ ^ 2|
            ≤ |iteratedFDeriv ℝ 2 G2 p ![w, w]| + |fderiv ℝ G2 p p * ‖v‖ ^ 2| := abs_sub _ _
          _ ≤ M * (w.1 ^ 2 + w.2 ^ 2) + M * ‖v‖ ^ 2 := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
              gcongr
          _ ≤ M * ‖v‖ ^ 2 + M * ‖v‖ ^ 2 := by gcongr
          _ = 2 * M * ‖v‖ ^ 2 := by ring
      have hG_lb : -(2 * M * ‖v‖ ^ 2) ≤ iteratedFDeriv ℝ 2 G2 p ![w, w] - fderiv ℝ G2 p p * ‖v‖ ^ 2 :=
        neg_le_of_abs_le hG_tot
      have hcM2 : c * (2 * M) < 1 / 4 := by
        have : c * (4 * M) < 1 / 8 := hcM
        linarith
      have h1 : (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (1 - 2 * s * (k0v / 2)) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hs_small, hs_nn, hk0_gt, hk0_lt]) hv_sq.le
      have h2 : 0 ≤ 2 * (k0v / 2) * (w.1 ^ 2 + w.2 ^ 2) := by
        nlinarith only [hk0_gt, sq_nonneg w.1, sq_nonneg w.2]
      have h3 : -(c * (2 * M)) * ‖v‖ ^ 2 ≤
          c * (iteratedFDeriv ℝ 2 G2 p ![w, w] - fderiv ℝ G2 p p * ‖v‖ ^ 2) := by
        nlinarith only [hc_pos, hG_lb]
      nlinarith only [h1, h2, h3, hcM2, hv_sq]
    · -- Case 2 & 3: 3/4 ≤ s, so fderiv ℝ G2 p p = 0!
      push Not at hs_small
      rw [fderiv_G2_apply_self_eq_zero hs_small, zero_mul, sub_zero]
      have hcM1 : c * M < 1 / 2 := by
        have : c * (4 * M) < 1 / 8 := hcM
        linarith
      have hG_lb : -(M * (w.1 ^ 2 + w.2 ^ 2)) ≤ iteratedFDeriv ℝ 2 G2 p ![w, w] :=
        neg_le_of_abs_le hG_hess
      by_cases hbump : 3 / 2 * δ < |s - s0v|
      · -- Case 2: outside bump, u(s) = k0v/2 and u'(s) = 0
        have hu_eq : u =ᶠ[𝓝 s] fun _ => k0v / 2 := by
          have hU : {t : ℝ | 3 / 2 * δ < |t - s0v|} ∈ 𝓝 s :=
            (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))).mem_nhds hbump
          filter_upwards [hU] with t ht
          simp only [u, hχ_zero t ht.le, zero_mul, add_zero]
        have hus : u s = k0v / 2 := hu_eq.self_of_nhds
        have hud : deriv u s = 0 := by rw [hu_eq.deriv_eq, deriv_const]
        rw [hus, hud, mul_zero, zero_mul, add_zero]
        have h1 : 0 < (1 - k0v) * ‖v‖ ^ 2 := mul_pos (by linarith) hv_sq
        have h2 : (1 - k0v) * ‖v‖ ^ 2 ≤ (1 - 2 * s * (k0v / 2)) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hs_le, hk0_gt]) hv_sq.le
        have h3 : -(c * M) * (w.1 ^ 2 + w.2 ^ 2) ≤ c * iteratedFDeriv ℝ 2 G2 p ![w, w] := by
          nlinarith only [hc_pos, hG_lb]
        have h4 : 0 ≤ (k0v - c * M) * (w.1 ^ 2 + w.2 ^ 2) := by
          nlinarith only [hk0_gt, hcM1, sq_nonneg w.1, sq_nonneg w.2]
        linarith only [h1, h2, h3, h4]
      · -- Case 3: inside bump, |s - s0v| ≤ 3/2 * δ < δ0
        push Not at hbump
        have hdist : dist s s0v < δ0 := by
          rw [Real.dist_eq]
          linarith
        obtain ⟨_, hs_lt1, hq_cd_s, _, _, _, hq'_neg, _, h1_2sq, h1_2sk,
          hmain_q, hmain_k, hphi_q, hphi_k⟩ := hδ0 hdist
        have hχ_bounds : 0 ≤ χ s ∧ χ s ≤ 1 :=
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        -- u s is a convex combination of k0v/2 and q s
        have hu_conv : u s = (1 - χ s) * (k0v / 2) + χ s * q s := by
          simp only [u]; ring
        -- Prove u'(s) ≥ deriv q s using χ'(s) * (q s - k0v/2) ≥ 0
        have hud_ge : deriv q s ≤ deriv u s := by
          have hχ_hd : HasDerivAt χ
              (deriv Real.smoothTransition (2 - (s - s0v) ^ 2 / δ ^ 2) * (-2 * (s - s0v) / δ ^ 2)) s := by
            have hinner : HasDerivAt (fun t => 2 - (t - s0v) ^ 2 / δ ^ 2) (-2 * (s - s0v) / δ ^ 2) s := by
              have h1 := ((hasDerivAt_id s).sub_const s0v).pow 2
              exact ((h1.div_const (δ ^ 2)).const_sub (2 : ℝ)).congr_deriv (by simp; ring)
            exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp s hinner
          have hq_hd : HasDerivAt (fun t => q t - k0v / 2) (deriv q s) s :=
            (hq_cd_s.differentiableAt (by simp)).hasDerivAt.sub_const _
          have hu_hd : HasDerivAt u
              (deriv Real.smoothTransition (2 - (s - s0v) ^ 2 / δ ^ 2) * (-2 * (s - s0v) / δ ^ 2) * (q s - k0v / 2) +
                χ s * deriv q s) s :=
            (hχ_hd.mul hq_hd).const_add (k0v / 2)
          rw [hu_hd.deriv]
          have hst_nn : 0 ≤ deriv Real.smoothTransition (2 - (s - s0v) ^ 2 / δ ^ 2) :=
            Real.smoothTransition.monotone.deriv_nonneg
          have hprod_nn : 0 ≤ -(s - s0v) * (q s - k0v / 2) := by
            -- By MVT on the interval between s and s0v, since q' < 0 on the whole ball
            rcases lt_trichotomy s s0v with hlt | heq | hgt
            · have hdist' : s0v - s < δ0 := by
                rw [Real.dist_eq, abs_of_neg (by linarith)] at hdist; linarith
              have hdiff : ∀ t ∈ Set.Icc s s0v, DifferentiableAt ℝ q t := fun t ht => by
                have hdt : dist t s0v < δ0 := by
                  rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
                  linarith [ht.1, hdist']
                exact (hδ0 hdt).2.2.1.differentiableAt (by simp)
              have hanti : q s0v ≤ q s := by
                have := exists_hasDerivAt_eq_slope q (fun t => deriv q t) hlt
                  (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
                  (fun t ht => (hdiff t ⟨ht.1.le, ht.2.le⟩).hasDerivAt)
                obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξeq⟩ := this
                have hdξ : dist ξ s0v < δ0 := by
                  rw [Real.dist_eq, abs_of_neg (by linarith)]
                  linarith [hξ1, hdist']
                have hneg : deriv q ξ < 0 := (hδ0 hdξ).2.2.2.2.2.2.1
                rw [hξeq, div_lt_iff₀ (sub_pos.mpr hlt)] at hneg
                linarith
              rw [hq_s0] at hanti
              nlinarith only [hlt, hanti]
            · simp [heq]
            · have hdist' : s - s0v < δ0 := by
                rw [Real.dist_eq, abs_of_pos (by linarith)] at hdist; linarith
              have hdiff : ∀ t ∈ Set.Icc s0v s, DifferentiableAt ℝ q t := fun t ht => by
                have hdt : dist t s0v < δ0 := by
                  rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
                  linarith [ht.2, hdist']
                exact (hδ0 hdt).2.2.1.differentiableAt (by simp)
              have hanti : q s ≤ q s0v := by
                have := exists_hasDerivAt_eq_slope q (fun t => deriv q t) hgt
                  (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
                  (fun t ht => (hdiff t ⟨ht.1.le, ht.2.le⟩).hasDerivAt)
                obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξeq⟩ := this
                have hdξ : dist ξ s0v < δ0 := by
                  rw [Real.dist_eq, abs_of_pos (by linarith)]
                  linarith [hξ2, hdist']
                have hneg : deriv q ξ < 0 := (hδ0 hdξ).2.2.2.2.2.2.1
                rw [hξeq, div_lt_iff₀ (sub_pos.mpr hgt)] at hneg
                linarith
              rw [hq_s0] at hanti
              nlinarith only [hgt, hanti]
          have hterm1 : 0 ≤ deriv Real.smoothTransition (2 - (s - s0v) ^ 2 / δ ^ 2) *
              (-2 * (s - s0v) / δ ^ 2) * (q s - k0v / 2) := by
            have heq : deriv Real.smoothTransition (2 - (s - s0v) ^ 2 / δ ^ 2) *
                (-2 * (s - s0v) / δ ^ 2) * (q s - k0v / 2) =
                deriv Real.smoothTransition (2 - (s - s0v) ^ 2 / δ ^ 2) * (2 / δ ^ 2) *
                  (-(s - s0v) * (q s - k0v / 2)) := by ring
            rw [heq]
            positivity
          nlinarith only [hterm1, hχ_bounds.1, hχ_bounds.2, hq'_neg]
        -- Convex combinations of positivity inequalities
        have hW_pos : 0 < 1 - 2 * s * u s := by
          have heq : 1 - 2 * s * u s = (1 - χ s) * (1 - 2 * s * (k0v / 2)) + χ s * (1 - 2 * s * q s) := by
            rw [hu_conv]; ring
          rw [heq]
          exact convex_comb_gt hχ_bounds.1 hχ_bounds.2 h1_2sk h1_2sq
        have hmain_u : 1 < (9 / 10 : ℝ) * ((1 - 2 * s * u s) / (1 - s)) + 2 * u s + 4 * s * deriv q s := by
          have heq : (9 / 10 : ℝ) * ((1 - 2 * s * u s) / (1 - s)) + 2 * u s + 4 * s * deriv q s =
              (1 - χ s) * ((9 / 10 : ℝ) * ((1 - 2 * s * (k0v / 2)) / (1 - s)) + 2 * (k0v / 2) + 4 * s * deriv q s) +
              χ s * ((9 / 10 : ℝ) * ((1 - 2 * s * q s) / (1 - s)) + 2 * q s + 4 * s * deriv q s) := by
            rw [hu_conv]; ring
          rw [heq]
          exact convex_comb_gt hχ_bounds.1 hχ_bounds.2 hmain_k hmain_q
        have hphi_u : 1 / 2 < (9 / 10 : ℝ) * (1 - 2 * s * u s) + 2 * u s := by
          have heq : (9 / 10 : ℝ) * (1 - 2 * s * u s) + 2 * u s =
              (1 - χ s) * ((9 / 10 : ℝ) * (1 - 2 * s * (k0v / 2)) + 2 * (k0v / 2)) +
              χ s * ((9 / 10 : ℝ) * (1 - 2 * s * q s) + 2 * q s) := by
            rw [hu_conv]; ring
          rw [heq]
          exact convex_comb_gt hχ_bounds.1 hχ_bounds.2 hphi_k hphi_q
        -- Cauchy-Schwarz split
        have hcs := cauchy_schwarz_sphere d hd hx hxv
        set vr2 := (p.1 * w.1 + p.2 * w.2) ^ 2 / s
        set vp2 := (w.1 ^ 2 + w.2 ^ 2) - vr2
        have hvr2_nn : 0 ≤ vr2 := div_nonneg (sq_nonneg _) (by linarith only [hs_small])
        have hvp2_nn : 0 ≤ vp2 := by
          simp only [vp2, vr2, sub_nonneg]
          rw [div_le_iff₀ (by linarith only [hs_small] : 0 < s)]
          nlinarith only [sq_nonneg (p.1 * w.2 - p.2 * w.1)]
        have hnorm_lb : vp2 + vr2 / (1 - s) ≤ ‖v‖ ^ 2 := by
          have h1 : (p.1 * w.1 + p.2 * w.2) ^ 2 / (1 - s) ≤
              ‖v‖ ^ 2 - (w.1 ^ 2 + w.2 ^ 2) :=
            (div_le_iff₀ (by linarith only [hs_lt1] : 0 < 1 - s)).mpr
              (by rw [mul_comm (‖v‖ ^ 2 - (w.1 ^ 2 + w.2 ^ 2)) (1 - s)]; exact hcs)
          have h2 : vr2 / (1 - s) - vr2 = (p.1 * w.1 + p.2 * w.2) ^ 2 / (1 - s) := by
            simp only [vr2]
            field_simp [(by linarith only [hs_small] : s ≠ 0), (by linarith only [hs_lt1] : 1 - s ≠ 0)]
            ring
          simp only [vp2]
          linarith only [h1, h2]
        have h1 : 0 < (1 / 10 : ℝ) * (1 - 2 * s * u s) * ‖v‖ ^ 2 := by positivity
        have h2 : (9 / 10 : ℝ) * (1 - 2 * s * u s) * (vp2 + vr2 / (1 - s)) ≤
            (9 / 10 : ℝ) * (1 - 2 * s * u s) * ‖v‖ ^ 2 := by nlinarith only [hW_pos, hnorm_lb]
        have h3 : 4 * deriv q s * (p.1 * w.1 + p.2 * w.2) ^ 2 ≤
            4 * deriv u s * (p.1 * w.1 + p.2 * w.2) ^ 2 := by
          nlinarith only [hud_ge, sq_nonneg (p.1 * w.1 + p.2 * w.2)]
        have h4 : (p.1 * w.1 + p.2 * w.2) ^ 2 = s * vr2 := by
          simp only [vr2]; field_simp [(by linarith only [hs_small] : s ≠ 0)]
        have h5 : w.1 ^ 2 + w.2 ^ 2 = vr2 + vp2 := by simp only [vp2]; ring
        have h6 : (1 / 2 : ℝ) * vr2 + (1 / 2 : ℝ) * vp2 ≤
            ((9 / 10 : ℝ) * ((1 - 2 * s * u s) / (1 - s)) + 2 * u s + 4 * s * deriv q s) * vr2 +
            ((9 / 10 : ℝ) * (1 - 2 * s * u s) + 2 * u s) * vp2 := by
          nlinarith only [hmain_u, hphi_u, hvr2_nn, hvp2_nn]
        have h7 : ((9 / 10 : ℝ) * ((1 - 2 * s * u s) / (1 - s)) + 2 * u s + 4 * s * deriv q s) * vr2 +
            ((9 / 10 : ℝ) * (1 - 2 * s * u s) + 2 * u s) * vp2 =
            (9 / 10 : ℝ) * (1 - 2 * s * u s) * (vp2 + vr2 / (1 - s)) +
              2 * u s * (w.1 ^ 2 + w.2 ^ 2) + 4 * deriv q s * (p.1 * w.1 + p.2 * w.2) ^ 2 := by
          rw [h4, h5]; ring
        have h8 : -(c * M) * (w.1 ^ 2 + w.2 ^ 2) ≤ c * iteratedFDeriv ℝ 2 G2 p ![w, w] := by
          nlinarith only [hc_pos, hG_lb]
        have h9 : 0 ≤ (1 / 2 - c * M) * (w.1 ^ 2 + w.2 ^ 2) := by
          nlinarith only [hcM1, sq_nonneg w.1, sq_nonneg w.2]
        linarith only [h1, h2, h3, h5, h6, h7, h8, h9]
  · -- Part 2: 0 < hausdorffMeasure (d - 1) S
    let y0 : Fin (d - 1) → ℝ := fun i => if i.val = 0 then Real.sqrt s0v else 0
    have hs0_pos : 0 < s0v := by linarith
    have hsqrt_pos : 0 < Real.sqrt s0v := Real.sqrt_pos.mpr hs0_pos
    have h1ms0_pos : 0 < 1 - s0v := by linarith
    -- Choose small ε > 0 so ball y0 ε lifts to S via x_{d-1} = sqrt(1 - ∑_{i<d-1} y_i^2)
    have hcont_sum : ContinuousAt (fun y : Fin (d - 1) → ℝ => ∑ i : Fin (d - 1), y i ^ 2) y0 :=
      (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).continuousAt
    have hy0_sum : ∑ i : Fin (d - 1), y0 i ^ 2 = s0v := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (d - 1))]
      · simp [y0, Real.sq_sqrt hs0_pos.le]
      · intro i _ hi
        have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [y0, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hopen : ∀ᶠ y in 𝓝 y0,
        (∑ i : Fin (d - 1), y i ^ 2) < 1 ∧
        |y ⟨0, by omega⟩ ^ 2 + y ⟨1, by omega⟩ ^ 2 - s0v| < δ ∧
        0 < y ⟨0, by omega⟩ ∧
        |y ⟨1, by omega⟩| < y ⟨0, by omega⟩ / 4 := by
      have ha : ∀ᶠ y in 𝓝 y0, (∑ i : Fin (d - 1), y i ^ 2) < 1 :=
        hcont_sum.eventually (Iio_mem_nhds (by dsimp only; rw [hy0_sum]; exact hs0_lt))
      have hb : ∀ᶠ y in 𝓝 y0, |y ⟨0, by omega⟩ ^ 2 + y ⟨1, by omega⟩ ^ 2 - s0v| < δ := by
        have hct : ContinuousAt (fun y : Fin (d - 1) → ℝ =>
            |y ⟨0, by omega⟩ ^ 2 + y ⟨1, by omega⟩ ^ 2 - s0v|) y0 := by fun_prop
        refine hct.eventually (Iio_mem_nhds ?_)
        simp [y0, Real.sq_sqrt hs0_pos.le, hδ_pos]
      have hc : ∀ᶠ y in 𝓝 y0, 0 < y ⟨0, by omega⟩ := by
        have hct : ContinuousAt (fun y : Fin (d - 1) → ℝ => y ⟨0, by omega⟩) y0 :=
          (continuous_apply (⟨0, by omega⟩ : Fin (d - 1))).continuousAt
        exact hct.eventually (Ioi_mem_nhds (by simp [y0, hsqrt_pos]))
      have hd' : ∀ᶠ y in 𝓝 y0, |y ⟨1, by omega⟩| < y ⟨0, by omega⟩ / 4 := by
        have hct : ContinuousAt (fun y : Fin (d - 1) → ℝ => |y ⟨1, by omega⟩| - y ⟨0, by omega⟩ / 4) y0 := by
          fun_prop
        have h := hct.eventually (Iio_mem_nhds (a := (0 : ℝ)) (by simp [y0]; linarith only [hs0_pos]))
        filter_upwards [h] with y hy; linarith only [hy]
      filter_upwards [ha, hb, hc, hd'] with y h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    rw [Metric.eventually_nhds_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen
    apply hausdorffMeasure_pos_of_proj_ball d hd S y0 ε hε
    intro y hy
    obtain ⟨hsum_lt, hδy, hy0_pos, hy1_lt⟩ := hball hy
    let x : EuclideanSpace ℝ (Fin d) :=
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i =>
        if hi : i.val < d - 1 then y ⟨i.val, hi⟩ else Real.sqrt (1 - ∑ j : Fin (d - 1), y j ^ 2)
    refine ⟨x, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖x‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hlast : (⟨d - 1, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ hlast]
          have h1 : ‖x ⟨d - 1, by omega⟩‖ ^ 2 = 1 - ∑ j : Fin (d - 1), y j ^ 2 := by
            simp only [x, WithLp.equiv_symm_apply, lt_irrefl, ↓reduceDIte, Real.norm_eq_abs, sq_abs]
            exact Real.sq_sqrt (by linarith)
          have h2 : ∑ i ∈ Finset.univ.erase (⟨d - 1, by omega⟩ : Fin d), ‖x i‖ ^ 2 =
              ∑ j : Fin (d - 1), y j ^ 2 := by
            refine Finset.sum_bij (fun i hi => ⟨i.val, by
              have hne : i.val ≠ d - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              have hlt := i.isLt
              omega⟩) ?_ ?_ ?_ ?_
            · intro i _; exact Finset.mem_univ _
            · intro i1 _ i2 _ h
              exact Fin.ext (congrArg (Fin.val : Fin (d - 1) → ℕ) h)
            · intro j _
              refine ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩, rfl⟩
            · intro i hi
              have hlt : i.val < d - 1 := by
                have hne : i.val ≠ d - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
                have := i.isLt; omega
              simp [x, hlt, Real.norm_eq_abs, sq_abs]
          rw [h1, h2]; ring
        have h0 : 0 ≤ ‖x‖ := norm_nonneg _
        nlinarith only [hsq, h0]
      · simpa [x, show (0 : ℕ) < d - 1 by omega, show (1 : ℕ) < d - 1 by omega] using hδy
      · simpa [x, show (0 : ℕ) < d - 1 by omega] using hy0_pos
      · simpa [x, show (0 : ℕ) < d - 1 by omega, show (1 : ℕ) < d - 1 by omega] using hy1_lt
    · ext i
      simp [x, i.isLt]
  · -- Part 3: hausdorffMeasure (d - 1) (transportMap d f '' S) = 0
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t =>
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i =>
        if i = ⟨0, by omega⟩ then Real.cos t else if i = ⟨1, by omega⟩ then Real.sin t else 0
    have hsub : transportMap d f '' S ⊆ γ '' Set.Icc 0 (2 * Real.pi) := by
      rintro _ ⟨x, ⟨hxS, hδx, hx0, hx1⟩, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at hxS
      set p := proj2 d hd x
      set s := p.1 ^ 2 + p.2 ^ 2
      have hs_eq : s = x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 := rfl
      have hdist : dist s s0v < δ0 := by
        rw [Real.dist_eq, hs_eq]
        exact lt_trans hδx (by dsimp only [δ]; linarith only [hδ0_pos])
      obtain ⟨hs_gt, hs_lt1, _, hR_pos, hR_lt, hpsi_eq, _, _, _, _, _, _, _, _⟩ := hδ0 hdist
      have hu_eq : u s = q s := by
        simp only [u, hχ_one s (by rw [hs_eq]; exact hδx.le), one_mul, add_sub_cancel]
      -- Compute eucGrad d f x coordinate by coordinate
      have hgrad_coord : ∀ j : Fin d, eucGrad d f x j =
          if j = ⟨0, by omega⟩ then 2 * q s * p.1 - c * p.2 / s
          else if j = ⟨1, by omega⟩ then 2 * q s * p.2 + c * p.1 / s
          else 0 := by
        intro j
        have h1 : eucGrad d f x j = inner ℝ (eucGrad d f x) (EuclideanSpace.single j (1 : ℝ)) := by
          rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
        rw [h1, eucGrad_comp_proj2_apply d hd (hF2_cd.differentiable (by simp)) x]
        have hfdA : HasFDerivAt (fun q : ℝ × ℝ => Atilde (q.1 ^ 2 + q.2 ^ 2))
            (fderiv ℝ (fun q : ℝ × ℝ => Atilde (q.1 ^ 2 + q.2 ^ 2)) p) p :=
          ((hA_cd.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).differentiable (by simp) p).hasFDerivAt
        have hfdG : HasFDerivAt (fun q => c * G2 q) (c • fderiv ℝ G2 p) p :=
          ((contDiff_G2.differentiable (by simp) p).hasFDerivAt).const_mul c
        have hfdF2 : HasFDerivAt F2
            (fderiv ℝ (fun q : ℝ × ℝ => Atilde (q.1 ^ 2 + q.2 ^ 2)) p + c • fderiv ℝ G2 p) p :=
          hfdA.add hfdG
        rw [show proj2 d hd x = p from rfl, hfdF2.fderiv]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        rw [radial_fderiv Atilde hA_cd p, hA_deriv s, hu_eq,
            fderiv_G2_on_sector (by linarith) hx0 hx1]
        by_cases hj0 : j = ⟨0, by omega⟩
        · subst hj0
          simp [proj2_apply]
          ring
        · by_cases hj1 : j = ⟨1, by omega⟩
          · subst hj1
            simp [proj2_apply]
            ring
          · simp [proj2_apply, hj0, hj1, Ne.symm hj0, Ne.symm hj1]
      have hgrad_inner : inner ℝ (eucGrad d f x) x = R s * (Real.cos (R s) / Real.sin (R s)) := by
        rw [eucGrad_comp_proj2_apply d hd (hF2_cd.differentiable (by simp)) x x]
        have hfdA : HasFDerivAt (fun q : ℝ × ℝ => Atilde (q.1 ^ 2 + q.2 ^ 2))
            (fderiv ℝ (fun q : ℝ × ℝ => Atilde (q.1 ^ 2 + q.2 ^ 2)) p) p :=
          ((hA_cd.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).differentiable (by simp) p).hasFDerivAt
        have hfdG : HasFDerivAt (fun q => c * G2 q) (c • fderiv ℝ G2 p) p :=
          ((contDiff_G2.differentiable (by simp) p).hasFDerivAt).const_mul c
        have hfdF2 : HasFDerivAt F2
            (fderiv ℝ (fun q : ℝ × ℝ => Atilde (q.1 ^ 2 + q.2 ^ 2)) p + c • fderiv ℝ G2 p) p :=
          hfdA.add hfdG
        rw [show proj2 d hd x = p from rfl, hfdF2.fderiv]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        rw [radial_fderiv Atilde hA_cd p p, hA_deriv s, hu_eq,
            fderiv_G2_apply_self_eq_zero (by linarith), mul_zero, add_zero]
        simp only [q]
        field_simp [(by linarith : s ≠ 0)]
        ring
      -- Compute ‖sphereGrad d f x‖ = R s
      have hsg_norm : ‖sphereGrad d f x‖ = R s := by
        have hsq : ‖sphereGrad d f x‖ ^ 2 = (R s) ^ 2 := by
          unfold sphereGrad
          rw [norm_sub_sq_real, norm_smul, hxS, mul_one, Real.norm_eq_abs, sq_abs,
              inner_smul_right]
          have hnorm_g : ‖eucGrad d f x‖ ^ 2 = 4 * (q s) ^ 2 * s + c ^ 2 / s := by
            rw [EuclideanSpace.norm_sq_eq]
            have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
            have hz : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
                ‖eucGrad d f x i‖ ^ 2 = 0 := by
              apply Finset.sum_eq_zero
              intro i hi
              have hi1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
              have hi0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              rw [hgrad_coord i, if_neg hi0, if_neg hi1]; simp
            rw [hz, add_zero, hgrad_coord ⟨0, by omega⟩, hgrad_coord ⟨1, by omega⟩]
            simp only [↓reduceIte, hne.symm, Real.norm_eq_abs, sq_abs]
            have hsne : s ≠ 0 := by linarith
            field_simp [hsne]
            have hp2 : p.1 ^ 2 + p.2 ^ 2 = s := rfl
            nlinarith only [hp2]
          rw [hnorm_g, hgrad_inner]
          have hsin_pos : 0 < Real.sin (R s) :=
            Real.sin_pos_of_pos_of_lt_pi hR_pos (by linarith [Real.pi_gt_three])
          have hsin_ne : Real.sin (R s) ≠ 0 := hsin_pos.ne'
          have hR_ne : R s ≠ 0 := hR_pos.ne'
          have hsne : s ≠ 0 := by linarith
          -- From psiC c (R s) = s: (cos (R s))^2 + c^2 * (sin (R s))^2 / (R s)^2 = s
          have hpsi_re : c ^ 2 = (s - (Real.cos (R s)) ^ 2) * (R s) ^ 2 / (Real.sin (R s)) ^ 2 := by
            unfold psiC at hpsi_eq
            field_simp [hR_ne, hsin_ne] at hpsi_eq ⊢
            linarith
          simp only [q]
          rw [hpsi_re]
          have hsc : Real.sin (R s) ^ 2 = 1 - Real.cos (R s) ^ 2 := by
            linarith only [Real.sin_sq_add_cos_sq (R s)]
          field_simp [hsne, hsin_ne]
          rw [hsc]
          ring
        have h0 : 0 ≤ ‖sphereGrad d f x‖ := norm_nonneg _
        nlinarith only [hsq, h0, hR_pos]
      -- Show transportMap d f x has norm 1 and vanishes on j ≥ 2
      have htm_j : ∀ j : Fin d, j ≠ ⟨0, by omega⟩ → j ≠ ⟨1, by omega⟩ →
          transportMap d f x j = 0 := by
        intro j hj0 hj1
        unfold transportMap sphereExp
        rw [hsg_norm]
        unfold sphereGrad
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [hgrad_coord j, if_neg hj0, if_neg hj1, hgrad_inner, zero_sub]
        have hsin_ne : Real.sin (R s) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi hR_pos (by linarith [Real.pi_gt_three])).ne'
        rw [Real.sinc_of_ne_zero hR_pos.ne']
        field_simp [hR_pos.ne', hsin_ne]
        ring
      have htm_norm : ‖transportMap d f x‖ = 1 := by
        unfold transportMap sphereExp
        have horth : inner ℝ x (sphereGrad d f x) = 0 := by
          unfold sphereGrad
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hxS, one_pow, mul_one,
              real_inner_comm, sub_self]
        have hsq : ‖Real.cos ‖sphereGrad d f x‖ • x + Real.sinc ‖sphereGrad d f x‖ • sphereGrad d f x‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, hxS, mul_one,
              inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero, mul_zero, add_zero,
              hsg_norm, Real.sinc_of_ne_zero hR_pos.ne']
          simp only [Real.norm_eq_abs, mul_pow, sq_abs]
          field_simp [hR_pos.ne']
          linarith [Real.sin_sq_add_cos_sq (R s)]
        have h0 : 0 ≤ ‖Real.cos ‖sphereGrad d f x‖ • x + Real.sinc ‖sphereGrad d f x‖ • sphereGrad d f x‖ :=
          norm_nonneg _
        nlinarith only [hsq, h0]
      -- Therefore (transportMap d f x 0)^2 + (transportMap d f x 1)^2 = 1
      have hcircle : (transportMap d f x ⟨0, by omega⟩) ^ 2 +
          (transportMap d f x ⟨1, by omega⟩) ^ 2 = 1 := by
        have h1 : ‖transportMap d f x‖ ^ 2 = 1 := by rw [htm_norm, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at h1
        have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))] at h1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)] at h1
        have hz : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
            ‖transportMap d f x i‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hi1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          rw [htm_j i hi0 hi1]; simp
        rw [hz, add_zero] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      -- Find t ∈ [0, 2π] with cos t = y0, sin t = y1
      set y0' := transportMap d f x ⟨0, by omega⟩
      set y1' := transportMap d f x ⟨1, by omega⟩
      have hy0'_le : |y0'| ≤ 1 := by nlinarith only [hcircle, sq_abs y0', sq_nonneg y1']
      have hcos_arccos : Real.cos (Real.arccos y0') = y0' :=
        Real.cos_arccos (neg_le_of_abs_le hy0'_le) (le_of_abs_le hy0'_le)
      have hsin_arccos : Real.sin (Real.arccos y0') = Real.sqrt (1 - y0' ^ 2) :=
        Real.sin_arccos y0'
      have harc_mem : Real.arccos y0' ∈ Set.Icc 0 Real.pi :=
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      by_cases hy1_nn : 0 ≤ y1'
      · refine ⟨Real.arccos y0', ⟨harc_mem.1, by linarith [harc_mem.2, Real.pi_pos]⟩, ?_⟩
        ext i
        by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0; simp only [γ, WithLp.equiv_symm_apply, ↓reduceIte, hcos_arccos]; rfl
        · by_cases hi1 : i = ⟨1, by omega⟩
          · subst hi1
            have hne : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
            simp only [γ, WithLp.equiv_symm_apply, hne, ↓reduceIte, hsin_arccos]
            have h1my : 1 - y0' ^ 2 = y1' ^ 2 := by linarith
            rw [h1my, Real.sqrt_sq hy1_nn]
          · simp [γ, hi0, hi1, htm_j i hi0 hi1]
      · push Not at hy1_nn
        refine ⟨2 * Real.pi - Real.arccos y0', ⟨by linarith [harc_mem.2], by linarith [harc_mem.1]⟩, ?_⟩
        ext i
        by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0
          simp only [γ, WithLp.equiv_symm_apply, ↓reduceIte, Real.cos_two_pi_sub, hcos_arccos]
          rfl
        · by_cases hi1 : i = ⟨1, by omega⟩
          · subst hi1
            have hne : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
            simp only [γ, WithLp.equiv_symm_apply, hne, ↓reduceIte, Real.sin_two_pi_sub, hsin_arccos]
            have h1my : 1 - y0' ^ 2 = (-y1') ^ 2 := by linarith
            rw [h1my, Real.sqrt_sq (by linarith)]; ring
          · simp [γ, hi0, hi1, htm_j i hi0 hi1]
    exact le_antisymm (le_trans (measure_mono hsub) (hausdorffMeasure_circle_eq_zero d hd).le) (bot_le)

end OMA.P_mo_481633

theorem OMA.solution : type_of% @OMA.S_mo_481633.main :=
  OMA.P_mo_481633.main_proof
