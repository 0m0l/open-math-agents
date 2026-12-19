import OMAStatements.S_mo_326162
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/- The crux is the uniform finite Littlewood–Paley synthesis estimate.

    ∀ (n : ℕ) (p : ℝ≥0∞) (hp : 2 ≤ p) (hp' : p < ⊤) [Fact (1 ≤ p)],
      ∃ C : ℝ, 0 < C ∧
        ∀ (u : TemperedDistribution (Domain n) ℂ) (blocks : ℕ → LebesgueLp n p),
          (∀ j : ℕ, Lp.toTemperedDistribution (blocks j) = dyadicBlock j u) →
          ∀ s : Finset ℕ,
            ‖∑ j ∈ s, blocks j‖ ≤ C * Real.sqrt (∑ j ∈ s, ‖blocks j‖ ^ 2).
-/

open OMA.S_mo_326162
open MeasureTheory Filter Function FourierTransform
open scoped ENNReal SchwartzMap FourierTransform Topology

private theorem cutoff_growth (n : ℕ) :
    Function.HasTemperateGrowth (⇑(cutoff n)) :=
  (cutoff n).hasCompactSupport.hasTemperateGrowth (cutoff n).contDiff

private theorem scaled_cutoff_growth (n : ℕ) (a : ℝ) :
    (fun x : Domain n ↦ cutoff n (a • x)).HasTemperateGrowth :=
  (cutoff_growth n).comp ((HasTemperateGrowth.const a).smul HasTemperateGrowth.id')

private theorem symbol_growth (n j : ℕ) :
    (dyadicSymbol n j).HasTemperateGrowth := by
  cases j with
  | zero => exact Complex.hasTemperateGrowth_ofReal.comp (cutoff_growth n)
  | succ j =>
    exact Complex.hasTemperateGrowth_ofReal.comp
      ((scaled_cutoff_growth n _).sub (scaled_cutoff_growth n _))

private noncomputable def cutSymbol (n : ℕ) (R : ℝ) (x : Domain n) : ℂ :=
  Complex.ofReal (cutoff n (R⁻¹ • x))

private theorem cutSymbol_growth (n : ℕ) (R : ℝ) : (cutSymbol n R).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (scaled_cutoff_growth n R⁻¹)

private theorem cutSymbol_one {n : ℕ} {R : ℝ} {x : Domain n} (hR : 0 < R)
    (hx : ‖x‖ ≤ R) : cutSymbol n R x = 1 := by
  have hx' : ‖R⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR, mul_one]
    exact hx
  have hm : R⁻¹ • x ∈ Metric.closedBall (0 : Domain n) (cutoff n).rIn := by
    simpa [cutoff, Metric.mem_closedBall, dist_zero_right] using hx'
  simp [cutSymbol, (cutoff n).one_of_mem_closedBall hm]

private theorem cutSymbol_zero {n : ℕ} {R : ℝ} {x : Domain n} (hR : 0 < R)
    (hx : 2 * R ≤ ‖x‖) : cutSymbol n R x = 0 := by
  have hx' : (cutoff n).rOut ≤ dist (R⁻¹ • x) 0 := by
    change (2 : ℝ) ≤ dist (R⁻¹ • x) 0
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      le_inv_mul_iff₀ hR, mul_comm R]
    exact hx
  simp [cutSymbol, (cutoff n).zero_of_le_dist hx']

private theorem cutSymbol_norm_le {n : ℕ} (R : ℝ) (x : Domain n) :
    ‖cutSymbol n R x‖ ≤ 1 := by
  rw [cutSymbol, Complex.norm_real,
    Real.norm_of_nonneg ((cutoff n).nonneg (x := R⁻¹ • x))]
  exact (cutoff n).le_one

private theorem dyadicSymbol_zero_upper {n j : ℕ} {x : Domain n}
    (hx : 2 * (2 : ℝ) ^ j ≤ ‖x‖) : dyadicSymbol n j x = 0 := by
  cases j with
  | zero =>
    simpa [cutSymbol, dyadicSymbol] using
      (cutSymbol_zero (n := n) (R := 1) (x := x) one_pos (by simpa using hx))
  | succ j =>
    have h : 2 * (2 : ℝ) ^ j ≤ ‖x‖ := by
      refine le_trans ?_ hx
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by norm_num)
    rw [dyadicSymbol, Complex.ofReal_sub]
    change cutSymbol n ((2 : ℝ) ^ (j + 1)) x - cutSymbol n ((2 : ℝ) ^ j) x = 0
    rw [cutSymbol_zero (by positivity) hx, cutSymbol_zero (by positivity) h, sub_zero]

private theorem dyadicSymbol_zero_lower {n j : ℕ} {x : Domain n}
    (hx : ‖x‖ ≤ (2 : ℝ) ^ j) : dyadicSymbol n (j + 1) x = 0 := by
  have h : ‖x‖ ≤ (2 : ℝ) ^ (j + 1) := hx.trans
    (pow_le_pow_right₀ one_le_two (Nat.le_succ _))
  rw [dyadicSymbol, Complex.ofReal_sub]
  change cutSymbol n ((2 : ℝ) ^ (j + 1)) x - cutSymbol n ((2 : ℝ) ^ j) x = 0
  rw [cutSymbol_one (by positivity) h, cutSymbol_one (by positivity) hx, sub_self]

private noncomputable def dyadicMask (n j : ℕ) (x : Domain n) : ℂ :=
  cutSymbol n (2 * (2 : ℝ) ^ j) x -
    if j = 0 then 0 else cutSymbol n ((2 : ℝ) ^ j / 4) x

private theorem dyadicMask_growth (n j : ℕ) : (dyadicMask n j).HasTemperateGrowth := by
  by_cases hj : j = 0
  · rw [show dyadicMask n j = cutSymbol n 2 by ext x : 1; simp [dyadicMask, hj]]
    exact cutSymbol_growth n 2
  · rw [show dyadicMask n j = cutSymbol n (2 * (2 : ℝ) ^ j) -
        cutSymbol n ((2 : ℝ) ^ j / 4) by ext x : 1; simp [dyadicMask, hj]]
    exact (cutSymbol_growth n (2 * (2 : ℝ) ^ j)).sub (cutSymbol_growth n ((2 : ℝ) ^ j / 4))

private theorem dyadicMask_mul {n j : ℕ} (x : Domain n) :
    dyadicSymbol n j x * dyadicMask n j x = dyadicSymbol n j x := by
  by_cases hu : 2 * (2 : ℝ) ^ j ≤ ‖x‖
  · simp [dyadicSymbol_zero_upper hu]
  have hbig := cutSymbol_one (n := n) (x := x) (by positivity) (le_of_not_ge hu)
  cases j with
  | zero => rw [dyadicMask, if_pos rfl, sub_zero, hbig, mul_one]
  | succ j =>
    by_cases hl : ‖x‖ ≤ (2 : ℝ) ^ j
    · simp [dyadicSymbol_zero_lower hl]
    have hlo : cutSymbol n ((2 : ℝ) ^ (j + 1) / 4) x = 0 :=
      cutSymbol_zero (by positivity) (by rw [pow_succ]; linarith)
    rw [dyadicMask, if_neg (Nat.succ_ne_zero _), hbig, hlo, sub_zero, mul_one]

private theorem dyadicMask_zero_upper {n j : ℕ} {x : Domain n}
    (hx : 4 * (2 : ℝ) ^ j ≤ ‖x‖) : dyadicMask n j x = 0 := by
  have hp : 0 < (2 : ℝ) ^ j := by positivity
  have hbig : cutSymbol n (2 * (2 : ℝ) ^ j) x = 0 :=
    cutSymbol_zero (by positivity) (by linarith)
  have hlo : cutSymbol n ((2 : ℝ) ^ j / 4) x = 0 :=
    cutSymbol_zero (by positivity) (by linarith)
  simp [dyadicMask, hbig, hlo]

private theorem dyadicMask_zero_lower {n j : ℕ} (hj : j ≠ 0) {x : Domain n}
    (hx : ‖x‖ ≤ (2 : ℝ) ^ j / 4) : dyadicMask n j x = 0 := by
  have hp : 0 < (2 : ℝ) ^ j := by positivity
  have hbig : cutSymbol n (2 * (2 : ℝ) ^ j) x = 1 :=
    cutSymbol_one (by positivity) (by linarith)
  have hlo : cutSymbol n ((2 : ℝ) ^ j / 4) x = 1 :=
    cutSymbol_one (by positivity) hx
  simp [dyadicMask, hj, hbig, hlo]

private theorem dyadicMask_memLp (n j : ℕ) :
    MemLp (dyadicMask n j) ⊤ (volume : Measure (Domain n)) := by
  have hc := ((dyadicMask_growth n j).1.continuous).aestronglyMeasurable
    (μ := (volume : Measure (Domain n)))
  refine memLp_top_of_bound hc 2 (ae_of_all _ fun x ↦ ?_)
  unfold dyadicMask
  apply (norm_sub_le _ _).trans
  refine (add_le_add (cutSymbol_norm_le _ _) (show _ ≤ (1 : ℝ) from ?_)).trans_eq (by norm_num)
  by_cases hj : j = 0 <;> simp [hj, cutSymbol_norm_le]

private theorem block_fourier_fixed {n : ℕ} (u : TemperedDistribution (Domain n) ℂ)
    (j : ℕ) (b : LebesgueLp n 2) (hb : Lp.toTemperedDistribution b = dyadicBlock j u) :
    ∀ᵐ x ∂(volume : Measure (Domain n)),
      𝓕 b x = dyadicMask n j x • 𝓕 b x := by
  let B : LebesgueLp n 2 := 𝓕 b
  have hB : Lp.toTemperedDistribution B =
      TemperedDistribution.smulLeftCLM ℂ (dyadicSymbol n j) (𝓕 u) := by
    change Lp.toTemperedDistribution (𝓕 b) = _
    rw [← Lp.fourier_toTemperedDistribution_eq, hb, dyadicBlock,
      TemperedDistribution.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  let hm := dyadicMask_memLp n j
  have hmask : (dyadicSymbol n j * dyadicMask n j) = dyadicSymbol n j :=
    funext dyadicMask_mul
  have hfixed : TemperedDistribution.smulLeftCLM ℂ (dyadicMask n j)
      (Lp.toTemperedDistribution B) = Lp.toTemperedDistribution B := by
    rw [hB, TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      (symbol_growth n j) (dyadicMask_growth n j), hmask]
  let T := Lp.toTemperedDistributionCLM ℂ (volume : Measure (Domain n)) 2
  have hT : Injective T :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ))
  have hmult : (hm.toLp _ • B : LebesgueLp n 2) = B := by
    apply hT
    simp only [T, Lp.toTemperedDistributionCLM_apply]
    exact (Lp.toTemperedDistribution_smul_eq (r := 2) (dyadicMask_growth n j) hm B).trans hfixed
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm.toLp _) B, hm.coeFn_toLp] with x hx hx'
  rw [hmult] at hx
  simpa [B, hx'] using hx

private theorem inner_blocks_eq_zero {n : ℕ} (u : TemperedDistribution (Domain n) ℂ)
    (blocks : ℕ → LebesgueLp n 2)
    (hb : ∀ j, Lp.toTemperedDistribution (blocks j) = dyadicBlock j u)
    {j k : ℕ} (hjk : j + 4 ≤ k) : inner ℂ (blocks j) (blocks k) = 0 := by
  rw [← Lp.inner_fourier_eq, MeasureTheory.L2.inner_def]
  calc
    _ = ∫ _ : Domain n, (0 : ℂ) := by
      apply integral_congr_ae
      filter_upwards [block_fourier_fixed u j _ (hb j), block_fourier_fixed u k _ (hb k)] with x hj hk
      by_cases hx : 4 * (2 : ℝ) ^ j ≤ ‖x‖
      · have hj' : 𝓕 (blocks j) x = 0 := by simpa [dyadicMask_zero_upper hx] using hj
        simp [hj']
      · have hpow : (2 : ℝ) ^ (j + 4) ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ one_le_two hjk
        rw [pow_add] at hpow
        norm_num at hpow
        have hx' : ‖x‖ ≤ (2 : ℝ) ^ k / 4 := by linarith
        have hk' : 𝓕 (blocks k) x = 0 := by
          simpa [dyadicMask_zero_lower (by omega : k ≠ 0) hx'] using hk
        simp [hk']
    _ = 0 := by simp

private theorem finite_synthesis_two (n : ℕ)
    (u : TemperedDistribution (Domain n) ℂ) (blocks : ℕ → LebesgueLp n 2)
    (hb : ∀ j, Lp.toTemperedDistribution (blocks j) = dyadicBlock j u) (s : Finset ℕ) :
    ‖∑ j ∈ s, blocks j‖ ≤ 2 * Real.sqrt (∑ j ∈ s, ‖blocks j‖ ^ 2) := by
  let fiber (r : ℕ) := s.filter fun j ↦ j % 4 = r
  have hsplit {E : Type} [AddCommMonoid E] (f : ℕ → E) :
      ∑ r ∈ Finset.range 4, ∑ j ∈ fiber r, f j = ∑ j ∈ s, f j := by
    apply Finset.sum_fiberwise_of_maps_to
    intro j hj
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have horth (t : Finset ℕ) (r : ℕ) (ht : ∀ j ∈ t, j % 4 = r) :
      ‖∑ j ∈ t, blocks j‖ ^ 2 = ∑ j ∈ t, ‖blocks j‖ ^ 2 := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hnt ih =>
      have horthog : inner ℂ (blocks j) (∑ k ∈ t, blocks k) = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hne : j ≠ k := by rintro rfl; exact hnt hk
        have hm : j % 4 = k % 4 :=
          (ht _ (Finset.mem_insert_self _ _)).trans (ht _ (Finset.mem_insert_of_mem hk)).symm
        rcases (show j + 4 ≤ k ∨ k + 4 ≤ j by omega) with hh | hh
        · exact inner_blocks_eq_zero u blocks hb hh
        · rw [← inner_conj_symm, inner_blocks_eq_zero u blocks hb hh, map_zero]
      rw [Finset.sum_insert hnt, Finset.sum_insert hnt,
        ← ih (fun k hk ↦ ht k (Finset.mem_insert_of_mem hk))]
      simpa only [pow_two] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ horthog
  let w (r : ℕ) := ∑ j ∈ fiber r, blocks j
  have hA : ∑ r ∈ Finset.range 4, ‖w r‖ ^ 2 = ∑ j ∈ s, ‖blocks j‖ ^ 2 := by
    rw [← hsplit (fun j ↦ ‖blocks j‖ ^ 2)]
    exact Finset.sum_congr rfl fun r _ ↦ horth _ _ fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hnon : 0 ≤ ∑ j ∈ s, ‖blocks j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmain : ‖∑ j ∈ s, blocks j‖ ^ 2 ≤ 4 * ∑ j ∈ s, ‖blocks j‖ ^ 2 := by
    rw [← hsplit blocks]
    change ‖∑ r ∈ Finset.range 4, w r‖ ^ 2 ≤ _
    calc
      _ ≤ (∑ r ∈ Finset.range 4, ‖w r‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
      _ ≤ _ := by
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.range 4) (f := fun r ↦ ‖w r‖)
        simpa [hA] using h
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    _ ≤ 4 * ∑ j ∈ s, ‖blocks j‖ ^ 2 := hmain
    _ = (2 * Real.sqrt (∑ j ∈ s, ‖blocks j‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnon]
      norm_num

section StrictSynthesis
open ContinuousLinearMap
open scoped Convolution
section Convolution
variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private noncomputable def lpTranslate (y : Domain n) : LebesgueLp n p →ₗᵢ[ℂ] LebesgueLp n p :=
  Lp.compMeasurePreservingₗᵢ ℂ (· - y) (measurePreserving_sub_right volume y)

private theorem lpTranslate_continuous' (hp : p ≠ ⊤) (b : LebesgueLp n p) :
    Continuous fun y : Domain n ↦ lpTranslate y b := by
  let g (y : Domain n) : C(Domain n, Domain n) :=
    ⟨fun x ↦ x - y, continuous_id.sub continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (continuous_snd.sub continuous_fst)
  exact continuous_const.compMeasurePreservingLp hg (measurePreserving_sub_right volume) hp

private theorem lpTranslate_ae (y : Domain n) (b : LebesgueLp n p) :
    lpTranslate y b =ᵐ[(volume : Measure (Domain n))] fun x ↦ b (x - y) :=
  Lp.coeFn_compMeasurePreserving b (measurePreserving_sub_right volume y)

private theorem integrable_lpTranslate_smul (hp : p ≠ ⊤) {k : Domain n → ℂ}
    (hk : Integrable k) (b : LebesgueLp n p) :
    Integrable fun y ↦ k y • lpTranslate y b := by
  refine (hk.norm.mul_const ‖b‖).mono'
    (hk.aestronglyMeasurable.smul (lpTranslate_continuous' hp b).aestronglyMeasurable) ?_
  exact ae_of_all _ fun y ↦ by rw [norm_smul, LinearIsometry.norm_map]

private noncomputable def lpConvolution (hp : p ≠ ⊤) {k : Domain n → ℂ}
    (hk : Integrable k) : LebesgueLp n p →L[ℂ] LebesgueLp n p :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ ∫ y, k y • lpTranslate y b
      map_add' := fun b c ↦ by
        simp only [map_add, smul_add]
        exact integral_add (integrable_lpTranslate_smul hp hk b)
          (integrable_lpTranslate_smul hp hk c)
      map_smul' := fun z b ↦ by
        simp only [map_smul, RingHom.id_apply]
        simp_rw [smul_comm (k _) z, integral_smul] }
    (∫ y, ‖k y‖) (fun b ↦ by
      calc
        _ ≤ ∫ y, ‖k y • lpTranslate y b‖ := norm_integral_le_integral_norm _
        _ = _ := by simp [norm_smul, integral_mul_const])

private theorem lpConvolution_apply (hp : p ≠ ⊤) {k : Domain n → ℂ}
    (hk : Integrable k) (b : LebesgueLp n p) :
    lpConvolution hp hk b = ∫ y, k y • lpTranslate y b := rfl

private theorem lpConvolution_schwartz (hp : p ≠ ⊤)
    (k f : 𝓢(Domain n, ℂ)) :
    Lp.toTemperedDistribution (lpConvolution hp k.integrable (f : LebesgueLp n p)) =
      (SchwartzMap.convolution (.mul ℂ ℂ) k f : TemperedDistribution (Domain n) ℂ) := by
  ext φ
  let T := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp
    (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Domain n)) p)
  change T (lpConvolution hp k.integrable (f : LebesgueLp n p)) =
    (SchwartzMap.convolution (.mul ℂ ℂ) k f : TemperedDistribution (Domain n) ℂ) φ
  rw [lpConvolution_apply, ← T.integral_comp_comm
    (integrable_lpTranslate_smul hp k.integrable (f : LebesgueLp n p))]
  have hpair (y : Domain n) :
      T (k y • lpTranslate y (f : LebesgueLp n p)) =
        ∫ x, φ x * (k y * f (x - y)) := by
    change Lp.toTemperedDistribution (k y • lpTranslate y (f : LebesgueLp n p)) φ = _
    rw [Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (k y) (lpTranslate y (f : LebesgueLp n p)),
      lpTranslate_ae y (f : LebesgueLp n p),
      ((measurePreserving_sub_right (volume : Measure (Domain n)) y).quasiMeasurePreserving.ae
        (f.coeFn_toLp p volume))] with x hs ht hf
    simp [hs, ht, hf, smul_eq_mul]
  simp only [hpair]
  have hprod : Integrable
      (fun a : Domain n × Domain n ↦ φ a.1 * (k a.2 * f (a.1 - a.2)))
        ((volume : Measure (Domain n)).prod volume) := by
    have h := (k.integrable (μ := (volume : Measure (Domain n)))).convolution_integrand
      (.mul ℂ ℂ) (f.integrable (μ := (volume : Measure (Domain n))))
    refine (h.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
      (by fun_prop) (ae_of_all _ fun a ↦ ?_)
    simpa only [norm_mul, mul_apply', Real.norm_of_nonneg (by positivity : 0 ≤
        SchwartzMap.seminorm ℝ 0 0 φ * ‖k a.2 * f (a.1 - a.2)‖)] using
      mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ a.1)
        (norm_nonneg (k a.2 * f (a.1 - a.2)))
  rw [← integral_integral_swap hprod]
  change _ = (SchwartzMap.convolution (.mul ℂ ℂ) k f : TemperedDistribution (Domain n) ℂ) φ
  rw [SchwartzMap.coe_apply]
  congr 1
  funext x
  rw [SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
  exact integral_const_mul _ _

private theorem lpConvolution_multiplier (hp : p ≠ ⊤) (k : 𝓢(Domain n, ℂ)) (b : LebesgueLp n p) :
    Lp.toTemperedDistribution (lpConvolution hp k.integrable b) =
      TemperedDistribution.fourierMultiplierCLM ℂ (⇑(𝓕 k : 𝓢(Domain n, ℂ))) (Lp.toTemperedDistribution b) := by
  let T := Lp.toTemperedDistributionCLM ℂ (volume : Measure (Domain n)) p
  refine congrFun ((SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := volume) hp).equalizer
    (T.continuous.comp (lpConvolution hp k.integrable).continuous)
    ((TemperedDistribution.fourierMultiplierCLM ℂ (⇑(𝓕 k : 𝓢(Domain n, ℂ)))).continuous.comp T.continuous) ?_) b
  funext f
  change Lp.toTemperedDistribution (lpConvolution hp k.integrable (f : LebesgueLp n p)) =
    TemperedDistribution.fourierMultiplierCLM ℂ (⇑(𝓕 k : 𝓢(Domain n, ℂ)))
      (Lp.toTemperedDistribution (f : LebesgueLp n p))
  rw [lpConvolution_schwartz, Lp.toTemperedDistribution_toLp_eq]
  rw [TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
    (𝓕 k : 𝓢(Domain n, ℂ)).hasTemperateGrowth f]
  have hsch : SchwartzMap.convolution (.mul ℂ ℂ) k f =
      SchwartzMap.fourierMultiplierCLM ℂ (⇑(𝓕 k : 𝓢(Domain n, ℂ))) f := by
    apply (fourierCLE ℂ 𝓢(Domain n, ℂ)).injective
    simp only [fourierCLE_apply, SchwartzMap.fourier_convolution,
      SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq]
    apply SchwartzMap.ext
    intro x
    rw [SchwartzMap.pairing_apply_apply,
      SchwartzMap.smulLeftCLM_apply (𝓕 k : 𝓢(Domain n, ℂ)).hasTemperateGrowth]
    rfl
  rw [hsch]

private theorem lpTranslate_add (y z : Domain n) (b : LebesgueLp n p) :
    lpTranslate y (lpTranslate z b) = lpTranslate (y + z) b := by
  apply Lp.ext
  filter_upwards [lpTranslate_ae y (lpTranslate z b), lpTranslate_ae (y + z) b,
    (measurePreserving_sub_right (volume : Measure (Domain n)) y).quasiMeasurePreserving.ae
      (lpTranslate_ae z b)] with x h1 h2 h3
  rw [h1, h2, h3, sub_sub]

private theorem lpTranslate_convolution (hp : p ≠ ⊤) {k : Domain n → ℂ}
    (hk : Integrable k) (b : LebesgueLp n p) (y : Domain n) :
    lpTranslate y (lpConvolution hp hk b) = ∫ x, k (x - y) • lpTranslate x b := by
  rw [lpConvolution_apply]
  change (lpTranslate y).toContinuousLinearMap (∫ x, k x • lpTranslate x b) = _
  rw [← (lpTranslate y).toContinuousLinearMap.integral_comp_comm
    (integrable_lpTranslate_smul hp hk b)]
  simp only [map_smul, LinearIsometry.coe_toContinuousLinearMap, lpTranslate_add]
  symm
  simpa only [add_sub_cancel_left] using
    (integral_add_left_eq_self (fun x ↦ k (x - y) • lpTranslate x b) y).symm

private theorem lpTranslate_bound_of_convolution (hp : p ≠ ⊤) {k : Domain n → ℂ}
    (hk : Integrable k) (b : LebesgueLp n p) (y : Domain n) (hb : lpConvolution hp hk b = b) :
    ‖lpTranslate y b - b‖ ≤ (∫ x, ‖k (x - y) - k x‖) * ‖b‖ := by
  calc
    _ = ‖lpTranslate y (lpConvolution hp hk b) - lpConvolution hp hk b‖ := by rw [hb]
    _ = ‖∫ x, (k (x - y) - k x) • lpTranslate x b‖ := by
      rw [lpTranslate_convolution, lpConvolution_apply]
      rw [← integral_sub (integrable_lpTranslate_smul hp (hk.comp_sub_right y) b)
        (integrable_lpTranslate_smul hp hk b)]
      simp only [sub_smul]
    _ ≤ _ := by
      apply (norm_integral_le_integral_norm _).trans_eq
      simp only [norm_smul, LinearIsometry.norm_map, integral_mul_const]

section DualPairing

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [ENNReal.HolderConjugate q p]

private noncomputable def lpBilinear :
    LebesgueLp n q →L[ℂ] LebesgueLp n p →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume q p

private theorem lpBilinear_apply (v : LebesgueLp n q) (b : LebesgueLp n p) :
    lpBilinear v b = ∫ x, v x * b x :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing_eq_integral v b

private theorem lpBilinear_norm_le (v : LebesgueLp n q) (b : LebesgueLp n p) :
    ‖lpBilinear v b‖ ≤ ‖v‖ * ‖b‖ := by
  change ‖L1.integralCLM' ℂ ((ContinuousLinearMap.mul ℂ ℂ).holder 1 v b)‖ ≤ _
  calc
    _ ≤ ‖(ContinuousLinearMap.mul ℂ ℂ).holder 1 v b‖ := by
      let z := (ContinuousLinearMap.mul ℂ ℂ).holder 1 v b
      change ‖L1.integralCLM' ℂ z‖ ≤ ‖z‖
      have hz : (L1.integrable_coeFn z).toL1 z = z := by
        apply Lp.ext
        exact (L1.integrable_coeFn z).coeFn_toL1
      have he := MeasureTheory.integral_eq (⇑z) (L1.integrable_coeFn z)
      rw [hz, L1.integral_eq' ℂ] at he
      rw [← he, L1.norm_eq_integral_norm]
      exact norm_integral_le_integral_norm _
    _ ≤ ‖v‖ * ‖b‖ := by
      simpa only [ContinuousLinearMap.opNorm_mul, one_mul] using
        (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (r := 1) v b

private theorem lpBilinear_translate (v : LebesgueLp n q) (b : LebesgueLp n p) (y : Domain n) :
    lpBilinear v (lpTranslate y b) = lpBilinear (lpTranslate (-y) v) b := by
  simp only [lpBilinear_apply]
  calc
    _ = ∫ x, v x * b (x - y) := by
      apply integral_congr_ae
      filter_upwards [lpTranslate_ae y b] with x hx
      rw [hx]
    _ = ∫ x, v (x + y) * b x := by
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (fun x ↦ v x * b (x - y)) y).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [lpTranslate_ae (-y) v] with x hx
      rw [hx, sub_neg_eq_add]

-- The cutoff annihilates the block, so the pairing can be estimated using
-- differences of translates of the dual function.
private theorem lpBilinear_cancellation (hp : p ≠ ⊤) {k : Domain n → ℂ}
    (hk : Integrable k) (hk₁ : (∫ y, k y) = 1)
    (hk₂ : Integrable (fun y ↦ ‖k y‖ * ‖y‖)) (v : LebesgueLp n q) (b : LebesgueLp n p)
    {A : ℝ} (hA : ∀ y : Domain n, ‖v - lpTranslate (-y) v‖ ≤ A * ‖y‖)
    (hb : lpConvolution hp hk b = 0) :
    ‖lpBilinear v b‖ ≤ A * ‖b‖ * ∫ y, ‖k y‖ * ‖y‖ := by
  let T : LebesgueLp n p →L[ℂ] ℂ := lpBilinear v
  have h₁ : (∫ y, k y • T b) = T b := by rw [integral_smul_const, hk₁, one_smul]
  have h₂ : (∫ y, k y • T (lpTranslate y b)) = 0 := by
    have hh := T.integral_comp_comm (integrable_lpTranslate_smul hp hk b)
    simp only [map_smul] at hh
    rw [← lpConvolution_apply hp hk b, hb, map_zero] at hh
    exact hh
  have h₃ : (∫ y, k y • (T b - T (lpTranslate y b))) = T b := by
    simp_rw [smul_sub]
    rw [integral_sub (hk.smul_const _) (T.integrable_comp (integrable_lpTranslate_smul hp hk b)
      |>.congr (ae_of_all _ fun y ↦ T.map_smul _ _)), h₁, h₂, sub_zero]
  change ‖T b‖ ≤ _
  rw [← h₃]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hk₂.const_mul _)
  refine ae_of_all _ fun y ↦ ?_
  change ‖k y • (T b - T (lpTranslate y b))‖ ≤ A * ‖b‖ * (‖k y‖ * ‖y‖)
  rw [norm_smul]
  change ‖k y‖ * ‖lpBilinear v b - lpBilinear v (lpTranslate y b)‖ ≤ _
  rw [lpBilinear_translate, ← sub_apply, ← map_sub]
  calc
    _ ≤ ‖k y‖ * (‖v - lpTranslate (-y) v‖ * ‖b‖) := by
      gcongr
      exact lpBilinear_norm_le _ _
    _ ≤ ‖k y‖ * (A * ‖y‖ * ‖b‖) := by gcongr; exact hA y
    _ = _ := by ring

end DualPairing

end Convolution
section Kernel
private noncomputable def cutoffSchwartz (n : ℕ) : 𝓢(Domain n, ℂ) :=
  ((cutoff n).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (cutoff n).contDiff)

private noncomputable def scaledCutoffSchwartz (n : ℕ) {R : ℝ} (hR : 0 < R) :
    𝓢(Domain n, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 R⁻¹ (inv_ne_zero hR.ne'))) (cutoffSchwartz n)

private theorem scaledCutoffSchwartz_apply (n : ℕ) {R : ℝ} (hR : 0 < R) (x : Domain n) :
    scaledCutoffSchwartz n hR x = cutSymbol n R x := rfl

private noncomputable def baseKernel (n : ℕ) : 𝓢(Domain n, ℂ) := 𝓕⁻ (cutoffSchwartz n)

private noncomputable def cutoffKernel (n : ℕ) {R : ℝ} (hR : 0 < R) : 𝓢(Domain n, ℂ) :=
  𝓕⁻ (scaledCutoffSchwartz n hR)

private theorem cutoffKernel_apply (n : ℕ) {R : ℝ} (hR : 0 < R) (x : Domain n) :
    cutoffKernel n hR x = R ^ Module.finrank ℝ (Domain n) • baseKernel n (R • x) := by
  simp only [cutoffKernel, baseKernel, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  let f : Domain n → ℂ := fun v ↦ Real.fourierChar (inner ℝ v (R • x)) • cutoffSchwartz n v
  have h (v : Domain n) : f (R⁻¹ • v) =
      Real.fourierChar (inner ℝ v x) • scaledCutoffSchwartz n hR v := by
    dsimp [f]
    rw [real_inner_smul_right, real_inner_smul_left, ← mul_assoc,
      mul_inv_cancel₀ hR.ne', one_mul]
    rfl
  simp_rw [← h]
  rw [Measure.integral_comp_inv_smul]
  rw [abs_of_nonneg (pow_nonneg hR.le _)]

private theorem cutoffKernel_integral (n : ℕ) {R : ℝ} (hR : 0 < R) :
    (∫ y, cutoffKernel n hR y) = 1 := by
  have hk : (𝓕 (cutoffKernel n hR) : 𝓢(Domain n, ℂ)) = scaledCutoffSchwartz n hR :=
    fourier_fourierInv_eq _
  have hs := congrArg (fun k : 𝓢(Domain n, ℂ) ↦ k 0) hk
  rw [scaledCutoffSchwartz_apply, cutSymbol_one hR (by simpa using hR.le)] at hs
  exact (by simpa only [SchwartzMap.fourier_coe, Real.fourier_eq, inner_zero_right, neg_zero,
    Real.fourierChar_apply, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    Circle.smul_def, one_smul] using hs)

private theorem cutoffKernel_moment (n : ℕ) {R : ℝ} (hR : 0 < R) :
    (∫ y, ‖cutoffKernel n hR y‖ * ‖y‖) =
      R⁻¹ * ∫ y, ‖baseKernel n y‖ * ‖y‖ := by
  let d := Module.finrank ℝ (Domain n)
  have hd : 0 < R ^ d := pow_pos hR _
  have h (y : Domain n) : ‖cutoffKernel n hR y‖ * ‖y‖ =
      (R ^ d * R⁻¹) * (‖baseKernel n (R • y)‖ * ‖R • y‖) := by
    rw [cutoffKernel_apply, norm_smul, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hR.le _), Real.norm_of_nonneg hR.le]
    change R ^ d * ‖baseKernel n (R • y)‖ * ‖y‖ = _
    field_simp
    <;> ring
  simp_rw [h]
  rw [integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (volume : Measure (Domain n))
    (fun y ↦ ‖baseKernel n y‖ * ‖y‖) R (hR := hR.le)]
  change _ * ((R ^ d)⁻¹ * _) = _
  field_simp

set_option maxHeartbeats 700000 in
private theorem schwartz_translate_l1 (k : 𝓢(Domain n, ℂ)) (y : Domain n) :
    (∫ x, ‖k (x + y) - k x‖) ≤
      ‖y‖ * ∫ x, ‖fderiv ℝ k x‖ := by
  let K_x (x : Domain n) (t : ℝ) := ‖fderiv ℝ k (x + t • y)‖
  have hcont : Continuous (fun x : Domain n ↦ fderiv ℝ k x) :=
    (SchwartzMap.fderivCLM ℝ (Domain n) ℂ k).continuous
  have hi : Integrable (fun x : Domain n ↦ ‖fderiv ℝ k x‖) :=
    (SchwartzMap.fderivCLM ℝ (Domain n) ℂ k).integrable.norm
  have hpt (x : Domain n) : ‖k (x + y) - k x‖ ≤ ‖y‖ * ∫ t in (0 : ℝ)..1, K_x x t := by
    let f (t : ℝ) : ℂ := k (x + t • y)
    let f' (t : ℝ) : ℂ := (fderiv ℝ k (x + t • y)) y
    have hd (t : ℝ) : HasDerivAt f (f' t) t :=
      (k.differentiable _).hasFDerivAt.comp_hasDerivAt t
        (by simpa using (((hasDerivAt_id t).smul_const y).const_add x))
    have hcont' : Continuous f' := (hcont.comp (by fun_prop)).clm_apply continuous_const
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hd t) (hcont'.intervalIntegrable (0 : ℝ) 1)
    have hm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t ↦ f' t) (show (0 : ℝ) ≤ 1 by norm_num)
    rw [he] at hm
    simp only [f, one_smul, zero_smul, add_zero] at hm
    refine hm.trans ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hcont'.norm.intervalIntegrable 0 1)
      ((continuous_const.mul (hcont.comp (by fun_prop)).norm).intervalIntegrable _ _)
    intro t _
    rw [mul_comm]
    exact (fderiv ℝ k (x + t • y)).le_opNorm y
  let ν := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  have hshift (t : ℝ) : (∫ x, K_x x t) = ∫ x : Domain n, ‖fderiv ℝ k x‖ :=
    integral_add_right_eq_self (fun x : Domain n ↦ ‖fderiv ℝ k x‖) (t • y)
  have hprodcont : Continuous (fun z : Domain n × ℝ ↦ K_x z.1 z.2) :=
    (hcont.comp (continuous_fst.add (continuous_snd.smul continuous_const))).norm
  have hsections (t : ℝ) : Integrable (fun x : Domain n ↦ K_x x t)
      (volume : Measure (Domain n)) := hi.comp_add_right (t • y)
  have hprod : Integrable (fun z : Domain n × ℝ ↦ K_x z.1 z.2)
      ((volume : Measure (Domain n)).prod ν) := by
    apply (integrable_prod_iff' (hprodcont.aestronglyMeasurable)).mpr
    constructor
    · exact ae_of_all ν hsections
    · have he (t : ℝ) : (∫ x : Domain n, ‖K_x x t‖) =
          ∫ x : Domain n, ‖fderiv ℝ k x‖ := by
        simp_rw [Real.norm_of_nonneg (show 0 ≤ K_x _ t from norm_nonneg _)]
        exact hshift t
      simp only [he]
      exact integrable_const _
  calc
    _ ≤ ∫ x, ‖y‖ * ∫ t in (0 : ℝ)..1, K_x x t := by
      apply integral_mono
      · exact ((k.integrable.comp_add_right y).sub k.integrable).norm
      · simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
        exact hprod.integral_prod_left.const_mul _
      · exact hpt
    _ = _ := by
      simp only [integral_const_mul, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
      change ‖y‖ * (∫ x, ∫ t, K_x x t ∂ν) = _
      rw [integral_integral_swap hprod]
      simp [hshift, ν, Real.volume_Ioc]

private theorem cutoffKernel_translate_l1 (n : ℕ) {R : ℝ} (hR : 0 < R) (y : Domain n) :
    (∫ x, ‖cutoffKernel n hR (x + y) - cutoffKernel n hR x‖) ≤
      R * ‖y‖ * ∫ x, ‖fderiv ℝ (baseKernel n) x‖ := by
  simp only [cutoffKernel_apply n hR, smul_add, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hR.le _), integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (volume : Measure (Domain n))
    (fun z ↦ ‖baseKernel n (z + R • y) - baseKernel n z‖) R (hR := hR.le)]
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hR _).ne', one_mul]
  simpa only [norm_smul, Real.norm_of_nonneg hR.le] using
    schwartz_translate_l1 (baseKernel n) (R • y)

end Kernel
section Taylor
open scoped RealInnerProductSpace
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem rpow_difference_mul_le {a b q : ℝ}
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hab : b ≤ a) :
    (a ^ q - b ^ q) * b ≤ q * a ^ q * (a - b) := by
  by_cases hb0 : b = 0
  · subst b
    simp only [mul_zero, sub_zero]
    positivity
  obtain hab' | rfl := hab.lt_or_eq
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    obtain ⟨c, hc, hderiv⟩ :=
      exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
        (fun t ↦ q * t ^ (q - 1)) hab'
        (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr hq))
        (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hbpos.trans ht.1).ne'))
    have hce : q * c ^ (q - 1) * (a - b) = a ^ q - b ^ q :=
      (eq_div_iff (sub_ne_zero.mpr hab'.ne')).mp hderiv
    have hcpos : 0 < c := hbpos.trans hc.1
    rw [← hce]
    calc
      _ = q * (b * c ^ (q - 1)) * (a - b) := by ring
      _ ≤ q * (c * c ^ (q - 1)) * (a - b) := by gcongr; exact hc.1.le
      _ = q * c ^ q * (a - b) := by
        rw [mul_comm c, ← Real.rpow_add_one hcpos.ne', sub_add_cancel]
      _ ≤ _ := by
        gcongr
        exact hc.2.le
  · simp

private noncomputable def normGradient (q : ℝ) (x : E) : E :=
  ‖x‖ ^ q • x

private theorem normGradient_sub_le_of_le {q : ℝ} (hq : 0 ≤ q) {x y : E}
    (hyx : ‖y‖ ≤ ‖x‖) :
    ‖normGradient q x - normGradient q y‖ ≤ (q + 1) * ‖x‖ ^ q * ‖x - y‖ := by
  have hpow : ‖y‖ ^ q ≤ ‖x‖ ^ q := Real.rpow_le_rpow (norm_nonneg _) hyx hq
  rw [show normGradient q x - normGradient q y =
      ‖x‖ ^ q • (x - y) + (‖x‖ ^ q - ‖y‖ ^ q) • y by
        simp only [normGradient, smul_sub, sub_smul]; abel]
  calc
    _ ≤ ‖‖x‖ ^ q • (x - y)‖ + ‖(‖x‖ ^ q - ‖y‖ ^ q) • y‖ := norm_add_le _ _
    _ = ‖x‖ ^ q * ‖x - y‖ + (‖x‖ ^ q - ‖y‖ ^ q) * ‖y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (sub_nonneg.mpr hpow)]
    _ ≤ ‖x‖ ^ q * ‖x - y‖ + q * ‖x‖ ^ q * (‖x‖ - ‖y‖) :=
      add_le_add_right (rpow_difference_mul_le hq (norm_nonneg _) hyx) _
    _ ≤ ‖x‖ ^ q * ‖x - y‖ + q * ‖x‖ ^ q * ‖x - y‖ := by
      gcongr
      exact norm_sub_norm_le _ _
    _ = _ := by ring

private theorem normGradient_sub_le {q : ℝ} (hq : 0 ≤ q) (x y : E) :
    ‖normGradient q x - normGradient q y‖ ≤
      (q + 1) * max ‖x‖ ‖y‖ ^ q * ‖x - y‖ := by
  rcases le_total ‖y‖ ‖x‖ with hyx | hxy
  · rw [max_eq_left hyx]
    exact normGradient_sub_le_of_le hq hyx
  · rw [max_eq_right hxy, norm_sub_rev (normGradient q x), norm_sub_rev x]
    exact normGradient_sub_le_of_le hq hxy

private theorem norm_rpow_taylor {p : ℝ} (hp : 2 ≤ p) (x y : E) :
    ‖x + y‖ ^ p ≤ ‖x‖ ^ p + p * inner ℝ (normGradient (p - 2) x) y +
      p * (p - 1) * (‖x‖ + ‖y‖) ^ (p - 2) * ‖y‖ ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ ‖x + t • y‖ ^ p - p * inner ℝ (normGradient (p - 2) x) y * t
  let f' : ℝ → ℝ := fun t ↦
    p * inner ℝ (normGradient (p - 2) (x + t • y) - normGradient (p - 2) x) y
  have hD (t : ℝ) : HasDerivAt f (f' t) t := by
    have hg : HasDerivAt (fun t : ℝ ↦ x + t • y) y t := by
      simpa using (((hasDerivAt_id t).smul_const y).const_add x)
    have hd := (hasFDerivAt_norm_rpow (x + t • y) (by linarith : 1 < p)).comp_hasDerivAt t hg
    have hform : f' t =
        (p * ‖x + t • y‖ ^ (p - 2)) * inner ℝ (x + t • y) y -
          p * inner ℝ (normGradient (p - 2) x) y := by
      simp only [f', normGradient, inner_sub_left, real_inner_smul_left]
      ring
    rw [hform]
    simpa only [f, Function.comp_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
      smul_eq_mul, mul_one, Pi.sub_def, id_eq] using
      hd.sub ((hasDerivAt_id t).const_mul (p * inner ℝ (normGradient (p - 2) x) y))
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖f' t‖ ≤ p * (p - 1) * (‖x‖ + ‖y‖) ^ (p - 2) * ‖y‖ ^ 2 := by
    have hn : ‖t • y‖ ≤ ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    have hmax : max ‖x + t • y‖ ‖x‖ ≤ ‖x‖ + ‖y‖ :=
      max_le ((norm_add_le _ _).trans (add_le_add_right hn _))
        (le_add_of_nonneg_right (norm_nonneg _))
    have hgrad := normGradient_sub_le (sub_nonneg.mpr hp) (x + t • y) x
    rw [add_sub_cancel_left] at hgrad
    calc
      ‖f' t‖ ≤ p * (‖normGradient (p - 2) (x + t • y) - normGradient (p - 2) x‖ * ‖y‖) := by
        change ‖p * inner ℝ _ y‖ ≤ _
        rw [norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ p)]
        gcongr
        exact norm_inner_le_norm _ _
      _ ≤ p * (((p - 2 + 1) * max ‖x + t • y‖ ‖x‖ ^ (p - 2) * ‖t • y‖) * ‖y‖) := by
        gcongr
      _ ≤ p * (((p - 2 + 1) * (‖x‖ + ‖y‖) ^ (p - 2) * ‖y‖) * ‖y‖) := by
        have hp' : 0 ≤ p - 2 + 1 := by linarith
        gcongr
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ ↦ (hD t).hasDerivWithinAt) hbound
  simp only [f, one_smul, mul_one, zero_smul, add_zero, mul_zero, sub_zero, Real.norm_eq_abs] at h
  linarith [(abs_le.mp h).2]

end Taylor
section Holder
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

private theorem eLpNorm_rpow_div_exact {p : ℝ≥0∞} {t : ℝ} (ht : 0 < t)
    (u : X → E) :
    eLpNorm (fun x ↦ ‖u x‖ ^ t) (p / ENNReal.ofReal t) μ = (eLpNorm u p μ) ^ t := by
  rw [eLpNorm_norm_rpow _ ht, ENNReal.div_mul_cancel
    (by simp [ht.ne', not_le.mpr ht]) ENNReal.ofReal_ne_top]

private theorem rpow_product_memLp {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    {f : X → E} {g : X → F} (hf : MemLp f p μ) (hg : MemLp g p μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let h := fun x ↦ ‖f x‖ ^ a * ‖g x‖ ^ b
    MemLp h (p / ENNReal.ofReal (a + b)) μ ∧
      (eLpNorm h (p / ENNReal.ofReal (a + b)) μ).toReal ≤
        (eLpNorm f p μ).toReal ^ a * (eLpNorm g p μ).toReal ^ b := by
  dsimp only
  let P := p.toReal
  have hP : 0 < P := ENNReal.toReal_pos hp0 hp
  have hab : 0 < a + b := add_pos ha hb
  have htriple : Real.HolderTriple (P / a) (P / b) (P / (a + b)) :=
    ⟨by rw [inv_div, inv_div, inv_div, add_div], div_pos hP ha, div_pos hP hb⟩
  have hp_eq : ENNReal.ofReal P = p := ENNReal.ofReal_toReal hp
  letI : ENNReal.HolderTriple (p / ENNReal.ofReal a) (p / ENNReal.ofReal b)
      (p / ENNReal.ofReal (a + b)) := by
    simpa only [ENNReal.ofReal_div_of_pos ha, ENNReal.ofReal_div_of_pos hb,
      ENNReal.ofReal_div_of_pos hab, hp_eq] using htriple.ennrealOfReal
  have hf' : MemLp (fun x ↦ ‖f x‖ ^ a) (p / ENNReal.ofReal a) μ := by
    simpa only [ENNReal.toReal_ofReal ha.le] using hf.norm_rpow_div (ENNReal.ofReal a)
  have hg' : MemLp (fun x ↦ ‖g x‖ ^ b) (p / ENNReal.ofReal b) μ := by
    simpa only [ENNReal.toReal_ofReal hb.le] using hg.norm_rpow_div (ENNReal.ofReal b)
  refine ⟨hg'.mul' hf', ?_⟩
  have hh := eLpNorm_smul_le_mul_eLpNorm hg'.1 hf'.1
    (p := p / ENNReal.ofReal a) (q := p / ENNReal.ofReal b)
    (r := p / ENNReal.ofReal (a + b))
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hf'.eLpNorm_ne_top hg'.eLpNorm_ne_top) hh
  have hfa := eLpNorm_rpow_div_exact (p := p) (μ := μ) ha f
  have hgb := eLpNorm_rpow_div_exact (p := p) (μ := μ) hb g
  change (eLpNorm (fun x ↦ ‖f x‖ ^ a * ‖g x‖ ^ b)
    (p / ENNReal.ofReal (a + b)) μ).toReal ≤ _ at hreal
  simpa only [ENNReal.toReal_mul, hfa, hgb, ← ENNReal.toReal_rpow] using hreal

private theorem lp_power_integral {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (f : Lp E p μ) : ∫ x, ‖f x‖ ^ p.toReal ∂μ = ‖f‖ ^ p.toReal := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm hp0 hp,
    ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hp'.ne', Real.rpow_one]

end Holder

private theorem conjugate_exponents {p : ℝ≥0∞} (hp : p ≠ ⊤) (hP : 1 < p.toReal) :
    ENNReal.HolderConjugate (p / ENNReal.ofReal (p.toReal - 1)) p := by
  have h : Real.HolderConjugate (p.toReal / (p.toReal - 1)) p.toReal := by
    refine ⟨?_, by positivity, by linarith⟩
    rw [inv_div, ← one_div (p.toReal), ← add_div, sub_add_cancel, div_self (by linarith), inv_one]
  simpa only [ENNReal.ofReal_div_of_pos (sub_pos.mpr hP), ENNReal.ofReal_toReal hp,
    ENNReal.ofReal_one] using h.ennrealOfReal

private theorem dualGradient_memLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hP : 1 < p.toReal) (f : LebesgueLp n p) :
    MemLp (fun x ↦ star (normGradient (p.toReal - 2) (f x)))
      (p / ENNReal.ofReal (p.toReal - 1)) volume := by
  have h := (Lp.memLp f).norm_rpow_div (ENNReal.ofReal (p.toReal - 1))
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hP.le)] at h
  refine h.mono (by
    unfold normGradient
    exact (((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const _).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f)).star) (ae_of_all _ fun x ↦ ?_)
  rw [norm_star, normGradient, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (f x)) _),
    ← Real.rpow_add_one' (norm_nonneg (f x)) (by linarith : p.toReal - 2 + 1 ≠ 0)]
  rw [show p.toReal - 2 + 1 = p.toReal - 1 by ring]

private noncomputable def dualGradientLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hP : 1 < p.toReal) (f : LebesgueLp n p) : LebesgueLp n (p / ENNReal.ofReal (p.toReal - 1)) :=
  (dualGradient_memLp hP f).toLp _

private theorem dualGradientLp_sub_norm {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (hP : 2 < p.toReal) (f g : LebesgueLp n p) :
    ‖dualGradientLp (lt_trans one_lt_two hP) f -
      dualGradientLp (lt_trans one_lt_two hP) g‖ ≤
      (p.toReal - 1) * (‖f‖ + ‖g‖) ^ (p.toReal - 2) * ‖f - g‖ := by
  let P := p.toReal
  let q := p / ENNReal.ofReal (P - 1)
  have hP₁ : 1 < P := by linarith
  have hp₀ : p ≠ 0 := by
    intro hh
    have h0 : (1 : ℝ) < 0 := by simpa [P, hh] using hP₁
    linarith
  letI : ENNReal.HolderConjugate q p := conjugate_exponents hp hP₁
  letI : Fact (1 ≤ q) := ⟨ENNReal.HolderTriple.le q p 1⟩
  let u : Domain n → ℝ := fun x ↦ ‖f x‖ + ‖g x‖
  have hu : MemLp u p volume := (Lp.memLp f).norm.add (Lp.memLp g).norm
  have hu' : (eLpNorm u p volume).toReal ≤ ‖f‖ + ‖g‖ := by
    rw [toReal_eLpNorm hu.1]
    apply (lpNorm_add_le (Lp.memLp f).norm Fact.out).trans_eq
    simp only [lpNorm_norm, Lp.aestronglyMeasurable, Lp.norm_def,
      ← toReal_eLpNorm]
  have ⟨hr, hn⟩ := rpow_product_memLp hp₀ hp hu (Lp.memLp (f - g))
    (sub_pos.mpr hP) zero_lt_one
  have he : p.toReal - 2 + 1 = p.toReal - 1 := by ring
  simp only [he, Real.rpow_one] at hr hn
  let w : Domain n → ℝ := fun x ↦ (P - 1) * (‖u x‖ ^ (P - 2) * ‖(f - g) x‖)
  have hw : MemLp w q volume := hr.const_mul _
  have hbound : ‖dualGradientLp hP₁ f - dualGradientLp hP₁ g‖ ≤
      (eLpNorm w q volume).toReal := by
    rw [Lp.norm_def]
    apply ENNReal.toReal_mono hw.eLpNorm_ne_top
    apply eLpNorm_mono_ae
    filter_upwards [Lp.coeFn_sub (dualGradientLp hP₁ f) (dualGradientLp hP₁ g),
      (dualGradient_memLp hP₁ f).coeFn_toLp, (dualGradient_memLp hP₁ g).coeFn_toLp,
      Lp.coeFn_sub f g] with x h1 h2 h3 h4
    change _ ≤ ‖w x‖
    rw [h1]
    simp only [Pi.sub_apply]
    rw [show dualGradientLp hP₁ f x = _ from h2,
      show dualGradientLp hP₁ g x = _ from h3, ← star_sub, norm_star]
    refine (normGradient_sub_le (sub_nonneg.mpr hP.le) (f x) (g x)).trans ?_
    have hu0 : 0 ≤ u x := by dsimp [u]; positivity
    rw [Real.norm_of_nonneg (show 0 ≤ w x by dsimp [w]; positivity)]
    dsimp only [w]
    rw [h4, Real.norm_of_nonneg hu0, ← mul_assoc, he]
    have hm : max ‖f x‖ ‖g x‖ ≤ u x :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_trans (norm_nonneg _) (le_max_left _ _)) hm (sub_nonneg.mpr hP.le))
        (sub_nonneg.mpr hP₁.le))
      (norm_nonneg _)
  apply hbound.trans
  have hwp : (eLpNorm w q volume).toReal = (P - 1) *
      (eLpNorm (fun x ↦ ‖u x‖ ^ (P - 2) * ‖(f - g) x‖) q volume).toReal := by
    rw [toReal_eLpNorm hw.1, toReal_eLpNorm hr.1]
    have h := lpNorm_const_smul (p := q) (P - 1)
      (fun x ↦ ‖u x‖ ^ (P - 2) * ‖(f - g) x‖) volume
    change lpNorm w q volume = ‖P - 1‖ * _ at h
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hP₁.le)] at h
    exact h
  rw [hwp]
  calc
    _ ≤ (P - 1) * ((eLpNorm u p volume).toReal ^ (P - 2) * ‖f - g‖) := by
      gcongr
      exact hn
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr

private theorem dualGradientLp_translate {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (hP : 1 < p.toReal) (f : LebesgueLp n p) (y : Domain n) :
    letI : ENNReal.HolderConjugate (p / ENNReal.ofReal (p.toReal - 1)) p :=
      conjugate_exponents hp hP
    letI : Fact (1 ≤ p / ENNReal.ofReal (p.toReal - 1)) :=
      ⟨ENNReal.HolderTriple.le _ p 1⟩
    lpTranslate y (dualGradientLp hP f) = dualGradientLp hP (lpTranslate y f) := by
  let q := p / ENNReal.ofReal (p.toReal - 1)
  letI : ENNReal.HolderConjugate q p := conjugate_exponents hp hP
  letI : Fact (1 ≤ q) := ⟨ENNReal.HolderTriple.le q p 1⟩
  apply Lp.ext
  filter_upwards [lpTranslate_ae y (dualGradientLp hP f), lpTranslate_ae y f,
    (measurePreserving_sub_right (volume : Measure (Domain n)) y).quasiMeasurePreserving.ae
      (dualGradient_memLp hP f).coeFn_toLp,
    (dualGradient_memLp hP (lpTranslate y f)).coeFn_toLp] with x h1 h2 h3 h4
  change _ = dualGradientLp hP (lpTranslate y f) x
  rw [h1, show dualGradientLp hP (lpTranslate y f) x = _ from h4, h2]
  exact h3


private theorem lp_norm_rpow_increment {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (hP : 2 < p.toReal) (f g : LebesgueLp n p) :
    let q := p / ENNReal.ofReal (p.toReal - 1)
    letI : ENNReal.HolderConjugate q p := conjugate_exponents hp (lt_trans one_lt_two hP)
    letI : Fact (1 ≤ q) := ⟨ENNReal.HolderTriple.le q p 1⟩
    ‖f + g‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal +
      p.toReal * ‖lpBilinear (dualGradientLp (lt_trans one_lt_two hP) f) g‖ +
      p.toReal * (p.toReal - 1) * (‖f‖ + ‖g‖) ^ (p.toReal - 2) * ‖g‖ ^ 2 := by
  let P := p.toReal
  let q := p / ENNReal.ofReal (P - 1)
  have hP₁ : 1 < P := lt_trans one_lt_two hP
  have hp₀ : p ≠ 0 := by
    intro h
    have h0 : (1 : ℝ) < 0 := by simpa [P, h] using hP₁
    linarith
  letI : ENNReal.HolderConjugate q p := conjugate_exponents hp hP₁
  letI : Fact (1 ≤ q) := ⟨ENNReal.HolderTriple.le q p 1⟩
  let v := dualGradientLp hP₁ f
  change ‖f + g‖ ^ P ≤ ‖f‖ ^ P + P * ‖lpBilinear v g‖ +
    P * (P - 1) * (‖f‖ + ‖g‖) ^ (P - 2) * ‖g‖ ^ 2
  let u : Domain n → ℝ := fun x ↦ ‖f x‖ + ‖g x‖
  have hu : MemLp u p volume := (Lp.memLp f).norm.add (Lp.memLp g).norm
  have hu' : (eLpNorm u p volume).toReal ≤ ‖f‖ + ‖g‖ := by
    rw [toReal_eLpNorm hu.1]
    apply (lpNorm_add_le (Lp.memLp f).norm Fact.out).trans_eq
    simp only [lpNorm_norm, Lp.aestronglyMeasurable, Lp.norm_def, ← toReal_eLpNorm]
  let w : Domain n → ℝ := fun x ↦ ‖u x‖ ^ (P - 2) * ‖g x‖ ^ 2
  have hw0 (x) : 0 ≤ w x := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  have ⟨hw, hwle⟩ := rpow_product_memLp hp₀ hp hu (Lp.memLp g)
    (sub_pos.mpr hP) (by norm_num : (0 : ℝ) < 2)
  have he : p.toReal - 2 + 2 = p.toReal := by ring
  simp only [he, ENNReal.ofReal_toReal hp, ENNReal.div_self hp₀ hp,
    Real.rpow_two] at hw hwle
  have hinterr : (∫ x, w x) ≤ (‖f‖ + ‖g‖) ^ (P - 2) * ‖g‖ ^ 2 := by
    rw [← show lpNorm w 1 volume = ∫ x, w x by
      rw [lpNorm_one_eq_integral_norm hw.1]
      exact integral_congr_ae (ae_of_all _ fun x ↦ Real.norm_of_nonneg (hw0 x))]
    rw [← toReal_eLpNorm hw.1]
    refine hwle.trans ?_
    rw [← Lp.norm_def]
    gcongr
  have hintpow (b : LebesgueLp n p) : Integrable (fun x ↦ ‖b x‖ ^ P) := by
    have hh := (Lp.memLp b).norm_rpow_div p
    rwa [ENNReal.div_self hp₀ hp, memLp_one_iff_integrable] at hh
  have hintvg : Integrable (fun x ↦ v x * g x) :=
    memLp_one_iff_integrable.mp ((Lp.memLp g).mul' (Lp.memLp v))
  have hintre : Integrable (fun x ↦ (v x * g x).re) :=
    Complex.reCLM.integrable_comp hintvg
  have hpt : ∀ᵐ x ∂(volume : Measure (Domain n)), ‖(f + g) x‖ ^ P ≤
      ‖f x‖ ^ P + P * (v x * g x).re + P * (P - 1) * w x := by
    filter_upwards [Lp.coeFn_add f g, (dualGradient_memLp hP₁ f).coeFn_toLp] with x hx hv
    have hc : inner ℝ (normGradient (P - 2) (f x)) (g x) = (v x * g x).re := by
      rw [show v x = star (normGradient (P - 2) (f x)) from hv,
        real_inner_eq_re_inner ℂ]
      change (g x * star (normGradient (P - 2) (f x))).re = _
      rw [mul_comm]
    rw [hx, Pi.add_apply, ← hc]
    simpa only [w, u, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      mul_assoc] using norm_rpow_taylor hP.le (f x) (g x)
  have hh := integral_mono_ae (hintpow (f + g))
    (((hintpow f).add (hintre.const_mul P)).add
      ((memLp_one_iff_integrable.mp hw).const_mul (P * (P - 1)))) hpt
  have ha := integral_add ((hintpow f).add (hintre.const_mul P))
    ((memLp_one_iff_integrable.mp hw).const_mul (P * (P - 1)))
  have hb := integral_add (hintpow f) (hintre.const_mul P)
  simp only [Pi.add_apply] at hh ha hb
  have hre : (∫ z, (v z * g z).re) = (∫ z, v z * g z).re :=
    Complex.reCLM.integral_comp_comm hintvg
  rw [lp_power_integral hp₀ hp, ha, hb, lp_power_integral hp₀ hp,
    integral_const_mul, integral_const_mul, hre, ← lpBilinear_apply] at hh
  refine hh.trans ?_
  have h0 : 0 ≤ P := by linarith
  have h1 : 0 ≤ P - 1 := by linarith
  have hlinear := mul_le_mul_of_nonneg_left (Complex.re_le_norm (lpBilinear v g)) h0
  have hquadratic := mul_le_mul_of_nonneg_left hinterr (mul_nonneg h0 h1)
  rw [← mul_assoc] at hquadratic
  exact add_le_add (add_le_add_right hlinear (‖f‖ ^ P)) hquadratic


section DyadicKernel

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem dyadic_cutoff_convolution (hp : p ≠ ⊤)
    {u : TemperedDistribution (Domain n) ℂ} {j : ℕ} {b : LebesgueLp n p}
    {c : ℂ} (hb : Lp.toTemperedDistribution b = c • dyadicBlock j u)
    {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hs : (dyadicSymbol n j * cutSymbol n R) = z • dyadicSymbol n j) :
    lpConvolution hp (cutoffKernel n hR).integrable b = z • b := by
  let T := Lp.toTemperedDistributionCLM ℂ (volume : Measure (Domain n)) p
  have hT : Injective T :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ))
  apply hT
  rw [map_smul]
  simp only [T, Lp.toTemperedDistributionCLM_apply]
  rw [lpConvolution_multiplier]
  have hFourier : 𝓕 (cutoffKernel n hR) = scaledCutoffSchwartz n hR :=
    FourierTransform.fourier_fourierInv_eq _
  have hsym : (⇑(𝓕 (cutoffKernel n hR) : 𝓢(Domain n, ℂ)) : Domain n → ℂ) = cutSymbol n R := by
    rw [hFourier]
    exact funext (scaledCutoffSchwartz_apply n hR)
  rw [hsym, hb, map_smul, dyadicBlock,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (symbol_growth n j) (cutSymbol_growth n R), hs]
  rw [TemperedDistribution.fourierMultiplierCLM_smul (symbol_growth n j)]
  simp only [ContinuousLinearMap.smul_apply, smul_comm c z]

private theorem dyadic_cutoff_reproduce (hp : p ≠ ⊤)
    {u : TemperedDistribution (Domain n) ℂ} {j : ℕ} {b : LebesgueLp n p} {c : ℂ}
    (hb : Lp.toTemperedDistribution b = c • dyadicBlock j u) :
    lpConvolution hp (cutoffKernel n (show 0 < 2 * (2 : ℝ) ^ j by positivity)).integrable b = b := by
  refine (dyadic_cutoff_convolution hp hb (by positivity) (z := 1) ?_).trans (one_smul ℂ b)
  ext x : 1
  simp only [Pi.mul_apply, Pi.smul_apply]
  by_cases h : 2 * (2 : ℝ) ^ j ≤ ‖x‖
  · simp [dyadicSymbol_zero_upper h]
  · simp [cutSymbol_one (by positivity) (le_of_not_ge h)]

private theorem dyadic_cutoff_cancel (hp : p ≠ ⊤)
    {u : TemperedDistribution (Domain n) ℂ} {j : ℕ} {b : LebesgueLp n p} {c : ℂ}
    (hb : Lp.toTemperedDistribution b = c • dyadicBlock j u) (hj : j ≠ 0) :
    lpConvolution hp (cutoffKernel n (show 0 < (2 : ℝ) ^ j / 4 by positivity)).integrable b = 0 := by
  rw [← zero_smul ℂ b]
  apply dyadic_cutoff_convolution hp hb (by positivity)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  ext x : 1
  simp only [Pi.mul_apply, Pi.smul_apply]
  by_cases h : ‖x‖ ≤ (2 : ℝ) ^ i
  · simp [dyadicSymbol_zero_lower h]
  · have h' : 2 * ((2 : ℝ) ^ (i + 1) / 4) ≤ ‖x‖ := by rw [pow_succ]; linarith
    simp [cutSymbol_zero (by positivity) h']

private theorem dyadic_lp_translate (hp : p ≠ ⊤)
    {u : TemperedDistribution (Domain n) ℂ} {j : ℕ} {b : LebesgueLp n p} {c : ℂ}
    (hb : Lp.toTemperedDistribution b = c • dyadicBlock j u) (y : Domain n) :
    ‖lpTranslate y b - b‖ ≤
      (2 * ∫ x, ‖fderiv ℝ (baseKernel n) x‖) * (2 : ℝ) ^ j * ‖y‖ * ‖b‖ := by
  have h := lpTranslate_bound_of_convolution hp (cutoffKernel n
    (show 0 < 2 * (2 : ℝ) ^ j by positivity)).integrable b y
    (dyadic_cutoff_reproduce hp hb)
  refine h.trans ?_
  simp only [sub_eq_add_neg]
  have h' := cutoffKernel_translate_l1 n
    (show 0 < 2 * (2 : ℝ) ^ j by positivity) (-y)
  exact (mul_le_mul_of_nonneg_right h' (norm_nonneg b)).trans_eq (by rw [norm_neg]; ring)

end DyadicKernel

private noncomputable def dyadicAverage (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (dyadicAverage a j + a j) / 2

private theorem dyadicAverage_formula (a : ℕ → ℝ) (j : ℕ) :
    dyadicAverage a j = (∑ i ∈ Finset.range j, (2 : ℝ) ^ i * a i) / (2 : ℝ) ^ j := by
  induction j with
  | zero => simp [dyadicAverage]
  | succ j ih =>
    rw [dyadicAverage, Finset.sum_range_succ, ih, pow_succ]
    field_simp

private theorem dyadicAverage_sq_le (a : ℕ → ℝ) (j : ℕ) :
    dyadicAverage a j ^ 2 ≤ dyadicAverage (fun i ↦ a i ^ 2) j := by
  induction j with
  | zero => simp [dyadicAverage]
  | succ j ih =>
    simp only [dyadicAverage]
    nlinarith [sq_nonneg (dyadicAverage a j - a j)]

-- The extra weighted sum of squares absorbs the cross term at the next index.
private theorem dyadic_increment_invariant (x a : ℕ → ℝ) (N : ℕ) (p β : ℝ)
    (hp : 0 < p) (hβ : 0 ≤ β) (hx0 : x 0 = 0)
    (hstep : ∀ j < N, (x (j + 1)) ^ p ≤ (x j) ^ p +
      β * (a j ^ 2 + a j * dyadicAverage a j)) :
    ∀ j ≤ N, (x j) ^ p + β * dyadicAverage (fun i ↦ a i ^ 2) j ≤
      2 * β * ∑ i ∈ Finset.range j, a i ^ 2 := by
  intro j
  induction j with
  | zero => simp [hx0, Real.zero_rpow hp.ne', dyadicAverage]
  | succ j ih =>
    intro hj
    have hstep' := hstep j (by omega)
    have ih' := ih (by omega)
    have hcross : 2 * (a j * dyadicAverage a j) ≤
        a j ^ 2 + dyadicAverage (fun i ↦ a i ^ 2) j := by
      nlinarith [sq_nonneg (a j - dyadicAverage a j), dyadicAverage_sq_le a j]
    have hcost : a j ^ 2 + a j * dyadicAverage a j +
        dyadicAverage (fun i ↦ a i ^ 2) (j + 1) ≤
        2 * a j ^ 2 + dyadicAverage (fun i ↦ a i ^ 2) j := by
      rw [dyadicAverage]
      linarith
    have hr := mul_le_mul_of_nonneg_left hcost hβ
    rw [Finset.sum_range_succ]
    nlinarith only [ih', hstep', hr]

private theorem dyadic_increment_bound (x a : ℕ → ℝ) (N : ℕ) {p K M : ℝ}
    (hp : 2 ≤ p) (hK : 0 ≤ K) (hx0 : x 0 = 0)
    (hM : ∃ j ≤ N, x j = M)
    (hstep : ∀ j < N, (x (j + 1)) ^ p ≤ (x j) ^ p +
      K * M ^ (p - 2) * (a j ^ 2 + a j * dyadicAverage a j)) :
    M ≤ Real.sqrt (2 * K * ∑ i ∈ Finset.range N, a i ^ 2) := by
  by_cases hMpos : 0 < M
  · obtain ⟨j, hj, hjM⟩ := hM
    let β := K * M ^ (p - 2)
    have hβ : 0 ≤ β := mul_nonneg hK (Real.rpow_nonneg hMpos.le _)
    have hi := dyadic_increment_invariant x a N p β (by linarith) hβ hx0 hstep j hj
    rw [hjM] at hi
    have hnon : ∀ i, 0 ≤ dyadicAverage (fun t ↦ a t ^ 2) i := by
      intro i
      induction i with
      | zero => simp [dyadicAverage]
      | succ i ih => rw [dyadicAverage]; positivity
    have hsum : ∑ i ∈ Finset.range j, a i ^ 2 ≤ ∑ i ∈ Finset.range N, a i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun _ _ _ ↦ sq_nonneg _)
    have h : M ^ p ≤ 2 * β * ∑ i ∈ Finset.range N, a i ^ 2 := calc
      _ ≤ M ^ p + β * dyadicAverage (fun i ↦ a i ^ 2) j :=
        le_add_of_nonneg_right (mul_nonneg hβ (hnon _))
      _ ≤ _ := hi
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    have he : M ^ p = M ^ 2 * M ^ (p - 2) := by
      rw [← Real.rpow_natCast M 2, ← Real.rpow_add hMpos]
      congr 1
      norm_num
    rw [he, show 2 * β * (∑ i ∈ Finset.range N, a i ^ 2) =
      (2 * K * (∑ i ∈ Finset.range N, a i ^ 2)) * M ^ (p - 2) by dsimp [β]; ring] at h
    exact Real.le_sqrt_of_sq_le (le_of_mul_le_mul_right h (Real.rpow_pos_of_pos hMpos _))
  · exact (le_of_not_gt hMpos).trans (Real.sqrt_nonneg _)


private theorem finite_synthesis_strict (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (hP : 2 < p.toReal) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : TemperedDistribution (Domain n) ℂ) (blocks : ℕ → LebesgueLp n p),
        (∀ j, Lp.toTemperedDistribution (blocks j) = dyadicBlock j u) →
        ∀ s : Finset ℕ,
          ‖∑ j ∈ s, blocks j‖ ≤ C * Real.sqrt (∑ j ∈ s, ‖blocks j‖ ^ 2) := by
  let P := p.toReal
  have hP₁ : 1 < P := lt_trans one_lt_two hP
  have hP₀ : 0 < P := by linarith
  let q := p / ENNReal.ofReal (P - 1)
  letI : ENNReal.HolderConjugate q p := conjugate_exponents hp hP₁
  letI : Fact (1 ≤ q) := ⟨ENNReal.HolderTriple.le q p 1⟩
  let A : ℝ := ∫ y, ‖baseKernel n y‖ * ‖y‖
  let B : ℝ := 2 * ∫ y, ‖fderiv ℝ (baseKernel n) y‖
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ by positivity
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ norm_nonneg _)
  let K₁ := P * (P - 1) * 3 ^ (P - 2)
  let K₂ := P * (P - 1) * 2 ^ (P - 2) * B * (4 * A)
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  let K := K₁ + K₂ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.sqrt (2 * K), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro u blocks hb s
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
  classical
  let b (j : ℕ) := if j ∈ s then blocks j else 0
  have hb' (j : ℕ) : ∃ c : ℂ, Lp.toTemperedDistribution (b j) = c • dyadicBlock j u := by
    by_cases hj : j ∈ s
    · exact ⟨1, by simp [b, hj, hb]⟩
    · refine ⟨0, ?_⟩
      simp only [b, if_neg hj]
      calc
        _ = 0 := (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Domain n)) p).map_zero
        _ = _ := (zero_smul ℂ (dyadicBlock j u)).symm
  let F (j : ℕ) := ∑ i ∈ Finset.range j, b i
  let a (j : ℕ) := ‖b j‖
  let x (j : ℕ) := ‖F j‖
  have hF (j : ℕ) : F (j + 1) = F j + b j := Finset.sum_range_succ _ _
  have hx0 : x 0 = 0 := by simp [x, F]
  let S := (Finset.range (N + 1)).image x
  have hS : S.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, by simp, hx0⟩⟩
  let M := S.max' hS
  have hM : ∃ j ≤ N, x j = M := by
    obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp (S.max'_mem hS)
    exact ⟨j, by simpa using hj, hj'⟩
  have hx (j : ℕ) (hj : j ≤ N) : x j ≤ M :=
    S.le_max' _ (Finset.mem_image.mpr ⟨j, by simpa using hj, rfl⟩)
  have hM0 : 0 ≤ M := by rw [← hx0]; exact hx 0 (Nat.zero_le _)
  have ha (j : ℕ) (hj : j < N) : a j ≤ 2 * M := calc
    _ = ‖F (j + 1) - F j‖ := by rw [hF, add_sub_cancel_left]
    _ ≤ x (j + 1) + x j := norm_sub_le _ _
    _ ≤ 2 * M := by linarith [hx (j + 1) (by omega), hx j hj.le]
  let L (j : ℕ) := ∑ i ∈ Finset.range j, (2 : ℝ) ^ i * a i
  have hL (j) : 0 ≤ L j := Finset.sum_nonneg fun _ _ ↦ by dsimp [a]; positivity
  -- The cutoff reproducing each block bounds its translation difference at scale 2 ^ i.
  have hshift (j : ℕ) (y : Domain n) : ‖lpTranslate y (F j) - F j‖ ≤ B * ‖y‖ * L j := by
    change ‖lpTranslate y (∑ i ∈ Finset.range j, b i) - ∑ i ∈ Finset.range j, b i‖ ≤ _
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    unfold L
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨c, hc⟩ := hb' i
    exact (dyadic_lp_translate hp hc y).trans_eq (by dsimp [a, B]; ring)
  -- The low-frequency cutoff annihilates the new block. Its first moment contributes
  -- a factor proportional to 2 ^ (-j), giving the geometric weights in dyadicAverage.
  have hpair (j : ℕ) (hj : j < N) :
      P * ‖lpBilinear (dualGradientLp hP₁ (F j)) (b j)‖ ≤
        K₂ * M ^ (P - 2) * (a j * dyadicAverage a j) := by
    by_cases hj0 : j = 0
    · subst j
      have hv : dualGradientLp hP₁ (F 0) = 0 := by
        apply Lp.ext
        filter_upwards [(dualGradient_memLp hP₁ (F 0)).coeFn_toLp,
          Lp.coeFn_zero ℂ p (volume : Measure (Domain n)),
          Lp.coeFn_zero ℂ q (volume : Measure (Domain n))] with z hz h0 h0'
        have hf0 : F 0 = 0 := by simp [F]
        change dualGradientLp hP₁ (F 0) z = (0 : LebesgueLp n q) z
        have he : dualGradientLp hP₁ (F 0) z = star (normGradient (P - 2) (F 0 z)) := hz
        rw [he, hf0, h0, h0']
        simp [normGradient]
      simp [hv, dyadicAverage]
    let R : ℝ := (2 : ℝ) ^ j / 4
    have hR : 0 < R := by dsimp [R]; positivity
    let D := (P - 1) * (2 * M) ^ (P - 2) * B * L j
    let v := dualGradientLp hP₁ (F j)
    have hv (y : Domain n) : ‖v - lpTranslate (-y) v‖ ≤ D * ‖y‖ := by
      dsimp only [v]
      rw [dualGradientLp_translate hp hP₁, norm_sub_rev]
      refine (dualGradientLp_sub_norm hp hP (lpTranslate (-y) (F j)) (F j)).trans ?_
      rw [LinearIsometry.norm_map]
      calc
        _ ≤ (P - 1) * (2 * M) ^ (P - 2) * (B * ‖-y‖ * L j) := by
          have hh : ‖F j‖ + ‖F j‖ ≤ 2 * M := by linarith [hx j hj.le]
          have hs := hshift j (-y)
          gcongr
        _ = _ := by rw [norm_neg]; dsimp [D]; ring
    obtain ⟨c, hc⟩ := hb' j
    have hm : Integrable (fun y ↦ ‖cutoffKernel n hR y‖ * ‖y‖) := by
      simpa only [pow_one, mul_comm] using (cutoffKernel n hR).integrable_pow_mul volume 1
    have hcanc := lpBilinear_cancellation hp (cutoffKernel n hR).integrable
      (cutoffKernel_integral n hR) hm v (b j) hv (dyadic_cutoff_cancel hp hc hj0)
    rw [cutoffKernel_moment] at hcanc
    calc
      _ ≤ P * (D * ‖b j‖ * (R⁻¹ * A)) := mul_le_mul_of_nonneg_left hcanc hP₀.le
      _ = _ := by
        rw [dyadicAverage_formula]
        change _ = K₂ * M ^ (P - 2) * (a j * (L j / (2 : ℝ) ^ j))
        dsimp only [D, R, K₂, a]
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hM0]
        field_simp
        <;> ring
  -- Taylor expansion controls the norm increment by the pairing and a quadratic remainder.
  have hstep (j : ℕ) (hj : j < N) : x (j + 1) ^ P ≤ x j ^ P +
      K * M ^ (P - 2) * (a j ^ 2 + a j * dyadicAverage a j) := by
    have hi := lp_norm_rpow_increment hp hP (F j) (b j)
    have hrem : P * (P - 1) * (‖F j‖ + ‖b j‖) ^ (P - 2) * ‖b j‖ ^ 2 ≤
        K₁ * M ^ (P - 2) * a j ^ 2 := by
      have hsum : ‖F j‖ + ‖b j‖ ≤ 3 * M := by linarith [hx j hj.le, ha j hj]
      dsimp [K₁, a]
      have hh := Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _))
        hsum (sub_nonneg.mpr hP.le)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hM0] at hh
      calc
        _ ≤ (P * (P - 1) * (3 ^ (P - 2) * M ^ (P - 2))) * ‖b j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hh (mul_nonneg hP₀.le (by linarith))) (sq_nonneg _)
        _ = _ := by ring
    have hav : 0 ≤ dyadicAverage a j := by
      rw [dyadicAverage_formula]
      exact div_nonneg (hL j) (by positivity)
    have h₁ : K₁ ≤ K := by dsimp [K]; linarith
    have h₂ : K₂ ≤ K := by dsimp [K]; linarith
    rw [show x (j + 1) = ‖F j + b j‖ from congrArg norm (hF j)]
    change ‖F j + b j‖ ^ P ≤ ‖F j‖ ^ P + _
    calc
      _ ≤ _ := hi
      _ ≤ ‖F j‖ ^ P + K₂ * M ^ (P - 2) * (a j * dyadicAverage a j) +
          K₁ * M ^ (P - 2) * a j ^ 2 := by
        exact add_le_add (add_le_add_right (hpair j hj) _) hrem
      _ ≤ _ := by
        have hma : 0 ≤ M ^ (P - 2) := Real.rpow_nonneg hM0 _
        have hja : 0 ≤ a j := norm_nonneg _
        have h₁' := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h₁ hma) (sq_nonneg (a j))
        have h₂' := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h₂ hma) (mul_nonneg hja hav)
        rw [mul_add]
        linarith only [h₁', h₂']
  have hnorm : ‖∑ j ∈ s, blocks j‖ = x N := by
    congr 1
    change _ = ∑ j ∈ Finset.range N, if j ∈ s then blocks j else 0
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨hN h, h⟩, And.right⟩
  have henergy : (∑ i ∈ Finset.range N, a i ^ 2) = ∑ j ∈ s, ‖blocks j‖ ^ 2 := by
    simp only [a, b, apply_ite norm, norm_zero, ite_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h ↦ ⟨hN h, h⟩⟩
  rw [hnorm, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * K), ← henergy]
  exact (hx N le_rfl).trans (dyadic_increment_bound x a N hP.le hK.le hx0 hM hstep)

end StrictSynthesis

private theorem finite_synthesis (n : ℕ) (p : ℝ≥0∞) (hp : 2 ≤ p) (hp' : p < ⊤)
    [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : TemperedDistribution (Domain n) ℂ) (blocks : ℕ → LebesgueLp n p),
        (∀ j, Lp.toTemperedDistribution (blocks j) = dyadicBlock j u) →
        ∀ s : Finset ℕ,
          ‖∑ j ∈ s, blocks j‖ ≤ C * Real.sqrt (∑ j ∈ s, ‖blocks j‖ ^ 2) := by
  by_cases hp2 : p = 2
  · subst p
    exact ⟨2, by norm_num, finite_synthesis_two n⟩
  · have hpstrict : 2 < p := lt_of_le_of_ne hp (Ne.symm hp2)
    have hr : (2 : ℝ) < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal (by simp : (2 : ℝ≥0∞) ≠ ⊤)
        hp'.ne).2 hpstrict
    exact finite_synthesis_strict n p hp'.ne hr

private theorem sum_symbols (n N : ℕ) (x : Domain n) :
    ∑ j ∈ Finset.range (N + 1), dyadicSymbol n j x =
      Complex.ofReal (cutoff n (((2 : ℝ) ^ N)⁻¹ • x)) := by
  induction N with
  | zero => simp [dyadicSymbol]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, dyadicSymbol, Complex.ofReal_sub]
    abel

private theorem seminorm_of_vanishing_multiplier {n : ℕ} {h : Domain n → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) {B : ℕ → ℝ} (hB : ∀ i x, ‖iteratedFDeriv ℝ i h x‖ ≤ B i)
    {R : ℝ} (hR : 0 < R) (hzero : ∀ x, ‖x‖ < R → h x = 0)
    {f g : 𝓢(Domain n, ℂ)} (hg : ∀ x, g x = h x • f x) (k j : ℕ) :
    SchwartzMap.seminorm ℝ k j g ≤
      (∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * B i * SchwartzMap.seminorm ℝ (k + 1) (j - i) f) / R := by
  have hB0 (i : ℕ) : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
  have hK : 0 ≤ ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * B i * SchwartzMap.seminorm ℝ (k + 1) (j - i) f :=
    Finset.sum_nonneg fun i _ ↦ by have := hB0 i; positivity
  refine SchwartzMap.seminorm_le_bound ℝ k j g (div_nonneg hK hR.le) fun x ↦ ?_
  rw [show ⇑g = fun y ↦ h y • f y from funext hg]
  rcases lt_or_ge ‖x‖ R with hx | hx
  · have hloc : (fun y ↦ h y • f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
      simp [hzero y (mem_ball_zero_iff.1 hy)]
    rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero,
      mul_zero]
    exact div_nonneg hK hR.le
  · refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le hh (f.smooth ⊤) x
      (by exact_mod_cast le_top)) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdecay : ‖x‖ ^ k * ‖iteratedFDeriv ℝ (j - i) f x‖ ≤
        SchwartzMap.seminorm ℝ (k + 1) (j - i) f / R := by
      rw [le_div_iff₀ hR]
      calc
        _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ (j - i) f x‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_left hx (by positivity)
        _ = ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (j - i) f x‖ := by ring
        _ ≤ _ := SchwartzMap.le_seminorm ℝ (k + 1) (j - i) f x
    calc
      _ = (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i h x‖ *
          (‖x‖ ^ k * ‖iteratedFDeriv ℝ (j - i) f x‖) := by ring
      _ ≤ (j.choose i : ℝ) * B i *
          (SchwartzMap.seminorm ℝ (k + 1) (j - i) f / R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hB i x) (Nat.cast_nonneg _)) hdecay
          (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hB0 i))
      _ = _ := by ring

private theorem cutoff_converges {n : ℕ} (f : 𝓢(Domain n, ℂ)) :
    Tendsto (fun R : ℝ ↦ SchwartzMap.smulLeftCLM ℂ
      (fun x : Domain n ↦ Complex.ofReal (cutoff n (R⁻¹ • x))) f) atTop (𝓝 f) := by
  let h : Domain n → ℝ := fun x ↦ 1 - cutoff n x
  have hh : ContDiff ℝ (⊤ : ℕ∞) h := contDiff_const.sub (cutoff n).contDiff
  have hbound (i : ℕ) : ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ i h x‖ ≤ B := by
    let g := fun x : Domain n ↦ ‖iteratedFDeriv ℝ i (⇑(cutoff n)) x‖
    have hg : Continuous g :=
      ((cutoff n).contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    obtain ⟨x₀, hx₀⟩ := hg.exists_forall_ge_of_hasCompactSupport
      (((cutoff n).hasCompactSupport.iteratedFDeriv i).norm)
    refine ⟨1 + g x₀, fun x ↦ ?_⟩
    change ‖iteratedFDeriv ℝ i ((fun _ : Domain n ↦ (1 : ℝ)) - ⇑(cutoff n)) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply (contDiffAt_const (c := (1 : ℝ)))
      (cutoff n).contDiffAt]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hx₀ x))
    cases i with
    | zero => simp
    | succ i => simp [iteratedFDeriv_succ_const]
  choose B hB using hbound
  rw [(schwartz_withSeminorms ℝ (Domain n) ℂ).tendsto_nhds]
  rintro ⟨k, j⟩ ε hε
  let K : ℝ := ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * B i * SchwartzMap.seminorm ℝ (k + 1) (j - i) f
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (K / ε)] with R hR hKR
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  rw [SchwartzMap.schwartzSeminormFamily_apply, ← map_neg_eq_map, neg_sub]
  refine (seminorm_of_vanishing_multiplier
    (h := fun y : Domain n ↦ h (R⁻¹ • y))
    (hh.comp (contDiff_const_smul _)) (B := B) (f := f) ?_ hR0 ?_ ?_ k j).trans_lt ?_
  · intro i x
    rw [iteratedFDeriv_comp_const_smul R⁻¹ (hh.of_le (by exact_mod_cast le_top)), norm_smul]
    have hscale : ‖R⁻¹ ^ i‖ ≤ 1 := by
      rw [norm_pow, norm_inv, Real.norm_of_nonneg hR0.le]
      exact pow_le_one₀ (inv_nonneg.mpr hR0.le) (inv_le_one_of_one_le₀ hR)
    exact (mul_le_mul_of_nonneg_right hscale (norm_nonneg _)).trans
      (by simpa using hB i (R⁻¹ • x))
  · intro x hx
    have hx' : ‖R⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le),
        inv_mul_le_iff₀ hR0, mul_one]
      exact hx.le
    have hxc : R⁻¹ • x ∈ Metric.closedBall (0 : Domain n) (cutoff n).rIn := by
      simpa [cutoff, Metric.mem_closedBall, dist_zero_right] using hx'
    simp [h, (cutoff n).one_of_mem_closedBall hxc]
  · intro x
    have hR' := scaled_cutoff_growth n R⁻¹
    have he :
        SchwartzMap.smulLeftCLM ℂ (fun y : Domain n ↦
          Complex.ofReal (cutoff n (R⁻¹ • y))) f =
        SchwartzMap.smulLeftCLM ℂ (fun y : Domain n ↦ cutoff n (R⁻¹ • y)) f := by
      simpa only [RCLike.ofReal_eq_complex_ofReal] using
        SchwartzMap.smulLeftCLM_ofReal ℂ hR' f
    rw [SchwartzMap.sub_apply, he, SchwartzMap.smulLeftCLM_apply_apply hR']
    simp [h, sub_smul]
  · change K / R < ε
    rw [div_lt_iff₀ hR0, mul_comm ε]
    exact (div_lt_iff₀ hε).mp hKR

private theorem reconstruct_tested {n : ℕ} (u : TemperedDistribution (Domain n) ℂ)
    (g : 𝓢(Domain n, ℂ)) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, dyadicBlock j u g) atTop (𝓝 (u g)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hsum (N : ℕ) : (∑ j ∈ Finset.range (N + 1), dyadicBlock j u g) =
      TemperedDistribution.fourierMultiplierCLM ℂ
        (fun x : Domain n ↦ Complex.ofReal (cutoff n (((2 : ℝ) ^ N)⁻¹ • x))) u g := by
    simp only [dyadicBlock]
    rw [← _root_.sum_apply, ← _root_.sum_apply,
      ← TemperedDistribution.fourierMultiplierCLM_sum ℂ (fun j _ ↦ symbol_growth n j)]
    exact congrArg (fun m ↦ TemperedDistribution.fourierMultiplierCLM ℂ m u g)
      (funext (sum_symbols n N))
  simp_rw [hsum, TemperedDistribution.fourierMultiplierCLM_apply_apply]
  have h := (cutoff_converges (𝓕⁻ g)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
  let V : 𝓢(Domain n, ℂ) → ℂ := fun v ↦ u (𝓕 v)
  have hV : Continuous V := u.continuous.comp (fourierCLM ℂ 𝓢(Domain n, ℂ)).continuous
  have hlim := (hV.tendsto (𝓕⁻ g)).comp h
  have hVg : V (𝓕⁻ g) = u g := by simp [V]
  rw [hVg] at hlim
  exact hlim

theorem OMA.solution : type_of% @OMA.S_mo_326162.main := by
  intro n p hp hp'
  letI : Fact (1 ≤ p) := ⟨le_trans (by norm_num) hp⟩
  obtain ⟨C, hC, hsynth⟩ := finite_synthesis n p hp hp'
  refine ⟨C, hC, fun u blocks hblocks ↦ ?_⟩
  obtain ⟨heq, hsq⟩ := hblocks
  have hs := hsynth u blocks heq
  have hsum : Summable blocks := by
    refine summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hsq ((ε / C) ^ 2) (by positivity)
    refine ⟨s, fun t ht ↦ (hsynth u blocks heq t).trans_lt ?_⟩
    have htail := hs t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖blocks j‖)] at htail
    have htail' : Real.sqrt (∑ j ∈ t, ‖blocks j‖ ^ 2) < ε / C := by
      rw [← Real.sqrt_sq (div_nonneg hε.le hC.le)]
      exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖blocks j‖) htail
    calc
      _ < C * (ε / C) := mul_lt_mul_of_pos_left htail' hC
      _ = ε := by field_simp
  refine ⟨∑' j, blocks j, ?_, ?_⟩
  · let T := Lp.toTemperedDistributionCLM ℂ (volume : Measure (Domain n)) p
    have hT : Tendsto (fun N : ℕ ↦ T (∑ j ∈ Finset.range N, blocks j)) atTop
        (𝓝 (T (∑' j, blocks j))) := T.continuous.tendsto _ |>.comp hsum.hasSum.tendsto_sum_nat
    ext g
    have hg := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hT g
    have hseq : (fun N : ℕ ↦ (T (∑ j ∈ Finset.range N, blocks j)) g) =
        fun N : ℕ ↦ ∑ j ∈ Finset.range N, dyadicBlock j u g := by
      funext N
      simp only [map_sum, _root_.sum_apply, T,
        Lp.toTemperedDistributionCLM_apply, heq]
    exact tendsto_nhds_unique (hseq ▸ hg) (reconstruct_tested u g)
  · refine le_of_tendsto' hsum.hasSum.tendsto_sum_nat.norm fun N ↦ (hs _).trans ?_
    gcongr
    exact hsq.sum_le_tsum (Finset.range N) (fun j _ ↦ sq_nonneg ‖blocks j‖)
