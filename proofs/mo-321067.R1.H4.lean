import OMAReductions.R_mo_321067_R1
import Mathlib.MeasureTheory.Measure.SeparableMeasure

-- Step mo-321067.R1.H4: hypothesis H4 of reduction mo-321067.R1
-- Credit: @scipher888

namespace OMA_mo_321067_R1_H4

open Complex MeasureTheory OMA.S_mo_321067
open scoped InnerProductSpace ENNReal

private lemma memLp_shift_sub {G : ℂ → ℝ} (hG : MemLp G 2 (volume : Measure ℂ)) (x : ℂ) :
    MemLp (fun y : ℂ => G (y - x)) 2 (volume : Measure ℂ) ∧
      eLpNorm (fun y : ℂ => G (y - x)) 2 (volume : Measure ℂ) = eLpNorm G 2 (volume : Measure ℂ) := by
  have hmp : MeasurePreserving (fun y : ℂ => y - x) volume volume :=
    measurePreserving_sub_right volume x
  have hmem : MemLp (G ∘ fun y : ℂ => y - x) 2 volume :=
    hG.comp_measurePreserving hmp
  have heq : eLpNorm (G ∘ fun y : ℂ => y - x) 2 volume = eLpNorm G 2 volume :=
    eLpNorm_comp_measurePreserving hG.aestronglyMeasurable hmp
  exact ⟨hmem, heq⟩

private lemma memLp_of_bound {f : ℂ → ℂ} {G : ℂ → ℝ} (hf : Measurable f)
    (hG : MemLp G 2 (volume : Measure ℂ)) (x : ℂ) (hb : ∀ y, ‖f y‖ ≤ G (y - x)) :
    MemLp f 2 (volume : Measure ℂ) := by
  have hshift := (memLp_shift_sub hG x).1
  refine hshift.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun y => hb y)

private lemma toLp_norm_le {f : ℂ → ℂ} {G : ℂ → ℝ} (hf : MemLp f 2 (volume : Measure ℂ))
    (hG : MemLp G 2 (volume : Measure ℂ)) (x : ℂ) (hb : ∀ y, ‖f y‖ ≤ G (y - x)) :
    ‖hf.toLp f‖ ≤ (eLpNorm G 2 (volume : Measure ℂ)).toReal := by
  have hshift := memLp_shift_sub hG x
  rw [Lp.norm_toLp]
  have hle : eLpNorm f 2 volume ≤ eLpNorm (fun y : ℂ => G (y - x)) 2 volume := by
    refine eLpNorm_mono_ae (Filter.Eventually.of_forall fun y => ?_)
    have hnn : 0 ≤ G (y - x) := (norm_nonneg (f y)).trans (hb y)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hb y
  rw [hshift.2] at hle
  exact ENNReal.toReal_mono hG.eLpNorm_lt_top.ne hle

private lemma inner_toLp_eq {f g : ℂ → ℂ} (hf : MemLp f 2 (volume : Measure ℂ))
    (hg : MemLp g 2 (volume : Measure ℂ)) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ y : ℂ, star (f y) * g y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y hy1 hy2
  rw [hy1, hy2, RCLike.inner_apply']
  rfl

private lemma inner_toLp_basis_right {f : ℂ → ℂ} (hf : MemLp f 2 (volume : Measure ℂ))
    (e : Lp ℂ 2 (volume : Measure ℂ)) :
    ⟪hf.toLp f, e⟫_ℂ = ∫ y : ℂ, star (f y) * e y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy, RCLike.inner_apply']
  rfl

private lemma inner_basis_toLp_left {f : ℂ → ℂ} (hf : MemLp f 2 (volume : Measure ℂ))
    (e : Lp ℂ 2 (volume : Measure ℂ)) :
    ⟪e, hf.toLp f⟫_ℂ = ∫ y : ℂ, f y * star (e y) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy, RCLike.inner_apply', mul_comm]
  rfl

private lemma hasSum_inner_mul_inner_basis {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure ℂ)))
    (F H : Lp ℂ 2 (volume : Measure ℂ)) :
    HasSum (fun i : ι => ⟪F, b i⟫_ℂ * ⟪b i, H⟫_ℂ) ⟪F, H⟫_ℂ := by
  have h1 := b.hasSum_repr H
  -- Apply the continuous linear map `fun z => ⟪F, z⟫_ℂ` to `h1 : HasSum (fun i => b.repr H i • b i) H`
  have h2 := h1.map (innerSL ℂ F) (innerSL ℂ F).continuous
  refine h2.congr_fun fun i => ?_
  change ⟪F, b i⟫_ℂ * ⟪b i, H⟫_ℂ = innerSL ℂ F (b.repr H i • b i)
  rw [map_smul, innerSL_apply_apply, b.repr_apply_apply, smul_eq_mul, mul_comm]

private lemma hasSum_sq_norm_inner_left {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure ℂ)))
    (F : Lp ℂ 2 (volume : Measure ℂ)) :
    HasSum (fun i : ι => ‖⟪F, b i⟫_ℂ‖ ^ 2) (‖F‖ ^ 2) := by
  have h1 := (hasSum_inner_mul_inner_basis b F F).map Complex.reCLM Complex.reCLM.continuous
  have hrhs : Complex.reCLM ⟪F, F⟫_ℂ = ‖F‖ ^ 2 := by
    change (⟪F, F⟫_ℂ).re = ‖F‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hrhs] at h1
  refine h1.congr_fun fun i => ?_
  change ‖⟪F, b i⟫_ℂ‖ ^ 2 = (⟪F, b i⟫_ℂ * ⟪b i, F⟫_ℂ).re
  rw [← inner_conj_symm F (b i), mul_comm, Complex.mul_conj, norm_conj, ← Complex.sq_norm]
  norm_cast

private lemma hasSum_sq_norm_inner_right {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure ℂ)))
    (H : Lp ℂ 2 (volume : Measure ℂ)) :
    HasSum (fun i : ι => ‖⟪b i, H⟫_ℂ‖ ^ 2) (‖H‖ ^ 2) := by
  refine (hasSum_sq_norm_inner_left b H).congr_fun fun i => ?_
  rw [← inner_conj_symm H (b i), norm_conj]

private lemma countable_of_hilbertBasis {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure ℂ))) : Countable ι := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Lp ℂ 2 (volume : Measure ℂ))
  have : Countable D := hD_count.to_subtype
  have hpick : ∀ i : ι, ∃ d : D, dist (d : Lp ℂ 2 (volume : Measure ℂ)) (b i) < 1 / 2 := by
    intro i
    obtain ⟨d, hdD, hdb⟩ := hD_dense.exists_mem_open Metric.isOpen_ball
      ⟨b i, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
    exact ⟨⟨d, hdD⟩, Metric.mem_ball.mp hdb⟩
  choose f hf using hpick
  refine Function.Injective.countable (f := f) ?_
  intro i j hij
  by_contra hne
  have hdist_lt : dist (b i) (b j) < 1 := by
    calc dist (b i) (b j)
        ≤ dist (b i) (f i : Lp ℂ 2 (volume : Measure ℂ)) +
          dist (f i : Lp ℂ 2 (volume : Measure ℂ)) (b j) := dist_triangle _ _ _
      _ = dist (f i : Lp ℂ 2 (volume : Measure ℂ)) (b i) +
          dist (f j : Lp ℂ 2 (volume : Measure ℂ)) (b j) := by rw [dist_comm, hij]
      _ < 1 / 2 + 1 / 2 := add_lt_add (hf i) (hf j)
      _ = 1 := by norm_num
  have horth := b.orthonormal
  have hdist_eq : ‖b i - b j‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), horth.1 i, horth.1 j, horth.2 hne]
    norm_num
  rw [dist_eq_norm] at hdist_lt
  nlinarith [norm_nonneg (b i - b j)]

end OMA_mo_321067_R1_H4

open Complex MeasureTheory OMA.S_mo_321067 OMA_mo_321067_R1_H4
open scoped InnerProductSpace ENNReal

theorem OMA.solution : OMA.R_mo_321067_R1.H4 := by
  intro k l G hk hl hG hbound ι b s hs hvol
  let u := fun i => applyKernel k (b i)
  let v := fun i => applyKernel (fun x y => l y x) (fun y => star (b i y))
  have : Countable ι := countable_of_hilbertBasis b
  -- Define L2 rows K_x and L_x
  have hK_mem : ∀ x : ℂ, MemLp (fun y : ℂ => star (k x y)) 2 volume := fun x =>
    memLp_of_bound (Complex.continuous_conj.measurable.comp (hk.comp (measurable_const.prodMk measurable_id)))
      hG x (fun y => by simpa [norm_star] using (hbound x y).1)
  have hL_mem : ∀ x : ℂ, MemLp (fun y : ℂ => l y x) 2 volume := fun x =>
    memLp_of_bound (hl.comp (measurable_id.prodMk measurable_const))
      hG x (fun y => (hbound x y).2)
  let K : ℂ → Lp ℂ 2 (volume : Measure ℂ) := fun x => (hK_mem x).toLp (fun y => star (k x y))
  let L : ℂ → Lp ℂ 2 (volume : Measure ℂ) := fun x => (hL_mem x).toLp (fun y => l y x)
  let B : ℝ := (eLpNorm G 2 (volume : Measure ℂ)).toReal
  have hK_norm : ∀ x : ℂ, ‖K x‖ ≤ B := fun x =>
    toLp_norm_le (hK_mem x) hG x (fun y => by simpa [norm_star] using (hbound x y).1)
  have hL_norm : ∀ x : ℂ, ‖L x‖ ≤ B := fun x =>
    toLp_norm_le (hL_mem x) hG x (fun y => (hbound x y).2)
  have hu_eq : ∀ i x, u i x = ⟪K x, b i⟫_ℂ := fun i x => by
    dsimp only [u, applyKernel, K]
    rw [inner_toLp_basis_right (hK_mem x) (b i)]
    congr 1; ext y; simp
  have hv_eq : ∀ i x, v i x = ⟪b i, L x⟫_ℂ := fun i x => by
    dsimp only [v, applyKernel, L]
    rw [inner_basis_toLp_left (hL_mem x) (b i)]
  have hkl_eq : ∀ x, kernelProduct k l x x = ⟪K x, L x⟫_ℂ := fun x => by
    dsimp only [kernelProduct, K, L]
    rw [inner_toLp_eq (hK_mem x) (hL_mem x)]
    congr 1; ext y; simp
  -- Measurability of u i and v i
  have hu_meas : ∀ i, StronglyMeasurable (u i) := fun i => by
    have hm : StronglyMeasurable (Function.uncurry fun x y : ℂ => k x y * b i y) :=
      (hk.stronglyMeasurable).mul
        ((Lp.stronglyMeasurable (b i)).comp_measurable measurable_snd)
    exact hm.integral_prod_right
  have hv_meas : ∀ i, StronglyMeasurable (v i) := fun i => by
    have hm : StronglyMeasurable (Function.uncurry fun x y : ℂ => l y x * star (b i y)) :=
      ((hl.comp measurable_swap).stronglyMeasurable).mul
        (Complex.continuous_conj.comp_stronglyMeasurable
          ((Lp.stronglyMeasurable (b i)).comp_measurable measurable_snd))
    exact hm.integral_prod_right
  -- Part 1: ∑' i, ∫⁻ x in s, ofReal (‖u i x‖ ^ 2) ≠ ∞
  have hu_fin : (∑' i, ∫⁻ x in s, ENNReal.ofReal (‖u i x‖ ^ 2)) ≠ ∞ := by
    have hmeas : ∀ i, Measurable (fun x : ℂ => ENNReal.ofReal (‖u i x‖ ^ 2)) := fun i =>
      ENNReal.measurable_ofReal.comp (((hu_meas i).norm.measurable).pow_const 2)
    rw [← lintegral_tsum (fun i => (hmeas i).aemeasurable)]
    have hpt : ∀ x : ℂ, ∑' i, ENNReal.ofReal (‖u i x‖ ^ 2) ≤ ENNReal.ofReal (B ^ 2) := by
      intro x
      have hsx := hasSum_sq_norm_inner_left b (K x)
      have hts : ∑' i, ENNReal.ofReal (‖u i x‖ ^ 2) = ENNReal.ofReal (‖K x‖ ^ 2) := by
        simp_rw [hu_eq]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hsx.summable, hsx.tsum_eq]
      rw [hts]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hK_norm x) 2)
    have hle : ∫⁻ x in s, ∑' i, ENNReal.ofReal (‖u i x‖ ^ 2) ≤ ENNReal.ofReal (B ^ 2) * volume s := by
      calc ∫⁻ x in s, ∑' i, ENNReal.ofReal (‖u i x‖ ^ 2)
          ≤ ∫⁻ _x in s, ENNReal.ofReal (B ^ 2) := lintegral_mono hpt
        _ = ENNReal.ofReal (B ^ 2) * volume s := by rw [setLIntegral_const]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol) hle
  -- Part 2: ∑' i, ∫⁻ x in s, ofReal (‖v i x‖ ^ 2) ≠ ∞
  have hv_fin : (∑' i, ∫⁻ x in s, ENNReal.ofReal (‖v i x‖ ^ 2)) ≠ ∞ := by
    have hmeas : ∀ i, Measurable (fun x : ℂ => ENNReal.ofReal (‖v i x‖ ^ 2)) := fun i =>
      ENNReal.measurable_ofReal.comp (((hv_meas i).norm.measurable).pow_const 2)
    rw [← lintegral_tsum (fun i => (hmeas i).aemeasurable)]
    have hpt : ∀ x : ℂ, ∑' i, ENNReal.ofReal (‖v i x‖ ^ 2) ≤ ENNReal.ofReal (B ^ 2) := by
      intro x
      have hsx := hasSum_sq_norm_inner_right b (L x)
      have hts : ∑' i, ENNReal.ofReal (‖v i x‖ ^ 2) = ENNReal.ofReal (‖L x‖ ^ 2) := by
        simp_rw [hv_eq]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hsx.summable, hsx.tsum_eq]
      rw [hts]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hL_norm x) 2)
    have hle : ∫⁻ x in s, ∑' i, ENNReal.ofReal (‖v i x‖ ^ 2) ≤ ENNReal.ofReal (B ^ 2) * volume s := by
      calc ∫⁻ x in s, ∑' i, ENNReal.ofReal (‖v i x‖ ^ 2)
          ≤ ∫⁻ _x in s, ENNReal.ofReal (B ^ 2) := lintegral_mono hpt
        _ = ENNReal.ofReal (B ^ 2) * volume s := by rw [setLIntegral_const]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol) hle
  -- Part 3: ∑' i, ∫ x in s, u i x * v i x = ∫ x in s, kernelProduct k l x x
  have huv_tsum_fin : (∑' i, ∫⁻ x in s, ‖u i x * v i x‖ₑ) ≠ ∞ := by
    have hle : ∑' i, ∫⁻ x in s, ‖u i x * v i x‖ₑ ≤
        (∑' i, ∫⁻ x in s, ENNReal.ofReal (‖u i x‖ ^ 2)) +
        (∑' i, ∫⁻ x in s, ENNReal.ofReal (‖v i x‖ ^ 2)) := by
      rw [← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun i => ?_
      have hmeas_u : Measurable (fun x : ℂ => ENNReal.ofReal (‖u i x‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp (((hu_meas i).norm.measurable).pow_const 2)
      rw [← lintegral_add_left hmeas_u]
      refine lintegral_mono fun x => ?_
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_norm, norm_mul]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖u i x‖ - ‖v i x‖)])
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu_fin, hv_fin⟩) hle
  have huv_int : ∀ i, IntegrableOn (fun x => u i x * v i x) s := fun i => by
    refine ⟨((hu_meas i).mul (hv_meas i)).aestronglyMeasurable, ?_⟩
    exact lt_of_le_of_lt (ENNReal.le_tsum i) (lt_top_iff_ne_top.mpr huv_tsum_fin)
  have hswap : (∑' i, ∫ x in s, u i x * v i x) = ∫ x in s, ∑' i, u i x * v i x :=
    (integral_tsum (fun i => ((hu_meas i).mul (hv_meas i)).aestronglyMeasurable) huv_tsum_fin).symm
  refine ⟨hu_fin, hv_fin, ?_⟩
  rw [hswap]
  refine setIntegral_congr_fun hs fun x _ => ?_
  rw [hkl_eq x]
  simp_rw [hu_eq, hv_eq]
  exact (hasSum_inner_mul_inner_basis b (K x) (L x)).tsum_eq
