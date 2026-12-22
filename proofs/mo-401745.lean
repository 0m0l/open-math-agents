import OMAStatements.S_mo_401745
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.SeparableMeasure

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace Mo401745Disproof

open OMA.S_mo_401745

private lemma measurableEmbedding_val : MeasurableEmbedding (Subtype.val : UnitInterval → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ioc

private lemma intervalMeasure_univ : intervalMeasure (Set.univ : Set UnitInterval) = 1 := by
  rw [intervalMeasure, Measure.comap_apply _ Subtype.val_injective
    (fun s hs => measurableEmbedding_val.measurableSet_image.mpr hs) _ MeasurableSet.univ]
  have himg : Subtype.val '' (Set.univ : Set UnitInterval) = Ioc (0 : ℝ) (0 + 1) := by
    ext x
    simp [UnitInterval]
  rw [himg, Real.volume_Ioc]
  norm_num

private instance : IsFiniteMeasure intervalMeasure :=
  ⟨by rw [intervalMeasure_univ]; exact ENNReal.one_lt_top⟩

private instance : MeasurableSpace.CountablyGenerated ℝ := by
  obtain ⟨B, hBcount, _, hBgen⟩ := TopologicalSpace.exists_countable_basis ℝ
  refine ⟨B, hBcount, ?_⟩
  rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_of_subbasis hBgen.eq_generateFrom]

private def kernel : C(ℝ × ℝ, ℂ) where
  toFun p := ((2 * p.1 - 1 : ℝ) : ℂ)
  continuous_toFun := by fun_prop

private def uFun (x : UnitInterval) : ℂ := ((2 * x.val - 1 : ℝ) : ℂ)

private lemma memLp_uFun : MemLp uFun 2 intervalMeasure := by
  refine MemLp.of_bound ?_ 1 ?_
  · exact (Continuous.aestronglyMeasurable (by unfold uFun; fun_prop))
  · refine Filter.Eventually.of_forall fun x => ?_
    simp only [uFun, Complex.norm_real, Real.norm_eq_abs]
    have hx := x.property
    simp only [UnitInterval, zero_add, mem_Ioc] at hx
    rw [abs_le]
    constructor <;> linarith

private lemma memLp_oneFun : MemLp (fun _ : UnitInterval => (1 : ℂ)) 2 intervalMeasure :=
  memLp_const (1 : ℂ)

private noncomputable def uL2 : IntervalL2 := memLp_uFun.toLp uFun

private noncomputable def oneL2 : IntervalL2 := memLp_oneFun.toLp (fun _ => (1 : ℂ))

private noncomputable def opT : IntervalL2 →L[ℂ] IntervalL2 :=
  (innerSL ℂ oneL2).smulRight uL2

private lemma inner_oneL2 (f : IntervalL2) :
    inner ℂ oneL2 f = ∫ y : UnitInterval, f y ∂intervalMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [memLp_oneFun.coeFn_toLp] with y hy
  have hy' : oneL2 y = 1 := hy
  rw [hy']
  simp

private lemma integral_uFun : ∫ y : UnitInterval, uFun y ∂intervalMeasure = 0 := by
  have h1 : ∫ y : UnitInterval, uFun y ∂intervalMeasure =
      ∫ y in Ioc (0 : ℝ) (0 + 1), ((2 * y - 1 : ℝ) : ℂ) ∂volume := by
    exact MeasureTheory.integral_subtype_comap measurableSet_Ioc (fun y : ℝ => ((2 * y - 1 : ℝ) : ℂ))
  rw [h1, zero_add]
  have hreal : ∫ y in Ioc (0 : ℝ) 1, ((2 * y - 1 : ℝ) : ℂ) ∂volume =
      ((∫ y in Ioc (0 : ℝ) 1, (2 * y - 1 : ℝ) ∂volume : ℝ) : ℂ) :=
    integral_ofReal
  rw [hreal]
  norm_cast
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => y ^ 2 - y) (2 * x - 1) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 - y) (((2 : ℕ) : ℝ) * x ^ (2 - 1) - 1) x :=
      (hasDerivAt_pow 2 x).sub (hasDerivAt_id' x)
    simpa [pow_one] using h1
  have hint : IntervalIntegrable (fun y : ℝ => 2 * y - 1) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private lemma opT_represents : representsKernel kernel opT := by
  intro f
  have hsmul : (opT f : UnitInterval → ℂ) =ᵐ[intervalMeasure]
      (inner ℂ oneL2 f) • (uL2 : UnitInterval → ℂ) :=
    Lp.coeFn_smul (inner ℂ oneL2 f) uL2
  filter_upwards [hsmul, memLp_uFun.coeFn_toLp] with x hx hu
  have hu' : uL2 x = uFun x := hu
  rw [hx, Pi.smul_apply, smul_eq_mul, hu', inner_oneL2, mul_comm]
  symm
  simpa [kernel, uFun] using
    (MeasureTheory.integral_const_mul (uFun x) (fun y : UnitInterval => (f y : ℂ)))

private lemma opT_oneL2 : opT oneL2 = uL2 := by
  have h1 : inner ℂ oneL2 oneL2 = (1 : ℂ) := by
    rw [inner_oneL2]
    have hcongr : ∫ y : UnitInterval, oneL2 y ∂intervalMeasure =
        ∫ _ : UnitInterval, (1 : ℂ) ∂intervalMeasure :=
      integral_congr_ae memLp_oneFun.coeFn_toLp
    rw [hcongr, integral_const, Measure.real_def, intervalMeasure_univ]
    simp
  change (inner ℂ oneL2 oneL2) • uL2 = uL2
  rw [h1, one_smul]

private lemma opT_uL2 : opT uL2 = 0 := by
  have h1 : inner ℂ oneL2 uL2 = (0 : ℂ) := by
    rw [inner_oneL2]
    have hcongr : ∫ y : UnitInterval, uL2 y ∂intervalMeasure =
        ∫ y : UnitInterval, uFun y ∂intervalMeasure :=
      integral_congr_ae memLp_uFun.coeFn_toLp
    rw [hcongr, integral_uFun]
  change (inner ℂ oneL2 uL2) • uL2 = 0
  rw [h1, zero_smul]

private lemma uL2_ne_zero : uL2 ≠ 0 := by
  intro h0
  have hae : uFun =ᵐ[intervalMeasure] (0 : UnitInterval → ℂ) := by
    have h1 := memLp_uFun.coeFn_toLp
    have h2 : (uL2 : UnitInterval → ℂ) =ᵐ[intervalMeasure] (0 : UnitInterval → ℂ) := by
      rw [h0]
      exact Lp.coeFn_zero ℂ 2 intervalMeasure
    exact h1.symm.trans h2
  let S : Set UnitInterval := {x | (1 / 2 : ℝ) < x.val}
  have hS_sub : S ⊆ {x : UnitInterval | uFun x ≠ 0} := by
    intro x hx
    change uFun x ≠ 0
    simp only [uFun, ne_eq, Complex.ofReal_eq_zero]
    have hx' : (1 / 2 : ℝ) < x.val := hx
    linarith
  have hzero : intervalMeasure {x : UnitInterval | uFun x ≠ 0} = 0 := by
    rw [← ae_iff]
    exact hae
  have hS0 : intervalMeasure S = 0 := measure_mono_null hS_sub hzero
  have hSm : intervalMeasure S = volume (Ioc (1 / 2 : ℝ) 1) := by
    rw [intervalMeasure, Measure.comap_apply _ Subtype.val_injective
      (fun s hs => measurableEmbedding_val.measurableSet_image.mpr hs)]
    · congr 1
      ext y
      simp only [S, UnitInterval, zero_add, mem_image, Subtype.exists, mem_Ioc]
      constructor
      · rintro ⟨a, ⟨_, ha1⟩, ha2, rfl⟩
        exact ⟨ha2, ha1⟩
      · rintro ⟨ha1, ha2⟩
        exact ⟨y, ⟨by linarith, ha2⟩, ha1, rfl⟩
    · exact (isOpen_lt continuous_const continuous_subtype_val).measurableSet
  rw [hSm, Real.volume_Ioc] at hS0
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - 1 / 2) := by
    rw [ENNReal.ofReal_pos]; norm_num
  exact hpos.ne' hS0

private lemma uncountable_Icc_nnreal : ¬ (Set.Icc (0 : ℝ≥0) 1).Countable := by
  intro hc
  have himg : ((fun x : ℝ≥0 => (x : ℝ)) '' Set.Icc (0 : ℝ≥0) 1).Countable := hc.image _
  have heq : (fun x : ℝ≥0 => (x : ℝ)) '' Set.Icc (0 : ℝ≥0) 1 = Set.Icc (0 : ℝ) 1 := by
    ext r
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨x, ⟨_, hx1⟩, rfl⟩
      exact ⟨x.2, hx1⟩
    · rintro ⟨hr0, hr1⟩
      exact ⟨⟨r, hr0⟩, ⟨zero_le, hr1⟩, rfl⟩
  rw [heq] at himg
  have h0 : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) = 0 := himg.measure_zero volume
  rw [Real.volume_Icc] at h0
  norm_num at h0

private lemma not_hasFractionalSemigroup_opT : ¬ hasFractionalSemigroup opT := by
  rintro ⟨S, _, hS1, hSadd⟩
  have hSu_mem : ∀ t : ℝ≥0, ∃ c : ℂ, S t uL2 = c • uL2 := by
    intro t
    have h1 : S t uL2 = opT (S t oneL2) := by
      calc S t uL2 = S t (opT oneL2) := by rw [opT_oneL2]
        _ = (S t).comp (S 1) oneL2 := by rw [hS1]; rfl
        _ = S (t + 1) oneL2 := by rw [← hSadd]
        _ = S (1 + t) oneL2 := by rw [add_comm]
        _ = (S 1).comp (S t) oneL2 := by rw [hSadd]
        _ = opT (S t oneL2) := by rw [hS1]; rfl
    rw [h1]
    exact ⟨inner ℂ oneL2 (S t oneL2), rfl⟩
  choose lam hlam using hSu_mem
  have hlam_add : ∀ s t : ℝ≥0, lam (s + t) = lam s * lam t := by
    intro s t
    have h1 : lam (s + t) • uL2 = (lam s * lam t) • uL2 := by
      calc lam (s + t) • uL2 = S (s + t) uL2 := (hlam (s + t)).symm
        _ = S s (S t uL2) := by rw [hSadd]; rfl
        _ = S s (lam t • uL2) := by rw [hlam t]
        _ = lam t • S s uL2 := map_smul (S s) (lam t) uL2
        _ = lam t • (lam s • uL2) := by rw [hlam s]
        _ = (lam s * lam t) • uL2 := by rw [smul_smul, mul_comm]
    exact smul_left_injective ℂ uL2_ne_zero h1
  have hlam_one : lam 1 = 0 := by
    have h1 : lam 1 • uL2 = (0 : ℂ) • uL2 := by
      rw [← hlam 1, hS1, opT_uL2, zero_smul]
    exact smul_left_injective ℂ uL2_ne_zero h1
  have hlam_nsmul : ∀ (n : ℕ) (t : ℝ≥0), 0 < n → lam (n • t) = lam t ^ n := by
    intro n t hn
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
        rw [succ_nsmul, hlam_add, ih (by omega)]
        ring
  have hlam_pos : ∀ t : ℝ≥0, 0 < t → lam t = 0 := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (t : ℝ))
    have hn_pos : 0 < n := by
      by_contra h
      have hn0 : n = 0 := by omega
      rw [hn0] at hn
      have : (0 : ℝ) < 1 / (t : ℝ) := by positivity
      linarith
    have h1le : (1 : ℝ≥0) ≤ n • t := by
      rw [← NNReal.coe_le_coe, NNReal.coe_one, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      have htR : (0 : ℝ) < (t : ℝ) := ht
      have := (div_lt_iff₀ htR).mp hn
      linarith
    obtain ⟨r, hr⟩ := exists_add_of_le h1le
    have hpow : lam t ^ n = 0 := by
      rw [← hlam_nsmul n t hn_pos, hr, hlam_add, hlam_one, zero_mul]
    exact eq_zero_of_pow_eq_zero hpow
  have hS_pos_u : ∀ t : ℝ≥0, 0 < t → S t uL2 = 0 := by
    intro t ht
    rw [hlam t, hlam_pos t ht, zero_smul]
  let w : ℝ≥0 → IntervalL2 := fun t => S t oneL2
  have hsep : ∀ s t : ℝ≥0, s ∈ Set.Icc (0 : ℝ≥0) 1 → t ∈ Set.Icc (0 : ℝ≥0) 1 → s < t →
      ‖uL2‖ ≤ ‖S (1 - s)‖ * ‖w s - w t‖ := by
    intro s t hs _ hst
    have hs1 : (1 - s) + s = 1 := tsub_add_cancel_of_le hs.2
    have h1 : S (1 - s) (w s) = uL2 := by
      calc S (1 - s) (S s oneL2) = S ((1 - s) + s) oneL2 := by rw [hSadd]; rfl
        _ = S 1 oneL2 := by rw [hs1]
        _ = uL2 := by rw [hS1, opT_oneL2]
    have h2 : S (1 - s) (w t) = 0 := by
      have hst_eq : (1 - s) + t = (t - s) + 1 := by
        rw [← NNReal.coe_inj]
        push_cast [NNReal.coe_sub hs.2, NNReal.coe_sub hst.le]
        ring
      calc S (1 - s) (S t oneL2) = S ((1 - s) + t) oneL2 := by rw [hSadd]; rfl
        _ = S ((t - s) + 1) oneL2 := by rw [hst_eq]
        _ = S (t - s) (S 1 oneL2) := by rw [hSadd]; rfl
        _ = S (t - s) uL2 := by rw [hS1, opT_oneL2]
        _ = 0 := hS_pos_u (t - s) (tsub_pos_of_lt hst)
    have hdiff : S (1 - s) (w s - w t) = uL2 := by
      rw [map_sub, h1, h2, sub_zero]
    calc ‖uL2‖ = ‖S (1 - s) (w s - w t)‖ := by rw [hdiff]
      _ ≤ ‖S (1 - s)‖ * ‖w s - w t‖ := ContinuousLinearMap.le_opNorm _ _
  have hcov : Set.Icc (0 : ℝ≥0) 1 ⊆ ⋃ n : ℕ, {s ∈ Set.Icc (0 : ℝ≥0) 1 | ‖S (1 - s)‖ ≤ (n + 1 : ℝ)} := by
    intro s hs
    obtain ⟨n, hn⟩ := exists_nat_gt ‖S (1 - s)‖
    exact mem_iUnion.mpr ⟨n, hs, by linarith⟩
  have hex : ∃ n : ℕ, ¬ ({s ∈ Set.Icc (0 : ℝ≥0) 1 | ‖S (1 - s)‖ ≤ (n + 1 : ℝ)}).Countable := by
    by_contra hall
    push Not at hall
    exact uncountable_Icc_nnreal ((Set.countable_iUnion hall).mono hcov)
  obtain ⟨N, hN⟩ := hex
  let E : Set ℝ≥0 := {s ∈ Set.Icc (0 : ℝ≥0) 1 | ‖S (1 - s)‖ ≤ (N + 1 : ℝ)}
  let δ : ℝ := ‖uL2‖ / (N + 1 : ℝ)
  have hδ : 0 < δ := div_pos (norm_pos_iff.mpr uL2_ne_zero) (by positivity)
  have hdist : ∀ s ∈ E, ∀ t ∈ E, s ≠ t → δ ≤ dist (w s) (w t) := by
    intro s hs t ht hne
    have hbound : ∀ a ∈ E, ∀ b ∈ E, a < b → δ ≤ dist (w a) (w b) := by
      intro a ha b hb hab
      have h1 := hsep a b ha.1 hb.1 hab
      have h2 : ‖S (1 - a)‖ * ‖w a - w b‖ ≤ (N + 1 : ℝ) * ‖w a - w b‖ :=
        mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _)
      have h3 : ‖uL2‖ ≤ (N + 1 : ℝ) * ‖w a - w b‖ := h1.trans h2
      rw [dist_eq_norm]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (N + 1 : ℝ))).mpr (by linarith)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hbound s hs t ht hlt
    · rw [dist_comm]; exact hbound t ht s hs hgt
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology IntervalL2 := Lp.SecondCountableTopology
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense IntervalL2
  have hpick : ∀ s : E, ∃ d : D, dist (w s.val) d.val < δ / 2 := by
    intro s
    obtain ⟨d, hd, hdD⟩ := Metric.dense_iff.mp hDdense (w s.val) (δ / 2) (half_pos hδ)
    exact ⟨⟨d, hdD⟩, by simpa [Metric.mem_ball, dist_comm] using hd⟩
  choose g hg using hpick
  have hinj : Function.Injective g := by
    intro s t hst
    by_contra hne
    have h1 := hdist s.val s.prop t.val t.prop (fun h => hne (Subtype.ext h))
    have h2 : dist (w s.val) (w t.val) ≤ dist (w s.val) (g s).val + dist (g s).val (w t.val) :=
      dist_triangle _ _ _
    have h3 : dist (g s).val (w t.val) = dist (w t.val) (g t).val := by
      rw [hst, dist_comm]
    linarith [hg s, hg t]
  have : Countable D := hDcount.to_subtype
  have : Countable E := hinj.countable
  exact hN (Set.countable_coe_iff.mp inferInstance)

end Mo401745Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401745.main) := by
  intro hmain
  exact Mo401745Disproof.not_hasFractionalSemigroup_opT
    (hmain Mo401745Disproof.kernel Mo401745Disproof.opT Mo401745Disproof.opT_represents)
