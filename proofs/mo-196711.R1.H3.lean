import OMAReductions.R_mo_196711_R1
import Mathlib

/-!
# Finite search for one-sided fast Brownian times

Step mo-196711.R1.H3. Credit: @samuelkahessay.
The buffered trial construction is inspired by @skycreeper233's desk notes
#939416 and #943832. The one-dimensional Gaussian estimates and dyadic trial
counts are adapted from @xor2k's proof of the parent (#182309), cited below.

The selection proof works directly with increasing finite cylinders. Regress
all their coordinates on a single trial increment and freeze its value at the
success threshold. This gives the required lower bound on the success branch.
On failure the later search is independent. Keep the union of both successful
output events, even on paths where the first trial hits, to preserve monotonicity.
At the next level add two short end increments as terminal conditions, paying
only a Chebyshev error. Thus no uniform-in-time modulus or sample continuity
is used for the finite-dimensional estimate.
-/

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_196711
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators

namespace OMA.FastH3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L17 (via LTS Wiki)
noncomputable def step (n : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L19 (via LTS Wiki)
noncomputable def gauge (h : ℝ≥0) : ℝ :=
  Real.sqrt (2 * (h : ℝ) * Real.log (1 / (h : ℝ)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L22 (via LTS Wiki)
def inc {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) : Ω → ℝ :=
  fun ω ↦ B t ω - B s ω

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L29 (via LTS Wiki)
omit [IsProbabilityMeasure P] in
theorem inc_law (hB : IsPreBrownianReal B P) (s h : ℝ≥0) :
    HasLaw (inc B s (s + h)) (gaussianReal 0 h) P := by
  have hd : nndist ((s + h : ℝ≥0) : ℝ) (s : ℝ) = h := by
    apply NNReal.coe_injective
    push_cast
    rw [Real.dist_eq]
    ring_nf
    exact abs_of_nonneg h.coe_nonneg
  have H := hB.hasLaw_sub (s + h) s
  change HasLaw (inc B s (s + h)) (gaussianReal 0 (nndist ((s + h : ℝ≥0) : ℝ) (s : ℝ))) P at H
  exact Eq.mp (congrArg (fun v ↦ HasLaw (inc B s (s + h)) (gaussianReal 0 v) P) hd) H

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L42 (via LTS Wiki)
omit [IsProbabilityMeasure P] in
theorem inc_gaussian (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    HasGaussianLaw (inc B s t) P :=
  hB.isGaussianProcess.hasGaussianLaw_fun_sub

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L46 (via LTS Wiki)
theorem inc_cov (hB : IsPreBrownianReal B P) (s t u v : ℝ≥0) :
    cov[inc B s t, inc B u v; P] =
      (min (t : ℝ) v) - min (t : ℝ) u - (min (s : ℝ) v - min (s : ℝ) u) := by
  change cov[fun ω ↦ B t ω - B s ω, fun ω ↦ B v ω - B u ω; P] = _
  rw [covariance_fun_sub_fun_sub]
  · simp only [hB.covariance_fun_eval, NNReal.coe_min]
    ring
  all_goals exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L55 (via LTS Wiki)
theorem inc_cov_nonneg (hB : IsPreBrownianReal B P) {s t u v : ℝ≥0}
    (hst : s ≤ t) (huv : u ≤ v) :
    0 ≤ cov[inc B s t, inc B u v; P] := by
  rw [inc_cov hB]
  have hs : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  have hu : (u : ℝ) ≤ v := NNReal.coe_le_coe.mpr huv
  simp only [min_def]
  split_ifs <;> linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L64 (via LTS Wiki)
theorem inc_cov_zero (hB : IsPreBrownianReal B P) {s t u v : ℝ≥0}
    (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) :
    cov[inc B s t, inc B u v; P] = 0 := by
  rw [inc_cov hB]
  have h₁ : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  have h₂ : (t : ℝ) ≤ u := NNReal.coe_le_coe.mpr htu
  have h₃ : (u : ℝ) ≤ v := NNReal.coe_le_coe.mpr huv
  rw [min_eq_left h₂, min_eq_left (h₂.trans h₃), min_eq_left (h₁.trans h₂),
    min_eq_left (h₁.trans (h₂.trans h₃))]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L76 (via LTS Wiki)
omit [IsProbabilityMeasure P] in
theorem incs_gaussian {ι : Type} [Finite ι] (hB : IsPreBrownianReal B P)
    (s t : ι → ℝ≥0) : HasGaussianLaw (fun ω i ↦ inc B (s i) (t i) ω) P := by
  classical
  let _ := Fintype.ofFinite ι
  let I := Finset.univ.image s ∪ Finset.univ.image t
  let L : (I → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj ⟨t i, by simp [I]⟩ -
        ContinuousLinearMap.proj ⟨s i, by simp [I]⟩
  exact (hB.isGaussianProcess.hasGaussianLaw I).map_fun L

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L219 (via LTS Wiki)
theorem step_pos (n : ℕ) : 0 < step n := by
  unfold step
  positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L223 (via LTS Wiki)
theorem step_coe (n : ℕ) : (step n : ℝ) = (2⁻¹ : ℝ) ^ n := by
  simp [step]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L232 (via LTS Wiki)
theorem step_antitone : Antitone step :=
  fun _ _ h ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L235 (via LTS Wiki)
theorem step_tendsto : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L238 (via LTS Wiki)
theorem step_log (n : ℕ) : Real.log (1 / (step n : ℝ)) = n * Real.log 2 := by
  simp [step_coe, Real.log_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L241 (via LTS Wiki)
theorem gauge_step (n : ℕ) :
    gauge (step n) = Real.sqrt (2 * (step n : ℝ) * (n * Real.log 2)) := by
  rw [gauge, step_log]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L245 (via LTS Wiki)
theorem gauge_pos {h : ℝ≥0} (hh : 0 < h) (hh' : h < 1) : 0 < gauge h := by
  unfold gauge
  exact Real.sqrt_pos.2 (mul_pos (by exact_mod_cast mul_pos (by norm_num : (0 : ℝ≥0) < 2) hh)
    (Real.log_pos ((one_lt_div (NNReal.coe_pos.mpr hh)).2 (by exact_mod_cast hh'))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L250 (via LTS Wiki)
noncomputable def grid (n i : ℕ) : ℝ≥0 := i * step n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L262 (via LTS Wiki)
omit [IsProbabilityMeasure P] in
theorem inc_mean (hB : IsPreBrownianReal B P) (s h : ℝ≥0) :
    ∫ ω, inc B s (s + h) ω ∂P = 0 := by
  rw [(inc_law hB s h).integral_eq, integral_id_gaussianReal]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L267 (via LTS Wiki)
omit [IsProbabilityMeasure P] in
theorem inc_variance (hB : IsPreBrownianReal B P) (s h : ℝ≥0) :
    variance (inc B s (s + h)) P = h := by
  rw [(inc_law hB s h).variance_eq, variance_id_gaussianReal]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L361 (via LTS Wiki)
noncomputable def standardThreshold (n : ℕ) : ℝ :=
  Real.sqrt (2 * (n * Real.log 2))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L364 (via LTS Wiki)
noncomputable def upProbability (a : ℝ) (n : ℕ) : ℝ :=
  (gaussianReal 0 1).real (Ici (a * standardThreshold n))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L368 (via LTS Wiki)
omit [IsProbabilityMeasure P] in
theorem up_probability (hB : IsPreBrownianReal B P) (s : ℝ≥0) (a : ℝ) (n : ℕ) :
    P.real {ω | a * gauge (step n) ≤ inc B s (s + step n) ω} = upProbability a n := by
  let c := Real.sqrt (step n : ℝ)
  have hc : 0 < c := Real.sqrt_pos.2 (NNReal.coe_pos.mpr (step_pos n))
  have hs : c ^ 2 = (step n : ℝ) := Real.sq_sqrt NNReal.zero_le_coe
  have H := gaussianReal_div_const (inc_law hB s (step n)) c
  have hvar : step n / NNReal.mk (c ^ 2) (sq_nonneg _) = 1 := by
    apply NNReal.coe_injective
    change (step n : ℝ) / c ^ 2 = 1
    rw [hs, div_self (NNReal.coe_ne_zero.mpr (step_pos n).ne')]
  rw [hvar, zero_div] at H
  have heq : gauge (step n) = c * standardThreshold n := by
    rw [gauge_step, standardThreshold, ← Real.sqrt_mul NNReal.zero_le_coe]
    congr 1
    ring
  change _ = (gaussianReal 0 1).real {x | a * standardThreshold n ≤ x}
  rw [← H.measureReal_eq (p := fun x ↦ a * standardThreshold n ≤ x)
    measurableSet_Ici]
  congr 1 with ω
  simp only [mem_ofPred_eq, le_div_iff₀ hc, heq]
  rw [mul_left_comm a c, mul_comm c]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L390 (via LTS Wiki)
theorem up_probability_le_one (a : ℝ) (n : ℕ) : upProbability a n ≤ 1 := by
  exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq (by simp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L393 (via LTS Wiki)
theorem standardThreshold_tendsto : Tendsto standardThreshold atTop atTop := by
  refine Real.tendsto_sqrt_atTop.comp ?_
  simpa only [standardThreshold, mul_left_comm] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (show 0 < 2 * Real.log 2 by positivity)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L399 (via LTS Wiki)
theorem up_probability_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(b ^ 2) * (n * Real.log 2)) ≤ upProbability a n := by
  have ht := standardThreshold_tendsto.eventually_ge_atTop (1 / (b - a))
  filter_upwards [ht] with n hn
  let t := standardThreshold n
  let u := a * t
  let C := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(b ^ 2) * (n * Real.log 2))
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have hu : 0 ≤ u := mul_nonneg ha ht₀
  have hupper : u + 1 ≤ b * t := by
    have H := (div_le_iff₀ (sub_pos.mpr hab)).mp hn
    dsimp [u]
    linarith
  have hpdf : ∀ x ∈ Icc u (u + 1), C ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    have hx₀ := hu.trans hx.1
    have hx₁ := hx.2.trans hupper
    have ht2 : t ^ 2 = 2 * (n * Real.log 2) := by
      exact Real.sq_sqrt (by positivity)
    have hsq : x ^ 2 ≤ (b * t) ^ 2 := by gcongr
    rw [mul_pow, ht2] at hsq
    unfold C
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    gcongr
    linarith
  calc
    C = ∫ x in Icc u (u + 1), C := by
      rw [setIntegral_const, Real.volume_real_Icc]
      simp
    _ ≤ ∫ x in Icc u (u + 1), gaussianPDFReal 0 1 x := by
      exact setIntegral_mono_on
        (integrableOn_const (by simp [Real.volume_Icc])) (integrable_gaussianPDFReal _ _).integrableOn
        measurableSet_Icc hpdf
    _ = (gaussianReal 0 1).real (Icc u (u + 1)) := by
      rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
        ENNReal.toReal_ofReal (integral_nonneg (fun x ↦ gaussianPDFReal_nonneg _ _ _))]
    _ ≤ upProbability a n := measureReal_mono (fun _ hx ↦ hx.1) (measure_ne_top _ _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L439 (via LTS Wiki)
theorem up_probability_stride {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      0 < upProbability a n ∧ (step n : ℝ) / upProbability a n < δ := by
  intro δ hδ
  let b := (a + 1) / 2
  have hab : a < b := by dsimp [b]; linarith
  have hb₀ : 0 ≤ b := ha.trans hab.le
  have hb₁ : b < 1 := by dsimp [b]; linarith
  let C := (Real.sqrt (2 * Real.pi))⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  let r := Real.exp ((b ^ 2 - 1) * Real.log 2)
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by nlinarith)
    (Real.log_pos (by norm_num)))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr).div_const C
  have he : ∀ n : ℕ, (step n : ℝ) / (C * Real.exp (-(b ^ 2) * (n * Real.log 2))) =
      r ^ n / C := by
    intro n
    have hd : (step n : ℝ) = Real.exp (-(n * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), step_coe, inv_pow]
    rw [hd, div_mul_eq_div_div_swap, ← Real.exp_sub, ← Real.exp_nat_mul]
    congr 2
    ring
  have hδt := ht.eventually (gt_mem_nhds (show (0 : ℝ) / C < δ by simpa using hδ))
  filter_upwards [up_probability_lower ha hab, hδt] with n hlow hsmall
  have hpos : 0 < C * Real.exp (-(b ^ 2) * (n * Real.log 2)) := by positivity
  refine ⟨hpos.trans_le hlow, ?_⟩
  exact (div_le_div_of_nonneg_left NNReal.zero_le_coe hpos hlow).trans_lt ((he n).symm ▸ hsmall)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L740 (via LTS Wiki)
noncomputable def window (n : ℕ) := step (n + n)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/440f58d586142330ba4ebfdf75f0682de8c0e753/proofs/mo-196711.lean#L883 (via LTS Wiki)
theorem exists_trials (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ m M : ℕ, n < m ∧ 0 < M ∧ grid m (2 * M) ≤ window n ∧
      2 * (n : ℝ) + 1 ≤ M * upProbability a m ∧
      (M : ℝ) * upProbability a m ≤ 2 * (n : ℝ) + 2 := by
  let C := 2 * (n : ℝ) + 1
  let δ := (window n : ℝ) / (2 * (C + 1))
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < δ := by
    exact div_pos (NNReal.coe_pos.mpr (step_pos _)) (by positivity)
  have he := up_probability_stride ha ha' δ hδ
  obtain ⟨m, hm, hp, hstride⟩ := ((eventually_gt_atTop n).and he).exists
  let p := upProbability a m
  have hp₁ : p ≤ 1 := up_probability_le_one a m
  let M := ⌈C / p⌉₊
  have hM : 0 < M := Nat.ceil_pos.mpr (div_pos hC hp)
  have hM₀ : C ≤ (M : ℝ) * p := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hM₁ : (M : ℝ) * p ≤ C + 1 := by
    have H := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one ((div_pos hC hp).le)).le hp.le
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at H
    linarith
  refine ⟨m, M, hm, hM, ?_, hM₀, by dsimp [C] at hM₁; linarith⟩
  have hgrid : ((grid m (2 * M) : ℝ≥0) : ℝ) = 2 * ((M : ℝ) * p) *
      ((step m : ℝ) / p) := by
    have H : ((grid m (2 * M) : ℝ≥0) : ℝ) = 2 * (M : ℝ) * (step m : ℝ) := by
      simp [grid]
    rw [H]
    field_simp [show p ≠ 0 from hp.ne']
  apply NNReal.coe_le_coe.mp
  rw [hgrid]
  calc
    _ ≤ 2 * (C + 1) * δ := by
      exact mul_le_mul (by linarith) hstride.le (by positivity) (by positivity)
    _ = _ := by dsimp [δ]; field_simp

end OMA.FastH3

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_196711
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators

namespace OMA.FastH3

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

/-- An increasing Borel event in finitely many positive-direction increments at or after T. -/
def Cyl (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (E : Set Ω) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (a b : ι → ℝ≥0) (V : Set (ι → ℝ)),
    (∀ i, T ≤ a i ∧ a i ≤ b i) ∧ MeasurableSet V ∧ IsUpperSet V ∧
      E = (fun ω i ↦ inc B (a i) (b i) ω) ⁻¹' V

variable {T U : ℝ≥0} {E F : Set Ω}

omit [MeasurableSpace Ω] in
theorem Cyl.before (h : Cyl B T E) (hs : U ≤ T) : Cyl B U E := by
  obtain ⟨ι, f, a, b, V, hab, hV, hu, rfl⟩ := h
  exact ⟨ι, f, a, b, V, fun i ↦ ⟨hs.trans (hab i).1, (hab i).2⟩, hV, hu, rfl⟩

omit [IsProbabilityMeasure P] in
theorem Cyl.null (h : Cyl B T E) (hB : IsPreBrownianReal B P) : NullMeasurableSet E P := by
  obtain ⟨ι, f, a, b, V, -, hV, -, rfl⟩ := h
  exact (incs_gaussian hB a b).aemeasurable.nullMeasurableSet_preimage hV

omit [MeasurableSpace Ω] in
theorem Cyl.inter (h : Cyl B T E) (g : Cyl B T F) : Cyl B T (E ∩ F) := by
  obtain ⟨ι, f, a, b, V, hab, hV, hu, rfl⟩ := h
  obtain ⟨κ, k, c, d, W, hcd, hW, hv, rfl⟩ := g
  let l : (ι ⊕ κ → ℝ) → (ι → ℝ) := fun x i ↦ x (.inl i)
  let r : (ι ⊕ κ → ℝ) → (κ → ℝ) := fun x i ↦ x (.inr i)
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a c, Sum.elim b d, l ⁻¹' V ∩ r ⁻¹' W, ?_,
    (hV.preimage (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)).inter
      (hW.preimage (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)), ?_, rfl⟩
  · rintro (i|i)
    · exact hab i
    · exact hcd i
  · exact fun _ _ hxy hx ↦ ⟨hu (fun i ↦ hxy (.inl i)) hx.1, hv (fun i ↦ hxy (.inr i)) hx.2⟩

omit [MeasurableSpace Ω] in
theorem Cyl.union (h : Cyl B T E) (g : Cyl B T F) : Cyl B T (E ∪ F) := by
  obtain ⟨ι, f, a, b, V, hab, hV, hu, rfl⟩ := h
  obtain ⟨κ, k, c, d, W, hcd, hW, hv, rfl⟩ := g
  let l : (ι ⊕ κ → ℝ) → (ι → ℝ) := fun x i ↦ x (.inl i)
  let r : (ι ⊕ κ → ℝ) → (κ → ℝ) := fun x i ↦ x (.inr i)
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a c, Sum.elim b d, l ⁻¹' V ∪ r ⁻¹' W, ?_,
    (hV.preimage (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)).union
      (hW.preimage (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)), ?_, rfl⟩
  · rintro (i|i)
    · exact hab i
    · exact hcd i
  · exact fun _ _ hxy hx ↦ Or.imp (hu (fun i ↦ hxy (.inl i))) (hv (fun i ↦ hxy (.inr i))) hx

def hit (B : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (z : ℝ) : Set Ω := {ω | z ≤ inc B s t ω}

omit [MeasurableSpace Ω] in
theorem cyl_hit {s t : ℝ≥0} (hs : T ≤ s) (ht : s ≤ t) (z : ℝ) : Cyl B T (hit B s t z) :=
  ⟨Unit, inferInstance, fun _ ↦ s, fun _ ↦ t, {v | z ≤ v ()}, fun _ ↦ ⟨hs,ht⟩,
   measurableSet_le measurable_const (measurable_pi_apply ()), fun _ _ h x ↦ le_trans x (h ()), rfl⟩

omit [MeasurableSpace Ω] in
theorem cyl_univ : Cyl B T univ :=
  ⟨Unit, inferInstance, fun _ ↦ T, fun _ ↦ T, univ, fun _ ↦ ⟨le_rfl,le_rfl⟩,
   MeasurableSet.univ, fun _ _ _ _ ↦ mem_univ _, rfl⟩

omit [MeasurableSpace Ω] in
theorem cyl_empty : Cyl B T ∅ :=
  ⟨Unit, inferInstance, fun _ ↦ T, fun _ ↦ T, ∅, fun _ ↦ ⟨le_rfl,le_rfl⟩,
   MeasurableSet.empty, fun _ _ _ h ↦ h.elim, rfl⟩

/-- Orthogonal projection against just one increment. -/
theorem regression {ι : Type} (hB : IsPreBrownianReal B P) (s d : ℝ≥0)
    (a b : ι → ℝ≥0) (c : ι → ℝ)
    (hc : ∀ i, c i * d = cov[inc B s (s+d), inc B (a i) (b i); P]) :
    IndepFun (inc B s (s+d)) (fun ω i ↦ inc B (a i) (b i) ω - c i * inc B s (s+d) ω) P := by
  let X : Unit → Ω → ℝ := fun _ ↦ inc B s (s+d)
  let Y : ι → Ω → ℝ := fun i ω ↦ inc B (a i) (b i) ω - c i * inc B s (s+d) ω
  have hX := (inc_gaussian hB s (s+d)).memLp_two
  have hY i := (inc_gaussian hB (a i) (b i)).memLp_two
  have hg : IsGaussianProcess (Sum.elim X Y) P := by
    apply hB.isGaussianProcess.of_isGaussianProcess
    rintro (i|i)
    · exact ⟨{s, s+d},
        { toFun x := x ⟨s+d, by simp⟩ - x ⟨s, by simp⟩
          map_add' x y := by simp; abel
          map_smul' t x := by simp; ring }, fun _ ↦ rfl⟩
    · exact ⟨{s, s+d, a i, b i},
        { toFun x := x ⟨b i, by simp⟩ - x ⟨a i, by simp⟩ -
            c i * (x ⟨s+d, by simp⟩ - x ⟨s, by simp⟩)
          map_add' x y := by simp; ring
          map_smul' t x := by simp; ring }, fun _ ↦ rfl⟩
  have hi : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P := by
    apply hg.indepFun_of_covariance_eq_zero
    · exact fun _ ↦ hX.aemeasurable
    · exact fun i ↦ ((hY i).sub (hX.const_mul (c i))).aemeasurable
    · intro _ i
      unfold X Y
      rw [covariance_fun_sub_right hX (hY i) (hX.const_mul (c i)), covariance_const_mul_right,
        covariance_self hX.aemeasurable, inc_variance hB, hc, sub_self]
  exact hi.comp (measurable_pi_apply ()) measurable_id

omit [IsProbabilityMeasure P] in
theorem indep_real {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {X : Ω → α} {Y : Ω → β} {S : Set α} {W : Set β}
    (hi : IndepFun X Y P) (hs : MeasurableSet S) (hw : MeasurableSet W) :
    P.real (Y ⁻¹' W ∩ X ⁻¹' S) = P.real (X ⁻¹' S) * P.real (Y ⁻¹' W) := by
  rw [inter_comm, Measure.real, hi.measure_inter_preimage_eq_mul _ _ hs hw, ENNReal.toReal_mul]
  rfl

theorem miss_mul (hB : IsPreBrownianReal B P) {s d : ℝ≥0} (z : ℝ)
    (hE : Cyl B (s+d) E) :
    P.real (E \ hit B s (s+d) z) = (1 - P.real (hit B s (s+d) z)) * P.real E := by
  obtain ⟨ι, f, a, b, V, hab, hV, -, rfl⟩ := hE
  have hi := regression hB s d a b (fun _ ↦ 0) (fun i ↦ by
    rw [zero_mul, inc_cov_zero hB (le_self_add) (hab i).1 (hab i).2])
  simp only [zero_mul, sub_zero] at hi
  have hm := (cyl_hit (B := B) (T := s) le_rfl (le_self_add (b := d)) z).null hB
  rw [← probReal_compl_eq_one_sub₀ hm]
  exact indep_real hi (measurableSet_Ici (a := z)).compl hV

/-- Freeze the Gaussian regression at the trial threshold. On success, the frozen
event is smaller than the true one, and on failure it is larger. -/
theorem hit_mul (hB : IsPreBrownianReal B P) {s d : ℝ≥0} (hd : 0 < d) (z : ℝ)
    (hE : Cyl B T E) :
    P.real (hit B s (s+d) z) * P.real E ≤ P.real (E ∩ hit B s (s+d) z) := by
  obtain ⟨ι, f, a, b, V, hab, hV, hu, rfl⟩ := hE
  let X := inc B s (s+d)
  let Y : Ω → ι → ℝ := fun ω i ↦ inc B (a i) (b i) ω
  let c : ι → ℝ := fun i ↦ cov[X, inc B (a i) (b i); P] / d
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hc (i : ι) : 0 ≤ c i := div_nonneg
    (inc_cov_nonneg hB le_self_add (hab i).2) hd'.le
  let Z : Ω → ι → ℝ := fun ω i ↦ Y ω i - c i * X ω
  have hi : IndepFun X Z P := regression hB s d a b c fun i ↦ div_mul_cancel₀ _ hd'.ne'
  let W := (fun (v : ι → ℝ) i ↦ v i + c i * z) ⁻¹' V
  have hW : MeasurableSet W := hV.preimage
    (measurable_pi_lambda _ fun i ↦ (measurable_pi_apply _).add measurable_const)
  let A := hit B s (s+d) z
  have hm : NullMeasurableSet A P := (cyl_hit (T := s) le_rfl le_self_add z).null hB
  have h₁ : P.real A * P.real (Z ⁻¹' W) ≤ P.real (Y ⁻¹' V ∩ A) := by
    have h := indep_real hi (measurableSet_Ici (a := z)) hW
    change P.real (Z ⁻¹' W ∩ A) = _ at h
    rw [← show P.real (Z ⁻¹' W ∩ A) = P.real A * P.real (Z ⁻¹' W) from h]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    refine ⟨hu (a := fun i ↦ Z ω i + c i * z) ?_ hω.1, hω.2⟩
    intro i
    dsimp [Z]
    linarith [mul_le_mul_of_nonneg_left (show z ≤ X ω from hω.2) (hc i)]
  have h₂ : P.real (Y ⁻¹' V \ A) ≤ (1 - P.real A) * P.real (Z ⁻¹' W) := by
    rw [← probReal_compl_eq_one_sub₀ hm]
    have h : P.real (Z ⁻¹' W ∩ Aᶜ) = P.real Aᶜ * P.real (Z ⁻¹' W) :=
      indep_real hi (measurableSet_Ici (a := z)).compl hW
    rw [← h]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    refine ⟨hu (a := Y ω) ?_ hω.1, hω.2⟩
    intro i
    change Y ω i ≤ Y ω i - c i * X ω + c i * z
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge (show ¬ z ≤ X ω from hω.2)) (hc i)]
  change P.real A * P.real (Y ⁻¹' V) ≤ P.real (Y ⁻¹' V ∩ A)
  rcases le_total (P.real (Y ⁻¹' V)) (P.real (Z ⁻¹' W)) with h|h
  · exact (mul_le_mul_of_nonneg_left h measureReal_nonneg).trans h₁
  · have hm' := measureReal_inter_add_sdiff₀ (s := Y ⁻¹' V) hm
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr measureReal_le_one))
    linarith

end OMA.FastH3

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_196711
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators

namespace OMA.FastH3

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

noncomputable section

def target (i : ℕ) : ℝ := 1 - 1 / ((i : ℝ) + 1)
def budget (η : ℝ) (i : ℕ) : ℝ := η / 2 ^ i

theorem budget_pos {η : ℝ} (hη : 0 < η) (i : ℕ) : 0 < budget η i := by
  unfold budget
  positivity

theorem budget_succ (η : ℝ) (i : ℕ) : budget η (i+1) = budget η i / 2 := by
  rw [budget, budget, pow_succ, div_mul_eq_div_div]

/-- One search level has M trials. A trial leaves a buffer of length b,
then tests an increment of dyadic length step m against z. -/
structure Stage where
  m : ℕ
  M : ℕ
  a : ℝ
  δ : ℝ
  b : ℝ≥0

def Stage.d (S : Stage) := S.b + step S.m
def Stage.z (S : Stage) := S.a * gauge (step S.m)
def Stage.p (S : Stage) := upProbability S.a S.m

structure Valid (S : Stage) (i : ℕ) (q : ℝ) (w : ℝ≥0) : Prop where
  bpos : 0 < S.b
  δpos : 0 < S.δ
  small : S.d < step i
  fit : (S.M : ℝ≥0) * S.d ≤ w
  miss : (1 - S.p) ^ S.M ≤ q / 4
  margin : target i * gauge S.d + S.δ + S.δ ≤ S.z
  edge : (S.b : ℝ) / S.δ ^ 2 ≤ q / 8

theorem Stage.dpos (S : Stage) : 0 < S.d := add_pos_of_nonneg_of_pos zero_le (step_pos _)
theorem Stage.pnonneg (S : Stage) : 0 ≤ S.p := measureReal_nonneg
theorem Stage.ple (S : Stage) : S.p ≤ 1 := up_probability_le_one _ _

theorem Valid.dlt {S : Stage} {i : ℕ} {q : ℝ} {w : ℝ≥0} (h : Valid S i q w) : S.d < 1 :=
  h.small.trans_le (show step i ≤ 1 from (step_antitone (Nat.zero_le i)).trans (by simp [step]))

theorem exists_stage (i : ℕ) {q : ℝ} (hq : 0 < q) {w : ℝ≥0} (hw : 0 < w) :
    ∃ S : Stage, Valid S i q w := by
  let a := (target i + 1) / 2
  have ht : target i < 1 := sub_lt_self _ (by positivity)
  have ha : target i < a := by dsimp [a]; linarith
  have ha₁ : a < 1 := by dsimp [a]; linarith
  have ha₀ : 0 ≤ a := by
    have h : 1 / ((i : ℝ) + 1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    dsimp [a,target]
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hnw, hne⟩ := ((step_tendsto.eventually (gt_mem_nhds (step_pos i))).and
    ((step_tendsto.eventually (gt_mem_nhds hw)).and
      (hlim.eventually (gt_mem_nhds (by positivity : 0 < q / 4))))).exists
  obtain ⟨m, M, hnm, hM, hfit, hp, -⟩ := exists_trials n ha₀ ha₁
  have hh : step m + step m ≤ step n := by
    have h := step_antitone (show n+1 ≤ m from hnm)
    have h' : step (n+1) + step (n+1) = step n := by
      unfold step
      rw [pow_succ]
      ring
    exact (add_le_add h h).trans_eq h'
  have hm : step m < 1 := (le_self_add.trans hh).trans_lt
    (hn.trans_le ((step_antitone (Nat.zero_le i)).trans (by simp [step])))
  have hg := gauge_pos (step_pos _) hm
  let δ := ((a - target i) * gauge (step m)) / 4
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr ha) hg) (by norm_num)
  have hc : ContinuousAt (fun b : ℝ≥0 ↦ target i * gauge (b + step m) + δ + δ) 0 := by
    have hnz : (↑((0 : ℝ≥0) + step m) : ℝ) ≠ 0 := by
      simpa using (NNReal.coe_ne_zero.mpr (step_pos m).ne')
    unfold gauge
    fun_prop (disch := first | exact hnz | exact one_div_ne_zero hnz)
  have h₀ : target i * gauge ((0 : ℝ≥0) + step m) + δ + δ < a * gauge (step m) := by
    rw [zero_add]
    dsimp [δ]
    nlinarith
  have hc' : ContinuousAt (fun b : ℝ≥0 ↦ (b : ℝ) / δ ^ 2) 0 := by fun_prop
  have h₀' : ((0 : ℝ≥0) : ℝ) / δ ^ 2 < q / 8 := by simp [hq]
  obtain ⟨k, hk, hmg, he⟩ := ((step_tendsto.eventually (gt_mem_nhds (step_pos m))).and
    (((hc.tendsto.comp step_tendsto).eventually (gt_mem_nhds h₀)).and
      ((hc'.tendsto.comp step_tendsto).eventually (gt_mem_nhds h₀')))).exists
  have hdk : step k + step m ≤ step n := (add_le_add_left hk.le _).trans hh
  refine ⟨⟨m, M, a, δ, step k⟩, step_pos k, hδ, hdk.trans_lt hn, ?_, ?_, hmg.le, he.le⟩
  · change (M : ℝ≥0) * (step k + step m) ≤ w
    calc
      _ ≤ M * (step m + step m) := mul_le_mul_of_nonneg_left (add_le_add_left hk.le _) zero_le
      _ = grid m (2 * M) := by simp [grid]; ring
      _ ≤ window n := hfit
      _ ≤ step n := step_antitone (by omega)
      _ ≤ w := hnw.le
  · change (1 - upProbability a m) ^ M ≤ q / 4
    have H := Real.one_sub_div_pow_le_exp_neg (n := M) (t := (M : ℝ) * upProbability a m)
      (mul_le_of_le_one_right (by positivity) (up_probability_le_one _ _))
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast hM.ne')] at H
    exact (H.trans (Real.exp_le_exp.mpr (by linarith : -(M * upProbability a m) ≤ -(n : ℝ)))).trans hne.le

theorem schedule {η : ℝ} (hη : 0 < η) :
    ∃ (S : ℕ → Stage) (w : ℕ → ℝ≥0), w 0 = 1 ∧ (∀ i, w (i+1) = (S i).b) ∧
      (∀ i, Valid (S i) i (budget η i) (w i)) ∧ Tendsto (fun i ↦ (S i).d) atTop (𝓝[>] 0) := by
  let W := {w : ℝ≥0 // 0 < w}
  have hs (i : ℕ) (w : W) := exists_stage i (budget_pos hη i) w.2
  let f : ℕ → W → Stage := fun i w ↦ (hs i w).choose
  have hv (i : ℕ) (w : W) : Valid (f i w) i (budget η i) w.1 := (hs i w).choose_spec
  let w : ℕ → W := Nat.rec ⟨1, one_pos⟩ (fun i u ↦ ⟨(f i u).b, (hv i u).bpos⟩)
  let S : ℕ → Stage := fun i ↦ f i (w i)
  refine ⟨S, fun i ↦ (w i).1, rfl, fun _ ↦ rfl, fun i ↦ hv i (w i), ?_⟩
  refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr (.of_forall fun i ↦ (S i).dpos)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds step_tendsto
    (fun _ ↦ zero_le) (fun i ↦ (hv i (w i)).small.le)

end
end OMA.FastH3

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_196711
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators

namespace OMA.FastH3

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

noncomputable section

/-- A single cylinder carries all the prescribed downward tests, including
zero denominators. Its probability is independent of the starting time. -/
def down (B : ℝ≥0 → Ω → ℝ) (F : Finset ℝ≥0) (t : ℝ≥0) : Set Ω :=
  {ω | ∀ h ∈ F, -(1 / 2 : ℝ) ≤ ratio B ω t h}

def downBox (F : Finset ℝ≥0) : Set (F → ℝ) :=
  ⋂ h : F, {x : F → ℝ | -(1 / 2 : ℝ) ≤ x h / gauge h}

theorem downBox_meas (F : Finset ℝ≥0) : MeasurableSet (downBox F) :=
  MeasurableSet.iInter fun h ↦ measurableSet_le measurable_const
    ((measurable_pi_apply h).div_const _)

omit [MeasurableSpace Ω] in
theorem down_eq (B : ℝ≥0 → Ω → ℝ) (F : Finset ℝ≥0) (t : ℝ≥0) :
    down B F t = (fun ω h ↦ inc B t (t + h.val) ω) ⁻¹' downBox F := by
  ext ω
  simp [down, downBox, inc, ratio, gauge]

omit [MeasurableSpace Ω] in
theorem cyl_down (B : ℝ≥0 → Ω → ℝ) (F : Finset ℝ≥0) (t : ℝ≥0) : Cyl B t (down B F t) := by
  refine ⟨F, inferInstance, fun _ ↦ t, fun h ↦ t + h.val, downBox F,
    fun _ ↦ ⟨le_rfl, le_self_add⟩, downBox_meas _, ?_, down_eq _ _ _⟩
  intro x y hxy hx
  refine mem_iInter.mpr fun h ↦ ?_
  exact le_trans (mem_iInter.mp hx h) (div_le_div_of_nonneg_right (hxy h)
    (show 0 ≤ gauge h from Real.sqrt_nonneg _))

omit [IsProbabilityMeasure P] in
theorem down_law (hB : IsPreBrownianReal B P) (F : Finset ℝ≥0) (t : ℝ≥0) :
    P.real (down B F t) = (BrownianReal.projectiveFamily F).real (downBox F) := by
  rw [down_eq]
  exact ((hB.shift t).hasLaw F).measureReal_eq (p := fun x ↦ x ∈ downBox F) (downBox_meas _)

/-- A short edge of a trial interval costs only its Chebyshev bound. -/
theorem edge_cost (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real (hit B s t (-δ))ᶜ ≤ ((t - s : ℝ≥0) : ℝ) / δ ^ 2 := by
  have h := meas_ge_le_variance_div_sq (inc_gaussian hB s (s + (t - s))).memLp_two hδ
  rw [inc_mean hB, inc_variance hB, add_tsub_cancel_of_le hst] at h
  have h' : P (hit B s t (-δ))ᶜ ≤ ENNReal.ofReal (((t - s : ℝ≥0) : ℝ) / δ ^ 2) := by
    refine (measure_mono ?_).trans h
    intro ω hω
    change δ ≤ |inc B s t ω - 0|
    have hlt : inc B s t ω < -δ := lt_of_not_ge hω
    rw [sub_zero]
    exact (show δ ≤ -inc B s t ω by linarith).trans (neg_le_abs _)
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h').trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem add_edge (hB : IsPreBrownianReal B P) {S : Stage} {i : ℕ} {q : ℝ} {w : ℝ≥0}
    (hv : Valid S i q w) {s t : ℝ≥0} (hst : s ≤ t) (hb : t ≤ s + S.b) (E : Set Ω) :
    P.real E - q / 8 ≤ P.real (E ∩ hit B s t (-S.δ)) := by
  have hs : t - s ≤ S.b := tsub_le_iff_right.mpr (by rwa [add_comm])
  have hc := (edge_cost hB hst hv.δpos).trans
    ((div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hs) (sq_nonneg _)).trans hv.edge)
  have he : P.real (E \ hit B s t (-S.δ)) ≤ q / 8 :=
    (measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)).trans hc
  have hm := (cyl_hit (B := B) (T := s) le_rfl hst (-S.δ)).null hB
  linarith [measureReal_inter_add_sdiff₀ (s := E) hm]

def trial (B : ℝ≥0 → Ω → ℝ) (S : Stage) (x : ℝ≥0) : Set Ω :=
  hit B (x + S.b) (x + S.b + step S.m) S.z

def edges (B : ℝ≥0 → Ω → ℝ) (S : Stage) (x : ℝ≥0) (D : ℝ≥0 → Set Ω)
    (t : ℝ≥0) : Set Ω :=
  (D t ∩ hit B t (x + S.b) (-S.δ)) ∩ hit B (x + S.d) (t + S.d) (-S.δ)

/-- An arbitrary terminal condition is allowed at each deterministic time t. -/
def Feasible (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (D : ℝ≥0 → Set Ω)
    (x w : ℝ≥0) (α : ℝ) : Prop :=
  ∀ t ∈ Icc x (x+w), Cyl B t (D t) ∧ α ≤ P.real (D t)

theorem feasible_edges (hB : IsPreBrownianReal B P) {S : Stage} {i : ℕ} {q : ℝ} {w : ℝ≥0}
    (hv : Valid S i q w) {x : ℝ≥0} {D : ℝ≥0 → Set Ω} {α : ℝ}
    (hD : Feasible B P D x S.b α) :
    Feasible B P (edges B S x D) x S.b (α - q / 4) := by
  intro t ht
  obtain ⟨hC, hα⟩ := hD t ht
  have h₁ : t ≤ x + S.d := ht.2.trans (add_le_add_right le_self_add _)
  have h₂ : x + S.d ≤ t + S.d := add_le_add_left ht.1 _
  refine ⟨(hC.inter (cyl_hit le_rfl ht.2 _)).inter (cyl_hit h₁ h₂ _), ?_⟩
  have ha := add_edge hB hv ht.2 (add_le_add_left ht.1 _) (D t)
  have hb : t + S.d ≤ x + S.d + S.b := by
    rw [add_right_comm x]
    exact add_le_add_left ht.2 _
  have hc := add_edge hB hv h₂ hb (D t ∩ hit B t (x + S.b) (-S.δ))
  unfold edges
  linarith

omit [MeasurableSpace Ω] in
theorem edge_transfer {S : Stage} {i : ℕ} {q : ℝ} {w : ℝ≥0}
    (hv : Valid S i q w) {x t : ℝ≥0} {D : ℝ≥0 → Set Ω} {ω : Ω}
    (he : ω ∈ edges B S x D t) (ha : ω ∈ trial B S x) :
    ω ∈ D t ∧ target i ≤ ratio B ω t S.d := by
  have h₁ : -S.δ ≤ B (x + S.b) ω - B t ω := he.1.2
  have h₂ : -S.δ ≤ B (t + S.d) ω - B (x + S.d) ω := he.2
  have h₃ : S.z ≤ B (x + S.b + step S.m) ω - B (x + S.b) ω := ha
  rw [add_assoc] at h₃
  change S.z ≤ B (x + S.d) ω - B (x + S.b) ω at h₃
  refine ⟨he.1.1, (le_div_iff₀ (gauge_pos S.dpos hv.dlt)).mpr ?_⟩
  linarith [hv.margin]

end
end OMA.FastH3

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_196711
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators

namespace OMA.FastH3

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

noncomputable section

/-- A finite set of possible output times plus an increasing cylinder which
guarantees success and whose probability has a specified lower bound. -/
def Offer (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (G : ℝ≥0 → Ω → Prop)
    (x w : ℝ≥0) (r : ℝ) : Prop :=
  ∃ E : Set Ω, Cyl B x E ∧ r ≤ P.real E ∧ ∃ F : Finset ℝ≥0,
    ∀ ω ∈ E, ∃ t ∈ F, t ∈ Icc x (x+w) ∧ G t ω

omit [IsProbabilityMeasure P] in
theorem Offer.weaken {G H : ℝ≥0 → Ω → Prop} {x w v : ℝ≥0} {r s : ℝ}
    (h : Offer B P G x w r) (hw : w ≤ v) (hr : s ≤ r)
    (hG : ∀ t ω, G t ω → H t ω) : Offer B P H x v s := by
  obtain ⟨E, he, hp, F, hf⟩ := h
  refine ⟨E, he, hr.trans hp, F, ?_⟩
  intro ω hω
  obtain ⟨t, ht, hI, hg⟩ := hf ω hω
  exact ⟨t, ht, ⟨hI.1, hI.2.trans (add_le_add_right hw _)⟩, hG t ω hg⟩

/-- Combine the left buffer on success with the entire later search on failure.
Keeping the union, without excluding trial hits on the right, preserves monotonicity. -/
theorem branch (hB : IsPreBrownianReal B P) {G : ℝ≥0 → Ω → Prop} {x w : ℝ≥0}
    {S : Stage} {r s : ℝ}
    (hl : Offer B P (fun t ω ↦ ω ∈ trial B S x → G t ω) x S.b r)
    (hr : Offer B P G (x + S.d) w s) :
    Offer B P G x (S.d + w) (S.p * r + (1 - S.p) * s) := by
  obtain ⟨L, hL, hpl, F, hf⟩ := hl
  obtain ⟨R, hR, hpr, K, hk⟩ := hr
  let A := trial B S x
  let E := (L ∩ A) ∪ R
  have hA : Cyl B x A := cyl_hit le_self_add le_self_add _
  have hp : P.real A = S.p := up_probability hB (x + S.b) S.a S.m
  have h₁ : S.p * r ≤ P.real (E ∩ A) := by
    refine (mul_le_mul_of_nonneg_left hpl S.pnonneg).trans ?_
    rw [← hp]
    exact (hit_mul hB (s := x + S.b) (step_pos S.m) S.z hL).trans
      (measureReal_mono (fun _ h ↦ ⟨Or.inl h, h.2⟩) (measure_ne_top _ _))
  have h₂ : (1 - S.p) * s ≤ P.real (E \ A) := by
    refine (mul_le_mul_of_nonneg_left hpr (sub_nonneg.mpr S.ple)).trans ?_
    have hR' : Cyl B (x + S.b + step S.m) R := by rwa [add_assoc]
    have hm : P.real (R \ A) = (1 - P.real A) * P.real R := miss_mul hB S.z hR'
    rw [← hp, ← hm]
    exact measureReal_mono (fun _ h ↦ ⟨Or.inr h.1, h.2⟩) (measure_ne_top _ _)
  refine ⟨E, (hL.inter hA).union (hR.before le_self_add),
    (add_le_add h₁ h₂).trans_eq (measureReal_inter_add_sdiff₀ (hA.null hB)), F ∪ K, ?_⟩
  intro ω hω
  rcases hω with h | h
  · obtain ⟨t, ht, hI, hg⟩ := hf ω h.1
    have hbw : S.b ≤ S.d + w := (show S.b ≤ S.d from le_self_add).trans le_self_add
    exact ⟨t, Finset.mem_union_left _ ht,
      ⟨hI.1, hI.2.trans (add_le_add_right hbw _)⟩, hg h.2⟩
  · obtain ⟨t, ht, hI, hg⟩ := hk ω h
    exact ⟨t, Finset.mem_union_right _ ht,
      ⟨le_self_add.trans hI.1, hI.2.trans_eq (add_assoc _ _ _)⟩, hg⟩

/-- The loss from M unsuccessful trials is geometric even when the terminal
condition uses increments overlapping the trial intervals. -/
theorem many_trials (hB : IsPreBrownianReal B P)
    {G : ℝ≥0 → Ω → Prop} {S : Stage} {D : ℝ≥0 → Set Ω} {α β : ℝ}
    (child : ∀ x, Feasible B P D x S.b α →
      Offer B P (fun t ω ↦ ω ∈ trial B S x → G t ω) x S.b β)
    (m : ℕ) (x : ℝ≥0) (hD : Feasible B P D x (m * S.d) α) :
    Offer B P G x (m * S.d) ((1 - (1 - S.p)^m) * β) := by
  induction m generalizing x with
  | zero =>
    refine ⟨∅, cyl_empty, by simp, ∅, fun ω h ↦ h.elim⟩
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * S.d) S.d] at hD ⊢
    have hL : Feasible B P D x S.b α := by
      intro t ht
      have hbw : S.b ≤ S.d + m * S.d := (show S.b ≤ S.d from le_self_add).trans le_self_add
      exact hD t ⟨ht.1, ht.2.trans (add_le_add_right hbw _)⟩
    have hR : Feasible B P D (x + S.d) (m * S.d) α := by
      intro t ht
      exact hD t ⟨le_self_add.trans ht.1, ht.2.trans_eq (add_assoc _ _ _)⟩
    have h := branch hB (child x hL) (ih _ hR)
    rw [show (1 - (1 - S.p) ^ (m + 1)) * β =
      S.p * β + (1 - S.p) * ((1 - (1 - S.p)^m) * β) by rw [pow_succ]; ring]
    exact h

def goal (B : ℝ≥0 → Ω → ℝ) (S : ℕ → Stage) (D : ℝ≥0 → Set Ω) (i r : ℕ)
    (t : ℝ≥0) (ω : Ω) : Prop :=
  ω ∈ D t ∧ ∀ j, i ≤ j → j < i + r → target j ≤ ratio B ω t (S j).d

theorem search (hB : IsPreBrownianReal B P) {η : ℝ} (hη : 0 < η) {S : ℕ → Stage}
    {w : ℕ → ℝ≥0} (hw : ∀ i, w (i+1) = (S i).b)
    (hv : ∀ i, Valid (S i) i (budget η i) (w i))
    (r i : ℕ) (x : ℝ≥0) (D : ℝ≥0 → Set Ω) (α : ℝ)
    (hD : Feasible B P D x (w i) α) :
    Offer B P (goal B S D i r) x (w i) (α - budget η i) := by
  induction r generalizing i x D α with
  | zero =>
    have hx := hD x ⟨le_rfl, le_self_add⟩
    refine ⟨D x, hx.1, (sub_le_self _ (budget_pos hη i).le).trans hx.2, {x},
      fun ω h ↦ ⟨x, Finset.mem_singleton_self _, ⟨le_rfl, le_self_add⟩, h, ?_⟩⟩
    intro j hj hj'
    omega
  | succ r ih =>
    let β := α - budget η i / 4 - budget η (i+1)
    have child (y : ℝ≥0) (hy : Feasible B P D y (S i).b α) :
        Offer B P (fun t ω ↦ ω ∈ trial B (S i) y → goal B S D i (r+1) t ω) y (S i).b β := by
      have he := feasible_edges hB (hv i) hy
      rw [← hw] at he
      have h := ih (i+1) y _ _ he
      refine h.weaken (hw i).le le_rfl ?_
      intro t ω ht ha
      obtain ⟨hd, hu⟩ := edge_transfer (hv i) ht.1 ha
      refine ⟨hd, ?_⟩
      intro j hj hj'
      by_cases hji : j = i
      · subst j
        exact hu
      · exact ht.2 j (by omega) (by omega)
    have hD' : Feasible B P D x ((S i).M * (S i).d) α :=
      fun t ht ↦ hD t ⟨ht.1, ht.2.trans (add_le_add_right (hv i).fit _)⟩
    have h := many_trials hB child (S i).M x hD'
    refine h.weaken (hv i).fit ?_ (fun _ _ h ↦ h)
    have hα : α ≤ 1 := (hD x ⟨le_rfl, le_self_add⟩).2.trans measureReal_le_one
    have hβ : β ≤ 1 := by
      dsimp [β]
      linarith [budget_pos hη i, budget_pos hη (i+1)]
    have hn := pow_nonneg (sub_nonneg.mpr (S i).ple) (S i).M
    have hc := (mul_le_of_le_one_right hn hβ).trans (hv i).miss
    have ht : β = α - budget η i / 4 - budget η i / 2 := by
      rw [← budget_succ]
    linarith

end
end OMA.FastH3

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_196711 OMA.FastH3
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators

theorem OMA.solution : OMA.R_mo_196711_R1.H3 := by
  intro Ω _ P _ B hB η hη
  have hη' : 0 < (η : ℝ) := by exact_mod_cast hη
  obtain ⟨S, w, hw₀, hw, hv, ht⟩ := schedule hη'
  refine ⟨fun i ↦ (S i).d, ht, ?_⟩
  intro n F
  let D := down B F
  have hD : Feasible B P D 0 (w 0) (P.real (D 0)) := by
    intro t _
    exact ⟨cyl_down _ _ _, (down_law hB F 0).trans (down_law hB F t).symm |>.le⟩
  obtain ⟨E, he, hp, G, hg⟩ := OMA.FastH3.search hB hη' hw hv (n+1) 0 0 D _ hD
  refine ⟨G, ?_⟩
  have hd : {ω | ∃ h ∈ F, ratio B ω 0 h < -(1 / 2 : ℝ)} = (D 0)ᶜ := by
    ext ω
    simp [D, down]
  rw [hd]
  refine (measure_mono (t := Eᶜ) ?_).trans ?_
  · intro ω hω heω
    obtain ⟨t, ht, hI, hG⟩ := hg ω heω
    exact hω ⟨t, ht, by simpa [hw₀] using hI.2,
      fun j hj ↦ hG.2 j (Nat.zero_le _) (by omega), hG.1⟩
  · rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, measure_ne_top _ _⟩),
        ENNReal.toReal_add ENNReal.coe_ne_top (measure_ne_top _ _), ENNReal.coe_toReal]
    change P.real Eᶜ ≤ (η : ℝ) + P.real (D 0)ᶜ
    rw [probReal_compl_eq_one_sub₀ (he.null hB),
      probReal_compl_eq_one_sub₀ ((cyl_down B F 0).null hB)]
    simp only [budget, pow_zero, div_one] at hp
    linarith
