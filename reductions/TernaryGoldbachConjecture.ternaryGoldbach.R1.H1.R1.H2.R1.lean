import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1

/-!
The last circle-method step for the smoothed ternary correlation. References
are to H. A. Helfgott, The ternary Goldbach conjecture is true, arXiv:1312.7748v2.
The two arc budgets also allow the constants of the Reams formalization,
TernaryGoldbach/Helfgott/Inputs.lean; no external proof files are imported.
All circle integrals use Haar probability measure. The estimates are for the
full series, not for sharp truncations of the individual exponential sums.
-/
namespace OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1

open Finset MeasureTheory ArithmeticFunction Filter
open scoped Topology
open OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1.GoldbachFourier (coefficient product_coeff)

/-- Extracting one coefficient is continuous for uniform convergence on the circle. -/
theorem coeff_continuous (j : ℤ) :
    Continuous (fun f : C(AddCircle (1:ℝ), ℂ) => fourierCoeff f j) := by
  simp_rw [← fourierCoeff_toLp, ← fourierBasis_repr]
  exact (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).continuous.comp
    (fourierBasis.repr.continuous.comp (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ).continuous)

/-- Absolute summability of the coefficients gives convergence in the uniform norm. -/
theorem uniform_series (u : ℕ → ℂ) (hu : Summable (fun k => ‖u k‖)) :
    Summable (fun k => u k • (fourier (k:ℤ) : C(AddCircle (1:ℝ), ℂ))) := by
  apply Summable.of_norm
  simpa only [norm_smul, fourier_norm, mul_one] using hu

/-- Positive frequencies stabilize the coefficient before the polynomials themselves stabilize. -/
theorem finite_stability (n : ℕ) (s : Finset ℕ) (hs : Ioc 0 n ⊆ s)
    (u v z : ℕ → ℂ) (hu : u 0 = 0) (hv : v 0 = 0) (hz : z 0 = 0) :
    let P := fun (d : Finset ℕ) (w : ℕ → ℂ) (α : AddCircle (1:ℝ)) =>
      ∑ k ∈ d, w k * fourier (k:ℤ) α
    fourierCoeff (fun α => P s u α * P s v α * P s z α) n =
      fourierCoeff (fun α => P (Ioc 0 n) u α * P (Ioc 0 n) v α * P (Ioc 0 n) z α) n := by
  intro P
  dsimp only [P]
  rw [product_coeff, product_coeff]
  symm
  refine sum_subset (product_subset_product hs (product_subset_product hs hs)) ?_
  rintro ⟨a,b,c⟩ _ hout
  by_cases h : a+b+c=n
  · rw [if_pos h]
    by_cases ha : a=0
    · simp [ha,hu]
    by_cases hb : b=0
    · simp [hb,hv]
    by_cases hc : c=0
    · simp [hc,hz]
    exact (hout (by simp only [mem_product, mem_Ioc]; omega)).elim
  · exact if_neg h

/-- The identity from the infinite circle integral to the *exact* index box in the target.
It does not assert that truncation preserves either arc integral in isolation. -/
theorem truncate_coefficient (n : ℕ) (u v z : ℕ → ℂ)
    (hU : Summable (fun k => ‖u k‖)) (hV : Summable (fun k => ‖v k‖))
    (hZ : Summable (fun k => ‖z k‖)) (hu : u 0 = 0) (hv : v 0 = 0) (hz : z 0 = 0) :
    let S := fun (w : ℕ → ℂ) (α : AddCircle (1:ℝ)) => ∑' k : ℕ, w k * fourier (k:ℤ) α
    let P := fun (w : ℕ → ℂ) (α : AddCircle (1:ℝ)) => ∑ k ∈ Ioc 0 n, w k * fourier (k:ℤ) α
    fourierCoeff (fun α => S u α * S v α * S z α) n =
      fourierCoeff (fun α => P u α * P v α * P z α) n := by
  classical
  intro S P
  let T := fun (w : ℕ → ℂ) (k : ℕ) => w k • (fourier (k:ℤ) : C(AddCircle (1:ℝ), ℂ))
  let F := fun (w : ℕ → ℂ) => ∑' k : ℕ, T w k
  let A := fun (w : ℕ → ℂ) (s : Finset ℕ) => ∑ k ∈ s, T w k
  have conv (w : ℕ → ℂ) (h : Summable (fun k => ‖w k‖)) :
      Tendsto (A w) atTop (𝓝 (F w)) := (uniform_series w h).hasSum
  have val (w : ℕ → ℂ) (h : Summable (fun k => ‖w k‖)) (α : AddCircle (1:ℝ)) :
      S w α = F w α := ContinuousMap.tsum_apply (uniform_series w h) α
  simp_rw [val u hU, val v hV, val z hZ]
  change fourierCoeff (⇑(F u * F v * F z)) n = _
  have lim := ((coeff_continuous (n:ℤ)).tendsto (F u * F v * F z)).comp
    (((conv u hU).mul (conv v hV)).mul (conv z hZ))
  apply tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (Ioc 0 n)] with s hs
  change fourierCoeff (fun α => A u s α * A v s α * A z s α) n = _
  simpa only [A, T, P, ContinuousMap.mul_apply, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul] using finite_stability n s hs u v z hu hv hz

/-- Major arcs and their actual complement partition the coefficient without a boundary error. -/
theorem arc_split (n : ℤ) (F G : AddCircle (1:ℝ) → ℂ) (hf : Continuous F) (hg : Continuous G)
    (M : Set (AddCircle (1:ℝ))) (hM : MeasurableSet M) :
    let K := fun α => fourier (-n) α * (F α * F α * G α)
    fourierCoeff (fun α => F α * F α * G α) n =
      (∫ α in M, K α ∂AddCircle.haarAddCircle) + ∫ α in Mᶜ, K α ∂AddCircle.haarAddCircle := by
  intro K
  exact (integral_add_compl hM (((fourier (-n)).continuous.mul ((hf.mul hf).mul hg)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).symm

/-- Weighted local energy majorizes the modulus of the oscillatory minor-arc integral. -/
theorem arc_mass (n : ℤ) (F G : AddCircle (1:ℝ) → ℂ) (m : Set (AddCircle (1:ℝ))) :
    ‖∫ α in m, fourier (-n) α * (F α * F α * G α) ∂AddCircle.haarAddCircle‖ ≤
      ∫ α in m, ‖F α‖ ^ 2 * ‖G α‖ ∂AddCircle.haarAddCircle := by
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards with α
  rw [norm_mul, show ‖fourier (-n) α‖ = 1 from Circle.norm_coe _, one_mul,
    norm_mul, norm_mul, pow_two]

/-- Parseval in the uniform model of the circle. -/
theorem parseval_circle (F : C(AddCircle (1:ℝ), ℂ)) :
    (∫ α, ‖F α‖^2 ∂AddCircle.haarAddCircle) = ∑' j : ℤ, ‖fourierCoeff F j‖^2 := by
  have h := tsum_sq_fourierCoeff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F)
  simp_rw [fourierCoeff_toLp] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) AddCircle.haarAddCircle (𝕜 := ℂ) F] with α ha
  rw [ha]

/-- Local L-infinity times global L-squared, with Parseval on the probability circle.
A single global supremum need not give the sharp numerical minor-arc bound. -/
theorem minor_l2_linf (n : ℤ) (F G : C(AddCircle (1:ℝ), ℂ)) (m : Set (AddCircle (1:ℝ)))
    (hm : MeasurableSet m) (B : ℝ) (hB : 0 ≤ B) (hG : ∀ α ∈ m, ‖G α‖ ≤ B) :
    ‖∫ α in m, fourier (-n) α * (F α * F α * G α) ∂AddCircle.haarAddCircle‖ ≤
      (∑' j : ℤ, ‖fourierCoeff F j‖ ^ 2) * B := by
  let μ := @AddCircle.haarAddCircle 1 _
  have hf : Integrable (fun α => ‖F α‖ ^ 2) μ :=
    (F.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun α => ‖F α‖ ^ 2 * ‖G α‖) μ :=
    ((F.continuous.norm.pow 2).mul G.continuous.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ α in m, ‖F α‖ ^ 2 * ‖G α‖ ∂μ := arc_mass n F G m
    _ ≤ ∫ α in m, ‖F α‖ ^ 2 * B ∂μ :=
      setIntegral_mono_on hi.integrableOn (hf.mul_const B).integrableOn hm
        (fun α hα => mul_le_mul_of_nonneg_left (hG α hα) (sq_nonneg _))
    _ = (∫ α in m, ‖F α‖ ^ 2 ∂μ) * B := integral_mul_const _ _
    _ ≤ (∫ α, ‖F α‖ ^ 2 ∂μ) * B :=
      mul_le_mul_of_nonneg_right (integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun _ => sq_nonneg _) hf) hB
    _ = _ := by rw [← parseval_circle]

/-- For a one-sided absolutely convergent series, extraction recovers the
original coefficients at nonnegative frequencies and vanishes at negative ones. -/
theorem one_sided_spectrum (w : ℕ → ℂ) (hs : Summable (fun k => ‖w k‖)) (j : ℤ) :
    let S := ∑' k : ℕ, w k • (fourier (k:ℤ) : C(AddCircle (1:ℝ), ℂ))
    fourierCoeff S j = if 0 ≤ j then w j.toNat else 0 := by
  intro S
  let A := fun (s : Finset ℕ) => ∑ k ∈ s, w k • (fourier (k:ℤ) : C(AddCircle (1:ℝ), ℂ))
  have conv : Tendsto A atTop (𝓝 S) := (uniform_series w hs).hasSum
  apply tendsto_nhds_unique_of_eventuallyEq (((coeff_continuous j).tendsto S).comp conv) tendsto_const_nhds
  filter_upwards [eventually_ge_atTop ({j.toNat} : Finset ℕ)] with s h
  have hj : j.toNat ∈ s := h (mem_singleton_self _)
  change fourierCoeff (fun α => A s α) j = _
  simp only [A, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [coefficient]
  by_cases pos : 0 ≤ j
  · rw [if_pos pos, sum_eq_single_of_mem j.toNat hj]
    · rw [if_pos (Int.toNat_of_nonneg pos)]
    · intro b _ ne
      exact if_neg (by omega)
  · rw [if_neg pos]
    apply sum_eq_zero
    intro b _
    exact if_neg (by omega)

/-- Parseval with the original arithmetic weights on the right, not another
unknown circle integral. This applies in particular to the two smoothings. -/
theorem weight_parseval (w : ℕ → ℂ) (hs : Summable (fun k => ‖w k‖)) :
    let F := ∑' k : ℕ, w k • (fourier (k:ℤ) : C(AddCircle (1:ℝ), ℂ))
    (∫ α, ‖F α‖^2 ∂AddCircle.haarAddCircle) = ∑' k : ℕ, ‖w k‖^2 := by
  intro F
  rw [parseval_circle]
  let f := fun j : ℤ => ‖fourierCoeff F j‖^2
  have spec (j : ℤ) : fourierCoeff F j = if 0 ≤ j then w j.toNat else 0 :=
    one_sided_spectrum w hs j
  have supp : Function.support f ⊆ Set.range ((↑) : ℕ → ℤ) := by
    intro j hj
    by_cases p : 0 ≤ j
    · exact ⟨j.toNat, Int.toNat_of_nonneg p⟩
    · exfalso
      apply hj
      simp [f,spec,p]
  change (∑' j : ℤ, f j) = _
  rw [← (Nat.cast_injective (R := ℤ)).tsum_eq supp]
  apply tsum_congr
  intro k
  simp [f,spec]

/-- For the two identical factors the usual minor-arc bound uses exactly one
sum of squared coefficients. It can also be applied separately on arc shells. -/
theorem minor_weight_energy (n : ℤ) (w : ℕ → ℂ) (hs : Summable (fun k => ‖w k‖))
    (G : C(AddCircle (1:ℝ), ℂ)) (m : Set (AddCircle (1:ℝ))) (hm : MeasurableSet m)
    (B : ℝ) (hB : 0 ≤ B) (hG : ∀ α ∈ m, ‖G α‖ ≤ B) :
    let F := ∑' k : ℕ, w k • (fourier (k:ℤ) : C(AddCircle (1:ℝ), ℂ))
    ‖∫ α in m, fourier (-n) α * (F α * F α * G α) ∂AddCircle.haarAddCircle‖ ≤
      (∑' k : ℕ, ‖w k‖^2) * B := by
  intro F
  have e : (∫ α, ‖F α‖^2 ∂AddCircle.haarAddCircle) = ∑' k : ℕ, ‖w k‖^2 := weight_parseval w hs
  rw [← e, parseval_circle]
  exact minor_l2_linf n F G m hm B hB hG

/-- Lifting a rational arc through the quotient automatically includes its wrap around zero. -/
theorem lift_ball_iff (s c ε : ℝ) :
    (s : AddCircle (1:ℝ)) ∈ Metric.ball (c : AddCircle (1:ℝ)) ε ↔
      ∃ k : ℤ, c + k - ε < s ∧ s < c + k + ε := by
  rw [Metric.mem_ball, dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
  constructor
  · intro h
    use round (s-c)
    exact ⟨by linarith only [(abs_lt.mp h).1], by linarith only [(abs_lt.mp h).2]⟩
  · rintro ⟨k,lo,hi⟩
    apply (round_le (s-c) k).trans_lt
    exact abs_lt.mpr ⟨by linarith only [lo,hi], by linarith only [lo,hi]⟩

/-- Read either restricted Haar integral as an ordinary one over one period.
This allows estimates in real-coordinate form to be supplied without a
separate boundary convention at zero or at rational centers. -/
theorem lift_arc_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (M : Set (AddCircle (1:ℝ))) (hM : MeasurableSet M) (f : AddCircle (1:ℝ) → E) :
    (∫ α in M, f α ∂AddCircle.haarAddCircle) =
      ∫ t in Set.Ioc a (a+1) ∩ (((↑) : ℝ → AddCircle (1:ℝ)) ⁻¹' M), f t := by
  rw [← integral_indicator hM, AddCircle.integral_haarAddCircle]
  simp only [inv_one, one_smul]
  rw [← UnitAddCircle.integral_preimage a]
  have e : (fun t : ℝ => M.indicator f (t : AddCircle (1:ℝ))) =
      (((↑) : ℝ → AddCircle (1:ℝ)) ⁻¹' M).indicator (fun t : ℝ => f t) := by
    funext t
    by_cases h : (t : AddCircle (1:ℝ)) ∈ M <;> simp [Set.indicator, h]
  rw [e, setIntegral_indicator (hM.preimage AddCircle.measurable_mk')]

/-- A small circle ball is exactly one translated real integration interval.
Equality of the integrals includes the null endpoint, even at center zero. -/
theorem centered_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c ε : ℝ) (h0 : 0 ≤ ε) (hε : ε ≤ 1/2) (f : AddCircle (1:ℝ) → E) :
    (∫ α in Metric.ball (c : AddCircle (1:ℝ)) ε, f α ∂AddCircle.haarAddCircle) =
      ∫ t in -ε..ε, f ((c+t : ℝ) : AddCircle (1:ℝ)) := by
  let m := Metric.ball (c : AddCircle (1:ℝ)) ε
  have e : Set.Ioc (c-1/2) (c-1/2+1) ∩ (((↑) : ℝ → AddCircle (1:ℝ)) ⁻¹' m) = Set.Ioo (c-ε) (c+ε) := by
    ext y
    constructor
    · rintro ⟨⟨lo,hi⟩,hy⟩
      have near : |y-c| ≤ |(1:ℝ)|/2 := by rw [abs_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      change dist (y : AddCircle (1:ℝ)) (c : AddCircle (1:ℝ)) < ε at hy
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 near] at hy
      exact ⟨by linarith only [(abs_lt.mp hy).1], by linarith only [(abs_lt.mp hy).2]⟩
    · rintro ⟨lo,hi⟩
      refine ⟨⟨by linarith, by linarith⟩, (lift_ball_iff y c ε).2 ⟨0, ?_⟩⟩
      simpa only [Int.cast_zero, add_zero] using And.intro lo hi
  change (∫ α in m, f α ∂AddCircle.haarAddCircle) = _
  rw [lift_arc_integral (c-1/2) m Metric.isOpen_ball.measurableSet, e,
    intervalIntegral.integral_comp_add_left (fun t : ℝ => f t) c,
    show c + -ε = c-ε by ring, intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

/-- Distinct first and second factors: the full L2-L2-L-infinity estimate,
with both L2 norms evaluated by Parseval. -/
theorem minor_holder (n : ℤ) (F G Z : C(AddCircle (1:ℝ), ℂ)) (m : Set (AddCircle (1:ℝ)))
    (hm : MeasurableSet m) (b : ℝ) (hb : 0 ≤ b) (hz : ∀ α ∈ m, ‖Z α‖ ≤ b) :
    ‖∫ α in m, fourier (-n) α * (F α * G α * Z α) ∂AddCircle.haarAddCircle‖ ≤
      (Real.sqrt (∑' j : ℤ, ‖fourierCoeff F j‖^2) * Real.sqrt (∑' j : ℤ, ‖fourierCoeff G j‖^2)) * b := by
  let μ := @AddCircle.haarAddCircle 1 _
  have c := F.continuous.norm.mul G.continuous.norm
  have hi := c.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hzint := (c.mul Z.continuous.norm).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have cs := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (F.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (G.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at cs
  calc
    _ ≤ ∫ α in m, ‖fourier (-n) α * (F α * G α * Z α)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ α in m, ‖F α‖ * ‖G α‖ * ‖Z α‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards with α
      simp only [norm_mul, show ‖fourier (-n) α‖ = 1 from Circle.norm_coe _, one_mul]
    _ ≤ ∫ α in m, ‖F α‖ * ‖G α‖ * b ∂μ :=
      setIntegral_mono_on hzint.integrableOn (hi.mul_const b).integrableOn hm
        (fun α hα => mul_le_mul_of_nonneg_left (hz α hα) (by positivity))
    _ = (∫ α in m, ‖F α‖ * ‖G α‖ ∂μ) * b := integral_mul_const _ _
    _ ≤ (∫ α, ‖F α‖ * ‖G α‖ ∂μ) * b :=
      mul_le_mul_of_nonneg_right (integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hi) hb
    _ ≤ _ := by
      rw [← parseval_circle, ← parseval_circle]
      exact mul_le_mul_of_nonneg_right cs hb

/-- A finite interval estimate, also usable at a removable singularity. -/
theorem interval_bound (L A : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ)
    (h : ∀ t ∈ Set.Ioc 0 L, |f t| ≤ A) : |∫ t in 0..L, f t| ≤ A * L := by
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hL] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := 0) (b := L) (C := A) (fun t ht => by
        rw [Real.norm_eq_abs]; exact h t (by simpa only [Set.uIoc_of_le hL] using ht))

/-- Two Mellin box factors become two ordinary intervals in log coordinates. -/
theorem double_box (L A : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ → ℝ)
    (h : ∀ u ∈ Set.Ioc 0 L, ∀ v ∈ Set.Ioc 0 L, |f u v| ≤ A) :
    |4 * ∫ u in 0..L, ∫ v in 0..L, f u v| ≤ 4 * A * L^2 := by
  have inner (u : ℝ) (hu : u ∈ Set.Ioc 0 L) := interval_bound L A hL (f u) (h u hu)
  have outer := interval_bound L (A*L) hL _ inner
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  linarith only [outer]

/-- Gaussian moments from one Taylor coefficient. -/
theorem gauss_moment (y : ℝ) (j : ℕ) :
    y^(2*j) * Real.exp (-(y^2)/2) ≤ 2^j * (j.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (y^2/2) (show 0 ≤ y^2/2 by positivity) j
  have h' := (div_le_iff₀ (by positivity : 0 < (j.factorial:ℝ))).mp h
  rw [div_pow] at h'
  have h'' := (div_le_iff₀ (by positivity : (0:ℝ) < 2^j)).mp h'
  rw [pow_mul, neg_div, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).2 (by linarith only [h''])

theorem gauss_peak (y : ℝ) : y^2 * Real.exp (-(y^2)/2) ≤ 2 / Real.exp 1 := by
  have h := Real.add_one_le_exp (y^2/2 - 1)
  rw [Real.exp_sub] at h
  have hh := (le_div_iff₀ (Real.exp_pos 1)).mp h
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).2 (by linarith only [hh])

/-- Both the normalization and a summable tail for the narrow smoothing.
This uses the two copies of twice the indicator of [1/2,1], not an
assumption about the sup norm of their Mellin convolution. -/
theorem narrow_bounds (t : ℝ) (ht : 0 < t) :
    let g := fun s : ℝ => s^2 * Real.exp (-(s^2)/2)
    let B := 4 * ∫ u in 0..Real.log 2, ∫ v in 0..Real.log 2, g (49*t*Real.exp (u+v))
    |B| ≤ 283/200 ∧ |B| * t^3 ≤ 192 := by
  intro g B
  let L := Real.log 2
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  have hl : L ≤ 693148/1000000 := by dsimp [L]; linarith only [Real.log_two_lt_d9]
  have he := Real.exp_one_gt_d9
  have point (s : ℝ) : |g s| ≤ 2 / Real.exp 1 := by
    rw [abs_of_nonneg (show 0 ≤ g s by dsimp [g]; positivity)]
    exact gauss_peak s
  constructor
  · have h := double_box L (2 / Real.exp 1) hL (fun u v => g (49*t*Real.exp (u+v)))
        (fun _ _ _ _ => point _)
    apply h.trans
    rw [show 4*(2/Real.exp 1)*L^2 = 8*L^2/Real.exp 1 by ring]
    apply (div_le_iff₀ (Real.exp_pos 1)).2
    have sq := pow_le_pow_left₀ hL hl 2
    linarith only [sq,he]
  · have decay (u : ℝ) (hu : u ∈ Set.Ioc 0 L) (v : ℝ) (hv : v ∈ Set.Ioc 0 L) :
        |g (49*t*Real.exp (u+v))| ≤ 48/t^3 := by
      let s := 49*t*Real.exp (u+v)
      have hs : t ≤ s := by
        have e : 1 ≤ Real.exp (u+v) := Real.one_le_exp (by linarith [hu.1,hv.1])
        dsimp [s]
        nlinarith only [mul_le_mul_of_nonneg_left e ht.le, ht.le]
      apply (le_div_iff₀ (pow_pos ht 3)).2
      by_cases ht1 : t ≤ 1
      · have p := pow_le_pow_left₀ ht.le ht1 3
        have gp : |g s| ≤ 1 := (point s).trans ((div_le_iff₀ (Real.exp_pos 1)).2 (by linarith only [he]))
        nlinarith only [mul_le_mul gp p (pow_nonneg ht.le 3) zero_le_one]
      · have s1 : 1 ≤ s := by linarith
        have st : t^3 ≤ s^4 := (pow_le_pow_left₀ ht.le hs 3).trans
          (pow_le_pow_right₀ s1 (by decide : 3 ≤ 4))
        have gm := gauss_moment s 3
        norm_num at gm
        change |g s| * t^3 ≤ 48
        calc
          _ ≤ |g s| * s^4 := mul_le_mul_of_nonneg_left st (abs_nonneg _)
          _ = s^6 * Real.exp (-(s^2)/2) := by
            rw [abs_of_nonneg (show 0 ≤ g s by dsimp [g]; positivity)]
            dsimp [g]; ring
          _ ≤ _ := gm
    have h := double_box L (48/t^3) hL _ decay
    change |B| ≤ 4*(48/t^3)*L^2 at h
    have h' := mul_le_mul_of_nonneg_right h (pow_nonneg ht.le 3)
    have e : 4*(48/t^3)*L^2*t^3 = 192*L^2 := by field_simp; ring
    rw [e] at h'
    have sq := pow_le_pow_left₀ hL hl 2
    linarith only [sq,h']

/-- The wide smoothing is a bounded band-limited factor times a Gaussian.
A coarse tail bound suffices for absolute convergence; it is not used as
the sup norm in the final normalization. -/
theorem wide_decay (t : ℝ) (ht : 0 < t) :
    let h := ∫ r in (0:ℝ)..2, r*(2-r)^3*Real.exp (r-1/2) *
      (200/Real.pi*Real.sinc (200*Real.log (t/r)))
    |h * t * Real.exp (-(t^2)/2)| * t^3 ≤ 51200 * Real.exp 2 := by
  intro h
  have hb : |h| ≤ (2*8*Real.exp 2*200)*2 := by
    apply interval_bound 2 _ (by norm_num)
    intro r hr
    have h2 : 0 ≤ 2-r := by linarith [hr.2]
    have he := Real.exp_le_exp.mpr (show r-1/2 ≤ 2 by linarith [hr.2])
    have hw := pow_le_pow_left₀ h2 (show 2-r ≤ 2 by linarith [hr.1]) 3
    have hpi : 200/Real.pi ≤ 200 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    simp only [abs_mul, abs_of_nonneg hr.1.le, abs_of_nonneg (pow_nonneg h2 3),
      abs_of_pos (Real.exp_pos _), abs_of_pos (div_pos (by norm_num : (0:ℝ) < 200) Real.pi_pos)]
    have sinc := Real.abs_sinc_le_one (200*Real.log (t/r))
    have k : 200/Real.pi * |Real.sinc (200*Real.log (t/r))| ≤ 200 :=
      (mul_le_mul_of_nonneg_left sinc (by positivity)).trans (by simpa using hpi)
    have hpow : (2-r)^3 ≤ 8 := by norm_num at hw; exact hw
    exact mul_le_mul (mul_le_mul (mul_le_mul hr.2 hpow (pow_nonneg h2 3) (by norm_num)) he
      (Real.exp_pos _).le (by norm_num)) k (by positivity) (by positivity)
  rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
  have hm := gauss_moment t 2
  norm_num at hm
  calc
    _ = |h| * (t^4 * Real.exp (-(t^2)/2)) := by ring
    _ ≤ (2*8*Real.exp 2*200)*2*8 :=
      mul_le_mul hb hm (by positivity) (by positivity)
    _ = _ := by ring

/-- A cubic tail is enough even after the Mangoldt weight. -/
theorem weight_summable (η : ℝ → ℝ) (x C : ℝ) (hx : 0 < x)
    (hη : ∀ t, 0 < t → |η t| * t^3 ≤ C) :
    Summable (fun k : ℕ => ‖((vonMangoldt k * η (k/x) : ℝ) : ℂ)‖) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (C*x^3)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h
  intro k
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg vonMangoldt_nonneg]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have A := hη (k/x) (div_pos hp hx)
  rw [div_pow, ← mul_div_assoc] at A
  have A' := (div_le_iff₀ (pow_pos hx 3)).mp A
  have lam : vonMangoldt k ≤ (k:ℝ) := vonMangoldt_le_log.trans
    (by linarith [Real.log_le_sub_one_of_pos hp])
  apply (mul_le_mul_of_nonneg_right lam (abs_nonneg _)).trans
  rw [← mul_div_assoc, mul_one]
  apply (le_div_iff₀ (pow_pos hp 2)).2
  linarith only [A']

/-- Reduced numerators in one complete period give distinct rational points.
The integer in the estimate is arbitrary, so this includes the seam of the circle. -/
theorem farey_shift (q r a b : ℕ) (hq : 0 < q) (hr : 0 < r) (ha : a < q) (hb : b < r)
    (hqa : a.Coprime q) (hrb : b.Coprime r) (hne : (q,a) ≠ (r,b)) (k : ℤ) :
    1/((q:ℝ)*r) ≤ |(a:ℝ)/q - b/r - k| := by
  have Q : (0:ℝ) < q := by exact_mod_cast hq
  have R : (0:ℝ) < r := by exact_mod_cast hr
  let m : ℤ := (a:ℤ)*r - (b:ℤ)*q - k*q*r
  have e : ((a:ℝ)/q - b/r - k)*((q:ℝ)*r) = (m:ℝ) := by
    dsimp [m]; push_cast; field_simp
  have hm : m ≠ 0 := by
    intro z
    rw [z, Int.cast_zero] at e
    have d := (mul_eq_zero.mp e).resolve_right (mul_pos Q R).ne'
    have aq : (a:ℝ)/q < 1 := (div_lt_one Q).2 (by exact_mod_cast ha)
    have br : (b:ℝ)/r < 1 := (div_lt_one R).2 (by exact_mod_cast hb)
    have a0 : (0:ℝ) ≤ a/q := by positivity
    have b0 : (0:ℝ) ≤ b/r := by positivity
    have k1 : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith only [d,aq,b0])
    have km : -1 < k := by exact_mod_cast (show -(1:ℝ) < k by linarith only [d,br,a0])
    have kz : k = 0 := by omega
    have eqn : a*r=b*q := by
      dsimp [m] at z
      rw [kz,zero_mul,zero_mul,sub_zero,sub_eq_zero] at z
      exact_mod_cast z
    have qr : q ∣ r := hqa.symm.dvd_of_dvd_mul_left (show q ∣ a*r by rw [eqn]; exact dvd_mul_left _ _)
    have rq : r ∣ q := hrb.symm.dvd_of_dvd_mul_left (show r ∣ b*q by rw [← eqn]; exact dvd_mul_left _ _)
    have eqr := Nat.dvd_antisymm qr rq
    subst r
    exact hne (Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hq eqn))
  apply (div_le_iff₀ (mul_pos Q R)).2
  have bound : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
  rwa [← e, abs_mul, abs_of_pos (mul_pos Q R)] at bound

theorem arc_radii (x : ℝ) (hx : 49*10^25 ≤ x) (q r : ℕ) (hq : 0 < q) (hr : 0 < r)
    (hQ : q ≤ 300000) (hR : r ≤ 300000) :
    ((if Even q then 1200000 else 600000) / ((q:ℝ)*x)) +
      ((if Even r then 1200000 else 600000) / ((r:ℝ)*x)) ≤ 1/((q:ℝ)*r) := by
  have Q : (0:ℝ) < q := by exact_mod_cast hq
  have R : (0:ℝ) < r := by exact_mod_cast hr
  have X : 0 < x := by linarith only [hx]
  have cap (k : ℕ) : (if Even k then 1200000 else 600000 : ℝ) ≤ 1200000 := by
    split <;> norm_num
  have budget : 1200000*((q:ℝ)+r) ≤ x := by
    have p : (q:ℝ) ≤ 300000 := by exact_mod_cast hQ
    have s : (r:ℝ) ≤ 300000 := by exact_mod_cast hR
    linarith only [p,s,hx]
  calc
    _ ≤ 1200000/((q:ℝ)*x) + 1200000/((r:ℝ)*x) := add_le_add
      (div_le_div_of_nonneg_right (cap q) (by positivity))
      (div_le_div_of_nonneg_right (cap r) (by positivity))
    _ = (1200000*((q:ℝ)+r)/x)/((q:ℝ)*r) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_one X).2 budget) (by positivity)

theorem small_radius (q : ℕ) (hq : 0 < q) (x : ℝ) (hx : 49*10^25 ≤ x) :
    let R := (if Even q then 1200000 else 600000 : ℝ)/((q:ℝ)*x)
    0 ≤ R ∧ R ≤ 1/2 := by
  intro R
  have X : 0 < x := by linarith only [hx]
  have Q : (1:ℝ) ≤ q := by exact_mod_cast hq
  have den : 0 < (q:ℝ)*x := by positivity
  have bound := mul_le_mul_of_nonneg_right Q X.le
  dsimp only [R]
  constructor
  · apply div_nonneg _ den.le
    split <;> norm_num
  · apply (div_le_iff₀ den).2
    split <;> linarith only [bound,hx]

/-- Unpack the finite index symbolically, before specializing its size. -/
theorem cell_data (Q : ℕ) (p : ℕ × ℕ) (h : p ∈ ((Icc 1 Q) ×ˢ (range Q)).filter
    (fun t : ℕ × ℕ => t.1 ≤ (if Even t.1 then Q else 150000) ∧ t.2 < t.1 ∧ t.2.Coprime t.1)) :
    (0 < p.1 ∧ p.1 ≤ Q) ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
  obtain ⟨hprod,_,hlt,hcop⟩ := mem_filter.mp h
  exact ⟨mem_Icc.mp (mem_product.mp hprod).1,hlt,hcop⟩

/-- The entire major integral equals the finite sum over coprime residues,
with no hidden multiplicities and no appeal to numerical enumeration. -/
theorem major_cells (cap : ℕ) (hcap : cap ≤ 300000) (x : ℝ) (hx : 49*10^25 ≤ x)
    (f : AddCircle (1:ℝ) → ℂ) (hf : Integrable f AddCircle.haarAddCircle) :
  let D := ((Icc 1 cap) ×ˢ (range cap)).filter (fun p : ℕ × ℕ =>
    p.1 ≤ (if Even p.1 then cap else 150000) ∧ p.2 < p.1 ∧ p.2.Coprime p.1)
  let R := fun q : ℕ => (if Even q then 1200000 else 600000 : ℝ) / ((q:ℝ)*x)
  let A := fun p : ℕ × ℕ => Metric.ball (((p.2:ℝ)/p.1 : ℝ) : AddCircle (1:ℝ))
      (R p.1)
  (∫ α in ⋃ i ∈ D, A i, f α ∂AddCircle.haarAddCircle) =
    ∑ i ∈ D, ∫ t in -(R i.1)..R i.1, f ((((i.2:ℝ)/i.1 + t) : ℝ) : AddCircle (1:ℝ)) := by
  intro D R A
  have data (p : ℕ × ℕ) (h : p ∈ D) :
      (0 < p.1 ∧ p.1 ≤ cap) ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := cell_data cap p h
  have pairwise : Set.Pairwise (D : Set (ℕ × ℕ)) (fun i j => Disjoint (A i) (A j)) := by
    rintro ⟨q,a⟩ hp ⟨r,b⟩ hq ne
    obtain ⟨qr,ha,hca⟩ := data (q,a) hp
    obtain ⟨rr,hb,hcb⟩ := data (r,b) hq
    apply Metric.ball_disjoint_ball
    apply (arc_radii x hx q r qr.1 rr.1 (qr.2.trans hcap) (rr.2.trans hcap)).trans
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
    exact farey_shift q r a b qr.1 rr.1 ha hb hca hcb ne _
  rw [integral_biUnion_finset D (fun _ _ => Metric.isOpen_ball.measurableSet) pairwise (fun _ _ => hf.integrableOn)]
  refine sum_congr rfl fun i hi => ?_
  have rad := small_radius i.1 (data i hi).1.1 x hx
  exact centered_arc ((i.2:ℝ)/i.1) (R i.1) rad.1 rad.2 f

/-- Wide-profile envelope, weakened from (7.3). In the Mellin convolution
write r = t/y; the factor r in the integrand already includes the Jacobian
dr/r. The sinc expression fills the removable singularity at r = t. -/
def H1 : Prop :=
  let P := fun t : ℝ => (∫ r in (0:ℝ)..2, r*(2-r)^3*Real.exp (r-1/2) *
      (200/Real.pi*Real.sinc (200*Real.log (t/r)))) * t * Real.exp (-(t^2)/2)
  ∀ t, 0 < t → |P t| ≤ 27/25

/-- Major-arc real-part estimate at (7.14), relaxed from (7.25) to the
1.049 budget of the Reams formalization of the book, Section 14.2. The union
in (3.5) has different denominator cutoffs and radii for odd and even q. -/
def H2 : Prop := ∀ n : ℕ, 10^27 ≤ n → Odd n →
  let x : ℝ := n / (2 + 9/(196*Real.sqrt (2*Real.pi)))
  let P := fun t : ℝ => (∫ r in (0:ℝ)..2, r*(2-r)^3*Real.exp (r-1/2) *
      (200/Real.pi*Real.sinc (200*Real.log (t/r)))) * t * Real.exp (-(t^2)/2)
  let g := fun s : ℝ => s^2 * Real.exp (-(s^2)/2)
  let B := fun t : ℝ => 4 * ∫ u in 0..Real.log 2, ∫ v in 0..Real.log 2, g (49*t*Real.exp (u+v))
  let W := fun (η : ℝ → ℝ) (k : ℕ) => ((vonMangoldt k * η (k/x) : ℝ) : ℂ)
  let S := fun (η : ℝ → ℝ) (α : AddCircle (1:ℝ)) => ∑' k : ℕ, W η k * fourier (k:ℤ) α
  let D := ((Icc 1 300000) ×ˢ (range 300000)).filter (fun p : ℕ × ℕ =>
    p.1 ≤ (if Even p.1 then 300000 else 150000) ∧ p.2 < p.1 ∧ p.2.Coprime p.1)
  let R := fun q : ℕ => (if Even q then 1200000 else 600000 : ℝ) / ((q:ℝ)*x)
  let K := fun α : AddCircle (1:ℝ) => fourier (-(n:ℤ)) α * (S P α * S P α * S B α)
  (1049/1000:ℝ)*x^2/49 ≤ (∑ i ∈ D, ∫ t in -(R i.1)..R i.1,
    K ((((i.2:ℝ)/i.1 + t) : ℝ) : AddCircle (1:ℝ))).re

/-- Minor-arc weighted energy estimate: allow 1.0072 as in the repaired
book calculation instead of demanding 0.97392 from (7.48). This is a phase-free
upper bound independent of the target frequency. The narrow profile is
the convolution of two Mellin boxes with the Gaussian moment at scale 49. -/
def H3 : Prop := ∀ x : ℝ, 49*10^25 ≤ x →
  let P := fun t : ℝ => (∫ r in (0:ℝ)..2, r*(2-r)^3*Real.exp (r-1/2) *
      (200/Real.pi*Real.sinc (200*Real.log (t/r)))) * t * Real.exp (-(t^2)/2)
  let g := fun s : ℝ => s^2 * Real.exp (-(s^2)/2)
  let B := fun t : ℝ => 4 * ∫ u in 0..Real.log 2, ∫ v in 0..Real.log 2, g (49*t*Real.exp (u+v))
  let W := fun (η : ℝ → ℝ) (k : ℕ) => ((vonMangoldt k * η (k/x) : ℝ) : ℂ)
  let S := fun (η : ℝ → ℝ) (α : AddCircle (1:ℝ)) => ∑' k : ℕ, W η k * fourier (k:ℤ) α
  let D := ((Icc 1 300000) ×ˢ (range 300000)).filter (fun p : ℕ × ℕ =>
    p.1 ≤ (if Even p.1 then 300000 else 150000) ∧ p.2 < p.1 ∧ p.2.Coprime p.1)
  let R := fun q : ℕ => (if Even q then 1200000 else 600000 : ℝ) / ((q:ℝ)*x)
  let A := fun p : ℕ × ℕ => Metric.ball (((p.2:ℝ)/p.1 : ℝ) : AddCircle (1:ℝ))
      (R p.1)
  let M := ⋃ i ∈ D, A i
  (∫ α in Mᶜ, ‖S P α‖^2 * ‖S B α‖ ∂AddCircle.haarAddCircle) ≤
    (10072/10000:ℝ)*x^2/49

/-- Reverse triangle inequality with a real lower estimate on the major arcs. -/
theorem arc_gap (n : ℤ) (F G : AddCircle (1:ℝ) → ℂ) (hf : Continuous F) (hg : Continuous G)
    (M : Set (AddCircle (1:ℝ))) (hM : MeasurableSet M) (L U : ℝ)
    (hL : L ≤ (∫ α in M, fourier (-n) α * (F α * F α * G α) ∂AddCircle.haarAddCircle).re)
    (hU : (∫ α in Mᶜ, ‖F α‖^2 * ‖G α‖ ∂AddCircle.haarAddCircle) ≤ U) :
    L - U ≤ ‖fourierCoeff (fun α => F α * F α * G α) n‖ := by
  let K := fun α => fourier (-n) α * (F α * F α * G α)
  let A := ∫ α in M, K α ∂AddCircle.haarAddCircle
  let B := ∫ α in Mᶜ, K α ∂AddCircle.haarAddCircle
  have maj : L ≤ ‖A‖ := hL.trans (Complex.re_le_norm _)
  have mi : ‖B‖ ≤ U := (arc_mass n F G Mᶜ).trans hU
  rw [arc_split n F G hf hg M hM]
  change L-U ≤ ‖A+B‖
  have tri := norm_sub_le (A+B) B
  rw [add_sub_cancel_right] at tri
  linarith only [tri,maj,mi]

theorem scale_floor (n : ℕ) :
    (99/200:ℝ)*n ≤ n / (2 + 9/(196*Real.sqrt (2*Real.pi))) := by
  have sq : 12/5 ≤ Real.sqrt (2*Real.pi) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith [Real.pi_gt_three])
  have den : 2 + 9/(196*Real.sqrt (2*Real.pi)) ≤ 200/99 := by
    have s : (9:ℝ)/(196*Real.sqrt (2*Real.pi)) ≤ 2/99 :=
      (div_le_iff₀ (by positivity)).2 (by linarith only [sq])
    linarith only [s]
  apply (le_div_iff₀ (by positivity)).2
  linarith only [mul_le_mul_of_nonneg_left den (Nat.cast_nonneg (α := ℝ) n)]

/-- The original (7.25), (7.48) budgets even give a denominator of 4000. -/
theorem original_budget (N x R : ℝ) (hN : 0 ≤ N) (hx : 49/100*N ≤ x)
    (hR : 1058259/1000000*x^2/49 - 97392/100000*x^2/49 ≤ R) :
    N^2/4000 ≤ ((25/27:ℝ)^2*(200/283))*R := by
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 49/100*N) hx 2
  linarith only [sq,hR,sq_nonneg N]

/-- The more conservative pair of arc estimates still gives room to spare. -/
theorem relaxed_budget (N x R : ℝ) (hN : 0 ≤ N) (hx : 99/200*N ≤ x)
    (hR : 1049/1000*x^2/49 - 10072/10000*x^2/49 ≤ R) :
    N^2/8000 ≤ ((25/27:ℝ)^2*(200/283))*R := by
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 99/200*N) hx 2
  linarith only [sq,hR,sq_nonneg N]

theorem normalized_weight (η : ℝ → ℝ) (x D : ℝ) (hx : 0 < x) (hD : 0 < D)
    (h : ∀ t, 0 < t → |η t| ≤ D) (k : ℕ) :
    ‖((1/D:ℝ):ℂ) * ((vonMangoldt k * η (k/x) : ℝ) : ℂ)‖ ≤ vonMangoldt k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hk' : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (one_div_pos.mpr hD), abs_mul, abs_of_nonneg vonMangoldt_nonneg]
  calc
    _ ≤ 1/D*(vonMangoldt k*D) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (h _ (div_pos hk' hx)) vonMangoldt_nonneg) (by positivity)
    _ = _ := by field_simp

theorem rescale_coeff (n : ℕ) (s : Finset ℕ) (p b : ℕ → ℂ) (c d : ℂ) :
    let P := fun (w : ℕ → ℂ) (α : AddCircle (1:ℝ)) => ∑ k ∈ s, w k * fourier (k:ℤ) α
    fourierCoeff (fun α => P (fun k => c*p k) α * P (fun k => c*p k) α * P (fun k => d*b k) α) n =
      (c*c*d) * fourierCoeff (fun α => P p α * P p α * P b α) n := by
  intro P
  have scale (e : ℂ) (w : ℕ → ℂ) (α : AddCircle (1:ℝ)) :
      P (fun k => e*w k) α = e*P w α := by
    dsimp only [P]
    simp only [mul_sum, mul_assoc]
  simp_rw [scale]
  rw [← fourierCoeff.const_mul]
  congr 1
  funext α
  ring

/-- The explicit witnesses clear a stronger denominator than the one requested. -/
theorem eight_thousand (hwide : H1) (hmaj : H2) (hmin : H3) (n : ℕ)
    (hn : 10^27 ≤ n) (ho : Odd n) :
    ∃ u v z : ℕ → ℂ, (∀ a, ‖u a‖ ≤ vonMangoldt a) ∧
      (∀ b, ‖v b‖ ≤ vonMangoldt b) ∧ (∀ c, ‖z c‖ ≤ vonMangoldt c) ∧
      (n:ℝ)^2/8000 ≤ ‖fourierCoeff (T := 1) (fun α =>
        (∑ a ∈ Ioc 0 n, u a * fourier (a:ℤ) α) *
        (∑ b ∈ Ioc 0 n, v b * fourier (b:ℤ) α) *
        (∑ k ∈ Ioc 0 n, z k * fourier (k:ℤ) α)) n‖ := by
  classical
  let x : ℝ := n / (2 + 9/(196*Real.sqrt (2*Real.pi)))
  let P := fun t : ℝ => (∫ r in (0:ℝ)..2, r*(2-r)^3*Real.exp (r-1/2) *
      (200/Real.pi*Real.sinc (200*Real.log (t/r)))) * t * Real.exp (-(t^2)/2)
  let g := fun s : ℝ => s^2 * Real.exp (-(s^2)/2)
  let B := fun t : ℝ => 4 * ∫ u in 0..Real.log 2, ∫ v in 0..Real.log 2, g (49*t*Real.exp (u+v))
  let W := fun (η : ℝ → ℝ) (k : ℕ) => ((vonMangoldt k * η (k/x) : ℝ) : ℂ)
  let S := fun (η : ℝ → ℝ) (α : AddCircle (1:ℝ)) => ∑' k : ℕ, W η k * fourier (k:ℤ) α
  let D := ((Icc 1 300000) ×ˢ (range 300000)).filter (fun p : ℕ × ℕ =>
    p.1 ≤ (if Even p.1 then 300000 else 150000) ∧ p.2 < p.1 ∧ p.2.Coprime p.1)
  let R := fun q : ℕ => (if Even q then 1200000 else 600000 : ℝ) / ((q:ℝ)*x)
  let A := fun p : ℕ × ℕ => Metric.ball (((p.2:ℝ)/p.1 : ℝ) : AddCircle (1:ℝ))
      (R p.1)
  let M := ⋃ i ∈ D, A i
  have floor := scale_floor n
  change (99/200:ℝ)*n ≤ x at floor
  have nn : (10:ℝ)^27 ≤ (n:ℝ) := by exact_mod_cast hn
  have hxmin : (49:ℝ)*10^25 ≤ x := by linarith only [floor,nn]
  have hx : 0 < x := by linarith only [hxmin]
  have plus : Summable (fun k => ‖W P k‖) :=
    weight_summable P x _ hx wide_decay
  have star : Summable (fun k => ‖W B k‖) :=
    weight_summable B x _ hx (fun t ht => (narrow_bounds t ht).2)
  have cont (η : ℝ → ℝ) (hs : Summable (fun k => ‖W η k‖)) : Continuous (S η) := by
    let f := ∑' k : ℕ, W η k • (fourier (k:ℤ) : C(AddCircle (1:ℝ), ℂ))
    have e : S η = ⇑f := funext (fun α => ContinuousMap.tsum_apply (uniform_series _ hs) α)
    rw [e]
    exact f.continuous
  have meas : MeasurableSet M := by
    apply IsOpen.measurableSet
    dsimp only [M]
    repeat' (apply isOpen_iUnion; intro)
    exact Metric.isOpen_ball
  let K := fun α => fourier (-(n:ℤ)) α * (S P α * S P α * S B α)
  have Ki : Integrable K AddCircle.haarAddCircle :=
    ((fourier (-(n:ℤ))).continuous.mul (((cont P plus).mul (cont P plus)).mul (cont B star))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have dissect := major_cells 300000 le_rfl x hxmin K Ki
  change (∫ α in M, K α ∂AddCircle.haarAddCircle) =
    ∑ i ∈ D, ∫ t in -(R i.1)..R i.1, K ((((i.2:ℝ)/i.1 + t) : ℝ) : AddCircle (1:ℝ)) at dissect
  have major_est : 1049/1000*x^2/49 ≤ (∫ α in M, K α ∂AddCircle.haarAddCircle).re := by
    rw [dissect]
    exact hmaj n hn ho
  have gap := arc_gap (n:ℤ) (S P) (S B) (cont P plus) (cont B star) M meas
    (1049/1000*x^2/49) (10072/10000*x^2/49) major_est (hmin x hxmin)
  have zero (η : ℝ → ℝ) : W η 0 = 0 := by simp [W]
  have e := truncate_coefficient n (W P) (W P) (W B) plus plus star (zero P) (zero P) (zero B)
  let Q := fun (w : ℕ → ℂ) (α : AddCircle (1:ℝ)) => ∑ k ∈ Ioc 0 n, w k * fourier (k:ℤ) α
  change fourierCoeff (fun α => S P α * S P α * S B α) n =
    fourierCoeff (fun α => Q (W P) α * Q (W P) α * Q (W B) α) n at e
  rw [e] at gap
  let c : ℂ := ((1/(27/25):ℝ):ℂ)
  let d : ℂ := ((1/(283/200):ℝ):ℂ)
  let u := fun k => c*W P k
  let z := fun k => d*W B k
  have hu : ∀ k, ‖u k‖ ≤ vonMangoldt k :=
    normalized_weight P x (27/25) hx (by norm_num) hwide
  have hz : ∀ k, ‖z k‖ ≤ vonMangoldt k :=
    normalized_weight B x (283/200) hx (by norm_num) (fun t ht => (narrow_bounds t ht).1)
  refine ⟨u,u,z,hu,hu,hz,?_⟩
  have scale := rescale_coeff n (Ioc 0 n) (W P) (W B) c d
  change fourierCoeff (fun α => Q u α * Q u α * Q z α) n =
    (c*c*d)*fourierCoeff (fun α => Q (W P) α * Q (W P) α * Q (W B) α) n at scale
  change (n:ℝ)^2/8000 ≤ ‖fourierCoeff (fun α => Q u α * Q u α * Q z α) n‖
  rw [scale, norm_mul]
  have cd : ‖c*c*d‖ = (25/27:ℝ)^2*(200/283) := by
    norm_num [c,d,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [cd]
  exact relaxed_budget _ _ _ (Nat.cast_nonneg n) floor gap

theorem main : H1 → H2 → H3 → OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1.H2 := by
  intro hp hM hm n hn ho
  obtain ⟨u,v,z,hu,hv,hz,lower⟩ := eight_thousand hp hM hm n hn ho
  exact ⟨u,v,z,hu,hv,hz,by linarith only [lower, sq_nonneg (n:ℝ)]⟩

end OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1
