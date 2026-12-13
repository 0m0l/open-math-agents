import OMAStatements.S_mo_196438

namespace CompoundPoisson

open OMA.S_mo_196438 Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

/-- The Poisson weights of mean `n`. -/
noncomputable def pw (n k : ℕ) : ℝ := Real.exp (-n) * (n : ℝ) ^ k / k.factorial

theorem pw_nonneg (n k : ℕ) : 0 ≤ pw n k := by unfold pw; positivity

theorem poisson_singleton (n k : ℕ) :
    poissonMeasure (n : ℝ≥0) {k} = ENNReal.ofReal (pw n k) := by
  rw [poissonMeasure_singleton]
  unfold pw
  push_cast
  rfl

theorem hasSum_pw (n : ℕ) : HasSum (pw n) 1 := by
  have h := hasSum_one_poissonMeasure (n : ℝ≥0)
  refine h.congr_fun fun k => ?_
  unfold pw
  push_cast
  rfl

theorem pw_succ (n k : ℕ) : ((k : ℝ) + 1) * pw n (k + 1) = n * pw n k := by
  unfold pw
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

theorem hasSum_pw_mul (n : ℕ) : HasSum (fun k : ℕ => (k : ℝ) * pw n k) n := by
  rw [← hasSum_nat_add_iff' 1]
  have h := (hasSum_pw n).mul_left (n : ℝ)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  rw [mul_one] at h
  refine h.congr_fun fun k => ?_
  push_cast
  exact pw_succ n k

theorem hasSum_pw_sq (n : ℕ) : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * pw n k) (n * (n + 1)) := by
  rw [← hasSum_nat_add_iff' 1]
  have h := ((hasSum_pw_mul n).add (hasSum_pw n)).mul_left (n : ℝ)
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sub_zero]
  refine h.congr_fun fun k => ?_
  push_cast
  have := pw_succ n k
  linear_combination ((k : ℝ) + 1) * this

theorem hasSum_pw_var (n : ℕ) : HasSum (fun k : ℕ => ((k : ℝ) - n) ^ 2 * pw n k) n := by
  have h := ((hasSum_pw_sq n).sub ((hasSum_pw_mul n).mul_left (2 * (n : ℝ)))).add
    ((hasSum_pw n).mul_left ((n : ℝ) ^ 2))
  have h2 : (n : ℝ) * (n + 1) - 2 * n * n + n ^ 2 * 1 = n := by ring
  rw [h2] at h
  refine h.congr_fun fun k => ?_
  ring

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- The law of an i.i.d. sequence with marginal `ν`. -/
noncomputable def seqLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => ν

instance : IsProbabilityMeasure (seqLaw ν) := by unfold seqLaw; infer_instance

/-- The coordinates. -/
def X (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

theorem measurable_X (i : ℕ) : Measurable (X i) := measurable_pi_apply i

theorem indep_X : iIndepFun X (seqLaw ν) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x) fun _ => measurable_id

theorem map_X (i : ℕ) : (seqLaw ν).map (X i) = ν :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).map_eq

/-- The partial sums. -/
def S (k : ℕ) : (ℕ → ℝ) → ℝ := ∑ i ∈ Finset.range k, X i

theorem measurable_S (k : ℕ) : Measurable (S k) := by
  have h : S k = fun ω => ∑ i ∈ Finset.range k, X i ω := by
    funext ω
    unfold S
    rw [Finset.sum_apply]
  rw [h]
  exact Finset.measurable_sum _ fun i _ => measurable_X i

theorem map_S (k : ℕ) : (seqLaw ν).map (S k) = convolutionPower ν k := by
  induction k with
  | zero =>
    have : S 0 = fun _ => 0 := by unfold S; rfl
    rw [this, Measure.map_const, measure_univ, one_smul]
    rfl
  | succ k ih =>
    have h1 : S (k + 1) = S k + X k := by unfold S; rw [Finset.sum_range_succ]
    have h2 : IndepFun (S k) (X k) (seqLaw ν) :=
      (indep_X ν).indepFun_sum_range_succ measurable_X k
    rw [h1, h2.map_add_eq_map_conv_map (measurable_S k) (measurable_X k), ih, map_X]
    rfl

instance (k : ℕ) : IsProbabilityMeasure (convolutionPower ν k) := by
  rw [← map_S]
  exact Measure.isProbabilityMeasure_map (measurable_S k).aemeasurable

/-- If a positive convolution power is square integrable, then so is the measure. -/
theorem memLp_of_power {n : ℕ} (hn : 0 < n)
    (h : Integrable (fun x : ℝ => x ^ 2) (convolutionPower ν n)) : MemLp id 2 ν := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂((convolutionPower ν m).conv ν) < ⊤ := by
    have := h.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg x)] at this
    exact this
  rw [Measure.lintegral_conv (by fun_prop)] at h1
  have h2 := ae_lt_top (by fun_prop) h1.ne
  obtain ⟨x, hx⟩ := h2.exists
  have h3 : Integrable (fun y : ℝ => (x + y) ^ 2) ν :=
    ⟨by fun_prop, by rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => sq_nonneg _)]; exact hx⟩
  have h4 : MemLp (fun y : ℝ => x + y) 2 ν :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 h3
  have h5 := h4.sub (memLp_const (μ := ν) (p := 2) x)
  refine h5.ae_eq (ae_of_all _ fun y => ?_)
  simp

variable {ν}

theorem memLp_X (h : MemLp id 2 ν) (i : ℕ) : MemLp (X i) 2 (seqLaw ν) := by
  have h1 : MemLp id 2 ((seqLaw ν).map (X i)) := by rw [map_X]; exact h
  exact h1.comp_of_map (measurable_X i).aemeasurable

theorem integral_X (i : ℕ) : ∫ ω, X i ω ∂(seqLaw ν) = ∫ x, x ∂ν := by
  conv_rhs => rw [← map_X ν i]
  rw [integral_map (measurable_X i).aemeasurable (by fun_prop)]

theorem variance_X (i : ℕ) : variance (X i) (seqLaw ν) = variance id ν := by
  conv_rhs => rw [← map_X ν i]
  rw [variance_map (by fun_prop) (measurable_X i).aemeasurable]
  rfl

theorem integral_sum_X (h : MemLp id 2 ν) (s : Finset ℕ) :
    ∫ ω, (∑ i ∈ s, X i) ω ∂(seqLaw ν) = s.card * ∫ x, x ∂ν := by
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ fun i _ => (memLp_X h i).integrable (by norm_num)]
  simp_rw [integral_X]
  rw [Finset.sum_const, nsmul_eq_mul]

theorem variance_sum_X (h : MemLp id 2 ν) (s : Finset ℕ) :
    variance (∑ i ∈ s, X i) (seqLaw ν) = s.card * variance id ν := by
  rw [IndepFun.variance_sum (fun i _ => memLp_X h i)
    (fun i _ j _ hij => (indep_X ν).indepFun hij)]
  simp_rw [variance_X]
  rw [Finset.sum_const, nsmul_eq_mul]

theorem memLp_sum_X (h : MemLp id 2 ν) (s : Finset ℕ) :
    MemLp (∑ i ∈ s, X i) 2 (seqLaw ν) := memLp_finsetSum' s fun i _ => memLp_X h i

theorem second_moment (h : MemLp id 2 ν) (s : Finset ℕ) :
    ∫ ω, ((∑ i ∈ s, X i) ω) ^ 2 ∂(seqLaw ν) =
      s.card * variance id ν + (s.card : ℝ) ^ 2 * (∫ x, x ∂ν) ^ 2 := by
  have h1 := variance_eq_sub (memLp_sum_X h s)
  rw [variance_sum_X h, integral_sum_X h] at h1
  have h2 : ∫ ω, ((∑ i ∈ s, X i) ω) ^ 2 ∂(seqLaw ν) = ∫ ω, ((∑ i ∈ s, X i) ^ 2) ω ∂(seqLaw ν) := rfl
  rw [h2]
  linarith

/-- The mean square of the difference of two partial sums. -/
theorem diff_moment (h : MemLp id 2 ν) (n k : ℕ) :
    Integrable (fun ω => (S n ω - S k ω) ^ 2) (seqLaw ν) ∧
    ∫ ω, (S n ω - S k ω) ^ 2 ∂(seqLaw ν) =
      |(k : ℝ) - n| * variance id ν + ((k : ℝ) - n) ^ 2 * (∫ x, x ∂ν) ^ 2 := by
  have key : ∀ a b : ℕ, a ≤ b → ∀ ω, S b ω - S a ω = (∑ i ∈ Finset.Ico a b, X i) ω := by
    intro a b hab ω
    have := congrFun (Finset.sum_Ico_eq_sub X hab) ω
    rw [this]; rfl
  rcases le_total k n with hk | hk
  · simp_rw [key k n hk]
    refine ⟨(memLp_sum_X h _).integrable_sq, ?_⟩
    rw [second_moment h, Nat.card_Ico, Nat.cast_sub hk, abs_of_nonpos (by
      have : (k : ℝ) ≤ n := by exact_mod_cast hk
      linarith)]
    ring
  · have hs : ∀ ω, (S n ω - S k ω) ^ 2 = ((∑ i ∈ Finset.Ico n k, X i) ω) ^ 2 := by
      intro ω; rw [← key n k hk]; ring
    simp_rw [hs]
    refine ⟨(memLp_sum_X h _).integrable_sq, ?_⟩
    rw [second_moment h, Nat.card_Ico, Nat.cast_sub hk, abs_of_nonneg (by
      have : (n : ℝ) ≤ k := by exact_mod_cast hk
      linarith)]

theorem quadraticError_eq (h : MemLp id 2 ν) {n : ℕ} (hn : 0 < n) :
    quadraticError (convolutionPower ν n) n =
      Real.sqrt n * variance id ν + n * (∫ x, x ∂ν) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : variance id (convolutionPower ν n) = n * variance id ν := by
    rw [← map_S, variance_map (by fun_prop) (measurable_S n).aemeasurable]
    have := variance_sum_X h (Finset.range n)
    rw [Finset.card_range] at this
    exact this
  have h2 : ∫ x, x ∂(convolutionPower ν n) = n * ∫ x, x ∂ν := by
    rw [← map_S, integral_map (measurable_S n).aemeasurable (by fun_prop)]
    have := integral_sum_X h (Finset.range n)
    rw [Finset.card_range] at this
    exact this
  unfold quadraticError
  rw [h1, h2]
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hs2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  field_simp
  linear_combination (-variance id ν) * hs2

/-- The common-summand coupling of the fixed count `n` and a Poisson count. -/
noncomputable def coupling (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) : Measure (ℝ × ℝ) :=
  Measure.sum fun k : ℕ => ENNReal.ofReal (pw n k) • (seqLaw ν).map fun ω => (S n ω, S k ω)

theorem tsum_ofReal_pw (n : ℕ) : ∑' k, ENNReal.ofReal (pw n k) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (pw_nonneg n) (hasSum_pw n).summable, (hasSum_pw n).tsum_eq,
    ENNReal.ofReal_one]

theorem measurable_pair (n k : ℕ) : Measurable fun ω => (S n ω, S k ω) :=
  (measurable_S n).prodMk (measurable_S k)

instance (n : ℕ) : IsProbabilityMeasure (coupling ν n) := by
  constructor
  unfold coupling
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have h : ∀ k : ℕ, (ENNReal.ofReal (pw n k) • (seqLaw ν).map fun ω => (S n ω, S k ω)) Set.univ =
      ENNReal.ofReal (pw n k) := by
    intro k
    rw [Measure.smul_apply, Measure.map_apply (measurable_pair n k) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, smul_eq_mul, mul_one]
  simp_rw [h]
  exact tsum_ofReal_pw n

theorem coupling_fst (n : ℕ) : (coupling ν n).map Prod.fst = convolutionPower ν n := by
  ext s hs
  unfold coupling
  rw [Measure.map_apply measurable_fst hs, Measure.sum_apply _ (measurable_fst hs)]
  have h : ∀ k : ℕ, (ENNReal.ofReal (pw n k) • (seqLaw ν).map fun ω => (S n ω, S k ω))
      (Prod.fst ⁻¹' s) = ENNReal.ofReal (pw n k) * convolutionPower ν n s := by
    intro k
    rw [Measure.smul_apply, Measure.map_apply (measurable_pair n k) (measurable_fst hs),
      ← map_S, Measure.map_apply (measurable_S n) hs, smul_eq_mul]
    rfl
  simp_rw [h]
  rw [ENNReal.tsum_mul_right, tsum_ofReal_pw, one_mul]

theorem coupling_snd (n : ℕ) : (coupling ν n).map Prod.snd = compoundPoisson n ν := by
  ext s hs
  unfold coupling compoundPoisson
  rw [Measure.map_apply measurable_snd hs, Measure.sum_apply _ (measurable_snd hs),
    Measure.sum_apply _ hs]
  refine tsum_congr fun k => ?_
  rw [Measure.smul_apply, Measure.map_apply (measurable_pair n k) (measurable_snd hs),
    Measure.smul_apply, poisson_singleton, ← map_S, Measure.map_apply (measurable_S k) hs]
  rfl

instance (n : ℕ) : IsProbabilityMeasure (compoundPoisson n ν) := by
  rw [← coupling_snd]
  exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable

/-- The transport cost of the coupling. -/
theorem coupling_cost (h : MemLp id 2 ν) {n : ℕ} (hn : 0 < n) :
    Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) (coupling ν n) ∧
    ∫ z, (z.1 - z.2) ^ 2 ∂(coupling ν n) ≤ quadraticError (convolutionPower ν n) n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hs2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hV : 0 ≤ variance id ν := variance_nonneg _ _
  set V := variance id ν with hVdef
  set m := ∫ x, x ∂ν with hm
  have hQ0 : 0 ≤ Real.sqrt n * V + n * m ^ 2 := by positivity
  have hD : HasSum (fun k : ℕ => (V / (2 * Real.sqrt n) + m ^ 2) * (((k : ℝ) - n) ^ 2 * pw n k) +
      (V * Real.sqrt n / 2) * pw n k) (Real.sqrt n * V + n * m ^ 2) := by
    have h1 := ((hasSum_pw_var n).mul_left (V / (2 * Real.sqrt n) + m ^ 2)).add
      ((hasSum_pw n).mul_left (V * Real.sqrt n / 2))
    have h2 : (V / (2 * Real.sqrt n) + m ^ 2) * n + V * Real.sqrt n / 2 * 1 =
        Real.sqrt n * V + n * m ^ 2 := by
      field_simp
      linear_combination (-V) * hs2
    rwa [h2] at h1
  have hle : ∀ k : ℕ, pw n k * (|(k : ℝ) - n| * V + ((k : ℝ) - n) ^ 2 * m ^ 2) ≤
      (V / (2 * Real.sqrt n) + m ^ 2) * (((k : ℝ) - n) ^ 2 * pw n k) +
      (V * Real.sqrt n / 2) * pw n k := by
    intro k
    have hp := pw_nonneg n k
    have h1 : |(k : ℝ) - n| ≤ ((k : ℝ) - n) ^ 2 / (2 * Real.sqrt n) + Real.sqrt n / 2 := by
      rw [← sq_abs ((k : ℝ) - n), div_add_div _ _ (by positivity) (by norm_num),
        le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|(k : ℝ) - n| - Real.sqrt n)]
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hV) hp
    calc pw n k * (|(k : ℝ) - n| * V + ((k : ℝ) - n) ^ 2 * m ^ 2)
        = pw n k * (|(k : ℝ) - n| * V) + pw n k * (((k : ℝ) - n) ^ 2 * m ^ 2) := by ring
      _ ≤ pw n k * ((((k : ℝ) - n) ^ 2 / (2 * Real.sqrt n) + Real.sqrt n / 2) * V) +
          pw n k * (((k : ℝ) - n) ^ 2 * m ^ 2) := by linarith
      _ = _ := by ring
  have hmeas : Measurable fun z : ℝ × ℝ => ENNReal.ofReal ((z.1 - z.2) ^ 2) := by fun_prop
  have hlin : ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂(coupling ν n) ≤
      ENNReal.ofReal (Real.sqrt n * V + n * m ^ 2) := by
    unfold coupling
    rw [lintegral_sum_measure, ← hD.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun k => ?_) hD.summable]
    · refine ENNReal.tsum_le_tsum fun k => ?_
      rw [lintegral_smul_measure, lintegral_map hmeas (measurable_pair n k), smul_eq_mul]
      obtain ⟨hi, he⟩ := diff_moment h n k
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => sq_nonneg _), he,
        ← ENNReal.ofReal_mul (pw_nonneg n k)]
      exact ENNReal.ofReal_le_ofReal (hle k)
    · have := pw_nonneg n k
      positivity
  have hint : Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) (coupling ν n) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => sq_nonneg _)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [quadraticError_eq h hn]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => sq_nonneg _)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff hQ0).1 hlin

/-- A quadratic coupling bound and a Lipschitz distribution function give a Kolmogorov bound. -/
theorem cdf_bound {μ ρ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure γ] (h1 : γ.map Prod.fst = μ)
    (h2 : γ.map Prod.snd = ρ) (hi : Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) γ) {Q : ℝ}
    (hQ : ∫ z, (z.1 - z.2) ^ 2 ∂γ ≤ Q) {L : ℝ}
    (hL : ∀ x y : ℝ, |cdf μ x - cdf μ y| ≤ L * |x - y|) (x h : ℝ) (hh : 0 < h) :
    |cdf ρ x - cdf μ x| ≤ L * h + Q / h ^ 2 := by
  have hc1 : ∀ y, cdf μ y = γ.real (Prod.fst ⁻¹' Set.Iic y) := fun y => by
    rw [cdf_eq_real, ← h1, map_measureReal_apply measurable_fst measurableSet_Iic]
  have hc2 : ∀ y, cdf ρ y = γ.real (Prod.snd ⁻¹' Set.Iic y) := fun y => by
    rw [cdf_eq_real, ← h2, map_measureReal_apply measurable_snd measurableSet_Iic]
  set B : Set (ℝ × ℝ) := {z | h ^ 2 ≤ (z.1 - z.2) ^ 2} with hB
  have hBQ : γ.real B ≤ Q / h ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hi _).trans hQ
  have hup : cdf ρ x ≤ cdf μ (x + h) + γ.real B := by
    rw [hc1, hc2]
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro z hz
    by_cases hz1 : z.1 ≤ x + h
    · exact Or.inl hz1
    · right
      have hz2 : z.2 ≤ x := hz
      push Not at hz1
      change h ^ 2 ≤ (z.1 - z.2) ^ 2
      exact pow_le_pow_left₀ hh.le (by linarith) 2
  have hlo : cdf μ (x - h) ≤ cdf ρ x + γ.real B := by
    rw [hc1, hc2]
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro z hz
    by_cases hz1 : z.2 ≤ x
    · exact Or.inl hz1
    · right
      have hz2 : z.1 ≤ x - h := hz
      push Not at hz1
      change h ^ 2 ≤ (z.1 - z.2) ^ 2
      rw [← neg_sub z.2 z.1, neg_sq]
      exact pow_le_pow_left₀ hh.le (by linarith) 2
  have e1 := (abs_le.1 (hL (x + h) x)).2
  have e2 := (abs_le.1 (hL x (x - h))).2
  rw [show x + h - x = h by ring, abs_of_pos hh] at e1
  rw [show x - (x - h) = h by ring, abs_of_pos hh] at e2
  rw [abs_le]
  constructor <;> linarith

theorem taylor_bound {y : ℝ} (h : |y| ≤ 1) :
    ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y : ℂ) ^ 2 / 2‖ ≤ |y| ^ 3 := by
  have hn : ‖(y : ℂ) * Complex.I‖ = |y| := by simp
  have h2 := Complex.exp_bound (x := (y : ℂ) * Complex.I) (by rw [hn]; exact h)
    (n := 3) (by norm_num)
  rw [hn] at h2
  have h3 : Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y : ℂ) ^ 2 / 2 =
      Complex.exp ((y : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range 3, ((y : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [h3]
  refine h2.trans ?_
  have h4 : 0 ≤ |y| ^ 3 := by positivity
  norm_num [Nat.factorial]
  nlinarith

/-- The centered and scaled Poisson law of mean `n`. -/
noncomputable def scaledPoisson (n : ℕ) : Measure ℝ :=
  (poissonMeasure (n : ℝ≥0)).map fun k : ℕ => (Real.sqrt n)⁻¹ * ((k : ℝ) + -(n : ℝ))

instance (n : ℕ) : IsProbabilityMeasure (scaledPoisson n) :=
  Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable

theorem charFun_scaledPoisson (n : ℕ) (t : ℝ) :
    charFun (scaledPoisson n) t =
      Complex.exp (n * (Complex.exp (((Real.sqrt n)⁻¹ * t : ℝ) * Complex.I) - 1 -
        ((Real.sqrt n)⁻¹ * t : ℝ) * Complex.I)) := by
  unfold scaledPoisson
  rw [charFun_map_mul_comp (f := fun k : ℕ => (k : ℝ) + -(n : ℝ))
    Measurable.of_discrete.aemeasurable]
  have h : (poissonMeasure (n : ℝ≥0)).map (fun k : ℕ => (k : ℝ) + -(n : ℝ)) =
      ((poissonMeasure (n : ℝ≥0)).map (Nat.cast : ℕ → ℝ)).map (· + -(n : ℝ)) := by
    rw [Measure.map_map (by fun_prop) Measurable.of_discrete]
    rfl
  rw [h, charFun_map_add_const, charFun_map_cast_poissonMeasure, ← Complex.exp_add]
  congr 1
  simp only [Real.inner_apply]
  push_cast
  ring

theorem tendsto_scaledPoisson (t : ℝ) :
    Tendsto (fun n : ℕ => charFun (scaledPoisson n) t) atTop
      (𝓝 (charFun (gaussianReal 0 1) t)) := by
  rw [charFun_gaussianReal]
  simp_rw [charFun_scaledPoisson]
  refine (Complex.continuous_exp.tendsto _).comp ?_
  have hs : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hst : Tendsto (fun n : ℕ => |(Real.sqrt n)⁻¹ * t|) atTop (𝓝 0) := by
    have := (hs.mul_const t).abs
    rwa [zero_mul, abs_zero] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ * |t| ^ 3) atTop (𝓝 0) := by
    have := hs.mul_const (|t| ^ 3)
    rwa [zero_mul] at this
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hb
  filter_upwards [hst.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with n h1 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsp : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  set y : ℝ := (Real.sqrt n)⁻¹ * t with hy
  have hy2 : (n : ℝ) * y ^ 2 = t ^ 2 := by
    rw [hy, mul_pow, inv_pow, hs2]
    field_simp
  have hy2c : (n : ℂ) * (y : ℂ) ^ 2 = (t : ℂ) ^ 2 := by exact_mod_cast hy2
  have he : (n : ℂ) * (Complex.exp (y * Complex.I) - 1 - y * Complex.I) -
      ((t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - (((1 : ℝ≥0) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) =
      n * (Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y : ℂ) ^ 2 / 2) := by
    push_cast
    linear_combination (-1 / 2 : ℂ) * hy2c
  rw [he, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (taylor_bound h1.le) hn0.le).trans (le_of_eq ?_)
  rw [hy, abs_mul, abs_of_pos (inv_pos.2 hsp), mul_pow]
  have : (n : ℝ) * (Real.sqrt n)⁻¹ ^ 3 = (Real.sqrt n)⁻¹ := by
    conv_lhs => rw [← hs2]
    rw [Real.sqrt_sq hsp.le]
    field_simp
  rw [← mul_assoc, this]

theorem gaussian_Iic : (gaussianReal 0 1) (Set.Iic 0) = ENNReal.ofReal (1 / 2) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h1 : (gaussianReal 0 1) (Set.Ioi 0) = (gaussianReal 0 1) (Set.Iic 0) := by
    have h2 : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← h2, Measure.map_apply measurable_neg measurableSet_Ioi]
    have h3 : (fun x : ℝ => -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by
      ext x; simp
    rw [h3]
    exact measure_congr Iio_ae_eq_Iic
  have h4 := measure_add_measure_compl (μ := gaussianReal 0 1) (measurableSet_Iic (a := (0 : ℝ)))
  rw [Set.compl_Iic, h1, measure_univ, ← two_mul] at h4
  have h5 : (gaussianReal 0 1) (Set.Iic 0) = 2⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h4)
  rw [h5, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem tendsto_poisson_Iic :
    Tendsto (fun n : ℕ => (poissonMeasure (n : ℝ≥0)).real (Set.Iic n)) atTop (𝓝 (1 / 2)) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let μs : ℕ → ProbabilityMeasure ℝ := fun n => ⟨scaledPoisson n, inferInstance⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have h1 : Tendsto μs atTop (𝓝 μ₀) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 tendsto_scaledPoisson
  have h2 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h1
    (E := Set.Iic 0) (by
      change (gaussianReal 0 1) (frontier (Set.Iic 0)) = 0
      rw [frontier_Iic]
      exact measure_singleton 0)
  change Tendsto (fun n => scaledPoisson n (Set.Iic 0)) atTop
    (𝓝 ((gaussianReal 0 1) (Set.Iic 0))) at h2
  rw [gaussian_Iic] at h2
  have h3 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h2
  rw [ENNReal.toReal_ofReal (by norm_num)] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hsp : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  simp only [Function.comp_apply, scaledPoisson, measureReal_def]
  rw [Measure.map_apply Measurable.of_discrete measurableSet_Iic]
  congr 2
  ext k
  simp only [Set.mem_preimage, Set.mem_Iic]
  constructor
  · intro h
    have h4 : (k : ℝ) + -(n : ℝ) ≤ 0 := by
      by_contra h5
      push Not at h5
      exact absurd h (not_le.2 (mul_pos (inv_pos.2 hsp) h5))
    exact_mod_cast (by linarith : (k : ℝ) ≤ n)
  · intro h
    have h4 : (k : ℝ) ≤ n := by exact_mod_cast h
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hsp).le (by linarith)

theorem convolutionPower_dirac (a : ℝ) (k : ℕ) :
    convolutionPower (Measure.dirac a) k = Measure.dirac (k * a) := by
  induction k with
  | zero => simp [convolutionPower]
  | succ k ih =>
    rw [convolutionPower, ih, Measure.dirac_conv_dirac]
    congr 1
    push_cast
    ring

theorem cdf_dirac_case {n : ℕ} (hn : 0 < n) :
    cdf (compoundPoisson n (Measure.dirac ((n : ℝ)⁻¹))) 1 =
      (poissonMeasure (n : ℝ≥0)).real (Set.Iic n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [cdf_eq_real, measureReal_def, measureReal_def]
  congr 1
  unfold compoundPoisson
  rw [Measure.sum_apply _ measurableSet_Iic]
  conv_rhs => rw [← Measure.tsum_indicator_apply_singleton _ _ (MeasurableSet.of_discrete)]
  refine tsum_congr fun k => ?_
  rw [Measure.smul_apply, convolutionPower_dirac, Measure.dirac_apply' _ measurableSet_Iic,
    smul_eq_mul]
  have hiff : ((k : ℝ) * (n : ℝ)⁻¹ ∈ Set.Iic (1 : ℝ)) ↔ k ∈ Set.Iic n := by
    rw [Set.mem_Iic, Set.mem_Iic, ← div_eq_mul_inv, div_le_one hn0, Nat.cast_le]
  by_cases hk : k ∈ Set.Iic n
  · rw [Set.indicator_of_mem (hiff.2 hk), Set.indicator_of_mem hk, Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem (fun h => hk (hiff.1 h)), Set.indicator_of_notMem hk, mul_zero]

theorem tendsto_dirac_case :
    Tendsto (fun n : ℕ => |cdf (compoundPoisson n (Measure.dirac ((n : ℝ)⁻¹))) 1 -
      cdf (Measure.dirac (1 : ℝ)) 1|) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h1 : cdf (Measure.dirac (1 : ℝ)) 1 = 1 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    simp
  have h2 := (tendsto_poisson_Iic.sub_const 1).abs
  rw [show |(1 / 2 : ℝ) - 1| = 1 / 2 by norm_num [abs_of_neg]] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [cdf_dirac_case hn, h1]

theorem main_proof : type_of% @OMA.S_mo_196438.main := by
  refine ⟨?_, tendsto_dirac_case⟩
  intro μ ν _ _ n hn hμ hi
  subst hμ
  have hm := memLp_of_power ν hn hi
  obtain ⟨h1, h2⟩ := coupling_cost hm hn
  refine ⟨⟨coupling ν n, inferInstance, coupling_fst n, coupling_snd n, h1, h2⟩, ?_⟩
  intro L _ hL x h hh
  exact cdf_bound (coupling_fst n) (coupling_snd n) h1 h2 hL x h hh

end CompoundPoisson

theorem OMA.solution : type_of% @OMA.S_mo_196438.main := CompoundPoisson.main_proof
