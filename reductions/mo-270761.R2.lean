import OMAStatements.S_mo_270761

-- Reduction mo-270761.R2 of Torus Graph Dynamics
-- Credit: @bug2k4, OpenAI Codex with GPT-6.3 Astra
-- Source: https://mathoverflow.net/questions/270761/torus-graph-dynamics
-- Associated mathematical argument and attribution:
-- https://github.com/bug2k4/lefttosolve-research/tree/a91de469cc95c0725482b2e1d9ef6533c5188444/mo270761

namespace OMA.R_mo_270761_R2

open MeasureTheory ProbabilityTheory Filter Set Topology
open OMA.S_mo_270761

/-- Four-block comparison. For each of the two standardized observables,
subdivision should asymptotically give four independent smaller copies
with coefficient 1/2. This only relates laws of the dynamics to one another. -/
def H1 : Prop :=
  ∀ law : ℕ → Measure ℝ, law = countLaw ∨ law = ratioLaw →
    let ν := fun n =>
      let μ := law n
      let m := ∫ y : ℝ, y ∂μ
      let σ := Real.sqrt (∫ y : ℝ, (y - m)^2 ∂μ)
      μ.map (fun y : ℝ => (y - m) / σ)
    ∀ t : ℝ, Tendsto (fun n => charFun (ν n) t - (charFun (ν (n / 2)) (t / 2))^4)
      atTop (𝓝 0)

/-- Nondegeneracy and moment control. A uniform absolute third moment
on the standardized scale rules out loss of variance in the tails. -/
def H2 : Prop :=
  ∀ law : ℕ → Measure ℝ, law = countLaw ∨ law = ratioLaw →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let μ := law n
      let m := ∫ y : ℝ, y ∂μ
      let σ := Real.sqrt (∫ y : ℝ, (y - m)^2 ∂μ)
      let ν := μ.map (fun y : ℝ => (y - m) / σ)
      0 < σ ∧ MemLp id 3 ν ∧ (∫ y : ℝ, y ∂ν) = 0 ∧
        (∫ y : ℝ, y^2 ∂ν) = 1 ∧ (∫ y : ℝ, |y|^3 ∂ν) ≤ C

lemma cubic {ν : Measure ℝ} [IsProbabilityMeasure ν] {C : ℝ} (hC : 0 < C)
    (h3 : MemLp id 3 ν) (h0 : (∫ y : ℝ, y ∂ν) = 0)
    (h1 : (∫ y : ℝ, y^2 ∂ν) = 1) (hB : (∫ y : ℝ, |y|^3 ∂ν) ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖charFun ν t - (1 - (t : ℂ)^2/2)‖ ≤ C * t^3 := by
  have h3' : MemLp id (↑(3 : ℕ)) ν := by simpa using h3
  have smooth := contDiff_charFun (n := 3) h3'
  have step : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 3 (charFun ν) (Icc 0 1) y‖ ≤ C := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      smooth.contDiffAt hy, iteratedDeriv_charFun h3', norm_mul, norm_pow,
      Complex.norm_I, one_pow, one_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one] using hB
  have tp : taylorWithinEval (charFun ν) 2 (Icc 0 1) 0 t = 1 - (t : ℂ)^2/2 := by
    have hu := taylorWithinEval_charFun_two_zero' (P := ν) (X := id)
      aemeasurable_id h0 (by simpa using h1) t
    rw [Measure.map_id] at hu
    rw [← hu, taylor_within_apply, taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    have hk3 : k ≤ 3 := (Finset.mem_range.mp hk).le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (smooth.of_le (by exact_mod_cast hk3)).contDiffAt (left_mem_Icc.mpr zero_le_one),
      iteratedDerivWithin_univ]
  rw [← tp]
  refine (taylor_mean_remainder_bound (n := 2) zero_le_one smooth.contDiffOn
    (show t ∈ Icc (0 : ℝ) 1 from ⟨ht, ht1⟩) step).trans ?_
  norm_num [Nat.factorial]
  linarith [show 0 ≤ C * t^3 by positivity]

lemma standard_cubic {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖charFun (gaussianReal 0 1) t - (1 - (t : ℂ)^2/2)‖ ≤ t^3 := by
  let z : ℂ := -((t : ℂ)^2/2)
  have hz : ‖z‖ = t^2/2 := by
    simp [z, norm_pow, abs_of_nonneg ht]
  have h2 : t^2 ≤ 1 := by nlinarith
  have h := Complex.norm_exp_sub_one_sub_id_le (x := z) (by rw [hz]; linarith)
  rw [hz] at h
  have hg : charFun (gaussianReal 0 1) t = Complex.exp z := by
    simp [charFun_gaussianReal, z]
  rw [hg, show Complex.exp z - (1 - (t : ℂ)^2/2) = Complex.exp z - 1 - z by
    unfold z; ring]
  have ht3 : 0 ≤ t^3 := by positivity
  exact h.trans (by nlinarith [mul_nonneg ht3 (sub_nonneg.mpr ht1)])

lemma fourth_lipschitz (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a^4 - b^4‖ ≤ 4 * ‖a - b‖ := by
  have hab : ‖a + b‖ ≤ 2 := (norm_add_le a b).trans (by linarith)
  have hsq : ‖a^2 + b^2‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow]
    nlinarith [norm_nonneg a, norm_nonneg b]
  rw [show a^4 - b^4 = (a^2 + b^2) * (a + b) * (a - b) by ring, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul hsq hab (norm_nonneg _) (by norm_num)).trans (by norm_num)) (norm_nonneg _)

lemma standard_four (t : ℝ) :
    charFun (gaussianReal 0 1) t = charFun (gaussianReal 0 1) (t/2)^4 := by
  rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

/-- Every halving gains a factor of two on the cubic error. The number
of halvings is fixed before the large-system limit. -/
lemma dyadic (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)] {K : ℝ}
    (small : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖charFun (ν n) t - charFun (gaussianReal 0 1) t‖ ≤ K * t^3)
    (split4 : ∀ t : ℝ, Tendsto (fun n => charFun (ν n) t -
      (charFun (ν (n / 2)) (t / 2))^4) atTop (𝓝 0)) (k : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (hk : t ≤ 2^k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖charFun (ν n) t - charFun (gaussianReal 0 1) t‖ ≤
      K * (1/2 : ℝ)^k * t^3 + ε := by
  induction k generalizing t ε with
  | zero =>
    filter_upwards [small] with n hn
    simp only [pow_zero, mul_one]
    exact (hn t ht (by simpa using hk)).trans (le_add_of_nonneg_right hε.le)
  | succ k ih =>
    have half : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (2*b)] with n hn
      omega
    rw [pow_succ] at hk
    have ind := ih (t/2) (by linarith) (by linarith) (ε/8) (by positivity)
    have cmp := Metric.tendsto_nhds.mp (split4 t) (ε/2) (by positivity)
    filter_upwards [half.eventually ind, cmp] with n hn hc
    rw [dist_zero_right] at hc
    have lips := fourth_lipschitz _ _ (norm_charFun_le_one (μ := ν (n/2)) (t/2))
      (norm_charFun_le_one (μ := gaussianReal 0 1) (t/2))
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((charFun (ν (n/2)) (t/2))^4) _).trans ?_
    rw [standard_four t, pow_succ (1/2 : ℝ) k]
    linarith

lemma char_limit (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)] {K : ℝ}
    (small : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖charFun (ν n) t - charFun (gaussianReal 0 1) t‖ ≤ K * t^3)
    (split4 : ∀ t : ℝ, Tendsto (fun n => charFun (ν n) t -
      (charFun (ν (n / 2)) (t / 2))^4) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => charFun (ν n) t) atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
  have poslim (u : ℝ) (hu : 0 ≤ u) :
      Tendsto (fun n => charFun (ν n) u) atTop (𝓝 (charFun (gaussianReal 0 1) u)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have ht : Tendsto (fun k : ℕ => K * (1/2 : ℝ)^k * u^3) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul K).mul_const (u^3)
    have hh := ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε/2 by positivity))
    have hg := (tendsto_pow_atTop_atTop_of_one_lt
      (show (1 : ℝ) < 2 by norm_num)).eventually (eventually_ge_atTop u)
    obtain ⟨k, hk, hku⟩ := (hh.and hg).exists
    filter_upwards [dyadic ν small split4 k u hu hku (ε/2) (by positivity)] with n hn
    rw [dist_eq_norm]
    change K * (1/2 : ℝ)^k * u^3 < ε/2 at hk
    linarith
  rcases le_total 0 t with ht | ht
  · exact poslim t ht
  · have h := (poslim (-t) (neg_nonneg.mpr ht)).star
    simpa [charFun_neg, Complex.star_def] using h

lemma cdf_limit (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (h : ∀ t : ℝ, Tendsto (fun n => charFun (ν n) t)
      atTop (𝓝 (charFun (gaussianReal 0 1) t))) (x : ℝ) :
    Tendsto (fun n => (ν n).real (Iic x)) atTop (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  let P : ℕ → ProbabilityMeasure ℝ := fun n => ⟨ν n, inferInstance⟩
  let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hw : Tendsto P atTop (𝓝 G) := ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 h
  have hz : (G : Measure ℝ) (frontier (Iic x)) = 0 := by
    rw [frontier_Iic]
    exact gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero (measure_singleton x)
  exact (ENNReal.tendsto_toReal (measure_ne_top (G : Measure ℝ) (Iic x))).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw hz)

lemma one_law (h₁ : H1) (h₂ : H2) (law : ℕ → Measure ℝ)
    (hl : law = countLaw ∨ law = ratioLaw) : normalLimit law := by
  have hp (n : ℕ) : IsProbabilityMeasure (law n) := by
    rcases hl with rfl | rfl
    · unfold countLaw
      infer_instance
    · unfold ratioLaw
      infer_instance
  let m := fun n => ∫ y : ℝ, y ∂law n
  let σ := fun n => Real.sqrt (∫ y : ℝ, (y - m n)^2 ∂law n)
  let ν := fun n => (law n).map (fun y : ℝ => (y - m n) / σ n)
  have hν (n : ℕ) : IsProbabilityMeasure (ν n) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  obtain ⟨C, hC, hm⟩ := h₂ law hl
  change ∀ᶠ n in atTop, 0 < σ n ∧ MemLp id 3 (ν n) ∧ (∫ y : ℝ, y ∂ν n) = 0 ∧
    (∫ y : ℝ, y^2 ∂ν n) = 1 ∧ (∫ y : ℝ, |y|^3 ∂ν n) ≤ C at hm
  have small : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖charFun (ν n) t - charFun (gaussianReal 0 1) t‖ ≤ (C+1) * t^3 := by
    filter_upwards [hm] with n hn
    obtain ⟨_, h3, h0, h1, hb⟩ := hn
    intro t ht ht1
    refine (norm_sub_le_norm_sub_add_norm_sub _ (1 - (t : ℂ)^2/2) _).trans ?_
    rw [norm_sub_rev (1 - (t : ℂ)^2/2)]
    linarith [cubic hC h3 h0 h1 hb ht ht1, standard_cubic ht ht1]
  intro x
  refine (cdf_limit ν (char_limit ν small (h₁ law hl)) x).congr' ?_
  filter_upwards [hm] with n hn
  change (ν n).real (Iic x) = (law n).real (Iic (m n + σ n * x))
  unfold ν Measure.real
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  have pre : (fun y : ℝ => (y - m n) / σ n) ⁻¹' Iic x = Iic (m n + σ n * x) := by
    ext y
    simp only [mem_preimage, mem_Iic, div_le_iff₀ hn.1]
    constructor <;> intro hy <;> linarith
  rw [pre]

theorem main : H1 → H2 → type_of% @OMA.S_mo_270761.main := by
  intro h₁ h₂
  exact ⟨one_law h₁ h₂ countLaw (Or.inl rfl), one_law h₁ h₂ ratioLaw (Or.inr rfl)⟩

end OMA.R_mo_270761_R2
