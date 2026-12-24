import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H3_R1
import Mathlib

-- Step Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H3.R1.H1: hypothesis H1 of reduction Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H3.R1
-- Credit: @meishijin10086

open scoped BigOperators Topology ENNReal NNReal ContDiff

private lemma mem_eball_one (z : ℝ) : z ∈ Metric.eball (0 : ℝ) 1 ↔ |z| < 1 := by
  simp [Metric.eball, edist_dist, ENNReal.ofReal_lt_one]

private lemma eball_one_eq_Ioo : Metric.eball (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 1 := by
  ext z
  rw [mem_eball_one, Set.mem_Ioo, abs_lt]

private def RatAnalytic (f : ℝ → ℝ) : Prop :=
  AnalyticOnNhd ℝ f (Metric.eball (0 : ℝ) 1) ∧
    ∀ k : ℕ, ∃ q : ℚ, iteratedDeriv k f 0 = (q : ℝ)

private lemma RatAnalytic.contDiffAt {f : ℝ → ℝ} (hf : RatAnalytic f) (k : ℕ) :
    ContDiffAt ℝ k f 0 :=
  ((hf.1 0 (Metric.mem_eball_self zero_lt_one)).contDiffAt).of_le (by exact_mod_cast le_top)

private lemma ratAnalytic_rat (q : ℚ) : RatAnalytic (fun _ => (q : ℝ)) :=
  ⟨analyticOnNhd_const, fun k =>
    ⟨if k = 0 then q else 0, by rw [iteratedDeriv_const]; split_ifs <;> simp⟩⟩

private lemma ratAnalytic_id : RatAnalytic (fun z : ℝ => z) :=
  ⟨analyticOnNhd_id, fun k =>
    ⟨if k = 1 then 1 else 0, by rw [iteratedDeriv_fun_id_zero]; split_ifs <;> simp⟩⟩

private lemma ratAnalytic_add {f g : ℝ → ℝ} (hf : RatAnalytic f) (hg : RatAnalytic g) :
    RatAnalytic (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, fun k => ?_⟩
  obtain ⟨qf, hqf⟩ := hf.2 k
  obtain ⟨qg, hqg⟩ := hg.2 k
  refine ⟨qf + qg, ?_⟩
  change iteratedDeriv k (f + g) 0 = _
  rw [iteratedDeriv_add (hf.contDiffAt k) (hg.contDiffAt k), hqf, hqg]
  push_cast
  rfl

private lemma ratAnalytic_mul {f g : ℝ → ℝ} (hf : RatAnalytic f) (hg : RatAnalytic g) :
    RatAnalytic (fun z => f z * g z) := by
  refine ⟨hf.1.mul hg.1, fun k => ?_⟩
  choose qf hqf using hf.2
  choose qg hqg using hg.2
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℚ) * qf i * qg (k - i), ?_⟩
  rw [iteratedDeriv_fun_mul (hf.contDiffAt k) (hg.contDiffAt k)]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hqf i, hqg (k - i)]

private lemma ratAnalytic_series {B : ℕ} {a : ℕ → ℕ} (ha : ∀ l, a l ≤ B) :
    RatAnalytic (fun z : ℝ => ∑' l : ℕ, (a l : ℝ) * z ^ l) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (fun l => (a l : ℝ))
  have hsum : ∀ {y : ℝ}, |y| < 1 → Summable (fun l : ℕ => (a l : ℝ) * y ^ l) := by
    intro y hy
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (abs_nonneg y) hy).mul_left (B : ℝ)) fun l => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha l) (pow_nonneg (abs_nonneg y) l)
  have hball : HasFPowerSeriesOnBall (fun z : ℝ => ∑' l : ℕ, (a l : ℝ) * z ^ l) p 0 1 :=
    { r_le := ENNReal.le_of_forall_nnreal_lt fun r hr => by
        have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
        refine FormalMultilinearSeries.le_radius_of_summable_norm p ?_
        refine Summable.of_nonneg_of_le
          (fun l => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg l))
          (fun l => ?_)
          ((summable_geometric_of_lt_one r.coe_nonneg hr1).mul_left (B : ℝ))
        rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha l) (pow_nonneg r.coe_nonneg l)
      r_pos := zero_lt_one
      hasSum := fun {y} hy => by
        have hy' : |y| < 1 := (mem_eball_one y).mp hy
        simpa only [zero_add, p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
          using (hsum hy').hasSum }
  refine ⟨hball.analyticOnNhd, fun k => ⟨(a k * k.factorial : ℕ), ?_⟩⟩
  have hat : AnalyticAt ℝ (fun z : ℝ => ∑' l : ℕ, (a l : ℝ) * z ^ l) 0 :=
    hball.analyticAt_of_mem (Metric.mem_eball_self zero_lt_one)
  have heq := hat.hasFPowerSeriesAt.eq_formalMultilinearSeries hball.hasFPowerSeriesAt
  have hcoeff := congrArg (fun s => s.coeff k) heq
  simp only [p, FormalMultilinearSeries.coeff_ofScalars] at hcoeff
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [(div_eq_iff hfac).mp hcoeff]
  push_cast
  rfl

private lemma ratAnalytic_eq_zero {f : ℝ → ℝ} (hf : RatAnalytic f)
    (h0 : ∀ k : ℕ, iteratedDeriv k f 0 = 0) :
    ∀ z : ℝ, |z| < 1 → f z = 0 := by
  have hat : AnalyticAt ℝ f 0 := hf.1 0 (Metric.mem_eball_self zero_lt_one)
  have hp : HasFPowerSeriesAt f (0 : FormalMultilinearSeries ℝ ℝ ℝ) 0 := by
    have h := hat.hasFPowerSeriesAt
    have hser : (fun n : ℕ => iteratedDeriv n f 0 / (n.factorial : ℝ)) = 0 := by
      ext n; simp [h0 n]
    rwa [hser, FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero ℝ ℝ] at h
  have hev : f =ᶠ[𝓝 0] 0 := hp.eventually_eq_zero
  have hconn : IsPreconnected (Metric.eball (0 : ℝ) 1) :=
    eball_one_eq_Ioo ▸ isPreconnected_Ioo
  have hzero := hf.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn
    (Metric.mem_eball_self zero_lt_one) hev
  intro z hz
  exact hzero ((mem_eball_one z).mpr hz)

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H3_R1.H1 := by
  classical
  intro m B c w hbd hQ R hR
  let G : ℝ → ℝ := fun z => ∑ t : Fin m, (w t : ℝ) * ∑' l : ℕ, (c t l : ℝ) * z ^ l
  have hG : RatAnalytic G := by
    have hsum : ∀ s : Finset (Fin m),
        RatAnalytic (fun z => ∑ t ∈ s, (w t : ℝ) * ∑' l : ℕ, (c t l : ℝ) * z ^ l) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using ratAnalytic_rat 0
      | insert t s hts ih =>
        have ht := ratAnalytic_mul (ratAnalytic_rat (w t)) (ratAnalytic_series (hbd t))
        have hadd := ratAnalytic_add ht ih
        simpa only [Finset.sum_insert hts] using hadd
    exact hsum Finset.univ
  have haeval : ∀ P : MvPolynomial (Fin 2) ℚ,
      RatAnalytic (fun z : ℝ => MvPolynomial.aeval ![z, G z] P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C q =>
      simpa only [MvPolynomial.aeval_C, eq_ratCast] using ratAnalytic_rat q
    | add P₁ P₂ h₁ h₂ =>
      simpa only [map_add] using ratAnalytic_add h₁ h₂
    | mul_X P₁ i h₁ =>
      have hi : RatAnalytic (fun z : ℝ => (![z, G z] : Fin 2 → ℝ) i) := by
        fin_cases i
        · simpa using ratAnalytic_id
        · simpa using hG
      simpa only [map_mul, MvPolynomial.aeval_X] using ratAnalytic_mul h₁ hi
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℝ) :=
    R.support.biUnion (fun d => (b.repr (R.coeff d)).support)
  let Ru : Module.Basis.ofVectorSpaceIndex ℚ ℝ → MvPolynomial (Fin 2) ℚ :=
    fun u => ∑ d ∈ R.support, MvPolynomial.monomial d (b.repr (R.coeff d) u)
  have hR_decomp : R =
      ∑ u ∈ S, MvPolynomial.C (b u) * MvPolynomial.map (algebraMap ℚ ℝ) (Ru u) := by
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, Ru,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ R.support
    · have hcoeff : ∀ u, (∑ x ∈ R.support, if x = d then b.repr (R.coeff x) u else 0) =
          b.repr (R.coeff d) u := fun u => by simp [hd]
      simp_rw [hcoeff]
      have hsub : (b.repr (R.coeff d)).support ⊆ S :=
        Finset.subset_biUnion_of_mem (fun x => (b.repr (R.coeff x)).support) hd
      have htot := b.linearCombination_repr (R.coeff d)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at htot
      conv_lhs => rw [← htot]
      refine (Finset.sum_subset hsub ?_).trans ?_
      · intro u _ hu
        rw [Finsupp.notMem_support_iff.mp hu]
        simp
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Rat.smul_def, eq_ratCast, mul_comm]
    · have h0 : R.coeff d = 0 := Finsupp.notMem_support_iff.mp hd
      have hcoeff : ∀ u, (∑ x ∈ R.support, if x = d then b.repr (R.coeff x) u else 0) = 0 := by
        intro u
        refine Finset.sum_eq_zero fun x hx => if_neg (fun (hxd : x = d) => hd (hxd ▸ hx))
      simp [h0, hcoeff]
  let F : Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℝ → ℝ :=
    fun u z => MvPolynomial.aeval ![z, G z] (Ru u)
  have hsum_zero : ∀ z : ℝ, |z| < 1 → ∑ u ∈ S, b u * F u z = 0 := by
    intro z hz
    have hv := hR z hz
    change MvPolynomial.eval ![z, G z] R = 0 at hv
    rw [hR_decomp, map_sum] at hv
    simpa only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_map,
      ← MvPolynomial.aeval_def, F] using hv
  have hH_ev : (fun z : ℝ => ∑ u ∈ S, b u * F u z) =ᶠ[𝓝 0] (0 : ℝ → ℝ) := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℝ) zero_lt_one] with z hz
    exact hsum_zero z ((mem_eball_one z).mp hz)
  have hF_deriv_zero : ∀ u ∈ S, ∀ k : ℕ, iteratedDeriv k (F u) 0 = 0 := by
    intro u hu k
    have h0 := Filter.EventuallyEq.iteratedDeriv_eq k hH_ev
    rw [iteratedDeriv_const_zero] at h0
    have hcd : ∀ v ∈ S, ContDiffAt ℝ k (fun z => b v * F v z) 0 :=
      fun v _ => contDiffAt_const.mul ((haeval (Ru v)).contDiffAt k)
    rw [iteratedDeriv_fun_sum hcd] at h0
    simp_rw [iteratedDeriv_const_mul_field] at h0
    choose q hq using fun v => (haeval (Ru v)).2 k
    have hlin : ∑ v ∈ S, (q v) • b v = 0 := by
      calc ∑ v ∈ S, (q v) • b v
          = ∑ v ∈ S, b v * (q v : ℝ) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Rat.smul_def, mul_comm]
        _ = ∑ v ∈ S, b v * iteratedDeriv k (F v) 0 := by
            refine Finset.sum_congr rfl fun v _ => by rw [hq v]
        _ = 0 := h0
    have hqu : q u = 0 := linearIndependent_iff'.mp b.linearIndependent S q hlin u hu
    rw [hq u, hqu, Rat.cast_zero]
  have hRu_zero : ∀ u ∈ S, Ru u = 0 := by
    intro u hu
    refine hQ (Ru u) ?_
    exact ratAnalytic_eq_zero (haeval (Ru u)) (hF_deriv_zero u hu)
  rw [hR_decomp]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [hRu_zero u hu, map_zero, mul_zero]
