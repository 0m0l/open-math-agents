import OMAStatements.S_mo_36215

-- Adapted from the Apache-2.0 open batch PR #187088 by xor2k.

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.Mo36215

open OMA.S_mo_36215

private noncomputable def expMass (s : ℝ≥0∞) : ℝ≥0∞ := EReal.exp (s : EReal)

private lemma expMass_mono : Monotone expMass :=
  EReal.exp_monotone.comp (fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.2 h)

private lemma expMass_cont : Continuous expMass :=
  ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal

private lemma expMass_ofReal {s : ℝ} (hs : 0 ≤ s) :
    expMass (ENNReal.ofReal s) = ENNReal.ofReal (Real.exp s) := by
  simp [expMass, EReal.coe_ennreal_ofReal, max_eq_left hs]

private lemma expMass_iSup {f : ℕ → ℝ≥0∞} (hf : Monotone f) :
    expMass (⨆ n, f n) = ⨆ n, expMass (f n) :=
  (iSup_eq_of_tendsto (expMass_mono.comp hf)
    (expMass_cont.continuousAt.tendsto.comp (tendsto_atTop_iSup hf))).symm

private lemma expMass_add (s t : ℝ≥0∞) : expMass (s + t) = expMass s * expMass t := by
  simp only [expMass, EReal.coe_ennreal_add, EReal.exp_add]

private lemma poisson_exp (r : ℝ≥0) (a : ℝ) :
    (∫⁻ k : ℕ, ENNReal.ofReal (Real.exp (a * k)) ∂poissonMeasure r) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp a - 1))) := by
  rw [lintegral_countable']
  simp_rw [poissonMeasure_singleton, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  let b : ℝ := (r : ℝ) * Real.exp a
  have hb (k : ℕ) : 0 ≤ Real.exp (-(r : ℝ)) * (b ^ k / k.factorial) := by
    dsimp [b]
    positivity
  have hsum : HasSum (fun k : ℕ => Real.exp (-(r : ℝ)) * (b ^ k / k.factorial))
      (Real.exp (-(r : ℝ)) * Real.exp b) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp b).mul_left _
  have hid (k : ℕ) :
      Real.exp (a * k) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial) =
        Real.exp (-(r : ℝ)) * (b ^ k / k.factorial) := by
    rw [mul_comm a, Real.exp_nat_mul, show b = (r : ℝ) * Real.exp a from rfl, mul_pow]
    ring
  simp_rw [hid, ← ENNReal.ofReal_tsum_of_nonneg hb hsum.summable, hsum.tsum_eq,
    ← Real.exp_add]
  congr 2
  dsimp [b]
  ring

private lemma exp_sub_one_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Real.exp u - 1 ≤ 2 * u := by
  have h := Real.abs_exp_sub_one_le (x := u) (by rwa [abs_of_nonneg hu])
  rw [abs_of_nonneg hu] at h
  exact (le_abs_self _).trans h

/-- Independence bounds the exponential moment of the offspring mass by first truncating
the sum of weighted Poisson counts. -/
private lemma offspring_exp (m : ℕ → ℝ≥0)
    (hm : Summable (fun i => (m i : ℝ)^2)) (hsmall : (∑' i, (m i : ℝ)^2) < 1/10)
    (s : ℝ≥0) :
    (∫⁻ v, expMass (offspring m v) ∂counts m s) ≤
      ENNReal.ofReal (Real.exp ((s : ℝ) / 4)) := by
  classical
  let a (i : ℕ) (v : ℕ → ℕ) : ℝ≥0∞ := (m i : ℝ≥0∞) * (v i : ℝ≥0∞)
  let A (n : ℕ) (v : ℕ → ℕ) : ℝ≥0∞ := ∑ i ∈ Finset.range n, a i v
  have hA : Monotone A := by
    intro n k hnk v
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hnk)
  have hmeas (n : ℕ) : Measurable (fun v => expMass (A n v)) := by
    refine expMass_cont.measurable.comp (Finset.measurable_sum _ fun i _ => ?_)
    exact measurable_const.mul
      ((Measurable.of_discrete : Measurable (fun k : ℕ => (k : ℝ≥0∞))).comp
        (measurable_pi_apply i))
  have hfinite (n : ℕ) :
      (∫⁻ v, expMass (A n v) ∂counts m s) =
        ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range n,
          (s : ℝ) * (m i : ℝ) * (Real.exp (m i : ℝ) - 1))) := by
    let X (i : ℕ) (k : ℕ) := ENNReal.ofReal (Real.exp ((m i : ℝ) * k))
    have hx (i : ℕ) : Measurable (X i) := Measurable.of_discrete
    have ha (i : ℕ) (v : ℕ → ℕ) : expMass (a i v) = X i (v i) := by
      have h : a i v = ENNReal.ofReal ((m i : ℝ) * (v i : ℝ)) := by
        rw [ENNReal.ofReal_mul (m i).coe_nonneg]
        simp [a]
      rw [h, expMass_ofReal (by positivity)]
    have hprod (v : ℕ → ℕ) :
        expMass (A n v) = ∏ i ∈ Finset.range n, X i (v i) := by
      dsimp [A]
      induction Finset.range n using Finset.induction_on with
      | empty => simp [expMass]
      | insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, expMass_add, ha, ih]
    have hind : iIndepFun (fun i (v : ℕ → ℕ) => X i (v i)) (counts m s) :=
      iIndepFun_infinitePi hx
    simp_rw [hprod]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
      (fun i => (hx i).comp (measurable_pi_apply i))]
    have hcoord (i : ℕ) : (∫⁻ v, X i (v i) ∂counts m s) =
        ENNReal.ofReal (Real.exp ((s : ℝ) * (m i : ℝ) * (Real.exp (m i : ℝ) - 1))) := by
      rw [← lintegral_map (hx i) (measurable_pi_apply i)]
      rw [counts, Measure.infinitePi_map_eval]
      simpa only [X, NNReal.coe_mul] using poisson_exp (s * m i) (m i : ℝ)
    simp_rw [hcoord]
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  have heq (v : ℕ → ℕ) : expMass (offspring m v) = ⨆ n, expMass (A n v) := by
    rw [offspring, ENNReal.tsum_eq_iSup_nat]
    exact expMass_iSup (fun i j hij => hA hij v)
  simp_rw [heq]
  rw [lintegral_iSup hmeas (fun i j hij v => expMass_mono (hA hij v))]
  refine iSup_le fun n => ?_
  rw [hfinite]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hsum (S : Finset ℕ) : ∑ i ∈ S, (m i : ℝ)^2 < 1/10 :=
    (hm.sum_le_tsum S (fun i _ => sq_nonneg (m i : ℝ))).trans_lt hsmall
  have hmi (i : ℕ) : (m i : ℝ) ≤ 1 := by
    have hi := hsum {i}
    simp only [Finset.sum_singleton] at hi
    nlinarith [sq_nonneg ((m i : ℝ) - 1)]
  calc
    _ ≤ ∑ i ∈ Finset.range n, (s : ℝ) * (2 * (m i : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        (s : ℝ) * (m i : ℝ) * (Real.exp (m i : ℝ) - 1) ≤
            (s : ℝ) * (m i : ℝ) * (2 * (m i : ℝ)) :=
          mul_le_mul_of_nonneg_left (exp_sub_one_le (m i).coe_nonneg (hmi i)) (by positivity)
        _ = _ := by ring
    _ = ((s : ℝ) * 2) * ∑ i ∈ Finset.range n, (m i : ℝ)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (s : ℝ) / 4 := by
      have hi := hsum (Finset.range n)
      nlinarith [mul_nonneg s.coe_nonneg (show 0 ≤ 1/10 - ∑ i ∈ Finset.range n, (m i : ℝ)^2
        by linarith)]

/-- The square-root term gives a drift of order `√s` near zero, and the exponential factor
gives a drift of order `s` in the logarithm for large masses. -/
private noncomputable def potential (s : ℝ≥0∞) : ℝ≥0∞ :=
  expMass s ^ (1/2 : ℝ) * (1 + (expMass s - 1) ^ (1/2 : ℝ))

private lemma one_le_expMass (s : ℝ≥0∞) : 1 ≤ expMass s :=
  EReal.one_le_exp_iff.2 (EReal.coe_ennreal_nonneg s)

private lemma one_le_potential (s : ℝ≥0∞) : 1 ≤ potential s := by
  unfold potential
  simpa only [one_mul, ENNReal.one_rpow] using
    mul_le_mul' (ENNReal.rpow_le_rpow (one_le_expMass s) (by norm_num : 0 ≤ (1/2 : ℝ)))
      (show (1 : ℝ≥0∞) ≤ 1 + _ from le_self_add)

private lemma potential_meas : Measurable potential := by
  unfold potential
  have he := expMass_cont.measurable
  exact (he.pow_const _).mul (measurable_const.add ((he.sub measurable_const).pow_const _))

private lemma lintegral_sqrt_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ v, f v ^ (1/2 : ℝ) * g v ^ (1/2 : ℝ) ∂μ) ≤
      (∫⁻ v, f v ∂μ) ^ (1/2 : ℝ) * (∫⁻ v, g v ∂μ) ^ (1/2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (show (2 : ℝ).HolderConjugate 2 from Real.holderConjugate_iff.2 (by norm_num))
    (hf.pow_const (1/2 : ℝ)).aemeasurable (hg.pow_const (1/2 : ℝ)).aemeasurable
  simpa only [Pi.mul_apply, ← ENNReal.rpow_mul,
    show (1/2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] using h

private lemma lintegral_potential {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → ℝ≥0∞} (hY : Measurable Y)
    {b : ℝ≥0∞} (hb : (∫⁻ v, expMass (Y v) ∂μ) ≤ expMass b) :
    (∫⁻ v, potential (Y v) ∂μ) ≤ potential b := by
  let f (v : Ω) := expMass (Y v)
  let g (v : Ω) := f v - 1
  have hf : Measurable f := expMass_cont.measurable.comp hY
  have hg : Measurable g := hf.sub measurable_const
  have hsub : (∫⁻ v, g v ∂μ) ≤ expMass b - 1 := by
    calc
      (∫⁻ v, g v ∂μ) = (∫⁻ v, f v ∂μ) - 1 := by
        simp only [g]
        rw [lintegral_sub measurable_const (by simp) (Filter.Eventually.of_forall
          fun v => one_le_expMass (Y v))]
        simp [f]
      _ ≤ _ := tsub_le_tsub_right hb _
  have hone : (∫⁻ v, f v ^ (1/2 : ℝ) ∂μ) ≤ expMass b ^ (1/2 : ℝ) := by
    have hc := lintegral_sqrt_mul μ hf (g := fun _ => 1) measurable_const
    simp only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at hc
    exact hc.trans (ENNReal.rpow_le_rpow hb (by norm_num))
  change (∫⁻ v, f v ^ (1/2 : ℝ) * (1 + g v ^ (1/2 : ℝ)) ∂μ) ≤ _
  simp only [mul_add, mul_one]
  rw [lintegral_add_left (hf.pow_const _)]
  unfold potential
  rw [mul_add, mul_one]
  refine add_le_add hone ((lintegral_sqrt_mul μ hf hg).trans ?_)
  exact mul_le_mul'
    (ENNReal.rpow_le_rpow hb (by norm_num))
    (ENNReal.rpow_le_rpow hsub (by norm_num))

private lemma potential_ofReal {s : ℝ} (hs : 0 ≤ s) :
    potential (ENNReal.ofReal s) =
      ENNReal.ofReal (Real.exp (s / 2) * (1 + √(Real.exp s - 1))) := by
  have he : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs)
  have he' : √(Real.exp s) = Real.exp (s / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  unfold potential
  rw [expMass_ofReal hs, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1),
    ENNReal.ofReal_rpow_of_nonneg he (by norm_num : 0 ≤ (1/2 : ℝ)),
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg s) (by norm_num : 0 ≤ (1/2 : ℝ))]
  simp only [← Real.sqrt_eq_rpow, he']
  rw [← ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]

private lemma real_potential_drift {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (√s / 8) * (Real.exp ((s / 4) / 2) * (1 + √(Real.exp (s / 4) - 1))) ≤
      Real.exp (s / 2) * (1 + √(Real.exp s - 1)) := by
  have hsqrt := Real.sqrt_nonneg s
  have hexp : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs)
  have hshrink : √(Real.exp (s / 4) - 1) ≤ √(Real.exp s - 1) / 2 := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hexp]
    have h₁ : Real.exp (s / 2) = Real.exp (s / 4) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have h₂ : Real.exp s = Real.exp (s / 2) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    nlinarith [sq_nonneg (Real.exp (s / 4) - 1), sq_nonneg (Real.exp (s / 2) - 1)]
  by_cases hs' : s ≤ 1
  · have hr : √s ≤ 1 := Real.sqrt_le_iff.2 ⟨by norm_num, by simpa using hs'⟩
    have hy : √s ≤ √(Real.exp s - 1) := by
      exact Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp s])
    have hsmall : Real.exp (√s / 8) ≤ 1 + √s / 4 := by
      have hh := exp_sub_one_le (u := √s / 8) (by positivity) (by linarith)
      linarith
    have hbracket : (1 + √s / 4) * (1 + √(Real.exp (s / 4) - 1)) ≤
        1 + √(Real.exp s - 1) := by
      calc
        _ ≤ (1 + √s / 4) * (1 + √(Real.exp s - 1) / 2) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hshrink 1) (by positivity)
        _ ≤ _ := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hr) (Real.sqrt_nonneg (Real.exp s - 1))]
    calc
      _ = Real.exp ((s / 4) / 2) *
          (Real.exp (√s / 8) * (1 + √(Real.exp (s / 4) - 1))) := by ring
      _ ≤ Real.exp (s / 2) * (1 + √(Real.exp s - 1)) := by
        apply mul_le_mul
        · exact Real.exp_le_exp.mpr (by linarith)
        · exact (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans hbracket
        · positivity
        · positivity
  · have hr : √s ≤ s := Real.sqrt_le_iff.2 ⟨hs, by nlinarith⟩
    rw [← mul_assoc, ← Real.exp_add]
    apply mul_le_mul
    · exact Real.exp_le_exp.mpr (by linarith)
    · apply add_le_add_right
      linarith [Real.sqrt_nonneg (Real.exp s - 1)]
    · positivity
    · positivity

private lemma potential_drift (s : ℝ≥0) :
    expMass (ENNReal.ofReal (√(s : ℝ) / 8)) *
      potential (ENNReal.ofReal ((s : ℝ) / 4)) ≤ potential (s : ℝ≥0∞) := by
  rw [ENNReal.coe_nnreal_eq, potential_ofReal s.coe_nonneg,
    potential_ofReal (by positivity : 0 ≤ (s : ℝ) / 4),
    expMass_ofReal (by positivity), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (real_potential_drift s.coe_nonneg)

private lemma offspring_meas (m : ℕ → ℝ≥0) : Measurable (offspring m) := by
  apply Measurable.tsum
  intro i
  exact measurable_const.mul
    ((Measurable.of_discrete : Measurable (fun k : ℕ => (k : ℝ≥0∞))).comp
      (measurable_pi_apply i))

end OMA.Mo36215

open OMA.S_mo_36215 OMA.Mo36215 in
theorem OMA.solution : type_of% @OMA.S_mo_36215.main := by
  classical
  intro m _ hm hsmall x _ P hP h0 htransition
  let cost (s : ℝ≥0) := ENNReal.ofReal (√(s : ℝ) / 8)
  let A (n : ℕ) (z : ℕ → ℝ≥0) := ∑ i ∈ Finset.range n, cost (z i)
  have hcost : Measurable cost := by
    unfold cost
    fun_prop
  have hA (n : ℕ) : Measurable (A n) :=
    Finset.measurable_sum _ fun i _ => hcost.comp (measurable_pi_apply i)
  have hmono : Monotone A := by
    intro n k hnk z
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hnk)
  have hsucc (n : ℕ) (z : ℕ → ℝ≥0) : A (n + 1) z = A n z + cost (z n) :=
    Finset.sum_range_succ _ _
  have hstep (s : ℝ≥0) :
      expMass (cost s) * (∫⁻ v, potential (offspring m v) ∂counts m s) ≤
        potential (s : ℝ≥0∞) := by
    let : IsProbabilityMeasure (counts m s) := by
      unfold counts
      infer_instance
    have h := offspring_exp m hm hsmall s
    rw [← expMass_ofReal (by positivity : 0 ≤ (s : ℝ) / 4)] at h
    exact (mul_le_mul' le_rfl (lintegral_potential _ (offspring_meas m) h)).trans
      (potential_drift s)
  -- Carry the potential at generation n and charge the cost of generations strictly before n.
  have hind (n : ℕ) :
      (∫⁻ z, expMass (A n z) * potential (z n : ℝ≥0∞) ∂P) ≤ potential (x : ℝ≥0∞) := by
    induction n with
    | zero =>
      have he : expMass 0 = 1 := by simp [expMass]
      simp only [A, Finset.range_zero, Finset.sum_empty, he, one_mul]
      have h := lintegral_congr_ae (h0.mono fun z hz =>
        show potential (z 0 : ℝ≥0∞) = potential (x : ℝ≥0∞) by rw [hz])
      rw [h, lintegral_const, measure_univ, mul_one]
    | succ n ih =>
      let F (u : Fin (n+1) → ℝ≥0) (w : ℝ≥0∞) :=
        expMass (∑ i : Fin (n+1), cost (u i)) * potential w
      have hF : Measurable (Function.uncurry F) := by
        exact (expMass_cont.measurable.comp <| Finset.measurable_sum _
          fun i _ => hcost.comp ((measurable_pi_apply i).comp measurable_fst)).mul
          (potential_meas.comp measurable_snd)
      have h := htransition n F hF
      have hsum (z : ℕ → ℝ≥0) : (∑ i : Fin (n+1), cost (z i)) = A (n+1) z :=
        Fin.sum_univ_eq_sum_range (fun i => cost (z i)) (n+1)
      simp only [F, hsum] at h
      rw [h]
      refine (lintegral_mono fun z => ?_).trans ih
      have hY : Measurable (fun v => potential (offspring m v)) :=
        potential_meas.comp (offspring_meas m)
      rw [hsucc, expMass_add, lintegral_const_mul'' _ hY.aemeasurable, mul_assoc]
      exact mul_le_mul' le_rfl (hstep (z n))
  let S (z : ℕ → ℝ≥0) := ∑' i, ENNReal.ofReal (√(z i : ℝ))
  let a := ENNReal.ofReal (1/8 : ℝ)
  let G (z : ℕ → ℝ≥0) := expMass (a * S z)
  have hcost_eq (s : ℝ≥0) : cost s = a * ENNReal.ofReal (√(s : ℝ)) := by
    unfold cost a
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/8)]
    congr 1
    ring
  have hG_eq (z : ℕ → ℝ≥0) : G z = ⨆ n, expMass (A n z) := by
    have he : a * S z = ⨆ n, A n z := by
      simp only [A, hcost_eq, ← Finset.mul_sum, ← ENNReal.mul_iSup, ← ENNReal.tsum_eq_iSup_nat, S]
    unfold G
    rw [he]
    exact expMass_iSup (fun i j hij => hmono hij z)
  have hG : Measurable G := by
    simp_rw [show G = fun z => ⨆ n, expMass (A n z) from funext hG_eq]
    exact Measurable.iSup fun n => expMass_cont.measurable.comp (hA n)
  have hmoment : (∫⁻ z, G z ∂P) ≤ potential (x : ℝ≥0∞) := by
    simp_rw [hG_eq]
    rw [lintegral_iSup (f := fun n z => expMass (A n z))
      (fun n => expMass_cont.measurable.comp (hA n))
      (fun i j hij z => expMass_mono (hmono hij z))]
    refine iSup_le fun n => (lintegral_mono fun z => ?_).trans (hind n)
    exact le_mul_of_one_le_right' (one_le_potential (z n : ℝ≥0∞))
  let C := Real.exp ((x : ℝ) / 2) * (1 + √(Real.exp (x : ℝ) - 1))
  have hC : potential (x : ℝ≥0∞) = ENNReal.ofReal C := by
    rw [ENNReal.coe_nnreal_eq, potential_ofReal x.coe_nonneg]
  refine ⟨C, 1/8, by dsimp [C]; positivity, by norm_num, ?_⟩
  intro t ht
  let T := ENNReal.ofReal (Real.exp (t / 8))
  have hT : T = expMass (a * ENNReal.ofReal t) := by
    dsimp [T, a]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/8)]
    rw [show (1/8 : ℝ) * t = t / 8 by ring, expMass_ofReal (by positivity)]
  calc
    P {z | ENNReal.ofReal t < S z} ≤ P {z | T ≤ G z} := by
      apply measure_mono
      intro z hz
      change ENNReal.ofReal t < S z at hz
      change T ≤ expMass (a * S z)
      rw [hT]
      exact expMass_mono (mul_le_mul' le_rfl hz.le)
    _ ≤ (∫⁻ z, G z ∂P) / T :=
      meas_ge_le_lintegral_div hG.aemeasurable
        (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))) ENNReal.ofReal_ne_top
    _ ≤ potential (x : ℝ≥0∞) / T := by
      simp only [div_eq_mul_inv]
      exact mul_le_mul' hmoment le_rfl
    _ = _ := by
      rw [hC]
      dsimp [T]
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
        ← Real.exp_neg, ← ENNReal.ofReal_mul (by dsimp [C]; positivity)]
      congr 3
      ring
