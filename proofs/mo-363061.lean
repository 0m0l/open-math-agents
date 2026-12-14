import OMAStatements.S_mo_363061

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace OMA.X_mo_363061

abbrev Bits := ℕ → Bool

noncomputable def scale (n : ℕ) : ℝ := (1/4)^(4^n : ℕ)

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

lemma scale_step (n : ℕ) : scale (n+1) ≤ scale n * (1/4) := by
  have hn : 4^n + 1 ≤ (4:ℕ)^(n+1) := by
    have hp : 0 < (4:ℕ)^n := by positivity
    rw [pow_succ]
    omega
  simpa only [scale,pow_succ (1/4 : ℝ) (4^n)] using
    (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num : (1/4:ℝ) ≤ 1) hn)

lemma scale_shift (n k : ℕ) : scale (k+n) ≤ scale n * (1/4)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, pow_succ, ← mul_assoc]
    exact (scale_step (k+n)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

lemma summable_shift (n : ℕ) : Summable (fun k => scale (k+n)) :=
  (Summable.mul_left _ (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ))
    (by norm_num : (1/4:ℝ) < 1))).of_nonneg_of_le (fun k => (scale_pos (k+n)).le) (scale_shift n)

lemma sum_shift (n : ℕ) : (∑' k, scale (k+n)) ≤ (4/3) * scale n := by
  calc
    _ ≤ ∑' k : ℕ, scale n * (1/4)^k :=
      Summable.tsum_le_tsum (scale_shift n) (summable_shift n)
        (Summable.mul_left _ (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

noncomputable def term (x : Bits) (n : ℕ) : ℝ := if x n then scale n else 0

lemma term_diff_bound (x y : Bits) (n : ℕ) : ‖term x n - term y n‖ ≤ scale n := by
  unfold term
  split_ifs <;> simp [Real.norm_eq_abs, abs_of_pos (scale_pos n), (scale_pos n).le]

lemma term_diff_summable (x y : Bits) (n : ℕ) :
    Summable fun k => ‖term x (k+n) - term y (k+n)‖ :=
  (summable_shift n).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => term_diff_bound x y (k+n))

lemma term_summable (x : Bits) : Summable (term x) := by
  have h := term_diff_summable x (fun _ => false) 0
  unfold term
  simpa only [Nat.add_zero, term, Bool.false_eq_true, if_false, sub_zero] using h.of_norm

noncomputable def codeReal (x : Bits) : ℝ := ∑' n, term x n
noncomputable def code (x : Bits) : ℂ := codeReal x

lemma code_cont : Continuous code := by
  have ht (n : ℕ) : Continuous (fun x => term x n) :=
    (continuous_of_discreteTopology (f := fun b : Bool => if b then scale n else 0)).comp
      (continuous_apply n)
  have hb : Continuous codeReal := by
    apply continuous_tsum ht (show Summable scale by simpa using summable_shift 0)
    intro n x
    unfold term
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_pos (scale_pos n), (scale_pos n).le]
  exact Complex.continuous_ofReal.comp hb

lemma diff_eq_tail (x y : Bits) (n : ℕ) (hxy : ∀ k < n, x k = y k) :
    codeReal x - codeReal y = ∑' k, (term x (k+n) - term y (k+n)) := by
  unfold codeReal
  rw [← (term_summable x).tsum_sub (term_summable y)]
  have hs : Summable (fun k => term x k - term y k) := (term_summable x).sub (term_summable y)
  rw [← hs.sum_add_tsum_nat_add n]
  have hsum : (∑ i ∈ Finset.range n, (term x i - term y i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [term,hxy i (Finset.mem_range.mp hi)]
  rw [hsum, zero_add]

lemma tail_diff_bound (x y : Bits) (n : ℕ) :
    ‖∑' k, (term x (k+n) - term y (k+n))‖ ≤ (4/3)*scale n := by
  exact (norm_tsum_le_tsum_norm (term_diff_summable x y n)).trans
    ((Summable.tsum_le_tsum (fun k => term_diff_bound x y (k+n))
      (term_diff_summable x y n) (summable_shift n)).trans (sum_shift n))

lemma code_inj : Function.Injective code := by
  intro x y h
  by_contra hn
  have hex : ∃ n, x n ≠ y n := by
    by_contra! h
    exact hn (funext h)
  let n := Nat.find hex
  have hp (k : ℕ) (hk : k < n) : x k = y k := by
    by_contra hc
    exact (not_le_of_gt hk) (Nat.find_min' hex hc)
  have hn' : x n ≠ y n := Nat.find_spec hex
  have hz : codeReal x - codeReal y = 0 := by
    change (codeReal x : ℂ) = (codeReal y : ℂ) at h
    exact sub_eq_zero.mpr (Complex.ofReal_injective h)
  rw [diff_eq_tail x y n hp, (term_diff_summable x y n).of_norm.tsum_eq_zero_add] at hz
  simp only [zero_add, Nat.succ_add, ← Nat.add_succ] at hz
  let T := ∑' k, (term x (k + (n+1)) - term y (k + (n+1)))
  change term x n - term y n + T = 0 at hz
  have ht : ‖T‖ ≤ (4/3)*scale (n+1) := tail_diff_bound x y (n+1)
  have hb : ‖term x n - term y n‖ = scale n := by
    unfold term
    cases hx : x n <;> cases hy : y n <;>
      simp_all [Real.norm_eq_abs, abs_of_nonneg (scale_pos n).le, abs_neg]
  have he : term x n - term y n = -T := eq_neg_of_add_eq_zero_left hz
  rw [he,norm_neg] at hb
  linarith [scale_step n, scale_pos n]

noncomputable def fair : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

lemma fair_singleton (b : Bool) : fair {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [fair, Measure.dirac_apply']

noncomputable local instance : IsProbabilityMeasure fair := ⟨by
  simp [fair, ENNReal.inv_two_add_inv_two]⟩

noncomputable def coins : Measure Bits := Measure.infinitePi (fun _ : ℕ => fair)

lemma coins_prob : IsProbabilityMeasure coins := by unfold coins; infer_instance

def cylinder (x : Bits) (n : ℕ) : Set Bits :=
  (Finset.range n : Set ℕ).pi (fun i => {x i})

lemma cylinder_mass (x : Bits) (n : ℕ) :
    coins (cylinder x n) = ENNReal.ofReal ((1/2 : ℝ)^n) := by
  unfold coins cylinder
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2)]
  have h : ENNReal.ofReal (1/2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2:ℝ))]
    norm_num
  simp [fair_singleton,h]

lemma coins_atom (x : Bits) : coins {x} = 0 := by
  have h (n : ℕ) : coins {x} ≤ ENNReal.ofReal ((1/2 : ℝ)^n) := by
    rw [← cylinder_mass x n]
    apply measure_mono
    intro y hy
    have he : y = x := hy
    subst y
    simp [cylinder]
  have hl : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : Tendsto (fun n : ℕ => ENNReal.ofReal ((1/2 : ℝ)^n)) atTop (𝓝 0) := by
    change Tendsto (ENNReal.ofReal ∘ fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0)
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hl
  exact le_antisymm (ge_of_tendsto he (Eventually.of_forall h)) bot_le

noncomputable def μ : Measure ℂ := coins.map code

lemma μprob : IsProbabilityMeasure μ := by
  let : IsProbabilityMeasure coins := coins_prob
  exact Measure.isProbabilityMeasure_map code_cont.measurable.aemeasurable

lemma μatom (z : ℂ) : μ {z} = 0 := by
  rw [μ, Measure.map_apply code_cont.measurable (measurableSet_singleton _)]
  by_cases hz : z ∈ range code
  · obtain ⟨x,rfl⟩ := hz
    have he : code ⁻¹' {code x} = {x} := by
      ext y
      exact ⟨fun h => code_inj h,fun h => congrArg code h⟩
    rw [he, coins_atom]
  · have he : code ⁻¹' {z} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun x hx => hz ⟨x,hx⟩)
    rw [he, measure_empty]

lemma nearby (x y : Bits) (n : ℕ) (hy : y ∈ cylinder x n) :
    dist (code x) (code y) ≤ (4/3)*scale n := by
  have hp (k : ℕ) (hk : k < n) : x k = y k :=
    (show y k = x k from hy k (Finset.mem_range.mpr hk)).symm
  rw [dist_eq_norm]
  change ‖(codeReal x : ℂ) - (codeReal y : ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, diff_eq_tail x y n hp]
  exact tail_diff_bound x y n

lemma log_bound {d : ℝ} (n : ℕ) (hd : 0 < d) (h : d ≤ (4/3)*scale n) :
    (4 : ℝ)^n * Real.log 2 ≤ -Real.log d := by
  have hpow : (4/3)*scale n ≤ (1/2 : ℝ)^(4^n : ℕ) := by
    unfold scale
    rw [show (1/4 : ℝ) = (1/2)*(1/2) by norm_num, mul_pow, ← mul_assoc]
    have hle : (1/2 : ℝ)^(4^n : ℕ) ≤ 1/2 := by
      simpa using pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ))
        (by norm_num : (1/2:ℝ) ≤ 1) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero n (by decide : (4:ℕ) ≠ 0)))
    exact mul_le_of_le_one_left (by positivity) (by nlinarith [hle])
  have hl := Real.log_le_log hd (h.trans hpow)
  rw [Real.log_pow, show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, Real.log_inv, Nat.cast_pow] at hl
  norm_num at hl
  linarith

lemma potential_top (x : Bits) :
    (∫⁻ w, ENNReal.ofReal (-Real.log ‖code x - w‖) ∂μ) = ⊤ := by
  let z := code x
  let T := ∫⁻ w, ENNReal.ofReal (-Real.log ‖z - w‖) ∂μ
  change T = ⊤
  have hT (n : ℕ) : ENNReal.ofReal ((2 : ℝ)^n * Real.log 2) ≤ T := by
    let S := Metric.closedBall z ((4/3)*scale n) \ {z}
    have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.diff (measurableSet_singleton z)
    have hvol : ENNReal.ofReal ((1/2 : ℝ)^n) ≤ μ S := by
      dsimp only [S]
      rw [measure_sdiff_null (μatom z), μ,
        Measure.map_apply code_cont.measurable Metric.isClosed_closedBall.measurableSet,
        ← cylinder_mass x n]
      exact measure_mono (fun y hy => (dist_comm _ _).trans_le (nearby x y n hy))
    let C := ENNReal.ofReal ((4 : ℝ)^n * Real.log 2)
    have hb : (∫⁻ w, S.indicator (fun _ => C) w ∂μ) ≤ T := by
      apply lintegral_mono
      intro w
      by_cases hw : w ∈ S
      · rw [Set.indicator_of_mem hw]
        apply ENNReal.ofReal_le_ofReal
        apply log_bound n
        · exact norm_sub_pos_iff.mpr (Ne.symm hw.2)
        · have he : dist w z ≤ (4/3)*scale n := hw.1
          rwa [dist_comm,dist_eq_norm] at he
      · rw [Set.indicator_of_notMem hw]
        exact bot_le
    rw [lintegral_indicator_const hS] at hb
    calc
      _ = C * ENNReal.ofReal ((1/2 : ℝ)^n) := by
        dsimp only [C]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_right_comm, ← mul_pow]
        norm_num
      _ ≤ C * μ S := mul_le_mul' le_rfl hvol
      _ ≤ T := hb
  by_contra ht
  have he (n : ℕ) : (2 : ℝ)^n * Real.log 2 ≤ T.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal ht).mp (hT n)
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ)^n * Real.log 2) atTop atTop :=
    hpow.atTop_mul_const hlog
  have hsome := hlim.eventually (eventually_gt_atTop T.toReal)
  obtain ⟨n,hn⟩ := hsome.exists
  exact (not_lt_of_ge (he n)) hn

lemma example_measure : type_of% @OMA.S_mo_363061.main := by
  let : IsProbabilityMeasure μ := μprob
  have hK : IsCompact (range code) := isCompact_range code_cont
  have hnull : μ (range code)ᶜ = 0 := by
    rw [μ, Measure.map_apply code_cont.measurable hK.isClosed.measurableSet.compl,
      preimage_compl, preimage_range, compl_univ, measure_empty]
  refine ⟨μ,inferInstance,⟨range code,hK,hnull⟩,μatom,?_⟩
  have hmass : μ (range code) = 1 := by
    rw [μ, Measure.map_apply code_cont.measurable hK.isClosed.measurableSet, preimage_range]
    exact coins_prob.measure_univ
  have hincl : range code ⊆ {z : ℂ | ∫⁻ w, ENNReal.ofReal (-Real.log ‖z-w‖) ∂μ = ⊤} := by
    rintro _ ⟨x,rfl⟩
    exact potential_top x
  exact zero_lt_one.trans_le (hmass ▸ measure_mono hincl)

end OMA.X_mo_363061

theorem OMA.solution : type_of% @OMA.S_mo_363061.main := by
  exact OMA.X_mo_363061.example_measure
