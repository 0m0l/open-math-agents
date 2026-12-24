import OMAStatements.S_mo_419685

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace RadonKDE

open OMA.S_mo_419685

def cellIndicator {Ω ι : Type*} [DecidableEq ι] (cell : Ω → ι) (k : ι) (x : Ω) : ℝ :=
  if cell x = k then 1 else 0

noncomputable def frequencyError {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [Fintype ι] {n : ℕ} (μ : Measure Ω)
    (sample : Fin n → Ω) (cell : Ω → ι) : ℝ :=
  ∑ k, |empiricalMean sample (cellIndicator cell k) - ∫ x, cellIndicator cell k x ∂μ|

private theorem empirical_difference_le {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (sample : Fin n → Ω) (f g : Ω → ℝ) (ε : ℝ)
    (hfg : ∀ x, |f x - g x| ≤ ε) :
    |empiricalMean sample f - empiricalMean sample g| ≤ ε := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : 0 ≤ ((n : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
  simp only [empiricalMean, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg hp]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |f (sample i) - g (sample i)| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ε :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hfg (sample i))) hp
    _ = ε := by simp [hn']

theorem quantized_empirical_error {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [Fintype ι] {n : ℕ} (hn : 0 < n)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (sample : Fin n → Ω)
    (cell : Ω → ι) (center : ι → Ω)
    (hc : ∀ k, MeasurableSet {x | cell x = k})
    (f : Ω → ℝ) (hf : Integrable f μ) (ε M : ℝ)
    (hclose : ∀ x, |f x - f (center (cell x))| ≤ ε)
    (hbound : ∀ k, |f (center k)| ≤ M) :
    |empiricalMean sample f - ∫ x, f x ∂μ| ≤
      2 * ε + M * frequencyError μ sample cell := by
  let g (x : Ω) := f (center (cell x))
  have hdecomp (x : Ω) : g x = ∑ k, f (center k) * cellIndicator cell k x := by
    simp [g, cellIndicator, mul_ite]
  have hI (k : ι) : Integrable (cellIndicator cell k) μ := by
    have hm : Measurable (cellIndicator cell k) :=
      Measurable.ite (hc k) measurable_const measurable_const
    have hb : MemLp (cellIndicator cell k) 1 μ :=
      MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
        unfold cellIndicator
        split <;> simp)
    exact memLp_one_iff_integrable.mp hb
  have hInt (k : ι) : Integrable (fun x => f (center k) * cellIndicator cell k x) μ :=
    (hI k).const_mul _
  have hg : Integrable g μ := by
    rw [show g = (fun x => ∑ k, f (center k) * cellIndicator cell k x) from funext hdecomp]
    exact integrable_finsetSum _ (fun k _ => hInt k)
  have hgInt : (∫ x, g x ∂μ) = ∑ k, f (center k) * ∫ x, cellIndicator cell k x ∂μ := by
    simp_rw [hdecomp]
    rw [integral_finsetSum _ (fun k _ => hInt k)]
    simp_rw [integral_const_mul]
  have hgMean :
      empiricalMean sample g = ∑ k, f (center k) * empiricalMean sample (cellIndicator cell k) := by
    unfold empiricalMean
    simp_rw [hdecomp]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [← mul_sum]
    ring
  have hmiddle :
      |empiricalMean sample g - ∫ x, g x ∂μ| ≤ M * frequencyError μ sample cell := by
    rw [hgMean, hgInt, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold frequencyError
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound k) (abs_nonneg _)
  have hl : |empiricalMean sample f - empiricalMean sample g| ≤ ε :=
    empirical_difference_le hn sample f g ε hclose
  have hr : |(∫ x, g x ∂μ) - ∫ x, f x ∂μ| ≤ ε := by
    rw [abs_sub_comm, ← integral_sub hf hg]
    refine abs_integral_le_integral_abs.trans ?_
    have hh := integral_mono (hf.sub hg).abs (integrable_const ε) hclose
    simpa using hh
  calc
    _ ≤ |empiricalMean sample f - empiricalMean sample g| +
        |empiricalMean sample g - ∫ x, f x ∂μ| := abs_sub_le _ _ _
    _ ≤ |empiricalMean sample f - empiricalMean sample g| +
        (|empiricalMean sample g - ∫ x, g x ∂μ| +
          |(∫ x, g x ∂μ) - ∫ x, f x ∂μ|) :=
      add_le_add_right (abs_sub_le _ _ _) _
    _ ≤ _ := by linarith

/-- The mean absolute error is at most the standard deviation. -/
theorem mean_absolute_deviation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    (∫ x, |f x - ∫ y, f y ∂μ| ∂μ) ≤ Real.sqrt (variance f μ) := by
  let m := ∫ y, f y ∂μ
  let g (x : Ω) := |f x - m|
  have hg : MemLp g 2 μ := by
    let h : Ω → ℝ := fun x => f x - m
    have hconst : MemLp (fun _ : Ω => m) 2 μ := memLp_const m
    have hh : MemLp h 2 μ := hf.sub hconst
    simpa only [h, g, Real.norm_eq_abs] using hh.norm
  have hne : (∫ ω, 0 ∂μ) ≤ ∫ x, g x ∂μ :=
    integral_mono (integrable_const 0) (hg.integrable (by norm_num)) (fun x => abs_nonneg _)
  have hw : (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, (g x) ^ 2 ∂μ := by
    have h := variance_nonneg g μ
    rw [variance_eq_sub hg] at h
    change 0 ≤ (∫ x, (g x) ^ 2 ∂μ) - (∫ x, g x ∂μ) ^ 2 at h
    linarith
  have hvar : (∫ x, (g x) ^ 2 ∂μ) = variance f μ := by
    rw [variance_eq_integral hf.aemeasurable]
    simp only [g, m, sq_abs]
  rw [hvar] at hw
  exact (Real.le_sqrt (by simpa using hne) (variance_nonneg f μ)).2 hw

end RadonKDE

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace RadonKDE

open OMA.S_mo_419685

theorem expected_cell_error {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [DecidableEq ι] {n : ℕ} (hn : 0 < n)
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E)
    (X : Fin n → Ω → E) (hX : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X P) (hLaw : ∀ i, P.map (X i) = μ)
    (cell : E → ι) (k : ι) (hc : MeasurableSet {x | cell x = k}) :
    (∫ ω, |empiricalMean (fun i => X i ω) (cellIndicator cell k) -
      ∫ x, cellIndicator cell k x ∂μ| ∂P) ≤
        Real.sqrt ((∫ x, cellIndicator cell k x ∂μ) / (n : ℝ)) := by
  let a (x : E) := cellIndicator cell k x
  let f (i : Fin n) (ω : Ω) := a (X i ω)
  let p : ℝ := ∫ x, a x ∂μ
  let m (ω : Ω) := empiricalMean (fun i => X i ω) a
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : Measurable a := Measurable.ite hc measurable_const measurable_const
  have hfa (i : Fin n) : Measurable (f i) := ha.comp (hX i)
  have hLp (i : Fin n) : MemLp (f i) 2 P := by
    apply MemLp.of_bound (hfa i).aestronglyMeasurable 1
    filter_upwards [] with ω
    dsimp [f, a, cellIndicator]
    split <;> simp
  have hMean (i : Fin n) : (∫ ω, f i ω ∂P) = p := by
    have h := integral_map (μ := P) (hX i).aemeasurable
      (ha.aestronglyMeasurable (μ := Measure.map (X i) P))
    rw [hLaw i] at h
    exact h.symm
  have hVar (i : Fin n) : variance (f i) P ≤ p := by
    rw [variance_eq_sub (hLp i), hMean]
    have hs : (f i) ^ (2 : ℕ) = f i := by
      funext ω
      change f i ω ^ 2 = f i ω
      dsimp [f, a, cellIndicator]
      split <;> norm_num
    rw [hs, hMean]
    exact sub_le_self _ (sq_nonneg _)
  have hpair : Set.Pairwise (↑(univ : Finset (Fin n)))
      (fun i j => IndepFun (f i) (f j) P) := by
    intro i _ j _ hij
    exact (hIndep.indepFun hij).comp ha ha
  have hmEq : m = (fun ω => (n : ℝ)⁻¹ * (∑ i, f i) ω) := by
    funext ω
    simp [m, f, empiricalMean, Finset.sum_apply]
  have hmLp : MemLp m 2 P := by
    have hs : MemLp (fun ω => ∑ i, f i ω) 2 P :=
      memLp_finsetSum _ (fun i _ => hLp i)
    exact hs.const_mul _
  have hmMean : (∫ ω, m ω ∂P) = p := by
    change (∫ ω, (n : ℝ)⁻¹ * (∑ i, f i ω) ∂P) = _
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hLp i).integrable (by norm_num))]
    simp_rw [hMean]
    simp [hnR.ne']
  have hmVar : variance m P ≤ p / (n : ℝ) := by
    rw [hmEq, variance_const_mul,
      IndepFun.variance_sum (X := f) (s := univ) (fun i _ => hLp i) hpair]
    calc
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ _i : Fin n, p :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hVar i) (sq_nonneg _)
      _ = _ := by simp; field_simp
  have h := mean_absolute_deviation P m hmLp
  rw [hmMean] at h
  exact h.trans (Real.sqrt_le_sqrt hmVar)

theorem expected_frequency_error {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [DecidableEq ι] [Fintype ι] {n : ℕ} (hn : 0 < n)
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → E) (hX : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X P) (hLaw : ∀ i, P.map (X i) = μ)
    (cell : E → ι) (hc : ∀ k, MeasurableSet {x | cell x = k}) :
    Integrable (fun ω => frequencyError μ (fun i => X i ω) cell) P ∧
      (∫ ω, frequencyError μ (fun i => X i ω) cell ∂P) ≤
        Real.sqrt ((Fintype.card ι : ℝ) / (n : ℝ)) := by
  let a (k : ι) (x : E) := cellIndicator cell k x
  let p (k : ι) := ∫ x, a k x ∂μ
  let e (k : ι) (ω : Ω) := |empiricalMean (fun i => X i ω) (a k) - p k|
  have hp (k : ι) : 0 ≤ p k := by
    apply integral_nonneg
    intro x
    dsimp [a, cellIndicator]
    split <;> norm_num
  have hμa (k : ι) : MemLp (a k) 1 μ := by
    have ha : Measurable (a k) := Measurable.ite (hc k) measurable_const measurable_const
    apply MemLp.of_bound ha.aestronglyMeasurable 1
    filter_upwards [] with x
    dsimp [a, cellIndicator]
    split <;> simp
  have htotal : (∑ k, p k) = 1 := by
    unfold p
    rw [← integral_finsetSum _ (fun k _ => memLp_one_iff_integrable.mp (hμa k))]
    simp [a, cellIndicator]
  have heInt (k : ι) : Integrable (e k) P := by
    have ha : Measurable (a k) := Measurable.ite (hc k) measurable_const measurable_const
    have hLp (i : Fin n) : MemLp (fun ω => a k (X i ω)) 1 P := by
      apply MemLp.of_bound (ha.comp (hX i)).aestronglyMeasurable 1
      filter_upwards [] with ω
      dsimp [a, cellIndicator]
      split <;> simp
    have hm : Integrable (fun ω => empiricalMean (fun i => X i ω) (a k)) P :=
      (integrable_finsetSum _ fun i _ => memLp_one_iff_integrable.mp (hLp i)).const_mul _
    exact (hm.sub (integrable_const (p k))).abs
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · exact integrable_finsetSum _ (fun k _ => heInt k)
  · change (∫ ω, ∑ k, e k ω ∂P) ≤ _
    rw [integral_finsetSum _ (fun k _ => heInt k)]
    refine le_trans (sum_le_sum fun k _ =>
      expected_cell_error hn P μ X hX hIndep hLaw cell k (hc k)) ?_
    change (∑ k, Real.sqrt (p k / (n : ℝ))) ≤ _
    apply (Real.le_sqrt (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)).2
    calc
      _ ≤ (∑ _k : ι, (1 : ℝ)) * ∑ k, p k / (n : ℝ) :=
        sum_sq_le_sum_mul_sum_of_sq_le_mul univ
          (fun _ _ => zero_le_one) (fun k _ => div_nonneg (hp k) hnR.le)
          (fun k _ => by rw [Real.sq_sqrt (div_nonneg (hp k) hnR.le), one_mul])
      _ = _ := by rw [← sum_div, htotal]; simp [div_eq_mul_inv]

end RadonKDE

open MeasureTheory ProbabilityTheory

namespace RadonKDE

open OMA.S_mo_419685

/-- Bound the bias after convolving the projected density and its first moment. -/
theorem smoothed_projection_bias {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hLp : MemLp (fun z : ℝ => z) 2 μ) (hmean : (∫ z : ℝ, z ∂μ) = 0)
    (F D : ℝ → ℝ) (b c LF MD : ℝ) (hc : |c| ≤ 1) (hMD : 0 ≤ MD)
    (hF : ∀ z, |F (b - z) - F b| ≤ LF * |z|)
    (hD : ∀ z, |D (b - z)| ≤ MD)
    (hFi : Integrable (fun z => F (b - z)) μ)
    (hDi : Integrable (fun z => c * z * D (b - z)) μ) :
    |(∫ z, F (b - z) + c * z * D (b - z) ∂μ) - F b| ≤
      (LF + MD) * Real.sqrt (variance (fun z : ℝ => z) μ) := by
  have hLip : 0 ≤ LF := by
    have h := hF 1
    rw [abs_one, mul_one] at h
    exact (abs_nonneg _).trans h
  let Fdiff (z : ℝ) := F (b - z) - F b
  let Ddiff (z : ℝ) := c * z * D (b - z)
  have hFi' : Integrable Fdiff μ := hFi.sub (integrable_const (F b))
  have ha (z : ℝ) : |Fdiff z + Ddiff z| ≤ (LF + MD) * |z| := by
    have hd : |Ddiff z| ≤ MD * |z| := by
      dsimp [Ddiff]
      simp only [abs_mul]
      calc
        _ ≤ |z| * |D (b - z)| :=
          mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) hc))
            (abs_nonneg _)
        _ ≤ _ := by
          rw [mul_comm MD]
          exact mul_le_mul_of_nonneg_left (hD z) (abs_nonneg _)
    exact (abs_add_le _ _).trans (by
      rw [add_mul]
      exact add_le_add (hF z) hd)
  have hid :
      (∫ z, F (b - z) + c * z * D (b - z) ∂μ) - F b =
        ∫ z, Fdiff z + Ddiff z ∂μ := by
    rw [integral_add hFi hDi, integral_add hFi' hDi]
    unfold Fdiff
    rw [integral_sub hFi (integrable_const (F b))]
    simp
    ring
  have habs : Integrable (fun z : ℝ => |z|) μ :=
    (hLp.integrable (by norm_num)).abs
  have hscale : Integrable (fun z : ℝ => (LF + MD) * |z|) μ :=
    habs.const_mul _
  have hmoment := mean_absolute_deviation μ (fun z : ℝ => z) hLp
  rw [hmean] at hmoment
  have hmoment' : (∫ z : ℝ, |z| ∂μ) ≤ Real.sqrt (variance (fun z : ℝ => z) μ) := by
    simpa only [sub_zero] using hmoment
  rw [hid]
  calc
    _ ≤ ∫ z, |Fdiff z + Ddiff z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, (LF + MD) * |z| ∂μ := integral_mono (hFi'.add hDi).abs hscale ha
    _ = (LF + MD) * ∫ z : ℝ, |z| ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmoment' (add_nonneg hLip hMD)

end RadonKDE

namespace RadonKDE

open OMA.S_mo_419685

theorem gaussianShape_nonneg (x : ℝ) : 0 ≤ gaussianShape x := (Real.exp_pos _).le

theorem gaussianShape_le_one (x : ℝ) : gaussianShape x ≤ 1 := by
  unfold gaussianShape
  exact Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity))

private theorem abs_le_exp_sq (x : ℝ) : |x| ≤ Real.exp (x ^ 2 / 2) := by
  have h := sq_nonneg (|x| - 1)
  rw [sub_sq, sq_abs] at h
  exact le_trans (by linarith : |x| ≤ 1 + x ^ 2 / 2) (by
    simpa only [add_comm] using Real.add_one_le_exp (x ^ 2 / 2))

theorem abs_gaussianFirstShape_le_one (x : ℝ) : |gaussianFirstShape x| ≤ 1 := by
  unfold gaussianFirstShape gaussianShape
  rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).2 (by simpa using abs_le_exp_sq x)

private theorem sq_mul_gaussianShape_le_two (x : ℝ) : x ^ 2 * gaussianShape x ≤ 2 := by
  unfold gaussianShape
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  linarith [Real.add_one_le_exp (x ^ 2 / 2)]

private theorem hasDerivAt_gaussianShape (x : ℝ) :
    HasDerivAt gaussianShape (-x * gaussianShape x) x := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hexp : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
    have h := (hsq.div_const 2).neg
    change HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-(2 * x / 2)) x at h
    have he : -(2 * x / 2) = -x := by ring
    rwa [he] at h
  unfold gaussianShape
  simpa only [mul_comm] using hexp.exp

private theorem hasDerivAt_gaussianFirstShape (x : ℝ) :
    HasDerivAt gaussianFirstShape ((1 - x ^ 2) * gaussianShape x) x := by
  have h : HasDerivAt gaussianFirstShape
      (1 * gaussianShape x + x * (-x * gaussianShape x)) x :=
    (hasDerivAt_id x).mul (hasDerivAt_gaussianShape x)
  have he : 1 * gaussianShape x + x * (-x * gaussianShape x) =
      (1 - x ^ 2) * gaussianShape x := by ring
  rwa [he] at h

theorem gaussianShape_lipschitz : LipschitzWith 1 gaussianShape := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_gaussianShape x).differentiableAt)
  intro x
  change ‖deriv gaussianShape x‖ ≤ (1 : ℝ)
  rw [(hasDerivAt_gaussianShape x).deriv, Real.norm_eq_abs, neg_mul, abs_neg]
  exact abs_gaussianFirstShape_le_one x

theorem gaussianFirstShape_lipschitz : LipschitzWith 3 gaussianFirstShape := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun x => (hasDerivAt_gaussianFirstShape x).differentiableAt)
  intro x
  change ‖deriv gaussianFirstShape x‖ ≤ (3 : ℝ)
  rw [(hasDerivAt_gaussianFirstShape x).deriv, Real.norm_eq_abs, sub_mul, one_mul]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_of_nonneg (gaussianShape_nonneg x),
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianShape_nonneg x))]
  linarith [gaussianShape_le_one x, sq_mul_gaussianShape_le_two x]

end RadonKDE

open scoped InnerProductSpace

namespace RadonKDE

open OMA.S_mo_419685

private theorem gaussianNormalization_nonneg : 0 ≤ gaussianNormalization := by
  unfold gaussianNormalization
  positivity

private theorem gaussianNormalization_le_one : gaussianNormalization ≤ 1 := by
  unfold gaussianNormalization
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.one_le_pi_div_two]
  have hs : 1 ≤ Real.sqrt (2 * Real.pi) := by simpa using Real.sqrt_le_sqrt hp
  exact (inv_le_one₀ (by linarith : 0 < Real.sqrt (2 * Real.pi))).2 hs

theorem abs_projectedKernel_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ R : ℝ) (hσ : 0 < σ) (w u x : E) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hx : ‖x‖ ≤ R) (b : ℝ) : |projectedKernel σ w u b x| ≤ R / σ + 1 := by
  let z := (b - ⟪x, w⟫_ℝ) / σ
  have hu1 (v : E) : |⟪v, u⟫_ℝ| ≤ ‖v‖ :=
    (abs_real_inner_le_norm v u).trans (by simpa using mul_le_mul_of_nonneg_left hu (norm_nonneg v))
  have hxu : |⟪x, u⟫_ℝ| ≤ R := (hu1 x).trans hx
  have hwu : |⟪w, u⟫_ℝ| ≤ 1 := (hu1 w).trans hw
  have hshape : |gaussianShape z| ≤ 1 := by
    rw [abs_of_nonneg (gaussianShape_nonneg z)]
    exact gaussianShape_le_one z
  have hl : |⟪x, u⟫_ℝ * gaussianShape z / σ| ≤ R / σ := by
    rw [abs_div, abs_of_pos hσ, abs_mul]
    exact div_le_div_of_nonneg_right
      (by simpa using mul_le_mul hxu hshape (abs_nonneg _) (le_trans (norm_nonneg x) hx)) hσ.le
  have hr : |⟪w, u⟫_ℝ * gaussianFirstShape z| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ hwu (abs_nonneg _) (abs_gaussianFirstShape_le_one z)
  change |gaussianNormalization *
    (⟪x, u⟫_ℝ * gaussianShape z / σ + ⟪w, u⟫_ℝ * gaussianFirstShape z)| ≤ _
  rw [abs_mul, abs_of_nonneg gaussianNormalization_nonneg]
  refine (mul_le_of_le_one_left (abs_nonneg _) gaussianNormalization_le_one).trans ?_
  exact (abs_add_le _ _).trans (add_le_add hl hr)

theorem projectedKernel_difference_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ R : ℝ) (hσ : 0 < σ) (w u x y : E) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hy : ‖y‖ ≤ R) (b : ℝ) :
    |projectedKernel σ w u b x - projectedKernel σ w u b y| ≤
      (4 / σ + R / σ ^ 2) * ‖x - y‖ := by
  let a := (b - ⟪x, w⟫_ℝ) / σ
  let c := (b - ⟪y, w⟫_ℝ) / σ
  have hsub (v : E) (hv : ‖v‖ ≤ 1) : |⟪x, v⟫_ℝ - ⟪y, v⟫_ℝ| ≤ ‖x - y‖ := by
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ v).trans (by
      simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg (x - y)))
  have hzi : |a - c| ≤ ‖x - y‖ / σ := by
    dsimp [a, c]
    rw [← sub_div]
    have he : b - ⟪x, w⟫_ℝ - (b - ⟪y, w⟫_ℝ) = -(⟪x, w⟫_ℝ - ⟪y, w⟫_ℝ) := by ring
    rw [he, abs_div, abs_neg, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (hsub w hw) hσ.le
  have hz₀ : |gaussianShape a - gaussianShape c| ≤ ‖x - y‖ / σ := by
    refine le_trans ?_ hzi
    simpa [Real.dist_eq] using gaussianShape_lipschitz.dist_le_mul a c
  have hz₁ : |gaussianFirstShape a - gaussianFirstShape c| ≤ 3 * (‖x - y‖ / σ) := by
    apply le_trans
    · simpa [Real.dist_eq] using gaussianFirstShape_lipschitz.dist_le_mul a c
    · gcongr
  have hyu : |⟪y, u⟫_ℝ| ≤ R :=
    (abs_real_inner_le_norm y u).trans <| le_trans
      (by simpa using mul_le_mul_of_nonneg_left hu (norm_nonneg y)) hy
  have hwu : |⟪w, u⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm w u).trans (mul_le_one₀ hw (norm_nonneg _) hu)
  let v₀ := (⟪x, u⟫_ℝ - ⟪y, u⟫_ℝ) * gaussianShape a / σ
  let v₁ := ⟪y, u⟫_ℝ * (gaussianShape a - gaussianShape c) / σ
  let v₂ := ⟪w, u⟫_ℝ * (gaussianFirstShape a - gaussianFirstShape c)
  have hv₀ : |v₀| ≤ ‖x - y‖ / σ := by
    dsimp [v₀]
    rw [abs_div, abs_of_pos hσ, abs_mul, abs_of_nonneg (gaussianShape_nonneg a)]
    apply div_le_div_of_nonneg_right _ hσ.le
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (gaussianShape_le_one a)) (hsub u hu)
  have hv₁ : |v₁| ≤ R * (‖x - y‖ / σ) / σ := by
    dsimp [v₁]
    rw [abs_div, abs_of_pos hσ, abs_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hyu hz₀ (abs_nonneg _) (le_trans (norm_nonneg y) hy)) hσ.le
  have hv₂ : |v₂| ≤ 3 * (‖x - y‖ / σ) := by
    dsimp [v₂]
    rw [abs_mul]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hwu) hz₁
  have heq : projectedKernel σ w u b x - projectedKernel σ w u b y =
      gaussianNormalization * (v₀ + v₁ + v₂) := by
    change gaussianNormalization * (⟪x, u⟫_ℝ * gaussianShape a / σ + _) -
      gaussianNormalization * (⟪y, u⟫_ℝ * gaussianShape c / σ + _) = _
    dsimp only [v₀, v₁, v₂]
    ring
  rw [heq, abs_mul, abs_of_nonneg gaussianNormalization_nonneg]
  calc
    _ ≤ |v₀ + v₁ + v₂| := mul_le_of_le_one_left (abs_nonneg _) gaussianNormalization_le_one
    _ ≤ |v₀| + |v₁| + |v₂| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ ‖x - y‖ / σ + R * (‖x - y‖ / σ) / σ + 3 * (‖x - y‖ / σ) :=
      add_le_add (add_le_add hv₀ hv₁) hv₂
    _ = _ := by simp [div_eq_mul_inv, pow_two, mul_inv_rev]; ring

end RadonKDE

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal

namespace RadonKDE

open OMA.S_mo_419685

noncomputable def bandwidthVariance (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

theorem bandwidthVariance_ne_zero {σ : ℝ} (hσ : 0 < σ) : bandwidthVariance σ ≠ 0 := by
  intro h
  have h' := congrArg NNReal.toReal h
  change σ ^ 2 = 0 at h'
  exact (pow_ne_zero _ hσ.ne') h'

theorem gaussianPDFReal_bandwidth {σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    gaussianPDFReal 0 (bandwidthVariance σ) z =
      gaussianNormalization * gaussianShape (z / σ) / σ := by
  unfold gaussianPDFReal gaussianNormalization gaussianShape
  change (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(z - 0) ^ 2 / (2 * σ ^ 2)) = _
  rw [sub_zero, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
    Real.sqrt_sq hσ.le, mul_inv_rev]
  have he : -(z ^ 2) / (2 * σ ^ 2) = -((z / σ) ^ 2 / 2) := by
    field_simp
  rw [he]
  ring

theorem projectedKernel_eq_pdf {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : ℝ} (hσ : 0 < σ) (w u : E) (b : ℝ) (x : E) :
    projectedKernel σ w u b x =
      (⟪x, u⟫_ℝ + ⟪w, u⟫_ℝ * (b - ⟪x, w⟫_ℝ)) *
        gaussianPDFReal 0 (bandwidthVariance σ) (b - ⟪x, w⟫_ℝ) := by
  rw [gaussianPDFReal_bandwidth hσ]
  unfold projectedKernel gaussianFirstShape
  simp only [div_eq_mul_inv]
  ring

private theorem integral_reflect (f : ℝ → ℝ) (b : ℝ) :
    (∫ t, f (b - t)) = ∫ t, f t := by
  simpa only [sub_eq_add_neg] using
    (integral_neg_eq_self (μ := (volume : Measure ℝ)) (f := fun t => f (b + t))).trans
      (integral_add_left_eq_self (μ := (volume : Measure ℝ)) (f := f) b)

theorem projectedKernel_integral {T E : Type*} [MeasurableSpace T] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure T) [IsProbabilityMeasure μ] (V : T → E) (hV : Measurable V)
    (R : ℝ) (hR : 0 ≤ R) (hVR : ∀ x, ‖V x‖ ≤ R)
    {σ : ℝ} (hσ : 0 < σ) (w u : E) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (b : ℝ) (D F : ℝ → ℝ) (hFD : ProjectionDensities μ V w u D F)
    (hF : Integrable (fun z => F (b - z)) (gaussianReal 0 (bandwidthVariance σ)))
    (hD : Integrable (fun z => ⟪w, u⟫_ℝ * z * D (b - z))
      (gaussianReal 0 (bandwidthVariance σ))) :
    (∫ x, projectedKernel σ w u b (V x) ∂μ) =
      ∫ z, F (b - z) + ⟪w, u⟫_ℝ * z * D (b - z) ∂gaussianReal 0 (bandwidthVariance σ) := by
  let pdf := gaussianPDFReal 0 (bandwidthVariance σ)
  let c := ⟪w, u⟫_ℝ
  let g (t : ℝ) := pdf (b - t)
  let j (t : ℝ) := c * (b - t) * g t
  have hg : Measurable g := (measurable_gaussianPDFReal _ _).comp (by fun_prop)
  have hj : Measurable j := by
    exact (measurable_const.mul (measurable_const.sub measurable_id)).mul hg
  have hc : |c| ≤ 1 :=
    (abs_real_inner_le_norm w u).trans (mul_le_one₀ hw (norm_nonneg _) hu)
  have hgb (t : ℝ) : |g t| ≤ 1 / σ := by
    change |pdf (b - t)| ≤ _
    rw [show pdf (b - t) = _ from gaussianPDFReal_bandwidth hσ _, abs_div, abs_of_pos hσ,
      abs_mul, abs_of_nonneg gaussianNormalization_nonneg, abs_of_nonneg (gaussianShape_nonneg _)]
    exact div_le_div_of_nonneg_right
      (mul_le_one₀ gaussianNormalization_le_one (gaussianShape_nonneg _) (gaussianShape_le_one _)) hσ.le
  have hjb (t : ℝ) : |j t| ≤ 1 := by
    have h : j t = c * (gaussianNormalization * gaussianFirstShape ((b - t) / σ)) := by
      dsimp only [j, g, pdf]
      rw [gaussianPDFReal_bandwidth hσ]
      unfold gaussianFirstShape
      ring
    rw [h, abs_mul, abs_mul, abs_of_nonneg gaussianNormalization_nonneg]
    exact mul_le_one₀ hc (mul_nonneg gaussianNormalization_nonneg (abs_nonneg _))
      (mul_le_one₀ gaussianNormalization_le_one (abs_nonneg _) (abs_gaussianFirstShape_le_one _))
  have hmproj : Measurable (fun x => ⟪V x, w⟫_ℝ) := by fun_prop
  have hmweight : Measurable (fun x => ⟪V x, u⟫_ℝ) := by fun_prop
  have hi1 : Integrable (fun x => ⟪V x, u⟫_ℝ * g ⟪V x, w⟫_ℝ) μ := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (hmweight.mul (hg.comp hmproj)).aestronglyMeasurable (R * (1 / σ))
    apply ae_of_all
    intro x
    change ‖⟪V x, u⟫_ℝ * g ⟪V x, w⟫_ℝ‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((abs_real_inner_le_norm _ _).trans (by
      simpa using (mul_le_mul (hVR x) hu (norm_nonneg u) hR))) (hgb _) (abs_nonneg _) hR
  have hi2 : Integrable (fun x => j ⟪V x, w⟫_ℝ) μ := by
    apply memLp_one_iff_integrable.mp
    exact MemLp.of_bound (hj.comp hmproj).aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hjb ⟪V x, w⟫_ℝ)
  calc
    _ = ∫ x, ⟪V x, u⟫_ℝ * g ⟪V x, w⟫_ℝ + j ⟪V x, w⟫_ℝ ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change projectedKernel σ w u b (V x) = _
      rw [projectedKernel_eq_pdf hσ]
      dsimp only [j, g, c, pdf]
      ring
    _ = (∫ t, g t * F t) + ∫ t, j t * D t := by
      rw [integral_add hi1 hi2, hFD.2 g hg ⟨_, hgb⟩, hFD.1 j hj ⟨_, hjb⟩]
    _ = (∫ z, F (b - z) ∂gaussianReal 0 (bandwidthVariance σ)) +
          ∫ z, c * z * D (b - z) ∂gaussianReal 0 (bandwidthVariance σ) := by
      rw [integral_gaussianReal_eq_integral_smul (bandwidthVariance_ne_zero hσ),
        integral_gaussianReal_eq_integral_smul (bandwidthVariance_ne_zero hσ)]
      congr 1
      · symm
        calc
          _ = ∫ z, g (b - z) * F (b - z) := by
            apply integral_congr_ae
            exact ae_of_all _ fun z => by simp only [g, sub_sub_cancel, pdf, smul_eq_mul]
          _ = _ := integral_reflect (fun t => g t * F t) b
      · symm
        calc
          _ = ∫ z, j (b - z) * D (b - z) := by
            apply integral_congr_ae
            exact ae_of_all _ fun z => by
              simp only [j, g, sub_sub_cancel, smul_eq_mul, pdf]
              ring
          _ = _ := integral_reflect (fun t => j t * D t) b
    _ = _ := (integral_add hF hD).symm

end RadonKDE

open MeasureTheory
open scoped BigOperators

namespace RadonKDE

open OMA.S_mo_419685

theorem ball_quantization (d q : ℕ) (R : ℝ) (hq : 0 < q) (hR : 0 < R) :
    ∃ (cell : Ball d R → (Fin d → Fin q)) (center : (Fin d → Fin q) → Ball d R),
      (∀ k, MeasurableSet {x | cell x = k}) ∧
      ∀ x, ‖x.val - (center (cell x)).val‖ ≤ Real.sqrt d * (4 * R / (q : ℝ)) := by
  classical
  let a : ℝ := (q : ℝ) / (4 * R)
  have ha : 0 < a := by dsimp [a]; positivity
  have hi (x : Ball d R) (i : Fin d) : |x.val i| ≤ R := by
    exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x.val i :
      |x.val i| ≤ ‖x.val‖).trans x.property
  let v (x : Ball d R) (i : Fin d) := a * (x.val i + R)
  have hv0 (x : Ball d R) (i : Fin d) : 0 ≤ v x i := by
    have h := (abs_le.mp (hi x i)).1
    exact mul_nonneg ha.le (by linarith)
  have hvq (x : Ball d R) (i : Fin d) : v x i < (q : ℝ) := by
    have h := (abs_le.mp (hi x i)).2
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
    have h4 : 0 < 4 * R := by positivity
    dsimp [v, a]
    rw [div_mul_eq_mul_div, div_lt_iff₀ h4]
    exact mul_lt_mul_of_pos_left (by linarith) hqR
  let cell (x : Ball d R) (i : Fin d) : Fin q :=
    ⟨⌊v x i⌋₊, (Nat.floor_lt (hv0 x i)).2 (hvq x i)⟩
  let origin : Ball d R := ⟨0, by simpa using hR.le⟩
  let center (k : Fin d → Fin q) : Ball d R :=
    if h : ∃ x, cell x = k then h.choose else origin
  refine ⟨cell, center, ?_, ?_⟩
  · intro k
    have he : {x | cell x = k} = ⋂ i : Fin d, {x | ⌊v x i⌋₊ = (k i).val} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i => congrArg (fun z => (z i).val) h,
        fun h => funext (fun i => Fin.ext (h i))⟩
    rw [he]
    apply MeasurableSet.iInter
    intro i
    have hm : Measurable (fun x => v x i) := by
      dsimp only [v]
      fun_prop
    exact (hm.nat_floor) (measurableSet_singleton (k i).val)
  · intro x
    let y := center (cell x)
    have hy : cell y = cell x := by
      simp only [y, center, dif_pos (show ∃ y, cell y = cell x from ⟨x, rfl⟩)]
      exact Exists.choose_spec (show ∃ y, cell y = cell x from ⟨x, rfl⟩)
    have hxy (i : Fin d) : |(x.val - y.val) i| ≤ 4 * R / (q : ℝ) := by
      have h := congrArg (fun z => (z i).val) hy
      change ⌊v y i⌋₊ = ⌊v x i⌋₊ at h
      have hlo1 := Nat.floor_le (hv0 x i)
      have hlo2 := Nat.floor_le (hv0 y i)
      have hhi1 := Nat.lt_floor_add_one (v x i)
      have hhi2 := Nat.lt_floor_add_one (v y i)
      rw [h] at hlo2 hhi2
      have hd : |v x i - v y i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hs : v x i - v y i = a * (x.val i - y.val i) := by dsimp [v]; ring
      rw [hs, abs_mul, abs_of_pos ha] at hd
      change |x.val i - y.val i| ≤ _
      have hi' : |x.val i - y.val i| ≤ 1 / a :=
        (le_div_iff₀ ha).2 (by rwa [mul_comm])
      simpa [a, div_eq_mul_inv, mul_inv_rev] using hi'
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs]
    calc
      _ ≤ Real.sqrt (∑ _i : Fin d, (4 * R / (q : ℝ)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hxy i) 2
      _ = _ := by
        simp [Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg d),
          Real.sqrt_sq (by positivity : 0 ≤ 4 * R / (q : ℝ))]

end RadonKDE

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal

namespace RadonKDE

open OMA.S_mo_419685

/-- The kernel represents the first-moment projection of a scaled and translated standard
Gaussian. The residual orthogonal projection is independent and has mean zero. -/
theorem gaussian_projection_pairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {σ : ℝ} (hσ : 0 < σ)
    (w u x : E) (hw : ‖w‖ = 1) (g : ℝ → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ t, |g t| ≤ M) :
    (∫ z, ⟪x + σ • z, u⟫_ℝ * g ⟪x + σ • z, w⟫_ℝ ∂stdGaussian E) =
      ∫ t, projectedKernel σ w u t x * g t := by
  let μ := stdGaussian E
  let b := ⟪x, w⟫_ℝ
  let k := ⟪x, u⟫_ℝ
  let c := ⟪w, u⟫_ℝ
  let A : E →L[ℝ] ℝ := innerSL ℝ w
  let B : E →L[ℝ] ℝ := innerSL ℝ (u - c • w)
  have hA (z : E) : A z = ⟪z, w⟫_ℝ := real_inner_comm _ _
  have hB (z : E) : B z = ⟪z, u⟫_ℝ - c * A z := by
    change ⟪u - c • w, z⟫_ℝ = _
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm u z]
    rfl
  have hAB : IndepFun A B μ := by
    apply HasGaussianLaw.indepFun_of_covariance_eq_zero
    · exact (IsGaussian.hasGaussianLaw_id (μ := μ)).map (A.prod B)
    · change cov[fun z => ⟪w, z⟫_ℝ, fun z => ⟪u - c • w, z⟫_ℝ; stdGaussian E] = 0
      rw [← covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := stdGaussian E)) w
        (u - c • w), covarianceBilin_stdGaussian]
      change ⟪w, u - c • w⟫_ℝ = 0
      simp [inner_sub_right, real_inner_smul_right, hw, c]
  have hμA : μ.map A = gaussianReal 0 1 := by
    change (stdGaussian E).map A = _
    rw [IsGaussian.map_eq_gaussianReal A, integral_strongDual_stdGaussian A,
      variance_dual_stdGaussian A]
    rw [show ‖A‖ = 1 from (innerSL_apply_norm ℝ w).trans hw]
    norm_num
  have hμAs : μ.map (fun z => σ * A z) = gaussianReal 0 (bandwidthVariance σ) := by
    change μ.map ((fun s : ℝ => σ * s) ∘ A) = _
    rw [← Measure.map_map (by fun_prop : Measurable (fun s : ℝ => σ * s)) A.continuous.measurable,
      hμA, gaussianReal_map_const_mul]
    rw [mul_zero, mul_one]
    rfl
  let f (z : E) := g (b + σ * A z)
  have hf : Measurable f := by
    exact hg.comp (by fun_prop)
  have hfB : (∫ z, σ * B z * f z ∂μ) = 0 := by
    have h := hAB.symm.comp (φ := fun z : ℝ => σ * z) (ψ := fun s : ℝ => g (b + σ * s))
      (by fun_prop) (hg.comp (by fun_prop))
    have hm : AEStronglyMeasurable (fun z => σ * B z) μ := by fun_prop
    have he := h.integral_fun_mul_eq_mul_integral hm hf.aestronglyMeasurable
    change (∫ z, σ * B z * f z ∂μ) = (∫ z, σ * B z ∂μ) * ∫ z, f z ∂μ at he
    rw [he, integral_const_mul, show (∫ z, B z ∂μ) = 0 from integral_strongDual_stdGaussian B,
      mul_zero, zero_mul]
  have hI (L : E →L[ℝ] ℝ) : Integrable (fun z => L z) μ :=
    IsGaussian.integrable_dual μ L
  have hIB : Integrable (fun z => σ * B z * f z) μ := by
    apply ((hI B).const_mul σ).mul_bdd hf.aestronglyMeasurable
    exact ae_of_all _ (fun z => by simpa [Real.norm_eq_abs, f] using hb (b + σ * A z))
  have hIA : Integrable (fun z => (k + c * (σ * A z)) * f z) μ := by
    apply ((integrable_const k).add (((hI A).const_mul σ).const_mul c)).mul_bdd hf.aestronglyMeasurable
    exact ae_of_all _ (fun z => by simpa [Real.norm_eq_abs, f] using hb (b + σ * A z))
  calc
    _ = ∫ z, (k + c * (σ * A z)) * f z + σ * B z * f z ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      simp only [inner_add_left, real_inner_smul_left, f, k, b, hA, hB]
      ring
    _ = ∫ z, (k + c * (σ * A z)) * f z ∂μ := by rw [integral_add hIA hIB, hfB, add_zero]
    _ = ∫ z, (k + c * z) * g (b + z) ∂gaussianReal 0 (bandwidthVariance σ) := by
      rw [← hμAs, integral_map (by fun_prop) (by exact
        ((measurable_const.add (measurable_const.mul measurable_id)).mul
          (hg.comp (by fun_prop))).aestronglyMeasurable)]
    _ = _ := by
      rw [integral_gaussianReal_eq_integral_smul (bandwidthVariance_ne_zero hσ)]
      trans ∫ z, projectedKernel σ w u (b + z) x * g (b + z)
      · apply integral_congr_ae
        apply ae_of_all
        intro z
        change _ = projectedKernel σ w u (b + z) x * g (b + z)
        rw [projectedKernel_eq_pdf hσ]
        simp only [b, add_sub_cancel_left, smul_eq_mul, k, c]
        ring
      · simpa only [add_comm b] using integral_add_right_eq_self
          (μ := (volume : Measure ℝ)) (f := fun t => projectedKernel σ w u t x * g t) b

end RadonKDE

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal

namespace RadonKDE

open OMA.S_mo_419685

theorem projectedKernel_bias_bound {T E : Type*} [MeasurableSpace T] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure T) [IsProbabilityMeasure μ] (V : T → E) (hV : Measurable V)
    (R : ℝ) (hR : 0 ≤ R) (hVR : ∀ x, ‖V x‖ ≤ R)
    {σ : ℝ} (hσ : 0 < σ) (w u : E) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (b : ℝ) (D F : ℝ → ℝ) (hFD : ProjectionDensities μ V w u D F)
    (L M MF : ℝ) (hM : 0 ≤ M) (hDm : Measurable D) (hFm : Measurable F)
    (hDb : ∀ t, |D t| ≤ M) (hFb : ∀ t, |F t| ≤ MF)
    (hFl : ∀ t s, |F t - F s| ≤ L * |t - s|) :
    |(∫ x, projectedKernel σ w u b (V x) ∂μ) - F b| ≤ (L + M) * σ := by
  let γ := gaussianReal 0 (bandwidthVariance σ)
  let c := ⟪w, u⟫_ℝ
  have hLp : MemLp (fun z : ℝ => z) 2 γ := memLp_id_gaussianReal' 2 (by norm_num)
  have hFi : Integrable (fun z => F (b - z)) γ := by
    apply memLp_one_iff_integrable.mp
    exact MemLp.of_bound (hFm.comp (by fun_prop)).aestronglyMeasurable MF
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hFb (b - z))
  have hDi : Integrable (fun z => c * z * D (b - z)) γ := by
    apply ((hLp.integrable (by norm_num)).const_mul c).mul_bdd
      (hDm.comp (by fun_prop)).aestronglyMeasurable
    exact ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hDb (b - z)
  rw [projectedKernel_integral μ V hV R hR hVR hσ w u hw hu b D F hFD hFi hDi]
  have hc : |c| ≤ 1 :=
    (abs_real_inner_le_norm w u).trans (mul_le_one₀ hw (norm_nonneg _) hu)
  have hL (z : ℝ) : |F (b - z) - F b| ≤ L * |z| := by
    have h := hFl (b - z) b
    have he : (b - z) - b = -z := by ring
    rwa [he, abs_neg] at h
  have h := smoothed_projection_bias hLp (integral_id_gaussianReal (μ := 0)) F D b c L M hc hM
    hL (fun z => hDb (b - z)) hFi hDi
  rwa [variance_fun_id_gaussianReal, show ((bandwidthVariance σ : ℝ≥0) : ℝ) = σ ^ 2 from rfl,
    Real.sqrt_sq hσ.le] at h

theorem uniform_finite_sample {Ω : Type*} [MeasurableSpace Ω] {d n q : ℕ}
    (hn : 0 < n) (hq : 0 < q) (R σ : ℝ) (hR : 0 < R) (hσ : 0 < σ)
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure (Ball d R)) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Ball d R) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hLaw : ∀ i, P.map (X i) = μ)
    (D : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (L M MF : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hFD : ∀ w u, ‖w‖ = 1 → ‖u‖ = 1 → ProjectionDensities μ Subtype.val w u (D w) (F w u))
    (hDm : ∀ w, ‖w‖ = 1 → Measurable (D w))
    (hFm : ∀ w u, ‖w‖ = 1 → ‖u‖ = 1 → Measurable (F w u))
    (hDb : ∀ w, ‖w‖ = 1 → ∀ t, |D w t| ≤ M)
    (hFb : ∀ w u, ‖w‖ = 1 → ‖u‖ = 1 → ∀ t, |F w u t| ≤ MF)
    (hFl : ∀ w u, ‖w‖ = 1 → ‖u‖ = 1 → ∀ t s, |F w u t - F w u s| ≤ L * |t - s|) :
    ∃ H : Ω → ℝ, Integrable H P ∧ (∀ ω, 0 ≤ H ω) ∧
      (∀ ω w u, ‖w‖ = 1 → ‖u‖ = 1 → ∀ b : ℝ,
        |empiricalMean (fun i => X i ω) (fun x => projectedKernel σ w u b x.val) - F w u b| ≤ H ω) ∧
      (∫ ω, H ω ∂P) ≤ (L + M) * σ + 2 * (4 / σ + R / σ ^ 2) *
        (Real.sqrt d * (4 * R / (q : ℝ))) + (R / σ + 1) * Real.sqrt ((q : ℝ) ^ d / (n : ℝ)) := by
  classical
  obtain ⟨cell, center, hcell, hcenter⟩ := ball_quantization d q R hq hR
  let B := R / σ + 1
  let δ := Real.sqrt d * (4 * R / (q : ℝ))
  let N := 4 / σ + R / σ ^ 2
  let C := (L + M) * σ + 2 * (N * δ)
  let err (ω : Ω) := frequencyError μ (fun i => X i ω) cell
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hC : 0 ≤ C := by dsimp [C, N, δ]; positivity
  have hfreq := expected_frequency_error hn P μ X hX hInd hLaw cell hcell
  refine ⟨fun ω => C + B * err ω, (integrable_const C).add (hfreq.1.const_mul B), ?_, ?_, ?_⟩
  · intro ω
    exact add_nonneg hC (mul_nonneg hB (Finset.sum_nonneg fun k _ => abs_nonneg _))
  · intro ω w u hw hu b
    let f := fun x : Ball d R => projectedKernel σ w u b x.val
    have hmeas : Measurable f := by
      have hV : Measurable (fun x : Ball d R => x.val) := measurable_subtype_coe
      have hinner (v : EuclideanSpace ℝ (Fin d)) : Measurable (fun x : Ball d R => ⟪x.val, v⟫_ℝ) :=
        (continuous_id.inner (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin d) => v))).measurable.comp hV
      let z (x : Ball d R) := (b - ⟪x.val, w⟫_ℝ) / σ
      have hz : Measurable z := (measurable_const.sub (hinner w)).div_const σ
      exact measurable_const.mul (((hinner u).mul
        (gaussianShape_lipschitz.continuous.measurable.comp hz)).div_const σ |>.add
          (measurable_const.mul (gaussianFirstShape_lipschitz.continuous.measurable.comp hz)))
    have hbound (x : Ball d R) : |f x| ≤ B :=
      abs_projectedKernel_le σ R hσ w u x.val hw.le hu.le x.property b
    have hf : Integrable f μ := by
      apply memLp_one_iff_integrable.mp
      exact MemLp.of_bound hmeas.aestronglyMeasurable B
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hbound x)
    have hclose (x : Ball d R) : |f x - f (center (cell x))| ≤ N * δ :=
      (projectedKernel_difference_le σ R hσ w u x.val (center (cell x)).val hw.le hu.le
        (center (cell x)).property b).trans (mul_le_mul_of_nonneg_left (hcenter x) hN)
    have hs := quantized_empirical_error hn μ (fun i => X i ω) cell center hcell f hf
      (N * δ) B hclose (fun k => hbound (center k))
    have hb := projectedKernel_bias_bound μ Subtype.val measurable_subtype_coe R hR.le
      (fun x => x.property) hσ w u hw.le hu.le b (D w) (F w u) (hFD w u hw hu)
      L M MF hM (hDm w hw) (hFm w u hw hu) (hDb w hw) (hFb w u hw hu) (hFl w u hw hu)
    refine (abs_sub_le _ (∫ x, f x ∂μ) _).trans ?_
    change |(∫ x, f x ∂μ) - F w u b| ≤ (L + M) * σ at hb
    change _ ≤ C + B * err ω
    change _ ≤ 2 * (N * δ) + B * err ω at hs
    dsimp [C]
    linarith
  · change (∫ ω, C + B * err ω ∂P) ≤ _
    rw [integral_add (integrable_const C) (hfreq.1.const_mul B), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have hCard : (Fintype.card (Fin d → Fin q) : ℝ) = (q : ℝ) ^ d := by simp
    have h := hfreq.2
    rw [hCard] at h
    have hmul := mul_le_mul_of_nonneg_left h hB
    dsimp only [C, δ, N, B] at *
    linarith

end RadonKDE

namespace RadonKDE

open OMA.S_mo_419685

theorem bandwidth_rate (d n m : ℕ) (hm : 0 < m) (hn : m ^ (3 * d + 4) ≤ n)
    (R A : ℝ) (hR : 0 < R) :
    let s := (m : ℝ)⁻¹
    let q : ℕ := m ^ 3
    A * s + 2 * (4 / s + R / s ^ 2) * (Real.sqrt d * (4 * R / (q : ℝ))) +
      (R / s + 1) * Real.sqrt ((q : ℝ) ^ d / (n : ℝ)) ≤
      (A + 8 * R * Real.sqrt d * (4 + R) + R + 1) / (m : ℝ) := by
  dsimp
  let r := (m : ℝ)
  have hr : 0 < r := by
    change 0 < (m : ℝ)
    exact_mod_cast hm
  have hr1 : 1 ≤ r := by
    change 1 ≤ (m : ℝ)
    exact_mod_cast hm
  have hri : 0 ≤ r⁻¹ := by positivity
  have hri1 : r⁻¹ ≤ 1 := (inv_le_one₀ hr).2 hr1
  have hnr : r ^ (3 * d + 4) ≤ (n : ℝ) := by
    change (m : ℝ) ^ (3 * d + 4) ≤ (n : ℝ)
    exact_mod_cast hn
  have hfreq : Real.sqrt ((r ^ 3) ^ d / (n : ℝ)) ≤ (r ^ 2)⁻¹ := by
    calc
      _ ≤ Real.sqrt ((r ^ 3) ^ d / r ^ (3 * d + 4)) := by
        apply Real.sqrt_le_sqrt
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hnr
      _ = _ := by
        have he : (r ^ 3) ^ d / r ^ (3 * d + 4) = ((r ^ 2)⁻¹) ^ 2 := by
          rw [← pow_mul, pow_add]
          field_simp
        rw [he, Real.sqrt_sq (by positivity : 0 ≤ (r ^ 2)⁻¹)]
  have hgrid :
      2 * (4 / r⁻¹ + R / r⁻¹ ^ 2) * (Real.sqrt d * (4 * R / r ^ 3)) ≤
        (8 * R * Real.sqrt d * (4 + R)) / r := by
    have he : 2 * (4 / r⁻¹ + R / r⁻¹ ^ 2) * (Real.sqrt d * (4 * R / r ^ 3)) =
        (8 * R * Real.sqrt d / r) * (4 * r⁻¹ + R) := by
      field_simp
      ring
    rw [he, show 8 * R * Real.sqrt d * (4 + R) / r =
      (8 * R * Real.sqrt d / r) * (4 + R) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsamp : (R / r⁻¹ + 1) * Real.sqrt ((r ^ 3) ^ d / (n : ℝ)) ≤ (R + 1) / r := by
    calc
      _ ≤ (R / r⁻¹ + 1) * (r ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hfreq (by positivity)
      _ = (R + r⁻¹) / r := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (add_le_add_right hri1 R) hr.le
  push_cast
  change A * r⁻¹ + _ + _ ≤ _
  calc
    _ ≤ A * r⁻¹ + (8 * R * Real.sqrt d * (4 + R)) / r + (R + 1) / r :=
      add_le_add (add_le_add le_rfl hgrid) hsamp
    _ = _ := by ring

end RadonKDE

open MeasureTheory ProbabilityTheory
open OMA.S_mo_419685

theorem OMA.solution : type_of% @OMA.S_mo_419685.main := by
  constructor
  · intro d σ hσ w u x hw g hg M hM hb
    exact RadonKDE.gaussian_projection_pairing hσ w u x hw g hg M hM hb
  · intro Ω _ d n m hm hn R hR P _ μ _ X hX hInd hLaw D F L M MF hL hM
      hFD hDm hFm hDb hFb hFl
    have hn0 : 0 < n := (pow_pos hm _).trans_le hn
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
    obtain ⟨H, hi, hp, hu, hmean⟩ := RadonKDE.uniform_finite_sample (q := m ^ 3)
      hn0 (pow_pos hm _) R (m : ℝ)⁻¹ hR (inv_pos.mpr hm0) P μ X hX hInd hLaw
      D F L M MF hL hM hFD hDm hFm hDb hFb hFl
    exact ⟨H, hi, hp, hu, hmean.trans (RadonKDE.bandwidth_rate d n m hm hn R (L + M) hR)⟩
