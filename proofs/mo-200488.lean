import OMAStatements.S_mo_200488

-- Problem: Is Wiener's Tauberian theorem true in Wiener space?
-- Disproof: Let R n = 4 * sqrt (n + 2) and mu = gamma + sum_{n=0}^infty 2^{-(n+1)} T_{R n * e_n} gamma.
-- Then mu << gamma, mu satisfies UniformNonvanishing (since sum 1/(R n)^2 = infty forces some
-- |R n * xi_n| <= pi/2 for n < N(c)), yet the bounded measurable anti-periodic square-wave product
-- phi(x) = prod_{n=0}^infty (-1)^{floor(x_n / R n + 1/2)} satisfies int phi d(T_h mu) = 0 for all
-- h in H while int phi d gamma >= 2/3 > 0, refuting DenseShifts mu.

namespace OMA.P_mo_200488

open OMA.S_mo_200488 MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

/-! ### Section 1: Basic measure and Gaussian helpers -/

instance : IsProbabilityMeasure gamma := by
  unfold gamma
  infer_instance

noncomputable def R (n : ℕ) : ℝ := 4 * Real.sqrt ((n : ℝ) + 2)

lemma R_pos (n : ℕ) : 0 < R n := by
  unfold R
  positivity

lemma R_sq (n : ℕ) : (R n) ^ 2 = 16 * ((n : ℝ) + 2) := by
  unfold R
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

noncomputable def shiftVec (n : ℕ) : X := fun k => if k = n then R n else 0

noncomputable def wt (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

lemma wt_pos (n : ℕ) : 0 < wt n := by
  unfold wt
  positivity

lemma wt_nonneg (n : ℕ) : 0 ≤ wt n := (wt_pos n).le

lemma summable_wt : Summable wt := by
  have h : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : Summable (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) := h.mul_left _
  refine h2.congr fun n => ?_
  simp [wt, pow_succ']

lemma tsum_wt : ∑' n : ℕ, wt n = 1 := by
  have h : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have h2 : ∑' n : ℕ, wt n = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
    rw [← tsum_mul_left]
    congr 1
    ext n
    simp [wt, pow_succ']
  rw [h2, h]
  norm_num

lemma measurable_add_const_X (v : X) : Measurable (fun x : X => x + v) := by
  refine measurable_pi_lambda _ fun k => ?_
  change Measurable (fun x : X => x k + v k)
  exact (measurable_pi_apply k).add measurable_const

lemma measurable_add_shiftVec (n : ℕ) : Measurable (fun x : X => x + shiftVec n) :=
  measurable_add_const_X (shiftVec n)

noncomputable def shiftedGamma (n : ℕ) : Measure X :=
  gamma.map (fun x => x + shiftVec n)

instance (n : ℕ) : IsProbabilityMeasure (shiftedGamma n) :=
  Measure.isProbabilityMeasure_map (measurable_add_shiftVec n).aemeasurable

noncomputable def mSum : Measure X :=
  Measure.sum (fun n : ℕ => ENNReal.ofReal (wt n) • shiftedGamma n)

noncomputable def mPos : Measure X := gamma + mSum

lemma mSum_univ : mSum Set.univ = 1 := by
  rw [mSum, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ n : ℕ, (ENNReal.ofReal (wt n) • shiftedGamma n) Set.univ = ENNReal.ofReal (wt n) := by
    intro n
    simp [Measure.smul_apply, measure_univ]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg wt_nonneg summable_wt, tsum_wt, ENNReal.ofReal_one]

instance : IsFiniteMeasure mSum := by
  refine ⟨?_⟩
  rw [mSum_univ]
  exact ENNReal.one_lt_top

instance : IsFiniteMeasure mPos := by
  unfold mPos
  infer_instance

lemma toJordanDecomposition_toSignedMeasure_pos (ν : Measure X) [IsFiniteMeasure ν] :
    ν.toSignedMeasure.toJordanDecomposition.posPart = ν ∧
    ν.toSignedMeasure.toJordanDecomposition.negPart = 0 := by
  let j : JordanDecomposition X :=
    ⟨ν, 0, Measure.MutuallySingular.zero_right⟩
  have hj : j.toSignedMeasure = ν.toSignedMeasure := by
    simp [JordanDecomposition.toSignedMeasure, j]
  have hjd : ν.toSignedMeasure.toJordanDecomposition = j := by
    rw [← hj]
    exact JordanDecomposition.toJordanDecomposition_toSignedMeasure j
  rw [hjd]
  exact ⟨rfl, rfl⟩

lemma totalVariation_toSignedMeasure_pos (ν : Measure X) [IsFiniteMeasure ν] :
    ν.toSignedMeasure.totalVariation = ν := by
  rw [SignedMeasure.totalVariation, (toJordanDecomposition_toSignedMeasure_pos ν).1,
    (toJordanDecomposition_toSignedMeasure_pos ν).2, add_zero]

noncomputable def mu : SignedMeasure X := mPos.toSignedMeasure

/-! ### Section 2: Absolute continuity mu.totalVariation << gamma -/

lemma gaussianReal_shift_eq_withDensity (r : ℝ) :
    gaussianReal r 1 =
      (gaussianReal 0 1).withDensity (fun t => ENNReal.ofReal (Real.exp (r * t - r ^ 2 / 2))) := by
  rw [gaussianReal_of_var_ne_zero r one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  ext A hA
  rw [withDensity_apply _ hA, withDensity_apply _ hA,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop) hA]
  refine setLIntegral_congr_fun hA fun t _ => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 t)]
  congr 1
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma shiftedGamma_eq_infinitePi (n : ℕ) :
    shiftedGamma n = Measure.infinitePi
      (fun k : ℕ => if k = n then gaussianReal (R n) 1 else gaussianReal 0 1) := by
  have hfn : (fun x : X => x + shiftVec n) =
      (fun (x : X) (k : ℕ) => (if k = n then (· + R n) else id) (x k)) := by
    ext x k
    by_cases hk : k = n <;> simp [shiftVec, hk]
  rw [shiftedGamma, gamma, hfn, Measure.infinitePi_map_pi]
  · congr 1
    funext k
    by_cases hk : k = n
    · simp only [hk, ↓reduceIte]
      simpa using gaussianReal_map_add_const (μ := 0) (v := 1) (R n)
    · simp [hk]
  · intro k
    by_cases hk : k = n
    · simp only [hk, ↓reduceIte]
      fun_prop
    · simp only [hk, ↓reduceIte]
      exact measurable_id

lemma shiftedGamma_eq_withDensity (n : ℕ) :
    shiftedGamma n =
      gamma.withDensity (fun x : X => ENNReal.ofReal (Real.exp (R n * x n - (R n) ^ 2 / 2))) := by
  let dens : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (R n * t - (R n) ^ 2 / 2))
  have hdens_meas : Measurable dens := by fun_prop
  have h1D : ∀ A : Set ℝ, MeasurableSet A →
      ∫⁻ t in A, dens t ∂(gaussianReal 0 1) = gaussianReal (R n) 1 A := by
    intro A hA
    rw [gaussianReal_shift_eq_withDensity (R n), withDensity_apply _ hA]
  have hprob : IsProbabilityMeasure (gamma.withDensity (fun x : X => dens (x n))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) n
    have hle : ∫⁻ x : X, dens (x n) ∂gamma = ∫⁻ t : ℝ, dens t ∂(gaussianReal 0 1) := by
      simpa [gamma] using hmp.lintegral_comp hdens_meas
    rw [hle, ← Measure.restrict_univ (μ := gaussianReal 0 1), h1D Set.univ MeasurableSet.univ,
      measure_univ]
  rw [shiftedGamma_eq_infinitePi n]
  symm
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  let s' : Finset ℕ := insert n s
  let t' : ℕ → Set ℝ := fun k => if k ∈ s then t k else Set.univ
  have ht'_meas : ∀ k ∈ s', MeasurableSet (t' k) := by
    intro k _
    by_cases hk : k ∈ s
    · simp [t', hk, ht k]
    · simp [t', hk]
  have hset_eq : (s : Set ℕ).pi t = (s' : Set ℕ).pi t' := by
    ext x
    simp only [Set.mem_pi, Finset.mem_coe, s', Finset.mem_insert, t']
    constructor
    · intro hx k hk
      by_cases hks : k ∈ s
      · simp [hks, hx k hks]
      · simp [hks]
    · intro hx k hks
      have := hx k (Or.inr hks)
      simpa [hks] using this
  rw [hset_eq, withDensity_apply _ (MeasurableSet.pi s'.countable_toSet ht'_meas)]
  rw [← lintegral_indicator (MeasurableSet.pi s'.countable_toSet ht'_meas)]
  let F : (Π i : s', ℝ) → ℝ≥0∞ := fun y =>
    (Set.univ.pi fun i : s' => t' i.1).indicator (fun y => dens (y ⟨n, Finset.mem_insert_self n s⟩)) y
  have hF_eq : ((s' : Set ℕ).pi t').indicator (fun x : X => dens (x n)) =
      fun x : X => F (s'.restrict x) := by
    ext x
    by_cases hx : x ∈ (s' : Set ℕ).pi t'
    · have hx' : s'.restrict x ∈ Set.univ.pi (fun i : s' => t' i.1) := by
        intro i _
        exact hx i.1 i.2
      simp [F, hx, hx']
    · have hx' : s'.restrict x ∉ Set.univ.pi (fun i : s' => t' i.1) := by
        intro h
        apply hx
        intro k hk
        exact h ⟨k, hk⟩ trivial
      simp [F, hx, hx']
  have hF_meas : Measurable F := by
    refine Measurable.indicator ?_ ?_
    · exact hdens_meas.comp (measurable_pi_apply _)
    · exact MeasurableSet.pi Set.countable_univ fun i _ => ht'_meas i.1 i.2
  rw [hF_eq]
  have hrest := MeasureTheory.lintegral_restrict_infinitePi
    (μ := fun _ : ℕ => gaussianReal 0 1) (s := s') hF_meas
  change ∫⁻ x, F (s'.restrict x) ∂gamma = _
  rw [gamma, hrest]
  let p : s' → Prop := fun i => i.1 = n
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : s' => ℝ) p
  have hmp_split := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : s' => gaussianReal 0 1) p
  rw [← hmp_split.symm.lintegral_comp hF_meas]
  let A1 : Set (Π i : {i : s' // p i}, ℝ) := Set.univ.pi (fun i => t' i.1.1)
  let A2 : Set (Π i : {i : s' // ¬ p i}, ℝ) := Set.univ.pi (fun i => t' i.1.1)
  have hA1 : MeasurableSet A1 := MeasurableSet.pi Set.countable_univ fun i _ => ht'_meas i.1.1 i.1.2
  have hA2 : MeasurableSet A2 := MeasurableSet.pi Set.countable_univ fun i _ => ht'_meas i.1.1 i.1.2
  have hcomp : ∀ z : (Π i : {i : s' // p i}, ℝ) × (Π i : {i : s' // ¬ p i}, ℝ),
      F (e.symm z) = A1.indicator (fun z1 => dens (z1 ⟨⟨n, Finset.mem_insert_self n s⟩, rfl⟩)) z.1 *
        A2.indicator (fun _ => (1 : ℝ≥0∞)) z.2 := by
    rintro ⟨z1, z2⟩
    by_cases h1 : z1 ∈ A1 <;> by_cases h2 : z2 ∈ A2
    · have hz : e.symm (z1, z2) ∈ Set.univ.pi (fun i : s' => t' i.1) := by
        intro i _
        by_cases hi : p i
        · simpa [e, hi] using h1 ⟨i, hi⟩ trivial
        · simpa [e, hi] using h2 ⟨i, hi⟩ trivial
      dsimp only [F]
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem h1, Set.indicator_of_mem h2, mul_one]
      have hev : (e.symm (z1, z2)) ⟨n, Finset.mem_insert_self n s⟩ =
          z1 ⟨⟨n, Finset.mem_insert_self n s⟩, rfl⟩ := by
        simp [e, p]
      rw [hev]
    · have hz : e.symm (z1, z2) ∉ Set.univ.pi (fun i : s' => t' i.1) := by
        intro h
        apply h2
        intro j _
        have hj := h j.1 trivial
        simpa [e, j.2] using hj
      dsimp only [F]
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem h2, mul_zero]
    · have hz : e.symm (z1, z2) ∉ Set.univ.pi (fun i : s' => t' i.1) := by
        intro h
        apply h1
        intro j _
        have hj := h j.1 trivial
        simpa [e, j.2] using hj
      dsimp only [F]
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem h1, zero_mul]
    · have hz : e.symm (z1, z2) ∉ Set.univ.pi (fun i : s' => t' i.1) := by
        intro h
        apply h1
        intro j _
        have hj := h j.1 trivial
        simpa [e, j.2] using hj
      dsimp only [F]
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem h1, zero_mul]
  change ∫⁻ z, F (e.symm z) ∂((Measure.pi fun _ : {i : s' // p i} => gaussianReal 0 1).prod
    (Measure.pi fun _ : {i : s' // ¬ p i} => gaussianReal 0 1)) = _
  simp_rw [hcomp]
  have hmeas1 : Measurable (A1.indicator (fun z1 : Π i : {i : s' // p i}, ℝ =>
      dens (z1 ⟨⟨n, Finset.mem_insert_self n s⟩, rfl⟩))) :=
    (hdens_meas.comp (measurable_pi_apply _)).indicator hA1
  have hmeas2 : Measurable (A2.indicator (fun _ : Π i : {i : s' // ¬ p i}, ℝ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hA2
  rw [MeasureTheory.lintegral_prod_mul hmeas1.aemeasurable hmeas2.aemeasurable]
  let : Unique {i : s' // p i} :=
    { default := ⟨⟨n, Finset.mem_insert_self n s⟩, rfl⟩
      uniq := fun j => Subtype.ext (Subtype.ext j.2) }
  have hmp1 : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : {i : s' // p i} => ℝ))
      (Measure.pi fun _ : {i : s' // p i} => gaussianReal 0 1) (gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_piUnique (fun _ : {i : s' // p i} => gaussianReal 0 1)
  have hfac1 : ∫⁻ z1, A1.indicator (fun z1 => dens (z1 default)) z1
      ∂Measure.pi (fun _ : {i : s' // p i} => gaussianReal 0 1) = gaussianReal (R n) 1 (t' n) := by
    have hA1' : ∀ z1 : Π i : {i : s' // p i}, ℝ,
        A1.indicator (fun z1 => dens (z1 default)) z1 =
        (t' n).indicator dens (MeasurableEquiv.piUnique (fun _ : {i : s' // p i} => ℝ) z1) := by
      intro z1
      have hmem : z1 ∈ A1 ↔ z1 default ∈ t' n := by
        simp only [A1, Set.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · intro h; exact h default
        · intro h i; rw [Subsingleton.elim i default]; exact h
      by_cases hz : z1 ∈ A1
      · have hz' : (MeasurableEquiv.piUnique (fun _ : {i : s' // p i} => ℝ) z1) ∈ t' n :=
          hmem.mp hz
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
        rfl
      · have hz' : (MeasurableEquiv.piUnique (fun _ : {i : s' // p i} => ℝ) z1) ∉ t' n :=
          fun h => hz (hmem.mpr h)
        rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
    simp_rw [hA1']
    rw [hmp1.lintegral_comp (hdens_meas.indicator (ht'_meas n (Finset.mem_insert_self n s)))]
    rw [lintegral_indicator (ht'_meas n (Finset.mem_insert_self n s))]
    exact h1D (t' n) (ht'_meas n (Finset.mem_insert_self n s))
  have hfac2 : ∫⁻ z2, A2.indicator (fun _ => (1 : ℝ≥0∞)) z2
      ∂Measure.pi (fun _ : {i : s' // ¬ p i} => gaussianReal 0 1) =
      ∏ k ∈ s.erase n, gaussianReal 0 1 (t k) := by
    rw [lintegral_indicator hA2, lintegral_one, Measure.restrict_apply_univ]
    rw [Measure.pi_pi]
    refine Finset.prod_bij (fun (j : {i : s' // ¬ p i}) _ => j.1.1) ?_ ?_ ?_ ?_
    · intro j _
      have hj1 : j.1.1 ∈ insert n s := j.1.2
      have hj2 : j.1.1 ≠ n := j.2
      exact Finset.mem_erase.mpr ⟨hj2, (Finset.mem_insert.mp hj1).resolve_left hj2⟩
    · intro j1 _ j2 _ h
      exact Subtype.ext (Subtype.ext h)
    · intro k hk
      rcases Finset.mem_erase.mp hk with ⟨hkn, hks⟩
      exact ⟨⟨⟨k, Finset.mem_insert_of_mem hks⟩, hkn⟩, Finset.mem_univ _, rfl⟩
    · intro j _
      have hks : j.1.1 ∈ s := (Finset.mem_insert.mp j.1.2).resolve_left j.2
      simp [t', hks]
  change (∫⁻ z1, A1.indicator (fun z1 => dens (z1 default)) z1
      ∂Measure.pi (fun _ : {i : s' // p i} => gaussianReal 0 1)) * _ = _
  rw [hfac1, hfac2]
  by_cases hns : n ∈ s
  · have htn : t' n = t n := by simp [t', hns]
    rw [htn, ← Finset.mul_prod_erase s _ hns]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hkn : k ≠ n := (Finset.mem_erase.mp hk).1
      simp [hkn]
  · have htn : t' n = Set.univ := by simp [t', hns]
    rw [htn, measure_univ, one_mul, Finset.erase_eq_of_notMem hns]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkn : k ≠ n := fun h => hns (h ▸ hk)
    simp [hkn]

lemma shiftedGamma_ac (n : ℕ) : shiftedGamma n ≪ gamma := by
  rw [shiftedGamma_eq_withDensity n]
  exact withDensity_absolutelyContinuous _ _

lemma mPos_ac : mPos ≪ gamma := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
  rw [mPos, Measure.add_apply, hs, zero_add, mSum, Measure.sum_apply_eq_zero]
  intro n
  rw [Measure.smul_apply, shiftedGamma_ac n hs, smul_zero]

lemma mu_tv_ac : mu.totalVariation ≪ gamma := by
  rw [mu, totalVariation_toSignedMeasure_pos mPos]
  exact mPos_ac

/-! ### Section 3: Anti-periodic square-wave product phi and refutation of DenseShifts mu -/

noncomputable def sqWave (n : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (Int.floor (t / R n + 1 / 2))

lemma sqWave_add_R (n : ℕ) (t : ℝ) : sqWave n (t + R n) = - sqWave n t := by
  unfold sqWave
  have hR : R n ≠ 0 := (R_pos n).ne'
  have hEq : (t + R n) / R n + 1 / 2 = (t / R n + 1 / 2) + 1 := by
    field_simp
    ring
  rw [hEq, Int.floor_add_one, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  ring

lemma sqWave_eq_one_of_abs_lt (n : ℕ) {t : ℝ} (ht : |t| < R n / 2) : sqWave n t = 1 := by
  unfold sqWave
  have hR : 0 < R n := R_pos n
  have hlt1 : -(R n / 2) < t := (abs_lt.mp ht).1
  have hlt2 : t < R n / 2 := (abs_lt.mp ht).2
  have hlo : 0 ≤ t / R n + 1 / 2 := by
    have : -(1 / 2 : ℝ) < t / R n := by
      rw [lt_div_iff₀ hR]
      linarith
    linarith
  have hhi : t / R n + 1 / 2 < 1 := by
    have : t / R n < 1 / 2 := by
      rw [div_lt_iff₀ hR]
      linarith
    linarith
  have hfl : Int.floor (t / R n + 1 / 2) = 0 := Int.floor_eq_zero_iff.mpr ⟨hlo, hhi⟩
  rw [hfl, zpow_zero]

lemma sqWave_abs (n : ℕ) (t : ℝ) : |sqWave n t| = 1 := by
  unfold sqWave
  rw [abs_zpow, abs_neg, abs_one, one_zpow]

lemma measurable_floor_real : Measurable (Int.floor : ℝ → ℤ) := by
  refine measurable_to_countable' fun z => ?_
  have hpre : (Int.floor : ℝ → ℤ) ⁻¹' {z} = Set.Ico (z : ℝ) ((z : ℝ) + 1) := by
    ext t
    simp
  rw [hpre]
  exact measurableSet_Ico

lemma measurable_sqWave (n : ℕ) : Measurable (sqWave n) := by
  unfold sqWave
  have h1 : Measurable (fun t : ℝ => Int.floor (t / R n + 1 / 2)) :=
    measurable_floor_real.comp ((measurable_id.div_const (R n)).add_const (1 / 2))
  exact (measurable_from_top (f := fun k : ℤ => (-1 : ℝ) ^ k)).comp h1

def EvOne (x : X) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, sqWave n (x n) = 1

lemma measurableSet_EvOne : MeasurableSet {x : X | EvOne x} := by
  have hEq : {x : X | EvOne x} =
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {x : X | sqWave n (x n) = 1} := by
    ext x
    simp [EvOne]
  rw [hEq]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_eq_fun ((measurable_sqWave n).comp (measurable_pi_apply n)) measurable_const

noncomputable def partialProd (N : ℕ) (x : X) : ℝ :=
  ∏ n ∈ Finset.range N, sqWave n (x n)

lemma measurable_partialProd (N : ℕ) : Measurable (partialProd N) := by
  unfold partialProd
  exact Finset.measurable_prod (Finset.range N) fun n _ =>
    (measurable_sqWave n).comp (measurable_pi_apply n)

lemma partialProd_eq_of_ge {x : X} {N M : ℕ} (hNM : N ≤ M)
    (h1 : ∀ n ≥ N, sqWave n (x n) = 1) : partialProd M x = partialProd N x := by
  unfold partialProd
  symm
  refine Finset.prod_subset (Finset.range_mono hNM) ?_
  intro n _ hn
  exact h1 n (by simpa [Finset.mem_range] using hn)

open Classical in
noncomputable def phi (x : X) : ℝ :=
  if h : EvOne x then partialProd (Classical.choose h) x else 0

lemma phi_eq_partialProd {x : X} {N : ℕ} (hN : ∀ n ≥ N, sqWave n (x n) = 1) :
    phi x = partialProd N x := by
  classical
  have hx : EvOne x := ⟨N, hN⟩
  unfold phi
  rw [dif_pos hx]
  set M := Classical.choose hx
  have hM : ∀ n ≥ M, sqWave n (x n) = 1 := Classical.choose_spec hx
  have h1 := partialProd_eq_of_ge (le_max_left M N) hM
  have h2 := partialProd_eq_of_ge (le_max_right M N) hN
  linarith

lemma measurable_phi : Measurable phi := by
  classical
  let f : ℕ → X → ℝ := fun N x =>
    if EvOne x then partialProd N x else 0
  have hf_meas : ∀ N, Measurable (f N) := fun N =>
    Measurable.ite measurableSet_EvOne (measurable_partialProd N) measurable_const
  have htend : ∀ x : X, Tendsto (fun N => f N x) atTop (nhds (phi x)) := by
    intro x
    by_cases hx : EvOne x
    · rcases hx with ⟨N0, hN0⟩
      have hx' : EvOne x := ⟨N0, hN0⟩
      have hev : ∀ᶠ N in atTop, f N x = phi x := by
        filter_upwards [eventually_ge_atTop N0] with N hN
        have hEq1 : partialProd N x = partialProd N0 x := partialProd_eq_of_ge hN hN0
        have hEq2 : phi x = partialProd N0 x := phi_eq_partialProd hN0
        dsimp only [f]
        rw [if_pos hx', hEq1, hEq2]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    · have hfx : ∀ N, f N x = 0 := fun N => by dsimp only [f]; rw [if_neg hx]
      have hpx : phi x = 0 := by unfold phi; rw [dif_neg hx]
      simp [hfx, hpx]
  exact measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr htend)

lemma abs_phi_le_one (x : X) : |phi x| ≤ 1 := by
  classical
  by_cases hx : EvOne x
  · unfold phi
    rw [dif_pos hx]
    unfold partialProd
    rw [Finset.abs_prod]
    have h1 : ∏ n ∈ Finset.range (Classical.choose hx), |sqWave n (x n)| = 1 := by
      simp [sqWave_abs]
    rw [h1]
  · unfold phi
    rw [dif_neg hx]
    norm_num

lemma phi_add_shiftVec (k : ℕ) (x : X) : phi (x + shiftVec k) = - phi x := by
  classical
  have hev_iff : EvOne (x + shiftVec k) ↔ EvOne x := by
    constructor <;> rintro ⟨N, hN⟩
    · refine ⟨max N (k + 1), fun n hn => ?_⟩
      have hnk : n ≠ k := by omega
      have := hN n (le_trans (le_max_left _ _) hn)
      simpa [shiftVec, hnk] using this
    · refine ⟨max N (k + 1), fun n hn => ?_⟩
      have hnk : n ≠ k := by omega
      have := hN n (le_trans (le_max_left _ _) hn)
      simpa [shiftVec, hnk] using this
  by_cases hx : EvOne x
  · rcases hx with ⟨N0, hN0⟩
    set N := max N0 (k + 1)
    have hN_x : ∀ n ≥ N, sqWave n (x n) = 1 := fun n hn =>
      hN0 n (le_trans (le_max_left _ _) hn)
    have hN_sh : ∀ n ≥ N, sqWave n ((x + shiftVec k) n) = 1 := by
      intro n hn
      have hnk : n ≠ k := by omega
      simpa [shiftVec, hnk] using hN_x n hn
    rw [phi_eq_partialProd hN_sh, phi_eq_partialProd hN_x]
    unfold partialProd
    have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase (Finset.range N) _ hk_mem,
      ← Finset.mul_prod_erase (Finset.range N) _ hk_mem]
    have hrest : ∏ n ∈ (Finset.range N).erase k, sqWave n ((x + shiftVec k) n) =
        ∏ n ∈ (Finset.range N).erase k, sqWave n (x n) := by
      refine Finset.prod_congr rfl fun n hn => ?_
      have hnk : n ≠ k := (Finset.mem_erase.mp hn).1
      simp [shiftVec, hnk]
    have hkf : sqWave k ((x + shiftVec k) k) = - sqWave k (x k) := by
      change sqWave k (x k + shiftVec k k) = - sqWave k (x k)
      simp only [shiftVec, ↓reduceIte]
      exact sqWave_add_R k (x k)
    rw [hrest, hkf]
    ring
  · have hnx : ¬ EvOne (x + shiftVec k) := fun h => hx (hev_iff.mp h)
    unfold phi
    rw [dif_neg hnx, dif_neg hx, neg_zero]

lemma gaussianReal_tail_le (a : ℝ) (ha : 0 ≤ a) :
    gaussianReal 0 1 {t : ℝ | a ≤ |t|} ≤ ENNReal.ofReal (2 * Real.exp (-(a ^ 2) / 2)) := by
  have hpos_side : ∀ c : ℝ, 0 ≤ c →
      gaussianReal 0 1 {t : ℝ | c ≤ t} ≤ ENNReal.ofReal (Real.exp (-(c ^ 2) / 2)) := by
    intro c hc
    have hint : Integrable (fun t : ℝ => Real.exp (c * t)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal c
    have hmgf : ∫ t : ℝ, Real.exp (c * t) ∂(gaussianReal 0 1) = Real.exp (c ^ 2 / 2) := by
      have h1 := mgf_gaussianReal (μ := 0) (v := 1) (p := gaussianReal 0 1) (X := id) (by simp) c
      simpa [mgf] using h1
    have hmarkov : ENNReal.ofReal (Real.exp (c ^ 2)) * gaussianReal 0 1 {t : ℝ | c ≤ t} ≤
        ∫⁻ t, ENNReal.ofReal (Real.exp (c * t)) ∂(gaussianReal 0 1) := by
      calc ENNReal.ofReal (Real.exp (c ^ 2)) * gaussianReal 0 1 {t : ℝ | c ≤ t}
          = ∫⁻ _ in {t : ℝ | c ≤ t}, ENNReal.ofReal (Real.exp (c ^ 2)) ∂(gaussianReal 0 1) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ t in {t : ℝ | c ≤ t}, ENNReal.ofReal (Real.exp (c * t)) ∂(gaussianReal 0 1) := by
            refine setLIntegral_mono' (measurableSet_le measurable_const measurable_id) fun t ht => ?_
            have ht' : c ≤ t := ht
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            nlinarith
        _ ≤ ∫⁻ t, ENNReal.ofReal (Real.exp (c * t)) ∂(gaussianReal 0 1) :=
            setLIntegral_le_lintegral _ _
    have hlint : ∫⁻ t, ENNReal.ofReal (Real.exp (c * t)) ∂(gaussianReal 0 1) =
        ENNReal.ofReal (Real.exp (c ^ 2 / 2)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => (Real.exp_pos _).le), hmgf]
    rw [hlint] at hmarkov
    have hmul : ENNReal.ofReal (Real.exp (-(c ^ 2))) *
        (ENNReal.ofReal (Real.exp (c ^ 2)) * gaussianReal 0 1 {t : ℝ | c ≤ t}) ≤
        ENNReal.ofReal (Real.exp (-(c ^ 2))) * ENNReal.ofReal (Real.exp (c ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hmarkov bot_le
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hmul
    convert hmul using 3
    ring
  have hneg_side : gaussianReal 0 1 {t : ℝ | t ≤ -a} ≤ ENNReal.ofReal (Real.exp (-(a ^ 2) / 2)) := by
    have hmap : (gaussianReal 0 1).map (fun t : ℝ => -t) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hpre : (fun t : ℝ => -t) ⁻¹' {t : ℝ | a ≤ t} = {t : ℝ | t ≤ -a} := by
      ext t; simp [le_neg]
    have hmeas_neg : Measurable (fun t : ℝ => -t) := measurable_neg
    have hmeas_set : MeasurableSet {t : ℝ | a ≤ t} := measurableSet_le measurable_const measurable_id
    rw [← hpre, ← Measure.map_apply hmeas_neg hmeas_set, hmap]
    exact hpos_side a ha
  have hsub : {t : ℝ | a ≤ |t|} ⊆ {t : ℝ | a ≤ t} ∪ {t : ℝ | t ≤ -a} := by
    intro t ht
    have ht' : a ≤ |t| := ht
    rcases le_abs.mp ht' with h | h
    · exact Or.inl h
    · exact Or.inr (show t ≤ -a by linarith)
  calc gaussianReal 0 1 {t : ℝ | a ≤ |t|}
      ≤ gaussianReal 0 1 ({t : ℝ | a ≤ t} ∪ {t : ℝ | t ≤ -a}) := measure_mono hsub
    _ ≤ gaussianReal 0 1 {t : ℝ | a ≤ t} + gaussianReal 0 1 {t : ℝ | t ≤ -a} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(a ^ 2) / 2)) + ENNReal.ofReal (Real.exp (-(a ^ 2) / 2)) :=
        add_le_add (hpos_side a ha) hneg_side
    _ = ENNReal.ofReal (2 * Real.exp (-(a ^ 2) / 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1; ring

lemma integral_phi_gamma_ge : (2 / 3 : ℝ) ≤ ∫ x, phi x ∂gamma := by
  let Bad : Set X := ⋃ n : ℕ, {x : X | R n / 2 ≤ |x n|}
  have hBad_meas : MeasurableSet Bad := by
    refine MeasurableSet.iUnion fun n => ?_
    exact measurableSet_le measurable_const (measurable_abs.comp (measurable_pi_apply n))
  have hBad_bound : gamma Bad ≤ ENNReal.ofReal (1 / 6 : ℝ) := by
    have hstep : ∀ n : ℕ, gamma {x : X | R n / 2 ≤ |x n|} ≤
        ENNReal.ofReal (2 * (Real.exp (-2)) ^ (n + 2)) := by
      intro n
      have hev := Measure.infinitePi_map_eval (fun _ : ℕ => gaussianReal 0 1) n
      have hpre : (fun x : X => x n) ⁻¹' {t : ℝ | R n / 2 ≤ |t|} = {x : X | R n / 2 ≤ |x n|} := rfl
      rw [← hpre, ← Measure.map_apply (measurable_pi_apply n)
        (measurableSet_le measurable_const measurable_abs)]
      change (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)).map (fun x : X => x n) _ ≤ _
      rw [hev]
      have htail := gaussianReal_tail_le (R n / 2) (by linarith [R_pos n])
      have hexp : -((R n / 2) ^ 2) / 2 = -2 * ((n : ℝ) + 2) := by
        rw [div_pow, R_sq n]; ring
      rw [hexp] at htail
      refine htail.trans_eq ?_
      congr 2
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hexp2 : Real.exp (-2) ≤ 1 / 4 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
        rw [← Real.exp_nat_mul] at h1
        norm_num at h1
        exact h1
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) he2
    have hsum_geom : Summable (fun n : ℕ => 2 * (Real.exp (-2)) ^ (n + 2)) := by
      have h1 : Summable (fun n : ℕ => (Real.exp (-2)) ^ n) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)
      have h2 := h1.mul_left (2 * (Real.exp (-2)) ^ 2)
      refine h2.congr fun n => ?_
      rw [pow_add]
      ring
    have htsum_le : ∑' n : ℕ, 2 * (Real.exp (-2)) ^ (n + 2) ≤ 1 / 6 := by
      have hrew : ∑' n : ℕ, 2 * (Real.exp (-2)) ^ (n + 2) =
          (2 * (Real.exp (-2)) ^ 2) * (1 - Real.exp (-2))⁻¹ := by
        rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith), ← tsum_mul_left]
        congr 1; ext n; rw [pow_add]; ring
      rw [hrew]
      have hnum : 2 * (Real.exp (-2)) ^ 2 ≤ 1 / 8 := by
        have hp : 0 ≤ Real.exp (-2) := (Real.exp_pos _).le
        nlinarith
      have hden : (3 / 4 : ℝ) ≤ 1 - Real.exp (-2) := by linarith
      have hinv : (1 - Real.exp (-2))⁻¹ ≤ 4 / 3 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        linarith
      have hnum_nn : 0 ≤ 2 * (Real.exp (-2)) ^ 2 := by positivity
      calc (2 * (Real.exp (-2)) ^ 2) * (1 - Real.exp (-2))⁻¹
          ≤ (1 / 8 : ℝ) * (4 / 3 : ℝ) := by nlinarith
        _ = 1 / 6 := by norm_num
    calc gamma Bad
        ≤ ∑' n : ℕ, gamma {x : X | R n / 2 ≤ |x n|} := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (2 * (Real.exp (-2)) ^ (n + 2)) :=
          ENNReal.tsum_le_tsum hstep
      _ = ENNReal.ofReal (∑' n : ℕ, 2 * (Real.exp (-2)) ^ (n + 2)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_geom]
      _ ≤ ENNReal.ofReal (1 / 6) := ENNReal.ofReal_le_ofReal htsum_le
  have hBad_real : gamma.real Bad ≤ 1 / 6 := by
    rw [measureReal_def]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad_bound
    simpa using h1
  have hint_phi : Integrable phi gamma :=
    Integrable.of_bound measurable_phi.aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa using abs_phi_le_one x)
  have hsplit : ∫ x, phi x ∂gamma =
      (∫ x in Badᶜ, phi x ∂gamma) + (∫ x in Bad, phi x ∂gamma) := by
    rw [← integral_add_compl hBad_meas hint_phi, add_comm]
  have hon_good : ∫ x in Badᶜ, phi x ∂gamma = gamma.real Badᶜ := by
    have heq : ∀ x ∈ Badᶜ, phi x = 1 := by
      intro x hx
      have hall : ∀ n : ℕ, |x n| < R n / 2 := by
        intro n
        by_contra hge
        exact hx (Set.mem_iUnion.mpr ⟨n, not_lt.mp hge⟩)
      have hsq1 : ∀ n ≥ 0, sqWave n (x n) = 1 := fun n _ => sqWave_eq_one_of_abs_lt n (hall n)
      rw [phi_eq_partialProd hsq1]
      simp [partialProd]
    rw [setIntegral_congr_fun hBad_meas.compl heq, setIntegral_const, smul_eq_mul, mul_one]
  have hon_bad : -(gamma.real Bad) ≤ ∫ x in Bad, phi x ∂gamma := by
    have hle : ∫ x in Bad, (-1 : ℝ) ∂gamma ≤ ∫ x in Bad, phi x ∂gamma := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hint_phi.integrableOn hBad_meas ?_
      intro x _
      exact (abs_le.mp (abs_phi_le_one x)).1
    simpa [setIntegral_const] using hle
  have hcompl : gamma.real Badᶜ = 1 - gamma.real Bad := by
    have h1 := measureReal_add_measureReal_compl (μ := gamma) hBad_meas
    have huniv : gamma.real Set.univ = 1 := by simp [measureReal_def, measure_univ]
    linarith
  linarith

noncomputable def signedInt (f : X → ℝ) (σ : SignedMeasure X) : ℝ :=
  (∫ x, f x ∂σ.toJordanDecomposition.posPart) - (∫ x, f x ∂σ.toJordanDecomposition.negPart)

lemma signedInt_eq_sub_of_eq {f : X → ℝ} (hf_meas : Measurable f)
    (hf_bd : ∀ x, |f x| ≤ 1) {p q : Measure X} [IsFiniteMeasure p] [IsFiniteMeasure q]
    {σ : SignedMeasure X} (hσ : σ = p.toSignedMeasure - q.toSignedMeasure) :
    signedInt f σ = (∫ x, f x ∂p) - (∫ x, f x ∂q) := by
  let sp := σ.toJordanDecomposition.posPart
  let sn := σ.toJordanDecomposition.negPart
  have hsum_eq : p + sn = q + sp := by
    ext s hs
    have h1 : σ s = p.real s - q.real s := by
      rw [hσ, sub_apply, Measure.toSignedMeasure_apply_measurable hs,
        Measure.toSignedMeasure_apply_measurable hs]
    have h2 : σ s = sp.real s - sn.real s :=
      SignedMeasure.apply_eq_posPart_real_sub_negPart_real σ hs
    have hreal : (p + sn).real s = (q + sp).real s := by
      rw [measureReal_add_apply, measureReal_add_apply]
      linarith
    have hne1 : (p + sn) s ≠ ⊤ := measure_ne_top _ _
    have hne2 : (q + sp) s ≠ ⊤ := measure_ne_top _ _
    exact (ENNReal.toReal_eq_toReal_iff' hne1 hne2).mp hreal
  have hint : ∀ (ν : Measure X) [IsFiniteMeasure ν], Integrable f ν := fun ν _ =>
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using hf_bd x)
  have hadd := congrArg (fun ν => ∫ x, f x ∂ν) hsum_eq
  rw [integral_add_measure (hint p) (hint sn), integral_add_measure (hint q) (hint sp)] at hadd
  unfold signedInt
  linarith

lemma signedInt_add {f : X → ℝ} (hf_meas : Measurable f) (hf_bd : ∀ x, |f x| ≤ 1)
    (σ1 σ2 : SignedMeasure X) :
    signedInt f (σ1 + σ2) = signedInt f σ1 + signedInt f σ2 := by
  let p1 := σ1.toJordanDecomposition.posPart
  let n1 := σ1.toJordanDecomposition.negPart
  let p2 := σ2.toJordanDecomposition.posPart
  let n2 := σ2.toJordanDecomposition.negPart
  have hdecomp : σ1 + σ2 = (p1 + p2).toSignedMeasure - (n1 + n2).toSignedMeasure := by
    ext s hs
    simp only [add_apply, sub_apply, Measure.toSignedMeasure_apply_measurable hs]
    rw [measureReal_add_apply, measureReal_add_apply,
      SignedMeasure.apply_eq_posPart_real_sub_negPart_real σ1 hs,
      SignedMeasure.apply_eq_posPart_real_sub_negPart_real σ2 hs]
    dsimp only [p1, n1, p2, n2]
    ring
  have hint : ∀ (ν : Measure X) [IsFiniteMeasure ν], Integrable f ν := fun ν _ =>
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using hf_bd x)
  rw [signedInt_eq_sub_of_eq hf_meas hf_bd hdecomp,
    integral_add_measure (hint p1) (hint p2), integral_add_measure (hint n1) (hint n2)]
  unfold signedInt
  ring

lemma signedInt_sub {f : X → ℝ} (hf_meas : Measurable f) (hf_bd : ∀ x, |f x| ≤ 1)
    (σ1 σ2 : SignedMeasure X) :
    signedInt f (σ1 - σ2) = signedInt f σ1 - signedInt f σ2 := by
  let p1 := σ1.toJordanDecomposition.posPart
  let n1 := σ1.toJordanDecomposition.negPart
  let p2 := σ2.toJordanDecomposition.posPart
  let n2 := σ2.toJordanDecomposition.negPart
  have hdecomp : σ1 - σ2 = (p1 + n2).toSignedMeasure - (n1 + p2).toSignedMeasure := by
    ext s hs
    simp only [sub_apply, Measure.toSignedMeasure_apply_measurable hs]
    rw [measureReal_add_apply, measureReal_add_apply,
      SignedMeasure.apply_eq_posPart_real_sub_negPart_real σ1 hs,
      SignedMeasure.apply_eq_posPart_real_sub_negPart_real σ2 hs]
    dsimp only [p1, n1, p2, n2]
    ring
  have hint : ∀ (ν : Measure X) [IsFiniteMeasure ν], Integrable f ν := fun ν _ =>
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using hf_bd x)
  rw [signedInt_eq_sub_of_eq hf_meas hf_bd hdecomp,
    integral_add_measure (hint p1) (hint n2), integral_add_measure (hint n1) (hint p2)]
  unfold signedInt
  ring

lemma isFiniteMeasure_ofReal_smul (r : ℝ) (ν : Measure X) [IsFiniteMeasure ν] :
    IsFiniteMeasure (ENNReal.ofReal r • ν) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

lemma signedInt_smul {f : X → ℝ} (hf_meas : Measurable f) (hf_bd : ∀ x, |f x| ≤ 1)
    (c : ℝ) (σ : SignedMeasure X) :
    signedInt f (c • σ) = c * signedInt f σ := by
  let p := σ.toJordanDecomposition.posPart
  let n := σ.toJordanDecomposition.negPart
  by_cases hc : 0 ≤ c
  · have : IsFiniteMeasure (ENNReal.ofReal c • p) := isFiniteMeasure_ofReal_smul c p
    have : IsFiniteMeasure (ENNReal.ofReal c • n) := isFiniteMeasure_ofReal_smul c n
    have hdecomp : c • σ = (ENNReal.ofReal c • p).toSignedMeasure - (ENNReal.ofReal c • n).toSignedMeasure := by
      ext s hs
      rw [smul_apply, sub_apply, smul_eq_mul, Measure.toSignedMeasure_apply_measurable hs,
        Measure.toSignedMeasure_apply_measurable hs, measureReal_def, measureReal_def,
        Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
        ← measureReal_def, ← measureReal_def,
        SignedMeasure.apply_eq_posPart_real_sub_negPart_real σ hs]
      dsimp only [p, n]
      ring
    rw [signedInt_eq_sub_of_eq hf_meas hf_bd hdecomp, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hc, smul_eq_mul, smul_eq_mul]
    unfold signedInt
    ring
  · have hc' : 0 ≤ -c := by linarith
    have : IsFiniteMeasure (ENNReal.ofReal (-c) • n) := isFiniteMeasure_ofReal_smul (-c) n
    have : IsFiniteMeasure (ENNReal.ofReal (-c) • p) := isFiniteMeasure_ofReal_smul (-c) p
    have hdecomp : c • σ = (ENNReal.ofReal (-c) • n).toSignedMeasure - (ENNReal.ofReal (-c) • p).toSignedMeasure := by
      ext s hs
      rw [smul_apply, sub_apply, smul_eq_mul, Measure.toSignedMeasure_apply_measurable hs,
        Measure.toSignedMeasure_apply_measurable hs, measureReal_def, measureReal_def,
        Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc',
        ← measureReal_def, ← measureReal_def,
        SignedMeasure.apply_eq_posPart_real_sub_negPart_real σ hs]
      dsimp only [p, n]
      ring
    rw [signedInt_eq_sub_of_eq hf_meas hf_bd hdecomp, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hc', smul_eq_mul, smul_eq_mul]
    unfold signedInt
    ring

lemma abs_signedInt_le_tv {f : X → ℝ} (hf_meas : Measurable f) (hf_bd : ∀ x, |f x| ≤ 1)
    (σ : SignedMeasure X) : |signedInt f σ| ≤ tv σ := by
  let p := σ.toJordanDecomposition.posPart
  let n := σ.toJordanDecomposition.negPart
  have h1 : |∫ x, f x ∂p| ≤ p.real Set.univ := by
    calc |∫ x, f x ∂p|
        ≤ ∫ x, |f x| ∂p := abs_integral_le_integral_abs
      _ ≤ ∫ _, (1 : ℝ) ∂p := by
          refine integral_mono ?_ (integrable_const 1) hf_bd
          exact (Integrable.of_bound hf_meas.aestronglyMeasurable 1
            (ae_of_all _ fun x => by simpa using hf_bd x)).abs
      _ = p.real Set.univ := by simp
  have h2 : |∫ x, f x ∂n| ≤ n.real Set.univ := by
    calc |∫ x, f x ∂n|
        ≤ ∫ x, |f x| ∂n := abs_integral_le_integral_abs
      _ ≤ ∫ _, (1 : ℝ) ∂n := by
          refine integral_mono ?_ (integrable_const 1) hf_bd
          exact (Integrable.of_bound hf_meas.aestronglyMeasurable 1
            (ae_of_all _ fun x => by simpa using hf_bd x)).abs
      _ = n.real Set.univ := by simp
  calc |signedInt f σ|
      = |(∫ x, f x ∂p) - (∫ x, f x ∂n)| := rfl
    _ ≤ |∫ x, f x ∂p| + |∫ x, f x ∂n| := abs_sub _ _
    _ ≤ p.real Set.univ + n.real Set.univ := add_le_add h1 h2
    _ = tv σ := by
        unfold tv SignedMeasure.totalVariation
        rw [measureReal_add_apply]

lemma translate_toSignedMeasure_pos (ν : Measure X) [IsFiniteMeasure ν] (h : H) :
    translate h ν.toSignedMeasure = (ν.map (fun x => x + h.val)).toSignedMeasure := by
  have hm : Measurable (fun x : X => x + h.val) := measurable_add_const_X h.val
  have : IsFiniteMeasure (ν.map (fun x => x + h.val)) := Measure.isFiniteMeasure_map ν _
  ext s hs
  rw [translate, VectorMeasure.map_apply _ hm hs,
    Measure.toSignedMeasure_apply_measurable (hm hs),
    Measure.toSignedMeasure_apply_measurable hs,
    measureReal_def, measureReal_def, Measure.map_apply hm hs]

lemma signedInt_phi_translate_mu (h : H) : signedInt phi (translate h mu) = 0 := by
  have hm : Measurable (fun x : X => x + h.val) := measurable_add_const_X h.val
  have : IsFiniteMeasure (mPos.map (fun x => x + h.val)) := Measure.isFiniteMeasure_map mPos _
  rw [mu, translate_toSignedMeasure_pos mPos h]
  have hpos := toJordanDecomposition_toSignedMeasure_pos (mPos.map (fun x => x + h.val))
  rw [signedInt, hpos.1, hpos.2, integral_zero_measure, sub_zero]
  rw [integral_map hm.aemeasurable measurable_phi.aestronglyMeasurable]
  have hcomp_meas : Measurable (fun x : X => phi (x + h.val)) := measurable_phi.comp hm
  have hint_m : ∀ (ν : Measure X) [IsFiniteMeasure ν], Integrable (fun x : X => phi (x + h.val)) ν :=
    fun ν _ => Integrable.of_bound hcomp_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa using abs_phi_le_one (x + h.val))
  rw [mPos, integral_add_measure (hint_m gamma) (hint_m mSum)]
  rw [mSum, integral_sum_measure (hint_m mSum)]
  set I0 : ℝ := ∫ x, phi (x + h.val) ∂gamma
  have hterm : ∀ n : ℕ, ∫ x, phi (x + h.val) ∂(ENNReal.ofReal (wt n) • shiftedGamma n) =
      -(wt n * I0) := by
    intro n
    rw [integral_smul_measure, ENNReal.toReal_ofReal (wt_nonneg n), smul_eq_mul]
    rw [shiftedGamma, integral_map (measurable_add_shiftVec n).aemeasurable
      hcomp_meas.aestronglyMeasurable]
    have hpt : ∀ x : X, phi (x + shiftVec n + h.val) = - phi (x + h.val) := by
      intro x
      have hcomm : x + shiftVec n + h.val = (x + h.val) + shiftVec n := by abel
      rw [hcomm, phi_add_shiftVec n (x + h.val)]
    simp_rw [hpt, integral_neg]
    ring
  simp_rw [hterm, tsum_neg, tsum_mul_right, tsum_wt, one_mul]
  ring

lemma signedInt_phi_zero_on_span {ρ : SignedMeasure X} (hρ : ρ ∈ shiftedSpan mu) :
    signedInt phi ρ = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hρ
  · rintro _ ⟨h, rfl⟩
    exact signedInt_phi_translate_mu h
  · simp [signedInt, SignedMeasure.toJordanDecomposition_zero]
  · intro x y _ _ hx hy
    rw [signedInt_add measurable_phi abs_phi_le_one, hx, hy, add_zero]
  · intro c x _ hx
    rw [signedInt_smul measurable_phi abs_phi_le_one, hx, mul_zero]

lemma not_denseShifts_mu : ¬ DenseShifts mu := by
  intro hdense
  let nu : SignedMeasure X := gamma.toSignedMeasure
  have hnu_ac : nu.totalVariation ≪ gamma := by
    rw [totalVariation_toSignedMeasure_pos gamma]
  rcases hdense nu hnu_ac (1 / 2) (by norm_num) with ⟨ρ, hρ, htv⟩
  have h1 : signedInt phi (nu - ρ) = ∫ x, phi x ∂gamma := by
    rw [signedInt_sub measurable_phi abs_phi_le_one, signedInt_phi_zero_on_span hρ, sub_zero]
    have hpos := toJordanDecomposition_toSignedMeasure_pos gamma
    simp [signedInt, nu, hpos.1, hpos.2]
  have h2 : (2 / 3 : ℝ) ≤ tv (nu - ρ) := by
    calc (2 / 3 : ℝ)
        ≤ ∫ x, phi x ∂gamma := integral_phi_gamma_ge
      _ ≤ |∫ x, phi x ∂gamma| := le_abs_self _
      _ = |signedInt phi (nu - ρ)| := by rw [h1]
      _ ≤ tv (nu - ρ) := abs_signedInt_le_tv measurable_phi abs_phi_le_one (nu - ρ)
  linarith

/-! ### Section 4: Kolmogorov maximal inequality, pairing a.e. convergence, and UniformNonvanishing mu -/

lemma integral_prod_pi_split {M : ℕ} (k : ℕ)
    (g1 : (Π _ : {i : Fin M // i.1 < k}, ℝ) → ℝ)
    (g2 : (Π _ : {i : Fin M // ¬ (i.1 < k)}, ℝ) → ℝ) :
    ∫ y : Fin M → ℝ,
      g1 (fun i => y i.1) * g2 (fun i => y i.1) ∂Measure.pi (fun _ : Fin M => gaussianReal 0 1) =
    (∫ y1, g1 y1 ∂Measure.pi (fun _ => gaussianReal 0 1)) *
      (∫ y2, g2 y2 ∂Measure.pi (fun _ => gaussianReal 0 1)) := by
  let p : Fin M → Prop := fun i => i.1 < k
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin M => gaussianReal 0 1) p
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M => ℝ) p
  have hcomp := hmp.integral_comp e.measurableEmbedding
    (fun z : (Π _ : {i : Fin M // p i}, ℝ) × (Π _ : {i : Fin M // ¬ p i}, ℝ) => g1 z.1 * g2 z.2)
  change ∫ y : Fin M → ℝ, g1 (e y).1 * g2 (e y).2 ∂Measure.pi (fun _ : Fin M => gaussianReal 0 1) = _
  rw [hcomp]
  exact integral_prod_mul g1 g2

lemma integral_coord_pi {ι : Type*} [Fintype ι] (i : ι) :
    ∫ y : ι → ℝ, y i ∂Measure.pi (fun _ : ι => gaussianReal 0 1) = 0 := by
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
  have h := integral_map (μ := Measure.pi (fun _ : ι => gaussianReal 0 1))
    hmp.measurable.aemeasurable (f := fun t : ℝ => t) aestronglyMeasurable_id
  rw [hmp.map_eq, integral_id_gaussianReal] at h
  exact h.symm

lemma integral_coord_sq_pi {ι : Type*} [Fintype ι] (i : ι) :
    ∫ y : ι → ℝ, (y i) ^ 2 ∂Measure.pi (fun _ : ι => gaussianReal 0 1) = 1 := by
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
  have h := integral_map (μ := Measure.pi (fun _ : ι => gaussianReal 0 1))
    hmp.measurable.aemeasurable (f := fun t : ℝ => t ^ 2) (by fun_prop)
  rw [hmp.map_eq] at h
  have hvar : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
  have hsq : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
    simp only [id_eq, integral_id_gaussianReal, zero_pow two_ne_zero, sub_zero] at hvar
    simpa [Pi.pow_apply] using hvar
  rw [← h, hsq]

lemma integrable_coord_pi {ι : Type*} [Fintype ι] (i : ι) :
    Integrable (fun y : ι → ℝ => y i) (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
  exact ((memLp_id_gaussianReal 1).comp_measurePreserving hmp).integrable le_rfl

lemma integral_coord_mul_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    ∫ y : ι → ℝ, y i * y j ∂Measure.pi (fun _ : ι => gaussianReal 0 1) = 0 := by
  let p : ι → Prop := fun k => k = i
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : ι => gaussianReal 0 1) p
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  let g1 : (Π _ : {k : ι // p k}, ℝ) → ℝ := fun z => z ⟨i, rfl⟩
  let g2 : (Π _ : {k : ι // ¬ p k}, ℝ) → ℝ := fun z => z ⟨j, hij.symm⟩
  have hcomp := hmp.integral_comp e.measurableEmbedding
    (fun z : (Π _ : {k : ι // p k}, ℝ) × (Π _ : {k : ι // ¬ p k}, ℝ) => g1 z.1 * g2 z.2)
  change ∫ y : ι → ℝ, g1 (e y).1 * g2 (e y).2 ∂Measure.pi (fun _ : ι => gaussianReal 0 1) = 0
  rw [hcomp, integral_prod_mul g1 g2]
  refine mul_eq_zero_of_left ?_ _
  dsimp only [g1]
  convert integral_coord_pi (⟨i, rfl⟩ : {k : ι // p k})
  rfl

lemma kolmogorov_max_fin (M : ℕ) (a : Fin M → ℝ) (ε : ℝ) (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin M => gaussianReal 0 1)).real
      {y : Fin M → ℝ | ∃ k : Fin (M + 1), ε ≤ |∑ j : Fin M, if j.1 < k.1 then a j * y j else 0|} ≤
    (∑ j : Fin M, (a j) ^ 2) / ε ^ 2 := by
  let μ := Measure.pi (fun _ : Fin M => gaussianReal 0 1)
  let T : ℕ → (Fin M → ℝ) → ℝ := fun k y => ∑ j : Fin M, if j.1 < k then a j * y j else 0
  have hT_meas : ∀ k, Measurable (T k) := fun k =>
    Finset.measurable_sum Finset.univ fun j _ =>
      if h : j.1 < k then by simp only [h, ↓reduceIte]; exact measurable_const.mul (measurable_pi_apply j)
      else by simp only [h, ↓reduceIte]; exact measurable_const
  let E : Fin (M + 1) → Set (Fin M → ℝ) := fun k =>
    {y | ε ≤ |T k.1 y| ∧ ∀ l : ℕ, l < k.1 → |T l y| < ε}
  have hE_meas : ∀ k, MeasurableSet (E k) := by
    intro k
    have hEq : E k = {y | ε ≤ |T k.1 y|} ∩ ⋂ l : ℕ, ⋂ (_ : l < k.1), {y | |T l y| < ε} := by
      ext y; simp [E]
    rw [hEq]
    refine (measurableSet_le measurable_const (measurable_abs.comp (hT_meas k.1))).inter ?_
    refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt (measurable_abs.comp (hT_meas l)) measurable_const
  have hE_disj : Pairwise (fun k1 k2 : Fin (M + 1) => Disjoint (E k1) (E k2)) := by
    intro k1 k2 hne
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · linarith [hy1.1, hy2.2 k1.1 hlt]
    · linarith [hy2.1, hy1.2 k2.1 hgt]
  have hUnion : {y : Fin M → ℝ | ∃ k : Fin (M + 1), ε ≤ |T k.1 y|} = ⋃ k : Fin (M + 1), E k := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    constructor
    · rintro ⟨k, hk⟩
      classical
      have hex : ∃ n : ℕ, n ≤ M ∧ ε ≤ |T n y| := ⟨k.1, Nat.lt_succ_iff.mp k.2, hk⟩
      let n0 := Nat.find hex
      have hn0 : n0 ≤ M ∧ ε ≤ |T n0 y| := Nat.find_spec hex
      refine ⟨⟨n0, Nat.lt_succ_of_le hn0.1⟩, hn0.2, fun l hl => ?_⟩
      by_contra hge
      exact Nat.find_min hex hl ⟨by omega, not_lt.mp hge⟩
    · rintro ⟨k, hk, _⟩
      exact ⟨k, hk⟩
  have hTM_sq_int : Integrable (fun y => (T M y) ^ 2) μ := by
    have hmem : MemLp (T M) 2 μ := by
      refine memLp_finsetSum Finset.univ fun j _ => ?_
      have hj : j.1 < M := j.2
      simp only [hj, ↓reduceIte]
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin M => gaussianReal 0 1) j
      exact ((memLp_id_gaussianReal 2).comp_measurePreserving hmp).const_mul (a j)
    simpa [pow_two] using hmem.integrable_sq
  have hTM_sq_val : ∫ y, (T M y) ^ 2 ∂μ = ∑ j : Fin M, (a j) ^ 2 := by
    have hTM : ∀ y, (T M y) ^ 2 = ∑ i : Fin M, ∑ j : Fin M, (a i * y i) * (a j * y j) := fun y => by
      have h1 : T M y = ∑ j : Fin M, a j * y j := by simp [T, Fin.is_lt]
      rw [h1, sq, Finset.sum_mul_sum]
    simp_rw [hTM]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum]
      · rw [Finset.sum_eq_single i]
        · have hEq : (fun y : Fin M → ℝ => (a i * y i) * (a i * y i)) =
              fun y => (a i) ^ 2 * (y i) ^ 2 := by ext y; ring
          rw [hEq, integral_const_mul, integral_coord_sq_pi i, mul_one]
        · intro j _ hji
          have hEq : (fun y : Fin M → ℝ => (a i * y i) * (a j * y j)) =
              fun y => (a i * a j) * (y i * y j) := by ext y; ring
          rw [hEq, integral_const_mul, integral_coord_mul_pi hji.symm, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro j _
        have hEq : (fun y : Fin M → ℝ => (a i * y i) * (a j * y j)) =
            fun y => (a i * a j) * (y i * y j) := by ext y; ring
        rw [hEq]
        refine Integrable.const_mul ?_ _
        have h1 : MemLp (fun y : Fin M → ℝ => y i) 2 μ :=
          (memLp_id_gaussianReal 2).comp_measurePreserving
            (MeasureTheory.measurePreserving_eval (fun _ : Fin M => gaussianReal 0 1) i)
        have h2 : MemLp (fun y : Fin M → ℝ => y j) 2 μ :=
          (memLp_id_gaussianReal 2).comp_measurePreserving
            (MeasureTheory.measurePreserving_eval (fun _ : Fin M => gaussianReal 0 1) j)
        exact h1.integrable_mul h2
    · intro i _
      refine integrable_finsetSum Finset.univ fun j _ => ?_
      have h1 : MemLp (fun y : Fin M → ℝ => a i * y i) 2 μ :=
        ((memLp_id_gaussianReal 2).comp_measurePreserving
          (MeasureTheory.measurePreserving_eval (fun _ : Fin M => gaussianReal 0 1) i)).const_mul _
      have h2 : MemLp (fun y : Fin M → ℝ => a j * y j) 2 μ :=
        ((memLp_id_gaussianReal 2).comp_measurePreserving
          (MeasureTheory.measurePreserving_eval (fun _ : Fin M => gaussianReal 0 1) j)).const_mul _
      exact h1.integrable_mul h2
  have hEk_le : ∀ k : Fin (M + 1), ε ^ 2 * μ.real (E k) ≤ ∫ y in E k, (T M y) ^ 2 ∂μ := by
    intro k
    let Dk : (Fin M → ℝ) → ℝ := fun y => T M y - T k.1 y
    have hTk_mem : MemLp (T k.1) 2 μ := by
      refine memLp_finsetSum Finset.univ fun j _ => ?_
      by_cases hj : j.1 < k.1
      · simp only [hj, ↓reduceIte]
        exact ((memLp_id_gaussianReal 2).comp_measurePreserving
          (MeasureTheory.measurePreserving_eval (fun _ : Fin M => gaussianReal 0 1) j)).const_mul _
      · simp only [hj, ↓reduceIte]
        exact memLp_const 0
    have hDk_mem : MemLp Dk 2 μ := by
      have hTM_mem : MemLp (T M) 2 μ := by
        refine memLp_finsetSum Finset.univ fun j _ => ?_
        simp only [j.2, ↓reduceIte]
        exact ((memLp_id_gaussianReal 2).comp_measurePreserving
          (MeasureTheory.measurePreserving_eval (fun _ : Fin M => gaussianReal 0 1) j)).const_mul _
      exact hTM_mem.sub hTk_mem
    have hcross : ∫ y in E k, T k.1 y * Dk y ∂μ = 0 := by
      rw [← integral_indicator (hE_meas k)]
      let T' : ℕ → (Π i : {i : Fin M // i.1 < k.1}, ℝ) → ℝ := fun l z1 =>
        ∑ i : {i : Fin M // i.1 < k.1}, if i.1.1 < l then a i.1 * z1 i else 0
      let E1 : Set (Π i : {i : Fin M // i.1 < k.1}, ℝ) :=
        {z1 | ε ≤ |T' k.1 z1| ∧ ∀ l : ℕ, l < k.1 → |T' l z1| < ε}
      let g1 : (Π i : {i : Fin M // i.1 < k.1}, ℝ) → ℝ := E1.indicator (T' k.1)
      let g2 : (Π i : {i : Fin M // ¬ (i.1 < k.1)}, ℝ) → ℝ :=
        fun z2 => ∑ i : {i : Fin M // ¬ (i.1 < k.1)}, a i.1 * z2 i
      have hT'_eq : ∀ (l : ℕ) (_ : l ≤ k.1) (y : Fin M → ℝ), T l y = T' l (fun i => y i.1) := by
        intro l hl y
        unfold T T'
        have hsub : ∑ j : Fin M, (if j.1 < l then a j * y j else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 < k.1),
              (if j.1 < l then a j * y j else 0) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro j _ hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hjl : ¬ (j.1 < l) := by omega
          simp [hjl]
        rw [hsub]
        refine Finset.sum_bij (fun j hj => (⟨j, (Finset.mem_filter.mp hj).2⟩ : {i : Fin M // i.1 < k.1}))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
          (fun _ _ => rfl)
      have hDk_eq : ∀ y : Fin M → ℝ, Dk y = g2 (fun i => y i.1) := by
        intro y
        unfold Dk T g2
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ j : Fin M,
            (if j.1 < M then a j * y j else 0) - (if j.1 < k.1 then a j * y j else 0) =
            if ¬ (j.1 < k.1) then a j * y j else 0 := by
          intro j
          by_cases hjk : j.1 < k.1 <;> simp [j.2, hjk]
        simp_rw [hpt, ← Finset.sum_filter]
        refine Finset.sum_bij (fun j hj => (⟨j, (Finset.mem_filter.mp hj).2⟩ : {i : Fin M // ¬ (i.1 < k.1)}))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
          (fun _ _ => rfl)
      have hprod_eq : ∀ y : Fin M → ℝ,
          (E k).indicator (fun y => T k.1 y * Dk y) y =
          g1 (fun i => y i.1) * g2 (fun i => y i.1) := by
        intro y
        have hmem : y ∈ E k ↔ (fun i : {i : Fin M // i.1 < k.1} => y i.1) ∈ E1 := by
          simp only [E, E1, Set.mem_ofPred_eq, hT'_eq k.1 le_rfl y]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun l hl => by rw [← hT'_eq l hl.le y]; exact h2 l hl⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun l hl => by rw [hT'_eq l hl.le y]; exact h2 l hl⟩
        by_cases hy : y ∈ E k
        · have hy1 := hmem.mp hy
          simp [g1, hy, hy1, hT'_eq k.1 le_rfl y, hDk_eq y]
        · have hy1 : (fun i : {i : Fin M // i.1 < k.1} => y i.1) ∉ E1 := fun h => hy (hmem.mpr h)
          simp [g1, hy, hy1]
      simp_rw [hprod_eq]
      rw [integral_prod_pi_split k.1 g1 g2]
      have hg2_zero : ∫ z2, g2 z2 ∂Measure.pi (fun _ : {i : Fin M // ¬ (i.1 < k.1)} => gaussianReal 0 1) = 0 := by
        rw [integral_finsetSum Finset.univ fun i _ => (integrable_coord_pi i).const_mul (a i.1)]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [integral_const_mul, integral_coord_pi i, mul_zero]
      rw [hg2_zero, mul_zero]
    have hexpand : ∀ y, (T M y) ^ 2 = (T k.1 y) ^ 2 + 2 * (T k.1 y * Dk y) + (Dk y) ^ 2 := by
      intro y; dsimp only [Dk]; ring
    have hTk_sq_int : Integrable (fun y => (T k.1 y) ^ 2) μ := by
      simpa [pow_two] using hTk_mem.integrable_sq
    have hDk_sq_int : Integrable (fun y => (Dk y) ^ 2) μ := by
      simpa [pow_two] using hDk_mem.integrable_sq
    have hle1 : ∫ y in E k, (T k.1 y) ^ 2 ∂μ ≤ ∫ y in E k, (T M y) ^ 2 ∂μ := by
      have hint1 : IntegrableOn (fun y => (T k.1 y) ^ 2) (E k) μ := hTk_sq_int.integrableOn
      have hint2 : IntegrableOn (fun y => 2 * (T k.1 y * Dk y)) (E k) μ :=
        ((hTk_mem.integrable_mul hDk_mem).const_mul 2).integrableOn
      have hint12 : IntegrableOn (fun y => (T k.1 y) ^ 2 + 2 * (T k.1 y * Dk y)) (E k) μ :=
        hint1.add hint2
      have hint3 : IntegrableOn (fun y => (Dk y) ^ 2) (E k) μ := hDk_sq_int.integrableOn
      have h3_nn : 0 ≤ ∫ y in E k, (Dk y) ^ 2 ∂μ :=
        setIntegral_nonneg (hE_meas k) fun y _ => sq_nonneg _
      have h2_zero : ∫ y in E k, 2 * (T k.1 y * Dk y) ∂μ = 0 := by
        rw [integral_const_mul, hcross, mul_zero]
      simp_rw [hexpand]
      rw [integral_add hint12 hint3, integral_add hint1 hint2, h2_zero, add_zero]
      linarith
    have hle0 : ε ^ 2 * μ.real (E k) ≤ ∫ y in E k, (T k.1 y) ^ 2 ∂μ := by
      have h1 : ∫ _ in E k, ε ^ 2 ∂μ ≤ ∫ y in E k, (T k.1 y) ^ 2 ∂μ := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          hTk_sq_int.integrableOn (hE_meas k) ?_
        intro y hy
        have habs : ε ≤ |T k.1 y| := hy.1
        nlinarith [sq_abs (T k.1 y)]
      simpa [setIntegral_const, mul_comm] using h1
    exact hle0.trans hle1
  have hsum_le : ε ^ 2 * μ.real (⋃ k : Fin (M + 1), E k) ≤ ∑ j : Fin M, (a j) ^ 2 := by
    have hmeas_union : μ.real (⋃ k : Fin (M + 1), E k) = ∑ k : Fin (M + 1), μ.real (E k) := by
      rw [measureReal_def, measure_iUnion hE_disj hE_meas, tsum_fintype,
        ENNReal.toReal_sum fun k _ => measure_ne_top _ _]
      rfl
    have hint_union : ∑ k : Fin (M + 1), ∫ y in E k, (T M y) ^ 2 ∂μ =
        ∫ y in ⋃ k : Fin (M + 1), E k, (T M y) ^ 2 ∂μ := by
      rw [integral_iUnion_fintype hE_meas hE_disj (fun _ => hTM_sq_int.integrableOn)]
    calc ε ^ 2 * μ.real (⋃ k : Fin (M + 1), E k)
        = ∑ k : Fin (M + 1), ε ^ 2 * μ.real (E k) := by rw [hmeas_union, Finset.mul_sum]
      _ ≤ ∑ k : Fin (M + 1), ∫ y in E k, (T M y) ^ 2 ∂μ :=
          Finset.sum_le_sum fun k _ => hEk_le k
      _ = ∫ y in ⋃ k : Fin (M + 1), E k, (T M y) ^ 2 ∂μ := hint_union
      _ ≤ ∫ y, (T M y) ^ 2 ∂μ :=
          setIntegral_le_integral hTM_sq_int (ae_of_all _ fun y => sq_nonneg _)
      _ = ∑ j : Fin M, (a j) ^ 2 := hTM_sq_val
  rw [hUnion, le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
  exact hsum_le

lemma measurePreserving_shiftProj (N M : ℕ) :
    MeasurePreserving (fun (x : X) (j : Fin M) => x (N + j.1))
      gamma (Measure.pi fun _ : Fin M => gaussianReal 0 1) := by
  let f : Fin M ↪ ℕ := ⟨fun j => N + j.1, fun j1 j2 h => Fin.ext (by dsimp only at h; omega)⟩
  let s : Finset ℕ := Finset.univ.map f
  let eqv : s ≃ Fin M :=
    (Equiv.ofBijective (fun j : Fin M => (⟨N + j.1, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ : s))
      ⟨fun j1 j2 h => Fin.ext (by
          have h1 : N + j1.1 = N + j2.1 := congrArg Subtype.val h
          omega),
       fun ⟨k, hk⟩ => by
         rcases Finset.mem_map.mp hk with ⟨j, _, rfl⟩
         exact ⟨j, rfl⟩⟩).symm
  let e : (Π _ : s, ℝ) ≃ᵐ (Fin M → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin M => ℝ) eqv
  have hproj_eq : (fun (x : X) (j : Fin M) => x (N + j.1)) = e ∘ s.restrict := by
    ext x j
    have h1 : e (s.restrict x) (eqv (eqv.symm j)) = s.restrict x (eqv.symm j) :=
      Equiv.piCongrLeft_apply_apply (fun _ : Fin M => ℝ) eqv (s.restrict x) (eqv.symm j)
    rw [eqv.apply_symm_apply] at h1
    exact h1.symm
  have hmp1 : MeasurePreserving s.restrict gamma (Measure.pi fun _ : s => gaussianReal 0 1) :=
    ⟨Finset.measurable_restrict s,
      Measure.infinitePi_map_restrict (μ := fun _ : ℕ => gaussianReal 0 1) (I := s)⟩
  have hmp2 : MeasurePreserving e (Measure.pi fun _ : s => gaussianReal 0 1)
      (Measure.pi fun _ : Fin M => gaussianReal 0 1) := by
    simpa [e] using MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin M => gaussianReal 0 1) eqv
  rw [hproj_eq]
  exact hmp2.comp hmp1

lemma pairing_ae_tendsto (ξ : H) :
    ∀ᵐ x ∂gamma, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, x n * ξ.val n) atTop (nhds (pairing x ξ)) := by
  let S : ℕ → X → ℝ := fun N x => ∑ n ∈ Finset.range N, x n * ξ.val n
  have htail_bound : ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      gamma {x : X | ∃ k ≥ N, ε ≤ |S k x - S N x|} ≤
        ENNReal.ofReal ((∑' j : ℕ, (ξ.val (N + j)) ^ 2) / ε ^ 2) := by
    intro N ε hε
    let A : ℕ → Set X := fun M => {x : X | ∃ k : Fin (M + 1), ε ≤ |S (N + k.1) x - S N x|}
    have hmono : Monotone A := by
      intro M1 M2 hM x ⟨k, hk⟩
      exact ⟨⟨k.1, by omega⟩, hk⟩
    have hunion : {x : X | ∃ k ≥ N, ε ≤ |S k x - S N x|} = ⋃ M : ℕ, A M := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
      constructor
      · rintro ⟨k, hkN, hk⟩
        refine ⟨k - N, ⟨k - N, Nat.lt_succ_self _⟩, ?_⟩
        rwa [Nat.add_sub_of_le hkN]
      · rintro ⟨M, k, hk⟩
        exact ⟨N + k.1, Nat.le_add_right N k.1, hk⟩
    rw [hunion, hmono.measure_iUnion]
    refine iSup_le fun M => ?_
    let proj : X → (Fin M → ℝ) := fun x j => x (N + j.1)
    have hproj_mp := measurePreserving_shiftProj N M
    let B : Set (Fin M → ℝ) :=
      {y | ∃ k : Fin (M + 1), ε ≤ |∑ j : Fin M, if j.1 < k.1 then ξ.val (N + j.1) * y j else 0|}
    have hB_meas : MeasurableSet B := by
      have hBEq : B = ⋃ k : Fin (M + 1),
          {y : Fin M → ℝ | ε ≤ |∑ j : Fin M, if j.1 < k.1 then ξ.val (N + j.1) * y j else 0|} := by
        ext y; simp [B]
      rw [hBEq]
      refine MeasurableSet.iUnion fun k => ?_
      have hTm : Measurable (fun y : Fin M → ℝ =>
          ∑ j : Fin M, if j.1 < k.1 then ξ.val (N + j.1) * y j else 0) :=
        Finset.measurable_sum Finset.univ fun j _ =>
          if h : j.1 < k.1 then by simp only [h, ↓reduceIte]; exact measurable_const.mul (measurable_pi_apply j)
          else by simp only [h, ↓reduceIte]; exact measurable_const
      exact measurableSet_le measurable_const (measurable_abs.comp hTm)
    have hpre : proj ⁻¹' B = A M := by
      ext x
      simp only [Set.mem_preimage, B, A, Set.mem_ofPred_eq, proj]
      refine exists_congr fun k => ?_
      have hdiff : S (N + k.1) x - S N x =
          ∑ j : Fin M, if j.1 < k.1 then ξ.val (N + j.1) * x (N + j.1) else 0 := by
        unfold S
        rw [Finset.sum_range_add, add_sub_cancel_left]
        have hkM : k.1 ≤ M := Nat.lt_succ_iff.mp k.2
        symm
        calc ∑ j : Fin M, (if j.1 < k.1 then ξ.val (N + j.1) * x (N + j.1) else 0)
            = ∑ j ∈ Finset.range M, (if j < k.1 then ξ.val (N + j) * x (N + j) else 0) := by
              rw [Finset.sum_fin_eq_sum_range]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjM : j < M := Finset.mem_range.mp hj
              simp [hjM]
          _ = ∑ j ∈ Finset.range k.1, ξ.val (N + j) * x (N + j) := by
              rw [← Finset.sum_filter]
              have hfilt : (Finset.range M).filter (fun j => j < k.1) = Finset.range k.1 := by
                ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
              rw [hfilt]
          _ = ∑ j ∈ Finset.range k.1, x (N + j) * ξ.val (N + j) := by
              refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hdiff]
    rw [← hpre, hproj_mp.measure_preimage hB_meas.nullMeasurableSet]
    have hkol := kolmogorov_max_fin M (fun j : Fin M => ξ.val (N + j.1)) ε hε
    have hsum_le : ∑ j : Fin M, (ξ.val (N + j.1)) ^ 2 ≤ ∑' j : ℕ, (ξ.val (N + j)) ^ 2 := by
      have hs : Summable (fun j : ℕ => (ξ.val (N + j)) ^ 2) :=
        ((summable_nat_add_iff N).mpr ξ.2).congr fun j => by rw [add_comm]
      rw [Finset.sum_fin_eq_sum_range]
      have hEq : ∑ j ∈ Finset.range M, (if h : j < M then (ξ.val (N + j)) ^ 2 else 0) =
          ∑ j ∈ Finset.range M, (ξ.val (N + j)) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
      rw [hEq]
      exact hs.sum_le_tsum (Finset.range M) (fun j _ => sq_nonneg _)
    have hfin : (Measure.pi (fun _ : Fin M => gaussianReal 0 1)) B ≤
        ENNReal.ofReal ((∑' j : ℕ, (ξ.val (N + j)) ^ 2) / ε ^ 2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      exact hkol.trans (div_le_div_of_nonneg_right hsum_le (sq_nonneg ε))
    exact hfin
  have hzero_m : ∀ m : ℕ,
      gamma (⋂ N : ℕ, {x : X | ∃ k ≥ N, (1 : ℝ) / ((m : ℝ) + 1) ≤ |S k x - S N x|}) = 0 := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hle : ∀ N : ℕ,
        gamma (⋂ N' : ℕ, {x : X | ∃ k ≥ N', ε ≤ |S k x - S N' x|}) ≤
          ENNReal.ofReal ((∑' j : ℕ, (ξ.val (N + j)) ^ 2) / ε ^ 2) := by
      intro N
      exact (measure_mono (Set.iInter_subset _ N)).trans (htail_bound N ε hε)
    have htend : Tendsto (fun N : ℕ => ENNReal.ofReal ((∑' j : ℕ, (ξ.val (N + j)) ^ 2) / ε ^ 2))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => ∑' j : ℕ, (ξ.val (N + j)) ^ 2) atTop (nhds 0) :=
        (tendsto_sum_nat_add (fun n => (ξ.val n) ^ 2)).congr fun N => by
          congr 1; ext j; rw [add_comm]
      have h2 : Tendsto (fun N : ℕ => (∑' j : ℕ, (ξ.val (N + j)) ^ 2) / ε ^ 2) atTop (nhds 0) := by
        simpa using h1.div_const (ε ^ 2)
      have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using h3
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) bot_le
  have hnull : gamma (⋃ m : ℕ, ⋂ N : ℕ, {x : X | ∃ k ≥ N, (1 : ℝ) / ((m : ℝ) + 1) ≤ |S k x - S N x|}) = 0 :=
    measure_iUnion_null hzero_m
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hnull
  by_contra hnot
  apply hx
  have hcauchy : CauchySeq (fun N => S N x) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    rcases exists_nat_one_div_lt (show 0 < δ / 2 by linarith) with ⟨m, hm⟩
    have hnot_m : x ∉ ⋂ N : ℕ, {x : X | ∃ k ≥ N, (1 : ℝ) / ((m : ℝ) + 1) ≤ |S k x - S N x|} :=
      fun h => hnot (Set.mem_iUnion.mpr ⟨m, h⟩)
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_exists] at hnot_m
    rcases hnot_m with ⟨N, hN⟩
    refine ⟨N, fun k hk l hl => ?_⟩
    have h1 : |S k x - S N x| < 1 / ((m : ℝ) + 1) := not_le.mp fun hge => hN k ⟨hk, hge⟩
    have h2 : |S l x - S N x| < 1 / ((m : ℝ) + 1) := not_le.mp fun hge => hN l ⟨hl, hge⟩
    rw [Real.dist_eq]
    calc |S k x - S l x|
        = |(S k x - S N x) - (S l x - S N x)| := by ring_nf
      _ ≤ |S k x - S N x| + |S l x - S N x| := abs_sub _ _
      _ < 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := add_lt_add h1 h2
      _ < δ := by linarith
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨L, hL⟩
  have hlim : pairing x ξ = L := hL.limUnder_eq
  rw [hlim]
  exact hL

lemma integral_fin_prod_char_pi : ∀ (N : ℕ) (a : Fin N → ℝ),
    ∫ y : Fin N → ℝ, (∏ j : Fin N, Complex.exp (Complex.I * ((y j * a j : ℝ) : ℂ)))
      ∂Measure.pi (fun _ : Fin N => gaussianReal 0 1) =
    ∏ j : Fin N, Complex.exp (-((a j : ℂ) ^ 2) / 2)
  | 0, a => by
    simp
  | N + 1, a => by
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (N + 1) => gaussianReal 0 1) 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
    let g1 : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((t * a 0 : ℝ) : ℂ))
    let g2 : (Fin N → ℝ) → ℂ := fun z =>
      ∏ j : Fin N, Complex.exp (Complex.I * ((z j * a j.succ : ℝ) : ℂ))
    have hcomp := hmp.integral_comp e.measurableEmbedding
      (fun z : ℝ × (Fin N → ℝ) => g1 z.1 * g2 z.2)
    have hpt : ∀ y : Fin (N + 1) → ℝ,
        (∏ j : Fin (N + 1), Complex.exp (Complex.I * ((y j * a j : ℝ) : ℂ))) =
        g1 (e y).1 * g2 (e y).2 := by
      intro y
      simp only [g1, g2, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]
      rfl
    simp_rw [hpt]
    rw [hcomp, integral_prod_mul g1 g2, integral_fin_prod_char_pi N (fun j => a j.succ),
      Fin.prod_univ_succ]
    congr 1
    have hchar := charFun_gaussianReal (μ := 0) (v := 1) (a 0)
    rw [charFun_apply_real] at hchar
    have h1 : ∀ t : ℝ, g1 t = Complex.exp ((a 0 : ℂ) * (t : ℂ) * Complex.I) := by
      intro t
      dsimp only [g1]
      push_cast
      congr 1
      ring
    simp_rw [h1]
    rw [hchar]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub]
    congr 1
    ring

lemma integral_character_gamma (ξ : H) :
    ∫ x, character ξ x ∂gamma = Complex.exp (-((hNorm ξ : ℂ) ^ 2) / 2) := by
  let F : ℕ → X → ℂ := fun N x =>
    Complex.exp (Complex.I * ((∑ n ∈ Finset.range N, x n * ξ.val n : ℝ) : ℂ))
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) gamma := by
    intro N
    have hm : Measurable (fun x : X => ∑ n ∈ Finset.range N, x n * ξ.val n) :=
      Finset.measurable_sum _ fun n _ => (measurable_pi_apply n).mul measurable_const
    exact (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp hm))).aestronglyMeasurable
  have hF_bd : ∀ N, ∀ᵐ x ∂gamma, ‖F N x‖ ≤ 1 := by
    intro N
    refine ae_of_all _ fun x => ?_
    dsimp only [F]
    rw [Complex.norm_exp_I_mul_ofReal]
  have hF_lim : ∀ᵐ x ∂gamma, Tendsto (fun N => F N x) atTop (nhds (character ξ x)) := by
    filter_upwards [pairing_ae_tendsto ξ] with x hx
    exact (Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt))).tendsto.comp hx
  have htend_int : Tendsto (fun N => ∫ x, F N x ∂gamma) atTop (nhds (∫ x, character ξ x ∂gamma)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hF_meas (integrable_const 1) hF_bd hF_lim
  have hFN_val : ∀ N : ℕ, ∫ x, F N x ∂gamma =
      Complex.exp (-(∑ n ∈ Finset.range N, ((ξ.val n : ℂ) ^ 2)) / 2) := by
    intro N
    let proj : X → (Fin N → ℝ) := fun x j => x j.1
    have hproj_mp : MeasurePreserving proj gamma (Measure.pi fun _ : Fin N => gaussianReal 0 1) := by
      simpa [proj] using measurePreserving_shiftProj 0 N
    let G : (Fin N → ℝ) → ℂ := fun y =>
      ∏ j : Fin N, Complex.exp (Complex.I * ((y j * ξ.val j.1 : ℝ) : ℂ))
    have hG_meas : Measurable G :=
      Finset.measurable_prod Finset.univ fun j _ =>
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.measurable_ofReal.comp ((measurable_pi_apply j).mul measurable_const)))
    have hpt : ∀ x : X, F N x = G (proj x) := by
      intro x
      simp only [F, G, proj]
      rw [← Complex.exp_sum, Finset.sum_fin_eq_sum_range]
      push_cast
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [Finset.mem_range.mp hj]
    simp_rw [hpt]
    have hmap : ∫ x, G (proj x) ∂gamma = ∫ y, G y ∂Measure.pi (fun _ : Fin N => gaussianReal 0 1) := by
      rw [← hproj_mp.map_eq, integral_map hproj_mp.measurable.aemeasurable hG_meas.aestronglyMeasurable]
    rw [hmap, integral_fin_prod_char_pi N (fun j => ξ.val j.1), ← Complex.exp_sum]
    congr 1
    rw [Finset.sum_fin_eq_sum_range]
    have hsum : ∑ j ∈ Finset.range N, (if h : j < N then -((ξ.val j : ℂ) ^ 2) / 2 else 0) =
        ∑ j ∈ Finset.range N, -((ξ.val j : ℂ) ^ 2) / 2 :=
      Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
    rw [hsum, ← Finset.sum_div, Finset.sum_neg_distrib]
  have htend_rhs : Tendsto (fun N => ∫ x, F N x ∂gamma) atTop
      (nhds (Complex.exp (-((hNorm ξ : ℂ) ^ 2) / 2))) := by
    simp_rw [hFN_val]
    have hsum_R : Tendsto (fun N => ∑ n ∈ Finset.range N, (ξ.val n) ^ 2) atTop
        (nhds (∑' n, (ξ.val n) ^ 2)) := ξ.2.hasSum.tendsto_sum_nat
    have hnorm_sq : (hNorm ξ) ^ 2 = ∑' n, (ξ.val n) ^ 2 :=
      Real.sq_sqrt (tsum_nonneg fun n => sq_nonneg _)
    rw [← hnorm_sq] at hsum_R
    have hsum_C : Tendsto (fun N => -(∑ n ∈ Finset.range N, ((ξ.val n : ℂ) ^ 2)) / 2) atTop
        (nhds (-((hNorm ξ : ℂ) ^ 2) / 2)) := by
      have h1 : Tendsto (fun N => -(((∑ n ∈ Finset.range N, (ξ.val n) ^ 2 : ℝ) : ℂ) / 2)) atTop
          (nhds (-((hNorm ξ : ℂ) ^ 2) / 2)) := by
        have hc := (Complex.continuous_ofReal.tendsto ((hNorm ξ) ^ 2)).comp hsum_R
        have hc' := (hc.div_const (2 : ℂ)).neg
        rw [Complex.ofReal_pow, ← neg_div] at hc'
        exact hc'
      refine h1.congr fun N => ?_
      push_cast
      ring
    exact (Complex.continuous_exp.tendsto _).comp hsum_C
  exact tendsto_nhds_unique htend_int htend_rhs

lemma integral_character_shiftedGamma (n : ℕ) (ξ : H) :
    ∫ x, character ξ x ∂(shiftedGamma n) =
      Complex.exp (Complex.I * ((R n * ξ.val n : ℝ) : ℂ)) *
        Complex.exp (-((hNorm ξ : ℂ) ^ 2) / 2) := by
  have hchar_meas : AEStronglyMeasurable (character ξ) (shiftedGamma n) := by
    have h1 : ∀ᵐ x ∂gamma, Tendsto (fun N => Complex.exp (Complex.I *
        ((∑ k ∈ Finset.range N, x k * ξ.val k : ℝ) : ℂ))) atTop (nhds (character ξ x)) := by
      filter_upwards [pairing_ae_tendsto ξ] with x hx
      exact (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt))).tendsto.comp hx
    have h2 : ∀ᵐ x ∂(shiftedGamma n), Tendsto (fun N => Complex.exp (Complex.I *
        ((∑ k ∈ Finset.range N, x k * ξ.val k : ℝ) : ℂ))) atTop (nhds (character ξ x)) :=
      shiftedGamma_ac n h1
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun N => ?_) h2
    have hm : Measurable (fun x : X => ∑ k ∈ Finset.range N, x k * ξ.val k) :=
      Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).mul measurable_const
    exact (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp hm))).aestronglyMeasurable
  rw [shiftedGamma, integral_map (measurable_add_shiftVec n).aemeasurable hchar_meas]
  have hae : ∀ᵐ x ∂gamma, character ξ (x + shiftVec n) =
      Complex.exp (Complex.I * ((R n * ξ.val n : ℝ) : ℂ)) * character ξ x := by
    filter_upwards [pairing_ae_tendsto ξ] with x hx
    have hshift : Tendsto (fun N => ∑ k ∈ Finset.range N, (x + shiftVec n) k * ξ.val k) atTop
        (nhds (pairing x ξ + R n * ξ.val n)) := by
      have hev : ∀ᶠ N in atTop,
          ∑ k ∈ Finset.range N, (x + shiftVec n) k * ξ.val k =
          (∑ k ∈ Finset.range N, x k * ξ.val k) + R n * ξ.val n := by
        filter_upwards [eventually_ge_atTop (n + 1)] with N hN
        have hn_mem : n ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        have hadd : ∀ k : ℕ, (x + shiftVec n) k * ξ.val k =
            x k * ξ.val k + (if k = n then R n * ξ.val n else 0) := by
          intro k
          change (x k + shiftVec n k) * ξ.val k = _
          by_cases hk : k = n <;> simp [shiftVec, hk, add_mul]
        simp_rw [hadd, Finset.sum_add_distrib]
        congr 1
        simp [hn_mem]
      exact (hx.add tendsto_const_nhds).congr' (hev.mono fun _ h => h.symm)
    have hpair : pairing (x + shiftVec n) ξ = pairing x ξ + R n * ξ.val n := hshift.limUnder_eq
    unfold character
    rw [hpair]
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm]
  rw [integral_congr_ae hae, integral_const_mul, integral_character_gamma ξ]

lemma fourier_mu (ξ : H) :
    fourier mu ξ =
      (1 + ∑' n : ℕ, (wt n : ℂ) * Complex.exp (Complex.I * ((R n * ξ.val n : ℝ) : ℂ))) *
        Complex.exp (-((hNorm ξ : ℂ) ^ 2) / 2) := by
  have hpos := toJordanDecomposition_toSignedMeasure_pos mPos
  rw [fourier, mu, hpos.1, hpos.2, integral_zero_measure, sub_zero]
  have hchar_meas : AEStronglyMeasurable (character ξ) mPos := by
    have h1 : ∀ᵐ x ∂gamma, Tendsto (fun N => Complex.exp (Complex.I *
        ((∑ k ∈ Finset.range N, x k * ξ.val k : ℝ) : ℂ))) atTop (nhds (character ξ x)) := by
      filter_upwards [pairing_ae_tendsto ξ] with x hx
      exact (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt))).tendsto.comp hx
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun N => ?_) (mPos_ac h1)
    have hm : Measurable (fun x : X => ∑ k ∈ Finset.range N, x k * ξ.val k) :=
      Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).mul measurable_const
    exact (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp hm))).aestronglyMeasurable
  have hint_m : Integrable (character ξ) mPos :=
    Integrable.of_bound hchar_meas 1 (ae_of_all _ fun x => by
      dsimp only [character]
      rw [Complex.norm_exp_I_mul_ofReal])
  have hint_g : Integrable (character ξ) gamma := hint_m.mono_measure (Measure.le_add_right le_rfl)
  have hint_s : Integrable (character ξ) mSum := hint_m.mono_measure (Measure.le_add_left le_rfl)
  rw [mPos, integral_add_measure hint_g hint_s, integral_character_gamma ξ]
  rw [mSum, integral_sum_measure hint_s]
  have hterm : ∀ n : ℕ, ∫ x, character ξ x ∂(ENNReal.ofReal (wt n) • shiftedGamma n) =
      ((wt n : ℂ) * Complex.exp (Complex.I * ((R n * ξ.val n : ℝ) : ℂ))) *
        Complex.exp (-((hNorm ξ : ℂ) ^ 2) / 2) := by
    intro n
    rw [integral_smul_measure, ENNReal.toReal_ofReal (wt_nonneg n), integral_character_shiftedGamma n ξ,
      Complex.real_smul, mul_assoc]
  simp_rw [hterm, tsum_mul_right]
  ring

lemma harmonic_ge : ∀ m : ℕ, (m : ℝ) / 3 ≤ ∑ n ∈ Finset.range (2 ^ m), 1 / ((n : ℝ) + 2)
  | 0 => by simp
  | m + 1 => by
    have ih := harmonic_ge m
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
    rw [hpow, Finset.sum_range_add]
    have hblock : (1 / 3 : ℝ) ≤ ∑ n ∈ Finset.range (2 ^ m), 1 / (((2 ^ m + n : ℕ) : ℝ) + 2) := by
      have hterm : ∀ n ∈ Finset.range (2 ^ m),
          1 / (3 * ((2 ^ m : ℕ) : ℝ)) ≤ 1 / (((2 ^ m + n : ℕ) : ℝ) + 2) := by
        intro n hn
        have hnlt : n < 2 ^ m := Finset.mem_range.mp hn
        have h2ge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hnat : 2 ^ m + n + 2 ≤ 3 * 2 ^ m := by omega
        exact_mod_cast hnat
      calc (1 / 3 : ℝ)
          = ∑ _ ∈ Finset.range (2 ^ m), 1 / (3 * ((2 ^ m : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have h2pos : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
        _ ≤ ∑ n ∈ Finset.range (2 ^ m), 1 / (((2 ^ m + n : ℕ) : ℝ) + 2) :=
            Finset.sum_le_sum hterm
    push_cast at hblock ⊢
    linarith

lemma uniformNonvanishing_mu : UniformNonvanishing mu := by
  intro c hc
  set K : ℝ := (Real.pi / 2) ^ 2 / 16
  have hK_pos : 0 < K := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * (c ^ 2 / K + 1))
  set N : ℕ := 2 ^ m
  refine ⟨(1 / 2 : ℝ) ^ N * Real.exp (-(c ^ 2) / 2), by positivity, ?_⟩
  intro ξ hξ
  rw [fourier_mu ξ, norm_mul]
  have hgauss : Real.exp (-(c ^ 2) / 2) ≤ ‖Complex.exp (-((hNorm ξ : ℂ) ^ 2) / 2)‖ := by
    have hre : (-((hNorm ξ : ℂ) ^ 2) / 2).re = -((hNorm ξ) ^ 2) / 2 := by
      simp [sq]
    rw [Complex.norm_exp, hre]
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ hNorm ξ := Real.sqrt_nonneg _
    nlinarith
  have hex_n : ∃ n < N, |R n * ξ.val n| ≤ Real.pi / 2 := by
    by_contra hall
    have hall' : ∀ n < N, Real.pi / 2 < |R n * ξ.val n| := fun n hn =>
      lt_of_not_ge fun hle => hall ⟨n, hn, hle⟩
    have hsq_ge : ∀ n ∈ Finset.range N, K / ((n : ℝ) + 2) ≤ (ξ.val n) ^ 2 := by
      intro n hn
      have hgt : Real.pi / 2 < |R n * ξ.val n| := hall' n (Finset.mem_range.mp hn)
      have hsq : (Real.pi / 2) ^ 2 < (R n * ξ.val n) ^ 2 := by
        have h1 : (Real.pi / 2) ^ 2 < |R n * ξ.val n| ^ 2 := by
          have hpi : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
          nlinarith
        have h2 : |R n * ξ.val n| ^ 2 = (R n * ξ.val n) ^ 2 := sq_abs _
        linarith
      rw [mul_pow, R_sq n] at hsq
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      dsimp only [K]
      linarith
    have hsum_le : ∑ n ∈ Finset.range N, (ξ.val n) ^ 2 ≤ c ^ 2 := by
      have h1 : ∑ n ∈ Finset.range N, (ξ.val n) ^ 2 ≤ ∑' n, (ξ.val n) ^ 2 :=
        ξ.2.sum_le_tsum (Finset.range N) (fun n _ => sq_nonneg _)
      have h2 : ∑' n, (ξ.val n) ^ 2 = (hNorm ξ) ^ 2 :=
        (Real.sq_sqrt (tsum_nonneg fun n => sq_nonneg _)).symm
      have hnn : 0 ≤ hNorm ξ := Real.sqrt_nonneg _
      nlinarith
    have hsum_ge : c ^ 2 / K + 1 < ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 2) := by
      have hhar := harmonic_ge m
      linarith
    have hsum_low : c ^ 2 < ∑ n ∈ Finset.range N, (ξ.val n) ^ 2 := by
      have hmul : c ^ 2 < K * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 2) := by
        have h1 : K * (c ^ 2 / K + 1) < K * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 2) :=
          mul_lt_mul_of_pos_left hsum_ge hK_pos
        have h2 : K * (c ^ 2 / K + 1) = c ^ 2 + K := by field_simp
        linarith
      have hrew : K * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 2) =
          ∑ n ∈ Finset.range N, K / ((n : ℝ) + 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      exact hmul.trans_le (hrew ▸ Finset.sum_le_sum hsq_ge)
    linarith
  rcases hex_n with ⟨n0, hn0_lt, hn0_le⟩
  have hre_ge : (1 / 2 : ℝ) ^ N ≤
      (1 + ∑' n : ℕ, (wt n : ℂ) * Complex.exp (Complex.I * ((R n * ξ.val n : ℝ) : ℂ))).re := by
    have hsum_C : Summable (fun n : ℕ =>
        (wt n : ℂ) * Complex.exp (Complex.I * ((R n * ξ.val n : ℝ) : ℂ))) := by
      refine Summable.of_norm_bounded (g := wt) summable_wt fun n => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg n),
        Complex.norm_exp_I_mul_ofReal, mul_one]
    have hre_tsum : (∑' n : ℕ, (wt n : ℂ) * Complex.exp (Complex.I * ((R n * ξ.val n : ℝ) : ℂ))).re =
        ∑' n : ℕ, wt n * Real.cos (R n * ξ.val n) := by
      rw [Complex.re_tsum hsum_C]
      congr 1
      ext n
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
        Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im]
      ring
    have hsum_cos : Summable (fun n : ℕ => wt n * Real.cos (R n * ξ.val n)) :=
      Summable.of_norm_bounded (g := wt) summable_wt fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_nonneg n)]
        nlinarith [Real.abs_cos_le_one (R n * ξ.val n), wt_nonneg n]
    have hre_eq : (1 + ∑' n : ℕ, (wt n : ℂ) * Complex.exp (Complex.I * ((R n * ξ.val n : ℝ) : ℂ))).re =
        ∑' n : ℕ, wt n * (1 + Real.cos (R n * ξ.val n)) := by
      calc (1 + ∑' n : ℕ, (wt n : ℂ) * Complex.exp (Complex.I * ((R n * ξ.val n : ℝ) : ℂ))).re
          = (∑' n : ℕ, wt n) + ∑' n : ℕ, wt n * Real.cos (R n * ξ.val n) := by
            rw [Complex.add_re, Complex.one_re, hre_tsum, tsum_wt]
        _ = ∑' n : ℕ, (wt n + wt n * Real.cos (R n * ξ.val n)) :=
            (summable_wt.tsum_add hsum_cos).symm
        _ = ∑' n : ℕ, wt n * (1 + Real.cos (R n * ξ.val n)) := by
            congr 1; ext n; ring
    rw [hre_eq]
    have hsum_pos : Summable (fun n : ℕ => wt n * (1 + Real.cos (R n * ξ.val n))) := by
      have h := summable_wt.add hsum_cos
      refine h.congr fun n => by ring
    have hnonneg : ∀ n : ℕ, 0 ≤ wt n * (1 + Real.cos (R n * ξ.val n)) := fun n =>
      mul_nonneg (wt_nonneg n) (by linarith [Real.neg_one_le_cos (R n * ξ.val n)])
    have hterm_ge : wt n0 ≤ wt n0 * (1 + Real.cos (R n0 * ξ.val n0)) := by
      have hcos : 0 ≤ Real.cos (R n0 * ξ.val n0) :=
        Real.cos_nonneg_of_mem_Icc ⟨(abs_le.mp hn0_le).1, (abs_le.mp hn0_le).2⟩
      nlinarith [wt_nonneg n0]
    have hwt_ge : (1 / 2 : ℝ) ^ N ≤ wt n0 := by
      unfold wt
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact (hwt_ge.trans hterm_ge).trans (hsum_pos.le_tsum n0 fun k _ => hnonneg k)
  have hfac_ge : (1 / 2 : ℝ) ^ N ≤
      ‖1 + ∑' n : ℕ, (wt n : ℂ) * Complex.exp (Complex.I * ((R n * ξ.val n : ℝ) : ℂ))‖ :=
    hre_ge.trans (Complex.re_le_norm _)
  exact mul_le_mul hfac_ge hgauss (Real.exp_pos _).le (norm_nonneg _)

end OMA.P_mo_200488

open OMA.P_mo_200488 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200488.main) := by
  intro hmain
  exact not_denseShifts_mu ((hmain mu mu_tv_ac).mpr uniformNonvanishing_mu)
