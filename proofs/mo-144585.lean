import OMAStatements.S_mo_144585
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace BrownianSquareTime

lemma residual_independent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (s t : ℝ≥0) (ht : t ≠ 0) :
    IndepFun (fun ω => W s ω - ((min s t : ℝ≥0) : ℝ) / (t : ℝ) * W t ω) (W t) P := by
  let c : ℝ := ((min s t : ℝ≥0) : ℝ) / (t : ℝ)
  let first := ContinuousLinearMap.fst ℝ ℝ ℝ
  let second := ContinuousLinearMap.snd ℝ ℝ ℝ
  let transform := (first - c • second).prod second
  have joint := hW.isGaussianProcess.hasGaussianLaw_prodMk (s := s) (t := t)
  have gaussian : HasGaussianLaw (fun ω => (W s ω - c * W t ω, W t ω)) P := by
    simpa [transform, first, second, Function.comp_def, smul_eq_mul] using
      joint.map_of_measurable transform transform.continuous.measurable
  apply gaussian.indepFun_of_covariance_eq_zero
  have htReal : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  rw [covariance_fun_sub_left, covariance_const_mul_left, hW.covariance_eval,
    hW.covariance_eval, min_self]
  · change ((min s t : ℝ≥0) : ℝ) - c * (t : ℝ) = 0
    dsimp [c]
    rw [div_mul_cancel₀ _ htReal, sub_self]
  all_goals
    first
    | exact (hW.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    | exact (hW.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.const_mul c

lemma residual_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (s t : ℝ≥0) (ht : t ≠ 0) :
    (∫ ω, (W s ω - ((min s t : ℝ≥0) : ℝ) / (t : ℝ) * W t ω) ^ 2 ∂P) =
      (s : ℝ) - ((min s t : ℝ≥0) : ℝ) ^ 2 / (t : ℝ) := by
  let c : ℝ := ((min s t : ℝ≥0) : ℝ) / (t : ℝ)
  let residual : Ω → ℝ := fun ω => W s ω - c * W t ω
  change (∫ ω, residual ω ^ 2 ∂P) = _
  have hs := (hW.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have htLp := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hct := htLp.const_mul c
  have hr : MemLp residual 2 P := hs.sub hct
  have hmean : (∫ ω, residual ω ∂P) = 0 := by
    change (∫ ω, W s ω - c * W t ω ∂P) = 0
    rw [integral_sub (hW.integrable_eval s) ((hW.integrable_eval t).const_mul c),
      integral_const_mul, hW.integral_eval, hW.integral_eval, mul_zero, sub_zero]
  have hvar := variance_eq_integral hr.aemeasurable
  rw [hmean] at hvar
  simp only [sub_zero] at hvar
  rw [← hvar, ← covariance_self hr.aemeasurable]
  change cov[fun ω => W s ω - c * W t ω, fun ω => W s ω - c * W t ω; P] = _
  rw [covariance_fun_sub_fun_sub hs hct hs hct, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_right]
  simp only [hW.covariance_eval, min_self, min_comm t s]
  have htReal : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  dsimp [c]
  field_simp [htReal]
  ring

lemma weighted_residual_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (s t : ℝ≥0) (ht : t ≠ 0) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ ω, (W s ω - ((min s t : ℝ≥0) : ℝ) / (t : ℝ) * W t ω) ^ 2 * g (W t ω) ∂P) =
      ((s : ℝ) - ((min s t : ℝ≥0) : ℝ) ^ 2 / (t : ℝ)) * ∫ ω, g (W t ω) ∂P := by
  let c : ℝ := ((min s t : ℝ≥0) : ℝ) / (t : ℝ)
  let residual : Ω → ℝ := fun ω => W s ω - c * W t ω
  have hr : AEMeasurable residual P := by
    exact (hW.isGaussianProcess.hasGaussianLaw_eval s).aemeasurable.sub
      (aemeasurable_const.mul (hW.isGaussianProcess.hasGaussianLaw_eval t).aemeasurable)
  have hx := (hW.isGaussianProcess.hasGaussianLaw_eval t).aemeasurable
  have hind := (residual_independent hW s t ht).comp (measurable_id.pow_const 2) hg
  calc
    (∫ ω, residual ω ^ 2 * g (W t ω) ∂P) =
        (∫ ω, residual ω ^ 2 ∂P) * ∫ ω, g (W t ω) ∂P :=
      hind.integral_fun_mul_eq_mul_integral (hr.pow_const 2).aestronglyMeasurable
        (hg.comp_aemeasurable hx).aestronglyMeasurable
    _ = _ := congrArg (fun x : ℝ => x * ∫ ω, g (W t ω) ∂P)
      (residual_second_moment hW s t ht)

lemma residual_second_moment_on_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (s t : ℝ≥0) (ht : t ≠ 0) {A : Set ℝ} (hA : MeasurableSet A)
    (hevent : MeasurableSet (W t ⁻¹' A)) :
    (∫ ω in W t ⁻¹' A, (W s ω - ((min s t : ℝ≥0) : ℝ) / (t : ℝ) * W t ω) ^ 2 ∂P) =
      ((s : ℝ) - ((min s t : ℝ≥0) : ℝ) ^ 2 / (t : ℝ)) * P.real (W t ⁻¹' A) := by
  have hw := weighted_residual_second_moment hW s t ht
    (g := A.indicator (fun _ => 1)) (measurable_const.indicator hA)
  have weight (ω : Ω) : A.indicator (fun _ => (1 : ℝ)) (W t ω) =
      (W t ⁻¹' A).indicator (fun _ => 1) ω := by
    by_cases h : W t ω ∈ A <;> simp [h]
  simp_rw [weight] at hw
  simp only [integral_indicator_const (1 : ℝ) hevent, smul_eq_mul, mul_one] at hw
  rw [← integral_indicator hevent]
  convert hw using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    by_cases h : W t ω ∈ A <;> simp [h]

lemma second_moment_on_event_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (s t : ℝ≥0) (ht : t ≠ 0) {A : Set ℝ} (hA : MeasurableSet A)
    (hevent : MeasurableSet (W t ⁻¹' A)) (hsA : ∀ x ∈ A, (s : ℝ) ≤ x ^ 2) :
    (∫ ω in W t ⁻¹' A, W s ω ^ 2 ∂P) ≤ 4 * ∫ ω in W t ⁻¹' A, W t ω ^ 2 ∂P := by
  let E := W t ⁻¹' A
  let c : ℝ := ((min s t : ℝ≥0) : ℝ) / (t : ℝ)
  let residual : Ω → ℝ := fun ω => W s ω - c * W t ω
  have htpos : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht : 0 < t)
  have hc0 : 0 ≤ c := div_nonneg (by positivity) htpos.le
  have hc1 : c ≤ 1 := (div_le_one htpos).mpr (by exact_mod_cast min_le_right s t)
  have hWs := (hW.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hWt := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hr : MemLp residual 2 P := hWs.sub (hWt.const_mul c)
  have hbound (ω : Ω) : W s ω ^ 2 ≤ 2 * W t ω ^ 2 + 2 * residual ω ^ 2 := by
    have hcSq : c ^ 2 ≤ 1 := by nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hc1)]
    have hx : (c * W t ω) ^ 2 ≤ W t ω ^ 2 := by
      rw [mul_pow]
      simpa using mul_le_mul_of_nonneg_right hcSq (sq_nonneg (W t ω))
    dsimp [residual]
    nlinarith [sq_nonneg (W s ω - 2 * (c * W t ω))]
  have hres : (∫ ω in E, residual ω ^ 2 ∂P) ≤ (s : ℝ) * P.real E := by
    rw [residual_second_moment_on_event hW s t ht hA hevent]
    exact mul_le_mul_of_nonneg_right
      (sub_le_self _ (div_nonneg (sq_nonneg _) htpos.le)) ENNReal.toReal_nonneg
  have hconst : (s : ℝ) * P.real E ≤ ∫ ω in E, W t ω ^ 2 ∂P := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) hWt.integrable_sq.integrableOn hevent
      (fun ω hω => hsA (W t ω) hω)
  change (∫ ω in E, W s ω ^ 2 ∂P) ≤ 4 * ∫ ω in E, W t ω ^ 2 ∂P
  calc
    _ ≤ ∫ ω in E, 2 * W t ω ^ 2 + 2 * residual ω ^ 2 ∂P := by
      exact integral_mono hWs.integrable_sq.integrableOn
        ((hWt.integrable_sq.const_mul 2).add (hr.integrable_sq.const_mul 2)).integrableOn hbound
    _ = 2 * (∫ ω in E, W t ω ^ 2 ∂P) + 2 * ∫ ω in E, residual ω ^ 2 ∂P := by
      rw [integral_add, integral_const_mul, integral_const_mul]
      · exact (hWt.integrable_sq.const_mul 2).integrableOn
      · exact (hr.integrable_sq.const_mul 2).integrableOn
    _ ≤ _ := by linarith [hres.trans hconst]

open scoped BigOperators in
lemma finite_selection_second_moment {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (t : ℝ≥0) (ht : t ≠ 0) (hWt : Measurable (W t)) (select : ℝ → ι)
    (hselect : Measurable select) (time : ι → ℝ≥0)
    (hfloor : ∀ x, (time (select x) : ℝ) ≤ x ^ 2) :
    Integrable (fun ω => W (time (select (W t ω))) ω ^ 2) P ∧
      (∫ ω, W (time (select (W t ω))) ω ^ 2 ∂P) ≤ 4 * (t : ℝ) := by
  classical
  let E (i : ι) := (select ∘ W t) ⁻¹' ({i} : Set ι)
  have hE (i : ι) : MeasurableSet (E i) := (hselect.comp hWt) (measurableSet_singleton i)
  let L (i : ι) (ω : Ω) := (E i).indicator (fun z => W (time i) z ^ 2) ω
  let R (i : ι) (ω : Ω) := (E i).indicator (fun z => W t z ^ 2) ω
  have hL (i : ι) : Integrable (L i) P :=
    ((hW.isGaussianProcess.hasGaussianLaw_eval (time i)).memLp_two.integrable_sq).indicator (hE i)
  have hR (i : ι) : Integrable (R i) P :=
    ((hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.integrable_sq).indicator (hE i)
  have splitL (ω : Ω) : W (time (select (W t ω))) ω ^ 2 = ∑ i, L i ω := by
    simp [L, E, Set.indicator]
  have splitR (ω : Ω) : W t ω ^ 2 = ∑ i, R i ω := by
    simp [R, E, Set.indicator]
  have hlimit (i : ι) : (∫ ω, L i ω ∂P) ≤ 4 * ∫ ω, R i ω ∂P := by
    change (∫ ω, (E i).indicator _ ω ∂P) ≤ 4 * ∫ ω, (E i).indicator _ ω ∂P
    rw [integral_indicator (hE i), integral_indicator (hE i)]
    let A := select ⁻¹' ({i} : Set ι)
    have hA : MeasurableSet A := hselect (measurableSet_singleton i)
    have hbound (x : ℝ) (hx : x ∈ A) : (time i : ℝ) ≤ x ^ 2 := by
      have hi : select x = i := hx
      simpa only [hi] using hfloor x
    exact second_moment_on_event_le hW (time i) t ht hA (hE i) hbound
  have htMoment : (∫ ω, W t ω ^ 2 ∂P) = (t : ℝ) := by
    have hLp := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    have h := variance_eq_integral hLp.aemeasurable
    rw [hW.integral_eval] at h
    simp only [sub_zero] at h
    rw [← h, ← covariance_self hLp.aemeasurable, hW.covariance_eval, min_self]
  constructor
  · simp_rw [splitL]
    exact integrable_finsetSum Finset.univ (fun i _ => hL i)
  · calc
      _ = ∑ i, ∫ ω, L i ω ∂P := by
        simp_rw [splitL]
        exact integral_finsetSum Finset.univ (fun i _ => hL i)
      _ ≤ ∑ i, 4 * ∫ ω, R i ω ∂P := Finset.sum_le_sum (fun i _ => hlimit i)
      _ = 4 * (t : ℝ) := by
        rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun i _ => hR i)]
        simp_rw [← splitR, htMoment]

lemma finite_selection_second_moment_ae {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (t : ℝ≥0) (ht : t ≠ 0) (select : ℝ → ι)
    (hselect : Measurable select) (time : ι → ℝ≥0)
    (hfloor : ∀ x, (time (select x) : ℝ) ≤ x ^ 2) :
    Integrable (fun ω => W (time (select (W t ω))) ω ^ 2) P ∧
      (∫ ω, W (time (select (W t ω))) ω ^ 2 ∂P) ≤ 4 * (t : ℝ) := by
  classical
  let htMeas := hW.aemeasurable t
  let W' (s : ℝ≥0) := if s = t then htMeas.mk (W t) else W s
  have htEq : W t =ᵐ[P] htMeas.mk (W t) := htMeas.ae_eq_mk
  have hpaths : ∀ᵐ ω ∂P, ∀ s, W s ω = W' s ω := by
    filter_upwards [htEq] with ω hω s
    by_cases h : s = t
    · simpa [W', h] using hω
    · simp [W', h]
  have hW' : IsPreBrownianReal W' P := hW.congr fun s => hpaths.mono fun _ h => h s
  have hWt' : Measurable (W' t) := by simpa [W'] using htMeas.measurable_mk
  obtain ⟨hint, hbound⟩ := finite_selection_second_moment hW' t ht hWt' select hselect time hfloor
  have heq : (fun ω => W (time (select (W t ω))) ω ^ 2) =ᵐ[P]
      (fun ω => W' (time (select (W' t ω))) ω ^ 2) := by
    filter_upwards [hpaths] with ω hω
    rw [hω (time (select (W t ω))), hω t]
  exact ⟨hint.congr heq.symm, (integral_congr_ae heq).le.trans hbound⟩

open Filter Set
open scoped Topology

noncomputable def gridIndex (n : ℕ) (x : ℝ) : Fin ((n + 1) ^ 2 + 1) :=
  ⟨min ⌊((n : ℝ) + 1) * x ^ 2⌋₊ ((n + 1) ^ 2),
    Nat.lt_succ_of_le (min_le_right _ _)⟩

noncomputable def gridTime (n : ℕ) (i : Fin ((n + 1) ^ 2 + 1)) : ℝ≥0 :=
  (i.val : ℝ≥0) / ((n : ℝ≥0) + 1)

lemma measurable_gridIndex (n : ℕ) : Measurable (gridIndex n) := by
  have hfloor : Measurable (fun x : ℝ => ⌊((n : ℝ) + 1) * x ^ 2⌋₊) :=
    Nat.measurable_floor.comp (by fun_prop)
  let cap (k : ℕ) : Fin ((n + 1) ^ 2 + 1) :=
    ⟨min k ((n + 1) ^ 2), Nat.lt_succ_of_le (min_le_right _ _)⟩
  exact (measurable_of_countable cap).comp hfloor

lemma gridTime_le (n : ℕ) (x : ℝ) : (gridTime n (gridIndex n x) : ℝ) ≤ x ^ 2 := by
  change ((min ⌊((n : ℝ) + 1) * x ^ 2⌋₊ ((n + 1) ^ 2) : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ _
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  rw [mul_comm (x ^ 2)]
  exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))

lemma gridTime_tendsto (x : ℝ) :
    Tendsto (fun n => gridTime n (gridIndex n x)) atTop (𝓝 ⟨x ^ 2, sq_nonneg x⟩) := by
  apply NNReal.tendsto_coe.mp
  change Tendsto (fun n => (gridTime n (gridIndex n x) : ℝ)) atTop (𝓝 (x ^ 2))
  have hlower : Tendsto (fun n : ℕ => x ^ 2 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (x ^ 2)) := by
    simpa using (tendsto_const_nhds (x := x ^ 2)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_
    (Eventually.of_forall fun n => gridTime_le n x)
  obtain ⟨N, hN⟩ := exists_nat_ge (x ^ 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hcap : ⌊((n : ℝ) + 1) * x ^ 2⌋₊ ≤ (n + 1) ^ 2 := by
    have hb : x ^ 2 ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    have hreal : (⌊((n : ℝ) + 1) * x ^ 2⌋₊ : ℝ) ≤ ((n : ℝ) + 1) ^ 2 :=
      (Nat.floor_le (by positivity)).trans (by nlinarith [mul_le_mul_of_nonneg_left hb hpos.le])
    exact_mod_cast hreal
  change x ^ 2 - 1 / ((n : ℝ) + 1) ≤
    ((min ⌊((n : ℝ) + 1) * x ^ 2⌋₊ ((n + 1) ^ 2) : ℕ) : ℝ) / ((n : ℝ) + 1)
  rw [min_eq_left hcap, le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
  have hf := Nat.lt_floor_add_one (((n : ℝ) + 1) * x ^ 2)
  linarith [mul_comm (x ^ 2) ((n : ℝ) + 1)]

noncomputable def gridEval {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  W (gridTime n (gridIndex n (W t ω))) ω

lemma gridEval_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (t : ℝ≥0) (ht : t ≠ 0) (n : ℕ) :
    Integrable (fun ω => gridEval W t n ω ^ 2) P ∧
      (∫ ω, gridEval W t n ω ^ 2 ∂P) ≤ 4 * (t : ℝ) :=
  finite_selection_second_moment_ae hW t ht (gridIndex n) (measurable_gridIndex n)
    (gridTime n) (gridTime_le n)

lemma gridEval_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => gridEval W t n ω) atTop (𝓝 (W ⟨W t ω ^ 2, sq_nonneg _⟩ ω)) := by
  filter_upwards [hW.cont] with ω hω
  exact hω.continuousAt.tendsto.comp (gridTime_tendsto (W t ω))

open scoped BigOperators ENNReal in
lemma gridEval_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (t : ℝ≥0) (n : ℕ) :
    AEMeasurable (gridEval W t n) P := by
  classical
  let select := gridIndex n ∘ W t
  have hsel : AEMeasurable select P := (measurable_gridIndex n).comp_aemeasurable (hW.aemeasurable t)
  let piece (i : Fin ((n + 1) ^ 2 + 1)) :=
    (select ⁻¹' ({i} : Set _)).indicator (W (gridTime n i))
  have hp (i : Fin ((n + 1) ^ 2 + 1)) : AEMeasurable (piece i) P :=
    (hW.aemeasurable _).indicator₀ (hsel.nullMeasurable (measurableSet_singleton i))
  have heq : gridEval W t n = fun ω => ∑ i, piece i ω := by
    funext ω
    simp [gridEval, piece, select, Set.indicator]
  rw [heq]
  fun_prop

open scoped ENNReal in
lemma square_time_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (t : ℝ≥0) (ht : t ≠ 0) :
    MemLp (fun ω => W ⟨W t ω ^ 2, sq_nonneg _⟩ ω) 2 P := by
  let Y : Ω → ℝ := fun ω => W ⟨W t ω ^ 2, sq_nonneg _⟩ ω
  have htend := gridEval_tendsto_ae hW t
  have hmeas : AEStronglyMeasurable Y P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (gridEval_aemeasurable hW.toIsPreBrownianReal t n).aestronglyMeasurable) htend
  apply (memLp_two_iff_integrable_sq hmeas).mpr
  refine ⟨hmeas.aemeasurable.pow_const 2 |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg (Y ω))]
  let f (n : ℕ) (ω : Ω) := ENNReal.ofReal (gridEval W t n ω ^ 2)
  have haq : (fun ω => ENNReal.ofReal (Y ω ^ 2)) =ᵐ[P]
      (fun ω => liminf (fun n => f n ω) atTop) := by
    filter_upwards [htend] with ω hω
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hω.pow 2)).liminf_eq.symm
  have hf n : Integrable (fun ω => gridEval W t n ω ^ 2) P :=
    (gridEval_second_moment hW.toIsPreBrownianReal t ht n).1
  have hfatou := lintegral_liminf_le' (u := atTop) (f := f) (fun n => (hf n).aemeasurable.ennreal_ofReal)
  have hbound n : (∫⁻ ω, f n ω ∂P) ≤ ENNReal.ofReal (4 * (t : ℝ)) := by
    change (∫⁻ ω, ENNReal.ofReal (gridEval W t n ω ^ 2) ∂P) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (gridEval_second_moment hW.toIsPreBrownianReal t ht n).2
  rw [lintegral_congr_ae haq]
  exact hfatou.trans_lt ((liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently).trans_lt
    ENNReal.ofReal_lt_top)

open scoped BigOperators in
lemma gridEval_integral_symmetry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (t : ℝ≥0) (n : ℕ)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ ω, g (gridEval W t n ω) ∂P) = ∫ ω, g (-gridEval W t n ω) ∂P := by
  classical
  let I := insert t (Finset.univ.image (gridTime n))
  let tI : I := ⟨t, Finset.mem_insert_self _ _⟩
  let timeI (i : Fin ((n + 1) ^ 2 + 1)) : I :=
    ⟨gridTime n i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let read (z : I → ℝ) : ℝ := ∑ i, if gridIndex n (z tI) = i then z (timeI i) else 0
  have hread : Measurable read := by
    apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply (timeI i)).ite
      ((measurable_gridIndex n).comp (measurable_pi_apply tI) (measurableSet_singleton i))
      measurable_const
  have eval (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
      read (I.restrict (B · ω)) = gridEval B t n ω := by
    simp [read, gridEval, tI, timeI]
  have negEval (ω : Ω) : gridEval (-W) t n ω = -gridEval W t n ω := by
    have hindex : gridIndex n (-W t ω) = gridIndex n (W t ω) := by simp [gridIndex]
    simpa only [gridEval, Pi.neg_apply] using congrArg (fun i => -W (gridTime n i) ω) hindex
  calc
    _ = ∫ z, g (read z) ∂BrownianReal.projectiveFamily I := by
      simpa only [Function.comp_apply, eval] using (hW.hasLaw I).integral_comp (hg.comp hread).aestronglyMeasurable
    _ = ∫ ω, g (gridEval (-W) t n ω) ∂P := by
      symm
      simpa only [Function.comp_apply, eval] using (hW.neg.hasLaw I).integral_comp (hg.comp hread).aestronglyMeasurable
    _ = _ := by simp_rw [negEval]

noncomputable def clip (m : ℕ) (x : ℝ) : ℝ := x / max 1 (|x| / ((m : ℝ) + 1))

lemma continuous_clip (m : ℕ) : Continuous (clip m) := by
  unfold clip
  exact continuous_id.div (continuous_const.max (continuous_abs.div_const _))
    (fun x => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')

lemma clip_neg (m : ℕ) (x : ℝ) : clip m (-x) = -clip m x := by
  simp [clip, neg_div]

lemma norm_clip_le (m : ℕ) (x : ℝ) : ‖clip m x‖ ≤ ‖x‖ := by
  have h : (0 : ℝ) < max 1 (|x| / ((m : ℝ) + 1)) := zero_lt_one.trans_le (le_max_left _ _)
  rw [clip, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos h]
  exact (div_le_iff₀ h).mpr (le_mul_of_one_le_right (abs_nonneg x) (le_max_left _ _))

lemma norm_clip_le_cap (m : ℕ) (x : ℝ) : ‖clip m x‖ ≤ (m : ℝ) + 1 := by
  have hM : 0 < (m : ℝ) + 1 := by positivity
  have h : (0 : ℝ) < max 1 (|x| / ((m : ℝ) + 1)) := zero_lt_one.trans_le (le_max_left _ _)
  rw [clip, Real.norm_eq_abs, abs_div, abs_of_pos h, div_le_iff₀ h, mul_comm]
  exact (div_le_iff₀ hM).mp (le_max_right _ _)

lemma clip_tendsto (x : ℝ) : Tendsto (fun m => clip m x) atTop (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop N] with m hm
  have hM : 0 < (m : ℝ) + 1 := by positivity
  have h : |x| ≤ (m : ℝ) + 1 := hN.trans (by exact_mod_cast (hm.trans (Nat.le_succ m)))
  simp [clip, max_eq_left ((div_le_one hM).mpr h)]

lemma square_time_integral_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (t : ℝ≥0) (ht : t ≠ 0) : (∫ ω, W ⟨W t ω ^ 2, sq_nonneg _⟩ ω ∂P) = 0 := by
  let Y : Ω → ℝ := fun ω => W ⟨W t ω ^ 2, sq_nonneg _⟩ ω
  have hY : Integrable Y P := (square_time_memLp_two hW t ht).integrable (by norm_num)
  have finite_zero (m n : ℕ) : (∫ ω, clip m (gridEval W t n ω) ∂P) = 0 := by
    have heq := gridEval_integral_symmetry hW.toIsPreBrownianReal t n (continuous_clip m).measurable
    simp_rw [clip_neg, integral_neg] at heq
    linarith
  have clip_zero (m : ℕ) : (∫ ω, clip m (Y ω) ∂P) = 0 := by
    have hlim := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω => clip m (gridEval W t n ω)) (f := fun ω => clip m (Y ω))
      (fun _ => (m : ℝ) + 1)
      (fun n => ((continuous_clip m).measurable.comp_aemeasurable
        (gridEval_aemeasurable hW.toIsPreBrownianReal t n)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => norm_clip_le_cap m (gridEval W t n ω))
      ((gridEval_tendsto_ae hW t).mono fun ω hω => (continuous_clip m).continuousAt.tendsto.comp hω)
    simp_rw [finite_zero m] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hlim := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun m ω => clip m (Y ω)) (f := Y) (fun ω => ‖Y ω‖)
    (fun m => ((continuous_clip m).measurable.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable)
    hY.norm (fun m => ae_of_all _ fun ω => norm_clip_le m (Y ω))
    (ae_of_all _ fun ω => clip_tendsto (Y ω))
  simp_rw [clip_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem square_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (t : ℝ≥0) :
    Integrable (fun ω => W ⟨W t ω ^ 2, sq_nonneg _⟩ ω) P ∧
      (∫ ω, W ⟨W t ω ^ 2, sq_nonneg _⟩ ω ∂P) = 0 := by
  by_cases ht : t = 0
  · subst t
    have hz : (fun ω => W ⟨W 0 ω ^ 2, sq_nonneg _⟩ ω) =ᵐ[P] (fun _ => 0) := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
      have htime : (⟨W 0 ω ^ 2, sq_nonneg _⟩ : ℝ≥0) = 0 := Subtype.ext (by simp [hω])
      rw [htime]
      exact hω
    exact ⟨(integrable_const 0).congr hz.symm, by rw [integral_congr_ae hz, integral_zero]⟩
  · exact ⟨(square_time_memLp_two hW t ht).integrable (by norm_num),
      square_time_integral_zero hW t ht⟩

end BrownianSquareTime

theorem OMA.solution : type_of% @OMA.S_mo_144585.main := by
  intro Ω _ P _ W hW t
  exact BrownianSquareTime.square_time hW t
