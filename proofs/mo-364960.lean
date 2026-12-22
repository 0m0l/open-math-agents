import OMAStatements.S_mo_364960
import Mathlib

namespace OMA.X_mo_364960

open Set Filter MeasureTheory AddCircle UnitAddTorus Function
open scoped Topology ComplexConjugate BigOperators ENNReal NNReal

abbrev Torus := UnitAddCircle

noncomputable abbrev σ : Measure Torus := AddCircle.haarAddCircle

noncomputable abbrev σPi (d : Type*) [Fintype d] : Measure (UnitAddTorus d) :=
  Measure.pi (fun _ : d => σ)

def winding (j : ℕ) (x : Torus) : UnitAddTorus (Fin 3) :=
  fun i => j ^ i.val • x

theorem winding_continuous (j : ℕ) : Continuous (winding j) :=
  continuous_pi fun _ => continuous_nsmul _

theorem winding_character (j : ℕ) (n : Fin 3 → ℤ) (x : Torus) :
    mFourier n (winding j x) = fourier (∑ i, n i * (j : ℤ)^i.val) x := by
  have h (i : Fin 3) :
      fourier (n i) (winding j x i) = fourier (n i * (j : ℤ)^i.val) x := by
    simp only [fourier_apply, winding, ← Nat.cast_pow, mul_smul, natCast_zsmul]
  simp only [mFourier, ContinuousMap.coe_mk, h]
  have H (s : Finset (Fin 3)) :
      (∏ i ∈ s, fourier (n i * (j : ℤ)^i.val) x) =
        fourier (∑ i ∈ s, n i * (j : ℤ)^i.val) x := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty, fourier_zero]
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, fourier_add, ih]
  exact H _

theorem winding_index_eventually_ne_zero {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    ∀ᶠ j : ℕ in atTop, (∑ i, n i * (j : ℤ)^i.val) ≠ 0 := by
  let p : Polynomial ℤ := ∑ i : Fin 3, Polynomial.monomial i.val (n i)
  have hp (i : Fin 3) : p.coeff i.val = n i := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [show j.val ≠ i.val from fun he => hji (Fin.ext he)]
    · simp
  have hp0 : p ≠ 0 := by
    intro h
    apply hn
    funext i
    simpa [h] using (hp i).symm
  obtain ⟨B,hB⟩ := (Polynomial.finite_setOfPred_isRoot hp0).bddAbove
  have ht : Tendsto (fun j : ℕ => (j : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_atTop.mp ht (B+1)] with j hj
  intro he
  have hroot : (j : ℤ) ∈ {x | p.IsRoot x} := by
    change p.eval (j:ℤ) = 0
    simpa [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm] using he
  have := hB hroot
  omega

theorem mean_fourier (n : ℤ) : (∫ x : Torus, fourier n x ∂σ) = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) (0 : ℤ)
  rw [fourierCoeff] at h
  simpa [Pi.single_apply, eq_comm] using h

theorem mean_mFourier (n : Fin 3 → ℤ) :
    (∫ x : UnitAddTorus (Fin 3), mFourier n x ∂σPi (Fin 3)) = if n = 0 then 1 else 0 := by
  rw [mFourier, ContinuousMap.coe_mk, integral_fintype_prod_eq_prod]
  simp_rw [mean_fourier]
  split_ifs with hn
  · simp [hn]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem eventually_mean_character (n : Fin 3 → ℤ) :
    ∀ᶠ j : ℕ in atTop,
      (∫ x : Torus, mFourier n (winding j x) ∂σ) =
        ∫ x : UnitAddTorus (Fin 3), mFourier n x ∂σPi (Fin 3) := by
  simp only [winding_character, mean_fourier, mean_mFourier]
  by_cases hn : n = 0
  · simp [hn]
  · filter_upwards [winding_index_eventually_ne_zero hn] with j hj
    simp [hj, hn]

theorem winding_equidistributes (f : C(UnitAddTorus (Fin 3), ℂ)) :
    Tendsto (fun j : ℕ => ∫ x : Torus, f (winding j x) ∂σ) atTop
      (𝓝 (∫ x : UnitAddTorus (Fin 3), f x ∂σPi (Fin 3))) := by
  classical
  let Y := UnitAddTorus (Fin 3)
  let S := Submodule.span ℂ (range (mFourier (d := Fin 3)))
  have hspan (g : C(Y,ℂ)) (hg : g ∈ S) : ∀ᶠ j : ℕ in atTop,
      (∫ x : Torus, g (winding j x) ∂σ) = ∫ x : Y, g x ∂σPi (Fin 3) := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n,rfl⟩ := hg
      exact eventually_mean_character n
    | zero =>
      exact Eventually.of_forall fun _ => by
        simp only [ContinuousMap.zero_apply]
        rw [integral_zero, integral_zero]
    | add g h _ _ hg hh =>
      filter_upwards [hg,hh] with j hgj hhj
      simp only [ContinuousMap.add_apply]
      rw [integral_add, integral_add, hgj, hhj]
      all_goals
        apply Continuous.integrable_of_hasCompactSupport
        · first | exact g.continuous.comp (winding_continuous j) |
            exact h.continuous.comp (winding_continuous j) | fun_prop
        · exact HasCompactSupport.of_compactSpace _
    | smul r g _ hg =>
      filter_upwards [hg] with j hgj
      simp only [ContinuousMap.smul_apply]
      rw [integral_smul, integral_smul, hgj]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfc : f ∈ closure (S : Set C(Y,ℂ)) := by
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g, hg, hgf⟩ := Metric.mem_closure_iff.mp hfc (ε/3) (by positivity)
  have hgf' : ‖f-g‖ < ε/3 := by
    rw [dist_eq_norm] at hgf
    exact hgf
  have hbd (y : Y) : ‖f y - g y‖ ≤ ‖f-g‖ := (f-g).norm_coe_le_norm y
  have h2 : ‖(∫ y : Y, f y ∂σPi (Fin 3)) - ∫ y : Y, g y ∂σPi (Fin 3)‖ ≤ ‖f-g‖ := by
    rw [← integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := σPi (Fin 3)) (Eventually.of_forall hbd))
  filter_upwards [hspan g hg] with j hj
  rw [dist_eq_norm]
  have h1 : ‖(∫ x : Torus, f (winding j x) ∂σ) - ∫ x : Torus, g (winding j x) ∂σ‖ ≤ ‖f-g‖ := by
    have hif : Integrable (fun x : Torus => f (winding j x)) σ :=
      (f.continuous.comp (winding_continuous j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hig : Integrable (fun x : Torus => g (winding j x)) σ :=
      (g.continuous.comp (winding_continuous j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hif hig]
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := σ) (Eventually.of_forall fun x => hbd (winding j x)))
  let A := ∫ x : Torus, f (winding j x) ∂σ
  let B := ∫ y : Y, g y ∂σPi (Fin 3)
  let C := ∫ y : Y, f y ∂σPi (Fin 3)
  change ‖A-C‖ < ε
  have hh : ‖A-C‖ ≤ ‖A-B‖ + ‖C-B‖ := by
    rw [norm_sub_rev C B]
    calc
      _ = ‖(A-B)+(B-C)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  rw [hj] at h1
  change ‖A-B‖ ≤ _ at h1
  change ‖C-B‖ ≤ _ at h2
  linarith


noncomputable def phase (x : Torus) : ℂ := AddCircle.toCircle x

theorem phase_continuous : Continuous phase :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

@[simp]
theorem phase_norm (x : Torus) : ‖phase x‖ = 1 := Circle.norm_coe _

theorem phase_nsmul (n : ℕ) (x : Torus) : phase (n • x) = phase x ^ n := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, ← ih]
    exact congrArg Subtype.val (AddCircle.toCircle_add _ _)

theorem phase_sphere (x : Torus) : phase x ∈ Metric.sphere 0 1 := by
  simp

theorem analyticOnNhd_diffCont {f : ℂ → ℂ}
    (h : AnalyticOnNhd ℂ f (Metric.closedBall 0 1)) : DiffContOnCl ℂ f (Metric.ball 0 1) :=
  ⟨(h.differentiableOn).mono Metric.ball_subset_closedBall, by
    simpa [closure_ball (0 : ℂ) (by norm_num : (1:ℝ) ≠ 0)] using h.continuousOn⟩

theorem phase_surjective_on_sphere {z : ℂ} (hz : z ∈ Metric.sphere 0 1) :
    ∃ x : Torus, phase x = z := by
  refine ⟨((Complex.arg z/(2*Real.pi) : ℝ) : Torus), ?_⟩
  have hr : 2*Real.pi * (Complex.arg z/(2*Real.pi)) = Complex.arg z := by
    field_simp [Real.pi_ne_zero]
  have he : phase (((Complex.arg z/(2*Real.pi) : ℝ)) : Torus) =
      circleMap 0 1 (2*Real.pi * (Complex.arg z/(2*Real.pi))) := by
    simp [phase, AddCircle.toCircle, circleMap]
  rw [he, hr]
  simpa [circleMap, mem_sphere_zero_iff_norm.mp hz] using Complex.norm_mul_exp_arg_mul_I z

theorem mean_phase_eq_avg (f : ℂ → ℂ) :
    (∫ x : Torus, f (phase x) ∂σ) = Real.circleAverage f 0 1 := by
  have hπ : 0 < 2 * Real.pi := by positivity
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage 1 0]
  simp only [inv_one, one_smul, zero_add]
  have h (x : ℝ) : phase (x : Torus) = circleMap 0 1 ((2*Real.pi)*x) := by
    simp [phase, AddCircle.toCircle, circleMap]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_mul_left (fun x => f (circleMap 0 1 x)) hπ.ne']
  simp [Real.circleAverage]

theorem mean_phase {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1)) :
    (∫ x : Torus, f (phase x) ∂σ) = f 0 := by
  rw [mean_phase_eq_avg]
  apply DiffContOnCl.circleAverage
  simpa only [abs_one] using analyticOnNhd_diffCont hf

theorem disk_bound {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1))
    {c : ℝ} (hc : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f z‖ ≤ c) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖f z‖ ≤ c := by
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)) ⟨0, Metric.mem_ball_self (by norm_num)⟩
    (analyticOnNhd_diffCont hf)
  rw [frontier_ball (0 : ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hz
  rw [closure_ball (0 : ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hmax
  exact fun y hy => (hmax hy).trans (hc z hz)

noncomputable def mob (a u : ℂ) : ℂ := (a + u)/(1 + conj a * u)

theorem mob_den_ne {a u : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ ≤ 1) : 1 + conj a * u ≠ 0 := by
  intro he
  have he' : conj a * u = -1 := by linear_combination he
  have hn := congrArg norm he'
  simp only [norm_mul, Complex.norm_conj, norm_neg, norm_one] at hn
  have hl := mul_le_mul_of_nonneg_left hu (norm_nonneg a)
  linarith

theorem mob_norm {a u : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ = 1) : ‖mob a u‖ = 1 := by
  have hc : conj u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  have he : conj (a + u) * u = 1 + conj a * u := by
    rw [map_add, add_mul, hc, add_comm]
  have he' := congrArg norm he
  simp only [norm_mul, Complex.norm_conj, hu, mul_one] at he'
  unfold mob
  rw [norm_div, he']
  exact div_self (norm_ne_zero_iff.mpr (mob_den_ne ha hu.le))

theorem mob_analytic {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ = 1) (m : ℕ) :
    AnalyticOnNhd ℂ (fun z => mob a (v*z)^m) (Metric.closedBall 0 1) := by
  intro z hz
  have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz
  have hvz : ‖v*z‖ ≤ 1 := by rwa [norm_mul, hv, one_mul]
  unfold mob
  have hu : AnalyticAt ℂ (fun z : ℂ => v*z) z := analyticAt_const.mul analyticAt_id
  exact ((analyticAt_const.add hu).div (analyticAt_const.add (analyticAt_const.mul hu))
    (mob_den_ne ha hvz)).pow m

theorem mean_mob_pow {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ = 1) (m : ℕ) :
    (∫ x : Torus, mob a (v * phase x)^m ∂σ) = a^m := by
  simpa [mob] using mean_phase (mob_analytic ha hv m)

noncomputable def reflect (p : Polynomial ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ p.support, conj (p.coeff i) * z^(N-i)

theorem reflect_analytic (p : Polynomial ℂ) (N : ℕ) (z : ℂ) : AnalyticAt ℂ (reflect p N) z := by
  unfold reflect
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_id.pow _)

theorem reflect_sphere (p : Polynomial ℂ) {N : ℕ} (hN : p.natDegree ≤ N)
    {z : ℂ} (hz : ‖z‖ = 1) :
    reflect p N z = z^N * conj (p.eval z) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
  have hc : conj z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  rw [reflect, p.eval_eq_sum, Polynomial.sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hp : i ≤ N := (Polynomial.le_natDegree_of_mem_supp i hi).trans hN
  rw [map_mul, map_pow]
  calc
    _ = (z^(N-i) * conj (p.coeff i)) * 1 := by ring
    _ = (z^(N-i) * conj (p.coeff i)) * (conj z ^ i * z ^ i) := by
      rw [← mul_pow, hc, one_pow]
    _ = _ := by rw [← (show z^(N-i) * z^i = z^N by rw [← pow_add, Nat.sub_add_cancel hp])]; ring

noncomputable def analyticUpdate (p : Polynomial ℂ) (N j : ℕ) (z : ℂ) : ℂ :=
  (p.eval z + z^(N+j))/(1 + reflect p N z * z^j)

theorem analyticUpdate_phase (p : Polynomial ℂ) {N : ℕ} (hN : p.natDegree ≤ N) (j : ℕ) (x : Torus) :
    analyticUpdate p N j (phase x) = mob (p.eval (phase x)) (phase x ^ N * phase (j • x)) := by
  rw [analyticUpdate, reflect_sphere p hN (phase_norm x), mob, phase_nsmul, pow_add]
  congr 1
  ring


theorem analyticUpdate_analytic (p : Polynomial ℂ) {N j : ℕ}
    (hN : p.natDegree ≤ N) (hp : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖p.eval z‖ < 1) :
    AnalyticOnNhd ℂ (analyticUpdate p N j) (Metric.closedBall 0 1) := by
  have hR : AnalyticOnNhd ℂ (reflect p N) (Metric.closedBall 0 1) :=
    fun z _ => reflect_analytic p N z
  have hQc : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖reflect p N z‖ < 1 := by
    intro z hz
    have hn : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
    rw [reflect_sphere p hN hn, norm_mul, norm_pow, Complex.norm_conj, hn, one_pow, one_mul]
    exact hp z hz
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1))
    ⟨0, Metric.mem_ball_self (by norm_num)⟩ (analyticOnNhd_diffCont hR)
  rw [frontier_ball (0 : ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hz
  rw [closure_ball (0 : ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hmax
  intro w hw
  have hNw : ‖reflect p N w‖ < 1 := (hmax hw).trans_lt (hQc z hz)
  have hn : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
  have hden : 1 + reflect p N w * w^j ≠ 0 := by
    intro h
    have H : reflect p N w * w^j = -1 := by linear_combination h
    have hh := congrArg norm H
    simp only [norm_mul, norm_pow, norm_neg, norm_one] at hh
    have hl := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := j) (norm_nonneg w) hn) (norm_nonneg (reflect p N w))
    linarith
  unfold analyticUpdate
  have hpa : AnalyticAt ℂ p.eval w := AnalyticOnNhd.eval_polynomial p w (mem_univ w)
  exact (hpa.add (analyticAt_id.pow _)).div
    (analyticAt_const.add ((hR w hw).mul (analyticAt_id.pow _))) hden

theorem analyticUpdate_inner (p : Polynomial ℂ) {N j : ℕ}
    (hN : p.natDegree ≤ N) (hp : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖p.eval z‖ < 1) :
    ∀ x : Torus, ‖analyticUpdate p N j (phase x)‖ = 1 := by
  intro x
  rw [analyticUpdate_phase p hN]
  refine mob_norm (hp _ (phase_sphere x)) ?_
  rw [norm_mul, norm_pow, phase_norm, phase_norm, one_pow, one_mul]

noncomputable def complexMoment (f g : ℂ → ℂ) (m n : ℕ) : ℂ :=
  ∫ x : Torus, f (phase x)^m * conj (g (phase x)^n) ∂σ

theorem integral_fin3_split (f : C(UnitAddTorus (Fin 3), ℂ)) :
    (∫ x, f x ∂σPi (Fin 3)) =
      ∫ a, ∫ b, ∫ c, f (Fin.cons a (Fin.cons b (fun _ : Fin 1 => c))) ∂σ ∂σ ∂σ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Torus) (0 : Fin 3)
  have hE : MeasurePreserving e (σPi (Fin 3)) (σ.prod (σPi (Fin 2))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => σ) 0
  have es (x : Torus × UnitAddTorus (Fin 2)) : e.symm x = Fin.cons x.1 x.2 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [← hE.symm.integral_comp' f]
  have hcont : Continuous (fun x : Torus × UnitAddTorus (Fin 2) => f (e.symm x)) := by
    apply f.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [es]
    all_goals fun_prop
  rw [integral_prod _ (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards [] with a
  let e₂ : UnitAddTorus (Fin 2) ≃ᵐ Torus × Torus := MeasurableEquiv.finTwoArrow
  have es₂ (x : Torus × Torus) : e₂.symm x = Fin.cons x.1 (fun _ : Fin 1 => x.2) := by
    funext i
    fin_cases i <;> rfl
  have hE₂ : MeasurePreserving e₂ (σPi (Fin 2)) (σ.prod σ) := measurePreserving_finTwoArrow σ
  rw [← hE₂.symm.integral_comp' (fun x => f (e.symm (a,x)))]
  have hcont₂ : Continuous (fun x : Torus × Torus => f (e.symm (a,e₂.symm x))) := by
    apply f.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [es, es₂]
    all_goals fun_prop
  rw [integral_prod _ (hcont₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae <| Eventually.of_forall fun b => ?_
  refine integral_congr_ae <| Eventually.of_forall fun c => ?_
  change f (e.symm (a,e₂.symm (b,c))) = _
  rw [es, es₂]

theorem rational_updates_weighted (p q : Polynomial ℂ) (w : C(Torus,ℂ)) {N P : ℕ}
    (hN : p.natDegree ≤ N) (hP : q.natDegree ≤ P)
    (hp : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖p.eval z‖ < 1)
    (hq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖q.eval z‖ < 1) (m n : ℕ) :
    Tendsto (fun j : ℕ => ∫ x : Torus,
      analyticUpdate p N j (phase x)^m * (w x * conj (analyticUpdate q P (j^2) (phase x)^n)) ∂σ)
      atTop (𝓝 (∫ x : Torus, p.eval (phase x)^m * (w x * conj (q.eval (phase x)^n)) ∂σ)) := by
  let A : Torus → Torus → ℂ := fun a b => mob (p.eval (phase a)) (phase a ^ N * phase b)^m
  let B : Torus → Torus → ℂ := fun a c => w a * conj (mob (q.eval (phase a)) (phase a ^ P * phase c)^n)
  have hphase : Continuous phase := phase_continuous
  have hA : Continuous (fun z : UnitAddTorus (Fin 3) => A (z 0) (z 1)) := by
    unfold A mob
    apply Continuous.pow
    have hc := phase_continuous
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    apply mob_den_ne (hp _ (phase_sphere _))
    simp [norm_pow]
  have hB : Continuous (fun z : UnitAddTorus (Fin 3) => B (z 0) (z 2)) := by
    unfold B mob
    apply (w.continuous.comp (continuous_apply 0)).mul
    apply Complex.continuous_conj.comp
    apply Continuous.pow
    have hc := phase_continuous
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    apply mob_den_ne (hq _ (phase_sphere _))
    simp [norm_pow]
  let F : C(UnitAddTorus (Fin 3), ℂ) := ⟨fun x => A (x 0) (x 1) * B (x 0) (x 2), hA.mul hB⟩
  have hLim : (∫ x, F x ∂σPi (Fin 3)) =
      ∫ x : Torus, p.eval (phase x)^m * (w x * conj (q.eval (phase x)^n)) ∂σ := by
    rw [integral_fin3_split]
    apply integral_congr_ae
    filter_upwards [] with a
    change (∫ b, ∫ c, A a b * B a c ∂σ ∂σ) = _
    have hmeanA : (∫ b, A a b ∂σ) = p.eval (phase a)^m :=
      mean_mob_pow (hp _ (phase_sphere a)) (by simp [norm_pow]) m
    have hmeanB : (∫ c, B a c ∂σ) = w a * conj (q.eval (phase a)^n) := by
      simp only [B, integral_const_mul, integral_conj]
      rw [mean_mob_pow (hq _ (phase_sphere a)) (by simp [norm_pow] : ‖phase a ^ P‖ = 1)]
    simp_rw [integral_const_mul, hmeanB, integral_mul_const, hmeanA]
  rw [← hLim]
  refine (winding_equidistributes F).congr fun j => ?_
  apply integral_congr_ae
  filter_upwards [] with x
  rw [analyticUpdate_phase p hN, analyticUpdate_phase q hP]
  have h0 : winding j x 0 = x := by simp [winding]
  have h1 : winding j x 1 = j • x := by simp [winding]
  have h2 : winding j x 2 = j^2 • x := rfl
  change A (winding j x 0) (winding j x 1) * B (winding j x 0) (winding j x 2) = _
  rw [h0, h1, h2]


theorem rational_updates_approximate (p q : Polynomial ℂ) {N P : ℕ}
    (hN : p.natDegree ≤ N) (hP : q.natDegree ≤ P)
    (hp : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖p.eval z‖ < 1)
    (hq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖q.eval z‖ < 1) (m n : ℕ) :
    Tendsto (fun j : ℕ => complexMoment (analyticUpdate p N j) (analyticUpdate q P (j^2)) m n)
      atTop (𝓝 (complexMoment p.eval q.eval m n)) := by
  simpa only [ContinuousMap.one_apply, one_mul, complexMoment] using
    rational_updates_weighted p q 1 hN hP hp hq m n

noncomputable abbrev L2 := MeasureTheory.Lp ℂ 2 σ

noncomputable def toL2 (f : C(Torus,ℂ)) : L2 := ContinuousMap.toLp 2 σ ℂ f

noncomputable def onCircle (f : ℂ → ℂ) (hf : ContinuousOn f (Metric.sphere 0 1)) : C(Torus,ℂ) :=
  ⟨fun x => f (phase x), hf.comp_continuous phase_continuous phase_sphere⟩

theorem onCircle_eq {f : ℂ → ℂ} {hf} (x : Torus) : onCircle f hf x = f (phase x) := rfl

theorem toL2_inner (f g : C(Torus,ℂ)) :
    inner ℂ (toL2 f) (toL2 g) = ∫ x : Torus, conj (f x) * g x ∂σ := by
  unfold toL2
  simpa only [mul_comm] using ContinuousMap.inner_toLp σ f g

theorem toL2_norm_sq (f : C(Torus,ℂ)) :
    ‖toL2 f‖^2 = ∫ x : Torus, ‖f x‖^2 ∂σ := by
  have h := congrArg Complex.re (toL2_inner f f)
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
  have hInt : Integrable (fun x : Torus => conj (f x) * f x) σ :=
    ((Complex.continuous_conj.comp f.continuous).mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change _ = RCLike.re (∫ x : Torus, conj (f x) * f x ∂σ) at h
  rw [← integral_re hInt] at h
  simp_rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact h

theorem toL2_norm_le (f : C(Torus,ℂ)) : ‖toL2 f‖ ≤ ‖f‖ := by
  have h : ‖toL2 f‖^2 ≤ ‖f‖^2 := by
    rw [toL2_norm_sq]
    simpa only [integral_const, probReal_univ, one_smul] using (integral_mono_of_nonneg (μ := σ)
      (Eventually.of_forall fun x => sq_nonneg ‖f x‖)
      (integrable_const (‖f‖^2 : ℝ))
      (Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm x) 2))
  nlinarith [norm_nonneg (toL2 f), norm_nonneg f]

theorem boundary_is_cont {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (Metric.closedBall 0 1)) :
    ContinuousOn f (Metric.sphere 0 1) := h.continuousOn.mono Metric.sphere_subset_closedBall

theorem analyticPoly (p : Polynomial ℂ) : AnalyticOnNhd ℂ p.eval (Metric.closedBall 0 1) :=
  (AnalyticOnNhd.eval_polynomial p).mono (Set.subset_univ _)

theorem polynomial_approximation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, (∀ z ∈ Metric.closedBall 0 1, ‖p.eval z - f z‖ < ε) ∧
      p.eval 0 = f 0 := by
  obtain ⟨δ,hδ,hth⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open
    (isOpen_analyticAt ℂ f) hf
  rw [thickening_closedBall hδ zero_le_one (0:ℂ)] at hth
  let R : ℝ≥0 := ⟨1+δ/2, by positivity⟩
  let r : ℝ≥0 := ⟨1+δ/4, by positivity⟩
  have hR : 0 < R := by change 0 < 1+δ/2; positivity
  have hrR : (r : ℝ≥0∞) < (R : ℝ≥0∞) := by
    rw [ENNReal.coe_lt_coe]
    change 1+δ/4 < 1+δ/2
    linarith
  have hd : DifferentiableOn ℂ f (Metric.closedBall 0 R) := by
    intro z hz
    have hza : AnalyticAt ℂ f z := hth (by
      have hh : dist z 0 ≤ 1+δ/2 := hz
      have hl : dist z 0 < δ+1 := by linarith
      exact hl)
    exact hza.differentiableAt.differentiableWithinAt
  let S := cauchyPowerSeries f 0 R
  have hS : HasFPowerSeriesOnBall f S 0 R := hd.hasFPowerSeriesOnBall hR
  have H := (Metric.tendstoUniformlyOn_iff.mp (hS.tendstoUniformlyOn hrR)) ε hε
  obtain ⟨n, hn, htail⟩ := (H.and (eventually_ge_atTop (1:ℕ))).exists
  let p : Polynomial ℂ := ∑ i ∈ Finset.range n, Polynomial.monomial i (S i fun _ => 1)
  have hp (z : ℂ) : p.eval z = S.partialSum n z := by
    unfold p FormalMultilinearSeries.partialSum
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_monomial]
    have h := (S i).map_smul_univ (fun _ : Fin i => z) (fun _ : Fin i => (1:ℂ))
    have h' : (S i) (fun _ : Fin i => z) = z^i * (S i (fun _ => 1)) := by simpa using h
    rw [h', mul_comm]
  refine ⟨p, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ Metric.ball 0 (r:ℝ) := by
      have hdz : dist z 0 ≤ 1 := hz
      change dist z 0 < 1+δ/4
      linarith
    simpa only [hp, zero_add, dist_eq_norm, norm_sub_rev] using hn z hz'
  · rw [hp, FormalMultilinearSeries.partialSum]
    rw [Finset.sum_eq_single 0]
    · exact hS.coeff_zero _
    · intro i _ hi
      let : Nonempty (Fin i) := ⟨⟨0, Nat.pos_of_ne_zero hi⟩⟩
      exact (S i).map_zero
    · exact fun he => (he (Finset.mem_range.mpr htail)).elim

theorem fourier_nat (n : ℕ) (x : Torus) : fourier (n : ℤ) x = phase x^n := by
  rw [fourier_apply, natCast_zsmul]
  exact phase_nsmul n x

theorem span_trig_form {f : C(Torus,ℂ)}
    (hf : f ∈ Submodule.span ℂ (range (fourier (T := 1)))) :
    ∃ p q : Polynomial ℂ, q.eval 0 = 0 ∧
      ∀ x : Torus, f x = p.eval (phase x) + conj (q.eval (phase x)) := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    cases i with
    | ofNat n =>
      refine ⟨Polynomial.X^n, 0, by simp, fun x => ?_⟩
      simpa using fourier_nat n x
    | negSucc n =>
      refine ⟨0, Polynomial.X^(n+1), by simp, fun x => ?_⟩
      have he : Int.negSucc n = -((n+1 : ℕ) : ℤ) := rfl
      rw [he, fourier_neg, fourier_nat]
      simp
  | zero => exact ⟨0,0,by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨p,q,hq,ha⟩ := ha
    obtain ⟨r,s,hs,hb⟩ := hb
    refine ⟨p+r,q+s,by simp [hq,hs],fun x => ?_⟩
    simp only [ContinuousMap.add_apply, Polynomial.eval_add, map_add, ha, hb]
    ring
  | smul c a _ ha =>
    obtain ⟨p,q,hq,ha⟩ := ha
    refine ⟨Polynomial.C c*p,Polynomial.C (conj c)*q,by simp [hq],fun x => ?_⟩
    simp only [ContinuousMap.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C,
      map_mul, Complex.conj_conj, ha]
    ring

theorem trigonometric_approximation (f : C(Torus,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : Polynomial ℂ, q.eval 0 = 0 ∧
      ∀ x : Torus, ‖f x - (p.eval (phase x) + conj (q.eval (phase x)))‖ < ε := by
  let S := Submodule.span ℂ (range (fourier (T := 1)))
  have hf : f ∈ closure (S : Set C(Torus,ℂ)) := by
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hf ε hε
  obtain ⟨p,q,hq,hg'⟩ := span_trig_form hg
  refine ⟨p,q,hq,fun x => ?_⟩
  rw [← hg' x]
  exact ((f-g).norm_coe_le_norm x).trans_lt (by simpa only [dist_eq_norm] using hd)


theorem solve_gram {E H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ H] [FiniteDimensional ℂ E]
    [CompleteSpace H] (A B : E →L[ℂ] H) {C : ℝ} (hC : 0 < C)
    (hlower : ∀ c : E, ‖c‖ ≤ C * (‖A c‖ + ‖B c‖)) (y : E) :
    ∃ c : E, A.adjoint (A c) + B.adjoint (B c) = y ∧
      ‖A c‖ + ‖B c‖ ≤ 2 * C * ‖y‖ := by
  let := FiniteDimensional.complete ℂ E
  let G : E →L[ℂ] E := A.adjoint.comp A + B.adjoint.comp B
  have hG (c : E) : RCLike.re (inner ℂ c (G c)) = ‖A c‖^2 + ‖B c‖^2 := by
    simp only [G, add_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      map_add, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  have hj : Injective G := by
    apply G.toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro c hc
    change G c = 0 at hc
    have he := hG c
    rw [hc, inner_zero_right, map_zero] at he
    have ha : ‖A c‖ = 0 := by nlinarith [sq_nonneg ‖B c‖]
    have hb : ‖B c‖ = 0 := by nlinarith [sq_nonneg ‖A c‖]
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [ha,hb,add_zero,mul_zero] using hlower c
  obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective (f := G.toLinearMap) hj y
  change G c = y at hc
  refine ⟨c,hc,?_⟩
  have h₁ : ‖A c‖^2 + ‖B c‖^2 ≤ ‖c‖ * ‖y‖ := by
    rw [← hG, hc]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h₂ := mul_le_mul_of_nonneg_right (hlower c) (norm_nonneg y)
  have h₃ : (‖A c‖ + ‖B c‖)^2 ≤ 2 * C * ‖y‖ * (‖A c‖ + ‖B c‖) := by
    nlinarith [sq_nonneg (‖A c‖-‖B c‖)]
  by_contra! h
  have hpos : 0 < ‖A c‖ + ‖B c‖ := (by positivity : 0 ≤ 2*C*‖y‖).trans_lt h
  exact (not_lt_of_ge h₃) (by simpa [pow_two] using mul_lt_mul_of_pos_right h hpos)

theorem toL2_sub (f g : C(Torus, ℂ)) : toL2 (f-g) = toL2 f-toL2 g :=
  map_sub (ContinuousMap.toLp 2 σ ℂ) f g

theorem toL2_add (f g : C(Torus, ℂ)) : toL2 (f+g) = toL2 f+toL2 g :=
  map_add (ContinuousMap.toLp 2 σ ℂ) f g

theorem toL2_mul_unit (u f : C(Torus, ℂ)) (hu : ∀ x, ‖u x‖ = 1) :
    ‖toL2 (u*f)‖ = ‖toL2 f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [toL2_norm_sq, ContinuousMap.mul_apply, norm_mul, hu, one_mul]

theorem toL2_norm_le_of_bound (f : C(Torus, ℂ)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖f x‖ ≤ c) : ‖toL2 f‖ ≤ c :=
  (toL2_norm_le f).trans ((ContinuousMap.norm_le _ hc).mpr h)

noncomputable def polyBoundary (p : Polynomial ℂ) : C(Torus,ℂ) :=
  onCircle p.eval (boundary_is_cont (analyticPoly p))

noncomputable def pc (f : C(Torus,ℂ)) : C(Torus,ℂ) :=
  ⟨fun x => conj (f x), Complex.continuous_conj.comp f.continuous⟩

@[simp] theorem pc_apply (f : C(Torus,ℂ)) (x : Torus) : pc f x = conj (f x) := rfl

theorem polyBoundary_eval (p : Polynomial ℂ) (x : Torus) :
    polyBoundary p x = p.eval (phase x) := rfl

theorem analytic_boundary_conj_orthogonal {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 1)) (hfg : f 0 * g 0 = 0) :
    inner ℂ (toL2 (pc (onCircle f (boundary_is_cont hf))))
      (toL2 (onCircle g (boundary_is_cont hg))) = 0 := by
  rw [toL2_inner]
  simp only [pc_apply, onCircle_eq, Complex.conj_conj]
  simpa only [Pi.mul_apply, hfg] using mean_phase (hf.mul hg)

theorem poly_positive_split (f : C(Torus,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : Polynomial ℂ, p.eval 0 = 0 ∧
      ‖toL2 f - (toL2 (polyBoundary p) + toL2 (pc (polyBoundary q)))‖ ≤ ε := by
  obtain ⟨p,q,_,h⟩ := trigonometric_approximation f hε
  let pe := p - Polynomial.C (p.eval 0)
  let qe := q + Polynomial.C (conj (p.eval 0))
  refine ⟨pe,qe,by simp [pe],?_⟩
  rw [← toL2_add, ← toL2_sub]
  apply toL2_norm_le_of_bound _ hε.le
  intro x
  simpa only [ContinuousMap.sub_apply, ContinuousMap.add_apply, polyBoundary_eval, pc_apply,
    pe, qe, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, map_add,
    Complex.conj_conj, sub_add_eq_add_sub, add_sub_assoc, sub_self, add_zero] using (h x).le

theorem poly_negative_split (f : C(Torus,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : Polynomial ℂ, q.eval 0 = 0 ∧
      ‖toL2 f - (toL2 (polyBoundary p) + toL2 (pc (polyBoundary q)))‖ ≤ ε := by
  obtain ⟨p,q,hq,h⟩ := trigonometric_approximation f hε
  refine ⟨p,q,hq,?_⟩
  rw [← toL2_add, ← toL2_sub]
  apply toL2_norm_le_of_bound _ hε.le
  exact fun x => (h x).le


theorem poly_real_majorant (p : Polynomial ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ H : Polynomial ℂ, (H.eval 0).im = 0 ∧
      (∀ x : Torus, ‖p.eval (phase x)‖ ≤ (H.eval (phase x)).re ∧
        (H.eval (phase x)).re ≤ ‖p.eval (phase x)‖ + 2*η) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 ≤ (H.eval z).re) := by
  let f : C(Torus, ℂ) :=
    ⟨fun x => (‖p.eval (phase x)‖ : ℂ),
      Complex.continuous_ofReal.comp (p.continuous.comp phase_continuous).norm⟩
  obtain ⟨q,r,_,hr⟩ := trigonometric_approximation f hη
  let S := q+r+Polynomial.C (η:ℂ)
  let H := S - Polynomial.C ((S.eval 0).im * Complex.I)
  have Him : (H.eval 0).im = 0 := by
    simp [H,Complex.mul_im]
  have Hre (z : ℂ) : (H.eval z).re = (q.eval z).re + (r.eval z).re + η := by
    simp [H,S, Complex.mul_re]
  have hb (x : Torus) : ‖p.eval (phase x)‖ ≤ (H.eval (phase x)).re ∧
        (H.eval (phase x)).re ≤ ‖p.eval (phase x)‖ + 2*η := by
    have he := (Complex.abs_re_le_norm (f x - (q.eval (phase x) + conj (r.eval (phase x))))).trans_lt (hr x)
    change |((‖p.eval (phase x)‖ : ℂ) - (q.eval (phase x) + conj (r.eval (phase x)))).re| < η at he
    simp only [Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.ofReal_re, abs_lt] at he
    rw [Hre]
    constructor <;> linarith [he.1,he.2]
  refine ⟨H,Him,hb,?_⟩
  let g : ℂ → ℂ := fun z => Complex.exp (-H.eval z)
  have hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 1) :=
    analyticOnNhd_cexp.comp (analyticPoly H).neg (Set.mapsTo_univ _ _)
  have hgb (z : ℂ) (hz : z ∈ Metric.sphere 0 1) : ‖g z‖ ≤ 1 := by
    have hx := phase_surjective_on_sphere hz
    obtain ⟨x,rfl⟩ := hx
    rw [show ‖g (phase x)‖ = Real.exp (-(H.eval (phase x)).re) by
      simp [g,Complex.norm_exp]]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((norm_nonneg _).trans (hb x).1))
  intro z hz
  have h := disk_bound hg hgb z hz
  change ‖Complex.exp (-H.eval z)‖ ≤ 1 at h
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff] at h
  exact neg_nonpos.mp h

set_option maxHeartbeats 800000 in
theorem poly_majorant_L2 (p H : Polynomial ℂ) {η : ℝ} (_hη : 0 ≤ η)
    (Him : (H.eval 0).im = 0)
    (hb : ∀ x : Torus, 0 ≤ (H.eval (phase x)).re ∧
        (H.eval (phase x)).re ≤ ‖p.eval (phase x)‖ + 2*η) :
    ‖toL2 (polyBoundary H)‖^2 ≤ 4*‖toL2 (polyBoundary p)‖^2 + 16*η^2 := by
  have hi {a : ℂ → ℂ} (ha : Continuous a) : Integrable (fun x : Torus => a (phase x)) σ :=
    (ha.comp phase_continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiR {a : ℂ → ℝ} (ha : Continuous a) : Integrable (fun x : Torus => a (phase x)) σ :=
    (ha.comp phase_continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : (∫ x : Torus, ((H.eval (phase x))^2).re ∂σ) = ((H.eval 0)^2).re := by
    change (∫ x : Torus, RCLike.re ((H.eval (phase x))^2) ∂σ) = _
    have hm := mean_phase ((analyticPoly H).pow 2)
    simp only [Pi.pow_apply] at hm
    have hs : Continuous (fun x : ℂ => H.eval x ^ 2) := H.continuous.pow 2
    have hInt : Integrable (fun x : Torus => H.eval (phase x)^2) σ := hi (a := fun x => H.eval x ^ 2) hs
    rw [integral_re hInt, hm]
    rfl
  have hmean0 : 0 ≤ ((H.eval 0)^2).re := by
    rw [pow_two,Complex.mul_re,Him,mul_zero,sub_zero]
    exact mul_self_nonneg _
  have hid (z : ℂ) : ‖z‖^2 = 2*z.re^2 - (z^2).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two z, Complex.mul_re]
    ring
  have hI₁ := hiR (Complex.continuous_re.comp H.continuous |>.pow 2 |>.const_mul 2)
  have hI₂ := hiR (Complex.continuous_re.comp (H.continuous.pow 2))
  have hI₃ := hiR ((p.continuous.norm.pow 2 |>.const_mul 4).add (continuous_const (y := 16*η^2)))
  simp only [Function.comp_apply, Pi.pow_apply] at hI₁ hI₂
  have hle : (∫ x : Torus, 2*((H.eval (phase x)).re)^2 ∂σ) ≤
      ∫ x : Torus, (4*‖p.eval (phase x)‖^2 + 16*η^2) ∂σ := by
    refine integral_mono hI₁ hI₃ fun x => ?_
    have hs := pow_le_pow_left₀ (hb x).1 (hb x).2 2
    nlinarith [sq_nonneg (‖p.eval (phase x)‖ - 2*η)]
  rw [toL2_norm_sq, toL2_norm_sq]
  simp only [polyBoundary_eval]
  simp_rw [hid (H.eval (phase _))]
  rw [integral_sub hI₁ hI₂, hmean]
  have he : (∫ x : Torus, (4*‖p.eval (phase x)‖^2 + 16*η^2) ∂σ) =
      4 * (∫ x : Torus, ‖p.eval (phase x)‖^2 ∂σ) + 16*η^2 := by
    have hP : Integrable (fun x : Torus => 4*‖p.eval (phase x)‖^2) σ :=
      hiR (a := fun x => 4*‖p.eval x‖^2) (p.continuous.norm.pow 2 |>.const_mul 4)
    rw [integral_add hP (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  linarith


noncomputable def synthesize {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [NormedSpace ℂ H] (a : ι → H) : EuclideanSpace ℂ ι →L[ℂ] H :=
  ∑ i, (PiLp.proj 2 (fun _ : ι => ℂ) i).smulRight (a i)

theorem synthesize_apply {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [NormedSpace ℂ H] (a : ι → H) (c : EuclideanSpace ℂ ι) :
    synthesize a c = ∑ i, c i • a i := by
  simp [synthesize, ContinuousLinearMap.smulRight_apply]

theorem synthesize_norm_le {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [NormedSpace ℂ H] (a : ι → H) {K : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ K) (c : EuclideanSpace ℂ ι) :
    ‖synthesize a c‖ ≤ (Fintype.card ι : ℝ)*K*‖c‖ := by
  rw [synthesize_apply]
  calc
    _ ≤ ∑ i, ‖c i • a i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, K*‖c‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, mul_comm K]
      exact mul_le_mul (PiLp.norm_apply_le c i) (ha i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem synthesize_inner {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b : ι → H) (c d : EuclideanSpace ℂ ι) :
    inner ℂ (synthesize a c) (synthesize b d) =
      ∑ i, ∑ j, conj (c i) * d j * inner ℂ (a i) (b j) := by
  simp only [synthesize_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change d j * (conj (c i) * inner ℂ (a i) (b j)) = _
  ring

theorem synthesize_cross_lower {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b : ι → H) (d : ι → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hd : ∀ i, 1 ≤ d i)
    (hdiag : ∀ i, inner ℂ (a i) (b i) = (d i : ℂ))
    (hoff : ∀ i j, i ≠ j → ‖inner ℂ (a i) (b j)‖ ≤ δ)
    (c : EuclideanSpace ℂ ι) :
    (1 - (Fintype.card ι : ℝ)^2 * δ)*‖c‖^2 ≤
      (inner ℂ (synthesize a c) (synthesize b c)).re := by
  classical
  let err (i j : ι) := conj (c i) * c j * inner ℂ (a i) (b j) -
    if i = j then ((‖c i‖^2*d i : ℝ) : ℂ) else (0:ℂ)
  have hei (i : ι) : err i i = 0 := by
    simp only [err, ↓reduceIte, hdiag, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [mul_comm (conj (c i)), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    ring
  have heb (i j : ι) : ‖err i j‖ ≤ δ*‖c‖^2 := by
    by_cases h : i = j
    · subst j
      rw [hei, norm_zero]
      positivity
    · simp only [err, if_neg h, sub_zero, norm_mul, Complex.norm_conj, pow_two]
      have hb := mul_le_mul (PiLp.norm_apply_le c i) (PiLp.norm_apply_le c j)
        (norm_nonneg _) (norm_nonneg _)
      calc
        _ ≤ (‖c‖ * ‖c‖) * δ :=
          mul_le_mul hb (hoff i j h) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have heB : ‖∑ i, ∑ j, err i j‖ ≤ (Fintype.card ι : ℝ)^2 * δ * ‖c‖^2 := calc
    _ ≤ ∑ i, ∑ j, ‖err i j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _ : ι, ∑ _ : ι, δ*‖c‖^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => heb i j
    _ = _ := by simp; ring
  have hformula : ∑ i, ∑ j, err i j = inner ℂ (synthesize a c) (synthesize b c) -
       (∑ i : ι, ‖c i‖^2*d i : ℝ) := by
    simp only [err, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      synthesize_inner, Complex.ofReal_sum]
  have hE : -( (Fintype.card ι : ℝ)^2 * δ * ‖c‖^2) ≤ (∑ i, ∑ j, err i j).re := by
    have hb := (Complex.abs_re_le_norm (∑ i, ∑ j, err i j)).trans heB
    exact (abs_le.mp hb).1
  rw [hformula, Complex.sub_re, Complex.ofReal_re] at hE
  have hD : ‖c‖^2 ≤ ∑ i, ‖c i‖^2*d i := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (sq_nonneg _) (hd i)
  linarith


structure SmoothInner where
  f : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ f (Metric.closedBall 0 1)
  center : f 0 = 0
  boundary : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f z‖ = 1

noncomputable def SmoothInner.on (f : SmoothInner) : C(Torus,ℂ) :=
  onCircle f.f (boundary_is_cont f.analytic)

theorem SmoothInner.on_norm (f : SmoothInner) (x : Torus) : ‖f.on x‖ = 1 :=
  f.boundary (phase x) (phase_sphere x)

theorem SmoothInner.mean_powers (f g : SmoothInner) (m n : ℕ) (h : 0 < m+n) :
    (∫ x : Torus, f.on x^m * g.on x^n ∂σ) = 0 := by
  have H := mean_phase ((f.analytic.pow m).mul (g.analytic.pow n))
  rcases Nat.eq_zero_or_pos m with hm|hm
  · have hn : n ≠ 0 := by omega
    simpa only [Pi.mul_apply, Pi.pow_apply, f.center, g.center, hm, pow_zero, zero_pow hn,
      mul_zero, SmoothInner.on, onCircle_eq] using H
  · simpa only [Pi.mul_apply, Pi.pow_apply, f.center, g.center, zero_pow hm.ne', zero_mul,
      SmoothInner.on, onCircle_eq] using H

theorem unit_cancel_pow {z : ℂ} (hz : ‖z‖ = 1) {a b : ℕ} (h : b ≤ a) :
    z^a * conj (z^b) = z^(a-b) := by
  have hunit : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  conv_lhs => rw [show a = (a-b)+b by omega]
  rw [map_pow, pow_add, mul_assoc, ← mul_pow, hunit, one_pow, mul_one]

theorem unit_cancel_pow_conj {z : ℂ} (hz : ‖z‖ = 1) {a b : ℕ} (h : a ≤ b) :
    z^a * conj (z^b) = conj (z^(b-a)) := by
  rw [← (unit_cancel_pow hz h), map_mul, Complex.conj_conj, mul_comm]

theorem SmoothInner.cross_moments (f g : SmoothInner) {M : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hmom : ∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ M →
      ‖complexMoment f.f g.f m n‖ ≤ ε) {a b c d : ℕ} (ha : a ≤ M) (hb : b ≤ M)
    (hc : c ≤ M) (hd : d ≤ M) (hne : a ≠ b ∨ c ≠ d) :
    ‖∫ x : Torus, (f.on x^a * conj (f.on x^b)) * (g.on x^d * conj (g.on x^c)) ∂σ‖ ≤ ε := by
  have hf (x : Torus) := f.on_norm x
  have hg (x : Torus) := g.on_norm x
  have hfMean (m n : ℕ) (h : 0 < m+n) :
      (∫ x : Torus, f.on x ^ m * g.on x ^ n ∂σ) = 0 := f.mean_powers g m n h
  have hm (m n : ℕ) (h₁ : m ≤ M) (h₂ : n ≤ M) (hpos : 0 < m+n) :
      ‖∫ x : Torus, f.on x^m * conj (g.on x^n) ∂σ‖ ≤ ε := by
    rcases Nat.eq_zero_or_pos m with hm0|hm0
    · have h := congrArg (starRingEnd ℂ) (hfMean m n hpos)
      simp only [← integral_conj, map_zero, hm0, pow_zero, one_mul] at h
      simp only [hm0, pow_zero, one_mul]
      simpa only [h,norm_zero] using hε
    · rcases Nat.eq_zero_or_pos n with hn0|hn0
      · have h := hfMean m n hpos
        simp only [hn0,pow_zero,mul_one] at h
        simp only [hn0,pow_zero,map_one,mul_one,h,norm_zero]
        exact hε
      · exact hmom m n hm0 h₁ hn0 h₂
  rcases le_total b a with hab|hab <;> rcases le_total c d with hcd|hcd
  · simp_rw [fun x => unit_cancel_pow (hf x) hab, fun x => unit_cancel_pow (hg x) hcd]
    rw [hfMean _ _ (by omega), norm_zero]
    exact hε
  · simp_rw [fun x => unit_cancel_pow (hf x) hab, fun x => unit_cancel_pow_conj (hg x) hcd]
    exact hm _ _ (by omega) (by omega) (by omega)
  · simp_rw [fun x => unit_cancel_pow_conj (hf x) hab, fun x => unit_cancel_pow (hg x) hcd]
    have h (x : Torus) : conj (f.on x^(b-a)) * g.on x^(d-c) =
        conj (f.on x^(b-a) * conj (g.on x^(d-c))) := by
      rw [map_mul, Complex.conj_conj]
    simp_rw [h, integral_conj, Complex.norm_conj]
    exact hm _ _ (by omega) (by omega) (by omega)
  · simp_rw [fun x => unit_cancel_pow_conj (hf x) hab, fun x => unit_cancel_pow_conj (hg x) hcd]
    have h (x : Torus) : conj (f.on x^(b-a)) * conj (g.on x^(c-d)) =
        conj (f.on x^(b-a) * g.on x^(c-d)) := (map_mul _ _ _).symm
    simp_rw [h, integral_conj, Complex.norm_conj, hfMean (b-a) (c-d) (by omega), norm_zero]
    exact hε

abbrev Grid (M : ℕ) := Fin M × Fin M

noncomputable def frameA {M : ℕ} (f g : SmoothInner) (i : Grid M) : C(Torus, ℂ) :=
  ((i.1.val+1 : ℕ) : ℂ) • (pc (f.on^i.1.val) * g.on^(i.2.val+1))

noncomputable def frameB {M : ℕ} (f g : SmoothInner) (i : Grid M) : C(Torus, ℂ) :=
  ((i.2.val+1 : ℕ) : ℂ) • (pc (f.on^(i.1.val+1)) * g.on^i.2.val)

theorem frameA_norm {M : ℕ} (f g : SmoothInner) (i : Grid M) (x : Torus) :
    ‖frameA f g i x‖ = (i.1.val+1 : ℕ) := by
  simp only [frameA, ContinuousMap.smul_apply, ContinuousMap.mul_apply, pc_apply,
    ContinuousMap.pow_apply, norm_smul, norm_mul, Complex.norm_conj, norm_pow,
    f.on_norm, g.on_norm, one_pow, mul_one, Complex.norm_natCast]

theorem frameB_norm {M : ℕ} (f g : SmoothInner) (i : Grid M) (x : Torus) :
    ‖frameB f g i x‖ = (i.2.val+1 : ℕ) := by
  simp only [frameB, ContinuousMap.smul_apply, ContinuousMap.mul_apply, pc_apply,
    ContinuousMap.pow_apply, norm_smul, norm_mul, Complex.norm_conj, norm_pow,
    f.on_norm, g.on_norm, one_pow, mul_one, Complex.norm_natCast]

theorem frame_inner_formula {M : ℕ} (f g : SmoothInner) (i j : Grid M) :
    inner ℂ (toL2 (frameA f g i)) (toL2 (f.on * g.on * frameB f g j)) =
      (((i.1.val+1 : ℕ) : ℂ) * ((j.2.val+1 : ℕ) : ℂ)) *
      ∫ x : Torus, (f.on x^(i.1.val+1) * conj (f.on x^(j.1.val+1))) *
        (g.on x^(j.2.val+1) * conj (g.on x^(i.2.val+1))) ∂σ := by
  rw [toL2_inner, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [frameA,frameB, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.pow_apply, pc_apply, map_mul, map_natCast, Complex.conj_conj, pow_succ]
    ring

theorem frame_inner_diag {M : ℕ} (f g : SmoothInner) (i : Grid M) :
    inner ℂ (toL2 (frameA f g i)) (toL2 (f.on*g.on*frameB f g i)) =
      (((i.1.val+1 : ℕ) : ℝ) * ((i.2.val+1 : ℕ) : ℝ) : ℝ) := by
  rw [frame_inner_formula]
  simp_rw [fun x => unit_cancel_pow (f.on_norm x) (le_refl (i.1.val+1)),
    fun x => unit_cancel_pow (g.on_norm x) (le_refl (i.2.val+1))]
  simp

theorem frame_inner_off {M : ℕ} (f g : SmoothInner) {ε : ℝ} (hε : 0 ≤ ε)
    (hmom : ∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ M →
      ‖complexMoment f.f g.f m n‖ ≤ ε) (i j : Grid M) (hij : i ≠ j) :
    ‖inner ℂ (toL2 (frameA f g i)) (toL2 (f.on*g.on*frameB f g j))‖ ≤ (M:ℝ)^2*ε := by
  have hne : i.1.val+1 ≠ j.1.val+1 ∨ i.2.val+1 ≠ j.2.val+1 := by
    by_contra! hz
    exact hij (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have h := f.cross_moments g hε hmom i.1.isLt j.1.isLt i.2.isLt j.2.isLt hne
  rw [frame_inner_formula, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  apply mul_le_mul _ h (norm_nonneg _) (by positivity)
  rw [pow_two]
  exact mul_le_mul (by exact_mod_cast Nat.succ_le_of_lt i.1.isLt)
    (by exact_mod_cast Nat.succ_le_of_lt j.2.isLt) (by positivity) (by positivity)


theorem split_cross_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a b a₀ a₁ b₀ b₁ : H} {t K ρ : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (_ha : ‖a‖ ≤ K*t) (hb : ‖b‖ ≤ K*t)
    (ha₀ : ‖a₀‖ ≤ K*t) (horth : inner ℂ a₀ b₀ = 0)
    (hae : ‖a-(a₀+a₁)‖ ≤ ρ*t) (hbe : ‖b-(b₀+b₁)‖ ≤ ρ*t)
    (hlower : t^2/2 ≤ (inner ℂ a b).re) (hsmall : 8*K*ρ ≤ 1) :
    t ≤ 4*K*(‖a₁‖+‖b₁‖) := by
  have h₁ : ‖a-a₀‖ ≤ ρ*t+‖a₁‖ := by
    rw [show a-a₀ = (a-(a₀+a₁))+a₁ by abel]
    exact (norm_add_le _ _).trans (add_le_add_left hae _)
  have h₂ : ‖b-b₀‖ ≤ ρ*t+‖b₁‖ := by
    rw [show b-b₀ = (b-(b₀+b₁))+b₁ by abel]
    exact (norm_add_le _ _).trans (add_le_add_left hbe _)
  have he : inner ℂ a b = inner ℂ (a-a₀) b + inner ℂ a₀ (b-b₀) := by
    rw [inner_sub_left, inner_sub_right, horth]
    abel
  have H : t^2/2 ≤ (ρ*t+‖a₁‖)*(K*t)+(K*t)*(ρ*t+‖b₁‖) := calc
    _ ≤ (inner ℂ a b).re := hlower
    _ ≤ ‖inner ℂ a b‖ := Complex.re_le_norm _
    _ ≤ ‖inner ℂ (a-a₀) b‖ + ‖inner ℂ a₀ (b-b₀)‖ := by rw [he]; exact norm_add_le _ _
    _ ≤ _ := add_le_add ((norm_inner_le_norm _ _).trans
        (mul_le_mul h₁ hb (norm_nonneg _) (by positivity)))
      ((norm_inner_le_norm _ _).trans
        (mul_le_mul ha₀ h₂ (norm_nonneg _) (by positivity)))
  have hquad : t^2 ≤ (4*K*(‖a₁‖+‖b₁‖))*t := by
    nlinarith [mul_le_mul_of_nonneg_right hsmall (sq_nonneg t)]
  by_contra! hh
  have ht' : 0 < t := (by positivity : 0 ≤ 4*K*(‖a₁‖+‖b₁‖)).trans_lt hh
  exact (not_lt_of_ge hquad) (by simpa [pow_two] using mul_lt_mul_of_pos_right hh ht')

theorem synthesize_sub {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [NormedSpace ℂ H] (a b : ι → H) (c : EuclideanSpace ℂ ι) :
    synthesize a c - synthesize b c = synthesize (fun i => a i-b i) c := by
  simp only [synthesize_apply, smul_sub, Finset.sum_sub_distrib]

theorem synthesize_add {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [NormedSpace ℂ H] (a b : ι → H) (c : EuclideanSpace ℂ ι) :
    synthesize a c + synthesize b c = synthesize (fun i => a i+b i) c := by
  simp only [synthesize_apply, smul_add, Finset.sum_add_distrib]

theorem synthesize_orthogonal {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b : ι → H) (h : ∀ i j, inner ℂ (a i) (b j) = 0)
    (c d : EuclideanSpace ℂ ι) : inner ℂ (synthesize a c) (synthesize b d) = 0 := by
  simp only [synthesize_inner,h,mul_zero,Finset.sum_const_zero]

theorem norm_right_of_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a b : H} (h : inner ℂ a b = 0) : ‖b‖ ≤ ‖a+b‖ := by
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a b h
  nlinarith [norm_nonneg b,norm_nonneg (a+b),sq_nonneg ‖a‖]

theorem synthesize_poly {ι : Type*} [Fintype ι] (p : ι → Polynomial ℂ)
    (c : EuclideanSpace ℂ ι) :
    synthesize (fun i => toL2 (polyBoundary (p i))) c =
      toL2 (polyBoundary (∑ i, Polynomial.C (c i)*p i)) := by
  rw [synthesize_apply]
  change _ = (ContinuousMap.toLp 2 σ ℂ) _
  rw [show polyBoundary (∑ i, Polynomial.C (c i)*p i) =
      ∑ i, c i • polyBoundary (p i) by
      ext x
      simp [polyBoundary_eval, Polynomial.eval_finsetSum, smul_eq_mul]]
  simp only [map_sum, map_smul]
  rfl

theorem synthesize_poly_conj {ι : Type*} [Fintype ι] (p : ι → Polynomial ℂ)
    (c : EuclideanSpace ℂ ι) :
    synthesize (fun i => toL2 (pc (polyBoundary (p i)))) c =
      toL2 (pc (polyBoundary (∑ i, Polynomial.C (conj (c i))*p i))) := by
  rw [synthesize_apply]
  change _ = (ContinuousMap.toLp 2 σ ℂ) _
  rw [show pc (polyBoundary (∑ i, Polynomial.C (conj (c i))*p i)) =
      ∑ i, c i • pc (polyBoundary (p i)) by
      ext x
      simp [polyBoundary_eval, Polynomial.eval_finsetSum, smul_eq_mul]]
  simp only [map_sum, map_smul]
  rfl

theorem adjoint_synthesize_coordinate {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (a : ι → H) (v : H) (i : ι) :
    (synthesize a).adjoint v i = inner ℂ (a i) v := by
  classical
  have h := ContinuousLinearMap.adjoint_inner_right (synthesize a) (EuclideanSpace.single i 1) v
  rw [EuclideanSpace.inner_single_left, synthesize_apply] at h
  simpa [EuclideanSpace.single, PiLp.single_apply] using h

theorem synthesize_mul_boundary {ι : Type*} [Fintype ι] (u : C(Torus,ℂ))
    (a : ι → C(Torus,ℂ)) (c : EuclideanSpace ℂ ι) :
    synthesize (fun i => toL2 (u*a i)) c =
      toL2 (u * ∑ i, c i • a i) := by
  rw [synthesize_apply]
  change _ = (ContinuousMap.toLp 2 σ ℂ) _
  rw [Finset.mul_sum]
  simp only [mul_smul_comm,map_sum,map_smul]
  rfl


theorem toL2_mul_unit_add_sub (u a p q : C(Torus,ℂ)) (hu : ∀ x, ‖u x‖ = 1) :
    ‖toL2 (u*a) - (toL2 (u*p) + toL2 (u*q))‖ =
      ‖toL2 a - (toL2 p + toL2 q)‖ := by
  rw [← toL2_add, ← toL2_add, ← toL2_sub, ← toL2_sub, ← mul_add, ← mul_sub]
  exact toL2_mul_unit _ _ hu

set_option maxHeartbeats 2000000 in
theorem correction_polynomials (f g : SmoothInner) {M : ℕ} {ε η : ℝ}
    (hM : 1 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η) (hsmall : (M:ℝ)^6*ε ≤ 1/2)
    (hηsmall : 8*((M:ℝ)^3+1)*(M:ℝ)^2*η ≤ 1)
    (hmom : ∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ M →
      ‖complexMoment f.f g.f m n‖ ≤ ε) :
    ∃ p q : Polynomial ℂ, p.eval 0 = 0 ∧ q.eval 0 = 0 ∧
      ‖toL2 (polyBoundary p)‖ + ‖toL2 (polyBoundary q)‖ ≤ 8*((M:ℝ)^3+1)*(M:ℝ)*ε ∧
      ∀ i : Grid M,
        ‖complexMoment f.f g.f (i.1.val+1) (i.2.val+1) +
          inner ℂ (toL2 (frameA f g i)) (toL2 (polyBoundary p)) +
          inner ℂ (toL2 (frameB f g i)) (toL2 (pc (polyBoundary q)))‖ ≤
          η*(8*((M:ℝ)^3+1)*(M:ℝ)*ε) := by
  classical
  let T := Grid M
  let a := frameA (M := M) f g
  let b := frameB (M := M) f g
  let u := f.on*g.on
  have hu (x : Torus) : ‖u x‖ = 1 := by simp [u,f.on_norm,g.on_norm]
  let K : ℝ := (M:ℝ)^3+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hK₁ : 1 ≤ K := by dsimp [K]; linarith [show 0 ≤ (M:ℝ)^3 by positivity]
  have hcard : (Fintype.card T : ℝ) = (M:ℝ)^2 := by simp [T,Grid,pow_two]
  have hfM (i : Fin M) : ((i.val+1 : ℕ) : ℝ) ≤ M := by exact_mod_cast i.isLt
  choose pa qa hpa hAe using fun i : T => poly_positive_split (a i) hη
  choose pb qb hqb hBe using fun i : T => poly_negative_split (b i) hη
  let P (i : T) := toL2 (polyBoundary (pa i))
  let Q (i : T) := toL2 (pc (polyBoundary (qb i)))
  let X (i : T) := toL2 (pc (polyBoundary (qa i)))
  let Z (i : T) := toL2 (u * polyBoundary (pb i))
  let V (i : T) := toL2 (u * pc (polyBoundary (qb i)))
  have hQa (i : T) : inner ℂ (X i) (P i) = 0 :=
    analytic_boundary_conj_orthogonal (analyticPoly _) (analyticPoly _) (by rw [hpa,mul_zero])
  have hXZ (i j : T) : inner ℂ (X i) (Z j) = 0 := by
    have hAn := (f.analytic.mul g.analytic).mul (analyticPoly (pb j))
    have hzero : (qa i).eval 0 * (((f.f*g.f)*(pb j).eval) 0) = 0 := by
      simp [Pi.mul_apply, f.center]
    have he := analytic_boundary_conj_orthogonal (analyticPoly (qa i)) hAn hzero
    change inner ℂ (X i) (toL2 (onCircle _ (boundary_is_cont hAn))) = 0 at he
    exact he
  have hab (i : T) : ‖toL2 (a i)‖ ≤ (M:ℝ) :=
    toL2_norm_le_of_bound _ (by positivity) fun x => (frameA_norm f g i x).trans_le (hfM i.1)
  have hbb (i : T) : ‖toL2 (u*b i)‖ ≤ (M:ℝ) := by
    rw [toL2_mul_unit _ _ hu]
    exact toL2_norm_le_of_bound _ (by positivity) fun x =>
      (frameB_norm f g i x).trans_le (hfM i.2)
  have hxb (i : T) : ‖X i‖ ≤ (M:ℝ)+η := by
    have h₁ := norm_right_of_orthogonal (show inner ℂ (P i) (X i) = 0 by
      rw [← inner_conj_symm, hQa, map_zero])
    have h₂ : ‖P i+X i‖ ≤ ‖toL2 (a i)‖+η := by
      have hh := norm_add_le (toL2 (a i)) (- (toL2 (a i)-(P i+X i)))
      rw [← sub_eq_add_neg, sub_sub_cancel, norm_neg] at hh
      exact hh.trans (add_le_add_right (hAe i) _)
    exact h₁.trans (h₂.trans (add_le_add_left (hab i) _))
  have hAe' (i : T) : ‖toL2 (a i)-(X i+P i)‖ ≤ η := by
    rw [add_comm]
    exact hAe i
  have hBe' (i : T) : ‖toL2 (u*b i)-(Z i+V i)‖ ≤ η :=
    (toL2_mul_unit_add_sub u _ _ _ hu).trans_le (hBe i)
  let LA := synthesize P
  let LB := synthesize Q
  have hL (c : EuclideanSpace ℂ T) : ‖c‖ ≤ (4*K)*(‖LA c‖+‖LB c‖) := by
    have hLo := synthesize_cross_lower (fun i => toL2 (a i))
      (fun i => toL2 (u*b i)) (fun i : T => ((i.1.val+1 : ℕ) : ℝ) * ((i.2.val+1 : ℕ) : ℝ))
      (δ := (M:ℝ)^2*ε) (by positivity)
      (fun i => one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast Nat.succ_pos i.1.val) (by exact_mod_cast Nat.succ_pos i.2.val))
      (frame_inner_diag f g) (frame_inner_off f g hε hmom) c
    rw [hcard] at hLo
    have hl : ‖c‖^2/2 ≤ (inner ℂ (synthesize (fun i => toL2 (a i)) c)
        (synthesize (fun i => toL2 (u*b i)) c)).re := by
      nlinarith [mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖c‖)]
    have ha₁ := synthesize_norm_le _ hab c
    have hb₁ := synthesize_norm_le _ hbb c
    have hx₁ := synthesize_norm_le _ hxb c
    rw [hcard] at ha₁ hb₁ hx₁
    have hB : ‖synthesize V c‖ = ‖LB c‖ := by
      unfold LB V Q
      rw [synthesize_mul_boundary]
      have hsum := synthesize_mul_boundary (1 : C(Torus,ℂ))
        (fun i : T => pc (polyBoundary (qb i))) c
      simp only [one_mul] at hsum
      rw [hsum]
      exact toL2_mul_unit _ _ hu
    -- Use the same uniform bound for all terms in the split.
    have hX' : ‖synthesize X c‖ ≤ ((M:ℝ)^3+(M:ℝ)^2*η)*‖c‖ := by
      convert hx₁ using 1 <;> ring
    have hη' : (M:ℝ)^2*η ≤ 1 := by
      have hkk : 1 ≤ 8*K := by linarith
      have hh := mul_le_mul_of_nonneg_right hkk (show 0 ≤ (M:ℝ)^2*η by positivity)
      dsimp only [K] at hh
      nlinarith
    have hX'' : ‖synthesize X c‖ ≤ K*‖c‖ :=
      hX'.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _))
    have hA'' : ‖synthesize (fun i => toL2 (a i)) c‖ ≤ K*‖c‖ := by
      dsimp [K]
      nlinarith [norm_nonneg c]
    have hB'' : ‖synthesize (fun i => toL2 (u*b i)) c‖ ≤ K*‖c‖ := by
      dsimp [K]
      nlinarith [norm_nonneg c]
    have hE₁ : ‖synthesize (fun i => toL2 (a i)) c -
        (synthesize X c+synthesize P c)‖ ≤ ((M:ℝ)^2*η)*‖c‖ := by
      rw [synthesize_add,synthesize_sub]
      simpa only [hcard] using synthesize_norm_le _ hAe' c
    have hE₂ : ‖synthesize (fun i => toL2 (u*b i)) c -
        (synthesize Z c+synthesize V c)‖ ≤ ((M:ℝ)^2*η)*‖c‖ := by
      rw [synthesize_add,synthesize_sub]
      simpa only [hcard] using synthesize_norm_le _ hBe' c
    have h := split_cross_norm (norm_nonneg c) hK.le (by positivity) hA'' hB'' hX''
      (synthesize_orthogonal X Z hXZ c c) hE₁ hE₂ hl (by
        dsimp [K]
        nlinarith [hηsmall])
    simpa only [hB,LA] using h
  let y : EuclideanSpace ℂ T := WithLp.toLp 2
    (fun i : T => -complexMoment f.f g.f (i.1.val+1) (i.2.val+1))
  have hy : ‖y‖ ≤ (M:ℝ)*ε := by
    have hb (i : T) : ‖y i‖ ≤ ε := by
      simpa [y] using hmom (i.1.val+1) (i.2.val+1) (by omega) i.1.isLt (by omega) i.2.isLt
    have h := calc
      ‖y‖^2 = ∑ i : T, ‖y i‖^2 := EuclideanSpace.norm_sq_eq y
      _ ≤ ∑ _ : T, ε^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
      _ = ((M:ℝ)*ε)^2 := by simp [hcard,mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h
  obtain ⟨c,hc,hcn⟩ := solve_gram LA LB (by positivity) hL y
  let p := ∑ i : T, Polynomial.C (c i)*pa i
  let q := ∑ i : T, Polynomial.C (conj (c i))*qb i
  have hp : LA c = toL2 (polyBoundary p) := synthesize_poly pa c
  have hq : LB c = toL2 (pc (polyBoundary q)) := synthesize_poly_conj qb c
  have hp0 : p.eval 0 = 0 := by simp [p,Polynomial.eval_finsetSum,hpa]
  have hq0 : q.eval 0 = 0 := by simp [q,Polynomial.eval_finsetSum,hqb]
  have hcn' : ‖LA c‖+‖LB c‖ ≤ 8*K*(M:ℝ)*ε := by
    nlinarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*(4*K) by positivity)]
  have hqnorm : ‖toL2 (pc (polyBoundary q))‖ = ‖toL2 (polyBoundary q)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [toL2_norm_sq, pc_apply, Complex.norm_conj]
  refine ⟨p,q,hp0,hq0,by simpa only [hp,hq,hqnorm,K] using hcn',?_⟩
  intro i
  have hc_i := congrArg (fun v : EuclideanSpace ℂ T => v i) hc
  change (LA.adjoint (LA c)) i + (LB.adjoint (LB c)) i = y i at hc_i
  simp only [LA,LB, adjoint_synthesize_coordinate] at hc_i
  change inner ℂ (P i) (LA c) + inner ℂ (Q i) (LB c) = _ at hc_i
  have hap : inner ℂ (X i) (LA c) = 0 := by
    rw [hp]
    exact analytic_boundary_conj_orthogonal (analyticPoly _) (analyticPoly _) (by rw [hp0,mul_zero])
  have hbq : inner ℂ (toL2 (polyBoundary (pb i))) (LB c) = 0 := by
    rw [hq, ← inner_conj_symm]
    have h : inner ℂ (toL2 (pc (polyBoundary q))) (toL2 (polyBoundary (pb i))) = 0 :=
      analytic_boundary_conj_orthogonal (analyticPoly _) (analyticPoly _) (by rw [hq0,zero_mul])
    rw [h,map_zero]
  have he : complexMoment f.f g.f (i.1.val+1) (i.2.val+1) +
          inner ℂ (toL2 (a i)) (toL2 (polyBoundary p)) +
          inner ℂ (toL2 (b i)) (toL2 (pc (polyBoundary q))) =
        inner ℂ (toL2 (a i)-(P i+X i)) (LA c) +
        inner ℂ (toL2 (b i)-(toL2 (polyBoundary (pb i))+Q i)) (LB c) := by
    rw [← hp, ← hq, inner_sub_left, inner_sub_left, inner_add_left, inner_add_left, hap, hbq]
    change _ = -complexMoment f.f g.f (i.1.val+1) (i.2.val+1) at hc_i
    linear_combination hc_i
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hAe i) (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hBe i) (norm_nonneg _)))).trans
      (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hcn' hη.le))


theorem truncate_polynomial (p : Polynomial ℂ) (hp : p.eval 0 = 0)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) :
    ∃ h : ℂ → ℂ, ∃ ha : AnalyticOnNhd ℂ h (Metric.closedBall 0 1),
      h 0 = 0 ∧
      (∀ x : Torus, ‖h (phase x)‖ ≤ τ ∧ ‖h (phase x)‖ ≤ ‖p.eval (phase x)‖) ∧
      ‖toL2 (onCircle h (boundary_is_cont ha))‖ ≤ ‖toL2 (polyBoundary p)‖ ∧
      (∫ x : Torus, ‖h (phase x)-p.eval (phase x)‖ ∂σ) ≤
        (5*‖toL2 (polyBoundary p)‖^2+16*η^2)/(2*τ) := by
  obtain ⟨H, Him, hHb, hHc⟩ := poly_real_majorant p hη
  let d : ℂ → ℂ := fun z => 1 + (τ⁻¹ : ℝ) * H.eval z
  have hdA : AnalyticOnNhd ℂ d (Metric.closedBall 0 1) :=
    analyticOnNhd_const.add (analyticOnNhd_const.mul (analyticPoly H))
  have hdre (z : ℂ) : (d z).re = 1 + τ⁻¹*(H.eval z).re := by
    simp [d,Complex.mul_re]
  have hd₁ (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) : 1 ≤ ‖d z‖ :=
    (by rw [hdre]; linarith [mul_nonneg (inv_nonneg.mpr hτ.le) (hHc z hz)] : 1 ≤ (d z).re).trans
      (Complex.re_le_norm _)
  have hdn (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) : d z ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le (hd₁ z hz)))
  let h : ℂ → ℂ := fun z => p.eval z / d z
  have ha : AnalyticOnNhd ℂ h (Metric.closedBall 0 1) := (analyticPoly p).div hdA hdn
  have hb (x : Torus) : ‖h (phase x)‖ ≤ τ ∧ ‖h (phase x)‖ ≤ ‖p.eval (phase x)‖ := by
    have hz := Metric.sphere_subset_closedBall (phase_sphere x)
    have hdpos : 0 < ‖d (phase x)‖ := zero_lt_one.trans_le (hd₁ _ hz)
    have hh : ‖p.eval (phase x)‖ ≤ τ * ‖d (phase x)‖ := calc
      _ ≤ (H.eval (phase x)).re := (hHb x).1
      _ ≤ τ * (d (phase x)).re := by
        rw [hdre,mul_add,← mul_assoc,mul_inv_cancel₀ hτ.ne',one_mul,mul_one]
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hτ.le
    change ‖p.eval (phase x) / d (phase x)‖ ≤ τ ∧
      ‖p.eval (phase x) / d (phase x)‖ ≤ ‖p.eval (phase x)‖
    rw [norm_div]
    exact ⟨(div_le_iff₀ hdpos).mpr hh, div_le_self (norm_nonneg _) (hd₁ _ hz)⟩
  refine ⟨h,ha,by simp [h,hp],hb,?_ ,?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [toL2_norm_sq,toL2_norm_sq]
    apply integral_mono
    · exact ((onCircle h (boundary_is_cont ha)).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((polyBoundary p).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact fun x => pow_le_pow_left₀ (norm_nonneg _) (hb x).2 2
  have hdiff (x : Torus) : ‖h (phase x)-p.eval (phase x)‖ ≤
      (‖p.eval (phase x)‖^2+‖H.eval (phase x)‖^2)/(2*τ) := by
    have hz := Metric.sphere_subset_closedBall (phase_sphere x)
    have he : h (phase x)-p.eval (phase x) =
        -(p.eval (phase x)*((τ⁻¹ : ℝ):ℂ)*H.eval (phase x))/d (phase x) := by
      change p.eval (phase x)/d (phase x)-p.eval (phase x) = _
      field_simp [hdn _ hz]
      unfold d
      ring
    rw [he,norm_div,norm_neg,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
    calc
      _ ≤ ‖p.eval (phase x)‖*τ⁻¹*‖H.eval (phase x)‖ :=
        div_le_self (by positivity) (hd₁ _ hz)
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity : 0 < 2*τ)]
        rw [show ‖p.eval (phase x)‖*τ⁻¹*‖H.eval (phase x)‖*(2*τ) =
            (2*‖p.eval (phase x)‖*‖H.eval (phase x)‖)*(τ*τ⁻¹) by ring,
          mul_inv_cancel₀ hτ.ne',mul_one]
        nlinarith [sq_nonneg (‖p.eval (phase x)‖-‖H.eval (phase x)‖)]
  have hi {u : Torus → ℝ} (hu : Continuous u) : Integrable u σ :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiP : Continuous (fun x : Torus => ‖p.eval (phase x)‖^2) :=
    (p.continuous.comp phase_continuous).norm.pow 2
  have hiH : Continuous (fun x : Torus => ‖H.eval (phase x)‖^2) :=
    (H.continuous.comp phase_continuous).norm.pow 2
  have hI : Integrable (fun x : Torus => ‖h (phase x)-p.eval (phase x)‖) σ :=
    hi (((onCircle h (boundary_is_cont ha)).continuous.sub (polyBoundary p).continuous).norm)
  have hInt := integral_mono hI (hi ((hiP.add hiH).div_const (2*τ))) hdiff
  have hnorm := poly_majorant_L2 p H hη.le Him
    (fun x => ⟨(norm_nonneg _).trans (hHb x).1, (hHb x).2⟩)
  calc
    _ ≤ ∫ x : Torus, (‖p.eval (phase x)‖^2+‖H.eval (phase x)‖^2)/(2*τ) ∂σ := hInt
    _ = (‖toL2 (polyBoundary p)‖^2+‖toL2 (polyBoundary H)‖^2)/(2*τ) := by
      rw [toL2_norm_sq,toL2_norm_sq, integral_div, integral_add (hi hiP) (hi hiH)]
      rfl
    _ ≤ _ := (div_le_div_iff_of_pos_right (by positivity)).mpr (by linarith)

theorem pow_variation {a h : ℂ} {τ : ℝ} (ha : ‖a‖ ≤ 1) (hh : ‖h‖ ≤ τ) (m : ℕ) :
    ‖(a+h)^m-a^m‖ ≤ (m:ℝ)*(1+τ)^m*‖h‖ ∧
      ‖(a+h)^m-a^m-(m:ℂ)*a^(m-1)*h‖ ≤ (m:ℝ)^2*(1+τ)^m*‖h‖^2 := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hh
  have hT : 1 ≤ 1+τ := by linarith
  have hab : ‖a+h‖ ≤ 1+τ := (norm_add_le _ _).trans (add_le_add ha hh)
  have haN (n : ℕ) : ‖a^n‖ ≤ 1 := by
    rw [norm_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) ha n
  induction m with
  | zero => simp
  | succ m ih =>
    have hTm : 1 ≤ (1+τ)^m := one_le_pow₀ hT
    have hD : (a+h)^(m+1)-a^(m+1) = (a+h)*((a+h)^m-a^m)+h*a^m := by
      rw [pow_succ,pow_succ]
      ring
    have hR : (a+h)^(m+1)-a^(m+1)-((m+1 : ℕ) : ℂ)*a^m*h =
        (a+h)*((a+h)^m-a^m-(m:ℂ)*a^(m-1)*h)+(m:ℂ)*a^(m-1)*h^2 := by
      by_cases hm : m = 0
      · subst m
        simp
      · rw [hD,Nat.cast_add,Nat.cast_one]
        rw [← show a^(m-1)*a = a^m by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]]
        ring
    constructor
    · rw [hD]
      have h₁ := mul_le_mul hab ih.1 (norm_nonneg _) (by linarith : 0 ≤ 1+τ)
      have h₂ : ‖h‖ * ‖a^m‖ ≤ (1+τ)^(m+1)*‖h‖ := by
        have := mul_le_mul (haN m) (le_refl ‖h‖) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
        have := mul_le_mul_of_nonneg_right (one_le_pow₀ hT (n := m+1)) (norm_nonneg h)
        linarith
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul,Nat.cast_succ,pow_succ]
      rw [pow_succ] at h₂
      nlinarith
    · rw [Nat.succ_sub_one,hR]
      have h₁ := mul_le_mul hab ih.2 (norm_nonneg _) (by linarith : 0 ≤ 1+τ)
      have h₂ : (m:ℝ)*‖a^(m-1)‖*‖h‖^2 ≤
          (m:ℝ)*(1+τ)^(m+1)*‖h‖^2 := by
        gcongr
        exact (haN _).trans (one_le_pow₀ hT)
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul,Complex.norm_natCast,Nat.cast_succ]
      rw [norm_pow h] 
      refine (add_le_add h₁ h₂).trans ?_
      have hnm : (m:ℝ)^2+(m:ℝ) ≤ ((m:ℝ)+1)^2 := by nlinarith
      have hle := mul_le_mul_of_nonneg_right hnm (show 0 ≤ (1+τ)^(m+1)*‖h‖^2 by positivity)
      rw [pow_succ] at hle ⊢
      convert hle using 1 <;> ring


theorem pow_add_one_le_three {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ} (hN : (N:ℝ)*τ ≤ 1) :
    (1+τ)^N ≤ 3 := calc
  _ ≤ (Real.exp τ)^N := pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp τ) _
  _ = Real.exp ((N:ℝ)*τ) := by rw [Real.exp_nat_mul]
  _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hN
  _ ≤ 3 := Real.exp_one_lt_three.le

theorem mixed_variation {a b h k : ℂ} {τ : ℝ} {M m n : ℕ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hh : ‖h‖ ≤ τ) (hk : ‖k‖ ≤ τ)
    (hm : m ≤ M) (hn : n ≤ M) (hτ : 2*(M:ℝ)*τ ≤ 1) :
    ‖(a+h)^m*(b+k)^n-a^m*b^n-(m:ℂ)*a^(m-1)*b^n*h-(n:ℂ)*a^m*b^(n-1)*k‖ ≤
      6*(M:ℝ)^2*(‖h‖^2+‖k‖^2) := by
  have hτ₀ := (norm_nonneg h).trans hh
  have hW : (1+τ)^(m+n) ≤ 3 := pow_add_one_le_three hτ₀ (by
    have hm' : (m:ℝ) ≤ M := by exact_mod_cast hm
    have hn' : (n:ℝ) ≤ M := by exact_mod_cast hn
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (add_le_add hm' hn') hτ₀])
  have hWm : (1+τ)^m ≤ 3 :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+τ) (by omega : m ≤ m+n)).trans hW
  have hWn : (1+τ)^n ≤ 3 :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+τ) (by omega : n ≤ m+n)).trans hW
  have hA := pow_variation ha hh m
  have hB := pow_variation hb hk n
  let rA := (a+h)^m-a^m-(m:ℂ)*a^(m-1)*h
  let rB := (b+k)^n-b^n-(n:ℂ)*b^(n-1)*k
  let dA := (m:ℂ)*a^(m-1)*h
  have hA0 (j : ℕ) : ‖a^j‖ ≤ 1 := by
    rw [norm_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) ha j
  have hB1 : ‖(b+k)^n‖ ≤ (1+τ)^n := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add hb hk)) _
  have hdA : ‖dA‖ ≤ (m:ℝ)*‖h‖ := by
    simp only [dA,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (hA0 _)) (norm_nonneg _)
  have he : (a+h)^m*(b+k)^n-a^m*b^n-(m:ℂ)*a^(m-1)*b^n*h-(n:ℂ)*a^m*b^(n-1)*k =
      rA*(b+k)^n + a^m*rB + dA*((b+k)^n-b^n) := by dsimp [rA,rB,dA]; ring
  have hm' : (m:ℝ) ≤ M := by exact_mod_cast hm
  have hn' : (n:ℝ) ≤ M := by exact_mod_cast hn
  have G₁ : ‖rA*(b+k)^n‖ ≤ 3*(M:ℝ)^2*‖h‖^2 := by
    rw [norm_mul]
    refine (mul_le_mul hA.2 hB1 (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ = ((m:ℝ)^2*‖h‖^2)*(1+τ)^(m+n) := by rw [pow_add]; ring
      _ ≤ ((M:ℝ)^2*‖h‖^2)*3 := by gcongr
      _ = _ := by ring
  have G₂ : ‖a^m*rB‖ ≤ 3*(M:ℝ)^2*‖k‖^2 := by
    rw [norm_mul]
    refine (mul_le_mul (hA0 m) hB.2 (norm_nonneg _) (by norm_num)).trans ?_
    simpa only [one_mul] using (show (n:ℝ)^2*(1+τ)^n*‖k‖^2 ≤ (M:ℝ)^2*3*‖k‖^2 by
      gcongr) |>.trans_eq (by ring)
  have G₃ : ‖dA*((b+k)^n-b^n)‖ ≤ 3*(M:ℝ)^2*(‖h‖*‖k‖) := by
    rw [norm_mul]
    refine (mul_le_mul hdA hB.1 (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ ≤ ((M:ℝ)*‖h‖)*((M:ℝ)*3*‖k‖) := by gcongr
      _ = _ := by ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add G₁ G₂)) G₃).trans ?_)
  nlinarith [mul_nonneg (show 0 ≤ (M:ℝ)^2 by positivity) (sq_nonneg (‖h‖-‖k‖))]


theorem continuous_integrable {E : Type*} [NormedAddCommGroup E] {f : Torus → E}
    (hf : Continuous f) : Integrable f σ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem variation_moment_integral (f g : SmoothInner) {h k : ℂ → ℂ}
    (hhA : AnalyticOnNhd ℂ h (Metric.closedBall 0 1))
    (hkA : AnalyticOnNhd ℂ k (Metric.closedBall 0 1)) {τ : ℝ} {M : ℕ}
    (hh : ∀ x : Torus, ‖h (phase x)‖ ≤ τ) (hk : ∀ x : Torus, ‖k (phase x)‖ ≤ τ)
    (hτ : 2*(M:ℝ)*τ ≤ 1) (i : Grid M) :
    ‖complexMoment (f.f+h) (g.f+k) (i.1.val+1) (i.2.val+1) -
      (complexMoment f.f g.f (i.1.val+1) (i.2.val+1) +
        inner ℂ (toL2 (frameA f g i)) (toL2 (onCircle h (boundary_is_cont hhA))) +
        inner ℂ (toL2 (frameB f g i)) (toL2 (pc (onCircle k (boundary_is_cont hkA)))))‖ ≤
    6*(M:ℝ)^2*(‖toL2 (onCircle h (boundary_is_cont hhA))‖^2 +
      ‖toL2 (onCircle k (boundary_is_cont hkA))‖^2) := by
  let F := f.on
  let G := g.on
  let H := onCircle h (boundary_is_cont hhA)
  let K := onCircle k (boundary_is_cont hkA)
  let m := i.1.val+1
  let n := i.2.val+1
  let R : C(Torus,ℂ) := (F+H)^m * pc ((G+K)^n) -
    (F^m * pc (G^n) + pc (frameA f g i)*H + pc (frameB f g i)*pc K)
  have he : complexMoment (f.f+h) (g.f+k) m n -
      (complexMoment f.f g.f m n +
        inner ℂ (toL2 (frameA f g i)) (toL2 H) +
        inner ℂ (toL2 (frameB f g i)) (toL2 (pc K))) =
      ∫ x : Torus, R x ∂σ := by
    rw [toL2_inner,toL2_inner]
    have h₁ := continuous_integrable (F^m * pc (G^n)).continuous
    have h₂ := continuous_integrable (pc (frameA f g i)*H).continuous
    have h₃ := continuous_integrable (pc (frameB f g i)*pc K).continuous
    have h₄ := continuous_integrable ((F+H)^m * pc ((G+K)^n)).continuous
    change (∫ x : Torus, ((F+H)^m * pc ((G+K)^n)) x ∂σ) -
        ((∫ x : Torus, (F^m * pc (G^n)) x ∂σ) +
        (∫ x : Torus, (pc (frameA f g i)*H) x ∂σ) +
        (∫ x : Torus, (pc (frameB f g i)*pc K) x ∂σ)) = _
    have H12 := integral_add h₁ h₂
    have H123 := integral_add (h₁.add h₂) h₃
    have H4 := integral_sub h₄ (h₁.add h₂ |>.add h₃)
    simp only [Pi.add_apply] at H12 H123 H4
    rw [← H12,← H123,← H4]
    rfl
  rw [he]
  change _ ≤ 6*(M:ℝ)^2*(‖toL2 H‖^2+‖toL2 K‖^2)
  have hiH : Integrable (fun x : Torus => ‖H x‖^2) σ := continuous_integrable (H.continuous.norm.pow 2)
  have hiK : Integrable (fun x : Torus => ‖K x‖^2) σ := continuous_integrable (K.continuous.norm.pow 2)
  rw [toL2_norm_sq,toL2_norm_sq,← integral_add hiH hiK, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (continuous_integrable
      (((H.continuous.norm.pow 2).add (K.continuous.norm.pow 2)).const_mul _))
  apply Eventually.of_forall
  intro x
  have hp := mixed_variation (b := conj (g.on x)) (f.on_norm x).le (by rw [Complex.norm_conj,g.on_norm])
    (hh x) (by rw [Complex.norm_conj]; exact hk x)
    (m := m) (n := n) (by exact i.1.isLt) (by exact i.2.isLt) hτ
  have hR : R x = (F x+H x)^m*(conj (G x)+conj (K x))^n -
      F x^m*(conj (G x))^n - (m:ℂ)*F x^(m-1)*(conj (G x))^n*H x -
      (n:ℂ)*F x^m*(conj (G x))^(n-1)*conj (K x) := by
    simp only [R,ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
      ContinuousMap.add_apply,pc_apply,frameA,frameB,ContinuousMap.smul_apply,smul_eq_mul,
      map_add,map_mul,map_pow,map_natCast,map_one,Complex.conj_conj,Nat.cast_add,Nat.cast_one,
      m,n,F,G,Nat.add_sub_cancel]
    ring
  rw [hR]
  simpa only [F,G,H,K,onCircle_eq,Complex.norm_conj,Pi.add_apply,Pi.pow_apply] using hp

theorem linear_truncation_error {a b h : C(Torus,ℂ)} {M e : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ M)
    (hb : (∫ x : Torus, ‖h x-b x‖ ∂σ) ≤ e) :
    ‖inner ℂ (toL2 a) (toL2 h)-inner ℂ (toL2 a) (toL2 b)‖ ≤ M*e := by
  have hM := (norm_nonneg _).trans (ha 0)
  rw [← inner_sub_right, ← toL2_sub, toL2_inner]
  refine (norm_integral_le_of_norm_le
      (continuous_integrable (((h-b).continuous.norm).const_mul M))
      (Eventually.of_forall fun x => ?_)).trans ?_
  · rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb hM

theorem analytic_correction (f g : SmoothInner) {M : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hM : 1 ≤ M) (hsmall : 65536*(M:ℝ)^10*τ ≤ 1)
    (hmom : ∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ M →
      ‖complexMoment f.f g.f m n‖ ≤ τ^2) :
    ∃ h k : ℂ → ℂ,
      AnalyticOnNhd ℂ h (Metric.closedBall 0 1) ∧ AnalyticOnNhd ℂ k (Metric.closedBall 0 1) ∧
      h 0 = 0 ∧ k 0 = 0 ∧
      (∀ x : Torus, ‖h (phase x)‖ ≤ τ ∧ ‖k (phase x)‖ ≤ τ) ∧
      ∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ M →
        ‖complexMoment (f.f+h) (g.f+k) m n‖ ≤ τ^2/16 := by
  let X : ℝ := M
  have hX : 1 ≤ X := by dsimp [X]; exact_mod_cast hM
  have hXp {a b : ℕ} (hab : a ≤ b) : X^a ≤ X^b := pow_le_pow_right₀ hX hab
  have hτ₁ : τ ≤ 1 := by
    have h := hXp (a := 0) (b := 10) (by decide)
    rw [pow_zero] at h
    have hh := mul_le_mul_of_nonneg_right h hτ.le
    dsimp only [X] at hh
    linarith
  have hτ₂ : τ^2 ≤ τ := by nlinarith [mul_le_mul_of_nonneg_left hτ₁ hτ.le]
  have hC : 8*(X^3+1)*X ≤ 16*X^4 := by
    have h := hXp (a := 0) (b := 3) (by decide)
    rw [pow_zero] at h
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ X by linarith)]
  have hsmall' (d : ℕ) (hd : d ≤ 10) : 65536*X^d*τ ≤ 1 := calc
    _ ≤ 65536*X^10*τ := by gcongr
    _ ≤ _ := hsmall
  have hlin : X^6*τ^2 ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left hτ₂ (show 0 ≤ X^6 by positivity)
    linarith [hsmall' 6 (by decide)]
  have heta : 8*(X^3+1)*X^2*τ^2 ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_right hC (show 0 ≤ X*τ^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hτ₂ (show 0 ≤ X^5 by positivity)
    linarith [hsmall' 5 (by decide)]
  have htw : 2*X*τ ≤ 1 := by simpa only [pow_one] using (show 2*X^1*τ ≤ 1 by linarith [hsmall' 1 (by decide)])
  obtain ⟨p,q,hp0,hq0,hL,hres⟩ := correction_polynomials f g hM (sq_nonneg τ) (sq_pos_of_pos hτ)
    hlin heta hmom
  obtain ⟨h,hhA,hh0,hhb,hhL,herr⟩ := truncate_polynomial p hp0 (sq_pos_of_pos hτ) hτ
  obtain ⟨k,hkA,hk0,hkb,hkL,kerr⟩ := truncate_polynomial q hq0 (sq_pos_of_pos hτ) hτ
  refine ⟨h,k,hhA,hkA,hh0,hk0,fun x => ⟨(hhb x).1,(hkb x).1⟩,?_⟩
  intro m n hm hm' hn hn'
  let i : Grid M := (⟨m-1,by omega⟩, ⟨n-1,by omega⟩)
  have hi₁ : i.1.val+1 = m := by dsimp [i]; omega
  have hi₂ : i.2.val+1 = n := by dsimp [i]; omega
  let U := toL2 (polyBoundary p)
  let V := toL2 (polyBoundary q)
  let H := onCircle h (boundary_is_cont hhA)
  let K := onCircle k (boundary_is_cont hkA)
  have hL' : ‖U‖+‖V‖ ≤ 16*X^4*τ^2 :=
    hL.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  have hSq : ‖U‖^2+‖V‖^2 ≤ 256*X^8*τ^4 := by
    have h := pow_le_pow_left₀ (show 0 ≤ ‖U‖+‖V‖ by positivity) hL' 2
    nlinarith [mul_nonneg (norm_nonneg U) (norm_nonneg V)]
  have hv := variation_moment_integral f g hhA hkA (fun x => (hhb x).1)
    (fun x => (hkb x).1) htw i
  rw [hi₁, hi₂] at hv
  have ha (x : Torus) : ‖frameA f g i x‖ ≤ X :=
    (frameA_norm f g i x).trans_le (by dsimp [X]; exact_mod_cast i.1.isLt)
  have hb (x : Torus) : ‖frameB f g i x‖ ≤ X :=
    (frameB_norm f g i x).trans_le (by dsimp [X]; exact_mod_cast i.2.isLt)
  have hd₁ := linear_truncation_error (a := frameA f g i)
    (b := polyBoundary p) (h := H) ha herr
  have hd₂ := linear_truncation_error (a := frameB f g i)
    (b := pc (polyBoundary q)) (h := pc K) hb (by
      simpa only [pc_apply, ← map_sub,Complex.norm_conj,polyBoundary_eval,onCircle_eq,H,K] using kerr)
  have hr := hres i
  rw [hi₁,hi₂] at hr
  let d₁ := inner ℂ (toL2 (frameA f g i)) (toL2 H) -
    inner ℂ (toL2 (frameA f g i)) U
  let d₂ := inner ℂ (toL2 (frameB f g i)) (toL2 (pc K)) -
    inner ℂ (toL2 (frameB f g i)) (toL2 (pc (polyBoundary q)))
  let y := complexMoment f.f g.f m n +
    inner ℂ (toL2 (frameA f g i)) U +
    inner ℂ (toL2 (frameB f g i)) (toL2 (pc (polyBoundary q)))
  let z := complexMoment (f.f+h) (g.f+k) m n
  let r := z-(complexMoment f.f g.f m n +
    inner ℂ (toL2 (frameA f g i)) (toL2 H) +
    inner ℂ (toL2 (frameB f g i)) (toL2 (pc K)))
  have hnorm : ‖z‖ ≤ ‖r‖+‖y‖+‖d₁‖+‖d₂‖ := by
    rw [show z = r+y+d₁+d₂ by dsimp [r,y,d₁,d₂]; ring]
    exact (norm_add_le _ _).trans (add_le_add_left
      ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
  have h₁ : ‖d₁‖+‖d₂‖ ≤ 656*X^9*τ^3 := by
    refine (add_le_add hd₁ hd₂).trans ?_
    have hX8 : 1 ≤ X^8 := one_le_pow₀ hX
    simp_rw [← mul_div_assoc]
    rw [← add_div,div_le_iff₀ (show 0 < 2*τ by positivity)]
    have hT := mul_le_mul_of_nonneg_right hX8 (show 0 ≤ τ^4 by positivity)
    have hS := mul_le_mul_of_nonneg_left hSq (show 0 ≤ X by positivity)
    have hT' := mul_le_mul_of_nonneg_left hT (show 0 ≤ X by positivity)
    nlinarith [hS,hT']
  have h₂ : ‖r‖ ≤ 1536*X^10*τ^4 := by
    refine hv.trans ?_
    have h := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hhL 2)
      (pow_le_pow_left₀ (norm_nonneg _) hkL 2)
    have h' := mul_le_mul_of_nonneg_left (h.trans hSq) (show 0 ≤ 6*X^2 by positivity)
    linarith
  have h₃ : ‖y‖ ≤ 16*X^4*τ^4 := by
    have hh := mul_le_mul_of_nonneg_right hC (show 0 ≤ τ^4 by positivity)
    exact (hr.trans (by nlinarith [hh]))
  have hX₉ := mul_le_mul_of_nonneg_right (hXp (a := 9) (b := 10) (by decide))
    (show 0 ≤ τ^3 by positivity)
  have hX₄ := mul_le_mul_of_nonneg_right (hXp (a := 4) (b := 10) (by decide))
    (show 0 ≤ τ^4 by positivity)
  have ht₄ : X^10*τ^4 ≤ X^10*τ^3 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ.le hτ₁ (by decide : 3 ≤ 4)) (by positivity)
  have hgoal := mul_le_mul_of_nonneg_right hsmall (sq_nonneg τ)
  change ‖z‖ ≤ _
  dsimp only [X] at *
  nlinarith


theorem norm_pow_sub_pow_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (m : ℕ) :
    ‖a^m-b^m‖ ≤ (m:ℝ)*‖a-b‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show a^(m+1)-b^(m+1) = a*(a^m-b^m)+(a-b)*b^m by simp only [pow_succ]; ring]
    have hbp : ‖b^m‖ ≤ 1 := by
      rw [norm_pow]
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hb m
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,Nat.cast_succ]
    have h₁ := mul_le_mul ha ih (norm_nonneg _) (show 0 ≤ (1:ℝ) by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left hbp (norm_nonneg (a-b))
    linarith

theorem prob_norm_integral {F : Torus → ℂ} {c : ℝ} (h : ∀ x, ‖F x‖ ≤ c) :
    ‖∫ x, F x ∂σ‖ ≤ c := by
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := σ)
    (Eventually.of_forall h)

theorem complexMoment_close {f g p q : ℂ → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hfa : ContinuousOn f (Metric.sphere 0 1)) (hga : ContinuousOn g (Metric.sphere 0 1))
    (hpa : ContinuousOn p (Metric.sphere 0 1)) (hqa : ContinuousOn q (Metric.sphere 0 1))
    (hf : ∀ x : Torus, ‖f (phase x)‖ ≤ 1) (hg : ∀ x : Torus, ‖g (phase x)‖ ≤ 1)
    (hp : ∀ x : Torus, ‖p (phase x)‖ ≤ 1) (hq : ∀ x : Torus, ‖q (phase x)‖ ≤ 1)
    (hfp : ∀ x : Torus, ‖f (phase x)-p (phase x)‖ ≤ ε)
    (hgq : ∀ x : Torus, ‖g (phase x)-q (phase x)‖ ≤ ε) (m n : ℕ) :
    ‖complexMoment f g m n - complexMoment p q m n‖ ≤ ((m:ℝ)+(n:ℝ))*ε := by
  let F := onCircle f hfa
  let G := onCircle g hga
  let P := onCircle p hpa
  let Q := onCircle q hqa
  have hInt₁ : Integrable (fun x : Torus => f (phase x)^m * conj (g (phase x)^n)) σ :=
    continuous_integrable ((F^m*pc (G^n)).continuous)
  have hInt₂ : Integrable (fun x : Torus => p (phase x)^m * conj (q (phase x)^n)) σ :=
    continuous_integrable ((P^m*pc (Q^n)).continuous)
  rw [complexMoment,complexMoment,← integral_sub hInt₁ hInt₂]
  apply prob_norm_integral
  intro x
  rw [show f (phase x)^m*conj (g (phase x)^n) - p (phase x)^m*conj (q (phase x)^n) =
      (f (phase x)^m-p (phase x)^m)*conj (g (phase x)^n) +
      p (phase x)^m*conj (g (phase x)^n-q (phase x)^n) by rw [map_sub]; ring]
  have hG : ‖g (phase x)^n‖ ≤ 1 := by
    simpa only [norm_pow,one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hg x) n
  have hP : ‖p (phase x)^m‖ ≤ 1 := by
    simpa only [norm_pow,one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hp x) m
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  have h₁ := (norm_pow_sub_pow_le (hf x) (hp x) m).trans
    (mul_le_mul_of_nonneg_left (hfp x) (show 0 ≤ (m:ℝ) by positivity))
  have h₂ := (norm_pow_sub_pow_le (hg x) (hq x) n).trans
    (mul_le_mul_of_nonneg_left (hgq x) (show 0 ≤ (n:ℝ) by positivity))
  nlinarith [mul_le_mul h₁ hG (norm_nonneg _) (show 0 ≤ (m:ℝ)*ε by positivity),
    mul_le_mul hP h₂ (norm_nonneg _) (show 0 ≤ (1:ℝ) by norm_num)]

theorem inner_update_limit (F : C(Torus,ℂ)) (p : Polynomial ℂ)
    (hp : ∀ z ∈ Metric.sphere (0:ℂ) 1, ‖p.eval z‖ < 1) :
    Tendsto (fun j : ℕ => inner ℂ (toL2 F) (toL2 (onCircle
      (analyticUpdate p p.natDegree j)
      (boundary_is_cont (analyticUpdate_analytic p (le_refl _) hp)))))
    atTop (𝓝 (inner ℂ (toL2 F) (toL2 (polyBoundary p)))) := by
  have hz : ∀ z ∈ Metric.sphere (0:ℂ) 1, ‖(0:Polynomial ℂ).eval z‖ < 1 := by simp
  have he := rational_updates_weighted p 0 (pc F) (le_refl p.natDegree) (P := 0) (by simp) hp hz 1 0
  simpa only [pow_one,pow_zero,map_one,one_mul,mul_one,toL2_inner,pc_apply,onCircle_eq,
    polyBoundary_eval,mul_comm] using he

theorem inner_update_distance (F G P : C(Torus,ℂ)) {e : ℝ}
    (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ = 1)
    (hP : ∀ x, ‖P x-F x‖ ≤ e)
    (hclose : ‖inner ℂ (toL2 F) (toL2 G)-inner ℂ (toL2 F) (toL2 P)‖ ≤ e) :
    ‖toL2 G-toL2 F‖^2 ≤ 1-‖toL2 F‖^2+4*e := by
  have h₁ : ‖inner ℂ (toL2 F) (toL2 P)-inner ℂ (toL2 F) (toL2 F)‖ ≤ e := by
    rw [← inner_sub_right,← toL2_sub,toL2_inner]
    apply prob_norm_integral
    intro x
    simp only [ContinuousMap.sub_apply,norm_mul,Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_right (hF x) (norm_nonneg _)).trans (by simpa only [one_mul] using hP x)
  have h₂ : ‖inner ℂ (toL2 F) (toL2 G)-inner ℂ (toL2 F) (toL2 F)‖ ≤ 2*e := by
    rw [show inner ℂ (toL2 F) (toL2 G)-inner ℂ (toL2 F) (toL2 F) =
        (inner ℂ (toL2 F) (toL2 G)-inner ℂ (toL2 F) (toL2 P)) +
        (inner ℂ (toL2 F) (toL2 P)-inner ℂ (toL2 F) (toL2 F)) by ring]
    exact (norm_add_le _ _).trans (by linarith)
  have h₃ := (abs_le.mp ((Complex.abs_re_le_norm _).trans h₂)).1
  rw [Complex.sub_re] at h₃
  change - (2*e) ≤ RCLike.re (inner ℂ (toL2 F) (toL2 G)) -
      RCLike.re (inner ℂ (toL2 F) (toL2 F)) at h₃
  rw [inner_self_eq_norm_sq] at h₃
  have h₄ : ‖toL2 G‖^2 = 1 := by
    rw [toL2_norm_sq]
    simp only [hG,one_pow,integral_const,probReal_univ,one_smul]
  rw [norm_sub_sq (𝕜 := ℂ),h₄,inner_re_symm]
  linarith

theorem smooth_update (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 1))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) {s e δ : ℝ}
    (hs : s < 1) (he : 0 < e) (hδ : 0 < δ)
    (hfb : ∀ z ∈ Metric.sphere 0 1, ‖f z‖ ≤ s) (hgb : ∀ z ∈ Metric.sphere 0 1, ‖g z‖ ≤ s)
    (M : ℕ) :
    ∃ a b : SmoothInner,
      ‖toL2 a.on-toL2 (onCircle f (boundary_is_cont hf))‖^2 ≤
        1-‖toL2 (onCircle f (boundary_is_cont hf))‖^2+δ ∧
      ‖toL2 b.on-toL2 (onCircle g (boundary_is_cont hg))‖^2 ≤
        1-‖toL2 (onCircle g (boundary_is_cont hg))‖^2+δ ∧
      ∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ M →
        ‖complexMoment a.f b.f m n-complexMoment f g m n‖ ≤ e := by
  let η := min ((1-s)/2) (min (δ/4) (e/(4*((M:ℝ)+1))))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηs : η ≤ (1-s)/2 := min_le_left _ _
  have hηδ : 4*η ≤ δ := by
    have h : η ≤ δ/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hηe : (2*(M:ℝ))*η ≤ e/2 := by
    have hh : η ≤ e/(4*((M:ℝ)+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (show 0 < 4*((M:ℝ)+1) by positivity)).mp hh
    nlinarith
  obtain ⟨p,hp,hp0⟩ := polynomial_approximation hf hη
  obtain ⟨q,hq,hq0⟩ := polynomial_approximation hg hη
  have hp' (z : ℂ) (hz : z ∈ Metric.sphere 0 1) : ‖p.eval z‖ < 1 := by
    have h := norm_add_le (p.eval z-f z) (f z)
    rw [sub_add_cancel] at h
    linarith [hp z (Metric.sphere_subset_closedBall hz),hfb z hz]
  have hq' (z : ℂ) (hz : z ∈ Metric.sphere 0 1) : ‖q.eval z‖ < 1 := by
    have h := norm_add_le (q.eval z-g z) (g z)
    rw [sub_add_cancel] at h
    linarith [hq z (Metric.sphere_subset_closedBall hz),hgb z hz]
  let F := onCircle f (boundary_is_cont hf)
  let G := onCircle g (boundary_is_cont hg)
  let A (j : ℕ) := onCircle (analyticUpdate p p.natDegree j)
    (boundary_is_cont (analyticUpdate_analytic p (le_refl _) hp'))
  let B (j : ℕ) := onCircle (analyticUpdate q q.natDegree (j^2))
    (boundary_is_cont (analyticUpdate_analytic q (le_refl _) hq'))
  have hA := Metric.tendsto_nhds.mp (inner_update_limit F p hp') η hη
  have hpow : Tendsto (fun j : ℕ => j^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hB := Metric.tendsto_nhds.mp ((inner_update_limit G q hq').comp hpow) η hη
  have hC : ∀ᶠ j : ℕ in atTop, ∀ i : Grid M,
      dist (complexMoment (analyticUpdate p p.natDegree j) (analyticUpdate q q.natDegree (j^2))
          (i.1.val+1) (i.2.val+1)) (complexMoment p.eval q.eval (i.1.val+1) (i.2.val+1)) < e/2 := by
    apply eventually_all.mpr
    intro i
    exact Metric.tendsto_nhds.mp (rational_updates_approximate p q (le_refl _) (le_refl _) hp' hq'
      (i.1.val+1) (i.2.val+1)) (e/2) (by positivity)
  obtain ⟨j,hjA,hjB,hjC,hj1⟩ := (hA.and (hB.and (hC.and (eventually_ge_atTop (1:ℕ))))).exists
  let a : SmoothInner :=
    ⟨analyticUpdate p p.natDegree j,analyticUpdate_analytic p (le_refl _) hp',by
      simp [analyticUpdate,hp0,hf0,zero_pow (by omega : p.natDegree+j ≠ 0)],
      fun z hz => by
        obtain ⟨x,rfl⟩ := phase_surjective_on_sphere hz
        exact analyticUpdate_inner p (le_refl _) hp' x⟩
  let b : SmoothInner :=
    ⟨analyticUpdate q q.natDegree (j^2),analyticUpdate_analytic q (le_refl _) hq',by
      simp [analyticUpdate,hq0,hg0,zero_pow (show q.natDegree+j^2 ≠ 0 by positivity)],
      fun z hz => by
        obtain ⟨x,rfl⟩ := phase_surjective_on_sphere hz
        exact analyticUpdate_inner q (le_refl _) hq' x⟩
  have hda : ‖toL2 a.on-toL2 F‖^2 ≤ 1-‖toL2 F‖^2+4*η :=
    inner_update_distance F (A j) (polyBoundary p)
      (fun x => (hfb _ (phase_sphere x)).trans hs.le) a.on_norm
      (fun x => (hp _ (Metric.sphere_subset_closedBall (phase_sphere x))).le)
      (by simpa only [A,dist_eq_norm] using hjA.le)
  have hdb : ‖toL2 b.on-toL2 G‖^2 ≤ 1-‖toL2 G‖^2+4*η :=
    inner_update_distance G (B j) (polyBoundary q)
      (fun x => (hgb _ (phase_sphere x)).trans hs.le) b.on_norm
      (fun x => (hq _ (Metric.sphere_subset_closedBall (phase_sphere x))).le)
      (by simpa only [Function.comp_apply,B,dist_eq_norm] using hjB.le)
  refine ⟨a,b,hda.trans (by linarith),hdb.trans (by linarith),?_⟩
  intro m n hm hm' hn hn'
  let i : Grid M := (⟨m-1,by omega⟩,⟨n-1,by omega⟩)
  have hi₁ : i.1.val+1 = m := by dsimp [i]; omega
  have hi₂ : i.2.val+1 = n := by dsimp [i]; omega
  have h₁ := hjC i
  rw [hi₁,hi₂,dist_eq_norm] at h₁
  have h₂ := complexMoment_close hη.le (boundary_is_cont (analyticPoly p))
    (boundary_is_cont (analyticPoly q)) (boundary_is_cont hf) (boundary_is_cont hg)
    (fun x => (hp' _ (phase_sphere x)).le) (fun x => (hq' _ (phase_sphere x)).le)
    (fun x => (hfb _ (phase_sphere x)).trans hs.le) (fun x => (hgb _ (phase_sphere x)).trans hs.le)
    (fun x => (hp _ (Metric.sphere_subset_closedBall (phase_sphere x))).le)
    (fun x => (hq _ (Metric.sphere_subset_closedBall (phase_sphere x))).le) m n
  have h₃ : ((m:ℝ)+(n:ℝ))*η ≤ e/2 := by
    apply le_trans _ hηe
    have hmR : (m:ℝ) ≤ M := by exact_mod_cast hm'
    have hnR : (n:ℝ) ≤ M := by exact_mod_cast hn'
    exact mul_le_mul_of_nonneg_right (by linarith) hη.le
  rw [show complexMoment a.f b.f m n-complexMoment f g m n =
      (complexMoment a.f b.f m n-complexMoment p.eval q.eval m n) +
      (complexMoment p.eval q.eval m n-complexMoment f g m n) by ring]
  exact (norm_add_le _ _).trans (by dsimp [a,b] at *; linarith)


noncomputable def decay (n : ℕ) : ℝ := (1/2)^n

def cutoff (n : ℕ) : ℕ := 4*n^5

def Good (n : ℕ) (f g : SmoothInner) : Prop :=
  ∀ m l : ℕ, 1 ≤ m → m ≤ cutoff n → 1 ≤ l → l ≤ cutoff n →
    ‖complexMoment f.f g.f m l‖ ≤ decay n^2

theorem cutoff_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cutoff n :=
  Nat.succ_le_of_lt (by unfold cutoff; positivity)

theorem Good.exists_initial (n : ℕ) : ∃ f g : SmoothInner, Good n f g := by
  let M := cutoff n+1
  let powInner (k : ℕ) (hk : k ≠ 0) : SmoothInner :=
    ⟨(fun z => z^k), (analyticOnNhd_id.pow k), (zero_pow hk), fun z hz => by
      rw [norm_pow,mem_sphere_zero_iff_norm.mp hz,one_pow]⟩
  let f := powInner 1 one_ne_zero
  let g := powInner M (by dsimp [M]; omega)
  refine ⟨f,g,fun m l hm hM hl _ => ?_⟩
  have hml : m < M*l :=
    hM.trans_lt ((Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right _ hl))
  have he : complexMoment f.f g.f m l = 0 := by
    have hb (x : Torus) : phase x ^ m * conj ((phase x ^ M)^l) =
        fourier (-((M*l-m : ℕ):ℤ)) x := by
      rw [← pow_mul, unit_cancel_pow_conj (phase_norm x) hml.le, fourier_neg, fourier_nat]
    simp only [complexMoment,f,g,powInner,pow_one]
    simp_rw [hb]
    have H : ((M*l-m : ℕ):ℤ) ≠ 0 := by
      exact_mod_cast (show M*l-m ≠ 0 by omega)
    rw [mean_fourier,if_neg (neg_ne_zero.mpr H)]
  rw [he,norm_zero]
  positivity

theorem complexMoment_scale {f g : ℂ → ℂ} (a : ℝ) (m n : ℕ) :
    complexMoment (fun z => (a:ℂ)*f z) (fun z => (a:ℂ)*g z) m n =
      ((a^(m+n) : ℝ) : ℂ)*complexMoment f g m n := by
  rw [complexMoment,complexMoment,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [mul_pow,map_mul,map_pow,Complex.conj_ofReal,pow_add,Complex.ofReal_mul,Complex.ofReal_pow]
    ring

theorem complexMoment_uniform_bound {f g : ℂ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ x : Torus, ‖f (phase x)‖ ≤ t) (hg : ∀ x : Torus, ‖g (phase x)‖ ≤ t) (m n : ℕ) :
    ‖complexMoment f g m n‖ ≤ t^(m+n) := by
  rw [complexMoment,pow_add]
  apply prob_norm_integral
  intro x
  simp only [norm_mul,Complex.norm_conj,norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hf x) _)
    (pow_le_pow_left₀ (norm_nonneg _) (hg x) _) (by positivity) (by positivity)

theorem decay_cutoff_large : ∀ᶠ n : ℕ in atTop,
    65536*(cutoff n : ℝ)^10*decay n ≤ 1 ∧ decay n ≤ 1/(n:ℝ)^4 := by
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 50
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1)
  have h₂ := h₁.const_mul (65536*4^10)
  rw [mul_zero] at h₂
  have h₃ := h₂.eventually_le_const (by norm_num : (0:ℝ) < 1)
  have h₄ := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1)).eventually_le_const
      (by norm_num : (0:ℝ) < 1)
  filter_upwards [h₃,h₄,eventually_ge_atTop (1:ℕ)] with n h₃n h₄n hn
  constructor
  · change 65536*((4*n^5:ℕ):ℝ)^10*(1/2)^n ≤ 1
    push_cast
    rw [mul_pow,← pow_mul]
    exact (by simpa only [mul_assoc] using h₃n)
  · have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
    exact (le_div_iff₀ (by positivity)).mpr (by simpa [decay,mul_comm] using h₄n)

theorem stabilize_step {f g : SmoothInner} {n : ℕ} (hn : 2 ≤ n)
    (hsmall : 65536*(cutoff n : ℝ)^10*decay n ≤ 1) (hd : decay n ≤ 1/(n:ℝ)^4)
    (hfg : Good n f g) :
    ∃ a b : SmoothInner, Good (n+1) a b ∧
      ‖toL2 a.on-toL2 f.on‖ ≤ 6/(n:ℝ)^2 ∧
      ‖toL2 b.on-toL2 g.on‖ ≤ 6/(n:ℝ)^2 := by
  let τ := decay n
  let δ := 1/(n:ℝ)^4
  let t := (1+δ)⁻¹
  let s := t/(1+τ)
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : 0 < (n:ℝ) := zero_lt_one.trans_le hnR
  have hτ : 0 < τ := by dsimp [τ,decay]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t < 1 := by dsimp [t]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : s < 1 := (div_le_self ht.le (by linarith : 1 ≤ 1+τ)).trans_lt ht₁
  have hcut := cutoff_one (show 1 ≤ n by omega)
  obtain ⟨h,k,ha,hb,h0,k0,hbnd,hm⟩ := analytic_correction f g hτ hcut hsmall hfg
  let F : ℂ → ℂ := fun z => (s:ℂ)*(f.f z+h z)
  let G : ℂ → ℂ := fun z => (s:ℂ)*(g.f z+k z)
  have hFa : AnalyticOnNhd ℂ F (Metric.closedBall 0 1) := analyticOnNhd_const.mul (f.analytic.add ha)
  have hGa : AnalyticOnNhd ℂ G (Metric.closedBall 0 1) := analyticOnNhd_const.mul (g.analytic.add hb)
  have hF0 : F 0 = 0 := by simp [F,f.center,h0]
  have hG0 : G 0 = 0 := by simp [G,g.center,k0]
  have hsc : s*(1+τ) = t := div_mul_cancel₀ _ (by positivity)
  have hScaled (a : SmoothInner) (u : ℂ → ℂ) (hu : ∀ x : Torus, ‖u (phase x)‖ ≤ τ)
      (x : Torus) : ‖(s:ℂ)*(a.f (phase x)+u (phase x))‖ ≤ t := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,← hsc]
    apply mul_le_mul_of_nonneg_left _ hs.le
    exact (norm_add_le _ _).trans (add_le_add (a.on_norm x).le (hu x))
  have hFb (z : ℂ) (hz : z ∈ Metric.sphere 0 1) : ‖F z‖ ≤ t := by
    obtain ⟨x,rfl⟩ := phase_surjective_on_sphere hz
    exact hScaled f h (fun x => (hbnd x).1) x
  have hGb (z : ℂ) (hz : z ∈ Metric.sphere 0 1) : ‖G z‖ ≤ t := by
    obtain ⟨x,rfl⟩ := phase_surjective_on_sphere hz
    exact hScaled g k (fun x => (hbnd x).2) x
  obtain ⟨a,b,hA,hB,hAB⟩ := smooth_update F G hFa hGa hF0 hG0 ht₁
    (e := τ^2/8) (δ := δ) (by positivity) hδ hFb hGb (cutoff (n+1))
  have hδ' : 0 < (1:ℝ)+δ := by positivity
  have hdiff_t : 1-t ≤ δ := by
    dsimp only [t]
    rw [show 1-(1+δ)⁻¹ = δ/(1+δ) by field_simp [hδ'.ne']; ring,
      div_le_iff₀ hδ']
    nlinarith [sq_nonneg δ]
  have hdiff_s : 1-s ≤ δ+τ := by
    have htτ : t*τ ≤ τ := mul_le_of_le_one_left hτ.le ht₁.le
    dsimp only [s]
    rw [show 1-t/(1+τ) = (1+τ-t)/(1+τ) by field_simp,
      div_le_iff₀ (show 0 < 1+τ by positivity)]
    nlinarith [mul_nonneg hδ.le hτ.le,sq_nonneg τ]
  have hMoved (a : SmoothInner) (u : ℂ → ℂ) (hu : ∀ x : Torus, ‖u (phase x)‖ ≤ τ)
      (x : Torus) : ‖(s:ℂ)*(a.f (phase x)+u (phase x))-a.f (phase x)‖ ≤ 3*δ := by
    rw [show (s:ℂ)*(a.f (phase x)+u (phase x))-a.f (phase x) =
        ((s-1:ℝ):ℂ)*a.f (phase x)+(s:ℂ)*u (phase x) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonpos (sub_nonpos.mpr hs₁.le),
      Real.norm_of_nonneg hs.le, show ‖a.f (phase x)‖ = 1 from a.on_norm x,mul_one]
    linarith [mul_le_mul hs₁.le (hu x) (norm_nonneg _) (show 0 ≤ (1:ℝ) by norm_num)]
  have hStable (a b : SmoothInner) (P : C(Torus,ℂ))
      (hPb : ∀ x, ‖P x‖ ≤ 1) (hMove : ∀ x, ‖P x-a.on x‖ ≤ 3*δ)
      (hD : ‖toL2 b.on-toL2 P‖^2 ≤ 1-‖toL2 P‖^2+δ) :
      ‖toL2 b.on-toL2 a.on‖ ≤ 6/(n:ℝ)^2 := by
    have hPa : ‖toL2 P-toL2 a.on‖ ≤ 3*δ := by
      rw [← toL2_sub]
      exact toL2_norm_le_of_bound _ (by positivity) hMove
    have ha : ‖toL2 a.on‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [toL2_norm_sq]
      simp only [a.on_norm,one_pow,integral_const,probReal_univ,one_smul]
    have hP₁ := toL2_norm_le_of_bound P zero_le_one hPb
    have hP₂ : 1-‖toL2 P‖ ≤ 3*δ := by
      have hh := norm_sub_norm_le (toL2 a.on) (toL2 P)
      rw [ha,norm_sub_rev] at hh
      linarith
    have hP₃ : 1-‖toL2 P‖^2 ≤ 6*δ := by
      nlinarith [sq_nonneg (1-‖toL2 P‖)]
    have hx : ‖toL2 b.on-toL2 P‖ ≤ 3/(n:ℝ)^2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      have h : (3/(n:ℝ)^2)^2 = 9*δ := by
        dsimp [δ]
        field_simp [hn₀.ne']
        <;> ring
      rw [h]
      linarith
    rw [show toL2 b.on-toL2 a.on = (toL2 b.on-toL2 P)+(toL2 P-toL2 a.on) by abel]
    have hδ₂ : δ ≤ 1/(n:ℝ)^2 := by
      dsimp [δ]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hnR (by decide))
    calc
      _ ≤ ‖toL2 b.on-toL2 P‖+‖toL2 P-toL2 a.on‖ := norm_add_le _ _
      _ ≤ 3/(n:ℝ)^2 + 3*δ := add_le_add hx hPa
      _ ≤ _ := by
        rw [← add_halves (6/(n:ℝ)^2)]
        have he : 6/(n:ℝ)^2 / 2 = 3/(n:ℝ)^2 := by ring
        rw [he,div_eq_mul_inv 3,show δ = ((n:ℝ)^4)⁻¹ by simp [δ]]
        have h := mul_le_mul_of_nonneg_left hδ₂ (by norm_num : (0:ℝ) ≤ 3)
        simpa only [δ,one_div] using add_le_add_right h (3*((n:ℝ)^2)⁻¹)
  refine ⟨a,b,?_,hStable f a _ (fun x => (hFb _ (phase_sphere x)).trans ht₁.le)
      (hMoved f h (fun x => (hbnd x).1)) hA,
    hStable g b _ (fun x => (hGb _ (phase_sphere x)).trans ht₁.le)
      (hMoved g k (fun x => (hbnd x).2)) hB⟩
  intro m l hm₀ hm₁ hl₀ hl₁
  have hAB' := hAB m l hm₀ hm₁ hl₀ hl₁
  have hFG : ‖complexMoment F G m l‖ ≤ τ^2/16 := by
    by_cases hc : m ≤ cutoff n ∧ l ≤ cutoff n
    · rw [show complexMoment F G m l = _ from complexMoment_scale s m l,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hs.le hs₁.le) (norm_nonneg _)).trans
        (by
          rw [one_mul]
          change ‖complexMoment (f.f+h) (g.f+k) m l‖ ≤ _
          exact hm m l hm₀ hc.1 hl₀ hc.2)
    · have hml : cutoff n ≤ m+l := by omega
      have hPow : t^(n^4) ≤ 1/2 := by
        have hl := one_add_mul_le_pow (a := δ) (by linarith) (n^4)
        have he : ((n^4:ℕ):ℝ)*δ = 1 := by
          push_cast
          dsimp [δ]
          field_simp [hn₀.ne']
        rw [he] at hl
        norm_num only [one_add_one_eq_two] at hl
        unfold t
        rw [inv_pow,inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hl
      have hscale : t^(cutoff n) ≤ τ^4 := calc
        _ = (t^(n^4))^(4*n) := by rw [← pow_mul,cutoff]; congr 1; ring
        _ ≤ (1/2:ℝ)^(4*n) := pow_le_pow_left₀ (by positivity) hPow _
        _ = _ := by dsimp [τ,decay]; rw [← pow_mul,mul_comm n 4]
      have hτq : τ ≤ 1/4 := by
        have hh := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≤ 1) hn
        norm_num at hh
        exact hh
      have hτq' : τ^4 ≤ τ^2/16 := by
        have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le hτq 2) (sq_nonneg τ)
        nlinarith
      exact (complexMoment_uniform_bound ht.le (fun x => hFb _ (phase_sphere x))
        (fun x => hGb _ (phase_sphere x)) m l).trans
        ((pow_le_pow_of_le_one ht.le ht₁.le hml).trans (hscale.trans hτq'))
  have he := norm_add_le (complexMoment a.f b.f m l-complexMoment F G m l) (complexMoment F G m l)
  rw [sub_add_cancel] at he
  have hnxt : decay (n+1)^2 = τ^2/4 := by dsimp [decay,τ]; rw [pow_succ]; ring
  rw [hnxt]
  exact he.trans ((add_le_add hAB' hFG).trans (by nlinarith [sq_nonneg τ]))


theorem stable_sequences :
    ∃ f g : ℕ → SmoothInner,
      Summable (fun j => ‖toL2 (f (j+1)).on - toL2 (f j).on‖) ∧
      Summable (fun j => ‖toL2 (g (j+1)).on - toL2 (g j).on‖) ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        Tendsto (fun j => complexMoment (f j).f (g j).f m n) atTop (𝓝 0) := by
  classical
  have he := decay_cutoff_large.and (eventually_ge_atTop (2:ℕ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have hstep (j : ℕ) (f g : SmoothInner) (h : Good (N+j) f g) :=
    stabilize_step (hN _ (by omega)).2 (hN _ (by omega)).1.1 (hN _ (by omega)).1.2 h
  obtain ⟨f0,g0,h0⟩ := Good.exists_initial N
  let P (j : ℕ) := {p : SmoothInner × SmoothInner // Good (N+j) p.1 p.2}
  have hChoice (j : ℕ) (p : P j) : ∃ q : P (j+1),
      ‖toL2 q.val.1.on - toL2 p.val.1.on‖ ≤ 6/((N+j:ℕ):ℝ)^2 ∧
      ‖toL2 q.val.2.on - toL2 p.val.2.on‖ ≤ 6/((N+j:ℕ):ℝ)^2 := by
    obtain ⟨a,b,h,ha,hb⟩ := hstep j p.val.1 p.val.2 p.property
    exact ⟨⟨(a,b),h⟩,ha,hb⟩
  let seq : (j : ℕ) → P j :=
    Nat.rec ⟨(f0,g0), by change Good (N+0) f0 g0; rwa [add_zero]⟩
      (fun j p => (hChoice j p).choose)
  have hs (j : ℕ) : ‖toL2 (seq (j+1)).val.1.on - toL2 (seq j).val.1.on‖ ≤
      6/((N+j:ℕ):ℝ)^2 ∧
      ‖toL2 (seq (j+1)).val.2.on - toL2 (seq j).val.2.on‖ ≤ 6/((N+j:ℕ):ℝ)^2 :=
    (hChoice j (seq j)).choose_spec
  have h2 : Summable (fun j : ℕ => 6/(j:ℝ)^2) := by
    simpa only [div_eq_mul_inv,one_mul] using
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).mul_left (6:ℝ))
  have hSum : Summable (fun j : ℕ => 6/((N+j:ℕ):ℝ)^2) := by
    simpa only [Nat.add_comm N] using (summable_nat_add_iff N).mpr h2
  let f (j : ℕ) := (seq j).val.1
  let g (j : ℕ) := (seq j).val.2
  refine ⟨f,g,hSum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (hs j).1),
    hSum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (hs j).2),?_⟩
  intro m n hm hn
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hτ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num : (1/2:ℝ) < 1)
  have hτ₂ : Tendsto (fun j : ℕ => decay (N+j)^2) atTop (𝓝 0) := by
    simpa only [decay,Function.comp_apply,zero_pow (by decide : 2 ≠ 0)] using
      (hτ.comp (by simpa [Nat.add_comm] using tendsto_add_atTop_nat N)).pow 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hτ₂
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_ge_atTop (max m n)] with j hj
  have hc : N+j ≤ cutoff (N+j) := by
    unfold cutoff
    have h : (N+j)^1 ≤ (N+j)^5 := Nat.pow_le_pow_right (by have := (hN N le_rfl).2; omega) (by decide)
    simpa only [pow_one] using h.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
  exact (seq j).property m n hm (by omega) hn (by omega)

theorem L2_ae_limit (f : ℕ → SmoothInner)
    (hf : Summable (fun j => ‖toL2 (f (j+1)).on-toL2 (f j).on‖)) :
    ∃ b : L2, ∀ᵐ x ∂σ, ‖b x‖ = 1 ∧ Tendsto (fun j => (f j).on x) atTop (𝓝 (b x)) := by
  let V (j : ℕ) : L2 := toL2 (f (j+1)).on-toL2 (f j).on
  let B := ∑' j, V j
  have hV : ∑' j, ‖V j‖ₑ ≠ ∞ := tsum_enorm_ne_top_iff_summable_norm.mpr hf
  have h₁ := Lp.hasSum_coeFn_tsum hV
  have h₂ : ∀ᵐ x ∂σ, ∀ j, V j x = (f (j+1)).on x-(f j).on x := by
    rw [ae_all_iff]
    intro j
    have he : V j = toL2 ((f (j+1)).on-(f j).on) := (toL2_sub _ _).symm
    rw [he]
    exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) σ _
  let b := B + toL2 (f 0).on
  have h₃ : ∀ᵐ x ∂σ, b x = B x+(f 0).on x := by
    filter_upwards [Lp.coeFn_add B (toL2 (f 0).on), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) σ (f 0).on]
      with x h₁ h₂
    change b x = B x + (toL2 (f 0).on) x at h₁
    change (toL2 (f 0).on) x = (f 0).on x at h₂
    rw [h₁,h₂]
  refine ⟨b,?_⟩
  filter_upwards [h₁,h₂,h₃] with x hx hxx hb
  have hsum := hx.tendsto_sum_nat
  have htel (j : ℕ) : (∑ i ∈ Finset.range j, V i x) = (f j).on x-(f 0).on x := by
    simp_rw [hxx]
    exact Finset.sum_range_sub (fun j => (f j).on x) j
  simp_rw [htel] at hsum
  have hlim : Tendsto (fun j => (f j).on x) atTop (𝓝 (b x)) := by
    simpa only [sub_add_cancel,hb] using hsum.add_const ((f 0).on x)
  refine ⟨?_,hlim⟩
  have ht := hlim.norm
  simp only [SmoothInner.on_norm] at ht
  exact (tendsto_nhds_unique tendsto_const_nhds ht).symm

noncomputable def poissonExtension (b : L2) (z : ℂ) : ℂ :=
  ∫ x : Torus, poissonKernel 0 z (phase x) • b x ∂σ

theorem poisson_phase_bounds {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r)
    (x : Torus) : 0 ≤ poissonKernel 0 z (phase x) ∧
      poissonKernel 0 z (phase x) ≤ (1+r)/(1-r) := by
  have hz₁ : ‖z‖ < 1 := hz.trans_lt hr
  have hw : z ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr hz₁
  constructor
  · simp only [poissonKernel,sub_zero,phase_norm,one_pow]
    apply div_nonneg _ (sq_nonneg _)
    nlinarith [norm_nonneg z]
  · have h := re_herglotzRieszKernel_le (phase_sphere x) hw
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    refine h.trans ?_
    simp only [sub_zero]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

theorem smooth_poisson (f : SmoothInner) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    f.f z = ∫ x : Torus, poissonKernel 0 z (phase x) • f.on x ∂σ := by
  have he := (analyticOnNhd_diffCont f.analytic).circleAverage_poissonKernel_smul hz
  rw [← mean_phase_eq_avg] at he
  exact he.symm

theorem poisson_boundary_limit (f : ℕ → SmoothInner) (b : L2)
    (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1 ∧ Tendsto (fun j => (f j).on x) atTop (𝓝 (b x))) :
    TendstoLocallyUniformlyOn (fun j => (f j).f) (poissonExtension b) atTop (Metric.ball 0 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
  intro K hK hKc
  obtain hempty|hne := K.eq_empty_or_nonempty
  · simp [hempty,tendstoUniformlyOn_empty]
  obtain ⟨z,hz,hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
  let r := ‖z‖
  have hr : r < 1 := mem_ball_zero_iff.mp (hK hz)
  have h₁ : Tendsto (fun j => ∫ x : Torus, ‖(f j).on x-b x‖ ∂σ) atTop (𝓝 0) := by
    have he := tendsto_integral_filter_of_dominated_convergence (μ := σ)
      (F := fun j x => ‖(f j).on x-b x‖) (f := fun _ => (0:ℝ)) (fun _ => (2:ℝ))
      (Eventually.of_forall fun j => (((f j).on.continuous.aestronglyMeasurable).sub
        (Lp.aestronglyMeasurable b)).norm)
      (Eventually.of_forall fun j => hb.mono fun x hx => by
        simpa only [norm_norm,SmoothInner.on_norm,hx.1,one_add_one_eq_two] using norm_sub_le ((f j).on x) (b x))
      (integrable_const _)
      (hb.mono fun x hx => by simpa only [sub_self,norm_zero] using (hx.2.sub_const (b x)).norm)
    simpa only [integral_zero] using he
  let C := (1+r)/(1-r)
  have hC : 0 < C := by dsimp [C,r]; positivity
  have h₂ := h₁.const_mul C
  rw [mul_zero] at h₂
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h₂ ε hε] with j hj x hx
  rw [dist_comm,dist_eq_norm, smooth_poisson (f j) (hK hx),poissonExtension]
  have hk : Continuous (fun y : Torus => poissonKernel 0 x (phase y)) := by
    unfold poissonKernel
    have hc := phase_continuous
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro y
    apply pow_ne_zero
    simp only [sub_zero,norm_ne_zero_iff,sub_ne_zero]
    intro e
    have h := mem_ball_zero_iff.mp (hK hx)
    rw [← e,phase_norm] at h
    exact (lt_irrefl _ h)
  have hbf : Integrable (fun y : Torus => poissonKernel 0 x (phase y) • b y) σ :=
    Integrable.bdd_smul (by
      apply Integrable.of_bound (Lp.aestronglyMeasurable b) 1
      exact hb.mono fun _ h => h.1.le) C hk.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        have h := poisson_phase_bounds hr (hmax hx) y
        simpa only [Real.norm_of_nonneg h.1] using h.2)
  have hfi : Integrable (fun y : Torus => poissonKernel 0 x (phase y) • (f j).on y) σ :=
    continuous_integrable (hk.smul (f j).on.continuous)
  rw [← integral_sub hfi hbf]
  have hbound : ‖∫ y : Torus,
      poissonKernel 0 x (phase y) • (f j).on y -
        poissonKernel 0 x (phase y) • b y ∂σ‖ ≤
      C*(∫ y : Torus, ‖(f j).on y-b y‖ ∂σ) := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (Integrable.const_mul
      (((f j).on.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub
        (Integrable.of_bound (Lp.aestronglyMeasurable b) 1 (hb.mono fun _ h => h.1.le))).norm C)
      (Eventually.of_forall fun y => ?_)
    rw [← smul_sub,norm_smul]
    have h := poisson_phase_bounds hr (hmax hx) y
    exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_of_nonneg h.1] using h.2) (norm_nonneg _)
  refine hbound.trans_lt ?_
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hC.le (integral_nonneg fun _ => norm_nonneg _))] using hj


noncomputable def angle (θ : ℝ) : Torus := ((θ/(2*Real.pi) : ℝ) : Torus)

theorem phase_angle (θ : ℝ) : phase (angle θ) = Complex.exp ((θ:ℂ)*Complex.I) := by
  have h : 2*Real.pi*(θ/(2*Real.pi)) = θ := by field_simp [Real.pi_ne_zero]
  unfold angle
  have he : phase (((θ/(2*Real.pi) : ℝ)) : Torus) =
      circleMap 0 1 (2*Real.pi * (θ/(2*Real.pi))) := by
    simp [phase,AddCircle.toCircle,circleMap]
  rw [he,h]
  simp [circleMap]

theorem angle_quasiMeasurePreserving : Measure.QuasiMeasurePreserving angle volume σ := by
  have hσ : σ = (volume : Measure Torus) := by
    change AddCircle.haarAddCircle (T := 1) = _
    rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul]
  have hcoe : Measure.QuasiMeasurePreserving ((↑) : ℝ → Torus) volume σ := by
    refine ⟨AddCircle.measurable_mk', Measure.AbsolutelyContinuous.mk ?_⟩
    intro s hs hnull
    rw [Measure.map_apply AddCircle.measurable_mk' hs]
    have hp : ∀ᵐ x ∂σ, x ∉ s := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hnull
    have h (n : ℤ) : ∀ᵐ x ∂volume.restrict (Ioc (n:ℝ) ((n:ℝ)+1)),
        ((x:ℝ):Torus) ∉ s := by
      rw [hσ] at hp
      exact (UnitAddCircle.measurePreserving_mk (n:ℝ)).quasiMeasurePreserving.tendsto_ae hp
    have he := (ae_restrict_iUnion_iff (fun n : ℤ => Ioc (n:ℝ) ((n:ℝ)+1))
      (fun x => (x:Torus) ∉ s)).mpr h
    rw [iUnion_Ioc_intCast,Measure.restrict_univ] at he
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq,Set.preimage] using he
  have hmul := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (r := (2*Real.pi)⁻¹) (by positivity : (2*Real.pi)⁻¹ ≠ 0)
  convert hcoe.comp hmul using 1
  funext θ
  simp [angle,div_eq_mul_inv,mul_comm]

theorem angle_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus → E) (a : ℝ) :
    (∫ x : Torus, f x ∂σ) = (2*Real.pi)⁻¹ • (∫ θ in a..a+2*Real.pi, f (angle θ)) := by
  have hp : 0 < 2*Real.pi := by positivity
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage 1 (a/(2*Real.pi))]
  simp only [inv_one,one_smul]
  have hleft : (2*Real.pi)*(a/(2*Real.pi)) = a := by field_simp [hp.ne']
  have hright : (2*Real.pi)*(a/(2*Real.pi)+1) = a+2*Real.pi := by
    rw [mul_add,hleft,mul_one]
  have h := intervalIntegral.integral_comp_mul_left
    (a := a/(2*Real.pi)) (b := a/(2*Real.pi)+1) (fun x => f (angle x)) hp.ne'
  rw [hleft,hright] at h
  have he (t : ℝ) : angle ((2*Real.pi)*t) = (t:Torus) := by
    unfold angle
    congr 1
    field_simp [hp.ne']
  simpa only [he] using h

noncomputable def radialKernel (r t : ℝ) : ℝ :=
  (1-r^2)/((1-r)^2+2*r*(1-Real.cos t))

theorem radial_den_pos {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (t : ℝ) :
    0 < (1-r)^2+2*r*(1-Real.cos t) := by
  have h := mul_nonneg (by positivity : 0 ≤ 2*r) (sub_nonneg.mpr (Real.cos_le_one t))
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr₁)]

theorem radialKernel_nonneg {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (t : ℝ) :
    0 ≤ radialKernel r t := div_nonneg (by nlinarith) (radial_den_pos hr₀ hr₁ t).le

theorem radialKernel_even (r t : ℝ) : radialKernel r (-t) = radialKernel r t := by
  simp [radialKernel,Real.cos_neg]

theorem radialKernel_contDiff {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ContDiff ℝ 1 (radialKernel r) := by
  unfold radialKernel
  exact contDiff_const.div (by fun_prop) (fun t => (radial_den_pos hr₀ hr₁ t).ne')

theorem radialKernel_deriv_nonpos {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (htπ : t ≤ Real.pi) : deriv (radialKernel r) t ≤ 0 := by
  have hv : HasDerivAt (fun t => (1-r)^2+2*r*(1-Real.cos t)) (2*r*Real.sin t) t := by
    have h := ((hasDerivAt_const t (1:ℝ)).sub (Real.hasDerivAt_cos t)).const_mul (2*r)
    change HasDerivAt ((fun x : ℝ => (1-r)^2) + fun y => 2*r*(1-Real.cos y)) _ _
    simpa only [zero_sub,neg_neg,zero_add,Pi.sub_apply] using ((hasDerivAt_const t ((1-r)^2)).add h)
  rw [show deriv (radialKernel r) t =
        -(1-r^2)*(2*r*Real.sin t)/((1-r)^2+2*r*(1-Real.cos t))^2 by
    have h := ((hasDerivAt_const t (1-r^2)).div hv (radial_den_pos hr₀ hr₁ t).ne').deriv
    change deriv ((fun x : ℝ => 1-r^2) / fun t => (1-r)^2+2*r*(1-Real.cos t)) t = _
    simpa only [zero_mul,zero_sub,neg_mul] using h]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by nlinarith)
    (mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi ht₀ htπ))) (sq_nonneg _)

theorem poisson_angle {r : ℝ} (hr₀ : 0 ≤ r) (θ t : ℝ) :
    poissonKernel 0 ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)) (phase (angle (θ+t))) =
      radialKernel r t := by
  let u := Complex.exp ((θ:ℂ)*Complex.I)
  let v := Complex.exp ((t:ℂ)*Complex.I)
  have hu : ‖u‖ = 1 := by simp [u,Complex.norm_exp,Complex.mul_re]
  have hv : ‖v‖ = 1 := by simp [v,Complex.norm_exp,Complex.mul_re]
  have he : phase (angle (θ+t)) = u*v := by
    rw [phase_angle,Complex.ofReal_add,add_mul,Complex.exp_add]
  have hd : ‖u*v-(r:ℂ)*u‖ = ‖v-(r:ℂ)‖ := by
    rw [show u*v-(r:ℂ)*u = u*(v-(r:ℂ)) by ring,norm_mul,hu,one_mul]
  simp only [poissonKernel,sub_zero]
  change (‖phase (angle (θ+t))‖^2-‖(r:ℂ)*u‖^2)/‖phase (angle (θ+t))-(r:ℂ)*u‖^2 = _
  unfold radialKernel
  rw [phase_norm,he,hd,norm_mul,hu,mul_one,one_pow,Complex.norm_real,Real.norm_of_nonneg hr₀]
  congr 1
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,hv,one_pow,Complex.norm_real,Real.norm_of_nonneg hr₀,
    Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have h : v.re = Real.cos t := by simp [v,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  rw [h]
  ring

theorem radial_mass {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∫ t in (0:ℝ)..Real.pi, radialKernel r t) = Real.pi := by
  have hr : (r:ℂ) ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg hr₀]
    exact hr₁
  have he := (analyticOnNhd_diffCont (f := fun _ => (1:ℂ)) analyticOnNhd_const).circleAverage_poissonKernel_smul hr
  rw [← mean_phase_eq_avg, angle_integral (a := -Real.pi)] at he
  have hd (t : ℝ) : poissonKernel 0 (r:ℂ) (phase (angle t)) = radialKernel r t := by
    simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,zero_add] using poisson_angle hr₀ 0 t
  have hsplit : (∫ t in -Real.pi..Real.pi, radialKernel r t) =
      2*(∫ t in 0..Real.pi, radialKernel r t) := by
    have hc := (radialKernel_contDiff hr₀ hr₁).continuous
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ (0:ℝ)) (hc.intervalIntegrable 0 Real.pi)]
    have hneg := intervalIntegral.integral_comp_neg (radialKernel r) (a := 0) (b := Real.pi)
    simp only [radialKernel_even,neg_zero] at hneg
    rw [← hneg]
    ring
  rw [show -Real.pi+2*Real.pi = Real.pi by ring] at he
  change (2*Real.pi)⁻¹ • (∫ t in -Real.pi..Real.pi,
    poissonKernel 0 (r:ℂ) (phase (angle t)) • (1:ℂ)) = (1:ℂ) at he
  simp only [Complex.real_smul, mul_one,hd, intervalIntegral.integral_ofReal,
    ← Complex.ofReal_mul] at he
  have he' := congrArg Complex.re he
  simp only [Complex.ofReal_re,Complex.one_re] at he'
  rw [hsplit] at he'
  have hp : (2*Real.pi) ≠ 0 := by positivity
  field_simp [hp] at he'
  linarith


theorem locallyIntegrable_of_ae_bound {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : AEStronglyMeasurable f volume) {C : ℝ}
    (hb : ∀ᵐ x, ‖f x‖ ≤ C) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro s hs
  let := Fact.mk (hs.measure_lt_top (μ := volume))
  exact Integrable.of_bound hf.restrict C (ae_restrict_of_ae hb)

theorem weighted_primitive_bound {w g : ℝ → ℝ} {d e : ℝ} (hd : 0 ≤ d)
    (hw : ContDiff ℝ 1 w) (hwd : 0 ≤ w d)
    (hwn : ∀ t ∈ Icc 0 d, deriv w t ≤ 0) (hg : LocallyIntegrable g volume)
    (hG : ∀ t ∈ Icc 0 d, (∫ u in (0:ℝ)..t, g u) ≤ e*t) :
    (∫ t in (0:ℝ)..d, w t*g t) ≤ e*(∫ t in (0:ℝ)..d, w t) := by
  let G (t : ℝ) := ∫ u in (0:ℝ)..t, g u
  have hgI : IntervalIntegrable g volume 0 d :=
    intervalIntegrable_iff.mpr ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hGa : AbsolutelyContinuousOnInterval G 0 d :=
    hgI.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hwa : AbsolutelyContinuousOnInterval w 0 d :=
    hw.contDiffOn.absolutelyContinuousOnInterval
  have hid : AbsolutelyContinuousOnInterval (fun t : ℝ => t) 0 d :=
    (contDiff_id (n := 1)).contDiffOn.absolutelyContinuousOnInterval
  have hE : (∫ t in (0:ℝ)..d, w t*g t) =
      w d*G d - ∫ t in (0:ℝ)..d, deriv w t*G t := by
    calc
      _ = ∫ t in (0:ℝ)..d, w t*deriv G t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg] with t ht _
        rw [(ht 0).deriv]
      _ = _ := by
        rw [hwa.integral_mul_deriv_eq_deriv_mul hGa]
        simp [G]
  have hF : (∫ t in (0:ℝ)..d, w t) = w d*d - ∫ t in (0:ℝ)..d, deriv w t*t := by
    simpa only [deriv_id'',mul_one,mul_zero,sub_zero] using hwa.integral_mul_deriv_eq_deriv_mul hid
  have hI : (∫ t in (0:ℝ)..d, deriv w t*(e*t)) ≤
      ∫ t in (0:ℝ)..d, deriv w t*G t := by
    apply intervalIntegral.integral_mono_on hd
    · exact hwa.intervalIntegrable_deriv.mul_continuousOn
        (continuous_const.mul continuous_id).continuousOn
    · exact hwa.intervalIntegrable_deriv.mul_continuousOn hGa.continuousOn
    · intro t ht
      exact mul_le_mul_of_nonpos_left (hG t ht) (hwn t ht)
  have hI' : e*(∫ t in (0:ℝ)..d, deriv w t*t) ≤ ∫ t in (0:ℝ)..d, deriv w t*G t := by
    rw [← intervalIntegral.integral_const_mul]
    simpa only [mul_comm e, mul_assoc] using hI
  rw [hE,hF,mul_sub]
  have h_boundary := mul_le_mul_of_nonneg_left (hG d ⟨hd,le_rfl⟩) hwd
  nlinarith

theorem radial_kernel_tail_bound {r d t : ℝ} (hr₀ : 1/2 ≤ r) (hr₁ : r < 1)
    (hd : 0 < d) (hdt : d ≤ t) (ht : t ≤ Real.pi) :
    radialKernel r t ≤ (1-r^2)/(1-Real.cos d) := by
  have hcos : Real.cos t ≤ Real.cos d :=
    Real.strictAntiOn_cos.antitoneOn ⟨hd.le,hdt.trans ht⟩ ⟨hd.le.trans hdt,ht⟩ hdt
  have hcd : 0 < 1-Real.cos d := by
    have h := Real.strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      ⟨hd.le,hdt.trans ht⟩ hd
    rw [Real.cos_zero] at h
    linarith
  unfold radialKernel
  exact div_le_div_of_nonneg_left (by nlinarith) hcd (by
    nlinarith [mul_nonneg (show 0 ≤ 2*r-1 by linarith) (sub_nonneg.mpr (Real.cos_le_one t)),
      sq_nonneg (1-r)])

theorem radial_norm_average {b : ℝ → ℂ} (hb : LocallyIntegrable b volume) :
    ∀ᵐ θ, Tendsto (fun d : ℝ => (2*d)⁻¹ * ∫ t in θ-d..θ+d, ‖b t-b θ‖)
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hb 1] with θ hθ
  have hh := hθ (fun _ : ℝ => θ) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact Metric.mem_closedBall_self (by simpa using hd.le))
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with d hd
  have hd' : 0 ≤ d := hd.le
  simp only [id_eq]
  rw [setAverage_eq,Measure.real,Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity),
    Real.closedBall_eq_Icc,intervalIntegral.integral_of_le (by linarith : θ-d ≤ θ+d),
    integral_Icc_eq_integral_Ioc,smul_eq_mul]

theorem radial_weighted_vanish {g : ℝ → ℝ} (hg : LocallyIntegrable g volume)
    (hg₀ : ∀ t, 0 ≤ g t) (hg₄ : ∀ᵐ t, g t ≤ 4)
    (havg : Tendsto (fun d : ℝ => (2*d)⁻¹ * ∫ t in (0:ℝ)..d, g t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => ∫ t in (0:ℝ)..Real.pi, radialKernel r t*g t) (𝓝[<] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε/(4*Real.pi)
  have he : 0 < e := by dsimp [e]; positivity
  have hdN := havg.eventually_lt_const (show (0:ℝ) < e/2 by positivity)
  obtain ⟨d₀,hd₀,hdP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hdN
  change 0 < d₀ at hd₀
  let d := min (d₀/2) Real.pi
  have hd : 0 < d := by dsimp [d]; positivity
  have hdπ : d ≤ Real.pi := min_le_right _ _
  have hd₁ : d < d₀ := (min_le_left _ _).trans_lt (by linarith)
  have hPrim (t : ℝ) (ht : t ∈ Icc 0 d) : (∫ u in (0:ℝ)..t, g u) ≤ e*t := by
    rcases ht.1.eq_or_lt with ht0|ht0
    · rw [← ht0]
      simp
    · have h := hdP (show t ∈ Ioo 0 d₀ from ⟨ht0,ht.2.trans_lt hd₁⟩)
      change (2*t)⁻¹ * (∫ u in (0:ℝ)..t, g u) < e/2 at h
      rw [← div_eq_inv_mul,div_lt_iff₀ (show 0 < 2*t by positivity)] at h
      nlinarith
  have hi (a b : ℝ) : IntervalIntegrable g volume a b :=
    intervalIntegrable_iff.mpr ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have htail : Tendsto (fun r : ℝ => (4*((1-r^2)/(1-Real.cos d)))*(Real.pi-d))
      (𝓝[<] 1) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => (4*((1-r^2)/(1-Real.cos d)))*(Real.pi-d)) := by fun_prop
    have ht := h.continuousAt (x := (1:ℝ))
    simpa only [ContinuousAt,one_pow,sub_self,zero_div,mul_zero,zero_mul] using ht.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (s := Iio (1:ℝ)),
    (Ioi_mem_nhds (show (1/2:ℝ) < 1 by norm_num) : Ioi (1/2:ℝ) ∈ 𝓝 1) |> mem_nhdsWithin_of_mem_nhds,
    htail.eventually_lt_const (show (0:ℝ) < ε/2 by positivity)] with r hr₁ hr₀ htail'
  have hr₀' : 0 ≤ r := (by norm_num : (0:ℝ) ≤ 1/2).trans hr₀.le
  have hC := (radialKernel_contDiff hr₀' hr₁).continuous
  have hF₁ : (∫ t in (0:ℝ)..d, radialKernel r t*g t) ≤ e*Real.pi := by
    refine (weighted_primitive_bound hd.le (radialKernel_contDiff hr₀' hr₁)
      (radialKernel_nonneg hr₀' hr₁ d)
      (fun t ht => radialKernel_deriv_nonpos hr₀' hr₁ ht.1 (ht.2.trans hdπ)) hg hPrim).trans ?_
    rw [← radial_mass hr₀' hr₁]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl hd.le hdπ
        (Eventually.of_forall (radialKernel_nonneg hr₀' hr₁)) (hC.intervalIntegrable _ _)) he.le
  have hF₂ : (∫ t in d..Real.pi, radialKernel r t*g t) ≤ (4*((1-r^2)/(1-Real.cos d)))*(Real.pi-d) := by
    rw [mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_ae_restrict hdπ
      ((hi d Real.pi).continuousOn_mul hC.continuousOn) (intervalIntegrable_const)
    filter_upwards [ae_restrict_of_ae (s := Icc d Real.pi) hg₄, ae_restrict_mem measurableSet_Icc]
      with t ht ht'
    have h := radial_kernel_tail_bound hr₀.le hr₁ hd ht'.1 ht'.2
    have h' := mul_le_mul h ht (hg₀ _) ((radialKernel_nonneg hr₀' hr₁ _).trans h)
    simpa only [mul_comm] using h'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (intervalIntegral.integral_nonneg Real.pi_pos.le
      (fun t _ => mul_nonneg (radialKernel_nonneg hr₀' hr₁ t) (hg₀ t)))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hi 0 d).continuousOn_mul hC.continuousOn) ((hi d Real.pi).continuousOn_mul hC.continuousOn)]
  have he' : e*Real.pi = ε/4 := by dsimp [e]; field_simp [Real.pi_ne_zero]
  linarith


theorem LocallyIntegrable_interval {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (x y : ℝ) :
    IntervalIntegrable f volume x y :=
  intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

theorem poisson_angular_error (b : L2) (θ r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hp : LocallyIntegrable (fun t : ℝ => ‖b (angle (θ+t))-b (angle θ)‖) volume)
    (hn : LocallyIntegrable (fun t : ℝ => ‖b (angle (θ-t))-b (angle θ)‖) volume) :
    (∫ x : Torus, poissonKernel 0 ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)) (phase x) *
      ‖b x-b (angle θ)‖ ∂σ) =
      (2*Real.pi)⁻¹ * ∫ t in (0:ℝ)..Real.pi, radialKernel r t *
        (‖b (angle (θ+t))-b (angle θ)‖+‖b (angle (θ-t))-b (angle θ)‖) := by
  let A (s : ℝ) := ‖b (angle s)-b (angle θ)‖
  let W (x : Torus) := poissonKernel 0 ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)) (phase x)
  let U (t : ℝ) := radialKernel r t*A (θ+t)
  let V (t : ℝ) := radialKernel r t*A (θ-t)
  change (∫ x : Torus, W x * ‖b x-b (angle θ)‖ ∂σ) = _
  rw [angle_integral (a := θ-Real.pi),
    show θ-Real.pi+2*Real.pi = θ+Real.pi by ring, smul_eq_mul]
  congr 1
  have hrot : (∫ s in θ-Real.pi..θ+Real.pi, W (angle s)*A s) =
      ∫ t in -Real.pi..Real.pi, U t := by
    rw [show θ-Real.pi = -Real.pi+θ by ring,add_comm θ Real.pi,
      ← intervalIntegral.integral_comp_add_right]
    apply intervalIntegral.integral_congr
    intro t _
    have hw : W (angle (t+θ)) = radialKernel r t := by
      simpa only [W,add_comm θ t] using poisson_angle hr₀ θ t
    change W (angle (t+θ))*A (t+θ) = U t
    rw [hw]
    simp only [U,add_comm θ t]
  change (∫ s in θ-Real.pi..θ+Real.pi, W (angle s)*A s) = _
  rw [hrot]
  have hUC : LocallyIntegrable U volume := by
    apply locallyIntegrable_iff.mpr
    intro s hs
    exact (hp.integrableOn_isCompact hs).continuousOn_mul
      (radialKernel_contDiff hr₀ hr₁).continuous.continuousOn hs
  have hVC : LocallyIntegrable V volume := by
    apply locallyIntegrable_iff.mpr
    intro s hs
    exact (hn.integrableOn_isCompact hs).continuousOn_mul
      (radialKernel_contDiff hr₀ hr₁).continuous.continuousOn hs
  have hV : (∫ t in (0:ℝ)..Real.pi, V t) = ∫ t in -Real.pi..0, U t := by
    rw [← show (∫ t in (0:ℝ)..Real.pi, U (-t)) = ∫ t in -Real.pi..0, U t by
      simpa only [neg_zero] using intervalIntegral.integral_comp_neg U (a := 0) (b := Real.pi)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [U,V,radialKernel_even,sub_eq_add_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (LocallyIntegrable_interval hUC _ (0:ℝ)) (LocallyIntegrable_interval hUC _ _), ← hV, add_comm]
  have ha := intervalIntegral.integral_add
    (LocallyIntegrable_interval hUC 0 Real.pi) (LocallyIntegrable_interval hVC 0 Real.pi)
  rw [← ha]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [U,V,A,mul_add]

theorem weighted_integral_distance (w : Torus → ℝ) (f : Torus → ℂ) (u : ℂ)
    (hw : ∀ x, 0 ≤ w x) (hf : Integrable (fun x => w x • f x) σ)
    (hu : Integrable (fun x => w x • u) σ) :
    dist (∫ x, w x • f x ∂σ) (∫ x, w x • u ∂σ) ≤ ∫ x, w x*‖f x-u‖ ∂σ := by
  rw [dist_eq_norm,← integral_sub hf hu]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change ‖w x • f x - w x • u‖ = w x*‖f x-u‖
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hw x)]

theorem poisson_phase_continuous {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous (fun x : Torus => poissonKernel 0 z (phase x)) := by
  unfold poissonKernel
  have hc := phase_continuous
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  apply pow_ne_zero
  simp only [sub_zero,norm_ne_zero_iff,sub_ne_zero]
  intro he
  have he' := congrArg norm he
  rw [phase_norm] at he'
  linarith

theorem poisson_constant (u z : ℂ) (hz : ‖z‖ < 1) :
    (∫ x : Torus, poissonKernel 0 z (phase x) • u ∂σ) = u := by
  have he := (analyticOnNhd_diffCont (f := fun _ => u) analyticOnNhd_const).circleAverage_poissonKernel_smul
    (mem_ball_zero_iff.mpr hz)
  rw [← mean_phase_eq_avg] at he
  exact he

theorem poisson_phase_integrable (b : L2) (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Integrable (fun x : Torus => poissonKernel 0 z (phase x) • b x) σ := by
  refine Integrable.bdd_smul ?_ ((1+‖z‖)/(1-‖z‖)) (poisson_phase_continuous hz).aestronglyMeasurable ?_
  · apply Integrable.of_bound (Lp.aestronglyMeasurable b) 1
    exact hb.mono fun _ h => h.le
  · refine Eventually.of_forall fun x => ?_
    have h := poisson_phase_bounds hz le_rfl x
    simpa only [Real.norm_of_nonneg h.1] using h.2

theorem poisson_weighted_distance (b : L2) (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1) (u z : ℂ) (hz : ‖z‖ < 1) :
    dist (poissonExtension b z) u ≤
      ∫ x : Torus, poissonKernel 0 z (phase x)*‖b x-u‖ ∂σ := by
  let W (x : Torus) := poissonKernel 0 z (phase x)
  have hpos (x : Torus) : 0 ≤ W x := (poisson_phase_bounds hz le_rfl x).1
  have hWu : Integrable (fun x : Torus => W x • u) σ :=
    continuous_integrable ((poisson_phase_continuous hz).smul continuous_const)
  change dist (∫ x : Torus, W x • b x ∂σ) u ≤ _
  calc
    _ = dist (∫ x : Torus, W x • b x ∂σ) (∫ x : Torus, W x • u ∂σ) :=
      congrArg (dist (∫ x : Torus, W x • b x ∂σ)) (poisson_constant u z hz).symm
    _ ≤ _ := weighted_integral_distance W (⇑b : Torus → ℂ) u hpos
      (poisson_phase_integrable b hb hz) hWu

theorem symmetric_local_average (A : ℝ → ℝ) (hA : LocallyIntegrable A volume)
    (θ : ℝ) (hp : LocallyIntegrable (fun t : ℝ => A (θ+t)) volume)
    (hn : LocallyIntegrable (fun t : ℝ => A (θ-t)) volume) (d : ℝ) :
    (∫ t in (0:ℝ)..d, A (θ+t)+A (θ-t)) = ∫ s in θ-d..θ+d, A s := by
  have hadd := intervalIntegral.integral_add (LocallyIntegrable_interval hp 0 d)
    (LocallyIntegrable_interval hn 0 d)
  rw [hadd, intervalIntegral.integral_comp_add_left]
  have hneg : (∫ t in (0:ℝ)..d, A (θ-t)) = ∫ s in θ-d..θ, A s := by
    simp only [sub_eq_add_neg,add_comm θ]
    rw [intervalIntegral.integral_comp_neg (fun t => A (t+θ)),intervalIntegral.integral_comp_add_right]
    simp
  rw [hneg, add_zero, add_comm,intervalIntegral.integral_add_adjacent_intervals
    (LocallyIntegrable_interval hA _ _) (LocallyIntegrable_interval hA _ _)]

theorem radial_point_from_average (b : L2) (θ : ℝ) (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1)
    (hθ : ‖b (angle θ)‖ = 1)
    (havg : Tendsto (fun d : ℝ => (2*d)⁻¹ * ∫ t in θ-d..θ+d,
      ‖b (angle t)-b (angle θ)‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => poissonExtension b ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)))
      (𝓝[<] 1) (𝓝 (b (angle θ))) := by
  let B (θ : ℝ) := b (angle θ)
  have hB : ∀ᵐ θ : ℝ, ‖B θ‖ = 1 := angle_quasiMeasurePreserving.tendsto_ae hb
  have hBm : AEStronglyMeasurable B volume :=
    (Lp.aestronglyMeasurable b).comp_quasiMeasurePreserving angle_quasiMeasurePreserving
  let A (s : ℝ) := ‖B s-B θ‖
  let G (t : ℝ) := A (θ+t)+A (θ-t)
  have hAm : AEStronglyMeasurable A volume := (hBm.sub aestronglyMeasurable_const).norm
  have hAb : ∀ᵐ s : ℝ, ‖A s‖ ≤ 2 := hB.mono fun s hs => by
    have h := norm_sub_le (B s) (B θ)
    change ‖B θ‖ = 1 at hθ
    simpa only [A,norm_norm,hs,hθ,one_add_one_eq_two] using h
  have hAi := locallyIntegrable_of_ae_bound hAm hAb
  have hp : Measure.QuasiMeasurePreserving (fun t : ℝ => θ+t) volume volume :=
    (measurePreserving_add_left (volume : Measure ℝ) θ).quasiMeasurePreserving
  have hn : Measure.QuasiMeasurePreserving (fun t : ℝ => θ-t) volume volume := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      hp.comp (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  have hAp : LocallyIntegrable (fun t => A (θ+t)) volume :=
    locallyIntegrable_of_ae_bound (hAm.comp_quasiMeasurePreserving hp) (hp.tendsto_ae hAb)
  have hAn : LocallyIntegrable (fun t => A (θ-t)) volume :=
    locallyIntegrable_of_ae_bound (hAm.comp_quasiMeasurePreserving hn) (hn.tendsto_ae hAb)
  have hGi : LocallyIntegrable G volume := hAp.add hAn
  have hGn (t : ℝ) : 0 ≤ G t := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hGb : ∀ᵐ t : ℝ, G t ≤ 4 := by
    filter_upwards [hp.tendsto_ae hAb, hn.tendsto_ae hAb] with t hp hn
    have hp' : A (θ+t) ≤ 2 := (le_abs_self _).trans hp
    have hn' : A (θ-t) ≤ 2 := (le_abs_self _).trans hn
    dsimp only [G]
    linarith
  have hGavg : Tendsto (fun d : ℝ => (2*d)⁻¹ * ∫ t in (0:ℝ)..d, G t) (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (fun d : ℝ => (2*d)⁻¹ * ∫ t in (0:ℝ)..d, A (θ+t)+A (θ-t)) _ _
    simp_rw [symmetric_local_average A hAi θ hAp hAn]
    exact havg
  have hrad := (radial_weighted_vanish hGi hGn hGb hGavg).const_mul ((2*Real.pi)⁻¹)
  rw [mul_zero] at hrad
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrad
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin (s := Iio (1:ℝ)),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr₁ hr₀
  let z := (r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)
  have hzN : ‖z‖ = r := by
    simp [z,Complex.norm_real,Real.norm_of_nonneg hr₀.le,Complex.norm_exp,Complex.mul_re]
  have hz : ‖z‖ < 1 := hzN.trans_lt hr₁
  exact (poisson_weighted_distance b hb (b (angle θ)) z hz).trans_eq
    (poisson_angular_error b θ r hr₀.le hr₁ hAp hAn)

theorem radial_limit_ae (b : L2) (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1) :
    ∀ᵐ θ : ℝ, ‖b (angle θ)‖ = 1 ∧
      Tendsto (fun r : ℝ => poissonExtension b ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)))
        (𝓝[<] 1) (𝓝 (b (angle θ))) := by
  let B (θ : ℝ) := b (angle θ)
  have hB : ∀ᵐ θ : ℝ, ‖B θ‖ = 1 := angle_quasiMeasurePreserving.tendsto_ae hb
  have hBm : AEStronglyMeasurable B volume :=
    (Lp.aestronglyMeasurable b).comp_quasiMeasurePreserving angle_quasiMeasurePreserving
  have hBi := locallyIntegrable_of_ae_bound hBm (hB.mono fun _ hx => hx.le)
  filter_upwards [hB,radial_norm_average hBi] with θ hθ hθ'
  exact ⟨hθ,radial_point_from_average b θ hb hθ hθ'⟩


theorem extension_inner (f : ℕ → SmoothInner) (b : L2)
    (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1 ∧ Tendsto (fun j => (f j).on x) atTop (𝓝 (b x))) :
    OMA.S_mo_364960.IsInner (poissonExtension b) ∧ poissonExtension b 0 = 0 := by
  have hlim := poisson_boundary_limit f b hb
  have hd : DifferentiableOn ℂ (poissonExtension b) (Metric.ball 0 1) :=
    hlim.differentiableOn (Eventually.of_forall fun j =>
      (f j).analytic.differentiableOn.mono Metric.ball_subset_closedBall) Metric.isOpen_ball
  have hzero : poissonExtension b 0 = 0 := by
    have ht := hlim.tendsto_at (Metric.mem_ball_self (by norm_num : (0:ℝ) < 1))
    simp only [SmoothInner.center] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  have hbnd : MapsTo (poissonExtension b) (Metric.ball 0 1) (Metric.closedBall 0 1) := by
    intro z hz
    have ht := (hlim.tendsto_at hz).norm
    apply mem_closedBall_zero_iff.mpr
    exact le_of_tendsto ht (Eventually.of_forall fun j =>
      disk_bound (f j).analytic (fun z hz => ((f j).boundary z hz).le) z
        (Metric.ball_subset_closedBall hz))
  refine ⟨⟨hd, ?_, ?_⟩, hzero⟩
  · intro z hz
    have h := mem_ball_zero_iff.mp hz
    exact mem_ball_zero_iff.mpr ((Complex.norm_le_norm_of_mapsTo_ball hd hbnd hzero h).trans_lt h)
  · filter_upwards [radial_limit_ae b (hb.mono fun _ h => h.1)] with θ hθ
    exact ⟨b (angle θ), hθ.1, hθ.2⟩

theorem extension_moment (f g : ℕ → SmoothInner) (b c : L2)
    (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1 ∧ Tendsto (fun j => (f j).on x) atTop (𝓝 (b x)))
    (hc : ∀ᵐ x ∂σ, ‖c x‖ = 1 ∧ Tendsto (fun j => (g j).on x) atTop (𝓝 (c x)))
    (m n : ℕ)
    (hm : Tendsto (fun j => complexMoment (f j).f (g j).f m n) atTop (𝓝 0)) :
    (∫ x : Torus, b x^m * conj (c x^n) ∂σ) = 0 := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := σ)
    (F := fun j x => (f j).on x^m * conj ((g j).on x^n)) (f := fun x => b x^m*conj (c x^n))
    (fun _ => 1)
    (Eventually.of_forall fun j => ((f j).on^m*pc ((g j).on^n)).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun j => Eventually.of_forall fun x => by
      simp only [norm_mul,Complex.norm_conj,norm_pow,SmoothInner.on_norm,one_pow,mul_one,le_refl])
    (integrable_const _)
    (by
      filter_upwards [hb,hc] with x hbx hcx
      exact (hbx.2.pow m).mul (Complex.continuous_conj.continuousAt.tendsto.comp (hcx.2.pow n)))
  exact tendsto_nhds_unique h hm

theorem extension_orthogonal (b c : L2)
    (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1) (hc : ∀ᵐ x ∂σ, ‖c x‖ = 1)
    (hφ : OMA.S_mo_364960.IsInner (poissonExtension b))
    (hψ : OMA.S_mo_364960.IsInner (poissonExtension c))
    (m n : ℕ) (hM : (∫ x : Torus, b x^m*conj (c x^n) ∂σ) = 0) :
    OMA.S_mo_364960.HardyOrthogonal (fun z => poissonExtension b z^m)
      (fun z => poissonExtension c z^n) := by
  let e (r θ : ℝ) : ℂ := (r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)
  let F (r θ : ℝ) := poissonExtension b (e r θ)^m * conj (poissonExtension c (e r θ)^n)
  let G (θ : ℝ) := b (angle θ)^m*conj (c (angle θ)^n)
  have hG : (∫ θ in (0:ℝ)..2*Real.pi, G θ) = 0 := by
    rw [angle_integral (a := 0),zero_add] at hM
    exact (smul_eq_zero.mp hM).resolve_left (by positivity)
  have he (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (θ : ℝ) : e r θ ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff]
    simpa [e,Complex.norm_real,Real.norm_of_nonneg hr₀.le,Complex.norm_exp,Complex.mul_re] using hr₁
  have hev : ∀ᶠ r in 𝓝[<] (1:ℝ), 0 < r ∧ r < 1 := by
    filter_upwards [self_mem_nhdsWithin (s := Iio (1:ℝ)),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with r h₁ h₀
    exact ⟨h₀,h₁⟩
  have hφa := (radial_limit_ae b hb)
  have hψa := (radial_limit_ae c hc)
  have hrad : ∀ᵐ θ : ℝ, Tendsto (fun r => F r θ) (𝓝[<] 1) (𝓝 (G θ)) := by
    filter_upwards [hφa,hψa] with θ hf hg
    exact (hf.2.pow m).mul (Complex.continuous_conj.continuousAt.tendsto.comp (hg.2.pow n))
  have hπ : (0:ℝ) ≤ 2*Real.pi := by positivity
  have hM' := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioc (0:ℝ) (2*Real.pi))) (F := F) (f := G) (fun _ => 1)
    (hev.mono fun r hr => by
      have hcon : Continuous (e r) := by unfold e; fun_prop
      have hcon₁ := hφ.1.continuousOn.comp_continuous hcon (he r hr.1 hr.2)
      have hcon₂ := hψ.1.continuousOn.comp_continuous hcon (he r hr.1 hr.2)
      exact (((hcon₁.pow m).mul (Complex.continuous_conj.comp (hcon₂.pow n))).aestronglyMeasurable).restrict)
    (hev.mono fun r hr => Eventually.of_forall fun θ => by
      have h₁ := mem_ball_zero_iff.mp (hφ.2.1 (he r hr.1 hr.2 θ))
      have h₂ := mem_ball_zero_iff.mp (hψ.2.1 (he r hr.1 hr.2 θ))
      simp only [F,norm_mul,Complex.norm_conj,norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) h₁.le) (by positivity)
        (pow_le_one₀ (norm_nonneg _) h₂.le))
    (integrable_const _) (ae_restrict_of_ae hrad)
  change Tendsto (fun r => ∫ θ in (0:ℝ)..2*Real.pi, F r θ) (𝓝[<] 1) (𝓝 0)
  rw [← hG]
  simpa only [intervalIntegral.integral_of_le hπ] using hM'

end OMA.X_mo_364960

open OMA.X_mo_364960 in
theorem OMA.solution : type_of% @OMA.S_mo_364960.main := by
  obtain ⟨f,g,hf,hg,hm⟩ := stable_sequences
  obtain ⟨b,hb⟩ := L2_ae_limit f hf
  obtain ⟨c,hc⟩ := L2_ae_limit g hg
  obtain ⟨hφ,hφ0⟩ := extension_inner f b hb
  obtain ⟨hψ,hψ0⟩ := extension_inner g c hc
  refine ⟨poissonExtension b,poissonExtension c,hφ,hψ,hφ0,hψ0,fun m n hm' hn' => ?_⟩
  exact extension_orthogonal b c (hb.mono fun _ h => h.1) (hc.mono fun _ h => h.1)
    hφ hψ m n (extension_moment f g b c hb hc m n (hm m n hm' hn'))
