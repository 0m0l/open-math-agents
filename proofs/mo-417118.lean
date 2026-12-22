import OMAStatements.S_mo_417118
/- References:
H. A. Helfgott, Mean value theorem for Dirichlet series - optimize?, MathOverflow, 2022, https://mathoverflow.net/questions/417118
-/

open Complex MeasureTheory Set Filter
open scoped FourierTransform Topology

namespace OMA.MO417118

noncomputable section

def phase (x t : ℝ) : ℂ := Complex.exp (-((2 * Real.pi * x * t : ℝ) : ℂ) * I)

def node (n : ℕ) : ℝ := Real.log (n : ℝ) / (2 * Real.pi)

def weight (D : ℝ) (n : ℕ) : ℝ := 2 * Real.pi * (n : ℝ) + D

lemma phase_dirichlet (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (n : ℂ) ^ (-((t : ℂ) * I)) = phase (node n) t := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hnR.le]
  rw [Complex.cpow_def_of_ne_zero hnC, hlog, phase, node]
  have hx : 2 * Real.pi * (Real.log (n : ℝ) / (2 * Real.pi)) =
      Real.log (n : ℝ) := by field_simp [Real.pi_ne_zero]
  rw [hx]
  push_cast
  ring_nf

lemma spacing (n : ℕ) (hn : 0 < n) :
    1 / (2 * Real.pi * ((n : ℝ) + 1)) ≤ node (n + 1) - node n ∧
      node (n + 1) - node n ≤ 1 / (2 * Real.pi * (n : ℝ)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < 2 * Real.pi := by positivity
  have hq : 0 < ((n : ℝ) + 1) / n := by positivity
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  have hhi := Real.log_le_sub_one_of_pos hq
  rw [Real.log_div (by positivity) hnr.ne', inv_div] at hlo
  rw [Real.log_div (by positivity) hnr.ne'] at hhi
  have hlo' : 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
    convert hlo using 1
    field_simp
    ring
  have hhi' : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / (n : ℝ) := by
    convert hhi using 1
    field_simp
    ring
  have hdelta : node (n + 1) - node n =
      (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / (2 * Real.pi) := by
    simp [node, sub_div]
  rw [hdelta]
  constructor
  · rw [show 1 / (2 * Real.pi * ((n : ℝ) + 1)) =
        (1 / ((n : ℝ) + 1)) / (2 * Real.pi) by field_simp <;> ring]
    exact div_le_div_of_nonneg_right hlo' hp.le
  · rw [show 1 / (2 * Real.pi * (n : ℝ)) =
        (1 / (n : ℝ)) / (2 * Real.pi) by field_simp <;> ring]
    exact div_le_div_of_nonneg_right hhi' hp.le

lemma phase_integral_eq (g : ℝ → ℂ) (hzero : ∀ t ∉ Ioc (0 : ℝ) 1, g t = 0) (x : ℝ) :
    (∫ t in Ioc (0 : ℝ) 1, g t * phase x t) = 𝓕 g x := by
  rw [Real.fourier_eq', ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ioc (0 : ℝ) 1
  · simp only [indicator_of_mem ht, smul_eq_mul, RCLike.inner_apply', conj_trivial, phase]
    rw [mul_comm (g t)]
    congr 2
    push_cast
    ring
  · simp [ht, hzero t ht]

lemma sampling_bound {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ (N : ℕ) (a : ℕ → ℂ),
      (∫ t in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2) ≤
      ∑ n ∈ Finset.Icc 1 N, weight D n * ‖a n‖ ^ 2)
    (g : ℝ → ℂ) (hg : Continuous g) (hzero : ∀ t ∉ Ioc (0 : ℝ) 1, g t = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖𝓕 g (node n)‖ ^ 2 / weight D n ≤
      ∫ t in Ioc (0 : ℝ) 1, ‖g t‖ ^ 2 := by
  classical
  let s := Finset.Icc 1 N
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let a : ℕ → ℂ := fun n => (starRingEnd ℂ) (𝓕 g (node n)) / (weight D n : ℂ)
  let P : ℝ → ℂ := fun t => ∑ n ∈ s, a n * phase (node n) t
  let S : ℝ := ∑ n ∈ s, ‖𝓕 g (node n)‖ ^ 2 / weight D n
  let B : ℝ := ∫ t, ‖g t‖ ^ 2 ∂μ
  let C : ℝ := ∫ t, ‖P t‖ ^ 2 ∂μ
  have hn (n : ℕ) (h : n ∈ s) : 0 < n := (Finset.mem_Icc.mp h).1
  have hw (n : ℕ) (h : n ∈ s) : 0 < weight D n := by
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn n h
    dsimp [weight]
    positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun n h => div_nonneg (sq_nonneg _) (hw n h).le
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have ha (n : ℕ) (h : n ∈ s) : weight D n * ‖a n‖ ^ 2 =
      ‖𝓕 g (node n)‖ ^ 2 / weight D n := by
    have hw0 := (hw n h).ne'
    dsimp [a]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw n h)]
    field_simp
  have hCS : C ≤ S := by
    have hb := hbound N a
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hb
    calc
      C = ∫ t in Ioc (0 : ℝ) 1, ‖∑ n ∈ s, a n * (n : ℂ) ^
          (-((t : ℂ) * I))‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards with t
        simp only [P]
        congr 2
        exact Finset.sum_congr rfl fun n h => by rw [phase_dirichlet n (hn n h)]
      _ ≤ ∑ n ∈ s, weight D n * ‖a n‖ ^ 2 := hb
      _ = S := Finset.sum_congr rfl ha
  have hP : Continuous P := by
    unfold P
    apply continuous_finsetSum
    intro n _
    exact continuous_const.mul (by unfold phase; fun_prop)
  have hpair : (∫ t, g t * P t ∂μ) = (S : ℂ) := by
    have hi (n : ℕ) : Integrable (fun t => a n * (g t * phase (node n) t)) μ := by
      have hc : Continuous (fun t => a n * (g t * phase (node n) t)) := by
        apply continuous_const.mul (hg.mul _)
        unfold phase
        fun_prop
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    calc
      _ = ∫ t, ∑ n ∈ s, a n * (g t * phase (node n) t) ∂μ := by
        apply integral_congr_ae
        filter_upwards with t
        rw [show P t = ∑ n ∈ s, a n * phase (node n) t from rfl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      _ = ∑ n ∈ s, a n * 𝓕 g (node n) := by
        rw [integral_finsetSum _ (fun n _ => hi n)]
        exact Finset.sum_congr rfl fun n _ => by
          rw [integral_const_mul, phase_integral_eq g hzero]
      _ = (S : ℂ) := by
        rw [ofReal_sum]
        refine Finset.sum_congr rfl fun n h => ?_
        simp only [a, div_mul_eq_mul_div, starRingEnd_apply, Complex.ofReal_div,
          ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        ring
  have hmem {f : ℝ → ℂ} (hf : Continuous f) : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    exact (hf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmg : MemLp (fun t => ‖g t‖) (ENNReal.ofReal 2) μ := by
    simpa using (hmem hg).norm
  have hmP : MemLp (fun t => ‖P t‖) (ENNReal.ofReal 2) μ := by
    simpa using (hmem hP).norm
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    Real.HolderConjugate.two_two
    (Eventually.of_forall fun t => norm_nonneg (g t))
    (Eventually.of_forall fun t => norm_nonneg (P t))
    hmg hmP
  have hpow (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast x 2
  have hcauchy : S ≤ Real.sqrt B * Real.sqrt C := by
    calc
      S = ‖∫ t, g t * P t ∂μ‖ := by rw [hpair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS]
      _ ≤ ∫ t, ‖g t * P t‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ Real.sqrt B * Real.sqrt C := by
        simpa only [norm_mul, hpow, ← Real.sqrt_eq_rpow, B, C] using holder
  have hsquare : S ^ 2 ≤ B * S := calc
    S ^ 2 ≤ (Real.sqrt B * Real.sqrt C) ^ 2 := by gcongr
    _ = B * C := by rw [mul_pow, Real.sq_sqrt hB, Real.sq_sqrt hC]
    _ ≤ B * S := mul_le_mul_of_nonneg_left hCS hB
  change S ≤ B
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (hB.trans_lt h)]

end
end OMA.MO417118

open Complex Set Filter Asymptotics

namespace OMA.MO417118

noncomputable section

def rightStrip (r : ℝ) : Set ℂ := {z | 0 ≤ z.re ∧ z.re < r}

def openStrip (r : ℝ) : Set ℂ := {z | 0 < z.re ∧ z.re < r}

lemma convex_openStrip (r : ℝ) : Convex ℝ (openStrip r) :=
  (convex_halfSpace_re_gt 0).inter ((convex_Iio r).linear_preimage Complex.reCLM.toLinearMap)

lemma isOpen_openStrip (r : ℝ) : IsOpen (openStrip r) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

lemma derivative_zero_on_edge {H : ℂ → ℂ} {z : ℂ} {a : ℂ} {r b : ℝ}
    (hz : z.re = 0) (hr : 0 < r) (hb : |z.im| < b)
    (hder : HasDerivWithinAt H a (rightStrip r) z)
    (hzero : ∀ w : ℂ, w.re = 0 → |w.im| < b → H w = 0) :
    a = 0 := by
  by_contra ha
  have ha' := norm_pos_iff.mpr ha
  have he := (hasDerivWithinAt_iff_isLittleO.mp hder).def (show 0 < ‖a‖ / 2 by positivity)
  obtain ⟨d, hd, hE⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  let t : ℝ := min (d / 2) ((b - |z.im|) / 2)
  have ht : 0 < t := lt_min (by positivity) (div_pos (sub_pos.mpr hb) (by norm_num))
  have htd : t < d := (min_le_left _ _).trans_lt (by linarith)
  have htb : t < b - |z.im| := (min_le_right _ _).trans_lt (by linarith)
  let w : ℂ := z + (t : ℂ) * I
  have hwr : w.re = 0 := by simp [w, hz]
  have hwi : w.im = z.im + t := by simp [w]
  have hwim : |w.im| < b := by
    rw [hwi]
    exact (abs_add_le _ _).trans_lt (by rw [abs_of_pos ht]; linarith)
  have hwS : w ∈ rightStrip r := by
    exact ⟨by rw [hwr], by rwa [hwr]⟩
  have hnorm : ‖w - z‖ = t := by
    simp [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hdist : dist w z < d := by rwa [dist_eq_norm, hnorm]
  have h := hE hdist hwS
  rw [hzero w hwr hwim, hzero z hz hb, sub_zero, zero_sub, norm_neg,
    norm_smul, hnorm] at h
  nlinarith [mul_pos ht ha']

lemma boundary_unique {H H' : ℂ → ℂ} {r b : ℝ}
    (hr : 0 < r) (hb : 0 < b)
    (hder : ∀ z ∈ rightStrip r, HasDerivWithinAt H (H' z) (rightStrip r) z)
    (hzero : ∀ z : ℂ, z.re = 0 → |z.im| < b → H z = 0) :
    ∀ z : ℂ, z.re = 0 → H z = 0 := by
  let V : Set ℂ := {z | z.re < r ∧ |z.im| < b}
  let H₀ : ℂ → ℂ := fun z => if 0 ≤ z.re then H z else 0
  have hVo : IsOpen V := (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hVc : Convex ℝ V := ((convex_Iio r).linear_preimage Complex.reCLM.toLinearMap).inter (by
    change Convex ℝ (Complex.imCLM.toLinearMap ⁻¹' {x : ℝ | |x| < b})
    rw [show {x : ℝ | |x| < b} = Ioo (-b) b by ext; simp [abs_lt]]
    exact (convex_Ioo _ _).linear_preimage _)
  have hH₀ : DifferentiableOn ℂ H₀ V := by
    intro z hz
    have hz' : z.re < r ∧ |z.im| < b := hz
    rcases lt_trichotomy z.re 0 with hneg | heq | hpos
    · apply (hasDerivAt_const z (0 : ℂ)).differentiableAt.differentiableWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hneg)] with w hw
        simp [H₀, not_le.mpr (show w.re < 0 from hw)]
      · simp [H₀, not_le.mpr hneg]
    · have hzS : z ∈ rightStrip r := ⟨heq.ge, hz'.1⟩
      have hdz := hder z hzS
      have HD : H' z = 0 := derivative_zero_on_edge heq hr hz'.2 hdz hzero
      rw [HD] at hdz
      have hcR : HasDerivWithinAt H₀ 0 {w | 0 ≤ w.re} z := by
        refine (hdz.congr_of_eventuallyEq ?_ ?_).mono_of_mem_nhdsWithin ?_
        · filter_upwards [self_mem_nhdsWithin] with w hw
          simp [H₀, (show 0 ≤ w.re from hw.1)]
        · simp [H₀, heq]
        · exact inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz'.1))
      have hcL : HasDerivWithinAt H₀ 0 {w | w.re ≤ 0} z := by
        refine (hasDerivWithinAt_const z _ (0 : ℂ)).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hVo.mem_nhds hz)] with w hw hwV
          rcases lt_or_eq_of_le (show w.re ≤ 0 from hw) with hlt | he
          · simp [H₀, not_le.mpr hlt]
          · simp [H₀, he, hzero w he hwV.2]
        · simp [H₀, heq, hzero z heq hz'.2]
      have hu : ({w : ℂ | 0 ≤ w.re} ∪ {w : ℂ | w.re ≤ 0}) = univ := by
        ext w
        simp only [mem_union, mem_setOf_eq, mem_univ, iff_true]
        exact le_total _ _
      have h := hcR.union hcL
      rw [hu, hasDerivWithinAt_univ] at h
      exact h.differentiableAt.differentiableWithinAt
    · have hzS : z ∈ rightStrip r := ⟨hpos.le, hz'.1⟩
      have hN : rightStrip r ∈ 𝓝 z :=
        mem_of_superset ((isOpen_openStrip r).mem_nhds ⟨hpos, hz'.1⟩)
          (fun w hw => ⟨hw.1.le, hw.2⟩)
      apply ((hder z hzS).hasDerivAt hN).differentiableAt.differentiableWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos)] with w hw
        simp [H₀, (show 0 < w.re from hw).le]
      · simp [H₀, hpos.le]
  have hA := hH₀.analyticOnNhd hVo
  have hEq : H₀ =ᶠ[𝓝 (-1 : ℂ)] fun _ => 0 := by
    have hn : (-1 : ℂ) ∈ {z : ℂ | z.re < 0} := by norm_num
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hn] with w hw
    simp [H₀, not_le.mpr (show w.re < 0 from hw)]
  have hvan : EqOn H₀ (fun _ => 0) V := by
    refine hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hVc.isPreconnected ?_ hEq
    exact ⟨by simpa using (neg_one_lt_zero.trans hr), by simpa using hb⟩
  let z₀ : ℂ := (r / 2 : ℝ)
  have hz₀S : z₀ ∈ openStrip r := ⟨by dsimp [z₀]; simp; linarith, by dsimp [z₀]; simp; linarith⟩
  have hz₀V : z₀ ∈ V := ⟨hz₀S.2, by simpa [z₀] using hb⟩
  have hi : DifferentiableOn ℂ H (openStrip r) := by
    intro z hz
    apply HasDerivWithinAt.differentiableWithinAt (f' := H' z)
    refine (hder z ⟨hz.1.le, hz.2⟩).mono ?_
    exact fun w hw => ⟨hw.1.le, hw.2⟩
  have hE : H =ᶠ[𝓝 z₀] fun _ => 0 := by
    filter_upwards [(isOpen_openStrip r).mem_nhds hz₀S, hVo.mem_nhds hz₀V] with w hw hwV
    simpa [H₀, hw.1.le] using hvan hwV
  have hin : EqOn H (fun _ => 0) (openStrip r) :=
    (hi.analyticOnNhd (isOpen_openStrip r)).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_openStrip r).isPreconnected hz₀S hE
  intro z hz
  have hc := (hder z ⟨hz.ge, by rwa [hz]⟩).continuousWithinAt
  let path : ℝ → ℂ := fun t => z + (t : ℂ)
  have hp : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have hpc : Continuous path := by unfold path; fun_prop
    simpa [path] using hpc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ openStrip r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr)] with t ht htr
    simpa [path, openStrip, hz] using And.intro (show 0 < t from ht) (show t < r from htr)
  have hp' : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝[rightStrip r] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp
      (hs.mono fun t ht => ⟨ht.1.le, ht.2⟩)
  have ht₁ : Tendsto (H ∘ path) (𝓝[>] (0 : ℝ)) (𝓝 (H z)) := hc.tendsto.comp hp'
  have ht₂ : Tendsto (H ∘ path) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    exact hs.mono fun t ht => (hin ht).symm
  exact tendsto_nhds_unique ht₁ ht₂

end
end OMA.MO417118

open Real

namespace OMA.MO417118

noncomputable section

abbrev Bounded := BoundedContinuousFunction ℝ ℂ

abbrev Pair := Bounded × Bounded

def deweight (x : ℝ) : ℝ := Real.exp (max x 0 / 4) / (1 + (min x 0) ^ 2)

lemma deweight_pos (x : ℝ) : 0 < deweight x := by
  unfold deweight
  positivity

lemma deweight_of_nonneg {x : ℝ} (hx : 0 ≤ x) : deweight x = Real.exp (x / 4) := by
  simp [deweight, max_eq_left hx, min_eq_right hx]

lemma deweight_of_nonpos {x : ℝ} (hx : x ≤ 0) : deweight x = (1 + x ^ 2)⁻¹ := by
  simp [deweight, max_eq_right hx, min_eq_left hx, one_div]

lemma continuous_deweight : Continuous deweight := by
  unfold deweight
  apply (Real.continuous_exp.comp ((continuous_id.max continuous_const).div_const 4)).div
    (continuous_const.add ((continuous_id.min continuous_const).pow 2))
  intro x
  change 1 + (min x 0) ^ 2 ≠ 0
  positivity

lemma weighted_integrable {μ : Measure ℝ} {k : ℝ → ℝ}
    (hk : Integrable k μ) (f : Bounded) :
    Integrable (fun x => (k x : ℂ) * f x) μ := by
  refine (hk.norm.mul_const ‖f‖).mono' ?_ ?_
  · exact (Complex.measurable_ofReal.comp_aemeasurable hk.aemeasurable).aestronglyMeasurable.mul
      f.continuous.aestronglyMeasurable
  · exact Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg _)

def weightedIntegral {μ : Measure ℝ} (k : ℝ → ℝ) (hk : Integrable k μ) :
    Bounded →L[ℂ] ℂ :=
  let L : Bounded →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, (k x : ℂ) * f x ∂μ
      map_add' := by
        intro f g
        simp only [BoundedContinuousFunction.add_apply, mul_add]
        exact integral_add (weighted_integrable hk f) (weighted_integrable hk g)
      map_smul' := by
        intro c f
        simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm _ c]
        exact integral_const_mul _ _ }
  L.mkContinuous (∫ x, ‖k x‖ ∂μ) (fun f => by
    calc
      ‖L f‖ ≤ ∫ x, ‖(k x : ℂ) * f x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖k x‖ * ‖f‖ ∂μ := by
        refine integral_mono_ae (weighted_integrable hk f).norm (hk.norm.mul_const _) ?_
        exact Eventually.of_forall fun x => by
          change ‖(k x : ℂ) * f x‖ ≤ ‖k x‖ * ‖f‖
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg _)
      _ = (∫ x, ‖k x‖ ∂μ) * ‖f‖ := integral_mul_const _ _)

lemma weightedIntegral_apply {μ : Measure ℝ} {k : ℝ → ℝ} (hk : Integrable k μ) (f : Bounded) :
    weightedIntegral k hk f = ∫ x, (k x : ℂ) * f x ∂μ := rfl

lemma negativeWeight_integrable :
    Integrable (fun x => deweight x ^ 2) (volume.restrict (Iic (0 : ℝ))) := by
  refine (integrable_inv_one_add_sq.integrableOn (s := Iic 0)).mono' ?_ ?_
  · exact (continuous_deweight.pow 2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), deweight_of_nonpos hx]
    have hout : (1 + x ^ 2)⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      linarith [sq_nonneg x]
    have hnon : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
    nlinarith [mul_nonneg hnon (sub_nonneg.mpr hout)]

def negativeIntegral : Bounded →L[ℂ] ℂ :=
  weightedIntegral (fun x => deweight x ^ 2) negativeWeight_integrable

def slopeWeight (b x : ℝ) : ℝ := (b - x) * deweight x ^ 2

lemma continuous_slopeWeight (b : ℝ) : Continuous (slopeWeight b) :=
  (continuous_const.sub continuous_id).mul (continuous_deweight.pow 2)

def slopeIntegral (a b : ℝ) : Bounded →L[ℂ] ℂ :=
  weightedIntegral (μ := volume.restrict (Ioc a b)) (slopeWeight b)
    ((continuous_slopeWeight b).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

def nodeStart (n : ℕ) : ℝ := node (n + 1)

def stepLength (n : ℕ) : ℝ := nodeStart (n + 1) - nodeStart n

lemma zero_le_start (n : ℕ) : 0 ≤ nodeStart n := by
  unfold nodeStart node
  apply div_nonneg (Real.log_nonneg _) (by positivity)
  norm_num

lemma stepLength_bounds (n : ℕ) :
    1 / (2 * Real.pi * ((n : ℝ) + 1 + 1)) ≤ stepLength n ∧
      stepLength n ≤ 1 / (2 * Real.pi * ((n : ℝ) + 1)) := by
  simpa [stepLength, nodeStart, Nat.cast_add] using spacing (n + 1) (Nat.succ_pos n)

lemma stepLength_nonneg (n : ℕ) : 0 ≤ stepLength n :=
  le_trans (by positivity) (stepLength_bounds n).1

lemma stepLength_le (n : ℕ) : stepLength n ≤ 1 / ((n : ℝ) + 1) := by
  apply (stepLength_bounds n).2.trans
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le)
    (show (0 : ℝ) ≤ n by positivity)]

lemma massError_bounds {D : ℝ} (hD : 2 * Real.pi ≤ D) (n : ℕ) :
    0 ≤ stepLength n - (weight D (n+1))⁻¹ ∧
      stepLength n - (weight D (n+1))⁻¹ ≤ D / ((n : ℝ) + 1)^2 := by
  have hD0 : 0 ≤ D := (by positivity : (0 : ℝ) ≤ 2 * Real.pi).trans hD
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hn : (n : ℝ) + 1 ≤ 2 * Real.pi * ((n : ℝ) + 1) := by
    simpa using (mul_le_mul_of_nonneg_right hπ h.le)
  constructor
  · apply sub_nonneg.mpr
    apply le_trans _ (stepLength_bounds n).1
    rw [← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    dsimp [weight]
    push_cast
    linarith
  · apply le_trans (sub_le_sub_right (stepLength_bounds n).2 _)
    let q : ℝ := 2 * Real.pi * ((n : ℝ) + 1)
    have hq : 0 < q := by dsimp [q]; positivity
    have hqD := add_pos_of_pos_of_nonneg hq hD0
    have he : 1 / q - (q + D)⁻¹ = D / (q * (q + D)) := by
      field_simp
      ring
    change 1 / q - (weight D (n+1))⁻¹ ≤ _
    rw [show weight D (n+1) = q + D by simp [weight, q], he]
    apply div_le_div_of_nonneg_left hD0 (by positivity)
    rw [pow_two]
    exact mul_le_mul hn (hn.trans (le_add_of_nonneg_right hD0)) h.le hq.le

lemma deweight_sq_cell_bound (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (nodeStart n) (nodeStart (n + 1))) :
    deweight x ^ 2 ≤ ((n : ℝ) + 2) ^ (1 / 2 : ℝ) := by
  have hx0 : 0 ≤ x := (zero_le_start n).trans hx.1
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [deweight_of_nonneg hx0, pow_two, ← Real.exp_add, Real.rpow_def_of_pos hn]
  apply Real.exp_le_exp.mpr
  have hlog : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have he : nodeStart (n + 1) = Real.log ((n : ℝ) + 2) / (2 * Real.pi) := by
    unfold nodeStart node
    push_cast
    congr 2
    ring
  rw [he] at hx
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hq : Real.log ((n : ℝ) + 2) / (2 * Real.pi) ≤ Real.log ((n : ℝ) + 2) := by
    simpa using (div_le_div_of_nonneg_left hlog zero_lt_one hπ)
  linarith [hx.2.trans hq]

end
end OMA.MO417118

namespace OMA.MO417118

noncomputable section

def minusMass (u : Pair) : ℝ := (negativeIntegral (star u.1 * u.1)).re

def cellCorrection (D : ℝ) (n : ℕ) (u : Pair) : ℝ :=
  2 * (slopeIntegral (nodeStart n) (nodeStart (n + 1)) (star u.1 * u.2)).re +
    (stepLength n - (weight D (n + 1))⁻¹) * deweight (nodeStart n) ^ 2 *
      ‖u.1 (nodeStart n)‖ ^ 2

def defect (D : ℝ) (u : Pair) : ℝ :=
  minusMass u + ∑' n, cellCorrection D n u

lemma minusMass_continuous : Continuous minusMass := by
  unfold minusMass
  exact Complex.continuous_re.comp
    (negativeIntegral.continuous.comp (continuous_fst.star.mul continuous_fst))

lemma cellCorrection_continuous (D : ℝ) (n : ℕ) : Continuous (cellCorrection D n) := by
  unfold cellCorrection
  apply (continuous_const.mul (Complex.continuous_re.comp
    ((slopeIntegral (nodeStart n) (nodeStart (n + 1))).continuous.comp
      (continuous_fst.star.mul continuous_snd)))).add
  exact continuous_const.mul
    (((BoundedContinuousFunction.evalCLM ℂ (nodeStart n)).continuous.comp continuous_fst).norm.pow 2)

lemma sample_norm_bound (u : Pair) (x : ℝ) :
    ‖u.1 x‖ ≤ ‖u‖ ∧ ‖u.2 x‖ ≤ ‖u‖ :=
  ⟨(u.1.norm_coe_le_norm x).trans (le_max_left _ _),
    (u.2.norm_coe_le_norm x).trans (le_max_right _ _)⟩

lemma slopeIntegral_bound (n : ℕ) (u : Pair) :
    ‖slopeIntegral (nodeStart n) (nodeStart (n + 1)) (star u.1 * u.2)‖ ≤
      stepLength n ^ 2 * (((n : ℝ) + 2) ^ (1 / 2 : ℝ)) * ‖u‖ ^ 2 := by
  let a := nodeStart n
  let b := nodeStart (n+1)
  have hab : a ≤ b := sub_nonneg.mp (stepLength_nonneg n)
  have hM : 0 ≤ ((n : ℝ) + 2) ^ (1 / 2 : ℝ) := by positivity
  have hE : slopeIntegral a b (star u.1 * u.2) =
      ∫ x in a..b, (slopeWeight b x : ℂ) * (star u.1 * u.2) x := by
    rw [intervalIntegral.integral_of_le hab]
    rfl
  rw [hE]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (b-a) * (((n : ℝ) + 2) ^ (1 / 2 : ℝ)) * ‖u‖ ^ 2) fun x hx => ?_).trans ?_
  · rw [uIoc_of_le hab] at hx
    have hbax : 0 ≤ b - x := sub_nonneg.mpr hx.2
    have hbaxle : b - x ≤ b - a := sub_le_sub_left hx.1.le _
    have hd := deweight_sq_cell_bound n ⟨hx.1.le, hx.2⟩
    have hnorm : ‖(star u.1 * u.2) x‖ ≤ ‖u‖ ^ 2 := by
      rw [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.star_apply,
        norm_mul, norm_star, pow_two]
      exact mul_le_mul (sample_norm_bound u x).1 (sample_norm_bound u x).2
        (norm_nonneg _) (norm_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg, slopeWeight]
    · exact mul_le_mul (mul_le_mul hbaxle hd (sq_nonneg _) (sub_nonneg.mpr hab))
        hnorm (norm_nonneg _) (by positivity)
    · exact mul_nonneg hbax (sq_nonneg _)
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    change (b - a) * _ * ‖u‖ ^ 2 * (b - a) ≤ (b - a) ^ 2 * _ * ‖u‖ ^ 2
    ring_nf <;> rfl

lemma cellCorrection_bound {D : ℝ} (hD : 2 * Real.pi ≤ D) (n : ℕ) (u : Pair) :
    ‖cellCorrection D n u‖ ≤
      (8 + 4 * D) * (((n : ℝ) + 2) ^ (-(3 / 2) : ℝ)) * ‖u‖ ^ 2 := by
  have hD0 : 0 ≤ D := (by positivity : (0 : ℝ) ≤ 2 * Real.pi).trans hD
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hstep : stepLength n ≤ 2 / ((n : ℝ) + 2) := by
    apply (stepLength_le n).trans
    apply (div_le_div_iff₀ hn' hn).mpr
    linarith
  have hmass := massError_bounds hD n
  have hmass' : stepLength n - (weight D (n + 1))⁻¹ ≤ 4 * D / ((n : ℝ) + 2) ^ 2 := by
    apply hmass.2.trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hs : ((n : ℝ) + 2) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
    nlinarith [mul_le_mul_of_nonneg_left hs hD0]
  have hslope : stepLength n ^ 2 ≤ 4 / ((n : ℝ) + 2) ^ 2 := by
    have hs : stepLength n ^ 2 ≤ (2 / ((n : ℝ) + 2)) ^ 2 := by
      gcongr
      exact stepLength_nonneg n
    exact hs.trans_eq (by rw [div_pow]; norm_num)
  have hsample := deweight_sq_cell_bound n
    (x := nodeStart n) ⟨le_rfl, sub_nonneg.mp (stepLength_nonneg n)⟩
  calc
    ‖cellCorrection D n u‖ ≤
        2 * ‖slopeIntegral (nodeStart n) (nodeStart (n + 1)) (star u.1 * u.2)‖ +
        (stepLength n - (weight D (n + 1))⁻¹) * deweight (nodeStart n) ^ 2 *
          ‖u.1 (nodeStart n)‖ ^ 2 := by
      unfold cellCorrection
      rw [Real.norm_eq_abs]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (mul_nonneg (mul_nonneg hmass.1 (sq_nonneg _)) (sq_nonneg _))]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num : (0 : ℝ) ≤ 2))
        le_rfl
    _ ≤ 2 * (4 / ((n : ℝ) + 2) ^ 2 * (((n : ℝ) + 2) ^ (1 / 2 : ℝ)) * ‖u‖ ^ 2) +
        (4 * D / ((n : ℝ) + 2) ^ 2) * (((n : ℝ) + 2) ^ (1 / 2 : ℝ)) * ‖u‖ ^ 2 := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (slopeIntegral_bound n u).trans (by gcongr)
      · exact mul_le_mul
          (mul_le_mul hmass' hsample (sq_nonneg _) (by positivity))
          (pow_le_pow_left₀ (norm_nonneg _) (sample_norm_bound u (nodeStart n)).1 2)
          (sq_nonneg _) (by positivity)
    _ = _ := by
      have hp : ((n : ℝ) + 2) ^ (-(3 / 2) : ℝ) =
          ((n : ℝ) + 2) ^ (1 / 2 : ℝ) / ((n : ℝ) + 2) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hn]
        norm_num
      rw [hp]
      ring

lemma summable_defect_majorant :
    Summable (fun n : ℕ => ((n : ℝ) + 2) ^ (-(3 / 2) : ℝ)) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2) : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  simpa [Nat.cast_add] using (summable_nat_add_iff 2).mpr h

lemma summable_cellCorrection {D : ℝ} (hD : 2 * Real.pi ≤ D) (u : Pair) :
    Summable fun n => cellCorrection D n u := by
  apply Summable.of_norm_bounded (summable_defect_majorant.mul_left
    ((8 + 4 * D) * ‖u‖ ^ 2))
  intro n
  simpa [mul_assoc, mul_left_comm, mul_comm] using cellCorrection_bound hD n u

lemma defect_continuous {D : ℝ} (hD : 2 * Real.pi ≤ D) : Continuous (defect D) := by
  unfold defect
  apply minusMass_continuous.add
  rw [continuous_iff_continuousAt]
  intro u
  let R := ‖u‖ + 1
  let S : Set Pair := {v | ‖v‖ < R}
  have hs : IsOpen S := isOpen_lt continuous_norm continuous_const
  have hu : u ∈ S := by show ‖u‖ < ‖u‖ + 1; linarith
  apply ContinuousWithinAt.continuousAt (s := S) _ (hs.mem_nhds hu)
  have hC : ContinuousOn (fun v => ∑' n, cellCorrection D n v) S := by
    apply continuousOn_tsum (u := fun n : ℕ => (8+4*D) * R^2 * (((n : ℝ) + 2) ^ (-(3 / 2) : ℝ)))
      (fun n => (cellCorrection_continuous D n).continuousOn)
      (summable_defect_majorant.mul_left _)
    intro n v hv
    have hR : ‖v‖ ≤ R := le_of_lt hv
    refine (cellCorrection_bound hD n v).trans ?_
    have hD0 : 0 ≤ D := (by positivity : (0 : ℝ) ≤ 2 * Real.pi).trans hD
    calc
      _ ≤ (8 + 4 * D) * (((n : ℝ) + 2) ^ (-(3 / 2) : ℝ)) * R ^ 2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR 2) (by positivity)
      _ = _ := by ring
  exact hC u hu

end
end OMA.MO417118

namespace OMA.MO417118

noncomputable section

def represents (u : Pair) (F F' : ℝ → ℂ) : Prop :=
  (∀ x, (deweight x : ℂ) * u.1 x = F x) ∧
  (∀ x, (deweight x : ℂ) * u.2 x = F' x)

lemma represented_continuous {u : Pair} {F F' : ℝ → ℂ} (h : represents u F F') :
    Continuous F ∧ Continuous F' := by
  constructor
  · have he : F = fun x => (deweight x : ℂ) * u.1 x := (funext h.1).symm
    rw [he]
    exact (Complex.continuous_ofReal.comp continuous_deweight).mul u.1.continuous
  · have he : F' = fun x => (deweight x : ℂ) * u.2 x := (funext h.2).symm
    rw [he]
    exact (Complex.continuous_ofReal.comp continuous_deweight).mul u.2.continuous

lemma weighted_product (u : Pair) (x : ℝ) :
    ((deweight x ^ 2 : ℝ) : ℂ) * (star u.1 * u.2) x =
      (starRingEnd ℂ) ((deweight x : ℂ) * u.1 x) * ((deweight x : ℂ) * u.2 x) := by
  simp only [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.star_apply,
    map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
  change _ = (deweight x : ℂ) * star (u.1 x) * ((deweight x : ℂ) * u.2 x)
  ring

lemma integral_complex_re {μ : Measure ℝ} {f : ℝ → ℂ} (hi : Integrable f μ) :
    (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (Complex.reCLM.integral_comp_comm hi).symm

lemma minusMass_eq {u : Pair} {F F' : ℝ → ℂ} (h : represents u F F') :
    minusMass u = ∫ x in Iic (0 : ℝ), ‖F x‖ ^ 2 := by
  unfold minusMass negativeIntegral
  rw [weightedIntegral_apply]
  rw [integral_complex_re (weighted_integrable negativeWeight_integrable _)]
  apply integral_congr_ae
  filter_upwards with x
  have hp := weighted_product (u.1, u.1) x
  change _ = _ at hp
  rw [hp]
  change ((starRingEnd ℂ) _ * _).re = _
  simp only [h.1]
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma cellCorrection_eq {D : ℝ} {u : Pair} {F F' : ℝ → ℂ} (h : represents u F F')
    (hd : ∀ x, HasDerivAt F (F' x) x) (n : ℕ) :
    cellCorrection D n u =
      (∫ x in nodeStart n..nodeStart (n+1), ‖F x‖ ^ 2) -
        ‖F (nodeStart n)‖ ^ 2 / weight D (n+1) := by
  let a := nodeStart n
  let b := nodeStart (n+1)
  let H : ℝ → ℝ := fun x => ‖F x‖ ^ 2
  let J : ℝ → ℝ := fun x => 2 * ((starRingEnd ℂ) (F x) * F' x).re
  have hab : a ≤ b := sub_nonneg.mp (stepLength_nonneg n)
  have hcon := represented_continuous h
  have hH : Continuous H := hcon.1.norm.pow 2
  have hF := hcon.1
  have hF' := hcon.2
  have hJ : Continuous J := by unfold J; fun_prop
  have hH' (x) : HasDerivAt H (J x) x := by
    convert (hd x).norm_sq using 1
    rw [show J x = 2 * inner ℝ (F x) (F' x) by
      simp [J, RCLike.inner_apply, RCLike.inner_apply', mul_comm]]
  have hparts :
      (∫ x in a..b, (b-x) * J x) = (∫ x in a..b, H x) - (b-a) * H a := by
    have P (x : ℝ) : HasDerivAt (fun y => (b-y) * H y) ((b-x)*J x - H x) x := by
      have hdB : HasDerivAt (fun y : ℝ => b-y) (-1) x := by
        simpa using ((hasDerivAt_id x).const_sub b)
      simpa [sub_eq_add_neg, add_comm] using hdB.fun_mul (hH' x)
    have hi : IntervalIntegrable (fun x => (b - x) * J x) volume a b :=
      ((continuous_const.sub continuous_id).mul hJ).intervalIntegrable a b
    have hh := hH.intervalIntegrable (μ := volume) a b
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => P x) (hi.sub hh)
    rw [intervalIntegral.integral_sub hi hh] at he
    change (∫ x in a..b, (b - x) * J x) - (∫ x in a..b, H x) =
      (b - b) * H b - (b - a) * H a at he
    rw [sub_self, zero_mul, zero_sub] at he
    linarith only [he]
  have hSL : 2 * (slopeIntegral a b (star u.1 * u.2)).re = ∫ x in a..b, (b-x) * J x := by
    change 2 * (∫ x in Ioc a b, (slopeWeight b x : ℂ) * (star u.1 * u.2) x).re =
      ∫ x in a..b, (b-x) * J x
    have hk : Integrable (slopeWeight b) (volume.restrict (Ioc a b)) :=
      (continuous_slopeWeight b).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [integral_complex_re (weighted_integrable hk _),
      intervalIntegral.integral_of_le hab, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have hp := weighted_product u x
    rw [h.1, h.2] at hp
    simp only [slopeWeight, J, Complex.ofReal_mul, mul_assoc]
    rw [hp, Complex.mul_re]
    simp <;> ring
  have hsample : deweight a ^ 2 * ‖u.1 a‖ ^ 2 = H a := by
    change _ = ‖F a‖ ^ 2
    rw [← h.1 a, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (deweight_pos a)]
  change 2 * (slopeIntegral a b (star u.1 * u.2)).re +
      (b-a - (weight D (n+1))⁻¹) * deweight a ^ 2 * ‖u.1 a‖ ^ 2 =
        (∫ x in a..b, H x) - H a / weight D (n+1)
  rw [hSL, hparts, mul_assoc, hsample, div_eq_mul_inv]
  ring

lemma nodeStart_mono : Monotone nodeStart :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp (stepLength_nonneg n)

lemma nodeStart_zero : nodeStart 0 = 0 := by simp [nodeStart, node]

lemma nodeStart_tendsto : Tendsto nodeStart atTop atTop := by
  unfold nodeStart node
  apply (tendsto_div_const_atTop_of_pos (by positivity : 0 < 2 * Real.pi)).mpr
  apply Real.tendsto_log_atTop.comp
  apply (tendsto_natCast_atTop_atTop (R := ℝ)).comp
  exact tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id

lemma initial_intervals_integral_tendsto {H : ℝ → ℝ} (hH : Integrable H) :
    Tendsto (fun n => ∫ x in Iic (nodeStart n), H x) atTop (𝓝 (∫ x, H x)) := by
  have hmono : Monotone (fun n => Iic (nodeStart n)) :=
    fun _ _ h => Iic_subset_Iic.mpr (nodeStart_mono h)
  have hunion : (⋃ n, Iic (nodeStart n)) = univ := by
    ext x
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact (nodeStart_tendsto.eventually_ge_atTop x).exists
  have hi : IntegrableOn H (⋃ n, Iic (nodeStart n)) := by
    rw [hunion]
    exact hH.integrableOn
  have h := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Iic) hmono hi
  simpa [hunion] using h

lemma defect_finite_identity {D : ℝ} {u : Pair} {F F' : ℝ → ℂ} (h : represents u F F')
    (hd : ∀ x, HasDerivAt F (F' x) x) (hi : Integrable fun x => ‖F x‖ ^ 2)
    (N : ℕ) :
    minusMass u + (∑ n ∈ Finset.range N, cellCorrection D n u) =
      (∫ x in Iic (nodeStart N), ‖F x‖ ^ 2) -
        ∑ n ∈ Finset.range N, ‖F (nodeStart n)‖ ^ 2 / weight D (n+1) := by
  have he (n : ℕ) : (∫ x in Iic (nodeStart n), ‖F x‖ ^ 2) +
        (∫ x in nodeStart n..nodeStart (n+1), ‖F x‖ ^ 2) =
        (∫ x in Iic (nodeStart (n+1)), ‖F x‖ ^ 2) := by
    have hl := nodeStart_mono (Nat.le_succ n)
    rw [intervalIntegral.integral_of_le hl, ← setIntegral_union (Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc hi.integrableOn hi.integrableOn, Iic_union_Ioc_eq_Iic hl]
  induction N with
  | zero => simp [minusMass_eq h, nodeStart_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih,
      cellCorrection_eq h hd]
    change _ =
      (∫ x in Iic (nodeStart (N+1)), ‖F x‖ ^ 2) -
        (_ + ‖F (nodeStart N)‖ ^ 2 / weight D (N+1))
    linarith only [he N]

lemma defect_tendsto {D : ℝ} (hD : 2 * Real.pi ≤ D)
    {u : Pair} {F F' : ℝ → ℂ} (h : represents u F F')
    (hd : ∀ x, HasDerivAt F (F' x) x) (hi : Integrable fun x => ‖F x‖ ^ 2) :
    Tendsto (fun N =>
      (∫ x in Iic (nodeStart N), ‖F x‖ ^ 2) -
        ∑ n ∈ Finset.range N, ‖F (nodeStart n)‖ ^ 2 / weight D (n+1))
      atTop (𝓝 (defect D u)) := by
  exact (tendsto_const_nhds.add (summable_cellCorrection hD u).hasSum.tendsto_sum_nat).congr
    (defect_finite_identity h hd hi)

lemma defect_nonneg_of_sampling {D : ℝ} (hD : 2 * Real.pi ≤ D)
    {u : Pair} {F F' : ℝ → ℂ} (h : represents u F F')
    (hd : ∀ x, HasDerivAt F (F' x) x) (hi : Integrable fun x => ‖F x‖ ^ 2)
    (hsampling : ∀ N, ∑ n ∈ Finset.range N, ‖F (nodeStart n)‖ ^ 2 / weight D (n+1) ≤
      ∫ x, ‖F x‖ ^ 2) : 0 ≤ defect D u := by
  have hlim := initial_intervals_integral_tendsto hi
  have hlim' := defect_tendsto hD h hd hi
  have htrue := le_of_tendsto_of_tendsto (hlim.sub tendsto_const_nhds) hlim' <|
    Eventually.of_forall fun N => sub_le_sub_left (hsampling N) _
  simpa using htrue

lemma defect_upper {D : ℝ} (hD : 2 * Real.pi ≤ D)
    {u : Pair} {F F' : ℝ → ℂ} (h : represents u F F')
    (hd : ∀ x, HasDerivAt F (F' x) x) (hi : Integrable fun x => ‖F x‖ ^ 2) :
    defect D u ≤ (∫ x, ‖F x‖ ^ 2) - ‖F 0‖ ^ 2 / weight D 1 := by
  have hD0 : 0 ≤ D := (by positivity : (0 : ℝ) ≤ 2 * Real.pi).trans hD
  apply le_of_tendsto (defect_tendsto hD h hd hi)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  apply sub_le_sub
  · exact setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)
  · have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
    simpa [nodeStart_zero] using Finset.single_le_sum (f := fun n =>
      ‖F (nodeStart n)‖ ^ 2 / weight D (n+1))
      (fun n _ => by unfold weight; positivity) h0

end
end OMA.MO417118

open Asymptotics

namespace OMA.MO417118

noncomputable section

abbrev Schwartz := SchwartzMap ℝ ℂ

lemma exp_secant_bound (z w : ℂ) :
    ‖Complex.exp w - Complex.exp z - (w-z) * Complex.exp z‖ ≤
      ‖w-z‖ ^ 2 * max (Real.exp z.re) (Real.exp w.re) := by
  let d := w-z
  let E : ℝ → ℂ := fun t => Complex.exp (z + (t : ℂ) * d)
  let F : ℝ → ℂ := fun t => E t + (1 - (t : ℂ)) * d * E t
  let R : ℝ → ℂ := fun t => (1 - (t : ℂ)) * d ^ 2 * E t
  have he (t : ℝ) : HasDerivAt E (E t * d) t := by
    have ht : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t :=
      HasDerivAt.ofReal_comp (hasDerivAt_id t)
    have hl : HasDerivAt (fun x : ℝ => z + (x : ℂ) * d) d t := by
      simpa using (ht.mul_const d).const_add z
    exact hl.cexp
  have hf (t : ℝ) : HasDerivAt F (R t) t := by
    have ht : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t :=
      HasDerivAt.ofReal_comp (hasDerivAt_id t)
    have hC := (((hasDerivAt_const t (1 : ℂ)).sub ht).mul_const d).mul (he t)
    refine ((he t).add hC).congr_deriv ?_
    dsimp [R]
    ring
  have hR : Continuous R := by unfold R E; fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := R)
    (fun t _ => hf t) (hR.intervalIntegrable 0 1)
  have hexp : F 1 - F 0 = Complex.exp w - Complex.exp z - (w-z)*Complex.exp z := by
    have hd : z + d = w := by dsimp [d]; ring
    have h1 : F 1 = Complex.exp w := by simp [F, E, hd]
    have h0 : F 0 = Complex.exp z + (w-z)*Complex.exp z := by simp [F, E, d]
    rw [h1, h0]
    ring
  rw [← hexp, ← hFTC]
  simpa using (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 1) (f := R) (C := ‖d‖ ^ 2 * max (Real.exp z.re) (Real.exp w.re)) (fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    have h_re : (z + (t : ℂ) * d).re ≤ max z.re w.re := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left z.re w.re) (sub_nonneg.mpr ht.2)
      have h2 := mul_le_mul_of_nonneg_left (le_max_right z.re w.re) ht.1.le
      dsimp [d] at *
      simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re]
      nlinarith
    have hE : ‖E t‖ ≤ max (Real.exp z.re) (Real.exp w.re) := by
      change ‖Complex.exp (z + (t : ℂ) * d)‖ ≤ _
      rw [Complex.norm_exp]
      apply (Real.exp_le_exp.mpr h_re).trans
      rcases le_total z.re w.re with h | h
      · rw [max_eq_right h]
        exact le_max_right _ _
      · rw [max_eq_left h]
        exact le_max_left _ _
    have hlin : ‖1 - (t : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2)]
      linarith [ht.1]
    simp only [R, norm_mul, norm_pow]
    exact mul_le_mul (by simpa using (mul_le_mul_of_nonneg_right hlin (sq_nonneg ‖d‖)))
      hE (norm_nonneg _) (by positivity)))

lemma schwartz_poly_bound (v : Schwartz) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x : ℝ, (1 + (min x 0)^2) * |x| ^ k * ‖v x‖ ≤ C := by
  let C := SchwartzMap.seminorm ℝ k 0 v + SchwartzMap.seminorm ℝ (k+2) 0 v
  refine ⟨C, add_nonneg (apply_nonneg _ _) (apply_nonneg _ _), ?_⟩
  intro x
  have hmin : |min x 0| ≤ |x| := by
    rcases le_total x 0 with hx | hx
    · simp [min_eq_left hx]
    · simp [min_eq_right hx]
  have hs : (min x 0)^2 ≤ |x|^2 := by
    rw [← sq_abs (min x 0)]
    gcongr
  have h₀ := SchwartzMap.norm_pow_mul_le_seminorm ℝ v k x
  have h₂ := SchwartzMap.norm_pow_mul_le_seminorm ℝ v (k+2) x
  rw [Real.norm_eq_abs] at h₀ h₂
  calc
    (1 + (min x 0)^2) * |x| ^ k * ‖v x‖ ≤
        (1 + |x|^2) * |x| ^ k * ‖v x‖ := by gcongr
    _ = |x| ^ k * ‖v x‖ + |x| ^ (k+2) * ‖v x‖ := by rw [pow_add]; ring
    _ ≤ C := add_le_add h₀ h₂

def curveWidth : ℝ := 1 / 8

def curveValue (v : Schwartz) (k : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  (deweight x : ℂ)⁻¹ * (x : ℂ) ^ k * v x * Complex.exp (z * (x : ℂ))

lemma exp_factor_bound {z : ℂ} (hz : z ∈ rightStrip curveWidth) (x : ℝ) :
    (deweight x)⁻¹ * Real.exp ((z * (x : ℂ)).re) ≤ 1 + (min x 0)^2 := by
  have hre : (z * (x : ℂ)).re = z.re * x := by simp
  rw [hre]
  rcases le_total x 0 with hx | hx
  · rw [deweight_of_nonpos hx, inv_inv, min_eq_left hx]
    have h := mul_nonpos_of_nonneg_of_nonpos hz.1 hx
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr h)
  · rw [deweight_of_nonneg hx, min_eq_right hx, ← Real.exp_neg, ← Real.exp_add]
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
    apply Real.exp_le_one_iff.mpr
    have h' : z.re ≤ 1 / 4 := by
      have h := hz.2
      norm_num [curveWidth] at h ⊢
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h' hx]

lemma curveValue_bound (v : Schwartz) (k : ℕ) {z : ℂ}
    (hz : z ∈ rightStrip curveWidth) (x : ℝ) :
    ‖curveValue v k z x‖ ≤ (1 + (min x 0)^2) * |x| ^ k * ‖v x‖ := by
  simp only [curveValue, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (deweight_pos x), norm_pow, Complex.norm_exp]
  calc
    _ = ((deweight x)⁻¹ * Real.exp ((z * (x : ℂ)).re)) * |x| ^ k * ‖v x‖ := by ring
    _ ≤ _ := by gcongr; exact exp_factor_bound hz x

def boundedOfNorm (f : ℝ → ℂ) (hc : Continuous f) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) : Bounded :=
  BoundedContinuousFunction.mkOfBound ⟨f, hc⟩ (2*C) (fun x y => by
    rw [dist_eq_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hC x) (hC y)))

lemma boundedOfNorm_apply (f : ℝ → ℂ) (hc : Continuous f) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) (x : ℝ) : boundedOfNorm f hc C hC x = f x := rfl

def curve (v : Schwartz) (k : ℕ) (z : ℂ) : Bounded := by
  classical
  exact if hz : z ∈ rightStrip curveWidth then
    boundedOfNorm (curveValue v k z)
      (by
        have hv := v.continuous
        have hD : Continuous (fun x : ℝ => (deweight x : ℂ)⁻¹) :=
          (Complex.continuous_ofReal.comp continuous_deweight).inv₀
            (fun x => Complex.ofReal_ne_zero.mpr (deweight_pos x).ne')
        unfold curveValue
        fun_prop)
      (schwartz_poly_bound v k).choose
      (fun x => (curveValue_bound v k hz x).trans ((schwartz_poly_bound v k).choose_spec.2 x))
  else 0

lemma curve_apply (v : Schwartz) (k : ℕ) {z : ℂ}
    (hz : z ∈ rightStrip curveWidth) (x : ℝ) :
    curve v k z x = curveValue v k z x := by
  simp [curve, hz, boundedOfNorm_apply]

lemma curve_remainder_bound (v : Schwartz) (k : ℕ) {z w : ℂ}
    (hz : z ∈ rightStrip curveWidth) (hw : w ∈ rightStrip curveWidth) :
    ‖curve v k w - curve v k z - (w-z) • curve v (k+1) z‖ ≤
      (schwartz_poly_bound v (k+2)).choose * ‖w-z‖^2 := by
  let C := (schwartz_poly_bound v (k+2)).choose
  have hC : 0 ≤ C := (schwartz_poly_bound v (k+2)).choose_spec.1
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (sq_nonneg _))).mpr
  intro x
  simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.smul_apply,
    curve_apply v k hz, curve_apply v k hw, curve_apply v (k+1) hz, curveValue,
    smul_eq_mul, pow_succ]
  have he :
      ((deweight x : ℂ)⁻¹ * (x : ℂ)^k * v x * Complex.exp (w * (x : ℂ))) -
        ((deweight x : ℂ)⁻¹ * (x : ℂ)^k * v x * Complex.exp (z * (x : ℂ))) -
        (w-z) * ((deweight x : ℂ)⁻¹ * ((x : ℂ)^k * (x : ℂ)) * v x *
          Complex.exp (z * (x : ℂ))) =
      (deweight x : ℂ)⁻¹ * (x : ℂ)^k * v x *
        (Complex.exp (w * (x : ℂ)) - Complex.exp (z * (x : ℂ)) -
          (w * (x : ℂ) - z * (x : ℂ)) * Complex.exp (z * (x : ℂ))) := by ring
  rw [he, ← sub_mul]
  simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (deweight_pos x)]
  have h := exp_secant_bound (z * (x : ℂ)) (w * (x : ℂ))
  rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow] at h
  have hD : 0 ≤ (deweight x)⁻¹ := inv_nonneg.mpr (deweight_pos x).le
  apply (mul_le_mul_of_nonneg_left h
    (show 0 ≤ (deweight x)⁻¹ * |x|^k * ‖v x‖ by positivity)).trans
  have hm : (deweight x)⁻¹ *
      max (Real.exp (z * (x : ℂ)).re) (Real.exp (w * (x : ℂ)).re) ≤ 1 + (min x 0)^2 := by
    rw [mul_max_of_nonneg _ _ hD]
    exact max_le (exp_factor_bound hz x) (exp_factor_bound hw x)
  calc
    _ = ((deweight x)⁻¹ * max (Real.exp (z * (x : ℂ)).re)
          (Real.exp (w * (x : ℂ)).re)) * |x| ^ (k+2) * ‖v x‖ * ‖w-z‖ ^ 2 := by
      rw [pow_add]
      ring
    _ ≤ (1 + (min x 0)^2) * |x| ^ (k+2) * ‖v x‖ * ‖w-z‖^2 := by gcongr
    _ ≤ C * ‖w-z‖^2 :=
      mul_le_mul_of_nonneg_right ((schwartz_poly_bound v (k+2)).choose_spec.2 x) (sq_nonneg _)

lemma curve_hasDeriv (v : Schwartz) (k : ℕ) {z : ℂ}
    (hz : z ∈ rightStrip curveWidth) :
    HasDerivWithinAt (curve v k) (curve v (k+1) z) (rightStrip curveWidth) z := by
  rw [hasDerivWithinAt_iff_isLittleO]
  apply IsLittleO.of_bound
  intro ε hε
  let C := (schwartz_poly_bound v (k+2)).choose
  have hC : 0 ≤ C := (schwartz_poly_bound v (k+2)).choose_spec.1
  have hδ : 0 < ε / (C+1) := by positivity
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds z hδ)] with w hw hd
  have hd' : ‖w-z‖ < ε / (C+1) := by simpa [Metric.mem_ball, dist_eq_norm] using hd
  have hbound : C * ‖w-z‖ ≤ ε := by
    have hs := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hd'
    nlinarith [norm_nonneg (w-z)]
  exact (curve_remainder_bound v k hz hw).trans (by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

def graphCurve (G G' : Schwartz) (z : ℂ) : Pair :=
  (curve G 0 z, curve G' 0 z + z • curve G 0 z)

lemma graphCurve_hasDeriv (G G' : Schwartz) {z : ℂ}
    (hz : z ∈ rightStrip curveWidth) :
    HasDerivWithinAt (graphCurve G G')
      (curve G 1 z, curve G' 1 z + (1 : ℂ) • curve G 0 z + z • curve G 1 z)
      (rightStrip curveWidth) z := by
  have hG := curve_hasDeriv G 0 hz
  have hG' := curve_hasDeriv G' 0 hz
  have h := (hasDerivAt_id z).hasDerivWithinAt.smul hG
  change HasDerivWithinAt (fun w => (curve G 0 w, curve G' 0 w + w • curve G 0 w)) _
    (rightStrip curveWidth) z
  simpa [add_assoc, add_comm, add_left_comm] using hG.prodMk (hG'.add h)

end
end OMA.MO417118

open scoped ContDiff

namespace OMA.MO417118

noncomputable section

lemma scalar_sample_eq_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n+1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

lemma norm_sq_toLp (F : Schwartz) : ‖F.toLp 2 volume‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def,
    ← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [F.coeFn_toLp 2 (volume : Measure ℝ)] with x hx
  simp [hx, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

lemma schwartz_integrable_sq (F : Schwartz) : Integrable fun x => ‖F x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (F.memLp 2 volume).aestronglyMeasurable).mp (F.memLp 2 volume)

lemma schwartz_plancherel (G : Schwartz) : (∫ x, ‖𝓕 G x‖ ^ 2) = ∫ x, ‖G x‖ ^ 2 := by
  rw [← norm_sq_toLp, ← norm_sq_toLp, ← SchwartzMap.toLp_fourier_eq, Lp.norm_fourier_eq]

lemma schwartz_window_mass (G : Schwartz) (hz : ∀ x ∉ Ioc (0 : ℝ) 1, G x = 0) :
    (∫ x in Ioc (0 : ℝ) 1, ‖G x‖ ^ 2) = ∫ x, ‖G x‖ ^ 2 := by
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [hx, hz]

lemma frequency_graph (G G' : Schwartz) {z : ℂ} (hz : z ∈ rightStrip curveWidth) :
    represents (graphCurve G G' z)
      (fun x => G x * Complex.exp (z * (x : ℂ)))
      (fun x => (G' x + z * G x) * Complex.exp (z * (x : ℂ))) := by
  constructor
  · intro x
    simp only [graphCurve, curve_apply G 0 hz, curveValue, pow_zero, mul_one]
    field_simp [(Complex.ofReal_ne_zero.mpr (deweight_pos x).ne')]
  · intro x
    simp only [graphCurve, BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
      curve_apply G 0 hz, curve_apply G' 0 hz, curveValue, pow_zero, mul_one, smul_eq_mul]
    field_simp [(Complex.ofReal_ne_zero.mpr (deweight_pos x).ne')] <;> ring

lemma schwartz_modulated_deriv (G : Schwartz) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => G y * Complex.exp (z * (y : ℂ)))
      (((SchwartzMap.derivCLM ℝ ℂ G) x + z * G x) * Complex.exp (z * (x : ℂ))) x := by
  have hc : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := HasDerivAt.ofReal_comp (hasDerivAt_id x)
  have hl : HasDerivAt (fun y : ℝ => z * (y : ℂ)) z x := by simpa using hc.const_mul z
  have hG := (G.differentiable x).hasDerivAt
  apply (hG.fun_mul hl.cexp).congr_deriv
  rw [show (SchwartzMap.derivCLM ℝ ℂ G) x = deriv (G : ℝ → ℂ) x from rfl]
  ring

lemma represents_zero : represents (0 : Pair) (fun _ => 0) (fun _ => 0) := by
  constructor <;> intro x <;> simp

lemma represents_add {u v : Pair} {F F' G G' : ℝ → ℂ}
    (hF : represents u F F') (hG : represents v G G') :
    represents (u+v) (fun x => F x + G x) (fun x => F' x + G' x) := by
  constructor <;> intro x <;>
    simp [BoundedContinuousFunction.add_apply, mul_add, hF.1, hF.2, hG.1, hG.2]

lemma represents_smul {u : Pair} {F F' : ℝ → ℂ}
    (hF : represents u F F') (c : ℂ) :
    represents (c • u) (fun x => c * F x) (fun x => c * F' x) := by
  constructor <;> intro x <;>
    simp [BoundedContinuousFunction.smul_apply, smul_eq_mul, mul_left_comm, hF.1, hF.2]

lemma fourier_zero_fun :
    ((𝓕 (0 : Schwartz) : Schwartz) : ℝ → ℂ) = fun _ => 0 := by
  funext x
  simp

lemma fourier_add_fun (F G : Schwartz) :
    ((𝓕 (F+G) : Schwartz) : ℝ → ℂ) = fun x =>
      (𝓕 F : Schwartz) x + (𝓕 G : Schwartz) x := by
  funext x
  simp [FourierTransform.fourier_add]

lemma fourier_smul_fun (c : ℂ) (F : Schwartz) :
    ((𝓕 (c • F) : Schwartz) : ℝ → ℂ) = fun x => c * (𝓕 F : Schwartz) x := by
  funext x
  simp [FourierTransform.fourier_smul, smul_eq_mul]

def supportedPairs : Submodule ℂ Pair where
  carrier := {u | ∃ G : Schwartz, ∃ F' : ℝ → ℂ, (∀ x ∉ Ioc (0 : ℝ) 1, G x = 0) ∧
    represents u ((𝓕 G : Schwartz) : ℝ → ℂ) F' ∧
      ∀ x, HasDerivAt ((𝓕 G : Schwartz) : ℝ → ℂ) (F' x) x}
  zero_mem' := ⟨0, fun _ => 0, by simp, by rw [fourier_zero_fun]; exact represents_zero,
    by intro x; rw [fourier_zero_fun]; exact hasDerivAt_const x (0 : ℂ)⟩
  add_mem' := by
    rintro u v ⟨F, F', hFs, hFr, hFd⟩ ⟨G, G', hGs, hGr, hGd⟩
    refine ⟨F+G, fun x => F' x + G' x, ?_, ?_, ?_⟩
    · intro x hx
      simp [hFs x hx, hGs x hx]
    · rw [fourier_add_fun]
      exact represents_add hFr hGr
    · intro x
      rw [fourier_add_fun]
      exact (hFd x).fun_add (hGd x)
  smul_mem' := by
    rintro c u ⟨F, F', hFs, hFr, hFd⟩
    refine ⟨c • F, fun x => c * F' x, ?_, ?_, ?_⟩
    · intro x hx
      simp [hFs x hx]
    · rw [fourier_smul_fun]
      exact represents_smul hFr c
    · intro x
      rw [fourier_smul_fun]
      exact (hFd x).const_mul c

lemma nonneg_on_supportedPairs {D : ℝ} (hD : 2 * Real.pi ≤ D)
    (hbound : ∀ (N : ℕ) (a : ℕ → ℂ),
      (∫ t in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2) ≤
      ∑ n ∈ Finset.Icc 1 N, weight D n * ‖a n‖ ^ 2)
    (u : Pair) (hu : u ∈ supportedPairs.topologicalClosure) :
    0 ≤ defect D u := by
  have hD0 : 0 ≤ D := (by positivity : (0 : ℝ) ≤ 2 * Real.pi).trans hD
  have hcl : IsClosed {v | 0 ≤ defect D v} :=
    isClosed_le continuous_const (defect_continuous hD)
  apply closure_minimal _ hcl hu
  intro v hv
  change ∃ G : Schwartz, ∃ F' : ℝ → ℂ, (∀ x ∉ Ioc (0 : ℝ) 1, G x = 0) ∧
    represents v ((𝓕 G : Schwartz) : ℝ → ℂ) F' ∧
      ∀ x, HasDerivAt ((𝓕 G : Schwartz) : ℝ → ℂ) (F' x) x at hv
  obtain ⟨G, F', hG, hv, hd⟩ := hv
  refine defect_nonneg_of_sampling hD hv hd (schwartz_integrable_sq (𝓕 G)) fun N => ?_
  have hS := sampling_bound hD0 hbound (G : ℝ → ℂ) G.continuous hG N
  rw [schwartz_window_mass G hG, ← schwartz_plancherel,
    scalar_sample_eq_range] at hS
  simpa [nodeStart, SchwartzMap.fourier_coe] using hS

def baseBump : ContDiffBump (1/2 : ℝ) :=
  ⟨1/16, 1/8, by norm_num, by norm_num⟩

def timeBase : Schwartz :=
  (baseBump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp baseBump.contDiff)

lemma timeBase_val (x : ℝ) : timeBase x = (baseBump x : ℂ) := rfl

lemma timeBase_zero {x : ℝ} (hx : 1/8 ≤ |x - 1/2|) : timeBase x = 0 := by
  rw [timeBase_val]
  apply Complex.ofReal_eq_zero.mpr
  apply baseBump.zero_of_le_dist
  simpa [Real.dist_eq, baseBump, dist_comm] using hx

def frequencyBase : Schwartz := 𝓕 timeBase

lemma frequencyBase_nonzero : frequencyBase 0 ≠ 0 := by
  rw [frequencyBase, SchwartzMap.fourier_coe, Real.fourier_eq']
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  have hi : Integrable (baseBump : ℝ → ℝ) :=
    baseBump.continuous.integrable_of_hasCompactSupport baseBump.hasCompactSupport
  have hr : (∫ x, timeBase x) = (((∫ x : ℝ, baseBump x) : ℝ) : ℂ) := by
    simpa only [timeBase_val, Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hi
  rw [hr]
  apply Complex.ofReal_ne_zero.mpr
  have hpos : 0 < (∫ x, baseBump x) := by
    have h1 : baseBump (1/2 : ℝ) = 1 := baseBump.one_of_mem_closedBall (by simp [baseBump])
    by_contra! h
    have hh : (∫ x, baseBump x) = 0 :=
      le_antisymm h (integral_nonneg fun _ => baseBump.nonneg)
    have ha : (baseBump : ℝ → ℝ) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => baseBump.nonneg) hi).mp hh
    have he := (baseBump.continuous.ae_eq_iff_eq (volume : Measure ℝ) continuous_zero).mp ha
    have h0 : baseBump (1/2 : ℝ) = 0 := congrFun he (1/2 : ℝ)
    exact one_ne_zero (h1.symm.trans h0)
  exact hpos.ne'

lemma shiftBase_compact (s : ℝ) : HasCompactSupport (fun x => timeBase (x+s)) := by
  have hs : Function.support (fun x : ℝ => timeBase (x+s)) ⊆
      Icc (1/2 - s - 1/8) (1/2 - s + 1/8) := by
    intro x hx
    by_contra! h
    apply hx
    apply timeBase_zero
    by_contra! hlt
    obtain ⟨ha, hb⟩ := abs_lt.mp hlt
    exact h ⟨by linarith, by linarith⟩
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_Icc)

def shiftBase (s : ℝ) : Schwartz :=
  (shiftBase_compact s).toSchwartzMap ((timeBase.smooth _).comp (contDiff_id.add contDiff_const))

lemma shiftBase_apply (s x : ℝ) : shiftBase s x = timeBase (x+s) := rfl

lemma shiftBase_support {s : ℝ} (hs : |s| < 1/4) (x : ℝ) (hx : x ∉ Ioc (0 : ℝ) 1) :
    shiftBase s x = 0 := by
  rw [shiftBase_apply]
  apply timeBase_zero
  by_contra! h
  have hs' := abs_lt.mp hs
  have ht := abs_lt.mp h
  exact hx ⟨by linarith, by linarith⟩

lemma shiftBase_fourier (s x : ℝ) :
    (𝓕 (shiftBase s)) x = frequencyBase x * Complex.exp (((2 * Real.pi * s * x : ℝ) : ℂ) * I) := by
  simp only [frequencyBase, SchwartzMap.fourier_coe, Real.fourier_eq',
    RCLike.inner_apply', conj_trivial, smul_eq_mul, shiftBase_apply]
  let K : ℝ → ℂ := fun t => Complex.exp (((-2 * Real.pi * (t*x) : ℝ) : ℂ) * I) * timeBase t
  have he : (fun t : ℝ =>
        Complex.exp (((-2 * Real.pi * (t*x) : ℝ) : ℂ) * I) * timeBase (t+s)) =
      fun t => K (t+s) * Complex.exp (((2 * Real.pi * s * x : ℝ) : ℂ) * I) := by
    funext t
    unfold K
    have hx : (((-2 * Real.pi * ((t+s)*x) : ℝ) : ℂ) * I) +
        (((2 * Real.pi * s*x : ℝ) : ℂ) * I) = (((-2 * Real.pi * (t*x) : ℝ) : ℂ) * I) := by
      push_cast
      ring
    change _ = (Complex.exp _ * timeBase (t+s)) * Complex.exp _
    rw [show Complex.exp (((-2 * Real.pi * ((t+s)*x) : ℝ) : ℂ)*I) *
        timeBase (t+s) * Complex.exp (((2 * Real.pi * s*x : ℝ) : ℂ)*I) =
        (Complex.exp (((-2 * Real.pi * ((t+s)*x) : ℝ) : ℂ)*I) *
          Complex.exp (((2 * Real.pi * s*x : ℝ) : ℂ)*I)) * timeBase (t+s) by ring,
        ← Complex.exp_add, hx]
  rw [he, integral_mul_const, integral_add_right_eq_self]

lemma small_shift_in_submodule {z : ℂ} (hz : z.re = 0) (hi : |z.im| < 1/2) :
    graphCurve frequencyBase (SchwartzMap.derivCLM ℝ ℂ frequencyBase) z ∈ supportedPairs := by
  let s := z.im / (2 * Real.pi)
  have hs : |s| < 1/4 := by
    dsimp [s]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr (by linarith [Real.pi_gt_three])
  have hzS : z ∈ rightStrip curveWidth := ⟨hz.ge, by rw [hz]; norm_num [curveWidth]⟩
  have he : ((𝓕 (shiftBase s) : Schwartz) : ℝ → ℂ) = fun x => frequencyBase x * Complex.exp (z * (x : ℂ)) := by
    funext x
    rw [shiftBase_fourier]
    congr 2
    have harg : 2 * Real.pi * s = z.im := by dsimp [s]; field_simp
    rw [harg]
    have hz' : z = (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hz]
    calc
      (((z.im * x : ℝ) : ℂ) * I) = ((z.im : ℂ) * I) * (x : ℂ) := by push_cast; ring
      _ = z * (x : ℂ) := by rw [← hz']
  refine ⟨shiftBase s, fun x =>
    ((SchwartzMap.derivCLM ℝ ℂ frequencyBase) x + z * frequencyBase x) *
      Complex.exp (z * (x : ℂ)), shiftBase_support hs, ?_, ?_⟩
  · rw [he]
    exact frequency_graph _ _ hzS
  · intro x
    rw [he]
    exact schwartz_modulated_deriv _ _ _

lemma all_shifts_in_closure {z : ℂ} (hz : z.re = 0) :
    graphCurve frequencyBase (SchwartzMap.derivCLM ℝ ℂ frequencyBase) z ∈
      supportedPairs.topologicalClosure := by
  let W := supportedPairs.topologicalClosure
  letI : IsClosed (W : Set Pair) := Submodule.isClosed_topologicalClosure _
  let U := graphCurve frequencyBase (SchwartzMap.derivCLM ℝ ℂ frequencyBase)
  change U z ∈ W
  by_contra hn
  have hq : W.mkQL (U z) ≠ 0 :=
    fun he => hn ((Submodule.Quotient.mk_eq_zero W).mp he)
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hq
  let L : Pair →L[ℂ] ℂ := φ.comp W.mkQL
  let H : ℂ → ℂ := fun w => L (U w)
  have hder (w : ℂ) (hw : w ∈ rightStrip curveWidth) :=
    L.hasFDerivAt.comp_hasDerivWithinAt w (graphCurve_hasDeriv frequencyBase
      (SchwartzMap.derivCLM ℝ ℂ frequencyBase) hw)
  have hzero (w : ℂ) (hw : w.re = 0) (hi : |w.im| < 1/2) : H w = 0 := by
    have hmem := supportedPairs.le_topologicalClosure (small_shift_in_submodule hw hi)
    change φ (W.mkQL (U w)) = 0
    have he : W.mkQL (U w) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hmem
    rw [he, map_zero]
  have hZ := boundary_unique (H := H) (r := curveWidth) (b := 1/2)
    (by norm_num [curveWidth]) (by norm_num)
    (H' := fun w => L (curve frequencyBase 1 w,
      curve (SchwartzMap.derivCLM ℝ ℂ frequencyBase) 1 w +
      (1 : ℂ) • curve frequencyBase 0 w + w • curve frequencyBase 1 w)) hder hzero z hz
  exact hφ hZ

end
end OMA.MO417118

namespace OMA.MO417118

noncomputable section

def halfWave (x : ℝ) : ℂ := (1 + Complex.exp (I * (x : ℂ))) / 2

lemma halfWave_zero : halfWave 0 = 1 := by norm_num [halfWave]

lemma halfWave_sq (x : ℝ) : ‖halfWave x‖ ^ 2 = (1 + Real.cos x) / 2 := by
  rw [halfWave, norm_div, div_pow, norm_add_sq_real (1 : ℂ)]
  simp [Complex.norm_exp, Complex.exp_re, Complex.mul_re, Complex.mul_im,
    RCLike.inner_apply, RCLike.inner_apply'] <;> ring

lemma halfWave_le (x : ℝ) : ‖halfWave x‖ ≤ 1 := by
  nlinarith [halfWave_sq x, Real.cos_le_one x, norm_nonneg (halfWave x)]

lemma halfWave_ae_lt : ∀ᵐ x : ℝ, ‖halfWave x‖ < 1 := by
  let S : Set ℝ := Set.range (fun n : ℤ => (n : ℝ) * (2 * Real.pi))
  have hS : volume S = 0 := (Set.countable_range _).measure_zero _
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ S := ae_iff.mpr (by simpa using hS)
  filter_upwards [hae] with x hx
  refine lt_of_le_of_ne (halfWave_le x) fun h => hx ?_
  have hh := halfWave_sq x
  rw [h] at hh
  have hc : Real.cos x = 1 := by linarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff x).mp hc
  exact ⟨n, hn⟩

def filteredFunction (n : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  frequencyBase x * Complex.exp (z * (x : ℂ)) * halfWave x ^ n

def filteredGraph : ℕ → ℂ → Pair
  | 0, z => graphCurve frequencyBase (SchwartzMap.derivCLM ℝ ℂ frequencyBase) z
  | n+1, z => (1 / 2 : ℂ) • (filteredGraph n z + filteredGraph n (z+I))

lemma filtered_mem (n : ℕ) {z : ℂ} (hz : z.re = 0) :
    filteredGraph n z ∈ supportedPairs.topologicalClosure := by
  induction n generalizing z with
  | zero => exact all_shifts_in_closure hz
  | succ n ih =>
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (ih hz) (ih (by simp [hz])))

lemma filtered_step (n : ℕ) (z : ℂ) :
    filteredFunction (n+1) z = fun x =>
      (1 / 2 : ℂ) * (filteredFunction n z x + filteredFunction n (z+I) x) := by
  funext x
  simp only [filteredFunction, halfWave, pow_succ, add_mul, Complex.exp_add]
  ring

lemma filtered_zero (z : ℂ) :
    filteredFunction 0 z = fun x => frequencyBase x * Complex.exp (z * (x : ℂ)) := by
  funext x
  simp [filteredFunction]

lemma filtered_represents (n : ℕ) {z : ℂ} (hz : z.re = 0) :
    ∃ F' : ℝ → ℂ, represents (filteredGraph n z) (filteredFunction n z) F' ∧
      ∀ x, HasDerivAt (filteredFunction n z) (F' x) x := by
  induction n generalizing z with
  | zero =>
    have hS : z ∈ rightStrip curveWidth := ⟨hz.ge, by rw [hz]; norm_num [curveWidth]⟩
    refine ⟨fun x => ((SchwartzMap.derivCLM ℝ ℂ frequencyBase) x + z * frequencyBase x) *
      Complex.exp (z * (x : ℂ)), ?_, ?_⟩
    · rw [filtered_zero]
      exact frequency_graph frequencyBase
        (SchwartzMap.derivCLM ℝ ℂ frequencyBase) hS
    · intro x
      rw [filtered_zero]
      exact schwartz_modulated_deriv frequencyBase z x
  | succ n ih =>
    obtain ⟨Fp, hFp, hdFp⟩ := ih hz
    obtain ⟨Gp, hGp, hdGp⟩ := ih (z := z+I) (by simp [hz])
    refine ⟨fun x => (1 / 2 : ℂ) * (Fp x + Gp x), ?_, ?_⟩
    · rw [filtered_step]
      exact represents_smul (represents_add hFp hGp) (1 / 2 : ℂ)
    · intro x
      rw [filtered_step]
      exact ((hdFp x).add (hdGp x)).const_mul (1 / 2 : ℂ)

lemma filtered_norm_le (n : ℕ) (x : ℝ) :
    ‖filteredFunction n 0 x‖ ≤ ‖frequencyBase x‖ := by
  have h := pow_le_one₀ (norm_nonneg (halfWave x)) (halfWave_le x) (n := n)
  calc
    ‖filteredFunction n 0 x‖ = ‖frequencyBase x‖ * ‖halfWave x‖ ^ n := by
      simp [filteredFunction, norm_mul, norm_pow]
    _ ≤ ‖frequencyBase x‖ * 1 := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := mul_one _

lemma filtered_continuous (n : ℕ) : Continuous (filteredFunction n 0) := by
  have h := frequencyBase.continuous
  unfold filteredFunction halfWave
  fun_prop

lemma filtered_integrable (n : ℕ) : Integrable fun x => ‖filteredFunction n 0 x‖ ^ 2 :=
  (schwartz_integrable_sq frequencyBase).mono'
    ((filtered_continuous n).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      gcongr
      exact filtered_norm_le n x)

lemma filtered_integral_zero :
    Tendsto (fun n : ℕ => ∫ x, ‖filteredFunction n 0 x‖ ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ∫ x, ‖filteredFunction n 0 x‖ ^ 2)
      atTop (𝓝 (∫ _x : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖frequencyBase x‖ ^ 2)
      (fun n => ((filtered_continuous n).norm.pow 2).aestronglyMeasurable)
      (schwartz_integrable_sq frequencyBase) (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      gcongr
      exact filtered_norm_le n x
    · filter_upwards [halfWave_ae_lt] with x hx
      have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx).const_mul (frequencyBase x)
      have hh : Tendsto (fun n : ℕ => filteredFunction n 0 x) atTop (𝓝 0) := by
        simpa [filteredFunction] using h
      simpa using hh.norm.pow 2
  simpa using hlim

lemma impossible_sampling {D : ℝ} (hD : 2 * Real.pi ≤ D)
    (hbound : ∀ (N : ℕ) (a : ℕ → ℂ),
      (∫ t in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2) ≤
      ∑ n ∈ Finset.Icc 1 N, weight D n * ‖a n‖ ^ 2) : False := by
  have hD0 : 0 ≤ D := (by positivity : 0 ≤ 2 * Real.pi).trans hD
  let c := ‖frequencyBase 0‖ ^ 2 / weight D 1
  have hc : 0 < c := by
    have hp := norm_pos_iff.mpr frequencyBase_nonzero
    unfold c weight
    positivity
  have hl (n : ℕ) : c ≤ ∫ x, ‖filteredFunction n 0 x‖ ^ 2 := by
    have hp := nonneg_on_supportedPairs hD hbound _ (filtered_mem n (z := 0) (by simp))
    obtain ⟨F', hr, hd⟩ := filtered_represents n (z := 0) (by simp)
    have hu := defect_upper hD hr hd (filtered_integrable n)
    have h0 : filteredFunction n 0 0 = frequencyBase 0 := by
      simp [filteredFunction, halfWave_zero]
    rw [h0] at hu
    exact sub_nonneg.mp (hp.trans hu)
  exact hc.not_ge (ge_of_tendsto filtered_integral_zero (Eventually.of_forall hl))

end
end OMA.MO417118

open OMA.MO417118

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417118.main) := by
  rintro ⟨c₀, c₂, h⟩
  let D := max (c₀ + c₂) (2 * Real.pi)
  apply impossible_sampling (D := D) (le_max_right _ _)
  intro N a
  apply (h 1 zero_lt_one N a).trans
  apply Finset.sum_le_sum
  intro n _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold weight D
  linarith [le_max_left (c₀ + c₂) (2 * Real.pi)]
