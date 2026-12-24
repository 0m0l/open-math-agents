import OMAStatements.S_mo_23969

namespace OMA.P_mo_23969

open OMA.S_mo_23969
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

local instance : MeasurableSpace (Option ℕ) := ⊤

local instance : MeasurableSingletonClass (Option ℕ) := ⟨fun _ => trivial⟩

private def alive (n k : ℕ) : Set ℕ := {r | r < n ∨ n + k ≤ r}

private def report (n k r : ℕ) : Option ℕ :=
  if n ≤ r ∧ r < n + k then some r else none

private lemma report_alive (n k r : ℕ) (h : r ∈ alive n k) : report n k r = none := by
  have h' : r < n ∨ n + k ≤ r := h
  simp [report, show ¬ (n ≤ r ∧ r < n + k) by omega]

private lemma report_cut (n i j r : ℕ) (h : i ≤ j) :
    (report n j r).bind (report n i) = report n i r := by
  unfold report
  split_ifs <;> simp_all <;> omega

private noncomputable def coeff (n k : ℕ) : ℝ :=
  auxiliary.real (alive n (k + 1)) / auxiliary.real {n + k}

private lemma atom_pos (j : ℕ) : 0 < auxiliary.real {j} := by
  unfold auxiliary
  apply geometricMeasure_real_singleton_pos <;>
    intro h <;> have := congrArg Subtype.val h <;> norm_num at this

private noncomputable def weight (n k r : ℕ) : ℝ :=
  (alive n (k + 1)).indicator (fun _ => 1) r -
    ({n + k} : Set ℕ).indicator (fun _ => coeff n k) r

private lemma weight_live (n k r : ℕ) (h : r ∈ alive n (k + 1)) :
    weight n k r = 1 := by
  have h' : r < n ∨ n + (k + 1) ≤ r := h
  have hn : r ≠ n + k := by omega
  simp [weight, h, hn]

private lemma weight_dead (n k r : ℕ) (h : r ∉ alive n k) : weight n k r = 0 := by
  have h' : ¬ (r < n ∨ n + k ≤ r) := h
  have hn : r ≠ n + k := by omega
  have ha : r ∉ alive n (k + 1) := by
    change ¬ (r < n ∨ n + (k + 1) ≤ r)
    omega
  simp [weight, ha, hn]

private lemma weight_hit (n k : ℕ) : weight n k (n + k) = -coeff n k := by
  have ha : n + k ∉ alive n (k + 1) := by
    change ¬ (n + k < n ∨ n + (k + 1) ≤ n + k)
    omega
  simp [weight, ha]

private lemma weight_integrable (n k : ℕ) : Integrable (weight n k) auxiliary :=
  ((integrable_const (1 : ℝ)).indicator (MeasurableSet.of_discrete)).sub
    ((integrable_const (coeff n k)).indicator (MeasurableSet.of_discrete))

private lemma weight_integral (n k : ℕ) : ∫ r, weight n k r ∂auxiliary = 0 := by
  have hs : MeasurableSet (alive n (k + 1)) := MeasurableSet.of_discrete
  have ht : MeasurableSet ({n + k} : Set ℕ) := MeasurableSet.of_discrete
  unfold weight
  rw [integral_sub ((integrable_const _).indicator hs) ((integrable_const _).indicator ht),
    integral_indicator hs, integral_indicator ht]
  simp only [setIntegral_const, smul_eq_mul, mul_one, coeff]
  field_simp [(atom_pos (n + k)).ne'] <;> simp

variable {Ω : Type} [MeasurableSpace Ω]

private def observation (n k : ℕ) (ω : Ω × ℕ) : Ω × Option ℕ :=
  (ω.1, report n k ω.2)

private lemma measurable_observation (n k : ℕ) :
    Measurable (observation n k : Ω × ℕ → Ω × Option ℕ) :=
  measurable_fst.prodMk ((measurable_of_countable (report n k)).comp measurable_snd)

private def filtration (n : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Ω × ℕ)) where
  seq k := MeasurableSpace.comap (observation n k) inferInstance
  mono' i j hij := by
    let cut : Ω × Option ℕ → Ω × Option ℕ :=
      fun z => (z.1, z.2.bind (report n i))
    have hm : Measurable cut :=
      measurable_fst.prodMk
        ((measurable_of_countable (fun o : Option ℕ => o.bind (report n i))).comp measurable_snd)
    have he : cut ∘ (observation n j : Ω × ℕ → Ω × Option ℕ) = observation n i := by
      funext ω
      exact Prod.ext rfl (report_cut n i j ω.2 hij)
    exact MeasurableSpace.comap_le_comap_of_eq_comp cut hm he.symm
  le' k := (measurable_observation n k).comap_le

private lemma obs_adapted (n k : ℕ) :
    Measurable[filtration (Ω := Ω) n k] (observation n k) :=
  comap_measurable _

private lemma weight_factor (n k r : ℕ) :
    (match report n (k + 1) r with
     | none => 1
     | some q => if q = n + k then -coeff n k else 0) = weight n k r := by
  by_cases hr : r = n + k
  · subst r
    have hi : n ≤ n + k ∧ n + k < n + (k + 1) := by omega
    simp [report, hi, weight_hit]
  by_cases hs : r ∈ alive n (k + 1)
  · rw [report_alive _ _ _ hs, weight_live _ _ _ hs]
  have h' : ¬ (r < n ∨ n + (k + 1) ≤ r) := hs
  have hi : n ≤ r ∧ r < n + (k + 1) := by omega
  have hj : r ∉ alive n k := by
    change ¬ (r < n ∨ n + k ≤ r)
    omega
  simp [report, hi, hr, weight_dead _ _ _ hj]

private noncomputable def grid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / ((n : ℝ≥0) + 1)

private noncomputable def increment (B : ℝ≥0 → Ω → ℝ) (n k : ℕ) (ω : Ω × ℕ) : ℝ :=
  (B (grid n (k + 1)) ω.1 - B (grid n k) ω.1) * weight n k ω.2

private noncomputable def process (B : ℝ≥0 → Ω → ℝ) (n : ℕ) : ℕ → Ω × ℕ → ℝ
  | 0 => fun ω => B 1 ω.1
  | k + 1 => fun ω => process B n k ω + increment B n k ω

private lemma measurable_process (B : ℝ≥0 → Ω → ℝ) (hB : ∀ t, Measurable (B t))
    (n k : ℕ) : Measurable[filtration (Ω := Ω) n k] (process B n k) := by
  induction k with
  | zero =>
    exact (hB 1).comp
      ((measurable_fst : Measurable (Prod.fst : Ω × Option ℕ → Ω)).comp
        (obs_adapted (Ω := Ω) n 0))
  | succ k ih =>
    refine (ih.mono ((filtration (Ω := Ω) n).mono (Nat.le_succ k)) le_rfl).add ?_
    have hm : Measurable fun q : Option ℕ =>
        match q with
        | none => (1 : ℝ)
        | some r => if r = n + k then -coeff n k else 0 :=
      measurable_of_countable _
    have ho := obs_adapted (Ω := Ω) n (k + 1)
    have hw := hm.comp (measurable_snd.comp ho)
    simp only [Function.comp_def, observation, weight_factor] at hw
    exact (((hB _).sub (hB _)).comp (measurable_fst.comp ho)).mul hw

private lemma increment_integrable {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (n k : ℕ) :
    Integrable (increment B n k) (P.prod auxiliary) :=
  ((hB.integrable_eval _).sub (hB.integrable_eval _)).mul_prod (weight_integrable n k)

private lemma process_integrable {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (n k : ℕ) :
    Integrable (process B n k) (P.prod auxiliary) := by
  induction k with
  | zero => exact (hB.integrable_eval 1).comp_fst (ν := auxiliary)
  | succ k ih => exact ih.add (increment_integrable hB n k)

private lemma setIntegral_increment {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (n k : ℕ) {s : Set (Ω × ℕ)}
    (hs : MeasurableSet[filtration n k] s) :
    ∫ ω in s, increment B n k ω ∂P.prod auxiliary = 0 := by
  have hs' : MeasurableSet s := (filtration n).le k s hs
  obtain ⟨a, _, ha⟩ := MeasurableSpace.measurableSet_comap.mp hs
  rw [← integral_indicator hs',
    integral_prod _ ((increment_integrable hB n k).indicator hs')]
  have he (x : Ω) (r : ℕ) :
      s.indicator (increment B n k) (x, r) =
        s.indicator (fun _ => B (grid n (k + 1)) x - B (grid n k) x) (x, n + k) *
          weight n k r := by
    by_cases hr : r ∈ alive n k
    · have hk : n + k ∈ alive n k := Or.inr le_rfl
      have hm : (x, r) ∈ s ↔ (x, n + k) ∈ s := by
        rw [← ha]
        simp [observation, report_alive _ _ _ hr, report_alive _ _ _ hk]
      by_cases hx : (x, n + k) ∈ s
      · simp [indicator_of_mem, hx, hm.mpr hx, increment]
      · simp [indicator_of_notMem, hx, show (x, r) ∉ s from fun h => hx (hm.mp h)]
    · by_cases hx : (x, r) ∈ s <;> simp [hx, increment, weight_dead _ _ _ hr]
  simp_rw [he, integral_const_mul, weight_integral, mul_zero, integral_zero]

private lemma process_martingale {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (B t)) (hB : IsBrownianReal B P) (n : ℕ) :
    Martingale (process B n) (filtration n) (P.prod auxiliary) := by
  refine martingale_of_setIntegral_eq_succ
    (fun k => (measurable_process B hm n k).stronglyMeasurable)
    (process_integrable hB n) ?_
  intro k s hs
  change _ = ∫ ω in s, process B n k ω + increment B n k ω ∂P.prod auxiliary
  rw [integral_add (process_integrable hB n k).integrableOn
    (increment_integrable hB n k).integrableOn, setIntegral_increment hB n k hs, add_zero]

private lemma process_live (B : ℝ≥0 → Ω → ℝ) (n k : ℕ) (ω : Ω × ℕ) (h : ω.2 < n) :
    process B n k ω = B 1 ω.1 + B (grid n k) ω.1 - B 0 ω.1 := by
  induction k with
  | zero => simp [process, grid]
  | succ k ih =>
    have h1 : ω.2 ∈ alive n (k + 1) := Or.inl h
    simp only [process, increment, weight_live _ _ _ h1, mul_one, ih]
    ring

private lemma grid_bounds (n : ℕ) (t : ℝ≥0) :
    (grid n (stepIndex n t) : ℝ) ≤ (t : ℝ) ∧
      (t : ℝ) - (grid n (stepIndex n t) : ℝ) < 1 / ((n : ℝ) + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hz : 0 ≤ ((n : ℝ) + 1) * (t : ℝ) := by positivity
  have hlo := Nat.floor_le hz
  have hhi := Nat.lt_floor_add_one (((n : ℝ) + 1) * (t : ℝ))
  change ((stepIndex n t : ℕ) : ℝ) ≤ _ at hlo
  change _ < ((stepIndex n t : ℕ) : ℝ) + 1 at hhi
  simp only [grid, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  constructor
  · apply (div_le_iff₀ hn).2
    simpa [mul_comm] using hlo
  · apply (lt_div_iff₀ hn).2
    rw [sub_mul, div_mul_cancel₀ _ hn.ne']
    linarith [mul_comm ((n : ℝ) + 1) (t : ℝ)]

private lemma convergence_path (B : ℝ≥0 → Ω → ℝ) (ω : Ω × ℕ)
    (hc : Continuous (fun t => B t ω.1)) (h0 : B 0 ω.1 = 0) (T : ℝ≥0) :
    TendstoUniformlyOn
      (fun n t => process B n (stepIndex n t) ω - process B n 0 ω)
      (fun t => B t ω.1) atTop (Iic T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hcompact : IsCompact (Iic T) := by
    convert (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)) using 1
    ext t
    simp
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop (max (ω.2 + 1) m)] with n hn t ht
  have hnr : ω.2 < n := by omega
  have hnm : m ≤ n := by omega
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hsmall : 1 / ((n : ℝ) + 1) < δ := by
    apply (div_lt_iff₀ hden).2
    have hlt : 1 / δ < (n : ℝ) + 1 :=
      hm.trans (by exact_mod_cast Nat.lt_succ_of_le hnm)
    have := (div_lt_iff₀ hδ).1 hlt
    linarith [mul_comm ((n : ℝ) + 1) δ]
  obtain ⟨hlo, hhi⟩ := grid_bounds n t
  have hg : grid n (stepIndex n t) ∈ Iic T :=
    (show grid n (stepIndex n t) ≤ t from hlo).trans ht
  have hdist : dist (B (grid n (stepIndex n t)) ω.1) (B t ω.1) < ε := by
    apply hd _ hg _ ht
    change |(grid n (stepIndex n t) : ℝ) - (t : ℝ)| < δ
    rw [abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub]
    exact hhi.trans hsmall
  simpa [process_live B n _ ω hnr, h0, process] using (show dist (B t ω.1) (B (grid n (stepIndex n t)) ω.1) < ε by
    rwa [dist_comm])

end OMA.P_mo_23969

open OMA.P_mo_23969 OMA.S_mo_23969
open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_23969.main := by
  intro Ω m P p B hm hB
  have hfst : MeasurePreserving (Prod.fst : Ω × ℕ → Ω) (P.prod auxiliary) P :=
    measurePreserving_fst
  have hLaw : HasLaw (fun ω : Ω × ℕ => B 1 ω.1) (gaussianReal 0 1)
      (P.prod auxiliary) := (hB.hasLaw_eval 1).comp hfst.hasLaw
  have h0 := hfst.quasiMeasurePreserving.ae hB.eval_zero_ae_eq_zero
  refine ⟨filtration, process B, process_martingale hm hB, fun _ _ => rfl, ?_, ?_, ?_⟩
  · have hc := hfst.quasiMeasurePreserving.ae hB.cont
    filter_upwards [hc, h0] with ω hω hz
    exact convergence_path B ω hω hz
  · intro h
    have hLp := hLaw.hasGaussianLaw.memLp_two
    have hz := h.covariance_eq_zero hLp hLp
    rw [covariance_self hLp.aemeasurable, hLaw.variance_eq, variance_id_gaussianReal] at hz
    norm_num at hz
  · intro h
    have hlim : TendstoInDistribution (fun n => process B n (n + 1)) Filter.atTop
        (fun ω : Ω × ℕ => 2 * B 1 ω.1) (fun _ => P.prod auxiliary) (P.prod auxiliary) := by
      refine tendstoInDistribution_of_ae_tendsto
        (fun n => (process_integrable hB n (n + 1)).aemeasurable)
        (hLaw.aemeasurable.const_mul 2) ?_
      filter_upwards [h0] with ω hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (ω.2 + 1)] with n hn
      have hgrid : grid n (n + 1) = 1 := by
        simp only [grid, Nat.cast_add, Nat.cast_one]
        exact div_self (by positivity)
      rw [process_live B n (n + 1) ω (by omega), hgrid, hz]
      ring
    have heq := tendstoInDistribution_unique _ hlim h
    rw [Measure.map_id] at heq
    have hsum : HasLaw (fun ω : Ω × ℕ => 2 * B 1 ω.1) (gaussianReal 0 2)
        (P.prod auxiliary) := ⟨hlim.aemeasurable_limit, heq⟩
    have hv := hsum.variance_eq
    rw [variance_const_mul, hLaw.variance_eq, variance_id_gaussianReal,
      variance_id_gaussianReal] at hv
    norm_num at hv
