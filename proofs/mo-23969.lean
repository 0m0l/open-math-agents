import OMAStatements.S_mo_23969

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_23969
open scoped NNReal Topology

namespace Diffusion
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

def pool (n k : ℕ) : Set ℕ := {j | j < n ∨ n + k ≤ j}

lemma smaller {n i k : ℕ} (h : i ≤ k) : pool n k ⊆ pool n i := by
  intro j hj
  simp only [pool, mem_ofPred_eq] at *
  omega

abbrev info (Ω : Type) [MeasurableSpace Ω] (n k : ℕ) : MeasurableSpace (Ω × ℕ) where
  MeasurableSet' s := MeasurableSet s ∧ ∀ x : Ω, ∀ i ∈ pool n k, ∀ j ∈ pool n k,
    (x, i) ∈ s → (x, j) ∈ s
  measurableSet_empty := ⟨MeasurableSet.empty, by simp⟩
  measurableSet_compl s hs := ⟨hs.1.compl, fun x i hi j hj h h' => h (hs.2 x j hj i hi h')⟩
  measurableSet_iUnion f hf := by
    refine ⟨MeasurableSet.iUnion (fun i => (hf i).1), ?_⟩
    intro x i hi j hj h
    obtain ⟨a, ha⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨a, (hf a).2 x i hi j hj ha⟩

def flow (Ω : Type) [MeasurableSpace Ω] (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Ω × ℕ)) :=
  ⟨info Ω n, fun _ _ h _ hs =>
    ⟨hs.1, fun x i hi j hj => hs.2 x i (smaller h hi) j (smaller h hj)⟩,
    fun _ _ hs => hs.1⟩

lemma mass (j : ℕ) : auxiliary.real {j} ≠ 0 := by
  apply ne_of_gt
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  unfold auxiliary geometricMeasure
  rw [if_pos (by intro h; have := congrArg Subtype.val h; norm_num at this),
    Measure.sum_apply _ (measurableSet_singleton j)]
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum j)
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton j),
    indicator_of_mem (mem_singleton j), Pi.one_apply, mul_one]
  apply ENNReal.ofReal_pos.mpr
  norm_num

def weight (n k : ℕ) : ℕ → ℝ :=
  (pool n k).indicator (fun _ => (1 : ℝ)) -
    ({n + k} : Set ℕ).indicator (fun _ => auxiliary.real (pool n k) / auxiliary.real {n + k})

lemma weight_int (n k : ℕ) : Integrable (weight n k) auxiliary :=
  ((integrable_const _).indicator (Set.to_countable _).measurableSet).sub
    ((integrable_const _).indicator (measurableSet_singleton _))

lemma weight_mean (n k : ℕ) : ∫ j, weight n k j ∂auxiliary = 0 := by
  simp only [weight, Pi.sub_apply]
  rw [integral_sub ((integrable_const _).indicator (Set.to_countable _).measurableSet)
    ((integrable_const _).indicator (measurableSet_singleton _)),
    integral_indicator (Set.to_countable _).measurableSet,
    integral_indicator (measurableSet_singleton _), setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_div_cancel₀ _ (mass _), sub_self]

lemma weight_out {n k j : ℕ} (h : j ∉ pool n k) : weight n k j = 0 := by
  have hn : j ≠ n + k := by rintro rfl; exact h (Or.inr le_rfl)
  simp [weight, h, hn]

lemma weight_in {n k j : ℕ} (h : j ∈ pool n (k + 1)) : weight n k j = 1 := by
  have hn : j ≠ n + k := by
    simp only [pool, mem_ofPred_eq] at h
    omega
  simp [weight, smaller (Nat.le_succ k) h, hn]

lemma centered {n k : ℕ} {s : Set (Ω × ℕ)} (hs : MeasurableSet[info Ω n k] s)
    {d : Ω → ℝ} (hd : Integrable d P) :
    ∫ z in s, d z.1 * weight n k z.2 ∂P.prod auxiliary = 0 := by
  rw [← integral_indicator hs.1, integral_prod _ ((hd.mul_prod (weight_int n k)).indicator hs.1)]
  refine integral_eq_zero_of_ae ?_
  refine ae_of_all _ fun x => ?_
  have h : n + k ∈ pool n k := Or.inr le_rfl
  by_cases hx : (x, n + k) ∈ s
  · have e : ∀ j : ℕ, s.indicator (fun z => d z.1 * weight n k z.2) (x, j) =
        d x * weight n k j := by
      intro j
      by_cases hj : j ∈ pool n k
      · exact indicator_of_mem (hs.2 x _ h j hj hx) _
      · simp [indicator, weight_out hj]
    simp_rw [e]
    rw [integral_const_mul, weight_mean, mul_zero, Pi.zero_apply]
  · refine integral_eq_zero_of_ae (ae_of_all _ fun j => ?_)
    by_cases hj : j ∈ pool n k
    · exact indicator_of_notMem (fun hj' => hx (hs.2 x j hj _ h hj')) _
    · simp [indicator, weight_out hj]

def grid (n k : ℕ) : ℝ≥0 := k / ((n : ℝ≥0) + 1)

def delta (B : ℝ≥0 → Ω → ℝ) (n k : ℕ) : Ω → ℝ :=
  B (grid n (k + 1)) - B (grid n k)

def proc (B : ℝ≥0 → Ω → ℝ) (n : ℕ) : ℕ → Ω × ℕ → ℝ
  | 0 => fun z => B 1 z.1
  | k + 1 => fun z => proc B n k z + delta B n k z.1 * weight n k z.2

omit [MeasurableSpace Ω] in
lemma good {n j : ℕ} (hj : j < n) (k : ℕ) (x : Ω) :
    proc B n k (x, j) = B 1 x + (B (grid n k) x - B 0 x) := by
  induction k with
  | zero => simp [proc, grid]
  | succ k ih =>
    simp only [proc, ih, weight_in (show j ∈ pool n (k + 1) from Or.inl hj)]
    simp only [delta, Pi.sub_apply]
    ring

lemma adapted (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    StronglyAdapted (flow Ω n) (proc B n) := by
  intro k
  induction k with
  | zero =>
    apply Measurable.stronglyMeasurable
    intro s hs
    exact ⟨((hm 1).comp measurable_fst) hs, fun _ _ _ _ _ h => h⟩
  | succ k ih =>
    rw [proc]
    apply (ih.mono ((flow Ω n).mono (Nat.le_succ k))).add
    apply Measurable.stronglyMeasurable
    intro s hs
    have hd : Measurable (delta B n k) := (hm _).sub (hm _)
    have hw : Measurable (weight n k) := measurable_of_countable _
    refine ⟨((hd.comp measurable_fst).mul (hw.comp measurable_snd)) hs, ?_⟩
    intro x i hi j hj h
    change delta B n k x * weight n k i ∈ s at h
    change delta B n k x * weight n k j ∈ s
    rwa [weight_in hj, ← weight_in hi]

lemma mart (hm : ∀ t, Measurable (B t)) (hb : IsBrownianReal B P) (n : ℕ) :
    Martingale (proc B n) (flow Ω n) (P.prod auxiliary) := by
  have hd (k : ℕ) : Integrable (delta B n k) P :=
    (hb.integrable_eval _).sub (hb.integrable_eval _)
  have hi (k : ℕ) : Integrable (proc B n k) (P.prod auxiliary) := by
    induction k with
    | zero => exact (hb.integrable_eval 1).comp_fst auxiliary
    | succ k ih => exact ih.add ((hd k).mul_prod (weight_int n k))
  refine martingale_nat (adapted hm n) hi fun k => ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq ((flow Ω n).le k) (hi _)
    (fun s _ _ => (hi k).integrableOn) (fun s hs _ => ?_)
    ((adapted hm n k).aestronglyMeasurable)
  rw [proc, integral_add (hi k).integrableOn ((hd k).mul_prod (weight_int n k)).integrableOn,
    centered (n := n) (k := k) hs (hd k), add_zero]

lemma mesh (n : ℕ) (t : ℝ≥0) :
    grid n (stepIndex n t) ≤ t ∧ dist t (grid n (stepIndex n t)) < 1 / ((n : ℝ) + 1) := by
  have hp : (0 : ℝ) < n + 1 := by positivity
  have hl : (grid n (stepIndex n t) : ℝ) ≤ t := by
    simp only [grid, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
    rw [div_le_iff₀ hp, mul_comm]
    exact Nat.floor_le (by positivity)
  refine ⟨hl, ?_⟩
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
  simp only [grid, stepIndex, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
  rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp, mul_comm, add_comm (1 : ℝ)]
  exact Nat.lt_floor_add_one _

omit [IsProbabilityMeasure P] in
lemma paths (hb : IsBrownianReal B P) :
    ∀ᵐ z ∂P.prod auxiliary, ∀ T : ℝ≥0,
      TendstoUniformlyOn (fun n t => proc B n (stepIndex n t) z - proc B n 0 z)
        (fun t => B t z.1) atTop (Iic T) := by
  have ha := Measure.quasiMeasurePreserving_fst (μ := P) (ν := auxiliary)
  filter_upwards [ha.ae hb.cont, ha.ae hb.eval_zero_ae_eq_zero] with z hc hz
  intro T
  have ht' : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
  have hu := ht'.uniformContinuousOn_of_continuous hc.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [eventually_gt_atTop z.2,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn hd
  intro t ht
  have e := good (B := B) hn (stepIndex n t) z.1
  rw [e, proc, hz, sub_zero, add_sub_cancel_left]
  exact h t ht _ (le_trans (mesh n t).1 ht) ((mesh n t).2.trans hd)

omit [IsProbabilityMeasure P] in
lemma dependent {X : Ω → ℝ} (h : HasLaw X (gaussianReal 0 1) P) :
    ¬ IndepFun X X P := by
  have hg : HasGaussianLaw X P := ⟨by rw [h.map_eq]; infer_instance⟩
  intro hi
  have he := hi.covariance_eq_zero hg.memLp_two hg.memLp_two
  rw [covariance_self h.aemeasurable, h.variance_eq, variance_id_gaussianReal] at he
  norm_num at he

lemma endpoint (hm : ∀ t, Measurable (B t)) (hb : IsBrownianReal B P)
    (h : HasLaw (fun z : Ω × ℕ => B 1 z.1) (gaussianReal 0 1) (P.prod auxiliary)) :
    ¬ TendstoInDistribution (fun n => proc B n (n + 1)) atTop (id : ℝ → ℝ)
      (fun _ => P.prod auxiliary) (gaussianReal 0 2) := by
  let X := fun z : Ω × ℕ => 2 * B 1 z.1
  have hX : Measurable X := measurable_const.mul ((hm 1).comp measurable_fst)
  have hc : ∀ᵐ z ∂P.prod auxiliary, Tendsto (fun n => proc B n (n + 1) z) atTop (𝓝 (X z)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb.eval_zero_ae_eq_zero] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop z.2] with n hn
    have hg : grid n (n + 1) = 1 := by
      simp only [grid, Nat.cast_add, Nat.cast_one]
      exact div_self (by positivity)
    rw [good (B := B) hn _ z.1, hg, hz, sub_zero, ← two_mul]
  have hi (n : ℕ) := (mart hm hb n).integrable (n + 1)
  have ht := tendstoInMeasure_of_tendsto_ae (fun n => (hi n).aestronglyMeasurable) hc
  have hd := ht.tendstoInDistribution (fun n => (hi n).aemeasurable)
  intro hlim
  have he := tendstoInDistribution_unique _ hd hlim
  rw [Measure.map_id] at he
  have hx : HasLaw X (gaussianReal 0 2) (P.prod auxiliary) := ⟨hX.aemeasurable, he⟩
  have hv := hx.variance_eq
  unfold X at hv
  rw [variance_const_mul, h.variance_eq, variance_id_gaussianReal, variance_id_gaussianReal] at hv
  norm_num at hv

end
end Diffusion

open Diffusion

theorem OMA.solution : type_of% @OMA.S_mo_23969.main := by
  intro Ω m P hp B hm hb
  have h : HasLaw (fun z : Ω × ℕ => B 1 z.1) (gaussianReal 0 1) (P.prod auxiliary) :=
    (hb.hasLaw_eval 1).comp (measurePreserving_fst (μ := P) (ν := auxiliary)).hasLaw
  exact ⟨flow Ω, proc B, mart hm hb, fun _ _ => rfl, paths hb, dependent h, endpoint hm hb h⟩
