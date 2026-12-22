import OMAStatements.S_mo_418304
namespace MO418304
open OMA.S_mo_418304 MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal BigOperators
noncomputable def hK (d : ℕ) (x : Space d) (t : ℝ) : ℝ :=
  if 0 < t then (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t)) else 0
noncomputable def hKE (d : ℕ) (x : Space d) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (hK d x t)
lemma hK_nn (d : ℕ) (x : Space d) (t : ℝ) : 0 ≤ hK d x t := by
  unfold hK
  split_ifs with ht
  · positivity
  · exact le_refl 0
lemma hK_le0 (d : ℕ) (x : Space d) {t : ℝ} (ht : t ≤ 0) :
    hK d x t = 0 := by
  unfold hK
  rw [if_neg (not_lt.mpr ht)]
lemma heatKernelE_of_le_zero (d : ℕ) (x : Space d) {t : ℝ} (ht : t ≤ 0) :
    hKE d x t = 0 := by
  simp [hKE, hK_le0 d x ht]
lemma mhK (d : ℕ) :
    Measurable (fun z : Space d × ℝ => hK d z.1 z.2) := by
  unfold hK
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  have h1 : Measurable (fun z : Space d × ℝ => (4 * Real.pi * z.2) ^ (-(d : ℝ) / 2)) :=
    (measurable_const.mul measurable_snd).pow_const _
  have h2 : Measurable (fun z : Space d × ℝ => Real.exp (-‖z.1‖ ^ 2 / (4 * z.2))) :=
    Real.measurable_exp.comp
      (((continuous_norm.measurable.comp measurable_fst).pow_const 2).neg.div
        (measurable_const.mul measurable_snd))
  exact h1.mul h2
lemma measurable_heatKernelE (d : ℕ) :
    Measurable (fun z : Space d × ℝ => hKE d z.1 z.2) :=
  ENNReal.measurable_ofReal.comp (mhK d)
lemma mhK_s (d : ℕ) (t : ℝ) :
    Measurable (fun x : Space d => hK d x t) :=
  (mhK d).comp (measurable_id.prodMk measurable_const)
lemma measurable_heatKernelE_space (d : ℕ) (t : ℝ) :
    Measurable (fun x : Space d => hKE d x t) :=
  ENNReal.measurable_ofReal.comp (mhK_s d t)
lemma euclidean_norm_sq {d : ℕ} (x : Space d) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs]
lemma integral_exp_neg_mul_norm_sq (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ x : Space d, Real.exp (-a * ‖x‖ ^ 2) = (Real.pi / a) ^ ((d : ℝ) / 2) := by
  have hmp : MeasurePreserving (WithLp.ofLp : Space d → (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hme : MeasurableEmbedding (WithLp.ofLp : Space d → (Fin d → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  have hrew : (fun x : Space d => Real.exp (-a * ‖x‖ ^ 2)) =
      fun x : Space d => (fun y : Fin d → ℝ => ∏ i : Fin d, Real.exp (-a * (y i) ^ 2)) x.ofLp := by
    funext x
    simp only [euclidean_norm_sq, Finset.mul_sum, Real.exp_sum]
  rw [hrew, hmp.integral_comp hme (fun y : Fin d → ℝ => ∏ i : Fin d, Real.exp (-a * (y i) ^ 2))]
  change ∫ y : Fin d → ℝ, (∏ i : Fin d, Real.exp (-a * (y i) ^ 2)) ∂(Measure.pi fun _ => volume) = _
  rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin d) (y : ℝ) => Real.exp (-a * y ^ 2))]
  simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; ring
lemma ihKp (d : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ∫ x : Space d, (hK d x t) ^ s =
      s ^ (-(d : ℝ) / 2) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2 * (s - 1)) := by
  have h4pt : 0 < 4 * Real.pi * t := by positivity
  have hrew : (fun x : Space d => (hK d x t) ^ s) =
      fun x : Space d =>
        (4 * Real.pi * t) ^ ((-(d : ℝ) / 2) * s) * Real.exp (-(s / (4 * t)) * ‖x‖ ^ 2) := by
    funext x
    simp only [hK, ht, ↓reduceIte]
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.rpow_mul h4pt.le,
      ← Real.exp_mul]
    congr 2; ring
  rw [hrew, integral_const_mul, integral_exp_neg_mul_norm_sq d (by positivity)]
  have hdiv : Real.pi / (s / (4 * t)) = (4 * Real.pi * t) * s⁻¹ := by field_simp
  rw [hdiv, Real.mul_rpow h4pt.le (by positivity), Real.inv_rpow hs.le,
    ← Real.rpow_neg hs.le]
  calc (4 * Real.pi * t) ^ (-(d : ℝ) / 2 * s) *
        ((4 * Real.pi * t) ^ ((d : ℝ) / 2) * s ^ (-((d : ℝ) / 2)))
      = s ^ (-(d : ℝ) / 2) *
          ((4 * Real.pi * t) ^ (-(d : ℝ) / 2 * s) * (4 * Real.pi * t) ^ ((d : ℝ) / 2)) := by
        ring_nf
    _ = s ^ (-(d : ℝ) / 2) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2 * (s - 1)) := by
        rw [← Real.rpow_add h4pt]
        congr 2; ring
lemma intHKp (d : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Integrable (fun x : Space d => (hK d x t) ^ s) := by
  have h4pt : 0 < 4 * Real.pi * t := by positivity
  have hmp : MeasurePreserving (WithLp.ofLp : Space d → (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hme : MeasurableEmbedding (WithLp.ofLp : Space d → (Fin d → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  have hrew : (fun x : Space d => (hK d x t) ^ s) =
      fun x : Space d =>
        (4 * Real.pi * t) ^ ((-(d : ℝ) / 2) * s) * Real.exp (-(s / (4 * t)) * ‖x‖ ^ 2) := by
    funext x
    simp only [hK, ht, ↓reduceIte]
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.rpow_mul h4pt.le,
      ← Real.exp_mul]
    congr 2; ring
  rw [hrew]
  refine Integrable.const_mul ?_ _
  have hcomp : (fun x : Space d => Real.exp (-(s / (4 * t)) * ‖x‖ ^ 2)) =
      (fun y : Fin d → ℝ => ∏ i : Fin d, Real.exp (-(s / (4 * t)) * (y i) ^ 2)) ∘ WithLp.ofLp := by
    funext x
    simp only [Function.comp_apply, euclidean_norm_sq, Finset.mul_sum, Real.exp_sum]
  rw [hcomp, hmp.integrable_comp_emb hme]
  exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq (by positivity))
lemma lhKEp (d : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ∫⁻ x : Space d, (hKE d x t) ^ s =
      ENNReal.ofReal (s ^ (-(d : ℝ) / 2) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2 * (s - 1))) := by
  have hrew : (fun x : Space d => (hKE d x t) ^ s) =
      fun x : Space d => ENNReal.ofReal ((hK d x t) ^ s) := by
    funext x
    exact ENNReal.ofReal_rpow_of_nonneg (hK_nn d x t) hs.le
  rw [hrew, ← ofReal_integral_eq_lintegral_ofReal (intHKp d ht hs)
    (ae_of_all _ fun x => Real.rpow_nonneg (hK_nn d x t) s),
    ihKp d ht hs]
lemma ihK1 (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ x : Space d, hK d x t = 1 := by
  simpa using ihKp d ht zero_lt_one
lemma lhKE1 (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x : Space d, hKE d x t = 1 := by
  simpa using lhKEp d ht zero_lt_one
lemma hKE_le (d : ℕ) (x : Space d) {t : ℝ} (ht : 0 < t) :
    hKE d x t ≤ ENNReal.ofReal ((4 * Real.pi * t) ^ (-(d : ℝ) / 2)) := by
  apply ENNReal.ofReal_le_ofReal
  simp only [hK, ht, ↓reduceIte]
  have hexp : Real.exp (-‖x‖ ^ 2 / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  calc (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))
      ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := mul_one _
lemma lintegral_rpow_Ioo {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ t : ℝ in Ioo 0 a, ENNReal.ofReal (t ^ (c - 1)) = ENNReal.ofReal (a ^ c / c) := by
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (c - 1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hintOn : IntegrableOn (fun t : ℝ => t ^ (c - 1)) (Ioc 0 a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp hint
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hintOn
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => Real.rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl (by linarith))]
  have h0 : (0 : ℝ) ^ (c - 1 + 1) = 0 := by
    rw [sub_add_cancel]; exact Real.zero_rpow hc.ne'
  rw [h0, sub_zero, sub_add_cancel]
lemma lintegral_rpow_Ioi {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ t : ℝ in Ioi a, ENNReal.ofReal (t ^ (-c - 1)) = ENNReal.ofReal (a ^ (-c) / c) := by
  have hintOn : IntegrableOn (fun t : ℝ => t ^ (-c - 1)) (Ioi a) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha
  rw [← ofReal_integral_eq_lintegral_ofReal hintOn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        Real.rpow_nonneg (lt_trans ha ht).le _),
    integral_Ioi_rpow_of_lt (by linarith) ha]
  congr 1
  have h1 : -c - 1 + 1 = -c := by ring
  rw [h1]
  field_simp
lemma lintegral_rpow_Ici {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ t : ℝ in Ici a, ENNReal.ofReal (t ^ (-c - 1)) = ENNReal.ofReal (a ^ (-c) / c) := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici, lintegral_rpow_Ioi ha hc]
lemma ennreal_rpow_eq_lintegral_Ioi (y : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    y ^ p = ∫⁻ t : ℝ in Ioi 0,
      indicator {t : ℝ | ENNReal.ofReal t < y} (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t := by
  by_cases hy0 : y = 0
  · subst hy0
    rw [ENNReal.zero_rpow_of_pos hp]
    symm
    refine (lintegral_eq_zero_iff' ?_).mpr (ae_of_all _ fun t => ?_)
    · exact ((ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_id.pow_const _))).indicator
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const)).aemeasurable
    · simp [indicator]
  by_cases hyT : y = ⊤
  · subst hyT
    rw [ENNReal.top_rpow_of_pos hp]
    symm
    have hind : ∀ t : ℝ, indicator {t : ℝ | ENNReal.ofReal t < ⊤}
        (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t = ENNReal.ofReal (p * t ^ (p - 1)) := by
      intro t
      have ht : t ∈ {t : ℝ | ENNReal.ofReal t < ⊤} := ENNReal.ofReal_lt_top
      exact indicator_of_mem ht _
    simp_rw [hind]
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨M, hMpos, hMc⟩ : ∃ M : ℝ, 0 < M ∧ c < ENNReal.ofReal (M ^ p) := by
      let r := c.toReal + 1
      have hrpos : 0 < r := by positivity
      refine ⟨r ^ (1 / p), Real.rpow_pos_of_pos hrpos _, ?_⟩
      rw [← Real.rpow_mul hrpos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
      have hc_ne : c ≠ ⊤ := ne_top_of_lt hc
      rw [← ENNReal.ofReal_toReal hc_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr (by linarith)
    refine lt_of_lt_of_le hMc ?_
    have hsub : Ioo 0 M ⊆ Ioi 0 := fun _ ht => ht.1
    calc ENNReal.ofReal (M ^ p)
        = ENNReal.ofReal p * ENNReal.ofReal (M ^ p / p) := by
          rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']
      _ = ENNReal.ofReal p * ∫⁻ t in Ioo 0 M, ENNReal.ofReal (t ^ (p - 1)) := by
          rw [lintegral_rpow_Ioo hMpos hp]
      _ = ∫⁻ t in Ioo 0 M, ENNReal.ofReal (p * t ^ (p - 1)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
          rw [ENNReal.ofReal_mul hp.le]
      _ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (p * t ^ (p - 1)) :=
          lintegral_mono_set hsub
  · have hr_pos : 0 < y.toReal := ENNReal.toReal_pos hy0 hyT
    have hy_eq : y = ENNReal.ofReal y.toReal := (ENNReal.ofReal_toReal hyT).symm
    have hset : Ioi 0 ∩ {t : ℝ | ENNReal.ofReal t < y} = Ioo 0 y.toReal := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo]
      constructor
      · rintro ⟨ht0, hlt⟩
        rw [hy_eq] at hlt
        exact ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hlt⟩
      · rintro ⟨ht0, hlt⟩
        rw [hy_eq]
        exact ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hlt⟩
    rw [lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      Measure.restrict_restrict (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      Set.inter_comm, hset]
    calc y ^ p = ENNReal.ofReal (y.toReal ^ p) := by
          conv_lhs => rw [hy_eq]
          exact ENNReal.ofReal_rpow_of_pos hr_pos
      _ = ENNReal.ofReal p * ENNReal.ofReal (y.toReal ^ p / p) := by
          rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']
      _ = ENNReal.ofReal p * ∫⁻ t in Ioo 0 y.toReal, ENNReal.ofReal (t ^ (p - 1)) := by
          rw [lintegral_rpow_Ioo hr_pos hp]
      _ = ∫⁻ t in Ioo 0 y.toReal, ENNReal.ofReal (p * t ^ (p - 1)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
          rw [ENNReal.ofReal_mul hp.le]
lemma lintegral_rpow_layerCake {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {g : α → ℝ≥0∞} (hg : Measurable g) {p : ℝ} (hp : 0 < p) :
    ∫⁻ a, (g a) ^ p ∂μ =
      ∫⁻ t : ℝ in Ioi 0, μ {a | ENNReal.ofReal t < g a} * ENNReal.ofReal (p * t ^ (p - 1)) := by
  have hpoint : ∀ a, (g a) ^ p =
      ∫⁻ t : ℝ in Ioi 0,
        indicator {z : α × ℝ | ENNReal.ofReal z.2 < g z.1}
          (fun z => ENNReal.ofReal (p * z.2 ^ (p - 1))) (a, t) := by
    intro a
    rw [ennreal_rpow_eq_lintegral_Ioi (g a) hp]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    by_cases h : ENNReal.ofReal t < g a <;> simp [indicator, h]
  rw [lintegral_congr hpoint]
  have hm : Measurable (fun z : α × ℝ =>
      indicator {z : α × ℝ | ENNReal.ofReal z.2 < g z.1}
        (fun z => ENNReal.ofReal (p * z.2 ^ (p - 1))) z) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_snd.pow_const _))).indicator
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hg.comp measurable_fst))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hset_eq : (fun a => indicator {z : α × ℝ | ENNReal.ofReal z.2 < g z.1}
      (fun z => ENNReal.ofReal (p * z.2 ^ (p - 1))) (a, t)) =
      indicator {a | ENNReal.ofReal t < g a} (fun _ => ENNReal.ofReal (p * t ^ (p - 1))) := by
    funext a
    by_cases h : ENNReal.ofReal t < g a <;> simp [indicator, h]
  rw [hset_eq, lintegral_indicator (measurableSet_lt measurable_const hg),
    setLIntegral_const, mul_comm]
lemma lintegral_conv_young {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd G] [MeasurableNeg G] [MeasurableSub₂ G] (μ : Measure G) [SFinite μ]
    [μ.IsAddRightInvariant] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {K f : G → ℝ≥0∞} (hK : Measurable K) (hf : Measurable f)
    {p q s : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s) (hrel : 1 / p + 1 = 1 / q + 1 / s) :
    (∫⁻ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ x, K x ^ s ∂μ) ^ (1 / s) * (∫⁻ y, f y ^ q ∂μ) ^ (1 / q) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < s := by linarith
  by_cases hs1 : s = 1
  · subst hs1
    have hpq : p = q := by
      have h1 : 1 / p = 1 / q := by linarith
      exact inv_inj.mp (by simpa [one_div] using h1)
    subst hpq
    by_cases hp1 : p = 1
    · subst hp1
      simp only [ENNReal.rpow_one, one_div_one]
      have hm : Measurable (fun z : G × G => K (z.1 - z.2) * f z.2) :=
        (hK.comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd)
      rw [lintegral_lintegral_swap hm.aemeasurable]
      have hinner : ∀ y : G, ∫⁻ x, K (x - y) * f y ∂μ = (∫⁻ x, K x ∂μ) * f y := fun y => by
        have hmk : Measurable (fun x => K (x - y)) := hK.comp (measurable_id.sub measurable_const)
        rw [lintegral_mul_const _ hmk, lintegral_sub_right_eq_self]
      simp_rw [hinner]
      rw [lintegral_const_mul _ hf]
    · have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      let p' := p / (p - 1)
      have hconj : p.HolderConjugate p' := by
        rw [Real.holderConjugate_iff]
        refine ⟨hp_gt, ?_⟩
        dsimp only [p']
        have hpm1 : p - 1 ≠ 0 := by linarith
        field_simp [hp0.ne', hpm1]; ring
      have hconj_sum : 1 / p + 1 / p' = 1 := by
        simpa [one_div] using hconj.inv_add_inv_eq_one
      have hpt : ∀ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ p ≤
          (∫⁻ y, K (x - y) * f y ^ p ∂μ) * (∫⁻ y, K y ∂μ) ^ (p - 1) := by
        intro x
        have hsplit : (fun y => K (x - y) * f y) =
            (fun y => K (x - y) ^ (1 / p) * f y) * (fun y => K (x - y) ^ (1 / p')) := by
          funext y
          simp only [Pi.mul_apply]
          have hp'_pos : 0 < p' := hconj.symm.pos
          calc K (x - y) * f y = K (x - y) ^ (1 : ℝ) * f y := by rw [ENNReal.rpow_one]
            _ = K (x - y) ^ (1 / p + 1 / p') * f y := by rw [hconj_sum]
            _ = K (x - y) ^ (1 / p) * K (x - y) ^ (1 / p') * f y := by
                rw [ENNReal.rpow_add_of_nonneg (1 / p) (1 / p') (by positivity) (by positivity)]
            _ = K (x - y) ^ (1 / p) * f y * K (x - y) ^ (1 / p') := by ring
        rw [hsplit]
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
          (f := fun y => K (x - y) ^ (1 / p) * f y) (g := fun y => K (x - y) ^ (1 / p'))
          (((hK.comp (measurable_const.sub measurable_id)).pow_const _).mul hf).aemeasurable
          ((hK.comp (measurable_const.sub measurable_id)).pow_const _).aemeasurable
        have h1 : (fun y => (K (x - y) ^ (1 / p) * f y) ^ p) = fun y => K (x - y) * f y ^ p := by
          funext y
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
            ENNReal.rpow_one]
        have h2 : (fun y => (K (x - y) ^ (1 / p')) ^ p') = fun y => K (x - y) := by
          funext y
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hconj.symm.pos.ne', ENNReal.rpow_one]
        rw [h1, h2, lintegral_sub_left_eq_self] at hhold
        have hpow := ENNReal.rpow_le_rpow hhold hp0.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
        have hexp : 1 / p' * p = p - 1 := by
          dsimp only [p']
          have hpm1 : p - 1 ≠ 0 := by linarith
          field_simp [hp0.ne', hpm1]
        rwa [hexp] at hpow
      have hint_le : ∫⁻ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ p ∂μ ≤
          (∫⁻ x, K x ∂μ) ^ p * (∫⁻ y, f y ^ p ∂μ) := by
        calc ∫⁻ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ p ∂μ
            ≤ ∫⁻ x, ((∫⁻ y, K (x - y) * f y ^ p ∂μ) * (∫⁻ y, K y ∂μ) ^ (p - 1)) ∂μ :=
              lintegral_mono hpt
          _ = (∫⁻ x, ∫⁻ y, K (x - y) * f y ^ p ∂μ ∂μ) * (∫⁻ y, K y ∂μ) ^ (p - 1) :=
              lintegral_mul_const _ (Measurable.lintegral_prod_right'
                ((hK.comp (measurable_fst.sub measurable_snd)).mul ((hf.comp measurable_snd).pow_const _)))
          _ = (∫⁻ y, ∫⁻ x, K (x - y) * f y ^ p ∂μ ∂μ) * (∫⁻ y, K y ∂μ) ^ (p - 1) := by
              rw [lintegral_lintegral_swap ((hK.comp (measurable_fst.sub measurable_snd)).mul
                ((hf.comp measurable_snd).pow_const _)).aemeasurable]
          _ = (∫⁻ y, (∫⁻ x, K x ∂μ) * f y ^ p ∂μ) * (∫⁻ y, K y ∂μ) ^ (p - 1) := by
              congr 1; refine lintegral_congr fun y => ?_
              have hmk : Measurable (fun x => K (x - y)) := hK.comp (measurable_id.sub measurable_const)
              rw [lintegral_mul_const _ hmk, lintegral_sub_right_eq_self]
          _ = (∫⁻ x, K x ∂μ) * (∫⁻ y, f y ^ p ∂μ) * (∫⁻ y, K y ∂μ) ^ (p - 1) := by
              rw [lintegral_const_mul _ (hf.pow_const _)]
          _ = ((∫⁻ x, K x ∂μ) ^ (1 : ℝ) * (∫⁻ x, K x ∂μ) ^ (p - 1)) * (∫⁻ y, f y ^ p ∂μ) := by
              rw [ENNReal.rpow_one]; ring
          _ = (∫⁻ x, K x ∂μ) ^ p * (∫⁻ y, f y ^ p ∂μ) := by
              rw [← ENNReal.rpow_add_of_nonneg (1 : ℝ) (p - 1) zero_le_one (by linarith), add_sub_cancel]
      calc (∫⁻ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ p ∂μ) ^ (1 / p)
          ≤ ((∫⁻ x, K x ∂μ) ^ p * (∫⁻ y, f y ^ p ∂μ)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hint_le (by positivity)
        _ = (∫⁻ x, K x ^ (1 : ℝ) ∂μ) ^ (1 / (1 : ℝ)) * (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hp0.ne', ENNReal.rpow_one, one_div_one]
            simp only [ENNReal.rpow_one]
  · have hs_gt : 1 < s := lt_of_le_of_ne hs (Ne.symm hs1)
    by_cases hq1 : q = 1
    · subst hq1
      have hps : p = s := by
        have h1 : 1 / p = 1 / s := by linarith
        exact inv_inj.mp (by simpa [one_div] using h1)
      subst hps
      let p' := p / (p - 1)
      have hconj : p.HolderConjugate p' := by
        rw [Real.holderConjugate_iff]
        refine ⟨hs_gt, ?_⟩
        dsimp only [p']
        have hpm1 : p - 1 ≠ 0 := by linarith
        field_simp [hp0.ne', hpm1]; ring
      have hconj_sum : 1 / p + 1 / p' = 1 := by
        simpa [one_div] using hconj.inv_add_inv_eq_one
      have hpt : ∀ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ p ≤
          (∫⁻ y, K (x - y) ^ p * f y ∂μ) * (∫⁻ y, f y ∂μ) ^ (p - 1) := by
        intro x
        have hsplit : (fun y => K (x - y) * f y) =
            (fun y => K (x - y) * f y ^ (1 / p)) * (fun y => f y ^ (1 / p')) := by
          funext y
          simp only [Pi.mul_apply]
          have hp'_pos : 0 < p' := hconj.symm.pos
          calc K (x - y) * f y = K (x - y) * f y ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
            _ = K (x - y) * f y ^ (1 / p + 1 / p') := by rw [hconj_sum]
            _ = K (x - y) * (f y ^ (1 / p) * f y ^ (1 / p')) := by
                rw [ENNReal.rpow_add_of_nonneg (1 / p) (1 / p') (by positivity) (by positivity)]
            _ = K (x - y) * f y ^ (1 / p) * f y ^ (1 / p') := by ring
        rw [hsplit]
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
          (f := fun y => K (x - y) * f y ^ (1 / p)) (g := fun y => f y ^ (1 / p'))
          ((hK.comp (measurable_const.sub measurable_id)).mul (hf.pow_const _)).aemeasurable
          (hf.pow_const _).aemeasurable
        have h1 : (fun y => (K (x - y) * f y ^ (1 / p)) ^ p) = fun y => K (x - y) ^ p * f y := by
          funext y
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
            ENNReal.rpow_one]
        have h2 : (fun y => (f y ^ (1 / p')) ^ p') = fun y => f y := by
          funext y
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hconj.symm.pos.ne', ENNReal.rpow_one]
        rw [h1, h2] at hhold
        have hpow := ENNReal.rpow_le_rpow hhold hp0.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
        have hexp : 1 / p' * p = p - 1 := by
          dsimp only [p']
          have hpm1 : p - 1 ≠ 0 := by linarith
          field_simp [hp0.ne', hpm1]
        rwa [hexp] at hpow
      have hint_le : ∫⁻ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ p ∂μ ≤
          (∫⁻ x, K x ^ p ∂μ) * (∫⁻ y, f y ∂μ) ^ p := by
        calc ∫⁻ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ p ∂μ
            ≤ ∫⁻ x, ((∫⁻ y, K (x - y) ^ p * f y ∂μ) * (∫⁻ y, f y ∂μ) ^ (p - 1)) ∂μ :=
              lintegral_mono hpt
          _ = (∫⁻ x, ∫⁻ y, K (x - y) ^ p * f y ∂μ ∂μ) * (∫⁻ y, f y ∂μ) ^ (p - 1) :=
              lintegral_mul_const _ (Measurable.lintegral_prod_right'
                (((hK.comp (measurable_fst.sub measurable_snd)).pow_const _).mul (hf.comp measurable_snd)))
          _ = (∫⁻ y, ∫⁻ x, K (x - y) ^ p * f y ∂μ ∂μ) * (∫⁻ y, f y ∂μ) ^ (p - 1) := by
              rw [lintegral_lintegral_swap
                (((hK.comp (measurable_fst.sub measurable_snd)).pow_const _).mul
                  (hf.comp measurable_snd)).aemeasurable]
          _ = (∫⁻ y, (∫⁻ x, K x ^ p ∂μ) * f y ∂μ) * (∫⁻ y, f y ∂μ) ^ (p - 1) := by
              congr 1; refine lintegral_congr fun y => ?_
              have hmk : Measurable (fun x => K (x - y) ^ p) :=
                (hK.comp (measurable_id.sub measurable_const)).pow_const _
              rw [lintegral_mul_const _ hmk, lintegral_sub_right_eq_self (fun x => K x ^ p) y]
          _ = (∫⁻ x, K x ^ p ∂μ) * ((∫⁻ y, f y ∂μ) ^ (1 : ℝ) * (∫⁻ y, f y ∂μ) ^ (p - 1)) := by
              rw [lintegral_const_mul _ hf, ENNReal.rpow_one]; ring
          _ = (∫⁻ x, K x ^ p ∂μ) * (∫⁻ y, f y ∂μ) ^ p := by
              rw [← ENNReal.rpow_add_of_nonneg (1 : ℝ) (p - 1) zero_le_one (by linarith), add_sub_cancel]
      calc (∫⁻ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ p ∂μ) ^ (1 / p)
          ≤ ((∫⁻ x, K x ^ p ∂μ) * (∫⁻ y, f y ∂μ) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hint_le (by positivity)
        _ = (∫⁻ x, K x ^ p ∂μ) ^ (1 / p) * (∫⁻ y, f y ^ (1 : ℝ) ∂μ) ^ (1 / (1 : ℝ)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hp0.ne', ENNReal.rpow_one, one_div_one]
            simp only [ENNReal.rpow_one]
    · have hq_gt : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
      have hinv_q : 1 / q < 1 := (div_lt_one hq0).mpr hq_gt
      have hinv_s : 1 / s < 1 := (div_lt_one hs0).mpr hs_gt
      have hβ : 0 < 1 / q - 1 / p := by linarith
      have hγ : 0 < 1 / s - 1 / p := by linarith
      have hconj1 : (1 / (1 / q)).HolderConjugate (1 / (1 / s - 1 / p)) := by
        rw [Real.holderConjugate_iff]
        refine ⟨by rw [one_div_one_div]; exact hq_gt, ?_⟩
        simp only [one_div, inv_inv] at hrel ⊢
        linarith
      let u1 := (1 / q) / (1 / p)
      let u2 := (1 / q) / (1 / q - 1 / p)
      have hconj2 : u1.HolderConjugate u2 := by
        rw [Real.holderConjugate_iff]
        refine ⟨?_, ?_⟩
        · dsimp only [u1]
          rw [one_lt_div (by positivity)]
          linarith
        · dsimp only [u1, u2]
          field_simp [hp0.ne', hq0.ne', hβ.ne']
          ring
      have hpt : ∀ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ p ≤
          (∫⁻ y, K (x - y) ^ s * f y ^ q ∂μ) *
          (∫⁻ y, f y ^ q ∂μ) ^ (p / q - 1) *
          (∫⁻ y, K y ^ s ∂μ) ^ (p / s - 1) := by
        intro x
        have hsplit1 : (fun y => K (x - y) * f y) =
            (fun y => (K (x - y) ^ (s / p) * f y)) *
            (fun y => K (x - y) ^ (1 - s / p)) := by
          funext y
          simp only [Pi.mul_apply]
          have h1s : 0 ≤ s / p := by positivity
          have h2s : 0 ≤ 1 - s / p := by
            have : s / p ≤ 1 := by
              rw [div_le_one hp0]
              have : 1 / p < 1 / s := by linarith
              exact ((one_div_lt_one_div hp0 hs0).mp this).le
            linarith
          calc K (x - y) * f y = K (x - y) ^ (1 : ℝ) * f y := by rw [ENNReal.rpow_one]
            _ = K (x - y) ^ (s / p + (1 - s / p)) * f y := by rw [add_sub_cancel]
            _ = K (x - y) ^ (s / p) * K (x - y) ^ (1 - s / p) * f y := by
                rw [ENNReal.rpow_add_of_nonneg (s / p) (1 - s / p) h1s h2s]
            _ = K (x - y) ^ (s / p) * f y * K (x - y) ^ (1 - s / p) := by ring
        rw [hsplit1]
        have hH1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj1
          (f := fun y => K (x - y) ^ (s / p) * f y) (g := fun y => K (x - y) ^ (1 - s / p))
          (((hK.comp (measurable_const.sub measurable_id)).pow_const _).mul hf).aemeasurable
          ((hK.comp (measurable_const.sub measurable_id)).pow_const _).aemeasurable
        have hexp_K2 : (1 - s / p) * (1 / (1 / s - 1 / p)) = s := by
          have hps_ne : p - s ≠ 0 := by
            have : 1 / p < 1 / s := by linarith
            have := (one_div_lt_one_div hp0 hs0).mp this
            linarith
          field_simp [hs0.ne', hp0.ne', hγ.ne', hps_ne]
        have hK2 : (fun y => (K (x - y) ^ (1 - s / p)) ^ (1 / (1 / s - 1 / p))) =
            fun y => K (x - y) ^ s := by
          funext y; rw [← ENNReal.rpow_mul, hexp_K2]
        rw [hK2, lintegral_sub_left_eq_self (fun y => K y ^ s) x] at hH1
        have hq_eq : 1 / (1 / q) = q := one_div_one_div q
        rw [hq_eq] at hH1
        have hsplit2 : (fun y => (K (x - y) ^ (s / p) * f y) ^ q) =
            (fun y => (K (x - y) ^ (s * q / p) * f y ^ (q * (q / p)))) *
            (fun y => f y ^ (q * (1 - q / p))) := by
          funext y
          simp only [Pi.mul_apply]
          have h1q : 0 ≤ q * (q / p) := by positivity
          have h2q : 0 ≤ q * (1 - q / p) := by
            have : q / p ≤ 1 := by
              rw [div_le_one hp0]
              have : 1 / p < 1 / q := by linarith
              exact ((one_div_lt_one_div hp0 hq0).mp this).le
            exact mul_nonneg hq0.le (by linarith)
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, mul_assoc]
          congr 1
          · congr 1; ring
          · rw [← ENNReal.rpow_add_of_nonneg (q * (q / p)) (q * (1 - q / p)) h1q h2q]
            congr 1; ring
        have hH2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj2
          (f := fun y => K (x - y) ^ (s * q / p) * f y ^ (q * (q / p)))
          (g := fun y => f y ^ (q * (1 - q / p)))
          (((hK.comp (measurable_const.sub measurable_id)).pow_const _).mul (hf.pow_const _)).aemeasurable
          (hf.pow_const _).aemeasurable
        have hu1_val : u1 = p / q := by dsimp only [u1]; field_simp [hp0.ne', hq0.ne']
        have hpq_ne : p - q ≠ 0 := by
          have : 1 / p < 1 / q := by linarith
          have := (one_div_lt_one_div hp0 hq0).mp this
          linarith
        have hu2_val : u2 = p / (p - q) := by
          dsimp only [u2]
          field_simp [hp0.ne', hq0.ne', hβ.ne', hpq_ne]
        have hA2 : (fun y => (K (x - y) ^ (s * q / p) * f y ^ (q * (q / p))) ^ u1) =
            fun y => K (x - y) ^ s * f y ^ q := by
          funext y
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by rw [hu1_val]; positivity),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hu1_val]
          congr 2 <;> field_simp [hp0.ne', hq0.ne']
        have hB2 : (fun y => (f y ^ (q * (1 - q / p))) ^ u2) = fun y => f y ^ q := by
          funext y
          rw [← ENNReal.rpow_mul, hu2_val]
          congr 1; field_simp [hp0.ne', hpq_ne]
        rw [hA2, hB2] at hH2
        rw [← hsplit2] at hH2
        have hH12 : ∫⁻ y, K (x - y) ^ (s / p) * f y * K (x - y) ^ (1 - s / p) ∂μ ≤
            ((∫⁻ y, K (x - y) ^ s * f y ^ q ∂μ) ^ (1 / u1) *
              (∫⁻ y, f y ^ q ∂μ) ^ (1 / u2)) ^ (1 / q) *
            (∫⁻ y, K y ^ s ∂μ) ^ (1 / (1 / (1 / s - 1 / p))) :=
          hH1.trans (mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hH2 (by positivity)) zero_le)
        have hpow := ENNReal.rpow_le_rpow hH12 hp0.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
        have he1 : 1 / u1 * (1 / q * p) = 1 := by rw [hu1_val]; field_simp [hp0.ne', hq0.ne']
        have he2 : 1 / u2 * (1 / q * p) = p / q - 1 := by
          rw [hu2_val]; field_simp [hp0.ne', hq0.ne', hpq_ne]
        have he3 : 1 / (1 / (1 / s - 1 / p)) * p = p / s - 1 := by
          rw [one_div_one_div]; field_simp [hp0.ne', hs0.ne']
        rwa [he1, ENNReal.rpow_one, he2, he3] at hpow
      have hge1 : 0 ≤ p / q - 1 := by
        have : 1 / p < 1 / q := by linarith
        have := (one_div_lt_one_div hp0 hq0).mp this
        rw [sub_nonneg, one_le_div hq0]; exact this.le
      have hge2 : 0 ≤ p / s - 1 := by
        have : 1 / p < 1 / s := by linarith
        have := (one_div_lt_one_div hp0 hs0).mp this
        rw [sub_nonneg, one_le_div hs0]; exact this.le
      have hint_le : ∫⁻ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ p ∂μ ≤
          (∫⁻ x, K x ^ s ∂μ) ^ (p / s) * (∫⁻ y, f y ^ q ∂μ) ^ (p / q) := by
        calc ∫⁻ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ p ∂μ
            ≤ ∫⁻ x, ((∫⁻ y, K (x - y) ^ s * f y ^ q ∂μ) *
                ((∫⁻ y, f y ^ q ∂μ) ^ (p / q - 1) * (∫⁻ y, K y ^ s ∂μ) ^ (p / s - 1))) ∂μ := by
              refine lintegral_mono fun x => ?_
              simpa [mul_assoc] using hpt x
          _ = (∫⁻ x, ∫⁻ y, K (x - y) ^ s * f y ^ q ∂μ ∂μ) *
                ((∫⁻ y, f y ^ q ∂μ) ^ (p / q - 1) * (∫⁻ y, K y ^ s ∂μ) ^ (p / s - 1)) :=
              lintegral_mul_const _ (Measurable.lintegral_prod_right'
                (((hK.comp (measurable_fst.sub measurable_snd)).pow_const _).mul
                  ((hf.comp measurable_snd).pow_const _)))
          _ = (∫⁻ y, ∫⁻ x, K (x - y) ^ s * f y ^ q ∂μ ∂μ) *
                ((∫⁻ y, f y ^ q ∂μ) ^ (p / q - 1) * (∫⁻ y, K y ^ s ∂μ) ^ (p / s - 1)) := by
              rw [lintegral_lintegral_swap
                (((hK.comp (measurable_fst.sub measurable_snd)).pow_const _).mul
                  ((hf.comp measurable_snd).pow_const _)).aemeasurable]
          _ = (∫⁻ y, (∫⁻ x, K x ^ s ∂μ) * f y ^ q ∂μ) *
                ((∫⁻ y, f y ^ q ∂μ) ^ (p / q - 1) * (∫⁻ y, K y ^ s ∂μ) ^ (p / s - 1)) := by
              congr 1; refine lintegral_congr fun y => ?_
              have hmk : Measurable (fun x => K (x - y) ^ s) :=
                (hK.comp (measurable_id.sub measurable_const)).pow_const _
              rw [lintegral_mul_const _ hmk, lintegral_sub_right_eq_self (fun x => K x ^ s) y]
          _ = ((∫⁻ x, K x ^ s ∂μ) ^ (1 : ℝ) * (∫⁻ x, K x ^ s ∂μ) ^ (p / s - 1)) *
              ((∫⁻ y, f y ^ q ∂μ) ^ (1 : ℝ) * (∫⁻ y, f y ^ q ∂μ) ^ (p / q - 1)) := by
              rw [lintegral_const_mul _ (hf.pow_const _), ENNReal.rpow_one, ENNReal.rpow_one]; ring
          _ = (∫⁻ x, K x ^ s ∂μ) ^ (p / s) * (∫⁻ y, f y ^ q ∂μ) ^ (p / q) := by
              rw [← ENNReal.rpow_add_of_nonneg (1 : ℝ) (p / s - 1) zero_le_one hge2,
                ← ENNReal.rpow_add_of_nonneg (1 : ℝ) (p / q - 1) zero_le_one hge1,
                add_sub_cancel, add_sub_cancel]
      calc (∫⁻ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ p ∂μ) ^ (1 / p)
          ≤ ((∫⁻ x, K x ^ s ∂μ) ^ (p / s) * (∫⁻ y, f y ^ q ∂μ) ^ (p / q)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hint_le (by positivity)
        _ = (∫⁻ x, K x ^ s ∂μ) ^ (1 / s) * (∫⁻ y, f y ^ q ∂μ) ^ (1 / q) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul]
            congr 2 <;> field_simp [hp0.ne', hs0.ne', hq0.ne']
noncomputable def hIE (d : ℕ) (f : Space d → ℝ≥0∞) (z : Space d × ℝ) : ℝ≥0∞ :=
  ∫⁻ y : Space d, hKE d (z.1 - y) z.2 * f y
lemma mhIE (d : ℕ) {f : Space d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (hIE d f) := by
  unfold hIE
  have hm : Measurable (fun p : (Space d × ℝ) × Space d =>
      hKE d (p.1.1 - p.2) p.1.2 * f p.2) :=
    ((measurable_heatKernelE d).comp
      (((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))).mul (hf.comp measurable_snd)
  exact hm.lintegral_prod_right'
lemma heatInitE_mono (d : ℕ) {f₁ f₂ : Space d → ℝ≥0∞} (h : ∀ y, f₁ y ≤ f₂ y) (z : Space d × ℝ) :
    hIE d f₁ z ≤ hIE d f₂ z :=
  lintegral_mono fun y => mul_le_mul_of_nonneg_left (h y) zero_le
lemma heatInitE_add (d : ℕ) {f₁ f₂ : Space d → ℝ≥0∞} (hf₁ : Measurable f₁)
    (z : Space d × ℝ) :
    hIE d (fun y => f₁ y + f₂ y) z = hIE d f₁ z + hIE d f₂ z := by
  unfold hIE
  simp_rw [mul_add]
  exact lintegral_add_left
    (((measurable_heatKernelE_space d z.2).comp (measurable_const.sub measurable_id)).mul hf₁) _
lemma heatInitE_const_mul (d : ℕ) (c : ℝ≥0∞) {f : Space d → ℝ≥0∞} (hf : Measurable f)
    (z : Space d × ℝ) :
    hIE d (fun y => c * f y) z = c * hIE d f z := by
  unfold hIE
  have hrew : (fun y => hKE d (z.1 - y) z.2 * (c * f y)) =
      fun y => c * (hKE d (z.1 - y) z.2 * f y) := by
    funext y; ring
  have hmf : Measurable (fun y => hKE d (z.1 - y) z.2 * f y) :=
    ((measurable_heatKernelE_space d z.2).comp (measurable_const.sub measurable_id)).mul hf
  rw [hrew, lintegral_const_mul c hmf]
lemma heatInitE_le_of_ae_le_const (d : ℕ) {f : Space d → ℝ≥0∞} {M : ℝ≥0∞}
    (hf : ∀ᵐ y ∂volume, f y ≤ M) (z : Space d × ℝ) :
    hIE d f z ≤ M := by
  unfold hIE
  by_cases ht : 0 < z.2
  · calc ∫⁻ y, hKE d (z.1 - y) z.2 * f y
        ≤ ∫⁻ y, hKE d (z.1 - y) z.2 * M := by
          refine lintegral_mono_ae ?_
          filter_upwards [hf] with y hy
          exact mul_le_mul_of_nonneg_left hy zero_le
      _ = (∫⁻ y, hKE d (z.1 - y) z.2) * M :=
          lintegral_mul_const _ ((measurable_heatKernelE_space d z.2).comp
            (measurable_const.sub measurable_id))
      _ = 1 * M := by
          rw [lintegral_sub_left_eq_self (fun y => hKE d y z.2) z.1,
            lhKE1 d ht]
      _ = M := one_mul M
  · have h0 : ∀ y, hKE d (z.1 - y) z.2 = 0 := fun y =>
      heatKernelE_of_le_zero d _ (not_lt.mp ht)
    simp [h0]
lemma heatInitE_le_of_le_const (d : ℕ) {f : Space d → ℝ≥0∞} {M : ℝ≥0∞}
    (hf : ∀ y, f y ≤ M) (z : Space d × ℝ) :
    hIE d f z ≤ M :=
  heatInitE_le_of_ae_le_const d (ae_of_all _ hf) z
lemma heatInitE_le_L1_bound (d : ℕ) (f : Space d → ℝ≥0∞) {x : Space d} {t : ℝ} (ht : 0 < t) :
    hIE d f (x, t) ≤ ENNReal.ofReal ((4 * Real.pi * t) ^ (-(d : ℝ) / 2)) * ∫⁻ y, f y := by
  unfold hIE
  calc ∫⁻ y, hKE d (x - y) t * f y
      ≤ ∫⁻ y, ENNReal.ofReal ((4 * Real.pi * t) ^ (-(d : ℝ) / 2)) * f y :=
        lintegral_mono fun y => mul_le_mul_of_nonneg_right (hKE_le d (x - y) ht) zero_le
    _ = ENNReal.ofReal ((4 * Real.pi * t) ^ (-(d : ℝ) / 2)) * ∫⁻ y, f y :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
lemma heatInitE_weak_one {d : ℕ} (hd : 1 ≤ d) {f : Space d → ℝ≥0∞} (hf : Measurable f)
    {lam : ℝ} (hlam : 0 < lam) :
    (volume.restrict (univ ×ˢ Ioi (0 : ℝ))) {z : Space d × ℝ | ENNReal.ofReal lam < hIE d f z} ≤
      ENNReal.ofReal ((4 * Real.pi)⁻¹) *
        ((∫⁻ y, f y) / ENNReal.ofReal lam) ^ (((d : ℝ) + 2) / (d : ℝ)) := by
  set I := ∫⁻ y, f y
  by_cases hI0 : I = 0
  · have hfz : ∀ᵐ y ∂volume, f y = 0 := (lintegral_eq_zero_iff hf).mp hI0
    have hzero : ∀ z : Space d × ℝ, hIE d f z = 0 := fun z => by
      unfold hIE
      refine (lintegral_eq_zero_iff' (((measurable_heatKernelE_space d z.2).comp
        (measurable_const.sub measurable_id)).mul hf).aemeasurable).mpr ?_
      filter_upwards [hfz] with y hy
      simp [hy]
    have hempty : {z : Space d × ℝ | ENNReal.ofReal lam < hIE d f z} = ∅ := by
      ext z; simp [hzero z]
    rw [hempty, measure_empty]
    exact zero_le
  by_cases hIT : I = ⊤
  · rw [hIT, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top,
      ENNReal.top_rpow_of_pos (by positivity),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hIr_pos : 0 < I.toReal := ENNReal.toReal_pos hI0 hIT
  have hI_eq : I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hIT).symm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let Tlam : ℝ := (4 * Real.pi)⁻¹ * (I.toReal / lam) ^ ((2 : ℝ) / (d : ℝ))
  have hTlam_pos : 0 < Tlam := by positivity
  have hsub : {z : Space d × ℝ | ENNReal.ofReal lam < hIE d f z} ∩ (univ ×ˢ Ioi (0 : ℝ)) ⊆
      {z : Space d × ℝ | ENNReal.ofReal lam < hIE d f z} ∩ (univ ×ˢ Ioo 0 Tlam) := by
    rintro ⟨x, t⟩ ⟨hlt, _, ht0⟩
    refine ⟨hlt, mem_univ x, ht0, ?_⟩
    by_contra hge
    push Not at hge
    have h4pt_ge : (I.toReal / lam) ^ ((2 : ℝ) / (d : ℝ)) ≤ 4 * Real.pi * t := by
      calc (I.toReal / lam) ^ ((2 : ℝ) / (d : ℝ))
          = 4 * Real.pi * ((4 * Real.pi)⁻¹ * (I.toReal / lam) ^ ((2 : ℝ) / (d : ℝ))) := by
            field_simp
        _ ≤ 4 * Real.pi * t := mul_le_mul_of_nonneg_left hge (by positivity)
    have hpow_le : (4 * Real.pi * t) ^ (-(d : ℝ) / 2) ≤ lam / I.toReal := by
      have h1 : (4 * Real.pi * t) ^ (-(d : ℝ) / 2) ≤
          ((I.toReal / lam) ^ ((2 : ℝ) / (d : ℝ))) ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h4pt_ge (by linarith)
      rw [← Real.rpow_mul (by positivity)] at h1
      have hexp : (2 : ℝ) / (d : ℝ) * (-(d : ℝ) / 2) = -1 := by field_simp [hd_pos.ne']
      rw [hexp, Real.rpow_neg_one, inv_div] at h1
      exact h1
    have hbd := heatInitE_le_L1_bound d f (x := x) ht0
    have hle_lam : hIE d f (x, t) ≤ ENNReal.ofReal lam := by
      calc hIE d f (x, t)
          ≤ ENNReal.ofReal ((4 * Real.pi * t) ^ (-(d : ℝ) / 2)) * I := hbd
        _ ≤ ENNReal.ofReal (lam / I.toReal) * ENNReal.ofReal I.toReal := by
            rw [← hI_eq]
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow_le) zero_le
        _ = ENNReal.ofReal (lam / I.toReal * I.toReal) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal lam := by rw [div_mul_cancel₀ _ hIr_pos.ne']
    exact not_lt_of_ge hle_lam hlt
  have hmeas_set : MeasurableSet {z : Space d × ℝ | ENNReal.ofReal lam < hIE d f z} :=
    measurableSet_lt measurable_const (mhIE d hf)
  have hstep1 : (volume.restrict (univ ×ˢ Ioi (0 : ℝ)))
      {z : Space d × ℝ | ENNReal.ofReal lam < hIE d f z} ≤
      (volume.restrict (univ ×ˢ Ioo (0 : ℝ) Tlam))
      {z : Space d × ℝ | ENNReal.ofReal lam < hIE d f z} := by
    rw [Measure.restrict_apply hmeas_set, Measure.restrict_apply hmeas_set]
    exact measure_mono hsub
  have hcheb : (volume.restrict (univ ×ˢ Ioo (0 : ℝ) Tlam))
      {z : Space d × ℝ | ENNReal.ofReal lam < hIE d f z} ≤
      (∫⁻ z in univ ×ˢ Ioo (0 : ℝ) Tlam, hIE d f z) / ENNReal.ofReal lam := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hlam).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    have hle_ge : (volume.restrict (univ ×ˢ Ioo (0 : ℝ) Tlam))
        {z : Space d × ℝ | ENNReal.ofReal lam < hIE d f z} ≤
        (volume.restrict (univ ×ˢ Ioo (0 : ℝ) Tlam))
        {z : Space d × ℝ | ENNReal.ofReal lam ≤ hIE d f z} :=
      measure_mono fun (z : Space d × ℝ) (hz : ENNReal.ofReal lam < hIE d f z) => le_of_lt hz
    exact (mul_le_mul_of_nonneg_left hle_ge zero_le).trans
      (mul_meas_ge_le_lintegral₀ (mhIE d hf).aemeasurable (ENNReal.ofReal lam))
  have hint_vol : ∫⁻ z in univ ×ˢ Ioo (0 : ℝ) Tlam, hIE d f z =
      ENNReal.ofReal Tlam * I := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod_symm _ (mhIE d hf).aemeasurable]
    have hslice : ∀ t ∈ Ioo (0 : ℝ) Tlam, ∫⁻ x : Space d, hIE d f (x, t) = I := by
      intro t ht
      unfold hIE
      have hm : Measurable (fun p : Space d × Space d => hKE d (p.1 - p.2) t * f p.2) :=
        ((measurable_heatKernelE_space d t).comp (measurable_fst.sub measurable_snd)).mul
          (hf.comp measurable_snd)
      rw [lintegral_lintegral_swap hm.aemeasurable]
      refine lintegral_congr fun y => ?_
      have hmk : Measurable (fun x : Space d => hKE d (x - y) t) :=
        (measurable_heatKernelE_space d t).comp (measurable_id.sub measurable_const)
      change ∫⁻ x : Space d, hKE d (x - y) t * f y = f y
      rw [lintegral_mul_const _ hmk,
        lintegral_sub_right_eq_self (fun x => hKE d x t) y,
        lhKE1 d ht.1, one_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioo hslice, setLIntegral_const,
      Real.volume_Ioo, sub_zero, mul_comm]
  calc (volume.restrict (univ ×ˢ Ioi (0 : ℝ)))
        {z : Space d × ℝ | ENNReal.ofReal lam < hIE d f z}
      ≤ (ENNReal.ofReal Tlam * I) / ENNReal.ofReal lam := by
        rw [← hint_vol]; exact hstep1.trans hcheb
    _ = ENNReal.ofReal ((4 * Real.pi)⁻¹) *
        ((I / ENNReal.ofReal lam) ^ (((d : ℝ) + 2) / (d : ℝ))) := by
        rw [hI_eq, ← ENNReal.ofReal_mul hTlam_pos.le,
          ← ENNReal.ofReal_div_of_pos hlam, ← ENNReal.ofReal_div_of_pos hlam,
          ENNReal.ofReal_rpow_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp only [Tlam]
        have hexp : ((d : ℝ) + 2) / (d : ℝ) = (2 : ℝ) / (d : ℝ) + 1 := by
          field_simp [hd_pos.ne']; ring
        rw [hexp, Real.rpow_add (by positivity), Real.rpow_one]
        ring
lemma heatInitE_critical {d : ℕ} (hd : 1 ≤ d) {r p : ℝ} (hr : 1 < r)
    (hp_eq : p = ((d : ℝ) + 2) / (d : ℝ) * r) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : Space d → ℝ≥0∞}, Measurable f →
      (∫⁻ z in univ ×ˢ Ioi (0 : ℝ), (hIE d f z) ^ p) ^ (1 / p) ≤
        (C : ℝ≥0∞) * (∫⁻ y, (f y) ^ r) ^ (1 / r) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set α : ℝ := ((d : ℝ) + 2) / (d : ℝ)
  have hα_gt : 1 < α := by
    dsimp only [α]; rw [one_lt_div hd_pos]; linarith
  have hp_pos : 0 < p := by rw [hp_eq]; positivity
  have hr_pos : 0 < r := by linarith
  have hr1_pos : 0 < r - 1 := by linarith
  let C_real : ℝ := (p * (4 * Real.pi)⁻¹ * 2 ^ (α + (r - 1) * α) / (r - 1)) ^ (1 / p)
  have hC_pos : 0 < C_real := by positivity
  let C_nn : ℝ≥0 := ⟨C_real, hC_pos.le⟩
  refine ⟨C_nn, hC_pos, ?_⟩
  intro f hf
  set N := (∫⁻ y, (f y) ^ r) ^ (1 / r)
  by_cases hN0 : N = 0
  · have hpow0 : ∫⁻ y, (f y) ^ r = 0 := by
      have h := congrArg (· ^ r) hN0
      dsimp only [N] at h
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one,
        ENNReal.zero_rpow_of_pos hr_pos] at h
      exact h
    have hfz : ∀ᵐ y ∂volume, f y = 0 := by
      filter_upwards [(lintegral_eq_zero_iff (hf.pow_const r)).mp hpow0] with y hy
      rcases ENNReal.rpow_eq_zero_iff.mp hy with ⟨h0, _⟩ | ⟨_, hneg⟩
      · exact h0
      · linarith
    have hzero : ∀ z : Space d × ℝ, hIE d f z = 0 := fun z => by
      unfold hIE
      refine (lintegral_eq_zero_iff' (((measurable_heatKernelE_space d z.2).comp
        (measurable_const.sub measurable_id)).mul hf).aemeasurable).mpr ?_
      filter_upwards [hfz] with y hy
      simp [hy]
    simp only [hzero, ENNReal.zero_rpow_of_pos hp_pos, lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)]
    exact zero_le
  by_cases hNT : N = ⊤
  · rw [hNT, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp (show (C_nn : ℝ) ≠ 0 from hC_pos.ne')))]
    exact le_top
  let g : Space d → ℝ≥0∞ := fun y => N⁻¹ * f y
  have hg : Measurable g := measurable_const.mul hf
  have hgr_eq : ∫⁻ y, (g y) ^ r = 1 := by
    have hrew : (fun y => (g y) ^ r) = fun y => (N⁻¹) ^ r * (f y) ^ r := by
      funext y; exact ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le
    rw [hrew, lintegral_const_mul _ (hf.pow_const r), ENNReal.inv_rpow]
    have hNr : N ^ r = ∫⁻ y, (f y) ^ r := by
      dsimp only [N]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one]
    rw [hNr]
    have hI0 : (∫⁻ y, (f y) ^ r) ≠ 0 := by
      rw [← hNr]; exact fun h => hN0 (by
        rcases ENNReal.rpow_eq_zero_iff.mp h with ⟨h0, _⟩ | ⟨_, hneg⟩
        · exact h0
        · linarith)
    have hIT : (∫⁻ y, (f y) ^ r) ≠ ⊤ := by
      rw [← hNr]; exact ENNReal.rpow_ne_top_of_nonneg hr_pos.le hNT
    exact ENNReal.inv_mul_cancel hI0 hIT
  have hnorm_bound : ∫⁻ z in univ ×ˢ Ioi (0 : ℝ), (hIE d g z) ^ p ≤
      ENNReal.ofReal (C_real ^ p) := by
    have hCp : C_real ^ p = p * (4 * Real.pi)⁻¹ * 2 ^ (α + (r - 1) * α) / (r - 1) := by
      dsimp only [C_real]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [lintegral_rpow_layerCake (volume.restrict (univ ×ˢ Ioi (0 : ℝ)))
      (mhIE d hg) hp_pos]
    let μ : Measure (Space d × ℝ) := volume.restrict (univ ×ˢ Ioi (0 : ℝ))
    have hstep_lam : ∀ lam ∈ Ioi (0 : ℝ),
        μ {z | ENNReal.ofReal lam < hIE d g z} * ENNReal.ofReal (p * lam ^ (p - 1)) ≤
        ENNReal.ofReal (p * (4 * Real.pi)⁻¹ * 2 ^ (α + (r - 1) * (α - 1))) *
          ∫⁻ y, indicator {y | ENNReal.ofReal (lam / 2) < g y}
            (fun y => g y * ENNReal.ofReal (lam ^ (r - 2))) y := by
      intro lam hlam
      have hlam0 : 0 < lam := hlam
      have hlam2 : 0 < lam / 2 := half_pos hlam0
      let c := ENNReal.ofReal (lam / 2)
      let S := {y : Space d | c < g y}
      have hS : MeasurableSet S := measurableSet_lt measurable_const hg
      let g1 : Space d → ℝ≥0∞ := indicator S g
      let g2 : Space d → ℝ≥0∞ := fun y => min (g y) c
      have hg1 : Measurable g1 := hg.indicator hS
      have hle_sum : ∀ y, g y ≤ g1 y + g2 y := fun y => by
        by_cases hy : y ∈ S
        · simp [g1, g2, hy]
        · have hle : g y ≤ c := not_lt.mp hy
          simp [g1, g2, hy, min_eq_left hle]
      have hsub : {z : Space d × ℝ | ENNReal.ofReal lam < hIE d g z} ⊆
          {z : Space d × ℝ | c < hIE d g1 z} := by
        intro z hz
        have hT2 : hIE d g2 z ≤ c := heatInitE_le_of_le_const d (fun y => min_le_right _ _) z
        have hTsum : hIE d g z ≤ hIE d g1 z + c :=
          (heatInitE_mono d hle_sum z).trans
            (by rw [heatInitE_add d hg1]; exact add_le_add le_rfl hT2)
        have h2c : ENNReal.ofReal lam = c + c := by
          dsimp only [c]
          rw [← ENNReal.ofReal_add hlam2.le hlam2.le, add_halves]
        by_contra hle
        have hle' : hIE d g1 z ≤ c := not_lt.mp hle
        exact not_lt_of_ge (hTsum.trans (by rw [h2c]; exact add_le_add hle' le_rfl)) hz
      have hweak := (measure_mono hsub).trans (heatInitE_weak_one hd hg1 hlam2)
      have hg1_L1 : ∫⁻ y, g1 y ≤ ENNReal.ofReal ((lam / 2) ^ (1 - r)) := by
        have hpt : ∀ y, c ^ (r - 1) * g1 y ≤ (g y) ^ r := fun y => by
          by_cases hy : y ∈ S
          · simp only [g1, indicator_of_mem hy]
            have hlt : c < g y := hy
            calc c ^ (r - 1) * g y
                ≤ (g y) ^ (r - 1) * (g y) ^ (1 : ℝ) := by
                  rw [ENNReal.rpow_one]
                  exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hlt.le hr1_pos.le) zero_le
              _ = (g y) ^ r := by
                  rw [← ENNReal.rpow_add_of_nonneg (r - 1) 1 hr1_pos.le zero_le_one, sub_add_cancel]
          · simp [g1, hy]
        have hmul_le : c ^ (r - 1) * ∫⁻ y, g1 y ≤ 1 := by
          rw [← lintegral_const_mul _ hg1, ← hgr_eq]
          exact lintegral_mono hpt
        have hc_r1_eq : c ^ (r - 1) = ENNReal.ofReal ((lam / 2) ^ (r - 1)) :=
          ENNReal.ofReal_rpow_of_pos hlam2
        have hinv_eq : (c ^ (r - 1))⁻¹ = ENNReal.ofReal ((lam / 2) ^ (1 - r)) := by
          rw [hc_r1_eq, ← ENNReal.ofReal_inv_of_pos (by positivity), ← Real.rpow_neg hlam2.le]
          congr 2; ring
        have hc0 : c ^ (r - 1) ≠ 0 := by
          rw [hc_r1_eq]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        have hcT : c ^ (r - 1) ≠ ⊤ := by
          rw [hc_r1_eq]; exact ENNReal.ofReal_ne_top
        calc ∫⁻ y, g1 y
            = (c ^ (r - 1))⁻¹ * (c ^ (r - 1) * ∫⁻ y, g1 y) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hcT, one_mul]
          _ ≤ (c ^ (r - 1))⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul_le zero_le
          _ = ENNReal.ofReal ((lam / 2) ^ (1 - r)) := by rw [mul_one, hinv_eq]
      have hα_split : (∫⁻ y, g1 y) ^ α ≤
          ENNReal.ofReal ((lam / 2) ^ ((1 - r) * (α - 1))) * ∫⁻ y, g1 y := by
        calc (∫⁻ y, g1 y) ^ α
            = (∫⁻ y, g1 y) ^ (α - 1) * (∫⁻ y, g1 y) ^ (1 : ℝ) := by
              rw [← ENNReal.rpow_add_of_nonneg (α - 1) 1 (by linarith) zero_le_one, sub_add_cancel]
          _ = (∫⁻ y, g1 y) ^ (α - 1) * ∫⁻ y, g1 y := by rw [ENNReal.rpow_one]
          _ ≤ (ENNReal.ofReal ((lam / 2) ^ (1 - r))) ^ (α - 1) * ∫⁻ y, g1 y :=
              mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hg1_L1 (by linarith)) zero_le
          _ = ENNReal.ofReal ((lam / 2) ^ ((1 - r) * (α - 1))) * ∫⁻ y, g1 y := by
              rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hlam2.le]
      have hdiv_pow : ((∫⁻ y, g1 y) / c) ^ α = ENNReal.ofReal ((lam / 2) ^ (-α)) * (∫⁻ y, g1 y) ^ α := by
        rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity), div_eq_mul_inv, mul_comm]
        congr 1
        dsimp only [c]
        rw [ENNReal.ofReal_rpow_of_pos hlam2, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← Real.rpow_neg hlam2.le]
      have hcomb_real :
          (4 * Real.pi)⁻¹ * (lam / 2) ^ (-α) * (lam / 2) ^ ((1 - r) * (α - 1)) * (p * lam ^ (p - 1)) =
          p * (4 * Real.pi)⁻¹ * 2 ^ (α + (r - 1) * (α - 1)) * lam ^ (r - 2) := by
        rw [Real.div_rpow hlam.le zero_le_two, Real.div_rpow hlam.le zero_le_two]
        have h2a : (2 : ℝ) ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
        have h2b : (2 : ℝ) ^ ((1 - r) * (α - 1)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
        have h2pow : ((2 : ℝ) ^ (-α))⁻¹ * ((2 : ℝ) ^ ((1 - r) * (α - 1)))⁻¹ =
            (2 : ℝ) ^ (α + (r - 1) * (α - 1)) := by
          rw [← Real.rpow_neg zero_le_two, ← Real.rpow_neg zero_le_two,
            ← Real.rpow_add two_pos]
          congr 1; ring
        have hlampow : lam ^ (-α) * lam ^ ((1 - r) * (α - 1)) * lam ^ (p - 1) = lam ^ (r - 2) := by
          rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]
          congr 1; rw [hp_eq]; ring
        calc (4 * Real.pi)⁻¹ * (lam ^ (-α) / 2 ^ (-α)) *
              (lam ^ ((1 - r) * (α - 1)) / 2 ^ ((1 - r) * (α - 1))) * (p * lam ^ (p - 1))
            = p * (4 * Real.pi)⁻¹ * (((2 : ℝ) ^ (-α))⁻¹ * ((2 : ℝ) ^ ((1 - r) * (α - 1)))⁻¹) *
              (lam ^ (-α) * lam ^ ((1 - r) * (α - 1)) * lam ^ (p - 1)) := by ring
          _ = p * (4 * Real.pi)⁻¹ * 2 ^ (α + (r - 1) * (α - 1)) * lam ^ (r - 2) := by
              rw [h2pow, hlampow]
      calc μ {z | ENNReal.ofReal lam < hIE d g z} * ENNReal.ofReal (p * lam ^ (p - 1))
          ≤ ENNReal.ofReal (4 * Real.pi)⁻¹ * ((∫⁻ y, g1 y) / c) ^ α *
              ENNReal.ofReal (p * lam ^ (p - 1)) :=
            mul_le_mul_of_nonneg_right hweak zero_le
        _ ≤ ENNReal.ofReal (4 * Real.pi)⁻¹ *
              (ENNReal.ofReal ((lam / 2) ^ (-α)) *
                (ENNReal.ofReal ((lam / 2) ^ ((1 - r) * (α - 1))) * ∫⁻ y, g1 y)) *
              ENNReal.ofReal (p * lam ^ (p - 1)) := by
            rw [hdiv_pow]
            gcongr
        _ = ENNReal.ofReal ((4 * Real.pi)⁻¹ * (lam / 2) ^ (-α) * (lam / 2) ^ ((1 - r) * (α - 1)) *
              (p * lam ^ (p - 1))) * ∫⁻ y, g1 y := by
            have hof : ENNReal.ofReal ((4 * Real.pi)⁻¹ * (lam / 2) ^ (-α) *
                (lam / 2) ^ ((1 - r) * (α - 1)) * (p * lam ^ (p - 1))) =
                ENNReal.ofReal (4 * Real.pi)⁻¹ * ENNReal.ofReal ((lam / 2) ^ (-α)) *
                ENNReal.ofReal ((lam / 2) ^ ((1 - r) * (α - 1))) * ENNReal.ofReal (p * lam ^ (p - 1)) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
            rw [hof]; ring
        _ = ENNReal.ofReal (p * (4 * Real.pi)⁻¹ * 2 ^ (α + (r - 1) * (α - 1))) *
              (ENNReal.ofReal (lam ^ (r - 2)) * ∫⁻ y, g1 y) := by
            rw [hcomb_real, ENNReal.ofReal_mul (by positivity), mul_assoc]
        _ = ENNReal.ofReal (p * (4 * Real.pi)⁻¹ * 2 ^ (α + (r - 1) * (α - 1))) *
              ∫⁻ y, indicator S (fun y => g y * ENNReal.ofReal (lam ^ (r - 2))) y := by
            congr 1
            rw [← lintegral_const_mul _ hg1]
            refine lintegral_congr fun y => ?_
            by_cases hy : y ∈ S <;> simp [g1, hy, mul_comm]
    have hton_meas : Measurable (fun z : ℝ × Space d =>
        indicator {z : ℝ × Space d | ENNReal.ofReal (z.1 / 2) < g z.2}
          (fun z => g z.2 * ENNReal.ofReal (z.1 ^ (r - 2))) z) :=
      ((hg.comp measurable_snd).mul
        (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _))).indicator
        (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_fst.div_const 2))
          (hg.comp measurable_snd))
    have hga_lt_top : ∀ᵐ y ∂volume, g y ≠ ⊤ := by
      have h1 : ∀ᵐ y ∂volume, (g y) ^ r < ⊤ := ae_lt_top (hg.pow_const r) (by rw [hgr_eq]; exact ENNReal.one_ne_top)
      filter_upwards [h1] with y hy htop
      rw [htop, ENNReal.top_rpow_of_pos hr_pos] at hy
      exact lt_irrefl ⊤ hy
    have hinner_y : ∀ᵐ y ∂volume,
        (∫⁻ lam : ℝ in Ioi 0,
          indicator {z : ℝ × Space d | ENNReal.ofReal (z.1 / 2) < g z.2}
            (fun z => g z.2 * ENNReal.ofReal (z.1 ^ (r - 2))) (lam, y)) =
        ENNReal.ofReal (2 ^ (r - 1) / (r - 1)) * (g y) ^ r := by
      filter_upwards [hga_lt_top] with y hyT
      by_cases hy0 : g y = 0
      · rw [hy0, ENNReal.zero_rpow_of_pos hr_pos, mul_zero]
        refine (lintegral_eq_zero_iff' ?_).mpr (ae_of_all _ fun lam => ?_)
        · exact (hton_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable
        · simp [indicator, hy0]
      · have hyr_pos : 0 < (g y).toReal := ENNReal.toReal_pos hy0 hyT
        have hy_eq : g y = ENNReal.ofReal (g y).toReal := (ENNReal.ofReal_toReal hyT).symm
        have hrew : (fun lam : ℝ =>
            indicator {z : ℝ × Space d | ENNReal.ofReal (z.1 / 2) < g z.2}
              (fun z => g z.2 * ENNReal.ofReal (z.1 ^ (r - 2))) (lam, y)) =
            indicator {lam : ℝ | ENNReal.ofReal (lam / 2) < g y}
              (fun lam => g y * ENNReal.ofReal (lam ^ (r - 2))) := by
          funext lam; by_cases h : ENNReal.ofReal (lam / 2) < g y <;> simp [indicator, h]
        have hset : Ioi (0 : ℝ) ∩ {lam : ℝ | ENNReal.ofReal (lam / 2) < g y} =
            Ioo 0 (2 * (g y).toReal) := by
          ext lam
          simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo]
          constructor
          · rintro ⟨hl0, hlt⟩
            rw [hy_eq] at hlt
            have := (ENNReal.ofReal_lt_ofReal_iff hyr_pos).mp hlt
            exact ⟨hl0, by linarith⟩
          · rintro ⟨hl0, hlt⟩
            rw [hy_eq]
            exact ⟨hl0, (ENNReal.ofReal_lt_ofReal_iff hyr_pos).mpr (by linarith)⟩
        have hms : MeasurableSet {lam : ℝ | ENNReal.ofReal (lam / 2) < g y} :=
          measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_id.div_const 2)) measurable_const
        have hmt : Measurable (fun lam : ℝ => ENNReal.ofReal (lam ^ (r - 2))) :=
          ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
        rw [hrew, lintegral_indicator hms, Measure.restrict_restrict hms,
          Set.inter_comm, hset, lintegral_const_mul _ hmt]
        have hpow_int : ∫⁻ lam in Ioo 0 (2 * (g y).toReal), ENNReal.ofReal (lam ^ (r - 2)) =
            ENNReal.ofReal ((2 * (g y).toReal) ^ (r - 1) / (r - 1)) := by
          have := lintegral_rpow_Ioo (a := 2 * (g y).toReal) (c := r - 1) (by positivity) hr1_pos
          have hr2 : r - 1 - 1 = r - 2 := by ring
          rwa [hr2] at this
        rw [hpow_int, hy_eq, ENNReal.toReal_ofReal hyr_pos.le,
          ← ENNReal.ofReal_mul hyr_pos.le,
          ENNReal.ofReal_rpow_of_pos hyr_pos, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow zero_le_two hyr_pos.le]
        have hgr : (g y).toReal * (g y).toReal ^ (r - 1) = (g y).toReal ^ r := by
          conv_lhs => arg 1; rw [← Real.rpow_one (g y).toReal]
          rw [← Real.rpow_add hyr_pos]; congr 1; ring
        calc (g y).toReal * (2 ^ (r - 1) * (g y).toReal ^ (r - 1) / (r - 1))
            = (2 ^ (r - 1) / (r - 1)) * ((g y).toReal * (g y).toReal ^ (r - 1)) := by ring
          _ = 2 ^ (r - 1) / (r - 1) * (g y).toReal ^ r := by rw [hgr]
    calc ∫⁻ lam in Ioi (0 : ℝ), μ {z | ENNReal.ofReal lam < hIE d g z} * ENNReal.ofReal (p * lam ^ (p - 1))
        ≤ ∫⁻ lam in Ioi (0 : ℝ),
            ENNReal.ofReal (p * (4 * Real.pi)⁻¹ * 2 ^ (α + (r - 1) * (α - 1))) *
              ∫⁻ y, indicator {z : ℝ × Space d | ENNReal.ofReal (z.1 / 2) < g z.2}
                (fun z => g z.2 * ENNReal.ofReal (z.1 ^ (r - 2))) (lam, y) := by
          refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun lam hlam => ?_)
          have h1 := hstep_lam lam hlam
          convert h1 using 2
          refine lintegral_congr fun y => ?_
          by_cases h : ENNReal.ofReal (lam / 2) < g y <;> simp [indicator, h]
      _ = ENNReal.ofReal (p * (4 * Real.pi)⁻¹ * 2 ^ (α + (r - 1) * (α - 1))) *
            ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ y,
              indicator {z : ℝ × Space d | ENNReal.ofReal (z.1 / 2) < g z.2}
                (fun z => g z.2 * ENNReal.ofReal (z.1 ^ (r - 2))) (lam, y) :=
          lintegral_const_mul _ (hton_meas.lintegral_prod_right')
      _ = ENNReal.ofReal (p * (4 * Real.pi)⁻¹ * 2 ^ (α + (r - 1) * (α - 1))) *
            ∫⁻ y, ∫⁻ lam in Ioi (0 : ℝ),
              indicator {z : ℝ × Space d | ENNReal.ofReal (z.1 / 2) < g z.2}
                (fun z => g z.2 * ENNReal.ofReal (z.1 ^ (r - 2))) (lam, y) := by
          rw [lintegral_lintegral_swap hton_meas.aemeasurable]
      _ = ENNReal.ofReal (p * (4 * Real.pi)⁻¹ * 2 ^ (α + (r - 1) * (α - 1))) *
            ∫⁻ y, ENNReal.ofReal (2 ^ (r - 1) / (r - 1)) * (g y) ^ r := by
          rw [lintegral_congr_ae hinner_y]
      _ = ENNReal.ofReal (p * (4 * Real.pi)⁻¹ * 2 ^ (α + (r - 1) * (α - 1))) *
            (ENNReal.ofReal (2 ^ (r - 1) / (r - 1)) * 1) := by
          have hmg : Measurable (fun y => (g y) ^ r) := hg.pow_const r
          rw [lintegral_const_mul _ hmg, hgr_eq]
      _ = ENNReal.ofReal (C_real ^ p) := by
          rw [mul_one, ← ENNReal.ofReal_mul (by positivity), hCp]
          congr 1
          have h2 : (2 : ℝ) ^ (α + (r - 1) * (α - 1)) * 2 ^ (r - 1) = 2 ^ (α + (r - 1) * α) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
          calc p * (4 * Real.pi)⁻¹ * 2 ^ (α + (r - 1) * (α - 1)) * (2 ^ (r - 1) / (r - 1))
              = p * (4 * Real.pi)⁻¹ * (2 ^ (α + (r - 1) * (α - 1)) * 2 ^ (r - 1)) / (r - 1) := by ring
            _ = p * (4 * Real.pi)⁻¹ * 2 ^ (α + (r - 1) * α) / (r - 1) := by rw [h2]
  have hf_eq : f = fun y => N * g y := by
    funext y
    dsimp only [g]
    rw [← mul_assoc, ENNReal.mul_inv_cancel hN0 hNT, one_mul]
  have hT_scale : ∀ z, hIE d f z = N * hIE d g z := fun z => by
    conv_lhs => rw [hf_eq]
    exact heatInitE_const_mul d N hg z
  have hpow_scale : ∫⁻ z in univ ×ˢ Ioi (0 : ℝ), (hIE d f z) ^ p =
      N ^ p * ∫⁻ z in univ ×ˢ Ioi (0 : ℝ), (hIE d g z) ^ p := by
    have hrew : (fun z => (hIE d f z) ^ p) = fun z => N ^ p * (hIE d g z) ^ p := by
      funext z; rw [hT_scale z, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    rw [hrew, lintegral_const_mul _ ((mhIE d hg).pow_const p)]
  rw [hpow_scale, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  calc (∫⁻ z in univ ×ˢ Ioi (0 : ℝ), (hIE d g z) ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal (C_real ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hnorm_bound (by positivity)
    _ = ENNReal.ofReal C_real := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hC_pos.le,
          mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ = (C_nn : ℝ≥0∞) := by
        exact ENNReal.ofReal_eq_coe_nnreal hC_pos.le
lemma heatInitE_subcritical {d : ℕ} {T r p : ℝ} (hT : 0 < T)
    (hr : 1 ≤ r) (hrp : r ≤ p) (hsub : (d : ℝ) / r < ((d : ℝ) + 2) / p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : Space d → ℝ≥0∞}, Measurable f →
      (∫⁻ z in univ ×ˢ Ioo 0 T, (hIE d f z) ^ p) ^ (1 / p) ≤
        (C : ℝ≥0∞) * (∫⁻ y, (f y) ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p := by linarith
  have hinv_le : 1 / p ≤ 1 / r := one_div_le_one_div_of_le hr0 hrp
  have hinv_s_pos : 0 < 1 + 1 / p - 1 / r := by
    have : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
    have : 0 < 1 / p := by positivity
    linarith
  let s : ℝ := 1 / (1 + 1 / p - 1 / r)
  have hs0 : 0 < s := by positivity
  have hs1 : 1 ≤ s := by
    dsimp only [s]; rw [one_le_div hinv_s_pos]; linarith
  have hrel : 1 / p + 1 = 1 / r + 1 / s := by
    dsimp only [s]; rw [one_div_one_div]; ring
  let c : ℝ := 1 - (d : ℝ) / 2 * (p / r - 1)
  have hc_pos : 0 < c := by
    dsimp only [c]
    have h1 : (d : ℝ) * p / r < (d : ℝ) + 2 := by
      have := mul_lt_mul_of_pos_right hsub hp0
      rw [div_mul_cancel₀ _ hp0.ne', div_mul_eq_mul_div] at this
      linarith
    have h2 : (d : ℝ) * (p / r - 1) < 2 := by
      have : (d : ℝ) * (p / r - 1) = (d : ℝ) * p / r - (d : ℝ) := by ring
      linarith
    linarith
  let A : ℝ := s ^ (-(d : ℝ) / 2 * (p / s)) * (4 * Real.pi) ^ (-(d : ℝ) / 2 * (p / r - 1))
  have hA_pos : 0 < A := by positivity
  let C_real : ℝ := (A * (T ^ c / c)) ^ (1 / p)
  have hC_pos : 0 < C_real := by positivity
  let C_nn : ℝ≥0 := ⟨C_real, hC_pos.le⟩
  refine ⟨C_nn, hC_pos, ?_⟩
  intro f hf
  have hslice : ∀ t ∈ Ioo (0 : ℝ) T,
      ∫⁻ x : Space d, (hIE d f (x, t)) ^ p ≤
        ENNReal.ofReal (A * t ^ (c - 1)) * (∫⁻ y, (f y) ^ r) ^ (p / r) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hY := lintegral_conv_young (volume : Measure (Space d))
      (measurable_heatKernelE_space d t) hf (le_trans hr hrp) hr hs1 hrel
    have hYp := ENNReal.rpow_le_rpow hY hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_eq_div, one_div_mul_eq_div] at hYp
    refine hYp.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
    rw [lhKEp d ht0 hs0,
      ENNReal.ofReal_rpow_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    have hs_sub : (s - 1) * (p / s) = p / r - 1 := by
      have h1s : 1 / s = 1 + 1 / p - 1 / r := by dsimp only [s]; rw [one_div_one_div]
      have hs_eq : (s - 1) / s = 1 / r - 1 / p := by
        have : (s - 1) / s = 1 - 1 / s := by field_simp [hs0.ne']
        linarith
      calc (s - 1) * (p / s) = ((s - 1) / s) * p := by ring
        _ = (1 / r - 1 / p) * p := by rw [hs_eq]
        _ = p / r - 1 := by field_simp [hr0.ne', hp0.ne']
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hs0.le, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by positivity) ht0.le]
    have hpow_exp : -(d : ℝ) / 2 * (s - 1) * (p / s) = -(d : ℝ) / 2 * (p / r - 1) := by
      rw [mul_assoc, hs_sub]
    have hc1 : c - 1 = -(d : ℝ) / 2 * (p / r - 1) := by dsimp only [c]; ring
    rw [hpow_exp, ← hc1]
    dsimp only [A]
    rw [← hc1]
    ring
  have hint_Q : ∫⁻ z in univ ×ˢ Ioo 0 T, (hIE d f z) ^ p ≤
      ENNReal.ofReal (A * (T ^ c / c)) * (∫⁻ y, (f y) ^ r) ^ (p / r) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod_symm _ ((mhIE d hf).pow_const p).aemeasurable]
    calc ∫⁻ t in Ioo 0 T, ∫⁻ x : Space d, (hIE d f (x, t)) ^ p
        ≤ ∫⁻ t in Ioo 0 T, ENNReal.ofReal (A * t ^ (c - 1)) * (∫⁻ y, (f y) ^ r) ^ (p / r) :=
          setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hslice)
      _ = (∫⁻ t in Ioo 0 T, ENNReal.ofReal (A * t ^ (c - 1))) * (∫⁻ y, (f y) ^ r) ^ (p / r) :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp
            (measurable_const.mul (measurable_id.pow_const _)))
      _ = ENNReal.ofReal (A * (T ^ c / c)) * (∫⁻ y, (f y) ^ r) ^ (p / r) := by
          congr 1
          have hrew : (fun t : ℝ => ENNReal.ofReal (A * t ^ (c - 1))) =
              fun t : ℝ => ENNReal.ofReal A * ENNReal.ofReal (t ^ (c - 1)) := by
            funext t; exact ENNReal.ofReal_mul hA_pos.le
          have hmt : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (c - 1))) :=
            ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
          rw [hrew, lintegral_const_mul _ hmt,
            lintegral_rpow_Ioo hT hc_pos, ← ENNReal.ofReal_mul hA_pos.le]
  calc (∫⁻ z in univ ×ˢ Ioo 0 T, (hIE d f z) ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal (A * (T ^ c / c)) * (∫⁻ y, (f y) ^ r) ^ (p / r)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint_Q (by positivity)
    _ = (C_nn : ℝ≥0∞) * (∫⁻ y, (f y) ^ r) ^ (1 / r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ENNReal.ofReal_rpow_of_pos (by positivity)]
        congr 1
        · dsimp only [C_nn, C_real]
          exact ENNReal.ofReal_eq_coe_nnreal hC_pos.le
        · congr 1; field_simp [hp0.ne', hr0.ne']
local instance spaceTime_isAddLeftInvariant (d : ℕ) :
    (volume : Measure (Space d × ℝ)).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance
local instance spaceTime_isAddRightInvariant (d : ℕ) :
    (volume : Measure (Space d × ℝ)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance
local instance spaceTime_isNegInvariant (d : ℕ) :
    (volume : Measure (Space d × ℝ)).IsNegInvariant := by
  rw [Measure.volume_eq_prod]
  constructor
  change Measure.map (Neg.neg : Space d × ℝ → Space d × ℝ) (volume.prod volume) = volume.prod volume
  have hneg : (Neg.neg : Space d × ℝ → Space d × ℝ) = Prod.map Neg.neg Neg.neg := rfl
  rw [hneg, ← Measure.map_prod_map _ _ measurable_neg measurable_neg,
    Measure.map_neg_eq_self, Measure.map_neg_eq_self]
noncomputable def hPE (d : ℕ) (g : Space d × ℝ → ℝ≥0∞) (z : Space d × ℝ) : ℝ≥0∞ :=
  ∫⁻ w : Space d × ℝ, hKE d (z.1 - w.1) (z.2 - w.2) * g w
noncomputable def hKT (d : ℕ) (T : ℝ) (z : Space d × ℝ) : ℝ≥0∞ :=
  if z.2 < T then hKE d z.1 z.2 else 0
noncomputable def heatKernelTail (d : ℕ) (R : ℝ) (z : Space d × ℝ) : ℝ≥0∞ :=
  if R < z.2 then hKE d z.1 z.2 else 0
noncomputable def heatKernelHead (d : ℕ) (R : ℝ) (z : Space d × ℝ) : ℝ≥0∞ :=
  if z.2 ≤ R then hKE d z.1 z.2 else 0
lemma measurable_heatKernelTrunc (d : ℕ) (T : ℝ) : Measurable (hKT d T) :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_const)
    (measurable_heatKernelE d) measurable_const
lemma measurable_heatKernelTail (d : ℕ) (R : ℝ) : Measurable (heatKernelTail d R) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (measurable_heatKernelE d) measurable_const
lemma measurable_heatKernelHead (d : ℕ) (R : ℝ) : Measurable (heatKernelHead d R) :=
  Measurable.ite (measurableSet_le measurable_snd measurable_const)
    (measurable_heatKernelE d) measurable_const
lemma mhPE (d : ℕ) {g : Space d × ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (hPE d g) := by
  unfold hPE
  have hm : Measurable (fun p : (Space d × ℝ) × (Space d × ℝ) =>
      hKE d (p.1.1 - p.2.1) (p.1.2 - p.2.2) * g p.2) :=
    ((measurable_heatKernelE d).comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)
  exact hm.lintegral_prod_right'
lemma heatPotE_mono (d : ℕ) {g₁ g₂ : Space d × ℝ → ℝ≥0∞} (h : ∀ w, g₁ w ≤ g₂ w) (z : Space d × ℝ) :
    hPE d g₁ z ≤ hPE d g₂ z :=
  lintegral_mono fun w => mul_le_mul_of_nonneg_left (h w) zero_le
lemma heatPotE_add (d : ℕ) {g₁ g₂ : Space d × ℝ → ℝ≥0∞} (hg₁ : Measurable g₁) (z : Space d × ℝ) :
    hPE d (fun w => g₁ w + g₂ w) z = hPE d g₁ z + hPE d g₂ z := by
  unfold hPE
  simp_rw [mul_add]
  exact lintegral_add_left
    (((measurable_heatKernelE d).comp (measurable_const.sub measurable_id)).mul hg₁) _
lemma heatPotE_const_mul (d : ℕ) (c : ℝ≥0∞) {g : Space d × ℝ → ℝ≥0∞} (hg : Measurable g)
    (z : Space d × ℝ) :
    hPE d (fun w => c * g w) z = c * hPE d g z := by
  unfold hPE
  have hrew : (fun w => hKE d (z.1 - w.1) (z.2 - w.2) * (c * g w)) =
      fun w => c * (hKE d (z.1 - w.1) (z.2 - w.2) * g w) := by
    funext w; ring
  have hmg : Measurable (fun w : Space d × ℝ => hKE d (z.1 - w.1) (z.2 - w.2) * g w) :=
    ((measurable_heatKernelE d).comp (measurable_const.sub measurable_id)).mul hg
  rw [hrew, lintegral_const_mul c hmg]
lemma lintegral_heatKernelTrunc_rpow (d : ℕ) {T s : ℝ} (hT : 0 < T) (hs : 0 < s)
    (hc : 0 < 1 - (d : ℝ) / 2 * (s - 1)) :
    ∫⁻ z : Space d × ℝ, (hKT d T z) ^ s =
      ENNReal.ofReal (s ^ (-(d : ℝ) / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2 * (s - 1)) *
        (T ^ (1 - (d : ℝ) / 2 * (s - 1)) / (1 - (d : ℝ) / 2 * (s - 1)))) := by
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ ((measurable_heatKernelTrunc d T).pow_const s).aemeasurable]
  let c : ℝ := 1 - (d : ℝ) / 2 * (s - 1)
  have houter : (fun t : ℝ => ∫⁻ x : Space d, (hKT d T (x, t)) ^ s) =
      indicator (Ioo 0 T) (fun t =>
        ENNReal.ofReal (s ^ (-(d : ℝ) / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2 * (s - 1))) *
          ENNReal.ofReal (t ^ (c - 1))) := by
    funext t
    by_cases ht : t ∈ Ioo 0 T
    · simp only [indicator_of_mem ht, hKT, ht.2, ↓reduceIte]
      rw [lhKEp d ht.1 hs, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) ht.1.le]
      have hc1 : c - 1 = -(d : ℝ) / 2 * (s - 1) := by dsimp only [c]; ring
      rw [hc1]; ring
    · rw [indicator_of_notMem ht]
      have h0 : ∀ x : Space d, (hKT d T (x, t)) ^ s = 0 := fun x => by
        unfold hKT
        split_ifs with hlt
        · have ht0 : t ≤ 0 := by
            by_contra hpos; push Not at hpos; exact ht ⟨hpos, hlt⟩
          rw [heatKernelE_of_le_zero d x ht0, ENNReal.zero_rpow_of_pos hs]
        · rw [ENNReal.zero_rpow_of_pos hs]
      simp [h0]
  have hmt : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (c - 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  rw [houter, lintegral_indicator measurableSet_Ioo,
    lintegral_const_mul _ hmt,
    lintegral_rpow_Ioo hT hc, ← ENNReal.ofReal_mul (by positivity)]
lemma lintegral_heatKernelHead_eq (d : ℕ) {R : ℝ} (_hR : 0 < R) :
    ∫⁻ z : Space d × ℝ, heatKernelHead d R z = ENNReal.ofReal R := by
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ (measurable_heatKernelHead d R).aemeasurable]
  have houter : (fun t : ℝ => ∫⁻ x : Space d, heatKernelHead d R (x, t)) =
      indicator (Ioc 0 R) (fun _ => (1 : ℝ≥0∞)) := by
    funext t
    by_cases ht : t ∈ Ioc 0 R
    · simp only [indicator_of_mem ht, heatKernelHead, ht.2, ↓reduceIte]
      exact lhKE1 d ht.1
    · rw [indicator_of_notMem ht]
      have h0 : ∀ x : Space d, heatKernelHead d R (x, t) = 0 := fun x => by
        unfold heatKernelHead
        split_ifs with hle
        · have ht0 : t ≤ 0 := by
            by_contra hpos; push Not at hpos; exact ht ⟨hpos, hle⟩
          exact heatKernelE_of_le_zero d x ht0
        · rfl
      simp [h0]
  rw [houter, lintegral_indicator measurableSet_Ioc, setLIntegral_one, Real.volume_Ioc, sub_zero]
lemma lintegral_heatKernelTail_rpow (d : ℕ) {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    (hc : 0 < (d : ℝ) / 2 * (s - 1) - 1) :
    ∫⁻ z : Space d × ℝ, (heatKernelTail d R z) ^ s =
      ENNReal.ofReal (s ^ (-(d : ℝ) / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2 * (s - 1)) *
        (R ^ (-((d : ℝ) / 2 * (s - 1) - 1)) / ((d : ℝ) / 2 * (s - 1) - 1))) := by
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ ((measurable_heatKernelTail d R).pow_const s).aemeasurable]
  let c : ℝ := (d : ℝ) / 2 * (s - 1) - 1
  have houter : (fun t : ℝ => ∫⁻ x : Space d, (heatKernelTail d R (x, t)) ^ s) =
      indicator (Ioi R) (fun t =>
        ENNReal.ofReal (s ^ (-(d : ℝ) / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2 * (s - 1))) *
          ENNReal.ofReal (t ^ (-c - 1))) := by
    funext t
    by_cases ht : t ∈ Ioi R
    · have htR : R < t := ht
      have ht0 : 0 < t := lt_trans hR htR
      simp only [indicator_of_mem ht, heatKernelTail, htR, ↓reduceIte]
      rw [lhKEp d ht0 hs, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) ht0.le]
      have hc1 : -c - 1 = -(d : ℝ) / 2 * (s - 1) := by dsimp only [c]; ring
      rw [hc1]; ring
    · rw [indicator_of_notMem ht]
      have htR : ¬ R < t := ht
      have h0 : ∀ x : Space d, (heatKernelTail d R (x, t)) ^ s = 0 := fun x => by
        unfold heatKernelTail
        simp only [htR, ↓reduceIte, ENNReal.zero_rpow_of_pos hs]
      simp [h0]
  have hmt : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (-c - 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  rw [houter, lintegral_indicator measurableSet_Ioi,
    lintegral_const_mul _ hmt,
    lintegral_rpow_Ioi hR hc, ← ENNReal.ofReal_mul (by positivity)]
lemma heatPotE_eq_trunc_conv (d : ℕ) {T : ℝ} {g : Space d × ℝ → ℝ≥0∞}
    (hsupp : ∀ w, w.2 ≤ 0 → g w = 0) {z : Space d × ℝ} (hz : z.2 < T) :
    hPE d g z = ∫⁻ w : Space d × ℝ, hKT d T (z - w) * g w := by
  unfold hPE hKT
  refine lintegral_congr fun w => ?_
  by_cases hw : w.2 ≤ 0
  · simp [hsupp w hw]
  · push Not at hw
    have hlt : z.2 - w.2 < T := by linarith
    simp [hlt]
lemma heatPotE_weak_type {d : ℕ} (hd : 1 ≤ d) {q p : ℝ} (hq1 : 1 ≤ q)
    (hq_lt : q < ((d : ℝ) + 2) / 2)
    (hrel : 1 / p = 1 / q - 2 / ((d : ℝ) + 2)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {g : Space d × ℝ → ℝ≥0∞}, Measurable g → ∀ {lam : ℝ}, 0 < lam →
      volume {z : Space d × ℝ | ENNReal.ofReal lam < hPE d g z} ≤
        (C : ℝ≥0∞) * (((∫⁻ w, (g w) ^ q) ^ (1 / q)) / ENNReal.ofReal lam) ^ p := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hq0 : 0 < q := by linarith
  have hpinv_pos : 0 < 1 / p := by
    rw [hrel, sub_pos]
    have h1 : 2 / ((d : ℝ) + 2) = 1 / (((d : ℝ) + 2) / 2) := by field_simp [hd2_pos.ne']
    rw [h1]
    exact one_div_lt_one_div_of_lt hq0 hq_lt
  have hp0 : 0 < p := by
    by_contra hle
    simp only [not_lt] at hle
    have : 1 / p ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hle
    linarith
  obtain ⟨M, hM_pos, htail_bd⟩ :
      ∃ M : ℝ, 0 < M ∧ ∀ {R : ℝ} (_ : 0 < R) {g : Space d × ℝ → ℝ≥0∞}, Measurable g →
        ∀ z : Space d × ℝ,
          ∫⁻ w, heatKernelTail d R (z - w) * g w ≤
            ENNReal.ofReal (M * R ^ (-((d : ℝ) + 2) / (2 * p))) * (∫⁻ w, (g w) ^ q) ^ (1 / q) := by
    by_cases hq_eq : q = 1
    · subst hq_eq
      refine ⟨(4 * Real.pi) ^ (-(d : ℝ) / 2), by positivity, fun {R} hR {g} _ z => ?_⟩
      have hexp : -((d : ℝ) + 2) / (2 * p) = -(d : ℝ) / 2 := by
        have h1p : 1 / p = (d : ℝ) / ((d : ℝ) + 2) := by
          rw [hrel]; field_simp [hd2_pos.ne']; ring
        have hp_eq : p = ((d : ℝ) + 2) / (d : ℝ) := by
          have := congrArg (·⁻¹) h1p
          simpa [one_div] using this
        rw [hp_eq]; field_simp [hd_pos.ne', hd2_pos.ne']
      rw [hexp, one_div_one, ENNReal.rpow_one]
      have hpt : ∀ w, heatKernelTail d R (z - w) * g w ≤
          ENNReal.ofReal ((4 * Real.pi * R) ^ (-(d : ℝ) / 2)) * g w := fun w => by
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        unfold heatKernelTail
        split_ifs with hlt
        · change R < z.2 - w.2 at hlt
          have ht_pos : 0 < z.2 - w.2 := lt_trans hR hlt
          have hle_mul : 4 * Real.pi * R ≤ 4 * Real.pi * (z.2 - w.2) :=
            mul_le_mul_of_nonneg_left hlt.le (by positivity)
          exact (hKE_le d (z.1 - w.1) ht_pos).trans (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_nonpos (by positivity) hle_mul (by linarith)))
        · exact zero_le
      calc ∫⁻ w, heatKernelTail d R (z - w) * g w
          ≤ ∫⁻ w, ENNReal.ofReal ((4 * Real.pi * R) ^ (-(d : ℝ) / 2)) * g w := lintegral_mono hpt
        _ = ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * R ^ (-(d : ℝ) / 2)) * ∫⁻ w, g w := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Real.mul_rpow (by positivity) hR.le]
        _ = ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * R ^ (-(d : ℝ) / 2)) *
              ∫⁻ w, (g w) ^ (1 : ℝ) := by simp only [ENNReal.rpow_one]
    · have hq_gt : 1 < q := lt_of_le_of_ne hq1 (Ne.symm hq_eq)
      let q' : ℝ := q / (q - 1)
      have hconj : q'.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        have hqm1 : 0 < q - 1 := by linarith
        refine ⟨?_, ?_⟩
        · dsimp only [q']; rw [one_lt_div hqm1]; linarith
        · dsimp only [q']; field_simp [hq0.ne', hqm1.ne']; ring
      have hq'0 : 0 < q' := hconj.pos
      have hc_pos : 0 < (d : ℝ) / 2 * (q' - 1) - 1 := by
        have hq'm1 : q' - 1 = 1 / (q - 1) := by
          dsimp only [q']; have : q - 1 ≠ 0 := by linarith
          field_simp [this]; ring
        rw [hq'm1, sub_pos, mul_one_div, one_lt_div (by linarith)]
        linarith
      let M0 : ℝ := (q' ^ (-(d : ℝ) / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2 * (q' - 1)) /
          ((d : ℝ) / 2 * (q' - 1) - 1)) ^ (1 / q')
      refine ⟨M0, by positivity, fun {R} hR {g} hg z => ?_⟩
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (Space d × ℝ)) hconj
        (f := fun w => heatKernelTail d R (z - w)) (g := g)
        ((measurable_heatKernelTail d R).comp (measurable_const.sub measurable_id)).aemeasurable
        hg.aemeasurable
      refine hH.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
      have hsub_eq : ∫⁻ w, (heatKernelTail d R (z - w)) ^ q' =
          ∫⁻ w, (heatKernelTail d R w) ^ q' :=
        lintegral_sub_left_eq_self (fun w => (heatKernelTail d R w) ^ q') z
      rw [hsub_eq, lintegral_heatKernelTail_rpow d hR hq'0 hc_pos,
        ENNReal.ofReal_rpow_of_pos (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      apply le_of_eq
      have hexp : -((d : ℝ) / 2 * (q' - 1) - 1) * (1 / q') = -((d : ℝ) + 2) / (2 * p) := by
        have hq'm1 : (q' - 1) / q' = 1 / q := by
          dsimp only [q']
          have : q - 1 ≠ 0 := by linarith
          field_simp [hq0.ne', this]; ring
        have h1q' : 1 / q' = 1 - 1 / q := by
          have := hconj.inv_add_inv_eq_one; simp only [one_div]; linarith
        have hL : -((d : ℝ) / 2 * (q' - 1) - 1) * (1 / q') = 1 - ((d : ℝ) + 2) / (2 * q) := by
          have : -((d : ℝ) / 2 * (q' - 1) - 1) * (1 / q') =
              1 / q' - (d : ℝ) / 2 * ((q' - 1) / q') := by ring
          rw [this, hq'm1, h1q']; ring
        rw [hL]
        have : 1 / q = 1 / p + 2 / ((d : ℝ) + 2) := by linarith
        calc 1 - ((d : ℝ) + 2) / (2 * q)
            = 1 - ((d : ℝ) + 2) / 2 * (1 / q) := by ring
          _ = 1 - ((d : ℝ) + 2) / 2 * (1 / p + 2 / ((d : ℝ) + 2)) := by rw [this]
          _ = -((d : ℝ) + 2) / (2 * p) := by field_simp [hp0.ne', hd2_pos.ne']; ring
      have hrearr : q' ^ (-(d : ℝ) / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2 * (q' - 1)) *
          (R ^ (-((d : ℝ) / 2 * (q' - 1) - 1)) / ((d : ℝ) / 2 * (q' - 1) - 1)) =
          (q' ^ (-(d : ℝ) / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2 * (q' - 1)) /
            ((d : ℝ) / 2 * (q' - 1) - 1)) * R ^ (-((d : ℝ) / 2 * (q' - 1) - 1)) := by ring
      rw [hrearr, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR.le, hexp]
  let C_real : ℝ := 2 ^ q * (2 * M) ^ (2 * p * q / ((d : ℝ) + 2))
  have hC_pos : 0 < C_real := by positivity
  let C_nn : ℝ≥0 := ⟨C_real, hC_pos.le⟩
  refine ⟨C_nn, hC_pos, ?_⟩
  intro g hg lam hlam
  set N := (∫⁻ w, (g w) ^ q) ^ (1 / q)
  by_cases hN0 : N = 0
  · have hpow0 : ∫⁻ w, (g w) ^ q = 0 := by
      have h := congrArg (· ^ q) hN0
      dsimp only [N] at h
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
        ENNReal.zero_rpow_of_pos hq0] at h
      exact h
    have hgz : ∀ᵐ w ∂volume, g w = 0 := by
      filter_upwards [(lintegral_eq_zero_iff (hg.pow_const q)).mp hpow0] with w hw
      rcases ENNReal.rpow_eq_zero_iff.mp hw with ⟨h0, _⟩ | ⟨_, hneg⟩
      · exact h0
      · linarith
    have hzero : ∀ z, hPE d g z = 0 := fun z => by
      unfold hPE
      refine (lintegral_eq_zero_iff' (((measurable_heatKernelE d).comp
        (measurable_const.sub measurable_id)).mul hg).aemeasurable).mpr ?_
      filter_upwards [hgz] with w hw
      simp [hw]
    have hempty : {z | ENNReal.ofReal lam < hPE d g z} = ∅ := by ext z; simp [hzero z]
    rw [hempty, measure_empty]; exact zero_le
  by_cases hNT : N = ⊤
  · rw [hNT, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top,
      ENNReal.top_rpow_of_pos hp0,
      ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp (show (C_nn : ℝ) ≠ 0 from hC_pos.ne')))]
    exact le_top
  have hNr_pos : 0 < N.toReal := ENNReal.toReal_pos hN0 hNT
  have hN_eq : N = ENNReal.ofReal N.toReal := (ENNReal.ofReal_toReal hNT).symm
  let R : ℝ := (2 * M * N.toReal / lam) ^ (2 * p / ((d : ℝ) + 2))
  have hR_pos : 0 < R := by positivity
  have htail_le : ∀ z, ∫⁻ w, heatKernelTail d R (z - w) * g w ≤ ENNReal.ofReal (lam / 2) := by
    intro z
    refine (htail_bd hR_pos hg z).trans ?_
    change ENNReal.ofReal (M * R ^ (-((d : ℝ) + 2) / (2 * p))) * N ≤ ENNReal.ofReal (lam / 2)
    rw [hN_eq, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    dsimp only [R]
    rw [← Real.rpow_mul (by positivity)]
    have hexp : 2 * p / ((d : ℝ) + 2) * (-((d : ℝ) + 2) / (2 * p)) = -1 := by
      field_simp [hp0.ne', hd2_pos.ne']
    rw [hexp, Real.rpow_neg_one]
    field_simp [hM_pos.ne', hNr_pos.ne', hlam.ne']
  have hsplit_K : ∀ z w, hKE d (z.1 - w.1) (z.2 - w.2) =
      heatKernelHead d R (z - w) + heatKernelTail d R (z - w) := fun z w => by
    unfold heatKernelHead heatKernelTail
    simp only [Prod.fst_sub, Prod.snd_sub]
    by_cases h : z.2 - w.2 ≤ R
    · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
    · have hgt : R < z.2 - w.2 := lt_of_not_ge h
      rw [if_neg h, if_pos hgt, zero_add]
  let T0 : Space d × ℝ → ℝ≥0∞ := fun z => ∫⁻ w, heatKernelHead d R (z - w) * g w
  have hT0_meas : Measurable T0 :=
    (((measurable_heatKernelHead d R).comp (measurable_fst.sub measurable_snd)).mul
      (hg.comp measurable_snd)).lintegral_prod_right'
  have hsub : {z | ENNReal.ofReal lam < hPE d g z} ⊆ {z | ENNReal.ofReal (lam / 2) < T0 z} := by
    intro z hz
    have hsum : hPE d g z = T0 z + ∫⁻ w, heatKernelTail d R (z - w) * g w := by
      unfold hPE T0
      have hrew : (fun w => hKE d (z.1 - w.1) (z.2 - w.2) * g w) =
          fun w => heatKernelHead d R (z - w) * g w + heatKernelTail d R (z - w) * g w := by
        funext w; rw [hsplit_K z w, add_mul]
      rw [hrew]
      exact lintegral_add_left
        (((measurable_heatKernelHead d R).comp (measurable_const.sub measurable_id)).mul hg) _
    have h2c : ENNReal.ofReal lam = ENNReal.ofReal (lam / 2) + ENNReal.ofReal (lam / 2) := by
      rw [← ENNReal.ofReal_add (half_pos hlam).le (half_pos hlam).le, add_halves]
    by_contra hle
    have hle' : T0 z ≤ ENNReal.ofReal (lam / 2) := not_lt.mp hle
    have : hPE d g z ≤ ENNReal.ofReal lam := by
      rw [hsum, h2c]; exact add_le_add hle' (htail_le z)
    exact not_lt_of_ge this hz
  have hY := lintegral_conv_young (volume : Measure (Space d × ℝ))
    (measurable_heatKernelHead d R) hg hq1 hq1 le_rfl (by ring)
  simp only [ENNReal.rpow_one, one_div_one, lintegral_heatKernelHead_eq d hR_pos] at hY
  have hYq : ∫⁻ z, (T0 z) ^ q ≤ (ENNReal.ofReal R * N) ^ q := by
    have := ENNReal.rpow_le_rpow hY hq0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at this
    exact this
  have hcheb : volume {z | ENNReal.ofReal (lam / 2) < T0 z} ≤
      (∫⁻ z, (T0 z) ^ q) / (ENNReal.ofReal (lam / 2)) ^ q := by
    have hc_pos : (ENNReal.ofReal (lam / 2)) ^ q ≠ 0 := by
      rw [ENNReal.ofReal_rpow_of_pos (half_pos hlam)]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hc_top : (ENNReal.ofReal (lam / 2)) ^ q ≠ ⊤ := by
      rw [ENNReal.ofReal_rpow_of_pos (half_pos hlam)]; exact ENNReal.ofReal_ne_top
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc_pos) (Or.inl hc_top), mul_comm]
    have hsub_q : {z | ENNReal.ofReal (lam / 2) < T0 z} ⊆
        {z | (ENNReal.ofReal (lam / 2)) ^ q ≤ (T0 z) ^ q} := fun z hz =>
      ENNReal.rpow_le_rpow (le_of_lt hz) hq0.le
    exact (mul_le_mul_of_nonneg_left (measure_mono hsub_q) zero_le).trans
      (mul_meas_ge_le_lintegral₀ (hT0_meas.pow_const q).aemeasurable _)
  calc volume {z | ENNReal.ofReal lam < hPE d g z}
      ≤ volume {z | ENNReal.ofReal (lam / 2) < T0 z} := measure_mono hsub
    _ ≤ (ENNReal.ofReal R * N) ^ q / (ENNReal.ofReal (lam / 2)) ^ q :=
        hcheb.trans (ENNReal.div_le_div_right hYq _)
    _ = (C_nn : ℝ≥0∞) * (N / ENNReal.ofReal lam) ^ p := by
        rw [hN_eq, ← ENNReal.ofReal_mul hR_pos.le,
          ENNReal.ofReal_rpow_of_pos (by positivity),
          ENNReal.ofReal_rpow_of_pos (half_pos hlam),
          ← ENNReal.ofReal_div_of_pos (by positivity),
          ← ENNReal.ofReal_div_of_pos hlam,
          ENNReal.ofReal_rpow_of_pos (by positivity)]
        have hCcoe : (C_nn : ℝ≥0∞) = ENNReal.ofReal C_real :=
          (ENNReal.ofReal_eq_coe_nnreal hC_pos.le).symm
        rw [hCcoe, ← ENNReal.ofReal_mul hC_pos.le]
        congr 1
        dsimp only [C_real, R]
        rw [← Real.div_rpow (by positivity) (half_pos hlam).le]
        have h1 : (2 * M * N.toReal / lam) ^ (2 * p / ((d : ℝ) + 2)) * N.toReal / (lam / 2) =
            2 * (2 * M) ^ (2 * p / ((d : ℝ) + 2)) *
              (N.toReal / lam) ^ (2 * p / ((d : ℝ) + 2) + 1) := by
          have hsplit : (2 * M * N.toReal / lam) = (2 * M) * (N.toReal / lam) := by ring
          rw [hsplit, Real.mul_rpow (by positivity) (by positivity),
            Real.rpow_add (by positivity), Real.rpow_one]
          ring
        rw [h1, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow zero_le_two (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
        have hexp_p : (2 * p / ((d : ℝ) + 2) + 1) * q = p := by
          have h1q : 1 / q = 1 / p + 2 / ((d : ℝ) + 2) := by linarith
          have hmul := congrArg (· * (p * q)) h1q
          have : 1 / q * (p * q) = p := by field_simp [hq0.ne']
          have h2 : (1 / p + 2 / ((d : ℝ) + 2)) * (p * q) = (2 * p / ((d : ℝ) + 2) + 1) * q := by
            field_simp [hp0.ne', hd2_pos.ne']; ring
          linarith
        have hexp_M : 2 * p / ((d : ℝ) + 2) * q = 2 * p * q / ((d : ℝ) + 2) := by ring
        rw [hexp_p, hexp_M]
lemma heatPotE_critical {d : ℕ} (hd : 1 ≤ d) {q p : ℝ} (hq : 1 < q)
    (hrel : 1 / q = 1 / p + 2 / ((d : ℝ) + 2)) (hp_pos : 0 < p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {g : Space d × ℝ → ℝ≥0∞}, Measurable g →
      (∫⁻ z : Space d × ℝ, (hPE d g z) ^ p) ^ (1 / p) ≤
        (C : ℝ≥0∞) * (∫⁻ w : Space d × ℝ, (g w) ^ q) ^ (1 / q) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hq0 : 0 < q := by linarith
  have hq_lt : q < ((d : ℝ) + 2) / 2 := by
    have h1 : 2 / ((d : ℝ) + 2) < 1 / q := by
      have : 0 < 1 / p := by positivity
      linarith
    have h2 : 2 / ((d : ℝ) + 2) = 1 / (((d : ℝ) + 2) / 2) := by field_simp [hd2_pos.ne']
    rw [h2] at h1
    exact (one_div_lt_one_div (by positivity) hq0).mp h1
  let q0 : ℝ := 1
  let p0 : ℝ := ((d : ℝ) + 2) / (d : ℝ)
  have hp0_rel : 1 / p0 = 1 / q0 - 2 / ((d : ℝ) + 2) := by
    dsimp only [q0, p0]; field_simp [hd_pos.ne', hd2_pos.ne']; ring
  have hp0_gt1 : 1 < p0 := by dsimp only [p0]; rw [one_lt_div hd_pos]; linarith
  obtain ⟨C0, hC0_pos, hweak0⟩ := heatPotE_weak_type hd (q := q0) (p := p0)
    le_rfl (by linarith) hp0_rel
  let q1 : ℝ := (q + ((d : ℝ) + 2) / 2) / 2
  have hq_lt_q1 : q < q1 := by dsimp only [q1]; linarith
  have hq1_lt : q1 < ((d : ℝ) + 2) / 2 := by dsimp only [q1]; linarith
  have hq1_gt1 : 1 < q1 := lt_trans hq hq_lt_q1
  have hq1_pos : 0 < q1 := by linarith
  let p1 : ℝ := 1 / (1 / q1 - 2 / ((d : ℝ) + 2))
  have hp1_inv_pos : 0 < 1 / q1 - 2 / ((d : ℝ) + 2) := by
    have h2 : 2 / ((d : ℝ) + 2) = 1 / (((d : ℝ) + 2) / 2) := by field_simp [hd2_pos.ne']
    rw [sub_pos, h2]
    exact one_div_lt_one_div_of_lt hq1_pos hq1_lt
  have hp1_pos : 0 < p1 := by dsimp only [p1]; positivity
  have hp1_rel : 1 / p1 = 1 / q1 - 2 / ((d : ℝ) + 2) := by
    dsimp only [p1]; rw [one_div_one_div]
  have hp1_gt_q1 : q1 < p1 := by
    have : 1 / p1 < 1 / q1 := by linarith [show (0 : ℝ) < 2 / ((d : ℝ) + 2) by positivity]
    exact (one_div_lt_one_div hp1_pos hq1_pos).mp this
  obtain ⟨C1, hC1_pos, hweak1⟩ := heatPotE_weak_type hd (q := q1) (p := p1)
    hq1_gt1.le hq1_lt hp1_rel
  let E0 : ℝ := p / q * (q - 1)
  have hE0_pos : 0 < E0 := by
    dsimp only [E0]
    have : 0 < q - 1 := by linarith
    positivity
  let c1 : ℝ := p / q * (q1 - q)
  have hc1_pos : 0 < c1 := by
    dsimp only [c1]
    have : 0 < q1 - q := by linarith
    positivity
  let K_real : ℝ := p * ((C0 : ℝ) * 2 ^ p0 / E0 + (C1 : ℝ) * 2 ^ p1 / c1)
  have hK_pos : 0 < K_real := by
    have hC0r : (0 : ℝ) < (C0 : ℝ) := hC0_pos
    have hC1r : (0 : ℝ) < (C1 : ℝ) := hC1_pos
    positivity
  let C_real : ℝ := K_real ^ (1 / p)
  have hC_pos : 0 < C_real := by positivity
  let C_nn : ℝ≥0 := ⟨C_real, hC_pos.le⟩
  refine ⟨C_nn, hC_pos, ?_⟩
  intro f hf
  set N := (∫⁻ w, (f w) ^ q) ^ (1 / q)
  by_cases hN0 : N = 0
  · have hpow0 : ∫⁻ w, (f w) ^ q = 0 := by
      have h := congrArg (· ^ q) hN0
      dsimp only [N] at h
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
        ENNReal.zero_rpow_of_pos hq0] at h
      exact h
    have hfz : ∀ᵐ w ∂volume, f w = 0 := by
      filter_upwards [(lintegral_eq_zero_iff (hf.pow_const q)).mp hpow0] with w hw
      rcases ENNReal.rpow_eq_zero_iff.mp hw with ⟨h0, _⟩ | ⟨_, hneg⟩
      · exact h0
      · linarith
    have hzero : ∀ z, hPE d f z = 0 := fun z => by
      unfold hPE
      refine (lintegral_eq_zero_iff' (((measurable_heatKernelE d).comp
        (measurable_const.sub measurable_id)).mul hf).aemeasurable).mpr ?_
      filter_upwards [hfz] with w hw; simp [hw]
    simp only [hzero, ENNReal.zero_rpow_of_pos hp_pos, lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)]
    exact zero_le
  by_cases hNT : N = ⊤
  · rw [hNT, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp (show (C_nn : ℝ) ≠ 0 from hC_pos.ne')))]
    exact le_top
  let g : Space d × ℝ → ℝ≥0∞ := fun w => N⁻¹ * f w
  have hg : Measurable g := measurable_const.mul hf
  have hgq_eq : ∫⁻ w, (g w) ^ q = 1 := by
    have hrew : (fun w => (g w) ^ q) = fun w => (N⁻¹) ^ q * (f w) ^ q := by
      funext w; exact ENNReal.mul_rpow_of_nonneg _ _ hq0.le
    rw [hrew, lintegral_const_mul _ (hf.pow_const q), ENNReal.inv_rpow]
    have hNq : N ^ q = ∫⁻ w, (f w) ^ q := by
      dsimp only [N]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    rw [hNq]
    have hI0 : (∫⁻ w, (f w) ^ q) ≠ 0 := by
      rw [← hNq]; exact fun h => hN0 (by
        rcases ENNReal.rpow_eq_zero_iff.mp h with ⟨h0, _⟩ | ⟨_, hneg⟩
        · exact h0
        · linarith)
    have hIT : (∫⁻ w, (f w) ^ q) ≠ ⊤ := by
      rw [← hNq]; exact ENNReal.rpow_ne_top_of_nonneg hq0.le hNT
    exact ENNReal.inv_mul_cancel hI0 hIT
  have hexp0 : p - 1 - p0 + (p / q) * ((1 - q) * (p0 - 1)) = E0 - 1 := by
    have h1 : 1 / q - 1 = 1 / p - 1 / p0 := by
      have : 1 / p0 = 1 - 2 / ((d : ℝ) + 2) := by simpa [q0] using hp0_rel
      linarith
    have hp0_ne : p0 ≠ 0 := (by linarith : 0 < p0).ne'
    have h2 : p * (1 / q - 1) * (p0 - 1) = p0 - 1 - p + p / p0 := by
      rw [h1]; field_simp [hp_pos.ne', hp0_ne]; ring
    have h3 : p / p0 = p - p / q + 1 := by
      have : 1 / p0 = 1 - 1 / q + 1 / p := by linarith
      calc p / p0 = p * (1 / p0) := by ring
        _ = p * (1 - 1 / q + 1 / p) := by rw [this]
        _ = p - p / q + 1 := by field_simp [hp_pos.ne', hq0.ne']
    have h4 : (p / q) * ((1 - q) * (p0 - 1)) = p * (1 / q - 1) * (p0 - 1) := by
      field_simp [hq0.ne']
    dsimp only [E0]
    have h5 : p / q * (q - 1) = p - p / q := by field_simp [hq0.ne']
    linarith
  have hexp1 : p - 1 - p1 + (p / q) * ((q1 - q) * (p1 / q1 - 1)) = -c1 - 1 := by
    have h1 : 1 / q - 1 / q1 = 1 / p - 1 / p1 := by linarith
    have h2 : p * p1 * (1 / q - 1 / q1) = p1 - p := by
      rw [h1]; field_simp [hp_pos.ne', hp1_pos.ne']
    have h3 : (p / q) * ((q1 - q) * (p1 / q1 - 1)) =
        p * p1 * (1 / q - 1 / q1) - p / q * q1 + p := by
      field_simp [hq0.ne', hq1_pos.ne']; ring
    dsimp only [c1]
    have h4 : p / q * (q1 - q) = p / q * q1 - p := by field_simp [hq0.ne']
    linarith
  have hnorm_bound : ∫⁻ z, (hPE d g z) ^ p ≤ ENNReal.ofReal K_real := by
    rw [lintegral_rpow_layerCake (volume : Measure (Space d × ℝ)) (mhPE d hg) hp_pos]
    let term0 : ℝ → ℝ≥0∞ := fun lam =>
      ENNReal.ofReal (p * (C0 : ℝ) * 2 ^ p0) *
        ∫⁻ w, indicator {w : Space d × ℝ | ENNReal.ofReal (lam ^ (p / q)) < g w}
          (fun w => g w * ENNReal.ofReal (lam ^ (E0 - 1))) w
    let term1 : ℝ → ℝ≥0∞ := fun lam =>
      ENNReal.ofReal (p * (C1 : ℝ) * 2 ^ p1) *
        ∫⁻ w, indicator {w : Space d × ℝ | g w ≤ ENNReal.ofReal (lam ^ (p / q))}
          (fun w => (g w) ^ q1 * ENNReal.ofReal (lam ^ (-c1 - 1))) w
    have hstep : ∀ lam ∈ Ioi (0 : ℝ),
        volume {z | ENNReal.ofReal lam < hPE d g z} * ENNReal.ofReal (p * lam ^ (p - 1)) ≤
        term0 lam + term1 lam := by
      intro lam hlam
      have hlam0 : 0 < lam := hlam
      have hlam2 : 0 < lam / 2 := half_pos hlam0
      let A : ℝ := lam ^ (p / q)
      have hA_pos : 0 < A := Real.rpow_pos_of_pos hlam _
      let S0 := {w : Space d × ℝ | ENNReal.ofReal A < g w}
      let S1 := {w : Space d × ℝ | g w ≤ ENNReal.ofReal A}
      have hS0 : MeasurableSet S0 := measurableSet_lt measurable_const hg
      have hS1 : MeasurableSet S1 := measurableSet_le hg measurable_const
      let g0 : Space d × ℝ → ℝ≥0∞ := indicator S0 g
      let g1 : Space d × ℝ → ℝ≥0∞ := indicator S1 g
      have hg0 : Measurable g0 := hg.indicator hS0
      have hg1 : Measurable g1 := hg.indicator hS1
      have hg_eq : g = fun w => g0 w + g1 w := by
        funext w
        by_cases h : ENNReal.ofReal A < g w
        · have hnot : ¬ g w ≤ ENNReal.ofReal A := not_le.mpr h
          simp [g0, g1, S0, S1, h, hnot]
        · have hle : g w ≤ ENNReal.ofReal A := not_lt.mp h
          simp [g0, g1, S0, S1, h, hle]
      have hsub : {z | ENNReal.ofReal lam < hPE d g z} ⊆
          {z | ENNReal.ofReal (lam / 2) < hPE d g0 z} ∪
          {z | ENNReal.ofReal (lam / 2) < hPE d g1 z} := by
        intro z hz
        have hsum : hPE d g z = hPE d g0 z + hPE d g1 z := by
          conv_lhs => rw [hg_eq]
          exact heatPotE_add d hg0 z
        have h2c : ENNReal.ofReal lam = ENNReal.ofReal (lam / 2) + ENNReal.ofReal (lam / 2) := by
          rw [← ENNReal.ofReal_add hlam2.le hlam2.le, add_halves]
        by_contra hnot
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
        have : hPE d g z ≤ ENNReal.ofReal lam := by
          rw [hsum, h2c]; exact add_le_add hnot.1 hnot.2
        exact not_lt_of_ge this hz
      have hmeas_union : volume {z | ENNReal.ofReal lam < hPE d g z} ≤
          volume {z | ENNReal.ofReal (lam / 2) < hPE d g0 z} +
          volume {z | ENNReal.ofReal (lam / 2) < hPE d g1 z} :=
        (measure_mono hsub).trans (measure_union_le _ _)
      have hpart0 : volume {z | ENNReal.ofReal (lam / 2) < hPE d g0 z} *
            ENNReal.ofReal (p * lam ^ (p - 1)) ≤ term0 lam := by
        have hw0 := hweak0 hg0 hlam2
        simp only [q0, ENNReal.rpow_one, one_div_one] at hw0
        have hg0_L1 : ∫⁻ w, g0 w ≤ ENNReal.ofReal (A ^ (1 - q)) := by
          have hq1_pos' : 0 < q - 1 := by linarith
          have hpt : ∀ w, (ENNReal.ofReal A) ^ (q - 1) * g0 w ≤ (g w) ^ q := fun w => by
            by_cases hw : w ∈ S0
            · simp only [g0, indicator_of_mem hw]
              have hlt : ENNReal.ofReal A < g w := hw
              calc (ENNReal.ofReal A) ^ (q - 1) * g w
                  ≤ (g w) ^ (q - 1) * (g w) ^ (1 : ℝ) := by
                    rw [ENNReal.rpow_one]
                    exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hlt.le hq1_pos'.le) zero_le
                _ = (g w) ^ q := by
                    rw [← ENNReal.rpow_add_of_nonneg (q - 1) 1 hq1_pos'.le zero_le_one, sub_add_cancel]
            · simp [g0, hw]
          have hmul_le : (ENNReal.ofReal A) ^ (q - 1) * ∫⁻ w, g0 w ≤ 1 := by
            rw [← lintegral_const_mul _ hg0, ← hgq_eq]; exact lintegral_mono hpt
          have hc_eq : (ENNReal.ofReal A) ^ (q - 1) = ENNReal.ofReal (A ^ (q - 1)) :=
            ENNReal.ofReal_rpow_of_pos hA_pos
          have hc0 : (ENNReal.ofReal A) ^ (q - 1) ≠ 0 := by
            rw [hc_eq]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          have hcT : (ENNReal.ofReal A) ^ (q - 1) ≠ ⊤ := by
            rw [hc_eq]; exact ENNReal.ofReal_ne_top
          have hinv_eq : ((ENNReal.ofReal A) ^ (q - 1))⁻¹ = ENNReal.ofReal (A ^ (1 - q)) := by
            rw [hc_eq, ← ENNReal.ofReal_inv_of_pos (by positivity), ← Real.rpow_neg hA_pos.le]
            congr 2; ring
          calc ∫⁻ w, g0 w = ((ENNReal.ofReal A) ^ (q - 1))⁻¹ * ((ENNReal.ofReal A) ^ (q - 1) * ∫⁻ w, g0 w) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hcT, one_mul]
            _ ≤ ((ENNReal.ofReal A) ^ (q - 1))⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul_le zero_le
            _ = ENNReal.ofReal (A ^ (1 - q)) := by rw [mul_one, hinv_eq]
        have hp0_split : (∫⁻ w, g0 w) ^ p0 ≤
            ENNReal.ofReal (A ^ ((1 - q) * (p0 - 1))) * ∫⁻ w, g0 w := by
          calc (∫⁻ w, g0 w) ^ p0
              = (∫⁻ w, g0 w) ^ (p0 - 1) * (∫⁻ w, g0 w) ^ (1 : ℝ) := by
                rw [← ENNReal.rpow_add_of_nonneg (p0 - 1) 1 (by linarith) zero_le_one, sub_add_cancel]
            _ = (∫⁻ w, g0 w) ^ (p0 - 1) * ∫⁻ w, g0 w := by rw [ENNReal.rpow_one]
            _ ≤ (ENNReal.ofReal (A ^ (1 - q))) ^ (p0 - 1) * ∫⁻ w, g0 w :=
                mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hg0_L1 (by linarith)) zero_le
            _ = ENNReal.ofReal (A ^ ((1 - q) * (p0 - 1))) * ∫⁻ w, g0 w := by
                rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hA_pos.le]
        have hdiv : ((∫⁻ w, g0 w) / ENNReal.ofReal (lam / 2)) ^ p0 =
            ENNReal.ofReal (2 ^ p0 * lam ^ (-p0)) * (∫⁻ w, g0 w) ^ p0 := by
          rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity), div_eq_mul_inv, mul_comm]
          congr 1
          rw [ENNReal.ofReal_rpow_of_pos hlam2, ← ENNReal.ofReal_inv_of_pos (by positivity),
            ← Real.rpow_neg hlam2.le, Real.div_rpow hlam.le zero_le_two, div_eq_mul_inv,
            ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
        have hC0coe : (C0 : ℝ≥0∞) = ENNReal.ofReal (C0 : ℝ) :=
          (ENNReal.ofReal_eq_coe_nnreal C0.coe_nonneg).symm
        have hC0r : (0 : ℝ) < (C0 : ℝ) := hC0_pos
        calc volume {z | ENNReal.ofReal (lam / 2) < hPE d g0 z} *
              ENNReal.ofReal (p * lam ^ (p - 1))
            ≤ (C0 : ℝ≥0∞) * ((∫⁻ w, g0 w) / ENNReal.ofReal (lam / 2)) ^ p0 *
                ENNReal.ofReal (p * lam ^ (p - 1)) :=
              mul_le_mul_of_nonneg_right hw0 zero_le
          _ ≤ ENNReal.ofReal (C0 : ℝ) *
                (ENNReal.ofReal (2 ^ p0 * lam ^ (-p0)) *
                  (ENNReal.ofReal (A ^ ((1 - q) * (p0 - 1))) * ∫⁻ w, g0 w)) *
                ENNReal.ofReal (p * lam ^ (p - 1)) := by
              rw [hC0coe, hdiv]; gcongr
          _ = ENNReal.ofReal ((C0 : ℝ) * (2 ^ p0 * lam ^ (-p0)) *
                (A ^ ((1 - q) * (p0 - 1))) * (p * lam ^ (p - 1))) * ∫⁻ w, g0 w := by
              rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC0r.le (by positivity)) (by positivity)),
                ENNReal.ofReal_mul (mul_nonneg hC0r.le (by positivity)),
                ENNReal.ofReal_mul hC0r.le]
              ring
          _ = ENNReal.ofReal (p * (C0 : ℝ) * 2 ^ p0) *
                (ENNReal.ofReal (lam ^ (E0 - 1)) * ∫⁻ w, g0 w) := by
              have hcomb : (C0 : ℝ) * (2 ^ p0 * lam ^ (-p0)) * A ^ ((1 - q) * (p0 - 1)) *
                  (p * lam ^ (p - 1)) = p * (C0 : ℝ) * 2 ^ p0 * lam ^ (E0 - 1) := by
                dsimp only [A]
                rw [← Real.rpow_mul hlam.le]
                have hl : lam ^ (-p0) * lam ^ (p / q * ((1 - q) * (p0 - 1))) * lam ^ (p - 1) =
                    lam ^ (E0 - 1) := by
                  rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]; congr 1; linarith
                calc (C0 : ℝ) * (2 ^ p0 * lam ^ (-p0)) * lam ^ (p / q * ((1 - q) * (p0 - 1))) *
                      (p * lam ^ (p - 1))
                    = p * (C0 : ℝ) * 2 ^ p0 *
                        (lam ^ (-p0) * lam ^ (p / q * ((1 - q) * (p0 - 1))) * lam ^ (p - 1)) := by ring
                  _ = p * (C0 : ℝ) * 2 ^ p0 * lam ^ (E0 - 1) := by rw [hl]
              rw [hcomb, ENNReal.ofReal_mul (by positivity), mul_assoc]
          _ = term0 lam := by
              dsimp only [term0]
              congr 1
              rw [← lintegral_const_mul _ hg0]
              refine lintegral_congr fun w => ?_
              by_cases hw : w ∈ S0 <;> simp [g0, S0, A, hw, mul_comm]
      have hpart1 : volume {z | ENNReal.ofReal (lam / 2) < hPE d g1 z} *
            ENNReal.ofReal (p * lam ^ (p - 1)) ≤ term1 lam := by
        have hw1 := hweak1 hg1 hlam2
        have hg1_Lq1 : ∫⁻ w, (g1 w) ^ q1 ≤ ENNReal.ofReal (A ^ (q1 - q)) := by
          have hq1q_pos : 0 < q1 - q := by linarith
          have hpt : ∀ w, (g1 w) ^ q1 ≤ ENNReal.ofReal (A ^ (q1 - q)) * (g w) ^ q := fun w => by
            by_cases hw : w ∈ S1
            · simp only [g1, indicator_of_mem hw]
              have hle : g w ≤ ENNReal.ofReal A := hw
              calc (g w) ^ q1 = (g w) ^ (q1 - q) * (g w) ^ q := by
                    rw [← ENNReal.rpow_add_of_nonneg (q1 - q) q hq1q_pos.le hq0.le, sub_add_cancel]
                _ ≤ (ENNReal.ofReal A) ^ (q1 - q) * (g w) ^ q :=
                    mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hle hq1q_pos.le) zero_le
                _ = ENNReal.ofReal (A ^ (q1 - q)) * (g w) ^ q := by
                    rw [ENNReal.ofReal_rpow_of_pos hA_pos]
            · simp [g1, hw, ENNReal.zero_rpow_of_pos hq1_pos]
          calc ∫⁻ w, (g1 w) ^ q1
              ≤ ∫⁻ w, ENNReal.ofReal (A ^ (q1 - q)) * (g w) ^ q := lintegral_mono hpt
            _ = ENNReal.ofReal (A ^ (q1 - q)) * ∫⁻ w, (g w) ^ q :=
                lintegral_const_mul _ (hg.pow_const q)
            _ = ENNReal.ofReal (A ^ (q1 - q)) := by rw [hgq_eq, mul_one]
        have hp1q1_gt : 1 < p1 / q1 := (one_lt_div hq1_pos).mpr hp1_gt_q1
        have hp1_split : ((∫⁻ w, (g1 w) ^ q1) ^ (1 / q1)) ^ p1 ≤
            ENNReal.ofReal (A ^ ((q1 - q) * (p1 / q1 - 1))) * ∫⁻ w, (g1 w) ^ q1 := by
          rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
          calc (∫⁻ w, (g1 w) ^ q1) ^ (p1 / q1)
              = (∫⁻ w, (g1 w) ^ q1) ^ (p1 / q1 - 1) * (∫⁻ w, (g1 w) ^ q1) ^ (1 : ℝ) := by
                rw [← ENNReal.rpow_add_of_nonneg (p1 / q1 - 1) 1 (by linarith) zero_le_one, sub_add_cancel]
            _ = (∫⁻ w, (g1 w) ^ q1) ^ (p1 / q1 - 1) * ∫⁻ w, (g1 w) ^ q1 := by rw [ENNReal.rpow_one]
            _ ≤ (ENNReal.ofReal (A ^ (q1 - q))) ^ (p1 / q1 - 1) * ∫⁻ w, (g1 w) ^ q1 :=
                mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hg1_Lq1 (by linarith)) zero_le
            _ = ENNReal.ofReal (A ^ ((q1 - q) * (p1 / q1 - 1))) * ∫⁻ w, (g1 w) ^ q1 := by
                rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hA_pos.le]
        have hdiv : (((∫⁻ w, (g1 w) ^ q1) ^ (1 / q1)) / ENNReal.ofReal (lam / 2)) ^ p1 =
            ENNReal.ofReal (2 ^ p1 * lam ^ (-p1)) * ((∫⁻ w, (g1 w) ^ q1) ^ (1 / q1)) ^ p1 := by
          rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity), div_eq_mul_inv, mul_comm]
          congr 1
          rw [ENNReal.ofReal_rpow_of_pos hlam2, ← ENNReal.ofReal_inv_of_pos (by positivity),
            ← Real.rpow_neg hlam2.le, Real.div_rpow hlam.le zero_le_two, div_eq_mul_inv,
            ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
        have hC1coe : (C1 : ℝ≥0∞) = ENNReal.ofReal (C1 : ℝ) :=
          (ENNReal.ofReal_eq_coe_nnreal C1.coe_nonneg).symm
        have hC1r : (0 : ℝ) < (C1 : ℝ) := hC1_pos
        calc volume {z | ENNReal.ofReal (lam / 2) < hPE d g1 z} *
              ENNReal.ofReal (p * lam ^ (p - 1))
            ≤ (C1 : ℝ≥0∞) * (((∫⁻ w, (g1 w) ^ q1) ^ (1 / q1)) / ENNReal.ofReal (lam / 2)) ^ p1 *
                ENNReal.ofReal (p * lam ^ (p - 1)) :=
              mul_le_mul_of_nonneg_right hw1 zero_le
          _ ≤ ENNReal.ofReal (C1 : ℝ) *
                (ENNReal.ofReal (2 ^ p1 * lam ^ (-p1)) *
                  (ENNReal.ofReal (A ^ ((q1 - q) * (p1 / q1 - 1))) * ∫⁻ w, (g1 w) ^ q1)) *
                ENNReal.ofReal (p * lam ^ (p - 1)) := by
              rw [hC1coe, hdiv]; gcongr
          _ = ENNReal.ofReal ((C1 : ℝ) * (2 ^ p1 * lam ^ (-p1)) *
                (A ^ ((q1 - q) * (p1 / q1 - 1))) * (p * lam ^ (p - 1))) * ∫⁻ w, (g1 w) ^ q1 := by
              rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC1r.le (by positivity)) (by positivity)),
                ENNReal.ofReal_mul (mul_nonneg hC1r.le (by positivity)),
                ENNReal.ofReal_mul hC1r.le]
              ring
          _ = ENNReal.ofReal (p * (C1 : ℝ) * 2 ^ p1) *
                (ENNReal.ofReal (lam ^ (-c1 - 1)) * ∫⁻ w, (g1 w) ^ q1) := by
              have hcomb : (C1 : ℝ) * (2 ^ p1 * lam ^ (-p1)) * A ^ ((q1 - q) * (p1 / q1 - 1)) *
                  (p * lam ^ (p - 1)) = p * (C1 : ℝ) * 2 ^ p1 * lam ^ (-c1 - 1) := by
                dsimp only [A]
                rw [← Real.rpow_mul hlam.le]
                have hl : lam ^ (-p1) * lam ^ (p / q * ((q1 - q) * (p1 / q1 - 1))) * lam ^ (p - 1) =
                    lam ^ (-c1 - 1) := by
                  rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]; congr 1; linarith
                calc (C1 : ℝ) * (2 ^ p1 * lam ^ (-p1)) * lam ^ (p / q * ((q1 - q) * (p1 / q1 - 1))) *
                      (p * lam ^ (p - 1))
                    = p * (C1 : ℝ) * 2 ^ p1 *
                        (lam ^ (-p1) * lam ^ (p / q * ((q1 - q) * (p1 / q1 - 1))) * lam ^ (p - 1)) := by ring
                  _ = p * (C1 : ℝ) * 2 ^ p1 * lam ^ (-c1 - 1) := by rw [hl]
              rw [hcomb, ENNReal.ofReal_mul (by positivity), mul_assoc]
          _ = term1 lam := by
              dsimp only [term1]
              congr 1
              rw [← lintegral_const_mul _ (hg1.pow_const q1)]
              refine lintegral_congr fun w => ?_
              by_cases hw : w ∈ S1
              · simp [g1, S1, A, hw, mul_comm]
              · simp [g1, S1, A, hw, ENNReal.zero_rpow_of_pos hq1_pos]
      calc volume {z | ENNReal.ofReal lam < hPE d g z} * ENNReal.ofReal (p * lam ^ (p - 1))
          ≤ (volume {z | ENNReal.ofReal (lam / 2) < hPE d g0 z} +
              volume {z | ENNReal.ofReal (lam / 2) < hPE d g1 z}) *
              ENNReal.ofReal (p * lam ^ (p - 1)) :=
            mul_le_mul_of_nonneg_right hmeas_union zero_le
        _ = volume {z | ENNReal.ofReal (lam / 2) < hPE d g0 z} * ENNReal.ofReal (p * lam ^ (p - 1)) +
            volume {z | ENNReal.ofReal (lam / 2) < hPE d g1 z} * ENNReal.ofReal (p * lam ^ (p - 1)) :=
            add_mul _ _ _
        _ ≤ term0 lam + term1 lam := add_le_add hpart0 hpart1
    have hm0 : Measurable (fun z : ℝ × (Space d × ℝ) =>
        indicator {z : ℝ × (Space d × ℝ) | ENNReal.ofReal (z.1 ^ (p / q)) < g z.2}
          (fun z => g z.2 * ENNReal.ofReal (z.1 ^ (E0 - 1))) z) :=
      ((hg.comp measurable_snd).mul
        (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _))).indicator
        (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _))
          (hg.comp measurable_snd))
    have hm1 : Measurable (fun z : ℝ × (Space d × ℝ) =>
        indicator {z : ℝ × (Space d × ℝ) | g z.2 ≤ ENNReal.ofReal (z.1 ^ (p / q))}
          (fun z => (g z.2) ^ q1 * ENNReal.ofReal (z.1 ^ (-c1 - 1))) z) :=
      (((hg.comp measurable_snd).pow_const q1).mul
        (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _))).indicator
        (measurableSet_le (hg.comp measurable_snd)
          (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)))
    have hga_lt_top : ∀ᵐ w ∂volume, g w ≠ ⊤ := by
      have h1 : ∀ᵐ w ∂volume, (g w) ^ q < ⊤ := ae_lt_top (hg.pow_const q) (by rw [hgq_eq]; exact ENNReal.one_ne_top)
      filter_upwards [h1] with w hw htop
      rw [htop, ENNReal.top_rpow_of_pos hq0] at hw
      exact lt_irrefl ⊤ hw
    have hint0 : ∫⁻ lam in Ioi (0 : ℝ), term0 lam =
        ENNReal.ofReal (p * (C0 : ℝ) * 2 ^ p0 / E0) := by
      have hrew_t0 : ∀ lam : ℝ, term0 lam =
          ENNReal.ofReal (p * (C0 : ℝ) * 2 ^ p0) *
            ∫⁻ w, indicator {z : ℝ × (Space d × ℝ) | ENNReal.ofReal (z.1 ^ (p / q)) < g z.2}
              (fun z => g z.2 * ENNReal.ofReal (z.1 ^ (E0 - 1))) (lam, w) := fun lam => by
        dsimp only [term0]
        congr 1
      simp_rw [hrew_t0]
      rw [lintegral_const_mul _ hm0.lintegral_prod_right', lintegral_lintegral_swap hm0.aemeasurable]
      have hinner : ∀ᵐ w ∂volume,
          (∫⁻ lam in Ioi (0 : ℝ),
            indicator {z : ℝ × (Space d × ℝ) | ENNReal.ofReal (z.1 ^ (p / q)) < g z.2}
              (fun z => g z.2 * ENNReal.ofReal (z.1 ^ (E0 - 1))) (lam, w)) =
          ENNReal.ofReal (1 / E0) * (g w) ^ q := by
        filter_upwards [hga_lt_top] with w hwT
        by_cases hw0 : g w = 0
        · rw [hw0, ENNReal.zero_rpow_of_pos hq0, mul_zero]
          refine (lintegral_eq_zero_iff' (hm0.comp (measurable_id.prodMk measurable_const)).aemeasurable).mpr
            (ae_of_all _ fun lam => ?_)
          simp [indicator, hw0]
        · have hwr_pos : 0 < (g w).toReal := ENNReal.toReal_pos hw0 hwT
          have hw_eq : g w = ENNReal.ofReal (g w).toReal := (ENNReal.ofReal_toReal hwT).symm
          have hrew : (fun lam : ℝ =>
              indicator {z : ℝ × (Space d × ℝ) | ENNReal.ofReal (z.1 ^ (p / q)) < g z.2}
                (fun z => g z.2 * ENNReal.ofReal (z.1 ^ (E0 - 1))) (lam, w)) =
              indicator {lam : ℝ | ENNReal.ofReal (lam ^ (p / q)) < g w}
                (fun lam => g w * ENNReal.ofReal (lam ^ (E0 - 1))) := by
            funext lam; by_cases h : ENNReal.ofReal (lam ^ (p / q)) < g w <;> simp [indicator, h]
          have hset : Ioi (0 : ℝ) ∩ {lam : ℝ | ENNReal.ofReal (lam ^ (p / q)) < g w} =
              Ioo 0 ((g w).toReal ^ (q / p)) := by
            ext lam
            simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo]
            constructor
            · rintro ⟨hl0, hlt⟩
              rw [hw_eq] at hlt
              have hlt' : lam ^ (p / q) < (g w).toReal := (ENNReal.ofReal_lt_ofReal_iff hwr_pos).mp hlt
              have h1 := Real.rpow_lt_rpow (by positivity) hlt' (show 0 < q / p by positivity)
              have hex1 : p / q * (q / p) = 1 := by field_simp [hp_pos.ne', hq0.ne']
              rw [← Real.rpow_mul hl0.le, hex1, Real.rpow_one] at h1
              exact ⟨hl0, h1⟩
            · rintro ⟨hl0, hlt⟩
              rw [hw_eq]
              refine ⟨hl0, (ENNReal.ofReal_lt_ofReal_iff hwr_pos).mpr ?_⟩
              have h1 := Real.rpow_lt_rpow hl0.le hlt (show 0 < p / q by positivity)
              have hex2 : q / p * (p / q) = 1 := by field_simp [hp_pos.ne', hq0.ne']
              rw [← Real.rpow_mul hwr_pos.le, hex2, Real.rpow_one] at h1
              exact h1
          have hms0 : MeasurableSet {lam : ℝ | ENNReal.ofReal (lam ^ (p / q)) < g w} :=
            measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)) measurable_const
          have hmt0 : Measurable (fun lam : ℝ => ENNReal.ofReal (lam ^ (E0 - 1))) :=
            ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
          rw [hrew, lintegral_indicator hms0, Measure.restrict_restrict hms0,
            Set.inter_comm, hset, lintegral_const_mul _ hmt0,
            lintegral_rpow_Ioo (Real.rpow_pos_of_pos hwr_pos _) hE0_pos,
            hw_eq, ENNReal.toReal_ofReal hwr_pos.le,
            ← ENNReal.ofReal_mul hwr_pos.le, ENNReal.ofReal_rpow_of_pos hwr_pos,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← Real.rpow_mul hwr_pos.le]
          have hex : q / p * E0 = q - 1 := by dsimp only [E0]; field_simp [hp_pos.ne', hq0.ne']
          rw [hex]
          have hgr : (g w).toReal * (g w).toReal ^ (q - 1) = (g w).toReal ^ q := by
            conv_lhs => arg 1; rw [← Real.rpow_one (g w).toReal]
            rw [← Real.rpow_add hwr_pos]; congr 1; ring
          calc (g w).toReal * ((g w).toReal ^ (q - 1) / E0)
              = 1 / E0 * ((g w).toReal * (g w).toReal ^ (q - 1)) := by ring
            _ = 1 / E0 * (g w).toReal ^ q := by rw [hgr]
      rw [lintegral_congr_ae hinner, lintegral_const_mul _ (hg.pow_const q), hgq_eq, mul_one,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hint1 : ∫⁻ lam in Ioi (0 : ℝ), term1 lam =
        ENNReal.ofReal (p * (C1 : ℝ) * 2 ^ p1 / c1) := by
      have hrew_t1 : ∀ lam : ℝ, term1 lam =
          ENNReal.ofReal (p * (C1 : ℝ) * 2 ^ p1) *
            ∫⁻ w, indicator {z : ℝ × (Space d × ℝ) | g z.2 ≤ ENNReal.ofReal (z.1 ^ (p / q))}
              (fun z => (g z.2) ^ q1 * ENNReal.ofReal (z.1 ^ (-c1 - 1))) (lam, w) := fun lam => by
        dsimp only [term1]
        congr 1
      simp_rw [hrew_t1]
      rw [lintegral_const_mul _ hm1.lintegral_prod_right', lintegral_lintegral_swap hm1.aemeasurable]
      have hinner : ∀ᵐ w ∂volume,
          (∫⁻ lam in Ioi (0 : ℝ),
            indicator {z : ℝ × (Space d × ℝ) | g z.2 ≤ ENNReal.ofReal (z.1 ^ (p / q))}
              (fun z => (g z.2) ^ q1 * ENNReal.ofReal (z.1 ^ (-c1 - 1))) (lam, w)) =
          ENNReal.ofReal (1 / c1) * (g w) ^ q := by
        filter_upwards [hga_lt_top] with w hwT
        by_cases hw0 : g w = 0
        · rw [hw0, ENNReal.zero_rpow_of_pos hq0, mul_zero]
          refine (lintegral_eq_zero_iff' (hm1.comp (measurable_id.prodMk measurable_const)).aemeasurable).mpr
            (ae_of_all _ fun lam => ?_)
          simp [indicator, hw0, ENNReal.zero_rpow_of_pos hq1_pos]
        · have hwr_pos : 0 < (g w).toReal := ENNReal.toReal_pos hw0 hwT
          have hw_eq : g w = ENNReal.ofReal (g w).toReal := (ENNReal.ofReal_toReal hwT).symm
          have hrew : (fun lam : ℝ =>
              indicator {z : ℝ × (Space d × ℝ) | g z.2 ≤ ENNReal.ofReal (z.1 ^ (p / q))}
                (fun z => (g z.2) ^ q1 * ENNReal.ofReal (z.1 ^ (-c1 - 1))) (lam, w)) =
              indicator {lam : ℝ | g w ≤ ENNReal.ofReal (lam ^ (p / q))}
                (fun lam => (g w) ^ q1 * ENNReal.ofReal (lam ^ (-c1 - 1))) := by
            funext lam; by_cases h : g w ≤ ENNReal.ofReal (lam ^ (p / q)) <;> simp [indicator, h]
          have hset : Ioi (0 : ℝ) ∩ {lam : ℝ | g w ≤ ENNReal.ofReal (lam ^ (p / q))} =
              Ici ((g w).toReal ^ (q / p)) := by
            ext lam
            simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ici]
            constructor
            · rintro ⟨hl0, hle⟩
              rw [hw_eq] at hle
              have hle' : (g w).toReal ≤ lam ^ (p / q) :=
                (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
              have h1 := Real.rpow_le_rpow hwr_pos.le hle' (show 0 ≤ q / p by positivity)
              have hex1 : p / q * (q / p) = 1 := by field_simp [hp_pos.ne', hq0.ne']
              rw [← Real.rpow_mul hl0.le, hex1, Real.rpow_one] at h1
              exact h1
            · intro hge
              have hl0 : 0 < lam := lt_of_lt_of_le (Real.rpow_pos_of_pos hwr_pos _) hge
              rw [hw_eq]
              refine ⟨hl0, ENNReal.ofReal_le_ofReal ?_⟩
              have h1 := Real.rpow_le_rpow (by positivity) hge (show 0 ≤ p / q by positivity)
              have hex2 : q / p * (p / q) = 1 := by field_simp [hp_pos.ne', hq0.ne']
              rw [← Real.rpow_mul hwr_pos.le, hex2, Real.rpow_one] at h1
              exact h1
          have hms1 : MeasurableSet {lam : ℝ | g w ≤ ENNReal.ofReal (lam ^ (p / q))} :=
            measurableSet_le measurable_const (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
          have hmt1 : Measurable (fun lam : ℝ => ENNReal.ofReal (lam ^ (-c1 - 1))) :=
            ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
          rw [hrew, lintegral_indicator hms1, Measure.restrict_restrict hms1,
            Set.inter_comm, hset, lintegral_const_mul _ hmt1,
            lintegral_rpow_Ici (Real.rpow_pos_of_pos hwr_pos _) hc1_pos,
            hw_eq, ENNReal.toReal_ofReal hwr_pos.le,
            ENNReal.ofReal_rpow_of_pos hwr_pos, ENNReal.ofReal_rpow_of_pos hwr_pos,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← Real.rpow_mul hwr_pos.le]
          have hex : q / p * (-c1) = q - q1 := by dsimp only [c1]; field_simp [hp_pos.ne', hq0.ne']; ring
          rw [hex]
          have hgr : (g w).toReal ^ q1 * (g w).toReal ^ (q - q1) = (g w).toReal ^ q := by
            rw [← Real.rpow_add hwr_pos]; congr 1; ring
          calc (g w).toReal ^ q1 * ((g w).toReal ^ (q - q1) / c1)
              = 1 / c1 * ((g w).toReal ^ q1 * (g w).toReal ^ (q - q1)) := by ring
            _ = 1 / c1 * (g w).toReal ^ q := by rw [hgr]
      rw [lintegral_congr_ae hinner, lintegral_const_mul _ (hg.pow_const q), hgq_eq, mul_one,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    calc ∫⁻ lam in Ioi (0 : ℝ), volume {z | ENNReal.ofReal lam < hPE d g z} *
            ENNReal.ofReal (p * lam ^ (p - 1))
        ≤ ∫⁻ lam in Ioi (0 : ℝ), (term0 lam + term1 lam) :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hstep)
      _ = (∫⁻ lam in Ioi (0 : ℝ), term0 lam) + (∫⁻ lam in Ioi (0 : ℝ), term1 lam) := by
          refine lintegral_add_left ?_ _
          exact measurable_const.mul (by
            have : (fun lam : ℝ => ∫⁻ w, indicator {w | ENNReal.ofReal (lam ^ (p / q)) < g w}
                (fun w => g w * ENNReal.ofReal (lam ^ (E0 - 1))) w) =
                fun lam : ℝ => ∫⁻ w, indicator {z : ℝ × (Space d × ℝ) | ENNReal.ofReal (z.1 ^ (p / q)) < g z.2}
                  (fun z => g z.2 * ENNReal.ofReal (z.1 ^ (E0 - 1))) (lam, w) := by
              funext lam; refine lintegral_congr fun w => ?_
              by_cases h : ENNReal.ofReal (lam ^ (p / q)) < g w <;> simp [indicator, h]
            rw [this]; exact hm0.lintegral_prod_right')
      _ = ENNReal.ofReal (p * (C0 : ℝ) * 2 ^ p0 / E0) + ENNReal.ofReal (p * (C1 : ℝ) * 2 ^ p1 / c1) := by
          rw [hint0, hint1]
      _ = ENNReal.ofReal K_real := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [K_real]; ring
  have hf_eq : f = fun w => N * g w := by
    funext w; dsimp only [g]; rw [← mul_assoc, ENNReal.mul_inv_cancel hN0 hNT, one_mul]
  have hT_scale : ∀ z, hPE d f z = N * hPE d g z := fun z => by
    conv_lhs => rw [hf_eq]; exact heatPotE_const_mul d N hg z
  have hpow_scale : ∫⁻ z, (hPE d f z) ^ p = N ^ p * ∫⁻ z, (hPE d g z) ^ p := by
    have hrew : (fun z => (hPE d f z) ^ p) = fun z => N ^ p * (hPE d g z) ^ p := by
      funext z; rw [hT_scale z, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    rw [hrew, lintegral_const_mul _ ((mhPE d hg).pow_const p)]
  rw [hpow_scale, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  calc (∫⁻ z, (hPE d g z) ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal K_real) ^ (1 / p) := ENNReal.rpow_le_rpow hnorm_bound (by positivity)
    _ = (C_nn : ℝ≥0∞) := by
        rw [ENNReal.ofReal_rpow_of_pos hK_pos]
        dsimp only [C_nn, C_real]
        exact ENNReal.ofReal_eq_coe_nnreal hC_pos.le
theorem eLp_hIE {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Space d)}
    (hΩ_fin : volume (Ω : Set (Space d)) < ⊤) {T : ℝ} (hT : 0 < T)
    {p q r : ℝ≥0∞} (hadm : Admissible d p q r) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : Space d → ℝ≥0∞}, Measurable f →
      (∀ y, y ∉ (Ω : Set (Space d)) → f y = 0) →
      eLpNorm (hIE d f) p (volume.restrict (cylinder Ω T : Set (Space d × ℝ))) ≤
        (C : ℝ≥0∞) * eLpNorm f r (volume.restrict (Ω : Set (Space d))) := by
  let Q : Set (Space d × ℝ) := (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))
  let μQ := volume.restrict Q
  let μΩ := volume.restrict (Ω : Set (Space d))
  have hQ_fin : μQ univ < ⊤ := by
    dsimp only [μQ, Q]
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod]
    change (volume.prod volume) ((Ω : Set (Space d)) ×ˢ Ioo 0 T) < ⊤
    rw [Measure.prod_prod, Real.volume_Ioo, sub_zero]
    exact ENNReal.mul_lt_top hΩ_fin ENNReal.ofReal_lt_top
  rcases hadm with ⟨hp1, _, hr1, _, hinit⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  by_cases hrT : r = ⊤
  · subst hrT
    let C_real : ℝ := (μQ univ ^ (1 / p.toReal)).toReal + 1
    have hC_pos : 0 < C_real := by positivity
    let C_nn : ℝ≥0 := ⟨C_real, hC_pos.le⟩
    refine ⟨C_nn, hC_pos, fun {f} hf hsupp => ?_⟩
    have htop_bd : eLpNorm (hIE d f) ⊤ μQ ≤ eLpNorm f ⊤ μΩ := by
      rw [eLpNorm_exponent_top, eLpNorm_exponent_top,
        eLpNormEssSup_eq_essSup_enorm, eLpNormEssSup_eq_essSup_enorm]
      change essSup (hIE d f) μQ ≤ essSup f μΩ
      refine essSup_le_of_ae_le (essSup f μΩ) (ae_of_all _ fun z => ?_)
      refine heatInitE_le_of_ae_le_const d ?_ z
      have hae : ∀ᵐ y ∂μΩ, f y ≤ essSup f μΩ := ae_le_essSup
      rw [ae_restrict_iff' Ω.isOpen.measurableSet] at hae
      filter_upwards [hae] with y hy
      by_cases hyΩ : y ∈ (Ω : Set (Space d))
      · exact hy hyΩ
      · rw [hsupp y hyΩ]; exact zero_le
    by_cases hpT : p = ⊤
    · subst hpT
      refine htop_bd.trans ?_
      have h1 : (1 : ℝ≥0∞) ≤ (C_nn : ℝ≥0∞) := by
        have : (1 : ℝ) ≤ C_real := by dsimp only [C_real]; linarith [ENNReal.toReal_nonneg (a := μQ univ ^ (1 / (⊤ : ℝ≥0∞).toReal))]
        exact_mod_cast this
      simpa using mul_le_mul_of_nonneg_right h1 (zero_le (a := eLpNorm f ⊤ μΩ))
    · have hp_le := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := p) (q := ⊤) le_top
        (mhIE d hf).aestronglyMeasurable (μ := μQ)
      simp only [ENNReal.toReal_top, div_zero, sub_zero] at hp_le
      refine hp_le.trans ?_
      rw [mul_comm]
      refine mul_le_mul ?_ htop_bd zero_le zero_le
      have hpow_ne : μQ univ ^ (1 / p.toReal) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) hQ_fin.ne
      rw [← ENNReal.ofReal_toReal hpow_ne]
      have hCcoe : (C_nn : ℝ≥0∞) = ENNReal.ofReal C_real :=
        (ENNReal.ofReal_eq_coe_nnreal hC_pos.le).symm
      rw [hCcoe]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [C_real]; linarith)
  have hpT : p ≠ ⊤ := by
    intro htop; subst htop
    have hd_ne : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hri_pos : (0 : ℝ≥0∞) < r⁻¹ := ENNReal.inv_pos.mpr hrT
    have hpos : (0 : ℝ≥0∞) < (d : ℝ≥0∞) * r⁻¹ := ENNReal.mul_pos hd_ne hri_pos.ne'
    simp only [ENNReal.inv_top, mul_zero] at hinit
    rcases hinit with hlt | ⟨heq, _⟩
    · exact not_lt_zero hlt
    · exact hpos.ne' heq
  have hr0 : 1 ≤ r.toReal := by
    have := ENNReal.toReal_mono hrT hr1; simpa using this
  have hp0 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpT hp1; simpa using this
  have hr_pos : 0 < r.toReal := by linarith
  have hp_pos : 0 < p.toReal := by linarith
  have hp_ne0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hr_ne0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr1).ne'
  have heLp_f : ∀ {f : Space d → ℝ≥0∞}, (∀ y, y ∉ (Ω : Set (Space d)) → f y = 0) →
      eLpNorm f r μΩ = (∫⁻ y, (f y) ^ r.toReal) ^ (1 / r.toReal) := by
    intro f hsupp
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr_ne0 hrT]
    congr 1
    dsimp only [μΩ]
    rw [← lintegral_indicator Ω.isOpen.measurableSet]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ (Ω : Set (Space d))
    · simp [hy]
    · simp [hy, hsupp y hy, ENNReal.zero_rpow_of_pos hr_pos]
  have hreal_init : (d : ℝ) / r.toReal < ((d : ℝ) + 2) / p.toReal ∨
      ((d : ℝ) / r.toReal = ((d : ℝ) + 2) / p.toReal ∧ 1 < r.toReal) := by
    have hL : ((d : ℝ≥0∞) * r⁻¹).toReal = (d : ℝ) / r.toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
    have hR : ((d + 2 : ℝ≥0∞) * p⁻¹).toReal = ((d : ℝ) + 2) / p.toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.natCast_ne_top d) (by norm_num),
        ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_inv, div_eq_mul_inv]
    have hL_ne : (d : ℝ≥0∞) * r⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (ENNReal.inv_ne_top.mpr hr_ne0)
    have hR_ne : (d + 2 : ℝ≥0∞) * p⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top d, by norm_num⟩)
        (ENNReal.inv_ne_top.mpr hp_ne0)
    rcases hinit with hlt | ⟨heq, hr_gt⟩
    · left; rw [← hL, ← hR]; exact (ENNReal.toReal_lt_toReal hL_ne hR_ne).mpr hlt
    · right
      refine ⟨by rw [← hL, ← hR, heq], ?_⟩
      have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hrT).mpr hr_gt
      simpa using this
  rcases hreal_init with hsub | ⟨heq, hr_gt⟩
  ·
    by_cases hpr : r.toReal ≤ p.toReal
    · obtain ⟨C, hC_pos, hbd⟩ := heatInitE_subcritical hT hr0 hpr hsub
      refine ⟨C, hC_pos, fun {f} hf hsupp => ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hpT, heLp_f hsupp]
      have hQsub : Q ⊆ univ ×ˢ Ioo 0 T := fun z hz => ⟨mem_univ _, hz.2⟩
      exact (ENNReal.rpow_le_rpow (lintegral_mono_set hQsub) (by positivity)).trans (hbd hf)
    · push Not at hpr
      have hsub_rr : (d : ℝ) / r.toReal < ((d : ℝ) + 2) / r.toReal := by
        exact div_lt_div_of_pos_right (by linarith) hr_pos
      obtain ⟨C0, hC0_pos, hbd⟩ := heatInitE_subcritical hT hr0 le_rfl hsub_rr
      have hpr_e : p ≤ r := (ENNReal.toReal_le_toReal hpT hrT).mp hpr.le
      have hexp_nn : 0 ≤ 1 / p.toReal - 1 / r.toReal := by
        rw [sub_nonneg]; exact one_div_le_one_div_of_le hp_pos hpr.le
      have hvol_ne : μQ univ ^ (1 / p.toReal - 1 / r.toReal) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hexp_nn hQ_fin.ne
      let C_real : ℝ := (C0 : ℝ) * ((μQ univ ^ (1 / p.toReal - 1 / r.toReal)).toReal + 1)
      have hC_pos : 0 < C_real := by
        have : (0 : ℝ) < (C0 : ℝ) := hC0_pos
        have : 0 ≤ (μQ univ ^ (1 / p.toReal - 1 / r.toReal)).toReal := ENNReal.toReal_nonneg
        positivity
      let C_nn : ℝ≥0 := ⟨C_real, hC_pos.le⟩
      refine ⟨C_nn, hC_pos, fun {f} hf hsupp => ?_⟩
      have hlift := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpr_e
        (mhIE d hf).aestronglyMeasurable (μ := μQ)
      have hQsub : Q ⊆ univ ×ˢ Ioo 0 T := fun z hz => ⟨mem_univ _, hz.2⟩
      have hbd_r : eLpNorm (hIE d f) r μQ ≤ (C0 : ℝ≥0∞) * eLpNorm f r μΩ := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr_ne0 hrT, heLp_f hsupp]
        exact (ENNReal.rpow_le_rpow (lintegral_mono_set hQsub) (by positivity)).trans (hbd hf)
      calc eLpNorm (hIE d f) p μQ
          ≤ eLpNorm (hIE d f) r μQ * μQ univ ^ (1 / p.toReal - 1 / r.toReal) := hlift
        _ ≤ ((C0 : ℝ≥0∞) * eLpNorm f r μΩ) * μQ univ ^ (1 / p.toReal - 1 / r.toReal) :=
            mul_le_mul_of_nonneg_right hbd_r zero_le
        _ = ((C0 : ℝ≥0∞) * μQ univ ^ (1 / p.toReal - 1 / r.toReal)) * eLpNorm f r μΩ := by ring
        _ ≤ (C_nn : ℝ≥0∞) * eLpNorm f r μΩ := by
            refine mul_le_mul_of_nonneg_right ?_ zero_le
            rw [← ENNReal.ofReal_toReal hvol_ne]
            have hC0coe : (C0 : ℝ≥0∞) = ENNReal.ofReal (C0 : ℝ) :=
              (ENNReal.ofReal_eq_coe_nnreal C0.coe_nonneg).symm
            have hCcoe : (C_nn : ℝ≥0∞) = ENNReal.ofReal C_real :=
              (ENNReal.ofReal_eq_coe_nnreal hC_pos.le).symm
            rw [hC0coe, hCcoe, ← ENNReal.ofReal_mul C0.coe_nonneg]
            apply ENNReal.ofReal_le_ofReal
            dsimp only [C_real]
            nlinarith [C0.coe_nonneg]
  ·
    have hp_eq : p.toReal = ((d : ℝ) + 2) / (d : ℝ) * r.toReal := by
      have hmul := congrArg (· * (p.toReal * r.toReal)) heq
      have hL : (d : ℝ) / r.toReal * (p.toReal * r.toReal) = (d : ℝ) * p.toReal := by
        field_simp [hr_pos.ne']
      have hR : ((d : ℝ) + 2) / p.toReal * (p.toReal * r.toReal) = ((d : ℝ) + 2) * r.toReal := by
        field_simp [hp_pos.ne']
      rw [hL, hR] at hmul
      field_simp [hd_pos.ne']; linarith
    obtain ⟨C, hC_pos, hbd⟩ := heatInitE_critical hd hr_gt hp_eq
    refine ⟨C, hC_pos, fun {f} hf hsupp => ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hpT, heLp_f hsupp]
    have hQsub : Q ⊆ univ ×ˢ Ioi (0 : ℝ) := fun z hz => ⟨mem_univ _, hz.2.1⟩
    exact (ENNReal.rpow_le_rpow (lintegral_mono_set hQsub) (by positivity)).trans (hbd hf)
theorem eLp_hPE {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Space d)}
    (hΩ_fin : volume (Ω : Set (Space d)) < ⊤) {T : ℝ} (hT : 0 < T)
    {p q r : ℝ≥0∞} (hadm : Admissible d p q r) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {g : Space d × ℝ → ℝ≥0∞}, Measurable g →
      (∀ w, w ∉ (cylinder Ω T : Set (Space d × ℝ)) → g w = 0) →
      eLpNorm (hPE d g) p (volume.restrict (cylinder Ω T : Set (Space d × ℝ))) ≤
        (C : ℝ≥0∞) * eLpNorm g q (volume.restrict (cylinder Ω T : Set (Space d × ℝ))) := by
  let Q : Set (Space d × ℝ) := (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))
  let μQ := volume.restrict Q
  have hQ_meas : MeasurableSet Q := (OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet
  have hQ_fin : μQ univ < ⊤ := by
    dsimp only [μQ, Q]
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod]
    change (volume.prod volume) ((Ω : Set (Space d)) ×ˢ Ioo 0 T) < ⊤
    rw [Measure.prod_prod, Real.volume_Ioo, sub_zero]
    exact ENNReal.mul_lt_top hΩ_fin ENNReal.ofReal_lt_top
  rcases hadm with ⟨hp1, hq1, _, hpot, _⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hinf_inf : ∀ {g : Space d × ℝ → ℝ≥0∞},
      (∀ w, w ∉ Q → g w = 0) →
      eLpNorm (hPE d g) ⊤ μQ ≤ ENNReal.ofReal T * eLpNorm g ⊤ μQ := by
    intro g hsupp
    rw [eLpNorm_exponent_top, eLpNorm_exponent_top,
      eLpNormEssSup_eq_essSup_enorm, eLpNormEssSup_eq_essSup_enorm]
    change essSup (hPE d g) μQ ≤ ENNReal.ofReal T * essSup g μQ
    refine essSup_le_of_ae_le (ENNReal.ofReal T * essSup g μQ) ?_
    refine ae_restrict_of_forall_mem hQ_meas fun z hz => ?_
    have hsupp0 : ∀ w, w.2 ≤ 0 → g w = 0 := fun w hw => hsupp w fun hmem => not_lt_of_ge hw hmem.2.1
    rw [heatPotE_eq_trunc_conv d hsupp0 hz.2.2]
    have hae : ∀ᵐ w ∂μQ, g w ≤ essSup g μQ := ae_le_essSup
    rw [ae_restrict_iff' hQ_meas] at hae
    calc ∫⁻ w, hKT d T (z - w) * g w
        ≤ ∫⁻ w, hKT d T (z - w) * essSup g μQ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with w hw
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          by_cases hwQ : w ∈ Q
          · exact hw hwQ
          · rw [hsupp w hwQ]; exact zero_le
      _ = (∫⁻ w, hKT d T (z - w)) * essSup g μQ := by
          have hmK : Measurable (fun w => hKT d T (z - w)) :=
            (measurable_heatKernelTrunc d T).comp (measurable_const.sub measurable_id)
          exact lintegral_mul_const _ hmK
      _ = (∫⁻ w, hKT d T w) * essSup g μQ := by
          rw [lintegral_sub_left_eq_self (hKT d T) z]
      _ = ENNReal.ofReal T * essSup g μQ := by
          have h1 := lintegral_heatKernelTrunc_rpow d hT zero_lt_one (by norm_num)
          simp only [ENNReal.rpow_one, sub_self, mul_zero, sub_zero, Real.rpow_one,
            Real.rpow_zero, div_one, one_mul, Real.one_rpow] at h1
          rw [h1]
  by_cases hqT : q = ⊤
  · subst hqT
    let C_real : ℝ := T * ((μQ univ ^ (1 / p.toReal)).toReal + 1)
    have hC_pos : 0 < C_real := by
      have : 0 ≤ (μQ univ ^ (1 / p.toReal)).toReal := ENNReal.toReal_nonneg
      positivity
    let C_nn : ℝ≥0 := ⟨C_real, hC_pos.le⟩
    refine ⟨C_nn, hC_pos, fun {g} hg hsupp => ?_⟩
    by_cases hpT : p = ⊤
    · subst hpT
      refine (hinf_inf hsupp).trans (mul_le_mul_of_nonneg_right ?_ zero_le)
      have hCcoe : (C_nn : ℝ≥0∞) = ENNReal.ofReal C_real :=
        (ENNReal.ofReal_eq_coe_nnreal hC_pos.le).symm
      rw [hCcoe]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [C_real]
      have : 0 ≤ (μQ univ ^ (1 / (⊤ : ℝ≥0∞).toReal)).toReal := ENNReal.toReal_nonneg
      nlinarith
    · have hlift := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := p) (q := ⊤) le_top
        (mhPE d hg).aestronglyMeasurable (μ := μQ)
      simp only [ENNReal.toReal_top, div_zero, sub_zero] at hlift
      have hvol_ne : μQ univ ^ (1 / p.toReal) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) hQ_fin.ne
      calc eLpNorm (hPE d g) p μQ
          ≤ eLpNorm (hPE d g) ⊤ μQ * μQ univ ^ (1 / p.toReal) := hlift
        _ ≤ (ENNReal.ofReal T * eLpNorm g ⊤ μQ) * μQ univ ^ (1 / p.toReal) :=
            mul_le_mul_of_nonneg_right (hinf_inf hsupp) zero_le
        _ = (ENNReal.ofReal T * μQ univ ^ (1 / p.toReal)) * eLpNorm g ⊤ μQ := by ring
        _ ≤ (C_nn : ℝ≥0∞) * eLpNorm g ⊤ μQ := by
            refine mul_le_mul_of_nonneg_right ?_ zero_le
            rw [← ENNReal.ofReal_toReal hvol_ne, ← ENNReal.ofReal_mul hT.le]
            have hCcoe : (C_nn : ℝ≥0∞) = ENNReal.ofReal C_real :=
              (ENNReal.ofReal_eq_coe_nnreal hC_pos.le).symm
            rw [hCcoe]
            apply ENNReal.ofReal_le_ofReal
            dsimp only [C_real]; nlinarith
  have hq0 : 1 ≤ q.toReal := by
    have := ENNReal.toReal_mono hqT hq1; simpa using this
  have hq_pos : 0 < q.toReal := by linarith
  have hq_ne0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq1).ne'
  have heLp_g : ∀ {g : Space d × ℝ → ℝ≥0∞}, (∀ w, w ∉ Q → g w = 0) →
      eLpNorm g q μQ = (∫⁻ w, (g w) ^ q.toReal) ^ (1 / q.toReal) := by
    intro g hsupp
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne0 hqT]
    congr 1
    dsimp only [μQ]
    rw [← lintegral_indicator hQ_meas]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ Q
    · simp [hw]
    · simp [hw, hsupp w hw, ENNReal.zero_rpow_of_pos hq_pos]
  by_cases hpT : p = ⊤
  · subst hpT
    have hstrict : q⁻¹ < 2 / (d + 2 : ℝ≥0∞) := by
      rcases hpot with hlt | ⟨_, _, hplt⟩
      · simpa only [ENNReal.inv_top, zero_add] using hlt
      · exact absurd hplt (lt_irrefl ⊤)
    have hq_inv_lt : 1 / q.toReal < 2 / ((d : ℝ) + 2) := by
      have hL : (q⁻¹).toReal = 1 / q.toReal := by rw [ENNReal.toReal_inv, one_div]
      have hR : (2 / (d + 2 : ℝ≥0∞)).toReal = 2 / ((d : ℝ) + 2) := by
        rw [ENNReal.toReal_div, ENNReal.toReal_ofNat,
          ENNReal.toReal_add (ENNReal.natCast_ne_top d) (by norm_num),
          ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
      have hL_ne : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq_ne0
      have hR_ne : (2 : ℝ≥0∞) / (d + 2 : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.div_ne_top (by norm_num) (by positivity)
      rw [← hL, ← hR]
      exact (ENNReal.toReal_lt_toReal hL_ne hR_ne).mpr hstrict
    have hq_gt_half : ((d : ℝ) + 2) / 2 < q.toReal := by
      have h2 : 2 / ((d : ℝ) + 2) = 1 / (((d : ℝ) + 2) / 2) := by field_simp [hd2_pos.ne']
      rw [h2] at hq_inv_lt
      exact (one_div_lt_one_div hq_pos (by positivity)).mp hq_inv_lt
    have hq_gt1 : 1 < q.toReal := by linarith
    let q' : ℝ := q.toReal / (q.toReal - 1)
    have hconj : q'.HolderConjugate q.toReal := by
      rw [Real.holderConjugate_iff]
      have hqm1 : 0 < q.toReal - 1 := by linarith
      refine ⟨by dsimp only [q']; rw [one_lt_div hqm1]; linarith, ?_⟩
      dsimp only [q']; field_simp [hq_pos.ne', hqm1.ne']; ring
    have hq'0 : 0 < q' := hconj.pos
    have hc_pos : 0 < 1 - (d : ℝ) / 2 * (q' - 1) := by
      have hq'm1 : q' - 1 = 1 / (q.toReal - 1) := by
        dsimp only [q']; have : q.toReal - 1 ≠ 0 := by linarith
        field_simp [this]; ring
      rw [hq'm1, sub_pos, mul_one_div, div_lt_one (by linarith)]
      linarith
    let C_real : ℝ := (q' ^ (-(d : ℝ) / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2 * (q' - 1)) *
        (T ^ (1 - (d : ℝ) / 2 * (q' - 1)) / (1 - (d : ℝ) / 2 * (q' - 1)))) ^ (1 / q')
    have hC_pos : 0 < C_real := by positivity
    let C_nn : ℝ≥0 := ⟨C_real, hC_pos.le⟩
    refine ⟨C_nn, hC_pos, fun {g} hg hsupp => ?_⟩
    rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm, heLp_g hsupp]
    change essSup (hPE d g) μQ ≤ (C_nn : ℝ≥0∞) * (∫⁻ w, (g w) ^ q.toReal) ^ (1 / q.toReal)
    refine essSup_le_of_ae_le _ (ae_restrict_of_forall_mem hQ_meas fun z hz => ?_)
    have hsupp0 : ∀ w, w.2 ≤ 0 → g w = 0 := fun w hw => hsupp w fun hmem => not_lt_of_ge hw hmem.2.1
    rw [heatPotE_eq_trunc_conv d hsupp0 hz.2.2]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (Space d × ℝ)) hconj
      (f := fun w => hKT d T (z - w)) (g := g)
      ((measurable_heatKernelTrunc d T).comp (measurable_const.sub measurable_id)).aemeasurable
      hg.aemeasurable
    refine hH.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
    rw [lintegral_sub_left_eq_self (fun w => (hKT d T w) ^ q') z,
      lintegral_heatKernelTrunc_rpow d hT hq'0 hc_pos,
      ENNReal.ofReal_rpow_of_pos (by positivity)]
    dsimp only [C_nn, C_real]
    exact (ENNReal.ofReal_eq_coe_nnreal hC_pos.le).le
  have hp0 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpT hp1; simpa using this
  have hp_pos : 0 < p.toReal := by linarith
  have hp_ne0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hreal_pot : 1 / q.toReal < 1 / p.toReal + 2 / ((d : ℝ) + 2) ∨
      (1 / q.toReal = 1 / p.toReal + 2 / ((d : ℝ) + 2) ∧ 1 < q.toReal) := by
    have hL : (q⁻¹).toReal = 1 / q.toReal := by rw [ENNReal.toReal_inv, one_div]
    have hR : (p⁻¹ + 2 / (d + 2 : ℝ≥0∞)).toReal = 1 / p.toReal + 2 / ((d : ℝ) + 2) := by
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp_ne0)
          (ENNReal.div_ne_top (by norm_num) (by positivity)),
        ENNReal.toReal_inv, one_div, ENNReal.toReal_div, ENNReal.toReal_ofNat,
        ENNReal.toReal_add (ENNReal.natCast_ne_top d) (by norm_num),
        ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    have hL_ne : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq_ne0
    have hR_ne : p⁻¹ + 2 / (d + 2 : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr hp_ne0,
        ENNReal.div_ne_top (by norm_num) (by positivity)⟩
    rcases hpot with hlt | ⟨heq, hq_gt, _⟩
    · left; rw [← hL, ← hR]; exact (ENNReal.toReal_lt_toReal hL_ne hR_ne).mpr hlt
    · right
      refine ⟨by rw [← hL, ← hR, heq], ?_⟩
      have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqT).mpr hq_gt
      simpa using this
  rcases hreal_pot with hsub | ⟨heq, hq_gt⟩
  ·
    have hyoung_ge : ∀ {p' : ℝ≥0∞}, p' ≠ 0 → p' ≠ ⊤ → q.toReal ≤ p'.toReal →
        1 / q.toReal < 1 / p'.toReal + 2 / ((d : ℝ) + 2) →
        ∃ C : ℝ≥0, 0 < C ∧ ∀ {g : Space d × ℝ → ℝ≥0∞}, Measurable g →
          (∀ w, w ∉ Q → g w = 0) →
          eLpNorm (hPE d g) p' μQ ≤ (C : ℝ≥0∞) * eLpNorm g q μQ := by
      intro p' hp'0 hp'T hqp' hsub'
      have hp'_pos : 0 < p'.toReal := lt_of_lt_of_le hq_pos hqp'
      have hp'1 : 1 ≤ p'.toReal := le_trans hq0 hqp'
      have hinv_le : 1 / p'.toReal ≤ 1 / q.toReal := one_div_le_one_div_of_le hq_pos hqp'
      have hinv_s_pos : 0 < 1 + 1 / p'.toReal - 1 / q.toReal := by
        have : 1 / q.toReal ≤ 1 := by rw [div_le_one hq_pos]; exact hq0
        have : 0 < 1 / p'.toReal := by positivity
        linarith
      let s : ℝ := 1 / (1 + 1 / p'.toReal - 1 / q.toReal)
      have hs0 : 0 < s := by positivity
      have hs1 : 1 ≤ s := by dsimp only [s]; rw [one_le_div hinv_s_pos]; linarith
      have hrel : 1 / p'.toReal + 1 = 1 / q.toReal + 1 / s := by
        dsimp only [s]; rw [one_div_one_div]; ring
      have hc_pos : 0 < 1 - (d : ℝ) / 2 * (s - 1) := by
        have h1s : 1 / s > (d : ℝ) / ((d : ℝ) + 2) := by
          have : 1 / s = 1 + 1 / p'.toReal - 1 / q.toReal := by dsimp only [s]; rw [one_div_one_div]
          have hd_id : (d : ℝ) / ((d : ℝ) + 2) = 1 - 2 / ((d : ℝ) + 2) := by
            field_simp [hd2_pos.ne']; ring
          linarith
        have hs_lt : s < ((d : ℝ) + 2) / (d : ℝ) := by
          have hinv : (d : ℝ) / ((d : ℝ) + 2) = 1 / (((d : ℝ) + 2) / (d : ℝ)) := by
            field_simp [hd_pos.ne', hd2_pos.ne']
          rw [hinv] at h1s
          exact (one_div_lt_one_div (by positivity) hs0).mp h1s
        have hs_sub : s - 1 < 2 / (d : ℝ) := by
          have : ((d : ℝ) + 2) / (d : ℝ) - 1 = 2 / (d : ℝ) := by field_simp [hd_pos.ne']; ring
          linarith
        have hmul : (d : ℝ) / 2 * (s - 1) < 1 := by
          have := mul_lt_mul_of_pos_left hs_sub (show 0 < (d : ℝ) / 2 by positivity)
          have h1 : (d : ℝ) / 2 * (2 / (d : ℝ)) = 1 := by field_simp [hd_pos.ne']
          linarith
        linarith
      let C_real : ℝ := (s ^ (-(d : ℝ) / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2 * (s - 1)) *
          (T ^ (1 - (d : ℝ) / 2 * (s - 1)) / (1 - (d : ℝ) / 2 * (s - 1)))) ^ (1 / s)
      have hC_pos : 0 < C_real := by positivity
      let C_nn : ℝ≥0 := ⟨C_real, hC_pos.le⟩
      refine ⟨C_nn, hC_pos, fun {g} hg hsupp => ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp'0 hp'T, heLp_g hsupp]
      have hsupp0 : ∀ w, w.2 ≤ 0 → g w = 0 := fun w hw => hsupp w fun hmem => not_lt_of_ge hw hmem.2.1
      have hQ_le : ∫⁻ z in Q, (hPE d g z) ^ p'.toReal ≤
          ∫⁻ z, (∫⁻ w, hKT d T (z - w) * g w) ^ p'.toReal := by
        calc ∫⁻ z in Q, (hPE d g z) ^ p'.toReal
            = ∫⁻ z in Q, (∫⁻ w, hKT d T (z - w) * g w) ^ p'.toReal := by
              refine setLIntegral_congr_fun hQ_meas fun z hz => ?_
              rw [heatPotE_eq_trunc_conv d hsupp0 hz.2.2]
          _ ≤ ∫⁻ z, (∫⁻ w, hKT d T (z - w) * g w) ^ p'.toReal :=
              setLIntegral_le_lintegral _ _
      have hY := lintegral_conv_young (volume : Measure (Space d × ℝ))
        (measurable_heatKernelTrunc d T) hg hp'1 hq0 hs1 hrel
      calc (∫⁻ z in Q, (hPE d g z) ^ p'.toReal) ^ (1 / p'.toReal)
          ≤ (∫⁻ z, (∫⁻ w, hKT d T (z - w) * g w) ^ p'.toReal) ^ (1 / p'.toReal) :=
            ENNReal.rpow_le_rpow hQ_le (by positivity)
        _ ≤ (∫⁻ z, (hKT d T z) ^ s) ^ (1 / s) *
              (∫⁻ w, (g w) ^ q.toReal) ^ (1 / q.toReal) := hY
        _ = (C_nn : ℝ≥0∞) * (∫⁻ w, (g w) ^ q.toReal) ^ (1 / q.toReal) := by
            congr 1
            rw [lintegral_heatKernelTrunc_rpow d hT hs0 hc_pos,
              ENNReal.ofReal_rpow_of_pos (by positivity)]
            dsimp only [C_nn, C_real]
            exact ENNReal.ofReal_eq_coe_nnreal hC_pos.le
    by_cases hqp : q.toReal ≤ p.toReal
    · exact hyoung_ge hp_ne0 hpT hqp hsub
    · push Not at hqp
      obtain ⟨C0, hC0_pos, hbd⟩ := hyoung_ge hq_ne0 hqT le_rfl (by linarith [show 0 < 2 / ((d : ℝ) + 2) by positivity])
      have hpq_e : p ≤ q := (ENNReal.toReal_le_toReal hpT hqT).mp hqp.le
      have hexp_nn : 0 ≤ 1 / p.toReal - 1 / q.toReal := by
        rw [sub_nonneg]; exact one_div_le_one_div_of_le hp_pos hqp.le
      have hvol_ne : μQ univ ^ (1 / p.toReal - 1 / q.toReal) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hexp_nn hQ_fin.ne
      let C_real : ℝ := (C0 : ℝ) * ((μQ univ ^ (1 / p.toReal - 1 / q.toReal)).toReal + 1)
      have hC_pos : 0 < C_real := by
        have : (0 : ℝ) < (C0 : ℝ) := hC0_pos
        have : 0 ≤ (μQ univ ^ (1 / p.toReal - 1 / q.toReal)).toReal := ENNReal.toReal_nonneg
        positivity
      let C_nn : ℝ≥0 := ⟨C_real, hC_pos.le⟩
      refine ⟨C_nn, hC_pos, fun {g} hg hsupp => ?_⟩
      have hlift := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq_e
        (mhPE d hg).aestronglyMeasurable (μ := μQ)
      calc eLpNorm (hPE d g) p μQ
          ≤ eLpNorm (hPE d g) q μQ * μQ univ ^ (1 / p.toReal - 1 / q.toReal) := hlift
        _ ≤ ((C0 : ℝ≥0∞) * eLpNorm g q μQ) * μQ univ ^ (1 / p.toReal - 1 / q.toReal) :=
            mul_le_mul_of_nonneg_right (hbd hg hsupp) zero_le
        _ = ((C0 : ℝ≥0∞) * μQ univ ^ (1 / p.toReal - 1 / q.toReal)) * eLpNorm g q μQ := by ring
        _ ≤ (C_nn : ℝ≥0∞) * eLpNorm g q μQ := by
            refine mul_le_mul_of_nonneg_right ?_ zero_le
            rw [← ENNReal.ofReal_toReal hvol_ne]
            have hC0coe : (C0 : ℝ≥0∞) = ENNReal.ofReal (C0 : ℝ) :=
              (ENNReal.ofReal_eq_coe_nnreal C0.coe_nonneg).symm
            have hCcoe : (C_nn : ℝ≥0∞) = ENNReal.ofReal C_real :=
              (ENNReal.ofReal_eq_coe_nnreal hC_pos.le).symm
            rw [hC0coe, hCcoe, ← ENNReal.ofReal_mul C0.coe_nonneg]
            apply ENNReal.ofReal_le_ofReal
            dsimp only [C_real]; nlinarith [C0.coe_nonneg]
  ·
    obtain ⟨C, hC_pos, hbd⟩ := heatPotE_critical hd hq_gt heq hp_pos
    refine ⟨C, hC_pos, fun {g} hg hsupp => ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hpT, heLp_g hsupp]
    exact (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)).trans (hbd hg)
end MO418304
namespace MO418304
open OMA.S_mo_418304 MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal BigOperators Distributions
lemma hcs_tt {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    Tendsto f atBot (nhds 0) ∧ Tendsto f atTop (nhds 0) := by
  obtain ⟨R, hR⟩ := hf.isBounded.subset_closedBall (0 : ℝ)
  have hzero : ∀ x : ℝ, R < |x| → f x = 0 := fun x hx => by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb
    linarith
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (-max R 0)] with x hx
    have hgt : R < |x| := by
      have : x < -R := lt_of_lt_of_le hx (neg_le_neg (le_max_left R 0))
      rw [abs_of_neg (lt_of_lt_of_le hx (by linarith [le_max_right R 0]))]; linarith
    exact (hzero x hgt).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max R 0)] with x hx
    have hgt : R < |x| := by
      have hpos : 0 < x := lt_of_le_of_lt (le_max_right R 0) hx
      rw [abs_of_pos hpos]; exact lt_of_le_of_lt (le_max_left R 0) hx
    exact (hzero x hgt).symm
lemma io_co_ct {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {f : X → ℝ} {S : Set X}
    (hS : IsClosed S) (hcont : ContinuousOn f S) (hcs : HasCompactSupport f) :
    IntegrableOn f S μ := by
  let K : Set X := tsupport f ∩ S
  have hK : IsCompact K := hcs.inter_right hS
  have hK_int : IntegrableOn f K μ := (hcont.mono inter_subset_right).integrableOn_compact hK
  have heq : EqOn (indicator K f) (indicator S f) univ := fun x _ => by
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
      by_cases hxt : x ∈ tsupport f
      · rw [indicator_of_mem (show x ∈ K from ⟨hxt, hxS⟩)]
      · rw [indicator_of_notMem (fun h => hxt h.1), image_eq_zero_of_notMem_tsupport hxt]
    · rw [indicator_of_notMem hxS, indicator_of_notMem (fun h => hxS h.2)]
  have h1 : Integrable (indicator K f) μ := (integrable_indicator_iff hK.measurableSet).mpr hK_int
  have h2 : Integrable (indicator S f) μ := h1.congr (ae_of_all _ fun x => heq (mem_univ x))
  exact (integrable_indicator_iff hS.measurableSet).mp h2
lemma dx_c {d : ℕ} {U : Opens (Space d × ℝ)} (φ : 𝓓(U, ℝ)) :
    Continuous (dx φ) := by
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (φ : Space d × ℝ → ℝ) := φ.contDiff
  have hfd : Continuous (fderiv ℝ (φ : Space d × ℝ → ℝ)) := hφ_cd.continuous_fderiv (by decide)
  have hcomp : dx φ = fun z =>
      (InnerProductSpace.toDual ℝ (Space d)).symm
        ((fderiv ℝ (φ : Space d × ℝ → ℝ) z).comp (ContinuousLinearMap.inl ℝ (Space d) ℝ)) := by
    funext z; unfold dx
    have hf : HasFDerivAt (fun x => φ (x, z.2))
        ((fderiv ℝ (φ : Space d × ℝ → ℝ) z).comp (ContinuousLinearMap.inl ℝ (Space d) ℝ)) z.1 :=
      (hφ_cd.differentiable (by decide) z).hasFDerivAt.comp z.1
        ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hf)).gradient
  rw [hcomp]
  exact (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ (Space d) (Space d × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ (Space d) ℝ)).continuous.comp hfd)
lemma dt_c {d : ℕ} {U : Opens (Space d × ℝ)} (φ : 𝓓(U, ℝ)) :
    Continuous (dt φ) := by
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (φ : Space d × ℝ → ℝ) := φ.contDiff
  have hfd : Continuous (fderiv ℝ (φ : Space d × ℝ → ℝ)) := hφ_cd.continuous_fderiv (by decide)
  have hcomp : dt φ = fun z => (fderiv ℝ (φ : Space d × ℝ → ℝ) z) (0, 1) := by
    funext z; unfold dt
    exact ((hφ_cd.differentiable (by decide) z).hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
  rw [hcomp]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : Space d), (1 : ℝ))).continuous.comp hfd
lemma dx_cs {d : ℕ} {U : Opens (Space d × ℝ)} (φ : 𝓓(U, ℝ)) :
    HasCompactSupport (dx φ) := by
  refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun z hz => ?_
  by_contra hnot
  have h0 : (fun x => φ (x, z.2)) =ᶠ[nhds z.1] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto ((continuous_id.prodMk continuous_const).continuousAt)
  have : dx φ z = 0 := by
    unfold dx
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (by simpa using (hasFDerivAt_const (0 : ℝ) z.1).congr_of_eventuallyEq h0)).gradient
  exact hz this
lemma dt_cs {d : ℕ} {U : Opens (Space d × ℝ)} (φ : 𝓓(U, ℝ)) :
    HasCompactSupport (dt φ) := by
  refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun z hz => ?_
  by_contra hnot
  have h0 : (fun s => φ (z.1, s)) =ᶠ[nhds z.2] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto ((continuous_const.prodMk continuous_id).continuousAt)
  have : dt φ z = 0 := by
    unfold dt
    exact ((hasDerivAt_const z.2 (0 : ℝ)).congr_of_eventuallyEq h0).deriv
  exact hz this
lemma hcs_sl {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [R1Space X] [Zero E] {f : X × Y → E} (hf : HasCompactSupport f) (t : Y) :
    HasCompactSupport (fun x : X => f (x, t)) := by
  refine HasCompactSupport.of_support_subset_isCompact (hf.image continuous_fst) fun x hx => ?_
  exact ⟨(x, t), subset_tsupport f hx, rfl⟩
lemma intHK (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : Space d => hK d x t) volume := by
  simpa using intHKp d ht zero_lt_one
noncomputable def tBO {h : ℝ} (hh : 0 < h) : ContDiffBump (0 : ℝ) :=
  ⟨h / 2, h, half_pos hh, half_lt_self hh⟩
noncomputable def tB {h : ℝ} (hh : 0 < h) : ℝ → ℝ :=
  (tBO hh).normed volume
lemma tB_cd {h : ℝ} (hh : 0 < h) : ContDiff ℝ (⊤ : ℕ∞) (tB hh) :=
  (tBO hh).contDiff_normed
lemma tB_cs {h : ℝ} (hh : 0 < h) : HasCompactSupport (tB hh) :=
  (tBO hh).hasCompactSupport_normed
lemma tB_nn {h : ℝ} (hh : 0 < h) (t : ℝ) : 0 ≤ tB hh t :=
  (tBO hh).nonneg_normed t
lemma tB_i {h : ℝ} (hh : 0 < h) : ∫ t : ℝ, tB hh t = 1 :=
  (tBO hh).integral_normed
lemma tB_ev {h : ℝ} (hh : 0 < h) (t : ℝ) : tB hh (-t) = tB hh t := by
  unfold tB
  rw [ContDiffBump.normed_def, ContDiffBump.normed_def, ContDiffBump.neg]
lemma tB_z {h : ℝ} (hh : 0 < h) {t : ℝ} (ht : h ≤ |t|) :
    tB hh t = 0 := by
  by_contra hne
  have hmem : t ∈ Function.support (tB hh) := hne
  rw [show Function.support (tB hh) = Metric.ball (0 : ℝ) h from
    (tBO hh).support_normed_eq] at hmem
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  linarith
lemma tB_int {h : ℝ} (hh : 0 < h) : Integrable (tB hh) volume :=
  (tB_cd hh).continuous.integrable_of_hasCompactSupport (tB_cs hh)
noncomputable def sBO (d : ℕ) {r : ℝ} (hr : 0 < r) : ContDiffBump (0 : Space d) :=
  ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
noncomputable def sB (d : ℕ) {r : ℝ} (hr : 0 < r) : Space d → ℝ :=
  (sBO d hr).normed volume
lemma sB_cd (d : ℕ) {r : ℝ} (hr : 0 < r) : ContDiff ℝ (⊤ : ℕ∞) (sB d hr) :=
  (sBO d hr).contDiff_normed
lemma sB_cs (d : ℕ) {r : ℝ} (hr : 0 < r) : HasCompactSupport (sB d hr) :=
  (sBO d hr).hasCompactSupport_normed
lemma sB_nn (d : ℕ) {r : ℝ} (hr : 0 < r) (x : Space d) : 0 ≤ sB d hr x :=
  (sBO d hr).nonneg_normed x
lemma sB_i (d : ℕ) {r : ℝ} (hr : 0 < r) : ∫ x : Space d, sB d hr x = 1 :=
  (sBO d hr).integral_normed
noncomputable def iBO {a b : ℝ} (hab : a < b) : ContDiffBump ((a + b) / 2) :=
  ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
noncomputable def iB {a b : ℝ} (hab : a < b) : ℝ → ℝ :=
  (iBO hab).normed volume
lemma iB_cd {a b : ℝ} (hab : a < b) : ContDiff ℝ (⊤ : ℕ∞) (iB hab) :=
  (iBO hab).contDiff_normed
lemma iB_cs {a b : ℝ} (hab : a < b) :
    HasCompactSupport (iB hab) :=
  (iBO hab).hasCompactSupport_normed
lemma iB_nn {a b : ℝ} (hab : a < b) (t : ℝ) : 0 ≤ iB hab t :=
  (iBO hab).nonneg_normed t
lemma iB_i {a b : ℝ} (hab : a < b) : ∫ t : ℝ, iB hab t = 1 :=
  (iBO hab).integral_normed
lemma iB_sp {a b : ℝ} (hab : a < b) :
    Function.support (iB hab) = Ioo a b := by
  rw [show Function.support (iB hab) = Metric.ball ((a + b) / 2) ((b - a) / 2) from
    (iBO hab).support_normed_eq]
  ext t
  simp only [Metric.mem_ball, Real.dist_eq, abs_lt, mem_Ioo]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
lemma iB_zl {a b : ℝ} (hab : a < b) {t : ℝ} (ht : t ≤ a) :
    iB hab t = 0 := by
  by_contra hne
  have hmem : t ∈ Ioo a b := by rw [← iB_sp hab]; exact hne
  linarith [hmem.1]
lemma iB_zg {a b : ℝ} (hab : a < b) {t : ℝ} (ht : b ≤ t) :
    iB hab t = 0 := by
  by_contra hne
  have hmem : t ∈ Ioo a b := by rw [← iB_sp hab]; exact hne
  linarith [hmem.2]
lemma iB_pos {a b : ℝ} (hab : a < b) {t : ℝ} (ht : t ∈ Ioo a b) :
    0 < iB hab t := by
  have hne : iB hab t ≠ 0 := by
    have : t ∈ Function.support (iB hab) := by rw [iB_sp hab]; exact ht
    exact this
  exact lt_of_le_of_ne (iB_nn hab t) (Ne.symm hne)
noncomputable def sR {a b : ℝ} (hab : a < b) (r : ℝ) : ℝ :=
  ∫ t in a..r, iB hab t
lemma sR_hd {a b : ℝ} (hab : a < b) (r : ℝ) :
    HasDerivAt (sR hab) (iB hab r) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((iB_cd hab).continuous.intervalIntegrable a r)
    (iB_cd hab).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    (iB_cd hab).continuous.continuousAt
lemma sR_d {a b : ℝ} (hab : a < b) :
    deriv (sR hab) = iB hab := by
  funext r; exact (sR_hd hab r).deriv
lemma sR_cd {a b : ℝ} (hab : a < b) : ContDiff ℝ (⊤ : ℕ∞) (sR hab) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun r => (sR_hd hab r).differentiableAt, ?_⟩
  rw [sR_d]
  exact iB_cd hab
lemma sR_z {a b : ℝ} (hab : a < b) {r : ℝ} (hr : r ≤ a) :
    sR hab r = 0 := by
  unfold sR
  rw [intervalIntegral.integral_of_ge hr]
  have hzero : ∀ t ∈ Ioc r a, iB hab t = 0 := fun t ht =>
    iB_zl hab ht.2
  rw [setIntegral_eq_zero_of_forall_eq_zero hzero, neg_zero]
lemma sR_1 {a b : ℝ} (hab : a < b) {r : ℝ} (hr : b ≤ r) :
    sR hab r = 1 := by
  unfold sR
  rw [intervalIntegral.integral_of_le (le_trans hab.le hr), ← iB_i hab]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
  rcases ht with hle | hgt
  · exact iB_zl hab hle
  · exact iB_zg hab (le_trans hr hgt.le)
lemma sR_nn {a b : ℝ} (hab : a < b) (r : ℝ) : 0 ≤ sR hab r := by
  by_cases hr : r ≤ a
  · rw [sR_z hab hr]
  · push Not at hr
    unfold sR
    rw [intervalIntegral.integral_of_le hr.le]
    exact setIntegral_nonneg measurableSet_Ioc fun t _ => iB_nn hab t
lemma sR_le1 {a b : ℝ} (hab : a < b) (r : ℝ) : sR hab r ≤ 1 := by
  by_cases hr : r ≤ a
  · rw [sR_z hab hr]; exact zero_le_one
  · push Not at hr
    unfold sR
    rw [intervalIntegral.integral_of_le hr.le, ← iB_i hab]
    exact setIntegral_le_integral
      ((iB_cd hab).continuous.integrable_of_hasCompactSupport
        (iB_cs hab))
      (ae_of_all _ fun t => iB_nn hab t)
lemma sR_db {a b : ℝ} (hab : a < b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, |iB hab r| ≤ M := by
  obtain ⟨M, hM⟩ := (iB_cd hab).continuous.bounded_above_of_compact_support
    (iB_cs hab)
  refine ⟨max M 0, le_max_right _ _, fun r => ?_⟩
  have hr : |iB hab r| ≤ M := by simpa [Real.norm_eq_abs] using hM r
  exact hr.trans (le_max_left _ _)
noncomputable def pA {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..r, sR (show δ < 2 * δ by linarith) y
lemma pA_hd {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    HasDerivAt (pA hδ) (sR (show δ < 2 * δ by linarith) r) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((sR_cd _).continuous.intervalIntegrable 0 r)
    (sR_cd _).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    (sR_cd _).continuous.continuousAt
lemma pA_z {δ : ℝ} (hδ : 0 < δ) : pA hδ 0 = 0 := by
  unfold pA; exact intervalIntegral.integral_same
lemma pA_nn {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : 0 ≤ pA hδ r := by
  unfold pA
  by_cases hr : 0 ≤ r
  · rw [intervalIntegral.integral_of_le hr]
    exact setIntegral_nonneg measurableSet_Ioc fun y _ => sR_nn _ y
  · push Not at hr
    rw [intervalIntegral.integral_of_ge hr.le]
    have hzero : ∀ y ∈ Ioc r 0, sR (show δ < 2 * δ by linarith) y = 0 := fun y hy =>
      sR_z _ (le_trans hy.2 hδ.le)
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero, neg_zero]
lemma sub_pA {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    max (r - 2 * δ) 0 ≤ pA hδ r := by
  refine max_le ?_ (pA_nn hδ r)
  by_cases hr : r ≤ 2 * δ
  · linarith [pA_nn hδ r]
  · push Not at hr
    have hcont : Continuous (sR (show δ < 2 * δ by linarith)) :=
      (sR_cd _).continuous
    unfold pA
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (2 * δ)) (hcont.intervalIntegrable (2 * δ) r)]
    have h1 : 0 ≤ ∫ y in (0 : ℝ)..(2 * δ), sR (show δ < 2 * δ by linarith) y := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_nonneg measurableSet_Ioc fun y _ => sR_nn _ y
    have h2 : ∫ y in (2 * δ)..r, sR (show δ < 2 * δ by linarith) y = r - 2 * δ := by
      rw [intervalIntegral.integral_of_le hr.le]
      have heq : ∀ y ∈ Ioc (2 * δ) r, sR (show δ < 2 * δ by linarith) y = 1 :=
        fun y hy => sR_1 _ hy.1.le
      rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioc_of_le hr.le]
    linarith
lemma pA_max {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    pA hδ r ≤ max r 0 := by
  unfold pA
  by_cases hr : 0 ≤ r
  · rw [intervalIntegral.integral_of_le hr, max_eq_left hr]
    calc ∫ y in Ioc 0 r, sR (show δ < 2 * δ by linarith) y
        ≤ ∫ _ in Ioc 0 r, (1 : ℝ) := by
          refine setIntegral_mono_on
            (sR_cd _).continuous.integrableOn_Ioc
            (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioc fun y _ => sR_le1 _ y
      _ = r := by rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hr, sub_zero]
  · push Not at hr
    rw [intervalIntegral.integral_of_ge hr.le]
    have hzero : ∀ y ∈ Ioc r 0, sR (show δ < 2 * δ by linarith) y = 0 := fun y hy =>
      sR_z _ (le_trans hy.2 hδ.le)
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero, neg_zero]
    exact le_max_right _ _
lemma tendsto_integral_norm_sub_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E → ℝ} (hF : Integrable F μ) :
    Tendsto (fun y : E => ∫ x : E, |F (x - y) - F x| ∂μ) (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hF_lp : MemLp F 1 μ := memLp_one_iff_integrable.mpr hF
  have hε3 : ENNReal.ofReal (ε / 3) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨g, hgc, hFg_le, hg_cont, hg_lp⟩ :=
    hF_lp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε3
  have hg_int : Integrable g μ := memLp_one_iff_integrable.mp hg_lp
  have hFg_int : ∫ x, |F x - g x| ∂μ ≤ ε / 3 := by
    rw [eLpNorm_one_eq_lintegral_enorm] at hFg_le
    change ∫⁻ x, ‖F x - g x‖ₑ ∂μ ≤ ENNReal.ofReal (ε / 3) at hFg_le
    have habs : Integrable (fun x => |F x - g x|) μ := (hF.sub hg_int).abs
    have h2 : ∫⁻ x, ‖F x - g x‖ₑ ∂μ = ENNReal.ofReal (∫ x, |F x - g x| ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal habs (ae_of_all _ fun _ => abs_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [Real.enorm_eq_ofReal_abs]
    rw [h2] at hFg_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hFg_le
  let K : Set E := Metric.cthickening 1 (tsupport g)
  have hK_comp : IsCompact K := IsCompact.cthickening hgc
  have hK_fin : μ K < ⊤ := hK_comp.measure_lt_top
  have hK_vol : 0 ≤ (μ K).toReal := ENNReal.toReal_nonneg
  have hg_uc : UniformContinuous g := hgc.uniformContinuous_of_continuous hg_cont
  rw [Metric.uniformContinuous_iff] at hg_uc
  let η : ℝ := ε / (3 * ((μ K).toReal + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := hg_uc η hη
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun y hy => ?_⟩
  rw [dist_zero_right] at hy
  have hy_δ : ‖y‖ < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy_1 : ‖y‖ < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hF_tr : Integrable (fun x => F (x - y)) μ := hF.comp_sub_right y
  have hg_tr : Integrable (fun x => g (x - y)) μ := hg_int.comp_sub_right y
  have htri : ∀ x, |F (x - y) - F x| ≤
      |F (x - y) - g (x - y)| + |g (x - y) - g x| + |g x - F x| := fun x => by
    have h1 := abs_sub_le (F (x - y)) (g (x - y)) (F x)
    have h2 := abs_sub_le (g (x - y)) (g x) (F x)
    linarith
  have h1_eq : ∫ x, |F (x - y) - g (x - y)| ∂μ = ∫ x, |F x - g x| ∂μ :=
    integral_sub_right_eq_self (fun x => |F x - g x|) y
  have h3_eq : ∫ x, |g x - F x| ∂μ = ∫ x, |F x - g x| ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => abs_sub_comm _ _)
  have h2_le : ∫ x, |g (x - y) - g x| ∂μ ≤ η * (μ K).toReal := by
    have hsupp_sub : ∀ x, x ∉ K → |g (x - y) - g x| = 0 := fun x hx => by
      have hx1 : x ∉ tsupport g := fun h => hx (Metric.self_subset_cthickening (δ := 1) (E := tsupport g) h)
      have hx2 : x - y ∉ tsupport g := fun h => by
        apply hx
        rw [Metric.mem_cthickening_iff]
        calc Metric.infEDist x (tsupport g)
            ≤ edist x (x - y) := Metric.infEDist_le_edist_of_mem h
          _ = ENNReal.ofReal (dist x (x - y)) := edist_dist x (x - y)
          _ = ENNReal.ofReal ‖y‖ := by rw [dist_eq_norm, sub_sub_cancel]
          _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hy_1.le
      rw [image_eq_zero_of_notMem_tsupport hx1, image_eq_zero_of_notMem_tsupport hx2, sub_self, abs_zero]
    have hbd_pt : ∀ x, |g (x - y) - g x| ≤ indicator K (fun _ => η) x := fun x => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        have hdist : dist (x - y) x < δ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy_δ
        exact (hδ hdist).le
      · rw [indicator_of_notMem hx, hsupp_sub x hx]
    calc ∫ x, |g (x - y) - g x| ∂μ
        ≤ ∫ x, indicator K (fun _ => η) x ∂μ :=
          integral_mono (hg_tr.sub hg_int).abs
            ((integrable_indicator_iff hK_comp.measurableSet).mpr
              (integrableOn_const (hs := hK_fin.ne))) hbd_pt
      _ = η * (μ K).toReal := by
          rw [integral_indicator hK_comp.measurableSet, setIntegral_const, smul_eq_mul,
            Measure.real, mul_comm]
  have hη_lt : η * (μ K).toReal < ε / 3 := by
    dsimp only [η]
    have hden : 0 < (μ K).toReal + 1 := by linarith
    have : (μ K).toReal / ((μ K).toReal + 1) < 1 := (div_lt_one hden).mpr (by linarith)
    calc ε / (3 * ((μ K).toReal + 1)) * (μ K).toReal
        = (ε / 3) * ((μ K).toReal / ((μ K).toReal + 1)) := by field_simp [hden.ne']
      _ < (ε / 3) * 1 := mul_lt_mul_of_pos_left this (by linarith)
      _ = ε / 3 := mul_one _
  have hi1 : Integrable (fun x => |F (x - y) - g (x - y)|) μ := (hF_tr.sub hg_tr).abs
  have hi2 : Integrable (fun x => |g (x - y) - g x|) μ := (hg_tr.sub hg_int).abs
  have hi3 : Integrable (fun x => |g x - F x|) μ := (hg_int.sub hF).abs
  have hi12 : Integrable (fun x => |F (x - y) - g (x - y)| + |g (x - y) - g x|) μ := hi1.add hi2
  calc ∫ x, |F (x - y) - F x| ∂μ
      ≤ ∫ x, ((|F (x - y) - g (x - y)| + |g (x - y) - g x|) + |g x - F x|) ∂μ :=
        integral_mono (hF_tr.sub hF).abs (hi12.add hi3) htri
    _ = (∫ x, (|F (x - y) - g (x - y)| + |g (x - y) - g x|) ∂μ) + (∫ x, |g x - F x| ∂μ) :=
        integral_add hi12 hi3
    _ = (∫ x, |F (x - y) - g (x - y)| ∂μ) + (∫ x, |g (x - y) - g x| ∂μ) + (∫ x, |g x - F x| ∂μ) := by
        rw [integral_add hi1 hi2]
    _ = 2 * (∫ x, |F x - g x| ∂μ) + ∫ x, |g (x - y) - g x| ∂μ := by rw [h1_eq, h3_eq]; ring
    _ < 2 * (ε / 3) + ε / 3 := by linarith
    _ = ε := by ring
lemma tendsto_conv_L1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {ι : Type*} {l : Filter ι} {K : ι → E → ℝ}
    (hK_meas : ∀ᶠ i in l, Measurable (K i))
    (hK_nonneg : ∀ᶠ i in l, ∀ y, 0 ≤ K i y)
    (hK_int : ∀ᶠ i in l, Integrable (K i) μ)
    (hK_one : ∀ᶠ i in l, ∫ y, K i y ∂μ = 1)
    (hK_tail : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => ∫ y in {y : E | δ ≤ ‖y‖}, K i y ∂μ) l (nhds 0))
    {F : E → ℝ} (hF_int : Integrable F μ) :
    Tendsto (fun i => ∫ x : E, |(∫ y : E, K i y * F (x - y) ∂μ) - F x| ∂μ) l (nhds 0) := by
  let F' : E → ℝ := hF_int.aestronglyMeasurable.mk F
  have hF'_m : Measurable F' := hF_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hF'_ae : F =ᵐ[μ] F' := hF_int.aestronglyMeasurable.ae_eq_mk
  have hF' : Integrable F' μ := hF_int.congr hF'_ae
  have hcongr_conv : ∀ i, (∫ x : E, |(∫ y : E, K i y * F (x - y) ∂μ) - F x| ∂μ) =
      ∫ x : E, |(∫ y : E, K i y * F' (x - y) ∂μ) - F' x| ∂μ := fun i => by
    refine integral_congr_ae ?_
    filter_upwards [hF'_ae] with x hx
    congr 2
    refine integral_congr_ae ?_
    have htr_ae : (fun y => F (x - y)) =ᵐ[μ] (fun y => F' (x - y)) :=
      (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae_eq_comp hF'_ae
    filter_upwards [htr_ae] with y hy
    rw [hy]
  simp_rw [hcongr_conv]
  have htr := tendsto_integral_norm_sub_translate hF'
  rw [Metric.tendsto_nhds] at htr ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (htr (ε / 2) (half_pos hε))
  let M : ℝ := 2 * ∫ x, |F' x| ∂μ + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∫ x, |F' x| ∂μ := integral_nonneg fun _ => abs_nonneg _
    linarith
  have htail_ev := Metric.tendsto_nhds.mp (hK_tail δ hδ_pos) (ε / (2 * M)) (by positivity)
  filter_upwards [hK_meas, hK_nonneg, hK_int, hK_one, htail_ev] with i hKm hKnn hKi hK1 hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (setIntegral_nonneg (measurableSet_le measurable_const continuous_norm.measurable) fun _ _ => hKnn _)] at hi
  have hprod_int : Integrable (fun p : E × E => K i p.2 * |F' (p.1 - p.2) - F' p.1|) (μ.prod μ) := by
    have h1 : Integrable (fun p : E × E => K i p.2 * |F' (p.1 - p.2)|) (μ.prod μ) := by
      have hmeas : AEStronglyMeasurable (fun p : E × E => K i p.2 * |F' (p.1 - p.2)|) (μ.prod μ) :=
        ((hKm.comp measurable_snd).mul ((hF'_m.comp (measurable_fst.sub measurable_snd)).abs)).aestronglyMeasurable
      refine (integrable_prod_iff' hmeas).mpr ⟨ae_of_all _ fun y => ?_, ?_⟩
      · exact ((hF'.comp_sub_right y).abs).const_mul (K i y)
      · simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hKnn _), abs_abs,
          integral_const_mul, integral_sub_right_eq_self (fun x => |F' x|)]
        exact hKi.mul_const _
    have h2 : Integrable (fun p : E × E => K i p.2 * |F' p.1|) (μ.prod μ) :=
      (hF'.abs.mul_prod hKi).congr (ae_of_all _ fun p => mul_comm _ _)
    refine (h1.add h2).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((hKm.comp measurable_snd).mul
        (((hF'_m.comp (measurable_fst.sub measurable_snd)).sub (hF'_m.comp measurable_fst)).abs)).aestronglyMeasurable
    · change ‖K i p.2 * |F' (p.1 - p.2) - F' p.1|‖ ≤ K i p.2 * |F' (p.1 - p.2)| + K i p.2 * |F' p.1|
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hKnn _) (abs_nonneg _)), ← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hKnn _)
  have hinner_int : ∀ᵐ x ∂μ, Integrable (fun y => K i y * F' (x - y)) μ := by
    have hprod_F : Integrable (fun p : E × E => K i p.2 * F' (p.1 - p.2)) (μ.prod μ) := by
      have h1 : Integrable (fun p : E × E => K i p.2 * |F' (p.1 - p.2)|) (μ.prod μ) := by
        have hmeas : AEStronglyMeasurable (fun p : E × E => K i p.2 * |F' (p.1 - p.2)|) (μ.prod μ) :=
          ((hKm.comp measurable_snd).mul ((hF'_m.comp (measurable_fst.sub measurable_snd)).abs)).aestronglyMeasurable
        refine (integrable_prod_iff' hmeas).mpr ⟨ae_of_all _ fun y => ((hF'.comp_sub_right y).abs).const_mul (K i y), ?_⟩
        simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hKnn _), abs_abs,
          integral_const_mul, integral_sub_right_eq_self (fun x => |F' x|)]
        exact hKi.mul_const _
      refine h1.mono' ((hKm.comp measurable_snd).mul (hF'_m.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKnn _)]
    exact hprod_F.prod_right_ae
  have hpt_ae : ∀ᵐ x ∂μ, |(∫ y, K i y * F' (x - y) ∂μ) - F' x| ≤
      ∫ y, K i y * |F' (x - y) - F' x| ∂μ := by
    filter_upwards [hinner_int, hprod_int.prod_right_ae] with x hx1 hx2
    have hFx : F' x = ∫ y, K i y * F' x ∂μ := by rw [integral_mul_const, hK1, one_mul]
    conv_lhs => rw [hFx]
    rw [← integral_sub hx1 (hKi.mul_const (F' x))]
    refine abs_integral_le_integral_abs.trans (integral_mono ?_ hx2 fun y => ?_)
    · exact (hx1.sub (hKi.mul_const (F' x))).abs
    · rw [← mul_sub, abs_mul, abs_of_nonneg (hKnn y)]
  have hlhs_int : Integrable (fun x => |(∫ y, K i y * F' (x - y) ∂μ) - F' x|) μ := by
    refine hprod_int.integral_prod_left.mono' ?_ (by
      filter_upwards [hpt_ae] with x hx
      rw [Real.norm_eq_abs, abs_abs]; exact hx)
    have hconv_meas : AEStronglyMeasurable (fun x => ∫ y, K i y * F' (x - y) ∂μ) μ :=
      ((hKm.comp measurable_snd).mul (hF'_m.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable.integral_prod_right'
    exact (hconv_meas.sub hF'.aestronglyMeasurable).norm
  have hswap : ∫ x, (∫ y, K i y * |F' (x - y) - F' x| ∂μ) ∂μ =
      ∫ y, K i y * (∫ x, |F' (x - y) - F' x| ∂μ) ∂μ := by
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (ae_of_all _ fun y => integral_const_mul _ _)
  have hms : MeasurableSet {y : E | δ ≤ ‖y‖} := measurableSet_le measurable_const continuous_norm.measurable
  have htr_le : ∀ y, K i y * (∫ x, |F' (x - y) - F' x| ∂μ) ≤
      (ε / 2) * K i y + M * indicator {y : E | δ ≤ ‖y‖} (K i) y := fun y => by
    by_cases hlt : ‖y‖ < δ
    · have h1 := hδ (show dist y 0 < δ by rw [dist_zero_right]; exact hlt)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
      have hnot : y ∉ {y : E | δ ≤ ‖y‖} := not_le.mpr hlt
      rw [indicator_of_notMem hnot, mul_zero, add_zero, mul_comm (ε / 2)]
      exact mul_le_mul_of_nonneg_left h1.le (hKnn y)
    · have hge : y ∈ {y : E | δ ≤ ‖y‖} := not_lt.mp hlt
      rw [indicator_of_mem hge]
      have hM_le : ∫ x, |F' (x - y) - F' x| ∂μ ≤ M := by
        calc ∫ x, |F' (x - y) - F' x| ∂μ
            ≤ ∫ x, (|F' (x - y)| + |F' x|) ∂μ :=
              integral_mono ((hF'.comp_sub_right y).sub hF').abs ((hF'.comp_sub_right y).abs.add hF'.abs)
                fun x => abs_sub _ _
          _ = (∫ x, |F' (x - y)| ∂μ) + ∫ x, |F' x| ∂μ := integral_add (hF'.comp_sub_right y).abs hF'.abs
          _ = 2 * ∫ x, |F' x| ∂μ := by rw [integral_sub_right_eq_self (fun x => |F' x|) y]; ring
          _ ≤ M := by dsimp only [M]; linarith
      have h1 : K i y * (∫ x, |F' (x - y) - F' x| ∂μ) ≤ M * K i y := by
        rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hM_le (hKnn y)
      have h2 : 0 ≤ (ε / 2) * K i y := mul_nonneg (half_pos hε).le (hKnn y)
      linarith
  have hind_int : Integrable (fun y => M * indicator {y : E | δ ≤ ‖y‖} (K i) y) μ :=
    (hKi.indicator hms).const_mul M
  have hrhs_int : Integrable (fun y => (ε / 2) * K i y + M * indicator {y : E | δ ≤ ‖y‖} (K i) y) μ :=
    (hKi.const_mul (ε / 2)).add hind_int
  have hprod_R : Integrable (fun y => K i y * ∫ x, |F' (x - y) - F' x| ∂μ) μ :=
    hprod_int.integral_prod_right.congr (ae_of_all _ fun y => by dsimp only; exact integral_const_mul _ _)
  calc ∫ x, |(∫ y, K i y * F' (x - y) ∂μ) - F' x| ∂μ
      ≤ ∫ x, (∫ y, K i y * |F' (x - y) - F' x| ∂μ) ∂μ :=
        integral_mono_ae hlhs_int hprod_int.integral_prod_left hpt_ae
    _ = ∫ y, K i y * (∫ x, |F' (x - y) - F' x| ∂μ) ∂μ := hswap
    _ ≤ ∫ y, ((ε / 2) * K i y + M * indicator {y : E | δ ≤ ‖y‖} (K i) y) ∂μ :=
        integral_mono hprod_R hrhs_int htr_le
    _ = (ε / 2) * (∫ y, K i y ∂μ) + M * ∫ y in {y : E | δ ≤ ‖y‖}, K i y ∂μ := by
        rw [integral_add (hKi.const_mul _) hind_int, integral_const_mul, integral_const_mul,
          integral_indicator hms]
    _ = ε / 2 + M * ∫ y in {y : E | δ ≤ ‖y‖}, K i y ∂μ := by rw [hK1, mul_one]
    _ < ε / 2 + M * (ε / (2 * M)) := by linarith [mul_lt_mul_of_pos_left hi hM_pos]
    _ = ε := by field_simp [hM_pos.ne']; ring
lemma tendsto_heatKernel_tail (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ => ∫ y : Space d in {y : Space d | δ ≤ ‖y‖}, hK d y ε)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hbound_le : ∀ ε : ℝ, 0 < ε →
      ∫ y : Space d in {y : Space d | δ ≤ ‖y‖}, hK d y ε ≤
        (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * ε)) := by
    intro ε hε
    have h2ε : 0 < 2 * ε := by positivity
    have hpt : ∀ y ∈ {y : Space d | δ ≤ ‖y‖},
        hK d y ε ≤
          ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * ε))) * hK d y (2 * ε) := by
      intro y hy
      have hny : δ ≤ ‖y‖ := hy
      have hsq : δ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
      simp only [hK, hε, h2ε, ↓reduceIte]
      have hpow : (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) =
          (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * ε)) ^ (-(d : ℝ) / 2) := by
        have h4 : 4 * Real.pi * (2 * ε) = 2 * (4 * Real.pi * ε) := by ring
        rw [h4, Real.mul_rpow zero_le_two (by positivity), ← mul_assoc, ← Real.rpow_add two_pos]
        have : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
        rw [this, Real.rpow_zero, one_mul]
      have hexp : Real.exp (-‖y‖ ^ 2 / (4 * ε)) ≤
          Real.exp (-δ ^ 2 / (8 * ε)) * Real.exp (-‖y‖ ^ 2 / (4 * (2 * ε))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hdiv : -‖y‖ ^ 2 / (4 * ε) = -‖y‖ ^ 2 / (8 * ε) + -‖y‖ ^ 2 / (4 * (2 * ε)) := by ring
        rw [hdiv]
        have hle1 : -‖y‖ ^ 2 / (8 * ε) ≤ -δ ^ 2 / (8 * ε) :=
          div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
        linarith
      calc (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * ε))
          ≤ (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) *
              (Real.exp (-δ ^ 2 / (8 * ε)) * Real.exp (-‖y‖ ^ 2 / (4 * (2 * ε)))) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * ε)) *
              ((4 * Real.pi * (2 * ε)) ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * (2 * ε)))) := by
            rw [hpow]; ring
    have hi1 : Integrable (fun y : Space d => hK d y ε) volume := intHK d hε
    have hi2 : Integrable (fun y : Space d =>
        ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * ε))) * hK d y (2 * ε)) volume :=
      (intHK d h2ε).const_mul _
    calc ∫ y in {y : Space d | δ ≤ ‖y‖}, hK d y ε
        ≤ ∫ y in {y : Space d | δ ≤ ‖y‖},
            ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * ε))) * hK d y (2 * ε) :=
          setIntegral_mono_on hi1.integrableOn hi2.integrableOn
            (measurableSet_le measurable_const continuous_norm.measurable) hpt
      _ ≤ ∫ y : Space d,
            ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * ε))) * hK d y (2 * ε) :=
          setIntegral_le_integral hi2 (ae_of_all _ fun y => mul_nonneg (by positivity) (hK_nn _ _ _))
      _ = (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * ε)) := by
          rw [integral_const_mul, ihK1 d h2ε, mul_one]
  have hlim : Tendsto (fun ε : ℝ => (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * ε)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (nhdsWithin 0 (Ioi 0)) atTop := tendsto_inv_nhdsGT_zero
    have hneg_c : -δ ^ 2 / 8 < 0 := by
      have : 0 < δ ^ 2 / 8 := by positivity
      linarith
    have hneg : Tendsto (fun ε : ℝ => (-δ ^ 2 / 8) * ε⁻¹) (nhdsWithin 0 (Ioi 0)) atBot :=
      Tendsto.const_mul_atTop_of_neg hneg_c hinv
    have hexp : Tendsto (fun ε : ℝ => Real.exp (-δ ^ 2 / (8 * ε))) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hrew : (fun ε : ℝ => Real.exp (-δ ^ 2 / (8 * ε))) = fun ε => Real.exp ((-δ ^ 2 / 8) * ε⁻¹) := by
        funext ε; ring_nf
      rw [hrew]
      exact Real.tendsto_exp_atBot.comp hneg
    simpa using hexp.const_mul ((2 : ℝ) ^ ((d : ℝ) / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun ε =>
      setIntegral_nonneg (measurableSet_le measurable_const continuous_norm.measurable)
        fun _ _ => hK_nn _ _ _)
    (eventually_nhdsWithin_of_forall fun ε hε => hbound_le ε hε)
lemma ts_hC (d : ℕ) {F : Space d → ℝ} (hF : Integrable F volume) :
    Tendsto (fun ε : ℝ => ∫ x : Space d, |(∫ y : Space d, hK d (x - y) ε * F y) - F x|)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h1 : Tendsto (fun ε : ℝ => ∫ x : Space d, |(∫ y : Space d, hK d y ε * F (x - y)) - F x|)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_conv_L1 (K := fun ε y => hK d y ε)
      (Filter.Eventually.of_forall fun ε => mhK_s d ε)
      (Filter.Eventually.of_forall fun ε y => hK_nn d y ε)
      (eventually_nhdsWithin_of_forall fun ε hε => by simpa using intHKp d hε zero_lt_one)
      (eventually_nhdsWithin_of_forall fun ε hε => ihK1 d hε)
      (fun δ hδ => tendsto_heatKernel_tail d hδ) hF
  refine h1.congr fun ε => ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have heq : ∫ y : Space d, hK d y ε * F (x - y) =
      ∫ y : Space d, hK d (x - y) ε * F y := by
    calc ∫ y : Space d, hK d y ε * F (x - y)
        = ∫ y : Space d, hK d (x - y) ε * F (x - (x - y)) :=
          (integral_sub_left_eq_self (fun y => hK d y ε * F (x - y)) volume x).symm
      _ = ∫ y : Space d, hK d (x - y) ε * F y :=
          integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [sub_sub_cancel])
  rw [heq]
lemma ts_tM {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun h : ℝ =>
        if hh : 0 < h then ∫ s : ℝ, |(∫ r : ℝ, tB hh (s - r) * f r) - f s| else 0)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let K : ℝ → ℝ → ℝ := fun h r => if hh : 0 < h then tB hh r else 0
  have h1 : Tendsto (fun h : ℝ => ∫ s : ℝ, |(∫ r : ℝ, K h r * f (s - r)) - f s|)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine tendsto_conv_L1 (K := K) ?_ ?_ ?_ ?_ ?_ hf
    · exact eventually_nhdsWithin_of_forall fun h hh => by
        have hpos : 0 < h := hh
        show Measurable (fun r => if hh : 0 < h then tB hh r else 0)
        simp only [dif_pos hpos]; exact (tB_cd hpos).continuous.measurable
    · exact eventually_nhdsWithin_of_forall fun h hh r => by
        have hpos : 0 < h := hh
        dsimp only [K]; rw [dif_pos hpos]; exact tB_nn hpos r
    · exact eventually_nhdsWithin_of_forall fun h hh => by
        have hpos : 0 < h := hh
        show Integrable (fun r => if hh : 0 < h then tB hh r else 0) volume
        simp only [dif_pos hpos]; exact tB_int hpos
    · exact eventually_nhdsWithin_of_forall fun h hh => by
        have hpos : 0 < h := hh
        dsimp only [K]; simp only [dif_pos hpos]; exact tB_i hpos
    · intro δ hδ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ), self_mem_nhdsWithin] with h hlt hpos
      have hh0 : 0 < h := hpos
      have h0 : ∀ r ∈ {r : ℝ | δ ≤ ‖r‖}, K h r = 0 := fun r hr => by
        dsimp only [K]; rw [dif_pos hh0]
        exact tB_z hh0 (le_trans (le_of_lt hlt) (by simpa [Real.norm_eq_abs] using hr))
      exact (setIntegral_eq_zero_of_forall_eq_zero h0).symm
  refine h1.congr' (eventually_nhdsWithin_of_forall fun h hh => ?_)
  have hh0 : 0 < h := hh
  change ∫ s : ℝ, |(∫ r : ℝ, K h r * f (s - r)) - f s| =
    if hh : 0 < h then ∫ s : ℝ, |(∫ r : ℝ, tB hh (s - r) * f r) - f s| else 0
  rw [dif_pos hh0]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  have heq : ∫ r : ℝ, K h r * f (s - r) = ∫ r : ℝ, tB hh0 (s - r) * f r := by
    calc ∫ r : ℝ, K h r * f (s - r)
        = ∫ r : ℝ, tB hh0 r * f (s - r) :=
          integral_congr_ae (ae_of_all _ fun r => by dsimp only [K]; rw [dif_pos hh0])
      _ = ∫ r : ℝ, tB hh0 (s - r) * f (s - (s - r)) :=
          (integral_sub_left_eq_self (fun r => tB hh0 r * f (s - r)) volume s).symm
      _ = ∫ r : ℝ, tB hh0 (s - r) * f r :=
          integral_congr_ae (ae_of_all _ fun r => by dsimp only; rw [sub_sub_cancel])
  rw [heq]
lemma hK_sg (d : ℕ) (x y : Space d) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∫ z : Space d, hK d (x - z) ε * hK d (z - y) τ =
      hK d (x - y) (τ + ε) := by
  have hτε : 0 < τ + ε := by linarith
  simp only [hK, hε, hτ, hτε, ↓reduceIte]
  let a : ℝ := 1 / (4 * ε)
  let b : ℝ := 1 / (4 * τ)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  let c : ℝ := a + b
  have hc : 0 < c := by positivity
  let w0 : Space d := (τ / (τ + ε)) • x + (ε / (τ + ε)) • y
  have hsq : ∀ z : Space d,
      -‖x - z‖ ^ 2 / (4 * ε) + -‖z - y‖ ^ 2 / (4 * τ) =
      -c * ‖z - w0‖ ^ 2 + -‖x - y‖ ^ 2 / (4 * (τ + ε)) := by
    intro z
    rw [euclidean_norm_sq, euclidean_norm_sq, euclidean_norm_sq, euclidean_norm_sq]
    have hcoord : ∀ i : Fin d,
        -((x.ofLp i - z.ofLp i) ^ 2) / (4 * ε) + -((z.ofLp i - y.ofLp i) ^ 2) / (4 * τ) =
        -c * (z.ofLp i - w0.ofLp i) ^ 2 + -((x.ofLp i - y.ofLp i) ^ 2) / (4 * (τ + ε)) := by
      intro i
      have hw : w0.ofLp i = (τ / (τ + ε)) * x.ofLp i + (ε / (τ + ε)) * y.ofLp i := by
        dsimp only [w0]; simp
      rw [hw]; dsimp only [c, a, b]
      field_simp [hε.ne', hτ.ne', hτε.ne']; ring
    calc -(∑ i : Fin d, (x - z).ofLp i ^ 2) / (4 * ε) + -(∑ i : Fin d, (z - y).ofLp i ^ 2) / (4 * τ)
        = ∑ i : Fin d, (-((x.ofLp i - z.ofLp i) ^ 2) / (4 * ε) +
            -((z.ofLp i - y.ofLp i) ^ 2) / (4 * τ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
            ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]; rfl
      _ = ∑ i : Fin d, (-c * (z.ofLp i - w0.ofLp i) ^ 2 +
            -((x.ofLp i - y.ofLp i) ^ 2) / (4 * (τ + ε))) := Finset.sum_congr rfl fun i _ => hcoord i
      _ = -c * (∑ i : Fin d, (z - w0).ofLp i ^ 2) +
            -(∑ i : Fin d, (x - y).ofLp i ^ 2) / (4 * (τ + ε)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]; rfl
  have hrew : (fun z : Space d =>
      (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - z‖ ^ 2 / (4 * ε)) *
        ((4 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - y‖ ^ 2 / (4 * τ)))) =
      fun z : Space d =>
        ((4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖x - y‖ ^ 2 / (4 * (τ + ε)))) * Real.exp (-c * ‖z - w0‖ ^ 2) := by
    funext z
    calc (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - z‖ ^ 2 / (4 * ε)) *
          ((4 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - y‖ ^ 2 / (4 * τ)))
        = (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) *
          (Real.exp (-‖x - z‖ ^ 2 / (4 * ε)) * Real.exp (-‖z - y‖ ^ 2 / (4 * τ))) := by ring
      _ = (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) *
          Real.exp (-c * ‖z - w0‖ ^ 2 + -‖x - y‖ ^ 2 / (4 * (τ + ε))) := by
          rw [← Real.exp_add, hsq z]
      _ = _ := by rw [Real.exp_add]; ring
  rw [hrew, integral_const_mul, integral_sub_right_eq_self (fun z : Space d => Real.exp (-c * ‖z‖ ^ 2)) w0,
    integral_exp_neg_mul_norm_sq d hc]
  have hpic : (Real.pi / c) ^ ((d : ℝ) / 2) =
      (4 * Real.pi * ε) ^ ((d : ℝ) / 2) * (4 * Real.pi * τ) ^ ((d : ℝ) / 2) *
        (4 * Real.pi * (τ + ε)) ^ (-(d : ℝ) / 2) := by
    have h1 : Real.pi / c = (4 * Real.pi * ε) * (4 * Real.pi * τ) * (4 * Real.pi * (τ + ε))⁻¹ := by
      dsimp only [c, a, b]; field_simp [hε.ne', hτ.ne', hτε.ne', Real.pi_pos.ne']
    rw [h1, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    congr 2; ring
  have h4e : (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * (4 * Real.pi * ε) ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity)]; ring_nf; exact Real.rpow_zero _
  have h4t : (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) * (4 * Real.pi * τ) ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity)]; ring_nf; exact Real.rpow_zero _
  rw [hpic]
  calc (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - y‖ ^ 2 / (4 * (τ + ε))) *
        ((4 * Real.pi * ε) ^ ((d : ℝ) / 2) * (4 * Real.pi * τ) ^ ((d : ℝ) / 2) *
          (4 * Real.pi * (τ + ε)) ^ (-(d : ℝ) / 2))
      = ((4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * (4 * Real.pi * ε) ^ ((d : ℝ) / 2)) *
        ((4 * Real.pi * τ) ^ (-(d : ℝ) / 2) * (4 * Real.pi * τ) ^ ((d : ℝ) / 2)) *
        ((4 * Real.pi * (τ + ε)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * (τ + ε)))) := by ring
    _ = (4 * Real.pi * (τ + ε)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * (τ + ε))) := by
        rw [h4e, h4t, one_mul, one_mul]
noncomputable def ghK (d : ℕ) (x : Space d) (t : ℝ) : Space d :=
  (-(1 / (2 * t)) * hK d x t) • x
lemma mghK (d : ℕ) :
    Measurable (fun z : Space d × ℝ => ghK d z.1 z.2) := by
  unfold ghK
  exact ((measurable_const.div (measurable_const.mul measurable_snd)).neg.mul
    (mhK d)).smul measurable_fst
lemma mghK_s (d : ℕ) (t : ℝ) :
    Measurable (fun x : Space d => ghK d x t) :=
  (mghK d).comp (measurable_id.prodMk measurable_const)
lemma hK_hg (d : ℕ) (x : Space d) {t : ℝ} (ht : 0 < t) :
    HasGradientAt (fun y : Space d => hK d y t) (ghK d x t) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun y : Space d => hK d y t) =
      fun y : Space d => (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / (4 * t)) * ‖y‖ ^ 2) := by
    funext y; simp only [hK, ht, ↓reduceIte]; congr 2; ring
  rw [hfun]
  have hnsq : HasFDerivAt (fun y : Space d => ‖y‖ ^ 2) (2 • InnerProductSpace.toDual ℝ (Space d) x) x := by
    have hin : HasFDerivAt (fun y : Space d => inner ℝ y y) _ x :=
      (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have hrew : (fun y : Space d => inner ℝ y y) = fun y => ‖y‖ ^ 2 := by
      funext y; exact real_inner_self_eq_norm_sq y
    rw [hrew] at hin
    refine hin.congr_fderiv ?_
    ext v
    simp [real_inner_comm x v, two_mul]
  have h1 := (hnsq.const_mul (-(1 / (4 * t)))).exp.const_mul ((4 * Real.pi * t) ^ (-(d : ℝ) / 2))
  refine h1.congr_fderiv ?_
  ext v
  simp only [ghK, map_smul, smul_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, hK, ht, ↓reduceIte]
  have : -(1 / (4 * t)) * ‖x‖ ^ 2 = -‖x‖ ^ 2 / (4 * t) := by ring
  rw [this]
  ring
lemma ghK_le (d : ℕ) (x : Space d) {t : ℝ} (ht : 0 < t) :
    ‖ghK d x t‖ ≤ (1 / Real.sqrt t) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
  unfold ghK
  simp only [hK, ht, ↓reduceIte]
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (show 0 < 1 / (2 * t) by positivity),
    abs_of_pos (by positivity)]
  have hr_le : ∀ r : ℝ, 0 ≤ r → r * Real.exp (-r ^ 2) ≤ 1 := fun r hr => by
    have h1 : r ^ 2 + 1 ≤ Real.exp (r ^ 2) := Real.add_one_le_exp (r ^ 2)
    have h2 : r * Real.exp (-r ^ 2) = r / Real.exp (r ^ 2) := by
      rw [Real.exp_neg, div_eq_mul_inv]
    rw [h2, div_le_one (Real.exp_pos _)]
    have h3 : r ≤ r ^ 2 + 1 := by nlinarith [sq_nonneg (r - 1)]
    exact h3.trans h1
  let r : ℝ := ‖x‖ / (2 * Real.sqrt t)
  have hr0 : 0 ≤ r := by positivity
  have hsq : -‖x‖ ^ 2 / (4 * t) = -r ^ 2 := by
    dsimp only [r]; rw [div_pow, mul_pow, Real.sq_sqrt ht.le]; field_simp [ht.ne']; ring
  have hrearr : 1 / (2 * t) * ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))) * ‖x‖ =
      (1 / Real.sqrt t) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * (r * Real.exp (-r ^ 2)) := by
    have hinv : 1 / (2 * t) * ‖x‖ = (1 / Real.sqrt t) * r := by
      dsimp only [r]
      field_simp [(Real.sqrt_pos.mpr ht).ne', ht.ne']
      rw [Real.sq_sqrt ht.le]; ring
    rw [hsq]
    linear_combination (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2) * hinv
  rw [hrearr]
  calc (1 / Real.sqrt t) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * (r * Real.exp (-r ^ 2))
      ≤ (1 / Real.sqrt t) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left (hr_le r hr0) (by positivity)
    _ = (1 / Real.sqrt t) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := mul_one _
lemma hK_hd (d : ℕ) (x : Space d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => hK d x s)
      ((-(d : ℝ) / (2 * t) + ‖x‖ ^ 2 / (4 * t ^ 2)) * hK d x t) t := by
  have hev : (fun s => hK d x s) =ᶠ[nhds t]
      fun s => (4 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * s)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp only [hK, mem_Ioi.mp hs, ↓reduceIte]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hlin : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
  have h1 := hlin.rpow_const (p := -(d : ℝ) / 2) (Or.inl (by positivity))
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-‖x‖ ^ 2 / (4 * s)))
      (Real.exp (-‖x‖ ^ 2 / (4 * t)) * (‖x‖ ^ 2 / (4 * t ^ 2))) t := by
    have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
    have harg : HasDerivAt (fun s : ℝ => (-‖x‖ ^ 2 / 4) * s⁻¹)
        ((-‖x‖ ^ 2 / 4) * (-(t ^ 2)⁻¹)) t := hinv.const_mul _
    have hfun : (fun s : ℝ => Real.exp (-‖x‖ ^ 2 / (4 * s))) =
        fun s => Real.exp ((-‖x‖ ^ 2 / 4) * s⁻¹) := by
      funext s; congr 1; ring
    rw [hfun]
    convert harg.exp using 1
    ring
  refine (h1.mul h2).congr_deriv ?_
  simp only [hK, ht, ↓reduceIte]
  have hpow : (4 * Real.pi * t) ^ (-(d : ℝ) / 2 - 1) * (4 * Real.pi) =
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) / t := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one]
    field_simp [ht.ne', Real.pi_pos.ne']
  calc 4 * Real.pi * (-(d : ℝ) / 2) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2 - 1) *
        Real.exp (-‖x‖ ^ 2 / (4 * t)) +
        (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
          (Real.exp (-‖x‖ ^ 2 / (4 * t)) * (‖x‖ ^ 2 / (4 * t ^ 2)))
      = -(d : ℝ) / 2 * ((4 * Real.pi * t) ^ (-(d : ℝ) / 2 - 1) * (4 * Real.pi)) *
        Real.exp (-‖x‖ ^ 2 / (4 * t)) +
        ‖x‖ ^ 2 / (4 * t ^ 2) *
          ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))) := by ring
    _ = (-(d : ℝ) / (2 * t) + ‖x‖ ^ 2 / (4 * t ^ 2)) *
        ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))) := by
        rw [hpow]; ring
lemma sibp {d : ℕ} (hd : 1 ≤ d) (y : Space d) {τ : ℝ} (hτ : 0 < τ)
    {ψ : Space d → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ) :
    ∫ x : Space d, inner ℝ (ghK d (x - y) τ) (gradient ψ x) =
      -∫ x : Space d, ((-(d : ℝ) / (2 * τ) + ‖x - y‖ ^ 2 / (4 * τ ^ 2)) *
        hK d (x - y) τ) * ψ x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hinner_sum : ∀ x : Space (n + 1),
      inner ℝ (ghK (n + 1) (x - y) τ) (gradient ψ x) =
      ∑ i : Fin (n + 1), (ghK (n + 1) (x - y) τ).ofLp i * (gradient ψ x).ofLp i := by
    intro x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hderiv_sum : ∀ x : Space (n + 1),
      ((-(n + 1 : ℝ) / (2 * τ) + ‖x - y‖ ^ 2 / (4 * τ ^ 2)) * hK (n + 1) (x - y) τ) * ψ x =
      ∑ i : Fin (n + 1),
        ((-1 / (2 * τ) + ((x - y).ofLp i) ^ 2 / (4 * τ ^ 2)) * hK (n + 1) (x - y) τ) * ψ x := by
    intro x
    rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← euclidean_norm_sq]
    congr 2; push_cast; ring
  have hGk_cont : Continuous (fun x : Space (n + 1) => hK (n + 1) (x - y) τ) := by
    have : (fun x : Space (n + 1) => hK (n + 1) (x - y) τ) =
        fun x => (4 * Real.pi * τ) ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * τ)) := by
      funext x; simp [hK, hτ]
    rw [this]; continuity
  have hgψ_cont : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (Space (n + 1))).symm.continuous.comp
      (hψ_cd.continuous_fderiv (by decide))
  have hcoord_ibp : ∀ i : Fin (n + 1),
      ∫ x : Space (n + 1), (ghK (n + 1) (x - y) τ).ofLp i * (gradient ψ x).ofLp i =
      -∫ x : Space (n + 1),
        ((-1 / (2 * τ) + ((x - y).ofLp i) ^ 2 / (4 * τ ^ 2)) * hK (n + 1) (x - y) τ) * ψ x := by
    intro i
    let Φ : Space (n + 1) ≃ᵐ ℝ × (Fin n → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
    have hmp : MeasurePreserving Φ volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).comp
        (PiLp.volume_preserving_ofLp (Fin (n + 1)))
    let slice : (Fin n → ℝ) → ℝ → Space (n + 1) := fun rest s => Φ.symm (s, rest)
    have hslice_aff : ∀ rest r, slice rest r = slice rest 0 + r • EuclideanSpace.single i (1 : ℝ) := by
      intro rest r
      apply WithLp.ofLp_injective
      funext j
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (r, rest) j =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (0, rest) j +
          r * if j = i then 1 else 0
      by_cases hj : j = i
      · subst hj; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, hj]
    have hslice_iso : ∀ rest, Isometry (slice rest) := fun rest r1 r2 => by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      congr 1
      rw [hslice_aff rest r1, hslice_aff rest r2, add_sub_add_left_eq_sub, ← sub_smul,
        norm_smul, PiLp.norm_single, norm_one, mul_one]
    have hslice_deriv : ∀ rest s, HasDerivAt (slice rest) (EuclideanSpace.single i (1 : ℝ)) s := by
      intro rest s
      have hfun : slice rest = fun r => slice rest 0 + r • EuclideanSpace.single i (1 : ℝ) :=
        funext (hslice_aff rest)
      rw [hfun]
      simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (slice rest 0)
    have hprod_deriv : ∀ rest s,
        HasDerivAt (fun r => (ghK (n + 1) (slice rest r - y) τ).ofLp i * ψ (slice rest r))
          (((-1 / (2 * τ) + ((slice rest s - y).ofLp i) ^ 2 / (4 * τ ^ 2)) *
              hK (n + 1) (slice rest s - y) τ) * ψ (slice rest s) +
            (ghK (n + 1) (slice rest s - y) τ).ofLp i *
              (gradient ψ (slice rest s)).ofLp i) s := by
      intro rest s
      have hψ_d : HasDerivAt (fun r => ψ (slice rest r)) ((gradient ψ (slice rest s)).ofLp i) s := by
        have hg := (hψ_cd.differentiable (by decide) (slice rest s)).hasGradientAt
        have hf := (hasGradientAt_iff_hasFDerivAt.mp hg).comp_hasDerivAt s (hslice_deriv rest s)
        refine hf.congr_deriv ?_
        simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right,
          one_mul, starRingEnd_apply, star_trivial]
      have hG_d : HasDerivAt (fun r => hK (n + 1) (slice rest r - y) τ)
          ((ghK (n + 1) (slice rest s - y) τ).ofLp i) s := by
        have hg := hK_hg (n + 1) (slice rest s - y) hτ
        have hf := (hasGradientAt_iff_hasFDerivAt.mp hg).comp_hasDerivAt s
          ((hslice_deriv rest s).sub_const y)
        refine hf.congr_deriv ?_
        simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right,
          one_mul, starRingEnd_apply, star_trivial]
      have hcoord_d : HasDerivAt (fun r => (slice rest r - y).ofLp i) 1 s := by
        have hlin : (fun r => (slice rest r - y).ofLp i) = fun r => r - y.ofLp i := by
          funext r
          rw [PiLp.sub_apply]
          change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (r, rest) i - y.ofLp i = _
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hlin]
        exact (hasDerivAt_id s).sub_const _
      have hgG_fun : (fun r => (ghK (n + 1) (slice rest r - y) τ).ofLp i) =
          fun r => (-(1 / (2 * τ))) * (hK (n + 1) (slice rest r - y) τ * (slice rest r - y).ofLp i) := by
        funext r; unfold ghK; rw [PiLp.smul_apply, smul_eq_mul]; ring
      have hgG_d : HasDerivAt (fun r => (ghK (n + 1) (slice rest r - y) τ).ofLp i)
          ((-1 / (2 * τ) + ((slice rest s - y).ofLp i) ^ 2 / (4 * τ ^ 2)) *
            hK (n + 1) (slice rest s - y) τ) s := by
        rw [hgG_fun]
        refine ((hG_d.mul hcoord_d).const_mul (-(1 / (2 * τ)))).congr_deriv ?_
        unfold ghK
        rw [PiLp.smul_apply, smul_eq_mul]
        ring
      exact hgG_d.mul hψ_d
    let A : Space (n + 1) → ℝ := fun x =>
      ((-1 / (2 * τ) + ((x - y).ofLp i) ^ 2 / (4 * τ ^ 2)) * hK (n + 1) (x - y) τ) * ψ x
    let B : Space (n + 1) → ℝ := fun x =>
      (ghK (n + 1) (x - y) τ).ofLp i * (gradient ψ x).ofLp i
    have hci : Continuous (fun x : Space (n + 1) => (x - y).ofLp i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).comp (continuous_id.sub continuous_const)
    have hA_cont : Continuous A :=
      (((continuous_const.add ((hci.pow 2).div_const _)).mul hGk_cont).mul hψ_cd.continuous)
    have hB_cont : Continuous B := by
      have hg1 : Continuous (fun x : Space (n + 1) => (ghK (n + 1) (x - y) τ).ofLp i) := by
        have : (fun x : Space (n + 1) => (ghK (n + 1) (x - y) τ).ofLp i) =
            fun x => (-(1 / (2 * τ)) * hK (n + 1) (x - y) τ) * (x - y).ofLp i := by
          funext x; unfold ghK; rw [PiLp.smul_apply, smul_eq_mul]
        rw [this]; exact (continuous_const.mul hGk_cont).mul hci
      exact hg1.mul ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).comp hgψ_cont)
    have hA_cs : HasCompactSupport A := hψ_cs.mul_left
    have hB_cs : HasCompactSupport B := by
      refine HasCompactSupport.of_support_subset_isCompact hψ_cs fun x hx => ?_
      by_contra hnot
      have h0 : gradient ψ x = 0 := by
        have hev : ψ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have : HasFDerivAt ψ (0 : Space (n + 1) →L[ℝ] ℝ) x :=
          (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
        exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using this)).gradient
      exact hx (by simp [B, h0])
    have hA_int : Integrable A volume := hA_cont.integrable_of_hasCompactSupport hA_cs
    have hB_int : Integrable B volume := hB_cont.integrable_of_hasCompactSupport hB_cs
    have hsum_zero : ∫ x : Space (n + 1), (A x + B x) = 0 := by
      have hcomp_eq : ∫ x : Space (n + 1), (A x + B x) =
          ∫ p : ℝ × (Fin n → ℝ), (A (Φ.symm p) + B (Φ.symm p)) :=
        (hmp.symm.integral_comp Φ.symm.measurableEmbedding (fun x => A x + B x)).symm
      rw [hcomp_eq, Measure.volume_eq_prod, integral_prod_symm]
      · refine integral_eq_zero_of_ae (ae_of_all _ fun rest => ?_)
        have hF_cs : HasCompactSupport (fun r =>
            (ghK (n + 1) (slice rest r - y) τ).ofLp i * ψ (slice rest r)) :=
          (hψ_cs.comp_isClosedEmbedding (hslice_iso rest).isClosedEmbedding).mul_left
        have hAB_cs : HasCompactSupport (fun r => A (slice rest r) + B (slice rest r)) :=
          (hA_cs.add hB_cs).comp_isClosedEmbedding (hslice_iso rest).isClosedEmbedding
        have hslice_int : Integrable (fun r => A (slice rest r) + B (slice rest r)) volume :=
          ((hA_cont.add hB_cont).comp (hslice_iso rest).continuous).integrable_of_hasCompactSupport hAB_cs
        have ⟨hbot, htop⟩ := hcs_tt hF_cs
        simpa [A, B, slice] using integral_of_hasDerivAt_of_tendsto (hprod_deriv rest) hslice_int hbot htop
      · exact (hmp.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr (hA_int.add hB_int)
    have hadd := integral_add hA_int hB_int
    linarith
  have h1 : ∀ i : Fin (n + 1), Integrable
      (fun x : Space (n + 1) => (ghK (n + 1) (x - y) τ).ofLp i * (gradient ψ x).ofLp i) volume := by
    intro i
    have hci : Continuous (fun x : Space (n + 1) => (x - y).ofLp i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).comp (continuous_id.sub continuous_const)
    have hg1 : Continuous (fun x : Space (n + 1) => (ghK (n + 1) (x - y) τ).ofLp i) := by
      have : (fun x : Space (n + 1) => (ghK (n + 1) (x - y) τ).ofLp i) =
          fun x => (-(1 / (2 * τ)) * hK (n + 1) (x - y) τ) * (x - y).ofLp i := by
        funext x; unfold ghK; rw [PiLp.smul_apply, smul_eq_mul]
      rw [this]; exact (continuous_const.mul hGk_cont).mul hci
    refine (hg1.mul ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).comp hgψ_cont)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hψ_cs fun x hx => ?_
    by_contra hnot
    have h0 : gradient ψ x = 0 := by
      have hev : ψ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have : HasFDerivAt ψ (0 : Space (n + 1) →L[ℝ] ℝ) x :=
        (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
      exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using this)).gradient
    exact hx (by change (ghK (n + 1) (x - y) τ).ofLp i * (gradient ψ x).ofLp i = 0; rw [h0, PiLp.zero_apply, mul_zero])
  have h2 : ∀ i : Fin (n + 1), Integrable
      (fun x : Space (n + 1) =>
        ((-1 / (2 * τ) + ((x - y).ofLp i) ^ 2 / (4 * τ ^ 2)) * hK (n + 1) (x - y) τ) * ψ x) volume := by
    intro i
    have hci : Continuous (fun x : Space (n + 1) => (x - y).ofLp i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).comp (continuous_id.sub continuous_const)
    exact (((continuous_const.add ((hci.pow 2).div_const _)).mul hGk_cont).mul hψ_cd.continuous).integrable_of_hasCompactSupport
      hψ_cs.mul_left
  simp only [Nat.cast_succ]
  simp_rw [hinner_sum, hderiv_sum]
  rw [integral_finsetSum _ fun i _ => h1 i, integral_finsetSum _ fun i _ => h2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hcoord_ibp i
lemma fwh {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Space d)} {T a ε : ℝ}
    (haT : a ≤ T) (hε : 0 < ε) (y : Space d) (φ : 𝓓(beforeFinalTime Ω T, ℝ)) :
    ∫ z : Space d × ℝ in (Ω : Set (Space d)) ×ˢ Ioo a T,
        (inner ℝ (ghK d (z.1 - y) (z.2 - a + ε)) (dx φ z) -
          hK d (z.1 - y) (z.2 - a + ε) * dt φ z) =
      ∫ x : Space d in (Ω : Set (Space d)), hK d (x - y) ε * φ (x, a) := by
  have hφ_zero_T : ∀ x : Space d, φ (x, T) = 0 := fun x => by
    by_contra hne
    have hsub := φ.tsupport_subset (subset_tsupport _ hne)
    exact not_lt_of_ge le_rfl (mem_Iio.mp hsub.2)
  have hφ_zero_notΩ : ∀ x : Space d, x ∉ (Ω : Set (Space d)) → ∀ t : ℝ, φ (x, t) = 0 := fun x hx t => by
    by_contra hne
    exact hx (φ.tsupport_subset (subset_tsupport _ hne)).1
  have hdx_zero_notΩ : ∀ x : Space d, x ∉ (Ω : Set (Space d)) → ∀ t : ℝ, dx φ (x, t) = 0 := fun x hx t => by
    unfold dx
    have hnot : (x, t) ∉ tsupport (φ : Space d × ℝ → ℝ) := fun h => hx (φ.tsupport_subset h).1
    have hev : (fun x' => φ (x', t)) =ᶠ[nhds x] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto ((continuous_id.prodMk continuous_const).continuousAt)
    have : HasFDerivAt (fun x' => φ (x', t)) ((InnerProductSpace.toDual ℝ (Space d)) 0) x := by
      rw [map_zero]; exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
    exact (hasGradientAt_iff_hasFDerivAt.mpr this).gradient
  have hdt_zero_notΩ : ∀ x : Space d, x ∉ (Ω : Set (Space d)) → ∀ t : ℝ, dt φ (x, t) = 0 := fun x hx t => by
    unfold dt
    have hfun : (fun s => φ (x, s)) = 0 := funext (hφ_zero_notΩ x hx)
    rw [hfun]; exact deriv_const t 0
  have hrhs_univ : ∫ x in (Ω : Set (Space d)), hK d (x - y) ε * φ (x, a) =
      ∫ x : Space d, hK d (x - y) ε * φ (x, a) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hφ_zero_notΩ x hx a, mul_zero]
  have hlhs_univ : ∫ z in (Ω : Set (Space d)) ×ˢ Ioo a T,
        (inner ℝ (ghK d (z.1 - y) (z.2 - a + ε)) (dx φ z) -
          hK d (z.1 - y) (z.2 - a + ε) * dt φ z) =
      ∫ z in univ ×ˢ Ioo a T,
        (inner ℝ (ghK d (z.1 - y) (z.2 - a + ε)) (dx φ z) -
          hK d (z.1 - y) (z.2 - a + ε) * dt φ z) := by
    rw [← integral_indicator (Ω.isOpen.measurableSet.prod measurableSet_Ioo),
      ← integral_indicator (MeasurableSet.univ.prod measurableSet_Ioo)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ (Ω : Set (Space d)) ×ˢ Ioo a T
    · have hzu : z ∈ (univ : Set (Space d)) ×ˢ Ioo a T := ⟨mem_univ _, hz.2⟩
      rw [indicator_of_mem hz, indicator_of_mem hzu]
    · rw [indicator_of_notMem hz]
      by_cases ht : z.2 ∈ Ioo a T
      · have hx : z.1 ∉ (Ω : Set (Space d)) := fun h => hz ⟨h, ht⟩
        have hzu : z ∈ (univ : Set (Space d)) ×ˢ Ioo a T := ⟨mem_univ _, ht⟩
        rw [indicator_of_mem hzu, hdx_zero_notΩ z.1 hx z.2,
          hdt_zero_notΩ z.1 hx z.2, inner_zero_right, mul_zero, sub_self]
      · rw [indicator_of_notMem (fun h => ht h.2)]
  rw [hrhs_univ, hlhs_univ]
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (φ : Space d × ℝ → ℝ) := φ.contDiff
  have hφ_cs : HasCompactSupport (φ : Space d × ℝ → ℝ) := φ.hasCompactSupport
  have hdx_cont := dx_c φ
  have hdt_cont := dt_c φ
  have hdx_cs := dx_cs φ
  have hdt_cs := dt_cs φ
  have hG_cont : ContinuousOn (fun z : Space d × ℝ => hK d (z.1 - y) (z.2 - a + ε)) (univ ×ˢ Icc a T) := by
    refine ContinuousOn.congr (f := fun z : Space d × ℝ =>
        (4 * Real.pi * (z.2 - a + ε)) ^ (-(d : ℝ) / 2) * Real.exp (-‖z.1 - y‖ ^ 2 / (4 * (z.2 - a + ε)))) ?_ ?_
    · refine ContinuousOn.mul ?_ ?_
      · refine (continuousOn_const.mul ((continuousOn_snd.sub continuousOn_const).add continuousOn_const)).rpow_const
          fun z hz => Or.inl ?_
        have hpos : 0 < z.2 - a + ε := by linarith [hz.2.1]
        exact (show 0 < 4 * Real.pi * (z.2 - a + ε) by positivity).ne'
      · refine Real.continuous_exp.comp_continuousOn
          ((((continuous_norm.comp (continuous_fst.sub continuous_const)).pow 2).neg.continuousOn).div
            (continuousOn_const.mul ((continuousOn_snd.sub continuousOn_const).add continuousOn_const))
            fun z hz => ?_)
        have hpos : 0 < z.2 - a + ε := by linarith [hz.2.1]
        exact (show 0 < 4 * (z.2 - a + ε) by positivity).ne'
    · intro z hz; simp [hK, show 0 < z.2 - a + ε by linarith [hz.2.1]]
  let F1 : Space d × ℝ → ℝ := fun z =>
    inner ℝ (ghK d (z.1 - y) (z.2 - a + ε)) (dx φ z)
  let F2 : Space d × ℝ → ℝ := fun z =>
    hK d (z.1 - y) (z.2 - a + ε) * dt φ z
  let F3 : Space d × ℝ → ℝ := fun z =>
    ((-(d : ℝ) / (2 * (z.2 - a + ε)) + ‖z.1 - y‖ ^ 2 / (4 * (z.2 - a + ε) ^ 2)) *
      hK d (z.1 - y) (z.2 - a + ε)) * φ z
  have hS_closed : IsClosed ((univ : Set (Space d)) ×ˢ Icc a T) := isClosed_univ.prod isClosed_Icc
  have hF1_int : IntegrableOn F1 (univ ×ˢ Ioo a T) volume := by
    have hgradG : ContinuousOn (fun z : Space d × ℝ => ghK d (z.1 - y) (z.2 - a + ε)) (univ ×ˢ Icc a T) := by
      have hsc : ContinuousOn (fun z : Space d × ℝ => -(1 / (2 * (z.2 - a + ε))) * hK d (z.1 - y) (z.2 - a + ε))
          (univ ×ˢ Icc a T) :=
        ((continuousOn_const.div (continuousOn_const.mul ((continuousOn_snd.sub continuousOn_const).add continuousOn_const))
          fun z hz => by
            have hpos : 0 < z.2 - a + ε := by linarith [hz.2.1]
            exact (show 0 < 2 * (z.2 - a + ε) by positivity).ne').neg).mul hG_cont
      exact hsc.smul (continuousOn_fst.sub continuousOn_const)
    have hcs : HasCompactSupport F1 := by
      refine HasCompactSupport.of_support_subset_isCompact hdx_cs fun z hz => ?_
      by_contra hnot; exact hz (by simp [F1, image_eq_zero_of_notMem_tsupport hnot])
    exact (io_co_ct hS_closed (hgradG.inner hdx_cont.continuousOn) hcs).mono_set
      (prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hF2_int : IntegrableOn F2 (univ ×ˢ Ioo a T) volume :=
    (io_co_ct hS_closed (hG_cont.mul hdt_cont.continuousOn)
      hdt_cs.mul_left).mono_set (prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hF3_int : IntegrableOn F3 (univ ×ˢ Ioo a T) volume := by
    have hfac : ContinuousOn (fun z : Space d × ℝ =>
        -(d : ℝ) / (2 * (z.2 - a + ε)) + ‖z.1 - y‖ ^ 2 / (4 * (z.2 - a + ε) ^ 2)) (univ ×ˢ Icc a T) := by
      refine ContinuousOn.add ?_ ?_
      · exact continuousOn_const.div
          (continuousOn_const.mul ((continuousOn_snd.sub continuousOn_const).add continuousOn_const))
          fun z hz => by
            have hpos : 0 < z.2 - a + ε := by linarith [hz.2.1]
            exact (show 0 < 2 * (z.2 - a + ε) by positivity).ne'
      · exact (((continuous_norm.comp (continuous_fst.sub continuous_const)).pow 2).continuousOn).div
          (continuousOn_const.mul (((continuousOn_snd.sub continuousOn_const).add continuousOn_const).pow 2))
          fun z hz => by
            have hpos : 0 < z.2 - a + ε := by linarith [hz.2.1]
            exact (show 0 < 4 * (z.2 - a + ε) ^ 2 by positivity).ne'
    exact (io_co_ct hS_closed
      ((hfac.mul hG_cont).mul hφ_cd.continuous.continuousOn) hφ_cs.mul_left).mono_set
      (prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hF1_prod : Integrable F1 (volume.prod (volume.restrict (Ioo a T))) := by
    rwa [← Measure.restrict_univ (μ := (volume : Measure (Space d))), Measure.prod_restrict,
      ← Measure.volume_eq_prod]
  have hF2_prod : Integrable F2 (volume.prod (volume.restrict (Ioo a T))) := by
    rwa [← Measure.restrict_univ (μ := (volume : Measure (Space d))), Measure.prod_restrict,
      ← Measure.volume_eq_prod]
  have hF3_prod : Integrable F3 (volume.prod (volume.restrict (Ioo a T))) := by
    rwa [← Measure.restrict_univ (μ := (volume : Measure (Space d))), Measure.prod_restrict,
      ← Measure.volume_eq_prod]
  have hF1_eq : ∫ z in univ ×ˢ Ioo a T, F1 z = -∫ z in univ ×ˢ Ioo a T, F3 z := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod_symm _ hF1_prod, integral_prod_symm _ hF3_prod, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hτ : 0 < t - a + ε := by linarith [ht.1]
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space d => φ (x, t)) :=
      hφ_cd.comp (contDiff_id.prodMk contDiff_const)
    have hψ_cs : HasCompactSupport (fun x : Space d => φ (x, t)) :=
      hcs_sl hφ_cs t
    dsimp only [F1, F3, dx]
    exact sibp hd y hτ hψ_cd hψ_cs
  have hcomb : ∫ z in univ ×ˢ Ioo a T, (F1 z - F2 z) = -∫ z in univ ×ˢ Ioo a T, (F3 z + F2 z) := by
    rw [integral_sub hF1_int hF2_int, hF1_eq, integral_add hF3_int hF2_int]; ring
  have hF32_prod : Integrable (fun z => F3 z + F2 z) (volume.prod (volume.restrict (Ioo a T))) :=
    hF3_prod.add hF2_prod
  rw [hcomb, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_prod _ hF32_prod, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le haT]
  have hderiv_t : ∀ t ∈ uIcc a T,
      HasDerivAt (fun s => hK d (x - y) (s - a + ε) * φ (x, s)) (F3 (x, t) + F2 (x, t)) t := by
    intro t ht
    rw [uIcc_of_le haT] at ht
    have hτ : 0 < t - a + ε := by linarith [ht.1]
    have hG_t : HasDerivAt (fun s => hK d (x - y) (s - a + ε))
        ((-(d : ℝ) / (2 * (t - a + ε)) + ‖x - y‖ ^ 2 / (4 * (t - a + ε) ^ 2)) *
          hK d (x - y) (t - a + ε)) t := by
      have h1 := hK_hd d (x - y) hτ
      have h2 : HasDerivAt (fun s : ℝ => s - a + ε) 1 t := by
        simpa using ((hasDerivAt_id t).sub_const a).add_const ε
      exact (h1.comp t h2).congr_deriv (mul_one _)
    have hφ_t : HasDerivAt (fun s => φ (x, s)) (dt φ (x, t)) t := by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => φ (x, s)) :=
        hφ_cd.comp (contDiff_const.prodMk contDiff_id)
      exact (hcd.differentiable (by decide) t).hasDerivAt
    exact hG_t.mul hφ_t
  have hint_t : IntervalIntegrable (fun t => F3 (x, t) + F2 (x, t)) volume a T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le haT]
    have hGt : ContinuousOn (fun t : ℝ => hK d (x - y) (t - a + ε)) (Icc a T) :=
      hG_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨mem_univ _, ht⟩)
    have hfac : ContinuousOn (fun t : ℝ =>
        -(d : ℝ) / (2 * (t - a + ε)) + ‖x - y‖ ^ 2 / (4 * (t - a + ε) ^ 2)) (Icc a T) := by
      refine ContinuousOn.add ?_ ?_
      · exact continuousOn_const.div
          (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).add continuousOn_const))
          fun t ht => by
            have hpos : 0 < t - a + ε := by linarith [ht.1]
            exact (show 0 < 2 * (t - a + ε) by positivity).ne'
      · exact continuousOn_const.div
          (continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).add continuousOn_const).pow 2))
          fun t ht => by
            have hpos : 0 < t - a + ε := by linarith [ht.1]
            exact (show 0 < 4 * (t - a + ε) ^ 2 by positivity).ne'
    exact ((hfac.mul hGt).mul (hφ_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn).add
      (hGt.mul (hdt_cont.comp (continuous_const.prodMk continuous_id)).continuousOn)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hint_t, hφ_zero_T x, mul_zero,
    zero_sub, neg_neg, sub_self, zero_add]
noncomputable def vEps (d : ℕ) (ε : ℝ) (F₀ : Space d → ℝ) (F : Space d × ℝ → ℝ) (z : Space d × ℝ) : ℝ :=
  (∫ y : Space d, hK d (z.1 - y) (z.2 + ε) * F₀ y) +
  (∫ w : Space d × ℝ, indicator {w : Space d × ℝ | w.2 < z.2}
    (fun w => hK d (z.1 - w.1) (z.2 - w.2 + ε) * F w) w)
noncomputable def gradVEps (d : ℕ) (ε : ℝ) (F₀ : Space d → ℝ) (F : Space d × ℝ → ℝ)
    (z : Space d × ℝ) : Space d :=
  (∫ y : Space d, F₀ y • ghK d (z.1 - y) (z.2 + ε)) +
  (∫ w : Space d × ℝ, indicator {w : Space d × ℝ | w.2 < z.2}
    (fun w => F w • ghK d (z.1 - w.1) (z.2 - w.2 + ε)) w)
noncomputable def vFree (d : ℕ) (F₀ : Space d → ℝ) (F : Space d × ℝ → ℝ) (z : Space d × ℝ) : ℝ :=
  (∫ y : Space d, hK d (z.1 - y) z.2 * F₀ y) +
  (∫ w : Space d × ℝ, hK d (z.1 - w.1) (z.2 - w.2) * F w)
lemma vE_nn (d : ℕ) {ε : ℝ} {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀ : ∀ y, 0 ≤ F₀ y) (hF : ∀ w, 0 ≤ F w) (z : Space d × ℝ) :
    0 ≤ vEps d ε F₀ F z := by
  unfold vEps
  refine add_nonneg (integral_nonneg fun y => mul_nonneg (hK_nn _ _ _) (hF₀ y))
    (integral_nonneg fun w => indicator_nonneg (fun _ _ => mul_nonneg (hK_nn _ _ _) (hF w)) w)
lemma vE_bd (d : ℕ) {ε : ℝ} (hε : 0 < ε) {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume)
    {z : Space d × ℝ} (hz : 0 ≤ z.2) :
    vEps d ε F₀ F z ≤ (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w) := by
  have hG_le : ∀ (x : Space d) {τ : ℝ}, ε ≤ τ → hK d x τ ≤ (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) := by
    intro x τ hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le hε hτ
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hKE_le d x hτ0)).trans
      (Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left hτ (by positivity)) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  unfold vEps
  rw [mul_add, ← integral_const_mul, ← integral_const_mul]
  refine add_le_add ?_ ?_
  · refine integral_mono ?_ (hF₀_int.const_mul _) fun y =>
      mul_le_mul_of_nonneg_right (hG_le _ (by linarith)) (hF₀_nn y)
    refine (hF₀_int.const_mul ((4 * Real.pi * ε) ^ (-(d : ℝ) / 2))).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((mhK_s d (z.2 + ε)).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        hF₀_int.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _ _ _) (hF₀_nn y))]
      exact mul_le_mul_of_nonneg_right (hG_le _ (by linarith)) (hF₀_nn y)
  · have hm_lt : MeasurableSet {w : Space d × ℝ | w.2 < z.2} := measurableSet_lt measurable_snd measurable_const
    refine integral_mono ?_ (hF_int.const_mul _) fun w => ?_
    · refine (hF_int.const_mul ((4 * Real.pi * ε) ^ (-(d : ℝ) / 2))).mono' ?_ (ae_of_all _ fun w => ?_)
      · exact (((mhK d).comp
          ((measurable_const.sub measurable_fst).prodMk
            ((measurable_const.sub measurable_snd).add measurable_const))).aestronglyMeasurable.mul
          hF_int.aestronglyMeasurable).indicator hm_lt
      · by_cases hlt : w.2 < z.2
        · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < z.2}) hlt, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (hK_nn _ _ _) (hF_nn w))]
          exact mul_le_mul_of_nonneg_right (hG_le _ (by linarith)) (hF_nn w)
        · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < z.2}) hlt, norm_zero]; exact mul_nonneg (by positivity) (hF_nn w)
    · by_cases hlt : w.2 < z.2
      · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < z.2}) hlt]; exact mul_le_mul_of_nonneg_right (hG_le _ (by linarith)) (hF_nn w)
      · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < z.2}) hlt]; exact mul_nonneg (by positivity) (hF_nn w)
lemma gvE_bd (d : ℕ) {ε : ℝ} (hε : 0 < ε) {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume)
    {z : Space d × ℝ} (hz : 0 ≤ z.2) :
    ‖gradVEps d ε F₀ F z‖ ≤
      (1 / Real.sqrt ε) * (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w) := by
  let M : ℝ := (1 / Real.sqrt ε) * (4 * Real.pi * ε) ^ (-(d : ℝ) / 2)
  have hM0 : 0 ≤ M := by positivity
  have hgG_le : ∀ (x : Space d) {τ : ℝ}, ε ≤ τ → ‖ghK d x τ‖ ≤ M := by
    intro x τ hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le hε hτ
    exact (ghK_le d x hτ0).trans
      (mul_le_mul (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt hτ))
        (Real.rpow_le_rpow_of_nonpos (by positivity)
          (mul_le_mul_of_nonneg_left hτ (by positivity)) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
        (by positivity) (by positivity))
  unfold gradVEps
  rw [mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖∫ y, F₀ y • ghK d (z.1 - y) (z.2 + ε)‖
        ≤ ∫ y, ‖F₀ y • ghK d (z.1 - y) (z.2 + ε)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, M * F₀ y := by
          refine integral_mono ?_ (hF₀_int.const_mul M) fun y => ?_
          · refine (hF₀_int.const_mul M).mono'
              ((hF₀_int.aestronglyMeasurable.smul
                ((mghK_s d (z.2 + ε)).comp (measurable_const.sub measurable_id)).aestronglyMeasurable).norm)
              (ae_of_all _ fun y => ?_)
            rw [norm_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hF₀_nn y), mul_comm]
            exact mul_le_mul_of_nonneg_right (hgG_le _ (by linarith)) (hF₀_nn y)
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hF₀_nn y), mul_comm]
            exact mul_le_mul_of_nonneg_right (hgG_le _ (by linarith)) (hF₀_nn y)
      _ = M * ∫ y, F₀ y := integral_const_mul _ _
  · have hm_lt : MeasurableSet {w : Space d × ℝ | w.2 < z.2} := measurableSet_lt measurable_snd measurable_const
    calc ‖∫ w, indicator {w : Space d × ℝ | w.2 < z.2}
            (fun w => F w • ghK d (z.1 - w.1) (z.2 - w.2 + ε)) w‖
        ≤ ∫ w, ‖indicator {w : Space d × ℝ | w.2 < z.2}
            (fun w => F w • ghK d (z.1 - w.1) (z.2 - w.2 + ε)) w‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w, M * F w := by
          refine integral_mono ?_ (hF_int.const_mul M) fun w => ?_
          · refine (hF_int.const_mul M).mono' ?_ (ae_of_all _ fun w => ?_)
            · exact ((hF_int.aestronglyMeasurable.smul
                ((mghK d).comp
                  ((measurable_const.sub measurable_fst).prodMk
                    ((measurable_const.sub measurable_snd).add measurable_const))).aestronglyMeasurable).indicator hm_lt).norm
            · rw [norm_norm]
              by_cases hlt : w.2 < z.2
              · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < z.2}) hlt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hF_nn w), mul_comm]
                exact mul_le_mul_of_nonneg_right (hgG_le _ (by linarith)) (hF_nn w)
              · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < z.2}) hlt, norm_zero]; exact mul_nonneg hM0 (hF_nn w)
          · by_cases hlt : w.2 < z.2
            · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < z.2}) hlt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hF_nn w), mul_comm]
              exact mul_le_mul_of_nonneg_right (hgG_le _ (by linarith)) (hF_nn w)
            · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < z.2}) hlt, norm_zero]; exact mul_nonneg hM0 (hF_nn w)
      _ = M * ∫ w, F w := integral_const_mul _ _
lemma vE_hg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume)
    (x : Space d) {t : ℝ} (ht : 0 ≤ t) :
    HasGradientAt (fun x' => vEps d ε F₀ F (x', t)) (gradVEps d ε F₀ F (x, t)) x := by
  let M : ℝ := (1 / Real.sqrt ε) * (4 * Real.pi * ε) ^ (-(d : ℝ) / 2)
  have hgG_le : ∀ (u : Space d) {τ : ℝ}, ε ≤ τ → ‖ghK d u τ‖ ≤ M := by
    intro u τ hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le hε hτ
    exact (ghK_le d u hτ0).trans
      (mul_le_mul (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt hτ))
        (Real.rpow_le_rpow_of_nonpos (by positivity)
          (mul_le_mul_of_nonneg_left hτ (by positivity)) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
        (by positivity) (by positivity))
  have hG_le : ∀ (u : Space d) {τ : ℝ}, ε ≤ τ → hK d u τ ≤ (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) := by
    intro u τ hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le hε hτ
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hKE_le d u hτ0)).trans
      (Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left hτ (by positivity)) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun x' => ∫ y, hK d (x' - y) (t + ε) * F₀ y)
      (InnerProductSpace.toDual ℝ (Space d) (∫ y, F₀ y • ghK d (x - y) (t + ε))) x := by
    have hg_aesm : AEStronglyMeasurable (fun y => F₀ y • ghK d (x - y) (t + ε)) volume :=
      hF₀_int.aestronglyMeasurable.smul
        ((mghK_s d (t + ε)).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x' y => hK d (x' - y) (t + ε) * F₀ y)
      (F' := fun x' y => InnerProductSpace.toDual ℝ (Space d) (F₀ y • ghK d (x' - y) (t + ε)))
      (bound := fun y => M * F₀ y) (s := univ) univ_mem
      (Filter.Eventually.of_forall fun x' =>
        ((mhK_s d (t + ε)).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          hF₀_int.aestronglyMeasurable)
      ((hF₀_int.const_mul ((4 * Real.pi * ε) ^ (-(d : ℝ) / 2))).mono'
        (((mhK_s d (t + ε)).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          hF₀_int.aestronglyMeasurable)
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _ _ _) (hF₀_nn y))]
          exact mul_le_mul_of_nonneg_right (hG_le _ (by linarith)) (hF₀_nn y)))
      ((InnerProductSpace.toDual ℝ (Space d)).continuous.comp_aestronglyMeasurable hg_aesm)
      (ae_of_all _ fun y x' _ => by
        rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hF₀_nn y), mul_comm]
        exact mul_le_mul_of_nonneg_right (hgG_le _ (by linarith)) (hF₀_nn y))
      (hF₀_int.const_mul M)
      (ae_of_all _ fun y x' _ => by
        have hg := hK_hg d (x' - y) (by linarith : 0 < t + ε)
        have hf := (hasGradientAt_iff_hasFDerivAt.mp hg).comp x' ((hasFDerivAt_id x').sub_const y)
        refine (hf.mul_const (F₀ y)).congr_fderiv ?_
        ext v; simp)
    have hint_g : Integrable (fun y => F₀ y • ghK d (x - y) (t + ε)) volume :=
      (hF₀_int.const_mul M).mono' hg_aesm (ae_of_all _ fun y => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hF₀_nn y), mul_comm]
        exact mul_le_mul_of_nonneg_right (hgG_le _ (by linarith)) (hF₀_nn y))
    refine hfd.congr_fderiv ?_
    change (∫ a, (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap
        (F₀ a • ghK d (x - a) (t + ε))) =
      (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap
        (∫ y, F₀ y • ghK d (x - y) (t + ε))
    exact (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap.integral_comp_comm hint_g
  have hm_lt : MeasurableSet {w : Space d × ℝ | w.2 < t} := measurableSet_lt measurable_snd measurable_const
  have h2 : HasFDerivAt (fun x' => ∫ w, indicator {w : Space d × ℝ | w.2 < t}
        (fun w => hK d (x' - w.1) (t - w.2 + ε) * F w) w)
      (InnerProductSpace.toDual ℝ (Space d)
        (∫ w, indicator {w : Space d × ℝ | w.2 < t}
          (fun w => F w • ghK d (x - w.1) (t - w.2 + ε)) w)) x := by
    have hg_aesm : AEStronglyMeasurable (fun w => indicator {w : Space d × ℝ | w.2 < t}
        (fun w => F w • ghK d (x - w.1) (t - w.2 + ε)) w) volume :=
      (hF_int.aestronglyMeasurable.smul
        ((mghK d).comp
          ((measurable_const.sub measurable_fst).prodMk
            ((measurable_const.sub measurable_snd).add measurable_const))).aestronglyMeasurable).indicator hm_lt
    have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x' w => indicator {w : Space d × ℝ | w.2 < t}
        (fun w => hK d (x' - w.1) (t - w.2 + ε) * F w) w)
      (F' := fun x' w => InnerProductSpace.toDual ℝ (Space d)
        (indicator {w : Space d × ℝ | w.2 < t}
          (fun w => F w • ghK d (x' - w.1) (t - w.2 + ε)) w))
      (bound := fun w => M * F w) (s := univ) univ_mem
      (Filter.Eventually.of_forall fun x' =>
        (((mhK d).comp
          ((measurable_const.sub measurable_fst).prodMk
            ((measurable_const.sub measurable_snd).add measurable_const))).aestronglyMeasurable.mul
          hF_int.aestronglyMeasurable).indicator hm_lt)
      ((hF_int.const_mul ((4 * Real.pi * ε) ^ (-(d : ℝ) / 2))).mono'
        ((((mhK d).comp
          ((measurable_const.sub measurable_fst).prodMk
            ((measurable_const.sub measurable_snd).add measurable_const))).aestronglyMeasurable.mul
          hF_int.aestronglyMeasurable).indicator hm_lt)
        (ae_of_all _ fun w => by
          by_cases hlt : w.2 < t
          · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < t}) hlt, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (hK_nn _ _ _) (hF_nn w))]
            exact mul_le_mul_of_nonneg_right (hG_le _ (by linarith)) (hF_nn w)
          · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < t}) hlt, norm_zero]; exact mul_nonneg (by positivity) (hF_nn w)))
      ((InnerProductSpace.toDual ℝ (Space d)).continuous.comp_aestronglyMeasurable hg_aesm)
      (ae_of_all _ fun w x' _ => by
        rw [LinearIsometryEquiv.norm_map]
        by_cases hlt : w.2 < t
        · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < t}) hlt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hF_nn w), mul_comm]
          exact mul_le_mul_of_nonneg_right (hgG_le _ (by linarith)) (hF_nn w)
        · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < t}) hlt, norm_zero]; exact mul_nonneg (by positivity) (hF_nn w))
      (hF_int.const_mul M)
      (ae_of_all _ fun w x' _ => by
        by_cases hlt : w.2 < t
        · have hfun_w : (fun x'' => indicator {w : Space d × ℝ | w.2 < t}
              (fun w => hK d (x'' - w.1) (t - w.2 + ε) * F w) w) =
              fun x'' => hK d (x'' - w.1) (t - w.2 + ε) * F w := by
            funext x''; exact indicator_of_mem (s := {w : Space d × ℝ | w.2 < t}) hlt _
          rw [hfun_w, indicator_of_mem (s := {w : Space d × ℝ | w.2 < t}) hlt]
          have hg := hK_hg d (x' - w.1) (by linarith : 0 < t - w.2 + ε)
          have hf := (hasGradientAt_iff_hasFDerivAt.mp hg).comp x' ((hasFDerivAt_id x').sub_const w.1)
          refine (hf.mul_const (F w)).congr_fderiv ?_
          ext v; simp
        · have hfun_w : (fun x'' => indicator {w : Space d × ℝ | w.2 < t}
              (fun w => hK d (x'' - w.1) (t - w.2 + ε) * F w) w) = fun _ => 0 := by
            funext x''; exact indicator_of_notMem (s := {w : Space d × ℝ | w.2 < t}) hlt _
          rw [hfun_w, indicator_of_notMem (s := {w : Space d × ℝ | w.2 < t}) hlt, map_zero]
          exact hasFDerivAt_const (0 : ℝ) x')
    have hint_g : Integrable (fun w => indicator {w : Space d × ℝ | w.2 < t}
        (fun w => F w • ghK d (x - w.1) (t - w.2 + ε)) w) volume :=
      (hF_int.const_mul M).mono' hg_aesm (ae_of_all _ fun w => by
        by_cases hlt : w.2 < t
        · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < t}) hlt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hF_nn w), mul_comm]
          exact mul_le_mul_of_nonneg_right (hgG_le _ (by linarith)) (hF_nn w)
        · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < t}) hlt, norm_zero]; exact mul_nonneg (by positivity) (hF_nn w))
    refine hfd.congr_fderiv ?_
    change (∫ a, (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap
        (indicator {w : Space d × ℝ | w.2 < t}
          (fun w => F w • ghK d (x - w.1) (t - w.2 + ε)) a)) =
      (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap
        (∫ w, indicator {w : Space d × ℝ | w.2 < t}
          (fun w => F w • ghK d (x - w.1) (t - w.2 + ε)) w)
    exact (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap.integral_comp_comm hint_g
  have hsum := h1.add h2
  rw [← map_add] at hsum
  exact hsum
lemma vE_cs (d : ℕ) {ε : ℝ} (hε : 0 < ε) {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x => vEps d ε F₀ F (x, t)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hasGradientAt_iff_hasFDerivAt.mp (vE_hg d hε hF₀_nn hF_nn hF₀_int hF_int x ht)).continuousAt
lemma gvE_cs (d : ℕ) {ε : ℝ} (hε : 0 < ε) {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x => gradVEps d ε F₀ F (x, t)) := by
  let M : ℝ := (1 / Real.sqrt ε) * (4 * Real.pi * ε) ^ (-(d : ℝ) / 2)
  have hgG_le : ∀ (u : Space d) {τ : ℝ}, ε ≤ τ → ‖ghK d u τ‖ ≤ M := by
    intro u τ hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le hε hτ
    exact (ghK_le d u hτ0).trans
      (mul_le_mul (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt hτ))
        (Real.rpow_le_rpow_of_nonpos (by positivity)
          (mul_le_mul_of_nonneg_left hτ (by positivity)) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
        (by positivity) (by positivity))
  have h1 : Continuous (fun x => ∫ y, F₀ y • ghK d (x - y) (t + ε)) := by
    refine continuous_of_dominated (bound := fun y => M * F₀ y) ?_ ?_ (hF₀_int.const_mul M) ?_
    · intro x
      exact hF₀_int.aestronglyMeasurable.smul
        ((mghK_s d (t + ε)).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    · intro x; refine ae_of_all _ fun y => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hF₀_nn y), mul_comm]
      exact mul_le_mul_of_nonneg_right (hgG_le _ (by linarith)) (hF₀_nn y)
    · refine ae_of_all _ fun y => ?_
      have hG_c : Continuous (fun x : Space d => hK d (x - y) (t + ε)) := by
        have : (fun x : Space d => hK d (x - y) (t + ε)) =
            fun x => (4 * Real.pi * (t + ε)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * (t + ε))) := by
          funext x; simp [hK, show 0 < t + ε by linarith]
        rw [this]; continuity
      unfold ghK
      exact ((continuous_const.mul hG_c).smul (continuous_id.sub continuous_const)).const_smul (F₀ y)
  have hm_lt : MeasurableSet {w : Space d × ℝ | w.2 < t} := measurableSet_lt measurable_snd measurable_const
  have h2 : Continuous (fun x => ∫ w, indicator {w : Space d × ℝ | w.2 < t}
      (fun w => F w • ghK d (x - w.1) (t - w.2 + ε)) w) := by
    refine continuous_of_dominated (bound := fun w => M * F w) ?_ ?_ (hF_int.const_mul M) ?_
    · intro x
      exact (hF_int.aestronglyMeasurable.smul
        ((mghK d).comp
          ((measurable_const.sub measurable_fst).prodMk
            ((measurable_const.sub measurable_snd).add measurable_const))).aestronglyMeasurable).indicator hm_lt
    · intro x; refine ae_of_all _ fun w => ?_
      by_cases hlt : w.2 < t
      · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < t}) hlt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hF_nn w), mul_comm]
        exact mul_le_mul_of_nonneg_right (hgG_le _ (by linarith)) (hF_nn w)
      · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < t}) hlt, norm_zero]; exact mul_nonneg (by positivity) (hF_nn w)
    · refine ae_of_all _ fun w => ?_
      by_cases hlt : w.2 < t
      · have hfun_w : (fun x => indicator {w : Space d × ℝ | w.2 < t}
            (fun w => F w • ghK d (x - w.1) (t - w.2 + ε)) w) =
            fun x => F w • ghK d (x - w.1) (t - w.2 + ε) := by
          funext x; exact indicator_of_mem (s := {w : Space d × ℝ | w.2 < t}) hlt _
        rw [hfun_w]
        have hG_c : Continuous (fun x : Space d => hK d (x - w.1) (t - w.2 + ε)) := by
          have : (fun x : Space d => hK d (x - w.1) (t - w.2 + ε)) =
              fun x => (4 * Real.pi * (t - w.2 + ε)) ^ (-(d : ℝ) / 2) *
                Real.exp (-‖x - w.1‖ ^ 2 / (4 * (t - w.2 + ε))) := by
            funext x; simp [hK, show 0 < t - w.2 + ε by linarith]
          rw [this]; continuity
        unfold ghK
        exact ((continuous_const.mul hG_c).smul (continuous_id.sub continuous_const)).const_smul (F w)
      · have hfun_w : (fun x => indicator {w : Space d × ℝ | w.2 < t}
            (fun w => F w • ghK d (x - w.1) (t - w.2 + ε)) w) = fun _ => 0 := by
          funext x; exact indicator_of_notMem (s := {w : Space d × ℝ | w.2 < t}) hlt _
        rw [hfun_w]; exact continuous_const
  exact h1.add h2
private lemma vEi_wh {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Space d)} {T ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) {F₀ : Space d → ℝ}
    (hF₀_m : Measurable F₀) (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF₀_int : Integrable F₀ volume)
    (φ : 𝓓(beforeFinalTime Ω T, ℝ)) :
    IntegrableOn (fun z =>
        inner ℝ (∫ y, F₀ y • ghK d (z.1 - y) (z.2 + ε)) (dx φ z) -
          (∫ y, hK d (z.1 - y) (z.2 + ε) * F₀ y) * dt φ z)
      (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) volume ∧
    ∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)),
        (inner ℝ (∫ y, F₀ y • ghK d (z.1 - y) (z.2 + ε)) (dx φ z) -
          (∫ y, hK d (z.1 - y) (z.2 + ε) * F₀ y) * dt φ z) =
      ∫ x in (Ω : Set (Space d)), (∫ y : Space d, hK d (x - y) ε * F₀ y) * φ (x, 0) := by
  let Q : Set (Space d × ℝ) := (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))
  let μQ := volume.restrict Q
  let M0 : ℝ := (4 * Real.pi * ε) ^ (-(d : ℝ) / 2)
  let M1 : ℝ := (1 / Real.sqrt ε) * M0
  have hG_le : ∀ (u : Space d) {τ : ℝ}, ε ≤ τ → hK d u τ ≤ M0 := by
    intro u τ hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le hε hτ
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hKE_le d u hτ0)).trans
      (Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left hτ (by positivity)) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  have hgG_le : ∀ (u : Space d) {τ : ℝ}, ε ≤ τ → ‖ghK d u τ‖ ≤ M1 := by
    intro u τ hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le hε hτ
    exact (ghK_le d u hτ0).trans
      (mul_le_mul (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt hτ))
        (Real.rpow_le_rpow_of_nonpos (by positivity)
          (mul_le_mul_of_nonneg_left hτ (by positivity)) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
        (by positivity) (by positivity))
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (φ : Space d × ℝ → ℝ) := φ.contDiff
  have hφ_cs : HasCompactSupport (φ : Space d × ℝ → ℝ) := φ.hasCompactSupport
  have hdx_cont := dx_c φ
  have hdt_cont := dt_c φ
  have hdx_int : IntegrableOn (fun z => ‖dx φ z‖) Q volume :=
    (hdx_cont.norm.integrable_of_hasCompactSupport (dx_cs φ).norm).integrableOn
  have hdt_int : IntegrableOn (fun z => |dt φ z|) Q volume :=
    (hdt_cont.abs.integrable_of_hasCompactSupport (dt_cs φ).abs).integrableOn
  have hφ0_int : IntegrableOn (fun x => |φ (x, 0)|) (Ω : Set (Space d)) volume :=
    ((hφ_cd.continuous.comp (continuous_id.prodMk continuous_const)).abs.integrable_of_hasCompactSupport
      (hcs_sl hφ_cs (0 : ℝ)).abs).integrableOn
  let K0 : (Space d × ℝ) × Space d → ℝ := fun p =>
    F₀ p.2 * (inner ℝ (ghK d (p.1.1 - p.2) (p.1.2 + ε)) (dx φ p.1) -
      hK d (p.1.1 - p.2) (p.1.2 + ε) * dt φ p.1)
  have hK0_int : Integrable K0 (μQ.prod volume) := by
    have hdom : Integrable (fun p : (Space d × ℝ) × Space d =>
        (M1 * ‖dx φ p.1‖ + M0 * |dt φ p.1|) * F₀ p.2) (μQ.prod volume) :=
      ((hdx_int.const_mul M1).add (hdt_int.const_mul M0)).mul_prod hF₀_int
    refine hdom.mono' ?_ ?_
    · have harg_c : Continuous (fun p : (Space d × ℝ) × Space d => (p.1.1 - p.2, p.1.2 + ε)) :=
        ((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
          ((continuous_snd.comp continuous_fst).add continuous_const)
      have hgG_m : Measurable (fun p : (Space d × ℝ) × Space d => ghK d (p.1.1 - p.2) (p.1.2 + ε)) :=
        (mghK d).comp harg_c.measurable
      have hG_m : Measurable (fun p : (Space d × ℝ) × Space d => hK d (p.1.1 - p.2) (p.1.2 + ε)) :=
        (mhK d).comp harg_c.measurable
      exact ((hF₀_m.comp measurable_snd).aestronglyMeasurable).mul
        ((hgG_m.aestronglyMeasurable.inner (hdx_cont.comp continuous_fst).aestronglyMeasurable).sub
          (hG_m.aestronglyMeasurable.mul (hdt_cont.comp continuous_fst).aestronglyMeasurable))
    · have hprod_eq : μQ.prod (volume : Measure (Space d)) =
          ((volume : Measure (Space d × ℝ)).prod (volume : Measure (Space d))).restrict (Q ×ˢ univ) := by
        dsimp only [μQ]; rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hprod_eq]
      filter_upwards [ae_restrict_mem ((OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet.prod MeasurableSet.univ)]
        with p hp
      have hz : p.1 ∈ Q := hp.1
      have hτ : ε ≤ p.1.2 + ε := by linarith [hz.2.1]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF₀_nn p.2), mul_comm (F₀ p.2)]
      refine mul_le_mul_of_nonneg_right ?_ (hF₀_nn p.2)
      calc |inner ℝ (ghK d (p.1.1 - p.2) (p.1.2 + ε)) (dx φ p.1) -
            hK d (p.1.1 - p.2) (p.1.2 + ε) * dt φ p.1|
          ≤ |inner ℝ (ghK d (p.1.1 - p.2) (p.1.2 + ε)) (dx φ p.1)| +
            |hK d (p.1.1 - p.2) (p.1.2 + ε) * dt φ p.1| := abs_sub _ _
        _ ≤ ‖ghK d (p.1.1 - p.2) (p.1.2 + ε)‖ * ‖dx φ p.1‖ +
            hK d (p.1.1 - p.2) (p.1.2 + ε) * |dt φ p.1| := by
            rw [abs_mul, abs_of_nonneg (hK_nn _ _ _)]
            exact add_le_add (abs_real_inner_le_norm _ _) le_rfl
        _ ≤ M1 * ‖dx φ p.1‖ + M0 * |dt φ p.1| :=
            add_le_add (mul_le_mul_of_nonneg_right (hgG_le _ hτ) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hG_le _ hτ) (abs_nonneg _))
  have hK0_z : ∀ z ∈ Q,
      inner ℝ (∫ y, F₀ y • ghK d (z.1 - y) (z.2 + ε)) (dx φ z) -
        (∫ y, hK d (z.1 - y) (z.2 + ε) * F₀ y) * dt φ z =
      ∫ y, K0 (z, y) := fun z hz => by
    have hτ : ε ≤ z.2 + ε := by linarith [hz.2.1]
    have hi1 : Integrable (fun y => F₀ y • ghK d (z.1 - y) (z.2 + ε)) volume :=
      (hF₀_int.const_mul M1).mono'
        (hF₀_int.aestronglyMeasurable.smul
          ((mghK_s d (z.2 + ε)).comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable)
        (ae_of_all _ fun y => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hF₀_nn y), mul_comm]
          exact mul_le_mul_of_nonneg_right (hgG_le _ hτ) (hF₀_nn y))
    have hi2 : Integrable (fun y => hK d (z.1 - y) (z.2 + ε) * F₀ y) volume :=
      (hF₀_int.const_mul M0).mono'
        (((mhK_s d (z.2 + ε)).comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable.mul
          hF₀_int.aestronglyMeasurable)
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _ _ _) (hF₀_nn y))]
          exact mul_le_mul_of_nonneg_right (hG_le _ hτ) (hF₀_nn y))
    have hin1 : inner ℝ (∫ y, F₀ y • ghK d (z.1 - y) (z.2 + ε)) (dx φ z) =
        ∫ y, inner ℝ (F₀ y • ghK d (z.1 - y) (z.2 + ε)) (dx φ z) := by
      rw [real_inner_comm, ← integral_inner hi1 (dx φ z)]
      exact integral_congr_ae (ae_of_all _ fun y => real_inner_comm _ _)
    rw [hin1, ← integral_mul_const (dt φ z),
      ← integral_sub (hi1.inner_const (dx φ z)) (hi2.mul_const (dt φ z))]
    refine integral_congr_ae (ae_of_all _ fun y => by simp only [K0, real_inner_smul_left]; ring)
  refine ⟨?_, ?_⟩
  · refine hK0_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem (OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet] with z hz
    exact (hK0_z z hz).symm
  · rw [setIntegral_congr_fun (OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet hK0_z,
      integral_integral_swap hK0_int]
    have hinner0 : ∀ y : Space d, ∫ z, K0 (z, y) ∂μQ =
        F₀ y * ∫ x in (Ω : Set (Space d)), hK d (x - y) ε * φ (x, 0) := fun y => by
      change ∫ z in (Ω : Set (Space d)) ×ˢ Ioo 0 T,
        F₀ y * (inner ℝ (ghK d (z.1 - y) (z.2 + ε)) (dx φ z) -
          hK d (z.1 - y) (z.2 + ε) * dt φ z) = _
      rw [integral_const_mul]
      congr 1
      have h0 := fwh hd hT.le hε y φ
      simpa only [sub_zero] using h0
    have hswap0 : ∫ y : Space d, ∫ z, K0 (z, y) ∂μQ =
        ∫ y : Space d, F₀ y * ∫ x in (Ω : Set (Space d)), hK d (x - y) ε * φ (x, 0) :=
      integral_congr_ae (ae_of_all _ fun y => by dsimp only; exact hinner0 y)
    rw [hswap0]
    have hR0_int : Integrable (fun p : Space d × Space d => F₀ p.2 * (hK d (p.1 - p.2) ε * φ (p.1, 0)))
        ((volume.restrict (Ω : Set (Space d))).prod volume) := by
      refine ((hφ0_int.const_mul M0).mul_prod hF₀_int).mono' ?_ (ae_of_all _ fun p => ?_)
      · exact ((hF₀_m.comp measurable_snd).aestronglyMeasurable).mul
          (((mhK_s d ε).comp (continuous_fst.sub continuous_snd).measurable).aestronglyMeasurable.mul
            (hφ_cd.continuous.comp (continuous_fst.prodMk continuous_const)).aestronglyMeasurable)
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hF₀_nn p.2),
          abs_of_nonneg (hK_nn _ _ _), mul_comm (F₀ p.2)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hG_le _ le_rfl) (abs_nonneg _)) (hF₀_nn p.2)
    have hR0_eq : ∫ y, F₀ y * ∫ x in (Ω : Set (Space d)), hK d (x - y) ε * φ (x, 0) =
        ∫ y, ∫ x in (Ω : Set (Space d)), F₀ y * (hK d (x - y) ε * φ (x, 0)) :=
      integral_congr_ae (ae_of_all _ fun y => (integral_const_mul _ _).symm)
    rw [hR0_eq, ← integral_integral_swap hR0_int]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ => ?_
    rw [← integral_mul_const (φ (x, 0))]
    refine integral_congr_ae (ae_of_all _ fun y => by ring)
private lemma vEd_wh {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Space d)} {T ε : ℝ}
    (_hT : 0 < T) (hε : 0 < ε) {F : Space d × ℝ → ℝ}
    (hF_m : Measurable F) (hF_nn : ∀ w, 0 ≤ F w) (hF_int : Integrable F volume)
    (hF_supp : ∀ w, w ∉ (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) → F w = 0)
    (φ : 𝓓(beforeFinalTime Ω T, ℝ)) :
    IntegrableOn (fun z =>
        inner ℝ (∫ w, indicator {w : Space d × ℝ | w.2 < z.2}
            (fun w => F w • ghK d (z.1 - w.1) (z.2 - w.2 + ε)) w) (dx φ z) -
          (∫ w, indicator {w : Space d × ℝ | w.2 < z.2}
            (fun w => hK d (z.1 - w.1) (z.2 - w.2 + ε) * F w) w) * dt φ z)
      (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) volume ∧
    ∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)),
        (inner ℝ (∫ w, indicator {w : Space d × ℝ | w.2 < z.2}
            (fun w => F w • ghK d (z.1 - w.1) (z.2 - w.2 + ε)) w) (dx φ z) -
          (∫ w, indicator {w : Space d × ℝ | w.2 < z.2}
            (fun w => hK d (z.1 - w.1) (z.2 - w.2 + ε) * F w) w) * dt φ z) =
      ∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)),
        (∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)) * φ z := by
  let Q : Set (Space d × ℝ) := (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))
  let μQ := volume.restrict Q
  let M0 : ℝ := (4 * Real.pi * ε) ^ (-(d : ℝ) / 2)
  let M1 : ℝ := (1 / Real.sqrt ε) * M0
  have hG_le : ∀ (u : Space d) {τ : ℝ}, ε ≤ τ → hK d u τ ≤ M0 := by
    intro u τ hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le hε hτ
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hKE_le d u hτ0)).trans
      (Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left hτ (by positivity)) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  have hgG_le : ∀ (u : Space d) {τ : ℝ}, ε ≤ τ → ‖ghK d u τ‖ ≤ M1 := by
    intro u τ hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le hε hτ
    exact (ghK_le d u hτ0).trans
      (mul_le_mul (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt hτ))
        (Real.rpow_le_rpow_of_nonpos (by positivity)
          (mul_le_mul_of_nonneg_left hτ (by positivity)) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
        (by positivity) (by positivity))
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (φ : Space d × ℝ → ℝ) := φ.contDiff
  have hφ_cs : HasCompactSupport (φ : Space d × ℝ → ℝ) := φ.hasCompactSupport
  have hdx_cont := dx_c φ
  have hdt_cont := dt_c φ
  have hdx_int : IntegrableOn (fun z => ‖dx φ z‖) Q volume :=
    (hdx_cont.norm.integrable_of_hasCompactSupport (dx_cs φ).norm).integrableOn
  have hdt_int : IntegrableOn (fun z => |dt φ z|) Q volume :=
    (hdt_cont.abs.integrable_of_hasCompactSupport (dt_cs φ).abs).integrableOn
  let S_lt : Set ((Space d × ℝ) × (Space d × ℝ)) := {p | p.2.2 < p.1.2}
  have hS_lt : MeasurableSet S_lt :=
    measurableSet_lt (continuous_snd.comp continuous_snd).measurable
      (continuous_snd.comp continuous_fst).measurable
  let K1 : (Space d × ℝ) × (Space d × ℝ) → ℝ := indicator S_lt fun p =>
    F p.2 * (inner ℝ (ghK d (p.1.1 - p.2.1) (p.1.2 - p.2.2 + ε)) (dx φ p.1) -
      hK d (p.1.1 - p.2.1) (p.1.2 - p.2.2 + ε) * dt φ p.1)
  have hK1_int : Integrable K1 (μQ.prod volume) := by
    have hdom : Integrable (fun p : (Space d × ℝ) × (Space d × ℝ) =>
        (M1 * ‖dx φ p.1‖ + M0 * |dt φ p.1|) * F p.2) (μQ.prod volume) :=
      ((hdx_int.const_mul M1).add (hdt_int.const_mul M0)).mul_prod hF_int
    have hK1_meas : Measurable K1 := by
      have harg_c : Continuous (fun p : (Space d × ℝ) × (Space d × ℝ) =>
          (p.1.1 - p.2.1, p.1.2 - p.2.2 + ε)) :=
        ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).prodMk
          (((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).add continuous_const)
      have hgG_m : Measurable (fun p : (Space d × ℝ) × (Space d × ℝ) =>
          ghK d (p.1.1 - p.2.1) (p.1.2 - p.2.2 + ε)) :=
        (mghK d).comp harg_c.measurable
      have hG_m : Measurable (fun p : (Space d × ℝ) × (Space d × ℝ) =>
          hK d (p.1.1 - p.2.1) (p.1.2 - p.2.2 + ε)) :=
        (mhK d).comp harg_c.measurable
      exact ((hF_m.comp measurable_snd).mul
        ((hgG_m.inner (hdx_cont.comp continuous_fst).measurable).sub
          (hG_m.mul (hdt_cont.comp continuous_fst).measurable))).indicator hS_lt
    refine hdom.mono' hK1_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    · dsimp only [K1]
      by_cases hlt : p ∈ S_lt
      · rw [indicator_of_mem (s := S_lt) hlt]
        have hτ : ε ≤ p.1.2 - p.2.2 + ε := by linarith [show p.2.2 < p.1.2 from hlt]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn p.2), mul_comm (F p.2)]
        refine mul_le_mul_of_nonneg_right ?_ (hF_nn p.2)
        calc |inner ℝ (ghK d (p.1.1 - p.2.1) (p.1.2 - p.2.2 + ε)) (dx φ p.1) -
              hK d (p.1.1 - p.2.1) (p.1.2 - p.2.2 + ε) * dt φ p.1|
            ≤ |inner ℝ (ghK d (p.1.1 - p.2.1) (p.1.2 - p.2.2 + ε)) (dx φ p.1)| +
              |hK d (p.1.1 - p.2.1) (p.1.2 - p.2.2 + ε) * dt φ p.1| := abs_sub _ _
          _ ≤ ‖ghK d (p.1.1 - p.2.1) (p.1.2 - p.2.2 + ε)‖ * ‖dx φ p.1‖ +
              hK d (p.1.1 - p.2.1) (p.1.2 - p.2.2 + ε) * |dt φ p.1| := by
              rw [abs_mul, abs_of_nonneg (hK_nn _ _ _)]
              exact add_le_add (abs_real_inner_le_norm _ _) le_rfl
          _ ≤ M1 * ‖dx φ p.1‖ + M0 * |dt φ p.1| :=
              add_le_add (mul_le_mul_of_nonneg_right (hgG_le _ hτ) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (hG_le _ hτ) (abs_nonneg _))
      · rw [indicator_of_notMem (s := S_lt) hlt, norm_zero]
        exact mul_nonneg (add_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
          (mul_nonneg (by positivity) (abs_nonneg _))) (hF_nn p.2)
  have hK1_z : ∀ z : Space d × ℝ,
      inner ℝ (∫ w, indicator {w : Space d × ℝ | w.2 < z.2}
          (fun w => F w • ghK d (z.1 - w.1) (z.2 - w.2 + ε)) w) (dx φ z) -
        (∫ w, indicator {w : Space d × ℝ | w.2 < z.2}
          (fun w => hK d (z.1 - w.1) (z.2 - w.2 + ε) * F w) w) * dt φ z =
      ∫ w, K1 (z, w) := fun z => by
    have hm_lt : MeasurableSet {w : Space d × ℝ | w.2 < z.2} := measurableSet_lt measurable_snd measurable_const
    have hargz : Continuous (fun w : Space d × ℝ => (z.1 - w.1, z.2 - w.2 + ε)) :=
      (continuous_const.sub continuous_fst).prodMk ((continuous_const.sub continuous_snd).add continuous_const)
    have hm1 : Measurable (fun w : Space d × ℝ => indicator {w : Space d × ℝ | w.2 < z.2}
        (fun w => F w • ghK d (z.1 - w.1) (z.2 - w.2 + ε)) w) :=
      (hF_m.smul ((mghK d).comp hargz.measurable)).indicator hm_lt
    have hm2 : Measurable (fun w : Space d × ℝ => indicator {w : Space d × ℝ | w.2 < z.2}
        (fun w => hK d (z.1 - w.1) (z.2 - w.2 + ε) * F w) w) :=
      (((mhK d).comp hargz.measurable).mul hF_m).indicator hm_lt
    have hi1 : Integrable (fun w => indicator {w : Space d × ℝ | w.2 < z.2}
        (fun w => F w • ghK d (z.1 - w.1) (z.2 - w.2 + ε)) w) volume :=
      (hF_int.const_mul M1).mono' hm1.aestronglyMeasurable (ae_of_all _ fun w => by
          by_cases hlt : w.2 < z.2
          · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < z.2}) hlt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hF_nn w), mul_comm]
            exact mul_le_mul_of_nonneg_right (hgG_le _ (by linarith)) (hF_nn w)
          · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < z.2}) hlt, norm_zero]; exact mul_nonneg (by positivity) (hF_nn w))
    have hi2 : Integrable (fun w => indicator {w : Space d × ℝ | w.2 < z.2}
        (fun w => hK d (z.1 - w.1) (z.2 - w.2 + ε) * F w) w) volume :=
      (hF_int.const_mul M0).mono' hm2.aestronglyMeasurable (ae_of_all _ fun w => by
          by_cases hlt : w.2 < z.2
          · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < z.2}) hlt, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (hK_nn _ _ _) (hF_nn w))]
            exact mul_le_mul_of_nonneg_right (hG_le _ (by linarith)) (hF_nn w)
          · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < z.2}) hlt, norm_zero]; exact mul_nonneg (by positivity) (hF_nn w))
    have hin1 : inner ℝ (∫ w, indicator {w : Space d × ℝ | w.2 < z.2}
          (fun w => F w • ghK d (z.1 - w.1) (z.2 - w.2 + ε)) w) (dx φ z) =
        ∫ w, inner ℝ (indicator {w : Space d × ℝ | w.2 < z.2}
          (fun w => F w • ghK d (z.1 - w.1) (z.2 - w.2 + ε)) w) (dx φ z) := by
      rw [real_inner_comm, ← integral_inner hi1 (dx φ z)]
      exact integral_congr_ae (ae_of_all _ fun w => real_inner_comm _ _)
    rw [hin1, ← integral_mul_const (dt φ z),
      ← integral_sub (hi1.inner_const (dx φ z)) (hi2.mul_const (dt φ z))]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only [K1]
    by_cases hlt : w.2 < z.2
    · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < z.2}) hlt,
        indicator_of_mem (s := {w : Space d × ℝ | w.2 < z.2}) hlt,
        indicator_of_mem (show (z, w) ∈ S_lt from hlt), real_inner_smul_left]; ring
    · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < z.2}) hlt,
        indicator_of_notMem (s := {w : Space d × ℝ | w.2 < z.2}) hlt,
        indicator_of_notMem (show (z, w) ∉ S_lt from hlt), inner_zero_left, zero_mul, sub_self]
  refine ⟨hK1_int.integral_prod_left.congr (ae_of_all _ fun z => (hK1_z z).symm), ?_⟩
  rw [setIntegral_congr_fun (OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet (fun z _ => hK1_z z)]
  change ∫ z, ∫ w, K1 (z, w) ∂volume ∂μQ = _
  rw [integral_integral_swap (f := fun z w => K1 (z, w)) hK1_int]
  have hinner1 : ∀ w : Space d × ℝ, ∫ z, K1 (z, w) ∂μQ =
      F w * ∫ x in (Ω : Set (Space d)), hK d (x - w.1) ε * φ (x, w.2) := fun w => by
    by_cases hw : w ∈ Q
    · have hw_lt : w.2 < T := hw.2.2
      have hw_pos : 0 < w.2 := hw.2.1
      have hsub : Q ∩ {z : Space d × ℝ | w.2 < z.2} = (Ω : Set (Space d)) ×ˢ Ioo w.2 T := by
        ext ⟨x, t⟩
        simp only [mem_inter_iff, Q, OMA.S_mo_418304.cylinder, mem_prod, mem_Ioo, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hx, _, htT⟩, hwt⟩; exact ⟨hx, hwt, htT⟩
        · rintro ⟨hx, hwt, htT⟩; exact ⟨⟨hx, lt_trans hw_pos hwt, htT⟩, hwt⟩
      have hrew : (fun z => K1 (z, w)) = indicator {z : Space d × ℝ | w.2 < z.2}
          (fun z => F w * (inner ℝ (ghK d (z.1 - w.1) (z.2 - w.2 + ε)) (dx φ z) -
            hK d (z.1 - w.1) (z.2 - w.2 + ε) * dt φ z)) := by
        funext z; dsimp only [K1]
        by_cases h : w.2 < z.2
        · rw [indicator_of_mem (s := S_lt) (show (z, w) ∈ S_lt from h),
            indicator_of_mem (s := {z : Space d × ℝ | w.2 < z.2}) h]
        · rw [indicator_of_notMem (s := S_lt) (show (z, w) ∉ S_lt from h),
            indicator_of_notMem (s := {z : Space d × ℝ | w.2 < z.2}) h]
      dsimp only [μQ]
      rw [hrew, integral_indicator (measurableSet_lt measurable_const measurable_snd),
        Measure.restrict_restrict (measurableSet_lt measurable_const measurable_snd),
        Set.inter_comm, hsub, integral_const_mul]
      congr 1
      exact fwh hd hw_lt.le hε w.1 φ
    · have hFw : F w = 0 := hF_supp w hw
      have h0 : ∀ z, K1 (z, w) = 0 := fun z => by
        dsimp only [K1]; by_cases h : (z, w) ∈ S_lt
        · rw [indicator_of_mem h, hFw, zero_mul]
        · rw [indicator_of_notMem h]
      simp [h0, hFw]
  simp_rw [hinner1]
  have hR1_supp : ∀ w, w ∉ Q → F w * ∫ x in (Ω : Set (Space d)), hK d (x - w.1) ε * φ (x, w.2) = 0 :=
    fun w hw => by rw [hF_supp w hw, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hR1_supp]
  obtain ⟨Cφ0, hCφ0_bd⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_cs
  let Cφ : ℝ := max Cφ0 0
  have hCφ0 : 0 ≤ Cφ := le_max_right _ _
  have hCφ : ∀ z, |φ z| ≤ Cφ := fun z => (by simpa [Real.norm_eq_abs] using hCφ0_bd z : |φ z| ≤ Cφ0).trans (le_max_left _ _)
  have hL_int : IntegrableOn (fun w : Space d × ℝ =>
      F w * ∫ x in (Ω : Set (Space d)), hK d (x - w.1) ε * φ (x, w.2)) Q volume := by
    refine (hF_int.integrableOn.const_mul Cφ).mono' ?_ (ae_of_all _ fun w => ?_)
    · refine hF_int.integrableOn.aestronglyMeasurable.mul ?_
      have hpm : AEStronglyMeasurable (fun p : (Space d × ℝ) × Space d =>
          hK d (p.2 - p.1.1) ε * φ (p.2, p.1.2))
          ((volume.restrict Q).prod (volume.restrict (Ω : Set (Space d)))) :=
        ((mhK_s d ε).comp (continuous_snd.sub (continuous_fst.comp continuous_fst)).measurable).aestronglyMeasurable.mul
          (hφ_cd.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).aestronglyMeasurable
      exact hpm.integral_prod_right'
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn w), mul_comm Cφ]
      refine mul_le_mul_of_nonneg_left ?_ (hF_nn w)
      have hGi : Integrable (fun x : Space d => hK d (x - w.1) ε * Cφ) volume :=
        ((intHK d hε).comp_sub_right w.1).mul_const Cφ
      calc |∫ x in (Ω : Set (Space d)), hK d (x - w.1) ε * φ (x, w.2)|
          ≤ ∫ x in (Ω : Set (Space d)), |hK d (x - w.1) ε * φ (x, w.2)| := abs_integral_le_integral_abs
        _ ≤ ∫ x in (Ω : Set (Space d)), hK d (x - w.1) ε * Cφ := by
            refine setIntegral_mono_on ?_ hGi.integrableOn Ω.isOpen.measurableSet fun x _ => ?_
            · refine hGi.integrableOn.mono' ?_ (ae_of_all _ fun x => ?_)
              · exact (((mhK_s d ε).comp (continuous_id.sub continuous_const).measurable).aestronglyMeasurable.mul
                  (hφ_cd.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).norm
              · rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hK_nn _ _ _)]
                exact mul_le_mul_of_nonneg_left (hCφ _) (hK_nn _ _ _)
            · rw [abs_mul, abs_of_nonneg (hK_nn _ _ _)]
              exact mul_le_mul_of_nonneg_left (hCφ _) (hK_nn _ _ _)
        _ ≤ ∫ x : Space d, hK d (x - w.1) ε * Cφ :=
            setIntegral_le_integral hGi (ae_of_all _ fun x => mul_nonneg (hK_nn _ _ _) hCφ0)
        _ = Cφ := by
            rw [integral_mul_const, integral_sub_right_eq_self (fun x => hK d x ε) w.1,
              ihK1 d hε, one_mul]
  have hF_slice : ∀ᵐ s ∂volume.restrict (Ioo 0 T), Integrable (fun y : Space d => F (y, s)) volume := by
    have h1 : Integrable (fun w : Space d × ℝ => F w) (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod]
    exact ae_restrict_of_ae h1.prod_left_ae
  have hR_prod : Integrable (fun z : Space d × ℝ =>
      (∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)) * φ z)
      ((volume.restrict (Ω : Set (Space d))).prod (volume.restrict (Ioo 0 T))) := by
    have hsm_R : StronglyMeasurable (fun z : Space d × ℝ =>
        (∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)) * φ z) := by
      have hpm : Measurable (fun p : (Space d × ℝ) × Space d =>
          hK d (p.1.1 - p.2) ε * F (p.2, p.1.2)) :=
        ((mhK_s d ε).comp ((continuous_fst.comp continuous_fst).sub continuous_snd).measurable).mul
          (hF_m.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).measurable)
      exact hpm.stronglyMeasurable.integral_prod_right'.mul hφ_cd.continuous.stronglyMeasurable
    refine (integrable_prod_iff' hsm_R.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hF_slice] with s hs
      have hdom_x : IntegrableOn (fun x : Space d => (M0 * ∫ y, F (y, s)) * |φ (x, s)|) (Ω : Set (Space d)) volume :=
        (((hφ_cd.continuous.comp (continuous_id.prodMk continuous_const)).abs.integrable_of_hasCompactSupport
          (hcs_sl hφ_cs s).abs).const_mul _).integrableOn
      refine hdom_x.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact (((mhK_s d ε).comp (continuous_fst.sub continuous_snd).measurable).mul
          (hF_m.comp (continuous_snd.prodMk continuous_const).measurable)).aestronglyMeasurable.integral_prod_right'.mul
          (hφ_cd.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_of_nonneg (integral_nonneg fun y => mul_nonneg (hK_nn _ _ _) (hF_nn _)),
          ← integral_const_mul]
        refine integral_mono ?_ (hs.const_mul M0) fun y =>
          mul_le_mul_of_nonneg_right (hG_le _ le_rfl) (hF_nn _)
        exact (hs.const_mul M0).mono'
          (((mhK_s d ε).comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable.mul
            hs.aestronglyMeasurable)
          (ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _ _ _) (hF_nn _))]
            exact mul_le_mul_of_nonneg_right (hG_le _ le_rfl) (hF_nn _))
    · have hs_int : IntegrableOn (fun s : ℝ => Cφ * ∫ y : Space d, F (y, s)) (Ioo 0 T) volume := by
        have h1 : Integrable (fun w : Space d × ℝ => F w) (volume.prod volume) := by
          rwa [← Measure.volume_eq_prod]
        exact (h1.integral_prod_right.const_mul Cφ).integrableOn
      refine hs_int.mono' hsm_R.norm.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards [hF_slice] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hxy_int : Integrable (fun p : Space d × Space d => hK d (p.1 - p.2) ε * F (p.2, s))
          ((volume.restrict (Ω : Set (Space d))).prod volume) := by
        have h1 : Integrable (fun p : Space d × Space d => hK d (p.1 - p.2) ε * F (p.2, s))
            (volume.prod volume) := by
          have hmeas : AEStronglyMeasurable (fun p : Space d × Space d =>
              hK d (p.1 - p.2) ε * F (p.2, s)) (volume.prod volume) :=
            (((mhK_s d ε).comp (continuous_fst.sub continuous_snd).measurable).mul
              (hF_m.comp (continuous_snd.prodMk continuous_const).measurable)).aestronglyMeasurable
          refine (integrable_prod_iff' hmeas).mpr ⟨ae_of_all _ fun y => by
            dsimp only; exact ((intHK d hε).comp_sub_right y).mul_const (F (y, s)), ?_⟩
          simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn _ _ _),
            abs_of_nonneg (hF_nn _), integral_mul_const,
            integral_sub_right_eq_self (fun x => hK d x ε),
            ihK1 d hε, one_mul]
          exact hs
        exact h1.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
      calc ∫ x in (Ω : Set (Space d)), ‖(∫ y, hK d (x - y) ε * F (y, s)) * φ (x, s)‖
          ≤ ∫ x in (Ω : Set (Space d)), (∫ y, hK d (x - y) ε * F (y, s)) * Cφ := by
            refine setIntegral_mono_on ?_ (hxy_int.integral_prod_left.mul_const Cφ) Ω.isOpen.measurableSet fun x _ => ?_
            · refine (hxy_int.integral_prod_left.mul_const Cφ).mono' ?_ (ae_of_all _ fun x => ?_)
              · exact ((((mhK_s d ε).comp (continuous_fst.sub continuous_snd).measurable).mul
                  (hF_m.comp (continuous_snd.prodMk continuous_const).measurable)).aestronglyMeasurable.integral_prod_right'.mul
                  (hφ_cd.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).norm
              · rw [norm_norm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (integral_nonneg fun y => mul_nonneg (hK_nn _ _ _) (hF_nn _))]
                exact mul_le_mul_of_nonneg_left (hCφ _)
                  (integral_nonneg fun y => mul_nonneg (hK_nn _ _ _) (hF_nn _))
            · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (integral_nonneg fun y => mul_nonneg (hK_nn _ _ _) (hF_nn _))]
              exact mul_le_mul_of_nonneg_left (hCφ _)
                (integral_nonneg fun y => mul_nonneg (hK_nn _ _ _) (hF_nn _))
        _ = Cφ * ∫ x in (Ω : Set (Space d)), ∫ y, hK d (x - y) ε * F (y, s) := by
            rw [integral_mul_const, mul_comm]
        _ = Cφ * ∫ y, (∫ x in (Ω : Set (Space d)), hK d (x - y) ε) * F (y, s) := by
            rw [integral_integral_swap hxy_int]
            congr 1; refine integral_congr_ae (ae_of_all _ fun y => integral_mul_const _ _)
        _ ≤ Cφ * ∫ y, F (y, s) := by
            refine mul_le_mul_of_nonneg_left ?_ hCφ0
            refine integral_mono (hxy_int.integral_prod_right.congr (ae_of_all _ fun y => by dsimp only; exact integral_mul_const _ _))
              hs fun y => ?_
            have hle1 : ∫ x in (Ω : Set (Space d)), hK d (x - y) ε ≤ 1 := by
              calc ∫ x in (Ω : Set (Space d)), hK d (x - y) ε
                  ≤ ∫ x : Space d, hK d (x - y) ε :=
                    setIntegral_le_integral
                      ((intHK d hε).comp_sub_right y)
                      (ae_of_all _ fun x => hK_nn _ _ _)
                _ = 1 := by rw [integral_sub_right_eq_self (fun x => hK d x ε) y,
                    ihK1 d hε]
            calc (∫ x in (Ω : Set (Space d)), hK d (x - y) ε) * F (y, s)
                ≤ 1 * F (y, s) := mul_le_mul_of_nonneg_right hle1 (hF_nn _)
              _ = F (y, s) := one_mul _
  have hL_prod : Integrable (fun w : Space d × ℝ =>
      F w * ∫ x in (Ω : Set (Space d)), hK d (x - w.1) ε * φ (x, w.2))
      ((volume.restrict (Ω : Set (Space d))).prod (volume.restrict (Ioo 0 T))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  change ∫ w in (Ω : Set (Space d)) ×ˢ Ioo 0 T, _ = ∫ z in (Ω : Set (Space d)) ×ˢ Ioo 0 T, _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ hL_prod, integral_prod_symm _ hR_prod]
  refine integral_congr_ae ?_
  filter_upwards [hF_slice, ae_restrict_mem measurableSet_Ioo] with s hs _
  have hsupp_y : ∀ y : Space d, y ∉ (Ω : Set (Space d)) →
      F (y, s) * ∫ x in (Ω : Set (Space d)), hK d (x - y) ε * φ (x, s) = 0 := fun y hy => by
    rw [hF_supp (y, s) (fun h => hy h.1), zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_y]
  have hφs_int : IntegrableOn (fun x : Space d => |φ (x, s)|) (Ω : Set (Space d)) volume :=
    ((hφ_cd.continuous.comp (continuous_id.prodMk continuous_const)).abs.integrable_of_hasCompactSupport
      (hcs_sl hφ_cs s).abs).integrableOn
  have hswap_xy : Integrable (fun p : Space d × Space d =>
      F (p.2, s) * (hK d (p.1 - p.2) ε * φ (p.1, s)))
      ((volume.restrict (Ω : Set (Space d))).prod volume) := by
    refine ((hφs_int.const_mul M0).mul_prod hs).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((hF_m.comp (continuous_snd.prodMk continuous_const).measurable).aestronglyMeasurable).mul
        (((mhK_s d ε).comp (continuous_fst.sub continuous_snd).measurable).aestronglyMeasurable.mul
          (hφ_cd.continuous.comp (continuous_fst.prodMk continuous_const)).aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hF_nn _),
        abs_of_nonneg (hK_nn _ _ _), mul_comm (F _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hG_le _ le_rfl) (abs_nonneg _)) (hF_nn _)
  have hL_rew : ∫ y : Space d, F (y, s) * ∫ x in (Ω : Set (Space d)), hK d (x - y) ε * φ (x, s) =
      ∫ y : Space d, ∫ x in (Ω : Set (Space d)), F (y, s) * (hK d (x - y) ε * φ (x, s)) :=
    integral_congr_ae (ae_of_all _ fun y => (integral_const_mul _ _).symm)
  rw [hL_rew, ← integral_integral_swap hswap_xy]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ => ?_
  rw [← integral_mul_const (φ (x, s))]
  refine integral_congr_ae (ae_of_all _ fun y => by ring)
theorem vE_wh {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Space d)} {T ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume)
    (hF_supp : ∀ w, w ∉ (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) → F w = 0)
    (φ : 𝓓(beforeFinalTime Ω T, ℝ)) :
    ∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)),
        (inner ℝ (gradVEps d ε F₀ F z) (dx φ z) - vEps d ε F₀ F z * dt φ z) =
      (∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)),
        (∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)) * φ z) +
      ∫ x in (Ω : Set (Space d)), (∫ y : Space d, hK d (x - y) ε * F₀ y) * φ (x, 0) := by
  obtain ⟨hint0, hI0⟩ := vEi_wh hd hT hε hF₀_m hF₀_nn hF₀_int φ
  obtain ⟨hint1, hI1⟩ := vEd_wh hd hT hε hF_m hF_nn hF_int hF_supp φ
  have hsplit : ∀ z ∈ (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)),
      inner ℝ (gradVEps d ε F₀ F z) (dx φ z) - vEps d ε F₀ F z * dt φ z =
      (inner ℝ (∫ y, F₀ y • ghK d (z.1 - y) (z.2 + ε)) (dx φ z) -
        (∫ y, hK d (z.1 - y) (z.2 + ε) * F₀ y) * dt φ z) +
      (inner ℝ (∫ w, indicator {w : Space d × ℝ | w.2 < z.2}
          (fun w => F w • ghK d (z.1 - w.1) (z.2 - w.2 + ε)) w) (dx φ z) -
        (∫ w, indicator {w : Space d × ℝ | w.2 < z.2}
          (fun w => hK d (z.1 - w.1) (z.2 - w.2 + ε) * F w) w) * dt φ z) := by
    intro z _; unfold gradVEps vEps; rw [inner_add_left, add_mul]; ring
  rw [setIntegral_congr_fun (OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet hsplit,
    integral_add hint0 hint1, hI0, hI1, add_comm]
lemma vE_hCvF (d : ℕ) {T ε : ℝ} (_hT : 0 < T) (hε : 0 < ε)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume)
    (x : Space d) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    vEps d ε F₀ F (x, t) = ∫ y : Space d, hK d (x - y) ε * vFree d F₀ F (y, t) := by
  have ht0 : 0 < t := ht.1
  have hM0 : ∀ u : Space d, hK d u ε ≤ (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) := fun u =>
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hKE_le d u hε)
  have hP0_int : Integrable (fun p : Space d × Space d =>
      hK d (x - p.1) ε * (hK d (p.1 - p.2) t * F₀ p.2)) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : Space d × Space d =>
        hK d (x - p.1) ε * (hK d (p.1 - p.2) t * F₀ p.2)) (volume.prod volume) :=
      (((mhK_s d ε).comp (measurable_const.sub measurable_fst)).mul
        (((mhK_s d t).comp (measurable_fst.sub measurable_snd)).mul
          (hF₀_m.comp measurable_snd))).aestronglyMeasurable
    refine (integrable_prod_iff' hmeas).mpr ⟨ae_of_all _ fun u => ?_, ?_⟩
    · have hmu : Measurable (fun y : Space d => hK d (x - y) ε * (hK d (y - u) t * F₀ u)) :=
        ((mhK_s d ε).comp (measurable_const.sub measurable_id)).mul
          (((mhK_s d t).comp (measurable_id.sub measurable_const)).mul measurable_const)
      refine (((intHK d ht0).comp_sub_right u).const_mul
        ((4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * F₀ u)).mono' hmu.aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _ _ _)
        (mul_nonneg (hK_nn _ _ _) (hF₀_nn u)))]
      calc hK d (x - y) ε * (hK d (y - u) t * F₀ u)
          ≤ (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * (hK d (y - u) t * F₀ u) :=
            mul_le_mul_of_nonneg_right (hM0 _) (mul_nonneg (hK_nn _ _ _) (hF₀_nn u))
        _ = (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * F₀ u * hK d (y - u) t := by ring
    · have hnorm_eq : ∀ u : Space d,
          ∫ y : Space d, ‖hK d (x - y) ε * (hK d (y - u) t * F₀ u)‖ =
          hK d (x - u) (t + ε) * F₀ u := fun u => by
        have hrew : (fun y : Space d => ‖hK d (x - y) ε * (hK d (y - u) t * F₀ u)‖) =
            fun y => (hK d (x - y) ε * hK d (y - u) t) * F₀ u := by
          funext y
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _ _ _)
            (mul_nonneg (hK_nn _ _ _) (hF₀_nn u)))]; ring
        rw [hrew, integral_mul_const, hK_sg d x u hε ht0]
      simp_rw [hnorm_eq]
      have hmt : Measurable (fun u : Space d => hK d (x - u) (t + ε) * F₀ u) :=
        ((mhK_s d (t + ε)).comp (measurable_const.sub measurable_id)).mul hF₀_m
      refine (hF₀_int.const_mul ((4 * Real.pi * (t + ε)) ^ (-(d : ℝ) / 2))).mono'
        hmt.aestronglyMeasurable
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _ _ _) (hF₀_nn u))]
      exact mul_le_mul_of_nonneg_right
        ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hKE_le d (x - u) (by linarith)))
        (hF₀_nn u)
  have hP1_int : Integrable (fun p : Space d × (Space d × ℝ) =>
      hK d (x - p.1) ε * (hK d (p.1 - p.2.1) (t - p.2.2) * F p.2)) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : Space d × (Space d × ℝ) =>
        hK d (x - p.1) ε * (hK d (p.1 - p.2.1) (t - p.2.2) * F p.2)) (volume.prod volume) :=
      (((mhK_s d ε).comp (measurable_const.sub measurable_fst)).mul
        (((mhK d).comp
          ((measurable_fst.sub (measurable_fst.comp measurable_snd)).prodMk
            (measurable_const.sub (measurable_snd.comp measurable_snd)))).mul
          (hF_m.comp measurable_snd))).aestronglyMeasurable
    refine (integrable_prod_iff' hmeas).mpr ⟨ae_of_all _ fun w => ?_, ?_⟩
    · by_cases hw : w.2 < t
      · have htw : 0 < t - w.2 := by linarith
        have hmw : Measurable (fun y : Space d =>
            hK d (x - y) ε * (hK d (y - w.1) (t - w.2) * F w)) :=
          ((mhK_s d ε).comp (measurable_const.sub measurable_id)).mul
            (((mhK_s d (t - w.2)).comp (measurable_id.sub measurable_const)).mul
              measurable_const)
        refine (((intHK d htw).comp_sub_right w.1).const_mul
          ((4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * F w)).mono' hmw.aestronglyMeasurable
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _ _ _)
          (mul_nonneg (hK_nn _ _ _) (hF_nn w)))]
        calc hK d (x - y) ε * (hK d (y - w.1) (t - w.2) * F w)
            ≤ (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * (hK d (y - w.1) (t - w.2) * F w) :=
              mul_le_mul_of_nonneg_right (hM0 _) (mul_nonneg (hK_nn _ _ _) (hF_nn w))
          _ = (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * F w * hK d (y - w.1) (t - w.2) := by ring
      · have h0 : ∀ y, hK d (x - y) ε * (hK d (y - w.1) (t - w.2) * F w) = 0 := fun y => by
          rw [hK_le0 d (y - w.1) (show t - w.2 ≤ 0 by linarith), zero_mul, mul_zero]
        simp [h0]
    · have hnorm_eq : ∀ w : Space d × ℝ,
          ∫ y : Space d, ‖hK d (x - y) ε * (hK d (y - w.1) (t - w.2) * F w)‖ =
          indicator {w : Space d × ℝ | w.2 < t} (fun w => hK d (x - w.1) (t - w.2 + ε) * F w) w := fun w => by
        by_cases hw : w.2 < t
        · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < t}) hw]
          have hrew : (fun y : Space d => ‖hK d (x - y) ε * (hK d (y - w.1) (t - w.2) * F w)‖) =
              fun y => (hK d (x - y) ε * hK d (y - w.1) (t - w.2)) * F w := by
            funext y
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _ _ _)
              (mul_nonneg (hK_nn _ _ _) (hF_nn w)))]; ring
          rw [hrew, integral_mul_const, hK_sg d x w.1 hε (by linarith)]
        · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < t}) hw]
          have h0 : ∀ y, ‖hK d (x - y) ε * (hK d (y - w.1) (t - w.2) * F w)‖ = 0 := fun y => by
            rw [hK_le0 d (y - w.1) (show t - w.2 ≤ 0 by linarith), zero_mul, mul_zero, norm_zero]
          simp [h0]
      simp_rw [hnorm_eq]
      have hm_lt : MeasurableSet {w : Space d × ℝ | w.2 < t} := measurableSet_lt measurable_snd measurable_const
      have hm_ind : Measurable (fun w : Space d × ℝ => indicator {w : Space d × ℝ | w.2 < t}
          (fun w => hK d (x - w.1) (t - w.2 + ε) * F w) w) :=
        (((mhK d).comp
          ((measurable_const.sub measurable_fst).prodMk
            ((measurable_const.sub measurable_snd).add measurable_const))).mul hF_m).indicator hm_lt
      refine (hF_int.const_mul ((4 * Real.pi * ε) ^ (-(d : ℝ) / 2))).mono' hm_ind.aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      by_cases hw : w.2 < t
      · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < t}) hw, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hK_nn _ _ _) (hF_nn w))]
        have hτ : ε ≤ t - w.2 + ε := by linarith
        have hG_le : hK d (x - w.1) (t - w.2 + ε) ≤ (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) :=
          ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hKE_le d _ (by linarith))).trans
            (Real.rpow_le_rpow_of_nonpos (by positivity)
              (mul_le_mul_of_nonneg_left hτ (by positivity)) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
        exact mul_le_mul_of_nonneg_right hG_le (hF_nn w)
      · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < t}) hw, norm_zero]; exact mul_nonneg (by positivity) (hF_nn w)
  have hS0 : ∫ y : Space d, hK d (x - y) ε * (∫ u : Space d, hK d (y - u) t * F₀ u) =
      ∫ u : Space d, hK d (x - u) (t + ε) * F₀ u := by
    have h1 : ∫ y, hK d (x - y) ε * (∫ u, hK d (y - u) t * F₀ u) =
        ∫ y, ∫ u, hK d (x - y) ε * (hK d (y - u) t * F₀ u) :=
      integral_congr_ae (ae_of_all _ fun y => (integral_const_mul _ _).symm)
    rw [h1, integral_integral_swap hP0_int]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    have hrew : (fun y => hK d (x - y) ε * (hK d (y - u) t * F₀ u)) =
        fun y => (hK d (x - y) ε * hK d (y - u) t) * F₀ u := by funext y; ring
    rw [hrew, integral_mul_const, hK_sg d x u hε ht0]
  have hS1 : ∫ y : Space d, hK d (x - y) ε * (∫ w : Space d × ℝ, hK d (y - w.1) (t - w.2) * F w) =
      ∫ w : Space d × ℝ, indicator {w : Space d × ℝ | w.2 < t}
        (fun w => hK d (x - w.1) (t - w.2 + ε) * F w) w := by
    have h1 : ∫ y, hK d (x - y) ε * (∫ w, hK d (y - w.1) (t - w.2) * F w) =
        ∫ y, ∫ w, hK d (x - y) ε * (hK d (y - w.1) (t - w.2) * F w) :=
      integral_congr_ae (ae_of_all _ fun y => (integral_const_mul _ _).symm)
    rw [h1, integral_integral_swap hP1_int]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    by_cases hw : w.2 < t
    · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < t}) hw]
      have hrew : (fun y => hK d (x - y) ε * (hK d (y - w.1) (t - w.2) * F w)) =
          fun y => (hK d (x - y) ε * hK d (y - w.1) (t - w.2)) * F w := by funext y; ring
      rw [hrew, integral_mul_const, hK_sg d x w.1 hε (by linarith)]
    · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < t}) hw]
      have h0 : ∀ y, hK d (x - y) ε * (hK d (y - w.1) (t - w.2) * F w) = 0 := fun y => by
        rw [hK_le0 d (y - w.1) (show t - w.2 ≤ 0 by linarith), zero_mul, mul_zero]
      simp [h0]
  unfold vEps vFree
  simp_rw [mul_add]
  rw [integral_add
      (hP0_int.integral_prod_left.congr (ae_of_all _ fun y => by dsimp only; exact integral_const_mul _ _))
      (hP1_int.integral_prod_left.congr (ae_of_all _ fun y => by dsimp only; exact integral_const_mul _ _)),
    hS0, hS1]
lemma vF_si (d : ℕ) {T : ℝ} (_hT : 0 < T)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Integrable (fun x : Space d => vFree d F₀ F (x, t)) volume ∧
    ∫ x : Space d, vFree d F₀ F (x, t) ≤ (∫ y, F₀ y) + ∫ w, F w := by
  have ht0 : 0 < t := ht.1
  have hI0 : Integrable (fun p : Space d × Space d => hK d (p.1 - p.2) t * F₀ p.2) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : Space d × Space d => hK d (p.1 - p.2) t * F₀ p.2)
        (volume.prod volume) :=
      (((mhK_s d t).comp (measurable_fst.sub measurable_snd)).mul
        (hF₀_m.comp measurable_snd)).aestronglyMeasurable
    refine (integrable_prod_iff' hmeas).mpr ⟨ae_of_all _ fun y =>
      ((intHK d ht0).comp_sub_right y).mul_const (F₀ y), ?_⟩
    simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn _ _ _),
      abs_of_nonneg (hF₀_nn _), integral_mul_const,
      integral_sub_right_eq_self (fun x => hK d x t),
      ihK1 d ht0, one_mul]
    exact hF₀_int
  have hI1 : Integrable (fun p : Space d × (Space d × ℝ) =>
      hK d (p.1 - p.2.1) (t - p.2.2) * F p.2) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : Space d × (Space d × ℝ) =>
        hK d (p.1 - p.2.1) (t - p.2.2) * F p.2) (volume.prod volume) :=
      (((mhK d).comp
        ((measurable_fst.sub (measurable_fst.comp measurable_snd)).prodMk
          (measurable_const.sub (measurable_snd.comp measurable_snd)))).mul
        (hF_m.comp measurable_snd)).aestronglyMeasurable
    refine (integrable_prod_iff' hmeas).mpr ⟨ae_of_all _ fun w => ?_, ?_⟩
    · by_cases hw : w.2 < t
      · have htw : 0 < t - w.2 := by linarith
        exact ((intHK d htw).comp_sub_right w.1).mul_const (F w)
      · have h0 : ∀ x, hK d (x - w.1) (t - w.2) * F w = 0 := fun x => by
          rw [hK_le0 d _ (by linarith), zero_mul]
        simp [h0]
    · have hnorm_le : ∀ w : Space d × ℝ,
          ∫ x : Space d, ‖hK d (x - w.1) (t - w.2) * F w‖ =
          indicator {w : Space d × ℝ | w.2 < t} F w := fun w => by
        by_cases hw : w.2 < t
        · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < t}) hw]
          simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn _ _ _),
            abs_of_nonneg (hF_nn w)]
          rw [integral_mul_const, integral_sub_right_eq_self (fun x => hK d x (t - w.2)) w.1,
            ihK1 d (by linarith), one_mul]
        · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < t}) hw]
          have h0 : ∀ x, ‖hK d (x - w.1) (t - w.2) * F w‖ = 0 := fun x => by
            rw [hK_le0 d _ (by linarith), zero_mul, norm_zero]
          simp [h0]
      simp_rw [hnorm_le]
      exact hF_int.indicator (measurableSet_lt measurable_snd measurable_const)
  refine ⟨hI0.integral_prod_left.add hI1.integral_prod_left, ?_⟩
  unfold vFree
  rw [integral_add hI0.integral_prod_left hI1.integral_prod_left,
    integral_integral_swap hI0,
    integral_integral_swap (f := fun x w => hK d (x - w.1) (t - w.2) * F w) hI1]
  refine add_le_add ?_ ?_
  · have h1 : ∀ y, ∫ x : Space d, hK d (x - y) t * F₀ y = F₀ y := fun y => by
      rw [integral_mul_const, integral_sub_right_eq_self (fun x => hK d x t) y,
        ihK1 d ht0, one_mul]
    simp_rw [h1]; exact le_rfl
  · refine integral_mono hI1.integral_prod_right hF_int fun w => ?_
    by_cases hw : w.2 < t
    · rw [integral_mul_const, integral_sub_right_eq_self (fun x => hK d x (t - w.2)) w.1,
        ihK1 d (by linarith), one_mul]
    · have h0 : ∀ x, hK d (x - w.1) (t - w.2) * F w = 0 := fun x => by
        rw [hK_le0 d _ (by linarith), zero_mul]
      simp [h0, hF_nn w]
lemma ts_vEvF (d : ℕ) {Ω : Opens (Space d)} {T : ℝ} (hT : 0 < T)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume) :
    Tendsto (fun ε : ℝ => ∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)),
        |vEps d ε F₀ F z - vFree d F₀ F z|)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let M : ℝ := 2 * ((∫ y, F₀ y) + ∫ w, F w)
  have hM_nn : 0 ≤ M := mul_nonneg zero_le_two (add_nonneg (integral_nonneg hF₀_nn) (integral_nonneg hF_nn))
  have hm_vE : ∀ ε : ℝ, Measurable (vEps d ε F₀ F) := fun ε => by
    unfold vEps
    have hm1 : Measurable (fun p : (Space d × ℝ) × Space d =>
        hK d (p.1.1 - p.2) (p.1.2 + ε) * F₀ p.2) :=
      ((mhK d).comp
        (((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk
          ((measurable_snd.comp measurable_fst).add measurable_const))).mul (hF₀_m.comp measurable_snd)
    have hm2 : Measurable (fun p : (Space d × ℝ) × (Space d × ℝ) =>
        indicator {w : Space d × ℝ | w.2 < p.1.2}
          (fun w => hK d (p.1.1 - w.1) (p.1.2 - w.2 + ε) * F w) p.2) := by
      have hrew : (fun p : (Space d × ℝ) × (Space d × ℝ) =>
          indicator {w : Space d × ℝ | w.2 < p.1.2}
            (fun w => hK d (p.1.1 - w.1) (p.1.2 - w.2 + ε) * F w) p.2) =
          indicator {p : (Space d × ℝ) × (Space d × ℝ) | p.2.2 < p.1.2}
            (fun p => hK d (p.1.1 - p.2.1) (p.1.2 - p.2.2 + ε) * F p.2) := by
        funext p; by_cases h : p.2.2 < p.1.2 <;> simp [indicator, h]
      rw [hrew]
      exact (((mhK d).comp
        (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).prodMk
          (((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)).add measurable_const))).mul
        (hF_m.comp measurable_snd)).indicator
        (measurableSet_lt (measurable_snd.comp measurable_snd) (measurable_snd.comp measurable_fst))
    exact (hm1.stronglyMeasurable.integral_prod_right').measurable.add
      (hm2.stronglyMeasurable.integral_prod_right').measurable
  have hm_vF : Measurable (vFree d F₀ F) := by
    unfold vFree
    have hm1 : Measurable (fun p : (Space d × ℝ) × Space d =>
        hK d (p.1.1 - p.2) p.1.2 * F₀ p.2) :=
      ((mhK d).comp
        (((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))).mul (hF₀_m.comp measurable_snd)
    have hm2 : Measurable (fun p : (Space d × ℝ) × (Space d × ℝ) =>
        hK d (p.1.1 - p.2.1) (p.1.2 - p.2.2) * F p.2) :=
      ((mhK d).comp
        (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))).mul
        (hF_m.comp measurable_snd)
    exact (hm1.stronglyMeasurable.integral_prod_right').measurable.add
      (hm2.stronglyMeasurable.integral_prod_right').measurable
  have hslice_bd : ∀ {ε : ℝ}, 0 < ε → ∀ {t : ℝ}, t ∈ Ioo 0 T →
      Integrable (fun x : Space d => |vEps d ε F₀ F (x, t) - vFree d F₀ F (x, t)|) volume ∧
      ∫ x : Space d, |vEps d ε F₀ F (x, t) - vFree d F₀ F (x, t)| ≤ M := by
    intro ε hε t ht
    have ⟨hvF_int, hvF_le⟩ := vF_si d hT hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int ht
    have hvF_nn : ∀ x, 0 ≤ vFree d F₀ F (x, t) := fun x =>
      add_nonneg (integral_nonneg fun y => mul_nonneg (hK_nn _ _ _) (hF₀_nn y))
        (integral_nonneg fun w => mul_nonneg (hK_nn _ _ _) (hF_nn w))
    have hvE_eq : ∀ x, vEps d ε F₀ F (x, t) = ∫ y, hK d (x - y) ε * vFree d F₀ F (y, t) := fun x =>
      vE_hCvF d hT hε hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int x ht
    have hprod : Integrable (fun p : Space d × Space d => hK d (p.1 - p.2) ε * vFree d F₀ F (p.2, t))
        (volume.prod volume) := by
      have hm' : AEStronglyMeasurable (fun p : Space d × Space d =>
          hK d (p.1 - p.2) ε * vFree d F₀ F (p.2, t)) (volume.prod volume) :=
        (((mhK_s d ε).comp (measurable_fst.sub measurable_snd)).mul
          (hm_vF.comp (measurable_snd.prodMk measurable_const))).aestronglyMeasurable
      refine (integrable_prod_iff' hm').mpr ⟨ae_of_all _ fun y =>
        ((intHK d hε).comp_sub_right y).mul_const (vFree d F₀ F (y, t)), ?_⟩
      simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn _ _ _),
        abs_of_nonneg (hvF_nn _), integral_mul_const,
        integral_sub_right_eq_self (fun x => hK d x ε),
        ihK1 d hε, one_mul]
      exact hvF_int
    have hvE_int : Integrable (fun x => vEps d ε F₀ F (x, t)) volume := by
      simp_rw [hvE_eq]; exact hprod.integral_prod_left
    have hvE_le : ∫ x, vEps d ε F₀ F (x, t) = ∫ y, vFree d F₀ F (y, t) := by
      simp_rw [hvE_eq]
      rw [integral_integral_swap hprod]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [integral_mul_const, integral_sub_right_eq_self (fun x => hK d x ε) y,
        ihK1 d hε, one_mul]
    have hdiff_int : Integrable (fun x => |vEps d ε F₀ F (x, t) - vFree d F₀ F (x, t)|) volume :=
      (hvE_int.sub hvF_int).abs
    have hsum_int : Integrable (fun x => vEps d ε F₀ F (x, t) + vFree d F₀ F (x, t)) volume :=
      hvE_int.add hvF_int
    refine ⟨hdiff_int, ?_⟩
    calc ∫ x, |vEps d ε F₀ F (x, t) - vFree d F₀ F (x, t)|
        ≤ ∫ x, (vEps d ε F₀ F (x, t) + vFree d F₀ F (x, t)) :=
          integral_mono hdiff_int hsum_int fun x => by
            have h1 := vE_nn d (ε := ε) hF₀_nn hF_nn (x, t)
            have h2 := hvF_nn x
            rw [abs_le]; constructor <;> linarith
      _ = 2 * ∫ y, vFree d F₀ F (y, t) := by rw [integral_add hvE_int hvF_int, hvE_le]; ring
      _ ≤ M := by dsimp only [M]; linarith
  have htop_lim : Tendsto (fun ε : ℝ =>
      ∫ t in Ioo 0 T, ∫ x : Space d, |vEps d ε F₀ F (x, t) - vFree d F₀ F (x, t)|)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hzero : ∫ _ in Ioo 0 T, (0 : ℝ) = 0 := integral_zero _ _
    conv_rhs => rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
      (integrableOn_const (C := M) (s := Ioo 0 T) (μ := volume)
        (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
    · exact eventually_nhdsWithin_of_forall fun ε _ =>
        ((hm_vE ε).sub hm_vF).abs.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun ε hε => ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      exact (hslice_bd hε ht).2
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
      have ⟨hvF_int, _⟩ := vF_si d hT hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int ht
      refine (ts_hC d hvF_int).congr' (eventually_nhdsWithin_of_forall fun ε hε => ?_)
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [vE_hCvF d hT hε hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int x ht]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_lim
    (Filter.Eventually.of_forall fun ε => integral_nonneg fun _ => abs_nonneg _)
    (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  have hprod_int : IntegrableOn (fun z : Space d × ℝ => |vEps d ε F₀ F z - vFree d F₀ F z|)
      (univ ×ˢ Ioo 0 T) volume := by
    unfold IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hm : AEStronglyMeasurable (fun z : Space d × ℝ => |vEps d ε F₀ F z - vFree d F₀ F z|)
        (volume.prod (volume.restrict (Ioo 0 T))) := ((hm_vE ε).sub hm_vF).abs.aestronglyMeasurable
    refine (integrable_prod_iff' hm).mpr ⟨ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => (hslice_bd hε ht).1, ?_⟩
    refine (integrableOn_const (C := M) (s := Ioo 0 T) (μ := volume)
        (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
      (((hm_vE ε).sub hm_vF).abs.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [Real.norm_eq_abs, abs_abs]
    exact (hslice_bd hε ht).2
  have hQsub : (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) ⊆ univ ×ˢ Ioo 0 T :=
    fun z hz => ⟨mem_univ _, hz.2⟩
  have hprod_int' : Integrable (fun z : Space d × ℝ => |vEps d ε F₀ F z - vFree d F₀ F z|)
      (volume.prod (volume.restrict (Ioo 0 T))) := by
    rwa [← Measure.restrict_univ (μ := (volume : Measure (Space d))), Measure.prod_restrict,
      ← Measure.volume_eq_prod]
  calc ∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), |vEps d ε F₀ F z - vFree d F₀ F z|
      ≤ ∫ z in univ ×ˢ Ioo 0 T, |vEps d ε F₀ F z - vFree d F₀ F z| :=
        setIntegral_mono_set hprod_int (ae_of_all _ fun _ => abs_nonneg _) (Filter.Eventually.of_forall hQsub)
    _ = ∫ t in Ioo 0 T, ∫ x : Space d, |vEps d ε F₀ F (x, t) - vFree d F₀ F (x, t)| := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
          integral_prod_symm _ hprod_int']
end MO418304
namespace MO418304
open OMA.S_mo_418304 MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal BigOperators Distributions
lemma tBd_neg {h : ℝ} (hh : 0 < h) (t : ℝ) :
    deriv (tB hh) (-t) = -deriv (tB hh) t := by
  have h1 : HasDerivAt (fun s => tB hh (-s)) (deriv (tB hh) (-t) * (-1)) t :=
    ((tB_cd hh).differentiable (by decide) (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
  have h2 : HasDerivAt (fun s => tB hh (-s)) (deriv (tB hh) t) t := by
    have heq : (fun s => tB hh (-s)) = tB hh := funext (tB_ev hh)
    rw [heq]
    exact ((tB_cd hh).differentiable (by decide) t).hasDerivAt
  have huniq := h1.unique h2
  linarith
lemma tBd_cd {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv (tB hh)) :=
  (contDiff_infty_iff_deriv.mp (tB_cd hh)).2
lemma tBd_cs {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (deriv (tB hh)) := by
  refine HasCompactSupport.of_support_subset_isCompact (tB_cs hh) fun t ht => ?_
  by_contra hnot
  have hev : tB hh =ᶠ[nhds t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hd0 : deriv (tB hh) t = 0 := ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  exact ht hd0
lemma tBd_int {h : ℝ} (hh : 0 < h) :
    Integrable (deriv (tB hh)) volume :=
  (tBd_cd hh).continuous.integrable_of_hasCompactSupport
    (tBd_cs hh)
lemma tBd_bd {h : ℝ} (hh : 0 < h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv (tB hh) t| ≤ M := by
  obtain ⟨M, hM⟩ := (tBd_cd hh).continuous.bounded_above_of_compact_support
    (tBd_cs hh)
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  exact (by simpa [Real.norm_eq_abs] using hM t : |deriv (tB hh) t| ≤ M).trans (le_max_left _ _)
lemma tB_bd {h : ℝ} (hh : 0 < h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |tB hh t| ≤ M := by
  obtain ⟨M, hM⟩ := (tB_cd hh).continuous.bounded_above_of_compact_support
    (tB_cs hh)
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  exact (by simpa [Real.norm_eq_abs] using hM t : |tB hh t| ≤ M).trans (le_max_left _ _)
lemma tM_cd {d : ℕ} {h : ℝ} (hh : 0 < h) {g : Space d × ℝ → ℝ}
    (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_cs : HasCompactSupport g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Space d × ℝ => ∫ r : ℝ, tB hh r * g (z.1, z.2 - r)) := by
  let ι : ℝ → Space d × ℝ := fun r => ((0 : Space d), r)
  have hι_cont : Continuous ι := continuous_const.prodMk continuous_id
  let μ : Measure (Space d × ℝ) := Measure.map ι volume
  let f : Space d × ℝ → ℝ := fun p => tB hh p.2
  have hf_cont : Continuous f := (tB_cd hh).continuous.comp continuous_snd
  have hf_int : Integrable f μ := by
    rw [integrable_map_measure hf_cont.aestronglyMeasurable hι_cont.measurable.aemeasurable]
    exact tB_int hh
  have hconv_cd : ContDiff ℝ (⊤ : ℕ∞) (convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) μ) :=
    hg_cs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf_int.locallyIntegrable hg_cd
  have hconv_eq : convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) μ =
      fun z : Space d × ℝ => ∫ r : ℝ, tB hh r * g (z.1, z.2 - r) := by
    funext z
    dsimp only [convolution_def, μ]
    have hcont_z : Continuous (fun p : Space d × ℝ =>
        (ContinuousLinearMap.lsmul ℝ ℝ (f p)) (g (z - p))) := by
      have : (fun p : Space d × ℝ => (ContinuousLinearMap.lsmul ℝ ℝ (f p)) (g (z - p))) =
          fun p => f p * g (z - p) := by funext p; simp
      rw [this]
      exact hf_cont.mul (hg_cd.continuous.comp (continuous_const.sub continuous_id))
    rw [integral_map hι_cont.measurable.aemeasurable hcont_z.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    have hz : z - (0, r) = (z.1, z.2 - r) := Prod.ext (sub_zero _) rfl
    simp [f, ι, hz]
  rwa [hconv_eq] at hconv_cd
noncomputable def tMT {d : ℕ} {Ω : Opens (Space d)} {T h : ℝ}
    (hh : 0 < h) (_h2h : 2 * h < T) (ψ : 𝓓(beforeFinalTime Ω (T - 2 * h), ℝ)) :
    𝓓(beforeFinalTime Ω T, ℝ) := by
  let φ_fun : Space d × ℝ → ℝ := fun z => ∫ r : ℝ, tB hh r * ψ (z.1, z.2 - r)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) φ_fun :=
    tM_cd hh ψ.contDiff ψ.hasCompactSupport
  have hK1 : IsCompact (Prod.fst '' tsupport (ψ : Space d × ℝ → ℝ)) :=
    ψ.hasCompactSupport.image continuous_fst
  have hK2 : IsCompact (Prod.snd '' tsupport (ψ : Space d × ℝ → ℝ)) :=
    ψ.hasCompactSupport.image continuous_snd
  have hK_exists : ∃ K : Set (Space d × ℝ), IsCompact K ∧ K ⊆ (beforeFinalTime Ω T : Set (Space d × ℝ)) ∧
      Function.support φ_fun ⊆ K := by
    by_cases hne : (tsupport (ψ : Space d × ℝ → ℝ)).Nonempty
    · have hK2_ne : (Prod.snd '' tsupport (ψ : Space d × ℝ → ℝ)).Nonempty := hne.image Prod.snd
      obtain ⟨a, _, ha_min⟩ := hK2.exists_isMinOn hK2_ne continuousOn_id
      obtain ⟨b, hb_mem, hb_max⟩ := hK2.exists_isMaxOn hK2_ne continuousOn_id
      have hb_lt : b < T - 2 * h := by
        rcases hb_mem with ⟨z, hz, rfl⟩
        exact (ψ.tsupport_subset hz).2
      let K : Set (Space d × ℝ) := (Prod.fst '' tsupport (ψ : Space d × ℝ → ℝ)) ×ˢ Icc (a - h) (b + h)
      refine ⟨K, hK1.prod isCompact_Icc, ?_, ?_⟩
      · rintro ⟨x, t⟩ ⟨⟨z, hz, rfl⟩, _, ht_le⟩
        refine ⟨(ψ.tsupport_subset hz).1, ?_⟩
        change t < T
        linarith
      · rintro ⟨x, t⟩ hsupp
        refine ⟨?_, ?_, ?_⟩
        · by_contra hx
          have h0 : ∀ r : ℝ, tB hh r * ψ (x, t - r) = 0 := fun r => by
            have hnot : (x, t - r) ∉ tsupport (ψ : Space d × ℝ → ℝ) := fun hmem =>
              hx ⟨(x, t - r), hmem, rfl⟩
            rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
          exact hsupp (by simp [φ_fun, h0])
        · by_contra hlt
          push Not at hlt
          dsimp only at hlt
          have h0 : ∀ r : ℝ, tB hh r * ψ (x, t - r) = 0 := fun r => by
            by_cases hr : h ≤ |r|
            · rw [tB_z hh hr, zero_mul]
            · push Not at hr
              have hnot : (x, t - r) ∉ tsupport (ψ : Space d × ℝ → ℝ) := fun hmem => by
                have hge : a ≤ t - r := ha_min ⟨(x, t - r), hmem, rfl⟩
                have hr_gt : -h < r := (abs_lt.mp hr).1
                linarith
              rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
          exact hsupp (by simp [φ_fun, h0])
        · by_contra hgt
          push Not at hgt
          dsimp only at hgt
          have h0 : ∀ r : ℝ, tB hh r * ψ (x, t - r) = 0 := fun r => by
            by_cases hr : h ≤ |r|
            · rw [tB_z hh hr, zero_mul]
            · push Not at hr
              have hnot : (x, t - r) ∉ tsupport (ψ : Space d × ℝ → ℝ) := fun hmem => by
                have hle : t - r ≤ b := hb_max ⟨(x, t - r), hmem, rfl⟩
                have hr_lt : r < h := (abs_lt.mp hr).2
                linarith
              rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
          exact hsupp (by simp [φ_fun, h0])
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨∅, isCompact_empty, empty_subset _, ?_⟩
      intro z hz
      have h0 : ∀ r : ℝ, tB hh r * ψ (z.1, z.2 - r) = 0 := fun r => by
        have hnot : (z.1, z.2 - r) ∉ tsupport (ψ : Space d × ℝ → ℝ) := by rw [hne]; exact notMem_empty _
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
      exact hz (by simp [φ_fun, h0])
  exact TestFunction.mk φ_fun hcd
    (by obtain ⟨K, hK_comp, _, hsupp_sub⟩ := hK_exists
        exact HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_sub)
    (by obtain ⟨K, hK_comp, hK_sub, hsupp_sub⟩ := hK_exists
        exact (closure_minimal hsupp_sub hK_comp.isClosed).trans hK_sub)
lemma tMT_ap {d : ℕ} {Ω : Opens (Space d)} {T h : ℝ}
    (hh : 0 < h) (h2h : 2 * h < T) (ψ : 𝓓(beforeFinalTime Ω (T - 2 * h), ℝ)) (z : Space d × ℝ) :
    tMT hh h2h ψ z = ∫ s : ℝ, tB hh (z.2 - s) * ψ (z.1, s) := by
  change ∫ r : ℝ, tB hh r * ψ (z.1, z.2 - r) = ∫ s : ℝ, tB hh (z.2 - s) * ψ (z.1, s)
  rw [← integral_sub_left_eq_self (fun r => tB hh r * ψ (z.1, z.2 - r)) volume z.2]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [sub_sub_cancel]
lemma dx_tMT {d : ℕ} {Ω : Opens (Space d)} {T h : ℝ}
    (hh : 0 < h) (h2h : 2 * h < T) (ψ : 𝓓(beforeFinalTime Ω (T - 2 * h), ℝ)) (z : Space d × ℝ) :
    dx (tMT hh h2h ψ) z = ∫ s : ℝ, tB hh (z.2 - s) • dx ψ (z.1, s) := by
  have hdx_cont := dx_c ψ
  have hdx_cs := dx_cs ψ
  obtain ⟨M0, hM0⟩ := hdx_cont.bounded_above_of_compact_support hdx_cs
  let M : ℝ := max M0 0
  have hM : ∀ w : Space d × ℝ, ‖dx ψ w‖ ≤ M := fun w => (hM0 w).trans (le_max_left _ _)
  have hφ_eq : (fun x : Space d => (tMT hh h2h ψ : Space d × ℝ → ℝ) (x, z.2)) =
      fun x => ∫ r : ℝ, tB hh r * ψ (x, z.2 - r) := rfl
  have hint_g : Integrable (fun r : ℝ => tB hh r • dx ψ (z.1, z.2 - r)) volume := by
    refine ((tB_int hh).const_mul M).mono' ?_ (ae_of_all _ fun r => ?_)
    · exact ((tB_cd hh).continuous.smul
        (hdx_cont.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tB_nn hh r), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (tB_nn hh r)
  have hfd : HasFDerivAt (fun x : Space d => ∫ r : ℝ, tB hh r * ψ (x, z.2 - r))
      (∫ r : ℝ, InnerProductSpace.toDual ℝ (Space d) (tB hh r • dx ψ (z.1, z.2 - r))) z.1 := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun x r => tB hh r * ψ (x, z.2 - r))
      (F' := fun x r => InnerProductSpace.toDual ℝ (Space d) (tB hh r • dx ψ (x, z.2 - r)))
      (bound := fun r => M * tB hh r)
      (s := univ) univ_mem ?_ ?_ ?_ ?_ ((tB_int hh).const_mul M) ?_
    · exact Filter.Eventually.of_forall fun x =>
        ((tB_cd hh).continuous.mul
          (ψ.contDiff.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable
    · obtain ⟨C0, hC0⟩ := ψ.contDiff.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
      let C : ℝ := max C0 0
      refine ((tB_int hh).const_mul C).mono'
        (((tB_cd hh).continuous.mul
          (ψ.contDiff.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable)
        (ae_of_all _ fun r => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tB_nn hh r), mul_comm C]
      exact mul_le_mul_of_nonneg_left
        ((by simpa [Real.norm_eq_abs] using hC0 (z.1, z.2 - r) : |ψ (z.1, z.2 - r)| ≤ C0).trans (le_max_left _ _))
        (tB_nn hh r)
    · exact ((InnerProductSpace.toDual ℝ (Space d)).continuous.comp
        ((tB_cd hh).continuous.smul
          (hdx_cont.comp (continuous_const.prodMk (continuous_const.sub continuous_id))))).aestronglyMeasurable
    · refine ae_of_all _ fun r x _ => ?_
      rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (tB_nn hh r), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _) (tB_nn hh r)
    · refine ae_of_all _ fun r x _ => ?_
      have hψ_diff : DifferentiableAt ℝ (fun x' => ψ (x', z.2 - r)) x :=
        (ψ.contDiff.comp (contDiff_id.prodMk contDiff_const)).differentiable (by decide) x
      have hf := hasGradientAt_iff_hasFDerivAt.mp hψ_diff.hasGradientAt
      refine (hf.const_mul (tB hh r)).congr_fderiv ?_
      ext v; simp [dx]
  have hcomm : (∫ r : ℝ, InnerProductSpace.toDual ℝ (Space d) (tB hh r • dx ψ (z.1, z.2 - r))) =
      InnerProductSpace.toDual ℝ (Space d) (∫ r : ℝ, tB hh r • dx ψ (z.1, z.2 - r)) := by
    change (∫ r : ℝ, (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap
        (tB hh r • dx ψ (z.1, z.2 - r))) =
      (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap
        (∫ r : ℝ, tB hh r • dx ψ (z.1, z.2 - r))
    exact (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap.integral_comp_comm hint_g
  have hgrad : dx (tMT hh h2h ψ) z = ∫ r : ℝ, tB hh r • dx ψ (z.1, z.2 - r) := by
    unfold dx
    rw [hφ_eq]
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv hcomm)).gradient
  rw [hgrad, ← integral_sub_left_eq_self (fun r => tB hh r • dx ψ (z.1, z.2 - r)) volume z.2]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [sub_sub_cancel]
lemma dt_tMT {d : ℕ} {Ω : Opens (Space d)} {T h : ℝ}
    (hh : 0 < h) (h2h : 2 * h < T) (ψ : 𝓓(beforeFinalTime Ω (T - 2 * h), ℝ)) (z : Space d × ℝ) :
    dt (tMT hh h2h ψ) z = -∫ s : ℝ, deriv (tB hh) (s - z.2) * ψ (z.1, s) := by
  have hφ_eq : (fun t : ℝ => (tMT hh h2h ψ : Space d × ℝ → ℝ) (z.1, t)) =
      fun t => ∫ s : ℝ, tB hh (t - s) * ψ (z.1, s) := by
    funext t; exact tMT_ap hh h2h ψ (z.1, t)
  obtain ⟨Md, _, hMd⟩ := tBd_bd hh
  have hψ_slice_cs : HasCompactSupport (fun s : ℝ => ψ (z.1, s)) := by
    refine HasCompactSupport.of_support_subset_isCompact (ψ.hasCompactSupport.image continuous_snd) fun s hs => ?_
    exact ⟨(z.1, s), subset_tsupport _ hs, rfl⟩
  have hψ_slice_int : Integrable (fun s : ℝ => |ψ (z.1, s)|) volume :=
    (ψ.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).abs.integrable_of_hasCompactSupport
      hψ_slice_cs.abs
  have hd : HasDerivAt (fun t : ℝ => ∫ s : ℝ, tB hh (t - s) * ψ (z.1, s))
      (∫ s : ℝ, deriv (tB hh) (z.2 - s) * ψ (z.1, s)) z.2 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (F := fun t s => tB hh (t - s) * ψ (z.1, s))
      (F' := fun t s => deriv (tB hh) (t - s) * ψ (z.1, s))
      (bound := fun s => Md * |ψ (z.1, s)|)
      (s := univ) univ_mem ?_ ?_ ?_ ?_ (hψ_slice_int.const_mul Md) ?_).2
    · exact Filter.Eventually.of_forall fun t =>
        (((tB_cd hh).continuous.comp (continuous_const.sub continuous_id)).mul
          (ψ.contDiff.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · obtain ⟨Mb, _, hMb⟩ := tB_bd hh
      refine (hψ_slice_int.const_mul Mb).mono'
        ((((tB_cd hh).continuous.comp (continuous_const.sub continuous_id)).mul
          (ψ.contDiff.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
        (ae_of_all _ fun s => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hMb _) (abs_nonneg _)
    · exact (((tBd_cd hh).continuous.comp (continuous_const.sub continuous_id)).mul
        (ψ.contDiff.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · refine ae_of_all _ fun s t _ => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hMd _) (abs_nonneg _)
    · refine ae_of_all _ fun s t _ => ?_
      have h1 : HasDerivAt (fun t' => tB hh (t' - s)) (deriv (tB hh) (t - s)) t := by
        have hcomp := ((tB_cd hh).differentiable (by decide) (t - s)).hasDerivAt.comp t
          ((hasDerivAt_id t).sub_const s)
        exact hcomp.congr_deriv (mul_one _)
      exact h1.mul_const (ψ (z.1, s))
  unfold dt
  rw [hφ_eq, hd.deriv, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  have hneg : z.2 - s = -(s - z.2) := by ring
  rw [hneg, tBd_neg hh, neg_mul]
noncomputable def tM {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : 0 < h) (F : Space d × ℝ → E) (z : Space d × ℝ) : E :=
  ∫ t : ℝ, tB hh (z.2 - t) • F (z.1, t)
noncomputable def tMD {d : ℕ} {h : ℝ} (hh : 0 < h)
    (F : Space d × ℝ → ℝ) (z : Space d × ℝ) : ℝ :=
  ∫ t : ℝ, deriv (tB hh) (z.2 - t) * F (z.1, t)
lemma tM_z {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : 0 < h) {F : Space d × ℝ → E} {x : Space d}
    (hF0 : ∀ t : ℝ, t ≤ 0 → F (x, t) = 0) {s : ℝ} (hs : s ≤ -h) :
    tM hh F (x, s) = 0 := by
  unfold tM
  have h0 : ∀ t : ℝ, tB hh (s - t) • F (x, t) = 0 := fun t => by
    by_cases ht : t ≤ 0
    · rw [hF0 t ht, smul_zero]
    · push Not at ht
      have habs : h ≤ |s - t| := by
        rw [abs_of_neg (by linarith)]; linarith
      rw [tB_z hh habs, zero_smul]
  simp [h0]
lemma tM_hd {d : ℕ} {h : ℝ} (hh : 0 < h) {F : Space d × ℝ → ℝ} {x : Space d}
    (hF : Integrable (fun t : ℝ => F (x, t)) volume) (s : ℝ) :
    HasDerivAt (fun r : ℝ => tM hh F (x, r)) (tMD hh F (x, s)) s := by
  obtain ⟨Md, _, hMd⟩ := tBd_bd hh
  obtain ⟨Mb, _, hMb⟩ := tB_bd hh
  have hfun : (fun r : ℝ => tM hh F (x, r)) = fun r => ∫ t : ℝ, tB hh (r - t) * F (x, t) := by
    funext r; unfold tM; simp [smul_eq_mul]
  rw [hfun]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := fun r t => tB hh (r - t) * F (x, t))
    (F' := fun r t => deriv (tB hh) (r - t) * F (x, t))
    (bound := fun t => Md * |F (x, t)|)
    (s := univ) univ_mem ?_ ?_ ?_ ?_ (hF.abs.const_mul Md) ?_).2
  · exact Filter.Eventually.of_forall fun r =>
      (((tB_cd hh).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
        hF.aestronglyMeasurable
  · refine (hF.abs.const_mul Mb).mono'
      ((((tB_cd hh).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
        hF.aestronglyMeasurable)
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hMb _) (abs_nonneg _)
  · exact (((tBd_cd hh).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      hF.aestronglyMeasurable
  · refine ae_of_all _ fun t r _ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hMd _) (abs_nonneg _)
  · refine ae_of_all _ fun t r _ => ?_
    have h1 : HasDerivAt (fun r' => tB hh (r' - t)) (deriv (tB hh) (r - t)) r := by
      have hcomp := ((tB_cd hh).differentiable (by decide) (r - t)).hasDerivAt.comp r
        ((hasDerivAt_id r).sub_const t)
      exact hcomp.congr_deriv (mul_one _)
    exact h1.mul_const (F (x, t))
def tSw (d : ℕ) : (Space d × ℝ) × ℝ ≃ᵐ (Space d × ℝ) × ℝ where
  toFun := fun p => ((p.1.1, p.2), p.1.2)
  invFun := fun q => ((q.1.1, q.2), q.1.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  measurable_toFun := (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
    (continuous_snd.comp continuous_fst)).measurable
  measurable_invFun := (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
    (continuous_snd.comp continuous_fst)).measurable
lemma tSw_ap (d : ℕ) (p : (Space d × ℝ) × ℝ) :
    tSw d p = ((p.1.1, p.2), p.1.2) := rfl
lemma tSw_mp {d : ℕ} (μΩ : Measure (Space d)) [SFinite μΩ] :
    MeasurePreserving (tSw d) ((μΩ.prod volume).prod volume) ((μΩ.prod volume).prod volume) := by
  refine ⟨(tSw d).measurable, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (tSw d).measurable hs,
    ← lintegral_indicator_one hs, ← lintegral_indicator_one ((tSw d).measurable hs)]
  have h1 : ∀ p : (Space d × ℝ) × ℝ,
      ((tSw d) ⁻¹' s).indicator (1 : (Space d × ℝ) × ℝ → ℝ≥0∞) p =
        s.indicator (1 : (Space d × ℝ) × ℝ → ℝ≥0∞) ((p.1.1, p.2), p.1.2) := fun p => by
    by_cases hp : tSw d p ∈ s
    · rw [indicator_of_mem (show p ∈ (tSw d) ⁻¹' s from hp),
        indicator_of_mem (show ((p.1.1, p.2), p.1.2) ∈ s from hp)]; rfl
    · rw [indicator_of_notMem (show p ∉ (tSw d) ⁻¹' s from hp),
        indicator_of_notMem (show ((p.1.1, p.2), p.1.2) ∉ s from hp)]
  simp_rw [h1]
  have hm_pre : Measurable (fun p : (Space d × ℝ) × ℝ =>
      s.indicator (1 : (Space d × ℝ) × ℝ → ℝ≥0∞) ((p.1.1, p.2), p.1.2)) :=
    (measurable_one.indicator hs).comp (tSw d).measurable
  have hm_s : Measurable (s.indicator (1 : (Space d × ℝ) × ℝ → ℝ≥0∞)) := measurable_one.indicator hs
  rw [lintegral_prod _ hm_pre.aemeasurable, lintegral_prod _ hm_s.aemeasurable]
  have hm_l1 : Measurable (fun z : Space d × ℝ =>
      ∫⁻ t : ℝ, s.indicator (1 : (Space d × ℝ) × ℝ → ℝ≥0∞) ((z.1, t), z.2)) :=
    hm_pre.lintegral_prod_right'
  have hm_r1 : Measurable (fun z : Space d × ℝ =>
      ∫⁻ u : ℝ, s.indicator (1 : (Space d × ℝ) × ℝ → ℝ≥0∞) (z, u)) :=
    hm_s.lintegral_prod_right'
  rw [lintegral_prod _ hm_l1.aemeasurable, lintegral_prod _ hm_r1.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hm_x : Measurable (fun p : ℝ × ℝ =>
      s.indicator (1 : (Space d × ℝ) × ℝ → ℝ≥0∞) ((x, p.2), p.1)) :=
    hm_s.comp (((continuous_const.prodMk continuous_snd).prodMk continuous_fst).measurable)
  exact lintegral_lintegral_swap hm_x.aemeasurable
lemma tKC_int {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens (Space d)} {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K volume)
    {F : Space d × ℝ → E}
    (hF : Integrable F ((volume.restrict (Ω : Set (Space d))).prod volume)) :
    Integrable (fun p : (Space d × ℝ) × ℝ => K (p.1.2 - p.2) • F (p.1.1, p.2))
      (((volume.restrict (Ω : Set (Space d))).prod volume).prod volume) ∧
    Integrable (fun z : Space d × ℝ => ∫ t : ℝ, K (z.2 - t) • F (z.1, t))
      ((volume.restrict (Ω : Set (Space d))).prod volume) := by
  let μΩ := volume.restrict (Ω : Set (Space d))
  let μΩR := μΩ.prod (volume : Measure ℝ)
  let F' : Space d × ℝ → E := hF.aestronglyMeasurable.mk F
  have hF'_sm : StronglyMeasurable F' := hF.aestronglyMeasurable.stronglyMeasurable_mk
  have hF'_ae : F =ᵐ[μΩR] F' := hF.aestronglyMeasurable.ae_eq_mk
  have hF' : Integrable F' μΩR := hF.congr hF'_ae
  have he_mp := tSw_mp (d := d) μΩ
  have hq_int : Integrable (fun q : (Space d × ℝ) × ℝ => K (q.2 - q.1.2) • F' q.1) (μΩR.prod volume) := by
    have hq_sm : StronglyMeasurable (fun q : (Space d × ℝ) × ℝ => K (q.2 - q.1.2) • F' q.1) :=
      (hK_cont.comp (continuous_snd.sub (continuous_snd.comp continuous_fst))).stronglyMeasurable.smul
        (hF'_sm.comp_measurable measurable_fst)
    refine (integrable_prod_iff hq_sm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun w => ?_, ?_⟩
    · dsimp only
      have hK_tr : Integrable (fun s : ℝ => |K (s - w.2)|) volume := (hK_int.comp_sub_right w.2).abs
      refine (hK_tr.mul_const ‖F' w‖).mono'
        ((hK_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.smul aestronglyMeasurable_const)
        (ae_of_all _ fun s => ?_)
      rw [norm_smul, Real.norm_eq_abs]
    · simp_rw [norm_smul, Real.norm_eq_abs, integral_mul_const,
        integral_sub_right_eq_self (fun s => |K s|)]
      exact hF'.norm.const_mul (∫ s : ℝ, |K s|)
  have hprod_F' : Integrable (fun p : (Space d × ℝ) × ℝ => K (p.1.2 - p.2) • F' (p.1.1, p.2)) (μΩR.prod volume) :=
    (he_mp.integrable_comp_emb (tSw d).measurableEmbedding).mpr hq_int
  have hprod_ae : (fun p : (Space d × ℝ) × ℝ => K (p.1.2 - p.2) • F' (p.1.1, p.2)) =ᵐ[μΩR.prod volume]
      (fun p : (Space d × ℝ) × ℝ => K (p.1.2 - p.2) • F (p.1.1, p.2)) := by
    have hq_ae : ∀ᵐ (q : (Space d × ℝ) × ℝ) ∂(μΩR.prod volume), F' q.1 = F q.1 :=
      Measure.quasiMeasurePreserving_fst.ae hF'_ae.symm
    filter_upwards [he_mp.quasiMeasurePreserving.ae hq_ae] with p hp
    simp only [tSw_ap] at hp
    rw [hp]
  have hprod_F : Integrable (fun p : (Space d × ℝ) × ℝ => K (p.1.2 - p.2) • F (p.1.1, p.2)) (μΩR.prod volume) :=
    hprod_F'.congr hprod_ae
  exact ⟨hprod_F, hprod_F.integral_prod_left⟩
lemma tM_int {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens (Space d)} {h : ℝ} (hh : 0 < h) {F : Space d × ℝ → E}
    (hF : Integrable F ((volume.restrict (Ω : Set (Space d))).prod volume)) :
    Integrable (tM hh F) ((volume.restrict (Ω : Set (Space d))).prod volume) :=
  (tKC_int (tB_cd hh).continuous (tB_int hh) hF).2
lemma tMD_int {d : ℕ} {Ω : Opens (Space d)} {h : ℝ} (hh : 0 < h)
    {F : Space d × ℝ → ℝ}
    (hF : Integrable F ((volume.restrict (Ω : Set (Space d))).prod volume)) :
    Integrable (tMD hh F) ((volume.restrict (Ω : Set (Space d))).prod volume) := by
  have h1 := (tKC_int (tBd_cd hh).continuous
    (tBd_int hh) hF).2
  unfold tMD
  simpa only [smul_eq_mul] using h1
lemma tM_l2 {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens (Space d)} {h : ℝ} (hh : 0 < h) {F : Space d × ℝ → E}
    (hF : MemLp F 2 ((volume.restrict (Ω : Set (Space d))).prod volume)) :
    MemLp (tM hh F) 2 ((volume.restrict (Ω : Set (Space d))).prod volume) ∧
    eLpNorm (tM hh F) 2 ((volume.restrict (Ω : Set (Space d))).prod volume) ≤
      eLpNorm F 2 ((volume.restrict (Ω : Set (Space d))).prod volume) := by
  let μΩ := volume.restrict (Ω : Set (Space d))
  let μΩR := μΩ.prod (volume : Measure ℝ)
  let F' : Space d × ℝ → E := hF.aestronglyMeasurable.mk F
  have hF'_sm : StronglyMeasurable F' := hF.aestronglyMeasurable.stronglyMeasurable_mk
  have hF'_ae : F =ᵐ[μΩR] F' := hF.aestronglyMeasurable.ae_eq_mk
  have he_mp := tSw_mp (d := d) μΩ
  have hconv_ae : tM hh F' =ᵐ[μΩR] tM hh F := by
    have hq_ae : ∀ᵐ (q : (Space d × ℝ) × ℝ) ∂(μΩR.prod volume), F' q.1 = F q.1 :=
      Measure.quasiMeasurePreserving_fst.ae hF'_ae.symm
    have hp_ae : ∀ᵐ p ∂(μΩR.prod volume), F' (p.1.1, p.2) = F (p.1.1, p.2) :=
      he_mp.quasiMeasurePreserving.ae hq_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hp_ae] with z hz
    unfold tM
    refine integral_congr_ae ?_
    filter_upwards [hz] with t ht
    rw [ht]
  have hsm_conv : StronglyMeasurable (tM hh F') := by
    have hsm_p : StronglyMeasurable (fun p : (Space d × ℝ) × ℝ => tB hh (p.1.2 - p.2) • F' (p.1.1, p.2)) :=
      ((tB_cd hh).continuous.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).stronglyMeasurable.smul
        (hF'_sm.comp_measurable ((continuous_fst.comp continuous_fst).prodMk continuous_snd).measurable)
    exact hsm_p.integral_prod_right'
  have haesm : AEStronglyMeasurable (tM hh F) μΩR :=
    hsm_conv.aestronglyMeasurable.congr hconv_ae
  have hrho_one : ∀ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (tB hh (s - t)) = 1 := fun s => by
    have h1 : (∫⁻ t : ℝ, ENNReal.ofReal (tB hh (s - t))) =
        ENNReal.ofReal (∫ t : ℝ, tB hh (s - t)) :=
      (ofReal_integral_eq_lintegral_ofReal ((tB_int hh).comp_sub_left s)
        (ae_of_all _ fun t => tB_nn hh _)).symm
    rw [h1, integral_sub_left_eq_self (tB hh) volume s, tB_i hh, ENNReal.ofReal_one]
  have hrho_one_s : ∀ t : ℝ, ∫⁻ s : ℝ, ENNReal.ofReal (tB hh (s - t)) = 1 := fun t => by
    have h1 : (∫⁻ s : ℝ, ENNReal.ofReal (tB hh (s - t))) =
        ENNReal.ofReal (∫ s : ℝ, tB hh (s - t)) :=
      (ofReal_integral_eq_lintegral_ofReal ((tB_int hh).comp_sub_right t)
        (ae_of_all _ fun s => tB_nn hh _)).symm
    rw [h1, integral_sub_right_eq_self (tB hh) t, tB_i hh, ENNReal.ofReal_one]
  have hpt_sq : ∀ z : Space d × ℝ,
      ‖tM hh F' z‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ t : ℝ, ENNReal.ofReal (tB hh (z.2 - t)) * ‖F' (z.1, t)‖ₑ ^ (2 : ℝ) := fun z => by
    have h1 : ‖tM hh F' z‖ₑ ≤
        ∫⁻ t : ℝ, ENNReal.ofReal (tB hh (z.2 - t)) * ‖F' (z.1, t)‖ₑ := by
      unfold tM
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
      rw [enorm_smul, Real.enorm_eq_ofReal (tB_nn hh _)]
    let a : ℝ → ℝ≥0∞ := fun t => (ENNReal.ofReal (tB hh (z.2 - t))) ^ (1 / 2 : ℝ)
    let b : ℝ → ℝ≥0∞ := fun t => (ENNReal.ofReal (tB hh (z.2 - t))) ^ (1 / 2 : ℝ) * ‖F' (z.1, t)‖ₑ
    have ha_m : AEMeasurable a volume :=
      ((((tB_cd hh).continuous.comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal).pow_const _).aemeasurable
    have hb_m : AEMeasurable b volume :=
      ha_m.mul (hF'_sm.comp_measurable (continuous_const.prodMk continuous_id).measurable).enorm.aemeasurable
    have hab : ∀ t : ℝ, ENNReal.ofReal (tB hh (z.2 - t)) * ‖F' (z.1, t)‖ₑ = a t * b t := fun t => by
      dsimp only [a, b]
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by positivity) (by positivity)]
      norm_num
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two ha_m hb_m
    have ha2 : ∫⁻ t : ℝ, (a t) ^ (2 : ℝ) = 1 := by
      have hsq : ∀ t : ℝ, (a t) ^ (2 : ℝ) = ENNReal.ofReal (tB hh (z.2 - t)) := fun t => by
        dsimp only [a]; rw [← ENNReal.rpow_mul]; norm_num
      simp_rw [hsq]; exact hrho_one z.2
    have hb2 : ∀ t : ℝ, (b t) ^ (2 : ℝ) = ENNReal.ofReal (tB hh (z.2 - t)) * ‖F' (z.1, t)‖ₑ ^ (2 : ℝ) := fun t => by
      dsimp only [b]; rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]; norm_num
    have hle : ‖tM hh F' z‖ₑ ≤
        (∫⁻ t : ℝ, ENNReal.ofReal (tB hh (z.2 - t)) * ‖F' (z.1, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      calc ‖tM hh F' z‖ₑ
          ≤ ∫⁻ t : ℝ, a t * b t := by simp_rw [← hab]; exact h1
        _ ≤ (∫⁻ t : ℝ, (a t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫⁻ t : ℝ, (b t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hcs
        _ = (∫⁻ t : ℝ, ENNReal.ofReal (tB hh (z.2 - t)) * ‖F' (z.1, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [ha2, ENNReal.one_rpow, one_mul]; simp_rw [hb2]
    calc ‖tM hh F' z‖ₑ ^ (2 : ℝ)
        ≤ ((∫⁻ t : ℝ, ENNReal.ofReal (tB hh (z.2 - t)) * ‖F' (z.1, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hle (by positivity)
      _ = ∫⁻ t : ℝ, ENNReal.ofReal (tB hh (z.2 - t)) * ‖F' (z.1, t)‖ₑ ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
  have hlint_le : ∫⁻ z, ‖tM hh F' z‖ₑ ^ (2 : ℝ) ∂μΩR ≤ ∫⁻ z, ‖F' z‖ₑ ^ (2 : ℝ) ∂μΩR := by
    have hm_p : Measurable (fun p : (Space d × ℝ) × ℝ =>
        ENNReal.ofReal (tB hh (p.1.2 - p.2)) * ‖F' (p.1.1, p.2)‖ₑ ^ (2 : ℝ)) :=
      (((tB_cd hh).continuous.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).measurable.ennreal_ofReal).mul
        (((hF'_sm.comp_measurable ((continuous_fst.comp continuous_fst).prodMk continuous_snd).measurable).enorm).pow_const _)
    have hm_q : Measurable (fun q : (Space d × ℝ) × ℝ =>
        ENNReal.ofReal (tB hh (q.2 - q.1.2)) * ‖F' q.1‖ₑ ^ (2 : ℝ)) :=
      (((tB_cd hh).continuous.comp (continuous_snd.sub (continuous_snd.comp continuous_fst))).measurable.ennreal_ofReal).mul
        ((hF'_sm.comp_measurable measurable_fst).enorm.pow_const _)
    calc ∫⁻ z, ‖tM hh F' z‖ₑ ^ (2 : ℝ) ∂μΩR
        ≤ ∫⁻ z, (∫⁻ t : ℝ, ENNReal.ofReal (tB hh (z.2 - t)) * ‖F' (z.1, t)‖ₑ ^ (2 : ℝ)) ∂μΩR :=
          lintegral_mono hpt_sq
      _ = ∫⁻ p, ENNReal.ofReal (tB hh (p.1.2 - p.2)) * ‖F' (p.1.1, p.2)‖ₑ ^ (2 : ℝ) ∂(μΩR.prod volume) :=
          (lintegral_prod _ hm_p.aemeasurable).symm
      _ = ∫⁻ q, ENNReal.ofReal (tB hh (q.2 - q.1.2)) * ‖F' q.1‖ₑ ^ (2 : ℝ) ∂(μΩR.prod volume) := by
          exact he_mp.lintegral_comp_emb (tSw d).measurableEmbedding
            (fun q => ENNReal.ofReal (tB hh (q.2 - q.1.2)) * ‖F' q.1‖ₑ ^ (2 : ℝ))
      _ = ∫⁻ z, (∫⁻ s : ℝ, ENNReal.ofReal (tB hh (s - z.2)) * ‖F' z‖ₑ ^ (2 : ℝ)) ∂μΩR :=
          lintegral_prod _ hm_q.aemeasurable
      _ = ∫⁻ z, ‖F' z‖ₑ ^ (2 : ℝ) ∂μΩR := by
          refine lintegral_congr fun z => ?_
          have hms : Measurable (fun s : ℝ => ENNReal.ofReal (tB hh (s - z.2))) :=
            ((tB_cd hh).continuous.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
          rw [lintegral_mul_const _ hms, hrho_one_s z.2, one_mul]
  have heLp_le : eLpNorm (tM hh F) 2 μΩR ≤ eLpNorm F 2 μΩR := by
    rw [eLpNorm_congr_ae hconv_ae.symm, eLpNorm_congr_ae hF'_ae,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    exact ENNReal.rpow_le_rpow hlint_le (by positivity)
  exact ⟨⟨haesm, lt_of_le_of_lt heLp_le hF.eLpNorm_lt_top⟩, heLp_le⟩
lemma itKC_m {d : ℕ} {Ω : Opens (Space d)}
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K volume)
    {A B : Space d × ℝ → ℝ}
    (hA : Integrable A ((volume.restrict (Ω : Set (Space d))).prod volume))
    (hB_cont : Continuous B) {C : ℝ} (hB_bd : ∀ z, |B z| ≤ C) :
    ∫ z, A z * (∫ s : ℝ, K (s - z.2) * B (z.1, s)) ∂((volume.restrict (Ω : Set (Space d))).prod volume) =
      ∫ z, (∫ t : ℝ, K (z.2 - t) * A (z.1, t)) * B z ∂((volume.restrict (Ω : Set (Space d))).prod volume) := by
  let μΩ := volume.restrict (Ω : Set (Space d))
  let μΩR := μΩ.prod (volume : Measure ℝ)
  have hC0 : 0 ≤ C := (abs_nonneg (B (0, 0))).trans (hB_bd (0, 0))
  have hKA_int := (tKC_int (Ω := Ω) hK_cont hK_int hA).1
  have he_mp := tSw_mp (d := d) μΩ
  have hP_int : Integrable (fun p : (Space d × ℝ) × ℝ => (K (p.1.2 - p.2) * A (p.1.1, p.2)) * B p.1) (μΩR.prod volume) := by
    have h1 : Integrable (fun p : (Space d × ℝ) × ℝ => K (p.1.2 - p.2) * A (p.1.1, p.2)) (μΩR.prod volume) := by
      simpa only [smul_eq_mul] using hKA_int
    refine (h1.norm.const_mul C).mono'
      (h1.aestronglyMeasurable.mul (hB_cont.comp continuous_fst).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hB_bd p.1) (abs_nonneg _)
  have hQ_int : Integrable (fun q : (Space d × ℝ) × ℝ => A q.1 * (K (q.2 - q.1.2) * B (q.1.1, q.2))) (μΩR.prod volume) := by
    have hcomp := (he_mp.integrable_comp_emb (tSw d).measurableEmbedding).mpr hP_int
    refine hcomp.congr (ae_of_all _ fun q => ?_)
    simp only [Function.comp_apply, tSw_ap]; ring
  calc ∫ z, A z * (∫ s : ℝ, K (s - z.2) * B (z.1, s)) ∂μΩR
      = ∫ z, (∫ s : ℝ, A z * (K (s - z.2) * B (z.1, s))) ∂μΩR :=
        integral_congr_ae (ae_of_all _ fun z => (integral_const_mul _ _).symm)
    _ = ∫ q, A q.1 * (K (q.2 - q.1.2) * B (q.1.1, q.2)) ∂(μΩR.prod volume) :=
        (integral_prod _ hQ_int).symm
    _ = ∫ p, (K (p.1.2 - p.2) * A (p.1.1, p.2)) * B p.1 ∂(μΩR.prod volume) := by
        rw [← he_mp.integral_comp (tSw d).measurableEmbedding
          (fun p => (K (p.1.2 - p.2) * A (p.1.1, p.2)) * B p.1)]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        simp only [tSw_ap]; ring
    _ = ∫ z, (∫ t : ℝ, (K (z.2 - t) * A (z.1, t)) * B z) ∂μΩR :=
        integral_prod _ hP_int
    _ = ∫ z, (∫ t : ℝ, K (z.2 - t) * A (z.1, t)) * B z ∂μΩR :=
        integral_congr_ae (ae_of_all _ fun z => integral_mul_const _ _)
lemma itKC_i {d : ℕ} {Ω : Opens (Space d)}
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K volume)
    {A B : Space d × ℝ → Space d}
    (hA : Integrable A ((volume.restrict (Ω : Set (Space d))).prod volume))
    (hB_cont : Continuous B) {C : ℝ} (hB_bd : ∀ z, ‖B z‖ ≤ C) :
    ∫ z, inner ℝ (A z) (∫ s : ℝ, K (s - z.2) • B (z.1, s)) ∂((volume.restrict (Ω : Set (Space d))).prod volume) =
      ∫ z, inner ℝ (∫ t : ℝ, K (z.2 - t) • A (z.1, t)) (B z) ∂((volume.restrict (Ω : Set (Space d))).prod volume) := by
  let μΩ := volume.restrict (Ω : Set (Space d))
  let μΩR := μΩ.prod (volume : Measure ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg (B (0, 0))).trans (hB_bd (0, 0))
  have hKA_int := (tKC_int (Ω := Ω) hK_cont hK_int hA).1
  have he_mp := tSw_mp (d := d) μΩ
  have hP_int : Integrable (fun p : (Space d × ℝ) × ℝ => inner ℝ (K (p.1.2 - p.2) • A (p.1.1, p.2)) (B p.1))
      (μΩR.prod volume) := by
    refine (hKA_int.norm.const_mul C).mono'
      (hKA_int.aestronglyMeasurable.inner (hB_cont.comp continuous_fst).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, mul_comm C]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB_bd p.1) (norm_nonneg _))
  have hQ_int : Integrable (fun q : (Space d × ℝ) × ℝ => inner ℝ (A q.1) (K (q.2 - q.1.2) • B (q.1.1, q.2)))
      (μΩR.prod volume) := by
    have hcomp := (he_mp.integrable_comp_emb (tSw d).measurableEmbedding).mpr hP_int
    refine hcomp.congr (ae_of_all _ fun q => ?_)
    simp only [Function.comp_apply, tSw_ap, real_inner_smul_left, real_inner_smul_right]
  have hB_slice_int : ∀ z : Space d × ℝ, Integrable (fun s : ℝ => K (s - z.2) • B (z.1, s)) volume := fun z => by
    refine ((hK_int.comp_sub_right z.2).norm.const_mul C).mono'
      (((hK_cont.comp (continuous_id.sub continuous_const)).smul
        (hB_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (ae_of_all _ fun s => ?_)
    rw [norm_smul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hB_bd _) (norm_nonneg _)
  have hA_slice_int : ∀ᵐ z ∂μΩR, Integrable (fun t : ℝ => K (z.2 - t) • A (z.1, t)) volume :=
    hKA_int.prod_right_ae
  calc ∫ z, inner ℝ (A z) (∫ s : ℝ, K (s - z.2) • B (z.1, s)) ∂μΩR
      = ∫ z, (∫ s : ℝ, inner ℝ (A z) (K (s - z.2) • B (z.1, s))) ∂μΩR :=
        integral_congr_ae (ae_of_all _ fun z => (integral_inner (hB_slice_int z) (A z)).symm)
    _ = ∫ q, inner ℝ (A q.1) (K (q.2 - q.1.2) • B (q.1.1, q.2)) ∂(μΩR.prod volume) :=
        (integral_prod _ hQ_int).symm
    _ = ∫ p, inner ℝ (K (p.1.2 - p.2) • A (p.1.1, p.2)) (B p.1) ∂(μΩR.prod volume) := by
        rw [← he_mp.integral_comp (tSw d).measurableEmbedding
          (fun p => inner ℝ (K (p.1.2 - p.2) • A (p.1.1, p.2)) (B p.1))]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        simp only [tSw_ap, real_inner_smul_left, real_inner_smul_right]
    _ = ∫ z, (∫ t : ℝ, inner ℝ (K (z.2 - t) • A (z.1, t)) (B z)) ∂μΩR :=
        integral_prod _ hP_int
    _ = ∫ z, inner ℝ (∫ t : ℝ, K (z.2 - t) • A (z.1, t)) (B z) ∂μΩR := by
        refine integral_congr_ae ?_
        filter_upwards [hA_slice_int] with z hz
        rw [real_inner_comm, ← integral_inner hz (B z)]
        exact integral_congr_ae (ae_of_all _ fun t => real_inner_comm _ _)
lemma iicp {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens (Space d)} {T : ℝ} {F : Space d × ℝ → E}
    (hF : IntegrableOn F (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) volume) :
    Integrable (indicator (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) F)
      ((volume.restrict (Ω : Set (Space d))).prod volume) := by
  have h1 : Integrable (indicator (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) F) volume :=
    (integrable_indicator_iff (OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet).mpr hF
  have h2 : Integrable (indicator (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) F)
      (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  exact h2.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
lemma ml2icp {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens (Space d)} {T : ℝ} {F : Space d × ℝ → E}
    (hF : MemLp F 2 (volume.restrict (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)))) :
    MemLp (indicator (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) F) 2
      ((volume.restrict (Ω : Set (Space d))).prod volume) := by
  let Q : Set (Space d × ℝ) := (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))
  have hQ_m : MeasurableSet Q := (OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet
  have h1 : MemLp (indicator Q F) 2 volume := by
    let F' : Space d × ℝ → E := hF.aestronglyMeasurable.mk F
    have hF'_sm : StronglyMeasurable F' := hF.aestronglyMeasurable.stronglyMeasurable_mk
    have hF'_ae : F =ᵐ[volume.restrict Q] F' := hF.aestronglyMeasurable.ae_eq_mk
    have hind_ae : indicator Q F =ᵐ[volume] indicator Q F' := by
      filter_upwards [(ae_restrict_iff' hQ_m).mp hF'_ae] with z hz
      by_cases hmem : z ∈ Q
      · rw [indicator_of_mem hmem, indicator_of_mem hmem, hz hmem]
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
    refine ⟨(hF'_sm.indicator hQ_m).aestronglyMeasurable.congr hind_ae.symm, ?_⟩
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hQ_m]
    exact hF.eLpNorm_lt_top
  have h2 : MemLp (indicator Q F) 2 (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  exact h2.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
lemma inticp {d : ℕ} {Ω : Opens (Space d)} {T : ℝ}
    {F : Space d × ℝ → ℝ} :
    ∫ z, indicator (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) F z
        ∂((volume.restrict (Ω : Set (Space d))).prod volume) =
      ∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), F z := by
  have hQ_m : MeasurableSet (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) :=
    (OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict,
    ← Measure.volume_eq_prod, integral_indicator hQ_m, Measure.restrict_restrict hQ_m]
  have hinter : (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) ∩ ((Ω : Set (Space d)) ×ˢ univ) =
      (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) := by
    ext ⟨x, t⟩; simp only [mem_inter_iff, mem_prod, mem_univ, and_true, OMA.S_mo_418304.cylinder,
      TopologicalSpace.Opens.coe_mk, mem_Ioo]; tauto
  rw [hinter]
theorem wd_mol {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Space d)} {T ε h : ℝ}
    (hT : 0 < T) (hΩ_fin : volume (Ω : Set (Space d)) < ⊤) (hε : 0 < ε) (hh : 0 < h) (h2h : 2 * h < T)
    {u f : Space d × ℝ → ℝ} {u₀ : Space d → ℝ} {G : Space d × ℝ → Space d}
    (hu₀_lp : MemLp u₀ 2 (volume.restrict (Ω : Set (Space d))))
    (hf_int : IntegrableOn f (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) volume)
    (hu_lp : MemLp u 2 (volume.restrict (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))))
    (hG_lp : MemLp G 2 (volume.restrict (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))))
    (hweak : ∀ φ : 𝓓(beforeFinalTime Ω T, ℝ),
      (∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), inner ℝ (G z) (dx φ z) - u z * dt φ z) =
        (∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), f z * φ z) +
        ∫ x in (Ω : Set (Space d)), u₀ x * φ (x, 0))
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume)
    (hF_supp : ∀ w, w ∉ (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) → F w = 0) :
    let Q : Set (Space d × ℝ) := (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))
    let μΩR := (volume.restrict (Ω : Set (Space d))).prod (volume : Measure ℝ)
    let wExt : Space d × ℝ → ℝ := indicator Q (fun z => u z - vEps d ε F₀ F z)
    let HExt : Space d × ℝ → Space d := indicator Q (fun z => G z - gradVEps d ε F₀ F z)
    let gExt : Space d × ℝ → ℝ := indicator Q (fun z => f z - ∫ y, hK d (z.1 - y) ε * F (y, z.2))
    let w₀ : Space d → ℝ := fun x => u₀ x - ∫ y, hK d (x - y) ε * F₀ y
    Integrable wExt μΩR ∧ Integrable HExt μΩR ∧ Integrable gExt μΩR ∧
    IntegrableOn w₀ (Ω : Set (Space d)) volume ∧
    MemLp wExt 2 μΩR ∧ MemLp HExt 2 μΩR ∧
    ∀ ψ : 𝓓(beforeFinalTime Ω (T - 2 * h), ℝ),
      (∫ z, inner ℝ (tM hh HExt z) (dx ψ z) ∂μΩR) +
      (∫ z, tMD hh wExt z * ψ z ∂μΩR) =
        (∫ z, tM hh gExt z * ψ z ∂μΩR) +
        (∫ z, (tB hh z.2 * w₀ z.1) * ψ z ∂μΩR) := by
  intro Q μΩR wExt HExt gExt w₀
  have hQ_m : MeasurableSet Q := (OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet
  have hQ_fin : volume Q < ⊤ := by
    change volume ((Ω : Set (Space d)) ×ˢ Ioo 0 T) < ⊤
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top hΩ_fin ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Space d))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_fin⟩
  have hvE_meas : Measurable (vEps d ε F₀ F) := by
    unfold vEps
    have hm1 : Measurable (fun p : (Space d × ℝ) × Space d =>
        hK d (p.1.1 - p.2) (p.1.2 + ε) * F₀ p.2) :=
      ((mhK d).comp
        (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
          ((continuous_snd.comp continuous_fst).add continuous_const)).measurable).mul
        (hF₀_m.comp measurable_snd)
    have hm2 : Measurable (fun p : (Space d × ℝ) × (Space d × ℝ) =>
        indicator {w : Space d × ℝ | w.2 < p.1.2}
          (fun w => hK d (p.1.1 - w.1) (p.1.2 - w.2 + ε) * F w) p.2) := by
      have hrew : (fun p : (Space d × ℝ) × (Space d × ℝ) =>
          indicator {w : Space d × ℝ | w.2 < p.1.2}
            (fun w => hK d (p.1.1 - w.1) (p.1.2 - w.2 + ε) * F w) p.2) =
          indicator {p : (Space d × ℝ) × (Space d × ℝ) | p.2.2 < p.1.2}
            (fun p => hK d (p.1.1 - p.2.1) (p.1.2 - p.2.2 + ε) * F p.2) := by
        funext p; by_cases hlt : p.2.2 < p.1.2 <;> simp [indicator, hlt]
      rw [hrew]
      exact (((mhK d).comp
        (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).prodMk
          (((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).add continuous_const)).measurable).mul
        (hF_m.comp measurable_snd)).indicator
        (measurableSet_lt (continuous_snd.comp continuous_snd).measurable
          (continuous_snd.comp continuous_fst).measurable)
    exact hm1.stronglyMeasurable.integral_prod_right'.measurable.add
      hm2.stronglyMeasurable.integral_prod_right'.measurable
  have hgvE_meas : Measurable (gradVEps d ε F₀ F) := by
    unfold gradVEps
    have hm1 : Measurable (fun p : (Space d × ℝ) × Space d =>
        F₀ p.2 • ghK d (p.1.1 - p.2) (p.1.2 + ε)) :=
      (hF₀_m.comp measurable_snd).smul ((mghK d).comp
        (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
          ((continuous_snd.comp continuous_fst).add continuous_const)).measurable)
    have hm2 : Measurable (fun p : (Space d × ℝ) × (Space d × ℝ) =>
        indicator {w : Space d × ℝ | w.2 < p.1.2}
          (fun w => F w • ghK d (p.1.1 - w.1) (p.1.2 - w.2 + ε)) p.2) := by
      have hrew : (fun p : (Space d × ℝ) × (Space d × ℝ) =>
          indicator {w : Space d × ℝ | w.2 < p.1.2}
            (fun w => F w • ghK d (p.1.1 - w.1) (p.1.2 - w.2 + ε)) p.2) =
          indicator {p : (Space d × ℝ) × (Space d × ℝ) | p.2.2 < p.1.2}
            (fun p => F p.2 • ghK d (p.1.1 - p.2.1) (p.1.2 - p.2.2 + ε)) := by
        funext p; by_cases hlt : p.2.2 < p.1.2 <;> simp [indicator, hlt]
      rw [hrew]
      exact ((hF_m.comp measurable_snd).smul ((mghK d).comp
        (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).prodMk
          (((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).add continuous_const)).measurable)).indicator
        (measurableSet_lt (continuous_snd.comp continuous_snd).measurable
          (continuous_snd.comp continuous_fst).measurable)
    exact hm1.stronglyMeasurable.integral_prod_right'.measurable.add
      hm2.stronglyMeasurable.integral_prod_right'.measurable
  have hvE_lp : MemLp (vEps d ε F₀ F) 2 (volume.restrict Q) := by
    let Mv : ℝ := (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w)
    refine MemLp.of_bound hvE_meas.aestronglyMeasurable Mv ?_
    filter_upwards [ae_restrict_mem hQ_m] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (vE_nn d (ε := ε) hF₀_nn hF_nn z)]
    exact vE_bd d hε hF₀_nn hF_nn hF₀_int hF_int hz.2.1.le
  have hgvE_lp : MemLp (gradVEps d ε F₀ F) 2 (volume.restrict Q) := by
    let Mg : ℝ := (1 / Real.sqrt ε) * (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w)
    refine MemLp.of_bound hgvE_meas.aestronglyMeasurable Mg ?_
    filter_upwards [ae_restrict_mem hQ_m] with z hz
    exact gvE_bd d hε hF₀_nn hF_nn hF₀_int hF_int hz.2.1.le
  have hw_lpQ : MemLp (fun z => u z - vEps d ε F₀ F z) 2 (volume.restrict Q) := hu_lp.sub hvE_lp
  have hH_lpQ : MemLp (fun z => G z - gradVEps d ε F₀ F z) 2 (volume.restrict Q) := hG_lp.sub hgvE_lp
  have hw_lp : MemLp wExt 2 μΩR := ml2icp hw_lpQ
  have hH_lp : MemLp HExt 2 μΩR := ml2icp hH_lpQ
  have hw_int : Integrable wExt μΩR := iicp (hw_lpQ.integrable (by norm_num))
  have hH_int : Integrable HExt μΩR := iicp (hH_lpQ.integrable (by norm_num))
  have hGF_int : IntegrableOn (fun z : Space d × ℝ => ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)) Q volume := by
    have hprod : Integrable (fun p : (Space d × ℝ) × Space d => hK d (p.1.1 - p.2) ε * F (p.2, p.1.2))
        (volume.prod volume) := by
      have hm : Measurable (fun p : (Space d × ℝ) × Space d => hK d (p.1.1 - p.2) ε * F (p.2, p.1.2)) :=
        ((mhK_s d ε).comp ((continuous_fst.comp continuous_fst).sub continuous_snd).measurable).mul
          (hF_m.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).measurable)
      let eF : (Space d × ℝ) × Space d ≃ᵐ (Space d × ℝ) × Space d :=
        { toFun := fun p => ((p.2, p.1.2), p.1.1)
          invFun := fun q => ((q.2, q.1.2), q.1.1)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          measurable_toFun := ((continuous_snd.prodMk (continuous_snd.comp continuous_fst)).prodMk
            (continuous_fst.comp continuous_fst)).measurable
          measurable_invFun := ((continuous_snd.prodMk (continuous_snd.comp continuous_fst)).prodMk
            (continuous_fst.comp continuous_fst)).measurable }
      have heF_mp : MeasurePreserving eF (volume.prod volume) (volume.prod volume) := by
        refine ⟨eF.measurable, ?_⟩
        refine Measure.ext fun s hs => ?_
        rw [Measure.map_apply eF.measurable hs,
          ← lintegral_indicator_one hs, ← lintegral_indicator_one (eF.measurable hs)]
        have h1 : ∀ p : (Space d × ℝ) × Space d,
            (eF ⁻¹' s).indicator (1 : (Space d × ℝ) × Space d → ℝ≥0∞) p =
              s.indicator (1 : (Space d × ℝ) × Space d → ℝ≥0∞) ((p.2, p.1.2), p.1.1) := fun p => by
          by_cases hp : eF p ∈ s
          · rw [indicator_of_mem (show p ∈ eF ⁻¹' s from hp),
              indicator_of_mem (show ((p.2, p.1.2), p.1.1) ∈ s from hp)]; rfl
          · rw [indicator_of_notMem (show p ∉ eF ⁻¹' s from hp),
              indicator_of_notMem (show ((p.2, p.1.2), p.1.1) ∉ s from hp)]
        simp_rw [h1]
        have hm_pre : Measurable (fun p : (Space d × ℝ) × Space d =>
            s.indicator (1 : (Space d × ℝ) × Space d → ℝ≥0∞) ((p.2, p.1.2), p.1.1)) :=
          (measurable_one.indicator hs).comp eF.measurable
        have hm_s : Measurable (s.indicator (1 : (Space d × ℝ) × Space d → ℝ≥0∞)) := measurable_one.indicator hs
        rw [lintegral_prod _ hm_pre.aemeasurable, lintegral_prod _ hm_s.aemeasurable]
        have hvol : (volume : Measure (Space d × ℝ)) = volume.prod volume := Measure.volume_eq_prod _ _
        rw [hvol]
        rw [lintegral_prod_symm _ hm_pre.lintegral_prod_right'.aemeasurable,
          lintegral_prod_symm _ hm_s.lintegral_prod_right'.aemeasurable]
        refine lintegral_congr fun t => ?_
        have hm_t : Measurable (fun p : Space d × Space d =>
            s.indicator (1 : (Space d × ℝ) × Space d → ℝ≥0∞) ((p.2, t), p.1)) :=
          hm_s.comp (((continuous_snd.prodMk continuous_const).prodMk continuous_fst).measurable)
        exact lintegral_lintegral_swap hm_t.aemeasurable
      have hq : Integrable (fun q : (Space d × ℝ) × Space d => hK d (q.2 - q.1.1) ε * F q.1) (volume.prod volume) := by
        have hqm : Measurable (fun q : (Space d × ℝ) × Space d => hK d (q.2 - q.1.1) ε * F q.1) :=
          ((mhK_s d ε).comp (continuous_snd.sub (continuous_fst.comp continuous_fst)).measurable).mul
            (hF_m.comp measurable_fst)
        refine (integrable_prod_iff hqm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun w =>
          ((intHK d hε).comp_sub_right w.1).mul_const (F w), ?_⟩
        simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn _ _ _),
          abs_of_nonneg (hF_nn _), integral_mul_const,
          integral_sub_right_eq_self (fun x => hK d x ε),
          ihK1 d hε, one_mul]
        exact hF_int
      exact (heF_mp.integrable_comp_emb eF.measurableEmbedding).mpr hq
    exact hprod.integral_prod_left.integrableOn
  have hg_int : Integrable gExt μΩR := iicp (hf_int.sub hGF_int)
  have hGF₀_int : Integrable (fun x : Space d => ∫ y : Space d, hK d (x - y) ε * F₀ y) volume := by
    have hprod : Integrable (fun p : Space d × Space d => hK d (p.1 - p.2) ε * F₀ p.2) (volume.prod volume) := by
      have hm : Measurable (fun p : Space d × Space d => hK d (p.1 - p.2) ε * F₀ p.2) :=
        ((mhK_s d ε).comp (continuous_fst.sub continuous_snd).measurable).mul
          (hF₀_m.comp measurable_snd)
      refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y =>
        ((intHK d hε).comp_sub_right y).mul_const (F₀ y), ?_⟩
      simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn _ _ _),
        abs_of_nonneg (hF₀_nn _), integral_mul_const,
        integral_sub_right_eq_self (fun x => hK d x ε),
        ihK1 d hε, one_mul]
      exact hF₀_int
    exact hprod.integral_prod_left
  have hw₀_int : IntegrableOn w₀ (Ω : Set (Space d)) volume :=
    (hu₀_lp.integrable (by norm_num)).sub hGF₀_int.integrableOn
  refine ⟨hw_int, hH_int, hg_int, hw₀_int, hw_lp, hH_lp, fun ψ => ?_⟩
  let φ := tMT hh h2h ψ
  have h1 := hweak φ
  have h2 := vE_wh hd hT hε hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int hF_supp φ
  obtain ⟨Cφ0, hCφ0⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  let Cφ : ℝ := max Cφ0 0
  have hCφ : ∀ z, |φ z| ≤ Cφ := fun z => (by simpa [Real.norm_eq_abs] using hCφ0 z : |φ z| ≤ Cφ0).trans (le_max_left _ _)
  obtain ⟨Cd0, hCd0⟩ := (dx_c φ).bounded_above_of_compact_support (dx_cs φ)
  let Cd : ℝ := max Cd0 0
  have hCd : ∀ z, ‖dx φ z‖ ≤ Cd := fun z => (hCd0 z).trans (le_max_left _ _)
  obtain ⟨Ct0, hCt0⟩ := (dt_c φ).bounded_above_of_compact_support (dt_cs φ)
  let Ct : ℝ := max Ct0 0
  have hCt : ∀ z, |dt φ z| ≤ Ct := fun z => (by simpa [Real.norm_eq_abs] using hCt0 z : |dt φ z| ≤ Ct0).trans (le_max_left _ _)
  obtain ⟨Cψ0, hCψ0⟩ := ψ.contDiff.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  let Cψ : ℝ := max Cψ0 0
  have hCψ : ∀ z, |ψ z| ≤ Cψ := fun z => (by simpa [Real.norm_eq_abs] using hCψ0 z : |ψ z| ≤ Cψ0).trans (le_max_left _ _)
  obtain ⟨Cdψ0, hCdψ0⟩ := (dx_c ψ).bounded_above_of_compact_support (dx_cs ψ)
  let Cdψ : ℝ := max Cdψ0 0
  have hCdψ : ∀ z, ‖dx ψ z‖ ≤ Cdψ := fun z => (hCdψ0 z).trans (le_max_left _ _)
  have hH_dx_int : IntegrableOn (fun z => inner ℝ (G z - gradVEps d ε F₀ F z) (dx φ z)) Q volume := by
    refine ((hH_lpQ.integrable (by norm_num)).norm.const_mul Cd).mono'
      (hH_lpQ.aestronglyMeasurable.inner (dx_c φ).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, mul_comm Cd]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hCd z) (norm_nonneg _))
  have hw_dt_int : IntegrableOn (fun z => (u z - vEps d ε F₀ F z) * dt φ z) Q volume := by
    refine ((hw_lpQ.integrable (by norm_num)).norm.const_mul Ct).mono'
      (hw_lpQ.aestronglyMeasurable.mul (dt_c φ).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Ct]
    exact mul_le_mul_of_nonneg_left (hCt z) (abs_nonneg _)
  have hG_dx_int : IntegrableOn (fun z => inner ℝ (G z) (dx φ z)) Q volume := by
    refine ((hG_lp.integrable (by norm_num)).norm.const_mul Cd).mono'
      (hG_lp.aestronglyMeasurable.inner (dx_c φ).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, mul_comm Cd]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hCd z) (norm_nonneg _))
  have hu_dt_int : IntegrableOn (fun z => u z * dt φ z) Q volume := by
    refine ((hu_lp.integrable (by norm_num)).norm.const_mul Ct).mono'
      (hu_lp.aestronglyMeasurable.mul (dt_c φ).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Ct]
    exact mul_le_mul_of_nonneg_left (hCt z) (abs_nonneg _)
  have hgvE_dx_int : IntegrableOn (fun z => inner ℝ (gradVEps d ε F₀ F z) (dx φ z)) Q volume := by
    refine ((hgvE_lp.integrable (by norm_num)).norm.const_mul Cd).mono'
      (hgvE_lp.aestronglyMeasurable.inner (dx_c φ).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, mul_comm Cd]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hCd z) (norm_nonneg _))
  have hvE_dt_int : IntegrableOn (fun z => vEps d ε F₀ F z * dt φ z) Q volume := by
    refine ((hvE_lp.integrable (by norm_num)).norm.const_mul Ct).mono'
      (hvE_lp.aestronglyMeasurable.mul (dt_c φ).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Ct]
    exact mul_le_mul_of_nonneg_left (hCt z) (abs_nonneg _)
  have hf_φ_int : IntegrableOn (fun z => f z * φ z) Q volume := by
    refine (hf_int.norm.const_mul Cφ).mono'
      (hf_int.aestronglyMeasurable.mul φ.contDiff.continuous.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Cφ]
    exact mul_le_mul_of_nonneg_left (hCφ z) (abs_nonneg _)
  have hGF_φ_int : IntegrableOn (fun z => (∫ y, hK d (z.1 - y) ε * F (y, z.2)) * φ z) Q volume := by
    refine (hGF_int.norm.const_mul Cφ).mono'
      (hGF_int.aestronglyMeasurable.mul φ.contDiff.continuous.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Cφ]
    exact mul_le_mul_of_nonneg_left (hCφ z) (abs_nonneg _)
  have hu₀_φ_int : IntegrableOn (fun x => u₀ x * φ (x, 0)) (Ω : Set (Space d)) volume := by
    refine ((hu₀_lp.integrable (by norm_num)).norm.const_mul Cφ).mono'
      (hu₀_lp.aestronglyMeasurable.mul (φ.contDiff.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Cφ]
    exact mul_le_mul_of_nonneg_left (hCφ (x, 0)) (abs_nonneg _)
  have hGF₀_φ_int : IntegrableOn (fun x => (∫ y, hK d (x - y) ε * F₀ y) * φ (x, 0)) (Ω : Set (Space d)) volume := by
    refine (hGF₀_int.integrableOn.norm.const_mul Cφ).mono'
      (hGF₀_int.integrableOn.aestronglyMeasurable.mul
        (φ.contDiff.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Cφ]
    exact mul_le_mul_of_nonneg_left (hCφ (x, 0)) (abs_nonneg _)
  have hdiff : (∫ z in Q, inner ℝ (G z - gradVEps d ε F₀ F z) (dx φ z)) -
      (∫ z in Q, (u z - vEps d ε F₀ F z) * dt φ z) =
      (∫ z in Q, (f z - ∫ y, hK d (z.1 - y) ε * F (y, z.2)) * φ z) +
      (∫ x in (Ω : Set (Space d)), w₀ x * φ (x, 0)) := by
    have hL1 : (∫ z in Q, inner ℝ (G z) (dx φ z) - u z * dt φ z) =
        (∫ z in Q, inner ℝ (G z) (dx φ z)) - ∫ z in Q, u z * dt φ z :=
      integral_sub hG_dx_int hu_dt_int
    have hL2 : (∫ z in Q, inner ℝ (gradVEps d ε F₀ F z) (dx φ z) - vEps d ε F₀ F z * dt φ z) =
        (∫ z in Q, inner ℝ (gradVEps d ε F₀ F z) (dx φ z)) - ∫ z in Q, vEps d ε F₀ F z * dt φ z :=
      integral_sub hgvE_dx_int hvE_dt_int
    have hA : (∫ z in Q, inner ℝ (G z - gradVEps d ε F₀ F z) (dx φ z)) =
        (∫ z in Q, inner ℝ (G z) (dx φ z)) - ∫ z in Q, inner ℝ (gradVEps d ε F₀ F z) (dx φ z) := by
      simp_rw [inner_sub_left]; exact integral_sub hG_dx_int hgvE_dx_int
    have hB : (∫ z in Q, (u z - vEps d ε F₀ F z) * dt φ z) =
        (∫ z in Q, u z * dt φ z) - ∫ z in Q, vEps d ε F₀ F z * dt φ z := by
      simp_rw [sub_mul]; exact integral_sub hu_dt_int hvE_dt_int
    have hC : (∫ z in Q, (f z - ∫ y, hK d (z.1 - y) ε * F (y, z.2)) * φ z) =
        (∫ z in Q, f z * φ z) - ∫ z in Q, (∫ y, hK d (z.1 - y) ε * F (y, z.2)) * φ z := by
      simp_rw [sub_mul]; exact integral_sub hf_φ_int hGF_φ_int
    have hD : (∫ x in (Ω : Set (Space d)), w₀ x * φ (x, 0)) =
        (∫ x in (Ω : Set (Space d)), u₀ x * φ (x, 0)) -
        ∫ x in (Ω : Set (Space d)), (∫ y, hK d (x - y) ε * F₀ y) * φ (x, 0) := by
      simp_rw [w₀, sub_mul]; exact integral_sub hu₀_φ_int hGF₀_φ_int
    linarith
  have hT1 : ∫ z in Q, inner ℝ (G z - gradVEps d ε F₀ F z) (dx φ z) =
      ∫ z, inner ℝ (tM hh HExt z) (dx ψ z) ∂μΩR := by
    have hrew : (fun z => inner ℝ (HExt z) (dx φ z)) =
        indicator Q (fun z => inner ℝ (G z - gradVEps d ε F₀ F z) (dx φ z)) := by
      funext z; dsimp only [HExt]
      by_cases hz : z ∈ Q
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, inner_zero_left]
    rw [← inticp, ← hrew]
    have hdx_eq : ∀ z, dx φ z = ∫ s : ℝ, tB hh (s - z.2) • dx ψ (z.1, s) := fun z => by
      rw [dx_tMT hh h2h ψ z]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      have : z.2 - s = -(s - z.2) := by ring
      rw [this, tB_ev hh]
    simp_rw [hdx_eq]
    exact itKC_i (tB_cd hh).continuous (tB_int hh)
      hH_int (dx_c ψ) hCdψ
  have hT2 : -(∫ z in Q, (u z - vEps d ε F₀ F z) * dt φ z) =
      ∫ z, tMD hh wExt z * ψ z ∂μΩR := by
    have hrew : (fun z => wExt z * dt φ z) =
        indicator Q (fun z => (u z - vEps d ε F₀ F z) * dt φ z) := by
      funext z; dsimp only [wExt]
      by_cases hz : z ∈ Q
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
    rw [← inticp, ← hrew, ← integral_neg]
    have hdt_eq : ∀ z, -(wExt z * dt φ z) = wExt z * ∫ s : ℝ, deriv (tB hh) (s - z.2) * ψ (z.1, s) := fun z => by
      rw [dt_tMT hh h2h ψ z, mul_neg, neg_neg]
    simp_rw [hdt_eq]
    exact itKC_m (tBd_cd hh).continuous (tBd_int hh)
      hw_int ψ.contDiff.continuous hCψ
  have hT3 : ∫ z in Q, (f z - ∫ y, hK d (z.1 - y) ε * F (y, z.2)) * φ z =
      ∫ z, tM hh gExt z * ψ z ∂μΩR := by
    have hrew : (fun z => gExt z * φ z) =
        indicator Q (fun z => (f z - ∫ y, hK d (z.1 - y) ε * F (y, z.2)) * φ z) := by
      funext z; dsimp only [gExt]
      by_cases hz : z ∈ Q
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
    rw [← inticp, ← hrew]
    have hφ_eq : ∀ z, φ z = ∫ s : ℝ, tB hh (s - z.2) * ψ (z.1, s) := fun z => by
      rw [tMT_ap hh h2h ψ z]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      have : z.2 - s = -(s - z.2) := by ring
      rw [this, tB_ev hh]
    simp_rw [hφ_eq]
    have hres := itKC_m (tB_cd hh).continuous (tB_int hh)
      hg_int ψ.contDiff.continuous hCψ
    simpa only [tM, smul_eq_mul] using hres
  have hT4 : ∫ x in (Ω : Set (Space d)), w₀ x * φ (x, 0) =
      ∫ z, (tB hh z.2 * w₀ z.1) * ψ z ∂μΩR := by
    have hφ0 : ∀ x : Space d, φ (x, 0) = ∫ s : ℝ, tB hh s * ψ (x, s) := fun x => by
      rw [tMT_ap hh h2h ψ (x, 0)]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      rw [zero_sub, tB_ev hh]
    have hprod_w₀ : Integrable (fun z : Space d × ℝ => (tB hh z.2 * w₀ z.1) * ψ z) μΩR := by
      refine ((hw₀_int.norm.mul_prod (tB_int hh)).const_mul Cψ).mono'
        (((tB_cd hh).continuous.comp continuous_snd).aestronglyMeasurable.mul
          (hw₀_int.aestronglyMeasurable.comp_fst) |>.mul ψ.contDiff.continuous.aestronglyMeasurable)
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (tB_nn hh z.2),
        Real.norm_eq_abs, mul_comm Cψ]
      calc tB hh z.2 * |w₀ z.1| * |ψ z|
          ≤ tB hh z.2 * |w₀ z.1| * Cψ :=
            mul_le_mul_of_nonneg_left (hCψ z) (mul_nonneg (tB_nn hh z.2) (abs_nonneg _))
        _ = |w₀ z.1| * tB hh z.2 * Cψ := by ring
    calc ∫ x in (Ω : Set (Space d)), w₀ x * φ (x, 0)
        = ∫ x in (Ω : Set (Space d)), ∫ s : ℝ, (tB hh s * w₀ x) * ψ (x, s) := by
          refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ => ?_
          rw [hφ0 x, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun s => by ring)
      _ = ∫ z, (tB hh z.2 * w₀ z.1) * ψ z ∂μΩR :=
          (integral_prod _ hprod_w₀).symm
  linarith
end MO418304
namespace MO418304
open OMA.S_mo_418304 MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal BigOperators Distributions
noncomputable def vT (d : ℕ) (T ε : ℝ) (F₀ : Space d → ℝ) (F : Space d × ℝ → ℝ)
    (z : Space d × ℝ) : ℝ :=
  indicator ((univ : Set (Space d)) ×ˢ Ioo 0 T) (vEps d ε F₀ F) z
noncomputable def gvT (d : ℕ) (T ε : ℝ) (F₀ : Space d → ℝ) (F : Space d × ℝ → ℝ)
    (z : Space d × ℝ) : Space d :=
  indicator ((univ : Set (Space d)) ×ˢ Ioo 0 T) (gradVEps d ε F₀ F) z
noncomputable def vS (d : ℕ) {T ε h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    (F₀ : Space d → ℝ) (F : Space d × ℝ → ℝ) (z : Space d × ℝ) : ℝ :=
  ∫ y : Space d, sB d hr y * tM hh (vT d T ε F₀ F) (z.1 - y, z.2)
lemma vE_m (d : ℕ) (ε : ℝ) {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F) :
    Measurable (vEps d ε F₀ F) := by
  unfold vEps
  have hm1 : Measurable (fun p : (Space d × ℝ) × Space d =>
      hK d (p.1.1 - p.2) (p.1.2 + ε) * F₀ p.2) :=
    ((mhK d).comp
      (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
        ((continuous_snd.comp continuous_fst).add continuous_const)).measurable).mul
      (hF₀_m.comp measurable_snd)
  have hm2 : Measurable (fun p : (Space d × ℝ) × (Space d × ℝ) =>
      indicator {w : Space d × ℝ | w.2 < p.1.2}
        (fun w => hK d (p.1.1 - w.1) (p.1.2 - w.2 + ε) * F w) p.2) := by
    have hrew : (fun p : (Space d × ℝ) × (Space d × ℝ) =>
        indicator {w : Space d × ℝ | w.2 < p.1.2}
          (fun w => hK d (p.1.1 - w.1) (p.1.2 - w.2 + ε) * F w) p.2) =
        indicator {p : (Space d × ℝ) × (Space d × ℝ) | p.2.2 < p.1.2}
          (fun p => hK d (p.1.1 - p.2.1) (p.1.2 - p.2.2 + ε) * F p.2) := by
      funext p; by_cases hlt : p.2.2 < p.1.2 <;> simp [indicator, hlt]
    rw [hrew]
    exact (((mhK d).comp
      (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).prodMk
        (((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).add continuous_const)).measurable).mul
      (hF_m.comp measurable_snd)).indicator
      (measurableSet_lt (continuous_snd.comp continuous_snd).measurable
        (continuous_snd.comp continuous_fst).measurable)
  exact hm1.stronglyMeasurable.integral_prod_right'.measurable.add
    hm2.stronglyMeasurable.integral_prod_right'.measurable
lemma gvE_m (d : ℕ) (ε : ℝ) {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F) :
    Measurable (gradVEps d ε F₀ F) := by
  unfold gradVEps
  have hm1 : Measurable (fun p : (Space d × ℝ) × Space d =>
      F₀ p.2 • ghK d (p.1.1 - p.2) (p.1.2 + ε)) :=
    (hF₀_m.comp measurable_snd).smul ((mghK d).comp
      (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
        ((continuous_snd.comp continuous_fst).add continuous_const)).measurable)
  have hm2 : Measurable (fun p : (Space d × ℝ) × (Space d × ℝ) =>
      indicator {w : Space d × ℝ | w.2 < p.1.2}
        (fun w => F w • ghK d (p.1.1 - w.1) (p.1.2 - w.2 + ε)) p.2) := by
    have hrew : (fun p : (Space d × ℝ) × (Space d × ℝ) =>
        indicator {w : Space d × ℝ | w.2 < p.1.2}
          (fun w => F w • ghK d (p.1.1 - w.1) (p.1.2 - w.2 + ε)) p.2) =
        indicator {p : (Space d × ℝ) × (Space d × ℝ) | p.2.2 < p.1.2}
          (fun p => F p.2 • ghK d (p.1.1 - p.2.1) (p.1.2 - p.2.2 + ε)) := by
      funext p; by_cases hlt : p.2.2 < p.1.2 <;> simp [indicator, hlt]
    rw [hrew]
    exact ((hF_m.comp measurable_snd).smul ((mghK d).comp
      (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).prodMk
        (((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).add continuous_const)).measurable)).indicator
      (measurableSet_lt (continuous_snd.comp continuous_snd).measurable
        (continuous_snd.comp continuous_fst).measurable)
  exact hm1.stronglyMeasurable.integral_prod_right'.measurable.add
    hm2.stronglyMeasurable.integral_prod_right'.measurable
lemma vT_nn (d : ℕ) (T ε : ℝ) {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w) (z : Space d × ℝ) :
    0 ≤ vT d T ε F₀ F z := by
  unfold vT
  by_cases hz : z ∈ (univ : Set (Space d)) ×ˢ Ioo 0 T
  · rw [indicator_of_mem hz]; exact vE_nn d (ε := ε) hF₀_nn hF_nn z
  · rw [indicator_of_notMem hz]
lemma vT_bd (d : ℕ) {T ε : ℝ} (hε : 0 < ε) {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume) (z : Space d × ℝ) :
    vT d T ε F₀ F z ≤ (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w) := by
  unfold vT
  by_cases hz : z ∈ (univ : Set (Space d)) ×ˢ Ioo 0 T
  · rw [indicator_of_mem hz]
    exact vE_bd d hε hF₀_nn hF_nn hF₀_int hF_int hz.2.1.le
  · rw [indicator_of_notMem hz]
    exact mul_nonneg (by positivity) (add_nonneg (integral_nonneg hF₀_nn) (integral_nonneg hF_nn))
lemma gvT_bd (d : ℕ) {T ε : ℝ} (hε : 0 < ε) {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume) (z : Space d × ℝ) :
    ‖gvT d T ε F₀ F z‖ ≤
      (1 / Real.sqrt ε) * (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w) := by
  unfold gvT
  by_cases hz : z ∈ (univ : Set (Space d)) ×ˢ Ioo 0 T
  · rw [indicator_of_mem hz]
    exact gvE_bd d hε hF₀_nn hF_nn hF₀_int hF_int hz.2.1.le
  · rw [indicator_of_notMem hz, norm_zero]
    exact mul_nonneg (by positivity) (add_nonneg (integral_nonneg hF₀_nn) (integral_nonneg hF_nn))
lemma vTM_nn (d : ℕ) {T ε h : ℝ} (hh : 0 < h)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w) (z : Space d × ℝ) :
    0 ≤ tM hh (vT d T ε F₀ F) z := by
  unfold tM
  exact integral_nonneg fun t => smul_nonneg (tB_nn hh _) (vT_nn d T ε hF₀_nn hF_nn _)
lemma vTM_bd (d : ℕ) {T ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume) (z : Space d × ℝ) :
    tM hh (vT d T ε F₀ F) z ≤
      (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w) := by
  let Mv : ℝ := (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w)
  have hMv : 0 ≤ Mv := mul_nonneg (by positivity) (add_nonneg (integral_nonneg hF₀_nn) (integral_nonneg hF_nn))
  unfold tM
  simp_rw [smul_eq_mul]
  have hm : Measurable (fun t : ℝ => tB hh (z.2 - t) * vT d T ε F₀ F (z.1, t)) :=
    ((tB_cd hh).continuous.comp (continuous_const.sub continuous_id)).measurable.mul
      (((vE_m d ε hF₀_m hF_m).indicator (MeasurableSet.univ.prod measurableSet_Ioo)).comp
        (continuous_const.prodMk continuous_id).measurable)
  have hdom : Integrable (fun t : ℝ => tB hh (z.2 - t) * Mv) volume :=
    ((tB_int hh).comp_sub_left z.2).mul_const Mv
  have hint : Integrable (fun t : ℝ => tB hh (z.2 - t) * vT d T ε F₀ F (z.1, t)) volume :=
    hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tB_nn hh _) (vT_nn d T ε hF₀_nn hF_nn _))]
      exact mul_le_mul_of_nonneg_left (vT_bd d hε hF₀_nn hF_nn hF₀_int hF_int _) (tB_nn hh _))
  calc ∫ t : ℝ, tB hh (z.2 - t) * vT d T ε F₀ F (z.1, t)
      ≤ ∫ t : ℝ, tB hh (z.2 - t) * Mv :=
        integral_mono hint hdom fun t =>
          mul_le_mul_of_nonneg_left (vT_bd d hε hF₀_nn hF_nn hF₀_int hF_int _) (tB_nn hh _)
    _ = Mv := by
        rw [integral_mul_const, integral_sub_left_eq_self (tB hh) volume z.2,
          tB_i hh, one_mul]
lemma gvTM_bd (d : ℕ) {T ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume) (z : Space d × ℝ) :
    ‖tM hh (gvT d T ε F₀ F) z‖ ≤
      (1 / Real.sqrt ε) * (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w) := by
  let Mg : ℝ := (1 / Real.sqrt ε) * (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w)
  unfold tM
  calc ‖∫ t : ℝ, tB hh (z.2 - t) • gvT d T ε F₀ F (z.1, t)‖
      ≤ ∫ t : ℝ, ‖tB hh (z.2 - t) • gvT d T ε F₀ F (z.1, t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, tB hh (z.2 - t) * Mg := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (((tB_int hh).comp_sub_left z.2).mul_const Mg) (ae_of_all _ fun t => ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tB_nn hh _)]
        exact mul_le_mul_of_nonneg_left (gvT_bd d (T := T) hε hF₀_nn hF_nn hF₀_int hF_int _) (tB_nn hh _)
    _ = Mg := by
        rw [integral_mul_const, integral_sub_left_eq_self (tB hh) volume z.2,
          tB_i hh, one_mul]
lemma vTM_hg (d : ℕ) {T ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume)
    (x : Space d) (s : ℝ) :
    HasGradientAt (fun x' => tM hh (vT d T ε F₀ F) (x', s))
      (tM hh (gvT d T ε F₀ F) (x, s)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let Mv : ℝ := (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w)
  let Mg : ℝ := (1 / Real.sqrt ε) * (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w)
  have hMv : 0 ≤ Mv := mul_nonneg (by positivity) (add_nonneg (integral_nonneg hF₀_nn) (integral_nonneg hF_nn))
  have hMg : 0 ≤ Mg := mul_nonneg (by positivity) (add_nonneg (integral_nonneg hF₀_nn) (integral_nonneg hF_nn))
  have hfun : (fun x' : Space d => tM hh (vT d T ε F₀ F) (x', s)) =
      fun x' => ∫ t : ℝ, tB hh (s - t) * vT d T ε F₀ F (x', t) := by
    funext x'; unfold tM; simp [smul_eq_mul]
  rw [hfun]
  have hm_g : Measurable (fun t : ℝ => tB hh (s - t) • gvT d T ε F₀ F (x, t)) :=
    ((tB_cd hh).continuous.comp (continuous_const.sub continuous_id)).measurable.smul
      (((gvE_m d ε hF₀_m hF_m).indicator (MeasurableSet.univ.prod measurableSet_Ioo)).comp
        (continuous_const.prodMk continuous_id).measurable)
  have hint_g : Integrable (fun t : ℝ => tB hh (s - t) • gvT d T ε F₀ F (x, t)) volume :=
    (((tB_int hh).comp_sub_left s).mul_const Mg).mono' hm_g.aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tB_nn hh _)]
        exact mul_le_mul_of_nonneg_left
          (show ‖gvT d T ε F₀ F (x, t)‖ ≤ Mg from gvT_bd d (T := T) hε hF₀_nn hF_nn hF₀_int hF_int _)
          (tB_nn hh _))
  have hfd : HasFDerivAt (fun x' : Space d => ∫ t : ℝ, tB hh (s - t) * vT d T ε F₀ F (x', t))
      (∫ t : ℝ, InnerProductSpace.toDual ℝ (Space d) (tB hh (s - t) • gvT d T ε F₀ F (x, t))) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun x' t => tB hh (s - t) * vT d T ε F₀ F (x', t))
      (F' := fun x' t => InnerProductSpace.toDual ℝ (Space d) (tB hh (s - t) • gvT d T ε F₀ F (x', t)))
      (bound := fun t => tB hh (s - t) * Mg) (s := univ) univ_mem ?_ ?_ ?_ ?_
      (((tB_int hh).comp_sub_left s).mul_const Mg) ?_
    · refine Filter.Eventually.of_forall fun x' => ?_
      have hm : Measurable (fun t : ℝ => tB hh (s - t) * vT d T ε F₀ F (x', t)) :=
        ((tB_cd hh).continuous.comp (continuous_const.sub continuous_id)).measurable.mul
          (((vE_m d ε hF₀_m hF_m).indicator (MeasurableSet.univ.prod measurableSet_Ioo)).comp
            (continuous_const.prodMk continuous_id).measurable)
      exact hm.aestronglyMeasurable
    · have hm : Measurable (fun t : ℝ => tB hh (s - t) * vT d T ε F₀ F (x, t)) :=
        ((tB_cd hh).continuous.comp (continuous_const.sub continuous_id)).measurable.mul
          (((vE_m d ε hF₀_m hF_m).indicator (MeasurableSet.univ.prod measurableSet_Ioo)).comp
            (continuous_const.prodMk continuous_id).measurable)
      refine (((tB_int hh).comp_sub_left s).mul_const Mv).mono' hm.aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tB_nn hh _) (vT_nn d T ε hF₀_nn hF_nn _))]
      exact mul_le_mul_of_nonneg_left (vT_bd d hε hF₀_nn hF_nn hF₀_int hF_int _) (tB_nn hh _)
    · exact ((InnerProductSpace.toDual ℝ (Space d)).continuous.measurable.comp hm_g).aestronglyMeasurable
    · refine ae_of_all _ fun t x' _ => ?_
      rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_of_nonneg (tB_nn hh _)]
      exact mul_le_mul_of_nonneg_left
        (show ‖gvT d T ε F₀ F (x', t)‖ ≤ Mg from gvT_bd d (T := T) hε hF₀_nn hF_nn hF₀_int hF_int _)
        (tB_nn hh _)
    · refine ae_of_all _ fun t x' _ => ?_
      by_cases ht : t ∈ Ioo 0 T
      · have hrew : (fun x'' => tB hh (s - t) * vT d T ε F₀ F (x'', t)) =
            fun x'' => tB hh (s - t) * vEps d ε F₀ F (x'', t) := by
          funext x''; unfold vT
          rw [indicator_of_mem (show (x'', t) ∈ (univ : Set (Space d)) ×ˢ Ioo 0 T from ⟨mem_univ _, ht⟩)]
        rw [hrew]
        have hgv : gvT d T ε F₀ F (x', t) = gradVEps d ε F₀ F (x', t) := by
          unfold gvT
          rw [indicator_of_mem (show (x', t) ∈ (univ : Set (Space d)) ×ˢ Ioo 0 T from ⟨mem_univ _, ht⟩)]
        rw [hgv]
        have hg := vE_hg d hε hF₀_nn hF_nn hF₀_int hF_int x' ht.1.le
        have hf := (hasGradientAt_iff_hasFDerivAt.mp hg).const_mul (tB hh (s - t))
        refine hf.congr_fderiv ?_
        ext v; simp
      · have hrew : (fun x'' => tB hh (s - t) * vT d T ε F₀ F (x'', t)) = fun _ => 0 := by
          funext x''; unfold vT
          rw [indicator_of_notMem (show (x'', t) ∉ (univ : Set (Space d)) ×ˢ Ioo 0 T from fun h => ht h.2), mul_zero]
        have hgv : gvT d T ε F₀ F (x', t) = 0 := by
          unfold gvT
          rw [indicator_of_notMem (show (x', t) ∉ (univ : Set (Space d)) ×ˢ Ioo 0 T from fun h => ht h.2)]
        rw [hrew, hgv, smul_zero, map_zero]
        exact hasFDerivAt_const (0 : ℝ) x'
  refine hfd.congr_fderiv ?_
  change (∫ t : ℝ, (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap
      (tB hh (s - t) • gvT d T ε F₀ F (x, t))) =
    (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap
      (∫ t : ℝ, tB hh (s - t) • gvT d T ε F₀ F (x, t))
  exact (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap.integral_comp_comm hint_g
lemma vTM_cs (d : ℕ) {T ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume) (s : ℝ) :
    Continuous (fun x : Space d => tM hh (vT d T ε F₀ F) (x, s)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hasGradientAt_iff_hasFDerivAt.mp
      (vTM_hg d hε hh hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int x s)).continuousAt
lemma gvTM_cs (d : ℕ) {T ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume) (s : ℝ) :
    Continuous (fun x : Space d => tM hh (gvT d T ε F₀ F) (x, s)) := by
  let Mg : ℝ := (1 / Real.sqrt ε) * (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w)
  unfold tM
  refine continuous_of_dominated (bound := fun t => tB hh (s - t) * Mg) ?_ ?_
    (((tB_int hh).comp_sub_left s).mul_const Mg) ?_
  · intro x
    have hm : Measurable (fun t : ℝ => tB hh (s - t) • gvT d T ε F₀ F (x, t)) :=
      ((tB_cd hh).continuous.comp (continuous_const.sub continuous_id)).measurable.smul
        (((gvE_m d ε hF₀_m hF_m).indicator (MeasurableSet.univ.prod measurableSet_Ioo)).comp
          (continuous_const.prodMk continuous_id).measurable)
    exact hm.aestronglyMeasurable
  · intro x; refine ae_of_all _ fun t => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tB_nn hh _)]
    exact mul_le_mul_of_nonneg_left (gvT_bd d hε hF₀_nn hF_nn hF₀_int hF_int _) (tB_nn hh _)
  · refine ae_of_all _ fun t => ?_
    by_cases ht : t ∈ Ioo 0 T
    · have hrew : (fun x : Space d => tB hh (s - t) • gvT d T ε F₀ F (x, t)) =
          fun x => tB hh (s - t) • gradVEps d ε F₀ F (x, t) := by
        funext x; unfold gvT
        rw [indicator_of_mem (show (x, t) ∈ (univ : Set (Space d)) ×ˢ Ioo 0 T from ⟨mem_univ _, ht⟩)]
      rw [hrew]
      exact (gvE_cs d hε hF₀_nn hF_nn hF₀_int hF_int ht.1.le).const_smul (tB hh (s - t))
    · have hrew : (fun x : Space d => tB hh (s - t) • gvT d T ε F₀ F (x, t)) = fun _ => 0 := by
        funext x; unfold gvT
        rw [indicator_of_notMem (show (x, t) ∉ (univ : Set (Space d)) ×ˢ Ioo 0 T from fun h => ht h.2), smul_zero]
      rw [hrew]; exact continuous_const
lemma vS_nn (d : ℕ) {T ε h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w) (z : Space d × ℝ) :
    0 ≤ vS d (T := T) (ε := ε) hh hr F₀ F z :=
  integral_nonneg fun y => mul_nonneg (sB_nn d hr y) (vTM_nn d hh hF₀_nn hF_nn _)
lemma vS_cd (d : ℕ) {T ε h r : ℝ} (hε : 0 < ε) (hh : 0 < h) (hr : 0 < r)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume) :
    ContDiff ℝ (⊤ : ℕ∞) (vS d (T := T) (ε := ε) hh hr F₀ F) := by
  let _ : (volume : Measure (Space d × ℝ)).IsAddLeftInvariant := spaceTime_isAddLeftInvariant d
  let _ : (volume : Measure (Space d × ℝ)).IsNegInvariant := spaceTime_isNegInvariant d
  let K : Space d × ℝ → ℝ := fun p => sB d hr p.1 * tB hh p.2
  have hK_cd : ContDiff ℝ (⊤ : ℕ∞) K :=
    ((sB_cd d hr).comp contDiff_fst).mul ((tB_cd hh).comp contDiff_snd)
  have hK_cs : HasCompactSupport K := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((sB_cs d hr).prod (tB_cs hh)) fun p hp => ?_
    refine ⟨?_, ?_⟩
    · by_contra hnot
      exact hp (by dsimp only [K]; rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul])
    · by_contra hnot
      exact hp (by dsimp only [K]; rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero])
  let Mv : ℝ := (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w)
  have hvT_meas : Measurable (vT d T ε F₀ F) :=
    (vE_m d ε hF₀_m hF_m).indicator (MeasurableSet.univ.prod measurableSet_Ioo)
  have hvT_loc : LocallyIntegrable (vT d T ε F₀ F) volume := by
    intro x
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
    have hK : IsCompact (Metric.closedBall x 1) := isCompact_closedBall x 1
    exact (integrableOn_const (C := Mv) (s := Metric.closedBall x 1) (μ := volume) (hs := hK.measure_lt_top.ne)).mono'
      hvT_meas.aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (vT_nn d T ε hF₀_nn hF_nn z)]
        exact vT_bd d hε hF₀_nn hF_nn hF₀_int hF_int z)
  have hconv_cd : ContDiff ℝ (⊤ : ℕ∞)
      (convolution K (vT d T ε F₀ F) (ContinuousLinearMap.lsmul ℝ ℝ) volume) :=
    hK_cs.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hK_cd hvT_loc
  have heq : convolution K (vT d T ε F₀ F) (ContinuousLinearMap.lsmul ℝ ℝ) volume =
      vS d (T := T) (ε := ε) hh hr F₀ F := by
    funext z
    dsimp only [convolution_def, vS]
    have hprod_int : Integrable (fun p : Space d × ℝ => K p * vT d T ε F₀ F (z - p)) (volume.prod volume) := by
      have hK_int : Integrable K (volume.prod volume) :=
        ((sB_cd d hr).continuous.integrable_of_hasCompactSupport
          (sB_cs d hr)).mul_prod (tB_int hh)
      refine (hK_int.const_mul Mv).mono'
        ((hK_cd.continuous.measurable.mul (hvT_meas.comp (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      have hK_nn : 0 ≤ K p := mul_nonneg (sB_nn d hr p.1) (tB_nn hh p.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK_nn (vT_nn d T ε hF₀_nn hF_nn _)), mul_comm Mv]
      exact mul_le_mul_of_nonneg_left (vT_bd d hε hF₀_nn hF_nn hF₀_int hF_int _) hK_nn
    have hrew : (fun p : Space d × ℝ => (ContinuousLinearMap.lsmul ℝ ℝ (K p)) (vT d T ε F₀ F (z - p))) =
        fun p => K p * vT d T ε F₀ F (z - p) := by funext p; simp
    rw [hrew, Measure.volume_eq_prod (Space d) ℝ, integral_prod _ hprod_int]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [K, tM]
    simp_rw [mul_assoc, smul_eq_mul]
    rw [integral_const_mul]
    congr 1
    change ∫ r' : ℝ, tB hh r' * vT d T ε F₀ F (z.1 - y, z.2 - r') =
      ∫ t : ℝ, tB hh (z.2 - t) * vT d T ε F₀ F (z.1 - y, t)
    rw [← integral_sub_left_eq_self (fun r' => tB hh r' * vT d T ε F₀ F (z.1 - y, z.2 - r')) volume z.2]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only; rw [sub_sub_cancel]
  rwa [heq] at hconv_cd
lemma dx_vS (d : ℕ) {T ε h r : ℝ} (hε : 0 < ε) (hh : 0 < h) (hr : 0 < r)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume) (z : Space d × ℝ) :
    dx (vS d (T := T) (ε := ε) hh hr F₀ F) z =
      ∫ y : Space d, sB d hr y • tM hh (gvT d T ε F₀ F) (z.1 - y, z.2) := by
  let Mv : ℝ := (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w)
  let Mg : ℝ := (1 / Real.sqrt ε) * (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w)
  have hsb_int : Integrable (sB d hr) volume :=
    (sB_cd d hr).continuous.integrable_of_hasCompactSupport (sB_cs d hr)
  have hv_cont : Continuous (fun x => tM hh (vT d T ε F₀ F) (x, z.2)) :=
    vTM_cs d hε hh hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int z.2
  have hgv_cont : Continuous (fun x => tM hh (gvT d T ε F₀ F) (x, z.2)) :=
    gvTM_cs d hε hh hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int z.2
  have hint_g : Integrable (fun y : Space d => sB d hr y • tM hh (gvT d T ε F₀ F) (z.1 - y, z.2)) volume :=
    (hsb_int.mul_const Mg).mono'
      (((sB_cd d hr).continuous.smul (hgv_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sB_nn d hr y)]
        exact mul_le_mul_of_nonneg_left
          (show ‖tM hh (gvT d T ε F₀ F) (z.1 - y, z.2)‖ ≤ Mg from
            gvTM_bd d (T := T) hε hh hF₀_nn hF_nn hF₀_int hF_int _)
          (sB_nn d hr y))
  have hfd : HasFDerivAt (fun x' : Space d => vS d (T := T) (ε := ε) hh hr F₀ F (x', z.2))
      (∫ y : Space d, InnerProductSpace.toDual ℝ (Space d)
        (sB d hr y • tM hh (gvT d T ε F₀ F) (z.1 - y, z.2))) z.1 := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun x' y => sB d hr y * tM hh (vT d T ε F₀ F) (x' - y, z.2))
      (F' := fun x' y => InnerProductSpace.toDual ℝ (Space d)
        (sB d hr y • tM hh (gvT d T ε F₀ F) (x' - y, z.2)))
      (bound := fun y => sB d hr y * Mg) (s := univ) univ_mem ?_ ?_ ?_ ?_
      (hsb_int.mul_const Mg) ?_
    · exact Filter.Eventually.of_forall fun x' =>
        ((sB_cd d hr).continuous.mul (hv_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine (hsb_int.mul_const Mv).mono'
        (((sB_cd d hr).continuous.mul (hv_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sB_nn d hr y) (vTM_nn d hh hF₀_nn hF_nn _))]
          exact mul_le_mul_of_nonneg_left (vTM_bd d hε hh hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int _)
            (sB_nn d hr y))
    · exact ((InnerProductSpace.toDual ℝ (Space d)).continuous.comp
        ((sB_cd d hr).continuous.smul (hgv_cont.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
    · refine ae_of_all _ fun y x' _ => ?_
      rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sB_nn d hr y)]
      exact mul_le_mul_of_nonneg_left
        (show ‖tM hh (gvT d T ε F₀ F) (x' - y, z.2)‖ ≤ Mg from
          gvTM_bd d (T := T) hε hh hF₀_nn hF_nn hF₀_int hF_int _)
        (sB_nn d hr y)
    · refine ae_of_all _ fun y x' _ => ?_
      have hg := vTM_hg d (T := T) hε hh hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int (x' - y) z.2
      have hf := (hasGradientAt_iff_hasFDerivAt.mp hg).comp x' ((hasFDerivAt_id x').sub_const y)
      refine (hf.const_mul (sB d hr y)).congr_fderiv ?_
      ext v; simp
  have hcomm : (∫ y : Space d, InnerProductSpace.toDual ℝ (Space d)
        (sB d hr y • tM hh (gvT d T ε F₀ F) (z.1 - y, z.2))) =
      InnerProductSpace.toDual ℝ (Space d)
        (∫ y : Space d, sB d hr y • tM hh (gvT d T ε F₀ F) (z.1 - y, z.2)) := by
    change (∫ y : Space d, (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap
        (sB d hr y • tM hh (gvT d T ε F₀ F) (z.1 - y, z.2))) =
      (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap
        (∫ y : Space d, sB d hr y • tM hh (gvT d T ε F₀ F) (z.1 - y, z.2))
    exact (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap.integral_comp_comm hint_g
  unfold dx
  exact (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv hcomm)).gradient
lemma dx_vS_bd (d : ℕ) {T ε h r : ℝ} (hε : 0 < ε) (hh : 0 < h) (hr : 0 < r)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume) (z : Space d × ℝ) :
    ‖dx (vS d (T := T) (ε := ε) hh hr F₀ F) z‖ ≤
      (1 / Real.sqrt ε) * (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w) := by
  let Mg : ℝ := (1 / Real.sqrt ε) * (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w)
  have hsb_int : Integrable (sB d hr) volume :=
    (sB_cd d hr).continuous.integrable_of_hasCompactSupport (sB_cs d hr)
  rw [dx_vS d hε hh hr hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int z]
  calc ‖∫ y : Space d, sB d hr y • tM hh (gvT d T ε F₀ F) (z.1 - y, z.2)‖
      ≤ ∫ y : Space d, ‖sB d hr y • tM hh (gvT d T ε F₀ F) (z.1 - y, z.2)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : Space d, sB d hr y * Mg := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hsb_int.mul_const Mg)
          (ae_of_all _ fun y => ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sB_nn d hr y)]
        exact mul_le_mul_of_nonneg_left (gvTM_bd d (T := T) hε hh hF₀_nn hF_nn hF₀_int hF_int _) (sB_nn d hr y)
    _ = Mg := by rw [integral_mul_const, sB_i d hr, one_mul]
lemma ts_vS (d : ℕ) {T ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume) (z : Space d × ℝ) :
    Tendsto (fun k : ℕ => vS d (T := T) (ε := ε) hh
        (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity) F₀ F z)
      atTop (nhds (tM hh (vT d T ε F₀ F) z)) := by
  let φk : ℕ → ContDiffBump (0 : Space d) := fun k => sBO d (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
  have hrOut : Tendsto (fun k : ℕ => (φk k).rOut) atTop (nhds 0) := by
    have : (fun k : ℕ => (φk k).rOut) = fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) := rfl
    rw [this]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcont := vTM_cs d (T := T) hε hh hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int z.2
  have hlim := ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure (Space d)))
    hrOut hcont z.1
  exact hlim.congr fun k => by
    dsimp only [convolution_def, vS, sB, φk]
    simp
lemma ts_dxvS (d : ℕ) {T ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume) (z : Space d × ℝ) :
    Tendsto (fun k : ℕ => dx (vS d (T := T) (ε := ε) hh
        (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity) F₀ F) z)
      atTop (nhds (tM hh (gvT d T ε F₀ F) z)) := by
  let φk : ℕ → ContDiffBump (0 : Space d) := fun k => sBO d (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
  have hrOut : Tendsto (fun k : ℕ => (φk k).rOut) atTop (nhds 0) := by
    have : (fun k : ℕ => (φk k).rOut) = fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) := rfl
    rw [this]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcont := gvTM_cs d (T := T) hε hh hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int z.2
  have hlim := ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure (Space d)))
    hrOut hcont z.1
  exact hlim.congr fun k => by
    rw [dx_vS d hε hh _ hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int z]
    dsimp only [convolution_def, sB, φk]
    simp
noncomputable def tC {T κ h : ℝ} (hκ : κ < T - 2 * κ) (hh : 0 < h) (s : ℝ) : ℝ :=
  (1 - sR hκ s) * sR (show -2 * h < -h by linarith) s
lemma tC_cd {T κ h : ℝ} (hκ : κ < T - 2 * κ) (hh : 0 < h) :
    ContDiff ℝ (⊤ : ℕ∞) (tC hκ hh) :=
  (contDiff_const.sub (sR_cd hκ)).mul (sR_cd _)
lemma tC_nn {T κ h : ℝ} (hκ : κ < T - 2 * κ) (hh : 0 < h) (s : ℝ) :
    0 ≤ tC hκ hh s :=
  mul_nonneg (sub_nonneg.mpr (sR_le1 hκ s)) (sR_nn _ s)
lemma tC_le1 {T κ h : ℝ} (hκ : κ < T - 2 * κ) (hh : 0 < h) (s : ℝ) :
    tC hκ hh s ≤ 1 := by
  unfold tC
  have h1 : 1 - sR hκ s ≤ 1 := by linarith [sR_nn hκ s]
  have h2 : sR (show -2 * h < -h by linarith) s ≤ 1 := sR_le1 _ s
  nlinarith [sub_nonneg.mpr (sR_le1 hκ s), sR_nn (show -2 * h < -h by linarith) s]
lemma tC_sp {T κ h : ℝ} (hκ : κ < T - 2 * κ) (hh : 0 < h) :
    Function.support (tC hκ hh) ⊆ Icc (-2 * h) (T - 2 * κ) := by
  intro s hs
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    exact hs (by unfold tC; rw [sR_z _ hlt.le, mul_zero])
  · by_contra hgt; push Not at hgt
    exact hs (by unfold tC; rw [sR_1 hκ hgt.le, sub_self, zero_mul])
lemma tC_cs {T κ h : ℝ} (hκ : κ < T - 2 * κ) (hh : 0 < h) :
    HasCompactSupport (tC hκ hh) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (tC_sp hκ hh)
lemma tC_hd {T κ h : ℝ} (hκ : κ < T - 2 * κ) (hh : 0 < h)
    {s : ℝ} (hs : -h < s) :
    HasDerivAt (tC hκ hh) (-iB hκ s) s := by
  have hev : tC hκ hh =ᶠ[nhds s] fun r => 1 - sR hκ r := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    unfold tC
    rw [sR_1 _ (mem_Ioi.mp hr).le, mul_one]
  refine ((hasDerivAt_const s (1 : ℝ)).sub (sR_hd hκ s)).congr_of_eventuallyEq hev |>.congr_deriv ?_
  ring
lemma tM_tQp {d : ℕ} {Ω : Opens (Space d)} {T h : ℝ} (hh : 0 < h)
    (φ : 𝓓(OMA.S_mo_418304.cylinder Ω T, ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (tM hh (φ : Space d × ℝ → ℝ)) ∧
    (∀ z, dx (tM hh (φ : Space d × ℝ → ℝ)) z = tM hh (dx φ) z) ∧
    (∀ x, x ∉ Prod.fst '' tsupport (φ : Space d × ℝ → ℝ) →
      ∀ s, tM hh (φ : Space d × ℝ → ℝ) (x, s) = 0) := by
  have heq : tM hh (φ : Space d × ℝ → ℝ) =
      fun z : Space d × ℝ => ∫ r : ℝ, tB hh r * φ (z.1, z.2 - r) := by
    funext z; unfold tM; simp_rw [smul_eq_mul]
    rw [← integral_sub_left_eq_self (fun r => tB hh r * φ (z.1, z.2 - r)) volume z.2]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only; rw [sub_sub_cancel]
  refine ⟨by rw [heq]; exact tM_cd hh φ.contDiff φ.hasCompactSupport, ?_, ?_⟩
  · intro z
    have hdx_cont := dx_c φ
    obtain ⟨M0, hM0⟩ := hdx_cont.bounded_above_of_compact_support (dx_cs φ)
    let M : ℝ := max M0 0
    have hM : ∀ w, ‖dx φ w‖ ≤ M := fun w => (hM0 w).trans (le_max_left _ _)
    have hint_g : Integrable (fun r : ℝ => tB hh r • dx φ (z.1, z.2 - r)) volume :=
      ((tB_int hh).const_mul M).mono'
        (((tB_cd hh).continuous.smul
          (hdx_cont.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable)
        (ae_of_all _ fun r => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tB_nn hh r), mul_comm]
          exact mul_le_mul_of_nonneg_right (hM _) (tB_nn hh r))
    have hfd : HasFDerivAt (fun x : Space d => ∫ r : ℝ, tB hh r * φ (x, z.2 - r))
        (∫ r : ℝ, InnerProductSpace.toDual ℝ (Space d) (tB hh r • dx φ (z.1, z.2 - r))) z.1 := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
        (F := fun x r => tB hh r * φ (x, z.2 - r))
        (F' := fun x r => InnerProductSpace.toDual ℝ (Space d) (tB hh r • dx φ (x, z.2 - r)))
        (bound := fun r => M * tB hh r) (s := univ) univ_mem ?_ ?_ ?_ ?_
        ((tB_int hh).const_mul M) ?_
      · exact Filter.Eventually.of_forall fun x =>
          ((tB_cd hh).continuous.mul
            (φ.contDiff.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable
      · obtain ⟨C0, hC0⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
        let C : ℝ := max C0 0
        refine ((tB_int hh).const_mul C).mono'
          (((tB_cd hh).continuous.mul
            (φ.contDiff.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable)
          (ae_of_all _ fun r => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tB_nn hh r), mul_comm C]
            exact mul_le_mul_of_nonneg_left
              ((by simpa [Real.norm_eq_abs] using hC0 (z.1, z.2 - r) : |φ (z.1, z.2 - r)| ≤ C0).trans (le_max_left _ _))
              (tB_nn hh r))
      · exact ((InnerProductSpace.toDual ℝ (Space d)).continuous.comp
          ((tB_cd hh).continuous.smul
            (hdx_cont.comp (continuous_const.prodMk (continuous_const.sub continuous_id))))).aestronglyMeasurable
      · refine ae_of_all _ fun r x _ => ?_
        rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (tB_nn hh r), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM _) (tB_nn hh r)
      · refine ae_of_all _ fun r x _ => ?_
        have hdiff : DifferentiableAt ℝ (fun x' => φ (x', z.2 - r)) x :=
          (φ.contDiff.comp (contDiff_id.prodMk contDiff_const)).differentiable (by decide) x
        refine ((hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt).const_mul (tB hh r)).congr_fderiv ?_
        ext v; simp [dx]
    have hcomm : (∫ r : ℝ, InnerProductSpace.toDual ℝ (Space d) (tB hh r • dx φ (z.1, z.2 - r))) =
        InnerProductSpace.toDual ℝ (Space d) (∫ r : ℝ, tB hh r • dx φ (z.1, z.2 - r)) := by
      change (∫ r : ℝ, (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap
          (tB hh r • dx φ (z.1, z.2 - r))) =
        (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap
          (∫ r : ℝ, tB hh r • dx φ (z.1, z.2 - r))
      exact (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap.integral_comp_comm hint_g
    have hgrad : dx (tM hh (φ : Space d × ℝ → ℝ)) z = ∫ r : ℝ, tB hh r • dx φ (z.1, z.2 - r) := by
      unfold dx; rw [heq]
      exact (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv hcomm)).gradient
    rw [hgrad]
    unfold tM
    rw [← integral_sub_left_eq_self (fun r => tB hh r • dx φ (z.1, z.2 - r)) volume z.2]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only; rw [sub_sub_cancel]
  · intro x hx s
    unfold tM
    have h0 : ∀ t : ℝ, tB hh (s - t) * φ (x, t) = 0 := fun t => by
      have hnot : (x, t) ∉ tsupport (φ : Space d × ℝ → ℝ) := fun hmem => hx ⟨(x, t), hmem, rfl⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    simp [smul_eq_mul, h0]
theorem mpp_iq {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Space d)} {T ε κ h δ : ℝ}
    (hT : 0 < T) (hΩ_fin : volume (Ω : Set (Space d)) < ⊤)
    (hε : 0 < ε) (_hκ0 : 0 < κ) (hκ6 : 6 * κ < T) (hh : 0 < h) (hhκ : 2 * h < κ) (hδ : 0 < δ)
    {u f : Space d × ℝ → ℝ} {u₀ : Space d → ℝ} {G : Space d × ℝ → Space d}
    (hu₀_lp : MemLp u₀ 2 (volume.restrict (Ω : Set (Space d))))
    (hf_int : IntegrableOn f (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) volume)
    (hu_lp : MemLp u 2 (volume.restrict (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))))
    (hG_lp : MemLp G 2 (volume.restrict (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))))
    (hweak : ∀ φ : 𝓓(beforeFinalTime Ω T, ℝ),
      (∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), inner ℝ (G z) (dx φ z) - u z * dt φ z) =
        (∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), f z * φ z) +
        ∫ x in (Ω : Set (Space d)), u₀ x * φ (x, 0))
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume)
    (hF_supp : ∀ w, w ∉ (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) → F w = 0)
    (hf_le_F : ∀ᵐ z ∂volume.restrict (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), f z ≤ F z)
    (hu₀_le_F₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (Space d)), u₀ x ≤ F₀ x) :
    let Q : Set (Space d × ℝ) := (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))
    let μΩR := (volume.restrict (Ω : Set (Space d))).prod (volume : Measure ℝ)
    let wExt : Space d × ℝ → ℝ := indicator Q (fun z => u z - vEps d ε F₀ F z)
    let HExt : Space d × ℝ → Space d := indicator Q (fun z => G z - gradVEps d ε F₀ F z)
    let hκ : κ < T - 2 * κ := by linarith
    let hδ2 : δ < 2 * δ := by linarith
    ∃ Mβ : ℝ, 0 ≤ Mβ ∧
      ∀ φ : 𝓓(OMA.S_mo_418304.cylinder Ω T, ℝ),
        (∫ z, tMD hh wExt z *
          (tC hκ hh z.2 * sR hδ2 (tM hh (φ : Space d × ℝ → ℝ) z -
            tM hh (vT d T ε F₀ F) z)) ∂μΩR) ≤
        (∫ z in Q, |F z - ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)|) +
        (∫ x in (Ω : Set (Space d)), |F₀ x - ∫ y : Space d, hK d (x - y) ε * F₀ y|) +
        Mβ * (eLpNorm HExt 2 μΩR).toReal *
          (eLpNorm (fun z => G z - dx φ z) 2 (volume.restrict Q)).toReal := by
  intro Q μΩR wExt HExt hκ hδ2
  have h2h : 2 * h < T := by linarith
  have hQ_m : MeasurableSet Q := (OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet
  have hQ_fin : volume Q < ⊤ := by
    change volume ((Ω : Set (Space d)) ×ˢ Ioo 0 T) < ⊤
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top hΩ_fin ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Space d))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_fin⟩
  obtain ⟨hw_int, hH_int, hg_int, hw₀_int, hw_lp, hH_lp, hweak_mol⟩ :=
    wd_mol hd hT hΩ_fin hε hh h2h hu₀_lp hf_int hu_lp hG_lp hweak
      hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int hF_supp
  let gExt : Space d × ℝ → ℝ := indicator Q (fun z => f z - ∫ y, hK d (z.1 - y) ε * F (y, z.2))
  let w₀ : Space d → ℝ := fun x => u₀ x - ∫ y, hK d (x - y) ε * F₀ y
  obtain ⟨Mβ, hMβ0, hMβ⟩ := sR_db hδ2
  refine ⟨Mβ, hMβ0, fun φ => ?_⟩
  obtain ⟨hφh_cd, hφh_dx, hφh_supp⟩ := tM_tQp hh φ
  let η : ℝ → ℝ := tC hκ hh
  let β : ℝ → ℝ := sR hδ2
  let β' : ℝ → ℝ := iB hδ2
  let φh : Space d × ℝ → ℝ := tM hh (φ : Space d × ℝ → ℝ)
  let vh : Space d × ℝ → ℝ := tM hh (vT d T ε F₀ F)
  let gvh : Space d × ℝ → Space d := tM hh (gvT d T ε F₀ F)
  let rk : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1)
  have hrk : ∀ k : ℕ, 0 < rk k := fun k => by dsimp only [rk]; positivity
  let vk : ℕ → Space d × ℝ → ℝ := fun k => vS d (T := T) (ε := ε) hh (hrk k) F₀ F
  let ψk_fun : ℕ → Space d × ℝ → ℝ := fun k z => η z.2 * β (φh z - vk k z)
  have hψk_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψk_fun k) := fun k =>
    ((tC_cd hκ hh).comp contDiff_snd).mul
      ((sR_cd hδ2).comp (hφh_cd.sub (vS_cd d hε hh (hrk k) hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int)))
  let Kφ : Set (Space d × ℝ) := (Prod.fst '' tsupport (φ : Space d × ℝ → ℝ)) ×ˢ Icc (-2 * h) (T - 2 * κ)
  have hKφ_comp : IsCompact Kφ := (φ.hasCompactSupport.image continuous_fst).prod isCompact_Icc
  have hKφ_sub : Kφ ⊆ (beforeFinalTime Ω (T - 2 * h) : Set (Space d × ℝ)) := by
    rintro ⟨x, s⟩ ⟨⟨z, hz, rfl⟩, _, hs_le⟩
    exact ⟨(φ.tsupport_subset hz).1, by change s < T - 2 * h; linarith⟩
  have hψk_supp : ∀ k, Function.support (ψk_fun k) ⊆ Kφ := fun k z hz => by
    refine ⟨?_, tC_sp hκ hh (fun hη0 => hz (by simp [ψk_fun, η, hη0]))⟩
    by_contra hx
    have hφ0 : φh z = 0 := hφh_supp z.1 hx z.2
    have hvk_nn : 0 ≤ vk k z := vS_nn d hh (hrk k) hF₀_nn hF_nn z
    have hβ0 : β (φh z - vk k z) = 0 := sR_z hδ2 (by linarith)
    exact hz (by simp [ψk_fun, β, hβ0])
  let ψk : ℕ → 𝓓(beforeFinalTime Ω (T - 2 * h), ℝ) := fun k =>
    TestFunction.mk (ψk_fun k) (hψk_cd k)
      (HasCompactSupport.of_support_subset_isCompact hKφ_comp (hψk_supp k))
      ((closure_minimal (hψk_supp k) hKφ_comp.isClosed).trans hKφ_sub)
  have hdx_ψk : ∀ k z, dx (ψk k) z =
      (η z.2 * β' (φh z - vk k z)) • (tM hh (dx φ) z - dx (vk k) z) := fun k z => by
    have hφh_d : HasGradientAt (fun x => φh (x, z.2)) (tM hh (dx φ) z) z.1 := by
      rw [← hφh_dx z]
      exact ((hφh_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by decide) z.1).hasGradientAt
    have hvk_d : HasGradientAt (fun x => vk k (x, z.2)) (dx (vk k) z) z.1 :=
      (((vS_cd d hε hh (hrk k) hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int).comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by decide) z.1).hasGradientAt
    have hsub_fd : HasFDerivAt (fun x => φh (x, z.2) - vk k (x, z.2))
        (InnerProductSpace.toDual ℝ (Space d) (tM hh (dx φ) z - dx (vk k) z)) z.1 := by
      have h1 := (hasGradientAt_iff_hasFDerivAt.mp hφh_d).sub (hasGradientAt_iff_hasFDerivAt.mp hvk_d)
      rwa [← map_sub] at h1
    have hβ_d : HasDerivAt β (β' (φh z - vk k z)) (φh z - vk k z) := sR_hd hδ2 _
    have hcomp_fd := hβ_d.comp_hasFDerivAt z.1 hsub_fd
    have hmul_fd := hcomp_fd.const_mul (η z.2)
    have hgrad : HasGradientAt (fun x => (ψk k : Space d × ℝ → ℝ) (x, z.2))
        ((η z.2 * β' (φh z - vk k z)) • (tM hh (dx φ) z - dx (vk k) z)) z.1 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hmul_fd.congr_fderiv ?_
      ext v; simp [mul_assoc]
    exact hgrad.gradient
  let ψlim : Space d × ℝ → ℝ := fun z => η z.2 * β (φh z - vh z)
  let dψlim : Space d × ℝ → Space d := fun z =>
    (η z.2 * β' (φh z - vh z)) • (tM hh (dx φ) z - gvh z)
  obtain ⟨Cdφ0, hCdφ0⟩ := (dx_c φ).bounded_above_of_compact_support (dx_cs φ)
  let Cdφ : ℝ := max Cdφ0 0
  have hCdφ : ∀ w, ‖dx φ w‖ ≤ Cdφ := fun w => (hCdφ0 w).trans (le_max_left _ _)
  have hdxφh_bd : ∀ z, ‖tM hh (dx φ) z‖ ≤ Cdφ := fun z => by
    unfold tM
    calc ‖∫ t : ℝ, tB hh (z.2 - t) • dx φ (z.1, t)‖
        ≤ ∫ t : ℝ, ‖tB hh (z.2 - t) • dx φ (z.1, t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, tB hh (z.2 - t) * Cdφ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (((tB_int hh).comp_sub_left z.2).mul_const Cdφ) (ae_of_all _ fun t => ?_)
          dsimp only
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tB_nn hh _)]
          exact mul_le_mul_of_nonneg_left (hCdφ _) (tB_nn hh _)
      _ = Cdφ := by
          rw [integral_mul_const, integral_sub_left_eq_self (tB hh) volume z.2,
            tB_i hh, one_mul]
  let Mg : ℝ := (1 / Real.sqrt ε) * (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w)
  have hMg0 : 0 ≤ Mg := mul_nonneg (by positivity) (add_nonneg (integral_nonneg hF₀_nn) (integral_nonneg hF_nn))
  have hH_mol_int : Integrable (tM hh HExt) μΩR := tM_int hh hH_int
  have hw_d_int : Integrable (tMD hh wExt) μΩR := tMD_int hh hw_int
  have hg_mol_int : Integrable (tM hh gExt) μΩR := tM_int hh hg_int
  have hrw₀_int : Integrable (fun z : Space d × ℝ => tB hh z.2 * w₀ z.1) μΩR := by
    refine (hw₀_int.norm.mul_prod (tB_int hh)).mono'
      (((tB_cd hh).continuous.comp continuous_snd).aestronglyMeasurable.mul hw₀_int.aestronglyMeasurable.comp_fst)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tB_nn hh _), Real.norm_eq_abs, mul_comm]
  have hψk_bd : ∀ k z, |ψk k z| ≤ 1 := fun k z => by
    change |η z.2 * β (φh z - vk k z)| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (tC_nn hκ hh _) (sR_nn hδ2 _))]
    calc η z.2 * β (φh z - vk k z) ≤ 1 * 1 :=
          mul_le_mul (tC_le1 hκ hh _) (sR_le1 hδ2 _)
            (sR_nn hδ2 _) zero_le_one
      _ = 1 := one_mul 1
  have hdx_ψk_bd : ∀ k z, ‖dx (ψk k) z‖ ≤ Mβ * (Cdφ + Mg) := fun k z => by
    rw [hdx_ψk k z, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (tC_nn hκ hh _) (iB_nn hδ2 _))]
    have h1 : η z.2 * β' (φh z - vk k z) ≤ Mβ := by
      have hβ' : β' (φh z - vk k z) ≤ Mβ := by
        simpa [β', abs_of_nonneg (iB_nn hδ2 _)] using hMβ (φh z - vk k z)
      calc η z.2 * β' (φh z - vk k z) ≤ 1 * Mβ :=
            mul_le_mul (tC_le1 hκ hh _) hβ' (iB_nn hδ2 _) zero_le_one
        _ = Mβ := one_mul Mβ
    have h2 : ‖tM hh (dx φ) z - dx (vk k) z‖ ≤ Cdφ + Mg :=
      (norm_sub_le _ _).trans (add_le_add (hdxφh_bd z)
        (dx_vS_bd d hε hh (hrk k) hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int z))
    exact mul_le_mul h1 h2 (norm_nonneg _) hMβ0
  have hlim_ψ : ∀ z, Tendsto (fun k => (ψk k : Space d × ℝ → ℝ) z) atTop (nhds (ψlim z)) := fun z => by
    have hvk := ts_vS d (T := T) hε hh hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int z
    change Tendsto (fun k => η z.2 * β (φh z - vk k z)) atTop (nhds (η z.2 * β (φh z - vh z)))
    exact tendsto_const_nhds.mul (((sR_cd hδ2).continuous.tendsto _).comp (tendsto_const_nhds.sub hvk))
  have hlim_dψ : ∀ z, Tendsto (fun k => dx (ψk k) z) atTop (nhds (dψlim z)) := fun z => by
    have hvk := ts_vS d (T := T) hε hh hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int z
    have hdvk := ts_dxvS d (T := T) hε hh hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int z
    have h1 : Tendsto (fun k => η z.2 * β' (φh z - vk k z)) atTop (nhds (η z.2 * β' (φh z - vh z))) :=
      tendsto_const_nhds.mul (((iB_cd hδ2).continuous.tendsto _).comp (tendsto_const_nhds.sub hvk))
    have h2 : Tendsto (fun k => tM hh (dx φ) z - dx (vk k) z) atTop (nhds (tM hh (dx φ) z - gvh z)) :=
      tendsto_const_nhds.sub hdvk
    exact (h1.smul h2).congr fun k => (hdx_ψk k z).symm
  have hL1 : Tendsto (fun k => ∫ z, inner ℝ (tM hh HExt z) (dx (ψk k) z) ∂μΩR)
      atTop (nhds (∫ z, inner ℝ (tM hh HExt z) (dψlim z) ∂μΩR)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => (Mβ * (Cdφ + Mg)) * ‖tM hh HExt z‖)
      (fun k => hH_mol_int.aestronglyMeasurable.inner (dx_c (ψk k)).aestronglyMeasurable)
      (hH_mol_int.norm.const_mul _) (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [Real.norm_eq_abs, mul_comm (Mβ * (Cdφ + Mg))]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hdx_ψk_bd k z) (norm_nonneg _))
    · exact ((continuous_const.inner continuous_id).tendsto _).comp (hlim_dψ z)
  have hL2 : Tendsto (fun k => ∫ z, tMD hh wExt z * ψk k z ∂μΩR)
      atTop (nhds (∫ z, tMD hh wExt z * ψlim z ∂μΩR)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖tMD hh wExt z‖)
      (fun k => hw_d_int.aestronglyMeasurable.mul (ψk k).contDiff.continuous.aestronglyMeasurable)
      hw_d_int.norm (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => tendsto_const_nhds.mul (hlim_ψ z))
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |tMD hh wExt z| * |ψk k z| ≤ |tMD hh wExt z| * 1 :=
          mul_le_mul_of_nonneg_left (hψk_bd k z) (abs_nonneg _)
      _ = |tMD hh wExt z| := mul_one _
  have hR1 : Tendsto (fun k => ∫ z, tM hh gExt z * ψk k z ∂μΩR)
      atTop (nhds (∫ z, tM hh gExt z * ψlim z ∂μΩR)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖tM hh gExt z‖)
      (fun k => hg_mol_int.aestronglyMeasurable.mul (ψk k).contDiff.continuous.aestronglyMeasurable)
      hg_mol_int.norm (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => tendsto_const_nhds.mul (hlim_ψ z))
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |tM hh gExt z| * |ψk k z| ≤ |tM hh gExt z| * 1 :=
          mul_le_mul_of_nonneg_left (hψk_bd k z) (abs_nonneg _)
      _ = |tM hh gExt z| := mul_one _
  have hR2 : Tendsto (fun k => ∫ z, (tB hh z.2 * w₀ z.1) * ψk k z ∂μΩR)
      atTop (nhds (∫ z, (tB hh z.2 * w₀ z.1) * ψlim z ∂μΩR)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖tB hh z.2 * w₀ z.1‖)
      (fun k => hrw₀_int.aestronglyMeasurable.mul (ψk k).contDiff.continuous.aestronglyMeasurable)
      hrw₀_int.norm (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => tendsto_const_nhds.mul (hlim_ψ z))
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |tB hh z.2 * w₀ z.1| * |ψk k z| ≤ |tB hh z.2 * w₀ z.1| * 1 :=
          mul_le_mul_of_nonneg_left (hψk_bd k z) (abs_nonneg _)
      _ = |tB hh z.2 * w₀ z.1| := mul_one _
  have heq_lim : (∫ z, inner ℝ (tM hh HExt z) (dψlim z) ∂μΩR) +
      (∫ z, tMD hh wExt z * ψlim z ∂μΩR) =
      (∫ z, tM hh gExt z * ψlim z ∂μΩR) +
      (∫ z, (tB hh z.2 * w₀ z.1) * ψlim z ∂μΩR) :=
    tendsto_nhds_unique (hL1.add hL2) ((hR1.add hR2).congr fun k => (hweak_mol (ψk k)).symm)
  let diffG : Space d × ℝ → Space d := indicator Q (fun z => dx φ z - G z)
  have hdiffG_lpQ : MemLp (fun z => dx φ z - G z) 2 (volume.restrict Q) :=
    (((dx_c φ).memLp_of_hasCompactSupport (dx_cs φ)).restrict Q).sub hG_lp
  have hdiffG_lp : MemLp diffG 2 μΩR := ml2icp hdiffG_lpQ
  have hdiffG_int : Integrable diffG μΩR := iicp (hdiffG_lpQ.integrable (by norm_num))
  have hdxφ_ind : dx φ = indicator Q (dx φ) := by
    funext z
    by_cases hz : z ∈ Q
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      by_contra hne
      have hnot : z ∉ tsupport (φ : Space d × ℝ → ℝ) := fun h => hz (φ.tsupport_subset h)
      have hev : (fun x => φ (x, z.2)) =ᶠ[nhds z.1] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto ((continuous_id.prodMk continuous_const).continuousAt)
      have h0 : dx φ z = 0 := by
        unfold dx
        exact (hasGradientAt_iff_hasFDerivAt.mpr
          (by simpa using (hasFDerivAt_const (0 : ℝ) z.1).congr_of_eventuallyEq hev)).gradient
      exact hne h0
  have hsplit_ae : ∀ᵐ z ∂μΩR,
      tM hh (dx φ) z - gvh z = tM hh HExt z + tM hh diffG z := by
    have hH_sl := (tKC_int (Ω := Ω) (tB_cd hh).continuous (tB_int hh) hH_int).1.prod_right_ae
    have hD_sl := (tKC_int (Ω := Ω) (tB_cd hh).continuous (tB_int hh) hdiffG_int).1.prod_right_ae
    have hΩ_ae : ∀ᵐ z ∂μΩR, z.1 ∈ (Ω : Set (Space d)) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem Ω.isOpen.measurableSet)
    filter_upwards [hH_sl, hD_sl, hΩ_ae] with z hHz hDz hxΩ
    have hgv_int : Integrable (fun t : ℝ => tB hh (z.2 - t) • gvT d T ε F₀ F (z.1, t)) volume := by
      have hm : Measurable (fun t : ℝ => tB hh (z.2 - t) • gvT d T ε F₀ F (z.1, t)) :=
        ((tB_cd hh).continuous.comp (continuous_const.sub continuous_id)).measurable.smul
          (((gvE_m d ε hF₀_m hF_m).indicator (MeasurableSet.univ.prod measurableSet_Ioo)).comp
            (continuous_const.prodMk continuous_id).measurable)
      exact (((tB_int hh).comp_sub_left z.2).mul_const Mg).mono' hm.aestronglyMeasurable
        (ae_of_all _ fun t => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tB_nn hh _)]
          exact mul_le_mul_of_nonneg_left (gvT_bd d hε hF₀_nn hF_nn hF₀_int hF_int _) (tB_nn hh _))
    have hdx_int : Integrable (fun t : ℝ => tB hh (z.2 - t) • dx φ (z.1, t)) volume :=
      (((tB_int hh).comp_sub_left z.2).mul_const Cdφ).mono'
        ((((tB_cd hh).continuous.comp (continuous_const.sub continuous_id)).smul
          ((dx_c φ).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
        (ae_of_all _ fun t => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tB_nn hh _)]
          exact mul_le_mul_of_nonneg_left (hCdφ _) (tB_nn hh _))
    unfold gvh tM
    rw [← integral_sub hdx_int hgv_int, ← integral_add hHz hDz]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [← smul_sub, ← smul_add]
    congr 1
    by_cases ht : t ∈ Ioo 0 T
    · have hmemQ : (z.1, t) ∈ Q := ⟨hxΩ, ht⟩
      have hmemU : (z.1, t) ∈ (univ : Set (Space d)) ×ˢ Ioo 0 T := ⟨mem_univ _, ht⟩
      dsimp only [gvT, HExt, diffG]
      rw [indicator_of_mem (s := (univ : Set (Space d)) ×ˢ Ioo 0 T) hmemU,
        indicator_of_mem (s := Q) hmemQ, indicator_of_mem (s := Q) hmemQ]
      abel
    · have hnotQ : (z.1, t) ∉ Q := fun h => ht h.2
      have hnotU : (z.1, t) ∉ (univ : Set (Space d)) ×ˢ Ioo 0 T := fun h => ht h.2
      have hdx0 : dx φ (z.1, t) = 0 := by rw [hdxφ_ind, indicator_of_notMem hnotQ]
      dsimp only [gvT, HExt, diffG]
      rw [indicator_of_notMem (s := (univ : Set (Space d)) ×ˢ Ioo 0 T) hnotU,
        indicator_of_notMem (s := Q) hnotQ, indicator_of_notMem (s := Q) hnotQ, hdx0, sub_zero, add_zero]
  have hH_mol_lp := tM_l2 hh hH_lp
  have hD_mol_lp := tM_l2 hh hdiffG_lp
  have hgrad_lb : -(Mβ * (eLpNorm HExt 2 μΩR).toReal *
      (eLpNorm (fun z => G z - dx φ z) 2 (volume.restrict Q)).toReal) ≤
      ∫ z, inner ℝ (tM hh HExt z) (dψlim z) ∂μΩR := by
    have herr_int : Integrable (fun z => Mβ * (‖tM hh HExt z‖ * ‖tM hh diffG z‖)) μΩR :=
      (hH_mol_lp.1.norm.integrable_mul hD_mol_lp.1.norm).const_mul Mβ
    have hdψ_int : Integrable (fun z => inner ℝ (tM hh HExt z) (dψlim z)) μΩR := by
      have haesm : AEStronglyMeasurable (fun z => inner ℝ (tM hh HExt z) (dψlim z)) μΩR :=
        aestronglyMeasurable_of_tendsto_ae atTop
          (fun k => hH_mol_int.aestronglyMeasurable.inner (dx_c (ψk k)).aestronglyMeasurable)
          (ae_of_all _ fun z => ((continuous_const.inner continuous_id).tendsto _).comp (hlim_dψ z))
      refine (hH_mol_int.norm.const_mul (Mβ * (Cdφ + Mg))).mono' haesm (ae_of_all _ fun z => ?_)
      have hdψ_bd : ‖dψlim z‖ ≤ Mβ * (Cdφ + Mg) :=
        le_of_tendsto (hlim_dψ z).norm (Filter.Eventually.of_forall fun k => hdx_ψk_bd k z)
      rw [Real.norm_eq_abs, mul_comm (Mβ * (Cdφ + Mg))]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hdψ_bd (norm_nonneg _))
    have hpt_lb : ∀ᵐ z ∂μΩR,
        -(Mβ * (‖tM hh HExt z‖ * ‖tM hh diffG z‖)) ≤
          inner ℝ (tM hh HExt z) (dψlim z) := by
      filter_upwards [hsplit_ae] with z hz
      dsimp only [dψlim]
      rw [hz, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]
      have hcoef_nn : 0 ≤ η z.2 * β' (φh z - vh z) :=
        mul_nonneg (tC_nn hκ hh _) (iB_nn hδ2 _)
      have hcoef_le : η z.2 * β' (φh z - vh z) ≤ Mβ := by
        have hβ' : β' (φh z - vh z) ≤ Mβ := by
          simpa [β', abs_of_nonneg (iB_nn hδ2 _)] using hMβ (φh z - vh z)
        calc η z.2 * β' (φh z - vh z) ≤ 1 * Mβ :=
              mul_le_mul (tC_le1 hκ hh _) hβ' (iB_nn hδ2 _) zero_le_one
          _ = Mβ := one_mul Mβ
      have hsq_nn : 0 ≤ (η z.2 * β' (φh z - vh z)) * ‖tM hh HExt z‖ ^ 2 :=
        mul_nonneg hcoef_nn (sq_nonneg _)
      have herr_le : |(η z.2 * β' (φh z - vh z)) * inner ℝ (tM hh HExt z) (tM hh diffG z)| ≤
          Mβ * (‖tM hh HExt z‖ * ‖tM hh diffG z‖) := by
        rw [abs_mul, abs_of_nonneg hcoef_nn]
        exact mul_le_mul hcoef_le (abs_real_inner_le_norm _ _) (abs_nonneg _) hMβ0
      have hneg_le := (abs_le.mp herr_le).1
      linarith
    have hcs : ∫ z, ‖tM hh HExt z‖ * ‖tM hh diffG z‖ ∂μΩR ≤
        (eLpNorm HExt 2 μΩR).toReal * (eLpNorm (fun z => G z - dx φ z) 2 (volume.restrict Q)).toReal := by
      have h2r : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      have hho := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
        (by rw [h2r]; exact hH_mol_lp.1.norm) (by rw [h2r]; exact hD_mol_lp.1.norm)
      have hnorm_eq_eLp : ∀ {f : Space d × ℝ → Space d}, MemLp f 2 μΩR →
          (∫ z, ‖f z‖ ^ (2 : ℝ) ∂μΩR) ^ (1 / (2 : ℝ)) = (eLpNorm f 2 μΩR).toReal := fun {f} hf => by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        have h2t : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        rw [h2t, ← ENNReal.toReal_rpow]
        congr 1
        have hsq_int : Integrable (fun z => ‖f z‖ ^ (2 : ℝ)) μΩR := by
          simpa using hf.integrable_norm_rpow (by norm_num) (by norm_num)
        have h1 := ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) _)
        have h2 : (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ (2 : ℝ)) ∂μΩR) = ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μΩR := by
          refine lintegral_congr fun z => ?_
          rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), ofReal_norm]
        rw [← h2, ← h1, ENNReal.toReal_ofReal (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _)]
      have hD_eq : eLpNorm diffG 2 μΩR = eLpNorm (fun z => dx φ z - G z) 2 (volume.restrict Q) := by
        have h1 : eLpNorm diffG 2 μΩR = eLpNorm diffG 2 volume := by
          have hsupp : ∀ z, z ∉ (Ω : Set (Space d)) ×ˢ univ → diffG z = 0 := fun z hz =>
            indicator_of_notMem (fun hQ => hz ⟨hQ.1, mem_univ _⟩) _
          have hμ : μΩR = volume.restrict ((Ω : Set (Space d)) ×ˢ univ) := by
            dsimp only [μΩR]; rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)),
              Measure.prod_restrict, ← Measure.volume_eq_prod]
          rw [hμ, ← eLpNorm_indicator_eq_eLpNorm_restrict (Ω.isOpen.measurableSet.prod MeasurableSet.univ)]
          congr 1; funext z
          by_cases hz : z ∈ (Ω : Set (Space d)) ×ˢ univ
          · rw [indicator_of_mem hz]
          · rw [indicator_of_notMem hz, hsupp z hz]
        rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict hQ_m]
      have hD_neg : eLpNorm (fun z => dx φ z - G z) 2 (volume.restrict Q) =
          eLpNorm (fun z => G z - dx φ z) 2 (volume.restrict Q) := by
        have : (fun z => dx φ z - G z) = -(fun z => G z - dx φ z) := by funext z; simp [neg_sub]
        rw [this, eLpNorm_neg]
      calc ∫ z, ‖tM hh HExt z‖ * ‖tM hh diffG z‖ ∂μΩR
          ≤ (∫ z, ‖tM hh HExt z‖ ^ (2 : ℝ) ∂μΩR) ^ (1 / (2 : ℝ)) *
              (∫ z, ‖tM hh diffG z‖ ^ (2 : ℝ) ∂μΩR) ^ (1 / (2 : ℝ)) := hho
        _ = (eLpNorm (tM hh HExt) 2 μΩR).toReal * (eLpNorm (tM hh diffG) 2 μΩR).toReal := by
              rw [hnorm_eq_eLp hH_mol_lp.1, hnorm_eq_eLp hD_mol_lp.1]
        _ ≤ (eLpNorm HExt 2 μΩR).toReal * (eLpNorm diffG 2 μΩR).toReal := by
              refine mul_le_mul (ENNReal.toReal_mono hH_lp.eLpNorm_lt_top.ne hH_mol_lp.2)
                (ENNReal.toReal_mono hdiffG_lp.eLpNorm_lt_top.ne hD_mol_lp.2)
                ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        _ = (eLpNorm HExt 2 μΩR).toReal * (eLpNorm (fun z => G z - dx φ z) 2 (volume.restrict Q)).toReal := by
              congr 1; rw [hD_eq, hD_neg]
    calc -(Mβ * (eLpNorm HExt 2 μΩR).toReal *
            (eLpNorm (fun z => G z - dx φ z) 2 (volume.restrict Q)).toReal)
        ≤ -(Mβ * ∫ z, ‖tM hh HExt z‖ * ‖tM hh diffG z‖ ∂μΩR) := by
          have := mul_le_mul_of_nonneg_left hcs hMβ0; linarith
      _ = ∫ z, -(Mβ * (‖tM hh HExt z‖ * ‖tM hh diffG z‖)) ∂μΩR := by
          rw [integral_neg, integral_const_mul]
      _ ≤ ∫ z, inner ℝ (tM hh HExt z) (dψlim z) ∂μΩR :=
          integral_mono_ae herr_int.neg hdψ_int hpt_lb
  have hψlim_nn : ∀ z, 0 ≤ ψlim z := fun z =>
    mul_nonneg (tC_nn hκ hh _) (sR_nn hδ2 _)
  have hψlim_le1 : ∀ z, ψlim z ≤ 1 := fun z => by
    calc η z.2 * β (φh z - vh z) ≤ 1 * 1 :=
          mul_le_mul (tC_le1 hκ hh _) (sR_le1 hδ2 _) (sR_nn hδ2 _) zero_le_one
      _ = 1 := one_mul 1
  let eF : Space d × ℝ → ℝ := indicator Q (fun z => |F z - ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)|)
  have heF_intQ : IntegrableOn (fun z => |F z - ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)|) Q volume := by
    have hGF_int : IntegrableOn (fun z : Space d × ℝ => ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)) Q volume := by
      have h1 : IntegrableOn (fun z => f z - (f z - ∫ y, hK d (z.1 - y) ε * F (y, z.2))) Q volume := by
        have hgQ : IntegrableOn (fun z => f z - ∫ y, hK d (z.1 - y) ε * F (y, z.2)) Q volume := by
          have h1' : Integrable gExt μΩR := hg_int
          have hμ : μΩR = volume.restrict ((Ω : Set (Space d)) ×ˢ univ) := by
            dsimp only [μΩR]; rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)),
              Measure.prod_restrict, ← Measure.volume_eq_prod]
          rw [hμ] at h1'
          have h2' := (integrable_indicator_iff hQ_m).mp h1'
          unfold IntegrableOn at h2' ⊢
          have hinter : Q ∩ ((Ω : Set (Space d)) ×ˢ univ) = Q := by
            ext ⟨x, t⟩; simp only [mem_inter_iff, mem_prod, mem_univ, and_true, Q,
              OMA.S_mo_418304.cylinder, TopologicalSpace.Opens.coe_mk, mem_Ioo]; tauto
          rwa [Measure.restrict_restrict hQ_m, hinter] at h2'
        exact hf_int.sub hgQ
      simpa only [sub_sub_cancel] using h1
    exact (hF_int.integrableOn.sub hGF_int).abs
  have heF_int : Integrable eF μΩR := iicp heF_intQ
  have hRHS1 : ∫ z, tM hh gExt z * ψlim z ∂μΩR ≤
      ∫ z in Q, |F z - ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)| := by
    have hg_le_eF : ∀ᵐ z ∂μΩR, gExt z ≤ eF z := by
      have hQ_ae : ∀ᵐ z ∂volume, z ∈ Q → f z ≤ F z := (ae_restrict_iff' hQ_m).mp hf_le_F
      have hμ : μΩR = volume.restrict ((Ω : Set (Space d)) ×ˢ univ) := by
        dsimp only [μΩR]; rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)),
          Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hμ_ae : ∀ᵐ z ∂μΩR, z ∈ Q → f z ≤ F z := by rw [hμ]; exact ae_restrict_of_ae hQ_ae
      filter_upwards [hμ_ae] with z hz
      dsimp only [gExt, eF]
      by_cases hmem : z ∈ Q
      · rw [indicator_of_mem hmem, indicator_of_mem hmem]
        exact (sub_le_sub_right (hz hmem) _).trans (le_abs_self _)
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
    have hmol_le : ∀ᵐ z ∂μΩR, tM hh gExt z ≤ tM hh eF z := by
      have he_mp := tSw_mp (d := d) (volume.restrict (Ω : Set (Space d)))
      have hq_ae : ∀ᵐ (q : (Space d × ℝ) × ℝ) ∂(μΩR.prod volume), gExt q.1 ≤ eF q.1 :=
        Measure.quasiMeasurePreserving_fst.ae hg_le_eF
      have hp_ae : ∀ᵐ p ∂(μΩR.prod volume), gExt (p.1.1, p.2) ≤ eF (p.1.1, p.2) :=
        he_mp.quasiMeasurePreserving.ae hq_ae
      have hg_sl := (tKC_int (Ω := Ω) (tB_cd hh).continuous (tB_int hh) hg_int).1.prod_right_ae
      have heF_sl := (tKC_int (Ω := Ω) (tB_cd hh).continuous (tB_int hh) heF_int).1.prod_right_ae
      filter_upwards [Measure.ae_ae_of_ae_prod hp_ae, hg_sl, heF_sl] with z hzt hgz heFz
      unfold tM
      refine integral_mono_ae hgz heFz ?_
      filter_upwards [hzt] with t ht
      simp only [smul_eq_mul]
      exact mul_le_mul_of_nonneg_left ht (tB_nn hh _)
    have htime_eq : ∫ z, tM hh eF z ∂μΩR = ∫ z, eF z ∂μΩR := by
      have h1 := itKC_m (Ω := Ω) (tB_cd hh).continuous (tB_int hh)
        heF_int (B := fun _ => (1 : ℝ)) continuous_const (C := 1) (fun _ => by norm_num)
      have hL : ∫ z, eF z * (∫ s : ℝ, tB hh (s - z.2) * 1) ∂μΩR = ∫ z, eF z ∂μΩR := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp_rw [mul_one]
        rw [integral_sub_right_eq_self (tB hh) z.2, tB_i hh, mul_one]
      have hR : ∫ z, (∫ t : ℝ, tB hh (z.2 - t) * eF (z.1, t)) * 1 ∂μΩR = ∫ z, tM hh eF z ∂μΩR := by
        simp only [tM, smul_eq_mul, mul_one]
      rw [← hR, ← h1, hL]
    have hprod_int : Integrable (fun z => tM hh gExt z * ψlim z) μΩR := by
      have haesm : AEStronglyMeasurable (fun z => tM hh gExt z * ψlim z) μΩR :=
        aestronglyMeasurable_of_tendsto_ae atTop
          (fun k => hg_mol_int.aestronglyMeasurable.mul (ψk k).contDiff.continuous.aestronglyMeasurable)
          (ae_of_all _ fun z => tendsto_const_nhds.mul (hlim_ψ z))
      refine hg_mol_int.norm.mono' haesm (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hψlim_nn z)]
      calc |tM hh gExt z| * ψlim z ≤ |tM hh gExt z| * 1 :=
            mul_le_mul_of_nonneg_left (hψlim_le1 z) (abs_nonneg _)
        _ = |tM hh gExt z| := mul_one _
    calc ∫ z, tM hh gExt z * ψlim z ∂μΩR
        ≤ ∫ z, tM hh eF z ∂μΩR := by
          refine integral_mono_ae hprod_int (tM_int hh heF_int) ?_
          filter_upwards [hmol_le] with z hz
          have heF_nn : 0 ≤ tM hh eF z :=
            integral_nonneg fun t => mul_nonneg (tB_nn hh _)
              (by by_cases hmem : (z.1, t) ∈ Q <;> simp [eF, hmem])
          calc tM hh gExt z * ψlim z ≤ tM hh eF z * ψlim z :=
                mul_le_mul_of_nonneg_right hz (hψlim_nn z)
            _ ≤ tM hh eF z * 1 := mul_le_mul_of_nonneg_left (hψlim_le1 z) heF_nn
            _ = tM hh eF z := mul_one _
      _ = ∫ z, eF z ∂μΩR := htime_eq
      _ = ∫ z in Q, |F z - ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)| :=
          inticp
  let eF₀ : Space d → ℝ := fun x => |F₀ x - ∫ y : Space d, hK d (x - y) ε * F₀ y|
  have heF₀_int : IntegrableOn eF₀ (Ω : Set (Space d)) volume := by
    have hGF₀_int : IntegrableOn (fun x => ∫ y : Space d, hK d (x - y) ε * F₀ y) (Ω : Set (Space d)) volume := by
      have h1 : IntegrableOn (fun x => u₀ x - w₀ x) (Ω : Set (Space d)) volume :=
        (hu₀_lp.integrable (by norm_num)).sub hw₀_int
      simpa only [w₀, sub_sub_cancel] using h1
    exact (hF₀_int.integrableOn.sub hGF₀_int).abs
  have hRHS2 : ∫ z, (tB hh z.2 * w₀ z.1) * ψlim z ∂μΩR ≤
      ∫ x in (Ω : Set (Space d)), |F₀ x - ∫ y : Space d, hK d (x - y) ε * F₀ y| := by
    have hdom_int : Integrable (fun z : Space d × ℝ => tB hh z.2 * eF₀ z.1) μΩR :=
      (heF₀_int.mul_prod (tB_int hh)).congr (ae_of_all _ fun z => mul_comm _ _)
    have hprod_int : Integrable (fun z => (tB hh z.2 * w₀ z.1) * ψlim z) μΩR := by
      have haesm : AEStronglyMeasurable (fun z => (tB hh z.2 * w₀ z.1) * ψlim z) μΩR :=
        aestronglyMeasurable_of_tendsto_ae atTop
          (fun k => hrw₀_int.aestronglyMeasurable.mul (ψk k).contDiff.continuous.aestronglyMeasurable)
          (ae_of_all _ fun z => tendsto_const_nhds.mul (hlim_ψ z))
      refine hrw₀_int.norm.mono' haesm (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hψlim_nn z)]
      calc |tB hh z.2 * w₀ z.1| * ψlim z ≤ |tB hh z.2 * w₀ z.1| * 1 :=
            mul_le_mul_of_nonneg_left (hψlim_le1 z) (abs_nonneg _)
        _ = |tB hh z.2 * w₀ z.1| := mul_one _
    calc ∫ z, (tB hh z.2 * w₀ z.1) * ψlim z ∂μΩR
        ≤ ∫ z, tB hh z.2 * eF₀ z.1 ∂μΩR := by
          refine integral_mono_ae hprod_int hdom_int ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu₀_le_F₀] with z hz
          have hw₀_le : w₀ z.1 ≤ eF₀ z.1 := (sub_le_sub_right hz _).trans (le_abs_self _)
          have h1 : tB hh z.2 * w₀ z.1 ≤ tB hh z.2 * eF₀ z.1 :=
            mul_le_mul_of_nonneg_left hw₀_le (tB_nn hh _)
          calc (tB hh z.2 * w₀ z.1) * ψlim z
              ≤ (tB hh z.2 * eF₀ z.1) * ψlim z := mul_le_mul_of_nonneg_right h1 (hψlim_nn z)
            _ ≤ (tB hh z.2 * eF₀ z.1) * 1 :=
                mul_le_mul_of_nonneg_left (hψlim_le1 z) (mul_nonneg (tB_nn hh _) (abs_nonneg _))
            _ = tB hh z.2 * eF₀ z.1 := mul_one _
      _ = ∫ x in (Ω : Set (Space d)), ∫ s : ℝ, tB hh s * eF₀ x :=
          integral_prod _ hdom_int
      _ = ∫ x in (Ω : Set (Space d)), eF₀ x := by
          refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ => ?_
          rw [integral_mul_const, tB_i hh, one_mul]
  linarith
end MO418304
namespace MO418304
open OMA.S_mo_418304 MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal BigOperators Distributions
private lemma pAm_le {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Space d)}
    {T ε κ h δ : ℝ}
    (hT : 0 < T) (hΩ_fin : volume (Ω : Set (Space d)) < ⊤)
    (hε : 0 < ε) (hκ0 : 0 < κ) (hκ6 : 6 * κ < T) (hh : 0 < h) (hhκ : 2 * h < κ) (hδ : 0 < δ)
    {u f : Space d × ℝ → ℝ} {u₀ : Space d → ℝ} {G : Space d × ℝ → Space d}
    (hu₀_lp : MemLp u₀ 2 (volume.restrict (Ω : Set (Space d))))
    (hf_int : IntegrableOn f (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) volume)
    (hgrad : HasZeroBoundaryGradient (OMA.S_mo_418304.cylinder Ω T) u G)
    (hweak : ∀ φ : 𝓓(beforeFinalTime Ω T, ℝ),
      (∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), inner ℝ (G z) (dx φ z) - u z * dt φ z) =
        (∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), f z * φ z) +
        ∫ x in (Ω : Set (Space d)), u₀ x * φ (x, 0))
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume)
    (hF_supp : ∀ w, w ∉ (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) → F w = 0)
    (hf_le_F : ∀ᵐ z ∂volume.restrict (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), f z ≤ F z)
    (hu₀_le_F₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (Space d)), u₀ x ≤ F₀ x) :
    let Q : Set (Space d × ℝ) := (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))
    let μΩR := (volume.restrict (Ω : Set (Space d))).prod (volume : Measure ℝ)
    let wExt : Space d × ℝ → ℝ := indicator Q (fun z => u z - vEps d ε F₀ F z)
    let hκ : κ < T - 2 * κ := by linarith
    ∫ z, iB hκ z.2 * max (tM hh wExt z - 2 * δ) 0 ∂μΩR ≤
      (∫ z in Q, |F z - ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)|) +
      (∫ x in (Ω : Set (Space d)), |F₀ x - ∫ y : Space d, hK d (x - y) ε * F₀ y|) := by
  intro Q μΩR wExt hκ
  have h2h : 2 * h < T := by linarith
  have hδ2 : δ < 2 * δ := by linarith
  have hQ_m : MeasurableSet Q := (OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet
  have hQ_fin : volume Q < ⊤ := by
    change volume ((Ω : Set (Space d)) ×ˢ Ioo 0 T) < ⊤
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top hΩ_fin ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
  obtain ⟨hu_lp, hG_lp, happrox⟩ := hgrad
  obtain ⟨hw_int, _, _, _, _, hH_lp, _⟩ :=
    wd_mol hd hT hΩ_fin hε hh h2h hu₀_lp hf_int hu_lp hG_lp hweak
      hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int hF_supp
  obtain ⟨Mβ, hMβ0, hineq⟩ :=
    mpp_iq hd hT hΩ_fin hε hκ0 hκ6 hh hhκ hδ hu₀_lp hf_int hu_lp hG_lp hweak
      hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int hF_supp hf_le_F hu₀_le_F₀
  let HExt : Space d × ℝ → Space d := indicator Q (fun z => G z - gradVEps d ε F₀ F z)
  let Rε : ℝ := (∫ z in Q, |F z - ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)|) +
    (∫ x in (Ω : Set (Space d)), |F₀ x - ∫ y : Space d, hK d (x - y) ε * F₀ y|)
  have hex : ∀ n : ℕ, ∃ φ : 𝓓(OMA.S_mo_418304.cylinder Ω T, ℝ),
      eLpNorm (fun z => u z - φ z) 2 (volume.restrict Q) +
        eLpNorm (fun z => G z - dx φ z) 2 (volume.restrict Q) <
      ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1)) := fun n =>
    happrox (ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1))) (ENNReal.ofReal_pos.mpr (by positivity))
  choose φ hφ using hex
  have h1n_lim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1))) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hG_lim : Tendsto (fun n : ℕ => eLpNorm (fun z => G z - dx (φ n) z) 2 (volume.restrict Q))
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1n_lim
      (fun _ => zero_le) (fun n => (le_add_self.trans_lt (hφ n)).le)
  have hu_lim : Tendsto (fun n : ℕ => eLpNorm (fun z => u z - φ n z) 2 (volume.restrict Q))
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1n_lim
      (fun _ => zero_le) (fun n => (le_self_add.trans_lt (hφ n)).le)
  let uExt : Space d × ℝ → ℝ := indicator Q u
  have huExt_lp : MemLp uExt 2 μΩR := ml2icp hu_lp
  have huExt_int : Integrable uExt μΩR := iicp (hu_lp.integrable (by norm_num))
  have hφ_ind : ∀ n, (φ n : Space d × ℝ → ℝ) = indicator Q (φ n : Space d × ℝ → ℝ) := fun n => by
    funext z
    by_cases hz : z ∈ Q
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      exact image_eq_zero_of_notMem_tsupport fun hmem => hz ((φ n).tsupport_subset hmem)
  have hφ_lp : ∀ n, MemLp (φ n : Space d × ℝ → ℝ) 2 μΩR := fun n => by
    rw [hφ_ind n]
    exact ml2icp
      (((φ n).contDiff.continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport).restrict Q)
  have hφ_mol_lim : Tendsto (fun n : ℕ =>
      eLpNorm (tM hh (φ n : Space d × ℝ → ℝ) - tM hh uExt) 2 μΩR) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim (fun _ => zero_le) fun n => ?_
    let diffU : Space d × ℝ → ℝ := indicator Q (fun z => φ n z - u z)
    have hdiffU_lpQ : MemLp (fun z => φ n z - u z) 2 (volume.restrict Q) :=
      (((φ n).contDiff.continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport).restrict Q).sub hu_lp
    have hdiffU_lp : MemLp diffU 2 μΩR := ml2icp hdiffU_lpQ
    have hdiffU_int : Integrable diffU μΩR := iicp (hdiffU_lpQ.integrable (by norm_num))
    have hφ_int : Integrable (φ n : Space d × ℝ → ℝ) μΩR := by
      rw [hφ_ind n]
      exact iicp
        (((φ n).contDiff.continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport).integrableOn)
    have hae_sub : (tM hh (φ n : Space d × ℝ → ℝ) - tM hh uExt) =ᵐ[μΩR]
        tM hh diffU := by
      have h1 := (tKC_int (Ω := Ω) (tB_cd hh).continuous (tB_int hh) hφ_int).1.prod_right_ae
      have h2 := (tKC_int (Ω := Ω) (tB_cd hh).continuous (tB_int hh) huExt_int).1.prod_right_ae
      filter_upwards [h1, h2] with z hz1 hz2
      change tM hh (φ n : Space d × ℝ → ℝ) z - tM hh uExt z = tM hh diffU z
      unfold tM
      rw [← integral_sub hz1 hz2]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      rw [← smul_sub]
      congr 1
      by_cases hmem : (z.1, t) ∈ Q
      · simp only [uExt, diffU, indicator_of_mem hmem]
      · have hφ0 : φ n (z.1, t) = 0 := by rw [hφ_ind n, indicator_of_notMem hmem]
        simp only [uExt, diffU, indicator_of_notMem hmem, hφ0, sub_zero]
    have hD_eq : eLpNorm diffU 2 μΩR = eLpNorm (fun z => u z - φ n z) 2 (volume.restrict Q) := by
      have h1 : eLpNorm diffU 2 μΩR = eLpNorm diffU 2 volume := by
        have hsupp : ∀ z, z ∉ (Ω : Set (Space d)) ×ˢ univ → diffU z = 0 := fun z hz =>
          indicator_of_notMem (fun hQ => hz ⟨hQ.1, mem_univ _⟩) _
        have hμ : μΩR = volume.restrict ((Ω : Set (Space d)) ×ˢ univ) := by
          dsimp only [μΩR]; rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)),
            Measure.prod_restrict, ← Measure.volume_eq_prod]
        rw [hμ, ← eLpNorm_indicator_eq_eLpNorm_restrict (Ω.isOpen.measurableSet.prod MeasurableSet.univ)]
        congr 1; funext z
        by_cases hz : z ∈ (Ω : Set (Space d)) ×ˢ univ
        · rw [indicator_of_mem hz]
        · rw [indicator_of_notMem hz, hsupp z hz]
      rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict hQ_m]
      have hneg : (fun z => φ n z - u z) = -(fun z => u z - φ n z) := by funext z; simp [neg_sub]
      rw [hneg, eLpNorm_neg]
    calc eLpNorm (tM hh (φ n : Space d × ℝ → ℝ) - tM hh uExt) 2 μΩR
        = eLpNorm (tM hh diffU) 2 μΩR := eLpNorm_congr_ae hae_sub
      _ ≤ eLpNorm diffU 2 μΩR := (tM_l2 hh hdiffU_lp).2
      _ = eLpNorm (fun z => u z - φ n z) 2 (volume.restrict Q) := hD_eq
  have htm : TendstoInMeasure μΩR (fun n => tM hh (φ n : Space d × ℝ → ℝ)) atTop
      (tM hh uExt) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun n => (tM_l2 hh (hφ_lp n)).1.aestronglyMeasurable)
      (tM_l2 hh huExt_lp).1.aestronglyMeasurable hφ_mol_lim
  obtain ⟨ns, hns_mono, hns_ae⟩ := htm.exists_seq_tendsto_ae
  have huv_eq : ∀ᵐ z ∂μΩR,
      tM hh uExt z - tM hh (vT d T ε F₀ F) z = tM hh wExt z := by
    have hu_sl := (tKC_int (Ω := Ω) (tB_cd hh).continuous (tB_int hh) huExt_int).1.prod_right_ae
    have hΩ_ae : ∀ᵐ z ∂μΩR, z.1 ∈ (Ω : Set (Space d)) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem Ω.isOpen.measurableSet)
    let Mv : ℝ := (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w)
    filter_upwards [hu_sl, hΩ_ae] with z huz hxΩ
    have hv_int : Integrable (fun t : ℝ => tB hh (z.2 - t) • vT d T ε F₀ F (z.1, t)) volume := by
      have hm : Measurable (fun t : ℝ => tB hh (z.2 - t) * vT d T ε F₀ F (z.1, t)) :=
        ((tB_cd hh).continuous.comp (continuous_const.sub continuous_id)).measurable.mul
          (((vE_m d ε hF₀_m hF_m).indicator (MeasurableSet.univ.prod measurableSet_Ioo)).comp
            (continuous_const.prodMk continuous_id).measurable)
      refine (((tB_int hh).comp_sub_left z.2).mul_const Mv).mono'
        (by simpa only [smul_eq_mul] using hm.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
      rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tB_nn hh _) (vT_nn d T ε hF₀_nn hF_nn _))]
      exact mul_le_mul_of_nonneg_left (vT_bd d hε hF₀_nn hF_nn hF₀_int hF_int _) (tB_nn hh _)
    unfold tM
    rw [← integral_sub huz hv_int]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only; rw [← smul_sub]; congr 1
    by_cases ht : t ∈ Ioo 0 T
    · have hmemQ : (z.1, t) ∈ Q := ⟨hxΩ, ht⟩
      have hmemU : (z.1, t) ∈ (univ : Set (Space d)) ×ˢ Ioo 0 T := ⟨mem_univ _, ht⟩
      simp only [uExt, vT, wExt, indicator_of_mem hmemQ, indicator_of_mem hmemU]
    · have hnotQ : (z.1, t) ∉ Q := fun h => ht h.2
      have hnotU : (z.1, t) ∉ (univ : Set (Space d)) ×ˢ Ioo 0 T := fun h => ht h.2
      simp only [uExt, vT, wExt, indicator_of_notMem hnotQ, indicator_of_notMem hnotU, sub_zero]
  have hw_d_int : Integrable (tMD hh wExt) μΩR := tMD_int hh hw_int
  have hLHS_lim : Tendsto (fun i : ℕ =>
      ∫ z, tMD hh wExt z *
        (tC hκ hh z.2 * sR hδ2
          (tM hh (φ (ns i) : Space d × ℝ → ℝ) z - tM hh (vT d T ε F₀ F) z)) ∂μΩR)
      atTop
      (nhds (∫ z, tMD hh wExt z *
        (tC hκ hh z.2 * sR hδ2 (tM hh wExt z)) ∂μΩR)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖tMD hh wExt z‖) ?_ hw_d_int.norm ?_ ?_
    · intro i
      have hvh_m : Measurable (tM hh (vT d T ε F₀ F)) := by
        unfold tM
        have hm : Measurable (fun p : (Space d × ℝ) × ℝ =>
            tB hh (p.1.2 - p.2) • vT d T ε F₀ F (p.1.1, p.2)) :=
          ((tB_cd hh).continuous.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).measurable.smul
            (((vE_m d ε hF₀_m hF_m).indicator (MeasurableSet.univ.prod measurableSet_Ioo)).comp
              ((continuous_fst.comp continuous_fst).prodMk continuous_snd).measurable)
        exact hm.stronglyMeasurable.integral_prod_right'.measurable
      have hφh_c : Continuous (tM hh (φ (ns i) : Space d × ℝ → ℝ)) :=
        (tM_tQp hh (φ (ns i))).1.continuous
      exact hw_d_int.aestronglyMeasurable.mul
        (((tC_cd hκ hh).continuous.comp continuous_snd).aestronglyMeasurable.mul
          ((sR_cd hδ2).continuous.comp_aestronglyMeasurable
            (hφh_c.aestronglyMeasurable.sub hvh_m.aestronglyMeasurable)))
    · intro i; refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (tC_nn hκ hh _) (sR_nn hδ2 _))]
      have hle1 : tC hκ hh z.2 * sR hδ2
          (tM hh (φ (ns i) : Space d × ℝ → ℝ) z - tM hh (vT d T ε F₀ F) z) ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul (tC_le1 hκ hh _) (sR_le1 hδ2 _)
              (sR_nn hδ2 _) zero_le_one
          _ = 1 := one_mul 1
      calc |tMD hh wExt z| * _ ≤ |tMD hh wExt z| * 1 :=
            mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
        _ = |tMD hh wExt z| := mul_one _
    · filter_upwards [hns_ae, huv_eq] with z hz1 hz2
      rw [← hz2]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.mul
        (((sR_cd hδ2).continuous.tendsto _).comp (hz1.sub tendsto_const_nhds)))
  have hRHS_lim : Tendsto (fun i : ℕ =>
      Rε + Mβ * (eLpNorm HExt 2 μΩR).toReal *
        (eLpNorm (fun z => G z - dx (φ (ns i)) z) 2 (volume.restrict Q)).toReal)
      atTop (nhds Rε) := by
    have h0 : Tendsto (fun i : ℕ =>
        (eLpNorm (fun z => G z - dx (φ (ns i)) z) 2 (volume.restrict Q)).toReal) atTop (nhds 0) := by
      have hsub := hG_lim.comp hns_mono.tendsto_atTop
      have h0' := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hsub
      rw [ENNReal.toReal_zero] at h0'
      exact h0'
    simpa using tendsto_const_nhds.add (h0.const_mul (Mβ * (eLpNorm HExt 2 μΩR).toReal))
  have hdt_le : ∫ z, tMD hh wExt z *
      (tC hκ hh z.2 * sR hδ2 (tM hh wExt z)) ∂μΩR ≤ Rε :=
    le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall fun i => hineq (φ (ns i)))
  have hprod_lhs : Integrable (fun z => tMD hh wExt z *
      (tC hκ hh z.2 * sR hδ2 (tM hh wExt z))) μΩR := by
    refine hw_d_int.norm.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact hw_d_int.aestronglyMeasurable.mul
        (((tC_cd hκ hh).continuous.comp continuous_snd).aestronglyMeasurable.mul
          ((sR_cd hδ2).continuous.comp_aestronglyMeasurable
            (tM_int hh hw_int).aestronglyMeasurable))
    · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (tC_nn hκ hh _) (sR_nn hδ2 _))]
      have hle1 : tC hκ hh z.2 * sR hδ2 (tM hh wExt z) ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul (tC_le1 hκ hh _) (sR_le1 hδ2 _)
              (sR_nn hδ2 _) zero_le_one
          _ = 1 := one_mul 1
      calc |tMD hh wExt z| * _ ≤ |tMD hh wExt z| * 1 :=
            mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
        _ = |tMD hh wExt z| := mul_one _
  obtain ⟨Mξ, hMξ0, hMξ⟩ := sR_db hκ
  have hprod_B : Integrable (fun z => iB hκ z.2 * pA hδ (tM hh wExt z)) μΩR := by
    refine ((tM_int hh hw_int).norm.const_mul Mξ).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((iB_cd hκ).continuous.comp continuous_snd).aestronglyMeasurable.mul
        ((continuous_iff_continuousAt.mpr fun r => (pA_hd hδ r).continuousAt).comp_aestronglyMeasurable
          (tM_int hh hw_int).aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
        abs_of_nonneg (iB_nn hκ _), abs_of_nonneg (pA_nn hδ _)]
      have h1 : iB hκ z.2 ≤ Mξ := by
        simpa [abs_of_nonneg (iB_nn hκ _)] using hMξ z.2
      have h2 : pA hδ (tM hh wExt z) ≤ |tM hh wExt z| :=
        (pA_max hδ _).trans (max_le (le_abs_self _) (abs_nonneg _))
      exact mul_le_mul h1 h2 (pA_nn hδ _) hMξ0
  have hftc_eq : ∫ z, iB hκ z.2 * pA hδ (tM hh wExt z) ∂μΩR =
      ∫ z, tMD hh wExt z * (tC hκ hh z.2 * sR hδ2 (tM hh wExt z)) ∂μΩR := by
    rw [integral_prod _ hprod_B, integral_prod _ hprod_lhs]
    refine integral_congr_ae ?_
    filter_upwards [hw_int.prod_right_ae, hprod_B.prod_right_ae, hprod_lhs.prod_right_ae] with x hx_w hx_B hx_L
    let W : ℝ → ℝ := fun s => tM hh wExt (x, s)
    let Φ : ℝ → ℝ := fun s => tC hκ hh s * pA hδ (W s)
    have hΦ_cs : HasCompactSupport Φ := (tC_cs hκ hh).mul_right
    have hW0 : ∀ s : ℝ, s ≤ -h → W s = 0 := fun s hs =>
      tM_z hh (fun t ht => indicator_of_notMem (fun hmem => not_lt_of_ge ht hmem.2.1) _) hs
    have hΦ_d : ∀ s : ℝ, HasDerivAt Φ
        (-(iB hκ s * pA hδ (W s)) +
          tMD hh wExt (x, s) * (tC hκ hh s * sR hδ2 (W s))) s := fun s => by
      have hW_d : HasDerivAt W (tMD hh wExt (x, s)) s := tM_hd hh hx_w s
      have hBW_d : HasDerivAt (fun r => pA hδ (W r)) (sR hδ2 (W s) * tMD hh wExt (x, s)) s :=
        (pA_hd hδ (W s)).comp s hW_d
      have hη_d : HasDerivAt (tC hκ hh) (deriv (tC hκ hh) s) s :=
        ((tC_cd hκ hh).differentiable (by decide) s).hasDerivAt
      refine (hη_d.mul hBW_d).congr_deriv ?_
      have hterm1 : deriv (tC hκ hh) s * pA hδ (W s) =
          -(iB hκ s * pA hδ (W s)) := by
        by_cases hs : -h < s
        · rw [(tC_hd hκ hh hs).deriv]; ring
        · push Not at hs
          rw [hW0 s hs, pA_z hδ, mul_zero, mul_zero, neg_zero]
      rw [hterm1]; ring
    have ⟨hbot, htop⟩ := hcs_tt hΦ_cs
    have hzero := integral_of_hasDerivAt_of_tendsto hΦ_d (hx_B.neg.add hx_L) hbot htop
    have hadd := integral_add hx_B.neg hx_L
    simp only [Pi.neg_apply, integral_neg] at hadd
    have hrew : (∫ x_1 : ℝ, -(iB hκ x_1 * pA hδ (W x_1)) +
        tMD hh wExt (x, x_1) * (tC hκ hh x_1 * sR hδ2 (W x_1))) =
      ∫ a : ℝ, -(iB hκ a * pA hδ (tM hh wExt (x, a))) +
        tMD hh wExt (x, a) * (tC hκ hh a * sR hδ2 (tM hh wExt (x, a))) := rfl
    linarith
  have hmax_int : Integrable (fun z => iB hκ z.2 * max (tM hh wExt z - 2 * δ) 0) μΩR := by
    refine hprod_B.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((iB_cd hκ).continuous.comp continuous_snd).aestronglyMeasurable.mul
        (((tM_int hh hw_int).aestronglyMeasurable.sub aestronglyMeasurable_const).sup
          aestronglyMeasurable_const)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (iB_nn hκ _) (le_max_right _ _))]
      exact mul_le_mul_of_nonneg_left (sub_pA hδ _) (iB_nn hκ _)
  calc ∫ z, iB hκ z.2 * max (tM hh wExt z - 2 * δ) 0 ∂μΩR
      ≤ ∫ z, iB hκ z.2 * pA hδ (tM hh wExt z) ∂μΩR :=
        integral_mono hmax_int hprod_B fun z =>
          mul_le_mul_of_nonneg_left (sub_pA hδ _) (iB_nn hκ _)
    _ = ∫ z, tMD hh wExt z * (tC hκ hh z.2 * sR hδ2 (tM hh wExt z)) ∂μΩR := hftc_eq
    _ ≤ Rε := hdt_le
private lemma pp_le {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Space d)}
    {T ε κ : ℝ}
    (hT : 0 < T) (hΩ_fin : volume (Ω : Set (Space d)) < ⊤)
    (hε : 0 < ε) (hκ0 : 0 < κ) (hκ6 : 6 * κ < T)
    {u f : Space d × ℝ → ℝ} {u₀ : Space d → ℝ} {G : Space d × ℝ → Space d}
    (hu₀_lp : MemLp u₀ 2 (volume.restrict (Ω : Set (Space d))))
    (hf_int : IntegrableOn f (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) volume)
    (hgrad : HasZeroBoundaryGradient (OMA.S_mo_418304.cylinder Ω T) u G)
    (hweak : ∀ φ : 𝓓(beforeFinalTime Ω T, ℝ),
      (∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), inner ℝ (G z) (dx φ z) - u z * dt φ z) =
        (∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), f z * φ z) +
        ∫ x in (Ω : Set (Space d)), u₀ x * φ (x, 0))
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume)
    (hF_supp : ∀ w, w ∉ (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) → F w = 0)
    (hf_le_F : ∀ᵐ z ∂volume.restrict (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), f z ≤ F z)
    (hu₀_le_F₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (Space d)), u₀ x ≤ F₀ x) :
    let Q : Set (Space d × ℝ) := (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))
    let hκ : κ < T - 2 * κ := by linarith
    ∫ z in Q, iB hκ z.2 * max (u z - vEps d ε F₀ F z) 0 ≤
      (∫ z in Q, |F z - ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)|) +
      (∫ x in (Ω : Set (Space d)), |F₀ x - ∫ y : Space d, hK d (x - y) ε * F₀ y|) := by
  intro Q hκ
  let μΩR := (volume.restrict (Ω : Set (Space d))).prod (volume : Measure ℝ)
  let wExt : Space d × ℝ → ℝ := indicator Q (fun z => u z - vEps d ε F₀ F z)
  let Rε : ℝ := (∫ z in Q, |F z - ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)|) +
    (∫ x in (Ω : Set (Space d)), |F₀ x - ∫ y : Space d, hK d (x - y) ε * F₀ y|)
  have hQ_m : MeasurableSet Q := (OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet
  have hQ_fin : volume Q < ⊤ := by
    change volume ((Ω : Set (Space d)) ×ˢ Ioo 0 T) < ⊤
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top hΩ_fin ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
  have hu_lp : MemLp u 2 (volume.restrict Q) := hgrad.1
  have hG_lp : MemLp G 2 (volume.restrict Q) := hgrad.2.1
  have hh0 : 0 < κ / 4 := by linarith
  obtain ⟨hw_int, _, _, _, _, _, _⟩ :=
    wd_mol hd hT hΩ_fin hε hh0 (by linarith) hu₀_lp hf_int hu_lp hG_lp hweak
      hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int hF_supp
  obtain ⟨Mξ, hMξ0, hMξ⟩ := sR_db hκ
  have hmol_lim : Tendsto (fun h : ℝ =>
      if hh : 0 < h then ∫ z, |tM hh wExt z - wExt z| ∂μΩR else 0)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hslice_le : ∀ {h : ℝ} (hh : 0 < h) {x : Space d},
        Integrable (fun t : ℝ => wExt (x, t)) volume →
        ∫ s : ℝ, |tM hh wExt (x, s) - wExt (x, s)| ≤ 2 * ∫ t : ℝ, |wExt (x, t)| := by
      intro h hh x hx
      have hprod : Integrable (fun p : ℝ × ℝ => tB hh (p.1 - p.2) * |wExt (x, p.2)|) (volume.prod volume) := by
        have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => tB hh (p.1 - p.2) * |wExt (x, p.2)|) (volume.prod volume) :=
          (((tB_cd hh).continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
            (hx.abs.aestronglyMeasurable.comp_snd)
        refine (integrable_prod_iff' hm).mpr ⟨ae_of_all _ fun t => by
          dsimp only; exact ((tB_int hh).comp_sub_right t).mul_const |wExt (x, t)|, ?_⟩
        simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (tB_nn hh _), abs_abs,
          integral_mul_const, integral_sub_right_eq_self (tB hh), tB_i hh, one_mul]
        exact hx.abs
      have hmol_int : Integrable (fun s : ℝ => tM hh wExt (x, s)) volume := by
        have hm' : AEStronglyMeasurable (fun p : ℝ × ℝ => tB hh (p.1 - p.2) * wExt (x, p.2)) (volume.prod volume) :=
          (((tB_cd hh).continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
            (hx.aestronglyMeasurable.comp_snd)
        have h1 : Integrable (fun p : ℝ × ℝ => tB hh (p.1 - p.2) * wExt (x, p.2)) (volume.prod volume) :=
          hprod.mono' hm' (ae_of_all _ fun p => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tB_nn hh _)])
        simpa only [tM, smul_eq_mul] using h1.integral_prod_left
      calc ∫ s : ℝ, |tM hh wExt (x, s) - wExt (x, s)|
          ≤ ∫ s : ℝ, (|tM hh wExt (x, s)| + |wExt (x, s)|) :=
            integral_mono (hmol_int.sub hx).abs (hmol_int.abs.add hx.abs) fun s => abs_sub _ _
        _ = (∫ s : ℝ, |tM hh wExt (x, s)|) + ∫ s : ℝ, |wExt (x, s)| :=
            integral_add hmol_int.abs hx.abs
        _ ≤ (∫ s : ℝ, ∫ t : ℝ, tB hh (s - t) * |wExt (x, t)|) + ∫ s : ℝ, |wExt (x, s)| := by
            refine add_le_add (integral_mono hmol_int.abs hprod.integral_prod_left fun s => ?_) le_rfl
            unfold tM; simp_rw [smul_eq_mul]
            refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
              (ae_of_all _ fun _ => abs_nonneg _) ?_ (ae_of_all _ fun t => by
                dsimp only; rw [abs_mul, abs_of_nonneg (tB_nn hh _)]))
            have hdom : Integrable (fun t : ℝ => tB hh (s - t) * |wExt (x, t)|) volume := by
              obtain ⟨Mb, _, hMb⟩ := tB_bd hh
              refine (hx.abs.const_mul Mb).mono'
                ((((tB_cd hh).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
                  hx.abs.aestronglyMeasurable)
                (ae_of_all _ fun t => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tB_nn hh _) (abs_nonneg _))]
                  exact mul_le_mul_of_nonneg_right (by simpa [abs_of_nonneg (tB_nn hh _)] using hMb _) (abs_nonneg _))
            exact hdom
        _ = 2 * ∫ t : ℝ, |wExt (x, t)| := by
            rw [integral_integral_swap hprod]
            have h1 : ∀ t : ℝ, ∫ s : ℝ, tB hh (s - t) * |wExt (x, t)| = |wExt (x, t)| := fun t => by
              rw [integral_mul_const, integral_sub_right_eq_self (tB hh) t, tB_i hh, one_mul]
            simp_rw [h1]; ring
    have hzero : ∫ _ in (Ω : Set (Space d)), (0 : ℝ) = 0 := integral_zero _ _
    have hdct : Tendsto (fun h : ℝ =>
        ∫ x in (Ω : Set (Space d)),
          if hh : 0 < h then ∫ s : ℝ, |tM hh wExt (x, s) - wExt (x, s)| else 0)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      conv_rhs => rw [← hzero]
      refine tendsto_integral_filter_of_dominated_convergence (fun x => 2 * ∫ t : ℝ, |wExt (x, t)|) ?_ ?_
        (hw_int.norm.integral_prod_left.const_mul 2) ?_
      · refine eventually_nhdsWithin_of_forall fun h hh => ?_
        have hpos : 0 < h := hh
        simp only [dif_pos hpos]
        exact ((tM_int hpos hw_int).sub hw_int).abs.integral_prod_left.aestronglyMeasurable
      · refine eventually_nhdsWithin_of_forall fun h hh => ?_
        have hpos : 0 < h := hh
        filter_upwards [hw_int.prod_right_ae] with x hx
        simp only [dif_pos hpos, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
        exact hslice_le hpos hx
      · filter_upwards [hw_int.prod_right_ae] with x hx
        have h1 := ts_tM hx
        refine h1.congr fun h => ?_
        by_cases hh : 0 < h <;> simp [hh, tM, smul_eq_mul]
        rfl
    refine hdct.congr' (eventually_nhdsWithin_of_forall fun h hh => ?_)
    have hpos : 0 < h := hh
    simp only [dif_pos hpos]
    exact (integral_prod _ ((tM_int hpos hw_int).sub hw_int).abs).symm
  have hδ_le : ∀ δ : ℝ, 0 < δ →
      ∫ z in Q, iB hκ z.2 * max (u z - vEps d ε F₀ F z - 2 * δ) 0 ≤ Rε := fun δ hδ => by
    have hsub_int : Integrable (fun z => iB hκ z.2 * max (wExt z - 2 * δ) 0) μΩR := by
      have hm_le : ∀ z, iB hκ z.2 * max (wExt z - 2 * δ) 0 ≤ Mξ * |wExt z| := fun z => by
        have h1 : iB hκ z.2 ≤ Mξ := by simpa [abs_of_nonneg (iB_nn hκ _)] using hMξ z.2
        have h2 : max (wExt z - 2 * δ) 0 ≤ |wExt z| := max_le (by linarith [le_abs_self (wExt z)]) (abs_nonneg _)
        exact mul_le_mul h1 h2 (le_max_right _ _) hMξ0
      refine (hw_int.norm.const_mul Mξ).mono'
        (((iB_cd hκ).continuous.comp continuous_snd).aestronglyMeasurable.mul
          ((hw_int.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const))
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (iB_nn hκ _) (le_max_right _ _))]
          exact hm_le z)
    have hrew_Q : ∫ z, iB hκ z.2 * max (wExt z - 2 * δ) 0 ∂μΩR =
        ∫ z in Q, iB hκ z.2 * max (u z - vEps d ε F₀ F z - 2 * δ) 0 := by
      have hind : (fun z => iB hκ z.2 * max (wExt z - 2 * δ) 0) =
          indicator Q (fun z => iB hκ z.2 * max (u z - vEps d ε F₀ F z - 2 * δ) 0) := by
        funext z
        by_cases hz : z ∈ Q
        · rw [indicator_of_mem hz]; simp [wExt, indicator_of_mem hz]
        · rw [indicator_of_notMem hz]; simp [wExt, indicator_of_notMem hz, hδ.le]
      rw [hind, inticp]
    rw [← hrew_Q]
    have hbound_h : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0),
        ∫ z, iB hκ z.2 * max (wExt z - 2 * δ) 0 ∂μΩR ≤
          Rε + Mξ * (if hh : 0 < h then ∫ z, |tM hh wExt z - wExt z| ∂μΩR else 0) := by
      have hlt : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), h < κ / 2 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
      filter_upwards [self_mem_nhdsWithin, hlt] with h hh hlt'
      have hh0 : 0 < h := hh
      simp only [dif_pos hh0]
      have hlip : ∀ z, iB hκ z.2 * max (wExt z - 2 * δ) 0 ≤
          iB hκ z.2 * max (tM hh0 wExt z - 2 * δ) 0 +
            Mξ * |tM hh0 wExt z - wExt z| := fun z => by
        have h1 : iB hκ z.2 ≤ Mξ := by simpa [abs_of_nonneg (iB_nn hκ _)] using hMξ z.2
        have h2 : max (wExt z - 2 * δ) 0 - max (tM hh0 wExt z - 2 * δ) 0 ≤ |tM hh0 wExt z - wExt z| := by
          rcases le_total (wExt z - 2 * δ) 0 with hle | hge
          · rw [max_eq_right hle]; linarith [le_max_right (tM hh0 wExt z - 2 * δ) 0, abs_nonneg (tM hh0 wExt z - wExt z)]
          · rw [max_eq_left hge]
            have h3 := le_max_left (tM hh0 wExt z - 2 * δ) 0
            have h4 := (abs_le.mp (le_rfl : |tM hh0 wExt z - wExt z| ≤ |tM hh0 wExt z - wExt z|)).1
            linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (iB_nn hκ z.2)
        have h4 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (tM hh0 wExt z - wExt z))
        linarith
      have hmol_max_int : Integrable (fun z => iB hκ z.2 * max (tM hh0 wExt z - 2 * δ) 0) μΩR := by
        refine ((tM_int hh0 hw_int).norm.const_mul Mξ).mono'
          (((iB_cd hκ).continuous.comp continuous_snd).aestronglyMeasurable.mul
            (((tM_int hh0 hw_int).aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const))
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (iB_nn hκ _) (le_max_right _ _))]
            exact mul_le_mul (by simpa [abs_of_nonneg (iB_nn hκ _)] using hMξ z.2)
              (max_le (by rw [Real.norm_eq_abs]; linarith [le_abs_self (tM hh0 wExt z), hδ]) (norm_nonneg _))
              (le_max_right _ _) hMξ0)
      have herr_int : Integrable (fun z => Mξ * |tM hh0 wExt z - wExt z|) μΩR :=
        ((tM_int hh0 hw_int).sub hw_int).abs.const_mul Mξ
      calc ∫ z, iB hκ z.2 * max (wExt z - 2 * δ) 0 ∂μΩR
          ≤ ∫ z, (iB hκ z.2 * max (tM hh0 wExt z - 2 * δ) 0 +
              Mξ * |tM hh0 wExt z - wExt z|) ∂μΩR :=
            integral_mono hsub_int (hmol_max_int.add herr_int) hlip
        _ = (∫ z, iB hκ z.2 * max (tM hh0 wExt z - 2 * δ) 0 ∂μΩR) +
              Mξ * ∫ z, |tM hh0 wExt z - wExt z| ∂μΩR := by
            rw [integral_add hmol_max_int herr_int, integral_const_mul]
        _ ≤ Rε + Mξ * ∫ z, |tM hh0 wExt z - wExt z| ∂μΩR :=
            add_le_add
              (pAm_le hd hT hΩ_fin hε hκ0 hκ6 hh0 (by linarith) hδ
                hu₀_lp hf_int hgrad hweak hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int hF_supp hf_le_F hu₀_le_F₀) le_rfl
    have hrhs_lim : Tendsto (fun h : ℝ =>
        Rε + Mξ * (if hh : 0 < h then ∫ z, |tM hh wExt z - wExt z| ∂μΩR else 0))
        (nhdsWithin 0 (Ioi 0)) (nhds Rε) := by
      simpa using tendsto_const_nhds.add (hmol_lim.const_mul Mξ)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim hbound_h
  have hQ_int_w : IntegrableOn (fun z => u z - vEps d ε F₀ F z) Q volume := by
    have h1 : Integrable wExt μΩR := hw_int
    have hμ : μΩR = volume.restrict ((Ω : Set (Space d)) ×ˢ univ) := by
      dsimp only [μΩR]; rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)),
        Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hμ] at h1
    have h2 := (integrable_indicator_iff hQ_m).mp h1
    unfold IntegrableOn at h2 ⊢
    have hinter : Q ∩ ((Ω : Set (Space d)) ×ˢ univ) = Q := by
      ext ⟨x, t⟩; simp only [mem_inter_iff, mem_prod, mem_univ, and_true, Q,
        OMA.S_mo_418304.cylinder, TopologicalSpace.Opens.coe_mk, mem_Ioo]; tauto
    rwa [Measure.restrict_restrict hQ_m, hinter] at h2
  have hpos_int : IntegrableOn (fun z => iB hκ z.2 * max (u z - vEps d ε F₀ F z) 0) Q volume := by
    refine (hQ_int_w.norm.const_mul Mξ).mono'
      (((iB_cd hκ).continuous.comp continuous_snd).aestronglyMeasurable.mul
        (hQ_int_w.aestronglyMeasurable.sup aestronglyMeasurable_const))
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (iB_nn hκ _) (le_max_right _ _))]
        exact mul_le_mul (by simpa [abs_of_nonneg (iB_nn hκ _)] using hMξ z.2)
          (max_le (le_abs_self _) (abs_nonneg _)) (le_max_right _ _) hMξ0)
  refine le_of_forall_pos_le_add fun η hη => ?_
  let Cvol : ℝ := Mξ * (volume Q).toReal + 1
  have hCvol : 0 < Cvol := by
    have : 0 ≤ Mξ * (volume Q).toReal := mul_nonneg hMξ0 ENNReal.toReal_nonneg
    linarith
  let δ : ℝ := η / (2 * Cvol)
  have hδ : 0 < δ := by positivity
  have hsub_int : IntegrableOn (fun z => iB hκ z.2 * max (u z - vEps d ε F₀ F z - 2 * δ) 0) Q volume := by
    refine (hQ_int_w.norm.const_mul Mξ).mono'
      (((iB_cd hκ).continuous.comp continuous_snd).aestronglyMeasurable.mul
        ((hQ_int_w.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const))
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (iB_nn hκ _) (le_max_right _ _))]
        exact mul_le_mul (by simpa [abs_of_nonneg (iB_nn hκ _)] using hMξ z.2)
          (max_le (by rw [Real.norm_eq_abs]; linarith [le_abs_self (u z - vEps d ε F₀ F z), hδ]) (norm_nonneg _))
          (le_max_right _ _) hMξ0)
  have hc_int : IntegrableOn (fun _ : Space d × ℝ => 2 * δ * Mξ) Q volume :=
    integrableOn_const (C := 2 * δ * Mξ) (s := Q) (μ := volume) (hs := hQ_fin.ne)
  calc ∫ z in Q, iB hκ z.2 * max (u z - vEps d ε F₀ F z) 0
      ≤ ∫ z in Q, (iB hκ z.2 * max (u z - vEps d ε F₀ F z - 2 * δ) 0 + 2 * δ * Mξ) := by
        refine setIntegral_mono_on hpos_int (hsub_int.add hc_int) hQ_m fun z _ => ?_
        have h1 : max (u z - vEps d ε F₀ F z) 0 ≤ max (u z - vEps d ε F₀ F z - 2 * δ) 0 + 2 * δ := by
          refine max_le ?_ (by linarith [le_max_right (u z - vEps d ε F₀ F z - 2 * δ) 0])
          linarith [le_max_left (u z - vEps d ε F₀ F z - 2 * δ) 0]
        have h2 := mul_le_mul_of_nonneg_left h1 (iB_nn hκ z.2)
        have h3 : iB hκ z.2 ≤ Mξ := by simpa [abs_of_nonneg (iB_nn hκ _)] using hMξ z.2
        have h4 : iB hκ z.2 * (2 * δ) ≤ 2 * δ * Mξ := by nlinarith
        linarith
    _ = (∫ z in Q, iB hκ z.2 * max (u z - vEps d ε F₀ F z - 2 * δ) 0) +
          (2 * δ * Mξ) * (volume Q).toReal := by
        rw [integral_add hsub_int hc_int, setIntegral_const, smul_eq_mul, Measure.real]; ring
    _ ≤ Rε + 2 * δ * Cvol := by
        have h1 := hδ_le δ hδ
        have h2 : (2 * δ * Mξ) * (volume Q).toReal ≤ 2 * δ * Cvol := by
          dsimp only [Cvol]; nlinarith
        linarith
    _ = Rε + η := by
        dsimp only [δ]; field_simp [hCvol.ne']
private lemma ws_levF {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Space d)} {T : ℝ}
    (hT : 0 < T) (hΩ_fin : volume (Ω : Set (Space d)) < ⊤)
    {u f : Space d × ℝ → ℝ} {u₀ : Space d → ℝ} {G : Space d × ℝ → Space d}
    (hu₀_lp : MemLp u₀ 2 (volume.restrict (Ω : Set (Space d))))
    (hf_int : IntegrableOn f (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) volume)
    (hgrad : HasZeroBoundaryGradient (OMA.S_mo_418304.cylinder Ω T) u G)
    (hweak : ∀ φ : 𝓓(beforeFinalTime Ω T, ℝ),
      (∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), inner ℝ (G z) (dx φ z) - u z * dt φ z) =
        (∫ z in (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), f z * φ z) +
        ∫ x in (Ω : Set (Space d)), u₀ x * φ (x, 0))
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume)
    (hF_supp : ∀ w, w ∉ (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)) → F w = 0)
    (hf_le_F : ∀ᵐ z ∂volume.restrict (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)), f z ≤ F z)
    (hu₀_le_F₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (Space d)), u₀ x ≤ F₀ x) :
    ∀ᵐ z ∂volume.restrict (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)),
      u z ≤ vFree d F₀ F z := by
  let Q : Set (Space d × ℝ) := (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))
  have hQ_m : MeasurableSet Q := (OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet
  have hQ_fin : volume Q < ⊤ := by
    change volume ((Ω : Set (Space d)) ×ˢ Ioo 0 T) < ⊤
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top hΩ_fin ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
  have hu_lp : MemLp u 2 (volume.restrict Q) := hgrad.1
  have hm_vF : Measurable (vFree d F₀ F) := by
    unfold vFree
    have hm1 : Measurable (fun p : (Space d × ℝ) × Space d => hK d (p.1.1 - p.2) p.1.2 * F₀ p.2) :=
      ((mhK d).comp
        (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
          (continuous_snd.comp continuous_fst)).measurable).mul (hF₀_m.comp measurable_snd)
    have hm2 : Measurable (fun p : (Space d × ℝ) × (Space d × ℝ) => hK d (p.1.1 - p.2.1) (p.1.2 - p.2.2) * F p.2) :=
      ((mhK d).comp
        (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).prodMk
          ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd))).measurable).mul
        (hF_m.comp measurable_snd)
    exact hm1.stronglyMeasurable.integral_prod_right'.measurable.add
      hm2.stronglyMeasurable.integral_prod_right'.measurable
  have hvF_intQ : IntegrableOn (vFree d F₀ F) Q volume := by
    have hprod_int : IntegrableOn (vFree d F₀ F) (univ ×ˢ Ioo 0 T) volume := by
      unfold IntegrableOn
      rw [Measure.volume_eq_prod (Space d) ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
      refine (integrable_prod_iff' hm_vF.aestronglyMeasurable).mpr
        ⟨ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
          (vF_si d hT hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int ht).1, ?_⟩
      let Mv : ℝ := (∫ y, F₀ y) + ∫ w, F w
      refine (integrableOn_const (C := Mv) (s := Ioo 0 T) (μ := volume)
        (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
        hm_vF.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
      have hv_nn : ∀ x, 0 ≤ vFree d F₀ F (x, t) := fun x =>
        add_nonneg (integral_nonneg fun y => mul_nonneg (hK_nn _ _ _) (hF₀_nn y))
          (integral_nonneg fun w => mul_nonneg (hK_nn _ _ _) (hF_nn w))
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hrew : ∀ x, ‖vFree d F₀ F (x, t)‖ = vFree d F₀ F (x, t) := fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hv_nn x)]
      simp_rw [hrew]
      exact (vF_si d hT hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int ht).2
    exact hprod_int.mono_set (fun z hz => ⟨mem_univ _, hz.2⟩)
  have hR0_lim : Tendsto (fun ε : ℝ =>
      ∫ x in (Ω : Set (Space d)), |F₀ x - ∫ y : Space d, hK d (x - y) ε * F₀ y|)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ts_hC d hF₀_int)
      (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
      (eventually_nhdsWithin_of_forall fun ε hε => ?_)
    have hGF₀ : Integrable (fun x : Space d => ∫ y : Space d, hK d (x - y) ε * F₀ y) volume := by
      have hm : Measurable (fun p : Space d × Space d => hK d (p.1 - p.2) ε * F₀ p.2) :=
        ((mhK_s d ε).comp (continuous_fst.sub continuous_snd).measurable).mul
          (hF₀_m.comp measurable_snd)
      have hp : Integrable (fun p : Space d × Space d => hK d (p.1 - p.2) ε * F₀ p.2) (volume.prod volume) := by
        refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y =>
          ((intHK d hε).comp_sub_right y).mul_const (F₀ y), ?_⟩
        simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn _ _ _),
          abs_of_nonneg (hF₀_nn _), integral_mul_const,
          integral_sub_right_eq_self (fun x => hK d x ε),
          ihK1 d hε, one_mul]
        exact hF₀_int
      exact hp.integral_prod_left
    have hcomm : ∫ x in (Ω : Set (Space d)), |F₀ x - ∫ y : Space d, hK d (x - y) ε * F₀ y| =
        ∫ x in (Ω : Set (Space d)), |(∫ y : Space d, hK d (x - y) ε * F₀ y) - F₀ x| :=
      integral_congr_ae (ae_of_all _ fun x => abs_sub_comm _ _)
    rw [hcomm]
    exact setIntegral_le_integral (hGF₀.sub hF₀_int).abs (ae_of_all _ fun _ => abs_nonneg _)
  have hR1_lim : Tendsto (fun ε : ℝ =>
      ∫ z in Q, |F z - ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)|)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hF_prod : Integrable F (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
    have hF_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable (fun x : Space d => F (x, t)) volume :=
      ae_restrict_of_ae hF_prod.prod_left_ae
    have htop_lim : Tendsto (fun ε : ℝ =>
        ∫ t in Ioo 0 T, ∫ x : Space d, |(∫ y : Space d, hK d (x - y) ε * F (y, t)) - F (x, t)|)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hzero : ∫ _ in Ioo 0 T, (0 : ℝ) = 0 := integral_zero _ _
      conv_rhs => rw [← hzero]
      refine tendsto_integral_filter_of_dominated_convergence (fun t => 2 * ∫ x : Space d, F (x, t)) ?_ ?_
        (hF_prod.integral_prod_right.const_mul 2).integrableOn ?_
      · refine eventually_nhdsWithin_of_forall fun ε _ => ?_
        have hGF_m : Measurable (fun z : Space d × ℝ => ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)) :=
          (((mhK_s d ε).comp ((continuous_fst.comp continuous_fst).sub continuous_snd).measurable).mul
            (hF_m.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).measurable)).stronglyMeasurable.integral_prod_right'.measurable
        exact (hGF_m.sub hF_m).abs.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      · refine eventually_nhdsWithin_of_forall fun ε hε => ?_
        have hε0 : 0 < ε := hε
        filter_upwards [hF_slice] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
        have hp : Integrable (fun p : Space d × Space d => hK d (p.1 - p.2) ε * F (p.2, t)) (volume.prod volume) := by
          have hm : Measurable (fun p : Space d × Space d => hK d (p.1 - p.2) ε * F (p.2, t)) :=
            ((mhK_s d ε).comp (continuous_fst.sub continuous_snd).measurable).mul
              (hF_m.comp (continuous_snd.prodMk continuous_const).measurable)
          refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y => by
            dsimp only; exact ((intHK d hε0).comp_sub_right y).mul_const (F (y, t)), ?_⟩
          simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn _ _ _),
            abs_of_nonneg (hF_nn _), integral_mul_const,
            integral_sub_right_eq_self (fun x => hK d x ε),
            ihK1 d hε0, one_mul]
          exact ht
        have hG_int : Integrable (fun x : Space d => ∫ y : Space d, hK d (x - y) ε * F (y, t)) volume :=
          hp.integral_prod_left
        have hG_eq : ∫ x : Space d, (∫ y : Space d, hK d (x - y) ε * F (y, t)) = ∫ y : Space d, F (y, t) := by
          rw [integral_integral_swap hp]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          rw [integral_mul_const, integral_sub_right_eq_self (fun x => hK d x ε) y,
            ihK1 d hε0, one_mul]
        calc ∫ x : Space d, |(∫ y : Space d, hK d (x - y) ε * F (y, t)) - F (x, t)|
            ≤ ∫ x : Space d, ((∫ y : Space d, hK d (x - y) ε * F (y, t)) + F (x, t)) :=
              integral_mono (hG_int.sub ht).abs (hG_int.add ht) fun x => by
                have h1 : 0 ≤ ∫ y, hK d (x - y) ε * F (y, t) :=
                  integral_nonneg fun y => mul_nonneg (hK_nn _ _ _) (hF_nn _)
                have h2 : 0 ≤ F (x, t) := hF_nn _
                rw [abs_le]; constructor <;> linarith
          _ = 2 * ∫ x : Space d, F (x, t) := by rw [integral_add hG_int ht, hG_eq]; ring
      · filter_upwards [hF_slice] with t ht
        exact ts_hC d ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_lim
      (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
      (eventually_nhdsWithin_of_forall fun ε hε => ?_)
    have hε0 : 0 < ε := hε
    have hGF_m : Measurable (fun z : Space d × ℝ => ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)) :=
      (((mhK_s d ε).comp ((continuous_fst.comp continuous_fst).sub continuous_snd).measurable).mul
        (hF_m.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).measurable)).stronglyMeasurable.integral_prod_right'.measurable
    have hprod_abs : Integrable (fun z : Space d × ℝ => |(∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)) - F z|)
        (volume.prod (volume.restrict (Ioo 0 T))) := by
      refine (integrable_prod_iff' (hGF_m.sub hF_m).abs.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · filter_upwards [hF_slice] with t ht
        have hp : Integrable (fun p : Space d × Space d => hK d (p.1 - p.2) ε * F (p.2, t)) (volume.prod volume) := by
          have hm : Measurable (fun p : Space d × Space d => hK d (p.1 - p.2) ε * F (p.2, t)) :=
            ((mhK_s d ε).comp (continuous_fst.sub continuous_snd).measurable).mul
              (hF_m.comp (continuous_snd.prodMk continuous_const).measurable)
          refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y => by
            dsimp only; exact ((intHK d hε0).comp_sub_right y).mul_const (F (y, t)), ?_⟩
          simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn _ _ _),
            abs_of_nonneg (hF_nn _), integral_mul_const,
            integral_sub_right_eq_self (fun x => hK d x ε),
            ihK1 d hε0, one_mul]
          exact ht
        exact (hp.integral_prod_left.sub ht).abs
      · refine (hF_prod.integral_prod_right.const_mul 2).integrableOn.mono'
          (hGF_m.sub hF_m).abs.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
        filter_upwards [hF_slice] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        simp_rw [Real.norm_eq_abs, abs_abs]
        have hp : Integrable (fun p : Space d × Space d => hK d (p.1 - p.2) ε * F (p.2, t)) (volume.prod volume) := by
          have hm : Measurable (fun p : Space d × Space d => hK d (p.1 - p.2) ε * F (p.2, t)) :=
            ((mhK_s d ε).comp (continuous_fst.sub continuous_snd).measurable).mul
              (hF_m.comp (continuous_snd.prodMk continuous_const).measurable)
          refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y => by
            dsimp only; exact ((intHK d hε0).comp_sub_right y).mul_const (F (y, t)), ?_⟩
          simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn _ _ _),
            abs_of_nonneg (hF_nn _), integral_mul_const,
            integral_sub_right_eq_self (fun x => hK d x ε),
            ihK1 d hε0, one_mul]
          exact ht
        have hG_int := hp.integral_prod_left
        have hG_eq : ∫ x : Space d, (∫ y : Space d, hK d (x - y) ε * F (y, t)) = ∫ y : Space d, F (y, t) := by
          rw [integral_integral_swap hp]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only; rw [integral_mul_const, integral_sub_right_eq_self (fun x => hK d x ε) y,
            ihK1 d hε0, one_mul]
        calc ∫ x : Space d, |(∫ y : Space d, hK d (x - y) ε * F (y, t)) - F (x, t)|
            ≤ ∫ x : Space d, ((∫ y : Space d, hK d (x - y) ε * F (y, t)) + F (x, t)) :=
              integral_mono (hG_int.sub ht).abs (hG_int.add ht) fun x => by
                have h1 : 0 ≤ ∫ y, hK d (x - y) ε * F (y, t) :=
                  integral_nonneg fun y => mul_nonneg (hK_nn _ _ _) (hF_nn _)
                have h2 : 0 ≤ F (x, t) := hF_nn _
                rw [abs_le]; constructor <;> linarith
          _ = 2 * ∫ x : Space d, F (x, t) := by rw [integral_add hG_int ht, hG_eq]; ring
    have hprod_on : IntegrableOn (fun z : Space d × ℝ => |(∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)) - F z|)
        (univ ×ˢ Ioo 0 T) volume := by
      unfold IntegrableOn
      rwa [Measure.volume_eq_prod (Space d) ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
    have hcomm : ∫ z in Q, |F z - ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)| =
        ∫ z in Q, |(∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)) - F z| :=
      integral_congr_ae (ae_of_all _ fun z => abs_sub_comm _ _)
    rw [hcomm]
    calc ∫ z in Q, |(∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)) - F z|
        ≤ ∫ z in univ ×ˢ Ioo 0 T, |(∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)) - F z| :=
          setIntegral_mono_set hprod_on (ae_of_all _ fun _ => abs_nonneg _)
            (Filter.Eventually.of_forall fun z hz => ⟨mem_univ _, hz.2⟩)
      _ = ∫ t in Ioo 0 T, ∫ x : Space d, |(∫ y : Space d, hK d (x - y) ε * F (y, t)) - F (x, t)| := by
          rw [Measure.volume_eq_prod (Space d) ℝ, ← Measure.prod_restrict, Measure.restrict_univ,
            integral_prod_symm _ hprod_abs]
  have hκ_ae : ∀ {κ : ℝ}, 0 < κ → 6 * κ < T →
      ∀ᵐ z ∂volume.restrict Q, z.2 ∈ Ioo κ (T - 2 * κ) → u z ≤ vFree d F₀ F z := by
    intro κ hκ0 hκ6
    have hκ : κ < T - 2 * κ := by linarith
    obtain ⟨Mξ, hMξ0, hMξ⟩ := sR_db hκ
    have hLHS_int : IntegrableOn (fun z => iB hκ z.2 * max (u z - vFree d F₀ F z) 0) Q volume := by
      have hdiff : IntegrableOn (fun z => u z - vFree d F₀ F z) Q volume :=
        (hu_lp.integrable (by norm_num)).sub hvF_intQ
      refine (hdiff.norm.const_mul Mξ).mono'
        (((iB_cd hκ).continuous.comp continuous_snd).aestronglyMeasurable.mul
          (hdiff.aestronglyMeasurable.sup aestronglyMeasurable_const))
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (iB_nn hκ _) (le_max_right _ _))]
          exact mul_le_mul (by simpa [abs_of_nonneg (iB_nn hκ _)] using hMξ z.2)
            (max_le (le_abs_self _) (abs_nonneg _)) (le_max_right _ _) hMξ0)
    have hzero_le : ∫ z in Q, iB hκ z.2 * max (u z - vFree d F₀ F z) 0 ≤ 0 := by
      have hrhs_lim : Tendsto (fun ε : ℝ =>
          ((∫ z in Q, |F z - ∫ y : Space d, hK d (z.1 - y) ε * F (y, z.2)|) +
            (∫ x in (Ω : Set (Space d)), |F₀ x - ∫ y : Space d, hK d (x - y) ε * F₀ y|)) +
          Mξ * ∫ z in Q, |vEps d ε F₀ F z - vFree d F₀ F z|)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        simpa using (hR1_lim.add hR0_lim).add
          ((ts_vEvF d hT hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int).const_mul Mξ)
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim (eventually_nhdsWithin_of_forall fun ε hε => ?_)
      have hε0 : 0 < ε := hε
      have hvE_intQ : IntegrableOn (vEps d ε F₀ F) Q volume := by
        let Mv : ℝ := (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * ((∫ y, F₀ y) + ∫ w, F w)
        refine (integrableOn_const (C := Mv) (s := Q) (μ := volume) (hs := hQ_fin.ne)).mono'
          (vE_m d ε hF₀_m hF_m).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hQ_m] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (vE_nn d (ε := ε) hF₀_nn hF_nn z)]
        exact vE_bd d hε0 hF₀_nn hF_nn hF₀_int hF_int hz.2.1.le
      have hposE_int : IntegrableOn (fun z => iB hκ z.2 * max (u z - vEps d ε F₀ F z) 0) Q volume := by
        have hdiff := (hu_lp.integrable (by norm_num)).sub hvE_intQ
        refine (hdiff.norm.const_mul Mξ).mono'
          (((iB_cd hκ).continuous.comp continuous_snd).aestronglyMeasurable.mul
            (hdiff.aestronglyMeasurable.sup aestronglyMeasurable_const))
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (iB_nn hκ _) (le_max_right _ _))]
            exact mul_le_mul (by simpa [abs_of_nonneg (iB_nn hκ _)] using hMξ z.2)
              (max_le (le_abs_self _) (abs_nonneg _)) (le_max_right _ _) hMξ0)
      have herr_int : IntegrableOn (fun z => Mξ * |vEps d ε F₀ F z - vFree d F₀ F z|) Q volume :=
        (hvE_intQ.sub hvF_intQ).abs.const_mul Mξ
      calc ∫ z in Q, iB hκ z.2 * max (u z - vFree d F₀ F z) 0
          ≤ ∫ z in Q, (iB hκ z.2 * max (u z - vEps d ε F₀ F z) 0 +
              Mξ * |vEps d ε F₀ F z - vFree d F₀ F z|) := by
            refine setIntegral_mono_on hLHS_int (hposE_int.add herr_int) hQ_m fun z _ => ?_
            have h1 : max (u z - vFree d F₀ F z) 0 ≤ max (u z - vEps d ε F₀ F z) 0 + |vEps d ε F₀ F z - vFree d F₀ F z| := by
              refine max_le ?_ (by linarith [le_max_right (u z - vEps d ε F₀ F z) 0, abs_nonneg (vEps d ε F₀ F z - vFree d F₀ F z)])
              have h2 := le_max_left (u z - vEps d ε F₀ F z) 0
              have h3 := le_abs_self (vEps d ε F₀ F z - vFree d F₀ F z)
              linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (iB_nn hκ z.2)
            have h3 : iB hκ z.2 ≤ Mξ := by simpa [abs_of_nonneg (iB_nn hκ _)] using hMξ z.2
            have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (vEps d ε F₀ F z - vFree d F₀ F z))
            linarith
        _ = (∫ z in Q, iB hκ z.2 * max (u z - vEps d ε F₀ F z) 0) +
              Mξ * ∫ z in Q, |vEps d ε F₀ F z - vFree d F₀ F z| := by
            rw [integral_add hposE_int herr_int, integral_const_mul]
        _ ≤ _ := add_le_add
            (pp_le hd hT hΩ_fin hε0 hκ0 hκ6 hu₀_lp hf_int hgrad hweak
              hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int hF_supp hf_le_F hu₀_le_F₀) le_rfl
    have hzero : ∫ z in Q, iB hκ z.2 * max (u z - vFree d F₀ F z) 0 = 0 :=
      le_antisymm hzero_le (integral_nonneg fun z => mul_nonneg (iB_nn hκ _) (le_max_right _ _))
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun z => mul_nonneg (iB_nn hκ _) (le_max_right _ _)) hLHS_int).mp hzero
    filter_upwards [hae0] with z hz ht
    have hξpos : 0 < iB hκ z.2 := iB_pos hκ ht
    have hmax0 : max (u z - vFree d F₀ F z) 0 = 0 := by
      rcases mul_eq_zero.mp hz with h1 | h2
      · exact absurd h1 hξpos.ne'
      · exact h2
    linarith [le_max_left (u z - vFree d F₀ F z) 0]
  have hall : ∀ᵐ z ∂volume.restrict Q, ∀ m : ℕ,
      z.2 ∈ Ioo (T / (10 * ((m : ℝ) + 1))) (T - 2 * (T / (10 * ((m : ℝ) + 1)))) → u z ≤ vFree d F₀ F z :=
    ae_all_iff.mpr fun m =>
      hκ_ae (by positivity) (by
        have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hden : (0 : ℝ) < 10 * ((m : ℝ) + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith)
  filter_upwards [hall, ae_restrict_mem hQ_m] with z hz hmem
  have ht0 : 0 < z.2 := hmem.2.1
  have htT : z.2 < T := hmem.2.2
  let δm : ℝ := min z.2 ((T - z.2) / 2)
  have hδm : 0 < δm := lt_min ht0 (by linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (T / (10 * δm))
  have hkm : T / (10 * ((m : ℝ) + 1)) < δm := by
    have hden : (0 : ℝ) < 10 * ((m : ℝ) + 1) := by positivity
    rw [div_lt_iff₀ hden]
    have h1 : T / (10 * δm) < (m : ℝ) + 1 := lt_trans hm (by linarith)
    have h2 : T < ((m : ℝ) + 1) * (10 * δm) := (div_lt_iff₀ (by positivity)).mp h1
    linarith
  refine hz m ⟨lt_of_lt_of_le hkm (min_le_left _ _), ?_⟩
  have h2 := lt_of_lt_of_le hkm (min_le_right _ _)
  linarith
lemma vF_enn {d : ℕ} {Ω : Opens (Space d)} {T : ℝ} (_hT : 0 < T)
    {F₀ : Space d → ℝ} {F : Space d × ℝ → ℝ}
    (hF₀_m : Measurable F₀) (hF_m : Measurable F)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y) (hF_nn : ∀ w, 0 ≤ F w)
    (hF₀_int : Integrable F₀ volume) (hF_int : Integrable F volume) :
    ∀ᵐ z ∂volume.restrict (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ)),
      ENNReal.ofReal (vFree d F₀ F z) =
        hIE d (fun x => ENNReal.ofReal (F₀ x)) z +
        hPE d (fun w => ENNReal.ofReal (F w)) z := by
  let Q : Set (Space d × ℝ) := (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))
  have hQ_m : MeasurableSet Q := (OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet
  have hslice_ae : ∀ t : ℝ, t ∈ Ioo 0 T →
      ∀ᵐ x : Space d ∂volume,
        Integrable (fun y : Space d => hK d (x - y) t * F₀ y) volume ∧
        Integrable (fun w : Space d × ℝ => hK d (x - w.1) (t - w.2) * F w) volume := fun t ht => by
    have ht0 : 0 < t := ht.1
    have hI0 : Integrable (fun p : Space d × Space d => hK d (p.1 - p.2) t * F₀ p.2) (volume.prod volume) := by
      have hm : Measurable (fun p : Space d × Space d => hK d (p.1 - p.2) t * F₀ p.2) :=
        ((mhK_s d t).comp (continuous_fst.sub continuous_snd).measurable).mul
          (hF₀_m.comp measurable_snd)
      refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y =>
        ((intHK d ht0).comp_sub_right y).mul_const (F₀ y), ?_⟩
      simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn _ _ _),
        abs_of_nonneg (hF₀_nn _), integral_mul_const,
        integral_sub_right_eq_self (fun x => hK d x t),
        ihK1 d ht0, one_mul]
      exact hF₀_int
    have hI1 : Integrable (fun p : Space d × (Space d × ℝ) => hK d (p.1 - p.2.1) (t - p.2.2) * F p.2)
        (volume.prod volume) := by
      have hm : Measurable (fun p : Space d × (Space d × ℝ) => hK d (p.1 - p.2.1) (t - p.2.2) * F p.2) :=
        ((mhK d).comp
          ((continuous_fst.sub (continuous_fst.comp continuous_snd)).prodMk
            (continuous_const.sub (continuous_snd.comp continuous_snd))).measurable).mul
          (hF_m.comp measurable_snd)
      refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun w => ?_, ?_⟩
      · dsimp only
        by_cases hw : w.2 < t
        · exact ((intHK d (show 0 < t - w.2 by linarith)).comp_sub_right w.1).mul_const (F w)
        · have h0 : ∀ x, hK d (x - w.1) (t - w.2) * F w = 0 := fun x => by
            rw [hK_le0 d (x - w.1) (show t - w.2 ≤ 0 by linarith), zero_mul]
          simp [h0]
      · have hnorm_eq : ∀ w : Space d × ℝ,
            ∫ x : Space d, ‖hK d (x - w.1) (t - w.2) * F w‖ =
              indicator {w : Space d × ℝ | w.2 < t} F w := fun w => by
          by_cases hw : w.2 < t
          · rw [indicator_of_mem (s := {w : Space d × ℝ | w.2 < t}) hw]
            simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn _ _ _),
              abs_of_nonneg (hF_nn w)]
            rw [integral_mul_const, integral_sub_right_eq_self (fun x => hK d x (t - w.2)) w.1,
              ihK1 d (by linarith), one_mul]
          · rw [indicator_of_notMem (s := {w : Space d × ℝ | w.2 < t}) hw]
            have h0 : ∀ x, ‖hK d (x - w.1) (t - w.2) * F w‖ = 0 := fun x => by
              rw [hK_le0 d (x - w.1) (show t - w.2 ≤ 0 by linarith), zero_mul, norm_zero]
            simp [h0]
        simp_rw [hnorm_eq]
        exact hF_int.indicator (measurableSet_lt measurable_snd measurable_const)
    exact hI0.prod_right_ae.and hI1.prod_right_ae
  have hS_m : MeasurableSet {z : Space d × ℝ |
      ENNReal.ofReal (vFree d F₀ F z) =
        hIE d (fun x => ENNReal.ofReal (F₀ x)) z +
        hPE d (fun w => ENNReal.ofReal (F w)) z} := by
    have hm_vF : Measurable (vFree d F₀ F) := by
      unfold vFree
      have hm1 : Measurable (fun p : (Space d × ℝ) × Space d => hK d (p.1.1 - p.2) p.1.2 * F₀ p.2) :=
        ((mhK d).comp
          (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
            (continuous_snd.comp continuous_fst)).measurable).mul (hF₀_m.comp measurable_snd)
      have hm2 : Measurable (fun p : (Space d × ℝ) × (Space d × ℝ) => hK d (p.1.1 - p.2.1) (p.1.2 - p.2.2) * F p.2) :=
        ((mhK d).comp
          (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).prodMk
            ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd))).measurable).mul
          (hF_m.comp measurable_snd)
      exact hm1.stronglyMeasurable.integral_prod_right'.measurable.add
        hm2.stronglyMeasurable.integral_prod_right'.measurable
    exact measurableSet_eq_fun hm_vF.ennreal_ofReal
      ((mhIE d hF₀_m.ennreal_ofReal).add (mhPE d hF_m.ennreal_ofReal))
  have hprod_ae : ∀ᵐ z ∂(volume.prod (volume.restrict (Ioo 0 T))),
      ENNReal.ofReal (vFree d F₀ F z) =
        hIE d (fun x => ENNReal.ofReal (F₀ x)) z +
        hPE d (fun w => ENNReal.ofReal (F w)) z := by
    have hswap : ∀ᵐ p : ℝ × Space d ∂((volume.restrict (Ioo 0 T)).prod volume),
        p ∈ Prod.swap ⁻¹' {z : Space d × ℝ |
          ENNReal.ofReal (vFree d F₀ F z) =
            hIE d (fun x => ENNReal.ofReal (F₀ x)) z +
            hPE d (fun w => ENNReal.ofReal (F w)) z} := by
      refine (Measure.ae_prod_iff_ae_ae (hS_m.preimage measurable_swap)).mpr ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
      filter_upwards [hslice_ae t ht] with x ⟨hi0, hi1⟩
      change ENNReal.ofReal (vFree d F₀ F (x, t)) =
        hIE d (fun x => ENNReal.ofReal (F₀ x)) (x, t) +
        hPE d (fun w => ENNReal.ofReal (F w)) (x, t)
      unfold vFree hIE hPE
      rw [ENNReal.ofReal_add (integral_nonneg fun y => mul_nonneg (hK_nn _ _ _) (hF₀_nn y))
        (integral_nonneg fun w => mul_nonneg (hK_nn _ _ _) (hF_nn w)),
        ofReal_integral_eq_lintegral_ofReal hi0 (ae_of_all _ fun y => mul_nonneg (hK_nn _ _ _) (hF₀_nn y)),
        ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun w => mul_nonneg (hK_nn _ _ _) (hF_nn w))]
      congr 1
      · refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul (hK_nn _ _ _)]; rfl
      · refine lintegral_congr fun w => ?_
        rw [ENNReal.ofReal_mul (hK_nn _ _ _)]; rfl
    have hmp := Measure.measurePreserving_swap (μ := (volume : Measure (Space d))) (ν := volume.restrict (Ioo 0 T))
    exact hmp.quasiMeasurePreserving.ae hswap
  have hQ_eq : volume.restrict Q = (volume.prod (volume.restrict (Ioo 0 T))).restrict Q := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (Space d))), Measure.prod_restrict,
      ← Measure.volume_eq_prod, Measure.restrict_restrict hQ_m]
    congr 1
    ext ⟨x, t⟩; simp only [mem_inter_iff, mem_prod, mem_univ, true_and, Q,
      OMA.S_mo_418304.cylinder, TopologicalSpace.Opens.coe_mk, mem_Ioo]; tauto
  rw [hQ_eq]
  exact ae_restrict_of_ae hprod_ae
theorem ws_abs {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Space d)} {T : ℝ}
    (hT : 0 < T) (hΩ_fin : volume (Ω : Set (Space d)) < ⊤)
    {u f : Space d × ℝ → ℝ} {u₀ : Space d → ℝ}
    (hsol : IsWeakSolution Ω T u f u₀) :
    let Q : Set (Space d × ℝ) := (OMA.S_mo_418304.cylinder Ω T : Set (Space d × ℝ))
    ∃ (F₀ : Space d → ℝ) (F : Space d × ℝ → ℝ),
      Measurable F₀ ∧ Measurable F ∧
      (∀ y, 0 ≤ F₀ y) ∧ (∀ w, 0 ≤ F w) ∧
      (∀ y, y ∉ (Ω : Set (Space d)) → F₀ y = 0) ∧
      (∀ w, w ∉ Q → F w = 0) ∧
      F₀ =ᵐ[volume.restrict (Ω : Set (Space d))] (fun x => |u₀ x|) ∧
      F =ᵐ[volume.restrict Q] (fun z => |f z|) ∧
      ∀ᵐ z ∂volume.restrict Q,
        ‖u z‖ₑ ≤ hIE d (fun x => ENNReal.ofReal (F₀ x)) z +
          hPE d (fun w => ENNReal.ofReal (F w)) z := by
  intro Q
  have hQ_m : MeasurableSet Q := (OMA.S_mo_418304.cylinder Ω T).isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Space d))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_fin⟩
  obtain ⟨hu₀_lp, hf_int, _, G, hgrad, hweak⟩ := hsol
  have hF₀_raw : Integrable (indicator (Ω : Set (Space d)) (fun x => |u₀ x|)) volume :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).mpr (hu₀_lp.integrable (by norm_num)).abs
  have hF_raw : Integrable (indicator Q (fun z => |f z|)) volume :=
    (integrable_indicator_iff hQ_m).mpr hf_int.abs
  let F₀ : Space d → ℝ := indicator (Ω : Set (Space d)) (fun x => max (hF₀_raw.aestronglyMeasurable.mk _ x) 0)
  let F : Space d × ℝ → ℝ := indicator Q (fun z => max (hF_raw.aestronglyMeasurable.mk _ z) 0)
  have hF₀_m : Measurable F₀ :=
    (hF₀_raw.aestronglyMeasurable.stronglyMeasurable_mk.measurable.sup measurable_const).indicator Ω.isOpen.measurableSet
  have hF_m : Measurable F :=
    (hF_raw.aestronglyMeasurable.stronglyMeasurable_mk.measurable.sup measurable_const).indicator hQ_m
  have hF₀_nn : ∀ y, 0 ≤ F₀ y := fun y => by
    dsimp only [F₀]; by_cases hy : y ∈ (Ω : Set (Space d))
    · rw [indicator_of_mem hy]; exact le_max_right _ _
    · rw [indicator_of_notMem hy]
  have hF_nn : ∀ w, 0 ≤ F w := fun w => by
    dsimp only [F]; by_cases hw : w ∈ Q
    · rw [indicator_of_mem hw]; exact le_max_right _ _
    · rw [indicator_of_notMem hw]
  have hF₀_supp : ∀ y, y ∉ (Ω : Set (Space d)) → F₀ y = 0 := fun y hy => indicator_of_notMem hy _
  have hF_supp : ∀ w, w ∉ Q → F w = 0 := fun w hw => indicator_of_notMem hw _
  have hF₀_ae_vol : indicator (Ω : Set (Space d)) (fun x => |u₀ x|) =ᵐ[volume] F₀ := by
    filter_upwards [hF₀_raw.aestronglyMeasurable.ae_eq_mk] with x hx
    dsimp only [F₀]
    by_cases hmem : x ∈ (Ω : Set (Space d))
    · rw [indicator_of_mem hmem] at hx
      rw [indicator_of_mem hmem, indicator_of_mem hmem, ← hx, max_eq_left (abs_nonneg _)]
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
  have hF_ae_vol : indicator Q (fun z => |f z|) =ᵐ[volume] F := by
    filter_upwards [hF_raw.aestronglyMeasurable.ae_eq_mk] with z hz
    dsimp only [F]
    by_cases hmem : z ∈ Q
    · rw [indicator_of_mem hmem] at hz
      rw [indicator_of_mem hmem, indicator_of_mem hmem, ← hz, max_eq_left (abs_nonneg _)]
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
  have hF₀_int : Integrable F₀ volume := hF₀_raw.congr hF₀_ae_vol
  have hF_int : Integrable F volume := hF_raw.congr hF_ae_vol
  have hF₀_aeΩ : F₀ =ᵐ[volume.restrict (Ω : Set (Space d))] (fun x => |u₀ x|) := by
    filter_upwards [ae_restrict_of_ae hF₀_ae_vol.symm, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hmem
    rwa [indicator_of_mem hmem] at hx
  have hF_aeQ : F =ᵐ[volume.restrict Q] (fun z => |f z|) := by
    filter_upwards [ae_restrict_of_ae hF_ae_vol.symm, ae_restrict_mem hQ_m] with z hz hmem
    rwa [indicator_of_mem hmem] at hz
  have hu_pos : ∀ᵐ z ∂volume.restrict Q, u z ≤ vFree d F₀ F z :=
    ws_levF hd hT hΩ_fin hu₀_lp hf_int hgrad hweak hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int hF_supp
      (by filter_upwards [hF_aeQ] with z hz; rw [hz]; exact le_abs_self _)
      (by filter_upwards [hF₀_aeΩ] with x hx; rw [hx]; exact le_abs_self _)
  have hgrad_neg : HasZeroBoundaryGradient (OMA.S_mo_418304.cylinder Ω T) (-u) (-G) := by
    obtain ⟨hu_lp, hG_lp, happrox⟩ := hgrad
    refine ⟨hu_lp.neg, hG_lp.neg, fun ε hε => ?_⟩
    obtain ⟨φ, hφ⟩ := happrox ε hε
    refine ⟨-φ, ?_⟩
    have h1 : (fun z => (-u) z - (-φ) z) = -(fun z => u z - φ z) := by funext z; simp [sub_eq_add_neg]; ring
    have hdx_neg : dx (-φ : 𝓓(OMA.S_mo_418304.cylinder Ω T, ℝ)) = -dx φ := by
      funext z; unfold dx
      have hfun : (fun x => ((-φ : 𝓓(OMA.S_mo_418304.cylinder Ω T, ℝ)) : Space d × ℝ → ℝ) (x, z.2)) =
          fun x => -φ (x, z.2) := rfl
      rw [hfun]
      have hg := ((φ.contDiff.comp (contDiff_id.prodMk (contDiff_const (c := z.2)))).differentiable (by decide) z.1).hasGradientAt
      have hf := (hasGradientAt_iff_hasFDerivAt.mp hg).neg
      rw [← map_neg] at hf
      exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient
    have h2 : (fun z => (-G) z - dx (-φ) z) = -(fun z => G z - dx φ z) := by
      funext z; rw [hdx_neg]; simp only [Pi.neg_apply]; abel
    rwa [h1, h2, eLpNorm_neg, eLpNorm_neg]
  have hweak_neg : ∀ φ : 𝓓(beforeFinalTime Ω T, ℝ),
      (∫ z in Q, inner ℝ ((-G) z) (dx φ z) - (-u) z * dt φ z) =
        (∫ z in Q, (-f) z * φ z) + ∫ x in (Ω : Set (Space d)), (-u₀) x * φ (x, 0) := fun φ => by
    have h1 := hweak φ
    have hL : (∫ z in Q, inner ℝ ((-G) z) (dx φ z) - (-u) z * dt φ z) =
        -(∫ z in Q, inner ℝ (G z) (dx φ z) - u z * dt φ z) := by
      rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [Pi.neg_apply, inner_neg_left, neg_mul]; ring
    have hR1 : (∫ z in Q, (-f) z * φ z) = -(∫ z in Q, f z * φ z) := by
      rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [Pi.neg_apply, neg_mul]
    have hR2 : (∫ x in (Ω : Set (Space d)), (-u₀) x * φ (x, 0)) =
        -(∫ x in (Ω : Set (Space d)), u₀ x * φ (x, 0)) := by
      rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Pi.neg_apply, neg_mul]
    linarith
  have hu_neg : ∀ᵐ z ∂volume.restrict Q, (-u) z ≤ vFree d F₀ F z :=
    ws_levF hd hT hΩ_fin hu₀_lp.neg hf_int.neg hgrad_neg hweak_neg
      hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int hF_supp
      (by filter_upwards [hF_aeQ] with z hz; rw [hz]; exact neg_le_abs _)
      (by filter_upwards [hF₀_aeΩ] with x hx; rw [hx]; exact neg_le_abs _)
  refine ⟨F₀, F, hF₀_m, hF_m, hF₀_nn, hF_nn, hF₀_supp, hF_supp, hF₀_aeΩ, hF_aeQ, ?_⟩
  filter_upwards [hu_pos, hu_neg, vF_enn hT hF₀_m hF_m hF₀_nn hF_nn hF₀_int hF_int] with z hpos hneg heq
  rw [← heq, Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [show -u z ≤ vFree d F₀ F z from hneg], hpos⟩)
end MO418304
namespace MO418304
open OMA.S_mo_418304 MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal BigOperators Distributions
private lemma eLp_le_en {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {g : α → ℝ≥0∞} {p : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ g x) :
    eLpNorm f p μ ≤ eLpNorm g p μ := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  by_cases hpT : p = ⊤
  · subst hpT
    rw [eLpNorm_exponent_top, eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm,
      eLpNormEssSup_eq_essSup_enorm]
    refine essSup_mono_ae ?_
    filter_upwards [h] with x hx
    simpa [enorm_eq_self] using hx
  · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
    filter_upwards [h] with x hx
    refine ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg
    simpa [enorm_eq_self] using hx
private lemma eLp_enn_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {F : α → ℝ} {p : ℝ≥0∞}
    (h : F =ᵐ[μ] fun x => |f x|) :
    eLpNorm (fun x => ENNReal.ofReal (F x)) p μ = eLpNorm f p μ := by
  have he : ∀ᵐ x ∂μ, ‖ENNReal.ofReal (F x)‖ₑ = ‖f x‖ₑ := by
    filter_upwards [h] with x hx
    rw [enorm_eq_self, hx, Real.enorm_eq_ofReal_abs]
  by_cases hp0 : p = 0
  · subst hp0; simp
  by_cases hpT : p = ⊤
  · subst hpT
    rw [eLpNorm_exponent_top, eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm,
      eLpNormEssSup_eq_essSup_enorm]
    exact essSup_congr_ae he
  · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [he] with x hx
    rw [hx]
end MO418304
theorem OMA.solution : type_of% @OMA.S_mo_418304.main := by
  intro d hd Ω _hΩ_conn hΩ_bdd T hT p q r hadm
  have hΩ_fin : MeasureTheory.volume (Ω : Set (OMA.S_mo_418304.Space d)) < ⊤ :=
    hΩ_bdd.measure_lt_top
  obtain ⟨C₀, hC₀_pos, hbd₀⟩ := MO418304.eLp_hIE hd hΩ_fin hT hadm
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ := MO418304.eLp_hPE hd hΩ_fin hT hadm
  refine ⟨max C₁ C₀, lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun u f u₀ hsol _ _ => ?_⟩
  obtain ⟨F₀, F, hF₀_m, hF_m, _hF₀_nn, _hF_nn, hF₀_supp, hF_supp, hF₀_ae, hF_ae, hdom⟩ :=
    MO418304.ws_abs hd hT hΩ_fin hsol
  let g₀ : OMA.S_mo_418304.Space d → ENNReal := fun x => ENNReal.ofReal (F₀ x)
  let g : OMA.S_mo_418304.Space d × ℝ → ENNReal := fun w => ENNReal.ofReal (F w)
  have hg₀_m : Measurable g₀ := hF₀_m.ennreal_ofReal
  have hg_m : Measurable g := hF_m.ennreal_ofReal
  have hg₀_supp : ∀ y, y ∉ (Ω : Set (OMA.S_mo_418304.Space d)) → g₀ y = 0 := fun y hy => by
    dsimp only [g₀]; rw [hF₀_supp y hy, ENNReal.ofReal_zero]
  have hg_supp : ∀ w, w ∉ (OMA.S_mo_418304.cylinder Ω T : Set (OMA.S_mo_418304.Space d × ℝ)) → g w = 0 :=
    fun w hw => by dsimp only [g]; rw [hF_supp w hw, ENNReal.ofReal_zero]
  let Q : Set (OMA.S_mo_418304.Space d × ℝ) := (OMA.S_mo_418304.cylinder Ω T : Set (OMA.S_mo_418304.Space d × ℝ))
  let μQ := MeasureTheory.volume.restrict Q
  let μΩ := MeasureTheory.volume.restrict (Ω : Set (OMA.S_mo_418304.Space d))
  have h1 : MeasureTheory.eLpNorm u p μQ ≤
      MeasureTheory.eLpNorm (MO418304.hIE d g₀ + MO418304.hPE d g) p μQ :=
    MO418304.eLp_le_en hdom
  have h2 : MeasureTheory.eLpNorm (MO418304.hIE d g₀ + MO418304.hPE d g) p μQ ≤
      MeasureTheory.eLpNorm (MO418304.hIE d g₀) p μQ +
      MeasureTheory.eLpNorm (MO418304.hPE d g) p μQ :=
    MeasureTheory.eLpNorm_add_le
      (MO418304.mhIE d hg₀_m).aestronglyMeasurable
      (MO418304.mhPE d hg_m).aestronglyMeasurable hadm.1
  have h3 := hbd₀ hg₀_m hg₀_supp
  have h4 := hbd₁ hg_m hg_supp
  have h5 : MeasureTheory.eLpNorm g₀ r μΩ = MeasureTheory.eLpNorm u₀ r μΩ :=
    MO418304.eLp_enn_abs hF₀_ae
  have h6 : MeasureTheory.eLpNorm g q μQ = MeasureTheory.eLpNorm f q μQ :=
    MO418304.eLp_enn_abs hF_ae
  have hC₀_le : (C₀ : ENNReal) ≤ ((max C₁ C₀ : NNReal) : ENNReal) :=
    ENNReal.coe_le_coe.mpr (le_max_right _ _)
  have hC₁_le : (C₁ : ENNReal) ≤ ((max C₁ C₀ : NNReal) : ENNReal) :=
    ENNReal.coe_le_coe.mpr (le_max_left _ _)
  calc MeasureTheory.eLpNorm u p μQ
      ≤ MeasureTheory.eLpNorm (MO418304.hIE d g₀) p μQ +
          MeasureTheory.eLpNorm (MO418304.hPE d g) p μQ := h1.trans h2
    _ ≤ (C₀ : ENNReal) * MeasureTheory.eLpNorm g₀ r μΩ +
          (C₁ : ENNReal) * MeasureTheory.eLpNorm g q μQ := add_le_add h3 h4
    _ = (C₁ : ENNReal) * MeasureTheory.eLpNorm f q μQ +
          (C₀ : ENNReal) * MeasureTheory.eLpNorm u₀ r μΩ := by rw [h5, h6, add_comm]
    _ ≤ ((max C₁ C₀ : NNReal) : ENNReal) * MeasureTheory.eLpNorm f q μQ +
          ((max C₁ C₀ : NNReal) : ENNReal) * MeasureTheory.eLpNorm u₀ r μΩ :=
        add_le_add (mul_le_mul_of_nonneg_right hC₁_le zero_le)
          (mul_le_mul_of_nonneg_right hC₀_le zero_le)
    _ = ((max C₁ C₀ : NNReal) : ENNReal) *
          (MeasureTheory.eLpNorm f q μQ + MeasureTheory.eLpNorm u₀ r μΩ) := (mul_add _ _ _).symm
