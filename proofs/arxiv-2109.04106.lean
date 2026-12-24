import OMAStatements.S_arxiv_2109_04106
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open OMA.S_arxiv_2109_04106

private lemma measurable_finset_inf'_real {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a => s.inf' hs (fun i => f i a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hit ht ih =>
    have heq : (fun a => (Finset.cons i t hit).inf' (Finset.cons_nonempty hit) (fun j => f j a)) =
        (fun a => min (f i a) (t.inf' ht (fun j => f j a))) := by
      ext a; exact Finset.inf'_cons ht _
    rw [heq]
    exact (hf i (Finset.mem_cons_self i t)).min
      (ih (fun j hj => hf j (Finset.mem_cons_of_mem hj)))

private lemma ae_pos_pi_Ioi :
    ∀ p : ℕ, ∀ᵐ v ∂(Measure.pi fun _ : Fin p => (MeasureTheory.volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
      ∀ j : Fin p, 0 < v j
  | 0 => Eventually.of_forall fun _ j => j.elim0
  | p + 1 => by
    let lamP : Measure ℝ := (MeasureTheory.volume : Measure ℝ).restrict (Ioi (0 : ℝ))
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) => lamP) 0
    have h0 : ∀ᵐ v ∂(Measure.pi fun _ : Fin (p + 1) => lamP), 0 < v 0 :=
      (Measure.quasiMeasurePreserving_fst.comp hmp.quasiMeasurePreserving).ae
        (ae_restrict_mem measurableSet_Ioi)
    have hrest : ∀ᵐ v ∂(Measure.pi fun _ : Fin (p + 1) => lamP), ∀ j : Fin p, 0 < v j.succ :=
      (Measure.quasiMeasurePreserving_snd.comp hmp.quasiMeasurePreserving).ae
        (ae_pos_pi_Ioi p)
    filter_upwards [h0, hrest] with v hv0 hvr j
    cases j using Fin.cases with
    | zero => exact hv0
    | succ k => exact hvr k

private lemma lintegral_pi_prod_fin_fun {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] :
    ∀ (p : ℕ) (f : Fin p → α → ℝ≥0∞), (∀ j, Measurable (f j)) →
      (∫⁻ x : Fin p → α, ∏ j : Fin p, f j (x j) ∂(Measure.pi fun _ : Fin p => ν)) =
        ∏ j : Fin p, ∫⁻ a : α, f j a ∂ν
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const,
      Measure.pi_univ, one_mul]
  | p + 1, f, hf => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) => ν) 0
    have h1 := hmp.lintegral_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => α) 0).measurableEmbedding
      (fun q : α × (Fin p → α) => f 0 q.1 * ∏ j : Fin p, f j.succ (q.2 j))
    have hcong : ∀ x : Fin (p + 1) → α,
        (∏ j : Fin (p + 1), f j (x j)) =
          f 0 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => α) 0 x).1) *
            ∏ j : Fin p, f j.succ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => α) 0 x).2 j) := by
      intro x
      rw [Fin.prod_univ_succ]
      rfl
    have hrest_meas : Measurable (fun y : Fin p → α => ∏ j : Fin p, f j.succ (y j)) :=
      Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    calc
      (∫⁻ x : Fin (p + 1) → α, ∏ j : Fin (p + 1), f j (x j) ∂(Measure.pi fun _ : Fin (p + 1) => ν))
          = ∫⁻ x : Fin (p + 1) → α,
              f 0 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => α) 0 x).1) *
                ∏ j : Fin p, f j.succ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => α) 0 x).2 j)
              ∂(Measure.pi fun _ : Fin (p + 1) => ν) := lintegral_congr hcong
      _ = ∫⁻ q : α × (Fin p → α), f 0 q.1 * ∏ j : Fin p, f j.succ (q.2 j)
            ∂(ν.prod (Measure.pi fun _ : Fin p => ν)) := h1
      _ = (∫⁻ a : α, f 0 a ∂ν) *
            ∫⁻ y : Fin p → α, ∏ j : Fin p, f j.succ (y j) ∂(Measure.pi fun _ : Fin p => ν) := by
          rw [lintegral_prod (f := fun q : α × (Fin p → α) => f 0 q.1 * ∏ j : Fin p, f j.succ (q.2 j))]
          · simp_rw [lintegral_const_mul _ hrest_meas]
            rw [lintegral_mul_const _ (hf 0)]
          · exact (((hf 0).comp measurable_fst).mul (hrest_meas.comp measurable_snd)).aemeasurable
      _ = ∏ j : Fin (p + 1), ∫⁻ a : α, f j a ∂ν := by
          rw [lintegral_pi_prod_fin_fun ν p (fun j => f j.succ) (fun j => hf j.succ),
            Fin.prod_univ_succ]

private lemma lintegral_pi_prod_fin {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] (p : ℕ) (f : α → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Fin p → α, ∏ j : Fin p, f (x j) ∂(Measure.pi fun _ : Fin p => ν)) =
      (∫⁻ a : α, f a ∂ν) ^ p := by
  rw [lintegral_pi_prod_fin_fun ν p (fun _ => f) (fun _ => hf), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private lemma integrableOn_exp_neg_mul_rpow_Ioi {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    IntegrableOn (fun v : ℝ => Real.exp (-b * v ^ p)) (Ioi 0) MeasureTheory.volume := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := p) (s := 0) (b := b) (by norm_num) hp hb
  exact h.congr_fun (fun v _ => by simp) measurableSet_Ioi

private lemma integral_exp_neg_mul_rpow_Ioi {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    ∫ v in Ioi (0 : ℝ), Real.exp (-b * v ^ p) = b ^ (-1 / p) * Real.Gamma (1 + 1 / p) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := p) (q := 0) (b := b) hp (by norm_num) hb
  have hcong : ∫ v in Ioi (0 : ℝ), Real.exp (-b * v ^ p) =
      ∫ v in Ioi (0 : ℝ), v ^ (0 : ℝ) * Real.exp (-b * v ^ p) :=
    setIntegral_congr_fun measurableSet_Ioi fun v _ => by simp
  rw [hcong, h, zero_add, add_comm (1 : ℝ) (1 / p),
    Real.Gamma_add_one (by positivity : (1 / p : ℝ) ≠ 0)]
  ring

private lemma closedBall_vol_asymp {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (d : ℕ) (ω₀ : ℝ) (μ : Measure M) [IsFiniteMeasure μ]
    (hω₀ : 0 < ω₀)
    (hvol : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x : M, ∀ r : ℝ,
      0 < r → r < r₀ → |(μ (Metric.ball x r)).toReal / (ω₀ * r ^ d) - 1| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x : M, ∀ r : ℝ,
      0 < r → r < r₀ → |(μ (Metric.closedBall x r)).toReal / (ω₀ * r ^ d) - 1| < ε := by
  intro ε hε
  have hε4 : 0 < min (ε / 4) (1 / 2) := by positivity
  obtain ⟨r₁, hr₁, hball⟩ := hvol (min (ε / 4) (1 / 2)) hε4
  have ht_exists : ∃ t : ℝ, 1 < t ∧ t ^ d < 1 + ε / 4 := by
    have hcont : Tendsto (fun t : ℝ => t ^ d) (𝓝 1) (𝓝 ((1 : ℝ) ^ d)) :=
      (continuous_pow d).tendsto 1
    rw [one_pow] at hcont
    have hev : ∀ᶠ t in 𝓝 (1 : ℝ), t ^ d < 1 + ε / 4 :=
      hcont.eventually (gt_mem_nhds (by linarith))
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ'⟩ := hev
    refine ⟨1 + δ / 2, by linarith, hδ' ?_⟩
    rw [Real.dist_eq]
    have : |1 + δ / 2 - 1| = δ / 2 := by rw [add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  obtain ⟨t, ht1, htd⟩ := ht_exists
  refine ⟨r₁ / t, by positivity, fun x r hr hrlt => ?_⟩
  have hr_r1 : r < r₁ := lt_trans hrlt (div_lt_self hr₁ ht1)
  have htr_r1 : t * r < r₁ := by
    calc t * r < t * (r₁ / t) := mul_lt_mul_of_pos_left hrlt (by linarith)
      _ = r₁ := mul_div_cancel₀ r₁ (by linarith)
  have hb1 := hball x r hr hr_r1
  have hb2 := hball x (t * r) (by positivity) htr_r1
  have hpos_r : 0 < ω₀ * r ^ d := by positivity
  have hpos_tr : 0 < ω₀ * (t * r) ^ d := by positivity
  have hlb_ball : (1 - min (ε / 4) (1 / 2)) * (ω₀ * r ^ d) ≤ (μ (Metric.ball x r)).toReal := by
    have := (abs_lt.mp hb1).1
    exact le_of_lt ((lt_div_iff₀ hpos_r).mp (by linarith))
  have hub_ball : (μ (Metric.ball x (t * r))).toReal ≤
      (1 + min (ε / 4) (1 / 2)) * (ω₀ * (t * r) ^ d) := by
    have := (abs_lt.mp hb2).2
    exact le_of_lt ((div_lt_iff₀ hpos_tr).mp (by linarith))
  have hmono1 : (μ (Metric.ball x r)).toReal ≤ (μ (Metric.closedBall x r)).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Metric.ball_subset_closedBall)
  have hmono2 : (μ (Metric.closedBall x r)).toReal ≤ (μ (Metric.ball x (t * r))).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono (Metric.closedBall_subset_ball (by nlinarith)))
  have hlb : 1 - ε < (μ (Metric.closedBall x r)).toReal / (ω₀ * r ^ d) := by
    have hm1 : min (ε / 4) (1 / 2) ≤ ε / 4 := min_le_left _ _
    have h2 : 1 - min (ε / 4) (1 / 2) ≤ (μ (Metric.closedBall x r)).toReal / (ω₀ * r ^ d) :=
      (le_div_iff₀ hpos_r).mpr (le_trans hlb_ball hmono1)
    linarith
  have hub : (μ (Metric.closedBall x r)).toReal / (ω₀ * r ^ d) < 1 + ε := by
    have hmul : (μ (Metric.closedBall x r)).toReal ≤
        (1 + min (ε / 4) (1 / 2)) * t ^ d * (ω₀ * r ^ d) := by
      calc (μ (Metric.closedBall x r)).toReal
          ≤ (μ (Metric.ball x (t * r))).toReal := hmono2
        _ ≤ (1 + min (ε / 4) (1 / 2)) * (ω₀ * (t * r) ^ d) := hub_ball
        _ = (1 + min (ε / 4) (1 / 2)) * t ^ d * (ω₀ * r ^ d) := by rw [mul_pow]; ring
    have hdiv : (μ (Metric.closedBall x r)).toReal / (ω₀ * r ^ d) ≤
        (1 + min (ε / 4) (1 / 2)) * t ^ d :=
      (div_le_iff₀ hpos_r).mpr hmul
    have hm1 : min (ε / 4) (1 / 2) ≤ ε / 4 := min_le_left _ _
    have hm2 : min (ε / 4) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hprod : (1 + min (ε / 4) (1 / 2)) * t ^ d < 1 + ε := by
      nlinarith [pow_pos (show 0 < t by linarith) d]
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma ahlfors_lower {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (d : ℕ) (ω₀ : ℝ) (μ : Measure M) [IsFiniteMeasure μ]
    (hω₀ : 0 < ω₀)
    (hcvol : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x : M, ∀ r : ℝ,
      0 < r → r < r₀ → |(μ (Metric.closedBall x r)).toReal / (ω₀ * r ^ d) - 1| < ε) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : M, ∀ r : ℝ,
      0 < r → r < Metric.diam (Set.univ : Set M) →
        c₁ * r ^ d ≤ (μ (Metric.closedBall x r)).toReal := by
  obtain ⟨r₀, hr₀, hball⟩ := hcvol (1 / 2) (by norm_num)
  let D : ℝ := max (Metric.diam (Set.univ : Set M)) 1
  have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let c₁ : ℝ := min ((1 / 2) * ω₀) ((1 / 2) * ω₀ * (r₀ / 2) ^ d / D ^ d)
  have hc₁_pos : 0 < c₁ := by apply lt_min <;> positivity
  refine ⟨c₁, hc₁_pos, fun x r hr hrD => ?_⟩
  by_cases hlt : r < r₀
  · have hb := (abs_lt.mp (hball x r hr hlt)).1
    have hpos : 0 < ω₀ * r ^ d := by positivity
    have h1 : (1 / 2) * (ω₀ * r ^ d) ≤ (μ (Metric.closedBall x r)).toReal :=
      le_of_lt ((lt_div_iff₀ hpos).mp (by linarith))
    have hc1_le : c₁ ≤ (1 / 2) * ω₀ := min_le_left _ _
    nlinarith [pow_pos hr d]
  · push Not at hlt
    have hr2_lt : r₀ / 2 < r₀ := by linarith
    have hr2_pos : 0 < r₀ / 2 := by linarith
    have hb := (abs_lt.mp (hball x (r₀ / 2) hr2_pos hr2_lt)).1
    have hpos : 0 < ω₀ * (r₀ / 2) ^ d := by positivity
    have h1 : (1 / 2) * (ω₀ * (r₀ / 2) ^ d) ≤ (μ (Metric.closedBall x (r₀ / 2))).toReal :=
      le_of_lt ((lt_div_iff₀ hpos).mp (by linarith))
    have hmono : (μ (Metric.closedBall x (r₀ / 2))).toReal ≤ (μ (Metric.closedBall x r)).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono (Metric.closedBall_subset_closedBall (by linarith)))
    have hr_le_D : r ≤ D := le_trans (le_of_lt hrD) (le_max_left _ _)
    have hrd_le_Dd : r ^ d ≤ D ^ d := pow_le_pow_left₀ (le_of_lt hr) hr_le_D d
    have hc1_le : c₁ ≤ (1 / 2) * ω₀ * (r₀ / 2) ^ d / D ^ d := min_le_right _ _
    calc c₁ * r ^ d
        ≤ ((1 / 2) * ω₀ * (r₀ / 2) ^ d / D ^ d) * r ^ d :=
          mul_le_mul_of_nonneg_right hc1_le (pow_nonneg (le_of_lt hr) d)
      _ ≤ ((1 / 2) * ω₀ * (r₀ / 2) ^ d / D ^ d) * D ^ d :=
          mul_le_mul_of_nonneg_left hrd_le_Dd (by positivity)
      _ = (1 / 2) * (ω₀ * (r₀ / 2) ^ d) := by rw [div_mul_cancel₀ _ (by positivity)]; ring
      _ ≤ (μ (Metric.closedBall x r)).toReal := le_trans h1 hmono

private lemma isUnifLocDoubling_of_vol {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (d : ℕ) (ω₀ : ℝ) (μ : Measure M) [IsFiniteMeasure μ]
    (hω₀ : 0 < ω₀)
    (hcvol : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x : M, ∀ r : ℝ,
      0 < r → r < r₀ → |(μ (Metric.closedBall x r)).toReal / (ω₀ * r ^ d) - 1| < ε) :
    IsUnifLocDoublingMeasure μ := by
  obtain ⟨r₀, hr₀, hball⟩ := hcvol (1 / 2) (by norm_num)
  refine ⟨⟨Real.toNNReal (3 * (2 : ℝ) ^ d), ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r₀ / 2)] with r ⟨hr, hrr0⟩ x
  have h2r_lt : 2 * r < r₀ := by linarith
  have h2r_pos : 0 < 2 * r := by linarith
  have hb1 := (abs_lt.mp (hball x r hr (by linarith))).1
  have hb2 := (abs_lt.mp (hball x (2 * r) h2r_pos h2r_lt)).2
  have hpos1 : 0 < ω₀ * r ^ d := by positivity
  have hpos2 : 0 < ω₀ * (2 * r) ^ d := by positivity
  have hlb : (1 / 2) * (ω₀ * r ^ d) ≤ (μ (Metric.closedBall x r)).toReal :=
    le_of_lt ((lt_div_iff₀ hpos1).mp (by linarith))
  have hub : (μ (Metric.closedBall x (2 * r))).toReal ≤ (3 / 2) * (ω₀ * (2 * r) ^ d) :=
    le_of_lt ((div_lt_iff₀ hpos2).mp (by linarith))
  have hreal : (μ (Metric.closedBall x (2 * r))).toReal ≤
      (3 * (2 : ℝ) ^ d) * (μ (Metric.closedBall x r)).toReal := by
    have : (3 / 2) * (ω₀ * (2 * r) ^ d) = (3 * (2 : ℝ) ^ d) * ((1 / 2) * (ω₀ * r ^ d)) := by
      rw [mul_pow]; ring
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) d]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Metric.closedBall x (2 * r))),
    ← ENNReal.ofReal_toReal (measure_ne_top μ (Metric.closedBall x r)),
    ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma no_atoms_of_vol {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (d : ℕ) (ω₀ : ℝ) (μ : Measure M) [IsFiniteMeasure μ]
    (hd : 0 < d) (hω₀ : 0 < ω₀)
    (hcvol : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x : M, ∀ r : ℝ,
      0 < r → r < r₀ → |(μ (Metric.closedBall x r)).toReal / (ω₀ * r ^ d) - 1| < ε) :
    ∀ x : M, μ {x} = 0 := by
  intro x
  obtain ⟨r₀, hr₀, hball⟩ := hcvol (1 / 2) (by norm_num)
  have hle : ∀ ε : ℝ, 0 < ε → (μ {x}).toReal ≤ ε := by
    intro ε hε
    have ht : Tendsto (fun r : ℝ => (3 / 2) * ω₀ * r ^ d) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => (3 / 2) * ω₀ * r ^ d) (𝓝 0)
          (𝓝 ((3 / 2) * ω₀ * (0 : ℝ) ^ d)) :=
        (continuous_const.mul (continuous_pow d)).tendsto 0
      rw [zero_pow (by omega), mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (3 / 2) * ω₀ * r ^ d < ε :=
      ht.eventually (gt_mem_nhds hε)
    have hboth : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) r₀ ∧ (3 / 2) * ω₀ * r ^ d < ε :=
      Filter.Eventually.and (Ioo_mem_nhdsGT hr₀) hev
    obtain ⟨r, ⟨hrpos, hrr0⟩, hrε⟩ := hboth.exists
    have hb := (abs_lt.mp (hball x r hrpos hrr0)).2
    have hpos : 0 < ω₀ * r ^ d := by positivity
    have hlt32 : (μ (Metric.closedBall x r)).toReal / (ω₀ * r ^ d) < 3 / 2 := by linarith
    have hub : (μ (Metric.closedBall x r)).toReal ≤ (3 / 2) * ω₀ * r ^ d := by
      have hmul := le_of_lt ((div_lt_iff₀ hpos).mp hlt32)
      linarith
    have hmono : (μ {x}).toReal ≤ (μ (Metric.closedBall x r)).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (le_of_lt hrpos))))
    linarith
  have h0 : (μ {x}).toReal = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hle ε hε) ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff (μ {x})).mp h0 |>.resolve_right (measure_ne_top μ _)

private lemma ae_distinct_pi {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (hnoatom : ∀ x : M, μ {x} = 0) :
    ∀ p : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin p => μ), Pairwise (fun i j : Fin p => x i ≠ x j)
  | 0 => Eventually.of_forall fun _ i => i.elim0
  | p + 1 => by
    have hih := ae_distinct_pi μ hnoatom p
    have hcoord0 : ∀ k : Fin p,
        (Measure.pi fun _ : Fin (p + 1) => μ) {x : Fin (p + 1) → M | x 0 = x k.succ} = 0 := by
      intro k
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) => μ) 0
      have hmeas : MeasurableSet {q : M × (Fin p → M) | q.1 = q.2 k} :=
        measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
      have heq : {x : Fin (p + 1) → M | x 0 = x k.succ} =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => M) 0) ⁻¹'
            {q : M × (Fin p → M) | q.1 = q.2 k} := rfl
      rw [heq, hmp.measure_preimage hmeas.nullMeasurableSet, Measure.prod_apply_symm hmeas]
      calc (∫⁻ y : Fin p → M, μ ((fun a : M => (a, y)) ⁻¹' {q : M × (Fin p → M) | q.1 = q.2 k})
              ∂(Measure.pi fun _ : Fin p => μ))
          = ∫⁻ _ : Fin p → M, (0 : ℝ≥0∞) ∂(Measure.pi fun _ : Fin p => μ) := by
              refine lintegral_congr fun y => ?_
              have hpre : (fun a : M => (a, y)) ⁻¹' {q : M × (Fin p → M) | q.1 = q.2 k} = {y k} := by
                ext a; simp
              rw [hpre, hnoatom]
        _ = 0 := lintegral_zero
    have hrest : ∀ᵐ x ∂(Measure.pi fun _ : Fin (p + 1) => μ),
        Pairwise (fun i j : Fin p => x i.succ ≠ x j.succ) := by
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) => μ) 0
      exact (Measure.quasiMeasurePreserving_snd.comp hmp.quasiMeasurePreserving).ae hih
    have hzero_all : ∀ᵐ x ∂(Measure.pi fun _ : Fin (p + 1) => μ), ∀ k : Fin p, x 0 ≠ x k.succ := by
      rw [ae_all_iff]
      intro k
      rw [ae_iff]
      simpa using hcoord0 k
    filter_upwards [hrest, hzero_all] with x hrx h0x i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ k => exact h0x k
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact (h0x i').symm
      | succ j' => exact hrx (fun h => hij (congrArg Fin.succ h))

private lemma measurable_prod_ind_lt {α : Type*} [MeasurableSpace α] (m : ℕ)
    (g : Fin m → α → ℝ) (h : Fin m → α → ℝ)
    (hg : ∀ j, Measurable (g j)) (hh : ∀ j, Measurable (h j)) :
    Measurable (fun a : α => ∏ j : Fin m, (Iio (h j a)).indicator (1 : ℝ → ℝ≥0∞) (g j a)) := by
  refine Finset.measurable_prod _ fun j _ => ?_
  have hs : MeasurableSet {a : α | g j a < h j a} := measurableSet_lt (hg j) (hh j)
  have heq : (fun a : α => (Iio (h j a)).indicator (1 : ℝ → ℝ≥0∞) (g j a)) =
      {a : α | g j a < h j a}.indicator (fun _ => (1 : ℝ≥0∞)) := by
    ext a; by_cases hlt : g j a < h j a <;> simp [hlt]
  rw [heq]
  exact measurable_const.indicator hs

set_option maxHeartbeats 1600000 in
private lemma moment_limit {M Ω : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace Ω]
    (d : ℕ) (ω₀ γ c c₁ : ℝ) (μ : Measure M) (hν : M → ℝ) (P : Measure Ω) (X : ℕ → Ω → M)
    (hd : 0 < d) (hω₀ : 0 < ω₀) (hγ : 0 < γ) (hc : 0 < c) (hc₁_pos : 0 < c₁)
    [IsFiniteMeasure μ] [IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (hν x)))]
    [IsProbabilityMeasure P] [IsUnifLocDoublingMeasure μ]
    (hcvol : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x : M, ∀ r : ℝ,
      0 < r → r < r₀ → |(μ (Metric.closedBall x r)).toReal / (ω₀ * r ^ d) - 1| < ε)
    (hnoatom : ∀ x : M, μ {x} = 0)
    (hν_ahl : ∀ x : M, ∀ r : ℝ, 0 < r → r < Metric.diam (Set.univ : Set M) →
      (c * c₁) * r ^ d ≤ ((μ.withDensity (fun y => ENNReal.ofReal (hν y))) (Metric.closedBall x r)).toReal)
    (hhν_meas : Measurable hν) (hhν_lb : ∀ x : M, c ≤ hν x) (hhν_int : Integrable hν μ)
    (hX_meas : ∀ i : ℕ, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ, Measure.map (X i) P = μ.withDensity (fun x => ENNReal.ofReal (hν x)))
    (m : ℕ) (hm_pos : 0 < m) :
    let z : ℝ := ω₀ ^ (-γ / (d : ℝ)) * Real.Gamma (1 + γ / (d : ℝ)) *
      ∫ x, (hν x) ^ (-γ / (d : ℝ)) ∂μ
    Tendsto (fun n => ∫ ω, (distortion γ d μ X n ω) ^ m ∂P) atTop (𝓝 (z ^ m)) := by
  intro z
  let ν : Measure M := μ.withDensity (fun x => ENNReal.ofReal (hν x))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hν_le_one : ∀ s : Set M, (ν s).toReal ≤ 1 := fun s => by
    have h1 : ν s ≤ 1 := (measure_mono (Set.subset_univ s)).trans_eq measure_univ
    exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one
  have hdist_meas : ∀ n : ℕ, Measurable (fun q : M × Ω => distToFin n X q.1 q.2) := by
    intro n
    unfold distToFin
    split_ifs with hn
    · exact measurable_finset_inf'_real (Finset.univ : Finset (Fin n))
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i (q : M × Ω) => dist q.1 (X i q.2))
        (fun i _ => continuous_dist.measurable.comp
          (measurable_fst.prodMk ((hX_meas i).comp measurable_snd)))
    · exact measurable_const
  have hdist_nn : ∀ n x ω, 0 ≤ distToFin n X x ω := by
    intro n x ω; unfold distToFin; split_ifs
    · exact Finset.le_inf' _ _ fun _ _ => dist_nonneg
    · exact le_rfl
  have hdist_le_diam : ∀ n x ω, distToFin n X x ω ≤ Metric.diam (Set.univ : Set M) := by
    intro n x ω; unfold distToFin; split_ifs with hn
    · exact Finset.inf'_le_of_le _ (Finset.mem_univ ⟨0, hn⟩)
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ _))
    · exact Metric.diam_nonneg
  have hZ_meas : ∀ n : ℕ, Measurable (distortion γ d μ X n) := fun n =>
    measurable_const.mul (((hdist_meas n).pow_const γ).stronglyMeasurable.integral_prod_left.measurable)
  have hZ_nn : ∀ n ω, 0 ≤ distortion γ d μ X n ω := fun n ω =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (integral_nonneg fun x => Real.rpow_nonneg (hdist_nn n x ω) γ)
  have hZ_bdd : ∀ n ω, distortion γ d μ X n ω ≤
      (n : ℝ) ^ (γ / (d : ℝ)) * (Metric.diam (Set.univ : Set M)) ^ γ * (μ Set.univ).toReal := by
    intro n ω
    unfold distortion
    have hint : ∫ x, (distToFin n X x ω) ^ γ ∂μ ≤ ∫ _, (Metric.diam (Set.univ : Set M)) ^ γ ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun x => Real.rpow_nonneg (hdist_nn n x ω) γ)
        (integrable_const _) (Eventually.of_forall fun x =>
          Real.rpow_le_rpow (hdist_nn n x ω) (hdist_le_diam n x ω) (le_of_lt hγ))
    rw [integral_const, smul_eq_mul] at hint
    have := mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg (Nat.cast_nonneg n) (γ / (d : ℝ)))
    simpa [Measure.real, mul_assoc, mul_comm, mul_left_comm] using this
  have hZ_pow_int : ∀ n : ℕ, Integrable (fun ω => (distortion γ d μ X n ω) ^ m) P := fun n =>
    Integrable.of_bound ((hZ_meas n).pow_const m).aestronglyMeasurable
      (((n : ℝ) ^ (γ / (d : ℝ)) * (Metric.diam (Set.univ : Set M)) ^ γ * (μ Set.univ).toReal) ^ m)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (pow_nonneg (hZ_nn n ω) m)]
        exact pow_le_pow_left₀ (hZ_nn n ω) (hZ_bdd n ω) m)
  let lamP : Measure ℝ := (MeasureTheory.volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let μm : Measure (Fin m → M) := Measure.pi fun _ : Fin m => μ
  let lamM : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => lamP
  let rad : ℕ → ℝ → ℝ := fun n v => v ^ (1 / γ) * (n : ℝ) ^ (-(1 / (d : ℝ)))
  let In : ℕ → (Fin m → M) → (Fin m → ℝ) → ℝ := fun n x v =>
    (1 - (ν (⋃ j : Fin m, Metric.closedBall (x j) (rad n (v j)))).toReal) ^ n
  let c₂' : ℝ := c * c₁ / (2 : ℝ) ^ d
  have hc₂'_pos : 0 < c₂' := by positivity
  let c₃ : ℝ := min (ω₀ * c) (c₂' / (m : ℝ))
  have hc₃_pos : 0 < c₃ := lt_min (mul_pos hω₀ hc) (div_pos hc₂'_pos hm_rpos)
  let G : (Fin m → M) × (Fin m → ℝ) → ℝ := fun q =>
    Real.exp (-c₃ * ∑ j : Fin m, (q.2 j) ^ ((d : ℝ) / γ))
  have hG_meas : Measurable G :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        ((measurable_pi_apply j).comp measurable_snd).pow_const ((d : ℝ) / γ)))
  have hG_int : Integrable G (μm.prod lamM) := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    change ∫⁻ q, ‖G q‖ₑ ∂(μm.prod lamM) < ∞
    have h1 : ∀ q : (Fin m → M) × (Fin m → ℝ), ‖G q‖ₑ = ∏ j : Fin m,
        ENNReal.ofReal (Real.exp (-c₃ * (q.2 j) ^ ((d : ℝ) / γ))) := by
      intro q
      dsimp only [G]
      rw [Real.enorm_eq_ofReal (Real.exp_pos _).le, Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le)]
    simp_rw [h1]
    have hprod_meas : Measurable (fun q : (Fin m → M) × (Fin m → ℝ) =>
        ∏ j : Fin m, ENNReal.ofReal (Real.exp (-c₃ * (q.2 j) ^ ((d : ℝ) / γ)))) :=
      Finset.measurable_prod _ fun j _ =>
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (((measurable_pi_apply j).comp measurable_snd).pow_const _)))
    rw [lintegral_prod (f := fun q : (Fin m → M) × (Fin m → ℝ) =>
        ∏ j : Fin m, ENNReal.ofReal (Real.exp (-c₃ * (q.2 j) ^ ((d : ℝ) / γ)))) hprod_meas.aemeasurable]
    have hfac : ∀ _ : Fin m → M,
        (∫⁻ v, ∏ j : Fin m, ENNReal.ofReal (Real.exp (-c₃ * (v j) ^ ((d : ℝ) / γ))) ∂lamM) =
          (∫⁻ u, ENNReal.ofReal (Real.exp (-c₃ * u ^ ((d : ℝ) / γ))) ∂lamP) ^ m := fun _ =>
      lintegral_pi_prod_fin lamP m _ (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const _))))
    rw [lintegral_congr hfac, lintegral_const]
    have hfin1 : (∫⁻ u, ENNReal.ofReal (Real.exp (-c₃ * u ^ ((d : ℝ) / γ))) ∂lamP) < ∞ := by
      have hi := (integrableOn_exp_neg_mul_rpow_Ioi (p := (d : ℝ) / γ) (b := c₃)
        (by positivity) hc₃_pos).2
      change ∫⁻ u, ‖Real.exp (-c₃ * u ^ ((d : ℝ) / γ))‖ₑ ∂lamP < ∞ at hi
      have heq_u : (∫⁻ u, ENNReal.ofReal (Real.exp (-c₃ * u ^ ((d : ℝ) / γ))) ∂lamP) =
          ∫⁻ u, ‖Real.exp (-c₃ * u ^ ((d : ℝ) / γ))‖ₑ ∂lamP :=
        lintegral_congr fun u => (Real.enorm_eq_ofReal (Real.exp_pos _).le).symm
      rw [heq_u]
      exact hi
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hfin1) (measure_lt_top μm _)
  have hIn_meas : ∀ n : ℕ, Measurable (fun q : (Fin m → M) × (Fin m → ℝ) => In n q.1 q.2) := by
    intro n
    have hset_meas : MeasurableSet {t : ((Fin m → M) × (Fin m → ℝ)) × M |
        t.2 ∈ ⋃ j : Fin m, Metric.closedBall (t.1.1 j) (rad n (t.1.2 j))} := by
      have heqs : {t : ((Fin m → M) × (Fin m → ℝ)) × M |
          t.2 ∈ ⋃ j : Fin m, Metric.closedBall (t.1.1 j) (rad n (t.1.2 j))} =
          ⋃ j : Fin m, {t : ((Fin m → M) × (Fin m → ℝ)) × M |
            dist t.2 (t.1.1 j) ≤ rad n (t.1.2 j)} := by
        ext t; simp [Metric.mem_closedBall]
      rw [heqs]
      refine MeasurableSet.iUnion fun j => measurableSet_le ?_ ?_
      · exact continuous_dist.measurable.comp
          (measurable_snd.prodMk ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)))
      · exact (((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).pow_const (1 / γ)).mul
          measurable_const
    have hν_meas : Measurable (fun q : (Fin m → M) × (Fin m → ℝ) =>
        ν (⋃ j : Fin m, Metric.closedBall (q.1 j) (rad n (q.2 j)))) := by
      have heq : ∀ q : (Fin m → M) × (Fin m → ℝ),
          ν (⋃ j : Fin m, Metric.closedBall (q.1 j) (rad n (q.2 j))) =
            ∫⁻ y, Set.indicator {t : ((Fin m → M) × (Fin m → ℝ)) × M |
              t.2 ∈ ⋃ j : Fin m, Metric.closedBall (t.1.1 j) (rad n (t.1.2 j))} 1 (q, y) ∂ν := by
        intro q
        rw [← lintegral_indicator_one (MeasurableSet.iUnion fun _ => Metric.isClosed_closedBall.measurableSet)]
        rfl
      simp_rw [heq]
      exact (measurable_const.indicator hset_meas).lintegral_prod_right'
    exact (measurable_const.sub hν_meas.ennreal_toReal).pow_const n
  have hIn_nn : ∀ n x v, 0 ≤ In n x v := fun n x v =>
    pow_nonneg (by linarith [hν_le_one (⋃ j : Fin m, Metric.closedBall (x j) (rad n (v j)))]) n
  have hpos_v_ae : ∀ᵐ q : (Fin m → M) × (Fin m → ℝ) ∂(μm.prod lamM), ∀ j : Fin m, 0 < q.2 j :=
    Measure.quasiMeasurePreserving_snd.ae (ae_pos_pi_Ioi m)
  have hIn_bound : ∀ n : ℕ, 1 ≤ n →
      ∀ᵐ q : (Fin m → M) × (Fin m → ℝ) ∂(μm.prod lamM), ‖In n q.1 q.2‖ ≤ G q := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    filter_upwards [hpos_v_ae] with ⟨x, v⟩ hv
    rw [Real.norm_of_nonneg (hIn_nn n x v)]
    by_cases hbig : ∃ j : Fin m, Metric.diam (Set.univ : Set M) < rad n (v j)
    · obtain ⟨j, hj⟩ := hbig
      have huniv : (⋃ k : Fin m, Metric.closedBall (x k) (rad n (v k))) = Set.univ :=
        Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ⟨j,
          Metric.mem_closedBall.mpr (le_of_lt (lt_of_le_of_lt
            (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ y) (Set.mem_univ (x j))) hj))⟩
      simp only [In, huniv, measure_univ, ENNReal.toReal_one, sub_self, zero_pow (by omega : n ≠ 0)]
      exact (Real.exp_pos _).le
    · push Not at hbig
      have hfac : ∀ j : Fin m, In n x v ≤ Real.exp (-c₂' * (v j) ^ ((d : ℝ) / γ)) := by
        intro j
        have hr_pos : 0 < rad n (v j) := mul_pos (Real.rpow_pos_of_pos (hv j) _) (Real.rpow_pos_of_pos hn_pos _)
        have hr2_lt : rad n (v j) / 2 < Metric.diam (Set.univ : Set M) := by linarith [hbig j]
        have hlb_j : c₂' * (v j) ^ ((d : ℝ) / γ) / (n : ℝ) ≤
            (ν (Metric.closedBall (x j) (rad n (v j)))).toReal := by
          have h1 := hν_ahl (x j) (rad n (v j) / 2) (by linarith) hr2_lt
          have h2 : (ν (Metric.closedBall (x j) (rad n (v j) / 2))).toReal ≤
              (ν (Metric.closedBall (x j) (rad n (v j)))).toReal :=
            ENNReal.toReal_mono (measure_ne_top ν _)
              (measure_mono (Metric.closedBall_subset_closedBall (by linarith)))
          have heq_r : (c * c₁) * (rad n (v j) / 2) ^ d =
              c₂' * (v j) ^ ((d : ℝ) / γ) / (n : ℝ) := by
            have hpow : (rad n (v j)) ^ d = (v j) ^ ((d : ℝ) / γ) * (n : ℝ)⁻¹ := by
              simp only [rad, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (hv j)),
                ← Real.rpow_mul (le_of_lt hn_pos)]
              congr 1
              · ring_nf
              · rw [show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp, Real.rpow_neg_one]
            rw [div_pow, hpow]; simp only [c₂']; ring
          linarith
        have hsub_j : (ν (Metric.closedBall (x j) (rad n (v j)))).toReal ≤
            (ν (⋃ k : Fin m, Metric.closedBall (x k) (rad n (v k)))).toReal :=
          ENNReal.toReal_mono (measure_ne_top ν _)
            (measure_mono (Set.subset_iUnion (fun k : Fin m => Metric.closedBall (x k) (rad n (v k))) j))
        have hle1 := hν_le_one (⋃ k : Fin m, Metric.closedBall (x k) (rad n (v k)))
        have ht_le_n : c₂' * (v j) ^ ((d : ℝ) / γ) ≤ (n : ℝ) :=
          (div_le_one hn_pos).mp (le_trans hlb_j (le_trans hsub_j hle1))
        calc In n x v
            ≤ (1 - c₂' * (v j) ^ ((d : ℝ) / γ) / (n : ℝ)) ^ n :=
              pow_le_pow_left₀ (by linarith) (by linarith) n
          _ ≤ Real.exp (-(c₂' * (v j) ^ ((d : ℝ) / γ))) :=
              Real.one_sub_div_pow_le_exp_neg ht_le_n
          _ = Real.exp (-c₂' * (v j) ^ ((d : ℝ) / γ)) := by ring_nf
      have hpow_le : (In n x v) ^ m ≤ Real.exp (-c₂' * ∑ j : Fin m, (v j) ^ ((d : ℝ) / γ)) := by
        calc (In n x v) ^ m
            = ∏ _ : Fin m, In n x v := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ j : Fin m, Real.exp (-c₂' * (v j) ^ ((d : ℝ) / γ)) :=
              Finset.prod_le_prod (fun _ _ => hIn_nn n x v) (fun j _ => hfac j)
          _ = Real.exp (∑ j : Fin m, -c₂' * (v j) ^ ((d : ℝ) / γ)) := (Real.exp_sum ..).symm
          _ = Real.exp (-c₂' * ∑ j : Fin m, (v j) ^ ((d : ℝ) / γ)) := by rw [← Finset.mul_sum]
      have hrpow := Real.rpow_le_rpow (pow_nonneg (hIn_nn n x v) m) hpow_le
        (by positivity : 0 ≤ 1 / (m : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hIn_nn n x v), mul_one_div_cancel (ne_of_gt hm_rpos),
        Real.rpow_one, ← Real.exp_mul] at hrpow
      refine hrpow.trans ?_
      dsimp only [G]
      apply Real.exp_le_exp.mpr
      have hsum_nn : 0 ≤ ∑ j : Fin m, (v j) ^ ((d : ℝ) / γ) :=
        Finset.sum_nonneg fun j _ => Real.rpow_nonneg (le_of_lt (hv j)) _
      have hc3_le : c₃ ≤ c₂' / (m : ℝ) := min_le_right _ _
      have heq_l : (-c₂' * ∑ j : Fin m, (v j) ^ ((d : ℝ) / γ)) * (1 / (m : ℝ)) =
          -(c₂' / (m : ℝ)) * ∑ j : Fin m, (v j) ^ ((d : ℝ) / γ) := by ring
      rw [heq_l]
      nlinarith
  have hlayer : ∀ n : ℕ, 1 ≤ n →
      ∫ ω, (distortion γ d μ X n ω) ^ m ∂P = ∫ q, In n q.1 q.2 ∂(μm.prod lamM) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hIn_int : Integrable (fun q => In n q.1 q.2) (μm.prod lamM) :=
      hG_int.mono' (hIn_meas n).aestronglyMeasurable (hIn_bound n hn)
    have hLHS := ofReal_integral_eq_lintegral_ofReal (hZ_pow_int n)
      (Eventually.of_forall fun ω => pow_nonneg (hZ_nn n ω) m)
    have hRHS := ofReal_integral_eq_lintegral_ofReal hIn_int
      (Eventually.of_forall fun q => hIn_nn n q.1 q.2)
    have hstep1 : ∀ ω : Ω, ENNReal.ofReal ((distortion γ d μ X n ω) ^ m) =
        ∫⁻ q : (Fin m → M) × (Fin m → ℝ), (∏ j : Fin m,
          (Iio ((n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (q.1 j) ω) ^ γ)).indicator
            (1 : ℝ → ℝ≥0∞) (q.2 j)) ∂(μm.prod lamM) := by
      intro ω
      have hd_m : Measurable (fun x : M => ENNReal.ofReal ((distToFin n X x ω) ^ γ)) :=
        ENNReal.measurable_ofReal.comp
          (((hdist_meas n).comp (measurable_id.prodMk measurable_const)).pow_const γ)
      have h1 : ENNReal.ofReal (distortion γ d μ X n ω) =
          ∫⁻ x : M, ENNReal.ofReal ((n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X x ω) ^ γ) ∂μ := by
        unfold distortion
        have hint_d : Integrable (fun x : M => (distToFin n X x ω) ^ γ) μ :=
          Integrable.of_bound
            (((hdist_meas n).comp (measurable_id.prodMk measurable_const)).pow_const γ).aestronglyMeasurable
            ((Metric.diam (Set.univ : Set M)) ^ γ)
            (Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (hdist_nn n x ω) γ)]
              exact Real.rpow_le_rpow (hdist_nn n x ω) (hdist_le_diam n x ω) (le_of_lt hγ))
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _),
          ofReal_integral_eq_lintegral_ofReal hint_d
            (Eventually.of_forall fun x => Real.rpow_nonneg (hdist_nn n x ω) γ),
          ← lintegral_const_mul (ENNReal.ofReal ((n : ℝ) ^ (γ / (d : ℝ)))) hd_m]
        exact lintegral_congr fun x => (ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)).symm
      rw [ENNReal.ofReal_pow (hZ_nn n ω), h1]
      have hf_m : Measurable (fun x : M => ENNReal.ofReal ((n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X x ω) ^ γ)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul
          (((hdist_meas n).comp (measurable_id.prodMk measurable_const)).pow_const γ))
      rw [← lintegral_pi_prod_fin μ m _ hf_m]
      have hsub : ∀ x : Fin m → M,
          (∏ j : Fin m, ENNReal.ofReal ((n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (x j) ω) ^ γ)) =
            ∫⁻ v : Fin m → ℝ, (∏ j : Fin m,
              (Iio ((n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (x j) ω) ^ γ)).indicator
                (1 : ℝ → ℝ≥0∞) (v j)) ∂lamM := by
        intro x
        have hind : ∀ j : Fin m,
            ENNReal.ofReal ((n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (x j) ω) ^ γ) =
              ∫⁻ v : ℝ, (Iio ((n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (x j) ω) ^ γ)).indicator
                (1 : ℝ → ℝ≥0∞) v ∂lamP := fun j => by
          rw [lintegral_indicator_one measurableSet_Iio]
          change ENNReal.ofReal _ = ((MeasureTheory.volume : Measure ℝ).restrict (Ioi (0 : ℝ))) (Iio _)
          rw [Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
        simp_rw [hind]
        exact (lintegral_pi_prod_fin_fun lamP m _ fun _ =>
          measurable_const.indicator measurableSet_Iio).symm
      simp_rw [hsub]
      have hq_meas : Measurable (fun q : (Fin m → M) × (Fin m → ℝ) =>
          ∏ j : Fin m, (Iio ((n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (q.1 j) ω) ^ γ)).indicator
            (1 : ℝ → ℝ≥0∞) (q.2 j)) := by
        have h1 : ∀ j : Fin m, Measurable (fun q : (Fin m → M) × (Fin m → ℝ) => q.2 j) :=
          fun j => (measurable_pi_apply j).comp measurable_snd
        have h2 : ∀ j : Fin m, Measurable (fun q : (Fin m → M) × (Fin m → ℝ) =>
            (n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (q.1 j) ω) ^ γ) := fun j => by
          have hg : Measurable (fun q : (Fin m → M) × (Fin m → ℝ) => (q.1 j, ω)) :=
            ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_const
          exact measurable_const.mul (((hdist_meas n).comp hg).pow_const γ)
        exact measurable_prod_ind_lt m _ _ h1 h2
      exact (lintegral_prod (μ := μm) (ν := lamM) (f := fun q : (Fin m → M) × (Fin m → ℝ) =>
        ∏ j : Fin m, (Iio ((n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (q.1 j) ω) ^ γ)).indicator
          (1 : ℝ → ℝ≥0∞) (q.2 j)) hq_meas.aemeasurable).symm
    have hjoint_meas : Measurable (fun t : Ω × ((Fin m → M) × (Fin m → ℝ)) =>
        ∏ j : Fin m, (Iio ((n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (t.2.1 j) t.1) ^ γ)).indicator
          (1 : ℝ → ℝ≥0∞) (t.2.2 j)) := by
      have h1 : ∀ j : Fin m, Measurable (fun t : Ω × ((Fin m → M) × (Fin m → ℝ)) => t.2.2 j) :=
        fun j => (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
      have h2 : ∀ j : Fin m, Measurable (fun t : Ω × ((Fin m → M) × (Fin m → ℝ)) =>
          (n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (t.2.1 j) t.1) ^ γ) := fun j => by
        have hg : Measurable (fun t : Ω × ((Fin m → M) × (Fin m → ℝ)) => (t.2.1 j, t.1)) :=
          ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst
        exact measurable_const.mul (((hdist_meas n).comp hg).pow_const γ)
      exact measurable_prod_ind_lt m _ _ h1 h2
    have hlint_eq : ∫⁻ ω, ENNReal.ofReal ((distortion γ d μ X n ω) ^ m) ∂P =
        ∫⁻ q, ENNReal.ofReal (In n q.1 q.2) ∂(μm.prod lamM) := by
      simp_rw [hstep1]
      rw [lintegral_lintegral_swap hjoint_meas.aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [hpos_v_ae] with ⟨x, v⟩ hv
      let U : Set M := ⋃ j : Fin m, Metric.closedBall (x j) (rad n (v j))
      have hU_meas : MeasurableSet U :=
        MeasurableSet.iUnion fun _ => Metric.isClosed_closedBall.measurableSet
      have hev_eq : {ω : Ω | ∀ j : Fin m,
          v j < (n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (x j) ω) ^ γ} =
          ⋂ i : Fin n, (X i.val) ⁻¹' Uᶜ := by
        ext ω
        simp only [U, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
          Set.mem_compl_iff, Set.mem_iUnion, Metric.mem_closedBall, not_exists, not_le]
        constructor
        · intro h i j
          have hj := h j
          have h1 : v j * (n : ℝ) ^ (-(γ / (d : ℝ))) < (distToFin n X (x j) ω) ^ γ := by
            rw [Real.rpow_neg (le_of_lt hn_pos), ← div_eq_mul_inv]
            exact (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mpr (by linarith)
          have h2 := Real.rpow_lt_rpow (mul_nonneg (le_of_lt (hv j)) (Real.rpow_nonneg (le_of_lt hn_pos) _)) h1 (div_pos one_pos hγ)
          rw [← Real.rpow_mul (hdist_nn n (x j) ω), mul_one_div_cancel (ne_of_gt hγ),
            Real.rpow_one, Real.mul_rpow (le_of_lt (hv j)) (Real.rpow_nonneg (le_of_lt hn_pos) _),
            ← Real.rpow_mul (le_of_lt hn_pos),
            show -(γ / (d : ℝ)) * (1 / γ) = -(1 / (d : ℝ)) by field_simp] at h2
          have hle_i : distToFin n X (x j) ω ≤ dist (x j) (X i.val ω) := by
            unfold distToFin; simp only [show 0 < n by omega, dite_true]
            exact Finset.inf'_le _ (Finset.mem_univ i)
          rw [dist_comm]; exact lt_of_lt_of_le h2 hle_i
        · intro h j
          have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
            Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
          have hlt_inf : rad n (v j) < distToFin n X (x j) ω := by
            unfold distToFin; simp only [show 0 < n by omega, dite_true]
            exact (Finset.lt_inf'_iff hne).mpr fun i _ => by rw [dist_comm]; exact h i j
          have hpow := Real.rpow_lt_rpow (mul_nonneg (Real.rpow_nonneg (le_of_lt (hv j)) _) (Real.rpow_nonneg (le_of_lt hn_pos) _)) hlt_inf hγ
          dsimp only at hv hpow ⊢
          rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt (hv j)) _)
              (Real.rpow_nonneg (le_of_lt hn_pos) _),
            ← Real.rpow_mul (le_of_lt (hv j)), one_div_mul_cancel (ne_of_gt hγ),
            Real.rpow_one, ← Real.rpow_mul (le_of_lt hn_pos),
            show -(1 / (d : ℝ)) * γ = -(γ / (d : ℝ)) by ring,
            Real.rpow_neg (le_of_lt hn_pos), ← div_eq_mul_inv] at hpow
          linarith [(div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hpow]
      have hprod_ind : ∀ ω : Ω,
          (∏ j : Fin m, (Iio ((n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (x j) ω) ^ γ)).indicator
            (1 : ℝ → ℝ≥0∞) (v j)) =
          {ω' : Ω | ∀ j : Fin m, v j < (n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (x j) ω') ^ γ}.indicator
            (1 : Ω → ℝ≥0∞) ω := by
        intro ω
        by_cases h : ∀ j : Fin m, v j < (n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (x j) ω) ^ γ
        · rw [Set.indicator_of_mem (show ω ∈ {ω' : Ω | ∀ j : Fin m, v j < (n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (x j) ω') ^ γ} from h), Finset.prod_eq_one]
          · rfl
          · intro j _; exact Set.indicator_of_mem (h j) (1 : ℝ → ℝ≥0∞)
        · rw [Set.indicator_of_notMem (show ω ∉ {ω' : Ω | ∀ j : Fin m, v j < (n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (x j) ω') ^ γ} from h)]
          push Not at h; obtain ⟨j, hj⟩ := h
          exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem (not_lt_of_ge hj) (1 : ℝ → ℝ≥0∞))
      simp_rw [hprod_ind]
      have hev_meas : MeasurableSet {ω' : Ω | ∀ j : Fin m,
          v j < (n : ℝ) ^ (γ / (d : ℝ)) * (distToFin n X (x j) ω') ^ γ} := by
        rw [hev_eq]; exact MeasurableSet.iInter fun i => hU_meas.compl.preimage (hX_meas i.val)
      rw [lintegral_indicator_one hev_meas, hev_eq]
      have hsub_indep : iIndepFun (fun i : Fin n => X i.val) P := hX_indep.precomp Fin.val_injective
      rw [hsub_indep.meas_iInter (fun i => ⟨Uᶜ, hU_meas.compl, rfl⟩)]
      have hfac : ∀ i : Fin n, P ((X i.val) ⁻¹' Uᶜ) = ν Uᶜ := fun i => by
        rw [← Measure.map_apply (hX_meas i.val) hU_meas.compl, hX_law i.val]
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [measure_compl hU_meas (measure_ne_top ν _), measure_univ,
        ← ENNReal.ofReal_toReal (measure_ne_top ν U),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_pow (by linarith [hν_le_one U])]
    have hnn_l : 0 ≤ ∫ ω, (distortion γ d μ X n ω) ^ m ∂P :=
      integral_nonneg fun ω => pow_nonneg (hZ_nn n ω) m
    have hnn_r : 0 ≤ ∫ q, In n q.1 q.2 ∂(μm.prod lamM) :=
      integral_nonneg fun q => hIn_nn n q.1 q.2
    exact (ENNReal.ofReal_eq_ofReal_iff hnn_l hnn_r).mp (hLHS.trans (hlint_eq.trans hRHS.symm))
  have hlebesgue : ∀ᵐ x₀ ∂μ, ∀ (r : ℕ → ℝ), Tendsto r atTop (𝓝[>] 0) →
      Tendsto (fun n => ⨍ y in Metric.closedBall x₀ (r n), hν y ∂μ) atTop (𝓝 (hν x₀)) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average μ hhν_int.locallyIntegrable (1 : ℝ)]
      with x₀ hx₀ r hr
    exact hx₀ (fun _ => x₀) r hr
      ((hr.eventually self_mem_nhdsWithin).mono fun n hn => by
        rw [one_mul]; exact Metric.mem_closedBall_self (x := x₀) (le_of_lt (mem_Ioi.mp hn)))
  have hlim_ae : ∀ᵐ q : (Fin m → M) × (Fin m → ℝ) ∂(μm.prod lamM),
      Tendsto (fun n => In n q.1 q.2) atTop
        (𝓝 (Real.exp (-ω₀ * ∑ j : Fin m, (q.2 j) ^ ((d : ℝ) / γ) * hν (q.1 j)))) := by
    have hdist_ae := Measure.quasiMeasurePreserving_fst (μ := μm) (ν := lamM) |>.ae
      (ae_distinct_pi μ hnoatom m)
    have hleb_ae : ∀ᵐ q : (Fin m → M) × (Fin m → ℝ) ∂(μm.prod lamM),
        ∀ j : Fin m, ∀ (r : ℕ → ℝ), Tendsto r atTop (𝓝[>] 0) →
          Tendsto (fun n => ⨍ y in Metric.closedBall (q.1 j) (r n), hν y ∂μ) atTop (𝓝 (hν (q.1 j))) := by
      have : ∀ᵐ x ∂μm, ∀ j : Fin m, ∀ (r : ℕ → ℝ), Tendsto r atTop (𝓝[>] 0) →
          Tendsto (fun n => ⨍ y in Metric.closedBall (x j) (r n), hν y ∂μ) atTop (𝓝 (hν (x j))) := by
        have hμ_ne0 : μ Set.univ ≠ 0 := by
          intro h0
          have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp h0
          have hν1 : ν Set.univ = 1 := measure_univ
          rw [show ν = μ.withDensity (fun y => ENNReal.ofReal (hν y)) from rfl, hμ0,
            MeasureTheory.withDensity_zero_left] at hν1
          exact zero_ne_one hν1
        have hμ_ntop : μ Set.univ ≠ ⊤ := measure_ne_top μ _
        let μ' : Measure M := (μ Set.univ)⁻¹ • μ
        have : IsProbabilityMeasure μ' := ⟨by
          simp only [μ', Measure.smul_apply, smul_eq_mul]
          exact ENNReal.inv_mul_cancel hμ_ne0 hμ_ntop⟩
        have hleb' : ∀ᵐ x₀ ∂μ', ∀ (r : ℕ → ℝ), Tendsto r atTop (𝓝[>] 0) →
            Tendsto (fun n => ⨍ y in Metric.closedBall x₀ (r n), hν y ∂μ) atTop (𝓝 (hν x₀)) :=
          Measure.ae_smul_measure hlebesgue _
        have hall' : ∀ᵐ x ∂(Measure.pi fun _ : Fin m => μ'), ∀ j : Fin m, ∀ (r : ℕ → ℝ),
            Tendsto r atTop (𝓝[>] 0) →
              Tendsto (fun n => ⨍ y in Metric.closedBall (x j) (r n), hν y ∂μ) atTop (𝓝 (hν (x j))) := by
          rw [ae_all_iff]; intro j
          exact (measurePreserving_eval (fun _ : Fin m => μ') j).quasiMeasurePreserving.ae hleb'
        have hpi_eq' : μm = (μ Set.univ) ^ m • Measure.pi (fun _ : Fin m => μ') := by
          change Measure.pi (fun _ : Fin m => μ) = _
          refine Measure.pi_eq fun s hs => ?_
          simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, μ',
            Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hμ_ne0 hμ_ntop, one_pow, one_mul]
        rw [hpi_eq']
        exact Measure.ae_smul_measure hall' _
      exact Measure.quasiMeasurePreserving_fst.ae this
    filter_upwards [hdist_ae, hleb_ae, hpos_v_ae] with ⟨x, v⟩ hdist hleb hv
    have hrad_lim : ∀ j : Fin m, Tendsto (fun n : ℕ => rad n (v j)) atTop (𝓝[>] 0) := by
      intro j
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 := (tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (d : ℝ))).comp
          tendsto_natCast_atTop_atTop
        simpa [rad] using h1.const_mul ((v j) ^ (1 / γ))
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        exact mul_pos (Real.rpow_pos_of_pos (hv j) _) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
    have hdisj : ∀ᶠ n : ℕ in atTop,
        Pairwise (fun j k : Fin m =>
          Disjoint (Metric.closedBall (x j) (rad n (v j))) (Metric.closedBall (x k) (rad n (v k)))) := by
      have hpair : ∀ j k : Fin m, j ≠ k → ∀ᶠ n : ℕ in atTop,
          Disjoint (Metric.closedBall (x j) (rad n (v j))) (Metric.closedBall (x k) (rad n (v k))) := by
        intro j k hjk
        have hdp : 0 < dist (x j) (x k) := dist_pos.mpr (hdist hjk)
        have hj := ((hrad_lim j).mono_right nhdsWithin_le_nhds).eventually
          (gt_mem_nhds (by linarith : (0 : ℝ) < dist (x j) (x k) / 2))
        have hk := ((hrad_lim k).mono_right nhdsWithin_le_nhds).eventually
          (gt_mem_nhds (by linarith : (0 : ℝ) < dist (x j) (x k) / 2))
        filter_upwards [hj, hk] with n hjn hkn
        rw [Set.disjoint_left]
        intro y hyj hyk
        have := dist_triangle_left (x j) (x k) y
        rw [Metric.mem_closedBall] at hyj hyk
        linarith
      have hall : ∀ᶠ n : ℕ in atTop, ∀ j k : Fin m, j ≠ k →
          Disjoint (Metric.closedBall (x j) (rad n (v j))) (Metric.closedBall (x k) (rad n (v k))) := by
        rw [eventually_all]; intro j; rw [eventually_all]; intro k
        by_cases hjk : j = k
        · exact Eventually.of_forall fun _ h => absurd hjk h
        · exact (hpair j k hjk).mono fun _ hn _ => hn
      exact hall.mono fun _ hn j k hjk => hn j k hjk
    have hterm : ∀ j : Fin m,
        Tendsto (fun n : ℕ => (n : ℝ) * (ν (Metric.closedBall (x j) (rad n (v j)))).toReal) atTop
          (𝓝 (ω₀ * (v j) ^ ((d : ℝ) / γ) * hν (x j))) := by
      intro j
      have hvol_j : Tendsto (fun n : ℕ => (n : ℝ) * (μ (Metric.closedBall (x j) (rad n (v j)))).toReal) atTop
          (𝓝 (ω₀ * (v j) ^ ((d : ℝ) / γ))) := by
        have hrat : Tendsto (fun n : ℕ => (μ (Metric.closedBall (x j) (rad n (v j)))).toReal /
            (ω₀ * (rad n (v j)) ^ d)) atTop (𝓝 1) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨r₀, hr₀, hball⟩ := hcvol ε hε
          obtain ⟨N, hN⟩ := eventually_atTop.mp ((hrad_lim j).eventually (Ioo_mem_nhdsGT hr₀))
          exact ⟨N, fun n hn => by
            rw [Real.dist_eq]; exact hball (x j) (rad n (v j)) (hN n hn).1 (hN n hn).2⟩
        have hmul := hrat.mul_const (ω₀ * (v j) ^ ((d : ℝ) / γ))
        rw [one_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hpow : (rad n (v j)) ^ d = (v j) ^ ((d : ℝ) / γ) * (n : ℝ)⁻¹ := by
          simp only [rad, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (hv j)),
            ← Real.rpow_mul (le_of_lt hn_pos)]
          congr 1
          · ring_nf
          · rw [show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp, Real.rpow_neg_one]
        have hv_ne : (v j) ^ ((d : ℝ) / γ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hv j) _)
        rw [hpow]; field_simp [hv_ne]
      obtain ⟨r₀, hr₀, hball⟩ := hcvol (1 / 2) (by norm_num)
      have hprod := hvol_j.mul (hleb j (fun n => rad n (v j)) (hrad_lim j))
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hr_pos : 0 < rad n (v j) := mul_pos (Real.rpow_pos_of_pos (hv j) _)
        (Real.rpow_pos_of_pos hn_pos _)
      have hμ_pos : 0 < (μ (Metric.closedBall (x j) (rad n (v j)))).toReal := by
        have hs_pos : 0 < min (rad n (v j)) (r₀ / 2) := lt_min hr_pos (by linarith)
        have hs_lt : min (rad n (v j)) (r₀ / 2) < r₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hb := (abs_lt.mp (hball (x j) _ hs_pos hs_lt)).1
        have h1 : 0 < (μ (Metric.closedBall (x j) (min (rad n (v j)) (r₀ / 2)))).toReal :=
          lt_of_lt_of_le (by positivity : 0 < (1 / 2) * (ω₀ * (min (rad n (v j)) (r₀ / 2)) ^ d))
            (le_of_lt ((lt_div_iff₀ (by positivity)).mp (by linarith)))
        exact lt_of_lt_of_le h1 (ENNReal.toReal_mono (measure_ne_top μ _)
          (measure_mono (Metric.closedBall_subset_closedBall (min_le_left _ _))))
      have hν_eq : (ν (Metric.closedBall (x j) (rad n (v j)))).toReal =
          ∫ y in Metric.closedBall (x j) (rad n (v j)), hν y ∂μ := by
        rw [integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun y => le_trans (le_of_lt hc) (hhν_lb y))
          hhν_meas.aestronglyMeasurable,
          show ν = μ.withDensity (fun y => ENNReal.ofReal (hν y)) from rfl,
          withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
      rw [setAverage_eq, smul_eq_mul, Measure.real, ← hν_eq]
      field_simp
    have hsum_lim : Tendsto (fun n : ℕ =>
        (n : ℝ) * (-(ν (⋃ j : Fin m, Metric.closedBall (x j) (rad n (v j)))).toReal)) atTop
        (𝓝 (-ω₀ * ∑ j : Fin m, (v j) ^ ((d : ℝ) / γ) * hν (x j))) := by
      have hs := (tendsto_finsetSum Finset.univ fun j _ => hterm j).neg
      have heq_t : -(∑ j : Fin m, ω₀ * (v j) ^ ((d : ℝ) / γ) * hν (x j)) =
          -ω₀ * ∑ j : Fin m, (v j) ^ ((d : ℝ) / γ) * hν (x j) := by
        rw [Finset.mul_sum]; simp_rw [neg_mul, mul_assoc]; rw [Finset.sum_neg_distrib]
      rw [heq_t] at hs
      refine hs.congr' ?_
      filter_upwards [hdisj] with n hn_disj
      have hmeas_union : ν (⋃ j : Fin m, Metric.closedBall (x j) (rad n (v j))) =
          ∑ j : Fin m, ν (Metric.closedBall (x j) (rad n (v j))) :=
        (measure_iUnion hn_disj fun _ => Metric.isClosed_closedBall.measurableSet).trans (tsum_fintype _)
      rw [hmeas_union, ENNReal.toReal_sum (fun j _ => measure_ne_top ν _),
        mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact (Real.tendsto_one_add_pow_exp_of_tendsto hsum_lim).congr fun n => by
      simp only [In, sub_eq_add_neg]
  have hDCT : Tendsto (fun n => ∫ q, In (n + 1) q.1 q.2 ∂(μm.prod lamM)) atTop
      (𝓝 (∫ q, Real.exp (-ω₀ * ∑ j : Fin m, (q.2 j) ^ ((d : ℝ) / γ) * hν (q.1 j)) ∂(μm.prod lamM))) :=
    tendsto_integral_of_dominated_convergence G
      (fun n => (hIn_meas (n + 1)).aestronglyMeasurable) hG_int
      (fun n => hIn_bound (n + 1) (Nat.succ_pos n))
      (by filter_upwards [hlim_ae] with q hq; exact hq.comp (tendsto_add_atTop_nat 1))
  have hlim_eq : ∫ q, Real.exp (-ω₀ * ∑ j : Fin m, (q.2 j) ^ ((d : ℝ) / γ) * hν (q.1 j)) ∂(μm.prod lamM) =
      z ^ m := by
    have hF_meas : Measurable (fun q : (Fin m → M) × (Fin m → ℝ) =>
        Real.exp (-ω₀ * ∑ j : Fin m, (q.2 j) ^ ((d : ℝ) / γ) * hν (q.1 j))) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
          (((measurable_pi_apply j).comp measurable_snd).pow_const _).mul
            (hhν_meas.comp ((measurable_pi_apply j).comp measurable_fst))))
    have hF_nn : ∀ q : (Fin m → M) × (Fin m → ℝ), 0 ≤ Real.exp (-ω₀ * ∑ j : Fin m, (q.2 j) ^ ((d : ℝ) / γ) * hν (q.1 j)) :=
      fun _ => (Real.exp_pos _).le
    have hF_int : Integrable (fun q : (Fin m → M) × (Fin m → ℝ) =>
        Real.exp (-ω₀ * ∑ j : Fin m, (q.2 j) ^ ((d : ℝ) / γ) * hν (q.1 j))) (μm.prod lamM) :=
      hG_int.mono' hF_meas.aestronglyMeasurable (by
        filter_upwards [hpos_v_ae] with ⟨x, v⟩ hv
        rw [Real.norm_of_nonneg (hF_nn _)]
        dsimp only [G]
        apply Real.exp_le_exp.mpr
        have hsum_nn : 0 ≤ ∑ j : Fin m, (v j) ^ ((d : ℝ) / γ) :=
          Finset.sum_nonneg fun j _ => Real.rpow_nonneg (le_of_lt (hv j)) _
        have hsum_le : c * ∑ j : Fin m, (v j) ^ ((d : ℝ) / γ) ≤
            ∑ j : Fin m, (v j) ^ ((d : ℝ) / γ) * hν (x j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ => by
            nlinarith [hhν_lb (x j), Real.rpow_nonneg (le_of_lt (hv j)) ((d : ℝ) / γ)]
        have hc3_le : c₃ ≤ ω₀ * c := min_le_left _ _
        nlinarith)
    have hpow_int : Integrable (fun x : M => (hν x) ^ (-γ / (d : ℝ))) μ :=
      Integrable.of_bound (hhν_meas.pow_const _).aestronglyMeasurable (c ^ (-γ / (d : ℝ)))
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_trans (le_of_lt hc) (hhν_lb x)) _)]
          exact Real.rpow_le_rpow_of_nonpos hc (hhν_lb x) (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hγ hd_pos).le))
    have hz_nn : 0 ≤ z :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hω₀) _)
        (Real.Gamma_pos_of_pos (by positivity)).le)
        (integral_nonneg fun x => Real.rpow_nonneg (le_trans (le_of_lt hc) (hhν_lb x)) _)
    refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hF_nn) (pow_nonneg hz_nn m)).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall hF_nn)]
    have hprod_eq : ∀ q : (Fin m → M) × (Fin m → ℝ),
        ENNReal.ofReal (Real.exp (-ω₀ * ∑ j : Fin m, (q.2 j) ^ ((d : ℝ) / γ) * hν (q.1 j))) =
          ∏ j : Fin m, ENNReal.ofReal (Real.exp (-(ω₀ * hν (q.1 j)) * (q.2 j) ^ ((d : ℝ) / γ))) := by
      intro q
      have hs : -ω₀ * ∑ j : Fin m, (q.2 j) ^ ((d : ℝ) / γ) * hν (q.1 j) =
          ∑ j : Fin m, -(ω₀ * hν (q.1 j)) * (q.2 j) ^ ((d : ℝ) / γ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hs, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    simp_rw [hprod_eq]
    have hFprod_meas : Measurable (fun q : (Fin m → M) × (Fin m → ℝ) =>
        ∏ j : Fin m, ENNReal.ofReal (Real.exp (-(ω₀ * hν (q.1 j)) * (q.2 j) ^ ((d : ℝ) / γ)))) :=
      Finset.measurable_prod _ fun j _ =>
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          ((measurable_const.mul (hhν_meas.comp ((measurable_pi_apply j).comp measurable_fst))).neg.mul
            (((measurable_pi_apply j).comp measurable_snd).pow_const _)))
    rw [lintegral_prod (f := fun q : (Fin m → M) × (Fin m → ℝ) =>
        ∏ j : Fin m, ENNReal.ofReal (Real.exp (-(ω₀ * hν (q.1 j)) * (q.2 j) ^ ((d : ℝ) / γ))))
      hFprod_meas.aemeasurable]
    have hinner : ∀ x : Fin m → M,
        (∫⁻ v, ∏ j : Fin m, ENNReal.ofReal (Real.exp (-(ω₀ * hν (x j)) * (v j) ^ ((d : ℝ) / γ))) ∂lamM) =
          ∏ j : Fin m, ENNReal.ofReal ((ω₀ * hν (x j)) ^ (-γ / (d : ℝ)) * Real.Gamma (1 + γ / (d : ℝ))) := by
      intro x
      rw [lintegral_pi_prod_fin_fun lamP m
        (fun j v => ENNReal.ofReal (Real.exp (-(ω₀ * hν (x j)) * v ^ ((d : ℝ) / γ)))) fun _ =>
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_id.pow_const _)))]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hb_pos : 0 < ω₀ * hν (x j) := mul_pos hω₀ (lt_of_lt_of_le hc (hhν_lb (x j)))
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_neg_mul_rpow_Ioi (by positivity) hb_pos)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le),
        integral_exp_neg_mul_rpow_Ioi (by positivity) hb_pos,
        show 1 / ((d : ℝ) / γ) = γ / (d : ℝ) by field_simp,
        show -1 / ((d : ℝ) / γ) = -γ / (d : ℝ) by field_simp]
    simp_rw [hinner]
    rw [lintegral_pi_prod_fin μ m
      (fun x => ENNReal.ofReal ((ω₀ * hν x) ^ (-γ / (d : ℝ)) * Real.Gamma (1 + γ / (d : ℝ))))
      (ENNReal.measurable_ofReal.comp
        (((measurable_const.mul hhν_meas).pow_const _).mul measurable_const))]
    have hz_lint : (∫⁻ x : M, ENNReal.ofReal ((ω₀ * hν x) ^ (-γ / (d : ℝ)) * Real.Gamma (1 + γ / (d : ℝ))) ∂μ) =
        ENNReal.ofReal z := by
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        dsimp only [z]
        have : ∀ x : M, (ω₀ * hν x) ^ (-γ / (d : ℝ)) * Real.Gamma (1 + γ / (d : ℝ)) =
            (ω₀ ^ (-γ / (d : ℝ)) * Real.Gamma (1 + γ / (d : ℝ))) * (hν x) ^ (-γ / (d : ℝ)) := fun x => by
          rw [Real.mul_rpow (le_of_lt hω₀) (le_trans (le_of_lt hc) (hhν_lb x))]; ring
        simp_rw [this, integral_const_mul]
      · exact (hpow_int.const_mul (ω₀ ^ (-γ / (d : ℝ)) * Real.Gamma (1 + γ / (d : ℝ)))).congr
          (Eventually.of_forall fun x => by
            dsimp only; rw [Real.mul_rpow (le_of_lt hω₀) (le_trans (le_of_lt hc) (hhν_lb x))]; ring)
      · exact Eventually.of_forall fun x => mul_nonneg
          (Real.rpow_nonneg (mul_nonneg (le_of_lt hω₀) (le_trans (le_of_lt hc) (hhν_lb x))) _)
          (Real.Gamma_pos_of_pos (by positivity)).le
    rw [hz_lint, ← ENNReal.ofReal_pow hz_nn]
  rw [hlim_eq] at hDCT
  exact (tendsto_add_atTop_iff_nat 1).mp (hDCT.congr fun n => (hlayer (n + 1) (Nat.succ_pos n)).symm)

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_04106.main := by
  intro M Ω _ _ _ _ _ _ d ω₀ γ c μ hν P X hd hω₀ hγ hc hμfin hvol hhν_meas hhν_lb hνprob hPprob hX_meas hX_indep
    hX_law z p hp
  let ν : Measure M := μ.withDensity (fun x => ENNReal.ofReal (hν x))
  have : IsFiniteMeasure μ := hμfin
  have : IsProbabilityMeasure ν := hνprob
  have : IsProbabilityMeasure P := hPprob
  have hcvol := closedBall_vol_asymp d ω₀ μ hω₀ hvol
  have hnoatom := no_atoms_of_vol d ω₀ μ hd hω₀ hcvol
  have : IsUnifLocDoublingMeasure μ := isUnifLocDoubling_of_vol d ω₀ μ hω₀ hcvol
  obtain ⟨c₁, hc₁_pos, hahl⟩ := ahlfors_lower d ω₀ μ hω₀ hcvol
  have hν_ahl : ∀ x : M, ∀ r : ℝ, 0 < r → r < Metric.diam (Set.univ : Set M) →
      (c * c₁) * r ^ d ≤ (ν (Metric.closedBall x r)).toReal := by
    intro x r hr hrD
    have h1 : ENNReal.ofReal c * μ (Metric.closedBall x r) ≤ ν (Metric.closedBall x r) := by
      rw [show ν = μ.withDensity (fun y => ENNReal.ofReal (hν y)) from rfl,
        withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
      calc ENNReal.ofReal c * μ (Metric.closedBall x r)
          = ∫⁻ _ in Metric.closedBall x r, ENNReal.ofReal c ∂μ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ y in Metric.closedBall x r, ENNReal.ofReal (hν y) ∂μ :=
              lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hhν_lb y)
    have h2 : c * (μ (Metric.closedBall x r)).toReal ≤ (ν (Metric.closedBall x r)).toReal := by
      have := ENNReal.toReal_mono (measure_ne_top ν _) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hc)] at this
      exact this
    calc (c * c₁) * r ^ d = c * (c₁ * r ^ d) := by ring
      _ ≤ c * (μ (Metric.closedBall x r)).toReal := mul_le_mul_of_nonneg_left (hahl x r hr hrD) (le_of_lt hc)
      _ ≤ (ν (Metric.closedBall x r)).toReal := h2
  have hhν_int : Integrable hν μ := by
    refine ⟨hhν_meas.aestronglyMeasurable, ?_⟩
    change ∫⁻ x, ‖hν x‖ₑ ∂μ < ∞
    simp_rw [show ∀ x, ‖hν x‖ₑ = ENNReal.ofReal (hν x) from fun x =>
      Real.enorm_eq_ofReal (le_trans (le_of_lt hc) (hhν_lb x))]
    have htot : ∫⁻ x, ENNReal.ofReal (hν x) ∂μ = ν Set.univ := by
      rw [show ν = μ.withDensity (fun y => ENNReal.ofReal (hν y)) from rfl,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [htot, measure_univ]; exact ENNReal.one_lt_top
  have hmoments : ∀ k : ℕ, Tendsto (fun n => ∫ ω, (distortion γ d μ X n ω) ^ k ∂P) atTop (𝓝 (z ^ k)) := by
    intro k
    cases k with
    | zero =>
      simp [Measure.real]
    | succ k0 =>
      exact moment_limit d ω₀ γ c c₁ μ hν P X hd hω₀ hγ hc hc₁_pos hcvol hnoatom hν_ahl
        hhν_meas hhν_lb hhν_int hX_meas hX_indep hX_law (k0 + 1) (Nat.succ_pos k0)
  have hdist_meas : ∀ n : ℕ, Measurable (fun q : M × Ω => distToFin n X q.1 q.2) := by
    intro n; unfold distToFin; split_ifs with hn
    · exact measurable_finset_inf'_real (Finset.univ : Finset (Fin n))
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i (q : M × Ω) => dist q.1 (X i q.2))
        (fun i _ => continuous_dist.measurable.comp (measurable_fst.prodMk ((hX_meas i).comp measurable_snd)))
    · exact measurable_const
  have hdist_nn : ∀ n x ω, 0 ≤ distToFin n X x ω := fun n x ω => by
    unfold distToFin; split_ifs
    · exact Finset.le_inf' _ _ fun _ _ => dist_nonneg
    · exact le_rfl
  have hdist_le_diam : ∀ n x ω, distToFin n X x ω ≤ Metric.diam (Set.univ : Set M) := fun n x ω => by
    unfold distToFin; split_ifs with hn
    · exact Finset.inf'_le_of_le _ (Finset.mem_univ ⟨0, hn⟩)
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ _))
    · exact Metric.diam_nonneg
  have hZ_meas : ∀ n : ℕ, Measurable (distortion γ d μ X n) := fun n =>
    measurable_const.mul (((hdist_meas n).pow_const γ).stronglyMeasurable.integral_prod_left.measurable)
  have hZ_nn : ∀ n ω, 0 ≤ distortion γ d μ X n ω := fun n ω =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (integral_nonneg fun x => Real.rpow_nonneg (hdist_nn n x ω) γ)
  have hZ_bdd : ∀ n ω, distortion γ d μ X n ω ≤
      (n : ℝ) ^ (γ / (d : ℝ)) * (Metric.diam (Set.univ : Set M)) ^ γ * (μ Set.univ).toReal := fun n ω => by
    unfold distortion
    have hint : ∫ x, (distToFin n X x ω) ^ γ ∂μ ≤ ∫ _, (Metric.diam (Set.univ : Set M)) ^ γ ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun x => Real.rpow_nonneg (hdist_nn n x ω) γ)
        (integrable_const _) (Eventually.of_forall fun x =>
          Real.rpow_le_rpow (hdist_nn n x ω) (hdist_le_diam n x ω) (le_of_lt hγ))
    rw [integral_const, smul_eq_mul] at hint
    have := mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg (Nat.cast_nonneg n) (γ / (d : ℝ)))
    simpa [Measure.real, mul_assoc, mul_comm, mul_left_comm] using this
  have hZ_pow_int : ∀ (k n : ℕ), Integrable (fun ω => (distortion γ d μ X n ω) ^ k) P := fun k n =>
    Integrable.of_bound ((hZ_meas n).pow_const k).aestronglyMeasurable
      (((n : ℝ) ^ (γ / (d : ℝ)) * (Metric.diam (Set.univ : Set M)) ^ γ * (μ Set.univ).toReal) ^ k)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (pow_nonneg (hZ_nn n ω) k)]
        exact pow_le_pow_left₀ (hZ_nn n ω) (hZ_bdd n ω) k)
  have heven : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n => ∫ ω, (distortion γ d μ X n ω - z) ^ (2 * k) ∂P) atTop (𝓝 0) := by
    intro k hk
    have hexp : ∀ n : ℕ, ∫ ω, (distortion γ d μ X n ω - z) ^ (2 * k) ∂P =
        ∑ j ∈ Finset.range (2 * k + 1),
          ((2 * k).choose j : ℝ) * (-z) ^ (2 * k - j) *
            ∫ ω, (distortion γ d μ X n ω) ^ j ∂P := by
      intro n
      have hterm : ∀ ω, (distortion γ d μ X n ω - z) ^ (2 * k) =
          ∑ j ∈ Finset.range (2 * k + 1),
            ((2 * k).choose j : ℝ) * (-z) ^ (2 * k - j) * (distortion γ d μ X n ω) ^ j := by
        intro ω; rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hterm]
      rw [integral_finsetSum _ fun j _ => (hZ_pow_int j n).const_mul _]
      exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]
    simp_rw [hexp]
    have hlim := tendsto_finsetSum (Finset.range (2 * k + 1)) fun j _ =>
      (hmoments j).const_mul (((2 * k).choose j : ℝ) * (-z) ^ (2 * k - j))
    have hsum0 : ∑ j ∈ Finset.range (2 * k + 1),
        ((2 * k).choose j : ℝ) * (-z) ^ (2 * k - j) * z ^ j = 0 := by
      have h := add_pow z (-z) (2 * k)
      rw [add_neg_cancel, zero_pow (by omega : 2 * k ≠ 0)] at h
      calc _ = ∑ j ∈ Finset.range (2 * k + 1), z ^ j * (-z) ^ (2 * k - j) * ((2 * k).choose j : ℝ) :=
            Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := h.symm
    rw [hsum0] at hlim; exact hlim
  let k : ℕ := max 1 (Nat.ceil (p / 2))
  have hk1 : 1 ≤ k := le_max_left _ _
  have hp_le : p ≤ (2 * k : ℝ) := by
    have h1 : p / 2 ≤ (Nat.ceil (p / 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (p / 2) : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
    linarith
  have hLp_pow : Tendsto (fun n => ∫ ω, |distortion γ d μ X n ω - z| ^ p ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let ε : ℝ := (δ / 2) ^ (1 / p)
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by linarith) _
    have hεp : ε ^ p = δ / 2 := by
      simp only [ε]
      rw [← Real.rpow_mul (by linarith : 0 ≤ δ / 2), one_div_mul_cancel (ne_of_gt hp), Real.rpow_one]
    have hlim := (heven k hk1).const_mul (ε ^ (p - (2 * k : ℝ)))
    rw [mul_zero] at hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 2)))
    refine ⟨N, fun n hn => ?_⟩
    have hnn : 0 ≤ ∫ ω, |distortion γ d μ X n ω - z| ^ p ∂P :=
      integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) p
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hpt : ∀ ω, |distortion γ d μ X n ω - z| ^ p ≤
        ε ^ p + ε ^ (p - (2 * k : ℝ)) * (distortion γ d μ X n ω - z) ^ (2 * k) := by
      intro ω
      set t := |distortion γ d μ X n ω - z|
      have ht_nn : 0 ≤ t := abs_nonneg _
      have ht_pow : t ^ (2 * k) = (distortion γ d μ X n ω - z) ^ (2 * k) := by
        rw [pow_mul, pow_mul, sq_abs]
      rw [← ht_pow]
      by_cases hle : t ≤ ε
      · calc t ^ p ≤ ε ^ p := Real.rpow_le_rpow ht_nn hle (le_of_lt hp)
          _ ≤ ε ^ p + ε ^ (p - (2 * k : ℝ)) * t ^ (2 * k) := by
              linarith [mul_nonneg (Real.rpow_nonneg (le_of_lt hε_pos) (p - (2 * k : ℝ)))
                (pow_nonneg ht_nn (2 * k))]
      · push Not at hle
        have h1 : 1 ≤ (t / ε) ^ ((2 * k : ℝ) - p) :=
          Real.one_le_rpow (by rw [one_le_div hε_pos]; linarith) (by linarith)
        have ht_pos : 0 < t := lt_trans hε_pos hle
        have h2 : t ^ p ≤ ε ^ (p - (2 * k : ℝ)) * t ^ (2 * k) := by
          calc t ^ p = t ^ p * 1 := (mul_one _).symm
            _ ≤ t ^ p * (t / ε) ^ ((2 * k : ℝ) - p) :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht_nn p)
            _ = t ^ p * (t ^ ((2 * k : ℝ) - p) / ε ^ ((2 * k : ℝ) - p)) := by
                rw [Real.div_rpow ht_nn (le_of_lt hε_pos)]
            _ = (t ^ p * t ^ ((2 * k : ℝ) - p)) * (ε ^ ((2 * k : ℝ) - p))⁻¹ := by ring
            _ = t ^ (2 * k : ℝ) * ε ^ (p - (2 * k : ℝ)) := by
                rw [← Real.rpow_add ht_pos, add_sub_cancel, ← Real.rpow_neg (le_of_lt hε_pos), neg_sub]
            _ = ε ^ (p - (2 * k : ℝ)) * t ^ (2 * k) := by
                rw [mul_comm]; congr 1; exact_mod_cast Real.rpow_natCast t (2 * k)
        linarith [Real.rpow_nonneg (le_of_lt hε_pos) p]
    have hint_ev : Integrable (fun ω => (distortion γ d μ X n ω - z) ^ (2 * k)) P :=
      Integrable.of_bound (((hZ_meas n).sub measurable_const).pow_const (2 * k)).aestronglyMeasurable
        (((n : ℝ) ^ (γ / (d : ℝ)) * (Metric.diam (Set.univ : Set M)) ^ γ * (μ Set.univ).toReal + |z|) ^ (2 * k))
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ (2 * k)
          calc |distortion γ d μ X n ω - z| ≤ |distortion γ d μ X n ω| + |z| := abs_sub _ _
            _ = distortion γ d μ X n ω + |z| := by rw [abs_of_nonneg (hZ_nn n ω)]
            _ ≤ _ := add_le_add_left (hZ_bdd n ω) _)
    have hle_int := integral_mono_of_nonneg (Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) p)
      ((integrable_const _).add (hint_ev.const_mul _)) (Eventually.of_forall hpt)
    dsimp only [Pi.add_apply] at hle_int
    rw [integral_add (integrable_const _) (hint_ev.const_mul _), integral_const,
      show P.real Set.univ = 1 by simp [Measure.real], one_smul, integral_const_mul, hεp] at hle_int
    linarith [hN n hn]
  have hrpow := (Real.continuousAt_rpow_const 0 (1 / p) (Or.inr (by positivity : 0 < 1 / p).le)).tendsto.comp hLp_pow
  rw [Real.zero_rpow (by positivity)] at hrpow
  exact hrpow
