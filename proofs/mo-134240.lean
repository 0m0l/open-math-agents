import OMAStatements.S_mo_134240

open OMA.S_mo_134240
open MeasureTheory Filter Topology
open scoped ContDiff

namespace OMA.P_mo_134240

noncomputable def step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
noncomputable def denom (n : ℕ) (s : ℝ) : ℝ := 1 + step n * s
noncomputable def weight (n : ℕ) (s : ℝ) : ℝ := (denom n s)⁻¹
noncomputable def beta (n : ℕ) (s : ℝ) : ℝ := s * weight n s

lemma denom_ge (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : 1 ≤ denom n s := by
  unfold denom step
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hs)

lemma beta_hasDeriv (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (beta n) (weight n s ^ 2) s := by
  have hd : HasDerivAt (denom n) (step n) s := by
    change HasDerivAt (fun x : ℝ => 1 + step n * x) (step n) s
    simpa only [mul_one] using (((hasDerivAt_id' s).const_mul (step n)).const_add 1)
  have hp : 0 < denom n s := lt_of_lt_of_le zero_lt_one (denom_ge n hs)
  have h := (hasDerivAt_id s).fun_div hd hp.ne'
  change HasDerivAt (fun x : ℝ => x / denom n x)
    ((1 * denom n s - s * step n) / denom n s ^ 2) s at h
  have hn : 1 * denom n s - s * step n = 1 := by unfold denom; ring
  rw [hn] at h
  change HasDerivAt (fun x : ℝ => x * (denom n x)⁻¹) ((denom n s)⁻¹ ^ 2) s
  simpa only [inv_pow, div_eq_mul_inv, one_mul] using h

lemma beta_deriv (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    deriv (beta n) s = weight n s ^ 2 := (beta_hasDeriv n hs).deriv

lemma beta_ok (n : ℕ) : IsRenormalizer (beta n) := by
  refine ⟨by simp [beta], fun s hs => (beta_hasDeriv n hs).differentiableAt, ?_,
    (n : ℝ) + 1, ?_⟩
  · have hc : Continuous (denom n) := by unfold denom; fun_prop
    have hw : ContinuousOn (weight n) (Set.Ici 0) :=
      hc.continuousOn.inv₀ fun s hs => (lt_of_lt_of_le zero_lt_one (denom_ge n hs)).ne'
    exact (hw.pow 2).congr fun s hs => beta_deriv n hs
  · intro s hs
    have hD := denom_ge n hs
    have hp : 0 < denom n s := lt_of_lt_of_le zero_lt_one hD
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hscale : ((n : ℝ) + 1) * denom n s = (n : ℝ) + 1 + s := by
      unfold denom step
      field_simp
    rw [beta_deriv n hs, abs_of_nonneg (sq_nonneg _), weight, inv_pow, ← one_div,
      div_mul_eq_mul_div, one_mul, div_le_iff₀ (sq_pos_of_pos hp)]
    calc
      1 + s ≤ ((n : ℝ) + 1) * denom n s := by rw [hscale]; linarith [Nat.cast_nonneg (α := ℝ) n]
      _ ≤ ((n : ℝ) + 1) * denom n s ^ 2 := by
        gcongr
        nlinarith [mul_nonneg (sub_nonneg.mpr hD) hp.le]

lemma weight_limit (s : ℝ) : Tendsto (fun n => weight n s) atTop (𝓝 1) := by
  have h : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : Tendsto (fun n => denom n s) atTop (𝓝 1) := by
    simpa [denom] using (tendsto_const_nhds (x := (1 : ℝ))).add (h.mul_const s)
  simpa [weight] using hd.inv₀ one_ne_zero

lemma weight_measurable (n k : ℕ) : Measurable (fun s => weight n s ^ k) := by
  unfold weight denom
  fun_prop

lemma weighted_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g s : X → ℝ} (hg : Integrable g μ) (hm : Measurable s) (hs : ∀ x, 0 ≤ s x)
    (n k : ℕ) : Integrable (fun x => weight n (s x) ^ k * g x) μ := by
  refine hg.mono (((weight_measurable n k).comp hm).aestronglyMeasurable.mul
    hg.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  have hD := denom_ge n (hs x)
  have hw : 0 ≤ weight n (s x) := inv_nonneg.mpr (zero_le_one.trans hD)
  have hw' : weight n (s x) ≤ 1 := inv_le_one_of_one_le₀ hD
  rw [norm_mul, Real.norm_eq_abs (weight n (s x) ^ k), abs_of_nonneg (pow_nonneg hw _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hw hw')

lemma weighted_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g s : X → ℝ} (hg : Integrable g μ) (hm : Measurable s) (hs : ∀ x, 0 ≤ s x)
    (k : ℕ) : Tendsto (fun n => ∫ x, weight n (s x) ^ k * g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    (fun n => (weighted_integrable hg hm hs n k).aestronglyMeasurable) hg.norm
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · have hD := denom_ge n (hs x)
    have hw : 0 ≤ weight n (s x) := inv_nonneg.mpr (zero_le_one.trans hD)
    rw [norm_mul, Real.norm_eq_abs (weight n (s x) ^ k), abs_of_nonneg (pow_nonneg hw _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hw (inv_le_one_of_one_le₀ hD))
  · simpa using ((weight_limit (s x)).pow k).mul_const (g x)

end OMA.P_mo_134240

open OMA.P_mo_134240

theorem OMA.solution : type_of% @OMA.S_mo_134240.main := by
  intro N B f f₀ _ hfm hfp h₀m h₀p hf h₀ _ hg hl hr ψ hψ
  let μ : Measure (Phase N) := volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
  have hc : IsClosed (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N))) :=
    isClosed_Ici.prod isClosed_univ
  have hμ : μ ≤ volume.restrict (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
    Measure.restrict_mono (Set.prod_mono Set.Ioi_subset_Ici_self (fun _ h => h)) le_rfl
  have ht : Continuous (transport ψ) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply (by fun_prop)
  have htc : HasCompactSupport (transport ψ) := by
    apply hψ.2.mono'
    intro z hz
    by_contra hn
    exact hz (by simp [transport, fderiv_of_notMem_tsupport ℝ hn])
  have htime : Continuous (fun y : Vec N × Vec N => ψ (0, y)) :=
    hψ.1.continuous.comp (continuous_const.prodMk continuous_id)
  have htimec : HasCompactSupport (fun y : Vec N × Vec N => ψ (0, y)) := by
    apply HasCompactSupport.of_support_subset_isCompact (hψ.2.image continuous_snd)
    intro y hy
    exact ⟨(0, y), subset_tsupport ψ hy, rfl⟩
  have hA : Integrable (fun z => f z * transport ψ z) μ :=
    ((locallyIntegrableOn_iff_locallyIntegrable_restrict hc).mp hf
      |>.integrable_smul_right_of_hasCompactSupport ht htc).mono_measure hμ
  have hC : Integrable (fun z => Q B f z * ψ z) μ :=
    ((locallyIntegrableOn_iff_locallyIntegrable_restrict hc).mp (hg.sub hl)
      |>.integrable_smul_right_of_hasCompactSupport hψ.1.continuous hψ.2).mono_measure hμ
  have hI : Integrable (fun y => f₀ y * ψ (0, y)) volume :=
    h₀.integrable_smul_right_of_hasCompactSupport htime htimec
  have hlim := ((weighted_limit hA hfm hfp 1).add (weighted_limit hC hfm hfp 2)).add
    (weighted_limit hI h₀m h₀p 1)
  change (∫ z, f z * transport ψ z + Q B f z * ψ z ∂μ) + (∫ y, f₀ y * ψ (0, y)) = 0
  rw [integral_add hA hC]
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => ?_)
  change 0 = ((∫ z, weight n (f z) ^ 1 * (f z * transport ψ z) ∂μ) +
    (∫ z, weight n (f z) ^ 2 * (Q B f z * ψ z) ∂μ)) +
      (∫ y, weight n (f₀ y) ^ 1 * (f₀ y * ψ (0, y)))
  symm
  rw [← integral_add (weighted_integrable hA hfm hfp n 1) (weighted_integrable hC hfm hfp n 2)]
  simpa only [μ, beta, beta_deriv n (hfp _), pow_one, mul_assoc, mul_left_comm, mul_comm]
    using hr (beta n) (beta_ok n) ψ hψ
