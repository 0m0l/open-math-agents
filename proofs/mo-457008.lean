import OMAStatements.S_mo_457008
namespace OMA.WhiteNoise
open OMA.S_mo_457008 MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section

local instance : IsProbabilityMeasure white := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

def large (k : ℕ) : Set (ℕ → ℝ) := (fun x => x k) ⁻¹' Ioi 1

theorem meas_large (k : ℕ) : MeasurableSet (large k) :=
  measurable_pi_apply k measurableSet_Ioi

theorem measure_large (k : ℕ) : white (large k) = gaussianReal 0 2 (Ioi 1) := by
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 2) k).measure_preimage
    measurableSet_Ioi.nullMeasurableSet

theorem no_l2 : ∀ᵐ x ∂white, ¬ Memℓp x 2 := by
  have hi : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) => x i) white :=
    iIndepFun_infinitePi (X := fun _ (u : ℝ) => u) (fun _ => measurable_id)
  have hs : iIndepSet large white :=
    (iIndepSet_iff_meas_biInter meas_large).2 fun s =>
      hi.measure_inter_preimage_eq_mul s (sets := fun _ => Ioi 1) (fun _ _ => measurableSet_Ioi)
  have hn : gaussianReal 0 2 (Ioi 1) ≠ 0 := by
    intro h
    have h' := gaussianReal_absolutelyContinuous' 0 (by norm_num : (2 : ℝ≥0) ≠ 0) h
    simpa using h'
  have hsum : ∑' k, white (large k) = ∞ := by simp [measure_large, hn]
  have ha : ∀ᵐ x ∂white, x ∈ limsup large atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup meas_large)).mpr
      (measure_limsup_eq_one meas_large hs hsum)
  filter_upwards [ha] with x hx hmem
  have hlim : Tendsto (fun k => ‖x k‖^2) atTop (𝓝 (0 : ℝ)) := by
    simpa using (hmem.summable (by norm_num)).tendsto_atTop_zero
  obtain ⟨k,hk,hsml⟩ := ((mem_limsup_iff_frequently_mem.mp hx).and_eventually
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  change 1 < x k at hk
  rw [Real.norm_eq_abs, abs_of_pos (by linarith)] at hsml
  nlinarith

def amp (x : ℕ → ℝ) : ℝ := min 1 |x 0|

def embed : ℝ →L[ℝ] H := lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 0

def exampleMap (v : H) : H := embed (amp v)

theorem amp_nonneg (x) : 0 ≤ amp x := le_min zero_le_one (abs_nonneg _)

theorem amp_integrable : Integrable amp white := by
  apply Integrable.of_bound (C := 1)
  · exact ((measurable_const.min (measurable_pi_apply 0).abs) : Measurable amp).aestronglyMeasurable
  · exact ae_of_all _ (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (amp_nonneg _)]; exact min_le_left _ _)

theorem amp_pos : 0 < ∫ x, amp x ∂white := by
  rw [integral_pos_iff_support_of_nonneg amp_nonneg amp_integrable]
  refine lt_of_lt_of_le (b := white (large 0)) ?_ (measure_mono ?_)
  · rw [measure_large]
    apply pos_iff_ne_zero.mpr
    intro h
    have h' := gaussianReal_absolutelyContinuous' 0 (by norm_num : (2 : ℝ≥0) ≠ 0) h
    simpa using h'
  · intro x hx
    change 1 < x 0 at hx
    change min 1 |x 0| ≠ 0
    rw [abs_of_pos (by linarith), min_eq_left hx.le]
    norm_num

theorem obs_cutoff (n) (x : ℕ → ℝ) : exampleMap (cutoff n x) = embed (amp x) := by
  have h : cutoff n x 0 = x 0 := by
    change lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 0 (cutoff n x) = x 0
    unfold cutoff
    rw [map_sum, Finset.sum_eq_single 0]
    · exact lp.single_apply_self (E := fun _ : ℕ => ℝ) 2 0 (x 0)
    · intro i _ hi
      exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 i (x i) hi.symm
    · simp
  simp [exampleMap, amp, h]

end
end OMA.WhiteNoise

open OMA.S_mo_457008 OMA.WhiteNoise MeasureTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457008.main) := by
  intro h
  have hnorm (x : H) : ‖exampleMap x‖ ≤ ‖x‖ := by
    change ‖lp.single (E := fun _ : ℕ => ℝ) 2 0 (amp x)‖ ≤ ‖x‖
    rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_of_nonneg (amp_nonneg _)]
    exact (min_le_right _ _).trans (lp.norm_apply_le_norm (by norm_num) x 0)
  have hzero : extended exampleMap =ᵐ[white] 0 := by
    filter_upwards [no_l2] with x hx
    simp [extended, hx]
  have hints n : Integrable (fun x => exampleMap (cutoff n x)) white := by
    simp_rw [obs_cutoff]
    exact embed.integrable_comp amp_integrable
  have lim := h exampleMap hnorm hints ((integrable_congr hzero).mpr (by simp))
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 0)
  simp_rw [obs_cutoff, embed.integral_comp_comm amp_integrable] at lim
  rw [integral_congr_ae hzero] at lim
  change Tendsto _ atTop (nhds ((lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 0) (∫ _ : ℕ → ℝ, (0 : H) ∂white))) at lim
  simp only [integral_zero, map_zero] at lim
  have heq := tendsto_nhds_unique tendsto_const_nhds lim
  have bad : (∫ x, amp x ∂white) = 0 := by
    change lp.single (E := fun _ : ℕ => ℝ) 2 0 (∫ x, amp x ∂white) 0 = 0 at heq
    rwa [lp.single_apply_self] at heq
  exact amp_pos.ne' bad
