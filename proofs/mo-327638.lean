import OMAStatements.S_mo_327638

open Filter MeasureTheory Set
open scoped Topology

namespace FractionalTaylor

open OMA.S_mo_327638

private noncomputable def weight (t : ℝ) : ℝ :=
  (Real.Gamma (2 - t) * Real.Gamma (1 + t))⁻¹

private theorem weight_continuous : ContinuousOn weight (Icc 0 1) := by
  unfold weight
  have hΓ := Real.differentiableOn_Gamma_Ioi.continuousOn
  have h₁ : MapsTo (fun t : ℝ => 2 - t) (Icc 0 1) (Ioi 0) :=
    fun t ht => show 0 < 2 - t by linarith [ht.2]
  have h₂ : MapsTo (fun t : ℝ => 1 + t) (Icc 0 1) (Ioi 0) :=
    fun t ht => show 0 < 1 + t by linarith [ht.1]
  apply ContinuousOn.inv₀
  · exact (hΓ.comp (by fun_prop) h₁).mul (hΓ.comp (by fun_prop) h₂)
  · intro t ht
    exact (mul_pos (Real.Gamma_pos_of_pos (by linarith [ht.2]))
      (Real.Gamma_pos_of_pos (by linarith [ht.1]))).ne'

private theorem caputo_linear_small {t : ℝ} (ht : t ∈ Ioo 0 1) :
    caputo (-1) (fun y => y) t 0 = (Real.Gamma (2 - t))⁻¹ := by
  have hc : ⌈t⌉₊ = 1 := by
    have hle : ⌈t⌉₊ ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast ht.2.le)
    have hne : ⌈t⌉₊ ≠ 0 := by
      intro h
      have := Nat.le_ceil t
      rw [h, Nat.cast_zero] at this
      exact ht.1.not_ge this
    omega
  have hne : t ≠ (⌈t⌉₊ : ℝ) := by simpa [hc] using ht.2.ne
  rw [caputo, if_neg hne, hc]
  norm_num [iteratedDeriv_fun_id]
  rw [intervalIntegral.integral_comp_neg (f := fun s : ℝ => s ^ (-t))]
  norm_num
  rw [integral_rpow (Or.inl (by linarith [ht.2]))]
  have hpos : 0 < 1 - t := by linarith [ht.2]
  rw [show -t + 1 = 1 - t by ring, Real.one_rpow, Real.zero_rpow hpos.ne', sub_zero]
  rw [show (2 - t : ℝ) = (1 - t) + 1 by ring, Real.Gamma_add_one hpos.ne']
  simpa only [div_eq_mul_inv, one_mul, mul_inv_rev] using
    mul_comm ((1 - t)⁻¹) ((Real.Gamma (1 - t))⁻¹)

private theorem caputo_linear_large {t : ℝ} (ht : 1 < t) :
    caputo (-1) (fun y => y) t 0 = 0 := by
  have hc : 1 < ⌈t⌉₊ := by
    by_contra! h
    have h' : (⌈t⌉₊ : ℝ) ≤ 1 := by exact_mod_cast h
    exact ht.not_ge ((Nat.le_ceil t).trans h')
  have h0 : ⌈t⌉₊ ≠ 0 := by omega
  have h1 : ⌈t⌉₊ ≠ 1 := by omega
  simp [caputo, iteratedDeriv_fun_id, h0, h1]

private noncomputable def integrand (x t : ℝ) : ℝ :=
  caputo (-1) (fun y => y) t 0 / Real.Gamma (1 + t) * x ^ t

private theorem integrand_ae (x : ℝ) :
    integrand x =ᵐ[volume.restrict (Ici 0)] (Ioo 0 1).indicator (fun t => weight t * x ^ t) := by
  have hpoint (a : ℝ) : ∀ᵐ t : ℝ ∂volume, t ≠ a := by simp [ae_iff]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici,
    ae_restrict_of_ae (hpoint 0), ae_restrict_of_ae (hpoint 1)] with t ht h0 h1
  have hp : 0 < t := lt_of_le_of_ne ht h0.symm
  by_cases hb : t < 1
  · have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hp, hb⟩
    rw [indicator_of_mem ht', integrand, caputo_linear_small ht', weight, div_eq_mul_inv,
      mul_inv_rev, mul_comm ((Real.Gamma (1 + t))⁻¹) ((Real.Gamma (2 - t))⁻¹)]
  · have hlt : 1 < t := lt_of_le_of_ne (le_of_not_gt hb) h1.symm
    simp [integrand, caputo_linear_large hlt, hb]

private theorem rp_cont {x : ℝ} (hx : 0 < x) :
    Continuous (fun t : ℝ => x ^ t) := by
  simp_rw [Real.rpow_def_of_pos hx]
  fun_prop

private theorem integrand_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (integrand x) (Ici 0) := by
  have hi : IntegrableOn (fun t => weight t * x ^ t) (Ioo 0 1) :=
    ((weight_continuous.mul (rp_cont hx).continuousOn).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have h : IntegrableOn ((Ioo (0 : ℝ) 1).indicator (fun t => weight t * x ^ t)) (Ici 0) :=
    (hi.integrable_indicator measurableSet_Ioo).integrableOn
  exact h.congr (integrand_ae x).symm

private theorem integral_eq (x : ℝ) :
    (∫ t in Ici 0, integrand x t) = ∫ t in Ioo 0 1, weight t * x ^ t := by
  have hset : Ioo (0 : ℝ) 1 ∩ Ici 0 = Ioo 0 1 :=
    inter_eq_left.mpr fun _ ht => show _ ∈ Ici (0 : ℝ) from ht.1.le
  rw [integral_congr_ae (integrand_ae x), integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, hset]

private theorem scaled_vanishes :
    Tendsto (fun x : ℝ => (∫ t in Ici 0, integrand x t) / x) atTop (𝓝 0) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn weight_continuous
  have hcont {x : ℝ} (hx : 0 < x) :
      ContinuousOn (fun t => weight t * x ^ (t - 1)) (Icc 0 1) := by
    exact weight_continuous.mul (((rp_cont hx).comp (continuous_id.sub continuous_const)).continuousOn)
  have hlim : Tendsto (fun x : ℝ => ∫ t, weight t * x ^ (t - 1) ∂μ) atTop (𝓝 0) := by
    simpa using (tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := atTop) (f := fun _ => 0) (F := fun x t => weight t * x ^ (t - 1))
      (fun _ => M)
      (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact (((hcont hx).integrableOn_compact isCompact_Icc).mono_set
          Ioo_subset_Icc_self).aestronglyMeasurable)
      (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hx
          (sub_nonpos.mpr ht.2.le))).trans (hM t ⟨ht.1.le, ht.2.le⟩))
      (integrable_const M)
      (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
        have h := tendsto_rpow_neg_atTop (show 0 < 1 - t by linarith [ht.2])
        simpa only [neg_sub, sub_zero, mul_zero] using tendsto_const_nhds.mul h))
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [integral_eq, ← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change weight t * x ^ (t - 1) = weight t * x ^ t / x
    rw [Real.rpow_sub_one hx.ne', mul_div_assoc]

end FractionalTaylor

open FractionalTaylor

/-- The positive-order tail of the linear function vanishes, so the fractional
integral grows sublinearly although its ordinary Taylor series is the function. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327638.main) := by
  intro h
  obtain ⟨C, hC⟩ := h (fun y => y) (-1) 0 (by norm_num) (by fun_prop)
  have he : ∀ᶠ x : ℝ in atTop, (∫ t in Ici 0, integrand x t) / x < 1 / 2 :=
    scaled_vanishes.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨x, hg, hxC, hx⟩ :=
    (he.and ((eventually_gt_atTop (2 * C)).and (eventually_gt_atTop (0 : ℝ)))).exists
  have hs : Summable (fun n : ℕ =>
      iteratedDeriv n (fun y : ℝ => y) 0 * (x - 0) ^ n / (n.factorial : ℝ)) := by
    apply summable_of_ne_finset_zero (s := {1})
    intro n hn
    simp [iteratedDeriv_fun_id_zero, Finset.mem_singleton.not.mp hn]
  have hc := hC x hx hs (by
    simp only [sub_zero]
    change IntegrableOn (integrand x) (Ici 0)
    exact integrand_integrable hx)
  simp only [sub_zero] at hc
  have hlow := le_trans (le_abs_self _) hc
  have hupper : (∫ t in Ici 0, integrand x t) < x / 2 := by
    linarith [(div_lt_iff₀ hx).mp hg]
  change x - (∫ t in Ici 0, integrand x t) ≤ C at hlow
  linarith
