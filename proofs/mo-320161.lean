import OMAStatements.S_mo_320161

namespace OMA.S_mo_320161

open Set Filter MeasureTheory
open scoped Topology

private theorem prefactor_deriv (b k : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (prefactor b k) ((k + b / t) * prefactor b k t) t := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (k * x)) (Real.exp (k * t) * k) t :=
    (by simpa using (hasDerivAt_id t).const_mul k |>.exp)
  have hp : HasDerivAt (fun x : ℝ => x ^ b) (b * t ^ (b - 1)) t := by
    simpa only [id_eq, one_mul] using
      (hasDerivAt_id t).rpow_const (p := b) (Or.inl ht.ne')
  have h := he.mul hp
  have hd : Real.exp (k * t) * k * t ^ b + Real.exp (k * t) * (b * t ^ (b - 1)) =
      (k + b / t) * prefactor b k t := by
    rw [show b - 1 = b + (-1) by ring, Real.rpow_add ht, Real.rpow_neg_one]
    simp only [prefactor, div_eq_mul_inv]
    ring
  rw [hd] at h
  exact h

private noncomputable def slope (b k : ℝ) (t : ℝ) : ℝ := k + b / t

private theorem slope_deriv (b k : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (slope b k) (-b / t ^ 2) t := by
  have hc : HasDerivAt (fun _ : ℝ => b) 0 t := hasDerivAt_const t b
  have hi : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  change HasDerivAt (fun x : ℝ => k + b / x) (-b / t ^ 2) t
  simpa using ((hc.div hi ht.ne').const_add k)

private theorem transformed (a side b k : ℝ) (hs : side ^ 2 = 1) (hk : k ^ 2 = 1 / 4)
    (u : ℝ → ℝ) (hu : TwiceDifferentiable u) :
    TwiceDifferentiable (fun t => prefactor b k t * u t) ∧
      ∀ t > 0, residual a side (a ^ 2 + a - b * (b + 1))
          (fun z => prefactor b k z * u z) t =
        prefactor b k t * t * (t * deriv (deriv u) t +
          (2 * b + 2 + 2 * k * t) * deriv u t + (2 * k * (b + 1) - side * a) * u t) := by
  let g := prefactor b k
  let A := slope b k
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt g (A t * g t) t := prefactor_deriv b k ht
  have h₁ (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun z => g z * u z) (A t * g t * u t + g t * deriv u t) t :=
    (hg t ht).mul (hu.1 t ht).hasDerivAt
  have h₂ (t : ℝ) (ht : 0 < t) : HasDerivAt (deriv (fun z => g z * u z))
      (((-b / t ^ 2) * g t + A t * (A t * g t)) * u t +
        A t * g t * deriv u t + (A t * g t * deriv u t + g t * deriv (deriv u) t)) t := by
    have hA : HasDerivAt A (-b / t ^ 2) t := slope_deriv b k ht
    have h := (((hA.mul (hg t ht)).mul (hu.1 t ht).hasDerivAt).add
      ((hg t ht).mul (hu.2 t ht).hasDerivAt))
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with z hz
    exact (h₁ z hz).deriv
  refine ⟨⟨fun t ht => (h₁ t ht).differentiableAt, fun t ht => (h₂ t ht).differentiableAt⟩,
    fun t ht => ?_⟩
  change residual a side _ (fun z => g z * u z) t = _
  unfold residual
  rw [(h₁ t ht).deriv, (h₂ t ht).deriv]
  dsimp only [A, slope]
  linear_combination (norm := (field_simp [ht.ne']; ring))
    (t ^ 2 * g t * u t) * hk - (t ^ 2 * g t * u t / 4) * hs

private theorem elementary_solution (a side b k : ℝ) (hs : side ^ 2 = 1)
    (hk : k ^ 2 = 1 / 4) (hc : 2 * k * (b + 1) = side * a) :
    Solution a side (a ^ 2 + a - b * (b + 1)) (prefactor b k) := by
  have h := transformed a side b k hs hk (fun _ => 1) ⟨by simp, by simp⟩
  exact ⟨by simpa using h.1, fun t ht => by simpa [hc] using h.2 t ht⟩

private theorem zero_diverges {b k : ℝ} (hb : b ≤ -1) (hk : -1 / 2 ≤ k)
    (ε : ℝ) (hε : 0 < ε) : ¬ IntegrableOn (fun t => prefactor b k t ^ 2) (Ioo 0 ε) := by
  intro h
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  let c := Real.exp (-1 / 2)
  have hc : 0 < c := Real.exp_pos _
  have h₁ : IntegrableOn (fun t : ℝ => c ^ 2 * t ^ (-1 : ℝ)) (Ioo 0 δ) := by
    apply (h.mono_set (Ioo_subset_Ioo_right (min_le_left _ _))).mono'
    · fun_prop
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2.le.trans (min_le_right _ _)
    have hpow : t ^ (-1 : ℝ) ≤ t ^ b :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hb
    have hexp : c ≤ Real.exp (k * t) := by
      apply Real.exp_le_exp.mpr
      calc
        -1 / 2 ≤ (-1 / 2) * t := by linarith
        _ ≤ k * t := mul_le_mul_of_nonneg_right hk ht0.le
    have hinv : 1 ≤ t ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      exact (one_le_inv₀ ht0).mpr ht1
    have hbound : c * t ^ (-1 : ℝ) ≤ prefactor b k t :=
      mul_le_mul hexp hpow (by positivity) (by positivity)
    have hr : 0 ≤ t ^ (-1 : ℝ) := by positivity
    have hg : 0 ≤ prefactor b k t := by unfold prefactor; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg c) hr)]
    calc
      c ^ 2 * t ^ (-1 : ℝ) ≤ c ^ 2 * t ^ (-1 : ℝ) * t ^ (-1 : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv (mul_nonneg (sq_nonneg c) hr)
      _ = (c * t ^ (-1 : ℝ)) ^ 2 := by ring
      _ ≤ prefactor b k t ^ 2 := (sq_le_sq₀ (mul_nonneg hc.le hr) hg).mpr hbound
  have h₂ : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 δ) := by
    have hscaled : IntegrableOn (fun t : ℝ => (c ^ 2)⁻¹ * (c ^ 2 * t ^ (-1 : ℝ)))
        (Ioo 0 δ) := h₁.const_mul _
    apply hscaled.congr_fun _ measurableSet_Ioo
    intro t _
    change (c ^ 2)⁻¹ * (c ^ 2 * t ^ (-1 : ℝ)) = t ^ (-1 : ℝ)
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mp h₂
  linarith

private theorem infinity_diverges (b R : ℝ) :
    ¬ IntegrableOn (fun t => prefactor b (1 / 2) t ^ 2) (Ioi R) := by
  intro h
  have hlim := tendsto_exp_mul_div_rpow_atTop (-b) (1 / 2) (by norm_num)
  have he := hlim.eventually_ge_atTop (1 : ℝ)
  obtain ⟨S, hS⟩ := eventually_atTop.1 he
  let T := max (max S R) 1
  apply not_integrableOn_Ioi_inv (a := T)
  apply (h.mono_set (Ioi_subset_Ioi (le_max_of_le_left (le_max_right S R)))).mono'
  · fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := (le_max_right (max S R) 1).trans ht.le
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hSt : S ≤ t := (le_max_of_le_left (le_max_left S R)).trans ht.le
  have hg : 1 ≤ prefactor b (1 / 2) t := by
    simpa [prefactor, Real.rpow_neg ht0.le, div_eq_mul_inv, (Real.rpow_pos_of_pos ht0 b).ne']
      using hS t hSt
  rw [Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
  exact ((inv_le_one₀ ht0).mpr ht1).trans (by nlinarith)

private theorem kummer (a side : ℝ) (hs : side ^ 2 = 1) : KummerReduction a side := by
  intro b u hu
  obtain ⟨hd, hres⟩ := transformed a side b (-1 / 2) hs (by norm_num) u hu
  have heq (t : ℝ) (ht : 0 < t) := hres t ht
  constructor
  · intro h t ht
    have hz := (h.2 t ht).symm.trans (heq t ht)
    have hpos : 0 < prefactor b (-1 / 2) t * t := by unfold prefactor; positivity
    have := (mul_eq_zero.mp hz.symm).resolve_left hpos.ne'
    linarith only [this]
  · intro h
    refine ⟨hd, fun t ht => ?_⟩
    rw [heq t ht]
    suffices t * deriv (deriv u) t + (2 * b + 2 + 2 * (-1 / 2) * t) * deriv u t +
        (2 * (-1 / 2) * (b + 1) - side * a) * u t = 0 by rw [this, mul_zero]
    linear_combination h t ht

end OMA.S_mo_320161

open OMA.S_mo_320161 in
theorem OMA.solution : type_of% @OMA.S_mo_320161.main := by
  intro a ha side hside
  have hs : side ^ 2 = 1 := by rcases hside with rfl | rfl <;> norm_num
  refine ⟨?_, ?_, kummer a side hs⟩
  · have h := elementary_solution a side (-a - 1) (-side / 2) hs
      (by rcases hside with rfl | rfl <;> norm_num) (by ring)
    have he : a ^ 2 + a - (-a - 1) * (-a - 1 + 1) = 0 := by ring
    rw [he] at h
    intro hcircle
    obtain ⟨ε, hε, hL2⟩ := hcircle 0 _ h
    exact zero_diverges (by linarith) (by rcases hside with rfl | rfl <;> norm_num) ε hε hL2
  · intro hcircle
    rcases hside with rfl | rfl
    · have h := elementary_solution a 1 (a - 1) (1 / 2) (by norm_num) (by norm_num) (by ring)
      have he : a ^ 2 + a - (a - 1) * (a - 1 + 1) = 2 * a := by ring
      rw [he] at h
      obtain ⟨R, _, hL2⟩ := hcircle (2 * a) _ h
      exact infinity_diverges (a - 1) R hL2
    · have h := elementary_solution a (-1) (-a - 1) (1 / 2) (by norm_num) (by norm_num) (by ring)
      have he : a ^ 2 + a - (-a - 1) * (-a - 1 + 1) = 0 := by ring
      rw [he] at h
      obtain ⟨R, _, hL2⟩ := hcircle 0 _ h
      exact infinity_diverges (-a - 1) R hL2
