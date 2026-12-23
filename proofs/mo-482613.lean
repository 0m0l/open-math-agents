import OMAStatements.S_mo_482613

namespace OMA.Sol482613

open MeasureTheory SchwartzMap
open scoped FourierTransform ContDiff

/-- The plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

lemma tens_smooth (a b : 𝓢(ℝ, ℂ)) :
    ContDiff ℝ ∞ (fun x : E2 => a (x 0) * b (x 1)) := by
  have h0 : ContDiff ℝ ∞ (fun x : E2 => x 0) := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : E2 => x 1) := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact ((a.smooth ⊤).comp h0).mul ((b.smooth ⊤).comp h1)

lemma proj_norm_le (j : Fin 2) : ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact PiLp.norm_apply_le x j

lemma comp_smooth (a : 𝓢(ℝ, ℂ)) (j : Fin 2) : ContDiff ℝ ∞ (fun x : E2 => a (x j)) :=
  (a.smooth ⊤).comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).contDiff

lemma norm_iter_comp (a : 𝓢(ℝ, ℂ)) (j : Fin 2) (i : ℕ) (x : E2) :
    ‖iteratedFDeriv ℝ i (fun x : E2 => a (x j)) x‖ ≤ ‖iteratedFDeriv ℝ i a (x j)‖ := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).iteratedFDeriv_comp_right
    (f := (a : ℝ → ℂ)) (a.smooth ⊤) x (i := i) (by exact_mod_cast le_top)
  have e : (fun x : E2 => a (x j)) =
      (a : ℝ → ℂ) ∘ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j) := rfl
  rw [e, h]
  calc _ ≤ ‖iteratedFDeriv ℝ i a ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j) x)‖ *
        ∏ _ : Fin i, ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ i a ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j) x)‖ * 1 := by
        gcongr
        exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => proj_norm_le j)
    _ = _ := by rw [mul_one]; rfl

lemma norm_le_sum (x : E2) : ‖x‖ ≤ ‖x 0‖ + ‖x 1‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [norm_nonneg (x 0), norm_nonneg (x 1)]

lemma pow_norm_le (x : E2) (k : ℕ) : ‖x‖ ^ k ≤ 2 ^ k * (‖x 0‖ ^ k + ‖x 1‖ ^ k) := by
  have h1 := norm_le_sum x
  have h2 : ‖x 0‖ + ‖x 1‖ ≤ 2 * max ‖x 0‖ ‖x 1‖ := by
    have := le_max_left ‖x 0‖ ‖x 1‖
    have := le_max_right ‖x 0‖ ‖x 1‖
    linarith
  have h3 : max ‖x 0‖ ‖x 1‖ ^ k ≤ ‖x 0‖ ^ k + ‖x 1‖ ^ k := by
    rcases le_total ‖x 0‖ ‖x 1‖ with h | h
    · rw [max_eq_right h]
      have := pow_nonneg (norm_nonneg (x 0)) k
      linarith
    · rw [max_eq_left h]
      have := pow_nonneg (norm_nonneg (x 1)) k
      linarith
  calc ‖x‖ ^ k ≤ (2 * max ‖x 0‖ ‖x 1‖) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) k
    _ = 2 ^ k * max ‖x 0‖ ‖x 1‖ ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (‖x 0‖ ^ k + ‖x 1‖ ^ k) := by gcongr

lemma term_bound (a b : 𝓢(ℝ, ℂ)) (k i m : ℕ) (x : E2) :
    ‖x‖ ^ k * (‖iteratedFDeriv ℝ i (fun x : E2 => a (x 0)) x‖ *
      ‖iteratedFDeriv ℝ m (fun x : E2 => b (x 1)) x‖) ≤
      2 ^ k * (SchwartzMap.seminorm ℝ k i a * SchwartzMap.seminorm ℝ 0 m b +
        SchwartzMap.seminorm ℝ 0 i a * SchwartzMap.seminorm ℝ k m b) := by
  have hu := norm_iter_comp a 0 i x
  have hv := norm_iter_comp b 1 m x
  have ha1 := SchwartzMap.le_seminorm ℝ k i a (x 0)
  have ha0 := SchwartzMap.le_seminorm ℝ 0 i a (x 0)
  have hb1 := SchwartzMap.le_seminorm ℝ k m b (x 1)
  have hb0 := SchwartzMap.le_seminorm ℝ 0 m b (x 1)
  simp only [pow_zero, one_mul] at ha0 hb0
  have hp := pow_norm_le x k
  have hu0 : 0 ≤ ‖iteratedFDeriv ℝ i (fun x : E2 => a (x 0)) x‖ := norm_nonneg _
  have hv0 : 0 ≤ ‖iteratedFDeriv ℝ m (fun x : E2 => b (x 1)) x‖ := norm_nonneg _
  have hα : 0 ≤ ‖iteratedFDeriv ℝ i a (x 0)‖ := norm_nonneg _
  have hβ : 0 ≤ ‖iteratedFDeriv ℝ m b (x 1)‖ := norm_nonneg _
  have hp0 : 0 ≤ ‖x 0‖ ^ k := by positivity
  have hq0 : 0 ≤ ‖x 1‖ ^ k := by positivity
  have hS1 : 0 ≤ SchwartzMap.seminorm ℝ k i a := apply_nonneg _ _
  have hS2 : 0 ≤ SchwartzMap.seminorm ℝ 0 i a := apply_nonneg _ _
  calc ‖x‖ ^ k * (‖iteratedFDeriv ℝ i (fun x : E2 => a (x 0)) x‖ *
        ‖iteratedFDeriv ℝ m (fun x : E2 => b (x 1)) x‖)
      ≤ (2 ^ k * (‖x 0‖ ^ k + ‖x 1‖ ^ k)) *
          (‖iteratedFDeriv ℝ i a (x 0)‖ * ‖iteratedFDeriv ℝ m b (x 1)‖) :=
        mul_le_mul hp (mul_le_mul hu hv hv0 hα) (mul_nonneg hu0 hv0) (by positivity)
    _ = 2 ^ k * ((‖x 0‖ ^ k * ‖iteratedFDeriv ℝ i a (x 0)‖) * ‖iteratedFDeriv ℝ m b (x 1)‖ +
          ‖iteratedFDeriv ℝ i a (x 0)‖ * (‖x 1‖ ^ k * ‖iteratedFDeriv ℝ m b (x 1)‖)) := by ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add
        · exact mul_le_mul ha1 hb0 hβ hS1
        · exact mul_le_mul ha0 hb1 (by positivity) hS2

lemma tens_decay (a b : 𝓢(ℝ, ℂ)) (k n : ℕ) :
    ∃ C : ℝ, ∀ x : E2,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : E2 => a (x 0) * b (x 1)) x‖ ≤ C := by
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    (2 ^ k * (SchwartzMap.seminorm ℝ k i a * SchwartzMap.seminorm ℝ 0 (n - i) b +
        SchwartzMap.seminorm ℝ 0 i a * SchwartzMap.seminorm ℝ k (n - i) b)), fun x => ?_⟩
  have hL := norm_iteratedFDeriv_mul_le (comp_smooth a 0) (comp_smooth b 1) x (n := n)
    (by exact_mod_cast le_top)
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : E2 => a (x 0) * b (x 1)) x‖
      ≤ ‖x‖ ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun x : E2 => a (x 0)) x‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun x : E2 => b (x 1)) x‖ :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          (‖x‖ ^ k * (‖iteratedFDeriv ℝ i (fun x : E2 => a (x 0)) x‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun x : E2 => b (x 1)) x‖)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (term_bound a b k i (n - i) x) (by positivity)

/-- The tensor product of two Schwartz functions on the line, a Schwartz function on the plane. -/
noncomputable def tens (a b : 𝓢(ℝ, ℂ)) : 𝓢(E2, ℂ) where
  toFun x := a (x 0) * b (x 1)
  smooth' := tens_smooth a b
  decay' := tens_decay a b

lemma tens_apply (a b : 𝓢(ℝ, ℂ)) (x : E2) : tens a b x = a (x 0) * b (x 1) := rfl

lemma fourier_tens (a b : 𝓢(ℝ, ℂ)) (ξ : E2) :
    𝓕 (tens a b) ξ = 𝓕 a (ξ 0) * 𝓕 b (ξ 1) := by
  change 𝓕 (tens a b : E2 → ℂ) ξ =
    𝓕 (a : ℝ → ℂ) (ξ 0) * 𝓕 (b : ℝ → ℂ) (ξ 1)
  rw [Real.fourier_eq, Real.fourier_real_eq, Real.fourier_real_eq]
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 2)).symm.integral_comp']
  let f : Fin 2 → ℝ → ℂ := fun i t =>
    Real.fourierChar (-(t * ξ i)) • (if i = 0 then a t else b t)
  calc
    _ = ∫ y : Fin 2 → ℝ, ∏ i : Fin 2, f i (y i) := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp [f, tens_apply, PiLp.inner_apply, Fin.sum_univ_two,
        Fin.prod_univ_two, AddChar.map_add_eq_mul,
        Circle.smul_def, mul_comm, mul_left_comm, mul_assoc]
    _ = ∏ i : Fin 2, ∫ t : ℝ, f i t := integral_fintype_prod_volume_eq_prod f
    _ = _ := by simp [f, Fin.prod_univ_two]

/-- A bump equal to one near `-3/2`, supported in the open interval from `-2` to `-1`. -/
noncomputable def bmp : ContDiffBump (-3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The bump as a complex-valued function. -/
noncomputable def cfun : ℝ → ℂ := fun t => ((bmp t : ℝ) : ℂ)

lemma cfun_smooth : ContDiff ℝ ∞ cfun :=
  Complex.ofRealCLM.contDiff.comp bmp.contDiff

lemma cfun_supp : HasCompactSupport cfun :=
  bmp.hasCompactSupport.comp_left Complex.ofReal_zero

/-- The Schwartz bump `c`. -/
noncomputable def c : 𝓢(ℝ, ℂ) := cfun_supp.toSchwartzMap cfun_smooth

lemma c_apply (t : ℝ) : c t = ((bmp t : ℝ) : ℂ) := rfl

lemma c_zero {t : ℝ} (ht : 0 ≤ t) : c t = 0 := by
  rw [c_apply, bmp.zero_of_le_dist]
  · simp
  · rw [Real.dist_eq]
    show (1 / 2 : ℝ) ≤ |t - -3 / 2|
    rw [abs_of_nonneg (by linarith)]
    linarith

lemma c_center : c (-3 / 2) = 1 := by
  rw [c_apply, bmp.one_of_mem_closedBall (Metric.mem_closedBall_self bmp.rIn_pos.le)]
  simp

/-- The partner `b`, whose Fourier transform is `c`. -/
noncomputable def b : 𝓢(ℝ, ℂ) := 𝓕⁻ c

lemma fourier_b : 𝓕 b = c := FourierInvPair.fourier_fourierInv_eq c

lemma b_ne : ∃ t, b t ≠ 0 := by
  by_contra h
  push Not at h
  have hb : b = 0 := SchwartzMap.ext h
  have h2 : c = 0 := by
    rw [← fourier_b, hb]
    exact map_zero (fourierTransformCLM ℂ (V := ℝ) (E := ℂ))
  have h3 := c_center
  rw [h2] at h3
  simp at h3

/-- The witness. -/
noncomputable def f : 𝓢(E2, ℂ) := tens c b

/-- The closed quadrant, as a convex cone. -/
def quad : ConvexCone ℝ E2 where
  carrier := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  smul_mem' := by
    intro r hr x hx
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢
    exact ⟨mul_nonneg hr.le hx.1, mul_nonneg hr.le hx.2⟩
  add_mem' := by
    intro x hx y hy
    simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hx hy ⊢
    exact ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2 hy.2⟩

lemma mem_quad {x : E2} : x ∈ (quad : Set E2) ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := Iff.rfl

lemma open_sub_interior :
    {x : E2 | 0 < x 0 ∧ 0 < x 1} ⊆ interior (quad : Set E2) := by
  apply interior_maximal
  · intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  · apply IsOpen.inter
    · exact isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
    · exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous

end OMA.Sol482613

open MeasureTheory SchwartzMap OMA.Sol482613

theorem OMA.solution : type_of% @OMA.S_mo_482613.main := by
  refine ⟨2, f, SchwartzMap.toTemperedDistributionCLM E2 ℂ volume f, quad,
    f.continuous.locallyIntegrable, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ _
    rw [SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
    simp only [smul_eq_mul]
  · intro h
    have hfz : (f : E2 → ℂ) = 0 :=
      (Continuous.ae_eq_iff_eq volume f.continuous continuous_const).mp h
    obtain ⟨t, ht⟩ := b_ne
    have := congrFun hfz (WithLp.toLp 2 ![-3 / 2, t])
    simp only [f, tens_apply, Pi.zero_apply] at this
    simp [c_center] at this
    exact ht this
  · exact ⟨WithLp.toLp 2 ![1, 1], open_sub_interior (by simp)⟩
  · intro x hx
    rw [f, tens_apply, c_zero hx.1, zero_mul]
  · intro φ hφ
    rw [TemperedDistribution.fourier_toTemperedDistributionCLM_eq,
      SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
    apply integral_eq_zero_of_ae
    refine Filter.Eventually.of_forall fun ξ => ?_
    by_cases h : φ ξ = 0
    · simp [h]
    · have hξ : ξ ∈ (quad : Set E2) := interior_subset (hφ (subset_tsupport _ h))
      simp only [Pi.zero_apply]
      rw [f, fourier_tens, fourier_b, c_zero hξ.2, mul_zero, smul_zero]
