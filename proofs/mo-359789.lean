import OMAStatements.S_mo_359789

open Filter
open scoped Topology

namespace OMA.S_mo_359789

private theorem hopf_unit (z : ℂ × ℂ) (hz : z ≠ 0) :
    ‖(hopfMap z).1‖ ^ 2 + (hopfMap z).2 ^ 2 = 1 := by
  have hd : 0 < ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    by_cases h : z.1 = 0
    · have h' : z.2 ≠ 0 := by
        intro h'
        apply hz
        exact Prod.ext h h'
      simpa [h] using pow_pos (norm_pos_iff.mpr h') 2
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr h) 2) (sq_nonneg _)
  simp only [hopfMap, norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
    Complex.norm_ofNat, Real.norm_of_nonneg hd.le]
  field_simp [hd.ne']
  ring

private theorem hopf_scale (z : ℂ × ℂ) (lam : ℂ) (hlam : lam ≠ 0) :
    hopfMap (lam * z.1, lam * z.2) = hopfMap z := by
  have hc : ‖lam‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hlam)
  have hc' : ((‖lam‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hconj : lam * starRingEnd ℂ lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' lam
  simp only [hopfMap, Prod.mk.injEq, norm_mul, mul_pow, ← mul_add, ← mul_sub]
  constructor
  · rw [map_mul, Complex.ofReal_mul]
    rw [show (2 : ℂ) * (lam * z.1) * (starRingEnd ℂ lam * starRingEnd ℂ z.2) =
      (lam * starRingEnd ℂ lam) * (2 * z.1 * starRingEnd ℂ z.2) by ring]
    rw [hconj, mul_div_mul_left _ _ hc']
  · exact mul_div_mul_left _ _ hc

private theorem value_at_zero {f : ℝ → ℂ × ℝ} (hf : Continuous f)
    {c : ℂ × ℝ} (hc : ∀ t : ℝ, 0 < t → f t = c) : f 0 = c := by
  have he : f =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0] fun _ => c := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t ht
    exact hc t ht
  exact tendsto_nhds_unique
    ((hf.tendsto 0).mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' he.symm)

end OMA.S_mo_359789

open OMA.S_mo_359789 in
theorem OMA.solution : type_of% @OMA.S_mo_359789.main := by
  have hIntegral :
      (∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, -Real.sin θ) =
        -(4 * Real.pi) := by
    rw [intervalIntegral.integral_neg, integral_sin, Real.cos_zero, Real.cos_pi,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨⟨hIntegral, ?_⟩, ?_, ?_⟩
  · rw [hIntegral]
    linarith [Real.pi_pos]
  · intro z hz
    exact ⟨hopf_unit z hz, fun lam hlam => hopf_scale z lam hlam⟩
  · rintro ⟨H, hH, hagree⟩
    have h₁ : H (0, 0) = (0, 1) := by
      have hf : Continuous (fun t : ℝ => H ((t : ℂ), 0)) :=
        hH.comp (Complex.continuous_ofReal.prodMk continuous_const)
      simpa using value_at_zero hf (c := (0, 1)) (by
        intro t ht
        have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        rw [hagree _ (by simpa using ht')]
        simp [hopfMap, ht.ne'])
    have h₂ : H (0, 0) = (0, -1) := by
      have hf : Continuous (fun t : ℝ => H (0, (t : ℂ))) :=
        hH.comp (continuous_const.prodMk Complex.continuous_ofReal)
      simpa using value_at_zero hf (c := (0, -1)) (by
        intro t ht
        have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        rw [hagree _ (by simpa using ht')]
        simp [hopfMap, ht.ne'])
    have h := congrArg Prod.snd (h₁.symm.trans h₂)
    norm_num at h
