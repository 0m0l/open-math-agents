import OMAStatements.S_mo_265287

open OMA.S_mo_265287
open scoped BigOperators ZMod ComplexConjugate MeasureTheory
open MeasureTheory Set Finset ZMod Complex AddChar

namespace OMA.P_mo_265287

lemma adm (N : ℕ) (hN : 2 ≤ N) : AdmissibleMother N := by
  have np : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hi : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr np
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : (N : ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div, div_le_iff₀ np]
    linarith
  let s := Set.Ioo (1 - (N : ℝ)⁻¹) (1 + (N : ℝ)⁻¹)
  have hs : MeasurableSet s := measurableSet_Ioo
  have he (r : ℝ) : r ∈ s ↔ |r - 1| < (N : ℝ)⁻¹ := by
    change _ ∧ _ ↔ _
    rw [abs_lt]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have hf : (fun r : ℝ => (motherResponse N r : ℂ)) = s.indicator (fun _ => (1 : ℂ)) := by
    funext r
    by_cases h : r ∈ s
    · simp [motherResponse, (he r).mp h, h]
    · simp [motherResponse, mt (he r).mpr h, h]
  have hg : (fun r : ℝ => (motherResponse N r)^2 / |r|) = s.indicator (fun r => |r|⁻¹) := by
    funext r
    by_cases h : r ∈ s
    · simp [motherResponse, (he r).mp h, h, one_div]
    · simp [motherResponse, mt (he r).mpr h, h]
  have hc : ContinuousOn (fun r : ℝ => |r|⁻¹) (Set.Icc (1-(N : ℝ)⁻¹) (1+(N : ℝ)⁻¹)) := by
    apply continuous_abs.continuousOn.inv₀
    intro r hr
    exact abs_ne_zero.mpr (by have := hr.1; linarith)
  have integr : Integrable (fun r : ℝ => (motherResponse N r)^2 / |r|) := by
    rw [hg]
    exact (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator hs
  refine ⟨?_, integr, ?_⟩
  · rw [hf]
    have hm : MemLp (s.indicator (fun _ => (1 : ℂ))) 2 volume :=
      memLp_indicator_const 2 hs 1 (Or.inr (by dsimp [s]; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    refine ⟨(Lp.fourierTransformₗᵢ ℝ ℂ).symm (hm.toLp _), ?_⟩
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hm.coeFn_toLp
  · apply (integral_pos_iff_support_of_nonneg (fun r => div_nonneg (sq_nonneg _) (abs_nonneg _)) integr).2
    have hsub : s ⊆ Function.support (fun r : ℝ => (motherResponse N r)^2 / |r|) := by
      intro r hr
      rw [Function.mem_support]
      have hh := congrFun hg r
      rw [hh, Set.indicator_of_mem hr]
      apply inv_ne_zero
      exact abs_ne_zero.mpr (by have : 1 - (N : ℝ)⁻¹ < r := hr.1; linarith)
    apply lt_of_lt_of_le _ (measure_mono hsub)
    dsimp [s]
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    linarith

variable {N : ℕ} [NeZero N]

lemma charnorm (z : ZMod N) : normSq (stdAddChar z) = 1 := by
  simp [stdAddChar_apply]

lemma charconj (z : ZMod N) : conj (stdAddChar z) = stdAddChar (-z) := by
  rw [← z.coe_valMinAbs, ← Int.cast_neg, stdAddChar_coe, stdAddChar_coe, ← Complex.exp_conj]
  push_cast
  simp only [map_ofNat, conj_ofReal, map_mul, map_div₀, conj_I, map_intCast, map_natCast]
  congr 1
  ring

lemma isolate (hN : 2 ≤ N) (k : ZMod N) (hk : k ≠ 0) (q : ℤ) :
    (motherResponse N (scaleFor k * (q : ℝ)) = if q = k.valMinAbs then 1 else 0) ∧
    |scaleFor k * (q : ℝ) - 1| ≠ (N : ℝ)⁻¹ := by
  have np : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have kn : k.valMinAbs ≠ 0 := mt (valMinAbs_eq_zero k).mp hk
  have kr : (k.valMinAbs : ℝ) ≠ 0 := by exact_mod_cast kn
  by_cases h : q = k.valMinAbs
  · subst q
    simp [scaleFor, kr, motherResponse, inv_pos.mpr np, (inv_pos.mpr np).ne', np.ne', np.ne]
  · have hz : 1 ≤ |(q - k.valMinAbs : ℤ)| := by
      by_cases hh : 0 ≤ q - k.valMinAbs
      · rw [abs_of_nonneg hh]; omega
      · rw [abs_of_nonpos (by omega)]; omega
    have hz' : (1 : ℝ) ≤ |(q : ℝ) - (k.valMinAbs : ℝ)| := by exact_mod_cast hz
    have hm := k.valMinAbs_mem_Ioc
    have hbound : |(k.valMinAbs : ℝ)| < N := by
      rw [abs_lt]
      have h1 := hm.1
      have h2 := hm.2
      change -(N : ℤ) < k.valMinAbs * 2 at h1
      change k.valMinAbs * 2 ≤ (N : ℤ) at h2
      constructor <;> norm_cast <;> omega
    have hgap : (N : ℝ)⁻¹ < |scaleFor k * (q : ℝ) - 1| := by
      rw [scaleFor, ← div_eq_inv_mul, ← div_self kr, ← sub_div, abs_div]
      apply (lt_div_iff₀ (abs_pos.mpr kr)).2
      apply lt_of_lt_of_le _ hz'
      rw [← div_eq_inv_mul, div_lt_one np]
      exact hbound
    simp [motherResponse, h, not_lt.mpr hgap.le, hgap.ne']

lemma periodic (m : ZMod N → ℂ) : Function.Periodic (waveletPeriodicKernel m) (N : ℝ) := by
  intro r
  unfold waveletPeriodicKernel
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [show 2 * (Real.pi : ℂ) * I * (k.valMinAbs : ℂ) * ((r : ℂ) + N) / N =
    2 * (Real.pi : ℂ) * I * (k.valMinAbs : ℂ) * r / N +
    (k.valMinAbs : ℂ) * (2 * (Real.pi : ℂ) * I) by field_simp <;> ring,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

lemma samples (m : ZMod N → ℂ) (t : ℤ) :
    waveletPeriodicKernel m (t : ℝ) = 𝓕⁻ m (t : ZMod N) := by
  rw [waveletPeriodicKernel, invDFT_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← k.coe_valMinAbs, ← Int.cast_mul, stdAddChar_coe, smul_eq_mul]
  push_cast
  ring_nf

lemma corr (x : ZMod N → ℂ) (a : ℝ) (t : ZMod N) :
    waveletCoeff x a t = ∑ j, x j * conj (waveletKernel a (j-t)) := by
  simp only [waveletCoeff, waveletKernel, invDFT_apply, dft_apply, smul_eq_mul, map_mul, map_inv₀,
    map_natCast, map_sum, charconj, band, conj_ofReal, mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [show -(k * (j - t)) = k*t + -(j*k) by ring, map_add_eq_mul]
  ring

lemma dftone (k : ZMod N) : 𝓕 (fun _ : ZMod N => (1 : ℂ)) k = if k = 0 then N else 0 := by
  by_cases hk : k = 0
  · simp [hk, dft_apply_zero]
  · rw [dft_apply, if_neg hk]
    simp only [smul_eq_mul, mul_one, one_mul, ← mul_neg]
    simpa only [AddChar.mulShift_apply, mul_comm, Nat.cast_zero] using AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N (neg_ne_zero.mpr hk))

end OMA.P_mo_265287

open OMA.P_mo_265287

theorem OMA.solution : type_of% @OMA.S_mo_265287.main := by
  intro N _ hN
  have np : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn : (N : ℝ) ≠ 0 := np.ne'
  refine ⟨adm N hN, fun a => ⟨periodic _, samples _⟩, corr, isolate hN, ?_, ?_, ?_⟩
  · intro x k hk
    have hc (t : ZMod N) : waveletCoeff x (scaleFor k) t =
        (N : ℂ)⁻¹ * (stdAddChar (k*t) * (𝓕 x) k) := by
      simp only [waveletCoeff, invDFT_apply, smul_eq_mul, band, (isolate hN k hk _).1, valMinAbs_inj]
      simp [Finset.mul_sum, Finset.sum_ite_eq', apply_ite]
    simp only [fourierPower, averagePower, hc, normSq_mul, normSq_inv, normSq_natCast, charnorm, one_mul, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp <;> ring
  · intro x
    simp only [fourierPower, dft_apply_zero, normSq_mul, normSq_inv, normSq_natCast]
    field_simp <;> ring
  · refine ⟨fun _ => 1, fun _ => 0, by simp, ?_, ?_⟩
    · intro a
      have hz (k : ZMod N) : band a k * (𝓕 (fun _ : ZMod N => (1 : ℂ))) k = 0 := by
        by_cases hk : k = 0
        · subst k
          have hb : (N : ℝ)⁻¹ ≤ 1 := by rw [← one_div, div_le_iff₀ np, one_mul]; exact_mod_cast (show 1 ≤ N by omega)
          simp [band, motherResponse, valMinAbs_zero, not_lt.mpr hb, dftone]
        · simp [dftone, hk]
      have hz1 : (fun k => band a k * (𝓕 (fun _ : ZMod N => (1 : ℂ))) k) = 0 := funext hz
      have hz0 : (fun k => band a k * (𝓕 (fun _ : ZMod N => (0 : ℂ))) k) = 0 := by
        funext k
        simp [dft_apply]
      simp only [averagePower, waveletCoeff, hz1, hz0]
    · simp [fourierPower, dftone, dft_apply_zero, normSq_natCast, hn]
