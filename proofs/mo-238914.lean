import OMAStatements.S_mo_238914
/- References:
Matthias Ludewig, Functional Calculus of closed operators, 2016, https://mathoverflow.net/questions/238914/functional-calculus-of-closed-operators
-/

-- Problem: mo-238914 (statement written in this run, statements/mo-238914.lean)
-- Credit: @julianibarz

open OMA.S_mo_238914 Filter

namespace OMA.Mo238914

abbrev H := EuclideanSpace ℂ (Fin 2)

noncomputable def shift : H →L[ℂ] H :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℂ) (1 : Fin 2)).smulRight (EuclideanSpace.single 0 1)

lemma shift_apply (v : H) : shift v = v.ofLp 1 • EuclideanSpace.single 0 1 := rfl

lemma shift_square : shift * shift = 0 := by
  ext v
  rw [mul_apply_eq_comp, shift_apply, shift_apply]
  simp [PiLp.smul_apply]

lemma shift_ne_zero : shift ≠ 0 := by
  intro h
  have he := congrArg (fun A : H →L[ℂ] H =>
    (A (EuclideanSpace.single 1 1)).ofLp 0) h
  simp [shift_apply] at he

lemma shift_not_self_adjoint : shift.adjoint ≠ shift := by
  intro h
  have hn := ContinuousLinearMap.norm_adjoint_comp_self shift
  rw [h] at hn
  change ‖shift * shift‖ = _ at hn
  rw [shift_square, norm_zero] at hn
  exact shift_ne_zero (norm_eq_zero.mp ((mul_eq_zero.mp hn.symm).elim id id))

noncomputable def coord (K : Set ℂ) : C(K, ℂ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

noncomputable def multiplier (K : Set ℂ) (δ : ℝ) (hδ : 0 < δ) : C(K, ℂ) :=
  ⟨fun z => (starRingEnd ℂ) (z : ℂ) / (↑((max δ ‖(z : ℂ)‖) ^ 2) : ℂ),
    (Complex.continuous_conj.comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp ((continuous_const.max continuous_subtype_val.norm).pow 2))
      (fun z => by
        exact_mod_cast (pow_ne_zero 2 ((hδ.trans_le (le_max_left δ ‖(z : ℂ)‖)).ne')))⟩

lemma point_estimate (δ : ℝ) (hδ : 0 < δ) (z : ℂ) :
    ‖z * z * ((starRingEnd ℂ) z / (↑((max δ ‖z‖) ^ 2) : ℂ)) - z‖ ≤ δ := by
  have hm : 0 < max δ ‖z‖ := hδ.trans_le (le_max_left _ _)
  have hid :
      z * z * ((starRingEnd ℂ) z / (↑((max δ ‖z‖) ^ 2) : ℂ)) =
        z * (↑(‖z‖ ^ 2 / (max δ ‖z‖) ^ 2) : ℂ) := by
    rw [Complex.ofReal_div, ← mul_div_assoc, mul_assoc z z, Complex.mul_conj, Complex.sq_norm, mul_div_assoc]
  rw [hid]
  by_cases hz : δ ≤ ‖z‖
  · rw [max_eq_right hz, div_self (pow_ne_zero 2 (hδ.trans_le hz).ne')]
    simpa using hδ.le
  · have hz' : ‖z‖ ≤ δ := le_of_not_ge hz
    have hr : ‖z‖ ^ 2 / (max δ ‖z‖) ^ 2 ≤ 1 :=
      (div_le_one (pow_pos hm 2)).2 (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2)
    have hr0 : 0 ≤ ‖z‖ ^ 2 / (max δ ‖z‖) ^ 2 := by positivity
    have he : |‖z‖ ^ 2 / (max δ ‖z‖) ^ 2 - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      ‖z * (↑(‖z‖ ^ 2 / (max δ ‖z‖) ^ 2) : ℂ) - z‖ =
          ‖z‖ * |‖z‖ ^ 2 / (max δ ‖z‖) ^ 2 - 1| := by
        have hfactor (r : ℝ) : z * (r : ℂ) - z = z * ((r : ℂ) - 1) := by ring
        rw [hfactor, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ ≤ δ := by simpa using hz'

noncomputable def stepSize (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma stepSize_pos (n : ℕ) : 0 < stepSize n := by
  unfold stepSize
  positivity

noncomputable def approx (K : Set ℂ) (n : ℕ) : C(K, ℂ) :=
  coord K * coord K * multiplier K (stepSize n) (stepSize_pos n)

lemma approx_uniform (K : Set ℂ) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ z : K, ‖approx K n z - coord K z‖ < ε := by
  intro ε hε
  have hlim : Tendsto stepSize atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N, fun n hn z => (point_estimate (stepSize n) (stepSize_pos n) z).trans_lt ?_⟩
  simpa [Real.dist_eq, abs_of_nonneg (stepSize_pos n).le] using hN n hn

lemma approx_tendsto (K : Set ℂ) [CompactSpace K] :
    Tendsto (approx K) atTop (nhds (coord K)) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := approx_uniform K (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hb := (ContinuousMap.norm_le (approx K n - coord K) (by positivity : 0 ≤ ε / 2)).2
    (fun z => (hN n hn z).le)
  linarith

noncomputable def toBounded (K : Set ℂ) [CompactSpace K] :
    C(K, ℂ) →ₐ[ℂ] boundedMeasurableAlg K where
  toFun f := ⟨f, f.continuous.measurable, ‖f‖, f.norm_coe_le_norm⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end OMA.Mo238914

open OMA.Mo238914

theorem OMA.solution : type_of% @OMA.S_mo_238914.main := by
  refine ⟨shift, shift_not_self_adjoint, ?_, ?_, ?_⟩
  · intro K _ Φ hΦ he
    change Φ (coord K) = shift at he
    have hz (n : ℕ) : Φ (approx K n) = 0 := by
      simp only [approx, map_mul, he, shift_square, zero_mul]
    have ht : Tendsto (fun n => Φ (approx K n)) atTop (nhds (Φ (coord K))) :=
      hΦ.continuousAt.tendsto.comp (approx_tendsto K)
    simp only [hz] at ht
    exact shift_ne_zero (he.symm.trans (tendsto_nhds_unique ht tendsto_const_nhds))
  · intro K _ Ψ hΨ he
    change Ψ (toBounded K (coord K)) = shift at he
    have hz (n : ℕ) : Ψ (toBounded K (approx K n)) = 0 := by
      simp only [approx, map_mul, he, shift_square, zero_mul]
    have ht := hΨ (fun n => toBounded K (approx K n)) (toBounded K (coord K)) (approx_uniform K)
    simp only [hz] at ht
    exact shift_ne_zero (he.symm.trans (tendsto_nhds_unique ht tendsto_const_nhds))
  · intro S Ψ he
    let c : measurableAlg S := ⟨Subtype.val, measurable_subtype_coe⟩
    let g : measurableAlg S := ⟨fun z => (z : ℂ)⁻¹, measurable_subtype_coe.inv⟩
    change Ψ c = shift at he
    have h : c * c * g = c := by
      apply Subtype.ext
      funext z
      change (z : ℂ) * (z : ℂ) * (z : ℂ)⁻¹ = (z : ℂ)
      by_cases hz : (z : ℂ) = 0 <;> simp [hz]
    have h' := congrArg Ψ h
    simp only [map_mul, he, shift_square, zero_mul] at h'
    exact shift_ne_zero h'.symm
