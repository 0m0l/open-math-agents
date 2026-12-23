import OMAStatements.S_mo_184382

open Laplacian MeasureTheory InnerProductSpace

namespace OMA.Aux184382

lemma int_scale (g : ℂ → ℝ) (R : ℝ) (hR : 0 < R) (b : ℂ) :
    ∫ z, g (R⁻¹ • z + b) = R ^ 2 * ∫ z, g z := by
  have h1 : ∫ z, g (R⁻¹ • z + b) = ∫ z, (fun w => g (w + b)) (R⁻¹ • z) := rfl
  rw [h1, Measure.integral_comp_inv_smul_of_nonneg volume (fun w => g (w + b)) hR.le,
    integral_add_right_eq_self g b]
  simp [Complex.finrank_real_complex]

lemma le2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top

lemma lap_scale (φ : ℂ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (s : ℝ) (b z : ℂ) :
    Δ (fun w => φ (s • w + b)) z = s ^ 2 * Δ φ (s • z + b) := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane, laplacian_eq_iteratedFDeriv_complexPlane]
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) (fun u => φ (u + b)) :=
    hφ.comp (contDiff_id.add contDiff_const)
  have h := ContinuousLinearMap.iteratedFDeriv_comp_right
    (s • (ContinuousLinearMap.id ℝ ℂ)) hΦ z (i := 2) le2
  have h2 : (fun w => φ (s • w + b)) =
      (fun u => φ (u + b)) ∘ (s • (ContinuousLinearMap.id ℝ ℂ)) := by
    funext w; simp
  beta_reduce
  rw [h2, h, iteratedFDeriv_comp_add_right]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hs : ∀ (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ) (v : Fin 2 → ℂ),
      A (fun i => (s : ℂ) * v i) = s ^ 2 * A v := by
    intro A v
    have h3 := A.map_smul_univ (fun _ => s) v
    have h4 : (fun i => (s : ℂ) * v i) = fun i => s • v i := by
      funext i; simp [Complex.real_smul]
    rw [h4, h3]
    simp [pow_two]
  rw [hs _ ![1, 1], hs _ ![Complex.I, Complex.I], mul_add]


lemma aff_smooth (s : ℝ) (c : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => s • z + c) :=
  (contDiff_id.const_smul s).add contDiff_const

lemma exists_phi : ∃ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
    (∀ z, φ z ≠ 0 → ‖z‖ < 1) ∧ ∫ z, (φ z) ^ 2 = 1 := by
  let b : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hcb : Continuous (fun z => (b z) ^ 2) := b.continuous.pow 2
  have hcsb : HasCompactSupport (fun z => (b z) ^ 2) := by
    have := b.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
    exact this
  have hint : Integrable (fun z => (b z) ^ 2) := hcb.integrable_of_hasCompactSupport hcsb
  have hN : 0 < ∫ z, (b z) ^ 2 := by
    refine (integral_pos_iff_support_of_nonneg (fun z => sq_nonneg _) hint).2 ?_
    have : Function.support (fun z => (b z) ^ 2) = Metric.ball (0 : ℂ) 1 := by
      rw [Function.support_pow _ (by norm_num)]
      exact b.support_eq
    rw [this]
    exact Metric.measure_ball_pos _ _ one_pos
  set N : ℝ := ∫ z, (b z) ^ 2 with hNdef
  refine ⟨fun z => (Real.sqrt N)⁻¹ * b z, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul b.contDiff
  · exact b.hasCompactSupport.comp_left (g := fun x : ℝ => (Real.sqrt N)⁻¹ * x) (by simp)
  · intro z hz
    have : b z ≠ 0 := fun h => hz (by simp [h])
    have h2 : z ∈ Function.support b := this
    rw [b.support_eq] at h2
    simpa using h2
  · have : ∀ z, ((Real.sqrt N)⁻¹ * b z) ^ 2 = N⁻¹ * (b z) ^ 2 := by
      intro z
      rw [mul_pow, inv_pow, Real.sq_sqrt hN.le]
    simp_rw [this]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hN.ne'

end OMA.Aux184382

open OMA.Aux184382 in
theorem OMA.solution : type_of% @OMA.S_mo_184382.main := by
  intro ε hε
  obtain ⟨φ, hφ, hcs, hsupp, hint⟩ := exists_phi
  set M : ℝ := ∫ z, ((Δ φ) z) ^ 2 with hM
  have hM0 : 0 ≤ M := integral_nonneg (fun z => sq_nonneg _)
  set R : ℝ := 1 + M / ε ^ 2 with hR
  have hR1 : 1 ≤ R := by
    have : 0 ≤ M / ε ^ 2 := by positivity
    linarith
  have hRpos : 0 < R := by linarith
  have hMR : M ≤ ε ^ 2 * R ^ 4 := by
    have h1 : M / ε ^ 2 ≤ R := by linarith
    have h2 : R ≤ R ^ 4 := by
      calc R = R ^ 1 := (pow_one R).symm
        _ ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
    have h3 : M ≤ ε ^ 2 * R := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).1 h1
      linarith
    nlinarith [sq_nonneg ε]
  let f : ℕ → ℂ → ℝ := fun n z => R⁻¹ * φ (R⁻¹ • z + (-(3 * (n : ℂ))))
  have hRinv : R⁻¹ ≠ 0 := inv_ne_zero hRpos.ne'
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨contDiff_const.mul (hφ.comp (aff_smooth _ _)), ?_⟩
    have h1 := hcs.comp_homeomorph
      ((Homeomorph.smulOfNeZero R⁻¹ hRinv).trans (Homeomorph.addRight (-(3 * (n : ℂ)))))
    exact h1.comp_left (g := fun x : ℝ => R⁻¹ * x) (by simp)
  · intro n
    have h : ∫ z, φ (R⁻¹ • z + (-(3 * (n : ℂ)))) ^ 2 = R ^ 2 * ∫ z, φ z ^ 2 :=
      int_scale (fun w => φ w ^ 2) R hRpos _
    show ∫ z, (R⁻¹ * φ (R⁻¹ • z + (-(3 * (n : ℂ))))) ^ 2 = 1
    simp_rw [mul_pow]
    rw [integral_const_mul, h, hint]
    field_simp
  · intro n m hnm
    have : ∀ z, f n z * f m z = 0 := by
      intro z
      by_contra hne
      have h1 : φ (R⁻¹ • z + (-(3 * (n : ℂ)))) ≠ 0 := fun h => hne (by simp only [f, h]; ring)
      have h2 : φ (R⁻¹ • z + (-(3 * (m : ℂ)))) ≠ 0 := fun h => hne (by simp only [f, h]; ring)
      have h1' := hsupp _ h1
      have h2' := hsupp _ h2
      have hdiff : ‖(R⁻¹ • z + (-(3 * (n : ℂ)))) - (R⁻¹ • z + (-(3 * (m : ℂ))))‖ < 2 :=
        lt_of_le_of_lt (norm_sub_le _ _) (by linarith)
      have hre := Complex.abs_re_le_norm
        ((R⁻¹ • z + (-(3 * (n : ℂ)))) - (R⁻¹ • z + (-(3 * (m : ℂ)))))
      have hz : (((R⁻¹ • z + (-(3 * (n : ℂ)))) - (R⁻¹ • z + (-(3 * (m : ℂ))))).re) =
          3 * ((m : ℝ) - n) := by
        simp
        ring
      have hnm' : (n : ℤ) ≠ m := by exact_mod_cast hnm
      have hab := Int.one_le_abs (sub_ne_zero.2 hnm'.symm)
      have hab' : (1 : ℝ) ≤ |(m : ℝ) - n| := by exact_mod_cast hab
      rw [hz, abs_mul] at hre
      have : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
      rw [this] at hre
      linarith
    simp_rw [this]
    exact integral_zero _ _
  · intro n
    have hg : ContDiff ℝ (⊤ : ℕ∞) (fun w => φ (R⁻¹ • w + (-(3 * (n : ℂ))))) :=
      hφ.comp (aff_smooth _ _)
    have hlap : ∀ z, Δ (f n) z = R⁻¹ ^ 3 * Δ φ (R⁻¹ • z + (-(3 * (n : ℂ)))) := by
      intro z
      have e : f n = R⁻¹ • (fun w => φ (R⁻¹ • w + (-(3 * (n : ℂ))))) := by
        funext w; simp [f]
      rw [e, laplacian_smul R⁻¹ (hg.of_le le2).contDiffAt, lap_scale φ hφ]
      simp only [smul_eq_mul]
      ring
    simp_rw [hlap, mul_pow]
    have h : ∫ z, (Δ φ (R⁻¹ • z + (-(3 * (n : ℂ))))) ^ 2 = R ^ 2 * M :=
      int_scale (fun w => (Δ φ w) ^ 2) R hRpos _
    rw [integral_const_mul, h]
    have : (R⁻¹ ^ 3) ^ 2 * (R ^ 2 * M) = M / R ^ 4 := by
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    linarith
